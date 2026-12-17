import Yulang.SccScalarRead
import Yulang.StructuralReadFamilies

/-! Value and effect projection of a solved boundary.

The judgment describes the finite derivations of a signed read. Its
scalar and row premises query the original inclusion graphs. The inputs
are the solved shape and boundary tables, including the alternatives
selected by the scan. Arrows retain permissions, erasure,
request sites and the nested packets of their exposed callbacks.
Nominal heads and packed blocks are interned within one observation. -/
namespace Yulang.UnifiedInference.SccProjection.Structural

open Region (Lower)
open Yulang

abbrev Key := Nat × Bool
abbrev Answer := List Nat × Lower
abbrev Lookup := Nat → Option Answer

/-- Kind (1 = enum, 2 = multi-enum, 0 = other), owner, full head. -/
abbrev Head := Nat × Nat × Nat

/-- Product children are in field order, followed by an optional
spread tail and then one child per literal source (the none entries).
Parameter sources carry the original ID and have no child. -/
structure Layout where
  id : Nat
  fields : List Nat
  isOpen : Bool
  optional : List Nat
  auto : Bool
  spread : Option (List Nat)
  sources : List (Option Nat)
  deriving DecidableEq, Repr

inductive Tag where
  | input (name : Nat) (upper : Option Lower)
  | output (vars : List Nat) (bound : Lower)
  | arrow (rows : Effects.Arrow) (family : Family.Info)
  | list (center : Nat) (upper : Option Lower)
  | variant (head : Head)
  | packed (block : Nat)
  | product (layout : Layout)
  | union
  deriving DecidableEq, Repr

inductive Ty where
  | node (tag : Tag) (children : List Ty)
  deriving Repr

mutual
  private def eqTy : (x y : Ty) → Decidable (x = y)
    | .node a xs, .node b ys =>
      letI := eqChildren xs ys
      if h : a = b then
        if k : xs = ys then isTrue (by rw [h, k]) else isFalse (by simp [k])
      else isFalse (by simp [h])

  private def eqChildren : (xs ys : List Ty) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ | _ :: _, [] => isFalse (by simp)
    | x :: xs, y :: ys =>
      letI := eqChildren xs ys
      letI := eqTy x y
      if h : x = y then
        if k : xs = ys then isTrue (by rw [h, k]) else isFalse (by simp [k])
      else isFalse (by simp [h])
end

instance : DecidableEq Ty := eqTy

/-- The structural tables supplement the shared solved-port view.
The indexed fields are exactly the tuple keys. Keys and heads are
interned separately. A missing optional set denotes the empty set. -/
structure Base where
  ports : PortProjection.Tables
  indexed : List Nat
  upper : List (Nat × Lower)
  names : PortProjection.Links
  heads : List (Nat × Head)
  packed : PortProjection.Links
  shared : PortProjection.Links
  opened : List Nat
  spreads : List (Nat × Nat × List Nat)
  origins : BoundaryCut.Rows
  provided : List Nat
  alternatives : BoundaryCut.Rows
  effects : Effects.Data
  routes : Family.Routes

structure View extends Base where
  rowIds : Effects.Ids

def element (center : Nat) (upper : Option Lower) : Ty → Ty
  | .node (.output vars lower) [] =>
    let names := if upper = some lower then []
      else if vars = [] ∧ lower = Lower.empty then [center] else vars
    .node (.output names lower) []
  | t => t

inductive Rule where
  | simple (tag : Tag) (children : List Key)
  | list (center : Nat) (upper : Option Lower)
  | scalar (i : Nat) (alternatives : Option (List Nat))
  deriving Inhabited

private def product (g : Base) (i : Nat) (pos : Bool) (fields : PortProjection.Links) : Rule :=
  match if pos then g.shared.lookup i else none with
  | some source => .simple (.output [source] Lower.empty) []
  | none =>
    let selected := fields.filter (fun f => pos || PortProjection.fieldOpen g.ports i f.1)
    let spread := if pos then g.spreads.lookup i else none
    let origins := BoundaryCut.row g.origins i
    let literal := fun s => g.provided.contains s
    let tuple := fields.head?.any (fun f => g.indexed.contains f.1)
    let auto := !pos && (g.ports.required.lookup i == some []) && !tuple
    let info : Layout := ⟨i, selected.map Prod.fst, g.opened.contains i,
      BoundaryCut.row g.ports.optional i, auto, spread.map Prod.snd,
      origins.map (fun s => if literal s then none else some s)⟩
    .simple (.product info) ((selected.map (fun f => (f.2, pos))) ++
      spread.toList.map (fun p => (p.1, true)) ++ (origins.filter literal).map (·, true))

-- The two ordinary children precede the additional value slots carried
-- by effect operations. Which slots exist, and their signs, are determined
-- by the routed exchanges before reading any of their types.
private def arrowRule (g : Base) (ids : Effects.Ids) (input output latent : Nat)
    (pos : Bool) : Option Rule := do
  let named := (g.names.lookup input).isSome && PortProjection.leaf g.ports input
  let rows ← Effects.arrow g.effects ids input latent named pos
  let sites := Family.sites g.routes g.effects input latent pos
  let evidence ← Family.gather g.routes g.effects ids sites
  return .simple (.arrow rows evidence)
    ((input, !pos) :: (output, pos) :: Family.children g.routes sites)

/-- Select a constructor from solved ports. In particular negative
arrows flip only their domains and lists always read positive items.
A missing variant head or an out-of-range query has no derivation. -/
def rule (g : View) (k : Key) : Option Rule := do
  let (i, pos) := k
  guard (i < g.ports.count)
  if let some block := if pos then g.packed.lookup i else none then
    return .simple (.packed block) []
  if let some (input, output, latent) := g.ports.arrows.lookup i then
    return ← arrowRule g.toBase g.rowIds input output latent pos
  if let some child := g.ports.variants.lookup i then
    let head ← g.heads.lookup i
    return .simple (.variant head) [(child, pos)]
  if let some center := g.ports.lists.lookup i then
    return .list center (g.upper.lookup center)
  if let some fields := g.ports.products.lookup i then
    return product g.toBase i pos fields
  if pos then
    return .scalar i (g.alternatives.lookup i)
  return .simple (.input ((g.names.lookup i).getD i) (g.upper.lookup i)) []

def Rule.children : Rule → List Key
  | .simple _ xs => xs
  | .list center _ => [(center, true)]
  | .scalar _ alts => (alts.getD []).map (·, true)

/- Joining constructor alternatives. Keep the first head and layout
for each owner, and join the matching slots of a multi-enum. Ordinary
alternatives retain their source order. Only the head of the result
is the accumulated scalar union. -/
namespace Join

private def insertName (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertName x ys

private abbrev Merge := Ty → Ty → Option Ty

private def fields (merge : Merge) (left right : Layout) (xs ys : List Ty) : Option Ty := do
  let keys := right.fields.zip ys
  guard (keys.all (fun p => left.fields.contains p.1))
  let updated ← (left.fields.zip xs).mapM fun (key, x) => do
    if let some y := keys.lookup key then merge x y else return x
  return .node (.product left) (updated ++ xs.drop left.fields.length)

private def payload (merge : Merge) (kind : Nat) (left right : Ty) : Option Ty :=
  match kind, left, right with
  | 2, .node (.product a) xs, .node (.product b) ys => fields merge a b xs ys
  | _, _, _ => merge left right

private def nominal (merge : Merge) (head : Head) (y : Ty) : List Ty → Option (List Ty)
  | [] => some [.node (.variant head) [y]]
  | t :: rest => do
    if let .node (.variant prior) [x] := t then
      if head.1 == prior.1 && head.2.1 == prior.2.1 then
        let item ← payload merge head.1 x y
        return .node (.variant prior) [item] :: rest
    return t :: (← nominal merge head y rest)

private structure Parts where
  vars : List Nat := []
  bound : Lower := Lower.empty
  others : List Ty := []

private def add (merge : Merge) (parts : Parts) (t : Ty) : Option Parts := do
  match t with
  | .node (.output xs lower) [] =>
    return { parts with vars := xs.foldr insertName parts.vars, bound := parts.bound.join lower }
  | .node (.variant head) [item] =>
    if head.1 = 1 ∨ head.1 = 2 then
      let others ← nominal merge head item parts.others
      return { parts with others }
    return { parts with others := parts.others ++ [t] }
  | _ => return { parts with others := parts.others ++ [t] }

private def assemble (merge : Merge) (ts : List Ty) : Option Ty := do
  let parts ← ts.foldlM (add merge) {}
  let out := if parts.vars ≠ [] ∨ parts.bound ≠ Lower.empty ∨ parts.others = [] then
      Ty.node (.output parts.vars parts.bound) [] :: parts.others
    else parts.others
  match out with
  | [x] => return x
  | xs => return .node .union xs

private def unpack : Ty → List Ty
  | .node .union xs => xs
  | t => [t]

private def combine : Nat → Merge
  | 0 => fun _ _ => none
  | k+1 => fun a b => assemble (combine k) (unpack a ++ unpack b)

mutual
  private def nodes : Ty → Nat
    | .node _ xs => count xs + 1
  private def count : List Ty → Nat
    | [] => 0
    | t :: ts => nodes t + count ts
end

/-- Budget nested merges by the number of input constructors.
An exhausted budget or an absent field produces no answer. -/
def alternatives (xs : List Ty) := assemble (combine (count xs)) xs

end Join

def Rule.finish (inputs : Lookup) (r : Rule) (children : List Ty) : Option Ty := do
  match r with
  | .simple tag _ => return .node tag children
  | .list center upper =>
    let [item] := children | none
    return .node (.list center upper) [element center upper item]
  | .scalar i optional =>
    let (vars, lower) ← inputs i
    let part := Ty.node (.output vars lower) []
    if optional.isNone then return part
    let all := if vars = [] ∧ lower = Lower.empty then children else part :: children
    Join.alternatives all

/-- Every child must have a finite derivation. In particular a structural
cycle cannot supply its own type. There is no traversal schedule, memo
table, observed answer or depth bound in this judgment. -/
inductive Reads (g : View) (inputs : Lookup) : Key → Ty → Prop where
  | form {k : Key} {r : Rule} {children : Key → Ty} {ty : Ty}
      (shape : rule g k = some r)
      (sub : ∀ c ∈ r.children, Reads g inputs c (children c))
      (made : r.finish inputs (r.children.map children) = some ty) :
      Reads g inputs k ty

def original (t : Trace) (entries : List (Nat × Nat)) (a : Array Lower) : Lookup :=
  fun i => if h : i < t.before.size then some (Region.original t entries a ⟨i,h⟩) else none

abbrev Judgment (g : View) (t : Trace) (entries : List (Nat × Nat)) (a : Array Lower) :=
  Reads g (original t entries a)

variable {g : View} {inputs : Lookup} {k : Key} {y z : Ty}

/-- Inverting a signed arrow exposes both row judgments and every
payload and reply premise. This applies to any occurrence of the arrow,
including those reached from a nominal constructor or a packet. -/
theorem arrow_iff {i x out latent : Nat} {pos : Bool}
    (index : i < g.ports.count)
    (openPort : (if pos then g.packed.lookup i else none) = none)
    (shape : g.ports.arrows.lookup i = some (x,out,latent)) :
    let named := (g.names.lookup x).isSome && PortProjection.leaf g.ports x
    let sites := Family.sites g.routes g.effects x latent pos
    let ks := (x,!pos) :: (out,pos) :: Family.children g.routes sites
    Reads g inputs (i,pos) y ↔ ∃ rows info, ∃ child : Key → Ty,
      Effects.arrow g.effects g.rowIds x latent named pos = some rows ∧
      Family.gather g.routes g.effects g.rowIds sites = some info ∧
      (∀ c ∈ ks, Reads g inputs c (child c)) ∧
      y = .node (.arrow rows info) (ks.map child) := by
  intro named sites ks
  have selected : rule g (i,pos) = arrowRule g.toBase g.rowIds x out latent pos := by
    simp [rule, guard, index, openPort, shape]
  constructor
  · rintro ⟨found, sub, made⟩
    rw [selected] at found
    simp only [arrowRule, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨rows, result, info, group, rfl⟩ := found
    exact ⟨rows, info, _, result, group, sub, (Option.some.inj made).symm⟩
  · rintro ⟨rows, info, child, result, group, sub, rfl⟩
    refine .form (r := .simple (.arrow rows info) ks) (children := child) ?_ sub rfl
    rw [selected]
    simp only [arrowRule, bind, Option.bind_eq_some_iff]
    exact ⟨rows, result, info, group, rfl⟩

/-- A solved signed port has at most one structural reading. -/
theorem unique (left : Reads g inputs k y) (right : Reads g inputs k z) : y = z := by
  induction left generalizing z with
  | @form k r f ty shape sub made ih =>
    cases right with
    | @form _ s h _ other otherSub done =>
      cases Option.some.inj (shape.symm.trans other)
      have same : r.children.map f = r.children.map h :=
        List.map_congr_left (fun c mem => ih c mem (otherSub c mem))
      rw [same, done] at made
      exact (Option.some.inj made).symm

private theorem Rule.finish_mono {r : Rule} {xs : List Ty} {larger : Lookup}
    (subset : ∀ i answer, inputs i = some answer → larger i = some answer)
    (ok : r.finish inputs xs = some y) : r.finish larger xs = some y := by
  cases r with
  | simple | list => exact ok
  | scalar i alts =>
    cases h : inputs i with
    | none => simp [Rule.finish, h] at ok
    | some value =>
      unfold Rule.finish at ok ⊢
      simp only [h, subset i value h] at ok ⊢
      exact ok

/-- Only the inputs actually used by a derivation need be available. -/
theorem Reads.mono {larger : Lookup} (h : Reads g inputs k y)
    (subset : ∀ i answer, inputs i = some answer → larger i = some answer) :
    Reads g larger k y := by
  induction h with
  | @form k r f ty shape _ made ih =>
    exact .form (children := f) shape ih (Rule.finish_mono subset made)

private theorem arrow_mono {base : Base} {ids other : Effects.Ids}
    {x y l : Nat} {pos : Bool} {r : Rule}
    (subset : ∀ i vs, ids i = some vs → other i = some vs)
    (h : arrowRule base ids x y l pos = some r) : arrowRule base other x y l pos = some r := by
  have step {named : Bool} {a : Effects.Arrow}
      (ok : Effects.arrow base.effects ids x l named pos = some a) :
      Effects.arrow base.effects other x l named pos = some a := by
    cases pos
    · exact ok
    · cases found : ids l with
      | none => simp [Effects.arrow, found] at ok
      | some vs => simpa only [Effects.arrow, found, subset l vs found] using ok
  simp only [arrowRule, bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨a, arrow, info, sites, done⟩ := h
  exact ⟨a, step arrow, info, Family.extend subset sites, done⟩

theorem rule_rows {other : Effects.Ids} {r : Rule}
    (subset : ∀ i ids, g.rowIds i = some ids → other i = some ids)
    (shape : rule g k = some r) : rule {g with rowIds := other} k = some r := by
  obtain ⟨i, pos⟩ := k
  by_cases hi : i < g.ports.count
  · cases packed : (if pos then g.packed.lookup i else none) with
    | some block => simpa only [rule, packed] using shape
    | none =>
      cases h : g.ports.arrows.lookup i with
      | none => simpa only [rule, h] using shape
      | some a =>
        obtain ⟨x,y,l⟩ := a
        simp [rule, hi, packed, h] at shape ⊢
        exact arrow_mono subset shape
  · simp [rule, guard, hi] at shape; contradiction

/-- Row evidence can be supplied sparsely, just like scalar evidence.
Only positive arrows demand a query. -/
theorem Reads.withRows {other : Effects.Ids} (h : Reads g inputs k y)
    (subset : ∀ i ids, g.rowIds i = some ids → other i = some ids) :
    Reads {g with rowIds := other} inputs k y := by
  induction h with
  | @form k r f ty shape _ made ih =>
    exact .form (children := f) (rule_rows subset shape) ih made

/- Child-first evaluation with one slot per signed port. No failure
can overwrite a completed slot. A repeated key reuses its first result.
The order is a scheduling input, never a table of inferred types. -/
abbrev Cache := Array (Option Ty)

def slot (k : Key) : Nat := 2 * k.1 + k.2.toNat

def lookup (a : Cache) (k : Key) := a[slot k]?.getD none

private def child (a : Cache) (k : Key) :=
  (lookup a k).getD (.node (.output [] Lower.empty) [])

private def step (g : View) (inputs : Lookup) (a : Cache) (k : Key) : Option Ty := do
  let r ← rule g k
  if r.children.all (fun c => (lookup a c).isSome) then
    r.finish inputs (r.children.map (child a))
  else none

private def fill (g : View) (inputs : Lookup) (a : Cache) (k : Key) :=
  if (lookup a k).isSome then a else a.setIfInBounds (slot k) (step g inputs a k)

def evaluate (g : View) (inputs : Lookup) (order : List Key) : Cache :=
  order.foldl (fill g inputs) (Array.replicate (2 * g.ports.count) none)

private theorem slot_inj {x z : Key} (h : slot x = slot z) : x = z := by
  obtain ⟨x,b⟩ := x
  obtain ⟨z,c⟩ := z
  cases b <;> cases c <;> simp [slot, Bool.toNat] at * <;> omega

private theorem below {g : View} {r : Rule} (shape : rule g k = some r) :
    slot k < 2 * g.ports.count := by
  obtain ⟨i, pos⟩ := k
  have hi : i < g.ports.count := by
    apply Nat.lt_of_not_ge
    intro ge
    simp [rule, guard, Nat.not_lt.mpr ge] at shape
    contradiction
  cases pos <;> simp [slot, Bool.toNat] <;> omega

private theorem step_ok {a : Cache} :
    step g inputs a k = some y ↔
    ∃ r, rule g k = some r ∧ (∀ c ∈ r.children, (lookup a c).isSome) ∧
      r.finish inputs (r.children.map (child a)) = some y := by
  unfold step
  cases h : rule g k with
  | none => simp
  | some r =>
    simp only [bind, Option.bind]
    constructor
    · intro hit
      split at hit
      · rename_i ready
        exact ⟨r, rfl, List.all_eq_true.mp ready, hit⟩
      · contradiction
    · rintro ⟨_, eq, ready, done⟩
      cases eq
      simpa only [List.all_eq_true.mpr ready, ↓reduceIte] using done

private def Sound (g : View) (inputs : Lookup) (a : Cache) :=
  ∀ k y, lookup a k = some y → Reads g inputs k y

private theorem fill_sound {a : Cache} (ok : Sound g inputs a) :
    Sound g inputs (fill g inputs a k) := by
  intro j ty hit
  unfold fill at hit
  split at hit
  · exact ok j ty hit
  · rw [lookup, Array.getElem?_setIfInBounds] at hit
    split at hit
    · rename_i eq
      have := slot_inj eq
      subst j
      split at hit
      · obtain ⟨r, shape, ready, made⟩ := step_ok.mp hit
        refine .form (children := child a) shape ?_ made
        intro c mem
        obtain ⟨u, h⟩ := Option.isSome_iff_exists.mp (ready c mem)
        simpa [child, h] using ok c u h
      · contradiction
    · exact ok j ty hit

theorem sound (order : List Key) (ok : lookup (evaluate g inputs order) k = some y) :
    Reads g inputs k y := by
  have invariant (xs : List Key) (a : Cache) (good : Sound g inputs a) :
      Sound g inputs (xs.foldl (fill g inputs) a) := by
    induction xs generalizing a with
    | nil => exact good
    | cons _ _ ih => exact ih _ (fill_sound good)
  apply invariant order _ _ k y ok
  intro j ty h
  simp [lookup, Array.getElem?_replicate] at h
  split at h <;> contradiction

/-- A successful slot remains available for the rest of the schedule. -/
private theorem keep {a : Cache} (used : lookup a k = some y) (j : Key) :
    lookup (fill g inputs a j) k = some y := by
  unfold fill
  split
  · exact used
  · rename_i empty
    rw [lookup, Array.getElem?_setIfInBounds]
    split
    · rename_i same
      rw [slot_inj same, used] at empty
      contradiction
    · exact used

@[simp] theorem size (g : View) (inputs : Lookup) (order : List Key) :
    (evaluate g inputs order).size = 2 * g.ports.count := by
  have each (xs : List Key) (a : Cache) : (xs.foldl (fill g inputs) a).size = a.size := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons, ih, fill]
      split <;> simp
  rw [evaluate, each, Array.size_replicate]

/-- A finite scheduling condition that only inspects the shape table.
It is unnecessary for soundness. It makes the equivalence cover failure
as well as every returned type, independently of scalar data. -/
inductive Postorder (g : View) : List Key → Prop where
  | nil : Postorder g []
  | add {xs : List Key} {key : Key} (prior : Postorder g xs)
      (covered : ∀ r, rule g key = some r → ∀ c ∈ r.children, c ∈ xs) :
      Postorder g (xs ++ [key])

theorem complete {order : List Key} (planned : Postorder g order) (mem : k ∈ order)
    (proof : Reads g inputs k y) : lookup (evaluate g inputs order) k = some y := by
  induction planned generalizing k y with
  | nil => cases mem
  | @add xs key prior covered ih =>
    have advanced : evaluate g inputs (xs ++ [key]) =
        fill g inputs (evaluate g inputs xs) key := by simp [evaluate]
    rw [advanced]
    rcases List.mem_append.mp mem with hit | last
    · exact keep (ih hit proof) key
    have eq := List.mem_singleton.mp last
    subst key
    cases cache : lookup (evaluate g inputs xs) k with
    | some old =>
      have eq := unique (sound xs cache) proof
      subst old
      exact keep cache k
    | none =>
      cases proof with
      | @form _ r f ty shape sub made =>
        have found (c) (m : c ∈ r.children) :
            lookup (evaluate g inputs xs) c = some (f c) :=
          ih (covered r shape c m) (sub c m)
        have hit : step g inputs (evaluate g inputs xs) k = some y := by
          refine step_ok.mpr ⟨r, shape, ?_, ?_⟩
          · exact fun c m => Option.isSome_iff_exists.mpr ⟨_, found c m⟩
          · have eq : r.children.map (child (evaluate g inputs xs)) = r.children.map f :=
              List.map_congr_left (fun c m => by simp [child, found c m])
            rw [eq, made]
        rw [fill, cache, hit]
        simp [lookup, below shape]

def fast (t : Trace) (entries : List (Nat × Nat)) (a : Array Lower) : Lookup :=
  let scalars := Region.scalar t entries a
  fun i => if h : i < t.before.size then some (scalars ⟨i, h⟩) else none

/-- The executable fast path uses the collapsed value graph for leaves
and memoizes assembled types by (port, polarity). -/
theorem fast_iff {t : Trace} {entries : List (Nat × Nat)} {a : Array Lower}
    (ok : Local.check t) (live : Region.Registered t entries)
    (length : a.size = t.before.size) (seeded : Region.Seeded t a)
    {order : List Key} (planned : Postorder g order) (requested : k ∈ order) :
    lookup (evaluate g (fast t entries a) order) k = some y ↔ Judgment g t entries a k y := by
  have eq : fast t entries a = original t entries a := by
    unfold fast original
    rw [Region.scalar_eq ok live length seeded]
  rw [eq]
  exact ⟨sound order, complete planned requested⟩

/-- Value and row graphs can have different vertex spaces, seed sets and
quotients. No correspondence of their representative numbers is needed. -/
theorem joint_iff {values rows : Trace} {env : Base} {entries : List (Nat × Nat)}
    {a : Array Lower} (ok : Local.check values) (live : Region.Registered values entries)
    (length : a.size = values.before.size) (seeded : Region.Seeded values a)
    (rok : Local.check rows) (bound : Region.Registered rows env.effects.entries)
    {order : List Key} (planned : Postorder ⟨env, Effects.original rows.before env.effects⟩ order)
    (requested : k ∈ order) :
    lookup (evaluate ⟨env, Effects.fast rows env.effects⟩ (fast values entries a) order) k = some y ↔
      Judgment ⟨env, Effects.original rows.before env.effects⟩ values entries a k y := by
  rw [Effects.fast_eq rok bound]
  exact fast_iff ok live length seeded planned requested

/-- A derivation always admits a schedule with no repeated port-polarity
pair. Thus an extra order hypothesis is unnecessary when characterizing
which results can be computed. -/
private structure Schedule (g : View) (xs : List Key) : Prop where
  planned : Postorder g xs
  once : xs.Nodup
  fits : ∀ k ∈ xs, slot k < 2 * g.ports.count

private theorem Schedule.combine {xs ys : List Key} (left : Schedule g xs)
    (right : Schedule g ys) :
    ∃ zs, Schedule g zs ∧ xs ⊆ zs ∧ ys ⊆ zs := by
  obtain ⟨steps, once, fits⟩ := right
  induction steps with
  | nil => exact ⟨xs, left, List.Subset.refl _, by simp⟩
  | @add earlier j prior ready ih =>
    obtain ⟨zs, done, first, later⟩ := ih (List.nodup_append.mp once).1
      (fun k m => fits k (List.mem_append_left _ m))
    by_cases used : j ∈ zs
    · exact ⟨zs, done, first, List.append_subset.mpr ⟨later, List.cons_subset.mpr ⟨used, by simp⟩⟩⟩
    · have order := done.planned.add (key := j) (fun r h c m => later (ready _ h _ m))
      refine ⟨zs ++ [j], ⟨order, ?_, ?_⟩,
        fun _ m => List.mem_append_left _ (first m), ?_⟩
      · rw [List.nodup_append]
        exact ⟨done.once, by simp,
          fun _ ma _ mb eq => used ((eq.trans (List.mem_singleton.mp mb)) ▸ ma)⟩
      · intro k m
        rcases List.mem_append.mp m with hit | hit
        · exact done.fits _ hit
        · exact fits k (List.mem_append_right _ hit)
      · exact List.append_subset.mpr ⟨fun _ m => List.mem_append_left _ (later m),
          fun _ m => List.mem_append_right _ m⟩

private theorem schedules (proof : Reads g inputs k y) :
    ∃ order, Schedule g order ∧ k ∈ order := by
  induction proof with
  | @form k r f ty shape sub made ih =>
    have together (cs : List Key) (subset : cs ⊆ r.children) :
        ∃ xs, Schedule g xs ∧ cs ⊆ xs := by
      induction cs with
      | nil => exact ⟨[], ⟨.nil, .nil, by simp⟩, by simp⟩
      | cons c cs rest =>
        obtain ⟨xs, valid, present⟩ := rest (fun _ m => subset (.tail _ m))
        obtain ⟨ys, more, mem⟩ := ih c (subset (.head _))
        obtain ⟨zs, all, left, right⟩ := valid.combine more
        exact ⟨zs, all, List.cons_subset.mpr ⟨right mem, fun _ m => left (present m)⟩⟩
    obtain ⟨xs, valid, children⟩ := together r.children (List.Subset.refl _)
    by_cases hit : k ∈ xs
    · exact ⟨xs, valid, hit⟩
    · refine ⟨xs ++ [k], ⟨valid.planned.add ?_, ?_, ?_⟩, by simp⟩
      · intro s eq
        cases Option.some.inj (shape.symm.trans eq)
        exact fun _ m => children m
      · rw [List.nodup_append]
        exact ⟨valid.once, by simp,
          fun _ ma _ mb eq => hit ((eq.trans (List.mem_singleton.mp mb)) ▸ ma)⟩
      · intro j m
        rcases List.mem_append.mp m with present | present
        · exact valid.fits _ present
        · rw [List.mem_singleton.mp present]
          exact below shape

theorem schedulable (proof : Reads g inputs k y) :
    ∃ order, Postorder g order ∧ order.Nodup ∧ order.length ≤ 2 * g.ports.count ∧
      k ∈ order ∧ lookup (evaluate g inputs order) k = some y := by
  obtain ⟨order, h, member⟩ := schedules proof
  refine ⟨order, h.planned, h.once, ?_, member, complete h.planned member proof⟩
  have unique : (order.map slot).Nodup :=
    List.pairwise_map.mpr (h.once.imp (fun no same => no (slot_inj same)))
  have sub : order.map slot ⊆ List.range (2 * g.ports.count) := by
    intro i mem
    obtain ⟨c, m, rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (h.fits c m)
  simpa using unique.length_le_of_subset sub

end Yulang.UnifiedInference.SccProjection.Structural
