import Yulang.StructuralSourceReplay

/-!
# Exact input constraints for strict scalar clients

The input to an instance query is any structural type at each name,
before applying the inferred upper bounds. A use requires this type to
be below one scalar union. The kernel's lattice need not be distributive.
Taking bitwise intersections of the unions would lose legal solutions.
Instead, test implication by looking for one sufficiently strong use.
-/
namespace Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay

open Call (Op)
open Region (Lower)
open StructuralBase (Subtype)
open InfiniteRowHygiene (Included emptyRow)
open ArrowPackets (Machine)

variable {n : Nat}

abbrev Limits := List (Nat × Lower)

def zero (n : Nat) : Parameters n := fun _ => (.bottom, emptyRow)

def scalar (a : Lower) : Value n := output (zero n) [] a

def Satisfies (xs : Limits) (ρ : Parameters n) :=
  ∀ x a, (x,a) ∈ xs → Subtype Included (ρ x).1 (scalar a)

/-- The unbounded solution of an empty set of uses is top. -/
def maximum (xs : Limits) : Parameters n := fun x =>
  (xs.foldr (fun (y,b) tail => if y = x then .inter (scalar b) tail else tail) .top, emptyRow)

theorem maximum_iff (xs : Limits) (x : Nat) (v : Value n) :
    Subtype Included v (maximum xs x).1 ↔ ∀ a, (x,a) ∈ xs → Subtype Included v (scalar a) := by
  induction xs with
  | nil => exact ⟨by simp,fun _ => .top _⟩
  | cons p rest ih =>
    obtain ⟨y,b⟩ := p
    by_cases eq : y = x
    · subst y
      simp only [maximum,List.foldr_cons,ite_true] at ih ⊢
      rw [StructuralBase.inter_is_meet,ih]
      simp
    · simpa [maximum,eq,Ne.symm eq] using ih

theorem solution (xs : Limits) (ρ : Parameters n) :
    Satisfies xs ρ ↔ ∀ x, Subtype Included (ρ x).1 (maximum xs x).1 := by
  simp only [maximum_iff,Satisfies]

/-- Interpret every base *outside* the proposed bound as true. This
observation distributes over the syntax of intersections and unions,
without imposing any extra subtyping rules on the kernel. -/
private def outside (b : Lower) : Value n → Prop
  | .top => True
  | .base t => ¬ b.Has (tag t)
  | .union l r => outside b l ∨ outside b r
  | .inter l r => outside b l ∧ outside b r
  | _ => False

private theorem monotone (b : Lower) {v w : Value n} (le : Subtype Included v w) :
    outside b v → outside b w := by
  induction le with
  | refl => exact id
  | trans _ _ f g => exact g ∘ f
  | bottom => exact False.elim
  | top => exact fun _ => trivial
  | unionLeft => exact Or.inl
  | unionRight => exact Or.inr
  | unionElim _ _ f g => exact fun h => Or.elim h f g
  | interLeft => exact And.left
  | interRight => exact And.right
  | interIntro _ _ f g => exact fun h => ⟨f h,g h⟩
  | pair | arrow | variant => exact False.elim
  | record src _ _ _ _ => cases src <;> exact False.elim

private theorem outside_join (b : Lower) (xs : List (Value n)) :
    outside b (join xs) ↔ ∃ v ∈ xs, outside b v := by
  induction xs with
  | nil => simp [join,outside]
  | cons x xs ih =>
    cases xs with
    | nil => simp [join]
    | cons y ys => rw [join,outside,ih]; simp

private theorem accepted (b : Lower) : ¬ outside (n := n) b (scalar b) := by
  intro h
  have self := (join_le (n := n) _ (scalar b)).mp (Subtype.refl (scalar b))
  rw [scalar,output,outside_join] at h
  obtain ⟨v,mem,bad⟩ := h
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp (show _ ∈ List.map StructuralBase.Ty.base _ from mem)
  exact bad ((base_le_output (zero n) b t).mp (self _ mem))

private theorem outside_max (xs : Limits) (x : Nat) (b : Lower)
    (none : ∀ a, (x,a) ∈ xs → ¬ subset a b) :
    outside (n := n) b (maximum xs x).1 := by
  induction xs with
  | nil => exact True.intro
  | cons p rest ih =>
    obtain ⟨y,a⟩ := p
    have tail := ih (fun c m => none c (.tail _ m))
    by_cases same : y = x
    · subst y
      simp only [maximum,List.foldr_cons,ite_true,outside] at tail ⊢
      refine ⟨?_,tail⟩
      apply Classical.byContradiction
      intro no
      apply none a (.head _)
      apply (subset_iff a b).mpr
      intro t mem
      exact Classical.byContradiction fun out =>
        no (monotone b ((base_le_output (zero n) a t).mpr mem) out)
    · simpa [maximum,same] using tail

theorem entails (xs : Limits) (x : Nat) (b : Lower) :
    Subtype Included (maximum (n := n) xs x).1 (scalar b) ↔
      ∃ a, (x,a) ∈ xs ∧ subset a b := by
  constructor
  · intro le
    apply Classical.byContradiction
    intro none
    exact accepted b (monotone b le (outside_max xs x b fun a m h => none ⟨a,m,h⟩))
  · rintro ⟨a,mem,incl⟩
    exact .trans ((maximum_iff _ _ _).mp (.refl _) a mem)
      ((output_inclusion (zero n) a b).mpr ((subset_iff a b).mp incl))

/-- Index uses once by original port id. The fallback keeps implication
total on arbitrary finite constraints, even without a port table. -/
private def add (table : Array (List Lower)) (entry : Nat × Lower) :=
  table.setIfInBounds entry.1 (entry.2 :: table[entry.1]?.getD [])

def bucket (size : Nat) (xs : Limits) :=
  xs.foldl add (Array.replicate size [])

def covers (size : Nat) (xs ys : Limits) :=
  let t := bucket size xs
  ys.all fun (i,b) =>
    match t[i]? with
    | some as => as.any fun a => subset a b
    | none => xs.any fun (j,a) => j == i && subset a b

private theorem bucket_mem (xs : Limits) (t : Array (List Lower)) (x : Nat)
    (bound : x < t.size) (a : Lower) :
    a ∈ (xs.foldl add t)[x]?.getD [] ↔ (x,a) ∈ xs ∨ a ∈ t[x]?.getD [] := by
  induction xs generalizing t with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨y,b⟩ := p
    rw [List.foldl_cons,ih _ (by simpa [add] using bound)]
    by_cases same : y = x
    · subst y
      simp [add,bound,or_left_comm,or_assoc]
    · simp [add,same,Ne.symm same]

theorem covers_iff (size : Nat) (xs ys : Limits) :
    covers size xs ys ↔ ∀ ρ : Parameters n, Satisfies xs ρ → Satisfies ys ρ := by
  have localTest : covers size xs ys ↔
      ∀ x b, (x,b) ∈ ys → ∃ a, (x,a) ∈ xs ∧ subset a b := by
    simp only [covers,List.all_eq_true,Prod.forall]
    refine forall_congr' fun x => forall_congr' fun b => imp_congr_right fun _ => ?_
    cases get : (bucket size xs)[x]? with
    | none =>
      simp [List.any_eq_true]
      exact ⟨fun ⟨_,a,m,rfl,h⟩ => ⟨a,m,h⟩,fun ⟨a,m,h⟩ => ⟨x,a,m,rfl,h⟩⟩
    | some as =>
      have sz : ∀ zs t, (List.foldl add t zs).size = t.size := by
        intro zs
        induction zs with
        | nil => simp
        | cons _ _ ih => simp [ih,add]
      have bound := (Array.getElem?_eq_some_iff.mp get).choose
      rw [bucket,sz] at bound
      have mem (a : Lower) := bucket_mem xs _ x bound a
      rw [List.any_eq_true]
      apply exists_congr
      intro a
      have eq := mem a
      rw [← bucket,get] at eq
      simp [Array.getElem?_eq_getElem bound] at eq
      simp [eq]
  rw [localTest]
  constructor
  · intro witness ρ sol x b mem
    exact .trans ((solution _ _).mp sol x) ((entails xs x b).mpr (witness x b mem))
  · intro implied x b mem
    exact (entails (n := n) xs x b).mp
      (implied (maximum xs) ((solution _ _).mpr (fun _ => .refl _)) x b mem)

def sameLimits (size : Nat) (xs ys : Limits) :=
  covers size xs ys && covers size ys xs

theorem sameLimits_iff (size : Nat) (xs ys : Limits) :
    sameLimits size xs ys ↔ ∀ ρ : Parameters n, Satisfies xs ρ ↔ Satisfies ys ρ := by
  rw [sameLimits,Bool.and_eq_true,covers_iff (n := n),covers_iff (n := n)]
  exact ⟨fun pair ρ => ⟨pair.1 ρ,pair.2 ρ⟩,fun all =>
    ⟨fun ρ => (all ρ).mp,fun ρ => (all ρ).mpr⟩⟩

theorem append (xs ys : Limits) (ρ : Parameters n) :
    Satisfies (xs ++ ys) ρ ↔ Satisfies xs ρ ∧ Satisfies ys ρ := by
  simp only [Satisfies,List.mem_append]
  exact ⟨fun f => ⟨fun i a h => f i a (.inl h),fun i a h => f i a (.inr h)⟩,
    fun p i a h => h.elim (p.1 i a) (p.2 i a)⟩

def bare (s : Scope) : Scope :=
  {s with inputs := s.inputs.map fun p => (p.1,none)}

theorem bare_formal (s : Scope) (x : Nat) : (bare s).formal x = s.formal x := by
  simp [Scope.formal,bare,Function.comp_def]

theorem bare_cap (s : Scope) (x : Nat) : (bare s).cap x = none := by
  unfold Scope.cap bare
  induction s.inputs with
  | nil => rfl
  | cons p _ ih =>
    simp only [List.map_cons,List.lookup_cons]
    split <;> first | exact ih | rfl

def displayed (s : Scope) : Limits :=
  s.inputs.filterMap fun p => p.2.map fun a => (p.1,a)

/-- At each occurrence inherit only the immediately enclosing demand.
An operation consumes its argument under its own signature and a
condition consumes its guard under Bool. Both branches inherit the
demand on their result. The accumulator avoids appending sublists. -/
private def scanUses (ids : Array Nat) (s : Scope) :
    Expr Inference.Base → Option Lower → Limits → Limits
  | .var j, some b, acc => (ids[j]?.getD 0,b) :: acc
  | .var _, none, acc | .lit _, _, acc => acc
  | .ask k e, _, acc => scanUses ids s e (some (s.signature k).1) acc
  | .branch c x y, u, acc =>
    scanUses ids s c (some (mask .bool)) (scanUses ids s x u (scanUses ids s y u acc))

def uses (s : Scope) (e : Expr Inference.Base) (u : Option Lower := none) :=
  scanUses (s.inputs.toArray.map Prod.fst) s e u []

def unitInputs (units : List Nat) : Limits := units.map (·,mask .unit)

private theorem tailUses (ids : Array Nat) (s : Scope) (e : Expr Inference.Base)
    (u : Option Lower) (acc : Limits) :
    scanUses ids s e u acc = scanUses ids s e u [] ++ acc := by
  induction e generalizing u acc with
  | lit => rfl
  | var => cases u <;> rfl
  | ask k _ ih => exact ih _ acc
  | branch _ _ _ c x y =>
    rw [scanUses,scanUses,c,x,y u acc,c _ (scanUses ..),x _ (scanUses ..)]
    simp only [List.append_assoc]

variable {Atom : Type} (M : Machine n Op Atom) (s : Scope) (ρ : Parameters n)
    {g : Net} {i : Nat} {e : Expr Atom}

private def During (g : Net) (i : Nat) (Γ : List (Computation n)) (u : Option Lower) :=
  Valid (api M s ρ) Γ g i ∧
    match u with
    | none => True
    | some a => Values (api M s ρ) Γ g i (scalar a)

private theorem branch {c x y : Nat} (eq : g[i]? = some (.branch c x y))
    (Γ : List (Computation n)) (u : Option Lower) :
    During M s ρ g i Γ u ↔
      During M s ρ g c Γ (some (mask .bool)) ∧
      During M s ρ g x Γ u ∧ During M s ρ g y Γ u := by
  have b : scalar (n := n) (mask .bool) = .base .bool := rfl
  cases u <;> simp [During,b,Valid,Values,every_iff eq,Check,eq,Node.rows,Node.values,
    sourceAt,Subtype.bottom] <;> grind only

private theorem at_ask {k : Op} {j : Nat} (eq : g[i]? = some (.ask k j))
    (Γ : List (Computation n)) (u : Option Lower) :
    During M s ρ g i Γ u ↔ During M s ρ g j Γ (some (s.signature k).1) ∧
      ∀ a, u = some a → Subtype Included (api M s ρ |>.output k) (scalar a) := by
  have inTy : (api M s ρ).input k = scalar (s.signature k).1 := rfl
  cases u <;> simp [During,Valid,Values,every_iff eq,Check,eq,Node.rows,Node.values,
    sourceAt,inTy] <;> grind only

private theorem during_var {j : Nat} (eq : g[i]? = some (.var j)) (u : Option Lower)
    (checked : During M s ρ g i (args s ρ) u) :
    During M s ρ g i (args (bare s) ρ) u ↔ Satisfies (uses s (.var j) u) ρ := by
  have lt : j < s.inputs.length := by
    have valid := checked.1 _ .start
    simpa [Check,eq,args] using valid
  have name : s.formal j = some s.inputs[j].1 := by simp [Scope.formal,lt]
  have atVar : (args (bare s) ρ)[j]? = some (RecursiveExecution.pureType (ρ s.inputs[j].1).1) := by
    rw [at_variable,bare_formal,name]
    simp [argument,bare_cap,input]
  have len : (args (bare s) ρ).length = s.inputs.length := by simp [args,bare]
  rw [List.getElem?_eq_getElem (show j < (args (bare s) ρ).length by rwa [len]),Option.some.injEq] at atVar
  cases u <;> simp [During,Valid,Values,every_iff eq,Check,eq,Node.rows,Node.values,sourceAt,
    len,atVar,lt,uses,scanUses,Satisfies,RecursiveExecution.pureType]

/-- Compare the capped assignment already checked by the replay to
a query without any inferred caps. The fixed checks on literals and
responses carry over. Precisely the uses of parameters can change. -/
private theorem reassess (atNode : At M.tag g i e) (u : Option Lower)
    (checked : During M s ρ g i (args s ρ) u) :
    During M s ρ g i (args (bare s) ρ) u ↔ Satisfies (uses s (tagged M.tag e) u) ρ := by
  induction atNode generalizing u with
  | lit eq =>
    cases u <;> simp [During,Valid,Values,every_iff eq,Check,eq,Node.rows,Node.values,
      sourceAt,uses,scanUses,tagged,Satisfies] at checked ⊢
    exact checked
  | var eq => exact during_var M s ρ eq u checked
  | ask eq _ ih =>
    rw [at_ask M s ρ eq] at checked ⊢
    exact (and_iff_left checked.2).trans (ih _ checked.1)
  | branch eq _ _ _ c x y =>
    rw [branch M s ρ eq] at checked ⊢
    rw [c _ checked.1,x _ checked.2.1,y _ checked.2.2,tagged]
    simp only [uses,scanUses]
    rw [tailUses _ _ _ _ (scanUses ..),tailUses _ _ _ _ (scanUses ..),append,append]

theorem uses_iff (e : Expr Atom)
    (ok : Ready (api M s ρ) (args s ρ) (generate M.tag e).1) :
    Ready (api M s ρ) (args (bare s) ρ) (generate M.tag e).1 ↔
      Satisfies (uses s (tagged M.tag e)) ρ := by
  have old := ready_iff (api M s ρ) (args s ρ) M.tag e
  have raw := ready_iff (api M s ρ) (args (bare s) ρ) M.tag e
  dsimp only at old raw
  rw [raw]
  exact (and_iff_left True.intro).symm.trans
    (reassess M s ρ (generate_ok M.tag e).2 none ⟨old.mp ok,trivial⟩)

/-- Compare every actual input with the measured negative type at the
same name, retaining the variable component of the intersection. -/
theorem displayed_iff :
    Satisfies (displayed s) ρ ↔
      ∀ p ∈ s.inputs, Subtype Included (ρ p.1).1 (input ρ p.1 p.2) := by
  constructor
  · rintro all ⟨x,_ | a⟩ mem
    · exact .refl _
    · refine .interIntro (.refl _) (all x a ?_)
      exact List.mem_filterMap.mpr ⟨_,mem,rfl⟩
  · intro all i a mem
    obtain ⟨⟨x,_ | b⟩,present,hit⟩ := List.mem_filterMap.mp mem
    · contradiction
    · cases Option.some.inj hit
      exact .trans (all _ present) (.interRight _ _)

def constraints (s : Scope) (units : List Nat) (e : Expr Inference.Base) :=
  unitInputs units ++ uses s e

/-- Requires the old replay separately. Unit slots are named by the
source parameter binder, independently of both measured input types. -/
def maximal (d : Trial) (units : List Nat) :=
  match extract d.term with
  | none => false
  | some ex =>
    sameLimits d.graph.before.length (constraints d.scope units ex) (displayed d.scope)

variable {d : Trial}

theorem maximal_iff (e : Expr Atom) (units : List Nat) (source : Realizes M e d) :
    maximal d units ↔ ∀ τ : Parameters n,
      Satisfies (constraints d.scope units (tagged M.tag e)) τ ↔
        Satisfies (displayed d.scope) τ := by
  unfold Realizes at source
  rw [maximal,source,extracted]
  exact sameLimits_iff ..

/-- Pull individual Graph::require events back through actual Rust
predecessors. Multiplicity of identical requirements has no effect.
The source test below still detects a missing *redundant* bound. -/
def demanded (d : Trial) (events : Limits) : Limits :=
  events.flatMap fun (i,a) =>
    ((scan d.graph.before i).filter fun x => x ∈ d.scope.inputs.map Prod.fst).map (·,a)

def direct (d : Trial) (units : List Nat) (events : Limits) :=
  match extract d.term with
  | none => false
  | some ex =>
    events.all (fun (i,a) => decide (i < d.graph.before.length) && supported a &&
      (scan d.graph.before i).all fun j => subset (d.graph.bounds[j]?.getD Lower.empty) a) &&
    sameSet (constraints d.scope units ex) (demanded d events)

theorem demanded_iff (d : Trial) (events : Limits) (x : Nat) (a : Lower) :
    (x,a) ∈ demanded d events ↔ x ∈ d.scope.inputs.map Prod.fst ∧
      ∃ i, (i,a) ∈ events ∧ Path d.graph.before.toArray i x := by
  simp only [demanded,List.mem_flatMap,Prod.exists,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq,scan_iff]
  constructor
  · rintro ⟨i,_,event,_,⟨path,name⟩,rfl,rfl⟩
    exact ⟨name,i,event,path⟩
  · rintro ⟨name,i,event,path⟩
    exact ⟨i,a,event,x,⟨path,name⟩,rfl,rfl⟩

theorem direct_iff (e : Expr Atom) (units : List Nat) (events : Limits) (source : Realizes M e d) :
    direct d units events ↔
      (∀ i a, (i,a) ∈ events → (i < d.graph.before.length ∧ supported a) ∧
        ∀ j, Path d.graph.before.toArray i j →
          ∀ b, (d.graph.bounds[j]?.getD Lower.empty).Has (tag b) → a.Has (tag b)) ∧
      ∀ x a, (x,a) ∈ constraints d.scope units (tagged M.tag e) ↔
        x ∈ d.scope.inputs.map Prod.fst ∧
          ∃ i, (i,a) ∈ events ∧ Path d.graph.before.toArray i x := by
  unfold Realizes at source
  rw [direct,source,extracted]
  simp only [Bool.and_eq_true,List.all_eq_true,Prod.forall,decide_eq_true_eq,scan_iff,
    subset_iff,same_iff,demanded_iff]

/-- Worst case for the two `any` scans in `sameLimits`, ignoring early
success. Count actual mask comparisons. Even on the fallback path the
id equality short-circuits before inspecting different names. -/
def comparisons (xs ys : Limits) :=
  ((ys.map Prod.fst).map fun y => (xs.map Prod.fst).count y).sum

private theorem added (xs ys : Limits) (p : Nat × Lower) :
    comparisons (p :: xs) ys = comparisons xs ys + (ys.map Prod.fst).count p.1 := by
  induction ys with
  | nil => simp [comparisons]
  | cons q rest ih =>
    simp only [comparisons,List.map_cons,List.sum_cons,List.count_cons] at ih ⊢
    by_cases eq : p.1 = q.1
    · simp [eq] at ih ⊢; omega
    · simp [eq,Ne.symm eq] at ih ⊢; omega

private theorem commute (xs ys : Limits) : comparisons xs ys = comparisons ys xs := by
  induction xs with
  | nil => induction ys <;> simp_all [comparisons,Function.comp_def]
  | cons p rest ih =>
    rw [added,ih]
    simp [comparisons,Nat.add_comm]

theorem bucket_size (size : Nat) (xs : Limits) (i : Nat) (lt : i < size) :
    ((bucket size xs)[i]?.getD []).length = (xs.map Prod.fst).count i := by
  have go (t : Array (List Lower)) (lt : i < t.size) :
      ((xs.foldl add t)[i]?.getD []).length =
        (xs.map Prod.fst).count i + (t[i]?.getD []).length := by
    induction xs generalizing t with
    | nil => simp
    | cons p rest ih =>
      rw [List.foldl_cons,ih _ (by simpa [add] using lt)]
      by_cases eq : p.1 = i
      · simp [add,eq,lt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      · simp [add,eq]
  simpa [lt,bucket] using go (Array.replicate size []) (by simpa using lt)

theorem linear (xs ys : Limits) (once : (ys.map Prod.fst).Nodup) :
    comparisons xs ys + comparisons ys xs ≤ 2 * xs.length := by
  have single (xs : List Nat) (distinct : xs.Nodup) (x : Nat) : xs.count x ≤ 1 := by
    induction xs with
    | nil => simp
    | cons i rest ih =>
      obtain ⟨fresh,later⟩ := List.nodup_cons.mp distinct
      by_cases eq : i = x
      · subst x; simp [List.count_eq_zero_of_not_mem fresh]
      · simpa [List.count_cons,eq] using ih later
  have upper : comparisons xs ys ≤ xs.length := by
    induction xs with
    | nil => rw [commute]; simp [comparisons]
    | cons p rest ih =>
      rw [added,List.length_cons]
      exact Nat.add_le_add ih (single _ once _)
  rw [commute ys xs]
  omega

/-- The checked header has at most one cap per input name. Thus
neither direction enumerates pairings between repeated uses. -/
theorem comparison_bound (ok : check d) (xs : Limits) :
    comparisons xs (displayed d.scope) + comparisons (displayed d.scope) xs ≤ 2 * xs.length := by
  obtain ⟨_,_,_,h,_⟩ := checked ok
  have unique : (d.scope.inputs.map Prod.fst).Nodup := by
    simp only [conforms,Bool.and_eq_true,decide_eq_true_eq] at h
    grind only
  apply linear
  apply List.Nodup.sublist _ unique
  unfold displayed
  induction d.scope.inputs with
  | nil => exact .slnil
  | cons pair rest ih =>
    obtain ⟨x,_ | b⟩ := pair
    · exact .cons _ ih
    · exact .cons_cons _ ih

/-- An empty bit intersection would be too narrow in the structural
preorder. Numeric comparability, on the other hand, admits reduction. -/
example : ¬ sameLimits 1 [(0,mask .bool),(0,mask .str)] [(0,Lower.empty)] := by decide +kernel

example : sameLimits 1 [(0,mask .float),(0,mask .rat)] [(0,mask .rat)] := by decide +kernel

end Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay
