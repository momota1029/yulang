import Yulang.SccRegionRead
import Yulang.PortProjection
import Yulang.ConsumerProjection
import Yulang.RemovedKeys

/-! Symbolic rows carried by a signed arrow, before instantiation and
display (§5.4, §7.3). Row variables retain their original IDs, even when
their reverse inclusion regions have a common representative. Permissions
and erasure use the original graph. Concrete operations come from the
already propagated visible table. Conditional activation plans, family
packets and repetition evidence are separate from this projection. -/
namespace Yulang.UnifiedInference.SccProjection.Structural.Effects

open BoundaryCut (Rows row)
open SchemeRow (Key)
open PortProjection (visit visit_exact)

-- The second component interns the declared display names. Neither
-- a key list nor a name can grant a permission on its own.
abbrev Grant := ExitTable.Grant × List Nat × List Key
abbrev Return := Nat × Bool × List Key
abbrev Ids := Nat → Option (List Nat)

inductive Result where
  | imported (latent : Nat) (grant : Grant) (inputs : List Nat)
  | emitted (returns : List Return) (ops : List Key)
  deriving DecidableEq, Repr

structure Arrow where
  arguments : List (Nat × Grant)
  named : Bool
  result : Result
  deriving DecidableEq, Repr

structure Data where
  actions : PortProjection.Links
  alternatives : Rows
  declared : List (Nat × Grant)
  opened : List (Nat × Grant)
  inputs : Rows
  visible : List (Nat × List Key)
  forwarded : Rows
  next : Rows
  handled : List (Nat × Key)
  cells : List ExitTable.Cell
  tails : List Nat

def Data.entries (d : Data) := d.tails.map fun i => (i,i)

def Data.contracts (d : Data) : ExitTable.Contracts :=
  (d.declared ++ d.opened).map fun e => (e.1, e.2.1)

def Data.contract (d : Data) (i : Nat) := (d.declared ++ d.opened).lookup i

def Data.paths (d : Data) (input : Nat) :=
  match d.actions.lookup input with
  | none => []
  | some a => (d.alternatives.lookup a).getD [a]

def original (g : Graph) (d : Data) : Ids := fun i =>
  if i < g.size then
    let seen := reachable g i
    some (Region.compactIds ((d.entries.filter fun e => seen.contains e.1).map Prod.snd))
  else none

variable {d : Data} {t : Trace} {i j src dst : Nat} {key : Key}

theorem originals {g : Graph} {ids : List Nat} (h : original g d dst = some ids) :
    ids.Pairwise (· < ·) ∧ ∀ s, s ∈ ids ↔ s ∈ d.tails ∧ Path g dst s := by
  unfold original at h
  split at h
  · cases Option.some.inj h
    refine ⟨Region.compactIds_ordered _, fun s => ?_⟩
    simp [Region.compactIds_mem, Data.entries, List.mem_filter,
      Std.HashSet.contains_iff_mem, mem_reachable]
    grind
  · contradiction

/- Select the successors for a single operation before walking from
the originating input. A bypass follows exit targets but never witnesses
visibility at that very vertex. A handler stops both kinds of edge. -/
private def allowed (d : Data) (i parent : Nat) (outer : List Nat) :=
  ExitTable.grant d.contracts parent (!outer.isEmpty) i &&
    outer.all (ExitTable.grant d.contracts parent false)

private def route (d : Data) (key : Key) (i : Nat) : Bool × List Nat :=
  if d.handled.contains (i, key) then (false, [])
  else
    let ordinary := (true, row d.next i)
    match d.cells.lookup i with
    | none => ordinary
    | some (targets, outer) => if allowed d i key.1 outer then ordinary else (false, targets)

private def edges (d : Data) (key : Key) : Rows :=
  (d.next.map Prod.fst ++ d.cells.map Prod.fst).map fun i => (i, (route d key i).2)

private def survives (d : Data) (src dst : Nat) (key : Key) : Bool :=
  (route d key dst).1 && (visit (edges d key) src).contains dst

private theorem permitted (outer : List Nat) :
    allowed d i j outer = true ↔ ExitTable.Permitted d.contracts i j outer := by
  simp [allowed, ExitTable.Permitted, ExitTable.grant_iff, List.all_eq_true]

private theorem route_iff :
    ((route d key i).1 = true ↔ RemovedKeys.Visible d.handled d.cells d.contracts key i) ∧
    (∀ j, j ∈ (route d key i).2 ↔
      RemovedKeys.Edge d.next d.handled d.cells d.contracts key i j) := by
  by_cases caught : (i, key) ∈ d.handled
  · simp [route, RemovedKeys.Edge, RemovedKeys.Visible, caught]
  cases cell : d.cells.lookup i with
  | none => simp [route, RemovedKeys.Edge, RemovedKeys.Visible, caught, cell]
  | some p =>
    obtain ⟨targets, outer⟩ := p
    cases h : allowed d i key.1 outer <;>
      simp [route, RemovedKeys.Edge, RemovedKeys.Visible, caught, cell, ← permitted, h, and_assoc]

private theorem row_keys (xs : List Nat) (f : Nat → List Nat) :
    row (xs.map fun k => (k, f k)) i = if i ∈ xs then f i else [] := by
  induction xs with
  | nil => simp [row]
  | cons x xs ih =>
    by_cases same : x = i
    · subst x; simp [row]
    · simp only [row] at ih ⊢
      simp [List.lookup_cons, Ne.symm same, beq_eq_false_iff_ne.mpr (Ne.symm same), ih]

private theorem edge_row : row (edges d key) i = (route d key i).2 := by
  rw [edges, row_keys]
  split
  · rfl
  · rename_i missing
    simp only [List.mem_append, not_or] at missing
    have absent {α : Type} {xs : List (Nat × α)} (h : i ∉ xs.map Prod.fst) : xs.lookup i = none :=
      List.lookup_eq_none_iff.mpr (fun p m => bne_iff_ne.mpr (fun eq =>
        h (List.mem_map.mpr ⟨p,m,eq.symm⟩)))
    have nxt := absent missing.1
    have cell := absent missing.2
    by_cases caught : (i,key) ∈ d.handled <;> simp [route, caught, cell, row, nxt]

theorem survives_iff : survives d src dst key = true ↔
    RemovedKeys.Reaches src dst d.next d.handled d.cells d.contracts key := by
  rw [survives, Bool.and_eq_true_iff, route_iff.1, List.contains_iff_mem, visit_exact,
    RemovedKeys.Reaches, and_comm]
  apply and_congr_left
  intro vis; clear vis
  constructor
  · intro h
    induction h with
    | seed mem => rw [List.mem_singleton.mp mem]; exact .start
    | step _ mem ih => rw [edge_row] at mem; exact .step ih ((route_iff.2 _).mp mem)
  · intro h
    induction h with
    | start => exact .seed (.head _)
    | step _ edge ih => exact .step ih (by rw [edge_row]; exact (route_iff.2 _).mpr edge)

-- Keep this small key set reducible by the kernel, including ties
-- between operations of the same parent at different handler sites.
def precedes (x y : Key) := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2

private def put (x : Key) : List Key → List Key
  | [] => [x]
  | y :: ys =>
    if x = y then y :: ys
    else if x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 then x :: y :: ys
    else y :: put x ys

private def ordered (xs : List Key) := xs.foldr put []

private theorem put_iff (x : Key) (xs : List Key) : key ∈ put x xs ↔ key = x ∨ key ∈ xs := by
  induction xs with
  | nil => simp [put]
  | cons y ys ih =>
    rw [put]
    split
    · subst x; simp
    · split <;> simp [ih, or_left_comm]

private theorem ordered_iff (xs : List Key) : key ∈ ordered xs ↔ key ∈ xs := by
  induction xs with
  | nil => simp [ordered]
  | cons x xs ih => rw [ordered, List.foldr_cons, put_iff, ← ordered, ih, List.mem_cons]

private theorem sorted (xs : List Key) : (ordered xs).Pairwise precedes := by
  have keep (x : Key) (ys : List Key) (h : ys.Pairwise precedes) : (put x ys).Pairwise precedes := by
    induction ys with
    | nil => simp [put]
    | cons y ys ih =>
      obtain ⟨lt, rest⟩ := List.pairwise_cons.mp h
      rw [put]
      split
      · exact h
      · split
        · refine List.pairwise_cons.mpr ⟨?_, h⟩
          intro z mem
          rcases List.mem_cons.mp mem with rfl | mem
          · assumption
          · have := lt z mem
            unfold precedes at *
            omega
        · refine List.pairwise_cons.mpr ⟨?_, ih rest⟩
          intro z mem
          rcases (put_iff x ys).mp mem with rfl | mem
          · unfold precedes; grind
          · exact lt z mem
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact keep _ _ ih

def removed (d : Data) (src dst : Nat) : List Key :=
  let candidates := ordered (d.handled.map Prod.snd)
  candidates.filter fun k => ExitTable.grant d.contracts k.1 false src && !survives d src dst k

theorem removed_sorted : (removed d src dst).Pairwise precedes :=
  (sorted _).filter _

theorem removed_iff : key ∈ removed d src dst ↔
    RemovedKeys.Eligible src d.handled d.contracts key ∧
    ¬RemovedKeys.Reaches src dst d.next d.handled d.cells d.contracts key := by
  simp only [removed, List.mem_filter, ordered_iff, List.mem_map, Bool.and_eq_true, ExitTable.grant_iff, Bool.false_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, survives_iff, RemovedKeys.Eligible, and_assoc]
  simp

def returns (d : Data) (dst : Nat) (ids : List Nat) : List Return :=
  let kept := visit d.forwarded dst
  ids.map fun i => if kept.contains i then (i, true, []) else (i, false, removed d i dst)

private theorem forward_iff :
    src ∈ visit d.forwarded dst ↔ SchemeRow.Path (SchemeRow.Edge d.forwarded) src dst := by
  rw [visit_exact]
  constructor
  · intro h
    induction h with
    | seed mem => rw [List.mem_singleton.mp mem]; exact .refl _
    | step _ e ih => exact .step e ih
  · intro h
    induction h with
    | refl => exact .seed (.head _)
    | step e _ ih => exact .step ih e

/-- Forward takes precedence whenever both paths exist. Calling removes
only eligible operations that cannot reach the destination visibly. -/
theorem returns_iff {g : Graph} {ids : List Nat} (h : original g d dst = some ids)
    (b : Bool) (ks : List Key) :
    (src, b, ks) ∈ returns d dst ids ↔
      src ∈ d.tails ∧ Path g dst src ∧
      (b = true ↔ SchemeRow.Path (SchemeRow.Edge d.forwarded) src dst) ∧
      ks = if b then [] else removed d src dst := by
  have single (s : Nat) :
      (if (visit d.forwarded dst).contains s then (s,true,[]) else (s,false,removed d s dst)) =
      (s, (visit d.forwarded dst).contains s,
        if (visit d.forwarded dst).contains s then [] else removed d s dst) := by
    cases (visit d.forwarded dst).contains s <;> rfl
  simp only [returns, List.mem_map, single, Prod.mk.injEq, (originals h).2]
  rw [← forward_iff, ← List.contains_iff_mem (as := visit d.forwarded dst), ← Bool.eq_iff_iff]
  constructor
  · rintro ⟨s, ⟨tail,path⟩, rfl, rfl, rfl⟩
    exact ⟨tail, path, rfl, rfl⟩
  · rintro ⟨tail,path,rfl,rfl⟩
    exact ⟨src, ⟨tail,path⟩, rfl, rfl, rfl⟩

def fallback : Grant := (some [], [], [])

def operations (d : Data) (dst : Nat) :=
  ordered ((d.visible.lookup dst).getD [])

theorem operations_sorted : (operations d dst).Pairwise precedes := sorted _

/-- The import is bound to the latent ID itself. Computation arguments
instead declare every path of the input action with its own permission.
A missing action declaration is an error, unlike a missing import grant. -/
def arrow (d : Data) (ids : Ids) (input latent : Nat) (named pos : Bool) : Option Arrow := do
  if !pos then
    return ⟨[], false, .imported latent ((d.contract latent).getD fallback) (row d.inputs latent)⟩
  let args ← (d.paths input).mapM fun i => (d.contract i).map (i, ·)
  let origins ← ids latent
  return ⟨args, !args.isEmpty && named, .emitted (returns d latent origins) (operations d latent)⟩

theorem import_eq (ids : Ids) (input latent : Nat) (named : Bool) :
    arrow d ids input latent named false = some ⟨[], false, .imported latent
      ((d.declared.lookup latent <|> d.opened.lookup latent).getD fallback) (row d.inputs latent)⟩ := by
  simp [arrow, Data.contract, List.lookup_append]

theorem imported_input {c : ConsumerProjection.Data} (ok : ConsumerProjection.check c)
    (inputs : d.inputs = c.inputs) (ids : Ids) (input latent : Nat) (named : Bool)
    (g : Grant) (xs : List Nat) (h : arrow d ids input latent named false =
      some ⟨[], false, .imported latent g xs⟩) :
    src ∈ xs ↔ ∃ s ∈ row c.starts src, ∃ r, (s,r) ∈ c.sites ∧
      ConsumerSelection.Target c.tails c.forwarded r latent := by
  rw [import_eq] at h
  cases h
  rw [inputs]
  exact ConsumerProjection.input_iff ok src latent

private theorem bindings {xs : List Nat} {args : List (Nat × Grant)}
    (h : xs.mapM (fun i => (d.contract i).map (i, ·)) = some args) :
    args.map Prod.fst = xs ∧ ∀ a ∈ args, d.contract a.1 = some a.2 := by
  induction xs generalizing args with
  | nil => simp at h; simp [h]
  | cons i xs ih =>
    rw [List.mapM_cons] at h
    cases first : d.contract i with
    | none => simp [first] at h
    | some grant =>
      cases rest : xs.mapM (fun i => (d.contract i).map (i, ·)) with
      | none => simp [first, rest] at h
      | some tail =>
        simp [first, rest] at h
        subst args
        obtain ⟨same, every⟩ := ih rest
        exact ⟨by simp [same], fun a mem => by
          rcases List.mem_cons.mp mem with rfl | later
          · exact first
          · exact every _ later⟩

/-- The same original variable can occur in an import, a computation
argument and any number of returns. Each occurrence is tested by ID.
No injectivity assumption is made on SCC representatives. -/
theorem emitted {g : Graph} {input latent : Nat} {named : Bool} {a : Arrow}
    (h : arrow d (original g d) input latent named true = some a) :
    a.arguments.map Prod.fst = d.paths input ∧
    (∀ p ∈ a.arguments, d.contract p.1 = some p.2) ∧
    a.named = (!a.arguments.isEmpty && named) ∧
    ∃ rs ops, a.result = .emitted rs ops ∧
      (∀ k, k ∈ ops ↔ k ∈ (d.visible.lookup latent).getD []) ∧
      (∀ s b ks, (s,b,ks) ∈ rs ↔ s ∈ d.tails ∧ Path g latent s ∧
        (b = true ↔ SchemeRow.Path (SchemeRow.Edge d.forwarded) s latent) ∧
        ks = if b then [] else removed d s latent) := by
  cases names : (d.paths input).mapM (fun i => (d.contract i).map (i, ·)) with
  | none => simp [arrow, names] at h
  | some args =>
    cases origins : original g d latent with
    | none => simp [arrow, names, origins] at h
    | some ids =>
      simp [arrow, names, origins] at h
      subst a
      obtain ⟨order, grants⟩ := bindings names
      refine ⟨order, grants, rfl, _, _, rfl, fun k => ?_, fun _ b ks => returns_iff origins b ks⟩
      exact ordered_iff _

/-- Index the distinct original names by representative once. Filtering
operations and taking forwarding paths still query the original vertex. -/
def fast (t : Trace) (d : Data) : Ids :=
  let read := Region.ids t d.entries
  fun i => if h : i < t.before.size then some (read ⟨i,h⟩) else none

theorem fast_eq (ok : Local.check t) (registered : Region.Registered t d.entries) :
    fast t d = original t.before d := by
  funext i
  unfold fast original
  dsimp only
  split
  · exact congrArg some (Region.compactIds_perm (Region.project_perm
      (Local.accepts ok) registered ⟨i, by assumption⟩))
  · rfl

end Yulang.UnifiedInference.SccProjection.Structural.Effects
