import Yulang.WeakLower
import Yulang.UpperHistory

/-!
# Deciding a module's weak Display and Debug obligations

The reference uses only paths and the original caps. In particular a
lower bound arriving on another input of a join is evidence about the
join, not about this input. The algorithm reads the lower table once,
tests both roles, fixes the local domains and closes them together.

`accepted_iff` compares the two decisions. `order` compares the actual
output arrays, including unresolved ports. `publication` characterizes
every allowed tag by its original witnesses. No permutation hypothesis
is needed beyond equality of membership in the two lists.
-/
namespace Yulang.UnifiedInference.SccProjection.WeakDisplays

open Region (Lower)
open Upper (Cap Allows)
open Upper.History (get)

inductive Role where
  | display
  | debug
  deriving DecidableEq, Repr

structure Demands where
  display : List Nat
  debug : List Nat
  deriving Repr

def Demands.ids (d : Demands) := d.display ++ d.debug

def Demands.Equivalent (d e : Demands) :=
  (∀ i, i ∈ d.display ↔ i ∈ e.display) ∧ (∀ i, i ∈ d.debug ↔ i ∈ e.debug)

def Known (g : Graph) (low : Nat → Lower) (c : Array Cap) (i : Nat) :=
  match get c i with
  | some x => x ≠ Lower.empty
  | none => ∃ t, Emits g low i t

def Ready (g : Graph) (low : Nat → Lower) (c : Array Cap) (ids : List Nat) :=
  ∀ i ∈ ids, Known g low c i

/-- The priority of diagnostics does not affect the chosen domains. -/
def problem (ws : Array Mask) (c : Array Cap) (d : Demands) : Option Role :=
  let fixed := fun i => (get c i).getD (supply ws i) != Lower.empty
  if d.display.all fixed then
    if d.debug.all fixed then none else some .debug
  else some .display

def put (ws : Array Mask) (c : Array Cap) (i : Nat) : Array Cap :=
  c.modify i fun old => some (old.getD (supply ws i))

def stage (ws : Array Mask) (c : Array Cap) (ids : List Nat) :=
  ids.foldl (put ws) c

def publish (g : Graph) (ws : Array Mask) (c : Array Cap) (d : Demands) :=
  let seed := stage ws c d.ids
  (Upper.solve g (get seed)).table

def resolve (g : Graph) (low : Nat → Lower) (c : Array Cap) (d : Demands) :
    Except Role (Array Cap) :=
  let ws := lower g low
  match problem ws c d with
  | some r => .error r
  | none => .ok (publish g ws c d)

variable {g : Graph} (ok : Bounded g) (low : Nat → Lower)
    (ws : Array Mask) (c : Array Cap) (d e : Demands) (ids : List Nat)

theorem empty_iff (x : Lower) (nf : x.Normal) :
    x ≠ Lower.empty ↔ ∃ t, x.Has t := by
  constructor
  · intro diff
    apply Classical.byContradiction
    intro no
    exact diff (Lower.equal nf Lower.normal_empty fun t =>
      ⟨fun a => (no ⟨t,a⟩).elim,fun a => (Lower.has_empty t a).elim⟩)
  · rintro ⟨t,hit⟩ rfl
    exact Lower.has_empty t hit

include ok in
theorem ready_iff :
    (ids.all fun i => (get c i).getD (supply (lower g low) i) != Lower.empty) ↔
      Ready g low c ids := by
  rw [List.all_eq_true, Ready]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  cases h : get c i with
  | none => simp [Known,h,empty_iff _ (normal _ _),supply_iff ok]
  | some x => simp [Known,h]

include ok in
theorem problem_iff (reason : Option Role) :
    problem (lower g low) c d = reason ↔
      match reason with
      | some .display => ¬ Ready g low c d.display
      | some .debug => Ready g low c d.display ∧ ¬ Ready g low c d.debug
      | none => Ready g low c d.display ∧ Ready g low c d.debug := by
  classical
  simp only [problem, ready_iff ok]
  cases reason with
  | some r => cases r <;> split <;> simp_all
  | none => split <;> simp_all

theorem put_size (i : Nat) : (put ws c i).size = c.size := by simp [put]

theorem put_get (i j : Nat) :
    (put ws c i)[j]? =
      if i = j then c[j]?.map (fun x => some (x.getD (supply ws j))) else c[j]? := by
  by_cases eq : i = j <;> simp [put,Array.getElem?_modify,eq]

theorem stage_get (j : Nat) :
    (stage ws c ids)[j]? =
      if j ∈ ids then c[j]?.map (fun x => some (x.getD (supply ws j))) else c[j]? := by
  induction ids generalizing c with
  | nil => simp [stage]
  | cons i ids ih =>
    change (stage ws (put ws c i) ids)[j]? = _
    rw [ih,put_get]
    by_cases eq : i = j <;> by_cases hit : j ∈ ids <;>
      simp [eq,hit,Ne.symm,Option.map_map,Function.comp_def]

theorem stage_eq {xs ys : List Nat} (same : ∀ i, i ∈ xs ↔ i ∈ ys) :
    stage ws c xs = stage ws c ys := by
  apply Array.ext_getElem?
  intro i
  simp only [stage_get,same]

theorem order (h : d.Equivalent e) :
    resolve g low c d = resolve g low c e := by
  have test (f : Nat → Bool) (xs ys : List Nat) (same : ∀ i, i ∈ xs ↔ i ∈ ys) :
      xs.all f = ys.all f := Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true,same])
  have f : ∀ i, i ∈ d.ids ↔ i ∈ e.ids := by
    simp only [Demands.ids,List.mem_append,h.1,h.2,implies_true]
  simp only [resolve,publish,problem,test _ _ _ h.1,test _ _ _ h.2,stage_eq _ _ f]

theorem stage_slot {j : Nat} (hj : j < c.size) :
    get (stage ws c ids) j =
      if j ∈ ids then some ((get c j).getD (supply ws j)) else get c j := by
  by_cases h : j ∈ ids <;> simp [Upper.History.get,stage_get,hj,h]

/-- At a receiving position with no old cap, the joint lower bound is
the available domain. An explicit bound always takes precedence. -/
def Restriction (g : Graph) (low : Nat → Lower) (c : Array Cap) (ids : List Nat)
    (i : Nat) (t : Option Lower.Tag) :=
  Allows (get c i) t ∧
  (i ∈ ids → get c i = none → ∃ tag, t = some tag ∧ Emits g low i tag)

include ok in
theorem local_iff {i : Nat} (hi : i < c.size) (t : Option Lower.Tag) :
    Allows (get (stage (lower g low) c ids) i) t ↔ Restriction g low c ids i t := by
  rw [stage_slot _ _ _ hi,Restriction]
  split <;> rename_i used
  · cases hold : get c i <;> cases t <;> simp [Allows,used,supply_iff ok]
  · simp [used]

include ok in
theorem accepted_iff :
    (∃ a, resolve g low c d = .ok a) ↔ Ready g low c d.ids := by
  have split : Ready g low c d.ids ↔ Ready g low c d.display ∧ Ready g low c d.debug := by
    simp [Demands.ids,Ready,or_imp,forall_and]
  rw [split]
  refine Iff.trans (b := problem (lower g low) c d = none) ?_ (problem_iff ok low c d none)
  simp only [resolve]
  cases problem (lower g low) c d <;> simp

include ok in
theorem publication (sz : c.size = g.size) {a : Array Cap}
    (yes : resolve g low c d = .ok a) (j : Nat) (t : Option Lower.Tag) :
    Allows (get a j) t ↔
      ∀ i, i < g.size → Path g i j → Restriction g low c d.ids i t := by
  simp only [resolve] at yes
  split at yes <;> cases yes
  exact (Upper.solve_iff ok (get (stage (lower g low) c d.ids)) j t).trans
    (forall_congr' fun i => forall_congr' fun hi => forall_congr' fun _ =>
      local_iff ok low c d.ids (by simpa [sz] using hi) t)

/-- The new restrictions cannot turn a consistent producer into an
inconsistent one. This implication works both ways, without saturating
a second time or assuming that scalar intervals are singletons. -/
def Compatible (g : Graph) (low : Nat → Lower) (c : Array Cap) :=
  ∀ i, i < g.size → ∀ t, Emits g low i t → Allows (get c i) (some t)

include ok in
theorem consistent_iff (sz : c.size = g.size) {a : Array Cap}
    (yes : resolve g low c d = .ok a) :
    (∀ j, j < g.size → ∀ t, (low j).Has t → Allows (get a j) (some t)) ↔
      Compatible g low c := by
  constructor
  · rintro h i hi t ⟨j,hj,p,mem⟩
    exact ((publication ok low c d sz yes j (some t)).mp
      (h j hj t mem) i hi p).1
  · intro h j hj t mem
    apply (publication ok low c d sz yes j (some t)).mpr
    intro i hi p
    have witness : Emits g low i t := ⟨j,hj,p,mem⟩
    exact ⟨h i hi t witness,fun _ _ => ⟨t,rfl,witness⟩⟩

end Yulang.UnifiedInference.SccProjection.WeakDisplays
