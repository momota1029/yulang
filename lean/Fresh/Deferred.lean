import Fresh.Chain

namespace Fresh.Deferred
open Flow Chain

abbrev State := Nat → Option Result

/-- Positive lower bounds inside one recursive group. -/
inductive Source where
  | seed (body : Term 0)
  | copy (src : Nat)
  | dot (src : Nat) (key : String)

structure Rule where
  dst : Nat
  rhs : Source

def read (lib : Library) (s : State) : Source → Option Result
  | .seed e => some (result e)
  | .copy i => s i
  | .dot i k => (s i).bind (advance lib k)

def Extends (s t : State) := ∀ i v, s i = some v → t i = some v

def Closed (lib : Library) (rs : List Rule) (s : State) :=
  ∀ r ∈ rs, ∀ v, read lib s r.rhs = some v → s r.dst = some v

def ready (lib : Library) (s : State) (r : Rule) :=
  (s r.dst).isNone && (read lib s r.rhs).isSome

def add (lib : Library) (s : State) (r : Rule) : State :=
  fun i => if i = r.dst then read lib s r.rhs else s i

private def remaining (todo : List Rule) (r : Rule) := todo.filter (fun a => a.dst != r.dst)

/-- Each success fixes one previously empty slot. Other bounds on the same
    slot are checked against the final state, including late conflicts. -/
def drain (lib : Library) (todo : List Rule) (s : State) : State :=
  match _h : todo.find? (ready lib s) with
  | none => s
  | some r => drain lib (remaining todo r) (add lib s r)
termination_by todo.length
decreasing_by
  unfold remaining
  simp_wf
  exact ⟨r, List.mem_of_find?_eq_some _h, rfl⟩

def stable (lib : Library) (rs : List Rule) := drain lib rs (fun _ => none)

private theorem read_mono {lib : Library} {s t : State} (h : Extends s t)
    {a v} (e : read lib s a = some v) : read lib t a = some v := by
  cases a with
  | seed => exact e
  | copy i => exact h i v e
  | dot i k =>
    simp only [read, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨x, hx, hv⟩ := e
    exact ⟨x, h i x hx, hv⟩

private theorem minimal (lib : Library) (rs : List Rule) (t : State) (ht : Closed lib rs t)
    (todo : List Rule) (s : State) (sub : todo ⊆ rs) (le : Extends s t) :
    Extends (drain lib todo s) t := by
  fun_induction drain with
  | case1 => exact le
  | case2 todo s r h ih =>
    unfold remaining at ih ⊢
    apply ih (fun _ mem => sub (List.mem_filter.mp mem).1)
    intro i v hv
    unfold add at hv
    split at hv
    · subst i
      exact ht r (sub (List.mem_of_find?_eq_some h)) v (read_mono le hv)
    · exact le i v hv

theorem least {lib rs t} (ht : Closed lib rs t) : Extends (stable lib rs) t :=
  minimal lib rs t ht rs _ (fun _ h => h) (by intro i v h; contradiction)

private theorem no_ready (lib : Library) (rs : List Rule) (todo : List Rule) (s : State)
    (cover : ∀ r ∈ rs, s r.dst = none → r ∈ todo) :
    ∀ r ∈ rs, ready lib (drain lib todo s) r ≠ true := by
  fun_induction drain with
  | case1 todo s h =>
    intro r mem hr
    exact List.find?_eq_none.mp h r (cover r mem (by simpa [ready] using (Bool.and_eq_true_iff.mp hr).1)) hr
  | case2 todo s r h ih =>
    unfold remaining at ih ⊢
    apply ih
    intro a mem empty
    have ok : (read lib s r.rhs).isSome = true := (Bool.and_eq_true_iff.mp (show ready lib s r = true from List.find?_some h)).2
    have ne : a.dst ≠ r.dst := by
      intro eq
      simp [add, eq] at empty
      simp [empty] at ok
    exact List.mem_filter.mpr ⟨cover a mem (by simpa [add, ne] using empty), by simp [ne]⟩

deriving instance DecidableEq for Tree

def agrees (lib : Library) (s : State) (r : Rule) : Bool :=
  match read lib s r.rhs with
  | none => true
  | some v => decide (s r.dst = some v)

def solveGroup (lib : Library) (rs : List Rule) : Option State :=
  let s := stable lib rs
  if rs.all (agrees lib s) then some s else none

private theorem stable_closed {lib rs t} (closed : Closed lib rs t) :
    Closed lib rs (stable lib rs) := by
  have le := least closed
  intro r mem v hv
  have target := closed r mem v (read_mono le hv)
  cases h : stable lib rs r.dst with
  | some w => exact (le _ _ h).symm.trans target
  | none =>
    have hn := no_ready lib rs rs (fun _ => none) (fun _ m _ => m) r mem
    change ready lib (stable lib rs) r ≠ true at hn
    simp [ready, h, hv] at hn

theorem solve_exact (lib rs s) :
    solveGroup lib rs = some s ↔ Closed lib rs s ∧ ∀ t, Closed lib rs t → Extends s t := by
  have check (u) : (List.all rs (agrees lib u)) = true ↔ Closed lib rs u := by
    rw [List.all_eq_true]
    unfold Closed
    apply forall_congr'; intro r
    apply forall_congr'; intro _
    cases h : read lib u r.rhs <;> simp [agrees, h]
  constructor
  · intro h
    simp only [solveGroup] at h
    split at h
    · rename_i hc; cases h; exact ⟨(check _).mp hc, fun _ => least⟩
    · contradiction
  · rintro ⟨closed, min⟩
    have le := least closed
    have hc := stable_closed closed
    have eq : stable lib rs = s := by
      funext i
      cases h : stable lib rs i with
      | some v => exact (le i v h).symm
      | none =>
        cases e : s i with
        | none => rfl
        | some v => rw [min _ hc i v e] at h; contradiction
    simp [solveGroup, eq, (check _).mpr closed]

theorem solvable (lib rs) :
    (∃ s, solveGroup lib rs = some s) ↔ ∃ s, Closed lib rs s := by
  constructor
  · rintro ⟨s, h⟩; exact ⟨s, ((solve_exact _ _ _).mp h).1⟩
  · rintro ⟨s, h⟩
    exact ⟨_, (solve_exact _ _ _).mpr ⟨stable_closed h, fun _ => least⟩⟩

theorem solve_order (lib : Library) {rs us : List Rule}
    (same : ∀ r, r ∈ rs ↔ r ∈ us) : solveGroup lib rs = solveGroup lib us := by
  have eq (s) : Closed lib rs s ↔ Closed lib us s := by
    simp only [Closed, same]
  have he (s) : solveGroup lib rs = some s ↔ solveGroup lib us = some s := by
    simp only [solve_exact, eq]
  cases h : solveGroup lib rs with
  | some s => exact ((he s).mp h).symm
  | none =>
    cases e : solveGroup lib us with
    | none => rfl
    | some s => rw [(he s).mpr e] at h; contradiction

/-- Induction over actual writes, including those made inside a cycle.
    A new slot has only the previously justified slots as premises. -/
theorem stable_induction (lib : Library) (rs : List Rule) (P : Nat → Result → Prop)
    (step : ∀ (s : State) (r : Rule), r ∈ rs →
      (∀ i v, s i = some v → P i v) →
      ∀ v, read lib s r.rhs = some v → P r.dst v) :
    ∀ i v, stable lib rs i = some v → P i v := by
  let Holds (s : State) := ∀ i v, s i = some v → P i v
  have inv (todo : List Rule) (s : State) (sub : todo ⊆ rs)
      (ok : ∀ i v, s i = some v → P i v) :
      Holds (drain lib todo s) := by
    fun_induction drain with
    | case1 => exact ok
    | case2 todo s r h ih =>
      unfold remaining at ih ⊢
      apply ih (fun _ mem => sub (List.mem_filter.mp mem).1)
      intro i v hv
      unfold add at hv
      split at hv
      · subst i; exact step s r (sub (List.mem_of_find?_eq_some h)) ok v hv
      · exact ok i v hv
  exact inv rs (fun _ => none) (fun _ h => h) (by intro i v h; contradiction)

end Fresh.Deferred
