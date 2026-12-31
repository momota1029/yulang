import Yulang.DispatchChain

/-!
# Partial evaluation of propagation at a scheme boundary

Each edge passes an OR of facts. A port can therefore carry an OR of
formal names instead. Different applications interpret those names by
different words. A closed body table further absorbs incoming bits even
when those bits would otherwise travel through a cycle.
-/
namespace Yulang.UnifiedInference.SymbolicOpening

open SccProjection
open Packed (Word read solve)
open DispatchChain (Parcel atTarget transmit)

variable {g : Graph} {n : Nat}

def close (g : Graph) (s : Nat → BitVec n) (i : Nat) :=
  read (solve g s).table i

/-- Repeated indices and exclusions are meaningful. -/
def eval (names : BitVec n) : Parcel → Word
  | [] => 0
  | (j,w) :: xs => if names.getLsbD j then w ||| eval names xs else eval names xs

theorem bit (names : BitVec n) (xs : Parcel) (k : Nat) :
    (eval names xs).getLsbD k ↔
      ∃ x ∈ xs, names.getLsbD x.1 ∧ x.2.getLsbD k := by
  induction xs with
  | nil => simp [eval]
  | cons h xs ih =>
    rcases h with ⟨j,w⟩
    cases e : names.getLsbD j <;> simp [eval,e,ih]

/-- Commuting square for *any* width of symbolic word. -/
theorem commute (ok : Bounded g) (names : Nat → BitVec n) (xs : Parcel) (i : Nat) :
    eval (close g names i) xs = close g (fun j => eval (names j) xs) i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  apply Bool.eq_iff_iff.mpr
  simp only [bit, close, Packed.solve_iff ok, Packed.Has]
  constructor
  · rintro ⟨x,hx,⟨j,hj,b,p⟩,on⟩
    exact ⟨j,hj,⟨x,hx,b,on⟩,p⟩
  · rintro ⟨j,hj,⟨x,hx,b,on⟩,p⟩
    exact ⟨x,hx,⟨j,hj,b,p⟩,on⟩

def Closed (g : Graph) (body : Nat → Word) : Prop :=
  ∀ j, j < g.size → ∀ i, Path g j i → ∀ k,
    (body j).getLsbD k → (body i).getLsbD k

theorem closed (ok : Bounded g) (seed : Nat → Word) : Closed g (close g seed) := by
  intro j _ i path k hit
  simp only [close, Packed.solve_iff ok] at hit ⊢
  obtain ⟨s,hs,b,p⟩ := hit
  exact ⟨s,hs,b,p.trans path⟩

variable {body : Nat → Word}

theorem absorb (ok : Bounded g) (prior : Closed g body) (seed : Nat → Word) (i : Nat) :
    body i ||| close g (fun j => body j ||| seed j) i =
      body i ||| close g seed i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.getLsbD_or, Bool.or_eq_true, close, Packed.solve_iff ok, Packed.Has]
  constructor
  · rintro (b | ⟨j,hj,(b|b),p⟩)
    · exact .inl b
    · exact .inl (prior j hj i p k b)
    · exact .inr ⟨j,hj,b,p⟩
  · rintro (b|⟨j,hj,b,p⟩)
    · exact .inl b
    · exact .inr ⟨j,hj,.inr b,p⟩

def residual (body : Nat → Word) (xs : Parcel) : Parcel :=
  xs.filter fun (j,w) => body j ||| w != body j

theorem local_eq (body : Nat → Word) (xs : Parcel) (i : Nat) :
    body i ||| atTarget i (residual body xs) = body i ||| atTarget i xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,w⟩ := x
    by_cases e : body j ||| w = body j
    · by_cases atI : j = i
      · subst j
        simp [residual, e, atTarget, ← BitVec.or_assoc] at ih ⊢
        exact ih
      · simpa [residual,e,atTarget,atI] using ih
    · by_cases atI : j = i
      · subst j
        simp [residual,e,atTarget] at ih ⊢
        rw [← BitVec.or_assoc, BitVec.or_comm (body i) w, BitVec.or_assoc, ih,
          ← BitVec.or_assoc, BitVec.or_comm w, BitVec.or_assoc]
      · simpa [residual,e,atTarget,atI] using ih

def answer (g : Graph) (body : Nat → Word) (xs : Parcel) (i : Nat) :=
  body i ||| close g (fun j => atTarget j xs) i

theorem residual_exact (ok : Bounded g) (prior : Closed g body) (xs : Parcel) :
    answer g body (residual body xs) = answer g body xs := by
  funext i
  unfold answer
  rw [← absorb ok prior, ← absorb ok prior (fun j => atTarget j xs)]
  simp only [local_eq]

def Fits (names : Nat → BitVec n) (live xs : Parcel) :=
  ∀ i, eval (names i) live = atTarget i xs

/-- Only ports actually received must have distinct columns. A caller may
    repeat a port and a later caller may use just a subset of the columns. -/
theorem assigned {names : Nat → BitVec n} (column : Nat → Nat) (xs : Parcel)
    (ok : ∀ x ∈ xs, ∀ i, (names i).getLsbD (column x.1) = decide (x.1 = i)) :
    Fits names (xs.map fun x => (column x.1,x.2)) xs := by
  intro i
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,w⟩ := x
    have h := ok (j,w) (by simp) i
    have r := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, eval, atTarget, h, r, decide_eq_true_eq]

/-- Caching the selected base alone would not be a congruence for OR. -/
theorem loss :
    PackedDispatch.lookup 0 = PackedDispatch.lookup 2 ∧
    PackedDispatch.lookup (0 ||| 1) ≠ PackedDispatch.lookup (2 ||| 1) := by
  decide +kernel

theorem symbolic (ok : Bounded g) (prior : Closed g body) {names : Nat → BitVec n}
    {live xs : Parcel} (fits : Fits names live (residual body xs)) :
    (fun i => body i ||| eval (close g names i) live) = answer g body xs := by
  rw [← residual_exact ok prior xs]
  funext i
  unfold Fits at fits
  simp only [commute ok, fits, answer]

theorem no_input (ok : Bounded g) (prior : Closed g body)
    {xs : Parcel} (none : residual body xs = []) : answer g body xs = body := by
  rw [← residual_exact ok prior xs, none]
  funext i
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  apply Bool.eq_iff_iff.mpr
  simp [answer, close, Packed.solve_iff ok, Packed.Has, atTarget]

theorem forward (ok : Bounded g) (prior : Closed g body) {names : Nat → BitVec n}
    {live xs : Parcel} (fits : Fits names live (residual body xs)) (links : DispatchTransport.Links) :
    transmit links (fun i => body i ||| eval (close g names i) live) =
      transmit links (answer g body xs) := by
  rw [symbolic ok prior fits]


/-- Read an array of actual arguments, selecting only the named columns.
    Every slot occurs at most once in this parcel. -/
def slots (n : Nat) (xs : Parcel) : Parcel :=
  (List.range n).map fun k => (k, read (DispatchChain.receive n xs []) k)

theorem target_bit (xs : Parcel) (j k : Nat) :
    (atTarget j xs).getLsbD k ↔ ∃ x ∈ xs, x.1 = j ∧ x.2.getLsbD k := by
  induction xs with
  | nil => simp [atTarget]
  | cons x xs ih =>
    obtain ⟨i,w⟩ := x
    by_cases e : i = j <;> simp [atTarget, e, ih]

theorem slot_eq (mask : BitVec n) (xs : Parcel) :
    eval mask (slots n xs) = eval mask xs := by
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  apply Bool.eq_iff_iff.mpr
  rw [bit, bit]
  constructor
  · rintro ⟨x,hx,on,b⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    simp [DispatchChain.receive_at (List.mem_range.mp hj), atTarget] at b
    obtain ⟨a,ha,e,d⟩ := (target_bit ..).mp b
    exact ⟨a,ha,e.symm ▸ on,d⟩
  · rintro ⟨x,hx,on,b⟩
    have h : x.1 < n := by
      apply Decidable.byContradiction
      intro h
      simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt h)] at on
    refine ⟨(x.1, read (DispatchChain.receive n xs []) x.1),
      List.mem_map.mpr ⟨x.1,List.mem_range.mpr h,rfl⟩,on,?_⟩
    simp [DispatchChain.receive_at h, atTarget]
    exact (target_bit ..).mpr ⟨x,hx,rfl,b⟩

/-- The compact array implements the same answer for every read, including
    when several direct and transferred inputs refer to the same slot. -/
theorem compiled (ok : Bounded g) (prior : Closed g body) (xs : Parcel)
    (names : Nat → BitVec n) (column : Nat → Nat)
    (labels : ∀ x ∈ residual body xs, ∀ i,
       (names i).getLsbD (column x.1) = decide (x.1 = i)) :
    let live := (residual body xs).map fun x => (column x.1,x.2)
    (fun i => body i ||| eval (close g names i) (slots n live)) = answer g body xs := by
  simp only [slot_eq]
  exact symbolic ok prior (assigned column _ labels)
end Yulang.UnifiedInference.SymbolicOpening
