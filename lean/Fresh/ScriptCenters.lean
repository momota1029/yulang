import Fresh.UnionReach

/-! §6.5. A transfer, including any arm of a handler, preserves a fixed
    list parameter. A new list builder may receive its first demand in
    either direction. Traverse all connected components in one pass. -/
namespace Fresh.ScriptCenters
open Components Interval.UnionFlow

variable {α : Type} [DecidableEq α]
abbrev Pins (α : Type) := List (Nat × α)
abbrev Map (α : Type) := Nat → Option α

def Fits (g : Graph) (pins : Pins α) (r : Map α) : Prop :=
  (∀ i a, (i,a) ∈ pins → r i = some a) ∧ ∀ i j, (i,j) ∈ g → r i = r j

def Valid (g : Graph) (seen todo : Pins α) (r : Map α) :=
  Fits g (seen ++ todo) r

def Ready (g : Graph) (seen todo : Pins α) :=
  (∀ i a, (i,a) ∈ seen → seen.lookup i = some a) ∧
  ∀ i a, (i,a) ∈ seen → ∀ j, (i,j) ∈ g → (j,a) ∈ seen ++ todo

def expand (g : Graph) (i : Nat) (a : α) : Pins α :=
  (next g i).map fun j => (j,a)

omit [DecidableEq α] in
theorem expands (g : Graph) (i j : Nat) (a b : α) :
    (j,b) ∈ expand g i a ↔ (i,j) ∈ g ∧ b = a := by
  simp [expand,mem_next]
  exact ⟨fun ⟨_,e,rfl,h⟩ => ⟨e,h.symm⟩,fun ⟨e,h⟩ => ⟨_,e,rfl,h.symm⟩⟩

structure Scan (α : Type) where
  result : Option (Pins α)
  pops : Nat

def Scan.bump (s : Scan α) := {s with pops := s.pops + 1}

def solve (g : Graph) (seen : Pins α) : Pins α → Scan α
  | [] => ⟨some seen,0⟩
  | (i,a)::more =>
    if _m : i ∈ seen.map Prod.fst then
      if (i,a) ∈ seen then (solve g seen more).bump else ⟨none,1⟩
    else (solve g ((i,a)::seen) (expand g i a ++ more)).bump
termination_by todo => todo.length + (remaining g (seen.map Prod.fst)).length
decreasing_by
  · simp
  · have := spend g (seen.map Prod.fst) i _m
    simp only [List.length_append,List.length_cons,List.map_cons,expand,List.length_map]
    omega

omit [DecidableEq α] in
theorem last (g : Graph) (seen : Pins α) (ready : Ready g seen [])
    (symm : ∀ i j, (i,j) ∈ g → (j,i) ∈ g) : Fits g seen (fun i => seen.lookup i) := by
  have step : ∀ i j, (i,j) ∈ g → ∀ a, seen.lookup i = some a → seen.lookup j = some a := by
    intro i j e a found
    have mem : (i,a) ∈ seen := by
      obtain ⟨l,h,eq,_⟩ := List.lookup_eq_some_iff.mp found
      rw [eq]; simp
    exact ready.1 _ _ (by simpa using ready.2 i a mem j e)
  refine ⟨ready.1,?_⟩
  intro i j e
  change seen.lookup i = seen.lookup j
  cases h : seen.lookup i with
  | some a => exact (step i j e a h).symm
  | none =>
    cases f : seen.lookup j with
    | none => rfl
    | some a => rw [step j i (symm i j e) a f] at h; contradiction

theorem sound (g : Graph) (seen todo : Pins α)
    (symm : ∀ i j, (i,j) ∈ g → (j,i) ∈ g) (ready : Ready g seen todo)
    {out} (ok : (solve g seen todo).result = some out) : Valid g seen todo (fun i => out.lookup i) := by
  fun_induction solve with
  | case1 =>
    cases ok
    simpa [Valid] using last g _ ready symm
  | case2 =>
    rename_i seen i a more m old ih
    obtain ⟨fits,cl⟩ := ih (by
      refine ⟨ready.1,?_⟩
      intro x b h y e
      rcases List.mem_append.mp (ready.2 x b h y e) with kept | later
      · exact List.mem_append_left _ kept
      rcases List.mem_cons.mp later with eq | rest
      · exact List.mem_append_left _ (eq.symm ▸ old)
      · exact List.mem_append_right _ rest) ok
    refine ⟨?_,cl⟩
    intro x b h
    apply fits
    simp only [List.mem_append,List.mem_cons] at *
    exact h.elim Or.inl fun t => t.elim (fun eq => .inl (eq.symm ▸ old)) Or.inr
  | case3 => contradiction
  | case4 =>
    rename_i seen i a more fresh ih
    obtain ⟨fits,cl⟩ := ih (by
      constructor
      · intro x b h
        rcases List.mem_cons.mp h with eq | old
        · cases eq; rw [List.lookup_cons,show (i == i) = true from Nat.beq_refl _]
        have ne : x ≠ i := by
          rintro rfl
          exact fresh (List.mem_map.mpr ⟨_,old,rfl⟩)
        rw [List.lookup_cons]
        cases h : x == i
        · exact ready.1 x b old
        · exact False.elim (ne (Nat.eq_of_beq_eq_true h))
      · intro x b h y e
        rcases List.mem_cons.mp h with eq | old
        · cases eq
          exact List.mem_append_right _ (List.mem_append_left _ ((expands ..).mpr ⟨e,rfl⟩))
        rcases List.mem_append.mp (ready.2 x b old y e) with kept | later
        · exact List.mem_append_left _ (.tail _ kept)
        rcases List.mem_cons.mp later with eq | rest
        · exact List.mem_append_left _ (List.mem_cons.mpr (.inl eq))
        · exact List.mem_append_right _ (List.mem_append_right _ rest)) ok
    refine ⟨?_,cl⟩
    intro x b h
    apply fits
    simp only [List.mem_append,List.mem_cons] at h ⊢
    exact h.elim (fun old => .inl (.inr old))
      (fun t => t.elim (fun eq => .inl (.inl eq)) fun rest => .inr (.inr rest))

theorem least (g : Graph) (seen todo : Pins α) (r : Map α) (v : Valid g seen todo r) :
    ∃ out, (solve g seen todo).result = some out ∧ ∀ i a, (i,a) ∈ out → r i = some a := by
  fun_induction solve with
  | case1 => exact ⟨_,rfl,fun i a m => v.1 i a (List.mem_append_left _ m)⟩
  | case2 =>
    rename_i seen i a more m old ih
    apply ih
    exact ⟨fun x b h => v.1 x b ((List.mem_append.mp h).elim
      (List.mem_append_left _) (fun k => List.mem_append_right _ (.tail _ k))),v.2⟩
  | case3 =>
    rename_i seen i a more m bad
    obtain ⟨⟨x,b⟩,old,eq⟩ := List.mem_map.mp m
    change x = i at eq
    subst x
    have same := (v.1 i b (List.mem_append_left _ old)).symm.trans
      (v.1 i a (List.mem_append_right _ (.head _)))
    exact False.elim (bad ((Option.some.inj same) ▸ old))
  | case4 =>
    rename_i seen i a more fresh ih
    apply ih
    refine ⟨?_,v.2⟩
    have pin := v.1 i a (List.mem_append_right _ (.head _))
    intro x b h
    simp only [List.mem_append,List.mem_cons] at h
    rcases h with (eq | old) | (e | rest)
    · cases eq; exact pin
    · exact v.1 x b (List.mem_append_left _ old)
    · obtain ⟨edge,rfl⟩ := (expands ..).mp e
      exact (v.2 i x edge).symm.trans pin
    · exact v.1 x b (List.mem_append_right _ (.tail _ rest))

def both (g : Graph) := g ++ g.map (fun e => (e.2,e.1))

theorem complete (g : Graph) (pins : Pins α) :
    (solve (both g) [] pins).result.isSome = true ↔ ∃ r, Fits g pins r := by
  have pair : ∀ i j, (i,j) ∈ both g ↔ (i,j) ∈ g ∨ (j,i) ∈ g := by
    intro i j
    simp [both,List.mem_map]
    apply or_congr_right
    constructor
    · rintro ⟨a,b,m,rfl,rfl⟩; exact m
    · intro m; exact ⟨j,i,m,rfl,rfl⟩
  constructor
  · intro ok
    obtain ⟨out,h⟩ := Option.isSome_iff_exists.mp ok
    have symm : ∀ i j, (i,j) ∈ both g → (j,i) ∈ both g := by
      intro i j; rw [pair,pair]; exact Or.symm
    obtain ⟨fits,cl⟩ := sound _ _ _ symm (by simp [Ready]) h
    exact ⟨_,fits,fun i j e => cl i j ((pair ..).mpr (.inl e))⟩
  · rintro ⟨r,fits,cl⟩
    obtain ⟨out,h,_⟩ := least (both g) [] pins r ⟨fits,fun i j e =>
      ((pair ..).mp e).elim (cl i j) (fun k => (cl j i k).symm)⟩
    simp [h]

theorem amortized (g : Graph) (seen todo : Pins α) :
    (solve g seen todo).pops ≤ todo.length + (remaining g (seen.map Prod.fst)).length := by
  fun_induction solve with
  | case1 => simp
  | case2 => simp only [Scan.bump,List.length_cons]; omega
  | case3 => simp; omega
  | case4 =>
    rename_i seen i a more fresh ih
    have := spend g (seen.map Prod.fst) i fresh
    simp only [Scan.bump,List.map_cons,List.length_cons,List.length_append,expand,List.length_map] at ih ⊢
    omega

theorem bound (g : Graph) (pins : Pins α) :
    (solve (both g) [] pins).pops ≤ pins.length + 2 * g.length := by
  apply Nat.le_trans (amortized ..)
  have h : (remaining (both g) (List.map Prod.fst ([] : Pins α))).length ≤ (both g).length :=
    List.length_filter_le ..
  simp only [both,List.length_append,List.length_map] at h ⊢
  omega

end Fresh.ScriptCenters
