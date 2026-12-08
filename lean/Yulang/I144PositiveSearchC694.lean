import Yulang.I144PositivePoolC694

namespace Yulang.I144.C694

/-! Credit counts entered candidate branches. Passing a produced certificate
to a continuation costs nothing; a failed continuation does not restore credit. -/
structure Search (α : Type) where
  run {β : Type} : (α → Nat → Nat × Option β) → Nat → Nat × Option β
  decreases {β : Type} (k : α → Nat → Nat × Option β)
      (limited : ∀ a c, (k a c).1 ≤ c) (credit : Nat) :
      (run k credit).1 ≤ credit

namespace Search

def lift (a : Option α) : Search α :=
  ⟨fun k c => match a with | none => (c,none) | some p => k p c,
   fun _ lim c => by cases a with
     | none => exact Nat.le_refl c
     | some x => exact lim x c⟩

def pure (a : α) : Search α := lift (some a)

def bind (x : Search α) (y : α → Search β) : Search β :=
  ⟨fun k => x.run (fun a c => (y a).run k c),
   fun k lim c => x.decreases _ (fun a j => (y a).decreases k lim j) c⟩

instance : Monad Search where
  pure := pure
  bind := bind

def traverse (k : α → Nat → Nat × Option β) : List α → Nat → Nat × Option β
  | [],c => (c,none)
  | _::_,0 => (0,none)
  | a::as,c+1 =>
    let out := k a c
    match out.2 with
    | some _ => out
    | none => traverse k as out.1

theorem traverse_decreases (k : α → Nat → Nat × Option β)
    (lim : ∀ a c, (k a c).1 ≤ c) (xs : List α) (c : Nat) :
    (traverse k xs c).1 ≤ c := by
  induction xs generalizing c with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    cases c with
    | zero => exact Nat.le_refl _
    | succ c =>
      have step := Nat.le_trans (lim a c) (Nat.le_succ c)
      cases e : (k a c).2 with
      | none =>
        rw [traverse,e]
        exact Nat.le_trans (ih _) step
      | some b =>
        simpa only [traverse,e] using step

def choose (xs : List α) : Search α :=
  ⟨fun k c => traverse k xs c,fun k lim c => traverse_decreases k lim xs c⟩

def assignments (pool : List α) : (m : Nat) → Search (Fin m → α)
  | 0 => pure Fin.elim0
  | m+1 => do
    let a ← choose pool
    let as ← assignments pool m
    return Fin.cases a as

def first (x : Search α) (c : Nat) : Nat × Option α :=
  x.run (fun a f => (f,some a)) c

theorem first_decreases (x : Search α) (c : Nat) : (first x c).1 ≤ c :=
  x.decreases _ (fun _ _ => Nat.le_refl _) _

def Sound (search : Search α) (p : α → Prop) : Prop :=
  ∀ {β : Type} (k : α → Nat → Nat × Option β) (c : Nat) (b : β),
    (search.run k c).2 = some b → ∃ x c', p x ∧ (k x c').2 = some b

theorem traverse_sound (k : α → Nat → Nat × Option β) (xs : List α)
    (c : Nat) (b : β) (h : (traverse k xs c).2 = some b) :
    ∃ a f, a ∈ xs ∧ (k a f).2 = some b := by
  induction xs generalizing c with
  | nil => simp [traverse] at h
  | cons a xs ih =>
    cases c with
    | zero => simp [traverse] at h
    | succ f =>
      cases e : (k a f).2 with
      | none =>
        obtain ⟨y,g,hy,hg⟩ := ih _ (by simpa [traverse,e] using h)
        exact ⟨y,g,List.mem_cons_of_mem _ hy,hg⟩
      | some v => exact ⟨a,f,by simp,by simpa only [traverse,e] using h⟩

theorem choose_sound (xs : List α) : (choose xs).Sound (· ∈ xs) :=
  fun k c b h => traverse_sound k xs c b h

theorem bind_sound (search : Search α) (step : α → Search β)
    (p : α → Prop) (q : β → Prop) (sound : search.Sound p)
    (yes : ∀ a, p a → (step a).Sound q) :
    (bind search step).Sound q := by
  intro ρ k c v h
  obtain ⟨a,f,ha,ran⟩ := sound (fun a f => (step a).run k f) c v h
  exact yes a ha k f v ran

theorem pure_sound (a : α) {p : α → Prop} (h : p a) : (pure a).Sound p :=
  fun _k c _ result => ⟨a,c,h,result⟩

theorem assignments_sound (pool : List α) (m : Nat) :
    (assignments pool m).Sound fun f => ∀ i, f i ∈ pool := by
  induction m with
  | zero => exact pure_sound _ fun i => Fin.elim0 i
  | succ m ih =>
    exact bind_sound _ _ _ _ (choose_sound pool) fun a ha =>
      bind_sound _ _ _ _ ih fun as hs =>
        pure_sound _ fun i => Fin.cases ha hs i

theorem first_sound (x : Search α) (p : α → Prop) (h : x.Sound p) (c : Nat)
    (a : α) (out : (first x c).2 = some a) : p a := by
  obtain ⟨v,_,hv,heq⟩ := h (fun v f => (f,some v)) c a out
  exact (Option.some.inj heq) ▸ hv

theorem assignments_first_is_enumerated (pool : List α) (m c : Nat) (f : Fin m → α)
    (found : (first (assignments pool m) c).2 = some f) :
    f ∈ enumerate pool m :=
  (in_enumerate pool m f).mpr (first_sound _ _ (assignments_sound pool m) c f found)

end Search
end Yulang.I144.C694
