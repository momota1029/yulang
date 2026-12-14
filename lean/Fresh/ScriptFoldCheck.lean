import Fresh.ScriptFold

/-! Check the directed value and row inclusions exported for
    reduce xs z f = xs.fold z f, including both stages of f. -/
namespace Fresh.Effect.ScriptRows.Fold
open Components
variable {A : Type} {n : Nat}

structure Report where
  values : Components.Graph
  rows : Components.Graph
  seed : Nat
  output : Nat
  item : Nat
  domain : Nat
  element : Nat
  result : Nat
  first : Nat
  second : Nat
  receiver : Nat
  partialResult : Nat
  finalResult : Nat

namespace Report
variable (r : Report)

/-- A repeated call contributes each of the two possible sources of
    the accumulator, but no item. A captured row is not a call. -/
def check := decide (
  r.domain ∈ reachable r.values r.seed ∧ r.domain ∈ reachable r.values r.output ∧
  r.domain ∉ reachable r.values r.item ∧
  r.element ∈ reachable r.values r.item ∧ r.element ∉ reachable r.values r.seed ∧
  r.element ∉ reachable r.values r.output ∧
  r.result ∈ reachable r.values r.seed ∧ r.result ∈ reachable r.values r.output ∧
  r.result ∉ reachable r.values r.item ∧
  r.finalResult ∈ reachable r.rows r.first ∧ r.finalResult ∈ reachable r.rows r.second ∧
  r.receiver ∉ reachable r.rows r.first ∧ r.receiver ∉ reachable r.rows r.second ∧
  r.partialResult ∉ reachable r.rows r.first ∧ r.partialResult ∉ reachable r.rows r.second)

def ClosedEdges (g : Components.Graph) (m : Nat → A → Prop) :=
  ∀ i j, (i,j) ∈ g → ∀ x, m i x → m j x

theorem send {g : Components.Graph} {m : Nat → A → Prop} (ok : ClosedEdges g m)
    {i j : Nat} (p : Components.Path g i j) {x} (h : m i x) : m j x := by
  induction p with
  | refl => exact h
  | next _ e ih => exact ok _ _ e _ ih

def valuesForced (seed output item : A → Prop) (i : Nat) (x : A) :=
  ∀ m, ClosedEdges r.values m → (seed x → m r.seed x) →
    (output x → m r.output x) → (item x → m r.item x) → m i x

theorem values_iff (seed output item : A → Prop) (i : Nat) (x : A) :
    r.valuesForced seed output item i x ↔
    (Components.Path r.values r.seed i ∧ seed x) ∨
    (Components.Path r.values r.output i ∧ output x) ∨
    (Components.Path r.values r.item i ∧ item x) := by
  constructor
  · intro all
    refine all (fun j y => (Components.Path r.values r.seed j ∧ seed y) ∨
      (Components.Path r.values r.output j ∧ output y) ∨ (Components.Path r.values r.item j ∧ item y)) ?_
      (fun h => .inl ⟨.refl,h⟩) (fun h => .inr (.inl ⟨.refl,h⟩))
      (fun h => .inr (.inr ⟨.refl,h⟩))
    rintro a b e y (⟨p,v⟩ | ⟨p,v⟩ | ⟨p,v⟩)
    · exact .inl ⟨p.next e,v⟩
    · exact .inr (.inl ⟨p.next e,v⟩)
    · exact .inr (.inr ⟨p.next e,v⟩)
  · rintro (⟨p,h⟩ | ⟨p,h⟩ | ⟨p,h⟩) m ok a b c
    · exact send ok p (a h)
    · exact send ok p (b h)
    · exact send ok p (c h)

def rowForced (outer inner : Row n) (i : Nat) (x : Mark n) :=
  ∀ m, ClosedEdges r.rows m →
    (∀ y, outer y → m r.first (admit .hidden y)) →
    (∀ y, inner y → m r.second (admit .hidden y)) →
    ∃ z, m i z ∧ release z = x

theorem row_iff (outer inner : Row n) (i : Nat) (x : Mark n) :
    r.rowForced outer inner i x ↔
    (Components.Path r.rows r.first i ∧ outer x) ∨ (Components.Path r.rows r.second i ∧ inner x) := by
  constructor
  · intro all
    let m : Nat → Row (n+1) := fun j z =>
      (Components.Path r.rows r.first j ∧ outer (release z)) ∨
      (Components.Path r.rows r.second j ∧ inner (release z))
    have flow : ClosedEdges r.rows m := by
      rintro a b e y (⟨p,v⟩ | ⟨p,v⟩)
      · exact .inl ⟨p.next e,v⟩
      · exact .inr ⟨p.next e,v⟩
    obtain ⟨z,h,rfl⟩ := all m flow (fun y hy => .inl ⟨.refl,by rwa [release_admit]⟩)
      (fun y hy => .inr ⟨.refl,by rwa [release_admit]⟩)
    exact h
  · rintro (⟨p,h⟩ | ⟨p,h⟩) m flow a b
    · exact ⟨_,send flow p (a _ h),release_admit ..⟩
    · exact ⟨_,send flow p (b _ h),release_admit ..⟩

theorem execution (ok : r.check = true)
    (seed output item result : A → Prop) (outer inner target : Row n)
    (hx : ∃ x, item x) (hz : ∃ a, seed a) (ho : ∃ a, output a) :
    let v := r.valuesForced seed output item
    let q := r.rowForced outer inner
    (∀ x, ¬ q r.receiver x ∧ ¬ q r.partialResult x) ∧
    (((∀ a, v r.result a → result a) ∧ (∀ o, q r.finalResult o → target o)) ↔
      ∀ f, Callback f (v r.element) (v r.domain) output outer inner →
        ∀ xs, (∀ x ∈ xs, item x) → ∀ a, seed a → (run f xs a).Fits target result) := by
  simp only [check,decide_eq_true_eq,reach_exact] at ok
  have h : r.valuesForced seed output item r.element = item := by
    funext x; apply propext; simp [values_iff,ok]
  have k : r.valuesForced seed output item r.domain = (fun x => seed x ∨ output x) := by
    funext x; apply propext; simp [values_iff,ok]
  dsimp only
  rw [h,k]
  constructor
  · simp [row_iff,ok]
  · simpa [values_iff,row_iff,join,ok] using
      principal item seed (fun x => seed x ∨ output x) output result outer inner target
        hx hz ho (fun _ => id)

end Report
end Fresh.Effect.ScriptRows.Fold
