import Fresh.EffectRecClosed

/-! Every derived head has a witness in every model, even inside
    a cycle. This is needed to justify visibility of a whole tag. -/
namespace Fresh.Effect.Branch.Regular
variable {N A : Type} [DecidableEq N] [DecidableEq A] {rs : System N A}

def Cert (s : Rows N A) (i : N) (h : Head N A) :=
  (∃ x, Den s h x) ∧ ∀ x, Den s h x → s i x

theorem certified {s : Rows N A} (ok : Model rs s) {i h} (m : (i,h) ∈ solve rs) :
    Cert s i h := by
  apply induction (p := Cert s) _ m
  intro r mem
  have f := ok _ mem
  cases r with
  | emit i e =>
    cases e with
    | atom => exact ⟨⟨_,.atom _⟩,f⟩
    | bit => exact ⟨⟨_,.bit _⟩,f⟩
    | edge t j =>
      rintro h ⟨⟨x,d⟩,g⟩
      exact ⟨⟨_,.edge t (g x d)⟩,f⟩
  | flow =>
    rintro h ⟨ex,g⟩ yes
    exact ⟨ex,fun x d => f x (g x d) (by rw [d.name,d.bool]; exact yes)⟩
  | pop =>
    rintro k h ⟨_,u⟩ ⟨ex,v⟩
    exact ⟨ex,fun x d => f x (u _ (.edge _ (v x d)))⟩
  | visible =>
    rintro h l ⟨ex,u⟩ ⟨⟨y,d⟩,v⟩ eq
    exact ⟨ex,fun x b => f x y (u x b) (v y d) (by rw [d.name,b.name,eq])⟩

theorem least {s : Rows N A} (ok : Model rs s) {i x} (p : Path (solve rs) i x) : s i x := by
  induction p with
  | atom m => exact (certified ok m).2 _ (.atom _)
  | bit m => exact (certified ok m).2 _ (.bit _)
  | edge m _ ih => exact (certified ok m).2 _ (.edge _ ih)

theorem forced (rs : System N A) (i x) :
    Path (solve rs) i x ↔ ∀ s, Model rs s → s i x :=
  ⟨fun p _ ok => least ok p,fun h => h _ (solved rs)⟩

theorem productive {i h} (m : (i,h) ∈ solve rs) : ∃ x, Den (Path (solve rs)) h x :=
  (certified (solved rs) m).1

def accepts (g : Table N A) (i : N) : Data A → Bool
  | .int a => decide ((i,.atom a) ∈ g)
  | .bit b => decide ((i,.bit b) ∈ g)
  | .tag t x => g.any fun
    | (j,.edge u k) => decide (i = j ∧ t = u) && accepts g k x
    | _ => false

theorem accepts_exact (g : Table N A) (i x) :
    accepts g i x = true ↔ Path g i x := by
  induction x generalizing i with
  | int | bit =>
    rw [accepts,decide_eq_true_eq]
    constructor <;> intro m
    all_goals first | exact .atom m | exact .bit m | cases m; assumption
  | tag t x ih =>
    rw [accepts,List.any_eq_true]
    constructor
    · rintro ⟨⟨j,h⟩,b,e⟩
      cases h with
      | edge =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at e
        obtain ⟨⟨rfl,rfl⟩,q⟩ := e
        exact .edge b ((ih _).mp q)
      | _ => contradiction
    · intro m
      cases m with
      | edge b q => exact ⟨_,b,by simp [(ih _).mpr q]⟩

end Fresh.Effect.Branch.Regular
