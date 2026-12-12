import Fresh.EffectRecFields

/-! A case contributes the two lower bounds done(int) and next(self)
    to the same slot. Both arms participate even for a literal scrutinee. -/
namespace Fresh.Effect.Branch.Regular.Chain

def body : Term 1 :=
  .casesOf (.lit (.bit true))
    (.cons (.bit true) (.tagged "done" (.lit (.int 0))) none
      (.cons (.bit false) (.tagged "next" (.var 1)) none .nil))

def entry : Definition 1 := ⟨0,{vars := [.var 0]},body⟩
def defs : Block 1 := [entry]

def value : Nat → Point
  | 0 => .tag "done" (.int ())
  | k + 1 => .tag "next" (value k)

theorem generated (s) : Block.Closed simple defs s ↔
    s 0 (value 0) ∧ ∀ x, s 0 x → s 0 (.tag "next" x) := by
  have fit : simple.Fits entry.plan s := by
    apply (fits_all ..).mpr
    intro θ _
    exact (fits_finite ..).mpr rfl
  rw [Block.Closed,defs,List.forall_mem_singleton]
  change (_ ∧ ∀ x, Form.read s
    (.plus (.tagged "done" (.plus (.atom ()) .zero))
      (.plus (.tagged "next" (.var 0)) .zero)) x → s 0 x) ↔ _
  constructor
  · intro h
    exact ⟨h.2 _ (.inl ⟨_,rfl,.inl rfl⟩),fun x m => h.2 _ (.inr (.inl ⟨x,rfl,m⟩))⟩
  · rintro ⟨base,next⟩
    refine ⟨fit,?_⟩
    rintro x (⟨_,rfl,h⟩|⟨_,rfl,m⟩|h)
    · rcases h with h|h
      · rw [Form.read] at h; rw [h]; exact base
      · contradiction
    · exact next _ m
    · contradiction

def language : Env Unit := fun i x => i = 0 ∧ ∃ k, x = value k

theorem closed : Block.Closed simple defs language := by
  apply (generated _).mpr
  refine ⟨⟨rfl,0,rfl⟩,?_⟩
  rintro x ⟨_,k,rfl⟩
  exact ⟨rfl,k+1,rfl⟩

theorem all_depths {s} (valid : Block.Closed simple defs s) (k) : s 0 (value k) := by
  obtain ⟨base,next⟩ := (generated _).mp valid
  induction k with
  | zero => exact base
  | succ _ ih => exact next _ ih

theorem inferred : ∃ g, Block.analyze simple defs 0 = some g ∧
    ∀ x, accepts g (.var 0) x = true ↔ ∃ k, x = value k := by
  have valid := (Block.generated ..).mpr closed
  have ok := complete valid (.var 0)
  refine ⟨_,ok,fun x => ?_⟩
  rw [Regular.principal ok]
  constructor
  · exact fun h => (h _ valid).2
  · rintro ⟨k,rfl⟩ s h
    exact all_depths ((Block.generated ..).mp h) k

end Fresh.Effect.Branch.Regular.Chain
