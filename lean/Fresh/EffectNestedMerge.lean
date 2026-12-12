import Fresh.EffectNestedCycle

/-! Separate the label check from the common demand on every payload.
    The input may refer to arbitrary recursive row variables. -/
namespace Fresh.Effect.Branch.Regular.Nested
variable {n k : Nat} {S : Type}

def Handles (s : Env (Ref k)) (le : Order k) (t : String) (d : Open.Ty) (c : Ref k) :=
  ∀ x, (lower int d).read s x → ∃ y, x = .tag t y ∧ Below le c y

theorem one_exact (t d) (s) (m : Graph n S) (v : Ref k → S) (c : Ref k) :
    let p := Open.one (n := n) t (.var 0) d
    (Fits s (order m v) p ∧ Receives s (order m v) (out k p) c) ↔
      Handles s (order m v) t d c := by
  let f : Form (Ref k) := lower int d
  let p := Open.one (n := n) t (.var 0) d
  have test : Fits s (order m v) p ↔ ∀ x, ¬ (f.miss (.tag t .bind)).read s x := by
    change (∀ a ∈ [Open.Test.boolean (.fixed booleans),.closed (.miss (.tag t .bind) d)],
      Check s (order m v) a) ↔ _
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    apply and_iff_right
    change ∀ x, x = Data.bit true ∨ x = Data.bit false ∨ False → Below (order m v) bool x
    rintro x (rfl|rfl|h)
    · exact Yulang.RegularValueTypes.node_subtype_refl _
    · exact Yulang.RegularValueTypes.node_subtype_refl _
    · contradiction
  have result (x) : (out k p).read s x ↔ f.read s (.tag t x) := by
    change Form.read s (.plus (.strip t (.visible f f)) .zero) x ↔ _
    exact ⟨fun h => h.elim (fun b => b.1) False.elim,fun h => .inl ⟨h,_,h,rfl⟩⟩
  change (Fits _ _ p ∧ _) ↔ _
  rw [test]
  constructor
  · rintro ⟨cover,req⟩ x h
    have ok : (Pat.tag t .bind).pick x ≠ none :=
      fun eq => cover x ((Form.miss_exact ..).mpr ⟨h,eq⟩)
    cases x with
    | tag u y =>
      by_cases same : t = u
      · subst u
        exact ⟨y,rfl,req _ ((result y).mpr h)⟩
      · simp [Pat.pick,same] at ok
    | _ => contradiction
  · intro h
    constructor
    · intro x miss
      obtain ⟨a,b⟩ := (Form.miss_exact ..).mp miss
      obtain ⟨_,rfl,_⟩ := h x a
      simp [Pat.pick] at b
    · intro y a
      obtain ⟨_,eq,b⟩ := h _ ((result y).mp a)
      cases eq
      exact b

theorem catch_exact (z : Zone n) (mask t d r s) (m : Graph n S) (v : Ref k → S) (c : Ref k) :
    let p := Open.catchPlan z mask .nil (Open.returnId t) {} ⟨d,r⟩
    (Fits s (order m v) p ∧ Receives s (order m v) (out k p) c) ↔
      Handles s (order m v) t d c := by
  let p := Open.one (n := n) t (.var 0) d
  change (Fits s (order m v) p ∧ Receives s (order m v) (.plus (out k p) .zero) c) ↔ _
  exact Iff.trans (and_congr_right' (show Receives s (order m v) (.plus (out k p) .zero) c ↔
    Receives s (order m v) (out k p) c by simp only [Receives,Form.read,or_false]))
      (one_exact t d s m v c)

theorem same_tag (t i j) (s : Env (Ref k)) (le c) :
    Handles s le t (Open.together t i j) c ↔
      Receives s le (.var i) c ∧ Receives s le (.var j) c := by
  constructor
  · intro h
    have use (x) (mem : s i x ∨ s j x) : Below le c x := by
      obtain ⟨_,e,b⟩ := h (.tag t x)
        (mem.elim (fun a => .inl ⟨x,rfl,a⟩) (fun a => .inr ⟨x,rfl,a⟩))
      cases e
      exact b
    exact ⟨fun _ a => use _ (.inl a),fun _ a => use _ (.inr a)⟩
  · rintro ⟨l,r⟩ x (⟨y,rfl,h⟩|⟨y,rfl,h⟩)
    · exact ⟨y,rfl,l y h⟩
    · exact ⟨y,rfl,r y h⟩

end Fresh.Effect.Branch.Regular.Nested
