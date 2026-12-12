import Fresh.EffectCatchInfer

/-! Build a variant from an effectful payload. An integer test lets
    a resumed action compute its Boolean result from the reply. -/
namespace Fresh.Effect.Branch.Code
variable {n : Nat}

def tagged (name : String) (x : Code n) : Code n where
  run σ := (x.run σ).bind fun v => .ret (v.map (.tag name))
  infer Γ := (x.infer Γ).map fun a => ⟨a.vals.map (.tag name),a.row⟩
  Typing Γ s := ∃ a, x.Typing Γ a ∧ (⟨a.vals.map (.tag name),a.row⟩ : Summary n) = s
  exact _ _ := by simp only [Option.map_eq_some_iff,x.exact]
  safe {_ _ _} ty ok := by
    obtain ⟨a,h,rfl⟩ := ty
    have same : (⟨a.vals.map (.tag name),a.row⟩ : Summary n) =
        a.keep ⟨a.vals.map (.tag name),[]⟩ := by simp [Summary.keep]
    rw [same]
    exact (x.safe h ok).seq fun v m => ⟨.tag name v,rfl,List.mem_map.mpr ⟨_,m,rfl⟩⟩

def isZero (x : Code n) : Code n where
  run σ := (x.run σ).bind fun v => match v with
    | some (.int i) => .ret (some (.bit (i == 0)))
    | _ => .ret none
  infer Γ := (x.infer Γ).bind fun a =>
    if a.vals.all (fun p => decide (p = .int ())) then some ⟨booleans,a.row⟩ else none
  Typing Γ s := ∃ a, x.Typing Γ a ∧ (∀ p ∈ a.vals, p = .int ()) ∧
    (⟨booleans,a.row⟩ : Summary n) = s
  exact _ _ := by
    simp only [Option.bind_eq_some_iff,x.exact,List.all_eq_true,decide_eq_true_eq]
    apply exists_congr
    intro a
    apply and_congr_right
    intro _
    split
    · rename_i yes
      exact ⟨fun eq => ⟨yes,Option.some.inj eq⟩,fun h => congrArg some h.2⟩
    · rename_i no
      exact iff_of_false (by intro h; contradiction) fun h => no h.1
  safe {_ _ _} ty ok := by
    obtain ⟨a,h,ints,rfl⟩ := ty
    have same : (⟨booleans,a.row⟩ : Summary n) =
        a.keep ⟨booleans,[]⟩ := by simp [Summary.keep]
    rw [same]
    apply (x.safe h ok).seq
    intro v m
    have t := ints _ m
    cases v with
    | int i => exact ⟨.bit (i == 0),rfl,bit_mem _⟩
    | _ => contradiction

/-- The reply is computed by the caller. A general expression can
    be bound once with bind before resuming from the new local. -/
def resumeVar (slot index : Nat) : Code n where
  run σ := match σ.vars[index]? with
    | some (.int i) => (resume slot i).run σ
    | _ => .ret none
  infer Γ := do
    let d ← Γ.vars[index]?
    guard (d.all fun p => decide (p = .int ()))
    Γ.cont[slot]?
  Typing Γ s := ∃ d, Γ.vars[index]? = some d ∧
    (∀ p ∈ d, p = .int ()) ∧ Γ.cont[slot]? = some s
  exact Γ s := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,guard,List.all_eq_true,decide_eq_true_eq]
    apply exists_congr
    intro d
    apply and_congr_right
    intro _
    split
    · rename_i h; simp only [and_iff_right h]; simp
    · rename_i h; simp only [h,false_and] <;> simp
  safe {_ _ _} ty ok := by
    obtain ⟨d,eq,ints,slotOk⟩ := ty
    obtain ⟨v,found,mem⟩ := ok.1 _ _ eq
    rw [found]
    have check := ints _ mem
    cases v with
    | int i => exact (resume slot i).safe slotOk ok
    | _ => contradiction

end Fresh.Effect.Branch.Code
