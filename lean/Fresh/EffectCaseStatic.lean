import Fresh.EffectCaseBridge

/-! Type rules for the resolved syntax. The output includes the
    possible values of every arm and the effects of every guard and
    body, independently of runtime reachability. -/
namespace Fresh.Effect.Branch
variable {n : Nat}

theorem Summary.Below.trans {s t u : Summary n} (l : s.Below t) (r : t.Below u) : s.Below u :=
  ⟨fun p m => r.1 _ (l.1 p m),fun o m => r.2 _ (l.2 o m)⟩

theorem Summary.left (s t : Summary n) : s.Below (s.merge t) :=
  ⟨fun _ m => List.mem_append_left _ m,fun _ m => List.mem_append_left _ m⟩

theorem Summary.right (s t : Summary n) : t.Below (s.merge t) :=
  ⟨fun _ m => List.mem_append_right _ m,fun _ m => List.mem_append_right _ m⟩

def Arm.Included (a : Arm n) (Γ : Ctx n) (s : Summary n) :=
  ∃ d g b, a.test.Typing (a.context Γ d) g ∧ a.body.Typing (a.context Γ d) b ∧
    (∀ o ∈ g.row, o ∈ s.row) ∧ b.Below s

theorem Arm.included {a : Arm n} {Γ d s t} (h : a.Typing Γ d s)
    (le : s.Below t) : a.Included Γ t := by
  obtain ⟨g,b,guard,_,body,rfl⟩ := h
  exact ⟨d,g,b,guard,body,fun _ m => le.2 _ (List.mem_append_left _ m),
    le.1,fun _ m => le.2 _ (List.mem_append_right _ m)⟩

theorem Cases.Typing.all {Γ d s t} {as : Cases n} (ty : Typing Γ d as s)
    (le : s.Below t) : ∀ a ∈ as, a.Included Γ t := by
  induction ty with
  | nil => simp
  | cons head _ ih =>
    exact List.forall_mem_cons.mpr
      ⟨Arm.included head ((Summary.left ..).trans le),ih ((Summary.right ..).trans le)⟩

theorem Ops.Typing.all {Γ mask s t} {as : Ops n} (ty : Typing Γ mask as s)
    (le : s.Below t) : ∀ a ∈ as, a.arm.Included Γ t := by
  induction ty with
  | nil => simp
  | cons _ head _ ih =>
    exact List.forall_mem_cons.mpr
      ⟨Arm.included head ((Summary.left ..).trans le),ih ((Summary.right ..).trans le)⟩

theorem Term.case_rule (x : Term n) (as Γ s) :
    (x.casesOf as).Typing Γ s ↔
      ∃ a b, x.Typing Γ a ∧ Cases.Typing Γ (.start a.vals) as.compile b ∧ a.keep b = s :=
  Iff.rfl

theorem Term.case_all {x : Term n} {as Γ s} (ok : (x.casesOf as).infer Γ = some s) :
    ∀ a ∈ as.compile, a.Included Γ s := by
  obtain ⟨_,_,_,arms,rfl⟩ := (x.case_rule ..).mp (((x.casesOf as).exact ..).mp ok)
  exact arms.all ⟨fun _ => id,fun _ m => List.mem_append_right _ m⟩

theorem Term.catch_rule (x : Term n) (z mask ops vals Γ s) :
    (x.handle z mask ops vals).Typing Γ s ↔
      let h := handler z mask ops.compile vals.compile
      ∃ input returned handled, x.Typing Γ input ∧
        Returns.Typing Γ input.vals h.values returned ∧
        Ops.Typing (Γ.push input) mask ops.compile handled ∧ h.result input returned handled = s := by
  change (∃ a, x.Typing Γ a ∧ (handler z mask ops.compile vals.compile).Typing Γ a s) ↔ _
  simp only [Handler.Typing,exists_and_left]
  rfl

theorem Handler.all (h : Handler n) {Γ input s} (ok : h.infer Γ input = some s) :
    (∀ a ∈ h.ops, a.arm.Included (Γ.push input) s) ∧
      ∀ as, h.values = some as → ∀ a ∈ as, a.Included Γ s := by
  obtain ⟨v,b,vals,ops,rfl⟩ := (h.exact ..).mp ok
  constructor
  · exact ops.all ⟨fun _ m => List.mem_append_right _ m,
      fun _ m => List.mem_append_right _ (List.mem_append_right _ m)⟩
  · intro as e
    rw [e] at vals
    exact Cases.Typing.all vals ⟨fun _ m => List.mem_append_left _ m,
      fun _ m => List.mem_append_right _ (List.mem_append_left _ m)⟩

end Fresh.Effect.Branch
