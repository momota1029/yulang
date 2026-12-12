import Fresh.EffectCaseOrder

/-! The four-arm example. A Boolean operation returns an integer.
    The normal action result is a flag. Resuming returns a flag too,
    without passing it through this handler's value arms. -/
namespace Fresh.Effect.Branch.Flag
variable {n : Nat}

def values : ValueArms n :=
  .cons (.tag "flag" (.bit true)) (.lit (.int 1)) none
    (.cons (.tag "flag" (.bit false)) (.lit (.int 0)) none .nil)

def operations (key : Key) : OpArms n :=
  .cons key (some true) (.resume 0 1) none
    (.cons key (some false) (.resume 0 0) none .nil)

def mixed (z : Zone n) (key : Key) : Handler n :=
  handler z .glob (operations key).compile values.compile

def flags : Domain := booleans.map (.tag "flag")

def input (o : Mark n) : Summary n := ⟨flags,[o]⟩

def output (o : Mark n) : Summary n :=
  ⟨[.int (),.int ()] ++ flags ++ flags,[o,o,o]⟩

theorem exhaustive (n : Nat) : Cases.Covered flags (values (n := n)).compile := by
  apply (Cases.coverage ..).mp
  rfl

theorem retained (z : Zone n) (key : Key) (row) :
    Ops.residual (mixed z key).ops z row = row := by
  apply List.filter_eq_self.mpr
  intro o _
  simp [Ops.removes,mixed,handler,operations,OpArms.compile,Operation.total]

theorem inferred (z : Zone n) (key : Key) (Γ : Ctx n) :
    (mixed z key).infer Γ (input (origin z key)) = some (output (origin z key)) := by
  let a : Summary n := ⟨[.int (),.int ()],[]⟩
  let b : Summary n := ⟨flags ++ flags,[origin z key,origin z key]⟩
  let h := mixed z key
  let s := input (origin z key)
  have valEq : Returns.infer Γ s.vals h.values = some a := by rfl
  have opEq : Ops.infer (Γ.push s) h.allow h.ops = some b := by rfl
  change h.infer Γ s = _
  rw [Handler.infer,valEq,Option.bind_some,opEq,Option.map_some,Handler.result]
  rw [show Ops.residual h.ops h.zone s.row = s.row from retained z key s.row]
  rfl

theorem union (o : Mark n) (p : Point) :
    p ∈ (output o).vals ↔ p = .int () ∨ ∃ b, p = .tag "flag" (.bit b) := by
  have eq : p ∈ flags ↔ ∃ b, p = .tag "flag" (.bit b) := by
    constructor
    · intro m
      simp only [flags,booleans,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
        or_false] at m
      exact m.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
    · rintro ⟨b,rfl⟩
      exact List.mem_map.mpr ⟨_,bit_mem b,rfl⟩
  rw [← eq]
  simp [output]

theorem normal (z : Zone n) (key : Key) (σ) (b : Bool) :
    (mixed z key).run σ (.ret (some (.tag "flag" (.bit b)))) =
      .ret (some (.int (if b then 1 else 0))) := by cases b <;> rfl

theorem choose (z : Zone n) (key : Key) (σ) (b : Bool) (k) :
    (mixed z key).run σ (.ask (origin z key) (encode b) k) = k (if b then 1 else 0) := by
  rw [Handler.run]
  simp only [mixed,handler,operations,OpArms.compile,Ops.run,ite_true]
  cases b <;> rfl

theorem safe (z : Zone n) (key : Key) {t : Run n}
    (ok : (input (origin z key)).OK t) :
    (output (origin z key)).OK ((mixed z key).run {} t) :=
  (mixed z key).inferred (inferred z key {}) (by simp [Valid]) ok

end Fresh.Effect.Branch.Flag
