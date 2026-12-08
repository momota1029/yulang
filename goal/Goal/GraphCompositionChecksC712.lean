import Goal.GraphCompositionC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphCompositionChecksC712

open GraphCompositionC712

abbrev env := CaseArgumentChecksC711.env
abbrev fields : List (Nat × Expr) := [(0,.lit (.int 3)),(0,.lit (.bool false))]
abbrev fn : Expr := .var 0
abbrev raw : Expr := .record fields
abbrev arg : Expr := .field raw 0
abbrev term : Expr := .app fn arg

abbrev initial : Scheme := ⟨0,[],.arrow .int .bool⟩
abbrev first : Scheme := ⟨0,[],.int⟩
abbrev second : Scheme := ⟨0,[],.bool⟩
abbrev assembled : Records.Packet := Records.extend 0 first (Records.extend 0 second Records.empty)

private theorem flat_record : Fragment env raw := by
  apply Fragment.rows
  intro child seen
  rcases List.mem_cons.mp seen with rfl | tail
  · exact .intro True.intro
  · have eq := List.mem_singleton.mp tail
    subst child
    exact .intro True.intro

private theorem literal_at_root (v : Literal) :
    Impl.infer env (.lit v) = .ok (Impl.literalScheme v) := by
  rw [Impl.infer.eq_1]
  rfl

private theorem root_record_exact : Impl.infer env raw = .ok assembled.scheme := by
  rw [Impl.infer_record_eq]
  simp only [Impl.inferFields,Impl.addField,Impl.wrapFields,literal_at_root] <;> rfl

private theorem observable : Fragment env arg := by
  apply Fragment.field 0 flat_record
  intro packet returned
  have same := Except.ok.inj (returned.symm.trans root_record_exact)
  subst packet
  exact .inl rfl

theorem packet_shape_certified : Fragment env term := by
  have function : Fragment env fn := Fragment.intro (e := fn) True.intro
  apply Fragment.app function observable
  intro f a someF someA
  have exactFn : Impl.infer env fn = .ok initial := by rw [Impl.infer.eq_1]; rfl
  have exactArg : Impl.infer env arg = .ok first := by rw [Impl.infer_field_eq,root_record_exact]; rfl
  have sameF := Except.ok.inj (someF.symm.trans exactFn)
  have sameA := Except.ok.inj (someA.symm.trans exactArg)
  subst f
  subst a
  rfl

theorem source_has_bool : Typing env term .bool := by
  have f : Typing env fn (.arrow .int .bool) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  let row : RecordTy Empty .producer := .cons 0 .int (.cons 0 .bool .nil)
  have r : Typing env raw (.record row) :=
    LocalTyping.record (.cons (LocalTyping.lit (value := .int 3))
      (.cons (LocalTyping.lit (value := .bool false)) .nil))
  have a : Typing env arg (.int : MonoTy) :=
    LocalTyping.field (LocalTyping.subsume r (RecordOrder.singletonProjection row 0 .int rfl))
  exact LocalTyping.app f (LocalTyping.check a ((GroundCheck.accepts_iff _ _).mp rfl))

theorem actual_composition_principal :
    ∃ s u, Impl.infer env term = .ok s ∧ s.Instance u ∧ Subtype u .bool :=
  principal_compositions _ _ packet_shape_certified _ source_has_bool

-- A top-level field of a computed join uses the inherited bounded
-- packet, not the cheap syntactically-record projection.
def join : Expr := .caseE (.lit .unit) [(.wildcard,raw),(.wildcard,raw)]
def projectedJoin : Expr := .field join 0

#guard match Impl.infer env join with
  | .ok s => (Records.project s 0).isNone &&
    GraphNormalize.decision (Records.bounded s 0) == some true
  | .error _ => false
#guard match Impl.infer env projectedJoin with | .ok _ => true | .error _ => false

#print axioms actual_composition_principal

end Yulang.Goal.GraphCompositionChecksC712
