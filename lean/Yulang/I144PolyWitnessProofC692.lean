import Yulang.I144PolyWitnessC692

namespace Yulang.I144.C692.PolyWitness
open C691
open C691.ScopeSupport (bounded)
open C691.GeneralizedCapture (poly_exact closure)
open C690.FamilySemantics (le_trans)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)
open CommonPayloadProjection (fieldType)
open CommonRecordTargetProfiles (subtype_required_iff)

variable {table : List (SymbolicCenter.Ref n)} {rhs t a b c f : Resolved 1} {mask : Fin k → Bool}

structure Packet (closure : OpenBody.Packet table (m+1) rhs) (mask : Fin k → Bool) (term : Resolved 1) where
  code : Code n k
  scope_ok : bounded k term = true
  exact : ∀ v cap env out, Typing (SymbolicTyping.semantics table v) (PolyBody.binds rhs cap mask env) term.embed out ↔
    ∃ p : code.Params, code.Holds closure.code v cap env p ∧
      Comp.le Common.model (code.read closure.code v cap env p) out

variable {q : OpenBody.Packet table (m+1) rhs}

def known (p : PolyBody.Packet q mask t) : Packet q mask t :=
  ⟨.minimum p.code,p.scope_ok,fun v cap env out =>
    (p.exact v cap env out).trans ⟨fun h => ⟨(),h⟩,fun ⟨_,h⟩ => h⟩⟩

def value (slot : Fin k) (generalized : mask slot = true) : Packet q mask (.var slot.val) :=
  ⟨.generalizedValue slot,decide_eq_true slot.isLt,by
    intro v cap env out
    have lookup := PolyBody.poly_lookup rhs cap mask env slot generalized
    constructor
    · intro h
      obtain ⟨a,hit,good⟩ := (Typing.var_iff _ _ _ _).mp h
      have same := Option.some.inj (hit.symm.trans lookup)
      subst a
      exact (poly_exact q v cap out).mp good
    · intro h
      exact .var lookup ((poly_exact q v cap out).mpr h)⟩

def polyCall (slot : Fin k) (generalized : mask slot = true) (arg : Packet q mask a) :
    Packet q mask (.app (.var slot.val) a) :=
  ⟨.generalizedCall slot arg.code,Bool.and_eq_true_iff.mpr ⟨decide_eq_true slot.isLt,arg.scope_ok⟩,by
    intro v cap env out
    let S := SymbolicTyping.semantics table v
    let Γ := PolyBody.binds rhs cap mask env
    have lookup := PolyBody.poly_lookup rhs cap mask env slot generalized
    constructor
    · intro h
      change Typing S Γ (.app (.var slot.val) a.embed) out at h
      obtain ⟨A,B,_,fn,x,above⟩ := (Typing.app_iff _ _ _ _ _).mp h
      obtain ⟨binding,found,valid⟩ := (Typing.var_iff _ _ _ _).mp fn
      have same := Option.some.inj (found.symm.trans lookup)
      subst binding
      obtain ⟨argType,ready,lower⟩ := (poly_exact q v cap _).mp valid
      obtain ⟨chosen,argOkay,inputLe⟩ := (arg.exact v cap env A).mp x
      have shape := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp lower.1
      have fit := le_trans _ _ _ inputLe ⟨shape.1,shape.2.1⟩
      obtain ⟨works,small⟩ := specializes_body q v cap _ argType fit ready
      refine ⟨chosen,⟨argOkay,works⟩,le_trans _ _ _ small ?_⟩
      exact ⟨Common.subtype_trans shape.2.2.1 above.1,fun p ev => above.2 p (.inr (shape.2.2.2 p ev))⟩
    · rintro ⟨chosen,⟨argOkay,fits⟩,above⟩
      let x := arg.code.read q.code v cap env chosen
      let ret := q.code.read v (argumentEnv x cap)
      have fn := Typing.var lookup ((poly_exact q v cap _).mpr ⟨x,fits,comp_refl _⟩)
      exact .app (a := x) (b := ret) (ef := Common.rowEmpty) fn
        ((arg.exact v cap env _).mpr ⟨chosen,argOkay,comp_refl _⟩)
        ⟨above.1,fun p ev => ev.elim False.elim (above.2 p)⟩⟩

def applyPacket (fn : Packet q mask f) (arg : Packet q mask a) : Packet q mask (.app f a) :=
  ⟨.app fn.code arg.code,Bool.and_eq_true_iff.mpr ⟨fn.scope_ok,arg.scope_ok⟩,by
    intro v cap env out
    constructor
    · intro typed
      change Typing _ _ (.app f.embed a.embed) out at typed
      obtain ⟨input,result,row,ft,xt,outBound⟩ := (Typing.app_iff _ _ _ _ _).mp typed
      obtain ⟨w,fw,fe⟩ := (fn.exact v cap env _).mp ft
      obtain ⟨p,pw,pe⟩ := (arg.exact v cap env _).mp xt
      exact ⟨⟨w,p,input,result,row⟩,⟨fw,pw,fe,pe⟩,outBound⟩
    · rintro ⟨p,⟨fOk,xOk,fcast,xcast⟩,wider⟩
      exact .app ((fn.exact v cap env _).mpr ⟨p.function,fOk,fcast⟩)
        ((arg.exact v cap env _).mpr ⟨p.argument,xOk,xcast⟩) wider⟩

def monoPush {k : Nat} (mask : Fin k → Bool) : Fin (k+1) → Bool :=
  Fin.cases false mask

theorem binds_push (body : Resolved 1) (cap : Fin m → Computation) (mask : Fin k → Bool)
    (env : Fin k → Computation) (chosen : Computation) :
    PolyBody.binds body cap (monoPush mask) (argumentEnv chosen env) =
      .mono chosen :: PolyBody.binds body cap mask env := by
  simp [PolyBody.binds,monoPush,argumentEnv,List.ofFn_succ]
  rfl

def lambdaPacket (body : Packet q (monoPush mask) a) : Packet q mask (.lam a) :=
  ⟨.lam body.code,body.scope_ok,by
    intro v cap env out
    constructor
    · intro typed
      change Typing _ _ (.lam a.embed) out at typed
      obtain ⟨arg,result,inside,above⟩ := (Typing.lam_iff _ _ _ _).mp typed
      rw [← binds_push rhs cap mask env arg] at inside
      obtain ⟨u,ready,tighter⟩ := (body.exact v cap (argumentEnv arg env) result).mp inside
      refine ⟨(arg,u),ready,le_trans _ _ _ ?_ above⟩
      exact ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_refl _,Common.rowLe_refl _,tighter.1,tighter.2⟩,Common.rowEmpty_le _⟩
    · rintro ⟨⟨arg,p⟩,valid,above⟩
      have typed := (body.exact v cap (argumentEnv arg env) _).mpr ⟨p,valid,comp_refl _⟩
      rw [binds_push] at typed
      exact .lam typed above⟩

def computed (p : Packet q mask a) (bdy : Packet q (monoPush mask) b)
    (no : a.embed.isValue = false) : Packet q mask (.letE a b) :=
  ⟨.computedLet p.code bdy.code,Bool.and_eq_true_iff.mpr ⟨p.scope_ok,bdy.scope_ok⟩,by
    intro v cap env out
    let Γ := PolyBody.binds rhs cap mask env
    change Typing _ Γ (.letE a.embed b.embed) out ↔ _
    rw [Typing.letComputed_iff _ _ _ _ _ no]
    constructor
    · rintro ⟨oldA,oldB,first,second,wider⟩
      obtain ⟨pA,okA,lower⟩ := (p.exact v cap env _).mp first
      let a' := p.code.read q.code v cap env pA
      have newer : Typing _ (.mono (pure a'.1) :: Γ) b.embed oldB :=
        C690.CaptureTransport.typing_refines second
          (.cons (.mono ⟨lower.1,Common.rowEmpty_le _⟩) (C690.CaptureTransport.Env.same Γ))
      have shift : PolyBody.binds rhs cap (monoPush mask) (argumentEnv (pure a'.1) env) = .mono (pure a'.1) :: Γ :=
        binds_push _ _ _ _ _
      rw [← shift] at newer
      obtain ⟨pB,okB,newLower⟩ := (bdy.exact v cap (argumentEnv (pure a'.1) env) _).mp newer
      refine ⟨(pA,pB),⟨okA,okB⟩,le_trans _ _ _ ?_ wider⟩
      exact ⟨newLower.1,fun p ev => ev.elim (fun h => .inl (lower.2 p h)) (fun h => .inr (newLower.2 p h))⟩
    · rintro ⟨⟨pA,pB⟩,⟨okA,okB⟩,wider⟩
      let a' := p.code.read q.code v cap env pA
      let b' := bdy.code.read q.code v cap (argumentEnv (pure a'.1) env) pB
      have first := (p.exact v cap env a').mpr ⟨pA,okA,comp_refl _⟩
      have second := (bdy.exact v cap (argumentEnv (pure a'.1) env) b').mpr ⟨pB,okB,comp_refl _⟩
      rw [binds_push] at second
      exact ⟨a',b',first,second,wider⟩⟩

end Yulang.I144.C692.PolyWitness
