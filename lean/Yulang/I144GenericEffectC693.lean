import Yulang.I144GenericBindC693

/-! Open request and handler rules for the symbolic family declaration
table: input unit, zero private type locals, and a shared semantic centre.
No runtime comparison chooses a new centre. -/
namespace Yulang.I144.C693.GenericFamily
open Yulang.I144.C692
open C690.FamilySemantics (le_trans)
open C690.HandlerComposition (returns operation joinArms return_transport operation_transport residual_mono)
open CommonEffectRecursiveSource (Typing Boundary)
open CommonEffectRequestGeneration (Computation Permission)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C687 Yulang.I143.C688 Yulang.I143.C689

variable {table : List (Decl n)} {Γ : Decoder n s E}

theorem lookup (v : Fin n → Common.Ty) (op : Nat) (r : Decl n)
    (found : table[op]? = some r) :
    (semantics table v)[op]? = some (r.interpret v) := by
  simp [semantics,List.getElem?_map,found]

def reqResult (s : Nat) (r : Decl n) (v : Fin n → Common.Ty)
    (locals : Fin r.locals → Common.Ty) (input : Computation) : Computation :=
  (r.result.eval v locals, Common.rowJoin input.2 (Common.rowJoin ((CommonSignedRows.commonAlgebra s).head r.key)
    (RowInference.keysRow (CommonSignedRows.commonAlgebra s) r.extra)))

def request (op : Nat) (r : Decl n) (atOp : table[op]? = some r)
    (arg : Packet table E Γ a) : Packet table E Γ (.request op a) :=
  ⟨(Fin r.locals → Common.Ty) × arg.Param,
   fun v e w => arg.check v e w.2 ∧ Common.Subtype (arg.read v e w.2).1 (r.arg.eval v w.1),
   fun v e w => reqResult s r v w.1 (arg.read v e w.2),
   by
     intro v e out
     let d := r.interpret v
     let hit := lookup v op r atOp
     constructor
     · intro h
       obtain ⟨d₀,found,locals,row,sent,value,eff⟩ := (Typing.request_iff _ _ _ _ _).mp h
       obtain rfl := Option.some.inj (found.symm.trans hit)
       obtain ⟨w,ready,bound⟩ := (arg.exact v e _).mp sent
       refine ⟨(locals,w),⟨ready,bound.1⟩,value,?_⟩
       exact fun i h => eff i (h.elim (fun x => Or.inl (bound.2 i x)) Or.inr)
     · rintro ⟨⟨locals,w⟩,⟨ready,correct⟩,val,row⟩
       have sent := (arg.exact v e (r.arg.eval v locals,(arg.read v e w).2)).mpr
         ⟨w,ready,correct,Common.rowLe_refl _⟩
       exact .request (signature := d) (locals := locals) hit sent val row⟩

def retEnv (input : Computation) (e : E) : Computation × E := (pure input.1,e)
def noLocals (r : Decl n) (zero : r.locals = 0) : Fin r.locals → Common.Ty :=
  fun x => Fin.elim0 (x.cast zero)

def opEnv (r : Decl n) (v : Fin n → Common.Ty) (locals : Fin r.locals → Common.Ty)
    (input : Computation) (e : E) : Computation × (Computation × E) :=
  (pure (r.arg.eval v locals),(pure (Comp.arrow Common.model (pure (r.result.eval v locals)) input),e))

theorem all_locals_same (r : Decl n) (zero : r.locals = 0) (l : Fin r.locals → Common.Ty) :
    l = noLocals r zero := by
  funext x
  exact Fin.elim0 (x.cast zero)

def handler (perm : Permission) (op : Nat) (r : Decl n)
    (atOp : table[op]? = some r) (zero : r.locals = 0) (permitted : perm.allows r.key = true)
    (act : Packet table E Γ a) (ret : Packet table (Computation × E) (monoΓ Γ) b)
    (arm : Packet table (Computation × (Computation × E)) (monoΓ (monoΓ Γ)) c) :
    Packet table E Γ (.handler perm op a b c) :=
  ⟨act.Param × ret.Param × arm.Param,
   fun v e w =>
     let input := act.read v e w.1
     act.check v e w.1 ∧ ret.check v (retEnv input e) w.2.1 ∧ arm.check v (opEnv r v (noLocals r zero) input e) w.2.2,
   fun v e w =>
     let input := act.read v e w.1
     joinArms (r.interpret v) input
       (ret.read v (retEnv input e) w.2.1) (arm.read v (opEnv r v (noLocals r zero) input e) w.2.2),
   by
     intro v e out
     let S := semantics table v
     let localCtx := Γ v e
     let d := r.interpret v
     let hit := lookup v op r atOp
     constructor
     · intro h
       obtain ⟨d₀,found,_,oldA,oldR,ta,tr,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
       obtain rfl := Option.some.inj (found.symm.trans hit)
       obtain ⟨u,hok,below⟩ := (act.exact v e oldA).mp ta
       let input := act.read v e u
       have retSized := C690.CaptureTransport.typing_refines tr (return_transport localCtx input oldA below)
       have retModel := ret.exact v (retEnv input e) oldR
       obtain ⟨w,rok,rdown⟩ := retModel.mp retSized
       let locals := noLocals r zero
       obtain ⟨oldO,to,value,row⟩ := arms locals
       have opSized := C690.CaptureTransport.typing_refines to (operation_transport localCtx d locals input oldA below)
       have opModel := arm.exact v (opEnv r v (noLocals r zero) input e) oldO
       obtain ⟨z,ook,odown⟩ := opModel.mp opSized
       refine ⟨(u,w,z),⟨hok,rok,ook⟩,
         le_trans _ (joinArms d oldA oldR oldO) _ ?_ ⟨value,row⟩⟩
       exact ⟨Common.common_union_mono rdown.1 odown.1,fun p ev => ev.elim
         (fun h => Or.inl (residual_mono _ _ _ below.2 p h))
         (fun h => Or.inr (h.elim (fun x => Or.inl (rdown.2 p x)) (fun y => Or.inr (odown.2 p y))))⟩
     · rintro ⟨⟨u,w,z⟩,⟨ha,hr,ho⟩,bounds⟩
       let input := act.read v e u
       let retOut := ret.read v (retEnv input e) w
       let opOut := arm.read v (opEnv r v (noLocals r zero) input e) z
       have aT := (act.exact v e input).mpr ⟨u,ha,comp_refl _⟩
       have rT := (ret.exact v (retEnv input e) retOut).mpr ⟨w,hr,comp_refl _⟩
       apply (Typing.handler_iff _ _ _ _ _ _ _ _).mpr
       refine ⟨d,hit,permitted,input,retOut,aT,rT,?_⟩
       intro locals
       have same : locals = noLocals r zero := all_locals_same r zero locals
       rw [same]
       have oT := (arm.exact v (opEnv r v (noLocals r zero) input e) opOut).mpr ⟨z,ho,comp_refl _⟩
       exact ⟨opOut,oT,bounds.1,bounds.2⟩⟩

def dead (Γ : Decoder n s E) (term : CommonEffectRecursiveSource.Expr s)
    (impossible : ∀ v e out, ¬ Typing (semantics table v) (Γ v e) term out) :
    Packet table E Γ term :=
  ⟨Empty,fun _ _ _ => False,fun _ _ impossible => impossible.elim,fun v e out =>
    ⟨fun h => (impossible v e out h).elim,fun ⟨w,_,_⟩ => w.elim⟩⟩

theorem denied_no_typing (perm : Permission) (op : Nat) (r : Decl n)
    (atOp : table[op]? = some r) (denied : perm.allows r.key = false)
    (v : Fin n → Common.Ty) (e : E) (out : Computation) :
    ¬ Typing (semantics table v) (Γ v e) (.handler perm op a b c) out := by
  intro h
  obtain ⟨d,found,allowed,_⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
  obtain rfl := Option.some.inj (found.symm.trans (lookup v op r atOp))
  change perm.allows r.key = true at allowed
  rw [denied] at allowed
  contradiction

end Yulang.I144.C693.GenericFamily
