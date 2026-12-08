import Yulang.I144ArmPolicyBridgeC694

namespace Yulang.I144.C694.RepresentativeObstruction
open C693.GenericFamily (Decl ArmCertificate semantics)
open C690.HandlerComposition (operation returns)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Declaration Declarations Computation)
open Core.PresenceGeneration (TyTerm Comp)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)

def unit : Computation := pure (.base .unit)
def encode (x : Common.Ty) : Common.Ty :=
  Common.pair x (Common.arrow x Common.rowEmpty (.base .unit) Common.rowEmpty)

theorem encode_exact (x y : Common.Ty) :
    Common.Subtype (encode x) (encode y) ↔ Common.Subtype x y ∧ Common.Subtype y x := by
  let arrow (a : Common.Ty) := Common.arrow a Common.rowEmpty (.base .unit) Common.rowEmpty
  apply (Common.common_pair_iff x (arrow x) y (arrow y)).trans
  constructor
  · rintro ⟨pos,neg⟩
    exact ⟨pos,((Common.common_arrow_iff _ _ _ _ _ _ _ _).mp neg).1⟩
  · rintro ⟨pos,neg⟩
    exact ⟨pos,(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
      ⟨neg,Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩⟩

theorem top_not_bottom : ¬ Common.Subtype .top .bottom := by
  intro path
  have start : Common.Subtype (.base .int) .top := CommonEffectTypeNormalisation.subtype_top _
  have finish : Common.Subtype .bottom (Comp.arrow Common.model unit unit) :=
    CommonEffectTypeNormalisation.bottom_subtype _
  exact Yulang.I143.C687.EchoControls.scalar_not_arrow .int unit unit
    (Common.subtype_trans start (Common.subtype_trans path finish))

def parameter : TyTerm (Empty ⊕ Fin 1) := .var (.inr 0)
def authored : Declaration Empty := ⟨1,81,[],
  .pair parameter (.arrow parameter .empty (.base .unit) .empty),.base .unit⟩

def decl : Decl 0 := C693.GroundSchema.declaration authored
def body : Resolved 1 := .var 0
def table : List (Decl 0) := [decl]
def source := (decl.interpret Fin.elim0)

theorem source_arg (l : Fin 1 → Common.Ty) : source.input l = encode (l 0) := rfl

theorem no_representative (table : List (Decl 0)) :
    ArmCertificate table decl body → False := by
  intro cert
  let x := cert.assignment ⟨0,by decide⟩
  have here : Typing (semantics table Fin.elim0)
      (operation [] source cert.assignment unit) body.embed (pure (encode x)) :=
    .var rfl (.mono (comp_refl _))
  have consequence (y : Common.Ty) : Common.Subtype (encode y) (encode x) := by
    have moved := cert.transfer Fin.elim0 [] unit (fun _ => y) (pure (encode x)) here
    exact ((Yulang.I143.C679.PurePairLet.mono_var
      (sig := semantics table Fin.elim0) (Γ := operation ([] : List (Binding 1)) source (fun _ => y) unit)
      (v := pure (encode y)) (out := pure (encode x)) (i := 0) rfl).mp moved).1
  have high := ((encode_exact .top x).mp (consequence .top)).1
  have low := ((encode_exact .bottom x).mp (consequence .bottom)).2
  exact top_not_bottom (Common.subtype_trans high low)

def payload : Resolved 1 := .pair (.lit .bool) (.lam (.lit .unit))
def input : Input 1 := ⟨[authored],[],.handler .all 0 (.request 0 payload) (.var 0) body⟩
def program : C690.Fragment.Program 1 1 := .ground input

def action : Computation :=
  (.base .unit,Common.rowJoin Common.rowEmpty (Common.rowJoin
    ((CommonSignedRows.commonAlgebra 1).head 81)
    (RowInference.keysRow (CommonSignedRows.commonAlgebra 1) [])))

theorem typed : ∃ out, Declarative input out := by
  let S := [source]
  have b : Typing (scopes := 1) S [] (.lit .bool) (pure (.base .bool)) :=
    .lit (comp_refl _)
  have funT : Typing (scopes := 1) S [] (.lam (.lit .unit))
      (pure (Comp.arrow Common.model (pure (.base .bool)) unit)) :=
    .lam (.lit (comp_refl _)) (comp_refl _)
  have payloadT : Typing (scopes := 1) S [] payload.embed (pure (encode (.base .bool))) :=
    .pair b funT ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩
  have actT : Typing (scopes := 1) S [] (.request 0 payload.embed) action :=
    .request (signature := source) (locals := fun _ => .base .bool) (payloadRow := Common.rowEmpty)
      rfl payloadT (Common.subtype_refl _) (Common.rowLe_refl _)
  have retT : Typing (scopes := 1) S (returns [] action) (.var 0) unit :=
    .var rfl (.mono (comp_refl _))
  let armOut (locals : Fin source.locals → Common.Ty) : Computation := pure (source.input locals)
  have armT (locals : Fin source.locals → Common.Ty) :
      Typing S (operation [] source locals action) body.embed (armOut locals) :=
    .var rfl (.mono (comp_refl _))
  let result : Computation := (.top,Common.rowJoin (CommonSignedRows.commonResidual [81] action.2)
    (Common.rowJoin Common.rowEmpty Common.rowEmpty))
  refine ⟨result,?_⟩
  exact .handler (signature := source) (operated := armOut) rfl rfl actT retT armT
    (fun _ => CommonEffectTypeNormalisation.subtype_top _) (fun _ => Common.rowLe_refl _)

theorem inside : C690.Fragment.F program := by decide

theorem cannot_discover :
    Mixed.discoverMixed (table := table) decl body = none := by
  cases h : Mixed.discoverMixed (table := table) decl body with
  | none => rfl
  | some cert => exact (no_representative table cert).elim

theorem unsupported : Mixed.supported input = false := by
  change ((((false || (Mixed.discoverMixed (table := table) decl body).isSome) && true) && true) && true) = false
  rw [cannot_discover]
  rfl

theorem actual_old_view (cut credit : Nat) :
    Mixed.run cut credit program = C693.GroundSchema.Plus.run program :=
  Mixed.unsupported_unchanged cut credit input unsupported

end Yulang.I144.C694.RepresentativeObstruction
