import Yulang.I144PositiveHandlerC694
import Yulang.I144PositiveFrontProofC694

namespace Yulang.I144.C694
open C693.GroundSchema (schema declaration)
open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input External declaredContext declaredSignatures)
open C693.GenericFamily (semantics)

def verify (ds : Declarations Empty) (cut : Nat) (pool : List Closed) :
    (env : List Output) → (term : Resolved s) → Option (SourceCert (schema ds) env term)
  | env,.var i => variableAt env i
  | env,.lit b => some (literal env b)
  | env,.emptyRecord => some (empty env)
  | env,.lam b =>
    pool.findSome? fun a =>
      (verify ds cut pool (Output.asPure (.code a) :: env) b).map (lambdaOne a)
  | env,.app f x => do
    let tf ← verify ds cut pool env f
    let tx ← verify ds cut pool env x
    applyOne tf tx
  | env,.letE a b => do
    let x ← verify ds cut pool env a
    let y ← verify ds cut pool (Output.asPure x.val.value :: env) b
    return letOne x y
  | env,.pair a b => do
    let x ← verify ds cut pool env a
    let y ← verify ds cut pool env b
    pairOne x y
  | env,.record tag a b => do
    let x ← verify ds cut pool env a
    let y ← verify ds cut pool env b
    recordOne tag x y
  | env,.variant tag a => do
    let x ← verify ds cut pool env a
    variantOne tag x
  | env,.branch g a b => do
    let cond ← verify ds cut pool env g
    let x ← verify ds cut pool env a
    let y ← verify ds cut pool env b
    branchOne cond x y
  | env,.request op a => do
    let x ← verify ds cut pool env a
    requestOne cut op x _ rfl
  | env,.handler perm op a b c => do
    let x ← verify ds cut pool env a
    let r ← verify ds cut pool (onReturn env x.val) b
    match h : ds[op]? with
    | none => none
    | some d =>
      if allow : perm.allows d.key = true then do
        let rep ← reifyArm (table := schema ds) (declaration d) c
        let arm ← verify ds cut pool (armEnv env x.val d rep.values) c
        finishHandler perm op d h allow x r rep arm
      else none
  | _,.boundary _ _ | _,.field _ _ | _,.fst _ | _,.snd _ => none
termination_by structural _ t => t

def external (s : Nat) (x : External) : Output :=
  ⟨.reflect x.value,if x.immediate.isEmpty then .empty else
    .opaqueRow (RowInference.keysRow (CommonSignedRows.commonAlgebra s) x.immediate)⟩

theorem external_exact (s : Nat) (x : External) : (external s x).model = External.eval s x := by
  cases x with
  | mk value effects =>
    cases effects <;> simp only [external,List.isEmpty,Output.model,Shape.reflect_exact,
      External.eval,↓reduceIte]
    all_goals rfl

theorem context_exact (i : Input s) : bindings ((i.context).map (external s)) = declaredContext i := by
  simp only [bindings,List.map_map,Function.comp_def,declaredContext,external_exact]

def poolOf (i : Input s) : List Closed :=
  (templates ++ i.context.flatMap (fun x => x.value :: subterms x.value) ++
    i.declarations.flatMap (fun d =>
      let a := close (fun _ => .bottom) d.input
      let b := close (fun _ => .bottom) d.output
      a :: b :: (subterms a ++ subterms b))).eraseDups

def probe (cut : Nat) (i : Input s) : Option (Positive i) :=
  (verify i.declarations cut (poolOf i) (i.context.map (external s)) i.body).map fun witness =>
    match witness with
    | ⟨out,typed⟩ => ⟨out.model,by
      rw [C693.GroundSchema.interpret_schema, context_exact i] at typed
      exact typed⟩

def runGround (cut : Nat) (i : Input s) :
    C693.GroundSchema.View (C690.Fragment.Program.ground (n := n) i) :=
  frozenGround i (fun _ => probe cut i)

theorem actual_full_view (cut : Nat) (i : Input s) :
    runGround (n := n) cut i = C693.GroundSchema.Plus.run (.ground i) :=
  frozen_equality i (fun _ => probe cut i)

end Yulang.I144.C694
