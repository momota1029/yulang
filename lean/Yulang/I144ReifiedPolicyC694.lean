import Yulang.I144MixedPrivateCertC694
import Yulang.I144PositiveSearchC694
import Yulang.I144PositiveProjectionC694

namespace Yulang.I144.C694.Policy
open C693.GroundSchema (schema declaration)
open CommonEffectRequestGeneration (Declaration Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input External)

abbrev ReifiedPolicy (ds : Declarations Empty) (s : Nat) :=
  (r : C693.GenericFamily.Decl 0) → (c : Resolved s) → Option (ReifiedArm (schema ds) r c)

def verifyWith (ds : Declarations Empty) (policy : ReifiedPolicy ds s) (cut : Nat) (pool : List Closed) :
    (env : List Output) → (term : Resolved s) → Search (SourceCert (schema ds) env term)
  | env,.var i => .lift (variableAt env i)
  | env,.lit b => pure (literal env b)
  | env,.emptyRecord => pure (empty env)
  | env,.lam b => do
    let a ← Search.choose pool
    let found ← verifyWith ds policy cut pool (Output.asPure (.code a) :: env) b
    return lambdaOne a found
  | env,.app f x => do
    let tf ← verifyWith ds policy cut pool env f
    let tx ← verifyWith ds policy cut pool env x
    .lift (applyOne tf tx)
  | env,.letE a b => do
    let x ← verifyWith ds policy cut pool env a
    let y ← verifyWith ds policy cut pool (Output.asPure x.val.value :: env) b
    return letOne x y
  | env,.pair a b => do
    let x ← verifyWith ds policy cut pool env a
    let y ← verifyWith ds policy cut pool env b
    .lift (pairOne x y)
  | env,.record tag a b => do
    let x ← verifyWith ds policy cut pool env a
    let y ← verifyWith ds policy cut pool env b
    .lift (recordOne tag x y)
  | env,.variant tag a => do
    let x ← verifyWith ds policy cut pool env a
    .lift (variantOne tag x)
  | env,.branch g a b => do
    let cond ← verifyWith ds policy cut pool env g
    let x ← verifyWith ds policy cut pool env a
    let y ← verifyWith ds policy cut pool env b
    .lift (branchOne cond x y)
  | env,.request op a => do
    let x ← verifyWith ds policy cut pool env a
    requestSearch cut op x _ rfl
  | env,.handler perm op a b c => do
    let x ← verifyWith ds policy cut pool env a
    let r ← verifyWith ds policy cut pool (onReturn env x.val) b
    match h : ds[op]? with
    | none => .lift none
    | some d =>
      if allow : perm.allows d.key = true then do
        let rep ← .lift (policy (declaration d) c)
        let arm ← verifyWith ds policy cut pool (armEnv env x.val d rep.values) c
        .lift (finishHandler perm op d h allow x r rep arm)
      else .lift none
  | env,.field l a => do
    let x ← verifyWith ds policy cut pool env a
    .lift (fieldOne l x)
  | env,.fst a => do
    let x ← verifyWith ds policy cut pool env a
    .lift (fstOne x)
  | env,.snd a => do
    let x ← verifyWith ds policy cut pool env a
    .lift (sndOne x)
  | _,.boundary _ _ => .lift none
termination_by structural _ t => t

def builtinWith (cut : Nat) (i : Input s) (policy : ReifiedPolicy i.declarations s) :
    Search (Positive i) := do
  let witness ← verifyWith i.declarations policy cut (poolOf i) (i.context.map (external s)) i.body
  match witness with
  | ⟨out,typed⟩ => return ⟨out.model,by
    rw [C693.GroundSchema.interpret_schema, context_exact i] at typed
    exact typed⟩

def runWith (cut credit : Nat) (i : Input s) (policy : ReifiedPolicy i.declarations s) :
    Nat × Option (Positive i) := (builtinWith cut i policy).first credit

theorem budget_with (cut credit : Nat) (i : Input s) (policy : ReifiedPolicy i.declarations s) :
    (runWith cut credit i policy).1 ≤ credit :=
  Search.first_decreases _ _

end Yulang.I144.C694.Policy
