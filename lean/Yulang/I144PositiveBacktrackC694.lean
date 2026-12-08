import Yulang.I144PositiveControlsC694
import Yulang.I144PositiveSearchC694
import Yulang.I144PositiveProjectionC694

namespace Yulang.I144.C694
open C693.GroundSchema (schema declaration)
open CommonEffectRequestGeneration (Declaration Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input External)

def requestSearch {a : Resolved s} {ds : Declarations Empty} {env : List Output}
    (cut : Nat) (op : Nat) (x : SourceCert (schema ds) env a) :
    (slot : Option (Declaration Empty)) → ds[op]? = slot →
      Search (SourceCert (schema ds) env (.request op a))
  | none,_ => .lift none
  | some d,hit => do
    let arg ← .lift x.val.code
    if d.locals ≤ cut then
      let pool := (forPayload arg.val ++ subterms (close (fun _ => .bottom) d.input) ++
        subterms (close (fun _ => .bottom) d.output)).eraseDups
      let found ← Search.assignments pool d.locals
      .lift (requestWith d hit x arg found)
    else .lift none

def verifySearch (ds : Declarations Empty) (cut : Nat) (pool : List Closed) :
    (env : List Output) → (term : Resolved s) → Search (SourceCert (schema ds) env term)
  | env,.var i => .lift (variableAt env i)
  | env,.lit b => pure (literal env b)
  | env,.emptyRecord => pure (empty env)
  | env,.lam b => do
    let a ← Search.choose pool
    let found ← verifySearch ds cut pool (Output.asPure (.code a) :: env) b
    return lambdaOne a found
  | env,.app f x => do
    let tf ← verifySearch ds cut pool env f
    let tx ← verifySearch ds cut pool env x
    .lift (applyOne tf tx)
  | env,.letE a b => do
    let x ← verifySearch ds cut pool env a
    let y ← verifySearch ds cut pool (Output.asPure x.val.value :: env) b
    return letOne x y
  | env,.pair a b => do
    let x ← verifySearch ds cut pool env a
    let y ← verifySearch ds cut pool env b
    .lift (pairOne x y)
  | env,.record tag a b => do
    let x ← verifySearch ds cut pool env a
    let y ← verifySearch ds cut pool env b
    .lift (recordOne tag x y)
  | env,.variant tag a => do
    let x ← verifySearch ds cut pool env a
    .lift (variantOne tag x)
  | env,.branch g a b => do
    let cond ← verifySearch ds cut pool env g
    let x ← verifySearch ds cut pool env a
    let y ← verifySearch ds cut pool env b
    .lift (branchOne cond x y)
  | env,.request op a => do
    let x ← verifySearch ds cut pool env a
    requestSearch cut op x _ rfl
  | env,.handler perm op a b c => do
    let x ← verifySearch ds cut pool env a
    let r ← verifySearch ds cut pool (onReturn env x.val) b
    match h : ds[op]? with
    | none => .lift none
    | some d =>
      if allow : perm.allows d.key = true then do
        let rep ← .lift (reifyArm (table := schema ds) (declaration d) c)
        let arm ← verifySearch ds cut pool (armEnv env x.val d rep.values) c
        .lift (finishHandler perm op d h allow x r rep arm)
      else .lift none
  | env,.field l a => do
    let x ← verifySearch ds cut pool env a
    .lift (fieldOne l x)
  | env,.fst a => do
    let x ← verifySearch ds cut pool env a
    .lift (fstOne x)
  | env,.snd a => do
    let x ← verifySearch ds cut pool env a
    .lift (sndOne x)
  | _,.boundary _ _ => .lift none
termination_by structural _ t => t

def builtinSearch (cut : Nat) (i : Input s) : Search (Positive i) := do
  let witness ← verifySearch i.declarations cut (poolOf i) (i.context.map (external s)) i.body
  match witness with
  | ⟨out,typed⟩ => return ⟨out.model,by
    rw [C693.GroundSchema.interpret_schema, context_exact i] at typed
    exact typed⟩

def probeSearch (cut credit : Nat) (i : Input s) : Nat × Option (Positive i) :=
  (builtinSearch cut i).first credit

def runGroundSearch (cut credit : Nat) (i : Input s) :
    C693.GroundSchema.View (C690.Fragment.Program.ground (n := n) i) :=
  frozenGround i (fun _ => (probeSearch cut credit i).2)

theorem actual_search_entire_view (cut credit : Nat) (i : Input s) :
    runGroundSearch (n := n) cut credit i = C693.GroundSchema.Plus.run (.ground i) :=
  frozen_equality i (fun _ => (probeSearch cut credit i).2)

theorem search_refuses_to_classify (cut credit : Nat) (i : Input s)
    (_miss : (probeSearch cut credit i).2 = none) :
    runGroundSearch (n := n) cut credit i = C693.GroundSchema.Plus.run (.ground i) :=
  actual_search_entire_view cut credit i

theorem search_credit_decreases (cut credit : Nat) (i : Input s) :
    (probeSearch cut credit i).1 ≤ credit :=
  Search.first_decreases _ _

end Yulang.I144.C694
