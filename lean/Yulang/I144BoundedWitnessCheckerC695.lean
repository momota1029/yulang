import Yulang.I144EnvelopeWitnessC695

namespace Yulang.I144.C695.Bounded
open C694 (Closed Output Search SourceCert variableAt literal empty lambdaOne applyOne letOne pairOne recordOne
  variantOne branchOne fieldOne fstOne sndOne requestSearch onReturn armEnv external poolOf context_exact)
open Concrete (asCode choose collect assemble assembleEnvelope)
open C693.GroundSchema (schema declaration)
open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)

def verify (ds : Declarations Empty) (cut : Nat) (pool : List Closed) :
    (env : List Output) → (term : Resolved s) → Search (SourceCert (schema ds) env term)
  | env,.var i => .lift (variableAt env i)
  | env,.lit b => pure (literal env b)
  | env,.emptyRecord => pure (empty env)
  | env,.lam b => do
    let a ← Search.choose pool
    let y ← verify ds cut pool (Output.asPure (.code a) :: env) b
    return lambdaOne a y
  | env,.app f x => do
    let fn ← verify ds cut pool env f
    let arg ← verify ds cut pool env x
    .lift (applyOne fn (asCode arg))
  | env,.letE a b => do
    let x ← verify ds cut pool env a
    let y ← verify ds cut pool (Output.asPure x.val.value :: env) b
    return letOne x y
  | env,.pair a b => do
    let x ← verify ds cut pool env a
    let y ← verify ds cut pool env b
    .lift (pairOne (asCode x) (asCode y))
  | env,.record tag a b => do
    let x ← verify ds cut pool env a
    let y ← verify ds cut pool env b
    .lift (recordOne tag (asCode x) (asCode y))
  | env,.variant tag a => do
    let x ← verify ds cut pool env a
    .lift (variantOne tag (asCode x))
  | env,.branch g a b => do
    let cond ← verify ds cut pool env g
    let x ← verify ds cut pool env a
    let y ← verify ds cut pool env b
    .lift (branchOne (asCode cond) (asCode x) (asCode y))
  | env,.request op a => do
    let x ← verify ds cut pool env a
    requestSearch cut op (asCode x) _ rfl
  | env,.handler perm op a b c => do
    let x ← verify ds cut pool env a
    let r ← verify ds cut pool (onReturn env x.val) b
    match h : ds[op]? with
    | none => .lift none
    | some d =>
      if allow : perm.allows d.key = true then
        match choose (ds := schema ds) (declaration d) c with
        | some cover => do
          let branches ← collect d x.val c
            (fun l => verify ds cut pool (armEnv env x.val d l) c) cover.samples
          return assemble perm op d h allow x r cover branches
        | none => do
          let arm ← verify ds cut pool (C694.Envelope.abstractEnv env d x.val) c
          return assembleEnvelope perm op d h allow x r arm
      else .lift none
  | env,.field t a => do
    let x ← verify ds cut pool env a
    .lift (fieldOne t (asCode x))
  | env,.fst a => do
    let x ← verify ds cut pool env a
    .lift (fstOne (asCode x))
  | env,.snd a => do
    let x ← verify ds cut pool env a
    .lift (sndOne (asCode x))
  | _,.boundary _ _ => .lift none
termination_by structural _ term => term

def literalTypes : Resolved s → List Closed
  | .lit b => [.base b]
  | .emptyRecord => [.exactEmpty]
  | .var _ | .boundary _ _ => []
  | .lam a | .request _ a | .field _ a | .fst a | .snd a | .variant _ a => literalTypes a
  | .app a b | .letE a b | .pair a b | .record _ a b => literalTypes a ++ literalTypes b
  | .branch a b c | .handler _ _ a b c => literalTypes a ++ literalTypes b ++ literalTypes c

def orderedPool (guided : Bool) (i : Input s) : List Closed :=
  if guided then (literalTypes i.body ++ poolOf i).eraseDups else poolOf i

theorem original_candidates_retained (guided : Bool) (i : Input s) (c : Closed)
    (h : c ∈ poolOf i) : c ∈ orderedPool guided i := by
  cases guided <;> simp [orderedPool, h]

def builtin (cut : Nat) (guided : Bool) (i : Input s) : Search (C694.Positive i) := do
  let got ← verify i.declarations cut (orderedPool guided i) (i.context.map (external s)) i.body
  match got with
  | ⟨out,typed⟩ => return ⟨out.model,by
    rw [C693.GroundSchema.interpret_schema, context_exact i] at typed
    exact typed⟩

def probe (cut credit : Nat) (guided : Bool) (i : Input s) : Nat × Option (C694.Positive i) :=
  (builtin cut guided i).first credit

theorem credit_bounded (cut credit : Nat) (guided : Bool) (i : Input s) :
    (probe cut credit guided i).1 ≤ credit :=
  Search.first_decreases _ _

end Yulang.I144.C695.Bounded
