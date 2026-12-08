import Yulang.I144UniversalShadowHandlerC695
import Yulang.I144FamilyCoveragePlusC693

namespace Yulang.I144.C695.ShadowPolicy
open Yulang.I144.C692
open C693.GenericFamily
open C694.FiniteCover (Cover sampleHandler)
open Shadow (Readout pendingHandler)
open CommonEffectRequestGeneration (Computation Permission)
open Yulang.I141.C675 (Resolved)

variable {table : List (Decl n)} {Γ : Decoder n s E}

abbrev ArmPolicy (table : List (Decl n)) (s : Nat) :=
  (r : Decl n) → (c : Resolved s) → Option (Cover table r c ⊕ Readout r c)

def chooseWith (policy : ArmPolicy table s) (c : Resolved s) (perm : Permission) (op : Nat)
    (act : Packet table E Γ a) (ret : Packet table (Computation × E) (monoΓ Γ) b)
    (arm : Packet table (Computation × (Computation × E)) (monoΓ (monoΓ Γ)) c.embed) :
    (slot : Option (Decl n)) → table[op]? = slot →
      Option (Packet table E Γ (.handler perm op a b c.embed))
  | none, _ => none
  | some r, h =>
    match policy r c with
    | some cert =>
      if yes : perm.allows r.key = true then
        match cert with
        | .inl finite => some (sampleHandler perm op r h finite yes act ret arm)
        | .inr pending => some (pendingHandler perm op r h pending yes act ret)
      else some (dead Γ (.handler perm op a b c.embed)
        (denied_no_typing (Γ := Γ) perm op r h (Bool.eq_false_iff.mpr yes)))
    | none => chooseHandler perm op act ret arm (some r) h

def compileWith (policy : ArmPolicy table s) : {E : Type} → (env : List (Slot table s E)) → (t : Resolved s) →
    Option (Packet table E (decode env) t.embed)
  | _, env, .var j => var env j
  | _, env, .lit b => some (lit (decode env) b)
  | _, env, .emptyRecord => some (emptyRecord (decode env))
  | _, env, .lam body =>
    (compileWith policy (mono env) body).map (fun p => lambda (castEnv (mono_decode env) p))
  | _, env, .letE a b => do
    let p ← compileWith policy env a
    if pure : pureValue a = true then
      (compileWith policy (pushSaved env p) b).map (fun q => provedPureLet pure p (castEnv (pushSaved_eq env p) q))
    else do
      let mon ← compileWith policy (mono env) b
      chooseLet p (castEnv (mono_decode env) mon) (fun _ =>
        (compileWith policy (pushSaved env p) b).map (castEnv (pushSaved_eq env p)))
  | _, env, .app f a => do return app (← compileWith policy env f) (← compileWith policy env a)
  | _, env, .branch g a b => do return branch (← compileWith policy env g) (← compileWith policy env a) (← compileWith policy env b)
  | _, env, .pair a b => do return pair (← compileWith policy env a) (← compileWith policy env b)
  | _, env, .fst a => (compileWith policy env a).map fst
  | _, env, .snd a => (compileWith policy env a).map snd
  | _, env, .record tag a b => do return record tag (← compileWith policy env a) (← compileWith policy env b)
  | _, env, .field tag a => (compileWith policy env a).map (field tag)
  | _, env, .variant tag a => (compileWith policy env a).map (variant tag)
  | _, _, .boundary _ _ => none
  | _, env, .request op a => do
    let p ← compileWith policy env a
    chooseRequest op p _ rfl
  | _, env, .handler perm op a b c => do
    let ap ← compileWith policy env a
    let bp ← compileWith policy (mono env) b
    let cp ← compileWith policy (mono (mono env)) c
    let e₂ := Eq.trans (mono_decode (mono env)) (congrArg monoΓ (mono_decode env))
    chooseWith policy c perm op ap (castEnv (mono_decode env) bp) (castEnv e₂ cp) _ rfl
termination_by structural _ _ t => t

theorem compileWith_pure_let (policy : ArmPolicy table s) (env : List (Slot table s E)) (a b : Resolved s)
    (prune : pureValue a = true) :
    compileWith policy env (.letE a b) =
      (compileWith policy env a).bind (fun p =>
        (compileWith policy (pushSaved env p) b).map (fun q => provedPureLet prune p (castEnv (pushSaved_eq env p) q))) := by
  simp only [compileWith,prune,↓reduceDIte]
  rfl

def supportedWith (table : List (Decl n)) (policy : ArmPolicy table s) : Resolved s → Bool
  | .var _ | .lit _ | .emptyRecord => true
  | .lam a | .fst a | .snd a | .field _ a | .variant _ a | .boundary _ a | .request _ a =>
    supportedWith table policy a
  | .app a b | .letE a b | .pair a b | .record _ a b =>
    supportedWith table policy a && supportedWith table policy b
  | .branch g a b => supportedWith table policy g && supportedWith table policy a && supportedWith table policy b
  | .handler _ op a b c =>
    (((table[op]?).map (fun r => (decide (r.locals = 0) || (policy r c).isSome))).getD true) &&
      supportedWith table policy a && supportedWith table policy b && supportedWith table policy c

end Yulang.I144.C695.ShadowPolicy
