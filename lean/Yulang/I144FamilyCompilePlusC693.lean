import Yulang.I144UniformAnnotationLeC693

namespace Yulang.I144.C693.GenericFamily
open Yulang.I144.C692
open CommonEffectRequestGeneration (Computation Permission)
open Yulang.I141.C675 (Resolved)

variable {table : List (Decl n)} {Γ : Decoder n s E}

def chooseHandlerPlus (c : Resolved s) (perm : Permission) (op : Nat)
    (act : Packet table E Γ a) (ret : Packet table (Computation × E) (monoΓ Γ) b)
    (arm : Packet table (Computation × (Computation × E)) (monoΓ (monoΓ Γ)) c.embed) :
    (slot : Option (Decl n)) → table[op]? = slot →
      Option (Packet table E Γ (.handler perm op a b c.embed))
  | none, _ => none
  | some r, h =>
    match discoverPlus (table := table) r c with
    | some cert =>
      if yes : perm.allows r.key = true then some (certifiedHandler perm op r h cert yes act ret arm)
      else some (dead Γ (.handler perm op a b c.embed)
        (denied_no_typing (Γ := Γ) perm op r h (Bool.eq_false_iff.mpr yes)))
    | none => chooseHandler perm op act ret arm (some r) h

def compilePlus : {E : Type} → (env : List (Slot table s E)) → (t : Resolved s) →
    Option (Packet table E (decode env) t.embed)
  | _, env, .var j => var env j
  | _, env, .lit b => some (lit (decode env) b)
  | _, env, .emptyRecord => some (emptyRecord (decode env))
  | _, env, .lam body =>
    (compilePlus (mono env) body).map (fun p => lambda (castEnv (mono_decode env) p))
  | _, env, .letE a b => do
    let p ← compilePlus env a
    if pure : pureValue a = true then
      (compilePlus (pushSaved env p) b).map (fun q => provedPureLet pure p (castEnv (pushSaved_eq env p) q))
    else do
      let mon ← compilePlus (mono env) b
      chooseLet p (castEnv (mono_decode env) mon) (fun _ =>
        (compilePlus (pushSaved env p) b).map (castEnv (pushSaved_eq env p)))
  | _, env, .app f a => do return app (← compilePlus env f) (← compilePlus env a)
  | _, env, .branch g a b => do return branch (← compilePlus env g) (← compilePlus env a) (← compilePlus env b)
  | _, env, .pair a b => do return pair (← compilePlus env a) (← compilePlus env b)
  | _, env, .fst a => (compilePlus env a).map fst
  | _, env, .snd a => (compilePlus env a).map snd
  | _, env, .record tag a b => do return record tag (← compilePlus env a) (← compilePlus env b)
  | _, env, .field tag a => (compilePlus env a).map (field tag)
  | _, env, .variant tag a => (compilePlus env a).map (variant tag)
  | _, _, .boundary _ _ => none
  | _, env, .request op a => do
    let p ← compilePlus env a
    chooseRequest op p _ rfl
  | _, env, .handler perm op a b c => do
    let ap ← compilePlus env a
    let bp ← compilePlus (mono env) b
    let cp ← compilePlus (mono (mono env)) c
    let e₂ := Eq.trans (mono_decode (mono env)) (congrArg monoΓ (mono_decode env))
    chooseHandlerPlus c perm op ap (castEnv (mono_decode env) bp) (castEnv e₂ cp) _ rfl
termination_by structural _ _ t => t

theorem compilePlus_pure_let (env : List (Slot table s E)) (a b : Resolved s)
    (prune : pureValue a = true) :
    compilePlus env (.letE a b) =
      (compilePlus env a).bind (fun p =>
        (compilePlus (pushSaved env p) b).map (fun q => provedPureLet prune p (castEnv (pushSaved_eq env p) q))) := by
  simp only [compilePlus,prune,↓reduceDIte]
  rfl

def supportedHandlers (table : List (Decl n)) : Resolved s → Bool
  | .var _ | .lit _ | .emptyRecord => true
  | .lam a | .fst a | .snd a | .field _ a | .variant _ a | .boundary _ a | .request _ a =>
    supportedHandlers table a
  | .app a b | .letE a b | .pair a b | .record _ a b =>
    supportedHandlers table a && supportedHandlers table b
  | .branch g a b => supportedHandlers table g && supportedHandlers table a && supportedHandlers table b
  | .handler _ op a b c =>
    (((table[op]?).map (fun r => (decide (r.locals = 0) || (discoverPlus (table := table) r c).isSome))).getD true) &&
      supportedHandlers table a && supportedHandlers table b && supportedHandlers table c

end Yulang.I144.C693.GenericFamily
