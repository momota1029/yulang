import Yulang.I144SyntacticPurityC693

namespace Yulang.I144.C693.GenericFamily
open Yulang.I144.C692
open CommonEffectRecursiveSource (Typing)
open CommonEffectRequestGeneration (Computation Permission)
open Yulang.I143.C688 Yulang.I143.C689
open Yulang.I141.C675 (Resolved)

variable {table : List (Decl n)} {Γ : Decoder n s E}

def chooseRequest (op : Nat) (p : Packet table E Γ a) :
    (slot : Option (Decl n)) → table[op]? = slot → Option (Packet table E Γ (.request op a))
  | none, _ => none
  | some r, h => some (request op r h p)

def chooseHandler (perm : Permission) (op : Nat) (act : Packet table E Γ a)
    (ret : Packet table (Computation × E) (monoΓ Γ) b)
    (arm : Packet table (Computation × (Computation × E)) (monoΓ (monoΓ Γ)) c) :
    (slot : Option (Decl n)) → table[op]? = slot →
      Option (Packet table E Γ (.handler perm op a b c))
  | none, _ => none
  | some r, h =>
    if yes : perm.allows r.key = true then
      if zero : r.locals = 0 then some (handler perm op r h zero yes act ret arm) else none
    else some (dead Γ (.handler perm op a b c)
      (denied_no_typing (Γ := Γ) perm op r h (Bool.eq_false_iff.mpr yes)))

def chooseLet (p : Packet table E Γ a) (mon : Packet table (Computation × E) (monoΓ Γ) b)
    (pol : Unit → Option (Packet table E (polyΓ Γ a) b)) : Option (Packet table E Γ (.letE a b)) :=
  if yes : a.isValue = true then (pol ()).map (fun poly => generalLet p poly mon yes)
  else some (computedLet p mon (Bool.eq_false_iff.mpr yes))

def compile : {E : Type} → (env : List (Slot table s E)) → (t : Resolved s) →
    Option (Packet table E (decode env) t.embed)
  | _, env, .var j => var env j
  | _, env, .lit b => some (lit (decode env) b)
  | _, env, .emptyRecord => some (emptyRecord (decode env))
  | _, env, .lam body =>
    (compile (mono env) body).map (fun p => lambda (castEnv (mono_decode env) p))
  | _, env, .letE a b => do
    let p ← compile env a
    if pure : pureValue a = true then
      (compile (pushSaved env p) b).map (fun q => provedPureLet pure p (castEnv (pushSaved_eq env p) q))
    else do
      let mon ← compile (mono env) b
      chooseLet p (castEnv (mono_decode env) mon) (fun _ =>
        (compile (pushSaved env p) b).map (castEnv (pushSaved_eq env p)))
  | _, env, .app f a => do return app (← compile env f) (← compile env a)
  | _, env, .branch g a b => do return branch (← compile env g) (← compile env a) (← compile env b)
  | _, env, .pair a b => do return pair (← compile env a) (← compile env b)
  | _, env, .fst a => (compile env a).map fst
  | _, env, .snd a => (compile env a).map snd
  | _, env, .record tag a b => do return record tag (← compile env a) (← compile env b)
  | _, env, .field tag a => (compile env a).map (field tag)
  | _, env, .variant tag a => (compile env a).map (variant tag)
  | _, _, .boundary _ _ => none
  | _, env, .request op a => do
    let p ← compile env a
    chooseRequest op p _ rfl
  | _, env, .handler perm op a b c => do
    let ap ← compile env a
    let bp ← compile (mono env) b
    let cp ← compile (mono (mono env)) c
    let e₂ := Eq.trans (mono_decode (mono env)) (congrArg monoΓ (mono_decode env))
    chooseHandler perm op ap (castEnv (mono_decode env) bp) (castEnv e₂ cp) _ rfl
termination_by structural _ _ t => t

theorem compile_pure_let (env : List (Slot table s E)) (a b : Resolved s)
    (prune : pureValue a = true) :
    compile env (.letE a b) =
      (compile env a).bind (fun p =>
        (compile (pushSaved env p) b).map (fun q => provedPureLet prune p (castEnv (pushSaved_eq env p) q))) := by
  simp only [compile,prune,↓reduceDIte]
  rfl

def zeroHandlers (table : List (Decl n)) : Resolved s → Bool
  | .var _ | .lit _ | .emptyRecord => true
  | .lam a | .fst a | .snd a | .field _ a | .variant _ a | .boundary _ a | .request _ a =>
    zeroHandlers table a
  | .app a b | .letE a b | .pair a b | .record _ a b =>
    zeroHandlers table a && zeroHandlers table b
  | .branch g a b => zeroHandlers table g && zeroHandlers table a && zeroHandlers table b
  | .handler _ op a b c =>
    (((table[op]?).map (fun r => decide (r.locals = 0))).getD true) &&
      zeroHandlers table a && zeroHandlers table b && zeroHandlers table c

theorem zeroHandlers_of_table (table : List (Decl n)) (t : Resolved s)
    (zero : ∀ r ∈ table, r.locals = 0) : zeroHandlers table t = true := by
  induction t with
  | var | lit | emptyRecord => rfl
  | lam _ ih | fst _ ih | snd _ ih | field _ _ ih | variant _ _ ih | boundary _ _ ih | request _ _ ih =>
    exact ih
  | app _ _ h₁ h₂ | letE _ _ h₁ h₂ | pair _ _ h₁ h₂ | record _ _ _ h₁ h₂ =>
    simp [zeroHandlers,h₁,h₂]
  | branch _ _ _ h₁ h₂ h₃ => simp [zeroHandlers,h₁,h₂,h₃]
  | handler p op a b c ha hb hc =>
    cases h : table[op]? with
    | none => simp [zeroHandlers,h,ha,hb,hc]
    | some r =>
      have loc := zero r (List.mem_of_getElem? h)
      simp [zeroHandlers,h,ha,hb,hc,loc]

end Yulang.I144.C693.GenericFamily
