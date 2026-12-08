import Yulang.I144NestedWitnessLexicalC692

/-! Checked prospective internal entry, separate from all fixed predicates.
Distinct lexical slots can carry different saved-lambda descriptors.
A dynamic saved value may vary with its captured environment while its
local witness type stays fixed by syntax. No source rule or F is changed. -/

namespace Yulang.I144.C692.SavedPreview
open C691
open CommonEffectRecursiveSource (Typing Binding BindingTyping Expr)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C688 Yulang.I143.C689
open Yulang.I141.C675 (Resolved)

structure Saved (table : List (SymbolicCenter.Ref n)) where
  body : Resolved 1
  capture : (Fin n → Common.Ty) → List (Binding 1)
  Local : Type
  accepts : (Fin n → Common.Ty) → Computation → Local → Prop
  reading : (Fin n → Common.Ty) → Computation → Local → Computation
  body_exact : ∀ v a out, Typing (SymbolicTyping.semantics table v) (.mono a :: capture v) body.embed out ↔
      ∃ w : Local, accepts v a w ∧ Comp.le Common.model (reading v a w) out

def ofWitness {table : List (SymbolicCenter.Ref n)} {f body : Resolved 1}
    {q : OpenBody.Packet table (m+1) f} {mask : Fin k → Bool}
    (p : PolyWitness.Packet q (PolyWitness.monoPush mask) body)
    (cap : (Fin n → Common.Ty) → Fin m → Computation)
    (localEnv : (Fin n → Common.Ty) → Fin k → Computation) : Saved table where
  body := body
  capture := fun v => PolyBody.binds f (cap v) mask (localEnv v)
  Local := p.code.Params
  accepts := fun v a w => p.code.Holds q.code v (cap v) (argumentEnv a (localEnv v)) w
  reading := fun v a w => p.code.read q.code v (cap v) (argumentEnv a (localEnv v)) w
  body_exact := fun v a out => by
    have h := p.exact v (cap v) (argumentEnv a (localEnv v)) out
    rw [PolyWitness.binds_push] at h
    exact h

variable {table : List (SymbolicCenter.Ref n)}
def binding (q : Saved table) (v : Fin n → Common.Ty) : Binding 1 :=
  .poly (.lam q.body.embed) (q.capture v)

def closure (q : Saved table) (v : Fin n → Common.Ty) (a : Computation) (w : q.Local) : Computation :=
  pure (Comp.arrow Common.model a (q.reading v a w))

theorem value_exact (q : Saved table) (v : Fin n → Common.Ty) (out : Computation) :
    BindingTyping (SymbolicTyping.semantics table v) (binding q v) out ↔
    ∃ a w, q.accepts v a w ∧ Comp.le Common.model (closure q v a w) out := by
  rw [binding,BindingTyping.poly_iff,Typing.lam_iff]
  constructor
  · rintro ⟨⟨a,y,body,above⟩,row⟩
    obtain ⟨w,ready,le⟩ := (q.body_exact v a y).mp body
    have pairLe : Comp.le Common.model (closure q v a w) (pure (Comp.arrow Common.model a y)) :=
      ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_refl _,Common.rowLe_refl _,le.1,le.2⟩,Common.rowEmpty_le _⟩
    exact ⟨a,w,ready,⟨(le_trans _ _ _ pairLe above).1,row⟩⟩
  · rintro ⟨a,w,ready,above⟩
    exact ⟨⟨a,q.reading v a w,(q.body_exact v a _).mpr ⟨w,ready,comp_refl _⟩,
      ⟨above.1,Common.rowEmpty_le _⟩⟩,above.2⟩

theorem call_exact (q : Saved table) (v : Fin n → Common.Ty) (caller : List (Binding 1))
    (argument : Expr 1) (slot : Nat) (lookup : caller[slot]? = some (binding q v))
    (Arg : Type) (ready : Arg → Prop) (read : Arg → Computation)
    (arg_exact : ∀ o, Typing (SymbolicTyping.semantics table v) caller argument o ↔
      ∃ a, ready a ∧ Comp.le Common.model (read a) o) (out : Computation) :
    Typing (SymbolicTyping.semantics table v) caller (.app (.var slot) argument) out ↔
      ∃ a, ready a ∧ ∃ b, q.accepts v (read a) b ∧
        Comp.le Common.model (q.reading v (read a) b) out := by
  exact (NestedWitnessLexical.lexical_with_argument_witness _ _ _ _ _ _ lookup Arg ready read arg_exact out).trans
    (exists_congr fun a => and_congr Iff.rfl (q.body_exact v (read a) out))

inductive Slot (table : List (SymbolicCenter.Ref n)) (E : Type) where
  | mono (value : (Fin n → Common.Ty) → E → Computation)
  | poly (closure : E → Saved table)

def Slot.decode : Slot table E → (Fin n → Common.Ty) → E → Binding 1
  | .mono value, v, e => .mono (value v e)
  | .poly family, v, e => binding (family e) v

def bindings (env : List (Slot table E)) (v : Fin n → Common.Ty) (e : E) : List (Binding 1) :=
  env.map (fun slot => slot.decode v e)

structure VarPacket (table : List (SymbolicCenter.Ref n)) (env : List (Slot table E)) (j : Nat) where
  Param : Type
  valid : (v : Fin n → Common.Ty) → E → Param → Prop
  read : (v : Fin n → Common.Ty) → E → Param → Computation
  exact : ∀ v e result, Typing (SymbolicTyping.semantics table v) (bindings env v e) (.var j) result ↔
    ∃ p, valid v e p ∧ Comp.le Common.model (read v e p) result

theorem lookup_by_slot (env : List (Slot table E)) (j : Nat) (s : Slot table E) (found : env[j]? = some s)
    (v : Fin n → Common.Ty) (e : E) (out : Computation) :
    Typing (SymbolicTyping.semantics table v) (bindings env v e) (.var j) out ↔
      BindingTyping (SymbolicTyping.semantics table v) (s.decode v e) out := by
  rw [Typing.var_iff,CommonEffectRecursiveSource.BindingLookup]
  have same : (bindings env v e)[j]? = some (s.decode v e) := by
    simp [bindings,List.getElem?_map,found]
  rw [same]
  constructor
  · rintro ⟨a,h,t⟩
    obtain rfl := Option.some.inj h.symm
    exact t
  · intro h
    exact ⟨_,rfl,h⟩

def monoSlot {env : List (Slot table E)} (value : (Fin n → Common.Ty) → E → Computation)
    (hit : env[j]? = some (.mono value)) : VarPacket table env j :=
  ⟨Unit,fun _ _ _ => True,fun v e _ => value v e,fun v e out =>
    (lookup_by_slot env j (.mono value) hit v e out).trans
      ((BindingTyping.mono_iff _ _ _).trans
        ⟨fun h => ⟨(),trivial,h⟩,fun ⟨_,_,h⟩ => h⟩)⟩

/- The witness type of a runtime closure must be uniform in the dynamic
environment. The purely semantic Slot.poly above deliberately permits
more than that; wrapping a family with a fixed local type gives the actual
indexed implementation condition without using a result as input. -/
structure UniformSaved (table : List (SymbolicCenter.Ref n)) (E : Type) where
  Local : Type
  get : E → Saved table
  uniform : ∀ e, (get e).Local = Local

def bindUniform (p : UniformSaved table E) : Slot table E := .poly p.get

def polySlot {env : List (Slot table E)} (family : UniformSaved table E)
    (hit : env[j]? = some (bindUniform family)) : VarPacket table env j :=
  ⟨Computation × family.Local,
   fun v e p => (family.get e).accepts v p.1 (cast (family.uniform e).symm p.2),
   fun v e p => closure (family.get e) v p.1 (cast (family.uniform e).symm p.2),
   by
    intro v e out
    apply (lookup_by_slot env j (bindUniform family) hit v e out).trans
    constructor
    · intro h
      obtain ⟨a,w,ready,below⟩ := (value_exact (family.get e) v out).mp h
      refine ⟨⟨a,cast (family.uniform e) w⟩, ?_⟩
      simpa using And.intro ready below
    · rintro ⟨⟨a,w⟩,ready,below⟩
      exact (value_exact (family.get e) v out).mpr ⟨a,_,ready,below⟩⟩

inductive RuntimeSlot (table : List (SymbolicCenter.Ref n)) (E : Type) where
  | ordinary (value : (Fin n → Common.Ty) → E → Computation)
  | generalized (value : UniformSaved table E)

def RuntimeSlot.toSlot : RuntimeSlot table E → Slot table E
  | .ordinary p => .mono p
  | .generalized p => bindUniform p

def compileSelection (env : List (RuntimeSlot table E)) (j : Nat) :
    (slot : Option (RuntimeSlot table E)) → env[j]? = slot →
      Option (VarPacket table (env.map RuntimeSlot.toSlot) j)
  | none, _ => none
  | some (.ordinary point), hit => some (monoSlot point (by simp [List.getElem?_map,hit,RuntimeSlot.toSlot]))
  | some (.generalized fam), hit => some (polySlot fam (by simp [List.getElem?_map,hit,RuntimeSlot.toSlot]))

def compileVar (env : List (RuntimeSlot table E)) (j : Nat) :
    Option (VarPacket table (env.map RuntimeSlot.toSlot) j) := compileSelection env j _ rfl

theorem selection_presence (env : List (RuntimeSlot table E)) (j : Nat) (slot)
    (found : env[j]? = slot) : (compileSelection env j slot found).isSome = slot.isSome := by
  cases slot with
  | none => rfl
  | some v => cases v <;> rfl

theorem actual_presence (env : List (RuntimeSlot table E)) (j : Nat) :
    (compileVar env j).isSome = env[j]?.isSome := selection_presence env j _ rfl

theorem actual_var_exact (env : List (RuntimeSlot table E)) (j : Nat)
    (p : VarPacket table (env.map RuntimeSlot.toSlot) j) (_actual : compileVar env j = some p)
    (v : Fin n → Common.Ty) (e : E) (out : Computation) :
    Typing (SymbolicTyping.semantics table v) (bindings (env.map RuntimeSlot.toSlot) v e) (.var j) out ↔
      ∃ w, p.valid v e w ∧ Comp.le Common.model (p.read v e w) out :=
  p.exact v e out
structure TermPacket (table : List (SymbolicCenter.Ref n)) (env : List (RuntimeSlot table E)) (term : Expr 1) where
  Params : Type
  valid : (Fin n → Common.Ty) → E → Params → Prop
  read : (Fin n → Common.Ty) → E → Params → Computation
  exact : ∀ v e out, Typing (SymbolicTyping.semantics table v)
      (bindings (env.map RuntimeSlot.toSlot) v e) term out ↔
    ∃ w, valid v e w ∧ Comp.le Common.model (read v e w) out

def TermPacket.var {env : List (RuntimeSlot table E)}
    (p : VarPacket table (env.map RuntimeSlot.toSlot) j) : TermPacket table env (.var j) :=
  ⟨p.Param,p.valid,p.read,p.exact⟩

def TermPacket.lit (env : List (RuntimeSlot table E)) (b : Inference.Base) : TermPacket table env (.lit b) :=
  ⟨Unit,fun _ _ _ => True,fun _ _ _ => pure (.base b),fun _ _ _ =>
    (Typing.lit_iff _ _ _ _).trans ⟨fun h => ⟨(),trivial,h⟩,fun ⟨_,_,h⟩ => h⟩⟩

def TermPacket.polyCall {env : List (RuntimeSlot table E)} (j : Nat)
    (fam : UniformSaved table E) (slot : env[j]? = some (.generalized fam))
    (arg : TermPacket table env x) : TermPacket table env (.app (.var j) x) :=
  ⟨arg.Params × fam.Local,
   fun v e p => arg.valid v e p.1 ∧
     (fam.get e).accepts v (arg.read v e p.1) (cast (fam.uniform e).symm p.2),
   fun v e p => (fam.get e).reading v (arg.read v e p.1) (cast (fam.uniform e).symm p.2),
   by
    intro v e out
    have found : (bindings (env.map RuntimeSlot.toSlot) v e)[j]? = some (binding (fam.get e) v) := by
      simp [bindings,List.getElem?_map,slot,RuntimeSlot.toSlot,bindUniform,Slot.decode]
    apply (call_exact (fam.get e) v _ x j found _ (arg.valid v e) (arg.read v e) (arg.exact v e) out).trans
    constructor
    · rintro ⟨a,aGood,b,bGood,result⟩
      refine ⟨⟨a,cast (fam.uniform e) b⟩,⟨aGood,?_⟩,?_⟩
      · simpa using bGood
      · simpa using result
    · rintro ⟨⟨a,b⟩,⟨aGood,bGood⟩,h⟩
      exact ⟨a,aGood,_,bGood,h⟩⟩

def callSelection (env : List (RuntimeSlot table E)) (j : Nat) (a : TermPacket table env x) :
    (slot : Option (RuntimeSlot table E)) → env[j]? = slot →
      Option (TermPacket table env (.app (.var j) x))
  | some (.generalized f), h => some (a.polyCall j f h)
  | _, _ => none

def compilePolyCall (env : List (RuntimeSlot table E)) (j : Nat) (a : TermPacket table env x) :
    Option (TermPacket table env (.app (.var j) x)) := callSelection env j a _ rfl

def RuntimeSlot.shift : RuntimeSlot table E → RuntimeSlot table (Computation × E)
  | .ordinary value => .ordinary (fun v e => value v e.2)
  | .generalized f => .generalized ⟨f.Local,fun e => f.get e.2,fun e => f.uniform e.2⟩

def pushMono (env : List (RuntimeSlot table E)) : List (RuntimeSlot table (Computation × E)) :=
  .ordinary (fun _ e => e.1) :: env.map RuntimeSlot.shift

abbrev runtimeBindings (env : List (RuntimeSlot table E)) (v : Fin n → Common.Ty) (e : E) :=
  bindings (env.map RuntimeSlot.toSlot) v e

theorem bindings_push (env : List (RuntimeSlot table E)) (v : Fin n → Common.Ty) (a : Computation) (e : E) :
    runtimeBindings (pushMono env) v (a,e) = .mono a :: runtimeBindings env v e := by
  change .mono a :: runtimeBindings (env.map RuntimeSlot.shift) v (a,e) = _
  congr 1
  induction env with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [runtimeBindings,bindings,List.map_cons,RuntimeSlot.shift,RuntimeSlot.toSlot,bindUniform,Slot.decode,List.cons.injEq,true_and] at *
    all_goals exact ih

def asSaved {env : List (RuntimeSlot table E)} {b : Resolved 1}
    (rhs : TermPacket table (pushMono env) b.embed) : UniformSaved table E where
  Local := rhs.Params
  get e :=
    { body := b
      capture := fun v => runtimeBindings env v e
      Local := rhs.Params
      accepts := fun v a w => rhs.valid v (a,e) w
      reading := fun v a w => rhs.read v (a,e) w
      body_exact := fun v a out => by simpa only [bindings_push] using rhs.exact v (a,e) out }
  uniform _ := rfl

def pushPoly (env : List (RuntimeSlot table E)) (f : UniformSaved table E) : List (RuntimeSlot table E) :=
  .generalized f :: env

def TermPacket.lambda {env : List (RuntimeSlot table E)} {b : Resolved 1}
    (rhs : TermPacket table (pushMono env) b.embed) : TermPacket table env (.lam b.embed) :=
  ⟨Computation × rhs.Params,
   fun v e p => rhs.valid v (p.1,e) p.2,
   fun v e p => closure ((asSaved rhs).get e) v p.1 p.2,
   by
     intro v e out
     have localExact (a z) := rhs.exact v (a,e) z
     simp only [bindings_push] at localExact
     rw [Typing.lam_iff]
     constructor
     · rintro ⟨a,z,typed,wide⟩
       obtain ⟨w,h,sub⟩ := (localExact a z).mp typed
       refine ⟨⟨a,w⟩,h,le_trans _ _ _ ⟨?_,Common.rowEmpty_le _⟩ wide⟩
       exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
         ⟨Common.subtype_refl _,Common.rowLe_refl _,sub.1,sub.2⟩
     · rintro ⟨⟨a,w⟩,ready,above⟩
       exact ⟨a,_,(localExact a _).mpr ⟨w,ready,comp_refl _⟩,above⟩⟩

def TermPacket.polyLet {env : List (RuntimeSlot table E)} {b c : Resolved 1}
    (rhs : TermPacket table (pushMono env) b.embed)
    (continuation : TermPacket table (pushPoly env (asSaved rhs)) c.embed) :
    TermPacket table env (.letE (.lam b.embed) c.embed) :=
  ⟨rhs.Params × continuation.Params,
   fun v e pair => rhs.valid v (leastComputation,e) pair.1 ∧ continuation.valid v e pair.2,
   fun v e pair => continuation.read v e pair.2,
   by
     intro v e out
     let S := SymbolicTyping.semantics table v
     let Γ := runtimeBindings env v e
     let r : Expr 1 := .lam b.embed
     change Typing S Γ (.letE r c.embed) out ↔ _
     have exactR (out : Computation) :
         Typing S (.mono leastComputation :: Γ) b.embed out ↔
           ∃ w, rhs.valid v (leastComputation,e) w ∧ Comp.le Common.model (rhs.read v (leastComputation,e) w) out := by
       simpa only [bindings_push] using rhs.exact v (leastComputation,e) out
     have ready : (∃ a, Typing S Γ r (pure a)) ↔ ∃ w, rhs.valid v (leastComputation,e) w := by
       apply (NestedWitnessLexical.formation_at_bottom S Γ b.embed).trans
       exact ⟨fun ⟨o,h⟩ => let ⟨w,fit,_⟩ := (exactR o).mp h; ⟨w,fit⟩,
         fun ⟨w,fit⟩ => ⟨_,(exactR _).mpr ⟨w,fit,comp_refl _⟩⟩⟩
     have original := ValueLet.pureable_value_has_only_one_semantic_branch S Γ r c.embed rfl
       (C690.LetComposition.lambda_purifies S Γ _) out
     have use := continuation.exact v e out
     exact original.trans ((and_congr ready use).trans
       ⟨fun ⟨⟨w,x⟩,p,y,z⟩ => ⟨(w,p),⟨x,y⟩,z⟩,fun ⟨⟨w,p⟩,⟨x,y⟩,z⟩ => ⟨⟨w,x⟩,p,y,z⟩⟩)⟩

def TermPacket.pair {env : List (RuntimeSlot table E)}
    (l : TermPacket table env a) (r : TermPacket table env b) : TermPacket table env (.pair a b) :=
  ⟨l.Params × r.Params,fun v e p => l.valid v e p.1 ∧ r.valid v e p.2,
   fun v e p => C690.FamilySemantics.productComp (l.read v e p.1) (r.read v e p.2),
   by
     intro v e out
     constructor
     · intro typed
       obtain ⟨a,b,lt,rt,wide⟩ := (Typing.pair_iff _ _ _ _ _).mp typed
       obtain ⟨x,hx,bx⟩ := (l.exact v e a).mp lt
       obtain ⟨y,hy,by'⟩ := (r.exact v e b).mp rt
       refine ⟨(x,y),⟨hx,hy⟩,le_trans _ _ _ ?_ wide⟩
       exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨bx.1,by'.1⟩,
         fun k h => h.elim (fun e => .inl (bx.2 k e)) (fun e => .inr (by'.2 k e))⟩
     · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,above⟩
       exact .pair ((l.exact v e _).mpr ⟨x,hx,comp_refl _⟩)
         ((r.exact v e _).mpr ⟨y,hy,comp_refl _⟩) above⟩

def TermPacket.app {env : List (RuntimeSlot table E)}
    (fn : TermPacket table env f) (arg : TermPacket table env a) : TermPacket table env (.app f a) :=
  ⟨PolyWitness.AppParameters fn.Params arg.Params,
   fun v e w => (fn.valid v e w.function ∧ arg.valid v e w.argument) ∧
      Comp.le Common.model (fn.read v e w.function) (Comp.arrow Common.model w.domain w.result,w.immediate) ∧
      Comp.le Common.model (arg.read v e w.argument) w.domain,
   fun _ _ w => (w.result.1,Common.rowJoin w.immediate w.result.2),
   by
     intro v e out
     constructor
     · intro typed
       obtain ⟨input,result,row,ft,xt,outBound⟩ := (Typing.app_iff _ _ _ _ _).mp typed
       obtain ⟨w,fw,fe⟩ := (fn.exact v e _).mp ft
       obtain ⟨p,pw,pe⟩ := (arg.exact v e _).mp xt
       exact ⟨⟨w,p,input,result,row⟩,⟨⟨fw,pw⟩,fe,pe⟩,outBound⟩
     · rintro ⟨p,⟨⟨fOk,xOk⟩,fcast,xcast⟩,wider⟩
       exact .app ((fn.exact v e _).mpr ⟨p.function,fOk,fcast⟩)
         ((arg.exact v e _).mpr ⟨p.argument,xOk,xcast⟩) wider⟩

def TermPacket.closed {env : List (RuntimeSlot table E)} {a : Resolved 1}
    (scope : C691.ScopeSupport.bounded 0 a = true) (p : C691.Composed.Packet table a) :
    TermPacket table env a.embed :=
  ⟨Unit,fun v _ _ => p.code.Holds v,fun v _ _ => p.code.read v,
   fun v e out =>
     (C691.ScopeSupport.closed_env _ a scope (runtimeBindings env v e) out).trans
      ((p.exact v out).trans ⟨fun h => ⟨(),h⟩,fun ⟨_,h⟩ => h⟩)⟩

def closedFallback (env : List (RuntimeSlot table E)) (t : Resolved 1) :
    Option (TermPacket table env t.embed) :=
  if h : C691.ScopeSupport.bounded 0 t = true then
    (C691.Composed.compile table t).map (TermPacket.closed h)
  else none

def compile : {E : Type} → (env : List (RuntimeSlot table E)) → (t : Resolved 1) →
    Option (TermPacket table env t.embed)
  | _, env, .var j => (compileVar env j).map TermPacket.var
  | _, env, .lit b => some (TermPacket.lit env b)
  | _, env, .lam a =>
    ((compile (pushMono env) a).map TermPacket.lambda).orElse fun _ => closedFallback env (.lam a)
  | _, env, .letE (.lam a) b => do
    let rhs ← compile (pushMono env) a
    let cont ← compile (pushPoly env (asSaved rhs)) b
    return TermPacket.polyLet rhs cont
  | _, env, .pair a b => do return TermPacket.pair (← compile env a) (← compile env b)
  | _, env, .app (.var j) a => do
    let arg ← compile env a
    (compilePolyCall env j arg).orElse fun _ => do
      return TermPacket.app (TermPacket.var (← compileVar env j)) arg
  | _, env, .app f a => do return TermPacket.app (← compile env f) (← compile env a)
  | _, env, t => closedFallback env t
termination_by structural _ _ t => t

def actualHetero : TermPacket PolyControls.tbl ([] : List (RuntimeSlot PolyControls.tbl Unit)) AliasBoundary.source.ast.embed :=
  (compile [] AliasBoundary.source.ast).get (by rfl)

theorem generated_hetero_packet :
    compile ([] : List (RuntimeSlot PolyControls.tbl Unit)) AliasBoundary.source.ast = some actualHetero := rfl

open C690.Fragment (Program)
open C690.Interface (Typed)

def makeScheme (i : SymbolicEntry.Input n)
    (p : TermPacket i.table ([] : List (RuntimeSlot i.table Unit)) i.ast.embed) :
    Scheme (Program.family (s := s) i) where
  Params v := {w : p.Params // p.valid v () w}
  instantiate v w := p.read v () w.val
  sound v w := (p.exact v () _).mpr ⟨w.val,w.property,comp_refl _⟩

theorem scheme_exact (i : SymbolicEntry.Input n)
    (p : TermPacket i.table ([] : List (RuntimeSlot i.table Unit)) i.ast.embed)
    (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := s) i) v out ↔ (makeScheme (s := s) i p).Up v out :=
  (p.exact v () out).trans ⟨fun ⟨w,h,l⟩ => ⟨⟨w,h⟩,l⟩,fun ⟨w,l⟩ => ⟨w.val,w.property,l⟩⟩

inductive Outcome : Program s n → Type 1 where
  | old {i : Program s n} : AliasEntry.Outcome i → Outcome i
  | indexed (i : SymbolicEntry.Input n)
      (p : TermPacket i.table ([] : List (RuntimeSlot i.table Unit)) i.ast.embed) : Outcome (Program.family i)

def Outcome.answers : {i : Program s n} → Outcome i → List (Scheme i)
  | _, .old b => b.results
  | _, .indexed i p => [makeScheme i p]

def resume (i : SymbolicEntry.Input n) (past : AliasEntry.Outcome (Program.family (s := s) i)) :
    Outcome (Program.family (s := s) i) :=
  match past with
  | .inherited (.residual _ _) =>
    match compile ([] : List (RuntimeSlot i.table Unit)) i.ast with
    | some p => .indexed i p
    | none => .old past
  | _ => .old past

def candidate (i : Program s n) : Outcome i :=
  match i with
  | .ground g => .old (AliasEntry.candidate (.ground g))
  | .family x => resume x (AliasEntry.candidate (.family x))

theorem actualHetero_entry :
    candidate AliasBoundary.program = .indexed AliasBoundary.source actualHetero := by
  change resume AliasBoundary.source (AliasEntry.candidate AliasBoundary.program) = _
  rw [AliasBoundary.actual_pending]
  rfl

theorem actualHetero_principal :
    ∃ a ∈ (candidate AliasBoundary.program).answers, ∀ v out, Typed AliasBoundary.program v out ↔ a.Up v out := by
  rw [actualHetero_entry]
  exact ⟨_,List.mem_singleton_self _,scheme_exact AliasBoundary.source actualHetero⟩

theorem actualHetero_inhabited_at_every_center (v : Fin 1 → Common.Ty) :
    ∃ a ∈ (candidate AliasBoundary.program).answers, ∃ out, a.Up v out := by
  obtain ⟨a,member,equiv⟩ := actualHetero_principal
  obtain ⟨out,typed⟩ := AliasBoundary.declaratively_inhabited v
  exact ⟨a,member,out,(equiv v out).mp typed⟩

def Outcome.rejects : {i : Program s n} → Outcome i → Bool
  | _, .old o => AliasRejection.rejected o
  | _, .indexed _ _ => false

theorem reject_sound (i : Program s n) (o : Outcome i) (no : o.rejects = true) : ∀ v out, ¬ Typed i v out := by
  cases o with
  | old o => exact AliasRejection.reject_safe i o no
  | indexed => contradiction

namespace Remaining
open CommonEffectRecursiveSource (SemanticSignature)
open EscapeControls (withF)
open PolyControls (tbl identity applyLocal sendAST)
open C690.Fragment (F)
open C690.Interface (Admissible)

-- The open variant is inside the stored lambda, not outside it.
def nestedRhs : Resolved 1 := .lam (.variant 17 (.app (.var 1) (.var 0)))

def raw : SymbolicEntry.Input 1 := ⟨tbl,.lam (.letE identity (.letE nestedRhs
  (.pair (.pair (applyLocal .int) (applyLocal .bool)) (.app sendAST (.var 2)))))⟩
def program : Program 1 1 := .family raw

def saved (Γ : List (Binding 1)) : List (Binding 1) := .poly nestedRhs.embed (withF Γ) :: withF Γ
def result (a : Computation) : Computation := (Common.model.variant 17 a.1,a.2)

theorem rhs_typed (S : List SemanticSignature) (Γ : List (Binding 1)) (a : Computation) :
    Typing S (withF Γ) nestedRhs.embed (pure (Comp.arrow Common.model a (result a))) := by
  have x : Typing S (.mono a :: Γ) (.var 0) a := .var rfl (.mono (comp_refl _))
  have call := (PolyEta.forward_body S Γ (withF Γ) (.var 0) 0 rfl a a).mpr x
  exact .lam (a := a) (.variant call (comp_refl _)) (comp_refl _)

theorem call_typed (S : List SemanticSignature) (Γ : List (Binding 1)) (b : Inference.Base) :
    Typing S (saved Γ) (applyLocal b).embed (result (pure (.base b))) := by
  let a : Computation := pure (.base b)
  have fn : Typing S (saved Γ) (.var 0) (pure (Comp.arrow Common.model a (result a))) :=
    .var rfl (.poly (rhs_typed S Γ a) (Common.rowEmpty_le _))
  exact .app fn (.lit (comp_refl a)) ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩

theorem typed_at_all_centers (v : Fin 1 → Common.Ty) : ∃ out, Typed program v out := by
  let S := SymbolicTyping.semantics tbl v
  let a := NestedInhabitation.closedArg v
  let Γ : List (Binding 1) := [.mono a]
  have fn := C690.CaptureTransport.closed_weakening (NestedInhabitation.send_at_center v) (saved Γ)
  have argument : Typing S (saved Γ) (.var 2) a := .var rfl (.mono (comp_refl _))
  have side : Typing S (saved Γ) (.app sendAST.embed (.var 2)) (NestedInhabitation.handled v) :=
    .app fn argument ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩
  have inner := Typing.pair (Typing.pair (call_typed S Γ .int) (call_typed S Γ .bool) (comp_refl _)) side (comp_refl _)
  have second := Typing.letValue rfl (rhs_typed S Γ a) inner
  exact ⟨_,.lam (a := a) (.letValue rfl (C691.RemainingBoundary.identity_at a) second) (comp_refl _)⟩

def packet : FamilyResidual.Packet raw := FamilyResidual.packet raw

theorem actual_unmodified_residual : candidate program = .old (.inherited (.residual raw packet)) := rfl

theorem admitted_gap : F program ∧ Admissible program ∧ (∀ v, ∃ out, Typed program v out) ∧
    (candidate program).answers = [] ∧ (candidate program).rejects = false :=
  ⟨by decide,C690.ValuationObstruction.program_admissible,typed_at_all_centers,
    by rw [actual_unmodified_residual]; rfl,by rw [actual_unmodified_residual]; rfl⟩
end Remaining

end Yulang.I144.C692.SavedPreview
