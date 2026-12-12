import Goal.SharedMonoCoverage
import Goal.BoundlessLet
import Goal.DefaultCase
import Goal.InlineCopy
import Goal.MixedMonoCoverage

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.BoundedValueLet

open Lexical LexicalLocality SharedMono SharedMonoLocality SharedMonoCoverage

def bank (env : Env) (rhs : Scheme) := max (Intro.signatureCapacity env.locals) rhs.parameters

abbrev size (env : Env) (rhs : Scheme) (e : Expr) := slots (bank env rhs) e

abbrev shift := @MixedMono.boundedShift
abbrev snapshot := @MixedMono.boundedPacket

/-- Every use gets a fresh image of the whole scheme, including every
boundary. No assignment is shared between separate value uses. -/
def reader {n : Nat} (rhs : Scheme) (start : Nat) : Option (Packet n) :=
  if room : start+rhs.parameters≤n then some (snapshot rhs start room) else none

theorem reader_shape {n : Nat} (rhs : Scheme) (start : Nat) (pack : Packet n)
    (read : reader rhs start = some pack) :
    ∃ room : start+rhs.parameters≤n, pack = snapshot rhs start room := by
  unfold reader at read
  split at read
  · exact ⟨_,(Option.some.inj read).symm⟩
  · contradiction

private theorem snapshot_agreement {n : Nat} (rhs : Scheme) (capacity : Nat)
    (enough : rhs.parameters≤capacity) (a b : Assignment n) :
    ReadAgreement capacity (reader rhs) a b := by
  intro start' pack read agreement
  obtain ⟨room,rfl⟩ := reader_shape rhs start' pack read
  let move := shift start' room
  have same : (fun p i => a p (move i)) = fun p i => b p (move i) := by
    funext p i
    have small := i.isLt
    have wider : capacity≤max 1 capacity := Nat.le_max_right _ _
    apply agreement p (move i)
    · change start'≤start'+i.val
      omega
    · change start'+i.val<start'+max 1 capacity
      omega
  refine ⟨?_,?_,by simp [snapshot,MixedMono.boundedPacket]⟩
  · change ((rhs.body.subst (fun _ i => .param (move i))).subst a) =
      ((rhs.body.subst (fun _ i => .param (move i))).subst b)
    rw [Apply.subst_rename,Apply.subst_rename,same]
  · intro x member
    obtain ⟨c,member,rfl⟩ := List.mem_map.mp member
    rw [Apply.holds_mapBound,Apply.holds_mapBound,same]

private theorem read_instance {n : Nat} (rhs : Scheme) (start : Nat) (pack : Packet n)
    (a : Assignment n) (ok : Intro.Compatible a)
    (read : reader rhs start = some pack) (hold : BoundModel a pack.bounds) :
    rhs.Instance (pack.body.subst a) := by
  obtain ⟨room,rfl⟩ := reader_shape rhs start pack read
  exact MixedMono.bounded_instance rhs start room a ok hold

private theorem install_instance {n : Nat} (rhs : Scheme) (start : Nat) (pack : Packet n)
    (seed : Assignment n) (ok : Intro.Compatible seed)
    (read : reader rhs start = some pack) (t : MonoTy) (inst : rhs.Instance t) :
    ∃ a, Model seed a 0 pack ∧ pack.body.subst a = t := by
  obtain ⟨room,rfl⟩ := reader_shape rhs start pack read
  exact MixedMono.bounded_install rhs start room seed ok 0 (Nat.zero_le _) [] t inst

def runLeaf (env : Env) (rhs : Scheme) (body : Expr) : Option Scheme :=
  match emitWith (n := size env rhs body) env (bank env rhs) (reader rhs) 0 0 body with
  | none => none
  | some pack =>
    let result : Scheme := ⟨size env rhs body,pack.bounds,pack.body⟩
    if pack.needs.isEmpty && LexicalWitness.hasWitness result then some result else none

private theorem run_leaf_shape (env : Env) (rhs : Scheme) (body : Expr) (out : Scheme)
    (returned : runLeaf env rhs body = some out) :
    ∃ pack : Packet (size env rhs body),
      emitWith env (bank env rhs) (reader rhs) 0 0 body = some pack ∧
        out = ⟨size env rhs body,pack.bounds,pack.body⟩ ∧ LexicalWitness.hasWitness out = true ∧ pack.needs=[] := by
  unfold runLeaf at returned
  cases built : emitWith (n := size env rhs body) env (bank env rhs) (reader rhs) 0 0 body with
  | none => simp [built] at returned
  | some pack =>
    by_cases witness : (pack.needs.isEmpty && LexicalWitness.hasWitness ⟨size env rhs body,pack.bounds,pack.body⟩) = true
    · simp [built,witness] at returned
      subst out
      have both : pack.needs=[] ∧ LexicalWitness.hasWitness ⟨size env rhs body,pack.bounds,pack.body⟩ = true := by
        simpa using witness
      exact ⟨pack,rfl,rfl,both.2,both.1⟩
    · simp [built,witness] at returned

abbrev binding (env : Env) (rhs : Expr) : Binding := .poly rhs (env.locals.map Binding.signature)

theorem run_leaf_sound (env : Env) (rhsExpr body : Expr) (rhs out : Scheme)
    (returned : runLeaf env rhs body = some out)
    (rhsSound : ∀ t, rhs.Instance t → Typing env rhsExpr t) :
    (∃ t, out.Instance t) ∧ ∀ t, out.Instance t →
      LocalTyping env.enums (scopeWith env (binding env rhsExpr)) body t := by
  obtain ⟨pack,built,rfl,witness,empty⟩ := run_leaf_shape env rhs body out returned
  refine ⟨LexicalWitness.witnessed _ witness,?_⟩
  intro t h
  obtain ⟨a,compatible,holds,rfl⟩ := h
  have typedSlot (start : Nat) (part : Packet (size env rhs body))
      (found : reader rhs start = some part) (bounds : BoundModel a part.bounds) :
      BindingTyping env.enums (binding env rhsExpr) (part.body.subst a) :=
    BindingTyping.poly (rhsSound _ (read_instance rhs start part a compatible found bounds))
  refine emitWith_sound env _ _ _ a compatible typedSlot body [] 0 pack built ?_ (by simp [empty])
  intro b mem
  cases b <;> exact holds _ mem

/-- Fresh per-use semantic models of a value RHS combine in the emitted
body packet before the solver is called. -/
theorem emitted_value_has_model (env : Env) (rhsExpr body : Expr) (rhs : Scheme)
    (packet : Packet (size env rhs body))
    (built : emitWith env (bank env rhs) (reader rhs) 0 0 body = some packet)
    (rhsPos : ∀ t, Typing env rhsExpr t → ∃ u, rhs.Instance u ∧ Subtype u t)
    (rhsNeg : ∀ d, LocalTyping env.enums (env.locals.map Binding.signature) rhsExpr d →
      ∃ u, rhs.Instance u ∧ Accepts CastTable.empty u d)
    (target : MonoTy) (typed : LocalTyping env.enums (scopeWith env (binding env rhsExpr)) body target) :
    ∃ u, packet.needs = [] ∧
      (⟨size env rhs body,packet.bounds,packet.body⟩ : Scheme).Instance u ∧ Subtype u target := by
  let a : Assignment (size env rhs body) := fun _ _ => .any
  have agreements : ReadingAgreement (bank env rhs) 0 a (reader rhs) :=
    fun left right _ _ => snapshot_agreement rhs _ (Nat.le_max_right _ _) left right
  have coversSlot : ReadingCoverage env.enums 0 a (reader rhs) (binding env rhsExpr) := by
    intro p typ h atIndex pack before found
    cases h with
    | poly source =>
      cases p with
      | producer =>
        obtain ⟨u,inst,below⟩ := rhsPos _ source
        obtain ⟨model,ready,eq⟩ := install_instance rhs atIndex pack a Intro.anyCompatible found u inst
        refine ⟨model,ready,?_⟩
        change Subtype (pack.body.subst model) typ
        rwa [eq]
      | demand =>
        obtain ⟨u,inst,fits⟩ := rhsNeg _ source
        obtain ⟨model,ready,eq⟩ := install_instance rhs atIndex pack a Intro.anyCompatible found u inst
        refine ⟨model,ready,?_⟩
        change Accepts CastTable.empty (pack.body.subst model) typ
        rwa [eq]
  have cap : ∀ s ∈ env.locals, s.parameters≤bank env rhs := fun s h =>
    Nat.le_trans (Intro.le_signatureCapacity s h) (Nat.le_max_left _ _)
  have covered := coversWith (bank env rhs) (size env rhs body) 0 a Intro.anyCompatible (reader rhs)
    (binding env rhsExpr) cap agreements coversSlot typed
  obtain ⟨model,ready,lower⟩ := covered [] rfl 0 packet (Nat.le_refl _) built True.intro
  have closed : packet.needs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro need used
    obtain ⟨_,impossible,_⟩ := ready.needs need used
    simp at impossible
  refine ⟨packet.body.subst model,closed,⟨model,ready.compatible,?_,rfl⟩,lower⟩
  intro b mem
  cases b <;> exact ready.bounds _ mem

theorem run_leaf_covers (env : Env) (rhsExpr body : Expr) (rhs out : Scheme)
    (returned : runLeaf env rhs body = some out)
    (rhsPos : ∀ t, Typing env rhsExpr t → ∃ u, rhs.Instance u ∧ Subtype u t)
    (rhsNeg : ∀ d, LocalTyping env.enums (env.locals.map Binding.signature) rhsExpr d →
      ∃ u, rhs.Instance u ∧ Accepts CastTable.empty u d)
    (target : MonoTy) (typed : LocalTyping env.enums (scopeWith env (binding env rhsExpr)) body target) :
    ∃ u, out.Instance u ∧ Subtype u target := by
  obtain ⟨packet,built,rfl,_,_⟩ := run_leaf_shape env rhs body out returned
  obtain ⟨ty,_,model,below⟩ := emitted_value_has_model env rhsExpr body rhs packet built rhsPos rhsNeg target typed
  exact ⟨ty,model,below⟩

/-- The closure needs to retain the RHS even when its value is never read. A
wildcard guard has exactly that producer-typing obligation, without binding a
new variable or putting one common monomorphic instance on all use sites. -/
def guarded (rhs body : Expr) : Expr := .caseE rhs [(.wildcard, body)]

private inductive LetView (enums : List EnumDecl) (ctx : List Binding) (rhs body : Expr)
    (out : MonoTy) : Prop where
  | mono {t : MonoTy} : LocalTyping enums ctx rhs t →
      LocalTyping enums (.mono t::ctx) body out → LetView enums ctx rhs body out
  | poly {t : MonoTy} : LocalTyping enums ctx rhs t →
      LocalTyping enums (.poly rhs ctx::ctx) body out → LetView enums ctx rhs body out

private def LetViewAt (enums : List EnumDecl) (ctx : List Binding) (e : Expr)
    {p : Polarity} (out : Ty Empty p) : Prop :=
  match p,e with
  | .producer,.letE r b => LetView enums ctx r b out
  | _,_ => True

private theorem viewLet {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (h : LocalTyping enums ctx e t) : LetViewAt enums ctx e t := by
  apply LocalTyping.rec (motive_1 := fun ctx term {_} t _ => LetViewAt enums ctx term t)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := h)
  all_goals try (intros; exact True.intro)
  case letValue =>
    intro p ctx r t b out _ lhs body _ _
    cases p
    · exact LetView.poly lhs body
    · exact True.intro
  case letMono =>
    intro p ctx r t b out lhs body _ _
    cases p
    · exact LetView.mono lhs body
    · exact True.intro
  case subsume =>
    intro ctx e t u _ below ih
    cases e <;> try exact True.intro
    cases ih with
    | mono lhs body => exact LetView.mono lhs (LocalTyping.subsume body below)
    | poly lhs body => exact LetView.poly lhs (LocalTyping.subsume body below)
  case var => intro p; cases p <;> intros <;> trivial
  case field => intro p; cases p <;> intros <;> trivial

private theorem polyRead (enums : List EnumDecl) (ctx : List Binding) (rhs : Expr) :
    InlineCopy.ModeForward true enums (.poly rhs ctx::ctx) ctx 0 rhs := by
  intro i p t h
  cases i with
  | zero =>
    change LocalTyping enums ctx rhs t
    apply TypingLayer.map h ctx rhs
    intro q u raw
    cases raw with
    | «variable» found inst =>
      simp at found
      subst_vars
      cases inst with
      | poly typed => exact typed
    | other no _ => exact False.elim no
  | succ i => simpa [InlineCopy.selectMode,InlineCopy.remainingIndex] using
      AliasVariables.relocate (dst := ctx) (j := i) h rfl

private theorem monoReadBacked (enums : List EnumDecl) (ctx : List Binding) (rhs : Expr) (t : MonoTy)
    (checked : LocalTyping enums ctx rhs t) :
    InlineCopy.ModeForward true enums (.mono t::ctx) ctx 0 rhs := by
  intro i p out h
  cases i with
  | zero =>
    change LocalTyping enums ctx rhs out
    apply TypingLayer.map h ctx rhs
    intro q u raw
    cases raw with
    | «variable» found inst =>
      simp at found
      subst_vars
      cases inst
      exact checked
    | other no _ => exact False.elim no
  | succ i => simpa [InlineCopy.selectMode,InlineCopy.remainingIndex] using
      AliasVariables.relocate (dst := ctx) (j := i) h rfl

private theorem polyReadback (enums : List EnumDecl) (ctx : List Binding) (rhs : Expr) :
    InlineCopy.ModeBackward true enums (.poly rhs ctx::ctx) ctx 0 rhs := by
  intro i p t h
  cases i with
  | zero => exact LocalTyping.var rfl (BindingTyping.poly h)
  | succ i =>
    exact AliasVariables.relocate
      (show LocalTyping enums ctx (.var i) t by
        simpa [InlineCopy.selectMode,InlineCopy.remainingIndex] using h) rfl

private theorem guardTyping {enums : List EnumDecl} {ctx : List Binding} {r b : Expr}
    {s t : MonoTy} (lhs : LocalTyping enums ctx r s)
    (body : LocalTyping enums ctx b t) :
    LocalTyping enums ctx (guarded r b) t :=
  DefaultCase.wildcard_case_of_retargeted_arms (phantom := s) rfl lhs
    (ArmsTyping.cons (locals := []) rfl body ArmsTyping.nil)

/-- Producer typing is unchanged by eliminating a value declaration in
favor of independent, capture-avoiding copies and a checked RHS guard. -/
theorem guarded_iff (enums : List EnumDecl) (ctx : List Binding) (live : AliasVariables.AllLive enums ctx)
    (rhs body target : Expr) (value : rhs.isValue = true)
    (compiled : InlineCopy.spliceMode true ctx.length 0 rhs body = some target) (t : MonoTy) :
    LocalTyping enums ctx (.letE rhs body) t ↔ LocalTyping enums ctx (guarded rhs target) t := by
  constructor
  · intro typed
    cases (show LetView enums ctx rhs body t from viewLet typed) with
    | @mono u lhs inside =>
      have transfer := InlineCopy.transferMode true body enums (.mono u::ctx) ctx 0 rhs target live compiled
      exact guardTyping lhs (transfer.1 (monoReadBacked _ _ _ _ lhs) _ _ inside)
    | poly lhs inside =>
      have transfer := InlineCopy.transferMode true body enums (.poly rhs ctx::ctx) ctx 0 rhs target live compiled
      exact guardTyping lhs (transfer.1 (polyRead _ _ _) _ _ inside)
  · intro typed
    obtain ⟨s,u,lhs,arms,below⟩ := SingleCase.local_case_view rhs [(.wildcard,target)] t typed
    cases arms with
    | cons chosen inside _ =>
      change _ = ([] : List MonoTy) at chosen
      subst_vars
      have transfer := InlineCopy.transferMode true body enums (.poly rhs ctx::ctx) ctx 0 rhs target live compiled
      exact LocalTyping.letValue value lhs
        (transfer.2 (polyReadback _ _ _) _ _ (LocalTyping.subsume inside below))

/-- Normalize a leading chain of value declarations structurally on the
original body, before inserting copies. The checker uses its existing common
packet generator for every guarded child. No fixed nesting budget is used. -/
def lowerLeading (arity : Nat) : Expr → Expr
  | e@(.letE rhs body) =>
    if rhs.isValue then
      match InlineCopy.spliceMode true arity 0 rhs (lowerLeading (arity+1) body) with
      | some target => guarded rhs target
      | none => e
    else e
  | e => e
termination_by structural e => e

theorem lowerLeading_iff (e : Expr) (enums : List EnumDecl) (ctx : List Binding)
    (live : AliasVariables.AllLive enums ctx) (out : MonoTy) :
    LocalTyping enums ctx e out ↔ LocalTyping enums ctx (lowerLeading ctx.length e) out := by
  cases e <;> try exact Iff.rfl
  case letE rhs body =>
    by_cases value : rhs.isValue = true
    · cases compiled : InlineCopy.spliceMode true ctx.length 0 rhs
        (lowerLeading (ctx.length+1) body) with
      | none => simp [lowerLeading,value,compiled]
      | some target =>
        simp only [lowerLeading,value,ite_true,compiled]
        rw [← guarded_iff enums ctx live rhs _ _ value compiled out]
        constructor <;> intro typed
        · cases (show LetView enums ctx rhs body out from viewLet typed) with
          | mono lhs b =>
            exact LocalTyping.letMono lhs
              ((lowerLeading_iff body enums _ (AliasVariables.liveCons live ⟨_,BindingTyping.mono⟩) out).mp b)
          | poly lhs b =>
            exact LocalTyping.letValue value lhs
              ((lowerLeading_iff body enums _ (AliasVariables.liveCons live ⟨_,BindingTyping.poly lhs⟩) out).mp b)
        · cases (show LetView enums ctx rhs (lowerLeading (ctx.length+1) body) out from viewLet typed) with
          | mono lhs b =>
            exact LocalTyping.letMono lhs
              ((lowerLeading_iff body enums _ (AliasVariables.liveCons live ⟨_,BindingTyping.mono⟩) out).mpr b)
          | poly lhs b =>
            exact LocalTyping.letValue value lhs
              ((lowerLeading_iff body enums _ (AliasVariables.liveCons live ⟨_,BindingTyping.poly lhs⟩) out).mpr b)
    · simp [lowerLeading,value]
termination_by structural e

/-- Different wildcard branches may independently instantiate a
polymorphic value. The joint returned scheme still keeps every
constraint emitted by each child. This is not used for a mono let. -/
def run (env : Env) (rhs : Scheme) (body : Expr) : Option Scheme :=
  DefaultCase.runTree (runLeaf env rhs) (lowerLeading (env.locals.length+1) body)

private theorem loweredInScope (env : Env) (rhsExpr body : Expr)
    (inSource : ∃ u, Typing env rhsExpr u) (t : MonoTy) :
    LocalTyping env.enums (scopeWith env (binding env rhsExpr)) body t ↔
      LocalTyping env.enums (scopeWith env (binding env rhsExpr))
        (lowerLeading (env.locals.length+1) body) t := by
  obtain ⟨u,typed⟩ := inSource
  simpa [scopeWith,Nat.add_comm] using lowerLeading_iff body env.enums
    (scopeWith env (binding env rhsExpr))
    (AliasVariables.liveCons (AliasVariables.signaturesLive env.enums env.locals)
      ⟨u,BindingTyping.poly typed⟩) t

theorem run_sound (env : Env) (rhsExpr body : Expr) (rhs out : Scheme)
    (returned : run env rhs body = some out)
    (rhsSound : ∀ t, rhs.Instance t → Typing env rhsExpr t)
    (inSource : ∃ u, Typing env rhsExpr u) :
    (∃ t, out.Instance t) ∧ ∀ t, out.Instance t →
      LocalTyping env.enums (scopeWith env (binding env rhsExpr)) body t := by
  obtain ⟨one,readback⟩ := DefaultCase.runTree_sound _ _ _
    (fun e s hit => run_leaf_sound env rhsExpr e rhs s hit rhsSound) _ out returned
  exact ⟨one,fun t valid => (loweredInScope env rhsExpr body inSource t).mpr (readback t valid)⟩

theorem run_covers (env : Env) (rhsExpr body : Expr) (rhs out : Scheme)
    (returned : run env rhs body = some out)
    (rhsPos : ∀ t, Typing env rhsExpr t → ∃ u, rhs.Instance u ∧ Subtype u t)
    (rhsNeg : ∀ d, LocalTyping env.enums (env.locals.map Binding.signature) rhsExpr d →
      ∃ u, rhs.Instance u ∧ Accepts CastTable.empty u d)
    (inSource : ∃ u, Typing env rhsExpr u)
    (target : MonoTy) (typed : LocalTyping env.enums (scopeWith env (binding env rhsExpr)) body target) :
    ∃ u, out.Instance u ∧ Subtype u target :=
  DefaultCase.runTree_covers _ _ _
    (fun e s hit t says => run_leaf_covers env rhsExpr e rhs s hit rhsPos rhsNeg t says)
    _ out returned target ((loweredInScope env rhsExpr body inSource target).mp typed)

end Yulang.Goal.BoundedValueLet

namespace Yulang.Goal.FiniteTree
open Yulang.Goal Yulang.Goal.Lexical Yulang.Goal.MixedMono

theorem eligible_arm_join (fn arg : Scheme)
    (hf : eligible fn = true) (ha : eligible arg = true) :
    eligible (ClosedCase.join fn arg) = true := by
  apply eligible_of_bounds
  apply eligible_bounds_append
  · exact eligible_bounds_renamed _ _ (eligible_bounds_of_scheme _ hf)
  · exact eligible_bounds_renamed _ _ (eligible_bounds_of_scheme _ ha)

theorem bounded_snapshot_eligible {n : Nat} (rhs : Scheme) (start : Nat)
    (room : start+rhs.parameters≤n) (h : eligible rhs = true) :
    eligibleBounds (boundedPacket rhs start room).bounds :=
  eligible_bounds_renamed _ _ (eligible_bounds_of_scheme rhs h)

theorem bounded_leaf_candidate_eligible (env : Env) (rhs : Scheme) (e : Expr)
    (ready : eligible rhs = true) (p : Packet (BoundedValueLet.size env rhs e))
    (made : SharedMono.emitWith env (BoundedValueLet.bank env rhs)
      (BoundedValueLet.reader rhs) 0 0 e = some p) :
    eligible ⟨BoundedValueLet.size env rhs e,p.bounds,p.body⟩ = true := by
  apply eligible_of_bounds
  refine shared_emit_with_eligible _ _ _ ?_ _ _ _ _ made
  intro i read got
  obtain ⟨space,rfl⟩ := BoundedValueLet.reader_shape rhs i read got
  exact bounded_snapshot_eligible rhs i space ready

theorem bounded_leaf_run_eligible (env : Env) (rhs : Scheme) (e : Expr)
    (ready : eligible rhs = true) (out : Scheme) (hit : BoundedValueLet.runLeaf env rhs e = some out) :
    eligible out = true := by
  unfold BoundedValueLet.runLeaf at hit
  split at hit
  · contradiction
  · rename_i p made
    dsimp only at hit
    split at hit
    · cases hit
      exact bounded_leaf_candidate_eligible env rhs e ready p made
    · contradiction

theorem default_tree_eligible (leaf : Expr → Option Scheme)
    (ready : ∀ e out, leaf e = some out → eligible out = true) (source : Expr) :
    ∀ out, DefaultCase.runTree leaf source = some out → eligible out = true := by
  apply Expr.rec
    (motive_1 := fun e => ∀ out, DefaultCase.runTree leaf e = some out → eligible out = true)
    (motive_2 := fun _ => True)
    (motive_3 := fun arms => ∀ out, DefaultCase.runTreeArms leaf arms = some out → eligible out = true)
    (motive_4 := fun _ => True)
    (motive_5 := fun arm => ∀ out, DefaultCase.runTree leaf arm.2 = some out → eligible out = true)
    (t := source)
  all_goals try (intros; exact True.intro)
  case var => intro i; exact ready (.var i)
  case lit => intro v; exact ready (.lit v)
  case lam => intro b _; exact ready (.lam b)
  case app => intro f e _ _; exact ready (.app f e)
  case letE => intro a b _ _; exact ready (.letE a b)
  case record => intro xs _; exact ready (.record xs)
  case field => intro a k _; exact ready (.field a k)
  case ctor => intro f t; exact ready (.ctor f t)
  case caseE =>
    intro src arms _ ih out found
    by_cases flag : DefaultCase.nonemptyWildcards arms = true
    · cases checked : DefaultCase.runTree leaf src with
      | none => simp [DefaultCase.runTree,flag,checked] at found
      | some _ => exact ih out (by simpa [DefaultCase.runTree,flag,checked] using found)
    · exact ready _ _ (by simpa [DefaultCase.runTree,flag] using found)
  case nil =>
    intro result returned
    cases returned
    rfl
  case cons =>
    intro arm rest headIH tailIH out hit
    rcases arm with ⟨pat,body⟩
    cases head : DefaultCase.runTree leaf body with
    | none => simp [DefaultCase.runTreeArms,head] at hit
    | some a =>
      cases tail : DefaultCase.runTreeArms leaf rest with
      | none => simp [DefaultCase.runTreeArms,head,tail] at hit
      | some b =>
        have eq : ClosedCase.join a b = out := by simpa [DefaultCase.runTreeArms,head,tail] using hit
        subst out
        exact eligible_arm_join _ _ (headIH a head) (tailIH b tail)
  case mk => intro _ _ ih; exact ih

theorem bounded_value_run_eligible (env : Env) (rhs : Scheme) (e : Expr)
    (ready : eligible rhs = true) (out : Scheme) (hit : BoundedValueLet.run env rhs e = some out) :
    eligible out = true := by
  unfold BoundedValueLet.run at hit
  exact default_tree_eligible _ (fun b s got => bounded_leaf_run_eligible env rhs b ready s got) _ _ hit
end Yulang.Goal.FiniteTree

namespace Yulang.Goal.BoundedValueLet
open Lexical

def runLeafEligible (env : Env) (rhs : Scheme) (body : Expr) : Option Scheme :=
  match SharedMono.emitWith (n := size env rhs body) env (bank env rhs) (reader rhs) 0 0 body with
  | none => none
  | some pack =>
    let result : Scheme := ⟨size env rhs body,pack.bounds,pack.body⟩
    if pack.needs.isEmpty && LexicalWitness.decideEmitted result then some result else none

theorem runLeafEligible_eq (env : Env) (rhs : Scheme) (body : Expr)
    (ready : FiniteTree.eligible rhs = true) :
    runLeafEligible env rhs body = runLeaf env rhs body := by
  cases made : SharedMono.emitWith (n := size env rhs body) env (bank env rhs) (reader rhs) 0 0 body with
  | none => simp [runLeafEligible,runLeaf,made]
  | some packet =>
    have good := FiniteTree.bounded_leaf_candidate_eligible env rhs body ready packet made
    simp [runLeafEligible,runLeaf,made,LexicalWitness.decide_emitted_eq_witness _ good]

def runEligible (env : Env) (rhs : Scheme) (body : Expr) : Option Scheme :=
  DefaultCase.runTree (runLeafEligible env rhs) (lowerLeading (env.locals.length+1) body)

theorem runEligible_eq (env : Env) (rhs : Scheme) (body : Expr)
    (ready : FiniteTree.eligible rhs = true) :
    runEligible env rhs body = run env rhs body := by
  have same : runLeafEligible env rhs = runLeaf env rhs := funext fun e =>
    runLeafEligible_eq env rhs e ready
  simp [runEligible,run,same]

end Yulang.Goal.BoundedValueLet
