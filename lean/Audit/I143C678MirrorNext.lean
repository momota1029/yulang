import Yulang.I143PairTreeMatcher678
import Yulang.I143ResolvedCoreResume678
import Yulang.I143MixedPairShape678
import Yulang.I143NoRigidRecovery678

/-! Preflight for a *new* factor pass; the existing C678 entries do not
import this. Date and symbol C679 are suggestions for the next audit. -/
namespace Yulang.I143.C679.TreeFactorAdapter

open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (TyTerm)

structure Test (α : Type) where
  fromTree : Yulang.I143.C678.PairTreeMatcher.Tree α
  upper : TyTerm α

def Test.Holds (t : Test α) (env : α → Computation) (rigid : Common.Ty) : Prop :=
  Common.Subtype ((t.fromTree.interpret env).toTree.eval rigid) (t.upper.eval Common.model env)

def Test.emit (t : Test α) : Formula scopes α :=
  .core (.tyLe t.fromTree.maxSyntax t.upper)

theorem Test.emit_exact (t : Test α) (env : α → Computation) :
    (t.emit (scopes := scopes)).Holds env ↔ ∀ a, t.Holds env a := by
  change Common.Subtype (t.fromTree.maxSyntax.eval Common.model env) (t.upper.eval Common.model env) ↔
    ∀ a, Common.Subtype ((t.fromTree.interpret env).toTree.eval a) (t.upper.eval Common.model env)
  rw [Yulang.I143.C678.PairTreeMatcher.Tree.max_exact]
  exact ((t.fromTree.interpret env).toTree.universal _).symm

def extract (v : Yulang.I143.C678.MixedFactor.View β α) : Formula scopes β → Option (Test α)
  | .core (.tyLe left upper) =>
    (Yulang.I143.C678.PairTreeMatcher.check v left).bind fun a =>
      (Yulang.I143.C678.MixedFactor.lowerTy v upper).map (fun b => ⟨a,b⟩)
  | _ => none

theorem extract_exact (v : Yulang.I143.C678.MixedFactor.View β α) (actual : β → Computation)
    (e : α → Computation) (a : Common.Ty) (agree : Yulang.I143.C678.MixedFactor.EnvAgrees v actual e a)
    (f : Formula scopes β) (t : Test α) (checked : extract v f = some t) :
    f.Holds actual ↔ t.Holds e a := by
  unfold extract at checked
  split at checked
  next first upper =>
    simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff] at checked
    obtain ⟨shape,hs,bound,hb,rfl⟩ := checked
    change Common.Subtype (first.eval Common.model actual) (upper.eval Common.model actual) ↔
      Common.Subtype ((shape.interpret e).toTree.eval a) (bound.eval Common.model e)
    rw [Yulang.I143.C678.PairTreeMatcher.check_exact _ _ _ _ agree _ _ hs,
      Yulang.I143.C678.MixedFactor.lowerTy_exact _ _ _ _ agree _ _ hb]
  next => contradiction

open Yulang.I143.C678.MixedFactor (View EnvAgrees slotView localView isBot isBot_false)
open Core.PresenceGeneration (extend)
open CommonEffectRequestGeneration (localEnv)
open CommonEffectPolarityElimination (eraseForall)

variable {scopes : Nat} {α β : Type}

structure Parts (scopes : Nat) (β α : Type) where
  tests : List (Test α)
  rest : Formula scopes β

def factorLeaf (view : View β α) (f : Formula scopes β) : Parts scopes β α :=
  match extract view f with
  | some t => ⟨[t], .core .top⟩
  | none => ⟨[],f⟩

def factor : {β : Type} → View β α → Formula scopes β → Parts scopes β α
  | _, view, .and a b =>
    let l := factor view a
    let r := factor view b
    ⟨l.tests ++ r.tests,.and l.rest r.rest⟩
  | _, view, .or a b =>
    if isBot a then factor view b
    else if isBot b then factor view a
    else factorLeaf view (.or a b)
  | _, view, .existsSlot a =>
    let p := factor (slotView view) a
    ⟨p.tests, .existsSlot p.rest⟩
  | _, view, .existsTypes n a =>
    let p := factor (localView view) a
    ⟨p.tests, .existsTypes n p.rest⟩
  | _, view, f => factorLeaf view f

def All (ts : List (Test α)) (e : α → Computation) (a : Common.Ty) : Prop :=
  ∀ t ∈ ts, t.Holds e a

theorem factorLeaf_exact (view : View β α) (actual : β → Computation) (e : α → Computation)
    (a : Common.Ty) (h : EnvAgrees view actual e a) (f : Formula scopes β) :
    f.Holds actual ↔ All (factorLeaf view f).tests e a ∧ (factorLeaf view f).rest.Holds actual := by
  unfold factorLeaf
  split
  next t found =>
    simpa [All,Formula.Holds,Core.PresenceGeneration.Formula.Holds] using
      extract_exact view actual e a h f t found
  next => simp [All]

theorem slot_agrees (view : View β α) (actual : β → Computation) (e : α → Computation)
    (a : Common.Ty) (h : EnvAgrees view actual e a) (w : Computation) :
    EnvAgrees (slotView view) (extend actual w) e a := by
  intro n mapped hv
  cases n with
  | none => cases hv
  | some x => exact h x mapped hv

theorem local_agrees (view : View β α) (actual : β → Computation) (e : α → Computation)
    (a : Common.Ty) (h : EnvAgrees view actual e a) (locals : Fin n → Common.Ty) :
    EnvAgrees (localView view) (localEnv actual locals) e a := by
  intro n mapped hv
  cases n with
  | inr _ => cases hv
  | inl x => exact h x mapped hv

theorem factor_exact (view : View β α) (actual : β → Computation) (e : α → Computation)
    (a : Common.Ty) (h : EnvAgrees view actual e a) (f : Formula scopes β) :
    f.Holds actual ↔ All (factor view f).tests e a ∧ (factor view f).rest.Holds actual := by
  induction f with
  | and f g hf hg =>
    simp only [factor,Formula.Holds,All,List.mem_append,or_imp,forall_and]
    exact (and_congr (hf view actual h) (hg view actual h)).trans and_and_and_comm
  | or f g hf hg =>
    simp only [factor]
    split
    next guard =>
      exact ((or_iff_right (isBot_false f guard actual))).trans (hg view actual h)
    next _ =>
      split
      next guard =>
        exact ((or_iff_left (isBot_false g guard actual))).trans (hf view actual h)
      next _ => exact factorLeaf_exact view actual e a h _
  | existsSlot f hf =>
    simp only [factor,Formula.Holds]
    exact (exists_congr (fun w => hf (slotView view) (extend actual w) (slot_agrees _ _ _ _ h w))).trans
      ⟨fun ⟨w, t, rest⟩ => ⟨t,w,rest⟩,fun ⟨t,w,rest⟩ => ⟨w,t,rest⟩⟩
  | existsTypes n f hf =>
    simp only [factor,Formula.Holds]
    exact (exists_congr (fun w => hf (localView view) (localEnv actual w) (local_agrees _ _ _ _ h w))).trans
      ⟨fun ⟨w,t,rest⟩ => ⟨t,w,rest⟩,fun ⟨t,w,rest⟩ => ⟨w,t,rest⟩⟩
  | rowLe | core | forallTypes => exact factorLeaf_exact view actual e a h _

def compactOne (f : Formula scopes (α ⊕ Fin 1)) : Formula scopes α :=
  let p := factor some f
  .and (Yulang.I143.C678.ScopedLower.conj (p.tests.map Test.emit)) (eraseForall p.rest)

theorem compactOne_exact (f : Formula scopes (α ⊕ Fin 1)) (e : α → Computation) :
    (compactOne f).Holds e ↔ (Formula.forallTypes 1 f).Holds e := by
  let p := factor some f
  change (Yulang.I143.C678.ScopedLower.conj (p.tests.map Test.emit)).Holds e ∧ (eraseForall p.rest).Holds e ↔
    ∀ locals : Fin 1 → Common.Ty, f.Holds (localEnv e locals)
  rw [Yulang.I143.C678.ScopedLower.conj_exact,CommonEffectPolarityElimination.eraseForall_exact]
  have hf (locals : Fin 1 → Common.Ty) :
      f.Holds (localEnv e locals) ↔ All p.tests e (locals 0) ∧ p.rest.Holds (localEnv e locals) := by
    have same : locals = fun _ => locals 0 := funext (fun i => congrArg locals (Subsingleton.elim i 0))
    have h : EnvAgrees some (localEnv e locals) e (locals 0) := by
      intro n m hm
      have q := Option.some.inj hm
      subst m
      exact congrArg (fun ls => localEnv e ls n) same
    exact factor_exact _ _ _ _ h _
  constructor
  · rintro ⟨tests,rest⟩ locals
    refine (hf locals).mpr ⟨?_,rest locals⟩
    intro t member
    exact (Test.emit_exact t e).mp (tests t.emit (List.mem_map.mpr ⟨t,member,rfl⟩)) (locals 0)
  · intro full
    refine ⟨?_,fun locals => ((hf locals).mp (full locals)).2⟩
    intro formula member
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp member
    apply (Test.emit_exact t e).mpr
    intro a
    exact ((hf (fun _ => a)).mp (full (fun _ => a))).1 t ht

def pass : {β : Type} → Formula scopes β → Formula scopes β
  | _, .core atom => .core atom
  | _, .rowLe a b => .rowLe a b
  | _, .and a b => .and (pass a) (pass b)
  | _, .or a b => .or (pass a) (pass b)
  | _, .existsSlot a => .existsSlot (pass a)
  | _, .existsTypes n a => .existsTypes n (pass a)
  | _, .forallTypes 1 a => compactOne (pass a)
  | _, .forallTypes n a => .forallTypes n (pass a)

theorem pass_exact (f : Formula scopes β) (e : β → Computation) :
    (pass f).Holds e ↔ f.Holds e := by
  induction f with
  | core | rowLe => rfl
  | and a b ha hb => exact and_congr (ha e) (hb e)
  | or a b ha hb => exact or_congr (ha e) (hb e)
  | existsSlot a ha => exact exists_congr fun _ => ha _
  | existsTypes n a ha => exact exists_congr fun _ => ha _
  | forallTypes n a ha =>
    cases n with
    | zero => exact forall_congr' fun _ => ha _
    | succ n =>
      cases n with
      | zero => exact (compactOne_exact (pass a) e).trans (forall_congr' fun _ => ha _)
      | succ n => exact forall_congr' fun _ => ha _

section Smoke
open Yulang.I142.C677 (Input infer)
open CommonEffectRequestGeneration (Declaration)
open Yulang.I143.C678 (reduceDeferred)

private def echo : Declaration Empty := ⟨1,31,[],.var (.inr 0),.var (.inr 0)⟩
private def mirror : Input 1 := ⟨[echo], [], .handler .all 0
  (.request 0 (.lit .bool)) (.var 0) (.pair (.var 1) (.var 0))⟩

private def actualSmoke (input : Input 1) : Option (Nat × Bool × Nat) :=
  match (infer input).residual with
  | none => none
  | some before =>
    let after := pass (Yulang.I143.C678.ScopedLower.pass (reduceDeferred before))
    match CommonEffectClauseNormalisation.normalise after with
    | none => none
    | some clauses => some (clauses.length, clauses.all Yulang.I143.C678.NoRigid.clauseCheck,
      (clauses.flatMap Yulang.I141.C675.solveClause).length)

#guard actualSmoke Yulang.I143.C678.MixedShape.input == some (1,true,1)
#guard actualSmoke mirror == some (1,true,1)
end Smoke

end Yulang.I143.C679.TreeFactorAdapter

#print axioms Yulang.I143.C679.TreeFactorAdapter.Test.emit_exact
#print axioms Yulang.I143.C679.TreeFactorAdapter.extract_exact
#print axioms Yulang.I143.C679.TreeFactorAdapter.factor_exact
#print axioms Yulang.I143.C679.TreeFactorAdapter.pass_exact
/-! A separate, sound exploratory pipeline following the frozen first
C678 obstruction. The frozen resume and completeness proposition are not
changed; this module does not assert global completeness or principality. -/
namespace Yulang.I143.C679.MirrorTrialDraft

open Yulang.I142.C677 (Input Declarative infer)
open Yulang.I143.C678 (SameResidual reduceDeferred reduceDeferred_exact actualDeferred_exact)
open Yulang.I141.C675 (Outcome Alternative solveClause)
open CommonEffectRequestGeneration (Computation)
open CommonEffectFormula (Formula)
open CommonEffectClauses (Clause)
open Core.PresenceGeneration (extend)

variable {scopes : Nat}

def prepare (f : Formula scopes (Option Empty)) : Formula scopes (Option Empty) :=
  TreeFactorAdapter.pass (Yulang.I143.C678.ScopedLower.pass (reduceDeferred f))

theorem prepare_exact (f : Formula scopes (Option Empty)) :
    SameResidual (prepare f) f := by
  intro out
  let e := extend Empty.elim out
  exact (TreeFactorAdapter.pass_exact _ e).trans
    ((Yulang.I143.C678.ScopedLower.pass_exact _ e).trans (reduceDeferred_exact f out))

private def finish (clauses : List (Clause scopes (Option Empty))) : Outcome scopes :=
  match clauses.flatMap solveClause with
  | [] => .rejected
  | a :: rest => .inferred (a :: rest)

def resume (input : Input scopes) : Outcome scopes :=
  match infer input with
  | .deferred raw =>
    let f := prepare raw
    match CommonEffectClauseNormalisation.normalise f with
    | none => .deferred f
    | some clauses => finish clauses
  | actual => actual

private theorem finish_members (clauses : List (Clause scopes (Option Empty))) :
    (finish clauses).alternatives = clauses.flatMap solveClause := by
  unfold finish
  split <;> simp_all [Outcome.alternatives]

theorem normal_members (input : Input scopes) (raw : Formula scopes (Option Empty))
    (pending : infer input = .deferred raw) (clauses : List (Clause scopes (Option Empty)))
    (normal : CommonEffectClauseNormalisation.normalise (prepare raw) = some clauses) :
    (resume input).alternatives = clauses.flatMap solveClause := by
  unfold resume
  simp only [pending, normal, finish_members]

/-- All actual returned trial alternatives have a declarative typing at
every assignment. This proof uses the original actual pending payload and
the existing actual packed solver; there is no selected candidate input. -/
theorem resume_sound (input : Input scopes) (h : input.Admissible)
    (a : Alternative scopes) (member : a ∈ (resume input).alternatives)
    (rows : a.RParameters) (values : a.VParameters) :
    Declarative input (a.instantiate rows values) := by
  unfold resume at member
  cases hi : infer input with
  | malformedDeclarations => simp [hi,Outcome.alternatives] at member
  | rejected => simp [hi,Outcome.alternatives] at member
  | inferred _ =>
    exact Yulang.I142.C677.resolved_recursive_core_sound142 _ input h a
      (by simpa only [hi] using member) rows values
  | deferred raw =>
    simp only [hi] at member
    split at member
    · simp [Outcome.alternatives] at member
    · rename_i clauses normal
      rw [finish_members] at member
      obtain ⟨clause, found, returned⟩ := List.mem_flatMap.mp member
      have checked :=
        (CommonEffectClauseNormalisation.normalise_exact _ _ normal _).mp
          ⟨clause, found, (Yulang.I141.C676.solve_clause_members_model _ _ returned rows values).2⟩
      exact (actualDeferred_exact input raw hi _).mp ((prepare_exact raw _).mp checked)

theorem pending_exact (input : Input scopes) (f : Formula scopes (Option Empty))
    (pending : resume input = .deferred f) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative input out := by
  unfold resume at pending
  cases hi : infer input with
  | malformedDeclarations => simp [hi] at pending
  | rejected => simp [hi] at pending
  | inferred _ => simp [hi] at pending
  | deferred raw =>
    simp only [hi] at pending
    split at pending
    · cases pending
      exact (prepare_exact raw out).trans (actualDeferred_exact input raw hi out)
    · unfold finish at pending
      split at pending <;> contradiction

/-- Exploratory runtime controls only. The frozen C678 trial is not edited. -/
private def echo : CommonEffectRequestGeneration.Declaration Empty :=
  ⟨1,31,[],.var (.inr 0),.var (.inr 0)⟩
private def mirror : Input 1 := ⟨[echo], [], .handler .all 0
  (.request 0 (.lit .bool)) (.var 0) (.pair (.var 1) (.var 0))⟩

#guard (resume mirror).alternatives.length == 1
#guard (resume mirror).residual.isNone

private def exactCheck : Bool :=
  match infer mirror with
  | .deferred raw =>
    match CommonEffectClauseNormalisation.normalise (prepare raw) with
    | none => false
    | some cs => cs.all Yulang.I143.C678.NoRigid.clauseCheck
  | _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem exactCheck_true : exactCheck = true := by cbv

theorem mirror_all (out : Computation) (typed : Declarative mirror out) :
    ∃ a ∈ (resume mirror).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out := by
  have valid := exactCheck_true
  unfold exactCheck at valid
  split at valid
  next raw pending =>
    split at valid
    · contradiction
    · rename_i cs normal
      have source := (actualDeferred_exact mirror raw pending out).mpr typed
      have model := (prepare_exact raw out).mpr source
      obtain ⟨c,found,held⟩ := (CommonEffectClauseNormalisation.normalise_exact _ _ normal _).mpr model
      obtain ⟨a,h,rows,values,eq⟩ :=
        Yulang.I143.C678.NoRigid.solveClause_recovers c out held (List.all_eq_true.mp valid c found)
      rw [normal_members mirror raw pending cs normal]
      exact ⟨a,List.mem_flatMap.mpr ⟨c,found,h⟩,rows,values,eq⟩
  next => contradiction

end Yulang.I143.C679.MirrorTrialDraft

#print axioms Yulang.I143.C679.MirrorTrialDraft.prepare_exact
#print axioms Yulang.I143.C679.MirrorTrialDraft.resume_sound
#print axioms Yulang.I143.C679.MirrorTrialDraft.pending_exact
#print axioms Yulang.I143.C679.MirrorTrialDraft.exactCheck_true
#print axioms Yulang.I143.C679.MirrorTrialDraft.mirror_all
