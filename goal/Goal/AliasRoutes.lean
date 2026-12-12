import Goal.MixedMonoRoutes
import Goal.ExtendedRewrite
import Goal.AliasBackward
import Goal.BoundedValueLet
import Goal.SharedMonoCoverage
import Goal.LexicalCoverage
import Goal.MixedForm

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.AliasRoutes

open AliasScope AliasVariables

def retry (run : Expr → Option Scheme) (arity : Nat) (source : Expr) : Option Scheme :=
  match run source with
  | some existing => some existing
  | none => (normalize arity source).bind (ExprEquality.runChanged run source)

theorem retry_shape (run : Expr → Option Scheme) (arity : Nat) (source : Expr) (scheme : Scheme)
    (found : retry run arity source = some scheme) :
    run source = some scheme ∨
      ∃ target, normalize arity source = some target ∧ run target = some scheme := by
  unfold retry at found
  cases got : run source with
  | some old => simp_all
  | none =>
    cases norm : normalize arity source with
    | none => simp [got,norm] at found
    | some target =>
      have checked : ExprEquality.runChanged run source target = some scheme := by simpa [got,norm] using found
      exact .inr ⟨target,rfl,ExprEquality.returned checked⟩

private def prefer (first : Option Scheme) (again : Unit → Option Scheme) : Option Scheme :=
  match first with
  | some s => some s
  | none => again ()

private theorem prefer_shape (first : Option Scheme) (again : Unit → Option Scheme) (out : Scheme)
    (found : prefer first again = some out) : first = some out ∨ again () = some out := by
  cases first <;> simp_all [prefer]

abbrev arity (env : Env) : Nat := env.locals.length+1

private def rawShared (env : Env) (rhs : Scheme) (body : Expr) : Option Scheme :=
  prefer (SharedMono.run env rhs body) (fun _ => MixedMono.run env rhs body)

def shared (env : Env) (rhs : Scheme) := ExtendedRewrite.run (rawShared env rhs) (arity env)

/-- Reuse the bounded value's whole scheme in the ordinary mixed frame
compiler. The original packet still takes precedence when it succeeds;
no new notion of satisfiability is introduced. -/
def bounded (env : Env) (rhs : Scheme) (body : Expr) : Option Scheme :=
  prefer (retry (BoundedValueLet.run env rhs) (arity env) body)
    (fun _ => ExtendedRewrite.run (MixedMono.runBounded env rhs) (arity env) body)


private def rawLexical (env : Env) (term : Expr) : Option Scheme :=
  prefer (LexicalWitness.run env term) (fun _ => MixedMono.runLexical env term)

private def directMixedCase : Expr → Bool
  | .caseE _ (a::b::rest) => (MixedMono.firstFamily (a::b::rest)).isNone
  | _ => false

/-- The lambda path can combine alias elimination and computed frames, without
normalizing or changing the value test of the whole entry expression. -/
def lexical (env : Env) (source : Expr) : Option Scheme :=
  match source with
  | .lam _ => ExtendedRewrite.run (rawLexical env) env.locals.length source
  | _ => if directMixedCase source then
      ExtendedRewrite.run (rawLexical env) env.locals.length source
    else LexicalWitness.run env source

theorem lexical_tagged_none (env : Env) (src : Expr) (arms : List (Pattern × Expr))
    (tagged : (MixedMono.firstFamily arms).isSome = true) :
    lexical env (.caseE src arms) = none := by
  cases arms with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp [lexical,directMixedCase,LexicalWitness.run,Lexical.generate,Lexical.deferredRoot,Lexical.generateCore,Lexical.emit]
      cases f : MixedMono.firstFamily (a::b::tail) with
      | none => simp [f] at tagged
      | some family => simp

theorem lexical_succeeds_of_mixed_lambda (env : Env) (body : Expr) (scheme : Scheme)
    (succeeds : MixedMono.runLexical env (.lam body) = some scheme) :
    ∃ out, lexical env (.lam body) = some out := by
  cases first : LexicalWitness.run env (.lam body) with
  | none =>
    refine ⟨scheme,?_⟩
    change ExtendedRewrite.run (rawLexical env) env.locals.length (.lam body) = some scheme
    apply ExtendedRewrite.retains
    simp [rawLexical,prefer,first,succeeds]
  | some old =>
    refine ⟨old,?_⟩
    change ExtendedRewrite.run (rawLexical env) env.locals.length (.lam body) = some old
    apply ExtendedRewrite.retains
    simp [rawLexical,prefer,first]

theorem lexical_succeeds_after_copied_lambda (env : Env) (body : Expr) (scheme : Scheme)
    (succeeds : MixedMono.runLexical env (InlineGuard.under env.locals.length (.lam body)) = some scheme) :
    ∃ out, lexical env (.lam body) = some out := by
  let normalized := InlineGuard.under env.locals.length (.lam body)
  obtain ⟨old,got⟩ : ∃ candidate, rawLexical env normalized = some candidate := by
    cases before : LexicalWitness.run env normalized with
    | none => exact ⟨scheme,by simp [rawLexical,prefer,before,normalized,succeeds]⟩
    | some old => exact ⟨old,by simp [rawLexical,prefer,before]⟩
  exact ExtendedRewrite.copied_success got

theorem lexical_succeeds_of_planned_lambda (env : Env) (body target : Expr) (scheme : Scheme)
    (plan : ExtendedRewrite.Plan env.locals.length (.lam body) target)
    (succeeds : MixedMono.runLexical env target = some scheme) :
    ∃ out, lexical env (.lam body) = some out := by
  obtain ⟨out,got⟩ : ∃ candidate, rawLexical env target = some candidate := by
    cases earlier : LexicalWitness.run env target with
    | none => exact ⟨scheme,by simp [rawLexical,prefer,earlier,succeeds]⟩
    | some result => exact ⟨result,by simp [rawLexical,prefer,earlier]⟩
  exact ExtendedRewrite.success_of_plan plan got

/-- The existing scope-preparation pipeline also serves a top-level
default-only case. A tagged case still follows the enum route. -/
theorem lexical_succeeds_of_planned_default (env : Env) (scrutinee target : Expr)
    (first second : Pattern × Expr) (tail : List (Pattern × Expr)) (scheme : Scheme)
    (defaultOnly : (MixedMono.firstFamily (first::second::tail)).isNone = true)
    (plan : ExtendedRewrite.Plan env.locals.length (.caseE scrutinee (first::second::tail)) target)
    (succeeds : MixedMono.runLexical env target = some scheme) :
    ∃ out, lexical env (.caseE scrutinee (first::second::tail)) = some out := by
  obtain ⟨out,got⟩ : ∃ candidate, rawLexical env target = some candidate := by
    cases earlier : LexicalWitness.run env target with
    | none => exact ⟨scheme,by simp [rawLexical,prefer,earlier,succeeds]⟩
    | some result => exact ⟨result,by simp [rawLexical,prefer,earlier]⟩
  obtain ⟨chosen,ran⟩ := ExtendedRewrite.success_of_plan plan got
  exact ⟨chosen,by simpa only [lexical,directMixedCase,defaultOnly,ite_true] using ran⟩

theorem shared_succeeds_of_planned_mono (env : Env) (rhs : Scheme)
    (source target : Expr) (scheme : Scheme)
    (plan : ExtendedRewrite.Plan (arity env) source target)
    (succeeds : MixedMono.run env rhs target = some scheme) :
    ∃ out, shared env rhs source = some out := by
  obtain ⟨out,got⟩ : ∃ candidate, rawShared env rhs target = some candidate := by
    cases earlier : SharedMono.run env rhs target with
    | none => exact ⟨scheme,by simp [rawShared,prefer,earlier,succeeds]⟩
    | some result => exact ⟨result,by simp [rawShared,prefer,earlier]⟩
  exact ExtendedRewrite.success_of_plan plan got

private theorem lexical_shape (env : Env) (source : Expr) (scheme : Scheme)
    (found : lexical env source = some scheme) :
    ∃ target, ExtendedRewrite.Plan env.locals.length source target ∧ rawLexical env target = some scheme := by
  cases source
  case lam body => exact ExtendedRewrite.shape _ _ _ _ found
  all_goals
    simp only [lexical] at found
    split at found
    · exact ExtendedRewrite.shape _ _ _ _ found
    · exact ⟨_,.original .keep,by simp [rawLexical,prefer,found]⟩

private theorem inMono (env : Env) (u : MonoTy) (source target : Expr)
    (changed : ExtendedRewrite.Plan (arity env) source target) {p : Polarity} (t : Ty Empty p) :
    LocalTyping env.enums (SharedMono.scope env u) source t ↔
      LocalTyping env.enums (SharedMono.scope env u) target t := by
  have sized : ExtendedRewrite.Plan (SharedMono.scope env u).length source target := by
    simpa [SharedMono.scope,SharedMono.scopeWith] using changed
  exact ExtendedRewrite.readback _ _ (liveCons (signaturesLive _ _) ⟨u,BindingTyping.mono⟩) sized t

private theorem inBounded (env : Env) (rhs : Expr) (source target : Expr)
    (inhabited : ∃ u, Typing env rhs u)
    (changed : normalize (arity env) source = some target) {p : Polarity} (t : Ty Empty p) :
    LocalTyping env.enums (SharedMono.scopeWith env (BoundedValueLet.binding env rhs)) source t ↔
      LocalTyping env.enums (SharedMono.scopeWith env (BoundedValueLet.binding env rhs)) target t := by
  have sized : normalize (SharedMono.scopeWith env (BoundedValueLet.binding env rhs)).length source =
      some target := by simpa [SharedMono.scopeWith] using changed
  obtain ⟨u,typed⟩ := inhabited
  exact typing_iff _ _ (liveCons (signaturesLive _ _) ⟨u,BindingTyping.poly typed⟩) _ _ sized t

private theorem inMixedBounded (env : Env) (rhs : Expr) (source target : Expr)
    (inhabited : ∃ u, Typing env rhs u)
    (changed : ExtendedRewrite.Plan (arity env) source target) (t : MonoTy) :
    LocalTyping env.enums (MixedMono.boundedCtx env rhs) source t ↔
      LocalTyping env.enums (MixedMono.boundedCtx env rhs) target t := by
  have sized : ExtendedRewrite.Plan (MixedMono.boundedCtx env rhs).length source target := by
    simpa [MixedMono.boundedCtx,SharedMono.scopeWith] using changed
  obtain ⟨u,typed⟩ := inhabited
  exact ExtendedRewrite.readback _ _ (liveCons (signaturesLive _ _) ⟨u,BindingTyping.poly typed⟩) sized t

private theorem inLexical (env : Env) (source target : Expr)
    (changed : ExtendedRewrite.Plan env.locals.length source target) (t : MonoTy) :
    Typing env source t ↔ Typing env target t :=
  ExtendedRewrite.readback _ _ (signaturesLive _ _) (by simpa using changed) t

private theorem rawShared_sound (env : Env) (rhs : Scheme) (body : Expr) (result : Scheme)
    (found : rawShared env rhs body = some result) :
    (∃ t, result.Instance t) ∧ ∀ t, result.Instance t →
      ∃ u, rhs.Instance u ∧ LocalTyping env.enums (SharedMono.scope env u) body t := by
  rcases prefer_shape _ _ _ found with earlier | later
  · exact SharedMono.run_sound env rhs body result earlier
  · exact MixedMono.run_sound env rhs body result later

theorem shared_sound (env : Env) (rhs : Scheme) (body : Expr) (result : Scheme)
    (found : shared env rhs body = some result) :
    (∃ t, result.Instance t) ∧ ∀ t, result.Instance t →
      ∃ u, rhs.Instance u ∧ LocalTyping env.enums (SharedMono.scope env u) body t := by
  obtain ⟨target,changed,checked⟩ := ExtendedRewrite.shape _ _ _ _ found
  obtain ⟨inhabited,proof⟩ := rawShared_sound env rhs target result checked
  refine ⟨inhabited,?_⟩
  intro t chosen
  obtain ⟨u,rhsIn,typed⟩ := proof t chosen
  exact ⟨u,rhsIn,(inMono env u body target changed t).mpr typed⟩

private theorem rawShared_covers (env : Env) (rhs : Scheme) (body : Expr) (result : Scheme)
    (found : rawShared env rhs body = some result) (host out : MonoTy)
    (val : rhs.Instance host) (typed : LocalTyping env.enums (SharedMono.scope env host) body out) :
    ∃ t, result.Instance t ∧ Subtype t out := by
  rcases prefer_shape _ _ _ found with earlier | later
  · exact SharedMonoCoverage.run_covers env rhs body result earlier host out val typed
  · exact MixedMono.run_covers env rhs body result later host out val typed

theorem shared_covers (env : Env) (rhs : Scheme) (body : Expr) (result : Scheme)
    (found : shared env rhs body = some result) (host out : MonoTy)
    (val : rhs.Instance host) (typed : LocalTyping env.enums (SharedMono.scope env host) body out) :
    ∃ t, result.Instance t ∧ Subtype t out := by
  obtain ⟨target,changed,checked⟩ := ExtendedRewrite.shape _ _ _ _ found
  exact rawShared_covers env rhs target result checked host out val
    ((inMono env host body target changed out).mp typed)

theorem bounded_succeeds_of_direct (env : Env) (rhs : Scheme) (body : Expr) (chosen : Scheme)
    (found : BoundedValueLet.run env rhs body = some chosen) :
    bounded env rhs body = some chosen := by simp [bounded,prefer,retry,found]

theorem bounded_succeeds_of_planned (env : Env) (rhs : Scheme) (body target : Expr) (chosen : Scheme)
    (plan : ExtendedRewrite.Plan (arity env) body target)
    (found : MixedMono.runBounded env rhs target = some chosen) :
    ∃ actual, bounded env rhs body = some actual := by
  cases old : retry (BoundedValueLet.run env rhs) (arity env) body with
  | some s => exact ⟨s,by simp [bounded,prefer,old]⟩
  | none =>
    obtain ⟨s,ready⟩ := ExtendedRewrite.success_of_plan plan found
    exact ⟨s,by simp [bounded,prefer,old,ready]⟩

theorem bounded_sound (env : Env) (rhsExpr body : Expr) (rhs out : Scheme)
    (returned : bounded env rhs body = some out)
    (rhsSound : ∀ t, rhs.Instance t → Typing env rhsExpr t)
    (inSource : ∃ u, Typing env rhsExpr u) :
    (∃ t, out.Instance t) ∧ ∀ t, out.Instance t →
      LocalTyping env.enums (SharedMono.scopeWith env (BoundedValueLet.binding env rhsExpr)) body t := by
  rcases prefer_shape _ _ _ returned with prior | mixed
  · rcases retry_shape _ _ _ _ prior with before | ⟨target,changed,checked⟩
    · exact BoundedValueLet.run_sound env rhsExpr body rhs out before rhsSound inSource
    · obtain ⟨existsType,proof⟩ := BoundedValueLet.run_sound env rhsExpr target rhs out checked rhsSound inSource
      exact ⟨existsType,fun t member => (inBounded env rhsExpr body target inSource changed t).mpr (proof t member)⟩
  · obtain ⟨target,changed,hit⟩ := ExtendedRewrite.shape _ _ _ _ mixed
    obtain ⟨one,types⟩ := MixedMono.runBounded_sound env rhs rhsExpr target out hit rhsSound
    exact ⟨one,fun t member => (inMixedBounded env rhsExpr body target inSource changed t).mpr
      (types t member)⟩

theorem bounded_covers (env : Env) (rhsExpr body : Expr) (rhs out : Scheme)
    (returned : bounded env rhs body = some out)
    (rhsPos : ∀ t, Typing env rhsExpr t → ∃ u, rhs.Instance u ∧ Subtype u t)
    (rhsNeg : ∀ d, LocalTyping env.enums (env.locals.map Binding.signature) rhsExpr d →
      ∃ u, rhs.Instance u ∧ Accepts CastTable.empty u d)
    (inSource : ∃ u, Typing env rhsExpr u)
    (target : MonoTy) (typed : LocalTyping env.enums (SharedMono.scopeWith env
      (BoundedValueLet.binding env rhsExpr)) body target) :
    ∃ u, out.Instance u ∧ Subtype u target := by
  rcases prefer_shape _ _ _ returned with prior | mixed
  · rcases retry_shape _ _ _ _ prior with before | ⟨next,changed,checked⟩
    · exact BoundedValueLet.run_covers env rhsExpr body rhs out before rhsPos rhsNeg inSource target typed
    · exact BoundedValueLet.run_covers env rhsExpr next rhs out checked rhsPos rhsNeg inSource target
        ((inBounded env rhsExpr body next inSource changed target).mp typed)
  · obtain ⟨next,changed,hit⟩ := ExtendedRewrite.shape _ _ _ _ mixed
    exact MixedMono.runBounded_covers env rhs rhsExpr next out hit rhsPos rhsNeg target
      ((inMixedBounded env rhsExpr body next inSource changed target).mp typed)

theorem lexical_sound (env : Env) (source : Expr) (scheme : Scheme)
    (found : lexical env source = some scheme) :
    (∃ type, scheme.Instance type) ∧ ∀ type, scheme.Instance type → Typing env source type := by
  obtain ⟨target,changed,checked⟩ := lexical_shape env source scheme found
  have normalSound : (∃ type, scheme.Instance type) ∧ ∀ type, scheme.Instance type → Typing env target type := by
    rcases prefer_shape _ _ _ checked with old | mixed
    · exact LexicalWitness.run_sound env target scheme old
    · exact MixedMono.runLexical_sound env target scheme mixed
  exact ⟨normalSound.1,fun t member =>
    (inLexical env source target changed t).mpr (normalSound.2 t member)⟩

theorem lexical_covers (env : Env) (source : Expr) (scheme : Scheme) (t : MonoTy)
    (found : lexical env source = some scheme) (typed : Typing env source t) :
    ∃ u, scheme.Instance u ∧ Subtype u t := by
  obtain ⟨target,changed,checked⟩ := lexical_shape env source scheme found
  have normal := (inLexical env source target changed t).mp typed
  rcases prefer_shape _ _ _ checked with old | mixed
  · exact LexicalCoverage.lexical_witness_covers env target scheme t old normal
  · exact MixedMono.runLexical_covers env target scheme t mixed normal

/-- An independently certified impossible original lambda needs no
copied, floated or alias-normalized attempts. A failed candidate still
runs exactly the old retries, passing the already computed initial result. -/
def certifiedLexical (env : Env) (source : Expr) : Option Scheme :=
  match source with
  | .lam _ =>
    match LexicalWitness.run env source with
    | some result => some result
    | none =>
      match MixedMono.inspectLexical env source with
      | .inferred result => some result
      | .impossible => none
      | .inconclusive => ExtendedRewrite.runWithFirst (rawLexical env) env.locals.length source none
  | _ => lexical env source

@[simp] theorem certifiedLexical_eq (env : Env) (source : Expr) :
    certifiedLexical env source = lexical env source := by
  cases source <;> try rfl
  case lam body =>
    let term := Expr.lam body
    cases direct : LexicalWitness.run env term with
    | some result =>
      have raw : rawLexical env term = some result := by simp [rawLexical,prefer,direct]
      change (match LexicalWitness.run env term with
        | some s => some s
        | none => _) = ExtendedRewrite.run (rawLexical env) env.locals.length term
      rw [direct]
      exact (ExtendedRewrite.retains raw).symm
    | none =>
      have project := MixedMono.inspectLexical_projection env term
      cases observed : MixedMono.inspectLexical env term with
      | inferred result =>
        have mixed : MixedMono.runLexical env term = some result := by
          simpa only [observed,MixedMono.SourceVerdict.scheme?] using project.symm
        have raw : rawLexical env term = some result := by simp [rawLexical,prefer,direct,mixed]
        have old : lexical env term = some result := ExtendedRewrite.retains raw
        simpa [certifiedLexical,term,direct,observed] using old.symm
      | inconclusive =>
        have mixed : MixedMono.runLexical env term = none := by
          simpa only [observed,MixedMono.SourceVerdict.scheme?] using project.symm
        have raw : rawLexical env term = none := by simp [rawLexical,prefer,direct,mixed]
        have rest := ExtendedRewrite.runWithFirst_eq (rawLexical env) env.locals.length term
        rw [raw] at rest
        change _ = lexical env term
        change _ = ExtendedRewrite.run (rawLexical env) env.locals.length term at rest
        simpa [certifiedLexical,term,direct,observed,lexical] using rest
      | impossible =>
        have untyped := MixedMono.inspectLexical_impossible env term observed
        have old : lexical env term = none := by
          cases previous : lexical env term with
          | none => rfl
          | some result =>
            obtain ⟨inhabited,types⟩ := lexical_sound env term result previous
            obtain ⟨t,member⟩ := inhabited
            exact False.elim (untyped ⟨t,types t member⟩)
        simpa [certifiedLexical,term,direct,observed] using old.symm

/-- An inhabited lexical certificate for the source itself has priority
over every normalization or fallback producer. -/
theorem certifiedLexical_retains_original (env : Env) (source : Expr) (s : Scheme)
    (original : LexicalWitness.run env source = some s) :
    certifiedLexical env source = some s := by
  rw [certifiedLexical_eq]
  have raw : rawLexical env source = some s := by simp [rawLexical,prefer,original]
  cases source
  case lam body => exact ExtendedRewrite.retains raw
  all_goals
    simp only [lexical]
    split
    · exact ExtendedRewrite.retains raw
    · exact original

#print axioms certifiedLexical
#print axioms certifiedLexical_eq

end Yulang.Goal.AliasRoutes

namespace Yulang.Goal.AliasRoutes

private def rawSharedEligible (env : Env) (rhs : Scheme) (body : Expr) : Option Scheme :=
  prefer (SharedMono.runEligible env rhs body) (fun _ => MixedMono.runEligible env rhs body)

/-- Select exactly the old sharing result, using the full finite-tree test
for the actual composed packet rather than a depth-bounded witness retry. -/
def sharedEligible (env : Env) (rhs : Scheme) : Expr → Option Scheme :=
  ExtendedRewrite.run (rawSharedEligible env rhs) (arity env)

theorem sharedEligible_eq (env : Env) (rhs : Scheme) (ready : FiniteTree.eligible rhs = true) :
    sharedEligible env rhs = shared env rhs := by
  have same : rawSharedEligible env rhs = rawShared env rhs := by
    funext e
    simp only [rawSharedEligible,rawShared,SharedMono.runEligible_eq _ _ _ ready,
      MixedMono.runEligible_eq _ _ _ ready]
  simp [sharedEligible,shared,same]

theorem shared_eligible (env : Env) (rhs : Scheme) (body : Expr) (ready : FiniteTree.eligible rhs = true)
    (out : Scheme) (hit : shared env rhs body = some out) : FiniteTree.eligible out = true := by
  obtain ⟨target,_,got⟩ := ExtendedRewrite.shape _ _ _ _ hit
  rcases prefer_shape _ _ _ got with old | mixed
  · exact FiniteTree.shared_run_eligible env rhs target ready out old
  · exact FiniteTree.mixed_shared_run_eligible env rhs target ready out mixed

def boundedEligible (env : Env) (rhs : Scheme) (body : Expr) : Option Scheme :=
  prefer (retry (BoundedValueLet.runEligible env rhs) (arity env) body)
    (fun _ => ExtendedRewrite.run (MixedMono.runBoundedEligible env rhs) (arity env) body)

theorem boundedEligible_eq (env : Env) (rhs : Scheme) (body : Expr)
    (ready : FiniteTree.eligible rhs = true) : boundedEligible env rhs body = bounded env rhs body := by
  have old : BoundedValueLet.runEligible env rhs = BoundedValueLet.run env rhs :=
    funext fun e => BoundedValueLet.runEligible_eq env rhs e ready
  have mixed : MixedMono.runBoundedEligible env rhs = MixedMono.runBounded env rhs :=
    funext fun e => MixedMono.runBoundedEligible_eq env rhs e ready
  simp only [boundedEligible,bounded,old,mixed]

theorem bounded_eligible (env : Env) (rhs : Scheme) (body : Expr) (ready : FiniteTree.eligible rhs = true)
    (out : Scheme) (hit : bounded env rhs body = some out) : FiniteTree.eligible out = true := by
  rcases prefer_shape _ _ _ hit with old | mixed
  · rcases retry_shape _ _ _ _ old with original | ⟨target,_,copied⟩
    · exact FiniteTree.bounded_value_run_eligible env rhs body ready out original
    · exact FiniteTree.bounded_value_run_eligible env rhs target ready out copied
  · obtain ⟨target,_,got⟩ := ExtendedRewrite.shape _ _ _ _ mixed
    exact FiniteTree.mixed_bounded_run_eligible env rhs target ready out got

private theorem lexical_packet_eligible (env : Env) (e : Expr) (out : Scheme)
    (hit : LexicalWitness.run env e = some out) : FiniteTree.eligible out = true := by
  rw [LexicalWitness.run_compile_exact] at hit
  unfold LexicalWitness.runExact at hit
  split at hit
  · contradiction
  · rename_i s made
    split at hit
    · cases hit
      exact FiniteTree.lexical_eligible made
    · contradiction

private theorem mixed_lexical_packet_eligible (env : Env) (e : Expr) (out : Scheme)
    (hit : MixedMono.runLexical env e = some out) : FiniteTree.eligible out = true := by
  obtain ⟨p,found,rfl,_,_⟩ := MixedMono.runLexical_shape env e out hit
  apply FiniteTree.mixed_eligible
  rwa [MixedMono.lexicalEmission_original]

theorem lexical_eligible (env : Env) (e : Expr) (out : Scheme)
    (hit : certifiedLexical env e = some out) : FiniteTree.eligible out = true := by
  rw [certifiedLexical_eq] at hit
  obtain ⟨target,_,got⟩ := lexical_shape env e out hit
  rcases prefer_shape _ _ _ got with direct | mixed
  · exact lexical_packet_eligible env target out direct
  · exact mixed_lexical_packet_eligible env target out mixed

private def rawLexicalUncapped (env : Env) (term : Expr) : Option Scheme :=
  prefer (LexicalWitness.runExact env term) (fun _ => MixedMono.runLexicalMemoized env term)

private theorem rawLexicalUncapped_eq (env : Env) : rawLexicalUncapped env = rawLexical env := by
  funext e
  simp only [rawLexicalUncapped,rawLexical,LexicalWitness.run_compile_exact,MixedMono.runLexical_compile]

/-- The same priorities as certifiedLexical, but only cap-free witness
checkers appear in its executable definitions, including the retries. -/
def certifiedLexicalUncapped (env : Env) (source : Expr) : Option Scheme :=
  match source with
  | .lam _ =>
    match LexicalWitness.runExact env source with
    | some result => some result
    | none =>
      match MixedMono.inspectLexical env source with
      | .inferred result => some result
      | .impossible => none
      | .inconclusive => ExtendedRewrite.runWithFirst (rawLexicalUncapped env) env.locals.length source none
  | _ => if directMixedCase source then
      ExtendedRewrite.run (rawLexicalUncapped env) env.locals.length source
    else LexicalWitness.runExact env source

theorem certifiedLexicalUncapped_eq (env : Env) (source : Expr) :
    certifiedLexicalUncapped env source = certifiedLexical env source := by
  cases source <;>
    simp only [certifiedLexicalUncapped,certifiedLexical,lexical,rawLexicalUncapped_eq,
      LexicalWitness.run_compile_exact]

#print axioms sharedEligible
#print axioms boundedEligible
#print axioms certifiedLexicalUncapped
#print axioms sharedEligible_eq
#print axioms boundedEligible_eq
#print axioms certifiedLexicalUncapped_eq
end Yulang.Goal.AliasRoutes
