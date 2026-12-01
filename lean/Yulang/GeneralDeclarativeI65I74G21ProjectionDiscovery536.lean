import Yulang.GeneralDeclarativeI65I74G21IndependentProjection535

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Request visible)
open CommonDeclaredNominalInspection (Registry)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralNominalCenteredHeadMatExpressions (Expr)

def inferDeclaredTape536 (e : Environment) (table : Registry) (key arity : Nat) : Option (List Site) :=
  (List.range arity).mapM fun i => (declaredAt e table key arity i).map (Site.mk i)

private theorem reread_installed_params536 {e table key arity} (xs : List Site)
    (h : ∀ a ∈ xs, declaredAt e table key arity a.ordinal = some a.parameter) :
    (xs.map Site.ordinal).mapM (fun i => (declaredAt e table key arity i).map (Site.mk i)) =
      some xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have head := h a (List.mem_cons_self ..)
    have tail := ih (fun b mem => h b (List.mem_cons_of_mem _ mem))
    cases a
    simp [List.mapM_cons,head,tail]

theorem infer_the_full_declared_tape_from_every_accepted_source536
    {e table key arity left right tape} (h : checkTape e table key arity left right tape = true) :
    inferDeclaredTape536 e table key arity = some tape := by
  obtain ⟨_,_,_,ord,checked⟩ := check_tape_exact.mp h
  unfold inferDeclaredTape536
  rw [←ord]
  apply reread_installed_params536
  intro a mem
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (checked a mem)).1

structure DiscoveredProjection536 where
  wire : OriginalKindWire
  kinds : List Site
  code : Expr

def allOriginPairs536 (s : State) : List (Nat × Nat) :=
  (List.range s.origins.length).flatMap fun l =>
    (List.range s.origins.length).map fun r => (l,r)

def tryProvenancePair536 (s : State) (q : Request) (i a : Nat) (kinds : List Site)
    (pair : Nat × Nat) : Option DiscoveredProjection536 := do
  let wire : OriginalKindWire := ⟨i,a,pair.1,pair.2⟩
  let code ← projectOriginalMixedHead s q wire kinds
  pure ⟨wire,kinds,code⟩

/-- Enumerate finite physical pairs, not all mathematical models. The only
claimed data are read from the original request and declared registry. -/
def discoverAuthoredProjections536 (s : State) (q : Request) (i a : Nat) :
    List DiscoveredProjection536 :=
  match (visible s q)[i]? with
  | none => []
  | some d =>
    match d.head[a]? with
    | some (.app key children) =>
      match inferDeclaredTape536 s.current.environment s.modes key children.length with
      | none => []
      | some kinds => (allOriginPairs536 s).filterMap (tryProvenancePair536 s q i a kinds)
    | _ => []

private theorem an_emitted_origin_pair_is_positive536 {s q i a kinds pair out}
    (h : tryProvenancePair536 s q i a kinds pair = some out) :
    out.wire.candidateOrdinal = i ∧ out.wire.argumentOrdinal = a ∧
      AuthoredFlatProjection s q out.wire out.kinds out.code := by
  obtain ⟨e,run,found⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj found
  exact ⟨rfl,rfl,the_checked_projection_is_sound_and_complete_on_the_independent_flat_rule.mp run⟩

theorem discovery_is_exact_for_all_authored_origin_pairs536 {s q i a out} :
    out ∈ discoverAuthoredProjections536 s q i a ↔
    out.wire.candidateOrdinal = i ∧ out.wire.argumentOrdinal = a ∧
      AuthoredFlatProjection s q out.wire out.kinds out.code := by
  constructor
  · intro found
    unfold discoverAuthoredProjections536 at found
    repeat' first
      | exact an_emitted_origin_pair_is_positive536 (List.mem_filterMap.mp found).choose_spec.2
      | exact (List.not_mem_nil found).elim
      | split at found
  · rcases out with ⟨⟨iv,av,low,high⟩,kinds,e⟩
    rintro ⟨ev,ea,proof⟩
    change iv = i at ev
    change av = a at ea
    subst iv av
    let w : OriginalKindWire := ⟨i,a,low,high⟩
    have run := the_checked_projection_is_sound_and_complete_on_the_independent_flat_rule.mpr proof
    obtain ⟨input,key,children,_,read,pos,tape,_,_⟩ := proof
    have atCandidate : (visible s q)[i]? = some input.decl := input.candidateAt
    have atHead : input.decl.head[a]? = some (.app key children) := input.headAt.trans (congrArg some pos)
    have inLow : low < s.origins.length := (List.getElem?_eq_some_iff.mp input.lowerAt).1
    have inHigh : high < s.origins.length := (List.getElem?_eq_some_iff.mp input.upperAt).1
    simp only [discoverAuthoredProjections536,atCandidate,atHead,infer_the_full_declared_tape_from_every_accepted_source536 tape]
    apply List.mem_filterMap.mpr
    refine ⟨(low,high),?_,?_⟩
    · exact List.mem_flatMap.mpr ⟨low,List.mem_range.mpr inLow,
        List.mem_map.mpr ⟨high,List.mem_range.mpr inHigh,rfl⟩⟩
    · simp [tryProvenancePair536,run]

theorem discovery_cannot_succeed_without_two_actual_source_origins536 {s q i a out}
    (ok : out ∈ discoverAuthoredProjections536 s q i a) :
    ∃ a' : OriginalKindInput s q out.wire,
      s.origins[out.wire.lowerOrigin]? = some a'.left ∧
      s.origins[out.wire.upperOrigin]? = some a'.right ∧
      a'.left.issuer = q.occurrence ∧ a'.right.issuer = q.occurrence := by
  obtain ⟨orig,_,_,_,_,_,_,_,_⟩ := (discovery_is_exact_for_all_authored_origin_pairs536.mp ok).2.2
  exact ⟨orig,orig.lowerAt,orig.upperAt,orig.lowerIssuer,orig.upperIssuer⟩

end Yulang.G21OriginalKind535
