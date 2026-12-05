import Yulang.GeneralDeclarativeI65I74SurfaceA2I134DelaySyntax655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

structure ClosedProduction655 where
  child : GroundChild
  tokens : ChildTokens654
  deriving DecidableEq, Repr

def readClosedProduction655 (files : List OriginalFile) (p : PreludePacket) (seed : String)
    (scope : Scope) : Option ClosedProduction655 := do
  let _ ← getEnum p.source seed
  let child ← groundChild p.source seed scope
  let tokens ← readChildTokens files p child
  return ⟨child,tokens⟩

def ClosedProductionWritten655 (files : List OriginalFile) (p : PreludePacket)
    (seed : String) (scope : Scope) (o : ClosedProduction655) : Prop :=
  (∃ tag row, EnumWritten p.source seed tag row) ∧
  (∃ leaf, LeafWritten p.source seed scope leaf ∧ ExactChild p.source seed scope leaf o.child) ∧
  ChildTokensWritten files p o.child o.tokens

theorem closed_production_exact655 (files : List OriginalFile) (p : PreludePacket)
    (seed : String) (scope : Scope) (o : ClosedProduction655) :
    readClosedProduction655 files p seed scope = some o ↔ ClosedProductionWritten655 files p seed scope o := by
  constructor
  · intro rd
    simp only [readClosedProduction655,Option.bind_eq_bind,Option.bind_eq_some_iff] at rd
    obtain ⟨⟨i,tag⟩,r,c,s,t,rt,eq⟩ := rd
    cases Option.some.inj eq
    exact ⟨⟨tag,i,(enum_lookup_iff _ _ _ _).mp r⟩,actual_child_has_authored_origin s,
      (read_child_tokens_exact _ _ _ _).mp rt⟩
  · rintro ⟨⟨tag,i,r⟩,⟨leaf,w,ex⟩,tokens⟩
    have en := (enum_lookup_iff _ _ _ _).mpr r
    obtain ⟨c,rd,eq⟩ := authored_child_replays w
    have same := original_child_unique _ _ _ _ _ _ eq ex
    have orig := same ▸ rd
    have read := (read_child_tokens_exact _ _ _ _).mpr tokens
    cases o
    simp [readClosedProduction655,en,orig,read]

/-- Only a written, completed child may release an input shape.
Token evidence is total once that older child relation is established. -/
theorem original_closed_production_total655 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PreludePacket} (pre : PreludeOriginWritten files q p) {seed : String} {scope : Scope}
    (atom : ∃ tag row, EnumWritten p.source seed tag row) {leaf : I123.LeafOrigin}
    (w : LeafWritten p.source seed scope leaf) :
    ∃ o, readClosedProduction655 files p seed scope = some o ∧
      ExactChild p.source seed scope leaf o.child := by
  obtain ⟨c,_,body⟩ := authored_child_replays w
  obtain ⟨tokens,loc⟩ := retained_child_tokens_total pre w body
  exact ⟨⟨c,tokens⟩,(closed_production_exact655 _ _ _ _ _).mpr ⟨atom,⟨leaf,w,body⟩,loc⟩,body⟩

def sourceProviderScope655 (p : DemandPair655) : Scope :=
  ⟨p.binder,p.provider.clause.role,some (p.provideSlot,.outVar p.binder)⟩

def sourceConsumerScope655 (p : DemandPair655) : Scope :=
  ⟨p.binder,p.consumer.clause.role,some (p.consumeSlot,.named p.expected)⟩

inductive DelayedEvidence655 where
  | selfOnly
  | providerNotClosed (seed : String)
  | reopened (upstream : ClosedProduction655) (input : String) (downstream : Option ClosedProduction655)
  deriving DecidableEq, Repr

/-- No use of the consumer's expected output as an input-type guess.
A missing closed witness does not imply language rejection. A
reopened demand can itself be still unmaterialized. -/
def replayDelayed655 (files : List OriginalFile) (p : PreludePacket) (plan : DemandPair655) :
    DelayedEvidence655 :=
  match plan.seed with
  | none => .selfOnly
  | some seed =>
    match readClosedProduction655 files p seed (sourceProviderScope655 plan) with
    | none => .providerNotClosed seed
    | some upstream =>
      let actual := upstream.child.ty.nominal
      .reopened upstream actual
        (readClosedProduction655 files p actual (sourceConsumerScope655 plan))

def OptionalProductionWritten655 (files : List OriginalFile) (p : PreludePacket) (seed : String)
    (s : Scope) : Option ClosedProduction655 → Prop
  | none => ∀ o, ¬ ClosedProductionWritten655 files p seed s o
  | some o => ClosedProductionWritten655 files p seed s o

theorem optional_production_exact655 (files : List OriginalFile) (p : PreludePacket) (seed : String)
    (s : Scope) (o : Option ClosedProduction655) :
    readClosedProduction655 files p seed s = o ↔ OptionalProductionWritten655 files p seed s o := by
  cases o with
  | some o => exact closed_production_exact655 _ _ _ _ _
  | none =>
    constructor
    · intro rd o bad
      have read := (closed_production_exact655 _ _ _ _ _).mpr bad
      rw [rd] at read
      contradiction
    · intro no
      cases rd : readClosedProduction655 files p seed s with
      | none => rfl
      | some o => exact False.elim (no o ((closed_production_exact655 _ _ _ _ _).mp rd))

def DelayedEvidenceWritten655 (files : List OriginalFile) (p : PreludePacket) (plan : DemandPair655) :
    DelayedEvidence655 → Prop
  | .selfOnly => plan.seed = none
  | .providerNotClosed n =>
    plan.seed = some n ∧ OptionalProductionWritten655 files p n (sourceProviderScope655 plan) none
  | .reopened first actual later =>
    ∃ seed, plan.seed = some seed ∧
      ClosedProductionWritten655 files p seed (sourceProviderScope655 plan) first ∧
      actual = first.child.ty.nominal ∧
      OptionalProductionWritten655 files p actual (sourceConsumerScope655 plan) later

theorem delayed_evidence_exact655 (files : List OriginalFile) (p : PreludePacket) (plan : DemandPair655)
    (out : DelayedEvidence655) :
    replayDelayed655 files p plan = out ↔ DelayedEvidenceWritten655 files p plan out := by
  constructor
  · intro rd
    cases seed : plan.seed with
    | none =>
      have same : .selfOnly = out := by simpa [replayDelayed655,seed] using rd
      cases same
      exact seed
    | some s =>
      cases first : readClosedProduction655 files p s (sourceProviderScope655 plan) with
      | none =>
        have same : .providerNotClosed s = out := by simpa [replayDelayed655,seed,first] using rd
        cases same
        exact ⟨seed,(optional_production_exact655 _ _ _ _ _).mp first⟩
      | some initial =>
        have same : .reopened initial initial.child.ty.nominal
            (readClosedProduction655 files p initial.child.ty.nominal (sourceConsumerScope655 plan)) = out :=
          by simpa [replayDelayed655,seed,first] using rd
        cases same
        exact ⟨s,seed,(closed_production_exact655 _ _ _ _ _).mp first,rfl,
          (optional_production_exact655 _ _ _ _ _).mp rfl⟩
  · cases out with
    | selfOnly =>
      intro authored
      have seed : plan.seed = none := authored
      simp [replayDelayed655,seed]
    | providerNotClosed n =>
      rintro ⟨seed,no⟩
      simp [replayDelayed655,seed,(optional_production_exact655 _ _ _ _ _).mpr no]
    | reopened first actual later =>
      rintro ⟨s,seed,pr,equal,cons⟩
      cases equal
      simp [replayDelayed655,seed,(closed_production_exact655 _ _ _ _ _).mpr pr,
        (optional_production_exact655 _ _ _ _ _).mpr cons]

theorem reopening_demands_real_producer655 (files : List OriginalFile) (p : PreludePacket)
    (plan : DemandPair655) (upstream : ClosedProduction655) (actual : String)
    (downstream : Option ClosedProduction655)
    (read : replayDelayed655 files p plan = .reopened upstream actual downstream) :
    actual = upstream.child.ty.nominal ∧
      ∃ seed leaf, plan.seed = some seed ∧
        LeafWritten p.source seed (sourceProviderScope655 plan) leaf ∧
        ExactChild p.source seed (sourceProviderScope655 plan) leaf upstream.child ∧
        ChildTokensWritten files p upstream.child upstream.tokens := by
  obtain ⟨s,eq,⟨_,⟨leaf,l,c⟩,tok⟩,same,_⟩ := (delayed_evidence_exact655 _ _ _ _).mp read
  exact ⟨same,s,leaf,eq,l,c,tok⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
