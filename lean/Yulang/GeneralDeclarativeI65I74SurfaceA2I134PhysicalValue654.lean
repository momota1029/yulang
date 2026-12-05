import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Observer654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

structure ValueKey654 where
  role : PortRole635
  site : FileSite
  deriving DecidableEq, Repr

structure ValuePair654 where
  receiver : FileSite
  pattern : FileSite
  deriving DecidableEq, Repr

def ValuePair654.key (p : ValuePair654) (r : PortRole635) : ValueKey654 :=
  ⟨r,match r with
    | .actual | .actualAnchor => p.receiver
    | .demand | .demandAnchor => p.pattern⟩

theorem physical_value_distinct (p : ValuePair654) : Function.Injective p.key :=
  fun _ _ e => congrArg ValueKey654.role e

structure ValueFlow654 where
  fromKey : ValueKey654
  intoKey : ValueKey654
  deriving DecidableEq, Repr

def flowWitnesses (p : ValuePair654) : List ValueFlow654 :=
  [⟨p.key .actual,p.key .demand⟩,
   ⟨p.key .actual,p.key .actualAnchor⟩,
   ⟨p.key .demand,p.key .demandAnchor⟩]

inductive AuthoredValueFlow (p : ValuePair654) : ValueKey654 → ValueKey654 → Prop where
  | comparison : AuthoredValueFlow p (p.key .actual) (p.key .demand)
  | actualIdentity : AuthoredValueFlow p (p.key .actual) (p.key .actualAnchor)
  | demandIdentity : AuthoredValueFlow p (p.key .demand) (p.key .demandAnchor)

theorem authored_value_flow_exact (p : ValuePair654) (u v : ValueKey654) :
    ⟨u,v⟩ ∈ flowWitnesses p ↔ AuthoredValueFlow p u v := by
  constructor
  · intro mem
    simp only [flowWitnesses,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with x | x | x
    · cases ValueFlow654.mk.inj x
      subst u v
      exact .comparison
    · cases ValueFlow654.mk.inj x
      subst u v
      exact .actualIdentity
    · cases ValueFlow654.mk.inj x
      subst u v
      exact .demandIdentity
  · intro auth
    cases auth <;> simp [flowWitnesses]

def eraseValueFlow (p : ValuePair654) (e : ValueFlow654) : SourceEquality 4 :=
  ⟨0,⟨p.receiver.lo,p.receiver.hi⟩,leftSlot e.fromKey.role,leftSlot e.intoKey.role,.ordinaryValue⟩

theorem erase_physical_value_flows (p : ValuePair654) :
    (flowWitnesses p).map (eraseValueFlow p) = valueSliceEdges p.receiver := rfl

def WrittenValueVal654 (p : ValuePair654) (v : ValueKey654 → RegularVal635)
    (u : Fin 4 → RegularVal635) : Prop :=
  ∀ r, u (leftSlot r) = v (p.key r)

def PhysicalValueMeaning654 (p : ValuePair654) (v : ValueKey654 → RegularVal635) : Prop :=
  ∀ a b, AuthoredValueFlow p a b →
    RegularInferenceModel.Equivalent (Row := Unit) (fun _ _ => True) (v a) (v b)

theorem physical_value_models_exact (p : ValuePair654) (v : ValueKey654 → RegularVal635)
    (u : Fin 4 → RegularVal635) (read : WrittenValueVal654 p v u) :
    PhysicalValueMeaning654 p v ↔
      (solveWrittenInputs ((flowWitnesses p).map (eraseValueFlow p))).Models (fun _ _ => True) u := by
  rw [erase_physical_value_flows,← left_value_graph_exact]
  constructor
  · intro source
    exact ⟨by rw [read .actual,read .demand]; exact source _ _ .comparison,
      by rw [read .actual,read .actualAnchor]; exact source _ _ .actualIdentity,
      by rw [read .demand,read .demandAnchor]; exact source _ _ .demandIdentity⟩
  · rintro ⟨eq,act,dem⟩ a b edge
    cases edge with
    | comparison => simpa only [read .actual,read .demand] using eq
    | actualIdentity => simpa only [read .actual,read .actualAnchor] using act
    | demandIdentity => simpa only [read .demand,read .demandAnchor] using dem

theorem every_source_value_assignment (p : ValuePair654) (v : ValueKey654 → RegularVal635) :
    ∃ u, WrittenValueVal654 p v u :=
  ⟨fun i => v (p.key (C653.leftRole i)),fun r => by simp only [left_role_slot]⟩

theorem every_compact_value_assignment (p : ValuePair654) (u : Fin 4 → RegularVal635) :
    ∃ v, WrittenValueVal654 p v u :=
  ⟨fun k => u (leftSlot k.role),fun _ => rfl⟩

def ReadyWhereDict654.valuePair : ReadyWhereDict654 → ValuePair654
  | .string w => ⟨w.actualPort,w.demandPort⟩
  | .nominal w => ⟨w.actualPort,w.demandPort⟩

def ReadyWhereDict654.selected : ReadyWhereDict654 → WhereCandidate654
  | .string w => w.selected
  | .nominal w => w.selected

def ReadyWhereDict654.valueProblem : ReadyWhereDict654 → List (SourceEquality 4)
  | .string w => w.valueEdges
  | .nominal w => w.valueEdges

def ReadyWhereDict654.rowProblem : ReadyWhereDict654 → List (RowKey × RowKey)
  | .string w => w.rowEdges
  | .nominal w => w.rowEdges

/-- The two byte windows agree with the recovered first receiver and
selected head pattern. Solver indices are *outputs* of their roles. -/
def OriginalValuePairWritten (files : List OriginalFile) (p : ScopedTypedWhere654)
    (w : ReadyWhereDict654) : Prop :=
  let a := p.inputs.source.argument
  w.valuePair.receiver = receiverWindow a ∧
  WindowInOriginal files a.call.receiver.emit.toUTF8 w.valuePair.receiver ∧
  w.valuePair.pattern = headFirstWindow w.selected.head ∧
  WindowInOriginal files w.selected.head.head.first.emit.toUTF8 w.valuePair.pattern ∧
  w.valueProblem = (flowWitnesses w.valuePair).map (eraseValueFlow w.valuePair) ∧
  w.rowProblem = rosterFlows p.inputs.source

theorem original_ready_value_pair {files : List OriginalFile} {q : OriginalOccurrence}
    {p : ScopedTypedWhere654} {w : ReadyWhereDict654} (auth : ReadyDictionaryWritten files q p w) :
    OriginalValuePairWritten files p w := by
  cases w with
  | string w =>
    obtain ⟨_,_,_,_,_,_,_,_,left,lb,right,rb,vr,rr⟩ := auth
    exact ⟨left,lb,right,rb,vr,rr⟩
  | nominal w =>
    obtain ⟨_,_,_,_,_,_,_,_,left,lb,right,rb,vr,rr⟩ := auth
    exact ⟨left,lb,right,rb,vr,rr⟩

theorem original_ready_value_flow_windows {files : List OriginalFile} {q : OriginalOccurrence}
    {p : ScopedTypedWhere654} {w : ReadyWhereDict654} (auth : ReadyDictionaryWritten files q p w)
    (u v : ValueKey654) :
    ⟨u,v⟩ ∈ flowWitnesses w.valuePair ↔
      AuthoredValueFlow w.valuePair u v ∧
      (∃ t : String, WindowInOriginal files t.toUTF8 u.site) ∧
      (∃ t : String, WindowInOriginal files t.toUTF8 v.site) := by
  obtain ⟨_,actual,_,demand,_,_⟩ := original_ready_value_pair auth
  constructor
  · intro mem
    have edge := (authored_value_flow_exact _ _ _).mp mem
    refine ⟨edge,?_⟩
    cases edge with
    | comparison => exact ⟨⟨_,actual⟩,⟨_,demand⟩⟩
    | actualIdentity => exact ⟨⟨_,actual⟩,⟨_,actual⟩⟩
    | demandIdentity => exact ⟨⟨_,demand⟩,⟨_,demand⟩⟩
  · exact fun h => (authored_value_flow_exact _ _ _).mpr h.1

/-- All models of an accepted materialized answer are represented by
source-key assignments on the first value position and separate
file-qualified row keys on the second. The theorem does not invent a
value equation for the row or require it as a candidate filter. -/
theorem checked_physical_original_models (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (w : ReadyWhereDict654) (t : Option ReleaseTokens654)
    (auth : checkObservation files q ⟨⟨.elected p,some w⟩,t⟩ = true)
    (v : ValueKey654 → RegularVal635) (u : Fin 4 → RegularVal635) (rows : GlobalRows)
    (assign : WrittenValueVal654 w.valuePair v u) :
    (PhysicalValueMeaning654 w.valuePair v ∧ SourceRosterRows p.inputs.source rows) ↔
    ((solveWrittenInputs w.valueProblem).Models (fun _ _ => True) u ∧
      rows (.seed p.inputs.source.argument.callbackSite) = p.inputs.source.argument.body.seed ∧
      GlobalModel w.rowProblem rows) := by
  have rd : ReadyDictionaryWritten files q p w := ((checked_observation_exact _ _ _).mp auth).1.2
  have data := original_ready_value_pair rd
  rw [data.2.2.2.2.1,data.2.2.2.2.2,← physical_value_models_exact _ _ _ assign,
    ← roster_model_exact]

/-- Arbitrary key assignments have fixed solver coordinates. Irrelevant
keys outside the four authored positions may have arbitrary values. -/
theorem compact_value_assignment_unique (p : ValuePair654) (v : ValueKey654 → RegularVal635)
    (u u' : Fin 4 → RegularVal635)
    (x : WrittenValueVal654 p v u) (y : WrittenValueVal654 p v u') : u = u' := by
  funext i
  rw [← left_slot_role i, x (C653.leftRole i), y (C653.leftRole i)]

def WrittenInterpretations654 (p : ScopedTypedWhere654) (w : ReadyWhereDict654)
    (v : ValueKey654 → RegularVal635) (source : FileSite → Shape → RegularVal635)
    (pattern : FileSite → Pat → RegularVal635) : Prop :=
  v (w.valuePair.key .actualAnchor) =
    source w.valuePair.receiver (shapeAtRead p.prelude.graph p.inputs.source.argument.call.receiver) ∧
  v (w.valuePair.key .demandAnchor) =
    pattern w.valuePair.pattern w.selected.head.head.first

def InterpretedOriginalValues654 (p : ScopedTypedWhere654) (w : ReadyWhereDict654)
    (v : ValueKey654 → RegularVal635) (source : FileSite → Shape → RegularVal635)
    (pattern : FileSite → Pat → RegularVal635) : Prop :=
  let equiv := RegularInferenceModel.Equivalent (Row := Unit) (fun _ _ => True)
  equiv (v (w.valuePair.key .actual)) (v (w.valuePair.key .demand)) ∧
  equiv (v (w.valuePair.key .actual))
    (source w.valuePair.receiver (shapeAtRead p.prelude.graph p.inputs.source.argument.call.receiver)) ∧
  equiv (v (w.valuePair.key .demand)) (pattern w.valuePair.pattern w.selected.head.head.first)

/-- The semantic anchor condition chooses interpretations, not admissible
the source syntax, and is never an input to the original observer. Under that
explicit assignment condition, the graph includes exactly the written
both-sided ordinary equality and separate one-way row constraints. -/
theorem checked_interpreted_original_models (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (w : ReadyWhereDict654) (t : Option ReleaseTokens654)
    (auth : checkObservation files q ⟨⟨.elected p,some w⟩,t⟩ = true)
    (v : ValueKey654 → RegularVal635) (u : Fin 4 → RegularVal635) (rows : GlobalRows)
    (source : FileSite → Shape → RegularVal635) (pattern : FileSite → Pat → RegularVal635)
    (assign : WrittenValueVal654 w.valuePair v u)
    (meaning : WrittenInterpretations654 p w v source pattern) :
    (InterpretedOriginalValues654 p w v source pattern ∧ SourceRosterRows p.inputs.source rows) ↔
    ((solveWrittenInputs w.valueProblem).Models (fun _ _ => True) u ∧
      rows (.seed p.inputs.source.argument.callbackSite) = p.inputs.source.argument.body.seed ∧
      GlobalModel w.rowProblem rows) := by
  have meaningEq : PhysicalValueMeaning654 w.valuePair v ↔
      InterpretedOriginalValues654 p w v source pattern := by
    change (∀ a b, AuthoredValueFlow w.valuePair a b → _) ↔ _
    constructor
    · intro sourceMeaning
      exact ⟨sourceMeaning _ _ .comparison,
        by rw [← meaning.1]; exact sourceMeaning _ _ .actualIdentity,
        by rw [← meaning.2]; exact sourceMeaning _ _ .demandIdentity⟩
    · rintro ⟨cmp,src,dst⟩ a b proof
      cases proof with
      | comparison => exact cmp
      | actualIdentity => rwa [meaning.1]
      | demandIdentity => rwa [meaning.2]
  rw [← meaningEq]
  exact checked_physical_original_models _ _ _ _ _ auth _ _ _ assign

def observedValueFlows (r : OriginalObservation654) : List ValueFlow654 :=
  match r.result.ready with
  | none => []
  | some w => flowWitnesses w.valuePair

def checkValueWitnesses (files : List OriginalFile) (q : OriginalOccurrence)
    (r : OriginalObservation654) (ws : List ValueFlow654) : Bool :=
  checkObservation files q r && decide (ws = observedValueFlows r)

/-- Independent ordered authored relation for the witness list.
The claims include the two actual byte sites, not just their erased row IDs. -/
def WrittenValueWitnesses654 (r : OriginalObservation654) (ws : List ValueFlow654) : Prop :=
  match r.result.ready with
  | none => ws = []
  | some w =>
    let p := w.valuePair
    ws = [⟨p.key .actual,p.key .demand⟩,
      ⟨p.key .actual,p.key .actualAnchor⟩,
      ⟨p.key .demand,p.key .demandAnchor⟩]

theorem checked_original_value_witnesses (files : List OriginalFile) (q : OriginalOccurrence)
    (r : OriginalObservation654) (ws : List ValueFlow654) :
    checkValueWitnesses files q r ws = true ↔
      OriginalObservationWritten files q r ∧ WrittenValueWitnesses654 r ws := by
  simp only [checkValueWitnesses,Bool.and_eq_true,decide_eq_true_eq,checked_observation_exact]
  cases ready : r.result.ready <;> simp [observedValueFlows,WrittenValueWitnesses654,ready,flowWitnesses]

/-- A bare erased equality contains no demanded file path. This example
pattern explains why accepting a witness must separately check both
physical sites. -/
theorem demand_site_erases (p : ValuePair654) (e : ValueFlow654) (s : FileSite) :
    eraseValueFlow p {e with intoKey := {e.intoKey with site := s}} = eraseValueFlow p e := rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
