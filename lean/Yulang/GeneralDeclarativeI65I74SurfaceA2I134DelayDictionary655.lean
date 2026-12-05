import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Stitched655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

def MixedCandidate655.core (d : MixedCandidate655) : WhereCandidate654 :=
  ⟨d.head,d.clauses,d.methods⟩

structure GeneratedDictionary655 where
  tape : SelectedDelay655
  member : LiteralMember654
  upstream : ClosedProduction655
  downstream : ClosedProduction655
  actualInput : String
  valuePair : ValuePair654
  valueWitnesses : List ValueFlow654
  row : Receipt
  rowEdges : List (RowKey × RowKey)
  deriving DecidableEq, Repr

def readGeneratedDictionary655 (files : List OriginalFile) (q : OriginalOccurrence)
    (r : MixedRoleResult655) : Option GeneratedDictionary655 := do
  let d ← r.delayed
  let .reopened first actual (some second) := d.evidence | none
  if second.child.ty.nominal = d.plan.expected then
    let e ← readEntry files q.path
    let a := r.source.inputs.source.argument
    let member ← selectLiteralMember files e d.selected.core a.call.method
    let lo ← certifySlice files (receiverWindow a) a.call.receiver.emit
    let hi ← certifySlice files (headFirstWindow d.selected.head) d.selected.head.head.first.emit
    let pair : ValuePair654 := ⟨lo,hi⟩
    return ⟨d,member,first,second,actual,pair,flowWitnesses pair,
      makeReceipt a d.selected.head,rosterFlows r.source.inputs.source⟩
  else none

def GeneratedDictionaryWritten655 (files : List OriginalFile) (q : OriginalOccurrence)
    (r : MixedRoleResult655) (o : GeneratedDictionary655) : Prop :=
  let a := r.source.inputs.source.argument
  r.delayed = some o.tape ∧
  o.tape.evidence = .reopened o.upstream o.actualInput (some o.downstream) ∧
  o.downstream.child.ty.nominal = o.tape.plan.expected ∧
  (∃ e, EntryReadWritten files q.path e ∧
    LiteralSelectionWritten files e o.tape.selected.core a.call.method o.member) ∧
  o.valuePair.receiver = receiverWindow a ∧
  WindowInOriginal files a.call.receiver.emit.toUTF8 o.valuePair.receiver ∧
  o.valuePair.pattern = headFirstWindow o.tape.selected.head ∧
  WindowInOriginal files o.tape.selected.head.head.first.emit.toUTF8 o.valuePair.pattern ∧
  o.valueWitnesses = flowWitnesses o.valuePair ∧
  o.row = makeReceipt a o.tape.selected.head ∧
  o.rowEdges = rosterFlows r.source.inputs.source

theorem generated_dictionary_exact655 (files : List OriginalFile) (q : OriginalOccurrence)
    (r : MixedRoleResult655) (o : GeneratedDictionary655) :
    readGeneratedDictionary655 files q r = some o ↔ GeneratedDictionaryWritten655 files q r o := by
  constructor
  · intro read
    unfold readGeneratedDictionary655 at read
    obtain ⟨d,delayed,selected⟩ := Option.bind_eq_some_iff.mp read
    split at selected
    · rename_i first actual second source
      split at selected
      · rename_i cmp
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at selected
        obtain ⟨e,entry,member,body,lo,left,hi,right,eq⟩ := selected
        cases Option.some.inj eq
        obtain ⟨l,lb⟩ := (certify_original_exact _ _ _ _).mp left
        obtain ⟨u,ub⟩ := (certify_original_exact _ _ _ _).mp right
        exact ⟨delayed,source,cmp,
          ⟨e,(direct_entry_exact _ _ _).mp entry,(select_literal_exact _ _ _ _ _).mp body⟩,
          l,lb,u,ub,rfl,rfl,rfl⟩
      · contradiction
    · contradiction
  · rintro ⟨delay,flow,same,⟨e,en,member⟩,l,lb,h,hb,w,row,edges⟩
    have re := (direct_entry_exact _ _ _).mpr en
    have m := (select_literal_exact _ _ _ _ _).mpr member
    have lo := (certify_original_exact _ _ _ _).mpr ⟨l,lb⟩
    have hi := (certify_original_exact _ _ _ _).mpr ⟨h,hb⟩
    cases o
    dsimp only at delay flow same m lo hi w row edges
    simp [readGeneratedDictionary655,delay,flow,same,re,m,lo,hi,w,row,edges]

theorem generated_dictionary_uses_original_producer655 {files : List OriginalFile} {q : OriginalOccurrence}
    {r : MixedRoleResult655} {o : GeneratedDictionary655}
    (auth : MixedRoleWritten655 files q r)
    (written : GeneratedDictionaryWritten655 files q r o) :
    o.actualInput = o.upstream.child.ty.nominal ∧
    (∃ tag src, EnumWritten r.source.prelude.source o.actualInput tag src) ∧
    ChildTokensWritten files r.source.prelude o.upstream.child o.upstream.tokens ∧
    ChildTokensWritten files r.source.prelude o.downstream.child o.downstream.tokens := by
  have external := auth.2
  rw [written.1] at external
  have selected : SelectedDelayWritten655 files r.source o.tape := external
  obtain ⟨_,_,_,_,semantic⟩ := selected
  rw [written.2.1] at semantic
  obtain ⟨_,_,first,same,second⟩ := semantic
  exact ⟨same,second.1,first.2.2,second.2.2⟩

theorem generated_dictionary_models655 {files : List OriginalFile} {q : OriginalOccurrence}
    {r : MixedRoleResult655} {o : GeneratedDictionary655}
    (w : GeneratedDictionaryWritten655 files q r o) (vals : ValueKey654 → RegularVal635)
    (compact : Fin 4 → RegularVal635) (rows : GlobalRows)
    (identified : WrittenValueVal654 o.valuePair vals compact) :
    (PhysicalValueMeaning654 o.valuePair vals ∧ SourceRosterRows r.source.inputs.source rows) ↔
    ((solveWrittenInputs (o.valueWitnesses.map (eraseValueFlow o.valuePair))).Models
      (fun _ _ => True) compact ∧
      rows (.seed r.source.inputs.source.argument.callbackSite) =
        r.source.inputs.source.argument.body.seed ∧ GlobalModel o.rowEdges rows) := by
  obtain ⟨_,_,_,_,_,_,_,_,vw,_,re⟩ := w
  rw [vw,re,← physical_value_models_exact _ _ _ identified,← roster_model_exact]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
