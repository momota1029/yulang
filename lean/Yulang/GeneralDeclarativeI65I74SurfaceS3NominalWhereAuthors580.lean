import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereActualFrames580

/-! Retain the authored physical equation order at a provisional child.
This is an ordinary value offer with exact stamps, not an old compiled
candidate head or a C561 authored input event. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Authors580
open Complete580 Frame580 ActualFrames580 RawHandoff578
open RetainedFull445 (FullProblem)
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeInlineTrace331 (Read)
open InputCoordinates475 (StampedRead FirstIs rawAt)
open SourceSupport502 (focusSource502 AuthoredEquationEvent561 OriginalRequest502)

def pendingProblem (p : TypedPrefix) (s : Stage) (root : Nat) (x : Receipt) : FullProblem :=
  focusSource502 (atWrittenRoot p s root) (provisionalChildRequest x)

/-- The source-emission list is shared across request focusing.
It is not manufactured by searching a raw payload. -/
def atChild (p : TypedPrefix) (s : Stage) (root : Nat) (x : Receipt)
    (located : ∀ seed ∈ s.equationSeeds, p.equations[seed.ordinal]? = some seed.row) :
    List (AuthoredEquationEvent561 (pendingProblem p s root x)) :=
  s.equationSeeds.attach.map (fun item => ⟨item.1.ordinal,item.1.row,located item.1 item.2⟩)

theorem authors_follow_actual_raw_ordinals {f : File} {q : Nat} {c : Call}
    {p : TypedPrefix} {s : Stage} (es : ExactStage f q c p s) (root : Nat) (x : Receipt) :
    (atChild p s root x (fun w inSeeds => (es.exactEquationSources w inSeeds).1)).map
      (fun a => (a.row,a.rawOrdinal)) = p.equations.zipIdx := by
  simp only [atChild,List.map_map]
  change s.equationSeeds.attach.map (fun w => (w.1.row,w.1.ordinal)) = p.equations.zipIdx
  exact (List.attach_map_val (f := fun w : RawEquationSeed => (w.row,w.ordinal))).trans es.exactEquationOrder

theorem physically_indexed_author {f : File} {q : Nat} {c : Call}
    {p : TypedPrefix} {s : Stage} (es : ExactStage f q c p s) (root : Nat) (x : Receipt)
    {index : Nat} {row : Equation} (hit : p.equations[index]? = some row) :
    ∃ a,
      (atChild p s root x (fun w inSeeds => (es.exactEquationSources w inSeeds).1))[index]? = some a ∧
      a.rawOrdinal = index ∧ a.row = row := by
  let asList := atChild p s root x (fun w inSeeds => (es.exactEquationSources w inSeeds).1)
  have atPair : (asList.map (fun a => (a.row,a.rawOrdinal)))[index]? = some (row,index) := by
    change ((atChild p s root x _).map (fun a => (a.row,a.rawOrdinal)))[index]? = _
    rw [authors_follow_actual_raw_ordinals es root x,List.getElem?_zipIdx]
    simp [hit]
  rw [List.getElem?_map] at atPair
  obtain ⟨a,loc,e⟩ := Option.map_eq_some_iff.mp atPair
  exact ⟨a,loc,congrArg Prod.snd e,congrArg Prod.fst e⟩

def enumOffer (r : EnumRead) : StampedRead :=
  ⟨r.rawOrdinal,r.rawOrdinal,⟨r.slot,.nominal r.constructorKey []⟩⟩

/-- Both independent physical positions reach the same point; the
original enum row itself supplies the first singleton source read.
No prechecked candidate or nominal mode is introduced. -/
theorem original_where_and_enum_offer_dovetail
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {s : Stage}
    {xs : List Receipt} {x : Receipt} {r : EnumRead} {i : Nat}
    (ht : ExactTape f q c t) (hp : Lower576.lower t = some p)
    (es : ExactStage f q c p s) (receipt : atStages p s = some xs) (part : x ∈ xs)
    (item : readEnumOperand p = some r) :
    let problem := pendingProblem p s i x
    let authors := atChild p s i x (fun w inSeeds => (es.exactEquationSources w inSeeds).1)
    let offer := enumOffer r
    x.receiverOrdinal = 0 ∧ offer.raw = 1 ∧ offer.author = 1 ∧
      FirstIs x.pointSlot [offer] offer ∧
      Read ⟨(rawAt problem).normal,[offer.row]⟩ .actual
        (.variable x.pointSlot) (.nominal r.constructorKey []) [] ∧
      ∃ a, authors[offer.author]? = some a ∧ a.rawOrdinal = offer.raw ∧ a.row = offer.row := by
  obtain ⟨hs,_,hr,ho⟩ := lowered_where_and_enum_read_share_the_original_slot ht hp receipt part item
  obtain ⟨_,_,_,_,atRow⟩ := enum_receipt_replays item
  have src := physically_indexed_author es i x atRow
  refine ⟨hr,ho,ho,⟨hs.symm,[],[],rfl,by simp⟩,?_,src⟩
  rw [hs]
  apply Read.expose (owner := r.slot) (raw := .nominal r.constructorKey [])
  · intro _ h
    cases h
  · exact GeneralDeclarativeLowerKnown321.alias_refl r.slot
  · exact List.mem_cons_self
  · exact .nominal .nil

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Authors580
