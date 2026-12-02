import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereSeedReplay580

/-! Full authored order, as opposed to making the intended item
first in a hand-picked singleton offer. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.CompleteOffer580
open Authors580 Complete580
open InputCoordinates475 (StampedRead FirstIs rawAt)
open SourceSupport502 (AuthoredEquationEvent561)
open RetainedFull445 (FullProblem)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeInlineTrace331 (Read)

def stamp {p : FullProblem} (a : AuthoredEquationEvent561 p) : StampedRead :=
  ⟨a.rawOrdinal,a.rawOrdinal,a.row⟩

def stampPair (p : Equation × Nat) : StampedRead := ⟨p.2,p.2,p.1⟩

theorem entire_order_uses_both_physical_coordinates {f : File} {q : Nat} {c : Call}
    {p : TypedPrefix} {s : Stage} (es : ExactStage f q c p s) (i : Nat) (x : Receipt) :
    let authors := atChild p s i x (fun seed m => (es.exactEquationSources seed m).1)
    authors.map stamp = p.equations.zipIdx.map stampPair := by
  dsimp only
  have h := authors_follow_actual_raw_ordinals es i x
  rw [←h,List.map_map]
  rfl

/-- On the entire authored emission sequence of the actual enum
case, the preceding receiver does not claim the same logical slot.
The first actual source read is at raw 1 / author 1, before any RHS. -/
theorem enum_offer_is_first_on_the_complete_original_author_sequence
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {s : Stage}
    {xs : List Receipt} {x : Receipt} {r : EnumRead} {i : Nat}
    (ht : ExactTape f q c t) (hp : Lower576.lower t = some p) (es : ExactStage f q c p s)
    (readWhere : atStages p s = some xs) (readOne : x ∈ xs)
    (readEnum : readEnumOperand p = some r) :
    let problem := pendingProblem p s i x
    let authors := atChild p s i x (fun seed m => (es.exactEquationSources seed m).1)
    let whole := authors.map stamp
    let offer := enumOffer r
    FirstIs x.pointSlot whole offer ∧
      Read ⟨(rawAt problem).normal,whole.map StampedRead.row⟩ .actual
        (.variable x.pointSlot) (.nominal r.constructorKey []) [] := by
  obtain ⟨thePoint,itemPoint,_,itemOrd⟩ :=
    lowered_where_and_enum_read_share_the_original_slot ht hp readWhere readOne readEnum
  obtain ⟨_,_,_,_,located⟩ := enum_receipt_replays readEnum
  rw [itemOrd] at located
  have first := (first_receiver_of_actual_prefix ht hp).1
  have rawShape : ∃ tail, p.equations = RootRow q :: (enumOffer r).row :: tail := by
    cases hp : p.equations with
    | nil => rw [hp] at first; contradiction
    | cons a tail =>
      rw [hp] at first located
      have ha : a = RootRow q := Option.some.inj first
      subst a
      cases tail with
      | nil => contradiction
      | cons b bs =>
        exact ⟨bs,by rw [Option.some.inj located]; rfl⟩
  obtain ⟨tail,ww⟩ := rawShape
  have xPoint := thePoint.trans itemPoint
  have oldFirst : (RootRow q).left ≠ x.pointSlot := by
    rw [xPoint]
    change 4 * q + 2 ≠ 4 * q + 3
    omega
  have offerStamp : enumOffer r = stampPair ((enumOffer r).row,1) := by
    unfold enumOffer stampPair
    rw [itemOrd]
  dsimp only
  rw [entire_order_uses_both_physical_coordinates es i x,ww]
  have summary :
      ((RootRow q :: (enumOffer r).row :: tail).zipIdx.map stampPair) =
        [stampPair (RootRow q,0)] ++ enumOffer r :: (tail.zipIdx 2).map stampPair := by
    rw [List.zipIdx_cons,List.zipIdx_cons,List.map_cons,List.map_cons,offerStamp]
    rfl
  rw [summary]
  refine ⟨⟨thePoint.symm, [stampPair (RootRow q,0)],(tail.zipIdx 2).map stampPair,rfl,?_⟩,?_⟩
  · intro witness h
    rw [List.mem_singleton.mp h]
    exact oldFirst
  · rw [thePoint]
    apply Read.expose (owner := r.slot) (raw := .nominal r.constructorKey [])
    · intro z h
      cases h
    · exact GeneralDeclarativeLowerKnown321.alias_refl r.slot
    · exact List.mem_map_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact .nominal .nil

/-- Erase the (already certified) source ordinal without losing the
authored row sequence. -/
theorem authored_rows_equal_raw_rows {f : File} {q : Nat} {c : Call}
    {p : TypedPrefix} {s : Stage} (es : ExactStage f q c p s) (i : Nat) (x : Receipt) :
    SourceSupport502.AuthoredRows561
      (atChild p s i x (fun seed m => (es.exactEquationSources seed m).1)) = p.equations := by
  have e := congrArg (List.map Prod.fst) (authors_follow_actual_raw_ordinals es i x)
  simp only [List.map_map] at e
  change SourceSupport502.AuthoredRows561 (atChild p s i x _) =
    p.equations.zipIdx.map Prod.fst at e
  have erase : ∀ (xs : List Equation) (k : Nat), (xs.zipIdx k).map Prod.fst = xs := by
    intro xs
    induction xs with
    | nil => intro k; rfl
    | cons a as ih => intro k; simp [ih]
  exact e.trans (erase _ _)

/-- All raw/author pairs can pass the old positional replay together,
including the actual enum. This is still not the old typed head or
its subsequent C561 ledger. -/
theorem whole_positional_replay_is_exact {f : File} {q : Nat} {c : Call}
    {p : TypedPrefix} {s : Stage} (es : ExactStage f q c p s) (i : Nat) (x : Receipt) :
    let source := atChild p s i x (fun seed m => (es.exactEquationSources seed m).1)
    let whole := source.map stamp
    InputCoordinates475.recoverOldStamps478 (rawAt (pendingProblem p s i x)).equations
      (SourceSupport502.AuthoredRows561 source)
        (whole.map StampedRead.indexPair478) = some whole := by
  dsimp only
  change InputCoordinates475.recoverOldStamps478 p.equations
    (SourceSupport502.AuthoredRows561 (atChild p s i x _))
      (((atChild p s i x _).map stamp).map StampedRead.indexPair478) =
        some ((atChild p s i x _).map stamp)
  rw [authored_rows_equal_raw_rows es i x,entire_order_uses_both_physical_coordinates es i x]
  apply InputCoordinates475.ordered_old_stamp_recovery_has_independent_exact_replay478.mpr
  have all : ∀ z ∈ p.equations.zipIdx.map stampPair,
      p.equations[z.raw]? = some z.row ∧ p.equations[z.author]? = some z.row := by
    intro z hz
    obtain ⟨⟨row,k⟩,place,rfl⟩ := List.mem_map.mp hz
    have there := List.mem_zipIdx_iff_getElem?.mp place
    exact ⟨there,there⟩
  generalize e : p.equations.zipIdx.map stampPair = zs at all ⊢
  clear e
  induction zs with
  | nil => exact .nil
  | cons head more ih =>
    have h := all head List.mem_cons_self
    exact .cons rfl h.1 h.2 (ih (fun z m => all z (List.mem_cons_of_mem _ m)))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.CompleteOffer580
