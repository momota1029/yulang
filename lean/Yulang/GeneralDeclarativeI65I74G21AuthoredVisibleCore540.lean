import Yulang.GeneralDeclarativeI65State365

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralNominalCommonBridge (Assignment)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Value Views Seen evaluate)

def authoredCanonicalValue540 (m : Assignment) (a : AuthoredNominal) : Value :=
  ⟨a.tag,a.name,a.arguments.map (evaluate m)⟩

def AuthoredViewAgreement540 (m : Assignment) (s : List AuthoredNominal) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a.place = b.place →
    authoredCanonicalValue540 m a = authoredCanonicalValue540 m b

def canonicalAuthoredViews540 (m : Assignment) (s : List AuthoredNominal) : Views :=
  fun place => (s.find? (fun a => decide (a.place = place))).map (authoredCanonicalValue540 m)

theorem seeing_an_authored_view_is_exactly_storing_its_evaluated_value540
    (m : Assignment) (v : Views) (a : AuthoredNominal) :
    Seen m v a ↔ v a.place = some (authoredCanonicalValue540 m a) := by
  constructor
  · rintro ⟨⟨tag,name,args⟩,address,hTag,hName,hArgs⟩
    change tag = a.tag at hTag
    change name = a.name at hName
    change args = a.arguments.map (evaluate m) at hArgs
    simpa only [hTag,hName,hArgs,authoredCanonicalValue540] using address
  · intro h
    exact ⟨authoredCanonicalValue540 m a,h,rfl,rfl,rfl⟩

theorem an_actual_view_table_enforces_same_place_pair_agreement540
    (m : Assignment) (s : List AuthoredNominal) (v : Views)
    (valid : ∀ a ∈ s, Seen m v a) : AuthoredViewAgreement540 m s := by
  intro a aIn b bIn same
  have first := (seeing_an_authored_view_is_exactly_storing_its_evaluated_value540 m v a).mp (valid a aIn)
  have second := (seeing_an_authored_view_is_exactly_storing_its_evaluated_value540 m v b).mp (valid b bIn)
  rw [same] at first
  exact Option.some.inj (first.symm.trans second)

theorem canonical_first_authored_reader_sees_every_view_when_same_place_pairs_agree540
    {m : Assignment} {s : List AuthoredNominal} (agree : AuthoredViewAgreement540 m s)
    (a : AuthoredNominal) (member : a ∈ s) : Seen m (canonicalAuthoredViews540 m s) a := by
  apply (seeing_an_authored_view_is_exactly_storing_its_evaluated_value540 m _ a).mpr
  unfold canonicalAuthoredViews540
  cases found : s.find? (fun b => decide (b.place = a.place)) with
  | none => exact False.elim ((List.find?_eq_none.mp found) a member (by simp))
  | some b =>
    change some (authoredCanonicalValue540 m b) = some (authoredCanonicalValue540 m a)
    have here := List.mem_of_find?_eq_some found
    have hSame : decide (b.place = a.place) = true :=
      List.find?_some (p := fun c : AuthoredNominal => decide (c.place = a.place)) found
    have same : b.place = a.place := of_decide_eq_true hSame
    rw [agree b here a member same]

theorem any_finite_authored_view_list_admits_an_actual_view_table_exactly_when_same_place_values_agree540
    (m : Assignment) (s : List AuthoredNominal) :
    (∃ v : Views, ∀ a ∈ s, Seen m v a) ↔ AuthoredViewAgreement540 m s := by
  constructor
  · rintro ⟨v,valid⟩
    exact an_actual_view_table_enforces_same_place_pair_agreement540 m s v valid
  · intro agree
    exact ⟨canonicalAuthoredViews540 m s,canonical_first_authored_reader_sees_every_view_when_same_place_pairs_agree540 agree⟩

end Yulang.G21OriginalKind535

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (Model)
open CommonNominalConstraints (ArgumentTerm)
open GeneralDeclarativeWitnessDeclaredState357 (evaluate)

open Core.PresenceGeneration (RowTerm)

inductive VisibleRowPoint540 where
  | empty
  | named (name : Nat)
  deriving DecidableEq, Repr

def VisibleRowPoint540.term : VisibleRowPoint540 → RowTerm Nat
  | .empty => .empty
  | .named n => .var n

def VisibleRowPoint540.eval (m : Model) : VisibleRowPoint540 → Common.Row
  | .empty => Common.rowEmpty
  | .named n => (m.assignment n).2

def readVisibleRowPoint540 : RowTerm Nat → Option VisibleRowPoint540
  | .empty => some .empty
  | .var n => some (.named n)
  | _ => none

theorem read_visible_row_point_never_erases_a_join540
    {x : RowTerm Nat} {p : VisibleRowPoint540} :
    readVisibleRowPoint540 x = some p ↔ x = p.term := by
  constructor
  · intro h
    cases x with
    | var n => cases Option.some.inj h; rfl
    | empty => cases Option.some.inj h; rfl
    | join a b => cases h
  · rintro rfl
    cases p <;> rfl

abbrev AuthoredRowPairs540 := List (VisibleRowPoint540 × VisibleRowPoint540)

def RowArgPairsHold540 (m : Model) (ps : AuthoredRowPairs540) : Prop :=
  ∀ p ∈ ps, p.1.eval m = p.2.eval m

def compileAuthoredRowArgs540 : List (ArgumentTerm Nat) → List (ArgumentTerm Nat) →
    Option AuthoredRowPairs540
  | [],[] => some []
  | .row a :: as, .row b :: bs => do
    let x ← readVisibleRowPoint540 a
    let y ← readVisibleRowPoint540 b
    let tail ← compileAuthoredRowArgs540 as bs
    pure ((x,y) :: tail)
  | _,_ => none

theorem evaluating_a_compiled_unary_authored_row_is_its_exact_old_row540 (m : Model)
    (p : VisibleRowPoint540) : evaluate m.assignment (.row p.term) = .inr (p.eval m) := by
  cases p <;> rfl

theorem compiled_authored_row_args_are_exact_slotwise_old_value_equalities540
    {as bs : List (ArgumentTerm Nat)} {pairs : AuthoredRowPairs540}
    (success : compileAuthoredRowArgs540 as bs = some pairs) (m : Model) :
    RowArgPairsHold540 m pairs ↔ as.map (evaluate m.assignment) = bs.map (evaluate m.assignment) := by
  induction as generalizing bs pairs with
  | nil =>
    cases bs with
    | nil =>
      cases Option.some.inj success
      simp [RowArgPairsHold540]
    | cons b bs => cases success
  | cons a as ih =>
    cases bs with
    | nil => cases a <;> cases success
    | cons b bs =>
      cases a with
      | value a => cases b <;> cases success
      | row a =>
        cases b with
        | value b => cases success
        | row b =>
          unfold compileAuthoredRowArgs540 at success
          obtain ⟨x,left,rest⟩ := Option.bind_eq_some_iff.mp success
          obtain ⟨y,right,rest⟩ := Option.bind_eq_some_iff.mp rest
          obtain ⟨ps,tail,complete⟩ := Option.bind_eq_some_iff.mp rest
          cases Option.some.inj complete
          rw [read_visible_row_point_never_erases_a_join540.mp left,
            read_visible_row_point_never_erases_a_join540.mp right]
          simp only [List.map_cons,List.cons.injEq,evaluating_a_compiled_unary_authored_row_is_its_exact_old_row540,
            Sum.inr.injEq]
          rw [← ih tail]
          constructor
          · intro all
            exact ⟨all _ (List.Mem.head _),fun p h => all p (List.Mem.tail _ h)⟩
          · rintro ⟨head,tailAll⟩ p mem
            rcases List.mem_cons.mp mem with h|h
            · cases h
              exact head
            · exact tailAll p h

end Yulang.G21OriginalKind535

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (Model)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Value Views Seen)

def compileAuthoredPair540 (a b : AuthoredNominal) : Option AuthoredRowPairs540 :=
  if a.place = b.place then
    if a.tag = b.tag ∧ a.name = b.name then compileAuthoredRowArgs540 a.arguments b.arguments
    else none
  else some []

theorem the_same_place_compiler_checks_exactly_the_actual_stored_value_equality540
    {a b : AuthoredNominal} {ps : AuthoredRowPairs540}
    (ok : compileAuthoredPair540 a b = some ps) (m : Model) :
    RowArgPairsHold540 m ps ↔ (a.place = b.place →
      authoredCanonicalValue540 m.assignment a = authoredCanonicalValue540 m.assignment b) := by
  by_cases atPlace : a.place = b.place
  · by_cases headers : a.tag = b.tag ∧ a.name = b.name
    · have okArgs : compileAuthoredRowArgs540 a.arguments b.arguments = some ps := by
        simpa only [compileAuthoredPair540,ite_eq_left atPlace,ite_eq_left headers] using ok
      rw [compiled_authored_row_args_are_exact_slotwise_old_value_equalities540 okArgs m]
      constructor
      · intro args _
        simp only [authoredCanonicalValue540,headers.1,headers.2,args]
      · intro same
        exact congrArg Value.arguments (same atPlace)
    · simp [compileAuthoredPair540,atPlace,headers] at ok
  · have eq : [] = ps := Option.some.inj (by simpa only [compileAuthoredPair540,ite_eq_right atPlace] using ok)
    cases eq
    simp [RowArgPairsHold540,atPlace]

def collectAuthoredPairs540 {A : Type} (read : A → Option AuthoredRowPairs540) :
    List A → Option AuthoredRowPairs540
  | [] => some []
  | a :: as => do
    let head ← read a
    let tail ← collectAuthoredPairs540 read as
    pure (head ++ tail)

theorem collecting_compiled_pairs_neither_drops_nor_invents_a_row_constraint540
    {A : Type} {read : A → Option AuthoredRowPairs540} {as : List A} {ps : AuthoredRowPairs540}
    (ok : collectAuthoredPairs540 read as = some ps) (m : Model) (P : A → Prop)
    (one : ∀ a ∈ as, ∀ qs, read a = some qs → (RowArgPairsHold540 m qs ↔ P a)) :
    RowArgPairsHold540 m ps ↔ ∀ a ∈ as, P a := by
  induction as generalizing ps with
  | nil =>
    cases Option.some.inj ok
    simp [RowArgPairsHold540]
  | cons a as ih =>
    unfold collectAuthoredPairs540 at ok
    obtain ⟨head,found,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,more,finish⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj finish
    have hd := one a (List.Mem.head _) head found
    have tl := ih more (fun b mem qs good => one b (List.Mem.tail _ mem) qs good)
    constructor
    · intro all b mem
      rcases List.mem_cons.mp mem with same|next
      · cases same
        exact hd.mp (fun p there => all p (List.mem_append_left _ there))
      · exact tl.mp (fun p there => all p (List.mem_append_right _ there)) b next
    · intro yes p mem
      rcases List.mem_append.mp mem with atHead|atTail
      · exact hd.mpr (yes a (List.Mem.head _)) p atHead
      · exact tl.mpr (fun b here => yes b (List.Mem.tail _ here)) p atTail

def compileAuthoredVisible540 (s : List AuthoredNominal) : Option AuthoredRowPairs540 :=
  collectAuthoredPairs540 (fun a => collectAuthoredPairs540 (compileAuthoredPair540 a) s) s

theorem compiling_the_entire_authored_list_is_exact_for_pair_agreement540
    {s : List AuthoredNominal} {ps : AuthoredRowPairs540}
    (ok : compileAuthoredVisible540 s = some ps) (m : Model) :
    RowArgPairsHold540 m ps ↔ AuthoredViewAgreement540 m.assignment s := by
  exact collecting_compiled_pairs_neither_drops_nor_invents_a_row_constraint540 ok m
    (fun a => ∀ b ∈ s, a.place = b.place → authoredCanonicalValue540 m.assignment a =
      authoredCanonicalValue540 m.assignment b) (fun a _ qs ha =>
        collecting_compiled_pairs_neither_drops_nor_invents_a_row_constraint540 ha m _
          (fun _ _ _ hb => the_same_place_compiler_checks_exactly_the_actual_stored_value_equality540 hb m))

theorem the_compiled_authored_row_constraints_are_equivalent_to_an_actual_view_table540
    {s : List AuthoredNominal} {ps : AuthoredRowPairs540}
    (ok : compileAuthoredVisible540 s = some ps) (m : Model) :
    RowArgPairsHold540 m ps ↔ ∃ v : Views, ∀ a ∈ s, Seen m.assignment v a := by
  rw [compiling_the_entire_authored_list_is_exact_for_pair_agreement540 ok m]
  exact (any_finite_authored_view_list_admits_an_actual_view_table_exactly_when_same_place_values_agree540
    m.assignment s).symm

end Yulang.G21OriginalKind535

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open PresenceNormalForm (Atom)
open GeneralDeclarativeWitnessDeclaredState357 (Seen)

def emitAuthoredRows540 (ps : AuthoredRowPairs540) : List (Atom Nat) :=
  ps.flatMap (fun p => [.rowLe p.1.term p.2.term, .rowLe p.2.term p.1.term])

theorem compiled_native_row_equality_is_exactly_both_ordinary_inclusions540
    (m : Model) (ps : AuthoredRowPairs540) :
    RowArgPairsHold540 m ps ↔ ∀ a ∈ emitAuthoredRows540 ps,
      a.Holds CommonNominalFullCarrier.model m.assignment := by
  constructor
  · intro agree a mem
    obtain ⟨⟨x,y⟩,known,next⟩ := List.mem_flatMap.mp mem
    have same : x.eval m = y.eval m := agree (x,y) known
    simp only [List.mem_cons,List.not_mem_nil,or_false] at next
    have read1 : (Atom.rowLe x.term y.term).Holds CommonNominalFullCarrier.model m.assignment ↔
        Common.rowLe (x.eval m) (y.eval m) := by cases x <;> cases y <;> rfl
    have read2 : (Atom.rowLe y.term x.term).Holds CommonNominalFullCarrier.model m.assignment ↔
        Common.rowLe (y.eval m) (x.eval m) := by cases x <;> cases y <;> rfl
    rcases next with rfl|rfl
    · apply read1.mpr
      simpa only [same] using Common.rowLe_refl (y.eval m)
    · apply read2.mpr
      simpa only [same] using Common.rowLe_refl (y.eval m)
  · intro holds p member
    obtain ⟨x,y⟩ := p
    have one := holds _ (List.mem_flatMap.mpr ⟨(x,y),member,List.Mem.head _⟩)
    have two := holds _ (List.mem_flatMap.mpr ⟨(x,y),member,List.Mem.tail _ (List.Mem.head _)⟩)
    have h1 : Common.rowLe (x.eval m) (y.eval m) := by cases x <;> cases y <;> exact one
    have h2 : Common.rowLe (y.eval m) (x.eval m) := by cases x <;> cases y <;> exact two
    exact Common.rowLe_antisymm h1 h2

def authoredNormalAtoms540 (s : State) : List (Atom Nat) := s.current.ordinary.normal.ordinary

def appendAuthoredRowsToOrdinary540 (s : State) (ps : AuthoredRowPairs540) : State :=
  {s with current := {s.current with visible := [], ordinary := {s.current.ordinary with
    normal := {s.current.ordinary.normal with ordinary := authoredNormalAtoms540 s ++ emitAuthoredRows540 ps}}}}

def restoreOriginalAuthoredViews540 (s : State) (m : Model) : Model :=
  {m with authoredValues := fun whereAt =>
    match canonicalAuthoredViews540 m.assignment s.current.visible whereAt with
    | some value => some value
    | none => m.authoredValues whereAt}

theorem visible_compilation_preserves_assignment_and_native_origins_forward540
    {s : State} {ps : AuthoredRowPairs540} (ok : compileAuthoredVisible540 s.current.visible = some ps)
    {m : Model} (fit : Fits s m) : Fits (appendAuthoredRowsToOrdinary540 s ps) m := by
  have coh := an_actual_view_table_enforces_same_place_pair_agreement540 m.assignment _ m.authoredValues fit.1.2
  have rows := (compiling_the_entire_authored_list_is_exact_for_pair_agreement540 ok m).mpr coh
  have obligations := (compiled_native_row_equality_is_exactly_both_ordinary_inclusions540 m ps).mp rows
  refine ⟨⟨⟨⟨?_,fit.1.1.1.2⟩,fit.1.1.2⟩,?_⟩,fit.2⟩
  · intro atom member
    change atom ∈ authoredNormalAtoms540 s ++ emitAuthoredRows540 ps at member
    rcases List.mem_append.mp member with old|new
    · exact fit.1.1.1.1 atom old
    · exact obligations atom new
  · intro _ impossible
    cases impossible

theorem visible_compilation_constructs_the_original_authored_values_back_without_changing_rows540
    {s : State} {ps : AuthoredRowPairs540} (ok : compileAuthoredVisible540 s.current.visible = some ps)
    {m : Model} (fit : Fits (appendAuthoredRowsToOrdinary540 s ps) m) :
    Fits s (restoreOriginalAuthoredViews540 s m) ∧
      (restoreOriginalAuthoredViews540 s m).assignment = m.assignment ∧
      (restoreOriginalAuthoredViews540 s m).nativeSyntax = m.nativeSyntax := by
  have rows := (compiled_native_row_equality_is_exactly_both_ordinary_inclusions540 m ps).mpr
    (fun atom has => fit.1.1.1.1 atom (List.mem_append_right _ has))
  have agree := (compiling_the_entire_authored_list_is_exact_for_pair_agreement540 ok m).mp rows
  refine ⟨⟨⟨⟨⟨?_,fit.1.1.1.2⟩,fit.1.1.2⟩,?_⟩,fit.2⟩,rfl,rfl⟩
  · exact fun atom old => fit.1.1.1.1 atom (List.mem_append_left _ old)
  · intro a mem
    have sees := canonical_first_authored_reader_sees_every_view_when_same_place_pairs_agree540 agree a mem
    obtain ⟨view,atPlace,tag,name,args⟩ := sees
    exact ⟨view,by simp [restoreOriginalAuthoredViews540,atPlace],tag,name,args⟩

theorem an_old_fitting_model_exists_exactly_when_the_compiled_ordinary_source_has_one540
    {s : State} {ps : AuthoredRowPairs540} (ok : compileAuthoredVisible540 s.current.visible = some ps) :
    (∃ m, Fits s m) ↔ ∃ m, Fits (appendAuthoredRowsToOrdinary540 s ps) m := by
  constructor
  · rintro ⟨m,fit⟩
    exact ⟨m,visible_compilation_preserves_assignment_and_native_origins_forward540 ok fit⟩
  · rintro ⟨m,fit⟩
    exact ⟨restoreOriginalAuthoredViews540 s m,
      (visible_compilation_constructs_the_original_authored_values_back_without_changing_rows540 ok fit).1⟩

end Yulang.G21OriginalKind535
