import Yulang.GeneralDeclarativeI65I74SurfaceA2Goal594

/-! Concrete authored fixtures for the fixed option-2 contract.
Applying the frozen proposition here is conditional on that proposition;
this file does not claim to construct the full checked runner. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.Actual

open SurfaceA2Goal594

def labelRole : Role := ⟨"Label","a","x","label",some "out"⟩
def keepRole : Role := ⟨"Keep","a","x","keep",none⟩

def seedImpl : Impl :=
  ⟨"Label",.named "seed",none,some ⟨"out",.named "rose"⟩,
    "x","label","u","seed"⟩
def stoneImpl : Impl :=
  ⟨"Label",.named "stone",none,some ⟨"out",.named "azure"⟩,
    "x","label","u","stone"⟩
def keepImpl : Impl :=
  ⟨"Keep",.list "a",none,none,"xs","keep","u","kept"⟩
def parent (e rhs : TypePiece) : Impl :=
  ⟨"Label",.list "a",some ⟨"a","Label","out",e⟩,some ⟨"out",rhs⟩,
    "xs","label","u","pack"⟩
def loop : Rec := ⟨"loop","n","next","loop","n"⟩

def seedCall : Call := ⟨"result",.variant "seed" "one","label"⟩
def stoneCall : Call := ⟨"result",.variant "stone" "pebble","label"⟩
def keepCall : Call := ⟨"result",.recCall "loop" 0,"keep"⟩
def recLabelCall : Call := ⟨"result",.recCall "loop" 0,"label"⟩

def rows (e rhs : TypePiece) (c : Call) : List Stmt :=
  [.enum "seed" "one",.enum "stone" "pebble",.enum "rose" "flower",.enum "azure" "color",
   .role labelRole,.impl seedImpl,.impl stoneImpl,.impl (parent e rhs),
   .role keepRole,.impl keepImpl,.recursive loop,.call c]

def positive : File := fileOf (rows (.outVar "r") (.outVar "r") seedCall)
def releaseStone : File := fileOf (rows (.outVar "r") (.outVar "r") stoneCall)
def checkRose : File := fileOf (rows (.named "rose") (.named "rose") seedCall)
def wrongAzure : File := fileOf (rows (.named "azure") (.named "rose") seedCall)
def keepsRec : File := fileOf (rows (.outVar "r") (.outVar "r") keepCall)
def inspectsRec : File := fileOf (rows (.outVar "r") (.outVar "r") recLabelCall)
def ambiguous : File :=
  let ss := rows (.named "rose") (.named "rose") seedCall
  fileOf (ss.take 6 ++ [.impl {seedImpl with output := some ⟨"out",.named "azure"⟩}] ++ ss.drop 6)

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem positive_actual_canonical_grammar : SyntaxScope positive := by
  apply (syntaxScope_fileOf_iff_grammar _).mpr
  decide
theorem release_actual_canonical_grammar : SyntaxScope releaseStone := by
  apply (syntaxScope_fileOf_iff_grammar _).mpr
  decide
theorem literal_match_and_mismatch_stay_in_scope :
    SyntaxScope checkRose ∧ SyntaxScope wrongAzure := by
  constructor <;> apply (syntaxScope_fileOf_iff_grammar _).mpr <;> decide
theorem recursive_contrasts_stay_in_scope :
    SyntaxScope keepsRec ∧ SyntaxScope inspectsRec := by
  constructor <;> apply (syntaxScope_fileOf_iff_grammar _).mpr <;> decide
theorem input_rivals_with_different_output_stay_in_scope : SyntaxScope ambiguous := by
  apply (syntaxScope_fileOf_iff_grammar _).mpr
  decide

theorem positive_call_at_11 : CallAt positive 11 seedCall := rfl
theorem release_call_at_11 : CallAt releaseStone 11 stoneCall := rfl

private def defaultEntry : Entry := ⟨0,0,⟨0,0⟩,seedImpl⟩

def actualPick (f : File) (c : Call) : Pick :=
  (headPick f c).getD ⟨defaultEntry,none⟩

def actualAfter (f : File) (c : Call) : After :=
  match reference f c with
  | .accepted _ a => a
  | _ => ⟨[],none,none,[]⟩

/-- The actual independent authored decisions appear at their real
source ordinals and yield, not just permit, the ordered writes. -/
theorem positive_source_with_captured_output :
    ∃ s a, SourceAccepted positive seedCall s a ∧
      s.root.ordinal = 2 ∧ s.root.source = 7 ∧
      s.child.map (fun k => (k.ordinal,k.source)) = some (0,5) ∧
      a.writes.map WrittenOutput.chosenValue = ["rose","rose"] := by
  exact ⟨actualPick positive seedCall,actualAfter positive seedCall,by decide⟩

def selectedFor (f : File) (c : Call) : Option (Nat × Option Nat) :=
  (headPick f c).map (fun s => (s.root.ordinal,s.child.map Entry.ordinal))

def lateMismatchFor (f : File) (c : Call) : Option (String × String) :=
  match reference f c with | .outputMismatch _ found expected => some (found,expected) | _ => none

def acceptedFor (f : File) (c : Call) : Bool :=
  match reference f c with | .accepted .. => true | _ => false

theorem closed_expected_results_disagree_only_after_the_same_head_election :
    selectedFor checkRose seedCall = some (2,some 0) ∧
      selectedFor wrongAzure seedCall = some (2,some 0) ∧
      rootSeats checkRose "Label" = rootSeats wrongAzure "Label" ∧
      rigidSeats checkRose "Label" "seed" = rigidSeats wrongAzure "Label" "seed" ∧
      acceptedFor checkRose seedCall = true ∧
      lateMismatchFor wrongAzure seedCall = some ("rose","azure") := by decide

theorem matching_output_does_not_disambiguate_two_actual_rigid_heads :
    rigidSeats ambiguous "Label" "seed" = [(0,true),(1,true),(2,false),(3,false)] ∧
      headPick ambiguous seedCall = none := by decide

def releaseWitness : Option (Pick × After) :=
  match reference releaseStone stoneCall with | .accepted s a => some (s,a) | _ => none

theorem release_fixture_has_a_completed_written_where_before_the_grant :
    ∃ s a done grant x y,
      SourceAccepted releaseStone stoneCall s a ∧
      s.root.source = 7 ∧ s.child.map Entry.source = some 6 ∧
      a.writes = [x,y] ∧ x.writer = 6 ∧ y.writer = 7 ∧
      x.chosenValue = "azure" ∧ y.chosenValue = "azure" ∧
      a.whereDone = some done ∧ a.grant = some grant ∧
      done.parent = grant.root ∧ done.leaf = grant.child ∧ done.value = grant.value ∧
      a.steps = [.selected 7 2,.selected 6 1,.write x,.settled done,.write y,.release grant] := by
  let a := actualAfter releaseStone stoneCall
  let done := a.whereDone.getD ⟨0,0,⟨0,0⟩,⟨0,0⟩,"",.named "",""⟩
  let grant := a.grant.getD ⟨0,0,"",⟨0,0⟩,""⟩
  let x := a.writes[0]?.getD ⟨0,0,"",⟨0,0⟩,""⟩
  let y := a.writes[1]?.getD ⟨0,0,"",⟨0,0⟩,""⟩
  exact ⟨actualPick releaseStone stoneCall,a,done,grant,x,y,by decide⟩

/-- Only the write-free Keep positive is modeled here; the opted-in
recursive where branch has no positive result in this reference.
This is not a new implementation or proof of the general K2 rule. -/
theorem recursive_keep_positive_and_inspecting_where_not_positive :
    acceptedFor keepsRec keepCall = true ∧
      headPick inspectsRec recLabelCall = none := by decide

/-- The declared one-slot row really contains an output-only binder
and two different source positions (child equation and parent RHS).
This is an application of the reference declaration schema, not a
checker or a proof of declaration certification on arbitrary inputs. -/
def parentReferenceRow : Option GeneralDeclarations.Declaration :=
  ((registry positive).find? (fun e => e.source == 7)).bind (typedDecl positive)

def parentWhereSourceKeys : Option (List Nat × List Nat × List Nat × List Nat × List Nat) :=
  parentReferenceRow.map fun d =>
    (d.inputNames,d.outputNames,d.requirements.map GeneralDeclarations.Clause.id,
      d.requirements.flatMap (fun w => w.outputs.map GeneralDeclarations.Equation.id),
      d.associated.map GeneralDeclarations.Equation.id)

theorem actual_parent_has_output_only_binder_at_a_real_distinct_where_site :
    ∃ w a b, parentWhereSourceKeys =
      some ([SurfaceA1Goal570.key 7],[outBinder 7],[w],[a],[b]) ∧ w < a ∧ a < b := by
  let root := (actualPick positive seedCall).root
  let cl : Where := ⟨"a","Label","out",.outVar "r"⟩
  let out : Output := ⟨"out",.outVar "r"⟩
  let w := spanAt root.span (implLead root.declaration) (whereText cl)
  let a := whereOutputSpan root.declaration root.span cl
  let b := outputRhsSpan root.declaration root.span out
  exact ⟨w.startByte,a.startByte,b.startByte,by decide⟩

theorem fixed_goal_applies_to_the_complete_real_positive_input
    (goal : SurfaceNoFalseRejectionA594) :
    ∃ (runner : Runner) (p : Packet) (s : Pick) (a : After) (r : Report) (w : Wire),
      runner.lower positive 11 = some p ∧ SamePacket positive 11 seedCall p ∧
      ExactSourceReport positive 11 seedCall s a r ∧ ReadsHeadAndSteps positive 11 seedCall p s a w ∧
      ReadsPostWrites positive 11 p a w ∧ runner.check p r w = true ∧
      a.writes.map WrittenOutput.chosenValue = ["rose","rose"] := by
  obtain ⟨runner,_,use⟩ := goal
  obtain ⟨s,a,accepted,_,_,_,vals⟩ := positive_source_with_captured_output
  obtain ⟨p,r,w,lower,same,eq,read,post,check⟩ :=
    use positive 11 seedCall s a positive_actual_canonical_grammar positive_call_at_11 accepted
  exact ⟨runner,p,s,a,r,w,lower,same,eq,read,post,check,vals⟩

theorem fixed_goal_applies_to_the_real_release_input
    (goal : SurfaceNoFalseRejectionA594) :
    ∃ (runner : Runner) (p : Packet) (s : Pick) (a : After) (r : Report) (w : Wire) (grant : Release),
      runner.lower releaseStone 11 = some p ∧
      ExactSourceReport releaseStone 11 stoneCall s a r ∧
      ReadsPostWrites releaseStone 11 p a w ∧
      runner.check p r w = true ∧ a.grant = some grant := by
  obtain ⟨runner,_,use⟩ := goal
  obtain ⟨s,a,_,grant,_,_,real,_,_,_,_,_,_,_,_,issued,_,_,_,_⟩ :=
    release_fixture_has_a_completed_written_where_before_the_grant
  obtain ⟨p,r,w,lower,_,eq,_,post,check⟩ :=
    use releaseStone 11 stoneCall s a release_actual_canonical_grammar release_call_at_11 real
  exact ⟨runner,p,s,a,r,w,grant,lower,eq,post,check,issued⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.Actual
