import Yulang.GeneralDeclarativeI65I74SurfaceA2Actual594

/-! Revised option-2 target after I-116. The initial C594 reference is
retained as a control, not as the final goal. The public acceptance
entry re-lowers from the file. The authored side scans physical
statement positions without asking a lowerer for candidate tables. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I116

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located key receiverType RootRow NamedItemRow RecRhsRow)
open InputCoordinates475 (registryAt rawAt)
open GeneralDeclarativeHead320 (Equation)

def positions (f : File) : List Nat := List.range f.rows.length

def priorImplCount (f : File) (i : Nat) : Nat :=
  ((f.rows.take i).filter fun x => match x.value with | .impl _ => true | _ => false).length

def authoredEntryAt (f : File) (i : Nat) : Option Entry := do
  let x ← f.rows[i]?
  let .impl d := x.value | none
  return ⟨priorImplCount f i,i,x.span,d⟩

def authoredEntries (f : File) : List Entry := (positions f).filterMap (authoredEntryAt f)

def authoredRoleAt (f : File) (i : Nat) : Option (Nat × Role) := do
  let x ← f.rows[i]?
  let .role r := x.value | none
  return (i,r)

/-- In this canonical fragment each in-scope receiver is known to be a
singleton list. Its ordinary outer head is known even if the recursive
item is not observed. Do not inspect named output in role candidacy. -/
def appliesToReceiver (role meth : String) (a : Entry) : Bool :=
  a.declaration.role == role && a.declaration.method == meth && isListHead a.declaration.head

def eligibleRoles (f : File) (c : Call) : List (Nat × Role) :=
  ((positions f).filterMap (authoredRoleAt f)).filter fun (_,r) =>
    r.method == c.method && (authoredEntries f).any (appliesToReceiver r.name c.method)

def sourceHeadPick (f : File) (c : Call) : Option Pick := do
  let [(_,r)] := eligibleRoles f c | none
  let [root] := (authoredEntries f).filter (appliesToReceiver r.name c.method) | none
  match root.declaration.whereClause with
  | none => some ⟨root,none⟩
  | some w =>
    match c.operand with
    | .recCall .. => none
    | .variant n _ =>
      let [leaf] := (authoredEntries f).filter (fun a =>
        a.declaration.role == w.role && a.declaration.head == .named n) | none
      some ⟨root,some leaf⟩

def sourceOutcome (f : File) (c : Call) : Outcome :=
  match sourceHeadPick f c with | none => .noPositiveTrace | some p => afterPick p

def SourceAccepts (f : File) (c : Call) (p : Pick) (a : After) : Prop :=
  sourceOutcome f c = .accepted p a

instance (f : File) (c : Call) (p : Pick) (a : After) : Decidable (SourceAccepts f c p a) := by
  unfold SourceAccepts
  infer_instance

def authoredRecAt (f : File) (i : Nat) : Option SurfaceA1Goal570.RecBinder := do
  let x ← f.rows[i]?
  let .recursive r := x.value | none
  return recOf x.span r

def authoredNamedRows (f : File) (q : Nat) (c : Call) : List Equation :=
  match c.operand with
  | .recCall .. => []
  | .variant n t =>
    (positions f).filterMap fun i =>
      if (f.rows[i]?).map Located.value == some (.enum n t) then some (NamedItemRow q i) else none

/-- Independent authored order: receiver, literal nominal item if any,
then original recursive rows in physical source order. No named-output
equations in this pre-write prefix. -/
def authoredBaseRows (f : File) (q : Nat) (c : Call) : List Equation :=
  RootRow q :: (authoredNamedRows f q c ++
    (positions f).filterMap (fun i => (authoredRecAt f i).map (RecRhsRow i)))

def SourcePacket (f : File) (q : Nat) (c : Call) (p : Packet) : Prop :=
  p.original = f ∧ p.occurrence = q ∧
  (∃ i r, eligibleRoles f c = [(i,r)] ∧ p.problem.root.demand.role = key i) ∧
  p.problem.root.occurrence = [q] ∧
  p.problem.root.demand.arguments = [⟨receiverType q,receiverType q,receiverType q⟩] ∧
  p.problem.root.demand.outputs = [] ∧ p.problem.state.retained = [] ∧
  (authoredEntries f).mapM (typedDecl f) = some (registryAt p.problem) ∧
  (rawAt p.problem).normal.ordinary = [] ∧
  (rawAt p.problem).equations = authoredBaseRows f q c ∧
  (∀ e, e ∈ (rawAt p.problem).normal.intervals ↔ BaseInterval f q c e)

structure FileWire where
  core : Wire
  rawAddresses : List Nat
  rawSteps : List Step

def ExactAuthoredWire (f : File) (q : Nat) (c : Call) (s : Pick)
    (a : After) (w : FileWire) : Prop :=
  w.core.receiverEq = 0 ∧
  w.rawAddresses = List.range (authoredBaseRows f q c).length ∧ w.rawSteps = [] ∧
  w.core.rootOrd = s.root.ordinal ∧ w.core.childOrd = s.child.map Entry.ordinal ∧
  w.core.rootMarks = ((authoredEntries f).filterMap fun e =>
    if e.declaration.role == s.root.declaration.role
      then some (e.ordinal,appliesToReceiver s.root.declaration.role c.method e) else none) ∧
  w.core.childMarks = (match s.root.declaration.whereClause,c.operand with
    | some cl,.variant n _ => (authoredEntries f).filterMap fun e =>
        if e.declaration.role == cl.role then some (e.ordinal,e.declaration.head == .named n) else none
    | _,_ => []) ∧
  w.core.steps = a.steps

def ExactAuthoredReport (f : File) (q : Nat) (c : Call) (s : Pick) (a : After) (r : Report) : Prop :=
  r.dict = sourceDict s ∧ r.steps = a.steps ∧
  (∃ anchor, f.rows[q]? = some anchor ∧ r.call = c.span anchor.span) ∧
  r.rootBody = s.root.declaration.rhsSpan s.root.span ∧
  r.childBody = s.child.map (fun x => x.declaration.rhsSpan x.span)

structure FileRunner where
  lower : File → Nat → Option Packet
  checkLowered : Packet → Report → FileWire → Bool

/-- Only the file and occurrence can be supplied at the public entry.
The supplied report and wire are claims to be checked, not a Packet. -/
def checkOriginalFile (k : FileRunner) (f : File) (q : Nat) (r : Report) (w : FileWire) : Bool :=
  match k.lower f q with | none => false | some p => k.checkLowered p r w

def ExactFileEvidence (f : File) (q : Nat) (c : Call) (p : Packet) (r : Report) (w : FileWire) : Prop :=
  SourcePacket f q c p ∧
    ∃ s a, SourceAccepts f c s a ∧ ExactAuthoredReport f q c s a r ∧
      ExactAuthoredWire f q c s a w ∧ ReadsPostWrites f q p a w.core

def SurfaceNoFalseRejectionA594I116 : Prop :=
  ∃ k : FileRunner,
    (∀ f q c r w, SyntaxScope f → CallAt f q c →
      (checkOriginalFile k f q r w = true ↔
        ∃ p, k.lower f q = some p ∧ ExactFileEvidence f q c p r w)) ∧
    ∀ f q c s a, SyntaxScope f → CallAt f q c → SourceAccepts f c s a →
      ∃ p r w, k.lower f q = some p ∧ ExactFileEvidence f q c p r w ∧
        ExactAuthoredReport f q c s a r ∧ ExactAuthoredWire f q c s a w ∧
        ReadsPostWrites f q p a w.core ∧ checkOriginalFile k f q r w = true

namespace Examples
open SurfaceA2Goal594.Actual
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

def spare : Role := {labelRole with name := "Spare"}
def spareFile (extra : List Stmt) : File :=
  let ss := rows (.outVar "r") (.outVar "r") seedCall
  fileOf (ss.take 11 ++ [.role spare] ++ extra ++ ss.drop 11)

def noImpl := spareFile []
def wrongHead := spareFile [.impl {seedImpl with role := "Spare"}]
def rightHead := spareFile [.impl {parent (.named "rose") (.named "rose") with role := "Spare"}]

theorem spare_controls_well_scoped : SyntaxScope noImpl ∧ SyntaxScope wrongHead ∧ SyntaxScope rightHead := by
  constructor
  · apply (syntaxScope_fileOf_iff_grammar _).mpr; decide
  constructor
  · apply (syntaxScope_fileOf_iff_grammar _).mpr; decide
  · apply (syntaxScope_fileOf_iff_grammar _).mpr; decide

theorem spare_call_at_12 : CallAt noImpl 12 seedCall := rfl

theorem spare_method_candidacy_depends_on_receiver_head :
    (rootRoles noImpl seedCall.method).map Prod.fst = [4,11] ∧
    (eligibleRoles noImpl seedCall).map Prod.fst = [4] ∧
    (eligibleRoles wrongHead seedCall).map Prod.fst = [4] ∧
    (eligibleRoles rightHead seedCall).map Prod.fst = [4,11] ∧
    sourceHeadPick rightHead seedCall = none ∧ headPick noImpl seedCall = none := by decide

theorem spare_is_a_real_positive_file :
    ∃ s a, SourceAccepts noImpl seedCall s a ∧ s.root.source = 7 ∧
      s.child.map Entry.source = some 5 ∧ a.writes.map WrittenOutput.chosenValue = ["rose","rose"] := by
  exact ⟨actualPick positive seedCall,actualAfter positive seedCall,by decide⟩

theorem new_goal_really_applies_to_spare (h : SurfaceNoFalseRejectionA594I116) :
    ∃ k p r w, k.lower noImpl 12 = some p ∧ ExactFileEvidence noImpl 12 seedCall p r w ∧
      checkOriginalFile k noImpl 12 r w = true := by
  obtain ⟨k,_,use⟩ := h
  obtain ⟨s,a,ok,_,_,_⟩ := spare_is_a_real_positive_file
  obtain ⟨p,r,w,hp,ex,_,_,_,entry⟩ :=
    use noImpl 12 seedCall s a spare_controls_well_scoped.1 spare_call_at_12 ok
  exact ⟨k,p,r,w,hp,ex,entry⟩

theorem wrong_head_spare_has_the_same_positive_outcome :
    sourceOutcome wrongHead seedCall = sourceOutcome noImpl seedCall := by decide

def sparePick : Pick := actualPick positive seedCall
def spareAfter : After := actualAfter positive seedCall

/-- A separately written pre-write wire uses the exact ordered address
list. Its raw tape has zero steps even though its authored output
certificate has the six real phase events. Post-write slots are not
certified by these pre-write controls. -/
def spareWire : FileWire :=
  ⟨⟨0,2,some 0,[(0,false),(1,false),(2,true)],
    [(0,true),(1,false),(2,false)],[],spareAfter.steps⟩,[0,1,2],[]⟩

theorem spare_exact_raw_addresses_and_independent_steps :
    ExactAuthoredWire noImpl 12 seedCall sparePick spareAfter spareWire ∧
    spareWire.rawAddresses = [0,1,2] ∧ spareWire.rawSteps = [] ∧
    spareWire.core.steps.length = 6 := by
  unfold ExactAuthoredWire
  decide

theorem spare_raw_wire_rejects_order_missing_address_or_preloaded_step :
    ¬ ExactAuthoredWire noImpl 12 seedCall sparePick spareAfter
      {spareWire with rawAddresses := [1,0,2]} ∧
    ¬ ExactAuthoredWire noImpl 12 seedCall sparePick spareAfter
      {spareWire with rawAddresses := [0,2]} ∧
    ¬ ExactAuthoredWire noImpl 12 seedCall sparePick spareAfter
      {spareWire with rawSteps := [.selected 7 2]} := by
  unfold ExactAuthoredWire
  decide

theorem new_selection_preserves_seed_stone_and_late_mismatch :
    sourceOutcome positive seedCall = reference positive seedCall ∧
    sourceOutcome releaseStone stoneCall = reference releaseStone stoneCall ∧
    sourceOutcome wrongAzure seedCall = reference wrongAzure seedCall := by decide

theorem file_entry_refuses_when_the_original_occurrence_does_not_lower
    (k : FileRunner) (f : File) (q : Nat) (r : Report) (w : FileWire)
    (h : k.lower f q = none) : checkOriginalFile k f q r w = false := by
  simp [checkOriginalFile,h]

end Examples
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I116
