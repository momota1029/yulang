import Yulang.GeneralDeclarativeI65I74SurfaceA2I124Complete631
import Yulang.TypeConstraintInference

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

/-- The head grammar of the two-ordinary-position extension. The record
has one written field in this slice; there is no tail or hidden field. -/
inductive Pat where
  | var (name : String)
  | nominal (name : String)
  | list (item : Pat)
  | record (field : String) (value : Pat)
  deriving DecidableEq, Repr

def Pat.emit : Pat → String
  | .var u => "'" ++ u
  | .nominal n => n
  | .list x => "(list " ++ x.emit ++ ")"
  | .record f x => "({" ++ f ++ ": " ++ x.emit ++ "})"

def Pat.weight : Pat → Nat
  | .list x | .record _ x => x.weight + 1
  | _ => 1

def Pat.vars : Pat → List String
  | .var x => [x]
  | .list x | .record _ x => x.vars
  | _ => []

/-- A finite view of the actual solved shapes. The cycle constructor
records the canonical self-edge of the written regular component; it is
not compared as a printed tree node. -/
inductive Shape where
  | nominal (n : String)
  | list (item : Shape)
  | record (field : String) (value : Shape)
  | cycle (node : Nat)
  deriving DecidableEq, Repr

inductive Test where
  | miss
  | captureOrMatch
  | reaches (path : List Nat) (node : Nat)
  deriving DecidableEq, Repr

def Test.under (r : Test) : Test :=
  match r with
  | .reaches p n => .reaches (0::p) n
  | x => x

/-- Stop at a reached cyclic constructor: do not read its fields as a
side effect of matching. A variable never reads such a constructor. -/
def visit : Pat → Shape → Test
  | .var _,_ => .captureOrMatch
  | _,.cycle n => .reaches [] n
  | .nominal p,.nominal x => if p == x then .captureOrMatch else .miss
  | .list p,.list x => (visit p x).under
  | .record pn p,.record xn x =>
    if pn == xn then (visit p x).under else .miss
  | _,_ => .miss

structure InputSite where
  position : Nat
  bytes : Site
  actual : Nat
  shape : Shape
  deriving DecidableEq, Repr

structure HeadSite where
  position : Nat
  pattern : Pat
  bytes : Site
  deriving DecidableEq, Repr

structure VisitReceipt where
  position : Nat
  headSite : Site
  argSite : Site
  endpoint : Nat
  test : Test
  deriving DecidableEq, Repr

def comparePosition (p : HeadSite) (a : InputSite) : VisitReceipt :=
  ⟨a.position,p.bytes,a.bytes,a.actual,visit p.pattern a.shape⟩

def VisitReceipt.missed (v : VisitReceipt) : Bool := v.test == .miss

def VisitReceipt.returning (v : VisitReceipt) : Bool :=
  match v.test with | .reaches .. => true | _ => false

/-- First determine whether the head has a definite mismatch in any
ordinary position. Only a jointly eligible head contributes returns.
The list retained in successful output preserves the original positions. -/
def eligible (vs : List VisitReceipt) : Bool := !(vs.any VisitReceipt.missed)

def positionalReturns (vs : List VisitReceipt) : List VisitReceipt :=
  if eligible vs then vs.filter VisitReceipt.returning else []

/-- An independent per-position relation. It contains neither the executable
visit result nor any already-generated tape or return certificate. -/
inductive WrittenVisit : Pat → Shape → Test → Prop where
  | capture (x : String) (s : Shape) : WrittenVisit (.var x) s .captureOrMatch
  | nominalEqual (n : String) : WrittenVisit (.nominal n) (.nominal n) .captureOrMatch
  | nominalMismatch (a b : String) : a ≠ b → WrittenVisit (.nominal a) (.nominal b) .miss
  | inspectNominal (a : String) (n : Nat) : WrittenVisit (.nominal a) (.cycle n) (.reaches [] n)
  | inspectList (p : Pat) (n : Nat) : WrittenVisit (.list p) (.cycle n) (.reaches [] n)
  | inspectRecord (f : String) (p : Pat) (n : Nat) : WrittenVisit (.record f p) (.cycle n) (.reaches [] n)
  | listItem {p : Pat} {x : Shape} {r : Test} :
    WrittenVisit p x r → WrittenVisit (.list p) (.list x) r.under
  | recordValue {p : Pat} {x : Shape} {r : Test} (f : String) :
    WrittenVisit p x r → WrittenVisit (.record f p) (.record f x) r.under
  | recordFieldMismatch (a b : String) (p : Pat) (x : Shape) :
    a ≠ b → WrittenVisit (.record a p) (.record b x) .miss
  | nominalNotList (n : String) (x : Shape) :
    WrittenVisit (.nominal n) (.list x) .miss
  | nominalNotRecord (n f : String) (x : Shape) :
    WrittenVisit (.nominal n) (.record f x) .miss
  | listNotNominal (p : Pat) (n : String) :
    WrittenVisit (.list p) (.nominal n) .miss
  | listNotRecord (p : Pat) (n : String) (x : Shape) :
    WrittenVisit (.list p) (.record n x) .miss
  | recordNotNominal (f : String) (p : Pat) (n : String) :
    WrittenVisit (.record f p) (.nominal n) .miss
  | recordNotList (f : String) (p : Pat) (x : Shape) :
    WrittenVisit (.record f p) (.list x) .miss

/-- Soundness of the finite structural test, including exact path depth. -/
theorem executable_visit_written (p : Pat) (x : Shape) : WrittenVisit p x (visit p x) := by
  induction p generalizing x with
  | var t => exact .capture _ _
  | nominal p =>
    cases x with
    | nominal n =>
      by_cases h : p = n
      · subst n
        simpa [visit] using WrittenVisit.nominalEqual p
      · simpa [visit,h] using WrittenVisit.nominalMismatch p n h
    | list x => exact .nominalNotList _ _
    | record a x => exact .nominalNotRecord _ _ _
    | cycle n => exact .inspectNominal _ _
  | list p ih =>
    cases x with
    | nominal n => exact .listNotNominal _ _
    | list x => exact .listItem (ih x)
    | record a x => exact .listNotRecord _ _ _
    | cycle n => exact .inspectList _ _
  | record f p ih =>
    cases x with
    | nominal n => exact .recordNotNominal _ _ _
    | list x => exact .recordNotList _ _ _
    | record a x =>
      by_cases h : f = a
      · subst a
        simpa [visit] using WrittenVisit.recordValue f (ih x)
      · simpa [visit,h] using WrittenVisit.recordFieldMismatch f a p x h
    | cycle n => exact .inspectRecord _ _ _

/-- Completeness and exactness of the finite structural test. -/
theorem written_visit_exact {p : Pat} {x : Shape} {r : Test}
    (h : WrittenVisit p x r) : visit p x = r := by
  induction h <;> simp [visit, *]

/-- Reordering two positions cannot resurrect a head with a definite
mismatch in the other position. -/
theorem two_position_eligibility_symmetric (a b : VisitReceipt) :
    eligible [a,b] = eligible [b,a] := by
  simp [eligible,Bool.or_comm]

/-- The raw head and named output namespaces remain separate. For a where
child compare sums and occurrences of its *ordinary input* patterns only. -/
def Paterson (head input : List Pat) (generated : List String) : Prop :=
  (input.map Pat.weight).sum < (head.map Pat.weight).sum ∧
  (∀ v,((input.flatMap Pat.vars).filter (· == v)).length ≤
    ((head.flatMap Pat.vars).filter (· == v)).length) ∧
  ∀ v ∈ generated,v ∉ input.flatMap Pat.vars

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
