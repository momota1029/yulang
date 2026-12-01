import Yulang.GeneralDeclarativeI65I74SourceSupplyFiniteProbe502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)

mutual
  def sourceSubexpressions503 (e : Expr) : List Expr :=
    e :: match e with
    | .variable _ => []
    | .primitive _ args | .nominal _ args => sourceSubexpressionsOfMany503 args
    | .record _ left right | .join left right =>
        sourceSubexpressions503 left ++ sourceSubexpressions503 right
    | .variant _ body => sourceSubexpressions503 body

  def sourceSubexpressionsOfMany503 : List Expr → List Expr
    | [] => []
    | one :: rest => sourceSubexpressions503 one ++ sourceSubexpressionsOfMany503 rest
end

theorem source_subexpression_closes_under_each_argument503
    {xs : List Expr} {x y : Expr} (inList : x ∈ xs) (nested : y ∈ sourceSubexpressions503 x) :
    y ∈ sourceSubexpressionsOfMany503 xs := by
  induction xs with
  | nil => cases inList
  | cons a rest ih =>
    rcases List.mem_cons.mp inList with rfl|later
    · exact List.mem_append_left _ nested
    · exact List.mem_append_right _ (ih later)

/-- No bound on proof length or on source ordinals is assumed. A chase
can enter a raw equation, but cannot introduce an expression not in the
initial finite forest. -/
theorem a_finite_rigid_probe_cannot_create_a_leaf_outside_the_original_forest503
    {rows : List Equation} {root leaf : Expr} {path : List OriginProbeStep502}
    (probe : OriginProbe502 rows root path leaf) :
    leaf ∈ sourceSubexpressions503 root ∨ ∃ row ∈ rows, leaf ∈ sourceSubexpressions503 row.right := by
  induction probe with
  | @here e => cases e <;> exact .inl List.mem_cons_self
  | chase present _ ih =>
    rcases ih with self | row
    · exact .inr ⟨_,present,self⟩
    · exact .inr row
  | field _ ih =>
    rcases ih with yes | row
    · exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ yes))
    · exact .inr row
  | variant _ ih =>
    rcases ih with yes | row
    · exact .inl (List.mem_cons_of_mem _ yes)
    · exact .inr row
  | primitive _ atArg _ ih =>
    rcases ih with yes | row
    · exact .inl (List.mem_cons_of_mem _
        (source_subexpression_closes_under_each_argument503 (List.mem_of_getElem? atArg) yes))
    · exact .inr row
  | nominal atArg _ ih =>
    rcases ih with yes | row
    · exact .inl (List.mem_cons_of_mem _
        (source_subexpression_closes_under_each_argument503 (List.mem_of_getElem? atArg) yes))
    · exact .inr row

theorem a_pure_written_probe_only_reaches_subexpressions_of_its_own_code503
    {root leaf : Expr} {path : List OriginProbeStep502} (probe : OriginProbe502 [] root path leaf) :
    leaf ∈ sourceSubexpressions503 root := by
  rcases a_finite_rigid_probe_cannot_create_a_leaf_outside_the_original_forest503 probe with yes | ⟨_,no,_⟩
  · exact yes
  · cases no

def sourceNameLeaf503 : Expr → Option Nat
  | .variable n => some n
  | _ => none

def conservativeProbeNames503 (rows : List Equation) (root : Expr) : List Nat :=
  (sourceSubexpressions503 root ++ rows.flatMap fun r => sourceSubexpressions503 r.right).filterMap sourceNameLeaf503

theorem each_probed_physical_name_lies_in_the_finite_original_name_envelope503
    {rows : List Equation} {root : Expr} {name : Nat} {path : List OriginProbeStep502}
    (probe : OriginProbe502 rows root path (.variable name)) :
    name ∈ conservativeProbeNames503 rows root := by
  apply List.mem_filterMap.mpr
  refine ⟨.variable name,?_,rfl⟩
  rcases a_finite_rigid_probe_cannot_create_a_leaf_outside_the_original_forest503 probe with yes | ⟨row,seen,leaf⟩
  · exact List.mem_append_left _ yes
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨row,seen,leaf⟩)

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
