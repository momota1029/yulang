import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Goal622
import Init.Data.String.Lemmas.Intercalate

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

def roleLines623 (r : Role) : List String :=
  ["role " ++ r.name ++ " 'x:"] ++
    r.assoc.toList.map (fun s => "    type " ++ s) ++
    ["    our x." ++ r.method ++ ": () -> " ++ r.returns]

def implLines623 (i : Imp) : List String :=
  ["impl " ++ i.role ++ " " ++ i.head.emit ++ ":"] ++
    i.children.map Clause.emit ++
    i.output.toList.map (fun nv => "    type " ++ nv.1 ++ " = " ++ nv.2.emit) ++
    ["    our x." ++ i.method ++ " u = " ++ i.body.emit]

def declLines623 : Row → List String
  | .enum n v => [Row.emit (.enum n v)]
  | .role r => roleLines623 r
  | .impl d => implLines623 d
  | .call c => [c.emit]

theorem row_spell_via_lines623 (r : Row) :
    r.emit = String.intercalate "\n" (declLines623 r) := by
  cases r with
  | enum n v => simp [declLines623]
  | call c => simp [declLines623,Row.emit]
  | role r =>
    cases h : r.assoc <;>
      simp [Row.emit,Role.emit,declLines623,roleLines623,h,String.intercalate_cons_cons,String.append_assoc] <;>
      simp only [← String.append_assoc] <;> rfl
  | impl i =>
    let first := "impl " ++ i.role ++ " " ++ i.head.emit ++ ":"
    let last := "    our x." ++ i.method ++ " u = " ++ i.body.emit
    let out := i.output.toList.map (fun nv => "    type " ++ nv.1 ++ " = " ++ nv.2.emit)
    have hs : declLines623 (.impl i) = first :: (i.children.map Clause.emit ++ (out ++ [last])) := by
      simp [declLines623,implLines623,first,last,out,List.append_assoc]
    rw [hs]
    have nn : i.children.map Clause.emit ++ (out ++ [last]) ≠ [] := by simp
    rw [String.intercalate_cons_of_ne_nil (s:="\n") (t:=first) nn]
    have aux : ∀ ws : List Clause,
        String.intercalate "\n" (ws.map Clause.emit ++ (out ++ [last])) =
        String.join (ws.map fun w => w.emit ++ "\n") ++
          String.intercalate "\n" (out ++ [last]) := by
      intro ws
      induction ws with
      | nil => simp
      | cons w ws ih =>
        have hn : ws.map Clause.emit ++ (out ++ [last]) ≠ [] := by simp
        simp only [List.map_cons,List.cons_append,String.join_cons,
          String.intercalate_cons_of_ne_nil (s:="\n") (t:=w.emit) hn,ih,String.append_assoc]
    rw [aux]
    simp only [Row.emit,Imp.emit,first,last,out]
    cases ho : i.output with
    | none => simp [String.append_assoc] <;> simp only [← String.append_assoc] <;> rfl
    | some p =>
      rcases p with ⟨n,v⟩
      simp [String.intercalate_cons_cons,String.append_assoc] <;> simp only [← String.append_assoc] <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
