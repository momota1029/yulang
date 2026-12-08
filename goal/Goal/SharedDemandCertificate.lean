import Goal.SharedHeight
import Goal.SharedFields

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SharedDemandCertificate

open SharedGroundModel SharedAlias SharedRecordCertificate

/-- Same clauses as the closed demand checker, but reads an outer
constructor directly from compact references. It never expands a type. -/
def eval {n : Nat} (t : Table n) : Nat →
    Ty (Fin n) .producer → Ty (Fin n) .demand → Bool
  | 0,_,_ => false
  | fuel+1,source,demand =>
    match root t source,root t demand with
    | .never,_ => true
    | .union a b,d => eval t fuel a d && eval t fuel b d
    | _,.any => true
    | p,.inter a b => eval t fuel p a && eval t fuel p b
    | .int,.int | .bool,.bool | .unit,.unit => true
    | .nominal a,.nominal b => a == b
    | .arrow inP outP,.arrow inD outD =>
      eval t fuel inD inP && eval t fuel outP outD
    | .record pFields,.record dFields =>
      (fieldLabels dFields).all (fun label => match readField dFields label with
        | none => true
        | some required =>
          match readField pFields label with
          | none => false
          | some available => eval t fuel available required)
    | _,_ => false

/-- At every recursion budget the symbolic computation gives exactly the
same Boolean result as the original checker applied to the expansions. -/
theorem matches_expansion {n : Nat} (t : Table n) (fuel : Nat)
    (p : Ty (Fin n) .producer) (d : Ty (Fin n) .demand) :
    eval t fuel p d = GroundCheck.eval fuel (p.subst (expand t)) (d.subst (expand t)) := by
  induction fuel generalizing p d with
  | zero => rfl
  | succ k ih =>
    unfold eval
    rw [← root_expands t p,← root_expands t d]
    have headP := root_is_head t p
    have headD := root_is_head t d
    generalize root t p = pp at headP ⊢
    generalize root t d = dd at headD ⊢
    cases pp <;> cases dd <;> try contradiction <;> try rfl
    all_goals try (simp only [Ty.subst,GroundCheck.eval,ih] <;> rfl)
    case arrow.arrow pIn pOut dIn dOut =>
      change Ty (Fin n) .producer at dIn
      change Ty (Fin n) .demand at pIn
      change (eval t k dIn pIn && eval t k pOut dOut) =
        (GroundCheck.eval k (dIn.subst (expand t)) (pIn.subst (expand t)) &&
         GroundCheck.eval k (pOut.subst (expand t)) (dOut.subst (expand t)))
      rw [ih dIn pIn,ih pOut dOut]
    case record.record pf df =>
      simp only [Ty.subst,GroundCheck.eval]
      apply List.all_congr (labels_subst df (expand t)).symm
      intro label
      rw [read_walks_with_subst,read_walks_with_subst]
      cases wanted : readField df label <;> cases offered : readField pf label <;>
        simp [ih]

/-- A bound calculated entirely from the written shared representation
and the two written operands, not the expanded number of type nodes. -/
def budget {n : Nat} (t : Table n) (p : Ty (Fin n) .producer)
    (d : Ty (Fin n) .demand) : Nat :=
  GroundCheck.nodeCount p + GroundCheck.nodeCount d + 2 * codeSize t + 1

def accepts {n : Nat} (t : Table n) (p : Ty (Fin n) .producer) (d : Ty (Fin n) .demand) : Bool :=
  eval t (budget t p d) p d

/-- Exact for every acyclic sharing table, including aliases, arbitrary
higher-order arrows, demand meets, producer joins, and duplicate labels. -/
theorem accepts_iff {n : Nat} (t : Table n) (p : Ty (Fin n) .producer) (d : Ty (Fin n) .demand) :
    accepts t p d = true ↔
      Accepts CastTable.empty (p.subst (expand t)) (d.subst (expand t)) := by
  unfold accepts
  rw [matches_expansion]
  apply GroundDepth.eval_exact_at_depth
  have left := SharedHeight.expanded_term_bound t p
  have right := SharedHeight.expanded_term_bound t d
  unfold budget
  omega

#print axioms matches_expansion
#print axioms accepts_iff

end Yulang.Goal.SharedDemandCertificate
