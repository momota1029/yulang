import Goal.TypeRelabel
import Goal.Lexical
import Goal.GroundCheck

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.TypeRelabel

theorem relabel_subst {α β : Type} {p : Polarity} (r : Relabel)
    (a : (k : Polarity) → α → Ty β k) (t : Ty α p) :
    relabelTy r (t.subst a) =
      (relabelTy r t).subst (fun k i => relabelTy r (a k i)) := by
  apply Ty.rec
    (motive_1 := fun _ t => relabelTy r (t.subst a) =
      (relabelTy r t).subst (fun k i => relabelTy r (a k i)))
    (motive_2 := fun _ fs => relabelRow r (fs.subst a) =
      (relabelRow r fs).subst (fun k i => relabelTy r (a k i))) (t := t)
  all_goals intros
  all_goals simp [relabelTy,relabelRow,Ty.subst,RecordTy.subst, *]

theorem relabel_nodeCount {α : Type} {p : Polarity} (r : Relabel) (t : Ty α p) :
    GroundCheck.nodeCount (relabelTy r t) = GroundCheck.nodeCount t := by
  apply Ty.rec
    (motive_1 := fun _ t => GroundCheck.nodeCount (relabelTy r t) = GroundCheck.nodeCount t)
    (motive_2 := fun _ fs => GroundCheck.fieldCount (relabelRow r fs) = GroundCheck.fieldCount fs) (t := t)
  all_goals intros
  all_goals simp [relabelTy,relabelRow,GroundCheck.nodeCount,GroundCheck.fieldCount, *]

def relabelAssignment {n : Nat} (r : Relabel) (a : Lexical.Assignment n) : Lexical.Assignment n :=
  fun k i => relabelTy r (a k i)

def relabelBound {α : Type} (r : Relabel) : Bound α → Bound α
  | .subtype p t => .subtype (relabelTy r p) (relabelTy r t)
  | .accepts p d => .accepts (relabelTy r p) (relabelTy r d)

def relabelScheme (r : Relabel) (s : Scheme) : Scheme :=
  ⟨s.parameters,s.bounds.map (relabelBound r),relabelTy r s.body⟩

theorem bound_iff {n : Nat} (r : Relabel) (a : Lexical.Assignment n) (bound : Bound (Fin n)) :
    Apply.Holds (relabelAssignment r a) (relabelBound r bound) ↔ Apply.Holds a bound := by
  cases bound with
  | subtype p t =>
    change Subtype ((relabelTy r p).subst (relabelAssignment r a))
      ((relabelTy r t).subst (relabelAssignment r a)) ↔ Subtype (p.subst a) (t.subst a)
    unfold relabelAssignment
    rw [← relabel_subst r a p,← relabel_subst r a t]
    exact subtype_iff r _ _
  | accepts p d =>
    change Accepts CastTable.empty ((relabelTy r p).subst (relabelAssignment r a))
      ((relabelTy r d).subst (relabelAssignment r a)) ↔ Accepts CastTable.empty (p.subst a) (d.subst a)
    unfold relabelAssignment
    rw [← relabel_subst r a p,← relabel_subst r a d]
    exact accepts_iff r CastTable.empty _ _

theorem instance_forward (r : Relabel) (s : Scheme) (t : MonoTy) (known : s.Instance t) :
    (relabelScheme r s).Instance (relabelTy r t) := by
  obtain ⟨a,coherent,all,rfl⟩ := known
  refine ⟨relabelAssignment r a,?_,?_,(relabel_subst r a s.body).symm⟩
  · intro i
    exact (coherence_iff r (a .demand i) (a .producer i)).mpr (coherent i)
  · intro bound used
    obtain ⟨original,member,rfl⟩ := List.mem_map.mp used
    have mapped := (bound_iff r a original).mpr (by cases original <;> exact all _ member)
    cases original <;> exact mapped

theorem bound_left {α : Type} (r : Relabel) (b : Bound α) :
    relabelBound r.inverse (relabelBound r b) = b := by
  cases b <;> simp [relabelBound,ty_left]

theorem scheme_left (r : Relabel) (s : Scheme) : relabelScheme r.inverse (relabelScheme r s) = s := by
  cases s
  simp [relabelScheme,List.map_map,Function.comp_def,bound_left,ty_left]

/-- Exact transport of every inhabitant, not just a preservation of tests
on the empty cast table or the syntactic scheme count. -/
theorem instance_iff (r : Relabel) (s : Scheme) (t : MonoTy) :
    (relabelScheme r s).Instance (relabelTy r t) ↔ s.Instance t := by
  refine ⟨?_,instance_forward r s t⟩
  intro renamed
  simpa only [scheme_left,ty_left] using
    instance_forward r.inverse (relabelScheme r s) (relabelTy r t) renamed

theorem inhabited_iff (r : Relabel) (s : Scheme) :
    (∃ t, (relabelScheme r s).Instance t) ↔ ∃ t, s.Instance t := by
  constructor
  · rintro ⟨t,model⟩
    obtain ⟨old,rfl⟩ := ty_surjective r t
    exact ⟨old,(instance_iff r s old).mp model⟩
  · rintro ⟨t,model⟩
    exact ⟨relabelTy r t,(instance_iff r s t).mpr model⟩

#print axioms holds_iff
#print axioms accepts_iff
#print axioms subtype_iff
#print axioms coherence_iff
#print axioms relabel_nodeCount
#print axioms instance_iff
end Yulang.Goal.TypeRelabel
