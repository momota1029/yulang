import Fresh.UnionHeadLeast

/-! A propagated constructor has a finite derivation starting at an
    actual producer. Inconsistent heads exhibit two such derivations. -/
namespace Fresh.Interval.UnionFlow.Returns.Heads
open Fresh.Mono (Index)
open Fresh.Components (Path)

def Problem.Reaches (p : Problem) (i : Nat) (k : Kind) :=
  ∃ j, (j,k) ∈ p.seeds ∧ Path p.edges j i

def Problem.Conflict (p : Problem) :=
  ∃ i k l, p.Reaches i k ∧ p.Reaches i l ∧ k ≠ l

theorem Problem.forced {p : Problem} {s i k} (m : p.Model s) (h : p.Reaches i k) :
    s i = some k := by
  obtain ⟨j,seed,r⟩ := h
  induction r with
  | refl => exact m.1 _ seed
  | next _ e ih => exact m.2 _ _ e _ ih

def Supported (p : Problem) (t : Marks) :=
  ∀ i k, t.read i = some k → p.Reaches i k

def Evidence (p : Problem) : Option Marks → Prop
  | none => p.Conflict
  | some t => Supported p t

theorem grounded (p : Problem) (links indexed t xs)
    (known : Supported p t) (jobs : ∀ x ∈ xs, p.Reaches x.1 x.2) :
    Evidence p (scan p.edges links indexed t xs).marks := by
  fun_induction scan with
  | case1 => exact known
  | case2 =>
    rename_i ih
    exact ih known fun _ m => jobs _ (.tail _ m)
  | case3 =>
    rename_i t i k xs seen l hit ne
    exact ⟨i,k,l,jobs _ (.head _),known i l (by simpa only [seen,Index.readMetered_fst] using hit),ne⟩
  | case4 =>
    rename_i t i k xs seen miss r rest w ih
    have here : p.Reaches i k := jobs _ (.head _)
    apply ih
    · intro j l h
      simp only [w,Index.writeMetered_fst,Index.read_write] at h
      split at h
      next eq => subst j; cases h; exact here
      exact known j l h
    · have eq : r.1.getD [] = UnionFlow.next p.edges i :=
        (congrArg (fun v => v.getD []) (Index.readMetered_fst links i)).trans (indexed i)
      simp only [rest,eq,List.forall_mem_append,push,List.forall_mem_map,mem_next]
      obtain ⟨a,seed,path⟩ := here
      exact ⟨fun _ e => ⟨a,seed,path.next e⟩,fun _ m => jobs _ (.tail _ m)⟩

namespace Problem
variable (p : Problem)

theorem evidence : Evidence p p.solve.marks :=
  grounded p (build p.edges) (row_eq _) .empty p.seeds (by simp [Supported])
    (fun ⟨i,_⟩ h => ⟨i,h,.refl⟩)

theorem solved {t} (h : p.solve.marks = some t) : Least p.Model t.read := by
  have e := p.exact
  rw [h] at e
  exact e

theorem read {t} (h : p.solve.marks = some t) (i k) : t.read i = some k ↔ p.Reaches i k := by
  have e := p.evidence
  rw [h] at e
  exact ⟨(show Supported p t from e) i k,forced (p.solved h).1⟩

theorem complete : (∃ t, p.solve.marks = some t) ↔ ∃ s, p.Model s := by
  constructor
  · rintro ⟨t,h⟩; exact ⟨_,(p.solved h).1⟩
  · rintro ⟨s,m⟩
    have e := p.exact
    cases h : p.solve.marks with
    | none => rw [h] at e; exact False.elim ((show ∀ s, ¬p.Model s from e) s m)
    | some t => exact ⟨t,rfl⟩

theorem rejection : p.solve.marks = none ↔ p.Conflict := by
  constructor
  · intro bad
    have e := p.evidence
    rw [bad] at e
    exact e
  · rintro ⟨i,k,l,hk,hl,ne⟩
    cases h : p.solve.marks with
    | none => rfl
    | some t =>
      have m := (p.solved h).1
      exact False.elim (ne (Option.some.inj ((forced m hk).symm.trans (forced m hl))))

def answer := p.solve.marks.map Index.read

theorem congruent {q : Problem} (h : ∀ s, p.Model s ↔ q.Model s) :
    p.answer = q.answer := by
  have eq : p.Model = q.Model := funext fun s => propext (h s)
  have a := p.exact
  have b := q.exact
  rw [← eq] at b
  unfold answer
  cases ep : p.solve.marks <;> cases eq' : q.solve.marks <;>
    rw [ep] at a <;> rw [eq'] at b <;> simp only [Exact] at a b
  · exact False.elim (a _ b.1)
  · exact False.elim (b _ a.1)
  · exact congrArg some (unique a b)

theorem reorder {q : Problem}
    (seeds : ∀ x, x ∈ p.seeds ↔ x ∈ q.seeds)
    (edges : ∀ x, x ∈ p.edges ↔ x ∈ q.edges) : p.answer = q.answer := by
  apply p.congruent
  intro s
  simp only [Model,Contains,Closed,seeds,edges]

end Problem
end Fresh.Interval.UnionFlow.Returns.Heads
