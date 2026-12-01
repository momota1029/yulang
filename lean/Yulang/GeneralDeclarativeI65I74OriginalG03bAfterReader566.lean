import Yulang.GeneralDeclarativeI65I74OriginalG03bPhaseGoal565

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalG03b565

open RetainedFull445 (FullProblem)
open WhereSites450 (ParentSelection)
open WhereSites450.OriginalCohorts451
  (ActualPoint readPoint point_reader_recovers_independent_actual_named_center451)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeGraphRows321 (shapeOf)
open GeneralDeclarativeK2Graph321 (Shape)
open PresenceNormalForm (Atom)

theorem at_zipIdx566 {xs : List α} {x : α} {i : Nat} :
    (x,i) ∈ xs.zipIdx ↔ xs[i]? = some x := by
  constructor
  · intro found
    obtain ⟨j, h⟩ := List.mem_iff_getElem?.mp found
    rw [List.getElem?_zipIdx] at h
    cases hj : xs[j]? with
    | none => simp [hj] at h
    | some a =>
      simp [hj] at h
      obtain ⟨rfl,rfl⟩ := h
      exact hj
  · intro found
    exact List.mem_iff_getElem?.mpr ⟨i,by simp [List.getElem?_zipIdx,found]⟩

def ordinaryShape566 : Shape → Bool
  | .nominal _ _ => false
  | _ => true

theorem ordinaryShape566_iff (h : Shape) : ordinaryShape566 h = true ↔ OrdinaryLiveShape565 h := by
  cases h
  · exact ⟨fun _ => .primitive _ _,fun _ => rfl⟩
  · constructor
    · intro impossible
      contradiction
    · intro impossible
      cases impossible
  · exact ⟨fun _ => .record _,fun _ => rfl⟩
  · exact ⟨fun _ => .variant _ _,fun _ => rfl⟩

def intervalEdge566 (p : (Nat × Nat) × Nat) : RawEdge565 :=
  ⟨p.1.1,p.1.2,.interval p.2⟩

def comparisonEdge566 (p : (Atom Nat) × Nat) : Option RawEdge565 :=
  match p with
  | (.tyLe (.var a) (.var b),i) => some ⟨a,b,.comparison i⟩
  | _ => none

theorem comparisonEdge566_some {p : (Atom Nat) × Nat} {e : RawEdge565} :
    comparisonEdge566 p = some e ↔
      ∃ a b i, p = (.tyLe (.var a) (.var b),i) ∧ e = ⟨a,b,.comparison i⟩ := by
  constructor
  · intro h
    unfold comparisonEdge566 at h
    split at h
    · exact ⟨_,_,_,rfl,(Option.some.inj h).symm⟩
    · simp at h
  · rintro ⟨x,y,j,hh,rfl⟩
    cases hh
    rfl

def aliasEdges566 (p : Equation × Nat) : List RawEdge565 :=
  match p.1.right with
  | .variable b => [⟨p.1.left,b,.alias p.2 false⟩,⟨b,p.1.left,.alias p.2 true⟩]
  | _ => []

theorem mem_aliasEdges566 {p : Equation × Nat} {e : RawEdge565} :
    e ∈ aliasEdges566 p ↔
      ∃ b, p.1.right = .variable b ∧
        (e = ⟨p.1.left,b,.alias p.2 false⟩ ∨ e = ⟨b,p.1.left,.alias p.2 true⟩) := by
  rcases p with ⟨⟨left,right⟩,i⟩
  cases right <;> simp [aliasEdges566]

def structuralEdges566 (p : Equation × Nat) : List RawEdge565 :=
  match shapeOf p.1.right with
  | some h =>
    if ordinaryShape566 h then
      h.children.zipIdx.map (fun (b,j) => ⟨p.1.left,b,.structural p.2 j⟩)
    else []
  | none => []

theorem mem_structuralEdges566 {p : Equation × Nat} {e : RawEdge565} :
    e ∈ structuralEdges566 p ↔
      ∃ (h : Shape) (b j : Nat), shapeOf p.1.right = some h ∧
        OrdinaryLiveShape565 h ∧ h.children[j]? = some b ∧
        e = ⟨p.1.left,b,.structural p.2 j⟩ := by
  unfold structuralEdges566
  cases hv : shapeOf p.1.right with
  | none => simp
  | some h =>
    by_cases good : ordinaryShape566 h = true
    · simp only [good, ite_true, List.mem_map, Option.some.injEq]
      constructor
      · rintro ⟨⟨b,j⟩, atSlot, rfl⟩
        exact ⟨h,b,j,rfl,(ordinaryShape566_iff h).mp good,at_zipIdx566.mp atSlot,rfl⟩
      · rintro ⟨shape,b,j,hh,_,atSlot,rfl⟩
        subst shape
        exact ⟨(b,j),at_zipIdx566.mpr atSlot,rfl⟩
    · have absent : ¬ OrdinaryLiveShape565 h := fun o => good ((ordinaryShape566_iff h).mpr o)
      simp [good,absent]

/-- Enumerate actual raw slot coordinates; a filtered array position does
not replace the original physical row or normalized live child ordinal. -/
def freshEdges566 (s : RawState565) : List RawEdge565 :=
  s.normal.intervals.zipIdx.map intervalEdge566 ++
    s.normal.ordinary.zipIdx.filterMap comparisonEdge566 ++
    s.equations.zipIdx.flatMap aliasEdges566 ++
    s.equations.zipIdx.flatMap structuralEdges566

theorem freshEdges566_exact (s : RawState565) (e : RawEdge565) :
    e ∈ freshEdges566 s ↔ ActualAfterEdge565 s e := by
  simp only [freshEdges566, List.mem_append, List.mem_map, List.mem_filterMap, List.mem_flatMap]
  constructor
  · rintro (((⟨⟨⟨a,b⟩,i⟩,atRow,rfl⟩ | ⟨p,atRow,row⟩) | ⟨⟨⟨a,exp⟩,i⟩,atRow,row⟩) |
        ⟨⟨⟨a,exp⟩,i⟩,atRow,row⟩)
    · exact .interval (at_zipIdx566.mp atRow)
    · obtain ⟨a,b,i,rfl,rfl⟩ := comparisonEdge566_some.mp row
      exact .comparison (at_zipIdx566.mp atRow)
    · obtain ⟨b,raw,he⟩ := mem_aliasEdges566.mp row
      change exp = .variable b at raw
      subst exp
      rcases he with rfl | rfl
      · exact .aliasFwd (at_zipIdx566.mp atRow)
      · exact .aliasBack (at_zipIdx566.mp atRow)
    · obtain ⟨h,b,j,shape,good,child,rfl⟩ := mem_structuralEdges566.mp row
      exact .structural (at_zipIdx566.mp atRow) shape good child
  · intro found
    cases found with
    | interval h => exact Or.inl (Or.inl (Or.inl ⟨_,at_zipIdx566.mpr h,rfl⟩))
    | comparison h =>
      exact Or.inl (Or.inl (Or.inr ⟨_,at_zipIdx566.mpr h,rfl⟩))
    | aliasFwd h =>
      exact Or.inl (Or.inr ⟨_,at_zipIdx566.mpr h,by simp [aliasEdges566]⟩)
    | aliasBack h =>
      exact Or.inl (Or.inr ⟨_,at_zipIdx566.mpr h,by simp [aliasEdges566]⟩)
    | structural h sh live child =>
      exact Or.inr ⟨_,at_zipIdx566.mpr h,mem_structuralEdges566.mpr ⟨_,_,_,sh,live,child,rfl⟩⟩

def readPointCenter566 (q : I72.Request) : Option Nat :=
  (readPoint q).map (fun a => a.center)

theorem readPointCenter566_spec (q : I72.Request) (n : Nat) :
    readPointCenter566 q = some n ↔ ∃ a : ActualPoint q, a.center = n := by
  constructor
  · intro h
    cases r : readPoint q with
    | none => simp [readPointCenter566,r] at h
    | some a => exact ⟨a,by simpa [readPointCenter566,r] using h⟩
  · rintro ⟨a,rfl⟩
    simp [readPointCenter566,point_reader_recovers_independent_actual_named_center451 a]

/-- A single finite snapshot of the after graph and complete original
request order; even rows with zero live children retain their lhs vertex. -/
def readFreshAfterGraph566 {p : FullProblem} (parent : ParentSelection p.old)
    (s : RawState565) : FreshAfterGraph565 :=
  let edges := freshEdges566 s
  ⟨edges.flatMap (fun e => [e.src,e.dst]) ++
     s.equations.map Equation.left ++ parent.children.filterMap readPointCenter566,
    edges,parent.children.zipIdx.map (fun (q,i) => (i,q))⟩

theorem readFreshAfterGraph566_exact {p : FullProblem} (parent : ParentSelection p.old)
    (s : RawState565) : ExactFreshAfterGraph565 parent s (readFreshAfterGraph566 parent s) := by
  refine ⟨?_,freshEdges566_exact s,rfl⟩
  intro n
  change n ∈ (freshEdges566 s).flatMap (fun e => [e.src,e.dst]) ++
    s.equations.map Equation.left ++ parent.children.filterMap readPointCenter566 ↔ _
  simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filterMap,
    List.mem_cons,List.not_mem_nil,or_false,freshEdges566_exact, readPointCenter566_spec,
    ActualAfterNode565]
  constructor
  · rintro ((⟨e,he,ends⟩ | ⟨r,hr,hn⟩) | ⟨q,hq,a,hn⟩)
    · exact Or.inl ⟨e,he,ends.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)⟩
    · obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp hr
      exact Or.inr (Or.inl ⟨i,r,h,hn⟩)
    · obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp hq
      exact Or.inr (Or.inr ⟨i,q,a,h,hn⟩)
  · rintro (⟨e,he,ends⟩ | ⟨i,r,hr,hn⟩ | ⟨i,q,a,hq,hn⟩)
    · exact Or.inl (Or.inl ⟨e,he,ends.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)⟩)
    · exact Or.inl (Or.inr ⟨r,List.mem_of_getElem? hr,hn⟩)
    · exact Or.inr ⟨q,List.mem_of_getElem? hq,a,hn⟩

theorem readFreshAfterGraph566_original_at {p : FullProblem} (parent : ParentSelection p.old)
    (s : RawState565) (i : Nat) (q : I72.Request) :
    (readFreshAfterGraph566 parent s).originals[i]? = some (i,q) ↔
      parent.children[i]? = some q := by
  change (parent.children.zipIdx.map (fun (q,j) => (j,q)))[i]? = some (i,q) ↔ _
  rw [List.getElem?_map,List.getElem?_zipIdx]
  cases parent.children[i]? <;> simp

end Yulang.GeneralDeclarativeI65.I72.OriginalG03b565
