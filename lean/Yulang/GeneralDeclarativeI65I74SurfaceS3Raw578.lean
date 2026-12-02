import Yulang.GeneralDeclarativeI65I74SurfaceS3Goal577

/-! Tag the actual construction of each raw equation, without inferring
authorship from payload equality or from a numerical slot convention. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Raw578
open GeneralDeclarativeHead320 (Equation)

def itemTag (q : Nat) : Nat ⊕ Nat → Option (Equation × EquationTag)
  | .inl i => some (NamedItemRow q i,.enumItem i)
  | .inr _ => none

def tagged (f : File) (q : Nat) (c : Call) : List (Equation × EquationTag) :=
  (RootRow q,.receiver) :: ((sourceItems f c.item.value).filterMap (itemTag q) ++
    (Raw576.recursiveRows f).map (fun (i,_,r) => (RecRhsRow i r,.recursiveRhs i)))

def seeds (f : File) (q : Nat) (c : Call) : List RawEquationSeed :=
  (tagged f q c).zipIdx.map fun ((e,tag),i) => ⟨i,e,tag⟩

private theorem erase_items (q : Nat) (xs : List (Nat ⊕ Nat)) :
    (xs.filterMap (itemTag q)).map Prod.fst = xs.filterMap (Raw576.itemEquation q) := by
  rw [List.map_filterMap]
  congr 1
  funext x
  cases x <;> rfl

theorem erase_tags (f : File) (q : Nat) (c : Call) :
    (tagged f q c).map Prod.fst = Raw576.equations f q c := by
  simp only [tagged,Raw576.equations,List.map_cons,List.map_append,erase_items,List.map_map]
  rfl

theorem index_order (f : File) (q : Nat) (c : Call) :
    (seeds f q c).map (fun a => (a.row,a.ordinal)) = (Raw576.equations f q c).zipIdx := by
  rw [←erase_tags,List.zipIdx_map]
  simp only [seeds,List.map_map]
  rfl

private theorem tag_source {f : File} {q : Nat} {c : Call} {x : Equation × EquationTag}
    (h : x ∈ tagged f q c) :
    match x.2 with
    | .receiver => x.1 = RootRow q
    | .enumItem i => SourceItem f c.item.value (.inl i) ∧ x.1 = NamedItemRow q i
    | .recursiveRhs i => ∃ r, RecAt f i r ∧ x.1 = RecRhsRow i r := by
  simp only [tagged,List.mem_cons,List.mem_append] at h
  rcases h with eq | hm | hm
  · subst x
    rfl
  · obtain ⟨a,ma,ha⟩ := List.mem_filterMap.mp hm
    cases a with
    | inr i => contradiction
    | inl i =>
      have eq := (Option.some.inj ha).symm
      subst x
      exact ⟨ma,rfl⟩
  · obtain ⟨⟨i,s,r⟩,mr,rfl⟩ := List.mem_map.mp hm
    exact ⟨r,Raw576.original_rec_row.mpr ⟨s,mr⟩,rfl⟩

theorem seeds_original {f : File} {q : Nat} {c : Call} {p : TypedPrefix}
    (hp : p.equations = Raw576.equations f q c) {a : RawEquationSeed}
    (ha : a ∈ seeds f q c) : OriginalRawEquationSeed f q c p a := by
  obtain ⟨⟨⟨e,tag⟩,i⟩,m,rfl⟩ := List.mem_map.mp ha
  have hi : (tagged f q c)[i]? = some (e,tag) := List.mem_zipIdx_iff_getElem?.mp m
  refine ⟨?_,tag_source (List.mem_of_getElem? hi)⟩
  rw [hp,←erase_tags,List.getElem?_map,hi]
  rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Raw578
