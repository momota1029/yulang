import Yulang.GeneralDeclarativeI65I74SurfaceS1Goal573

/-! I-111 S1 round 2. Construct from actual source ordinals; keep the
frozen C573 output relation independent of these functions. -/
set_option maxHeartbeats 5000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574

def rawTop (f : File) (s : Located Statement) : Top :=
  ⟨⟨s.span,sourceSlice f s.span⟩,headerOf s.value⟩

def topCatalog (f : File) : List Top :=
  f.statements.map (rawTop f)

theorem top_catalog_length (f : File) : (topCatalog f).length = f.statements.length := by
  simp [topCatalog]

theorem top_catalog_lookup {f : File} {i : Nat} {s : Located Statement}
    (h : f.statements[i]? = some s) :
    (topCatalog f)[i]? = some (rawTop f s) := by
  rw [topCatalog,List.getElem?_map,h]
  rfl

theorem top_catalog_exact (f : File) (i : Nat) (r : Top) :
    (topCatalog f)[i]? = some r ↔ ∃ s : Located Statement,
       f.statements[i]? = some s ∧ r.raw.span = s.span ∧
       r.header = headerOf s.value ∧ r.raw.bytes = sourceSlice f s.span := by
  constructor
  · intro h
    cases atS : f.statements[i]? with
    | none =>
      rw [topCatalog,List.getElem?_map,atS] at h
      contradiction
    | some s =>
      have eq : rawTop f s = r := Option.some.inj ((top_catalog_lookup atS).symm.trans h)
      exact ⟨s,rfl,by cases eq; exact ⟨rfl,rfl,rfl⟩⟩
  · rintro ⟨s, atS, sp, hd, bs⟩
    have eq : r = rawTop f s := by
      cases r with
      | mk slice header =>
        cases slice with
        | mk span bytes => congr
    rw [eq]
    exact top_catalog_lookup atS

def partShape (s : Statement) (p : Piece) (sp : Span) : Prop :=
  match s,p with
  | .role _ _ _ _ member,.roleSignature => sp = member
  | .implementation d,.clause written => d.prereq = some ⟨sp,written⟩
  | .implementation d,.memberQuoted written => d.rhs = ⟨sp,written⟩
  | .recursive r,.recursiveExpr => sp = r.rhs
  | .invocation c,.callExpr => sp = c.site
  | .invocation c,.listItem written => c.item = ⟨sp,written⟩
  | _,_ => False

/-- Contents in the strictly increasing local site order. Literal where
comes before the quoted body and has a separate representation. -/
def partsOf (s : Statement) : List (Piece × Span) :=
  match s with
  | .enum .. => []
  | .role _ _ _ _ s => [(.roleSignature,s)]
  | .implementation d =>
      (d.prereq.toList.map fun x => (.clause x.value,x.span)) ++
        [(.memberQuoted d.rhs.value,d.rhs.span)]
  | .recursive r => [(.recursiveExpr,r.rhs)]
  | .invocation c => [(.callExpr,c.site),(.listItem c.item.value,c.item.span)]

theorem parts_have_exact_shape (s : Statement) (p : Piece) (sp : Span) :
    (p,sp) ∈ partsOf s ↔ partShape s p sp := by
  cases s <;> cases p <;> simp [partsOf, partShape, eq_comm]
  case implementation.clause d written =>
    constructor
    · rintro ⟨⟨s,v⟩,source,eqVal,eqSp⟩
      change written = v at eqVal
      change sp = s at eqSp
      subst v; subst s
      exact source
    · intro h
      exact ⟨⟨sp,written⟩,h,rfl,rfl⟩
  case implementation.memberQuoted d written =>
    constructor
    · rintro ⟨hv,hs⟩
      rw [hv,hs]
    · intro h
      rw [h]
      exact ⟨rfl,rfl⟩
  case invocation.listItem c written =>
    constructor
    · rintro ⟨hv,hs⟩
      rw [hv,hs]
    · intro h
      rw [h]
      exact ⟨rfl,rfl⟩

def childRow (f : File) (owner : Nat) (p : Piece) (sp : Span) : Child :=
  ⟨owner,⟨sp,sourceSlice f sp⟩,p⟩

def childrenAt (f : File) (i : Nat) (s : Located Statement) : List Child :=
  (partsOf s.value).map fun (p,sp) => childRow f i p sp

def childCatalog (f : File) : List Child :=
  f.statements.zipIdx.flatMap fun (s,i) => childrenAt f i s

theorem child_catalog_lookup (f : File) (a : Child) :
    a ∈ childCatalog f ↔ ∃ s : Located Statement,
      f.statements[a.owner]? = some s ∧ partShape s.value a.piece a.raw.span ∧
      a.raw.bytes = sourceSlice f a.raw.span := by
  simp only [childCatalog, List.mem_flatMap]
  constructor
  · rintro ⟨⟨s,i⟩,mem,h⟩
    rcases List.mem_map.1 h with ⟨⟨p,sp⟩,parts,rfl⟩
    exact ⟨s,List.mem_zipIdx_iff_getElem?.1 mem,(parts_have_exact_shape _ _ _).1 parts,rfl⟩
  · obtain ⟨i,⟨sp,bs⟩,p⟩ := a
    rintro ⟨s,atS,shape,raw⟩
    change bs = sourceSlice f sp at raw
    subst bs
    exact ⟨(s,i),List.mem_zipIdx_iff_getElem?.2 atS,List.mem_map.2
      ⟨(p,sp),(parts_have_exact_shape _ _ _).2 shape,rfl⟩⟩

private theorem inside_trans {a b c : Span} (h : Span.inside a b = true) (k : Span.inside b c = true) :
    Span.inside a c = true := by
  unfold Span.inside at *
  simp only [decide_eq_true_eq] at h k ⊢
  omega

theorem written_part_is_inside {f : File} (spans : SpanScope f = true)
    {i : Nat} {s : Located Statement} (atS : f.statements[i]? = some s)
    {p : Piece} {sp : Span} (shape : partShape s.value p sp) :
    Span.inside s.span sp = true := by
  have scopeBits := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp spans s (List.mem_of_getElem? atS))).2
  rcases s with ⟨outer,s⟩
  cases s <;> cases p <;> simp only [partShape] at shape <;> try contradiction
  · rw [shape]
    exact scopeBits
  · rename_i d written
    have rhs := (Bool.and_eq_true_iff.mp scopeBits).2
    change (match d.prereq with
      | none => true
      | some req => Span.inside outer req.span && decide (req.span.endByte ≤ d.rhs.span.startByte)) = true at rhs
    rw [shape] at rhs
    exact (Bool.and_eq_true_iff.mp rhs).1
  · rename_i d written
    have rhs := (Bool.and_eq_true_iff.mp scopeBits).1
    rw [shape] at rhs
    exact rhs
  · rw [shape]
    exact scopeBits
  · rw [shape]
    exact (Bool.and_eq_true_iff.mp scopeBits).1
  · rename_i c written
    have hh : Span.inside outer c.site = true ∧ Span.inside c.site c.item.span = true :=
      Bool.and_eq_true_iff.mp scopeBits
    have hx := inside_trans hh.1 hh.2
    rw [shape] at hx
    exact hx

theorem child_catalog_exact {f : File} (spans : SpanScope f = true) (a : Child) :
    a ∈ childCatalog f ↔
      OriginalPieceAt f a.owner a.piece a.raw.span ∧ a.raw.bytes = sourceSlice f a.raw.span := by
  constructor
  · intro h
    obtain ⟨s,atS,shape,raw⟩ := (child_catalog_lookup f a).1 h
    exact ⟨⟨s,atS,written_part_is_inside spans atS shape,shape⟩,raw⟩
  · rintro ⟨⟨s,atS,_,shape⟩,raw⟩
    exact (child_catalog_lookup f a).2 ⟨s,atS,shape,raw⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574
