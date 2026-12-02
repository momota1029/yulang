import Yulang.GeneralDeclarativeI65I74SurfaceA2I116594

/-! C595 S1 for one authored associated-output field. It does not extend
the typing scope. Physical owner, canonical bytes, immediate CST kinds
and the logical lexical enclosure are separate checks. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located quoted)

def readBytes (text : String) (s : Span) : ByteArray :=
  text.toByteArray.extract s.startByte s.endByte

theorem extract_token (lead tok rest : String) :
    ((lead ++ tok) ++ rest).toByteArray.extract lead.utf8ByteSize
      (lead.utf8ByteSize + tok.utf8ByteSize) = tok.toByteArray := by
  have be : lead.utf8ByteSize + tok.utf8ByteSize = (lead ++ tok).toByteArray.size := by
    simp only [String.size_toByteArray, String.utf8ByteSize_append]
  rw [be, String.toByteArray_append, ByteArray.extract_append_size_left, String.toByteArray_append]
  exact ByteArray.extract_append_eq_right (by simp) (by simp)

theorem document_first (s : Stmt) (ss : List Stmt) :
    document (s :: ss) = s.spell ++ (if ss = [] then "\n" else "\n\n" ++ document ss) := by
  cases ss <;> simp [document, String.append_assoc]

/-- Canonical global factorization at an actual row, before reading any
associated field. The prefix is measured in UTF-8 bytes, not characters. -/
theorem factor_original_row {rows : List (Located Stmt)} {row : Located Stmt}
    (pre : String) (loc : readPositions pre.utf8ByteSize rows = true) (mem : row ∈ rows) :
    ∃ left right : String, pre ++ document (rows.map Located.value) =
        (left ++ row.value.spell) ++ right ∧
      left.utf8ByteSize = row.span.startByte ∧
      row.span.endByte = row.span.startByte + row.value.spell.utf8ByteSize := by
  induction rows generalizing pre with
  | nil => simp at mem
  | cons a as ih =>
    simp only [readPositions, Bool.and_eq_true_iff, beq_iff_eq] at loc
    rcases List.mem_cons.mp mem with same | tail
    · subst a
      refine ⟨pre, (if as.map Located.value = [] then "\n" else "\n\n" ++ document (as.map Located.value)),?_,loc.1.1.symm,?_⟩
      · rw [List.map_cons, document_first, String.append_assoc]
      · simpa only [loc.1.1] using loc.1.2
    · have hn : as.map Located.value ≠ [] := by
        cases as with | nil => simp at tail | cons => simp
      have prev : (pre ++ a.value.spell ++ "\n\n").utf8ByteSize =
          pre.utf8ByteSize + a.value.spell.utf8ByteSize + 2 := by
        have sz : "\n\n".utf8ByteSize = 2 := by decide
        simp only [String.utf8ByteSize_append, sz]
      have next := ih (pre ++ a.value.spell ++ "\n\n") (by rw [prev]; exact loc.2) tail
      obtain ⟨l,r,h,st,fin⟩ := next
      refine ⟨l,r,?_,st,fin⟩
      rw [List.map_cons, document_first]
      simpa [hn,String.append_assoc] using h

theorem scope_factors_original_row {f : File} {row : Located Stmt} {i : Nat}
    (scope : SyntaxScope f) (source : f.rows[i]? = some row) :
    ∃ left right : String, f.text = (left ++ row.value.spell) ++ right ∧
      left.utf8ByteSize = row.span.startByte ∧
      row.span.endByte = row.span.startByte + row.value.spell.utf8ByteSize := by
  unfold SyntaxScope scopeCheck rowsRead at scope
  simp only [Bool.and_eq_true_iff, beq_iff_eq] at scope
  obtain ⟨l,r,h,st,fin⟩ := factor_original_row "" (by simpa using scope.1.2)
    (List.mem_of_getElem? source)
  exact ⟨l,r,scope.1.1.trans (by simpa using h),st,fin⟩

inductive Owner where
  | roleDecl
  | implDecl
  deriving DecidableEq, Repr

inductive Site where
  | roleField
  | whereClause
  | whereTail
  | whereArg
  | whereRhs
  | implField
  | implRhs
  deriving DecidableEq, Repr

/-- Concrete node tags used by the actual parser certificate. -/
inductive Node where
  | typeDecl
  | statement
  | whereClause
  | indentedBlock
  | typeCallTail
  | typeExpression
  | typeNamedArgument
  deriving DecidableEq, Repr

def Site.node : Site → Node
  | .roleField | .implField => .typeDecl
  | .whereClause => .whereClause
  | .whereTail => .typeCallTail
  | .whereArg => .typeNamedArgument
  | .whereRhs | .implRhs => .typeExpression

def Site.directParent : Site → Node
  | .roleField | .implField => .statement
  | .whereClause => .indentedBlock
  | .whereTail => .typeExpression
  | .whereArg => .typeCallTail
  | .whereRhs => .typeNamedArgument
  | .implRhs => .typeDecl

/-- The lexical enclosure is the closest tracked ancestor; a statement
or block wrapper is checked separately as the immediate CST parent. -/
structure Part where
  ownerKind : Owner
  site : Site
  lead : String
  token : String
  rest : String
  enclosure : Option (String × String)
  deriving DecidableEq, Repr

def roleLead (d : Role) : String := "role " ++ d.name ++ " '" ++ d.binder ++ ":\n    "
def roleRest (d : Role) : String := "\n    our " ++ d.receiver ++ "." ++ d.method ++ ": () -> str"
def rightBody (d : Impl) : String := bodyLead d ++ quoted d.body
def whereCallee (w : Where) : String := "where '" ++ w.inputBinder ++ ": " ++ w.role
def argLead (w : Where) : String := w.outName ++ " = "
def argText (w : Where) : String := argLead w ++ w.expected.spell

def partsOfWhere (d : Impl) (w : Where) : List Part :=
  let l := implLead d
  let c := whereCallee w
  let t := "(" ++ argText w ++ ")"
  let r := "\n    " ++ implOutPrefix d ++ rightBody d
  [⟨.implDecl,.whereClause,l,c ++ t,r,none⟩,
   ⟨.implDecl,.whereTail,l ++ c,t,r,some (l,c ++ t)⟩,
   ⟨.implDecl,.whereArg,l ++ c ++ "(",argText w,")" ++ r,some (l ++ c,t)⟩,
   ⟨.implDecl,.whereRhs,l ++ c ++ "(" ++ argLead w,w.expected.spell,")" ++ r,
     some (l ++ c ++ "(",argText w)⟩]

def partsOfOutput (d : Impl) (o : Output) : List Part :=
  let l := implLead d ++ implWherePrefix d
  let a := "type " ++ o.name ++ " = "
  let t := a ++ o.rhs.spell
  let r := "\n    " ++ rightBody d
  [⟨.implDecl,.implField,l,t,r,none⟩,
   ⟨.implDecl,.implRhs,l ++ a,o.rhs.spell,r,some (l,t)⟩]

def parts : Stmt → List Part
  | .role d => match d.out with
    | none => []
    | some name => [⟨.roleDecl,.roleField,roleLead d,"type " ++ name,roleRest d,none⟩]
  | .impl d =>
      (match d.whereClause with | none => [] | some w => partsOfWhere d w) ++
        (match d.output with | none => [] | some o => partsOfOutput d o)
  | _ => []

theorem part_splits_row (s : Stmt) (p : Part) (h : p ∈ parts s) :
    s.spell = (p.lead ++ p.token) ++ p.rest := by
  cases s with
  | role d =>
    cases hrole : d.out with
    | none => simp [parts,hrole] at h
    | some name =>
      simp only [parts,hrole,List.mem_singleton] at h
      subst p
      simp [Stmt.spell,roleLead,roleRest,hrole,String.append_assoc]
  | impl d =>
    simp only [parts,List.mem_append] at h
    rcases h with h | h
    · cases hw : d.whereClause with
      | none => simp [hw] at h
      | some w =>
        simp only [hw,partsOfWhere,List.mem_cons,List.not_mem_nil,or_false] at h
        have glue (v : String) :
            ")\n    " ++ v = ")" ++ ("\n    " ++ v) := by
          rw [← String.append_assoc]
          rfl
        rcases h with h | h | h | h <;> subst p <;>
          simp [Stmt.spell,implWherePrefix,hw,whereText,whereCallee,argLead,argText,
            rightBody,String.append_assoc,glue]
    · cases ho : d.output with
      | none => simp [ho] at h
      | some o =>
        simp only [ho,partsOfOutput,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h <;> subst p <;>
          simp [Stmt.spell,implOutPrefix,ho,outputText,rightBody,String.append_assoc]
  | enum _ _ => simp [parts] at h
  | recursive _ => simp [parts] at h
  | call _ => simp [parts] at h

structure Mark where
  owner : Nat
  ownerKind : Owner
  ownerSpan : Span
  site : Site
  node : Node
  parent : Node
  enclosure : Span
  span : Span
  token : String
  deriving DecidableEq, Repr

def markOf (i : Nat) (r : Located Stmt) (p : Part) : Mark :=
  ⟨i,p.ownerKind,r.span,p.site,p.site.node,p.site.directParent,
    (p.enclosure.map fun (a,b) => spanAt r.span a b).getD r.span,
    spanAt r.span p.lead p.token,p.token⟩

def SourceOrigin (f : File) (m : Mark) : Prop :=
  ∃ row part, f.rows[m.owner]? = some row ∧ part ∈ parts row.value ∧
    m = markOf m.owner row part

def ExactOrigin (f : File) (m : Mark) : Prop :=
  SourceOrigin f m ∧ readBytes f.text m.span = m.token.toByteArray

theorem source_origin_reads_original_bytes {f : File} {m : Mark}
    (sc : SyntaxScope f) (origin : SourceOrigin f m) :
    readBytes f.text m.span = m.token.toByteArray := by
  obtain ⟨row,part,loc,mem,eq⟩ := origin
  have h := part_splits_row row.value part mem
  obtain ⟨l,r,hh,hst,_⟩ := scope_factors_original_row sc loc
  have full : f.text = ((l ++ part.lead) ++ part.token) ++ (part.rest ++ r) := by
    simpa only [h,String.append_assoc] using hh
  have pre : (l ++ part.lead).utf8ByteSize = row.span.startByte + part.lead.utf8ByteSize := by
    simp only [String.utf8ByteSize_append,hst]
  rw [eq]
  dsimp only [markOf,readBytes,spanAt]
  rw [full, ← pre]
  exact extract_token (l ++ part.lead) part.token (part.rest ++ r)

def checkOrigin (f : File) (m : Mark) : Bool :=
  match f.rows[m.owner]? with
  | none => false
  | some r => (parts r.value).any (fun p => decide (m = markOf m.owner r p)) &&
      decide (readBytes f.text m.span = m.token.toByteArray)

theorem check_origin_iff_exact (f : File) (m : Mark) :
    checkOrigin f m = true ↔ ExactOrigin f m := by
  unfold checkOrigin ExactOrigin SourceOrigin
  cases h : f.rows[m.owner]? with
  | none => simp
  | some r =>
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq, List.any_eq_true, Option.some.injEq]
    constructor
    · rintro ⟨⟨p,mem,eq⟩,bytes⟩
      exact ⟨⟨r,p,rfl,mem,eq⟩,bytes⟩
    · rintro ⟨⟨row,p,rfl,mem,eq⟩,bytes⟩
      exact ⟨⟨p,mem,eq⟩,bytes⟩

theorem check_origin_iff_source_when_scoped {f : File} {m : Mark}
    (sc : SyntaxScope f) : checkOrigin f m = true ↔ SourceOrigin f m := by
  rw [check_origin_iff_exact]
  exact ⟨And.left,fun h => ⟨h,source_origin_reads_original_bytes sc h⟩⟩

def emitOrigins (f : File) : List Mark :=
  f.rows.zipIdx.flatMap fun (r,i) => (parts r.value).map (markOf i r)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1
