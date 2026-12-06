import ArgSite669

namespace Dots.I137.C669
open Dots.I137.C668 Dots.I137.C667.Mask Dots.I137.C667.Quotes Dots.I137.C666.DocJudge

def stripHorizontal (s : Bytes) : Bytes :=
  (((s.dropWhile horizontalByte).reverse).dropWhile horizontalByte).reverse

def TrimWritten (s inner : Bytes) : Prop :=
  ∃ h r t, Gap s h r ∧ Gap r.reverse t inner.reverse

theorem trim_exact (s inner : Bytes) :
    stripHorizontal s = inner ↔ TrimWritten s inner := by
  constructor
  · intro h
    have e := congrArg List.reverse h
    simp [stripHorizontal] at e
    exact ⟨_,_,_,(gap_exact _ _ _).mp ⟨rfl,rfl⟩,(gap_exact _ _ _).mp ⟨rfl,e⟩⟩
  · rintro ⟨h,r,t,front,last⟩
    simp [stripHorizontal,((gap_exact _ _ _).mpr front).2,((gap_exact _ _ _).mpr last).2]

def oneString (data : Bytes) : Option Bytes := do
  let text ← String.fromUTF8? data.toByteArray
  if text.toByteArray.data.toList ≠ data then none else
  let p ← fromOpener text.toList
  if p.kind == .closed && (encode p.rest).all horizontalByte &&
     quoteRun text.toList ≤ 2 then some (encode p.owned) else none

def StringWritten (data out : Bytes) : Prop :=
  ∃ text p, String.fromUTF8? data.toByteArray = some text ∧
    text.toByteArray.data.toList = data ∧ fromOpener text.toList = some p ∧
    p.kind = .closed ∧ horizontalOnly (encode p.rest) ∧ quoteRun text.toList ≤ 2 ∧
    out = encode p.owned

theorem one_string_exact (data out : Bytes) :
    oneString data = some out ↔ StringWritten data out := by
  constructor
  · intro h
    unfold oneString at h
    obtain ⟨text,d,rest⟩ := Option.bind_eq_some_iff.mp h
    by_cases s : text.toByteArray.data.toList = data
    · have eq : (fromOpener text.toList).bind (fun p =>
          if p.kind == .closed && (encode p.rest).all horizontalByte && quoteRun text.toList ≤ 2
          then some (encode p.owned) else none) = some out := by simpa [s] using rest
      obtain ⟨p,f,after⟩ := Option.bind_eq_some_iff.mp eq
      split at after
      · rename_i yes
        simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at yes
        exact ⟨text,p,d,s,f,yes.1.1,yes.1.2,yes.2,(Option.some.inj after).symm⟩
      · contradiction
    · simp [s] at rest
  · rintro ⟨text,p,d,s,f,c,h,w,rfl⟩
    simpa [oneString,d,s,f,c,w,horizontalOnly] using h

theorem string_uses_first_native_bytes (data out : Bytes) (h : oneString data = some out) :
    data.take out.length = out := by
  obtain ⟨text,p,_,same,f,_,_,_,rfl⟩ := (one_string_exact _ _).mp h
  have sliced := (from_opener_exact_native_ranges text p f).1
  rw [← encode_width] at sliced
  exact same ▸ sliced

structure Lambda where
  binder : Bytes
  literal : Bytes
  deriving DecidableEq, Repr

def lambdaHead (s : Bytes) : Option (Bytes × Bytes) :=
  match s.dropWhile horizontalByte with
  | 92::rest =>
    (readWord (rest.dropWhile horizontalByte)).bind (fun (w,t) =>
      match t.dropWhile horizontalByte with
      | 45::62::body => some (w,body.dropWhile horizontalByte)
      | _ => none)
  | _ => none

def readLambda (s : Bytes) : Option Lambda := do
  let (w,body) ← lambdaHead s
  let literal ← oneString body
  return ⟨w,literal⟩

def LambdaWritten (s : Bytes) (k : Lambda) : Prop :=
  ∃ pre rest g t tail ah h ends literalBytes, Gap s pre (92::rest) ∧ Gap rest g t ∧
    WordPrefix t k.binder tail ∧ Gap tail ah (45::62::ends) ∧ Gap ends h literalBytes ∧
    StringWritten literalBytes k.literal


def LambdaHeadWritten (s w text : Bytes) : Prop :=
  ∃ pre rest g t tail ah h ends, Gap s pre (92::rest) ∧ Gap rest g t ∧
    WordPrefix t w tail ∧ Gap tail ah (45::62::ends) ∧ Gap ends h text

theorem lambda_head_exact (s w t : Bytes) :
    lambdaHead s = some (w,t) ↔ LambdaHeadWritten s w t := by
  constructor
  · intro h
    unfold lambdaHead at h
    split at h
    · rename_i x rest slash
      obtain ⟨⟨name,tail⟩,word,after⟩ := Option.bind_eq_some_iff.mp h
      change (match tail.dropWhile horizontalByte with
        | 45::62::body => some (name,body.dropWhile horizontalByte)
        | _ => none) = some (w,t) at after
      split at after
      · rename_i ends arrow
        cases after
        exact ⟨_,rest,_,_,tail,_,_,ends,(gap_exact _ _ _).mp ⟨rfl,slash⟩,
          (gap_exact _ _ _).mp ⟨rfl,rfl⟩,(word_prefix_exact _ _ _).mp word,
          (gap_exact _ _ _).mp ⟨rfl,arrow⟩,(gap_exact _ _ _).mp ⟨rfl,rfl⟩⟩
      · contradiction
    · contradiction
  · rintro ⟨pre,rest,g,inner,tail,ah,h,ends,b,c,word,a,body⟩
    simp [lambdaHead,((gap_exact _ _ _).mpr b).2,((gap_exact _ _ _).mpr c).2,
      (word_prefix_exact _ _ _).mpr word,((gap_exact _ _ _).mpr a).2,((gap_exact _ _ _).mpr body).2]

theorem lambda_exact (s : Bytes) (k : Lambda) :
    readLambda s = some k ↔ LambdaWritten s k := by
  constructor
  · intro obs
    unfold readLambda at obs
    obtain ⟨⟨w,t⟩,head,q⟩ := Option.bind_eq_some_iff.mp obs
    obtain ⟨l,lex,end'⟩ := Option.bind_eq_some_iff.mp q
    cases end'
    obtain ⟨pre,rest,g,i,tail,ah,h,ends,slash,inside,word,arrow,body⟩ :=
      (lambda_head_exact _ _ _).mp head
    exact ⟨pre,rest,g,i,tail,ah,h,ends,t,slash,inside,word,arrow,body,(one_string_exact _ _).mp lex⟩
  · cases k with
    | mk w l =>
      rintro ⟨pre,rest,g,i,tail,ah,h,ends,t,slash,inside,word,arrow,body,lit⟩
      have head := (lambda_head_exact s w t).mpr ⟨pre,rest,g,i,tail,ah,h,ends,slash,inside,word,arrow,body⟩
      have lex := (one_string_exact _ _).mpr lit
      simp [readLambda,head,lex]

def recordPieces (s : Bytes) : Option (Bytes × Bytes) := do
  let data ← unwrap 123 125 (stripHorizontal s)
  let (label,after) ← readWord (data.dropWhile horizontalByte)
  match after.dropWhile horizontalByte with
  | 58::rhs => some (label,rhs)
  | _ => none

def PiecesWritten (s label rhs : Bytes) : Prop :=
  ∃ data pre inner after gap, TrimWritten s (123::(data++[125])) ∧
    Gap data pre inner ∧ WordPrefix inner label after ∧ Gap after gap (58::rhs)

theorem record_pieces_exact (s label rhs : Bytes) :
    recordPieces s = some (label,rhs) ↔ PiecesWritten s label rhs := by
  constructor
  · intro h
    unfold recordPieces at h
    obtain ⟨data,envelope,r⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨l,tail⟩,w,after⟩ := Option.bind_eq_some_iff.mp r
    change (match tail.dropWhile horizontalByte with
      | 58::r => some (l,r)
      | _ => none) = some (label,rhs) at after
    split at after
    · rename_i x rs sep
      have e := Option.some.inj after
      cases e
      exact ⟨data,_,_,tail,_,(trim_exact _ _).mp ((unwrap_exact _ _ _ _).mp envelope),
        (gap_exact _ _ _).mp ⟨rfl,rfl⟩,(word_prefix_exact _ _ _).mp w,
        (gap_exact _ _ _).mp ⟨rfl,sep⟩⟩
    · contradiction
  · rintro ⟨data,pre,i,tail,g,tr,begin,w,colon⟩
    have brace := (unwrap_exact 123 125 (stripHorizontal s) data).mpr ((trim_exact _ _).mpr tr)
    simp [recordPieces,brace,((gap_exact _ _ _).mpr begin).2,
      (word_prefix_exact _ _ _).mpr w,((gap_exact _ _ _).mpr colon).2]

structure LambdaField where
  label : Bytes
  init : Lambda
  deriving DecidableEq, Repr

def readLambdaField (s : Bytes) : Option LambdaField := do
  let interior ← unwrap 40 41 s
  let (label,rhs) ← recordPieces interior
  let init ← readLambda rhs
  return ⟨label,init⟩

def LambdaFieldWritten (s : Bytes) (k : LambdaField) : Prop :=
  ∃ interior rhs, s = 40::(interior++[41]) ∧ PiecesWritten interior k.label rhs ∧ LambdaWritten rhs k.init

theorem lambda_field_exact (s : Bytes) (k : LambdaField) :
    readLambdaField s = some k ↔ LambdaFieldWritten s k := by
  constructor
  · intro h
    unfold readLambdaField at h
    obtain ⟨i,en,b⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨l,r⟩,p,q⟩ := Option.bind_eq_some_iff.mp b
    obtain ⟨a,e,t⟩ := Option.bind_eq_some_iff.mp q
    cases t
    exact ⟨i,r,(unwrap_exact _ _ _ _).mp en,(record_pieces_exact _ _ _).mp p,(lambda_exact _ _).mp e⟩
  · cases k with
    | mk l a =>
      rintro ⟨i,r,source,p,q⟩
      have en := (unwrap_exact 40 41 s i).mpr source
      have body := (record_pieces_exact _ _ _).mpr p
      have read := (lambda_exact _ _).mpr q
      simp [readLambdaField,en,body,read]

structure Nominal where
  root : Bytes
  label : Bytes
  value : TinyExpr
  deriving DecidableEq, Repr

def readNominal (s : Bytes) : Option Nominal := do
  let interior ← unwrap 40 41 s
  let (root,tail) ← readWord (interior.dropWhile horizontalByte)
  if (tail.takeWhile horizontalByte).isEmpty then none else
  let (label,rhs) ← recordPieces tail
  let value ← readExpr rhs
  return ⟨root,label,value⟩

def NominalWritten (s : Bytes) (k : Nominal) : Prop :=
  ∃ interior pre core tail gap after rhs, s = 40::(interior++[41]) ∧
    Gap interior pre core ∧ WordPrefix core k.root tail ∧ Gap tail gap after ∧
    gap ≠ [] ∧ PiecesWritten tail k.label rhs ∧ ExprWritten rhs k.value

theorem nominal_exact (s : Bytes) (k : Nominal) :
    readNominal s = some k ↔ NominalWritten s k := by
  constructor
  · intro h
    unfold readNominal at h
    obtain ⟨i,en,p⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨root,tail⟩,w,rest⟩ := Option.bind_eq_some_iff.mp p
    change (if (tail.takeWhile horizontalByte).isEmpty then none else do
      let (l,r) ← recordPieces tail
      let e ← readExpr r
      return ⟨root,l,e⟩) = some k at rest
    split at rest
    · contradiction
    · rename_i notEmpty
      obtain ⟨⟨label,rhs⟩,read,after⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨e,q,done⟩ := Option.bind_eq_some_iff.mp after
      cases done
      have ne : tail.takeWhile horizontalByte ≠ [] := by
        intro z
        simp [z] at notEmpty
      exact ⟨i,_,_,tail,_,_,rhs,(unwrap_exact _ _ _ _).mp en,
        (gap_exact _ _ _).mp ⟨rfl,rfl⟩,(word_prefix_exact _ _ _).mp w,
        (gap_exact _ _ _).mp ⟨rfl,rfl⟩,ne,(record_pieces_exact _ _ _).mp read,(expr_exact _ _).mp q⟩
  · cases k with
    | mk root label e =>
      rintro ⟨i,pre,core,tail,gap,after,rhs,source,begin,w,spaces,non,p,q⟩
      have en := (unwrap_exact 40 41 s i).mpr source
      have e' := ((gap_exact _ _ _).mpr spaces).1
      have body := (record_pieces_exact _ _ _).mpr p
      have read := (expr_exact _ _).mpr q
      simp [readNominal,en,((gap_exact _ _ _).mpr begin).2,
        (word_prefix_exact _ _ _).mpr w,e',non,body,read]

#print axioms trim_exact
#print axioms one_string_exact
#print axioms string_uses_first_native_bytes
#print axioms lambda_head_exact
#print axioms lambda_exact
#print axioms record_pieces_exact
#print axioms lambda_field_exact
#print axioms nominal_exact

end Dots.I137.C669
