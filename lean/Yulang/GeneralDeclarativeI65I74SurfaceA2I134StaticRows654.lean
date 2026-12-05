import Yulang.GeneralDeclarativeI65I74SurfaceA2I134OriginalWhereTransport653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

def decodeOwnMethod (line : String) : Option (String × Body) := do
  let (n,v) ← splitFirst (← unframe line "    our x." "") " y = "
  let name ← ident n
  let body ← parseBody v
  if line = "    our x." ++ name ++ " y = " ++ body.emit then some (name,body) else none

def decodeHelper (line : String) : Option (String × Body) := do
  let (n,v) ← splitFirst (← unframe line "    my " "") " = "
  let name ← ident n
  let body ← parseBody v
  if line = "    my " ++ name ++ " = " ++ body.emit then some (name,body) else none

def originalName (b : Block) (pre name : String) : NameWindow :=
  ⟨name,tokenSite b pre name⟩

@[simp] theorem original_name_name (b : Block) (pre n : String) :
    (originalName b pre n).name = n := rfl

/-- Helpers are read in place, neither counted as implementing the
role nor discarded before the source offsets are computed. -/
def readRowOwn (f : OriginalFile) (b : Block) : String → List String → Option (List NameWindow)
  | _,[] => some []
  | pre,line::tail => do
    if line.startsWith "    our " then
      let (name,_) ← decodeOwnMethod line
      let n := originalName b (pre ++ "    our x.") name
      if sliceWritten f n.site n.name then
        return n :: (← readRowOwn f b (pre ++ line ++ "\n") tail)
      else none
    else
      let _ ← decodeHelper line
      readRowOwn f b (pre ++ line ++ "\n") tail

inductive RowOwnWritten (f : OriginalFile) (b : Block) :
    String → List String → List NameWindow → Prop where
  | nil (pre : String) : RowOwnWritten f b pre [] []
  | own {pre line tail name body rest} : line.startsWith "    our " = true →
      decodeOwnMethod line = some (name,body) →
      sliceWritten f (originalName b (pre ++ "    our x.") name).site name →
      RowOwnWritten f b (pre ++ line ++ "\n") tail rest →
      RowOwnWritten f b pre (line::tail) (originalName b (pre ++ "    our x.") name :: rest)
  | helper {pre line tail name body rest} : line.startsWith "    our " = false →
      decodeHelper line = some (name,body) →
      RowOwnWritten f b (pre ++ line ++ "\n") tail rest →
      RowOwnWritten f b pre (line::tail) rest

theorem row_own_exact (f : OriginalFile) (b : Block) (pre : String)
    (lines : List String) (names : List NameWindow) :
    readRowOwn f b pre lines = some names ↔ RowOwnWritten f b pre lines names := by
  constructor
  · intro got
    induction lines generalizing pre names with
    | nil =>
      cases Option.some.inj got
      exact .nil _
    | cons line tail ih =>
      unfold readRowOwn at got
      cases tag : line.startsWith "    our " with
      | true =>
        simp only [tag,ite_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at got
        obtain ⟨⟨name,body⟩,read,rest⟩ := got
        split at rest
        · rename_i bytes
          obtain ⟨xs,readTail,same⟩ := Option.bind_eq_some_iff.mp rest
          cases Option.some.inj same
          exact .own tag read bytes (ih _ _ readTail)
        · contradiction
      | false =>
        simp only [tag,Bool.false_eq_true,ite_false,Option.bind_eq_bind,Option.bind_eq_some_iff] at got
        obtain ⟨⟨name,body⟩,read,rest⟩ := got
        exact .helper tag read (ih _ _ rest)
  · intro source
    induction source with
    | nil => rfl
    | own tag lex bytes _ ih => simp [readRowOwn,tag,lex,bytes,ih]
    | helper tag lex _ ih => simp [readRowOwn,tag,lex,ih]

def wherePrefix (ls : List String) : List String :=
  ls.takeWhile (·.startsWith "    where ")

def outputPrefix (ls : List String) : List String :=
  (ls.drop (wherePrefix ls).length).takeWhile (·.startsWith "    type ")

def memberLines (ls : List String) : List String :=
  ls.drop ((wherePrefix ls).length+(outputPrefix ls).length)

def memberPrefix (hd : String) (ls : List String) : String :=
  String.intercalate "\n" (hd :: wherePrefix ls ++ outputPrefix ls) ++ "\n"

def rowPrefixLex (ls : List String) : Bool :=
  (wherePrefix ls).all (fun t => (parseWhereTrial t).any (fun w => w.emit == t)) &&
  (outputPrefix ls).all (fun t => (parseOut t).any (fun v => outLine v == t))

def rowImplRoleName (b : Block) (h : HeadRead) : NameWindow :=
  originalName b (h.head.visibility.text ++ "impl ") h.head.role

/-- Static scanning does not require a legal value/row capture assignment
or that the callback and selected method successfully elaborate. -/
def readRowImplMethods (f : OriginalFile) (b : Block) : Option ImplMethods := do
  let h ← readHead f b
  let hd::ls := splitAll b.text "\n" | none
  let role := rowImplRoleName b h
  if rowPrefixLex ls && checkToken f role.site role.name then
    return ⟨role,2,← readRowOwn f b (memberPrefix hd ls) (memberLines ls)⟩
  else none

def RowPrefixWritten (ls : List String) : Prop :=
  (∀ t ∈ wherePrefix ls, ∃ w, parseWhereTrial t = some w ∧ w.emit = t) ∧
  (∀ t ∈ outputPrefix ls, ∃ v, parseOut t = some v ∧ outLine v = t)

theorem option_canonical_any (read : Option α) (emit : α → String) (t : String) :
    read.any (fun a => emit a == t) = true ↔ ∃ a, read = some a ∧ emit a = t := by
  cases read <;> simp

theorem row_prefix_exact (lines : List String) :
    rowPrefixLex lines = true ↔ RowPrefixWritten lines := by
  simp only [rowPrefixLex,RowPrefixWritten,Bool.and_eq_true,List.all_eq_true,option_canonical_any]

def RowImplMethodsWritten (f : OriginalFile) (b : Block) (i : ImplMethods) : Prop :=
  ∃ h hd ls, HeadWritten f b h ∧ splitAll b.text "\n" = hd::ls ∧ RowPrefixWritten ls ∧
    sliceWritten f (rowImplRoleName b h).site (rowImplRoleName b h).name ∧
    i.role = rowImplRoleName b h ∧ i.arity = 2 ∧
    RowOwnWritten f b (memberPrefix hd ls) (memberLines ls) i.own

theorem row_impl_methods_exact (f : OriginalFile) (b : Block) (i : ImplMethods) :
    readRowImplMethods f b = some i ↔ RowImplMethodsWritten f b i := by
  constructor
  · intro got
    unfold readRowImplMethods at got
    obtain ⟨h,read,after⟩ := Option.bind_eq_some_iff.mp got
    split at after
    next hd ls contents =>
      dsimp only at after
      split at after
      · rename_i ok
        obtain ⟨own,rows,same⟩ := Option.bind_eq_some_iff.mp after
        cases Option.some.inj same
        exact ⟨h,hd,ls,(head_exact _ _ _).mp read,contents,
          (row_prefix_exact _).mp (Bool.and_eq_true_iff.mp ok).1,
          (check_token_exact _ _ _).mp (Bool.and_eq_true_iff.mp ok).2,
          rfl,rfl,(row_own_exact _ _ _ _ _).mp rows⟩
      · contradiction
    next => contradiction
  · rintro ⟨h,hd,ls,head,contents,preGood,role,rName,arity,own⟩
    have read := (head_exact _ _ _).mpr head
    have ok := (row_prefix_exact _).mpr preGood
    have roleOK := (check_token_exact _ _ _).mpr role
    have row := (row_own_exact _ _ _ _ _).mpr own
    have eta : (⟨rowImplRoleName b h,2,i.own⟩ : ImplMethods) = i := by cases i; simp_all
    simp [readRowImplMethods,read,contents,ok,roleOK,row,eta]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
