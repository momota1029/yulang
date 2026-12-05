import Yulang.GeneralDeclarativeI65I74SurfaceA2I136Proof651

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

/-- The declared row binder is used once, at positive polarity. This grammar
does not read field-local variables as parameters or annotations as effects. -/
def declarationText (nominal binder field : String) : String :=
  "struct " ++ nominal ++ " '" ++ binder ++ " { " ++ field ++
    ": () -> ['" ++ binder ++ "] bool }"

def actText (family operation : String) : String :=
  "act " ++ family ++ ":\n    our " ++ operation ++ ": () -> bool"

def callbackText (callback body : String) : String :=
  "my " ++ callback ++ " () = " ++ body

def constructionText (argument nominal field callback : String) : String :=
  "my " ++ argument ++ " = " ++ nominal ++ " { " ++ field ++ ": " ++ callback ++ " }"

inductive BodyRow where
  | pure
  | operation (family operation : String)
  deriving DecidableEq, Repr

def BodyRow.text : BodyRow → String
  | .pure => "true"
  | .operation f o => f ++ "::" ++ o ++ "()"

def BodyRow.lower : BodyRow → List String
  | .pure => []
  | .operation f _ => [f]

def readDeclaration (s : String) : Option (String × String × String) := do
  let (h,f) ← splitFirst (← unframe s "struct " " }") " { "
  let (n,b) ← split2 h " '"
  let (k,rt) ← splitFirst f ": () -> ['"
  let b' ← unframe rt "" "] bool"
  let n ← ident n
  let b ← ident b
  let k ← ident k
  if b = b' ∧ s = declarationText n b k then some (n,b,k) else none

def readAct (s : String) : Option (String × String) := do
  let (f,o) ← splitFirst (← unframe s "act " ": () -> bool") ":\n    our "
  let f ← ident f
  let o ← ident o
  if s == actText f o then some (f,o) else none

def readBodyRow (s : String) : Option BodyRow := do
  if s == "true" then return .pure
  let (f,o) ← split2 (← unframe s "" "()") "::"
  let body := BodyRow.operation (← ident f) (← ident o)
  if s == body.text then some body else none

def readCallback (s : String) : Option (String × BodyRow) := do
  let (c,t) ← splitFirst (← unframe s "my " "") " () = "
  let c ← ident c
  let b ← readBodyRow t
  if s == callbackText c b.text then some (c,b) else none

def readConstruction (s : String) : Option (String × String × String × String) := do
  let (a,t) ← splitFirst (← unframe s "my " " }") " = "
  let (n,t) ← splitFirst t " { "
  let (f,c) ← split2 t ": "
  let a ← ident a
  let n ← ident n
  let f ← ident f
  let c ← ident c
  if s == constructionText a n f c then some (a,n,f,c) else none

def callPrefix (binding receiver method : String) : String :=
  "my " ++ binding ++ " = (" ++ receiver ++ ")." ++ method ++ " ("

structure RowCall where
  binding : String
  receiver : WrittenArg
  method : String
  argument : String
  deriving DecidableEq, Repr

def RowCall.prefix (c : RowCall) : String :=
  callPrefix c.binding c.receiver.emit c.method

def RowCall.text (c : RowCall) : String := c.prefix ++ c.argument ++ ")"

def readCall (s : String) : Option RowCall := do
  let (b,t) ← splitFirst (← unframe s "my " ")") " = ("
  let (r,t) ← splitFirst t ")."
  let (m,a) ← splitFirst t " ("
  let c : RowCall := ⟨← ident b, ← parseArg r, ← ident m, ← ident a⟩
  if s == c.text then some c else none

inductive Visibility where
  | privateChild | band | publicChild
  deriving DecidableEq, Repr

def Visibility.text : Visibility → String
  | .privateChild => "my "
  | .band => "our "
  | .publicChild => "pub "

def Visibility.visible : Visibility → Bool
  | .privateChild => false
  | _ => true

def readVisibility (s : String) : Option (Visibility × String) :=
  if s.startsWith "my " then (unframe s "my " "").map (⟨.privateChild, ·⟩)
  else if s.startsWith "our " then (unframe s "our " "").map (⟨.band, ·⟩)
  else (unframe s "pub " "").map (⟨.publicChild, ·⟩)

structure RowHead where
  visibility : Visibility
  role : String
  first : Pat
  nominal : String
  binder : String
  deriving DecidableEq, Repr

def RowHead.prefix (h : RowHead) : String :=
  h.visibility.text ++ "impl " ++ h.role ++ " " ++ h.first.emit ++
    " (" ++ h.nominal ++ " '"

def RowHead.text (h : RowHead) : String := h.prefix ++ h.binder ++ "):"

/-- The new head side is a single nominal application. The first side keeps
the existing pattern reader; the method body is not reinterpreted here. -/
def readRowHead (s : String) : Option RowHead := do
  let (v,t) ← readVisibility s
  let (r,t) ← splitFirst (← unframe t "impl " "):") " "
  let (p,t) ← splitFirst t ") ("
  let (n,b) ← split2 t " '"
  let h : RowHead := ⟨v, ← ident r, ← readFirstFieldTrial (p ++ ")"), ← ident n, ← ident b⟩
  if s == h.text then some h else none

def tokenSite (b : Block) (before token : String) : FileSite :=
  let lo := b.origin.lo + before.utf8ByteSize
  ⟨b.origin.path,b.origin.row,lo,lo + token.utf8ByteSize⟩

def checkToken (f : OriginalFile) (site : FileSite) (token : String) : Bool :=
  decide (site.path = f.path ∧ site.lo < site.hi ∧ site.hi ≤ f.bytes.size ∧
    f.bytes.extract site.lo site.hi = token.toUTF8)

theorem check_token_exact (f : OriginalFile) (site : FileSite) (token : String) :
    checkToken f site token = true ↔
      site.path = f.path ∧ site.lo < site.hi ∧ site.hi ≤ f.bytes.size ∧
        f.bytes.extract site.lo site.hi = token.toUTF8 := by
  simp [checkToken]

/-- Unique among the blocks actually read, never unique among fits. -/
def unique (xs : List α) : Option α :=
  match xs with
  | [x] => some x
  | _ => none

theorem unique_exact (xs : List α) (x : α) : unique xs = some x ↔ xs = [x] := by
  cases xs with
  | nil => simp [unique]
  | cons y ys => cases ys <;> simp [unique]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
