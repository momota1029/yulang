import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileBody596
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileRust596
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileSound596
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Actual595

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located Head Operand)
open SurfaceA2Goal594.Actual (rows seedCall keepCall seedImpl positive wrongAzure)

def longCall : Call := {keepCall with operand := .recCall "loop" 123456789}
def sourceExtra : File :=
  fileOf ((rows (.outVar "r") (.outVar "r") longCall).map fun s =>
    match s with
    | .impl d => .impl (if d == seedImpl then {d with body := "雪🙂 :: where(out = azure) --"} else d)
    | _ => s)

def probes : List (String × File) := Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Actual.fixtures ++ [("new-whole-file.yu",sourceExtra)]

def exactFile (f : File) (g : File) : Bool := f.text == g.text && f.rows == g.rows

def verifierRoundtrip (e : String × File) : Bool :=
  (decodeOriginalAssociatedFile e.2.text.toByteArray).any (exactFile e.2)

def rootKind : Stmt → String
  | .enum .. => "enum"
  | .role _ => "role"
  | .impl _ => "impl"
  | .recursive _ => "recursive"
  | .call _ => "call"

def headAtoms : Head → List String
  | .named n => [n]
  | .list x => ["list","'" ++ x]

def operandAtoms : Operand → List String
  | .variant n t => [n,t]
  | .recCall n a => [n,toString a]

def stmtAtoms : Stmt → List String
  | .enum n t => [n,t]
  | .role d => [d.name,"'" ++ d.binder] ++ d.out.toList ++ [d.receiver,d.method,"str"]
  | .impl d => [d.role] ++ headAtoms d.head ++
      (d.whereClause.toList.flatMap fun w => ["'" ++ w.inputBinder,w.role,w.outName,w.expected.spell]) ++
      (d.output.toList.flatMap fun o => [o.name,o.rhs.spell]) ++
      [d.receiver,d.method,d.arg] ++ (if d.body = "" then [] else [d.body])
  | .recursive d => [d.name,d.param,"int",d.field,d.callee,d.arg]
  | .call d => [d.binding] ++ operandAtoms d.operand ++ [d.method]

def summarizeRow (name : String) (r : Located Stmt) (i : Nat) : RustRow :=
  ⟨name,i,rootKind r.value,r.span,r.span,stmtAtoms r.value⟩

def decodedTape (name : String) (bs : ByteArray) : Option (List RustRow) :=
  (decodeOriginalAssociatedFile bs).map fun f => f.rows.zipIdx.map fun (r,i) => summarizeRow name r i

def rustRowsFor (name : String) : List RustRow := rustRows.filter (·.file == name)

def fileEqualText (input : ByteArray) (expected : File) : Prop :=
  (decodeOriginalAssociatedFile input).map (fun f => (f.text,f.rows)) =
    some (expected.text,expected.rows)

instance (x : ByteArray) (y : File) : Decidable (fileEqualText x y) := by
  unfold fileEqualText
  infer_instance


def deniedVariants : List String :=
  [positive.text ++ "\n",
   positive.text ++ "ignored",
   positive.text.dropEnd 1 |>.toString,
   positive.text.replace "enum seed = one\n\n" "enum seed = one\n",
   positive.text.replace "our x.label: () -> str" "our x.label: (int) -> str",
   positive.text.replace "where 'a: Label(out = 'r)" "where 'a: Label(out = 'r, extra = rose)",
   positive.text.replace "type out = 'r" "type out = 'z",
   positive.text.replace "where 'a: Label(out = 'r)" "where 'q: Label(out = 'r)",
   positive.text.replace "[seed::one].label" "[ghost::one].label",
   positive.text.replace "type out = 'r" "type out =  'r",
   sourceExtra.text.replace "123456789" "0123456789",
   positive.text.replace "role Label" "role  Label"]


def interpolatedReference : File :=
  fileOf ((rows (.outVar "r") (.outVar "r") seedCall).map fun s =>
    match s with
    | .impl d => .impl (if d == seedImpl then {d with body := "prefix %{u} suffix"} else d)
    | _ => s)

def lexicalBodyByOwner (f : File) (i : Nat) : Option String := do
  let row ← f.rows[i]?
  match row.value with
  | .impl d => some d.body
  | _ => none


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596
