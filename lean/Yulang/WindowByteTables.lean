import Yulang.WindowByteAssurance

/-!
# A finite control table shared with Rust

The operands are opaque to the table. The caller retains the original
operands, in the order of the constructors in `ArrowByteCode` and
`WindowByteData`. A table row specifies which elementary update to
perform on them. In particular, the same call rows cover application
during evaluation and calls made by an external responder.

`Book` gives each input and output a checked eight-bit discriminant.
`source` prints the exact vectors interpreted below. As elsewhere, Rust
printing, compilation and representation of primitive data are trusted.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Control

variable {α β : Type}

structure Book (α : Type) where
  ord : α → Nat
  entries : Array (α × String)
  covers : ∀ x, entries[ord x]?.map Prod.fst = some x
  numbered : ∀ i : Fin entries.size, ord entries[i].1 = i.val
  fits : entries.size ≤ 256

def Book.encode (b : Book α) (a : α) : UInt8 := UInt8.ofNat (b.ord a)
def Book.decode (b : Book α) (x : UInt8) : Option α := b.entries[x.toNat]?.map Prod.fst

theorem Book.exact (b : Book α) (a : α) : (b.encode a).toNat = b.ord a := by
  obtain ⟨_,hit,_⟩ := Option.map_eq_some_iff.mp (b.covers a)
  have h := (Array.getElem?_eq_some_iff.mp hit).choose
  have bound : b.ord a < 256 := Nat.lt_of_lt_of_le h b.fits
  simp [encode,Nat.mod_eq_of_lt bound]

theorem Book.decode_encode (b : Book α) (a : α) : b.decode (b.encode a) = some a := by
  rw [decode,b.exact,b.covers]

theorem Book.encode_decode (b : Book α) (x : UInt8) (a : α) :
    b.decode x = some a ↔ b.encode a = x := by
  constructor
  · intro h
    obtain ⟨p,hit,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
    unfold encode
    exact (congrArg UInt8.ofNat (b.numbered ⟨x.toNat,lt⟩)).trans UInt8.ofNat_toNat
  · rintro rfl
    exact b.decode_encode a

theorem Book.reject_iff (b : Book α) (x : UInt8) :
    b.decode x = none ↔ b.entries.size ≤ x.toNat := by
  simp [decode]

def boolean : Book Bool where
  ord := Bool.toNat
  entries := #[(false, "false"), (true, "true")]
  covers := by intro x; cases x <;> rfl
  numbered := by decide +kernel
  fits := by decide

inductive TermTag where
  | Var | Lit | Lam | App | LetE | Branch | Pair | Fst | Snd | EmptyRecord | Record | Field
  | Variant | Request | Boundary | Handler

def TermTag.book : Book TermTag :=
  { ord := TermTag.ctorIdx
    entries := #[
      (.Var, "Var"), (.Lit, "Lit"), (.Lam, "Lam"), (.App, "App"), (.LetE, "LetE"),
      (.Branch, "Branch"), (.Pair, "Pair"), (.Fst, "Fst"), (.Snd, "Snd"),
      (.EmptyRecord, "EmptyRecord"), (.Record, "Record"), (.Field, "Field"), (.Variant, "Variant"),
      (.Request, "Request"), (.Boundary, "Boundary"), (.Handler, "Handler")]
    covers := by intro x; cases x <;> rfl
    numbered := by decide +kernel
    fits := by decide }

inductive WorkTag where
  | Value | Ask | Eval | Code | Fix | Frame | Seal | Stuck | Abort

def WorkTag.book : Book WorkTag :=
  { ord := WorkTag.ctorIdx
    entries := #[
      (.Value, "Value"), (.Ask, "Ask"), (.Eval, "Eval"), (.Code, "Code"), (.Fix, "Fix"),
      (.Frame, "Frame"), (.Seal, "Seal"), (.Stuck, "Stuck"), (.Abort, "Abort")]
    covers := by intro x; cases x <;> rfl
    numbered := by decide +kernel
    fits := by decide }

inductive ItemTag where
  | Leaf | Pair | EmptyRecord | Record | Variant | Closure | Resume | External | Abort

def ItemTag.book : Book ItemTag :=
  { ord := ItemTag.ctorIdx
    entries := #[
      (.Leaf, "Leaf"), (.Pair, "Pair"), (.EmptyRecord, "EmptyRecord"), (.Record, "Record"),
      (.Variant, "Variant"), (.Closure, "Closure"), (.Resume, "Resume"), (.External, "External"),
      (.Abort, "Abort")]
    covers := by intro x; cases x <;> rfl
    numbered := by decide +kernel
    fits := by decide }

inductive PlainTag where
  | Group | Apply | LetE | Branch | Left | Right | Fst | Snd | First | Rest | Field | Variant
  | Emit | Resume | Abort

def PlainTag.book : Book PlainTag :=
  { ord := PlainTag.ctorIdx
    entries := #[
      (.Group, "Group"), (.Apply, "Apply"), (.LetE, "LetE"), (.Branch, "Branch"), (.Left, "Left"),
      (.Right, "Right"), (.Fst, "Fst"), (.Snd, "Snd"), (.First, "First"), (.Rest, "Rest"),
      (.Field, "Field"), (.Variant, "Variant"), (.Emit, "Emit"), (.Resume, "Resume"),
      (.Abort, "Abort")]
    covers := by intro x; cases x <;> rfl
    numbered := by decide +kernel
    fits := by decide }

inductive WallTag where
  | Seam | Boundary | Handle

def WallTag.book : Book WallTag :=
  { ord := WallTag.ctorIdx
    entries := #[
      (.Seam, "Seam"), (.Boundary, "Boundary"), (.Handle, "Handle")]
    covers := by intro x; cases x <;> rfl
    numbered := by decide +kernel
    fits := by decide }

inductive PulseTag where
  | Done | Request | Step | Error | Abort

def PulseTag.book : Book PulseTag :=
  { ord := PulseTag.ctorIdx
    entries := #[
      (.Done, "Done"), (.Request, "Request"), (.Step, "Step"), (.Error, "Error"), (.Abort, "Abort")]
    covers := by intro x; cases x <;> rfl
    numbered := by decide +kernel
    fits := by decide }

inductive FeedTag where
  | Answer | CallResult | CallPayload | CallResume

def FeedTag.book : Book FeedTag :=
  { ord := FeedTag.ctorIdx
    entries := #[
      (.Answer, "Answer"), (.CallResult, "CallResult"), (.CallPayload, "CallPayload"),
      (.CallResume, "CallResume")]
    covers := by intro x; cases x <;> rfl
    numbered := by decide +kernel
    fits := by decide }

inductive Command where
  | Lookup | Literal | Capture | EvalApply | EvalLet | EvalBranch | EvalLeft | EvalFst | EvalSnd
  | Empty | EvalFirst | EvalField | EvalVariant | EvalEmit | EvalBoundary | EvalHandler | Body
  | Group | Complete | Dispatch | FetchTerm | FetchGroup | Unroll | Push | Seal | Error
  | CheckAbort | CallClosure | CallResume | CallGlobal | CallAbort | Stuck | BindGroup | BindLet
  | Choose | EvalRight | Pair | Fst | Snd | EvalRest | Record | Field | Variant | Request
  | Reply | Raise | SkipSeam | ExitBoundary | HandleReturn | Forward | Transform | Catch
  | Answer | ApplyResult | ApplyPayload | ApplyResume | Reject

def Command.book : Book Command :=
  { ord := Command.ctorIdx
    entries := #[
      (.Lookup, "Lookup"), (.Literal, "Literal"), (.Capture, "Capture"), (.EvalApply, "EvalApply"),
      (.EvalLet, "EvalLet"), (.EvalBranch, "EvalBranch"), (.EvalLeft, "EvalLeft"),
      (.EvalFst, "EvalFst"), (.EvalSnd, "EvalSnd"), (.Empty, "Empty"), (.EvalFirst, "EvalFirst"),
      (.EvalField, "EvalField"), (.EvalVariant, "EvalVariant"), (.EvalEmit, "EvalEmit"),
      (.EvalBoundary, "EvalBoundary"), (.EvalHandler, "EvalHandler"), (.Body, "Body"),
      (.Group, "Group"), (.Complete, "Complete"), (.Dispatch, "Dispatch"),
      (.FetchTerm, "FetchTerm"), (.FetchGroup, "FetchGroup"), (.Unroll, "Unroll"), (.Push, "Push"),
      (.Seal, "Seal"), (.Error, "Error"), (.CheckAbort, "CheckAbort"),
      (.CallClosure, "CallClosure"), (.CallResume, "CallResume"), (.CallGlobal, "CallGlobal"),
      (.CallAbort, "CallAbort"), (.Stuck, "Stuck"), (.BindGroup, "BindGroup"),
      (.BindLet, "BindLet"), (.Choose, "Choose"), (.EvalRight, "EvalRight"), (.Pair, "Pair"),
      (.Fst, "Fst"), (.Snd, "Snd"), (.EvalRest, "EvalRest"), (.Record, "Record"), (.Field, "Field"),
      (.Variant, "Variant"), (.Request, "Request"), (.Reply, "Reply"), (.Raise, "Raise"),
      (.SkipSeam, "SkipSeam"), (.ExitBoundary, "ExitBoundary"), (.HandleReturn, "HandleReturn"),
      (.Forward, "Forward"), (.Transform, "Transform"), (.Catch, "Catch"), (.Answer, "Answer"),
      (.ApplyResult, "ApplyResult"), (.ApplyPayload, "ApplyPayload"), (.ApplyResume, "ApplyResume"),
      (.Reject, "Reject")]
    covers := by intro x; cases x <;> rfl
    numbered := by decide +kernel
    fits := by decide }

/-
For enter, retain the current environment. Lookup takes its slot from
Var. Literal takes the atom, Capture takes the lambda address, Empty
takes no input. Eval* starts child zero with a pending frame or delimiter.
EvalApply, EvalLet, EvalLeft and EvalFirst save child one. EvalBranch
and EvalHandler save children one and two. EvalFirst, EvalField and
EvalVariant keep the label. EvalEmit and EvalHandler keep the key.
EvalBoundary keeps the whole signed boundary.
-/
def enter : TermTag → Command
  | .Var => .Lookup
  | .Lit => .Literal
  | .Lam => .Capture
  | .App => .EvalApply
  | .LetE => .EvalLet
  | .Branch => .EvalBranch
  | .Pair => .EvalLeft
  | .Fst => .EvalFst
  | .Snd => .EvalSnd
  | .EmptyRecord => .Empty
  | .Record => .EvalFirst
  | .Field => .EvalField
  | .Variant => .EvalVariant
  | .Request => .EvalEmit
  | .Boundary => .EvalBoundary
  | .Handler => .EvalHandler

/-- The bit says whether the program counter is positive. Body enters
the stored address. Group keeps index - 1 in the return frame. -/
def group (positive : Bool) : Command := if positive then .Group else .Body

/-- Retain the stack. FetchTerm and FetchGroup need one address and
its environment. Unroll also saves Fix itself in the environment. -/
def focus : WorkTag → Command
  | .Value => .Complete
  | .Ask => .Dispatch
  | .Eval => .FetchTerm
  | .Code => .FetchGroup
  | .Fix => .Unroll
  | .Frame => .Push
  | .Seal => .Seal
  | .Stuck => .Error
  | .Abort => .CheckAbort

/-- Each call keeps the actual argument job. The other input is either
a closure address and environment, a saved stack, a global word, or
the abort builtin. A non-callable item produces the stuck job. -/
def call : ItemTag → Command
  | .Closure => .CallClosure
  | .Resume => .CallResume
  | .External => .CallGlobal
  | .Abort => .CallAbort
  | _ => .Stuck

/-- Keep the popped frame, the arriving value, and the remaining stack.
Apply uses the ordinary call row. Choose reads a leaf's truth value.
Reply restores the saved segments. Raise requires a leaf, with string
validation done separately by CheckAbort. -/
def accept : PlainTag → ItemTag → Command
  | .Group, _ => .BindGroup
  | .Apply, v => call v
  | .LetE, _ => .BindLet
  | .Branch, .Leaf => .Choose
  | .Left, _ => .EvalRight
  | .Right, _ => .Pair
  | .Fst, .Pair => .Fst
  | .Snd, .Pair => .Snd
  | .First, _ => .EvalRest
  | .Rest, _ => .Record
  | .Field, _ => .Field
  | .Variant, _ => .Variant
  | .Emit, _ => .Request
  | .Resume, _ => .Reply
  | .Abort, .Leaf => .Raise
  | _, _ => .Stuck

/-- A segment reached on value return has no plain frames left.
HandleReturn uses the return address and the saved environment. -/
def complete : WallTag → Command
  | .Seam => .SkipSeam
  | .Boundary => .ExitBoundary
  | .Handle => .HandleReturn

/-- The bit is the current capturability test, including the key and
the signed coordinates. Transform updates the occurrence before the
next test. Catch keeps the plain frames, excluding this handler. -/
def dispatch : WallTag → Bool → Command
  | .Boundary, _ => .Transform
  | .Handle, true => .Catch
  | _, _ => .Forward

/-- Answer consumes a value. Apply* consumes a job and selects the
function from the stored pulse. Reject disables an invalid exchange. -/
def feed : PulseTag → FeedTag → Command
  | .Request, .Answer => .Answer
  | .Done, .CallResult => .ApplyResult
  | .Request, .CallPayload => .ApplyPayload
  | .Request, .CallResume => .ApplyResume
  | _, _ => .Reject

def Book.tabulate (b : Book α) (f : α → β) : Array β :=
  b.entries.map fun p => f p.1

theorem Book.tabulate_get (b : Book α) (f : α → β) (a : α) :
    (b.tabulate f)[(b.encode a).toNat]? = some (f a) := by
  rw [tabulate,Array.getElem?_map,exact]
  have hit := congrArg (Option.map f) (b.covers a)
  rw [Option.map_map] at hit
  exact hit

def row (b : Book α) (f : α → Command) :=
  b.tabulate (fun a => Command.book.encode (f a))

def grid (b : Book α) (d : Book β) (f : α → β → Command) :=
  b.tabulate (fun a => row d (f a))

theorem row_eq (b : Book α) (f : α → Command) (a : α) :
    (row b f)[(b.encode a).toNat]?.bind Command.book.decode = some (f a) := by
  rw [row,Book.tabulate_get]
  exact Command.book.decode_encode _

theorem grid_eq (b : Book α) (d : Book β) (f : α → β → Command) (a : α) (x : β) :
    (((grid b d f)[(b.encode a).toNat]?).bind (·[(d.encode x).toNat]?)).bind
      Command.book.decode = some (f a x) := by
  rw [grid,Book.tabulate_get]
  exact row_eq _ _ _

/-- Partial application allocates a closed table. Reading its command
does not rerun the generator. The fallback cannot occur on a typed tag. -/
@[inline] def lookup (b : Book α) (f : α → Command) : α → Command :=
  let data := row b f
  fun a => (data[(b.encode a).toNat]?.bind Command.book.decode).getD .Reject

@[inline] def lookup₂ (b : Book α) (d : Book β) (f : α → β → Command) : α → β → Command :=
  let data := grid b d f
  fun a x =>
    ((data[(b.encode a).toNat]?.bind (·[(d.encode x).toNat]?)).bind
      Command.book.decode).getD .Reject

theorem lookup_eq (b : Book α) (f : α → Command) (a : α) :
    lookup b f a = f a := by simp [lookup,row_eq]

theorem lookup₂_eq (b : Book α) (d : Book β) (f : α → β → Command) (a : α) (x : β) :
    lookup₂ b d f a x = f a x := by simp [lookup₂,grid_eq]

private def enumText (name : String) (b : Book α) :=
  "#[repr(u8)]\n#[derive(Clone, Copy, Debug, PartialEq, Eq)]\n" ++
  "pub(crate) enum " ++ name ++ " {\n" ++
  String.join (b.entries.toList.map fun (v,label) =>
    "    " ++ label ++ " = " ++ toString (b.encode v).toNat ++ ",\n") ++ "}\n\n"

private def commandText (i : UInt8) :=
  "Command::" ++ (Command.book.entries[i.toNat]?.map Prod.snd).getD "InvalidCommand"

private def listText (indent : String) (r : Array UInt8) :=
  let words := r.toList.map commandText
  if r.size ≤ 2 then "[" ++ String.intercalate ", " words ++ "]"
  else "[\n" ++ String.join (words.map fun w => indent ++ "    " ++ w ++ ",\n") ++
    indent ++ "]"

private def rowText (name kind : String) (b : Book α) (f : α → Command) :=
  let bytes := row b f
  let table := name.toUpper
  "const " ++ table ++ ": [Command; " ++ toString bytes.size ++ "] = " ++
  listText "" bytes ++ ";\n\npub(crate) const fn " ++ name ++ "(a: " ++ kind ++ ") -> Command {\n" ++
  "    " ++ table ++ "[a as usize]\n}\n"

private def gridText (name fst snd : String) (b : Book α) (d : Book β) (f : α → β → Command) :=
  let bytes := grid b d f
  let table := name.toUpper
  "const " ++ table ++ ": [[Command; " ++ toString d.entries.size ++ "]; " ++
  toString bytes.size ++ "] = [\n" ++
  String.join (bytes.toList.map fun r => "    " ++ listText "    " r ++ ",\n") ++
  "];\n\npub(crate) const fn " ++ name ++ "(a: " ++ fst ++ ", b: " ++ snd ++ ") -> Command {\n" ++
  "    " ++ table ++ "[a as usize][b as usize]\n}\n"

def source : String :=
  "// Generated from Yulang.WindowByteTables. Do not edit.\n\n" ++
  enumText "TermTag" TermTag.book ++ enumText "WorkTag" WorkTag.book ++
  enumText "ItemTag" ItemTag.book ++ enumText "PlainTag" PlainTag.book ++
  enumText "WallTag" WallTag.book ++ enumText "PulseTag" PulseTag.book ++
  enumText "FeedTag" FeedTag.book ++ enumText "Command" Command.book ++
  String.intercalate "\n" [
    rowText "enter" "TermTag" TermTag.book enter,
    rowText "group" "bool" boolean group,
    rowText "focus" "WorkTag" WorkTag.book focus,
    rowText "call" "ItemTag" ItemTag.book call,
    gridText "accept" "PlainTag" "ItemTag" PlainTag.book ItemTag.book accept,
    rowText "complete" "WallTag" WallTag.book complete,
    gridText "dispatch" "WallTag" "bool" WallTag.book boolean dispatch,
    gridText "feed" "PulseTag" "FeedTag" PulseTag.book FeedTag.book feed]

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Control
