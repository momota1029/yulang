import Yulang.WindowByteCallProof

/-!
# Specialize the register transfers to Rust patterns

The emitter enumerates the checked tag books. Binding names occupy
exactly the same operand layouts as physical registers in
`WindowByteCall`. In particular it is the latter module that decides
whether to evaluate an argument, prepend a value, push, restore, or
charge a library access. Pattern spelling, Rust primitive operations,
ownership, compilation and the tag projections remain trusted.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Calls.Native

open Control (Command ItemTag PlainTag WallTag PulseTag FeedTag)

private abbrev reg : Slots :=
  ⟨String,String,String,String,String,String,String,String,String⟩

private def command (cmd : Command) :=
  "C::" ++ (Command.book.entries[Command.book.ord cmd]?.map Prod.snd).getD "MissingCommand"

private def arg : Arg reg → String
  | .job x => x
  | .value v => "Work::Value(" ++ v ++ ")"

private def bind (env : String) (x : Arg reg) :=
  env ++ ".cons(&self.heap, " ++ arg x ++ ")"

private def save : Save reg → String
  | .resume k => "Resume(" ++ k ++ ")"
  | .abort => "Abort"
  | .right v => "Right(" ++ v ++ ")"
  | .rest i v => "Rest(" ++ i ++ ", " ++ v ++ ")"

private def action : Edit reg → String
  | .eval a env x => "Work::Eval(" ++ a ++ ", " ++ bind env x ++ ")"
  | .code p env x => "Work::Code(" ++ p ++ ", " ++ bind env x ++ ")"
  | .push cell x => "stack.push(Frame::Plain(Plain::" ++ save cell ++ "));\n" ++ x
  | .global w x =>
    "let Word::Scalar(Value::Num(i)) = " ++ w ++ " else {\n" ++
    "    return (Work::Stuck, false);\n};\n" ++
    "if i.sign() == Sign::Minus {\n    return (Work::Stuck, false);\n}\n" ++
    "// A failed conversion is still a charged miss. Never truncate an index.\n" ++
    "let body = i.to_usize().and_then(|i| self.library.get(i));\n" ++
    "let focus = body\n    .map(|p| Work::Code(Pc::entry(p), " ++
    bind "self.globals" (.job x) ++ "))\n    .unwrap_or(Work::Stuck);\n" ++
    "return (focus, true);"
  | .choose v yes no =>
    "let Data::Leaf(w) = " ++ v ++ ".0 else {\n    return (Work::Stuck, false);\n};\n" ++
    "if matches!(w, Word::Scalar(Value::Bit(true))) {\n    " ++ yes ++ "\n} else {\n    " ++
    no ++ "\n}"
  | .pair x y => "Work::Value(Item(Data::Pair(self.heap.share((" ++ x ++ ", " ++ y ++ ")))))"
  | .project first v =>
    "let Data::Pair(pair) = " ++ v ++ ".0 else {\n    return (Work::Stuck, false);\n};\n" ++
    "Work::Value(pair." ++ (if first then "0" else "1") ++ ".clone())"
  | .record i x y => "Work::Value(Item(Data::Record(" ++ i ++ ", self.heap.share((" ++
    x ++ ", " ++ y ++ ")))))"
  | .field i v => v ++ ".field(" ++ i ++ ").cloned().map_or(Work::Stuck, Work::Value)"
  | .variant i v => "Work::Value(Item(Data::Variant(" ++ i ++ ", self.heap.share(" ++ v ++ "))))"
  | .request k v => "Work::Ask(" ++ k ++ ", " ++ v ++ ")"
  | .restore k v => "stack.restore(&" ++ k ++ ");\nWork::Value(" ++ v ++ ")"
  | .raise v =>
    "let Data::Leaf(w) = " ++ v ++ ".0 else {\n    return (Work::Stuck, false);\n};\n" ++
    "Work::Abort(w)"
  | .value v => "Work::Value(" ++ v ++ ")"

private def branch (pattern body : String) :=
  let hd := "            (" ++ pattern ++ ") => "
  let oneline := hd ++ body ++ ","
  if oneline.length ≤ 100 && !body.contains '\n' && !body.endsWith ";" then oneline ++ "\n"
  else hd ++ "{\n" ++ String.join ((body.splitOn "\n").map (fun line =>
    "                " ++ line ++ "\n")) ++ "            }\n"

private def function : (t : ItemTag) → String × Callee reg t
  | .Closure => ("(body, env)",("body","env"))
  | .Resume => ("(k)","k")
  | .External => ("(w)","w")
  | .Abort => ("",())
  | .Leaf | .Pair | .EmptyRecord | .Record | .Variant => ("",())

private def applyArms :=
  String.join <| ItemTag.book.entries.toList.map fun (t,name) =>
    let (suffix,fields) := function t
    match invoke (r := reg) "x" t fields with
    | none => ""
    | some (op,tx) => branch (command op ++ ", Data::" ++ name ++ suffix) (action tx)

private def wait : (t : PlainTag) → String × Wait reg t
  | .Group => ("(p, env)",("p","env"))
  | .Apply => ("(x, env)","Work::Eval(x, env)")
  | .LetE => ("(x, env)",("x","env"))
  | .Branch => ("(yes, no, env)",("Work::Eval(yes, env)","Work::Eval(no, env)"))
  | .Left => ("(y, env)","Work::Eval(y, env)")
  | .Right => ("(x)","x")
  | .First => ("(i, r, env)",("i","Work::Eval(r, env)"))
  | .Rest => ("(i, x)",("i","x"))
  | .Fst | .Snd | .Abort => ("",())
  | .Field | .Variant => ("(i)","i")
  | .Emit => ("(k)","k")
  | .Resume => ("(k)","k")

private def acceptArms :=
  String.join <| PlainTag.book.entries.toList.map fun (t,name) =>
    let (suffix,fields) := wait t
    let pattern := ", Plain::" ++ name ++ suffix
    match accept (r := reg) "v" t fields with
    | .forward f x => branch ("op" ++ pattern)
        ("return self.apply(op, " ++ f ++ ", " ++ x ++ ", stack);")
    | .edit op tx => branch (command op ++ pattern) (action tx)

private def wall : (t : WallTag) → String × Wall reg t
  | .Seam => ("",())
  | .Boundary => ("(_)",())
  | .Handle => ("(_, r, _, env)",("r","env"))

private def wallArms :=
  String.join <| WallTag.book.entries.toList.map fun (t,name) =>
    let (suffix,fields) := wall t
    match cross (r := reg) "v" t fields with
    | none => ""
    | some (op,tx) => branch
        (command op ++ ", Frame::Wall(Wall::" ++ name ++ suffix ++ ")") (action tx)

private def seen : (t : PulseTag) → String × Observed reg t
  | .Done => ("(v)","v.clone()")
  | .Request => ("(r)",("r.payload.clone()","r.saved"))
  | .Step | .Abort | .Error => ("",())

private def offered : (t : FeedTag) → String × Input reg t
  | .Answer => ("(v)","v")
  | .CallResult | .CallPayload | .CallResume => ("(x)","x.0")

private def send : Exchange reg → String
  | .answer k v =>
    "stack.restore(&" ++ k ++ ");\nlet focus = Work::Value(" ++ v ++ ");\n" ++
    "return (Some(State { focus, stack }), false);"
  | .call v x => "(" ++ v ++ ", " ++ x ++ ")"
  | .resume k x => "(Item(Data::Resume(" ++ k ++ ".clone())), " ++ x ++ ")"

private def exchanges :=
  String.join <| PulseTag.book.entries.toList.flatMap fun (p,kind) =>
    let (left,value) := seen p
    FeedTag.book.entries.toList.map fun (i,name) =>
      let (right,arg) := offered i
      match exchange reg p i value arg with
      | none => ""
      | some (op,tx) => branch
          (command op ++ ", Pulse::" ++ kind ++ left ++ ", Feed::" ++ name ++ right) (send tx)

def source :=
  r###"// Generated by lean/RunRustWindow.lean from the checked register transfers.
use super::{
    Runtime, Value, Word,
    control::{self, Command as C},
    data::*,
};
use crate::effect::stack::Stack;
use num_bigint::Sign;
use num_traits::ToPrimitive;

impl<'p> Runtime<'p> {
    /// Reuse a pulse for any number of independent exchanges. An impossible
    /// exchange is rejected. Applying a non-function instead starts a job
    /// whose first observation will be Error.
    pub fn feed(&self, h: &Pulse<'p>, f: Feed<'p>) -> Option<State<'p>> {
        self.exchange(h, f).0
    }

    /// The second result records whether a global instruction was requested.
    pub fn exchange(&self, h: &Pulse<'p>, f: Feed<'p>) -> (Option<State<'p>>, bool) {
        let mut stack = Stack::default();
        let cmd = control::feed(h.tag(), f.tag());
        let (x, arg) = match (cmd, h, f) {
"### ++ exchanges ++ r###"            _ => return (None, false),
        };
        let (focus, read) = self.apply(control::call(x.0.tag()), x, arg, &mut stack);
        (Some(State { focus, stack }), read)
    }

    fn apply(
        &self,
        cmd: C,
        f: Item<'p>,
        x: Work<'p>,
        stack: &mut Stack<Frame<'p>>,
    ) -> (Work<'p>, bool) {
        let focus = match (cmd, f.0) {
"### ++ applyArms ++ r###"            _ => Work::Stuck,
        };
        (focus, false)
    }

    pub(super) fn finish(&self, v: Item<'p>, mut stack: Stack<Frame<'p>>) -> (Pulse<'p>, bool) {
        let Some(head) = stack.pop() else {
            return (Pulse::Done(v), false);
        };
        if let Frame::Plain(p) = head {
            let (focus, read) = self.accept(p, v, &mut stack);
            return (Pulse::Step(State { focus, stack }), read);
        }
        // Exhausted plain windows have no separate seam cell.
        let focus = match (control::complete(head.wall()), head) {
"### ++ wallArms ++ r###"            _ => return (Pulse::Error, false),
        };
        (Pulse::Step(State { focus, stack }), false)
    }

    fn accept(&self, p: Plain<'p>, v: Item<'p>, stack: &mut Stack<Frame<'p>>) -> (Work<'p>, bool) {
        let op = control::accept(p.tag(), v.0.tag());
        let focus = match (op, p) {
"### ++ acceptArms ++ r###"            _ => Work::Stuck,
        };
        (focus, false)
    }
}
"###

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Calls.Native
