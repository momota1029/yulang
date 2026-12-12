import Fresh.MonoCode

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

/-- Each arm has at most one pending dot. Its complete key is built
    once when the function is translated. -/
inductive Part where
  | ready (a : Instr)
  | pending (d : Scc.Dot) (x : Operand)

def prepare (i : Nat) (t : Named.Term) : Action → Part
  | .ret a => .ready (.ret (operand a))
  | .call j a => .ready (.call j (operand a))
  | .dot j k slot a => .pending (dotAt i j k slot (a.term t)) (operand a)

abbrev Pick := Scc.Dot × Method.Member

def Part.choose (sel : Pick) : Part → Part
  | .ready a => .ready a
  | .pending d x =>
    if d.site = sel.1.site ∧ d.arg = sel.1.arg ∧ d.receiver = sel.1.receiver then
      .ready (.chain d.site.recv sel.2.target x)
    else .pending d x

def Part.finish : Part → Option Instr
  | .ready a => some a
  | .pending _ _ => none

def Part.resolve (plan : Scc.Plan) : Part → Option Instr
  | .ready a => some a
  | .pending d x => (lookup d plan).map fun m => .chain d.site.recv m.target x

theorem Part.cons (p : Part) (sel : Pick) (plan : Scc.Plan) :
    p.resolve (sel :: plan) = (p.choose sel).resolve plan := by
  obtain ⟨d,m⟩ := sel
  cases p with
  | ready => rfl
  | pending e x =>
    rw [resolve,lookup,choose]
    split <;> rfl

theorem Part.nil (p : Part) : p.resolve [] = p.finish := by cases p <;> rfl

inductive Draft where
  | one (a : Part)
  | ifZero (yes no : Part)

def sketch (ds : Definitions) (i : Nat) : Draft :=
  let translate := prepare i (ds.param i).ty
  match ds.body i with
  | .one a => .one (translate a)
  | .ifZero a b => .ifZero (translate a) (translate b)

def Draft.choose (sel : Pick) : Draft → Draft
  | .one a => .one (a.choose sel)
  | .ifZero a b => .ifZero (a.choose sel) (b.choose sel)

def Draft.collect (f : Part → Option Instr) : Draft → Option Code
  | .one a => (f a).map Code.one
  | .ifZero a b => (f a).bind fun x => (f b).map (Code.ifZero x)

def Draft.resolve (plan : Scc.Plan) := Draft.collect (Part.resolve plan)
def Draft.finish := Draft.collect Part.finish

theorem Draft.cons (a : Draft) (sel : Pick) (plan : Scc.Plan) :
    a.resolve (sel :: plan) = (a.choose sel).resolve plan := by
  cases a <;> simp only [resolve,collect,Part.cons,choose]

theorem Draft.nil (a : Draft) : a.resolve [] = a.finish := by
  simp only [resolve,finish,show Part.resolve [] = Part.finish from funext Part.nil]

def Part.Owned (i : Nat) : Part → Prop
  | .ready _ => True
  | .pending d _ => d.site.caller = i

def Draft.Owned (i : Nat) : Draft → Prop
  | .one a => a.Owned i
  | .ifZero a b => a.Owned i ∧ b.Owned i

theorem sketch_owned (ds : Definitions) (i) : (sketch ds i).Owned i := by
  have h (a) : (prepare i (ds.param i).ty a).Owned i := by
    cases a <;> first | trivial | rfl
  unfold sketch; split
  · exact h _
  · exact ⟨h _,h _⟩

end Fresh.Mono
