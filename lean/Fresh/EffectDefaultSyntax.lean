import Fresh.EffectDefaultTree

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults

inductive Rhs where
  | pure (e : Term)
  | ask (op : Op) (payload : Term) (name : Nat) (rest : Rhs)
  deriving Repr

namespace Rhs

/-- The erasure is used exclusively by the pure constraint generator.
    Zero tests impose the integer demand on payloads. Binding the test
    inside the reply expression keeps it out of the continuation. -/
def erase : Rhs → Term
  | .pure e => e
  | .ask o p x rest =>
    let witness := match o with
      | .number _ => Term.num 0
      | .flag _ => Term.bit false
    .bind x (.bind x (.zero p) witness) rest.erase

def events : Rhs → List Op
  | .pure _ => []
  | .ask o _ _ rest => o :: rest.events

def run (env : Store) : Rhs → Tree Value
  | .pure e => .lift (e.run env)
  | .ask o p x rest =>
    match p.run env with
    | some (.num i) => .request o i fun answer => rest.run (set env x (o.value answer))
    | _ => .fail

end Rhs

structure Field where
  label : Nat
  name : Nat
  fallback : Option Rhs := none
  annotation : Annotation := .inferred

def Field.erase (f : Field) : Decl :=
  ⟨f.label,f.name,f.fallback.map Rhs.erase,f.annotation⟩

def Field.select (env r : Store) (f : Field) : Tree Value :=
  match r f.label with
  | some v => .done v
  | none => match f.fallback with
    | some d => d.run env
    | none => .fail

def capture (xs : List Nat) (body : Term) (r : Store) (vs : List Value) (env : Store) :
    List Field → Tree Returned
  | [] => Tree.lift (Returned.supply body env xs vs)
  | p :: ps => (p.select env r).bind fun v => capture xs body r vs (set env p.name v) ps

structure Call where
  params : List Field
  positional : List Nat
  body : Term
  args : Arguments

namespace Call

def erase (p : Call) : Program :=
  ⟨p.params.map Field.erase,p.positional,p.body,p.args⟩

abbrev infer (p : Call) := p.erase.infer

def start (p : Call) : Tree Returned :=
  match p.args.run empty with
  | none => .fail
  | some (r,vs) => capture p.positional p.body r vs empty p.params

end Call

structure Use where
  name : Nat
  initial : Call
  body : Steps

namespace Use

def erase (e : Use) : LetCall := ⟨e.name,e.initial.erase,e.body⟩

abbrev infer (e : Use) := e.erase.infer

def run (e : Use) : Tree Returned :=
  e.initial.start.bind fun r => .lift (e.body.run (save empty e.name r))

end Use

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults
