import Fresh.IntervalImplLayout

/-! Abstract the outputs of where children while checking method
    bodies. Parameters of the same occurrence must agree. -/
namespace Fresh.Interval.Impl
open Named (Tree Term Value)
open Where (Pattern Rule Source Dictionary Goal)
open Universal (subst)

def body (bs : Bodies) (m : Method) : Option LetPoly.Expr :=
  match bs.lookup m.name with
  | some e => some e
  | none => m.fallback

/-- The defaults in this projection are unreachable on declared ports
    when dictionary outputs and the input arity have been checked. -/
def ports {α} (args : List (Tree α)) (out : Nat → Tree α) : Port → Tree α
  | .input j => args[j]?.getD .any
  | .assoc k => out k

def methods {α} (r : Role) (f : Port → Tree α) :=
  r.methods.map fun m => subst f m.ty

def lift (t : Term) : Where.Output := subst (fun i => .var (.input i)) t

def head (r : Rule) :=
  ports (r.head.args.map lift) (fun k => (r.outputs.lookup k).getD .any)

def premise (p : Pattern) (j : Nat) :=
  ports (p.args.map lift) (fun k => .var (.child j k))

def assumptions (s : Signatures) (r : Rule) :=
  methods (s r.head.role) (head r) ++
    r.needs.zipIdx.flatMap (fun x => methods (s x.1.role) (premise x.1 x.2))

def actual (g : Goal) (d : Dictionary) :=
  ports g.args (fun k => (d.answer k).getD .any)

def context (s : Signatures) (g : Goal) (d : Dictionary)
    (gs : List Goal) (ds : List Dictionary) :=
  (methods (s g.role) (actual g d) ++
    (gs.zip ds).flatMap (fun x => methods (s x.1.role) (actual x.1 x.2))).map LetPoly.mono

def Implements (v : Center.Declarations) (Γ : LetPoly.Context) (role : Role)
    (bs : Bodies) (args : Port → Value) :=
  ∀ m ∈ role.methods, ∃ e, body bs m = some e ∧ LetPoly.Typing v Γ e (subst args m.ty)

/-- Required bodies must exist independently of satisfiability of the
    assumptions. The typing obligation is an implication under the
    declared output equations. -/
def Generic (v : Center.Declarations) (s : Signatures) (r : Rule) (bs : Bodies) :=
  Layout s r bs ∧ ∀ m ∈ (s r.head.role).methods, ∃ e, body bs m = some e ∧
    ∀ σ : Source → Value, Unify.Solution r.equations σ →
      LetPoly.Typing v (((assumptions s r).map (subst σ)).map LetPoly.mono) e
        (subst (subst σ ∘ head r) m.ty)

def check (v : Center.Declarations) (s : Signatures) (r : Rule) (bs : Bodies) :=
  layout s r bs && (s r.head.role).methods.all fun m =>
    (body bs m).any fun e => Unify.under r.equations v (assumptions s r) e (subst (head r) m.ty)

theorem check_exact (v s r bs) : check v s r bs = true ↔ Generic v s r bs := by
  simp only [check,Generic,Bool.and_eq_true,List.all_eq_true,Option.any_eq_true,
    layout_exact,Unify.under_exact,Universal.compose]

theorem Generic.implements {v s r bs} (ok : Generic v s r bs) {σ}
    (eq : Unify.Solution r.equations σ) :
    Implements v (((assumptions s r).map (subst σ)).map LetPoly.mono)
      (s r.head.role) bs (subst σ ∘ head r) := by
  intro m mem
  obtain ⟨e,b,t⟩ := ok.2 m mem
  exact ⟨e,b,t σ eq⟩

end Fresh.Interval.Impl
