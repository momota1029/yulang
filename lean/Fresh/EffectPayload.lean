import Fresh.EffectEchoClient

/-! Two interpretations of the same higher-order typing rules. In the
    ground judgment atoms are sets of possible value types. In the
    synthesizer they are finite unions of open terms. -/
namespace Fresh.Effect.Payload
open Interval
open Named (Term Value eval)

structure Rules where
  Atom : Type
  Condition : Type
  one : Term → Atom
  union : Atom → Atom → Atom
  yes : Condition
  no : Condition
  both : Condition → Condition → Condition
  require : Atom → Term → Condition

def ground (v : Center.Declarations) (ρ : Substitution) : Rules where
  Atom := Value → Prop
  Condition := Prop
  one t x := Center.Le v x (eval ρ t)
  union l r x := l x ∨ r x
  yes := True
  no := False
  both := And
  require a t := ∀ x, a x → Center.Le v x (eval ρ t)

def symbolic : Rules where
  Atom := List Term
  Condition := Option Center.System
  one t := [t]
  union := List.append
  yes := some []
  no := none
  both l r := l.bind fun xs => r.map (xs ++ ·)
  require a t := some (a.map fun x => .le x t)

def Types (d : Rules) : Shape → Type
  | .atom => d.Atom
  | .pair a b => Types d a × Types d b
  | .plain a b => Types d a → d.Condition × Types d b
  | .handler a b => (d.Condition × Types d a) → d.Condition × Types d b

abbrev Result (d : Rules) (a : Shape) := d.Condition × Types d a
abbrev Context (d : Rules) (Γ : List Shape) := ∀ a, Ref Γ a → Result d a

variable {d : Rules} {Γ : List Shape} {a b : Shape} {n : Nat}

def Context.empty : Context d [] := fun _ i => nomatch i

def Context.put (δ : Context d Γ) (x : Result d a) : Context d (a :: Γ)
  | _, .here => x
  | _, .next i => δ _ i

def pureT (x : Types d a) : Result d a := (d.yes,x)

def seqT (x : Result d a) (f : Types d a → Result d b) : Result d b :=
  let y := f x.2
  (d.both x.1 y.1,y.2)

def unionT (d : Rules) : (a : Shape) → Types d a → Types d a → Types d a
  | .atom, x, y => d.union x y
  | .pair a b, x, y => (unionT d a x.1 y.1,unionT d b x.2 y.2)
  | .plain _ b, f, g => fun x => (d.both (f x).1 (g x).1,unionT d b (f x).2 (g x).2)
  | .handler _ b, f, g => fun x => (d.both (f x).1 (g x).1,unionT d b (f x).2 (g x).2)

def bothT (x y : Result d a) : Result d a := (d.both x.1 y.1,unionT d a x.2 y.2)

structure World (n : Nat) where
  cell : Cell
  first : cell.index = 0
  pos : Place n
  kind : Nat → Base
  unit : Nat
  echo : Option Key := none

/-- The unit token is distinct from every base literal. The proof
    model represents the nullary unit type by a fixed nominal tree. -/
def token {α : Type} (kind : Nat → Base) (u x : Nat) : Named.Tree α :=
  if x = u then .app "()" .any else .atom (kind x)

theorem token_eval (kind u x ρ) :
    eval ρ (token kind u x) = token kind u x := by
  unfold token
  split <;> rfl

theorem token_unit (v kind u x) :
    Center.Le v (token kind u x) (token kind u u) ↔ x = u := by
  by_cases h : x = u
  · subst x
    exact iff_of_true (Center.refl _ _) rfl
  · simp [token,h,Center.Le]

def World.ty (w : World n) (x : Nat) : Value := token w.kind w.unit x

def World.openAt (w : World n) (p : Place n) (k : Key) : Prop :=
  origin p.zone k ≠ origin w.pos.zone w.cell.write ∧
  origin p.zone k ≠ origin w.pos.zone w.cell.read

instance (w : World n) (p : Place n) (k : Key) : Decidable (w.openAt p k) := by
  unfold World.openAt
  infer_instance

/-- A state key cannot be reinterpreted as a polymorphic operation.
    A request at another signed position stays open. -/
def World.target (w : World n) : Option (Mark n) :=
  w.echo.bind fun k => if w.openAt w.pos k then some (origin w.pos.zone k) else none

theorem World.separate (w : World n) :
    some (origin w.pos.zone w.cell.write) ≠ w.target ∧
    some (origin w.pos.zone w.cell.read) ≠ w.target := by
  unfold target
  cases w.echo with
  | none => simp
  | some k =>
    rw [Option.bind_some]
    split
    · rename_i openKey
      exact ⟨fun e => openKey.1 (Option.some.inj e.symm),fun e => openKey.2 (Option.some.inj e.symm)⟩
    · simp

/-- The local echo type is the payload type of this one request.
    It never becomes a family argument or a new outer type variable. -/
def request (d : Rules) (w : World n) (p : Place n) (k : Request)
    (x : Types d .atom) : Result d .atom :=
  if origin p.zone k.key = origin w.pos.zone w.cell.write then
    match k.args with
    | [t] => (d.require x t,d.one (token w.kind w.unit w.unit))
    | _ => (d.no,d.one .any)
  else if origin p.zone k.key = origin w.pos.zone w.cell.read then
    match k.args with
    | [t] => (d.require x (token w.kind w.unit w.unit),d.one t)
    | _ => (d.no,d.one .any)
  else if some (origin p.zone k.key) = w.target then (d.yes,x)
  else (d.yes,d.one .any)

/-- A shallow arm gets the original type of the suspended computation.
    The state operations themselves are serviced by the enclosing loop. -/
def caught (w : World n) (p : Place n) (key : Key) (x arm : Result d a) : Result d a :=
  if w.openAt p key ∧ some (origin p.zone key) ≠ w.target then bothT x arm else (d.no,x.2)

def armCtx (δ : Context d Γ) (x : Result d a) : Context d (.atom :: .plain .atom a :: Γ) :=
  (δ.put (pureT (a := .plain .atom a) (fun _ => x))).put (pureT (a := .atom) (d.one .any))

end Fresh.Effect.Payload
