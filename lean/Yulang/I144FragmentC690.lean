import Yulang.I143OuterSymbolic689

/-! I-144 source fragment, independent of all constraint/solver outcomes.
The only binder distinction is whether a continuation can be mentioned
outside its immediate callee position. Nothing in this file calls infer. -/
namespace Yulang.I144.C690.Fragment
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Yulang.I143.C689
open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (Declaration)

inductive Binder where
  | ordinary
  | resume
  deriving DecidableEq

def variables (ctx : List Binder) (callee : Bool) (n : Nat) : Bool :=
  match ctx[n]? with
  | some .ordinary => true
  | some .resume => callee
  | none => false

/-- §4.3: labels come from a closed construction spine, with no default.
This is not a profile of the type inferred for a receiver. -/
def labels : Resolved scopes → Option (List Nat)
  | .emptyRecord => some []
  | .record tag _ rest => (labels rest).bind fun tail =>
      if tag ∈ tail then none else some (tag::tail)
  | _ => none

/-- §10.2; §10.3.1; §10.5.1–2; §10.11. Scope determines the shape, not
typability. In particular a literal is admitted at a callee position. -/
def expr (operations : Nat) (ctx : List Binder) (callee : Bool) : Resolved scopes → Bool
  | .var n => variables ctx callee n
  | .lit _ | .emptyRecord => true
  | .lam b => expr operations (.ordinary :: ctx) false b
  | .app f a => expr operations ctx true f && expr operations ctx false a
  | .letE a b => expr operations ctx false a && expr operations (.ordinary :: ctx) false b
  | .branch c a b => expr operations ctx false c && expr operations ctx false a && expr operations ctx false b
  | .pair a b => expr operations ctx false a && expr operations ctx false b
  | .fst a | .snd a | .field _ a | .variant _ a => expr operations ctx false a
  | .record tag value rest =>
      (labels (.record tag value rest)).isSome &&
      expr operations ctx false value && expr operations ctx false rest
  | .request i a => decide (i < operations) && expr operations ctx false a
  | .handler _ i a ret op =>
      decide (i < operations) && expr operations ctx false a &&
      expr operations (.ordinary :: ctx) false ret &&
      expr operations (.ordinary :: .resume :: ctx) false op
  | .boundary _ _ => false

/-- §4.7b–4.8: written signature forms, not all representable internal
produced types. Ordinary structural records and variants are accepted;
presence queries and explicit internal union/intersection are not. -/
def annotation : TyTerm α → Bool
  | .var _ | .base _ | .bottom | .top | .emptyRecord | .exactEmpty => true
  | .pair a b | .record _ a b | .arrow a _ b _ => annotation a && annotation b
  | .variant _ a => annotation a
  | .union _ _ | .inter _ _ | .required _ _ | .recordDefault _ _ _ => false

def declaration (d : Declaration Empty) : Bool := annotation d.input && annotation d.output

def ground (i : Input s) : Bool :=
  i.declarations.all declaration && i.context.all (fun b => annotation b.value) &&
    expr i.declarations.length (i.context.map (fun _ => .ordinary)) false i.body

def family (i : SymbolicEntry.Input n) : Bool :=
  expr i.table.length [] false i.ast &&
    i.table.all (fun d => i.table.all (fun e => decide (d.declaration = e.declaration → d.center = e.center)))

inductive Program (s n : Nat) where
  | ground : Input s → Program s n
  | family : SymbolicEntry.Input n → Program s n

def test : Program s n → Bool
  | .ground i => ground i
  | .family i => family i

def F (i : Program s n) : Prop := test i = true

instance decidableF (i : Program s n) : Decidable (F i) := inferInstanceAs (Decidable (test i = true))

end Yulang.I144.C690.Fragment
