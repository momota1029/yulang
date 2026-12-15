import Yulang.RecursiveExecution

/-! §6. Several labeled methods share a single goal, selected output
and environment of premises. Bodies are assembled in signature order. -/
namespace Yulang.UnifiedInference.DictionaryParameters

open FieldInference (Layout Term)
open InfiniteOperationalCorrespondence (CoreType)
open RecursiveExecution (pureType)
open InfiniteRowHygiene (emptyRow)

variable {n : Nat} {Key Atom : Type}

/-- A nominal method argument has one position for the second role
input. The other positions refer to the associated value of this same
dictionary. They may occur on either side of the input. -/
structure Command where
  shell : Nat
  before : Nat
  after : Nat

def Command.pack (w : Command) (key answer : Roles.Term) : Roles.Term :=
  .app w.shell (List.replicate w.before answer ++ key :: List.replicate w.after answer)

def Command.key (w : Command) : Roles.Term → Option Roles.Term
  | .app head args =>
    if head = w.shell ∧ args.length = w.before + (w.after + 1) then args[w.before]? else none
  | .var _ => none

theorem Command.key_pack (w : Command) (k answer : Roles.Term) :
    w.key (w.pack k answer) = some k := by
  simp [key, pack]

def arrowType (meaning : Roles.Term → CoreType n Key) (g : Roles.Goal)
    (answer : Roles.Term) (row : RecursiveRows.SetRow n Key) (command : Option Command)
    (arguments : List (CoreType n Key)) : CoreType n Key :=
  let formals := match g.args, command with
    | [receiver, key], some w => [receiver, w.pack key answer]
    | args, _ => args
  let result := arguments.foldr (fun arg rest =>
    pureType (.arrow arg emptyRow rest.1 rest.2)) (meaning answer, row)
  (formals.foldr (fun arg rest => pureType (.arrow (meaning arg)
    emptyRow rest.1 rest.2)) result).1

structure Signature (n : Nat) (Key : Type) where
  label : Nat
  layout : Layout
  command : Option Command := none
  arguments : List (CoreType n Key) := []
  /-- Either a fixed upper bound (including the pure signature) or
  the row projected from the shared dictionary. -/
  fixed : Option (RecursiveRows.SetRow n Key) := none

def Signature.typeOf (meaning : Roles.Term → CoreType n Key) (g : Roles.Goal)
    (answer : Roles.Term) (row : RecursiveRows.SetRow n Key) (m : Signature n Key) :=
  arrowType meaning g answer (m.fixed.getD row) m.command m.arguments

structure Bundle (n : Nat) (Key : Type) where
  owner : Nat
  first : Signature n Key
  second : Signature n Key
  rest : List (Signature n Key) := []

namespace Bundle

variable (b : Bundle n Key)

def methods := b.first :: b.second :: b.rest
def labels := b.methods.map Signature.label

def pack {β : Type} (f : Signature n Key → β) (pair : β → β → β) :
    Signature n Key → List (Signature n Key) → β
  | m, [] => f m
  | m, a :: rest => pair (f m) (pack f pair a rest)

def layout : Layout :=
  .record b.owner (pack Signature.layout .pair b.first (b.second :: b.rest))

def typeOf (meaning : Roles.Term → CoreType n Key) (g : Roles.Goal)
    (answer : Roles.Term) (row : RecursiveRows.SetRow n Key) :=
  pack (Signature.typeOf meaning g answer row) .pair b.first (b.second :: b.rest)

abbrev Bodies (n : Nat) (Key Atom : Type) := List (Nat × Term n Key Atom)

def gather (bodies : Std.TreeMap Nat (Term n Key Atom)) :
    Signature n Key → List (Signature n Key) → Option (Term n Key Atom)
  | m, [] => bodies[m.label]?
  | m, a :: rest => do
    let body ← bodies[m.label]?
    return .pair body (← gather bodies a rest)

/-- Reject missing, repeated and foreign definitions even when the
client projects only one field. A closure can refer to its where slots
at the same indices regardless of the ordering of method definitions. -/
def assemble (core : RecursiveExecution.Decls n Key Atom) (entries : Bodies n Key Atom) :
    Option (RecursiveExecution.Program n Key Atom) :=
  let bodies := Std.TreeMap.ofList entries
  if (CompanionInference.header core b.owner).map (·.labels) = some b.labels ∧
      b.labels.Nodup ∧ (entries.map Prod.fst).Nodup ∧ entries.length = b.labels.length then
    (gather bodies b.first (b.second :: b.rest)).map fun fields =>
      .finish (.last (.record b.owner fields))
  else none

end Bundle
end Yulang.UnifiedInference.DictionaryParameters
