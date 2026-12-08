import Yulang.I146PerPortMaskAlgebraC703
import Yulang.I146StructuralPortAssemblyC698

/-! Execute the per-port computation on the actual flattened IR.
Fixed atoms are kept outside this fallback. Neither the declared
identity nor any zero-weight coordinate is approximated. -/
namespace Yulang.I146.C703.Masks

open Common (Row rowLe rowJoin)
open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C697.Tail (allHandled)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.IR
open Yulang.I146.C698.Shared.Assembly
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter (Table)

def collect : List (Piece α) → Option (List (Entry α))
  | [] => some []
  | ⟨.param p,ks⟩ :: ps => (collect ps).map ((p,ks)::·)
  | _ => none

def pieces (xs : List (Entry α)) : List (Piece α) :=
  xs.map fun (p,ks) => ⟨.param p,ks⟩

theorem collection_keeps_exactly_the_actual_flat_pieces
    (ps : List (Piece α)) (xs : List (Entry α)) (found : collect ps = some xs) :
    ps = pieces xs := by
  induction ps generalizing xs with
  | nil => cases found; rfl
  | cons p ps ih =>
    obtain ⟨k,m⟩ := p
    cases k with
    | operation _ | visible _ => cases found
    | param p =>
      simp only [collect,Option.map_eq_some_iff] at found
      obtain ⟨left,ran,rfl⟩ := found
      simp only [pieces,List.map_cons,ih _ ran]

theorem collecting_any_finite_formal_piece_list_recovers_its_masks (xs : List (Entry α)) :
    collect (pieces xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨q,k⟩ := x
    change (collect (pieces xs)).map ((q,k)::·) = some ((q,k)::xs)
    rw [ih]
    rfl

theorem collected_rows_are_exact (r : RowIR α) (xs : List (Entry α))
    (got : collect (flatten r) = some xs) (arity : Nat) (env : α → Computation) :
    r.eval arity env = rows env xs := by
  rw [← flatten_exact arity env r,collection_keeps_exactly_the_actual_flat_pieces _ _ got]
  rw [pieces,List.map_map]
  rfl

theorem actual_named_row_ir_has_no_extra_head_or_tail_condition [DecidableEq α]
    (r : RowIR α) (xs : List (Entry α)) (got : collect (flatten r) = some xs)
    (arity : Nat) (env : α → Computation) (tail : Row) :
    rowLe (r.eval arity env) tail ↔
      ∀ p ∈ xs.map Prod.fst, rowLe (env p).2 (rowJoin (allHandled (heads xs p)) tail) := by
  rw [collected_rows_are_exact r xs got arity env]
  exact union_of_masked_port_rows_has_the_exact_shared_tail_constraint env xs tail

def headRow (xs : List (Entry (Port n))) (p : Port n) : RowTerm (Name (Port n)) :=
  extend (heads xs p) (.var (.param .tail))

def permittedCode (xs : List (Entry (Port n))) (first : Call n) (rest : List (Call n))
    (output : Value n) : CompTerm (Name (Port n)) :=
  let req := fun call : Call n => callRequirement (headRow xs (.site call.site)) call
  let domain := rest.foldl (fun old call => .inter old (req call)) (req first)
  .pure (.arrow domain (headRow xs .argument) output (.var (.param .tail)))

def close (node : Node n) (st : Build n) : Option (CompTerm (Name (Port n))) := do
  let xs ← collect (flatten node.effects)
  if samePorts (xs.map Prod.fst) (ports st) &&
      (Yulang.I145.C696.Readback.typeSlots node.value).all allowedInResult then
    let first :: more := st.calls | none
    return permittedCode xs first more node.value
  else none

def draft (table : Table n) : Resolved s → Option (Draft n)
  | .lam b => do
    let (node,build) ← compile table [some rootInput] b base
    let code ← close node build
    return ⟨build.permits,code⟩
  | _ => none

theorem actual_masked_draft_chooses_only_computed_ports
    (node : Node n) (st : Build n) (xs : List (Entry (Port n))) (first : Call n) (rest : List (Call n))
    (compiled : collect (flatten node.effects) = some xs)
    (owned : samePorts (xs.map Prod.fst) (ports st) = true)
    (scope : (Yulang.I145.C696.Readback.typeSlots node.value).all allowedInResult = true)
    (nonempty : st.calls = first::rest) :
    close node st = some (permittedCode xs first rest node.value) := by
  simp [close,compiled,owned,scope,nonempty]

end Yulang.I146.C703.Masks
