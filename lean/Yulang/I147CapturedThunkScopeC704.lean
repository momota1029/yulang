import Yulang.I147CertifiedScalarBoundaryC704
import Yulang.I146BatchCommonReadbackC701

/-! Source certificate for a finite nonempty spine of uses of a saved
two-thunk call. The length, sequence of declaration reads and binder
locations come from the resolved term, not from a named control or a
successful run. The declaration protocol is the already verified two
closed unit operations; it is not generalized to arbitrary signatures. -/
namespace Yulang.I147.C704.ThunkScope

open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Yulang.I143.C687.CapturedBoth (runAST useAST declaration flip other)
open Yulang.I143.C689.CapturedBatch (input author tuple index)
open CommonEffectRequestGeneration (Declaration)
open Yulang.I144.C690.Fragment (Program)

def isUnit : Core.PresenceGeneration.TyTerm α → Bool
  | .base .unit => true
  | _ => false

theorem isUnit_exact (t : Core.PresenceGeneration.TyTerm α) (h : isUnit t = true) :
    t = .base .unit := by
  cases t <;> try cases h
  case base b => cases b <;> cases h <;> rfl

def unitDecl (key : Nat) (d : Declaration Empty) : Bool :=
  d.locals == 0 && d.key == key && d.extra.isEmpty && (isUnit d.input && isUnit d.output)

theorem a_unit_declaration_has_the_exact_authored_signature
    (key : Nat) (d : Declaration Empty) (ok : unitDecl key d = true) :
    d = declaration key := by
  obtain ⟨n,id,extra,i,o⟩ := d
  simp only [unitDecl,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,a,b⟩ := ok
  obtain rfl := isUnit_exact i a
  obtain rfl := isUnit_exact o b
  rfl

def readOne : (src : Resolved 1) → Option {b : Bool // src = useAST (index b)}
  | .lam (.app (.var 1) (.lam (.request 0 (.lit .unit)))) => some ⟨false,rfl⟩
  | .lam (.app (.var 1) (.lam (.request 1 (.lit .unit)))) => some ⟨true,rfl⟩
  | _ => none

def readUses : (src : Resolved 1) → Option {bs : List Bool // src = tuple bs}
  | .lit .unit => some ⟨[],rfl⟩
  | .pair a b => do
    let ⟨head,L⟩ ← readOne a
    let ⟨rest,R⟩ ← readUses b
    return ⟨head::rest,by rw [L,R]; rfl⟩
  | _ => none

def isTwoThunkBody : (src : Resolved 1) → Option (PLift (src = runAST))
  | .lam (.pair (.app (.var 1) (.lit .unit)) (.app (.var 0) (.lit .unit))) => some ⟨rfl⟩
  | _ => none

def readInput : (i : Input 1) → Option {bs : List Bool // bs ≠ [] ∧ i = input bs}
  | ⟨[a,b],[],.lam (.letE rhs clients)⟩ => do
    if okay : unitDecl flip a && unitDecl other b then
      let ⟨root⟩ ← isTwoThunkBody rhs
      let ⟨bs,uses⟩ ← readUses clients
      if h : bs = [] then none else
        return ⟨bs,h,by
          rw [a_unit_declaration_has_the_exact_authored_signature _ _ (Bool.and_eq_true_iff.mp okay).1,
              a_unit_declaration_has_the_exact_authored_signature _ _ (Bool.and_eq_true_iff.mp okay).2,root,uses]
          rfl⟩
    else none
  | _ => none

theorem reading_a_real_use_preserves_its_declaration_index (b : Bool) :
    readOne (useAST (index b)) = some ⟨b,rfl⟩ := by cases b <;> rfl

theorem reading_the_spine_preserves_the_whole_client_word (bs : List Bool) :
    readUses (tuple bs) = some ⟨bs,rfl⟩ := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    simp only [tuple,readUses,bind,reading_a_real_use_preserves_its_declaration_index,
      ih,Option.bind_some,Option.pure_def]

theorem reading_any_nonempty_protocol_preserves_its_whole_source (b : Bool) (bs : List Bool) :
    (readInput (input (b::bs))).isSome = true := by
  change (do
    if okay : unitDecl flip (declaration flip) && unitDecl other (declaration other) then
      let ⟨root⟩ ← isTwoThunkBody runAST
      let ⟨ws,uses⟩ ← readUses (tuple (b::bs))
      if h : ws = [] then none else
        some (⟨ws,h,by unfold input author; rw [uses]⟩ : {bs' : List Bool // bs' ≠ [] ∧ input (b::bs) = input bs'})
    else none).isSome = _
  simp only [bind,reading_the_spine_preserves_the_whole_client_word,Option.bind_some,List.cons_ne_nil,dite_false]
  rfl

theorem the_independent_word_certificate_has_a_real_public_scheme (i : Input 1)
    (word : {bs : List Bool // bs ≠ [] ∧ i = input bs}) :
    Yulang.I146.C703.FusedReader.Exact (Program.ground (n := 1) i) := by
  obtain ⟨bs,nonempty,same⟩ := word
  cases bs with
  | nil => contradiction
  | cons b bs =>
    rw [same]
    apply Yulang.I146.C703.FusedReader.a_checked_staged_result_transfers_to_the_actual_fused_entry
    apply Yulang.I146.C703.FixedReader.ground_scalar_examples_use_the_same_extended_checker
    exact Yulang.I146.C701.Eager.chosen_batch_scheme_preserves_every_typed_result b bs

def read (i : Input 1) (word : {bs : List Bool // bs ≠ [] ∧ i = input bs}) :
    Option (Public (Program.ground (n := 1) i)) :=
  match eq : Yulang.I146.C703.FusedReader.read (Program.ground (n := 1) i) with
  | none => none
  | some r => some ⟨r,by
      obtain ⟨known,got,all⟩ := the_independent_word_certificate_has_a_real_public_scheme i word
      have same := Option.some.inj (got.symm.trans eq)
      subst known
      exact all⟩

theorem the_real_both_is_in_the_source_scope :
    (readInput Yulang.I144.C690.Controls.both).isSome = true := rfl

end Yulang.I147.C704.ThunkScope
