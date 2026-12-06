import Yulang.I140NameResolutionExact674

/-! The row judgment resolves names from syntax before testing row semantics.
The executable side uses a resolver, then produces an ordinary row problem.
The declaration and field/operation boundary is the one-call I-140 fragment. -/
namespace Dots.I140.C674
open Yulang
open Common (Row Occurrence rowLe rowEmpty)
open CommonRowHeadFlow (Problem Scheme Models)
open RowFlowSchemes (FlatConstraint FlatModels)
open Dots.I139.C673 (UniqueHit UpperSyntax RowBinderDecl FieldDecl NominalDecl
  FieldType OpType pick)

inductive WrittenBody where
  | truth
  | perform (family : Ref) (operation : String)
  deriving DecidableEq

structure Call where
  receiver : Ref
  argumentType : Ref
  argumentRow : String
  fieldName : String
  body : WrittenBody
  deriving DecidableEq

structure Ast where
  modules : Tree
  caller : Path
  rowDeclarations : List RowBinderDecl
  call : Call

abbrev Positions (a : Ast) := Fin a.rowDeclarations.length

def nameAt (a : Ast) (i : Positions a) : String := a.rowDeclarations[i].name

def Binds (a : Ast) (name : String) (i : Positions a) : Prop :=
  UniqueHit (fun k => nameAt a k = name) (List.finRange a.rowDeclarations.length) i

def bind (a : Ast) (name : String) : Option (Positions a) :=
  pick ((List.finRange a.rowDeclarations.length).filter (fun k => decide (nameAt a k = name)))

theorem bind_exact (a : Ast) (n : String) (i : Positions a) :
    bind a n = some i ↔ Binds a n i := by
  rw [bind, Dots.I139.C673.pick_eq_some]
  exact Dots.I139.C673.hit_exact _ _ _

/-- Files contain only authored strings. Delimiter 0 separates written
segments; character digits are nonzero. Base exceeds every Unicode digit. -/
def pathDigits : Path → List Nat
  | [] => []
  | part :: tail => part.toList.map (fun ch => ch.toNat+1) ++ 0 :: pathDigits tail

def packDigits : List Nat → Nat
  | [] => 1
  | d :: ds => d + 1114113 * packDigits ds

def familyHead (origin : Path) (symbol : String) : Occurrence :=
  (packDigits (pathDigits (origin ++ [symbol])), [])

inductive Upper (a : Ast) where
  | named (position : Positions a)
  | empty
  deriving DecidableEq

def UpperDeclared (a : Ast) : UpperSyntax → Upper a → Prop
  | .named n, .named i => Binds a n i
  | .empty, .empty => True
  | _, _ => False

def BinderUpper (a : Ast) : UpperSyntax → Option (Upper a)
  | .named n => (bind a n).map Upper.named
  | .empty => some Upper.empty

theorem binderUpper_exact (a : Ast) (s : UpperSyntax) (u : Upper a) :
    BinderUpper a s = some u ↔ UpperDeclared a s u := by
  cases s <;> cases u <;> simp [BinderUpper, UpperDeclared, bind_exact, Option.map_eq_some_iff]

/-- The meaning relates both written type references to the *same* declared
nominal occurrence, not just the same spelling or declaration payload. -/
def Header (a : Ast) (r : Receiver) : Prop :=
  ∃ receiver nominal nd field,
    Resolves a.modules a.caller a.call.receiver receiver ∧
    receiver.decl = .receiver r ∧
    Resolves a.modules receiver.origin r.argumentType nominal ∧
    Resolves a.modules a.caller a.call.argumentType nominal ∧
    nominal.decl = .nominal nd ∧
    UniqueHit (fun f : FieldDecl => f.visible = true ∧ f.name = a.call.fieldName) nd.fields field ∧
    field.signature = .monoUnitBool nd.formal.name

def HeadDeclared (a : Ast) : WrittenBody → Option Occurrence → Prop
  | .truth, h => h = none
  | .perform name op, h =>
    ∃ l f o, Resolves a.modules a.caller name l ∧ l.decl = .family f ∧
      UniqueHit (fun d : Operation => d.access ≠ .localOnly ∧ Sees a.caller (l.origin ++ [f.name]) d.access ∧ d.name = op) f.operations o ∧
      o.signature = .monoPureUnitBool ∧ h = some (familyHead l.origin f.name)

structure Lowered (a : Ast) where
  argument : Positions a
  upper : Upper a
  effect : Option Occurrence
  deriving DecidableEq

def Declares (a : Ast) (d : Lowered a) : Prop :=
  (a.rowDeclarations.map RowBinderDecl.name).Nodup ∧
  ∃ r, Header a r ∧ Binds a a.call.argumentRow d.argument ∧
    UpperDeclared a r.upper d.upper ∧ HeadDeclared a a.call.body d.effect

def UpperHolds (rows : Positions a → Row) (i : Positions a) : Upper a → Prop
  | .named k => rowLe (rows i) (rows k)
  | .empty => rowLe (rows i) rowEmpty

def EffectHolds (row : Row) : Option Occurrence → Prop
  | none => True
  | some h => row h

/-- The fixed declarative side does not call executable resolution,
candidate scans, constraint generation, or a solver. -/
def meaning (a : Ast) (rows : Positions a → Row) : Prop :=
  ∃ d : Lowered a, Declares a d ∧ UpperHolds rows d.argument d.upper ∧
    EffectHolds (rows d.argument) d.effect

abbrev Resolver := Tree → Path → Ref → Option Located

def asReceiver : Decl → Option Receiver
  | .receiver d => some d
  | _ => none

def asNominal : Decl → Option NominalDecl
  | .nominal d => some d
  | _ => none

def asFamily : Decl → Option Family
  | .family d => some d
  | _ => none

@[simp] theorem asReceiver_some (d : Decl) (r : Receiver) :
    asReceiver d = some r ↔ d = .receiver r := by cases d <;> simp [asReceiver]

@[simp] theorem asNominal_some (d : Decl) (r : NominalDecl) :
    asNominal d = some r ↔ d = .nominal r := by cases d <;> simp [asNominal]

@[simp] theorem asFamily_some (d : Decl) (r : Family) :
    asFamily d = some r ↔ d = .family r := by cases d <;> simp [asFamily]

def checkHeader (lookup : Resolver) (a : Ast) : Option Receiver :=
  (lookup a.modules a.caller a.call.receiver).bind fun o =>
  (asReceiver o.decl).bind fun r =>
  (lookup a.modules o.origin r.argumentType).bind fun expected =>
  (lookup a.modules a.caller a.call.argumentType).bind fun supplied =>
  if expected = supplied then
    (asNominal expected.decl).bind fun n =>
    (pick (n.fields.filter (fun f => decide (f.visible = true ∧ f.name = a.call.fieldName)))).bind fun f =>
      if f.signature = .monoUnitBool n.formal.name then some r else none
  else none

def checkHead (lookup : Resolver) (a : Ast) : WrittenBody → Option (Option Occurrence)
  | .truth => some none
  | .perform name op =>
    (lookup a.modules a.caller name).bind fun l =>
    (asFamily l.decl).bind fun f =>
    (pick (f.operations.filter (fun o => decide (o.access ≠ .localOnly ∧ Sees a.caller (l.origin ++ [f.name]) o.access ∧ o.name = op)))).bind fun o =>
      if o.signature = .monoPureUnitBool then some (some (familyHead l.origin f.name)) else none

def lower (lookup : Resolver) (a : Ast) : Option (Lowered a) := do
  if ¬ (a.rowDeclarations.map RowBinderDecl.name).Nodup then none else
    let r ← checkHeader lookup a
    let i ← bind a a.call.argumentRow
    let u ← BinderUpper a r.upper
    let h ← checkHead lookup a a.call.body
    pure ⟨i,u,h⟩

def generate (d : Lowered a) : Problem a.rowDeclarations.length :=
  let flow : FlatConstraint _ :=
    match d.upper with
    | .named k => .flow d.argument k
    | .empty => .pure d.argument
  ⟨[flow], d.effect.toList.map (fun h => (d.argument,h))⟩

def runWith (lookup : Resolver) (a : Ast) : List (Scheme a.rowDeclarations.length) :=
  (lower lookup a).elim [] (fun d => CommonRowHeadSolver.solve (generate d))

def run (a : Ast) : List (Scheme a.rowDeclarations.length) := runWith resolve a

/-- Fixed I-140 question: exact pointwise equality at every authored binder.
There are no hypotheses about a successful resolution, solvability, a finite
row support, or a supplied judgment/answer. -/
def ScopedNamedPathAllRowsI140C674 : Prop :=
  ∀ (a : Ast) (rows : Positions a → Row), meaning a rows ↔
    ∃ scheme ∈ run a, ∃ parameters : Positions a → Row, scheme.instantiate parameters = rows

theorem generated_exact (d : Lowered a) (rows : Positions a → Row) :
    Models (generate d) rows ↔
      UpperHolds rows d.argument d.upper ∧ EffectHolds (rows d.argument) d.effect := by
  obtain ⟨i,u,h⟩ := d
  cases u <;> cases h <;>
    simp [generate,Models,UpperHolds,EffectHolds,FlatModels,FlatConstraint.Holds,
      Common.rowAlgebra]

/-- This is a bridge obligation, not an input or premise of the fixed
proposition. Its proof must establish the independent resolver equivalence. -/
def LookupExact (lookup : Resolver) : Prop :=
  ∀ tree caller q l, lookup tree caller q = some l ↔ Resolves tree caller q l

private theorem field_filter_exact (n : NominalDecl) (name : String) (f : FieldDecl) :
    n.fields.filter (fun d => decide (d.visible = true ∧ d.name = name)) = [f] ↔
      UniqueHit (fun d => d.visible = true ∧ d.name = name) n.fields f :=
  Dots.I139.C673.hit_exact _ _ _

private theorem op_filter_exact (f : Family) (caller origin : Path) (name : String) (o : Operation) :
    f.operations.filter (fun d => decide (d.access ≠ .localOnly ∧ Sees caller (origin ++ [f.name]) d.access ∧ d.name = name)) = [o] ↔
      UniqueHit (fun d => d.access ≠ .localOnly ∧ Sees caller (origin ++ [f.name]) d.access ∧ d.name = name) f.operations o :=
  Dots.I139.C673.hit_exact _ _ _

private theorem guard_some {α : Type} (q : Prop) [Decidable q] (v : Option α) (x : α) :
    (if q then v else none) = some x ↔ q ∧ v = some x := by
  by_cases h : q <;> simp [h]

theorem checkHeader_exact (lookup : Resolver) (exactLookup : LookupExact lookup)
    (a : Ast) (r : Receiver) : checkHeader lookup a = some r ↔ Header a r := by
  classical
  unfold LookupExact at exactLookup
  simp only [checkHeader, Header, Option.bind_eq_some_iff, asReceiver_some, asNominal_some,
    Dots.I139.C673.pick_eq_some, exactLookup, field_filter_exact, guard_some, Option.some.injEq]
  constructor
  · rintro ⟨rc, hrc, rr, hrr, expected, he, supplied, hs, rfl, n, hn, f, hf, hsig, rfl⟩
    exact ⟨rc, expected, n, f, hrc, hrr, he, hs, hn, hf, hsig⟩
  · rintro ⟨rc, nsite, n, f, hrc, hrr, he, hs, hn, hf, hsig⟩
    exact ⟨rc, hrc, r, hrr, nsite, he, nsite, hs, rfl, n, hn, f, hf, hsig, rfl⟩

theorem checkHead_exact (lookup : Resolver) (exactLookup : LookupExact lookup)
    (a : Ast) (body : WrittenBody) (h : Option Occurrence) :
    checkHead lookup a body = some h ↔ HeadDeclared a body h := by
  classical
  unfold LookupExact at exactLookup
  cases body with
  | truth => simp [checkHead, HeadDeclared, eq_comm]
  | perform name op =>
    simp only [checkHead, HeadDeclared, Option.bind_eq_some_iff, asFamily_some,
      Dots.I139.C673.pick_eq_some, exactLookup, op_filter_exact, guard_some, Option.some.injEq]
    constructor
    · rintro ⟨l, hl, f, hf, o, ho, hs, hr⟩
      exact ⟨l,f,o,hl,hf,ho,hs,hr.symm⟩
    · rintro ⟨l,f,o,hl,hf,ho,hs,hr⟩
      exact ⟨l,hl,f,hf,o,ho,hs,hr.symm⟩

theorem lower_exact (lookup : Resolver) (exactLookup : LookupExact lookup)
    (a : Ast) (d : Lowered a) : lower lookup a = some d ↔ Declares a d := by
  classical
  obtain ⟨i,u,h⟩ := d
  simp [lower, Declares, Option.bind_eq_some_iff, checkHeader_exact _ exactLookup,
    bind_exact, binderUpper_exact, checkHead_exact _ exactLookup, and_assoc, and_left_comm, and_comm]

theorem rows_given_lookup_correspondence (lookup : Resolver) (h : LookupExact lookup)
    (a : Ast) (rows : Positions a → Row) : meaning a rows ↔
      ∃ scheme ∈ runWith lookup a, ∃ parameters : Positions a → Row,
        scheme.instantiate parameters = rows := by
  cases l : lower lookup a with
  | none => simp [meaning, ← lower_exact _ h, l, runWith]
  | some d =>
    simp only [meaning, ← lower_exact _ h, l, Option.some.injEq, exists_eq_left', runWith,
      Option.elim_some]
    rw [← CommonRowHeadSolver.solve_all_instances_exact]
    exact (generated_exact d rows).symm

/-- All and only the declarative row assignments on the original binder
positions are recovered, including infinite-support instantiations. -/
theorem all_rows : ScopedNamedPathAllRowsI140C674 :=
  rows_given_lookup_correspondence resolve resolve_exact

theorem reject_no_solution (a : Ast) (h : run a = []) (rows : Positions a → Row) :
    ¬ meaning a rows := by
  intro hm
  have hs := (all_rows a rows).mp hm
  simp [h] at hs

end Dots.I140.C674
