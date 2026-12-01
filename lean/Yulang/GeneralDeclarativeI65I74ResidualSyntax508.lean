import Yulang.GeneralDeclarativeI65I74ResidualModel508

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarationPatterns (Pattern)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeRecordResidual323 (withTail)
open CommonRoleCanonicalRows (Row)
open GeneralDeclarativeRecordSpine330 (Terminal)

def readHeadFields508 : Pattern → Option (Row Pattern × Nat)
  | .var n => some ([],n)
  | .record l v tail => (readHeadFields508 tail).map (fun (more,bind) => ((l,v)::more,bind))
  | _ => none

theorem read_head_fields_sound508
    (p : Pattern) (rows : Row Pattern) (n : Nat)
    (h : readHeadFields508 p = some (rows,n)) : HeadFields508 p rows n := by
  cases p with
  | var name =>
    obtain ⟨er,en⟩ := Prod.mk.inj (Option.some.inj h)
    subst rows
    subst n
    exact .tail name
  | record l payload tail =>
    obtain ⟨⟨fs,b⟩,read,same⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨e1,e2⟩ := Prod.mk.inj same
    subst rows
    subst n
    exact .field l payload (read_head_fields_sound508 tail fs b read)
  | app | variant | join => contradiction
termination_by structural p

theorem read_head_fields_keeps_exact_written_order_and_binder508
    (p : Pattern) (rows : Row Pattern) (n : Nat) :
    readHeadFields508 p = some (rows,n) ↔ HeadFields508 p rows n := by
  refine ⟨read_head_fields_sound508 _ _ _,?_⟩
  intro h
  induction h with
  | tail n => rfl
  | field l v rest ih => simp [readHeadFields508,ih]

def splitOriginalPrefix508 : Nat → Expr → Option (Row Expr × Expr)
  | 0,e => some ([],e)
  | n+1,.record l v e =>
    (splitOriginalPrefix508 n e).map (fun (more,ending) => ((l,v)::more,ending))
  | _+1,_ => none

theorem split_prefix_returns_exactly_the_original_physical_rhs508
    (n : Nat) (e : Expr) (fs : Row Expr) (ending : Expr)
    (h : splitOriginalPrefix508 n e = some (fs,ending)) :
    fs.length = n ∧ e = withTail fs ending := by
  induction n generalizing e fs ending with
  | zero =>
    have eq := Option.some.inj h
    cases eq
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases e <;> try contradiction
    rename_i l v tail
    obtain ⟨⟨more,t⟩,got,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨e1,e2⟩ := Prod.mk.inj eq
    subst fs
    subst ending
    obtain ⟨len,same⟩ := ih tail more t got
    exact ⟨congrArg Nat.succ len,congrArg (Expr.record l v) same⟩

theorem any_authored_physical_prefix_has_its_exact_length_cut508
    (fs : Row Expr) (ending : Expr) :
    splitOriginalPrefix508 fs.length (withTail fs ending) = some (fs,ending) := by
  induction fs with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨k,v⟩
    simp [List.length_cons,withTail,splitOriginalPrefix508,ih]

def genuineTerminal508 (endCode : Expr) : Bool :=
  match authoredEnd508 endCode with
  | .opaque _ => false
  | _ => true

theorem terminal_bit_never_turns_an_open_rhs_into_a_terminal508 (e : Expr) :
    genuineTerminal508 e = true ↔ Terminal e := by
  constructor
  · intro h
    apply any_nontagged_opaque_terminal_is_really_closed508
    intro faux
    simp [genuineTerminal508,faux] at h
  · intro h
    cases h <;> rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
