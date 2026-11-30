import Yulang.GeneralDeclarativeI65I74G21DegenerateAuthoredRow541

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (RowTerm)

def authoredRowWrittenName541 : RowTerm Nat → Nat → Prop
  | .empty,_ => False
  | .var n,k => k = n
  | .join a b,k => authoredRowWrittenName541 a k ∨ authoredRowWrittenName541 b k

def AtomicAuthoredRow541.names : AtomicAuthoredRow541 → Nat → Prop
  | .empty,_ => False
  | .named x,k => k = x

theorem exact_written_name_support_determines_the_atomic_row541
    {a b : AtomicAuthoredRow541} (same : ∀ k, a.names k ↔ b.names k) : a = b := by
  cases a with
  | empty =>
    cases b with
    | empty => rfl
    | named y => exact False.elim ((same y).mpr rfl)
  | named x =>
    cases b with
    | empty => exact False.elim ((same x).mp rfl)
    | named y => exact congrArg AtomicAuthoredRow541.named ((same x).mp rfl)

theorem an_atomic_join_collapses_iff_its_exact_written_name_set_is_atomic541
    (a b q : AtomicAuthoredRow541) :
    collapseSingletonAuthoredJoin541 a b = some q ↔ ∀ k, a.names k ∨ b.names k ↔ q.names k := by
  have asSingle (x q : AtomicAuthoredRow541) :
      some x = some q ↔ ∀ k, x.names k ↔ q.names k := by
    constructor
    · intro same k
      cases Option.some.inj same
      exact Iff.rfl
    · intro h
      exact congrArg some (exact_written_name_support_determines_the_atomic_row541 h)
  cases a with
  | empty => simpa [collapseSingletonAuthoredJoin541,AtomicAuthoredRow541.names] using asSingle b q
  | named x =>
    cases b with
    | empty => simpa [collapseSingletonAuthoredJoin541,AtomicAuthoredRow541.names] using asSingle (.named x) q
    | named y =>
      by_cases eq : x = y
      · subst y
        simpa [collapseSingletonAuthoredJoin541,AtomicAuthoredRow541.names] using asSingle (.named x) q
      · constructor
        · simp [collapseSingletonAuthoredJoin541,eq]
        · intro h
          have impossible : False := by
            cases q with
            | empty => exact (h x).mp (Or.inl rfl)
            | named z =>
              have first : x = z := (h x).mp (Or.inl rfl)
              have last : y = z := (h y).mp (Or.inr rfl)
              exact eq (first.trans last.symm)
          exact False.elim impossible

theorem any_subsupport_of_an_atomic_written_row_has_an_exact_atomic_representative541
    (S : Nat → Prop) {q : AtomicAuthoredRow541}
    (within : ∀ k, S k → q.names k) :
    ∃ a : AtomicAuthoredRow541, ∀ k, S k ↔ a.names k := by
  cases q with
  | empty => exact ⟨.empty,fun k => ⟨within k,False.elim⟩⟩
  | named n =>
    classical
    by_cases has : S n
    · refine ⟨.named n,fun k => ⟨within k,?_⟩⟩
      rintro rfl
      exact has
    · refine ⟨.empty,fun k => ⟨?_,False.elim⟩⟩
      intro present
      have same : k = n := within k present
      subst k
      exact has present

theorem the_degenerate_authored_row_reader_accepts_exactly_empty_or_one_written_name541
    (r : RowTerm Nat) (q : AtomicAuthoredRow541) :
    readDegenerateAuthoredRow541 r = some q ↔
      ∀ k, authoredRowWrittenName541 r k ↔ q.names k := by
  induction r generalizing q with
  | var n =>
    constructor
    · intro h
      cases Option.some.inj h
      intro k
      rfl
    · intro all
      exact congrArg some (exact_written_name_support_determines_the_atomic_row541
        (a:=.named n) all)
  | empty =>
    constructor
    · intro h
      cases Option.some.inj h
      intro k
      rfl
    · intro all
      exact congrArg some (exact_written_name_support_determines_the_atomic_row541
        (a:=.empty) all)
  | join a b ihA ihB =>
    constructor
    · intro h
      unfold readDegenerateAuthoredRow541 at h
      obtain ⟨x,gotX,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y,gotY,combined⟩ := Option.bind_eq_some_iff.mp rest
      intro k
      change (authoredRowWrittenName541 a k ∨ authoredRowWrittenName541 b k) ↔ _
      rw [(ihA x).mp gotX k,(ihB y).mp gotY k]
      exact (an_atomic_join_collapses_iff_its_exact_written_name_set_is_atomic541 x y q).mp combined k
    · intro support
      obtain ⟨x,ax⟩ := any_subsupport_of_an_atomic_written_row_has_an_exact_atomic_representative541
        (authoredRowWrittenName541 a) (fun k h => (support k).mp (Or.inl h))
      obtain ⟨y,byy⟩ := any_subsupport_of_an_atomic_written_row_has_an_exact_atomic_representative541
        (authoredRowWrittenName541 b) (fun k h => (support k).mp (Or.inr h))
      have joined := (an_atomic_join_collapses_iff_its_exact_written_name_set_is_atomic541 x y q).mpr
        (fun k => by
          rw [←ax k,←byy k]
          exact support k)
      simp only [readDegenerateAuthoredRow541,(ihA x).mpr ax,(ihB y).mpr byy]
      exact joined

end Yulang.G21OriginalKind535
