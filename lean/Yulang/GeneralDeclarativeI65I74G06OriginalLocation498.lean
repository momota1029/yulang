import Yulang.GeneralDeclarativeI65I74G06OpenPattern498

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarationPatterns (normalize)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400)
open RetainedFull445 (FullProblem)
open CandidateTape485 (rosterCell485 roster_cell_reads_exactly_its_two_original_slots485)

structure G06Location498 where
  index : Nat
  headArgument : Nat
  binder : Nat
  clauseIndex : Nat
  whereArgument : Nat
  deriving DecidableEq

def G06OriginalSite498.location {p : FullProblem} (a : G06OriginalSite498 p) : G06Location498 :=
  ⟨a.index,a.headArgument,a.binder,a.clauseIndex,a.whereArgument⟩

/-- No checked head, closed output, ready marker, or post-selection
permission is read from this raw index. The frame is an input. -/
def readG06OriginalLocation498 (p : FullProblem)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (loc : G06Location498) :
    Option (G06OriginalSite498 p) :=
  if actual : rosterCell485 p loc.index = some (f.ordinal,f.decl) then
    match headAt : f.decl.head[loc.headArgument]? with
    | none => none
    | some head =>
      match clauseAt : f.decl.requirements[loc.clauseIndex]? with
      | none => none
      | some clause =>
        match patternAt : clause.arguments[loc.whereArgument]? with
        | none => none
        | some arg =>
          if openUse : checkNormalizedWhereOpenUse498 head arg loc.binder = true then
            match childAt : (frameWhereKids400 f)[loc.clauseIndex]? with
            | none => none
            | some child =>
              match argAt : child.demand.arguments[loc.whereArgument]? with
              | none => none
              | some captured =>
                let proof := (check_normalized_open_where_use_exact498 ..).mp openUse
                some ⟨loc.index,f,(roster_cell_reads_exactly_its_two_original_slots485 ..).mp actual,
                  loc.headArgument,head,headAt,loc.binder,proof.1,loc.clauseIndex,clause,clauseAt,
                  loc.whereArgument,arg,patternAt,proof.2,child,childAt,captured,argAt⟩
          else none
  else none

theorem every_actual_open_site_is_returned_from_its_own_location498
    {p : FullProblem} (a : G06OriginalSite498 p) :
    readG06OriginalLocation498 p a.frame a.location = some a := by
  rcases a with ⟨i,f,roster,j,head,headAt,binder,openAt,k,clause,clauseAt,l,pat,patAt,uses,child,childAt,arg,argAt⟩
  have sameCell := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr roster
  have openUse := (check_normalized_open_where_use_exact498 ..).mpr ⟨openAt,uses⟩
  change readG06OriginalLocation498 p f ⟨i,j,binder,k,l⟩ = _
  unfold readG06OriginalLocation498
  rw [dite_eq_left sameCell]
  split
  · rename_i hp
    rw [headAt] at hp
    contradiction
  · rename_i h eqHead
    have same := Option.some.inj (eqHead.symm.trans headAt)
    subst h
    split
    · rename_i wrong
      rw [clauseAt] at wrong
      contradiction
    · rename_i c cd
      have same := Option.some.inj (cd.symm.trans clauseAt)
      subst c
      split
      · rename_i wrong
        rw [patAt] at wrong
        contradiction
      · rename_i x xd
        have same := Option.some.inj (xd.symm.trans patAt)
        subst x
        rw [dite_eq_left openUse]
        split
        · rename_i wrong
          rw [childAt] at wrong
          contradiction
        · rename_i e ed
          have same := Option.some.inj (ed.symm.trans childAt)
          subst e
          split
          · rename_i wrong
            rw [argAt] at wrong
            contradiction
          · rename_i v vd
            have same := Option.some.inj (vd.symm.trans argAt)
            subst v
            rfl

theorem exact_location_does_not_modify_the_given_authored_frame498
    {p : FullProblem} {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    {loc : G06Location498} {a : G06OriginalSite498 p}
    (read : readG06OriginalLocation498 p f loc = some a) :
    a.frame = f ∧ a.location = loc := by
  unfold readG06OriginalLocation498 at read
  split at read
  · split at read
    · contradiction
    · split at read
      · contradiction
      · split at read
        · contradiction
        · split at read
          · split at read
            · contradiction
            · split at read
              · contradiction
              · cases Option.some.inj read
                exact ⟨rfl,by cases loc; rfl⟩
          · contradiction
  · contradiction

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
