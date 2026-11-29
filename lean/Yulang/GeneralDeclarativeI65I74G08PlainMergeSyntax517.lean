import Yulang.GeneralDeclarativeI65I74PlainMergedEntry416

set_option maxHeartbeats 16000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWhere319 (Capture)

/-- The actual grouping is retained. Membership of a variable alone does
not identify its authored occurrence in a repeated-tag head. -/
inductive PlainTagTree517 where
  | binder (name : Nat)
  | merge (left right : PlainTagTree517)
  deriving DecidableEq

def PlainTagTree517.binders : PlainTagTree517 → List Nat
  | .binder n => [n]
  | .merge l r => l.binders ++ r.binders

def authoredPlainTagTree517 (tag : Nat) : PlainTagTree517 → Pattern
  | .binder n => .variant tag (.var n)
  | .merge l r => .join (authoredPlainTagTree517 tag l) (authoredPlainTagTree517 tag r)

def readPlainTagTree517 (tag : Nat) : Pattern → Option PlainTagTree517
  | .variant actual (.var n) => if actual = tag then some (.binder n) else none
  | .join l r => do
    let left ← readPlainTagTree517 tag l
    let right ← readPlainTagTree517 tag r
    some (.merge left right)
  | _ => none

theorem reading_a_plain_group_returns_its_original_tag_bracketing_and_all_binders517
    (tag : Nat) (tree : PlainTagTree517) :
    readPlainTagTree517 tag (authoredPlainTagTree517 tag tree) = some tree := by
  induction tree with
  | binder n => simp [readPlainTagTree517,authoredPlainTagTree517]
  | merge l r hl hr => simp [readPlainTagTree517,authoredPlainTagTree517,hl,hr]

theorem any_read_plain_group_is_the_exact_written_plain_same_tag_pattern517
    (tag : Nat) {p : Pattern} {tree : PlainTagTree517} (read : readPlainTagTree517 tag p = some tree) :
    p = authoredPlainTagTree517 tag tree := by
  cases p with
  | var => simp [readPlainTagTree517] at read
  | app => simp [readPlainTagTree517] at read
  | record => simp [readPlainTagTree517] at read
  | variant written child =>
    cases child <;> simp [readPlainTagTree517] at read
    case var n =>
      by_cases eq : written = tag
      · subst written
        simp at read
        subst tree
        rfl
      · simp [eq] at read
  | join l r =>
    change ((readPlainTagTree517 tag l).bind fun lt =>
      (readPlainTagTree517 tag r).bind fun rt => some (.merge lt rt)) = some tree at read
    obtain ⟨lt,lread,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rt,rread,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    have lEq := any_read_plain_group_is_the_exact_written_plain_same_tag_pattern517 tag lread
    have rEq := any_read_plain_group_is_the_exact_written_plain_same_tag_pattern517 tag rread
    rw [lEq,rEq]
    rfl
termination_by structural p

theorem a_plain_group_is_read_exactly_when_its_actual_authored_syntax_matches517
    (tag : Nat) (p : Pattern) (tree : PlainTagTree517) :
    readPlainTagTree517 tag p = some tree ↔ p = authoredPlainTagTree517 tag tree :=
  ⟨any_read_plain_group_is_the_exact_written_plain_same_tag_pattern517 tag,
    fun eq => eq.symm ▸ reading_a_plain_group_returns_its_original_tag_bracketing_and_all_binders517 tag tree⟩

theorem a_nominal_payload_is_not_a_plain_binder_even_if_the_tag_matches517
    (tag nominal : Nat) (args : List Pattern) :
    readPlainTagTree517 tag (.variant tag (.app nominal args)) = none := rfl

def capturesOfWholePlainTagTree517 (tree : PlainTagTree517) (whole : Capture) :
    List (Nat × Capture) :=
  tree.binders.map fun n => (n,whole)

theorem every_occurrence_uses_the_same_whole_capture_not_an_arm517
    (tree : PlainTagTree517) (whole : Capture) (i : Nat) (n : Nat) (value : Capture) :
    (capturesOfWholePlainTagTree517 tree whole)[i]? = some (n,value) ↔
      tree.binders[i]? = some n ∧ value = whole := by
  cases here : tree.binders[i]? with
  | none => simp [capturesOfWholePlainTagTree517,List.getElem?_map,here]
  | some got =>
    simp only [capturesOfWholePlainTagTree517,List.getElem?_map,here,Option.map_some,
      Option.some.injEq,Prod.mk.injEq]
    exact and_congr_right' eq_comm

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
