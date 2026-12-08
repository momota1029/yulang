import Goal.SubtypeWitness
import Goal.Lexical
import Goal.SharedFields

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.JoinCallableProposal

open Lexical

/-- Count the callable arms of a written producer join. The empty join
(built out of bottom leaves) does not itself identify a callable input.
A parameter or any other non-callable written leaf defers this proposal. -/
def arrowLeaves {α : Type} : Ty α .producer → Option Nat
  | .never => some 0
  | .arrow _ _ => some 1
  | .union l r => do
    let a ← arrowLeaves l
    let b ← arrowLeaves r
    some (a+b)
  | _ => none

def joinedArgumentKey {n : Nat} : Bound (Fin n) → Option (Fin n)
  | .accepts p@(.union _ _) (.param k) =>
    if (arrowLeaves p).any (fun n => 2 ≤ n) then some k else none
  | _ => none

private def install {n : Nat} (a : Assignment n) (key : Fin n)
    (value : MonoTy) : Assignment n :=
  fun p i => if i.val = key.val then
    match p with
    | .producer => value
    | .demand => PolarView.demandView value
  else a p i

private theorem install_compatible {n : Nat} (a : Assignment n) (key : Fin n)
    (value : MonoTy) (good : Intro.Compatible a) :
    Intro.Compatible (install a key value) := by
  intro i c depth q seen
  by_cases here : i.val = key.val
  · simp only [install, here, ite_true] at seen ⊢
    exact PolarView.demandView_guarantees _ _ _ _ seen
  · simp only [install, here, ite_false] at seen ⊢
    exact good _ _ _ _ seen

/-- Seed one common callable view before any identity relay. The simple
arrow is a guess, not an assertion that every joined function accepts it. -/
def seed {n : Nat} (a : Assignment n) (b : Bound (Fin n)) : Assignment n :=
  match joinedArgumentKey b with
  | none => a
  | some i => install a i (.arrow .any .any)

private theorem seed_compatible {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (good : Intro.Compatible a) : Intro.Compatible (seed a b) := by
  unfold seed
  split
  · exact good
  · exact install_compatible _ _ _ good

/-- The shared formal slot has both polarities in the written identity
edge. Replay the same callable at the formal and result endpoints;
never change the actual producer/demand constraints or returned scheme. -/
def replay {n : Nat} (a : Assignment n) : Bound (Fin n) → Assignment n
  | .subtype (.arrow (.param formal) (.param result)) (.arrow (.param input) (.param output)) =>
    if formal.val = result.val then
      match a .producer input with
      | f@(.arrow _ _) | f@(.record _) => install (install a formal f) output f
      | _ => a
    else a
  | _ => a

private theorem replay_compatible {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (good : Intro.Compatible a) : Intro.Compatible (replay a b) := by
  unfold replay
  split
  · split
    · split <;> first | exact install_compatible _ _ _ (install_compatible _ _ _ good) | exact good
    · exact good
  · exact good

private theorem fold_compatible {n : Nat} (f : Assignment n → Bound (Fin n) → Assignment n)
    (step : ∀ a b, Intro.Compatible a → Intro.Compatible (f a b))
    (bounds : List (Bound (Fin n))) (a : Assignment n) (good : Intro.Compatible a) :
    Intro.Compatible (bounds.foldl f a) := by
  induction bounds generalizing a with
  | nil => exact good
  | cons b bs ih => exact ih _ (step _ _ good)

def propose (s : Scheme) (initial : Assignment s.parameters) : Assignment s.parameters :=
  s.bounds.foldl replay (s.bounds.foldl seed initial)

theorem propose_compatible (s : Scheme) (initial : Assignment s.parameters)
    (good : Intro.Compatible initial) : Intro.Compatible (propose s initial) :=
  fold_compatible replay replay_compatible _ _ (fold_compatible seed seed_compatible _ _ good)

/-- A second candidate keeps the common domain discovered from the
actual callable branches. Its result view is top only for this witness;
every original bound and the original result scheme are retained. -/
def seedCommon {n : Nat} (a : Assignment n) (b : Bound (Fin n)) : Assignment n :=
  match b,joinedArgumentKey b with
  | .accepts actual _,some i =>
    match ArrowUnion.prepare (actual.subst a) with
    | .arrow d _ => install a i (.arrow d .any)
    | _ => a
  | _,_ => a

private theorem seed_common_compatible {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (valid : Intro.Compatible a) : Intro.Compatible (seedCommon a b) := by
  unfold seedCommon
  split
  · split
    · exact install_compatible _ _ _ valid
    · exact valid
  · exact valid

def proposeCommon (s : Scheme) (initial : Assignment s.parameters) : Assignment s.parameters :=
  s.bounds.foldl replay (s.bounds.foldl seedCommon initial)

theorem propose_common_compatible (s : Scheme) (initial : Assignment s.parameters)
    (valid : Intro.Compatible initial) : Intro.Compatible (proposeCommon s initial) :=
  fold_compatible replay replay_compatible _ _
    (fold_compatible seedCommon seed_common_compatible _ _ valid)

def recordLeaves {α : Type} : Ty α .producer → Option Nat
  | .never => some 0
  | .record _ => some 1
  | .union l r => do
      let a ← recordLeaves l
      let b ← recordLeaves r
      some (a+b)
  | _ => none

def joinedRecordKey {n : Nat} : Bound (Fin n) → Option (Fin n)
  | .accepts p@(.union _ _) (.param k) =>
    if (recordLeaves p).any (fun n => 2 ≤ n) then some k else none
  | _ => none

/-- The first normalization exposes the common record. That operation can
leave new joins in the payloads; the second exposes callable fields for
the existing application replay. This is only a candidate assignment. -/
def seedRecord {n : Nat} (a : Assignment n) (b : Bound (Fin n)) : Assignment n :=
  match b,joinedRecordKey b with
  | .accepts source _,some key =>
    match ArrowUnion.prepare (ArrowUnion.prepare (source.subst a)) with
    | record@(.record _) => install a key record
    | _ => a
  | _,_ => a

private theorem seed_record_compatible {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (valid : Intro.Compatible a) : Intro.Compatible (seedRecord a b) := by
  unfold seedRecord
  split
  · split
    · exact install_compatible _ _ _ valid
    · exact valid
  · exact valid

def proposeRecord (s : Scheme) (initial : Assignment s.parameters) : Assignment s.parameters :=
  s.bounds.foldl replay (s.bounds.foldl seedRecord initial)

theorem propose_record_compatible (s : Scheme) (initial : Assignment s.parameters)
    (valid : Intro.Compatible initial) : Intro.Compatible (proposeRecord s initial) :=
  fold_compatible replay replay_compatible _ _
    (fold_compatible seedRecord seed_record_compatible _ _ valid)

/-- Propagate first-visible fields of the concrete incoming record
through a written formal demand. This only installs coherent candidates:
omitted fields and conflicts are still checked in the original packet. -/
def learnFormal {n : Nat} : Nat → Assignment n → Ty (Fin n) .demand → MonoTy → Assignment n
  | 0,a,_,_ => a
  | fuel+1,a,need,actual =>
    match need,ArrowUnion.prepare actual with
    | .param i,t => install a i t
    | .inter l r,t => learnFormal fuel (learnFormal fuel a l t) r t
    | .record requirement,.record fields =>
      (SharedRecordCertificate.fieldLabels requirement).foldl (fun before label =>
        match SharedRecordCertificate.readField requirement label, CastExtension.fieldAt fields label with
        | some wants,some supplied => learnFormal fuel before wants supplied
        | _,_ => before) a
    | _,_ => a

private theorem learn_compatible {n : Nat} (fuel : Nat) (a : Assignment n)
    (need : Ty (Fin n) .demand) (actual : MonoTy) (good : Intro.Compatible a) :
    Intro.Compatible (learnFormal fuel a need actual) := by
  induction fuel generalizing a need actual with
  | zero => exact good
  | succ fuel ih =>
    unfold learnFormal
    split
    · exact install_compatible _ _ _ good
    · exact ih _ _ _ (ih _ _ _ good)
    · rename_i requirement fields _
      have step (before : Assignment n) (label : Nat) (ok : Intro.Compatible before) :
          Intro.Compatible (match SharedRecordCertificate.readField requirement label,
              CastExtension.fieldAt fields label with
            | some wants,some supplied => learnFormal fuel before wants supplied
            | _,_ => before) := by
        split
        · exact ih _ _ _ ok
        · exact ok
      generalize SharedRecordCertificate.fieldLabels requirement = labels
      induction labels generalizing a with
      | nil => exact good
      | cons label tail iterate => exact iterate _ (step _ _ good)
    · exact good

def relayFormalRecord {n : Nat} (a : Assignment n) : Bound (Fin n) → Assignment n
  | .subtype (.arrow input result) (.arrow (.param slot) (.param out)) =>
    match a .producer slot with
    | supplied@(.record _) =>
      let aligned := learnFormal (GroundCheck.nodeCount input) a input supplied
      install aligned out (result.subst aligned)
    | _ => a
  | _ => a

theorem relay_formal_record_compatible {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (valid : Intro.Compatible a) : Intro.Compatible (relayFormalRecord a b) := by
  unfold relayFormalRecord
  split
  · split
    · exact install_compatible _ _ _ (learn_compatible _ _ _ _ valid)
    · exact valid
  · exact valid

def eligibleRecord (s : Scheme) : Bool :=
  s.parameters ≤ 64 && s.bounds.length ≤ 64 &&
    s.bounds.any (fun bound => (joinedRecordKey bound).isSome)

def eligible (s : Scheme) : Bool :=
  s.parameters ≤ 128 && s.bounds.length ≤ 96 &&
    s.bounds.any (fun edge => (joinedArgumentKey edge).isSome)

end Yulang.Goal.JoinCallableProposal
