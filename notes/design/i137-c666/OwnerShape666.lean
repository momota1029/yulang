import RootSelection666

namespace Dots.I137.C666.OwnerShape

inductive Role where
  | bindingBody | chain | paren | field | argument | other
  deriving DecidableEq, Repr

structure Span where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

inductive Tree where
  | node (kind : Role) (span : Span) (children : List Tree)
  deriving Repr

def role : Tree → Role | .node k _ _ => k
def direct : Tree → List Tree | .node _ _ cs => cs

structure Triple where
  receiver : Span
  field : Span
  argument : Span
  deriving DecidableEq, Repr

def Inside (w : Span) (t : Triple) : Prop :=
  w.lo < t.receiver.lo ∧ t.receiver.lo < t.receiver.hi ∧
  t.receiver.hi = t.field.lo ∧ t.field.lo < t.field.hi ∧
  t.field.hi < t.argument.lo ∧ t.argument.lo < t.argument.hi ∧ t.argument.hi = w.hi

instance (w : Span) (t : Triple) : Decidable (Inside w t) := by
  unfold Inside
  infer_instance

def onlySome : List α → Option α
  | [a] => some a
  | _ => none

def inspect (owner : Tree) (w : Span) : Option Triple :=
  match onlySome ((direct owner).filter (fun child => role child == .bindingBody)) with
  | some (.node .bindingBody _ [
      .node .chain _ [
        .node .paren r _,
        .node .field f _,
        .node .argument a [
          .node .chain _ [
            .node .paren g _
          ]
        ]
      ]
    ]) =>
    let result := Triple.mk r f a
    if g = a ∧ Inside w result then some result else none
  | _ => none

theorem singleton_mem_iff (xs : List α) (x : α) :
    xs = [x] ↔ x ∈ xs ∧ (∀ a ∈ xs, a = x) ∧ xs.Nodup := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨present,only,nd⟩
    cases xs with
    | nil => simp at present
    | cons a rest =>
      have ea := only a (by simp)
      subst a
      cases rest with
      | nil => rfl
      | cons b bs =>
        have eb := only b (by simp)
        subst b
        simp at nd

/-- The direct body occurs once, not just as a unique tree value. -/
def ExactBody (owner picked : Tree) : Prop :=
  picked ∈ direct owner ∧ (∀ c ∈ direct owner, role c = .bindingBody → c = picked) ∧
  ((direct owner).filter (fun child => role child == .bindingBody)).Nodup

theorem only_body_iff (owner picked : Tree) (h : role picked = .bindingBody) :
    onlySome ((direct owner).filter (fun child => role child == .bindingBody)) = some picked ↔
      ExactBody owner picked := by
  have hs (l : List Tree) : onlySome l = some picked ↔ l = [picked] := by
    cases l with
    | nil => simp [onlySome]
    | cons a tail => cases tail <;> simp [onlySome]
  rw [hs,singleton_mem_iff]
  simp [ExactBody,h]

theorem independent_body_intro (owner : Tree) (w : Span) (r : Triple)
    (h : ∃ bodySpan chainSpan innerSpan recvChildren fieldChildren argChildren,
      ExactBody owner (.node .bindingBody bodySpan [
        .node .chain chainSpan [
          .node .paren r.receiver recvChildren,.node .field r.field fieldChildren,
          .node .argument r.argument [.node .chain innerSpan [.node .paren r.argument argChildren]]
        ]
      ]) ∧ Inside w r) :
    inspect owner w = some r := by
  rcases h with ⟨b,c,i,rs,fs,as,hb,hi⟩
  unfold inspect
  rw [(only_body_iff _ _ rfl).mpr hb]
  cases r
  simp_all

theorem inspect_shape_exact (owner : Tree) (w : Span) (r : Triple) :
    inspect owner w = some r ↔
    ∃ bodySpan chainSpan innerSpan recvChildren fieldChildren argChildren,
      ExactBody owner (.node .bindingBody bodySpan [
        .node .chain chainSpan [
          .node .paren r.receiver recvChildren,.node .field r.field fieldChildren,
          .node .argument r.argument [.node .chain innerSpan [.node .paren r.argument argChildren]]
        ]
      ]) ∧ Inside w r := by
  constructor
  · intro h
    unfold inspect at h
    split at h
    · rename_i x b c rs rc fs fc aa i gg ac only
      dsimp at h
      split at h
      · rename_i pair
        obtain ⟨gEq,within⟩ := pair
        subst gg
        have result : Triple.mk rs fs aa = r := Option.some.inj h
        subst r
        refine ⟨b,c,i,rc,fc,ac,?_,within⟩
        exact (only_body_iff _ _ rfl).mp only
      · contradiction
    · contradiction
  · exact independent_body_intro _ _ _

#print axioms singleton_mem_iff
#print axioms only_body_iff
#print axioms independent_body_intro
#print axioms inspect_shape_exact

end Dots.I137.C666.OwnerShape
