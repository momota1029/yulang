import Fresh.IntervalMethodLet
import Fresh.Qualified

/-!
One terminal dot on the output of a group. A direct member is part
of the recursive dependency problem. If that site has no provider,
a role or a field is recorded on the receiver exported by the group.
The latter forms introduce no new method-body edges in the group.
-/
namespace Fresh.Interval.Method

inductive ActionOf (α : Type) where
  | member (m : Member)
  | role (id : Nat) (result : α)
  | field (key : String)
  deriving DecidableEq, Repr

abbrev Action := ActionOf Base

structure Query where
  group : Block
  receiver : Binding
  caller : Nat
  key : String
  scope : Qualified.Scope

structure Frozen where
  action : Action
  code : Export

namespace Query

def site (q : Query) : Site := ⟨q.caller,q.receiver.root,q.key⟩

def linked (q : Query) : Block := { q.group with sites := q.site :: q.group.sites }

/-- A field demand is available for an unknown receiver only. In
    particular a lower bound on a concrete nominal type is not a
    license to project a field from the payload of that type. -/
def known (g : Constraints) (i : Nat) :=
  g.any fun (a,b) => decide (b = .hole i) && match a with
    | .hole _ => false
    | _ => true

end Query

namespace Block
open Query (known)

def Unknown (p : Block) (slot : Nat) :=
  ∃ g, p.Closed g ∧ ∀ a, (a,Refine.I.hole slot) ∈ g → ∃ i, a = .hole i

theorem unknown_exact (p : Block) (slot : Nat) :
    known p.discover slot = false ↔ p.Unknown slot := by
  rw [known,List.any_eq_false]
  constructor
  · intro h
    refine ⟨_,p.closed,?_⟩
    intro a m
    have e := h (a,.hole slot) m
    cases a <;> simp_all
  · rintro ⟨g,cl,h⟩ ⟨a,b⟩ mem
    by_cases eq : b = .hole slot
    · subst b
      obtain ⟨i,rfl⟩ := h a (Block.least cl mem)
      simp
    · simp [eq]

def NoMember (p : Block) (s : Site) := ∀ m, ¬ p.Candidate s m

def Selected (p : Block) (s : Site) (scope : Qualified.Signatures α) : ActionOf α → Prop
  | .member m => p.Picks s m
  | .role i b => p.NoMember s ∧ Qualified.Only (scope.roles s.key) i ∧
      b = scope.result i s.key
  | .field k => p.NoMember s ∧ scope.roles s.key = [] ∧ p.Unknown s.recv ∧ k = s.key

def select (p : Block) (s : Site) (scope : Qualified.Signatures α) : Option (ActionOf α) :=
  if (p.possible p.discover s).isEmpty then
    if (scope.roles s.key).isEmpty then
      if known p.discover s.recv then none else some (.field s.key)
    else
      (Qualified.unique (scope.roles s.key)).map (fun i => .role i (scope.result i s.key))
  else
    (p.pick s).map .member

theorem no_member (p : Block) (s : Site) :
    (p.possible p.discover s).isEmpty = true ↔ p.NoMember s := by
  simp only [NoMember,← Block.candidates_exact]
  cases p.possible p.discover s with
  | nil => simp
  | cons a xs => exact ⟨by simp,fun h => False.elim (h a List.mem_cons_self)⟩

theorem select_exact (p : Block) (s : Site) (scope : Qualified.Signatures α) (a) :
    p.select s scope = some a ↔ p.Selected s scope a := by
  unfold select
  letI : Decidable (p.NoMember s) := decidable_of_iff _ (no_member p s)
  simp only [no_member]
  simp only [List.isEmpty_iff]
  by_cases none : p.NoMember s
  · have no (m) : ¬ p.Picks s m := fun h => none m h.1
    rw [ite_eq_left none]
    by_cases empty : scope.roles s.key = []
    · rw [ite_eq_left empty]
      cases a <;> cases h : known p.discover s.recv <;>
        simp [Selected,none,no,empty,Qualified.Only,← unknown_exact,h,eq_comm]
    · rw [ite_eq_right empty]
      cases a <;> simp [Selected,none,no,empty,Option.map_eq_some_iff,Qualified.unique_exact]
      constructor
      · rintro ⟨_,one,⟨rfl,eq⟩⟩
        exact ⟨one,eq.symm⟩
      · rintro ⟨one,rfl⟩
        exact ⟨_,one,rfl,rfl⟩
  · rw [ite_eq_right none]
    cases a <;> simp [Selected,none,Option.map_eq_some_iff,Block.pick_exact]

end Block

namespace Query

def Unknown (q : Query) := q.linked.Unknown q.receiver.root
def NoMember (q : Query) := q.linked.NoMember q.site
def Selected (q : Query) := q.linked.Selected q.site q.scope
def select (q : Query) := q.linked.select q.site q.scope

theorem unknown_exact (q : Query) :
    known q.linked.discover q.receiver.root = false ↔ q.Unknown :=
  Block.unknown_exact _ _

theorem no_member (q : Query) :
    (q.linked.possible q.linked.discover q.site).isEmpty = true ↔ q.NoMember :=
  Block.no_member _ _

theorem select_exact (q : Query) (a) : q.select = some a ↔ q.Selected a :=
  Block.select_exact _ _ _ _

def program (q : Query) : Action → Block
  | .member _ => q.linked
  | _ => q.group

def binding (q : Query) : Action → Binding
  | .member _ => {q.receiver with root := q.caller}
  | _ => q.receiver

def freeze (q : Query) : Option Frozen :=
  q.select.bind fun a => ((q.program a).infer (q.binding a)).map (Frozen.mk a)

theorem freeze_exact (q : Query) (x : Frozen) : q.freeze = some x ↔
    q.Selected x.action ∧ (q.program x.action).infer (q.binding x.action) = some x.code := by
  constructor
  · intro h
    obtain ⟨a,ha,run⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp run
    exact ⟨(select_exact _ _).mp ha,he⟩
  · rintro ⟨choice,ok⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,(select_exact _ _).mpr choice,
      Option.map_eq_some_iff.mpr ⟨_,ok,rfl⟩⟩

theorem principal (q : Query) (a ρ t) :
    (∃ x, q.freeze = some x ∧ x.action = a ∧
      LetPoly.Offers x.code.scheme q.group.variance ρ t) ↔
    q.Selected a ∧ (q.program a).Instance (q.binding a) ρ t := by
  have same : (q.program a).variance = q.group.variance := by cases a <;> rfl
  rw [← Block.principal]
  constructor
  · rintro ⟨x,run,eq,offers⟩
    rw [← same] at offers
    obtain ⟨choice,ok⟩ := (freeze_exact _ _).mp run
    rw [eq] at choice ok
    exact ⟨choice,x.code,ok,offers⟩
  · rintro ⟨choice,x,ok,o⟩
    rw [same] at o
    exact ⟨⟨a,x⟩,(freeze_exact _ _).mpr ⟨choice,ok⟩,rfl,o⟩

end Query
end Fresh.Interval.Method
