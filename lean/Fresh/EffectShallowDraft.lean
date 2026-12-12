import Fresh.EffectShallowSound

/-! Infer from the arm alone. A caller can reserve its own names, but
    its payload and continuation are not required to build the scheme. -/
namespace Fresh.Effect.Shallow
open Interval Payload
open Twice (Outer)
open Scc.Constrained (after lt_after)

structure Draft where
  body : RequestBody [] .atom .atom
  outer : List Nat := []
  reserved : List Nat := []

namespace Draft
variable (b : Draft)

def used (i : Inputs) :=
  b.outer ++ b.reserved ++ b.body.typeNames ++
    (StateProblem.mk ⟨[],[]⟩ i.base i.reserved).names

def resumed (i : Inputs) := after (b.used i)
def answer (i : Inputs) := b.resumed i + 1
def localId (i : Inputs) := b.answer i + 1

theorem fresh {i j} (m : j ∈ b.used i) :
    j < b.resumed i ∧ b.resumed i < b.answer i ∧ b.answer i < b.localId i :=
  ⟨lt_after m,Nat.lt_succ_self _,Nat.lt_succ_self _⟩

def signature (i : Inputs) : ArmScope.Signature [] .atom :=
  let t := ArmScope.Port.atom (.var (b.localId i))
  ⟨b.resumed i :: b.answer i :: b.outer,EndoShape,EndoShape,.atom,.plain t t,.plain t t,
    .atom (.var (b.resumed i)),.nil,.atom (.var (b.answer i))⟩

def setting (i : Inputs) (o : Outer) (cell : Cell) (idx : cell.index = 0) :
    (b.signature i).Setting :=
  {world := fun n => ⟨cell,idx,home n,i.kind,i.unit,
    match o with | .state => none | .echo k _ => some k⟩}

def generate (i : Inputs) (o : Outer) :=
  Requirements.generate i.loop (b.signature i) (b.setting i o) b.body (b.localId i)

def Uniform (i : Inputs) (o : Outer) :=
  Requirements.Uniform i.loop (b.signature i) (b.setting i o) b.body (b.localId i)

theorem generate_exact (i o v ρ) : Payload.Holds v ρ (b.generate i o) ↔ b.Uniform i o v ρ :=
  Requirements.exact ..

end Draft

namespace Query
variable (q : Query)

def draft : Draft := ⟨q.call.body,q.outer,q.call.make.typeNames ++ q.call.rest.typeNames⟩

theorem resumed_eq (i) : q.draft.resumed i = q.resumed i := by
  simp only [Draft.resumed,Draft.used,draft,resumed,used,List.append_assoc]

theorem answer_eq (i) : q.draft.answer i = q.answer i := by
  rw [Draft.answer,answer,q.resumed_eq]

theorem local_eq (i) : q.draft.localId i = q.localId i := by
  have bound {xs : List Nat} {k : Nat} (le : ∀ j ∈ xs, j ≤ k) : xs.foldr Nat.max 0 ≤ k := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons y ys ih =>
      rw [List.foldr_cons]
      exact Nat.max_le.mpr ⟨le _ (.head _),ih fun j m => le _ (.tail _ m)⟩
  have max : ((q.fill i).names i).foldr Nat.max 0 = q.answer i := by
    apply Nat.le_antisymm
    · apply bound
      intro j h
      simp only [Invocation.names,fill,Universal.names,List.mem_append,List.mem_cons,
        List.not_mem_nil,or_false] at h
      have m : j = q.resumed i ∨ j = q.answer i ∨ j ∈ q.used i := by
        simp only [used,List.mem_append]
        simp only [or_assoc] at h
        rcases h with h|h|h|h|h|h|h|h|h <;> simp [h]
      rcases m with rfl | rfl | m
      · exact Nat.le_of_lt (q.order i).1
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (Nat.lt_trans (q.fresh m) (q.order i).1)
    · exact Nat.le_of_lt_succ (q.order i).2
  rw [Draft.localId,q.answer_eq,localId,Invocation.localId,after,max]

theorem standalone (i o) : q.draft.generate i o = (q.fill i).generate i o := by
  unfold Draft.generate Draft.setting Draft.signature
  rw [q.resumed_eq,q.answer_eq,q.local_eq]
  rfl

end Query
end Fresh.Effect.Shallow
