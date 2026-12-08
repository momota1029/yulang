import Goal.GroundCheck
import Goal.RecordUnion
import Goal.JoinShape

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ArrowUnion

open CastExtension GroundCheck

def fuse : {p : Polarity} → Ty Empty p → Ty Empty p → Ty Empty p
  | .producer,.never, r => r
  | .producer,l, .never => l
  | .producer,.arrow a u, .arrow b v => .arrow (.inter a b) (fuse u v)
  | .producer,.record l,.record r => .record (RecordUnion.common r l)
  | .producer,l,r => JoinShape.merge l r
  | .demand,l,_ => l
termination_by structural _ a _ => a

private theorem observes_union (a b : MonoTy) (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (.union a b) ↔ q.holdsAt c k a ∧ q.holdsAt c k b := by
  cases k <;> cases q <;> simp [Probe.holdsAt,Probe.step]

theorem fuse_obs (a b : MonoTy) (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (fuse a b) ↔ q.holdsAt c k a ∧ q.holdsAt c k b := by
  cases a with
  | param i => exact nomatch i
  | never => exact ⟨fun h => ⟨FunctionOrder.neverProbe _ _ _,h⟩,And.right⟩
  | arrow a0 u =>
    cases b with
    | param i => exact nomatch i
    | never => exact ⟨fun h => ⟨h,FunctionOrder.neverProbe _ _ _⟩,And.left⟩
    | arrow b0 v =>
      rw [fuse]
      cases k with
      | zero =>
        cases q <;> try (simp [Probe.holdsAt,Probe.step]; done)
        case call arg out =>
          have result := fuse_obs u v c 0 out
          simp only [Probe.holdsAt] at result ⊢
          simpa only [Probe.step,true_and] using result
      | succ depth =>
        cases q <;> try (simp [Probe.holdsAt,Probe.step]; done)
        case call arg out =>
          let accepts := fun d : Demand => ∀ p : Probe, p.holdsAt CastTable.empty depth d → p.holdsAt c depth arg
          change (accepts (.inter a0 b0) ∧ out.holdsAt c (depth+1) (fuse u v)) ↔
            (accepts a0 ∧ out.holdsAt c (depth+1) u) ∧
              (accepts b0 ∧ out.holdsAt c (depth+1) v)
          have domains : accepts (.inter a0 b0) ↔ accepts a0 ∧ accepts b0 := by
            constructor
            · intro both
              exact ⟨fun p h => both p ((Order.demand_inter_probes _ _ _ _ _).mpr (.inl h)),
                fun p h => both p ((Order.demand_inter_probes _ _ _ _ _).mpr (.inr h))⟩
            · rintro ⟨l,r⟩ p tested
              exact ((Order.demand_inter_probes _ _ _ _ _).mp tested).elim (l p) (r p)
          rw [domains,fuse_obs u v c (depth+1) out]
          exact ⟨fun ⟨⟨a,b⟩,u,v⟩ => ⟨⟨a,u⟩,⟨b,v⟩⟩,
            fun ⟨⟨a,u⟩,b,v⟩ => ⟨⟨a,b⟩,u,v⟩⟩
    | _ => exact JoinShape.merge_obs _ _ _ _ _
  | record left =>
    cases b with
    | param i => exact nomatch i
    | never => exact ⟨fun h => ⟨h,FunctionOrder.neverProbe _ _ _⟩,And.left⟩
    | record right =>
      rw [fuse]
      exact RecordUnion.obs left right c k q
    | _ => exact JoinShape.merge_obs _ _ _ _ _
  | _ =>
    cases b <;> first
      | exact ⟨fun h => ⟨h,FunctionOrder.neverProbe _ _ _⟩,And.left⟩
      | exact JoinShape.merge_obs _ _ _ _ _
      | rename_i i; exact nomatch i
termination_by nodeCount a + nodeCount b
decreasing_by all_goals subst_vars; simp [nodeCount] <;> omega

mutual
  /-- This changes only a closed observation representation used by the
  checker, never the source scheme or its fixed type. -/
  def prepare : {p : Polarity} → Ty Empty p → Ty Empty p
    | .producer,.union a b => fuse (prepare a) (prepare b)
    | .producer,.arrow a b => .arrow a (prepare b)
    | .producer,.record fs => .record (prepareRow fs)
    | _,t => t
  termination_by structural _ t => t

  def prepareRow : {p : Polarity} → RecordTy Empty p → RecordTy Empty p
    | .producer,.cons l t fs => .cons l (prepare t) (prepareRow fs)
    | _,r => r
  termination_by structural _ f => f
end

theorem demand_prepare (d : Demand) : prepare d = d := by
  cases d <;> rfl

theorem demandRow_prepare (r : RecordTy Empty .demand) : prepareRow r = r := by
  cases r <;> rfl

private def Observations {p : Polarity} (ty : Ty Empty p) : Prop :=
  ∀ (c : CastTable) (k : Nat) (q : Probe), q.holdsAt c k (prepare ty) ↔ q.holdsAt c k ty

private def Visible {p : Polarity} (fields : RecordTy Empty p) : Prop :=
  ∀ l, (fieldAt (prepareRow fields) l = (fieldAt fields l).map (prepare (p := p))) ∧
    ∀ t, fieldAt fields l = some t → Observations t

theorem observations {p : Polarity} (ty : Ty Empty p) : Observations ty := by
  apply Ty.rec (motive_1 := fun _ ty => Observations ty) (motive_2 := fun _ f => Visible f) (t := ty)
  all_goals try (intros; exact Iff.rfl)
  case union =>
    intro l r ihL ihR c k q
    simp only [prepare,fuse_obs,ihL c k q,ihR c k q,observes_union]
  case arrow =>
    intro p a r ha hr
    cases p with
    | demand => exact fun _ _ _ => Iff.rfl
    | producer =>
      intro c k q
      cases k <;> cases q <;> try exact Iff.rfl
      case zero.call arg res =>
        simpa only [prepare,Probe.holdsAt,Probe.step,true_and] using hr c 0 res
      case succ.call k arg res =>
        exact and_congr Iff.rfl (hr c (k+1) res)
  case record =>
    intro p fs fields
    cases p with
    | demand => exact fun _ _ _ => Iff.rfl
    | producer =>
      intro c k q
      cases q <;> try (cases k <;> exact Iff.rfl)
      case field label payload =>
        obtain ⟨same,child⟩ := fields label
        change Probe.holdsAt c k (.record (prepareRow fs)) (.field label payload) ↔ _
        rw [holds_field,holds_field,same]
        cases view : fieldAt fs label with
        | none => simp
        | some t =>
          have moved := child t view c k payload
          constructor
          · rintro ⟨u,delta,proof⟩
            simp at delta
            subst u
            exact ⟨t,rfl,moved.mp proof⟩
          · rintro ⟨u,delta,proof⟩
            cases delta
            exact ⟨prepare t,rfl,moved.mpr proof⟩
  case nil =>
    intro p l
    cases p <;> exact ⟨rfl,fun t found => by simp [fieldAt] at found⟩
  case cons =>
    intro p label item tail head rest l
    obtain ⟨same,lookup⟩ := rest l
    by_cases here : label=l
    · subst label
      cases p <;> refine ⟨?_,?_⟩
      all_goals try (simp [prepareRow,fieldAt,demand_prepare]; done)
      all_goals
        intro t found
        simp [fieldAt] at found
        subst t
        exact head
    · cases p with
      | producer =>
        refine ⟨?_,?_⟩
        · simpa only [prepareRow,fieldAt,ite_eq_right here] using same
        · intro t known
          exact lookup t (by simpa [fieldAt,here] using known)
      | demand =>
        refine ⟨?_,?_⟩
        · have eq : fieldAt tail l = (fieldAt tail l).map (prepare (p := .demand)) := by
            cases fieldAt tail l <;> simp [demand_prepare]
          simpa [prepareRow,fieldAt,here] using eq
        · intro t known
          exact lookup t (by simpa [fieldAt,here] using known)

  case inter => intro l r _ _ c k q; exact Iff.rfl
  all_goals intro mode; cases mode <;> simp [Observations,prepare]

theorem target_iff (source target : MonoTy) :
    Subtype source (prepare target) ↔ Subtype source target := by
  constructor
  · intro low c demand passes
    exact low c demand (fun k q requested => (observations target c k q).mpr (passes k q requested))
  · intro low c demand passes
    exact low c demand (fun k q requested => (observations target c k q).mp (passes k q requested))

end Yulang.Goal.ArrowUnion
