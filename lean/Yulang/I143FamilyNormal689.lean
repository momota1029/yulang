import Yulang.I143FamilyComponents689

/-! Normalize a verified mixed-tree residual by connected family
components and one lower join per component. The model set, not the
choice or numbering of representatives, is the theorem. Different
declaration IDs are an obstruction and are never unified by this pass. -/
namespace Yulang.I143.C689.FamilyNormal
open Yulang.I143.C687
open Yulang.I143.C688
open FamilyObligations (Plan Leaf obligations)
open FamilyComponents (Edge Reach labels)
open Common (Ty Subtype Equivalent)
open Yulang.Inference (Base)

def leaves : Plan n → List (Leaf n)
  | .leaf l => [l]
  | .pair a b => leaves a ++ leaves b

def edge (l : Leaf n) : Edge n := (l.refs.request.center,l.refs.handler.center)

def edges (p : Plan n) : List (Edge n) := (leaves p).map edge

def IDs (p : Plan n) : Prop :=
  ∀ l ∈ leaves p, l.refs.request.declaration = l.refs.handler.declaration

def idCheck (p : Plan n) : Bool :=
  (leaves p).all (fun l => decide (l.refs.request.declaration = l.refs.handler.declaration))

theorem id_check (p : Plan n) : idCheck p = true ↔ IDs p := by
  simp only [idCheck,List.all_eq_true,decide_eq_true_eq,IDs]

def EqualOnGroups (p : Plan n) (v : Fin n → Ty) : Prop :=
  ∀ i j, labels (edges p) i = labels (edges p) j → Equivalent (v i) (v j)

def requirement (l : Leaf n) : Option (Fin n × Base) :=
  match l.arm with
  | .literal b => some (l.refs.handler.center,b)
  | _ => none

def requirements (p : Plan n) : List (Fin n × Base) :=
  (leaves p).filterMap requirement

def joinAt (e : List (Edge n)) (demands : List (Fin n × Base)) (i : Fin n) : Ty :=
  demands.foldr (fun (k,b) next => if labels e k = labels e i then .union (.base b) next else next) .bottom

def bound (p : Plan n) (i : Fin n) : Ty := joinAt (edges p) (requirements p) i

def LowerAtSites (p : Plan n) (v : Fin n → Ty) : Prop :=
  ∀ x ∈ requirements p, Subtype (.base x.2) (v x.1)

theorem leafwise (p : Plan n) (v : Fin n → Ty) :
    obligations v p ↔ ∀ l ∈ leaves p, l.refs.Holds v ∧ l.lower v := by
  induction p with
  | leaf l => simp [leaves,obligations]
  | pair l r ihL ihR =>
    simp only [leaves,obligations,ihL,ihR]
    exact ⟨fun ⟨left,right⟩ x h => (List.mem_append.mp h).elim (left x) (right x),
      fun all => ⟨fun x h => all x (List.mem_append_left _ h),fun x h => all x (List.mem_append_right _ h)⟩⟩

theorem lower_iff_sites (p : Plan n) (v : Fin n → Ty) :
    (∀ l ∈ leaves p, l.lower v) ↔ LowerAtSites p v := by
  constructor
  · intro all x there
    have hit := List.mem_filterMap.mp there
    obtain ⟨l,hl,h⟩ := hit
    have ll := all l hl
    cases code : l.arm <;> simp only [requirement,code,Option.some.injEq,reduceCtorEq] at h
    · subst x
      simpa only [FamilyObligations.Leaf.lower,code] using ll
  · intro all l there
    cases code : l.arm <;> simp only [FamilyObligations.Leaf.lower,code]
    case literal b =>
      exact all (l.refs.handler.center,b) (List.mem_filterMap.mpr ⟨l,there,by simp [requirement,code]⟩)

theorem equivalent_along (v : Fin n → Ty) (e : List (Edge n))
    (edgeEq : ∀ x y, (x,y) ∈ e → Equivalent (v x) (v y)) {i j : Fin n}
    (path : Reach e i j) : Equivalent (v i) (v j) := by
  induction path with
  | refl => exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩
  | step h => exact edgeEq _ _ h
  | symm _ prev => exact ⟨prev.2,prev.1⟩
  | trans _ _ a b => exact Common.equivalent_trans a b

theorem joins_exact (e : List (Edge n)) (xs : List (Fin n × Base)) (i : Fin n) (target : Ty) :
    Subtype (joinAt e xs i) target ↔
      ∀ x ∈ xs, labels e x.1 = labels e i → Subtype (.base x.2) target := by
  induction xs with
  | nil =>
    exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),fun _ => CommonEffectTypeNormalisation.bottom_subtype _⟩
  | cons head tail ih =>
    change Subtype (if labels e head.1 = labels e i then .union (.base head.2) (joinAt e tail i)
      else joinAt e tail i) target ↔ _
    by_cases yes : labels e head.1 = labels e i
    · rw [ite_eq_left yes,Common.common_union_is_join,ih]
      constructor
      · rintro ⟨a,b⟩ x mem h
        rcases List.mem_cons.mp mem with eq | there
        · subst x
          exact a
        · exact b x there h
      · exact fun all => ⟨all head List.mem_cons_self yes,fun x h e => all x (List.mem_cons_of_mem _ h) e⟩
    · rw [ite_eq_right yes,ih]
      constructor
      · intro tail x mem h
        exact (List.mem_cons.mp mem).elim (fun eq => by subst x; exact False.elim (yes h)) (fun m => tail x m h)
      · exact fun all x m e => all x (List.mem_cons_of_mem _ m) e

theorem bound_same_group (p : Plan n) {i j : Fin n} (eq : labels (edges p) i = labels (edges p) j) :
    bound p i = bound p j := by
  simp only [bound,joinAt,eq]

theorem models (p : Plan n) (v : Fin n → Ty) :
    obligations v p ↔ IDs p ∧ EqualOnGroups p v ∧ ∀ i, Subtype (bound p i) (v i) := by
  constructor
  · intro holds
    have all := (leafwise p v).mp holds
    have ids : IDs p := fun l h => (all l h).1.1
    have equal : EqualOnGroups p v := by
      intro i j same
      apply equivalent_along v (edges p) _ ((FamilyComponents.labels_exact _ _ _).mp same)
      intro x y e
      obtain ⟨l,here,found⟩ := List.mem_map.mp e
      have h₁ := congrArg Prod.fst found
      have h₂ := congrArg Prod.snd found
      change l.refs.request.center = x at h₁
      change l.refs.handler.center = y at h₂
      rw [← h₁,← h₂]
      exact (all l here).1.2
    have site := (lower_iff_sites p v).mp fun l h => (all l h).2
    exact ⟨ids,equal,fun i => (joins_exact (edges p) (requirements p) i _).mpr
        fun x h same => Common.subtype_trans (site x h) (equal _ _ same).1⟩
  · rintro ⟨ids,equal,low⟩
    apply (leafwise p v).mpr
    have sites : LowerAtSites p v :=
      fun x h => (joins_exact (edges p) (requirements p) x.1 _).mp (low x.1) x h rfl
    intro l here
    have eq := FamilyComponents.edges_share (edges p) (edge l) (List.mem_map.mpr ⟨l,here,rfl⟩)
    exact ⟨⟨ids l here,equal _ _ eq⟩,(lower_iff_sites p v).mpr sites l here⟩

theorem witness_without_captures (p : Plan n) (h : IDs p) : obligations (bound p) p := by
  apply (models p _).mpr
  refine ⟨h,?_,fun _ => Common.subtype_refl _⟩
  intro i j eq
  rw [bound_same_group p eq]
  exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩

theorem feasible_without_captures (p : Plan n) :
    (∃ v, obligations v p) ↔ idCheck p = true :=
  ⟨fun ⟨v,h⟩ => (id_check p).mpr ((models p v).mp h).1,
    fun h => ⟨bound p,witness_without_captures p ((id_check p).mp h)⟩⟩

end Yulang.I143.C689.FamilyNormal
