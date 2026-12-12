import Fresh.IntervalRoleCatalog

/-!
The visible implementations are queried on the role and the input
type alone. Only after finding one identity may its associated outputs
be equated with the private centers of this occurrence.
-/
namespace Fresh.Interval.Scc.Constrained
open Named (Value Term eval)
open LetPoly (Formula outer inner weave rename)

theorem local_eval (σ τ : Named.Env) (t) :
    eval (weave σ τ) (rename inner t) = eval τ t := by
  rw [LetPoly.rename_exact,show weave σ τ ∘ inner = τ by funext i; simp]

theorem ambient_eval (σ τ : Named.Env) (t) :
    eval (weave σ τ) (rename outer t) = eval σ t := by
  rw [LetPoly.rename_exact,show weave σ τ ∘ outer = σ by funext i; simp]

namespace Guard
open Result (paramSlot assocSlot)

def equations (start : Nat) (get : Nat → Option Term) : List Nat → Option Center.System
  | [] => some []
  | k :: ks => (get k).bind fun u =>
    (equations start get ks).map fun tail =>
      .within (outer (assocSlot start k)) [rename inner u] [rename inner u] :: tail

theorem equations_exact (start get keys v σ τ) :
    (∃ cs, equations start get keys = some cs ∧ Center.Satisfies v cs (weave σ τ)) ↔
      ∀ k ∈ keys, (get k).map (eval τ) = some (σ (assocSlot start k)) := by
  induction keys with
  | nil => simp [equations,Center.Satisfies]
  | cons k ks ih =>
    rw [equations,List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨_,run,h⟩
      obtain ⟨u,hit,tail⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨cs,e,rfl⟩ := Option.map_eq_some_iff.mp tail
      obtain ⟨same,rest⟩ := List.forall_mem_cons.mp h
      simp only [Center.Meaning,Center.point,LetPoly.weave_outer,local_eval] at same
      exact ⟨by rw [same,hit]; rfl,_,e,rest⟩
    · rintro ⟨hit,cs,e,rest⟩
      obtain ⟨u,found,same⟩ := Option.map_eq_some_iff.mp hit
      rw [found,e]
      exact ⟨_,rfl,List.forall_mem_cons.mpr
        ⟨by simp only [Center.Meaning,Center.point,LetPoly.weave_outer,local_eval,same],rest⟩⟩

def Proves (r : Guard) (cat : Catalog) (v : Center.Declarations) (σ : Named.Env) (u : Value) :=
  match r.action with
  | .member _ => False
  | .field k => ∃ t, cat.evidence.field u k = some t ∧ Center.Le v t (σ r.dot.site.caller)
  | .role i t =>
    (∃ impl, Qualified.Only (cat.evidence.visible i u) impl ∧
      ∀ k ∈ t.outputs, cat.output i u impl k = some (σ (assocSlot r.start k))) ∧
    Center.Le v (t.interpret u (σ ∘ paramSlot r.start) (σ ∘ assocSlot r.start))
      (σ r.dot.site.caller)

def Holds (r : Guard) (v : Center.Declarations) (cat : Catalog) (σ : Named.Env) :=
  let u := eval σ r.dot.receiver
  cat.Covers u ∧ r.Proves cat v σ u

def discharge (r : Guard) (row : Row) : Option Center.System :=
  let assign := fun t => Center.Clause.le t (.var (outer r.dot.site.caller))
  match r.action with
  | .member _ => none
  | .field k => (row.field k).map fun t => [assign (rename inner t)]
  | .role i t =>
    (Qualified.unique (row.visible i)).bind fun impl =>
    (equations r.start (row.output i impl) t.outputs).map fun eqs =>
      assign (rename outer (t.lower r.dot.receiver r.start)) :: eqs

theorem discharge_exact (r : Guard) {cat : Catalog} {row : Row}
    (m : row ∈ cat.rows) (v σ τ) (eq : eval σ r.dot.receiver = eval τ row.head) :
    (∃ cs, r.discharge row = some cs ∧ Center.Satisfies v cs (weave σ τ)) ↔
      r.Proves cat v σ (eval τ row.head) := by
  obtain ⟨visible,field,output⟩ := cat.agrees m τ
  unfold discharge Proves
  dsimp only
  cases r.action with
  | member => simp
  | field k =>
    dsimp only
    rw [← field]
    cases row.field k <;>
      simp [Center.Satisfies,Center.Meaning,local_eval,eval]
  | role i t =>
    dsimp only
    simp only [← visible,← output]
    constructor
    · rintro ⟨_,run,h⟩
      obtain ⟨j,only,tail⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨cs,hit,rfl⟩ := Option.map_eq_some_iff.mp tail
      obtain ⟨le,rest⟩ := List.forall_mem_cons.mp h
      simp only [Center.Meaning,ambient_eval,Result.lower_exact,eq,eval,LetPoly.weave_outer] at le
      exact ⟨⟨j,(Qualified.unique_exact _ _).mp only,
        (equations_exact _ _ _ _ _ _).mp ⟨_,hit,rest⟩⟩,le⟩
    · rintro ⟨⟨j,only,eqs⟩,le⟩
      obtain ⟨cs,hit,h⟩ := (equations_exact _ _ _ v _ _).mpr eqs
      rw [(Qualified.unique_exact _ _).mpr only,Option.bind_some,hit]
      exact ⟨_,rfl,List.forall_mem_cons.mpr
        ⟨by simpa only [Center.Meaning,ambient_eval,Result.lower_exact,eq,eval,
          LetPoly.weave_outer] using le,h⟩⟩

theorem role_exact {r : Guard} {i t} (fixed : r.action = .role i t) (v cat σ) :
    r.Holds v cat σ ↔ cat.Covers (eval σ r.dot.receiver) ∧
      (∃ j, Qualified.Only (cat.evidence.visible i (eval σ r.dot.receiver)) j ∧
        ∀ k ∈ t.outputs, cat.output i (eval σ r.dot.receiver) j k = some (σ (assocSlot r.start k))) ∧
      Center.Le v (t.interpret (eval σ r.dot.receiver) (σ ∘ paramSlot r.start)
        (σ ∘ assocSlot r.start)) (σ r.dot.site.caller) := by
  simp only [Holds,Proves,fixed]

theorem field_exact {r : Guard} {k} (fixed : r.action = .field k) (v cat σ) :
    r.Holds v cat σ ↔ cat.Covers (eval σ r.dot.receiver) ∧
      ∃ u, cat.evidence.field (eval σ r.dot.receiver) k = some u ∧
        Center.Le v u (σ r.dot.site.caller) := by
  simp only [Holds,Proves,fixed]

end Guard
end Fresh.Interval.Scc.Constrained
