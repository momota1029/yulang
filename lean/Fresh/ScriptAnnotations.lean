import Fresh.ScriptClauseInference

/-! §4.2. A declared value type fixes a port in both directions.
    Before dropping incoming dependencies from the public scheme,
    propagate its upper bound to each producer. This uses an arbitrary
    finite alphabet of disjoint atoms. Row variables are unrestricted. -/
namespace Fresh.Effect.ScriptRows.Annotations
open Interval.UnionFlow OpenRecord Clauses
variable {α κ : Type} [DecidableEq α] [DecidableEq κ] {n : Nat}

abbrev Pin (α : Type) := Nat × List α

variable (alphabet : List α)

def cut (p : Interval.UnionFlow.System α) (a : Pin α) : Interval.UnionFlow.System α :=
  let before := (p.edges.filter fun e => decide (e.2 = a.1)).map Prod.fst
  let excluded := alphabet.filter fun k => decide (k ∉ a.2)
  { seeds := p.seeds ++ a.2.map (a.1,·)
    edges := p.edges.filter fun e => decide (e.2 ≠ a.1)
    bans := p.bans ++ (a.1 :: before).flatMap fun i => excluded.map (i,·) }

def Fixed (s : Interval.UnionFlow.Env α) (a : Pin α) :=
  ∀ k, s a.1 k ↔ k ∈ a.2

variable (covers : ∀ k, k ∈ alphabet)
include covers

theorem models (p : Interval.UnionFlow.System α) (a : Pin α) (s : Interval.UnionFlow.Env α) :
    Models (cut alphabet p a) s ↔ Models p s ∧ Fixed s a := by
  have bans (i : Nat) (k : α) (miss : k ∉ a.2) (src : i = a.1 ∨ (i,a.1) ∈ p.edges) :
      (i,k) ∈ (cut alphabet p a).bans := by
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨i,?_,List.mem_map.mpr
      ⟨k,List.mem_filter.mpr ⟨covers k,decide_eq_true miss⟩,rfl⟩⟩
    exact List.mem_cons.mpr (src.imp_right fun h => List.mem_map.mpr
      ⟨(i,a.1),List.mem_filter.mpr ⟨h,decide_eq_true rfl⟩,rfl⟩)
  constructor
  · intro m
    have fixed : Fixed s a := fun k =>
      ⟨fun v => Decidable.byContradiction fun miss => m.cap _ (bans a.1 k miss (.inl rfl)) v,
       fun h => m.seed _ (List.mem_append_right _ (List.mem_map.mpr ⟨k,h,rfl⟩))⟩
    refine ⟨⟨fun x h => m.seed x (List.mem_append_left _ h),?_,
      fun x h => m.cap x (List.mem_append_left _ h)⟩, fixed⟩
    rintro ⟨i,j⟩ h k v
    by_cases eq : j = a.1
    · subst j
      apply (fixed k).mpr
      exact Decidable.byContradiction fun miss => m.cap _ (bans i k miss (.inr h)) v
    exact m.step (i,j) (List.mem_filter.mpr ⟨h,decide_eq_true eq⟩) k v
  · rintro ⟨m,fixed⟩
    refine ⟨?_,fun e h => m.step e (List.mem_filter.mp h).1,?_⟩
    · intro x h
      rcases List.mem_append.mp h with h|h
      · exact m.seed x h
      obtain ⟨k,mem,rfl⟩ := List.mem_map.mp h
      exact (fixed k).mpr mem
    intro x h v
    rcases List.mem_append.mp h with h|h
    · exact m.cap x h v
    obtain ⟨i,src,hit⟩ := List.mem_flatMap.mp h
    obtain ⟨k,mem,rfl⟩ := List.mem_map.mp hit
    have miss : k ∉ a.2 := of_decide_eq_true (List.mem_filter.mp mem).2
    apply miss
    apply (fixed k).mp
    rcases List.mem_cons.mp src with rfl|before
    · exact v
    obtain ⟨e,edge,rfl⟩ := List.mem_map.mp before
    have eq : e.2 = a.1 := of_decide_eq_true (List.mem_filter.mp edge).2
    rw [← eq]
    exact m.step e (List.mem_filter.mp edge).1 k v

theorem many (p : Interval.UnionFlow.System α) (as : List (Pin α)) (s : Interval.UnionFlow.Env α) :
    Models (as.foldl (cut alphabet) p) s ↔ Models p s ∧ ∀ a ∈ as, Fixed s a := by
  induction as generalizing p with
  | nil => simp
  | cons a as ih => simp only [List.foldl_cons,ih,models alphabet covers,List.forall_mem_cons,and_assoc]

variable (as : List (Pin α)) (ts : List Table) (p : Context α)
    (e : Form κ) (need : Products.Layout κ) (src : OpenRecord.Input κ)
    (allow : Atom → Permission) (ρ : Atom → Row n)

def infer := OpenRecord.infer e need src
  { extend ts p with values := as.foldl (cut alphabet) (extend ts p).values } allow

theorem principal (x y : Interval.UnionFlow.Ty α) (upper : Row n) :
    (∃ report, infer alphabet as ts p e need src allow = some report ∧
      report.Offers x y ρ upper) ↔
    (∃ b, Allowed e need src b) ∧
    (∃ s, ((((Models p.values s ∧ ∀ t ∈ ts, t.Returns s) ∧ ∀ a ∈ as, Fixed s a) ∧
      Projects e need src s) ∧ WeakCalls.Shared p.weak s) ∧ Sub x (s p.arg) ∧ Sub (s p.result) y) ∧
    (∃ r, (Rows e need src p.rows p.now p.handlers allow ρ r ∧ ∀ t ∈ ts, t.Holds r) ∧
      ∀ z, r p.observe z → upper (release z)) := by
  rw [infer,OpenRecord.principal,OpenRecord.Typing]
  simp only [many alphabet covers,Clauses.values]
  change _ ∧ _ ∧ (∃ r, Rows e need src (extend ts p).rows p.now p.handlers allow ρ r ∧
    ∀ z, r p.observe z → upper (release z)) ↔ _
  simp only [Clauses.rows]
  rfl

/-- A pure result conversion on every return leaves the observation
    bound unchanged, even after forwarding and resuming. -/
theorem handled {β γ δ : Type} {P : β → Prop} {Q : γ → Prop} {R : δ → Prop}
    {x y : Interval.UnionFlow.Ty α} {upper : Row n} {report : Report α}
    (built : infer alphabet as ts p e need src allow = some report)
    (offer : report.Offers x y ρ upper)
    (t : Table) (mem : t ∈ ts) (out : t.result = p.observe)
    (code : Code (n+1) β γ) (input : Trace (n+1) β)
    (cast : γ → δ) (ok : ∀ v, Q v → R (cast v)) :
    let r := (Clauses.graph ts p e need src).trace allow ρ
    code.Checked t r P Q → input.Fits (r t.action) P →
    ((code.run t input).bind fun v => .ret (cast v)).Fits (fun z => upper (release z)) R := by
  intro r checked action
  obtain ⟨possible,⟨s,⟨⟨⟨m,_⟩,proj⟩,weak⟩,bounds⟩,rows⟩ :=
    (principal alphabet covers as ts p e need src allow ρ x y upper).mp ⟨report,built,offer⟩
  obtain ⟨_,built',offer'⟩ := (Clauses.principal ts p e need src allow ρ x y upper).mpr
    ⟨possible,⟨s,⟨⟨m,proj⟩,weak⟩,bounds⟩,rows⟩
  have h := Clauses.handled ts p e need src allow ρ built' offer' t mem out code input checked action
  exact (h.bind (b := fun _ => False) (Q := R) (f := fun v => .ret (cast v)) ok).mono
    (fun _ u => u.elim False.elim id) (fun _ => id)

end Fresh.Effect.ScriptRows.Annotations
