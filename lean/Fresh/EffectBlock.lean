import Fresh.EffectSnapshot

/-! Collect local expressions, transfers and open tails for a single
    resolved recursive block. A transfer forwards a whole row unchanged.
    Signed occurrences stay in the plans. T3 only observes raw parents. -/
namespace Fresh.Effect.Block
variable {n : Nat}

def visible (xs : Events n) : List Nat :=
  Events.parents (xs.filter fun o => decide (o = raw o.key))

theorem visible_exact (xs : Events n) (p : Nat) :
    p ∈ visible xs ↔ ∃ k, raw k ∈ xs ∧ k.parent = p := by
  simp only [visible,Events.parent_iff,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨o,⟨m,e⟩,p⟩; exact ⟨o.key,e ▸ m,p⟩
  · rintro ⟨k,m,e⟩; exact ⟨_,⟨m,rfl⟩,e⟩

inductive Part where
  | term (e : Source [] .atom)
  | call (member : Nat)
  | tail (slot : Nat)

structure Definition where
  name : Nat
  body : List Part
  annotation : Option (List Nat)

structure Collected where
  plans : List (Plan [] .atom) := []
  calls : List Nat := []
  tails : List Nat := []

def collect : List Part → Option Collected
  | [] => some {}
  | .term e :: rest => do
    let p ← e.lower
    let r ← collect rest
    return {r with plans := p :: r.plans}
  | .call i :: rest => do
    let r ← collect rest
    return {r with calls := i :: r.calls}
  | .tail t :: rest => do
    let r ← collect rest
    return {r with tails := t :: r.tails}

theorem collect_exact (xs : List Part) :
    (collect xs).isSome = true ↔ ∀ e, Part.term e ∈ xs → e.Well := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    cases x with
    | term e =>
      have step : (∀ f, Part.term f ∈ Part.term e :: xs → f.Well) ↔
          e.Well ∧ ∀ f, Part.term f ∈ xs → f.Well :=
        ⟨fun h => ⟨h _ List.mem_cons_self,fun _ m => h _ (List.mem_cons_of_mem _ m)⟩,
          fun ⟨a,b⟩ f m => (List.mem_cons.mp m).elim
            (fun eq => (Part.term.inj eq).symm ▸ a) (b f)⟩
      rw [step,← e.lower_exact,← ih,collect]
      cases e.lower <;> cases collect xs <;> simp
    | call | tail =>
      simp only [List.mem_cons,reduceCtorEq,false_or,← ih,collect]
      cases collect xs <;> simp

def describe (d : Definition) (r : Collected) : Member :=
  ⟨d.name,(r.plans.flatMap fun p => (visible (p.rows.events)).map Head.known)
    ++ r.tails.map Head.tail,r.calls,d.annotation⟩

theorem describe_exact (d r p) :
    .known p ∈ (describe d r).heads ↔
      ∃ t ∈ r.plans, ∃ k, t.rows.Has (raw k) ∧ k.parent = p := by
  simp [describe,visible_exact,Groups.events_exact]

structure UnitPlan where
  owner : Definition
  collected : Collected

def prepare (ds : List Definition) : Option (List UnitPlan) :=
  ds.mapM fun d => return ⟨d,← collect d.body⟩

def observe (ps : List UnitPlan) :=
  ps.map fun p => describe p.owner p.collected

def finish (ds : List Definition) : Option (List UnitPlan × List Fact) :=
  (prepare ds).bind fun ps =>
  let members := observe ps
  if validate members then some (ps,snapshot members) else none

theorem finish_exact (ds ps facts) :
    finish ds = some (ps,facts) ↔
      prepare ds = some ps ∧ Valid (observe ps) ∧ facts = snapshot (observe ps) := by
  simp only [finish,Option.bind_eq_some_iff,← validate_exact]
  constructor
  · rintro ⟨qs,m,h⟩
    split at h
    · cases h; exact ⟨m,by assumption,rfl⟩
    · contradiction
  · rintro ⟨m,v,rfl⟩; exact ⟨_,m,ite_eq_left v⟩

theorem execution_visible {ds ps facts} (ok : finish ds = some (ps,facts))
    {u : UnitPlan} (m : u ∈ ps) {p} (member : p ∈ u.collected.plans) :
    (p.execute).Fits
      (fun o => o = raw o.key → allowed u.owner.annotation (.known o.key.parent) = true)
      (Models .atom p.summary.2) := by
  apply Trace.Fits.mono (p.inferred) _ (fun _ => id)
  intro o h eq
  have v := ((finish_exact ..).mp ok).2.1
  have md : describe u.owner u.collected ∈ observe ps :=
    List.mem_map.mpr ⟨u,m,rfl⟩
  apply v _ md
  intro model closed
  exact (closed _ md).1 _ ((describe_exact ..).mpr ⟨p,member,o.key,eq ▸ h,rfl⟩)

end Fresh.Effect.Block
