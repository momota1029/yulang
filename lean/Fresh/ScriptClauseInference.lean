import Fresh.ScriptRowClauses

/-! Open value and signed row inference with any number of ordered
    catches. The returned value arm denotes the join of the normal
    cases, or the action value if the normal cases were omitted. -/
namespace Fresh.Effect.ScriptRows.Clauses
open OpenRecord Interval.UnionFlow
variable {κ α : Type} [DecidableEq κ] {n : Nat}

def Table.Returns (t : Table) (s : Interval.UnionFlow.Env α) :=
  Sub (s t.values) (s t.result) ∧ ∀ a ∈ t.ops, Sub (s a.body) (s t.result)

def Table.join (t : Table) :=
  (t.values,t.result) :: t.ops.map (fun a => (a.body,t.result))

variable (ts : List Table) (p : Context α)
def extend : Context α :=
  { p with
    values := { p.values with edges := p.values.edges ++ ts.flatMap Table.join }
    rows := { p.rows with edges := p.rows.edges ++ ts.flatMap Table.compile } }

theorem values (s : Interval.UnionFlow.Env α) :
    Models (extend ts p).values s ↔ Models p.values s ∧ ∀ t ∈ ts, t.Returns s := by
  have eq : (∀ e ∈ ts.flatMap Table.join, Sub (s e.1) (s e.2)) ↔
      ∀ t ∈ ts, t.Returns s := by
    simp only [List.forall_mem_flatMap,Table.join,List.forall_mem_cons,List.forall_mem_map,
      Table.Returns]
  rw [← eq]
  constructor
  · intro h
    exact ⟨⟨h.seed,fun e m => h.step e (List.mem_append.mpr (.inl m)),h.cap⟩,
      fun e m => h.step e (List.mem_append.mpr (.inr m))⟩
  · rintro ⟨h,f⟩
    exact ⟨h.seed,fun e m => (List.mem_append.mp m).elim (h.step e) (f e),h.cap⟩

variable (e : Form κ) (need : Products.Layout κ) (src : OpenRecord.Input κ)
    (allow : Atom → Permission) (ρ : Atom → Row n)

theorem rows (r : Nat → Row (n+1)) :
    Rows e need src (extend ts p).rows p.now p.handlers allow ρ r ↔
    Rows e need src p.rows p.now p.handlers allow ρ r ∧ ∀ t ∈ ts, t.Holds r := by
  have eq : (extend ts p).rows.Admissible allow ρ r ↔
      p.rows.Admissible allow ρ r ∧ ∀ t ∈ ts, t.Holds r := by
    change _ ∧ (∀ a ∈ (extend ts p).rows.edges, Copies r a) ↔ _
    simp only [extend,List.forall_mem_append,List.forall_mem_flatMap,compiled]
    simp only [Filtered.Admissible,Copies,and_assoc]
  rw [Rows,eq,Rows]
  exact and_assoc.trans (and_congr_right (fun _ => and_comm) |>.trans and_assoc.symm)

/-- Both the value and row judgments use every arm of every table.
    The environment can contain unbounded rows, signed protections,
    shared weak variables and cycles. -/
def Typing (x y : Interval.UnionFlow.Ty α) (upper : Row n) :=
  (∃ b, Allowed e need src b) ∧
  (∃ s, (((Models p.values s ∧ ∀ t ∈ ts, t.Returns s) ∧ Projects e need src s) ∧
      WeakCalls.Shared p.weak s) ∧ Sub x (s p.arg) ∧ Sub (s p.result) y) ∧
  (∃ r, (Rows e need src p.rows p.now p.handlers allow ρ r ∧ ∀ t ∈ ts, t.Holds r) ∧
      ∀ z, r p.observe z → upper (release z))

variable [DecidableEq α]

def infer := OpenRecord.infer e need src (extend ts p) allow

theorem principal (x y : Interval.UnionFlow.Ty α) (upper : Row n) :
    (∃ report, infer ts p e need src allow = some report ∧ report.Offers x y ρ upper) ↔
      Typing ts p e need src allow ρ x y upper := by
  rw [infer,OpenRecord.principal,OpenRecord.Typing,Typing]
  simp only [values]
  change _ ∧ _ ∧ (∃ r, Rows e need src (extend ts p).rows p.now p.handlers allow ρ r ∧
    ∀ z, r p.observe z → upper (release z)) ↔ _
  simp only [rows]
  rfl

theorem accepted_iff :
    (infer ts p e need src allow).isSome = true ↔
      ∃ x y upper, Typing ts p e need src allow ρ x y upper := by
  simp only [← principal,infer,OpenRecord.principal]
  exact OpenRecord.accepted_iff _ _ _ _ _ ρ

def graph := OpenRecord.generate e need src (extend ts p).rows p.now p.handlers

/-- The least rows satisfy every clause table. The observation bounds
    the released result independently of the representation of payloads. -/
theorem projected
    {x y : Interval.UnionFlow.Ty α} {upper : Row n} {report : Report α}
    (built : infer ts p e need src allow = some report)
    (offer : report.Offers x y ρ upper)
    (t : Table) (mem : t ∈ ts) (out : t.result = p.observe) :
    let r := (graph ts p e need src).trace allow ρ
    t.Holds r ∧ ∀ z, r t.result z → upper (release z) := by
  obtain ⟨possible,_,s,model,bound⟩ :=
    (principal ts p e need src allow ρ x y upper).mp ⟨report,built,offer⟩
  let g := graph ts p e need src
  have eq (r) : g.Admissible allow ρ r ↔
      Rows e need src p.rows p.now p.handlers allow ρ r ∧ ∀ t ∈ ts, t.Holds r :=
    (OpenRecord.generated e need src (extend ts p).rows p.now p.handlers allow ρ
      ((feasible e need src).mpr possible) r).trans (rows ..)
  refine ⟨((eq _).mp (g.admissible allow ρ)).2 t mem,?_⟩
  rw [out]
  exact fun z m => bound z (g.minimal allow ρ ((eq s).mpr model) p.observe z m)

/-- Bound the observable behavior after substitution of the external
    rows. The local hypotheses concern the action, guards and bodies
    separately. In particular no bound on the whole catch is assumed. -/
theorem handled {β γ : Type} {P : β → Prop} {Q : γ → Prop}
    {x y : Interval.UnionFlow.Ty α} {upper : Row n} {report : Report α}
    (built : infer ts p e need src allow = some report)
    (offer : report.Offers x y ρ upper)
    (t : Table) (mem : t ∈ ts) (out : t.result = p.observe)
    (code : Code (n+1) β γ) (input : Trace (n+1) β) :
    let r := (graph ts p e need src).trace allow ρ
    code.Checked t r P Q → input.Fits (r t.action) P →
    (code.run t input).Fits (fun z => upper (release z)) Q := by
  intro r checked action
  obtain ⟨holds,bound⟩ := projected ts p e need src allow ρ built offer t mem out
  exact (code.sound t r P Q holds checked input action).mono bound (fun _ => id)

end Fresh.Effect.ScriptRows.Clauses
