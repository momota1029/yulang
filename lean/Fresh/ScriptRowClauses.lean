import Fresh.ScriptRecordInference

/-! §5.2–5.5. A catch has one residual for its whole ordered table.
    A guarded arm can add requests, never remove them. Clause bodies
    see the raw continuation, even if several clauses share a key. -/
namespace Fresh.Effect.ScriptRows.Clauses
open OpenRecord (Copies)
variable {n : Nat} {α β : Type}

structure Clause where
  key : Key
  pattern : Pattern
  guard : Option Nat
  body : Nat
  resumes : List Nat

structure Table where
  action : Nat
  values : Nat
  ops : List Clause
  result : Nat

def Clause.total (a : Clause) := a.pattern.covers && a.guard.isNone

def blocked (ops : List Clause) :=
  ops.filterMap fun a => if a.total then some a.key else none

theorem removed (ops : List Clause) (k : Key) :
    k ∈ blocked ops ↔ ∃ a ∈ ops, a.key = k ∧ a.pattern.covers = true ∧ a.guard = none := by
  simp [blocked,Clause.total,List.mem_filterMap,and_left_comm,and_comm]

def Pass (ops : List Clause) (x : Mark n) :=
  ∀ a ∈ ops, a.pattern.covers = true → a.guard = none → x ≠ raw a.key

theorem passes (ops : List Clause) (x : Mark n) :
    (∀ k ∈ blocked ops, x ≠ raw k) ↔ Pass ops x := by
  constructor
  · exact fun h a m c g => h _ ((removed ..).mpr ⟨a,m,rfl,c,g⟩)
  · intro h k mem
    obtain ⟨a,m,rfl,c,g⟩ := (removed ..).mp mem
    exact h a m c g

theorem shielded (p : Permission) (x : Mark n) (ops : List Clause)
    (hidden : p.allows x.key = false) : Pass ops (admit p x) := by
  intro a _ _ _ eq
  obtain ⟨rfl,allowed⟩ := (admit_raw ..).mp eq
  simp [raw,origin,allowed] at hidden

def Table.Holds (t : Table) (r : Nat → Row n) :=
  (∀ x, r t.action x → Pass t.ops x → r t.result x) ∧
  (∀ x, r t.values x → r t.result x) ∧
  ∀ a ∈ t.ops, (∀ x, r a.body x → r t.result x) ∧
    (∀ j, a.guard = some j → ∀ x, r j x → r t.result x) ∧
    (∀ j ∈ a.resumes, ∀ x, r t.action x → r j x)

def Table.compile (t : Table) : List Edge :=
  [⟨t.action,t.result,blocked t.ops⟩, ⟨t.values,t.result,[]⟩] ++
  t.ops.flatMap fun a => [⟨a.body,t.result,[]⟩] ++
    (a.guard.toList.map fun g => ⟨g,t.result,[]⟩) ++
    (a.resumes.map fun j => ⟨t.action,j,[]⟩)

theorem compiled (t : Table) (r : Nat → Row n) :
    (∀ e ∈ t.compile, Copies r e) ↔ t.Holds r := by
  simp only [Table.compile,List.forall_mem_append,List.forall_mem_flatMap,
    List.forall_mem_map,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,Table.Holds]
  simp [Copies,Edge.forwards,passes,and_assoc]

/-- The guard is an effectful expression, able to call the same k as
    its arm. A failed test continues with the original payload and k. -/
abbrev Kont (n : Nat) (α : Type) := Nat → Trace n α

structure Code (n : Nat) (α β : Type) where
  guard : Nat → Nat → Kont n α → Trace n Bool
  body : Nat → Nat → Kont n α → Trace n β
  value : α → Trace n β

namespace Code
variable (c : Code n α β) (t : Table) (r : Nat → Row n) (P : α → Prop) (Q : β → Prop)

def dispatch (o : Mark n) (x : Nat) (k : Kont n α) (miss : Trace n β) :
    List Clause → Trace n β
  | [] => miss
  | a::as =>
    let rest := dispatch o x k miss as
    if o = raw a.key ∧ a.pattern.matchesPayload x = true then
      match a.guard with
      | none => c.body a.body x k
      | some g => (c.guard g x k).bind fun yes => if yes then c.body a.body x k else rest
    else rest

def run : Trace n α → Trace n β
  | .ret v => c.value v
  | .ask o x k => c.dispatch o x k (.ask o x fun y => run (k y)) t.ops

theorem invisible (o : Mark n) (x : Nat) (k : Kont n α)
    (hidden : ∀ a ∈ t.ops, o ≠ raw a.key) :
    c.run t (.ask o x k) = .ask o x (fun y => c.run t (k y)) := by
  suffices ∀ ops : List Clause, (∀ a ∈ ops, o ≠ raw a.key) →
      ∀ miss, c.dispatch o x k miss ops = miss by
    rw [run,this _ hidden]
  intro ops
  induction ops with
  | nil => intro _ _; rfl
  | cons a as ih =>
    intro no miss
    simp [dispatch,no a (.head _),ih (fun b m => no b (.tail _ m))]

theorem shallow (a : Clause) (as : List Clause) (first : t.ops = a :: as)
    (x : Nat) (k : Kont n α) (hit : a.pattern.matchesPayload x = true)
    (plain : a.guard = none) :
    c.run t (.ask (raw a.key) x k) = c.body a.body x k := by
  simp [run,first,dispatch,hit,plain]

def Checked :=
  (∀ v, P v → (c.value v).Fits (r t.values) Q) ∧
  ∀ a ∈ t.ops, ∀ x k, a.pattern.matchesPayload x = true →
    (∀ j ∈ a.resumes, ∀ y, (k y : Trace n α).Fits (r j) P) →
    (c.body a.body x k).Fits (r a.body) Q ∧
    ∀ g, a.guard = some g → (c.guard g x k).Fits (r g) (fun _ => True)

theorem dispatch_bound (rows : t.Holds r) (code : c.Checked t r P Q)
    (o : Mark n) (x : Nat) (k : Kont n α) (miss : Trace n β)
    (ok : ∀ y, (k y).Fits (r t.action) P) (ops : List Clause)
    (sub : ∀ a ∈ ops, a ∈ t.ops) (fallback : Pass ops o → miss.Fits (r t.result) Q) :
    (c.dispatch o x k miss ops).Fits (r t.result) Q := by
  induction ops with
  | nil => exact fallback (by simp [Pass])
  | cons a as ih =>
    have mem := sub a (.head _)
    have tail (skip : a.pattern.covers = true → a.guard = none → o ≠ raw a.key) :
        (c.dispatch o x k miss as).Fits (r t.result) Q := by
      apply ih (fun b m => sub b (.tail _ m))
      intro pass
      apply fallback
      exact List.forall_mem_cons.mpr ⟨skip,pass⟩
    rw [dispatch]
    split
    · rename_i hit
      obtain ⟨body,guard⟩ := code.2 a mem x k hit.2 (fun j m y =>
        (ok y).mono ((rows.2.2 a mem).2.2 j m) (fun _ => id))
      have done := body.mono (rows.2.2 a mem).1 (fun _ => id)
      cases eq : a.guard with
      | none => exact done
      | some g =>
        have test := (guard g eq).mono ((rows.2.2 a mem).2.1 g eq) (fun _ => id)
        have next := tail (by simp [eq])
        have branches : ∀ b : Bool, True →
            (if b then c.body a.body x k else c.dispatch o x k miss as).Fits (r t.result) Q :=
          fun b _ => by cases b; exact next; exact done
        exact (test.bind branches).mono (fun _ h => h.elim id id) (fun _ => id)
    · rename_i no
      apply tail
      intro cov _ eq
      exact no ⟨eq,by cases e : a.pattern <;> simp [e,Pattern.covers,Pattern.matchesPayload] at cov ⊢⟩

theorem sound (rows : t.Holds r) (code : c.Checked t r P Q)
    (input : Trace n α) (ok : input.Fits (r t.action) P) :
    (c.run t input).Fits (r t.result) Q := by
  induction input with
  | ret v => exact (code.1 v ok).mono rows.2.1 (fun _ => id)
  | ask o x k ih =>
    rw [run]
    apply c.dispatch_bound t r P Q rows code _ _ _ _ ok.2 _ (fun _ => id)
    exact fun pass => ⟨rows.1 o ok.1 pass,fun y => ih y (ok.2 y)⟩

end Code
end Fresh.Effect.ScriptRows.Clauses
