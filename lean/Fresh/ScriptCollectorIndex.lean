import Fresh.ScriptListIndex
import Fresh.ScriptOnce

/-! The first element of a fully evaluated two-shot search. The input
    contract lets rejection have no replies, even for an empty P. -/
namespace Fresh.Effect.ScriptRows.CollectorCheck.Indexed
open Collect
variable {n m : Nat} {α β : Type}

private theorem move_bind (f : Mark n → Mark m) (t : Trace n α) (k : α → Trace n β) :
    moveMarks f (t.bind k) = (moveMarks f t).bind (fun x => moveMarks f (k x)) := by
  induction t with
  | ret => rfl
  | ask _ _ _ ih => simp only [moveMarks,Trace.bind,ih]

private theorem move_append (f : Mark n → Mark m) (x y : Trace n (List α)) :
    moveMarks f (Logic.append x (fun _ => y)) =
      Logic.append (moveMarks f x) (fun _ => moveMarks f y) := by
  simp only [Logic.append,move_bind,moveMarks]

variable (s : Ops) (outer inner : Report)

def run (t : Trace n α) : Fatal.Run n α :=
  (moveMarks release (Collect.run s inner.mask (moveMarks (admit outer.mask) t))).bind
    fun xs => Fatal.index "bounds" xs 0

/-- Both the wrapper and the collector have an argument boundary.
    A mark hidden at either boundary cannot be turned into a raw request. -/
theorem stages (a : outer.checksCollector s = true) (b : inner.checksCollector s = true)
    (t : Trace n α) :
    run s outer inner t = (Logic.collect (Collect.search s n) t).bind
      (fun xs => Fatal.index "bounds" xs 0) := by
  simp only [Report.checksCollector,Bool.and_eq_true,decide_eq_true_eq] at a b
  unfold run
  rw [Collect.run,ScriptList.all_paths]
  congr 1
  induction t with
  | ret => rfl
  | ask o x k ih =>
    have hp : admit inner.mask (admit outer.mask o) = (Collect.search s (n+1+1)).pick ↔
        o = (Collect.search s n).pick := by
      simp [Collect.search,nested,Report.mask,Permission.allows,a.1.1.2,b.1.1.2]
    have hr : admit inner.mask (admit outer.mask o) = (Collect.search s (n+1+1)).reject ↔
        o = (Collect.search s n).reject := by
      simp [Collect.search,nested,Report.mask,Permission.allows,a.1.1.2,b.1.1.2,a.1.2]
    simp only [moveMarks,Logic.collect]
    by_cases h : o = (Collect.search s n).pick
    · rw [ite_eq_left (hp.mpr h),ite_eq_left h,move_append,move_append,ih,ih]
    rw [ite_eq_right (mt hp.mp h),ite_eq_right h]
    by_cases r : o = (Collect.search s n).reject
    · rw [ite_eq_left (hr.mpr r),ite_eq_left r]; rfl
    · rw [ite_eq_right (mt hr.mp r),ite_eq_right r]
      simp only [moveMarks,release_admit,ih]

private theorem append_ok {x y : Trace n (List α)} {out : Row n} {P : α → Prop}
    (hx : x.Fits out (items P)) (hy : y.Fits out (items P)) :
    (Logic.append x (fun _ => y)).Fits out (items P) := by
  induction x with
  | ret xs =>
    induction y with
    | ret ys => exact List.forall_mem_append.mpr ⟨hx,hy⟩
    | ask _ _ _ ih => exact ⟨hy.1,fun i => ih i (hy.2 i)⟩
  | ask _ _ _ ih => exact ⟨hx.1,fun i => ih i (hx.2 i)⟩

theorem search_ok (input out : Row n) (P Q : α → Prop)
    (keep : ∀ o, input o → o ≠ raw s.pick → o ≠ raw s.reject → out o)
    (sub : ∀ x, P x → Q x) (t : Trace n α) (ht : Once.Action s input P t) :
    (Logic.collect (Collect.search s n) t).Fits out (items Q) := by
  induction t with
  | ret v => simpa [Logic.collect,Trace.Fits,items] using sub _ ht
  | ask o x k ih =>
    rw [Once.Action] at ht
    rw [Logic.collect]
    split
    · rename_i e
      change o = raw s.pick at e
      have diff : o ≠ raw s.reject := fun h => s.distinct (congrArg Mark.key (e.symm.trans h))
      rw [ite_eq_right diff,ite_eq_left e] at ht
      exact append_ok (ih 0 ht.1) (ih 1 ht.2)
    split
    · simp [Trace.Fits,items]
    · rename_i e pass
      change o ≠ raw s.pick at e
      change o ≠ raw s.reject at pass
      rw [ite_eq_right pass,ite_eq_right e] at ht
      exact ⟨keep _ ht.1 e pass,fun i => ih i (ht.2 i)⟩

/-- Exact even if every branch rejects. The type α supplies only the
    unused placeholder for the continuation of a rejecting operation. -/
theorem handling (a : outer.checksCollector s = true) (b : inner.checksCollector s = true)
    (input out : Row n) (P Q : α → Prop) (dummy : α) :
    ((∀ o, outer.forced input o → out o) ∧ outer.elements P Q) ↔
      ∀ t : Trace n α, Once.Action s input P t →
        (run s outer inner t).Fits out (ListFlow.normal Q) := by
  have split := outer.collector s a input
  have ok := a
  simp only [Report.checksCollector,Bool.and_eq_true] at ok
  rw [outer.elements_exact ok.1.1.1]
  simp only [stages s outer inner a b]
  constructor
  · rintro ⟨keep,sub⟩ t ht
    have cover (o) (h : input o) (miss : o ≠ raw s.pick) (pass : o ≠ raw s.reject) :=
      keep o (((split.2.1 _ h).resolve_left miss).resolve_left pass)
    have found := search_ok s input out P Q cover sub t ht
    have atZero (vs : List α) (good : items Q vs) :
        (Fatal.index (n := n) "bounds" vs 0).Fits out (ListFlow.normal Q) := by
      cases vs with
      | nil => trivial
      | cons v vs => exact good v (.head _)
    exact (found.bind (f := fun vs => Fatal.index "bounds" vs 0) atZero).mono
      (fun _ h => h.elim id id) (fun _ => id)
  · intro all
    constructor
    · intro o kept
      have miss : o ≠ raw s.pick := fun e => split.2.2.1 (e ▸ kept)
      have pass : o ≠ raw s.reject := fun e => split.2.2.2 (e ▸ kept)
      have mem := split.1 o kept
      have probe := all (.ask o 0 fun _ => .ask (raw s.reject) 0 fun _ => .ret dummy)
        (by simp [Once.Action,miss,pass,mem])
      rw [Logic.collect] at probe
      simp only [Collect.search,miss,pass,ite_false,Trace.bind,Trace.Fits] at probe
      exact probe.1
    · intro x hx
      exact all (.ret x) hx

theorem result (a : outer.checksCollector s = true) (b : inner.checksCollector s = true)
    (t : Tree) :
    run s outer inner (t.action (n := n) s) = Fatal.require "bounds" t.answers.head? := by
  rw [stages s outer inner a b]
  have answers : Logic.collect (Collect.search s n) (t.action s) = .ret t.answers := by
    have diff : raw (n := n) s.reject ≠ raw s.pick := fun h => s.distinct (congrArg Mark.key h.symm)
    induction t with
    | value => rfl
    | reject => simp [Tree.action,Logic.collect,Collect.search,diff,Tree.answers]
    | branch _ _ ih jh =>
      rw [Tree.action,Logic.collect,ite_eq_left (show raw s.pick = (Collect.search s n).pick from rfl)]
      simp [ih,jh,Logic.append,Trace.bind,Tree.answers]
  rw [answers]
  cases t.answers <;> rfl

/-- The list register is already populated when the literal is evaluated.
    Read must use the slot written by that evaluation. -/
structure Read where
  list : Nat
  literal : Nat
  value : Nat
  key : Nat
  dest : Nat

namespace Read
variable (d : Read)

def check := decide (d.literal = d.key ∧ d.value = 0 ∧
  d.list ≠ d.key ∧ d.dest ≠ d.list ∧ d.dest ≠ d.key)

inductive Cell (α : Type)
  | buffer (b : ScriptList.Buffer α)
  | key (i : Nat)
  | value (v : α)
  | other

def prepare (old : Nat → Cell α) (buf : ScriptList.Buffer α) (i : Nat) : Cell α :=
  if i = d.literal then .key d.value else if i = d.list then .buffer buf else old i

def store (cells : Nat → Cell α) (v : α) (i : Nat) : Cell α :=
  if i = d.dest then .value v else cells i

theorem frame (ok : d.check = true) (old : Nat → Cell α) (buf : ScriptList.Buffer α) (v : α) :
    let cells := d.store (d.prepare old buf) v
    cells d.dest = .value v ∧ cells d.list = .buffer buf ∧ cells d.key = .key 0 := by
  obtain ⟨key,zero,diff,left,right⟩ := of_decide_eq_true ok
  simp [store,prepare,key,zero,diff,Ne.symm left,Ne.symm right]

def execute (old : Nat → Cell α) (buf : ScriptList.Buffer α) : Fatal.Run n α :=
  let cells := d.prepare old buf
  match cells d.list, cells d.key with
  | .buffer b, .key i =>
    match (b.val.seek i).2 with
    | none => Fatal.stop "bounds"
    | some v => match d.store cells v d.dest with
      | .value x => Fatal.value x
      | _ => Fatal.stop "layout"
  | _, _ => Fatal.stop "layout"

theorem seek (ok : d.check = true) (old : Nat → Cell α) (buf : ScriptList.Buffer α) :
    d.execute (n := n) old buf = Fatal.index "bounds" (ScriptList.read buf) 0 := by
  obtain ⟨key,zero,diff,_⟩ := of_decide_eq_true ok
  simp only [execute,prepare,key,zero,diff,ite_false,ite_true,store,(buf.val.seek_exact buf.property 0).1]
  unfold ScriptList.read
  cases ScriptList.Chunk.flatten [buf.val] <;> rfl

def machine (old : Nat → Cell α) (t : Trace n α) : Fatal.Run n α :=
  let action := moveMarks (admit inner.mask) (moveMarks (admit outer.mask) t)
  let buffers := ScriptList.collect (Collect.search s (n+1+1)) action
  (moveMarks release (moveMarks release buffers)).bind (d.execute old)

theorem agrees (ok : d.check = true) (old : Nat → Cell α) (t : Trace n α) :
    d.machine s outer inner old t = run s outer inner t := by
  simp only [machine,run,Collect.run,move_bind,Trace.assoc,moveMarks,Trace.bind]
  exact congrArg (Trace.bind _) (funext (d.seek ok old))

theorem exact (ok : d.check = true) (a : outer.checksCollector s = true)
    (b : inner.checksCollector s = true) (input out : Row n)
    (P Q : α → Prop) (dummy : α) (old : Nat → Cell α) :
    ((∀ o, outer.forced input o → out o) ∧ outer.elements P Q) ↔
      ∀ t : Trace n α, Once.Action s input P t →
        (d.machine s outer inner old t).Fits out (ListFlow.normal Q) := by
  simp only [d.agrees s outer inner ok,handling s outer inner a b input out P Q dummy]

end Read

end Fresh.Effect.ScriptRows.CollectorCheck.Indexed
