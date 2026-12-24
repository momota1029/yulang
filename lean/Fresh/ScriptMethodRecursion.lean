import Fresh.ScriptMethodBody
import Fresh.ScriptCall

/-! §5.5, §6.2–3. A dictionary member can re-enter any member, including
    itself. A call consumes the callee's declared interface, never an
    approximation obtained by expanding that callee at compile time. -/
namespace Fresh.Effect.ScriptRows.MethodRecursion
open ScriptHandler ScriptTail
open Index.Report (Sub)

variable {n : Nat} {A B : Type}

structure Contract (n : Nat) (A B : Type) where
  input : A → Prop
  result : B → Prop
  row : Row n

/-- Member indices identify resolved bodies. A contains the receiver
    and strict argument. A jump has no work left after the call. -/
inductive Code (n : Nat) (A B : Type) where
  | ret (b : B)
  | send (op : Mark n) (arg : Nat) (next : Nat → Code n A B)
  | jump (j : Nat) (a : A)
  | call (j : Nat) (a : A) (next : B → Code n A B)

abbrev Signatures (n : Nat) (A B : Type) := Nat → Contract n A B
abbrev Bodies (n : Nat) (A B : Type) := Nat → A → Code n A B

def checks (sig : Signatures n A B) (s : Contract n A B) : Code n A B → Prop
  | .ret b => s.result b
  | .send op _ k => s.row op ∧ ∀ x, checks sig s (k x)
  | .jump j a => (sig j).input a ∧ Sub (sig j).row s.row ∧ Sub (sig j).result s.result
  | .call j a k => (sig j).input a ∧ Sub (sig j).row s.row ∧
      ∀ b, (sig j).result b → checks sig s (k b)

def Checked (sig : Signatures n A B) (code : Bodies n A B) :=
  ∀ j a, (sig j).input a → checks sig (sig j) (code j a)

/-- None cuts off an observation. An earlier operation remains observable,
    including for a divergent suffix. Replies can be observed repeatedly. -/
def returns (s : Contract n A B) : Option B → Prop
  | none => True
  | some b => s.result b

def execute (dispatch : Nat → A → Trace n (Option B)) : Code n A B → Trace n (Option B)
  | .ret b => .ret (some b)
  | .send op a k => .ask op a fun x => execute dispatch (k x)
  | .jump j a => dispatch j a
  | .call j a next => (dispatch j a).bind fun
    | none => .ret none
    | some b => execute dispatch (next b)

def run (code : Bodies n A B) : Nat → Nat → A → Trace n (Option B)
  | 0, _, _ => .ret none
  | depth+1, j, a => execute (run code depth) (code j a)

def Conforms (sig : Signatures n A B) (dispatch : Nat → A → Trace n (Option B)) :=
  ∀ j a, (sig j).input a → (dispatch j a).Fits (sig j).row (returns (sig j))

theorem step (sig : Signatures n A B) (s : Contract n A B) (c : Code n A B)
    (ok : checks sig s c) (dispatch : Nat → A → Trace n (Option B))
    (calls : Conforms sig dispatch) : (execute dispatch c).Fits s.row (returns s) := by
  induction c with
  | ret => exact ok
  | send op a next ih => exact ⟨ok.1,fun x => ih x (ok.2 x)⟩
  | jump j a =>
    apply (calls j a ok.1).mono ok.2.1
    rintro (_|b)
    · exact id
    · exact ok.2.2 b
  | call j a next ih =>
    have branch : ∀ v, returns (sig j) v →
        (match v with
        | none => Trace.ret none
        | some b => execute dispatch (next b)).Fits s.row (returns s) := by
      rintro (_|b) h
      · exact True.intro
      · exact ih b (ok.2.2 b h)
    rw [execute]
    exact ((calls j a ok.1).bind branch).mono (fun o h => h.elim id (ok.2.1 o)) (fun _ => id)

/-- Simultaneous induction over all selected members. No acyclicity
    premise, syntactic unfolding limit, or termination assumption. -/
theorem sound {sig : Signatures n A B} {code : Bodies n A B} (ok : Checked sig code)
    (depth : Nat) : Conforms sig (run code depth) := by
  induction depth with
  | zero => exact fun _ _ _ => True.intro
  | succ m ih => exact fun j a h => step sig _ _ (ok j a h) _ ih

/-- Increasing the observation depth may only fill a cutoff. In particular,
    the operation, payload and all branches of an earlier request persist. -/
inductive Prefix : Trace n (Option B) → Trace n (Option B) → Prop where
  | cut (t) : Prefix (.ret none) t
  | done (x) : Prefix (.ret (some x)) (.ret (some x))
  | ask (o x) {k h} (next : ∀ v, Prefix (k v) (h v)) :
      Prefix (.ask o x k) (.ask o x h)

theorem Prefix.bind {t u : Trace n (Option B)} (h : Prefix t u)
    (f g : Option B → Trace n (Option B)) (cut : f none = .ret none)
    (next : ∀ x, Prefix (f (some x)) (g (some x))) : Prefix (t.bind f) (u.bind g) := by
  induction h with
  | cut => rw [Trace.bind,cut]; exact .cut _
  | done => exact next _
  | ask _ _ _ ih => exact .ask _ _ ih

theorem execute_prefix (c : Code n A B) (p q : Nat → A → Trace n (Option B))
    (h : ∀ j a, Prefix (p j a) (q j a)) : Prefix (execute p c) (execute q c) := by
  induction c with
  | ret => exact .done _
  | send _ _ _ ih => exact .ask _ _ ih
  | jump => exact h _ _
  | call j a _ ih =>
    rw [execute,execute]
    exact (h j a).bind _ _ rfl ih

theorem run_prefix (code : Bodies n A B) {k l : Nat} (le : k ≤ l) (j a) :
    Prefix (run code k j a) (run code l j a) := by
  induction k generalizing l j a with
  | zero => exact .cut _
  | succ k ih =>
    cases l with
    | zero => contradiction
    | succ l => exact execute_prefix _ _ _ (ih (Nat.le_of_succ_le_succ le))

theorem stable (code : Bodies n A B) {k l : Nat} (le : k ≤ l) (j a)
    (complete : (run code k j a).Fits (fun _ => True) (fun x => x.isSome = true)) :
    run code k j a = run code l j a := by
  have fixed {t u : Trace n (Option B)} (h : Prefix t u)
      (ok : t.Fits (fun _ => True) (fun x => x.isSome = true)) : t = u := by
    induction h with
    | cut => contradiction
    | done => rfl
    | ask o x _ ih => exact congrArg (Trace.ask o x) (funext fun v => ih v (ok.2 v))
  exact fixed (run_prefix code le j a) complete

open Fresh.Interval
open Impl.Program
open Named (Value)

/-- The selected dictionary fixes the result and the row before entering
    the recursive component. The caller supplies its two operands in order. -/
theorem invoke {sig : Signatures n (B × B) B} {code : Bodies n (B × B) B}
    {g : Index.Report} {p : Impl.Program} {v : Center.Declarations} {r k : Nat}
    {owner key : Value} {m : Impl.Method} {d : Where.Dictionary}
    {xs arg out : Value → Prop} {left right target : Row n}
    {typed : B → Value → Prop} {f h : Trace n B}
    (member : Nat → Nat) (ok : Checked sig code) (depth : Nat)
    (graph : g.check = true) (mem : m ∈ (p.roles r).methods) (ty : m.ty = signature k)
    (call : g.Call p v r k owner key d xs arg out left right target)
    (entry : ∀ x y, typed x owner → typed y key → (sig (member d.impl)).input (x,y))
    (result : ∀ t, d.answer k = some t → Sub (sig (member d.impl)).result (fun x => typed x t))
    (row : Sub (sig (member d.impl)).row target)
    (recv : f.Fits left (fun x => ∃ u, xs u ∧ typed x u))
    (actual : h.Fits right (fun y => ∃ u, arg u ∧ typed y u)) :
    (f.bind fun x => h.bind fun y => run code depth (member d.impl) (x,y)).Fits target
      (fun z => ∀ a, z = some a → ∃ t, out t ∧ typed a t) := by
  obtain ⟨_,_,_,l,rk,⟨t,ans,value,_⟩,rows⟩ := (Index.Report.call_exact graph mem ty).mp call
  have chain : ∀ x, (∃ u, xs u ∧ typed x u) →
      (h.bind fun y => run code depth (member d.impl) (x,y)).Fits (join target right)
        (fun z => ∀ a, z = some a → ∃ u, out u ∧ typed a u) := by
    rintro x ⟨u,hx,tx⟩
    obtain rfl := l u hx
    apply actual.bind
    rintro y ⟨u,hy,ty⟩
    obtain rfl := rk u hy
    apply (sound ok depth _ _ (entry x y tx ty)).mono row
    rintro _ hv a rfl
    exact ⟨t,value,result t ans a hv⟩
  apply (recv.bind chain).mono _ (fun _ => id)
  rintro x ((hx|hx)|hx)
  · exact hx
  · exact rows x (.inr hx)
  · exact rows x (.inl hx)

/-- The emitter stages the arguments before any write. Tail transfer
    and a fresh return frame must agree on all receiver and key leaves. -/
structure Frame where
  first : Nat
  limit : Nat
  args : List Move

namespace Frame
variable (f : Frame)

/-- A tail jump reuses the live window. An unchanged leaf of the
    receiver needs no move. A fresh call must still copy that leaf. -/
def changed (moves : List Move) := moves.filter fun (to,src) => to != src

theorem skip_self (moves : List Move) (unique : (moves.map Prod.fst).Nodup)
    (caller : Cells A) :
    transfer caller (changed moves) = transfer caller moves := by
  have sub : (changed moves).Sublist moves := List.filter_sublist
  have a := ScriptTail.parallel caller (changed moves) (unique.sublist (sub.map _))
  have b := ScriptTail.parallel caller moves unique
  funext i
  by_cases kept : i ∈ (changed moves).map Prod.fst
  · obtain ⟨⟨to,src⟩,m,rfl⟩ := List.mem_map.mp kept
    exact (a.1 to src m).trans (b.1 to src (sub.subset m)).symm
  rw [a.2 i kept]
  by_cases wrote : i ∈ moves.map Prod.fst
  · obtain ⟨⟨to,src⟩,m,rfl⟩ := List.mem_map.mp wrote
    have eq : to = src := by
      by_cases ne : to = src
      · exact ne
      exfalso
      exact kept (List.mem_map.mpr ⟨(to,src),List.mem_filter.mpr ⟨m,bne_iff_ne.mpr ne⟩,rfl⟩)
    exact (congrArg caller eq).trans (b.1 to src m).symm
  exact (b.2 i wrote).symm

def owns (i : Nat) := decide (f.first ≤ i ∧ i < f.limit)

def check : Bool :=
  decide (f.args.map Prod.fst).Nodup &&
    f.args.all fun (to,src) => f.owns to && decide (src < f.limit)

theorem agree (ok : f.check = true) (caller : Cells A) (blank : A) :
    let tail := transfer caller f.args
    let fresh := ScriptCall.invoke f.owns blank caller f.args
    (∀ i j, (i,j) ∈ f.args → tail i = caller j ∧ fresh i = tail i) ∧
    (∀ i, f.owns i = false → tail i = caller i ∧ fresh i = caller i) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have inside : ∀ i ∈ f.args.map Prod.fst, f.owns i = true := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    exact (ok.2 p hp).1
  have a := ScriptTail.parallel caller f.args ok.1
  have b := ScriptCall.enter f.owns blank caller f.args ok.1 inside
  constructor
  · intro i j mem
    exact ⟨a.1 i j mem,(b.1 i j mem).trans (a.1 i j mem).symm⟩
  · intro i miss
    exact ⟨a.2 i (fun m => Bool.noConfusion (miss.symm.trans (inside i m))), b.2.2 i miss⟩

/-- A tag known from the source needs no register. If the back edge
    brings the same tag, moving the payload leaves restores the value,
    both in the reused window and in a fresh one. -/
theorem static_tag {T : Type} (ok : f.check = true) (caller : Cells A) (blank : A)
    {entry actual : T} (same : actual = entry) :
    (entry, f.args.map fun m => transfer caller f.args m.1) =
      (actual, f.args.map fun m => caller m.2) ∧
    (entry, f.args.map fun m => ScriptCall.invoke f.owns blank caller f.args m.1) =
      (actual, f.args.map fun m => caller m.2) := by
  subst same
  have move := (f.agree ok caller blank).1
  exact ⟨congrArg _ (List.map_congr_left fun m h => (move m.1 m.2 h).1),
    congrArg _ (List.map_congr_left fun m h =>
      (move m.1 m.2 h).2.trans (move m.1 m.2 h).1)⟩

/-- A static capture reads only registers outside the frame. Both ways
    of repeating the body leave its environment as the caller had it. -/
theorem captured (ok : f.check = true) (caller : Cells A) (blank : A)
    (reads : List Nat) (outside : ∀ i ∈ reads, f.owns i = false) :
    reads.map (transfer caller f.args) = reads.map caller ∧
    reads.map (ScriptCall.invoke f.owns blank caller f.args) = reads.map caller := by
  have keep := (f.agree ok caller blank).2
  exact ⟨List.map_congr_left fun i m => (keep i (outside i m)).1,
    List.map_congr_left fun i m => (keep i (outside i m)).2⟩

end Frame
end Fresh.Effect.ScriptRows.MethodRecursion
