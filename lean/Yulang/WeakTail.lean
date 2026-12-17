import Yulang.WeakKeys
import Yulang.StoredDispatch

/-!
# Passing the module's chosen keys to trailing expressions

Use original per-binding slot numbers (including unrelated holes).
The table is indexed by a role and its shared output port. Reopening a
binding routes its own selections through the saved component paths.
The graph solver, the slot index and the opening step have distinct
checks. Source-to-port correspondence and closure construction beyond
StoredReplay remain separate obligations.

Checking the final consecutive expressions is a preparation pass. They
introduce no new module bindings. Stop at the first failed preparation
and report its error only after earlier expressions have been emitted.
The order result assumes a fixed dictionary environment and independent
per-expression checks. It does not assert purity of the Rust frontend.
-/
namespace Yulang.UnifiedInference.SccProjection.WeakTail

open Fresh (Base)
open GroupedDispatch
open WeakKeys (Select)

abbrev Key := Nat × Nat
abbrev Owners := List (Option Key)
abbrev Table := List (Key × Base)

/-- The Rust implementation builds this vector sparsely. -/
def slots (xs : Owners) (t : Table) :=
  xs.map fun k => k.bind (fun i => t.lookup i)

def check (xs : Owners) (t : Table) (out : List (Option Base)) :=
  decide ((t.map Prod.fst).Nodup) && decide (slots xs t = out)

def assign (out : List (Option Base)) (earlier : Slots) : Slots :=
  receive (fun i => out[i]?.join) earlier

variable {xs : Owners} {t : Table} {out : List (Option Base)}
variable {i : Nat} {k : Key} {b : Base}

theorem loaded (h : check xs t out) (owner : xs[i]? = some (some k))
    (chosen : t.lookup k = some b) (earlier : Slots) :
    assign out earlier i = some b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← h.2]
  simp [assign,receive,slots,List.getElem?_map,owner,chosen]

theorem untouched (h : check xs t out)
    (skip : xs[i]?.join.bind (fun key => t.lookup key) = none) (earlier : Slots) :
    assign out earlier i = earlier i := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← h.2]
  cases hx : xs[i]? with
  | none => simp [assign,receive,slots,List.getElem?_map,hx]
  | some x =>
    rw [hx] at skip
    change x.bind (fun key => t.lookup key) = none at skip
    simp [assign,receive,slots,List.getElem?_map,hx,skip]

/-- The key returned by an independent use is forced to coincide
with the stored one, even if a different local default was available. -/
theorem provides {s : WeakKeys.Input} {caps : WeakKeys.Caps} {actual : Base}
    (decision : WeakKeys.check s b (some caps))
    (h : check xs t out) (owner : xs[i]? = some (some k))
    (chosen : t.lookup k = some b) (use : Select s actual) (earlier : Slots) :
    assign out earlier i = some actual := by
  have ok : Select s b := (WeakKeys.accepted decision).mp rfl
  rw [← WeakKeys.unique ok use]
  exact loaded h owner chosen earlier

theorem routed {α : Type} [DecidableEq α] {p : StoredDispatch.Plan α} {path : List α}
    {dest : Nat} (ok : StoredDispatch.Unambiguous p)
    (edge : StoredDispatch.Entry.mk path dest i ∈ p)
    (h : check xs t out) (owner : xs[i]? = some (some k))
    (chosen : t.lookup k = some b) (earlier fallback defaults : Slots) :
    invoke (capture (assign out earlier) (StoredDispatch.index p path))
      fallback defaults dest = some b := by
  have key := loaded h owner chosen earlier
  exact (StoredDispatch.reopen ok edge (.localUse _ _) key fallback defaults).preserves key

variable {α β σ ε : Type}

/-- The use list is append-only. If the export set also matches,
a second call can reuse the first result without solving again. -/
theorem same {γ : Type} {uses more : List α} {early final : β}
    (sameLen : uses.length = (uses ++ more).length)
    (wanted : early = final) (solve : List α → β → γ) :
    solve uses early = solve (uses ++ more) final := by
  simp at sameLen
  simp [sameLen,wanted]

def prepare (inspect : α → Except ε β) : List α → List (Except ε β)
  | [] => []
  | x :: xs =>
    match inspect x with
    | .error e => [.error e]
    | .ok b => .ok b :: prepare inspect xs

theorem checks (inspect : α → Except ε β) (args : List α) :
    (prepare inspect args).length ≤ args.length := by
  induction args with
  | nil => simp [prepare]
  | cons x xs ih =>
    simp only [prepare]
    cases inspect x <;> simp [ih]

def emit (run : β → σ → Except ε σ) : List (Except ε β) → σ → Except ε σ
  | [], state => .ok state
  | .error e :: _, _ => .error e
  | .ok b :: tail, state =>
    match run b state with
    | .error e => .error e
    | .ok next => emit run tail next

def source (inspect : α → Except ε β) (run : β → σ → Except ε σ) :
    List α → σ → Except ε σ
  | [], state => .ok state
  | x :: xs, state =>
    match inspect x with
    | .error e => .error e
    | .ok b =>
      match run b state with
      | .error e => .error e
      | .ok next => source inspect run xs next

/-- The state can include the whole emitted prefix and event trace.
The first failure, whether from checking or emitting, is unchanged. -/
theorem order (inspect : α → Except ε β) (run : β → σ → Except ε σ)
    (args : List α) (state : σ) :
    emit run (prepare inspect args) state = source inspect run args state := by
  induction args generalizing state with
  | nil => rfl
  | cons x xs ih =>
    cases h : inspect x with
    | error e => simp [prepare,source,emit,h]
    | ok b =>
      cases g : run b state <;> simp [prepare,source,emit,h,g,ih]

end Yulang.UnifiedInference.SccProjection.WeakTail
