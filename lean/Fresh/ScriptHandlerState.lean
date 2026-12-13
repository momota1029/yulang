import Fresh.ScriptCall
import Fresh.EffectTrace

/-! §5.2–5.5. Extra arguments of an explicit reinstallation are values
    of the new arm. A bare resume still bypasses all the arms. -/
namespace Fresh.ScriptHandlerState
open ScriptHandler Effect

variable {V A B : Type} {w n : Nat}
abbrev Args (w : Nat) (V : Type) := Fin w → V

def load (base : Nat) (r : Cells V) : Args w V := fun i => r (base + i.val)

def store (base : Nat) (r : Cells V) : List V → Cells V
  | [] => r
  | v::vs => store (base+1) (fun j => if j = base then v else r j) vs

theorem outside (xs : List V) (r : Cells V) (base i : Nat)
    (miss : i < base ∨ base + xs.length ≤ i) : store base r xs i = r i := by
  induction xs generalizing r base with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons] at miss
    rw [store, ih _ _ (by omega),ite_eq_right (by omega)]

theorem field (xs : List V) (r : Cells V) (base i : Nat) (h : i < xs.length) :
    store base r xs (base+i) = xs[i] := by
  induction xs generalizing r base i with
  | nil => simp at h
  | cons v vs ih =>
    rw [store]
    cases i with
    | zero => simp [outside vs _ (base+1) base (Or.inl (by omega))]
    | succ i =>
      rw [show base + (i+1) = base+1+i by omega, ih _ _ _ (by simpa using h)]
      rfl

theorem reload (base : Nat) (r : Cells V) (args : Args w V) :
    load base (store base r (List.ofFn args)) = args := by
  funext i
  rw [load,field _ _ _ _ (by simp)]
  simp

/-- The instruction need not allocate an argument vector. Each source
    was staged outside the destination interval before the transfer. -/
def copy (base : Nat) (r : Cells V) : List Nat → Cells V
  | [] => r
  | i::is => copy (base+1) (fun j => if j = base then r i else r j) is

theorem staged (src : List Nat) (r : Cells V) (base : Nat)
    (apart : ∀ i ∈ src, i < base ∨ base + src.length ≤ i) :
    copy base r src = store base r (src.map r) := by
  induction src generalizing r base with
  | nil => rfl
  | cons i is ih =>
    simp only [List.length_cons] at apart
    rw [copy, List.map_cons,store,ih]
    · congr 1
      apply List.map_congr_left
      intro j m
      have := apart j (by simp [m])
      exact ite_eq_right (by omega)
    · intro j m
      have := apart j (by simp [m])
      omega

/-- Body restoration and the reply cannot overwrite an arm parameter.
    Reads outside both regions still observe the shared store. -/
theorem restart_args (base : Nat) (args : Args w V) (body : Nat → Bool)
    (frozen live : Cells V) (reply : Nat) (x : V)
    (apart : ∀ i : Fin w, body (base+i.val) = false)
    (inside : body reply = true) :
    let r := restart body frozen (store base live (List.ofFn args)) reply x
    load base r = args ∧ r reply = x ∧
      ∀ i, body i = false → (i < base ∨ base + w ≤ i) → r i = live i := by
  refine ⟨?_,by simp [restart],?_⟩
  · funext i
    have ne : base+i.val ≠ reply := by
      intro eq
      have h := apart i
      rw [eq,inside] at h
      contradiction
    simpa [load,restart,ne,apart] using congrFun (reload base live args) i
  · intro i h miss
    have ne : i ≠ reply := fun eq => Bool.false_ne_true (h.symm.trans (eq ▸ inside))
    simp [restart,h,ne,outside (List.ofFn args) live base i (by simpa using miss)]

structure Handler (n w : Nat) (V A B : Type) where
  accepts : Mark n → Nat → Args w V → Bool
  value : A → Args w V → Trace n B
  arm : Mark n → Nat → Args w V → (Nat → Trace n A) →
    (Nat → Args w V → Trace n B) → Trace n B

variable (h : Handler n w V A B)

def run : Trace n A → Args w V → Trace n B
  | .ret v, s => h.value v s
  | .ask op x k, s =>
    if h.accepts op x s then h.arm op x s k fun a next => run (k a) next
    else .ask op x fun a => run (k a) s

def execute (base : Nat) : Trace n A → Cells V → Trace n B
  | .ret v, r => h.value v (load base r)
  | .ask op x k, r =>
    if h.accepts op x (load base r) then
      h.arm op x (load base r) k fun a next =>
        execute base (k a) (store base r (List.ofFn next))
    else .ask op x fun a => execute base (k a) r

/-- All shots start with their own argument vector. This is equality
    of result trees, including guard misses and forwarded requests. -/
theorem compile (base : Nat) (t : Trace n A) (r : Cells V) :
    execute h base t r = run h t (load base r) := by
  induction t generalizing r with
  | ret => rfl
  | ask op x k ih =>
    rw [execute,run]
    split
    · exact congrArg (h.arm op x _ k) (funext fun a => funext fun next => by rw [ih,reload])
    · exact congrArg (Trace.ask op x) (funext fun a => ih a r)

/-- Link the in-place transfer at one resume instruction with all
    subsequent installations. The reply cell belongs to the action. -/
theorem resume (base : Nat) (t : Trace n A) (body : Nat → Bool)
    (frozen live : Cells V) (reply : Nat) (x : V)
    (src : List Nat) (args : Args w V)
    (values : src.map live = List.ofFn args)
    (staging : ∀ i ∈ src, i < base ∨ base + src.length ≤ i)
    (apart : ∀ i : Fin w, body (base+i.val) = false) (inside : body reply = true) :
    execute h base t (restart body frozen (copy base live src) reply x) = run h t args := by
  rw [staged src live base staging,values,compile,
    (restart_args base args body frozen live reply x apart inside).1]

end Fresh.ScriptHandlerState
