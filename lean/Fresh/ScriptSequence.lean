import Fresh.ScriptHost
import Fresh.ScriptStateRows

/-! Ordered, straight-line handlers of unit-returning operations. The source
    interpreter distinguishes a bare continuation from an explicit recursive
    call. The code projection also records the protection bit on each send. -/
namespace Fresh.Effect.ScriptRows.Sequence
open CollectorCheck ScriptHandlerState ScriptHost

inductive Instr where
  | send (op : Pair) (payload : Nat)
  | resume (wrap : Bool)
  deriving DecidableEq

structure Clause where
  target : Pair
  body : List Instr
  deriving DecidableEq

variable {n : Nat}

def eval (k again : Nat → Trace n Unit) : List Instr → Trace n Unit
  | [] => .ret ()
  | .send op x :: rest => .ask (raw (key op)) x fun _ => eval k again rest
  | .resume wrap :: rest =>
    (if wrap then again 0 else k 0).bind fun _ => eval k again rest

def lower : List Instr → StateRows.Code 0 Unit Unit Unit
  | [] => .done ()
  | .send op x :: rest => .send (key op) x fun _ => lower rest
  | .resume false :: rest => .bare 0 fun _ => lower rest
  | .resume true :: rest => .again 0 (fun _ => ()) fun _ => lower rest

theorem lowering (k : Nat → Trace n Unit) (again : Nat → Args 0 Unit → Trace n Unit)
    (body : List Instr) :
    (lower body).eval k again = eval k (fun x => again x (fun _ => ())) body := by
  induction body with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | send => simp only [lower,StateRows.Code.eval,eval,ih]
    | resume b => cases b <;> simp [lower,StateRows.Code.eval,eval,ih]

variable (c : Clause)

def program : StateRows.Program 0 Unit Unit Unit where
  matchesOp op _ _ := decide (op = key c.target)
  value _ _ := ()
  arm _ _ _ := lower c.body

def handle : Trace n Unit → Trace n Unit
  | .ret _ => .ret ()
  | .ask o x k =>
    if o = raw (key c.target) then eval k (fun a => handle (k a)) c.body
    else .ask o x fun a => handle (k a)

theorem compile (t : Trace n Unit) (s : Args 0 Unit) :
    run ((program c).handler n) t s = handle c t := by
  induction t generalizing s with
  | ret => rfl
  | ask o x k ih =>
    rw [run, handle]
    have accepts : ((program c).handler n).accepts o x s = true ↔
        o = raw (key c.target) := by
      change (decide (o = raw o.key) && decide (o.key = key c.target)) = true ↔ _
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨a,b⟩ => a.trans (congrArg raw b),fun e => by subst o; exact ⟨rfl,rfl⟩⟩
    simp only [accepts]
    split
    · exact (lowering k _ c.body).trans (congrArg (fun g => eval k g c.body)
        (funext fun a => ih a _))
    · exact congrArg (Trace.ask o x) (funext fun a => ih a _)

def permits (r : StateRows.Report) : Instr → Bool
  | .send op _ => decide (key op ∈ r.emitted.map key)
  | .resume wrap => wrap || r.excluded.isEmpty

def valid (r : StateRows.Report) :=
  (r.excluded.all fun op => decide (key op = key c.target)) && c.body.all (permits r)

theorem checked (r : StateRows.Report) (ok : valid c r = true) : (program c).Valid r := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  constructor
  · intro op mem x s
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp mem
    exact decide_eq_true (ok.1 v h)
  · intro op x s _
    change (lower c.body).valid r
    suffices ∀ body : List Instr, (∀ i ∈ body, permits r i = true) → (lower body).valid r from
      this _ ok.2
    intro body
    induction body with
    | nil => exact fun _ => True.intro
    | cons i rest ih =>
      intro h
      have first := h i (.head _)
      have tail := ih fun j m => h j (.tail _ m)
      cases i with
      | send => exact ⟨of_decide_eq_true first,fun _ => tail⟩
      | resume b =>
        cases b
        · exact ⟨by simpa [permits] using first,fun _ => tail⟩
        · exact fun _ => tail

def interpret (mask : Permission) (t : Trace n Unit) :=
  Collect.moveMarks release (handle c (Collect.moveMarks (admit mask) t))

theorem correspondence (r : StateRows.Report) (graph : r.check = true)
    (ok : valid c r = true) (input : Row n) (t : Trace n Unit) (h : StateRows.safe input t)
    (out : Key) (base : Nat) (cells : ScriptHandler.Cells Unit) :
    (program c).execute r base cells t = interpret c r.mask t ∧
    StateRows.safe (close out (r.forced r.result input)) (observe out (interpret c r.mask t) []) := by
  have eq : (program c).execute r base cells t = interpret c r.mask t := by
    rw [StateRows.Program.execute,ScriptHandlerState.compile,compile,interpret]
  refine ⟨eq,?_⟩
  rw [← eq]
  exact terminal out _ ((program c).execution r graph (checked c r ok) input base cells t h) []

abbrev Send := Pair × Nat

def action : List Send → Trace 0 Unit
  | [] => .ret ()
  | (p,x)::xs => .ask (raw (key p)) x fun _ => action xs

def row (xs : List Send) : Row 0 := fun o => o.key ∈ xs.map (key ∘ Prod.fst)

theorem action_safe (xs : List Send) : StateRows.safe (row xs) (action xs) := by
  induction xs with
  | nil => exact True.intro
  | cons item xs ih =>
    exact ⟨.head _,fun _ => ih.mono (fun _ h => List.mem_cons_of_mem _ h) (fun _ => id)⟩

def keys (r : StateRows.Report) (xs : List Send) : List Key :=
  ((xs.map (key ∘ Prod.fst)).filter fun k => decide (k ∉ r.excluded.map key)) ++
    r.emitted.map key

/-- After exiting the last boundary, the key determines the whole mark.
    Compare the result of Rust activation against all graph models. -/
theorem activation (r : StateRows.Report) (graph : r.check = true) (xs : List Send)
    (actual : List Pair) (same : CollectorCheck.Report.agrees (keys r xs) (actual.map key) = true)
    (o : Mark 0) : r.forced r.result (row xs) o ↔ o.key ∈ actual.map key := by
  have unique (k : Key) : o = raw k ↔ o.key = k :=
    ⟨fun h => congrArg Mark.key h, fun h => Mark.ext h fun i => Fin.elim0 i⟩
  rw [← (CollectorCheck.Report.agrees_iff ..).mp same, r.exact graph]
  simp only [StateRows.Report.projected, row, keys, List.mem_append, List.mem_filter,
    decide_eq_true_eq, ne_eq, unique]
  constructor
  · rintro (⟨h,absent⟩ | ⟨k,h,e⟩)
    · exact .inl ⟨h,fun mem => absent _ mem rfl⟩
    · exact .inr (e.symm ▸ h)
  · rintro (⟨h,absent⟩ | h)
    · exact .inl ⟨h,fun _ mem e => absent (e.symm ▸ mem)⟩
    · exact .inr ⟨_,h,rfl⟩

structure Image where
  body : List (Pair × Nat × Bool)
  clause : Clause
  deriving DecidableEq

def pack (mask : Permission) (xs : List Send) : Image :=
  ⟨xs.map fun (p,x) => (p,x,!(mask.allows (key p))), c⟩

def replay : List (Pair × Nat × Bool) → Trace 1 Unit
  | [] => .ret ()
  | (p,x,hidden)::xs =>
    .ask ⟨key p,fun _ => if hidden then 1 else 0⟩ x fun _ => replay xs

theorem protect (mask : Permission) (xs : List Send) :
    replay (pack c mask xs).body = Collect.moveMarks (admit mask) (action xs) := by
  induction xs with
  | nil => rfl
  | cons item xs ih =>
    obtain ⟨p,x⟩ := item
    have mark : (⟨key p,fun _ => if !(mask.allows (key p)) then 1 else 0⟩ : Mark 1) =
        admit mask (raw (key p)) := by
      refine Mark.ext rfl ?_
      intro i
      refine Fin.cases ?_ (fun j => Fin.elim0 j) i
      simp [admit,raw,origin]
      split <;> simp_all
    simp only [pack,List.map_cons,replay,action,Collect.moveMarks,mark] at *
    rw [ih]

def Image.run (vm : Image) :=
  Collect.moveMarks release (execute ((program vm.clause).handler 1) 0
    (replay vm.body) (fun _ => ()))

theorem link (r : StateRows.Report) (graph : r.check = true) (ok : valid c r = true)
    (xs : List Send) (vm : Image) (matchCode : vm = pack c r.mask xs) (out : Key) :
    vm.run = interpret c r.mask (action xs) ∧
    StateRows.safe (close out (r.forced r.result (row xs))) (observe out vm.run []) := by
  subst vm
  rw [Image.run,protect]
  have h := correspondence c r graph ok (row xs) _ (action_safe xs) out 0 (fun _ => ())
  obtain ⟨eq,safe⟩ := h
  rw [← eq] at safe
  exact ⟨eq,safe⟩

/-- An invalid payload index cannot certify even an empty output. -/
def stdout (out : Key) (bytes : List (List Nat)) (t : Trace 0 Unit) :=
  (observe out t []).bind fun (log,_) =>
    .ret ((log.mapM (fun i => bytes[i]?)).map List.flatten)

end Fresh.Effect.ScriptRows.Sequence
