import Fresh.ScriptClauseTerm
import Fresh.ScriptPacket

/-! §3b.3 and §5.2. A missing field in a refutable pattern takes the
    miss edge. An optional field with a default evaluates it in the
    prefix environment. Later fields run only on a hit. -/
namespace Fresh.Effect.Packet.FieldMatch
open ScriptRows.Clauses
variable {F V Γ : Type} {n w : Nat}

structure Field (F V Γ : Type) where
  name : F
  fallback : Option (Term Empty Empty Γ V)
  test : Option (V → Bool)
  bind : Γ → V → Γ

def Field.total (required : F → Bool) (f : Field F V Γ) :=
  (required f.name || f.fallback.isSome) && f.test.isNone

def Field.accept (f : Field F V Γ) (v : V) :=
  (f.test.map fun t => t v).getD true

def Field.effects (f : Field F V Γ) :=
  f.fallback.toList.flatMap fun e => e.scan.keys

def run (r : F → Option V) : List (Field F V Γ) → Γ → Trace n (Option Γ)
  | [], env => .ret (some env)
  | f :: fs, env =>
    let next := fun v => if f.accept v then run r fs (f.bind env v) else .ret none
    match r f.name with
    | some v => next v
    | none => match f.fallback with
      | none => .ret none
      | some rhs => (rhs.eval env).bind next

theorem miss {r : F → Option V} {f : Field F V Γ} (fs : List (Field F V Γ)) (env : Γ)
    (absent : r f.name = none) (no : f.fallback = none) :
    run (n := n) r (f :: fs) env = .ret none := by
  simp [run,absent,no]

theorem present {r : F → Option V} {f : Field F V Γ} (fs : List (Field F V Γ)) (env : Γ)
    {v} (found : r f.name = some v) :
    run (n := n) r (f :: fs) env =
      if f.accept v then run r fs (f.bind env v) else .ret none := by
  simp [run,found]

/-- All default effects are included conservatively. No assumption
    about individual default traces or their number of resumes. -/
theorem sound (required : F → Bool) (r : F → Option V)
    (given : ∀ k, required k = true → (r k).isSome = true)
    (fs : List (Field F V Γ)) (env : Γ) (row : Row n)
    (seeds : ∀ k ∈ fs.flatMap Field.effects, row (raw k)) :
    (run r fs env).Fits row (fun result =>
      fs.all (Field.total required) = true → result.isSome = true) := by
  induction fs generalizing env with
  | nil => exact fun _ => rfl
  | cons f fs ih =>
    simp only [List.flatMap_cons,List.forall_mem_append] at seeds
    have both (h : (f :: fs).all (Field.total required) = true) :
        f.total required = true ∧ fs.all (Field.total required) = true := by
      simpa only [List.all_cons,Bool.and_eq_true] using h
    have next (v : V) :
        (if f.accept v then run r fs (f.bind env v) else Trace.ret none).Fits row
          (fun result => (f :: fs).all (Field.total required) = true → result.isSome = true) := by
      split
      · exact (ih _ seeds.2).mono (fun _ => id) fun _ h m =>
          h (both m).2
      · rename_i fail
        intro m
        have yes := (both m).1
        have no := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp yes).2
        simp [Field.accept,no] at fail
    rw [run]
    cases h : r f.name with
    | some v => exact next v
    | none =>
      cases d : f.fallback with
      | none =>
        intro m
        have yes := (both m).1
        have req : required f.name = true := by
          simpa [d] using (Bool.and_eq_true_iff.mp yes).1
        have found := given f.name req
        simp [h] at found
      | some rhs =>
        have ok : (rhs.eval env).Fits row (fun _ => True) :=
          rhs.sound row Empty.elim
            ⟨fun k m => seeds.1 k (by simp [Field.effects,d,m]),fun _ y => y.elim⟩ env
        exact (ok.bind fun v _ => next v).mono (fun _ h => h.elim id id) (fun _ => id)

/-- A missed pattern forwards the original packet and continuation.
    A non-refutable arm needs no hypothesis about that path. -/
theorem dispatch {A : Type} (required : F → Bool) (r : F → Option V)
    (given : ∀ k, required k = true → (r k).isSome = true)
    (fs : List (Field F V Γ)) (env : Γ) (row : Row n) (post : A → Prop)
    (hit : Γ → Trace n A) (next : Trace n A)
    (seeds : ∀ k ∈ fs.flatMap Field.effects, row (raw k))
    (yes : ∀ s, (hit s).Fits row post)
    (no : fs.all (Field.total required) = false → next.Fits row post) :
    ((run r fs env).bind fun m => m.elim next hit).Fits row post := by
  have bound := sound required r given fs env row seeds
  refine (bound.bind (b := row) (Q := post) (f := fun m => m.elim next hit) ?_).mono
    (fun _ h => h.elim id id) (fun _ => id)
  intro m total
  cases m with
  | some s => exact yes s
  | none =>
    apply no
    cases eq : fs.all (Field.total required)
    · rfl
    · exact Bool.noConfusion (total eq)

/-- The filler for a missing slot is never projected as a payload.
    A producer may choose a different physical order and filler. -/
def freeze (pad : F → V) (r : F → Option V) (k : F) :=
  ((r k).isSome,(r k).getD (pad k))

def decode (l : Layout F w) (packet : Vector (Bool × V) w) (k : F) :=
  let (present,v) := read l packet k
  if present then some v else none

theorem restored {l : Layout F w} (valid : Valid l) (pad : F → V) (r : F → Option V) :
    decode l (pack l (freeze pad r)) = r := by
  funext k
  unfold decode
  rw [restore valid]
  cases eq : r k <;> simp [freeze,eq]

theorem compiled {l : Layout F w} (valid : Valid l) (pad : F → V) (r : F → Option V)
    (fs : List (Field F V Γ)) (env : Γ) :
    run (n := n) (decode l (pack l (freeze pad r))) fs env = run r fs env := by
  rw [restored valid]

end Fresh.Effect.Packet.FieldMatch
