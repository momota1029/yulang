import Fresh.ScriptProductArms

/-! §3b.3 and §5.2. Each operation arm must cover its own declared
    packet and its own default. The nested fields supplied by the
    caller may be required even when a replacement can omit them. -/
namespace Fresh.Effect.Packet.FieldMatch.Operation
open ProductCoverage.Tree ScriptRows ScriptRows.Clauses ScriptRows.OpenRecord
open Normal.Product (Build Schema)

/-- Embed the declared payload in the shape used after defaulting. -/
inductive Supply : Schema → Schema → Type where
  | same : Supply s s
  | pair : Supply u s → Supply v t → Supply (.pair u v) (.pair s t)
  | required : Supply u s → Supply u (.field s)
  | optional : Supply u s → Supply (.field u) (.field s)

variable {s u : Schema} {Γ A B : Type} {n : Nat}

def Supply.put : {u s : Schema} → Supply u s → Value u → Value s
  | _, _, .same, x => x
  | _, _, .pair a b, x => (a.put x.1,b.put x.2)
  | _, _, .required a, x => some (a.put x)
  | _, _, .optional a, x => x.map a.put

def Supply.covers : {u s : Schema} → Supply u s → Test s → Bool
  | _, s, .same, t => ProductCoverage.Tree.check s (fun _ => t) [()] (fun _ => false)
  | _, _, .pair a b, t => a.covers t.1 && b.covers t.2
  | _, _, .required a, t => a.covers t.2
  | _, .field s, .optional a, t => t.1.any (ProductCoverage.Tree.accepts s t.2) && a.covers t.2

private def sample : (s : Schema) → Value s
  | .bit => false
  | .int => (0:Int)
  | .pair a b => (sample a,sample b)
  | .field _ => none

theorem Supply.exact (a : Supply u s) (t : Test s) :
    a.covers t = true ↔ ∀ x, ProductCoverage.Tree.accepts s t (a.put x) = true := by
  induction a with
  | same =>
    simp [covers,exact_coverage,put,accepts_iff]
  | @pair u s v t' a b ia ib =>
    rw [covers,Bool.and_eq_true,ia,ib]
    constructor
    · exact fun h p => Bool.and_eq_true_iff.mpr ⟨h.1 p.1,h.2 p.2⟩
    · intro h
      exact ⟨fun x => (Bool.and_eq_true_iff.mp (h (x,sample v))).1,
        fun y => (Bool.and_eq_true_iff.mp (h (sample u,y))).2⟩
  | required a ih => exact ih _
  | optional a ih =>
    rw [covers,Bool.and_eq_true,ih]
    constructor
    · intro h x
      cases x with
      | none => exact h.1
      | some y => exact h.2 y
    · exact fun h => ⟨h none,fun y => h (some y)⟩

structure Packet (s : Schema) where
  shape : Key → Schema
  supply : ∀ o, Supply (shape o) s
  data : ∀ o, Nat → Option (Value (shape o))

def Packet.store (p : Packet s) : Store Unit (Value s) where
  required _ _ := false
  read o i _ := (p.data o i).map (p.supply o).put
  present _ _ _ h := by contradiction

structure Clause (s : Schema) (Γ A B : Type) where
  key : Key
  test : Test s
  fallback : Build Γ s
  bind : Γ → Value s → Γ
  guard : Option (Term Nat A Γ Bool)
  body : Term Nat A Γ B
  port : Nat

variable (p : Packet s) (a : Clause s Γ A B)

def certified := (p.supply a.key).covers a.test && a.fallback.covers a.test

def field (erase : Bool) : Field Unit (Value s) Γ :=
  ⟨(),some a.fallback.term,if erase && certified p a then none else some (ProductCoverage.Tree.accepts s a.test),a.bind⟩

def lower (erase : Bool) : Arm Unit (Value s) Γ A B :=
  ⟨a.key,[field p a erase],a.guard,a.body,a.port⟩

theorem total :
    (lower p a true).total p.store.required = (certified p a && a.guard.isNone) := by
  cases h : certified p a <;> simp [Arm.total,lower,field,Field.total,h]

theorem same_match (x : Nat) (env : Γ) :
    run (n := n) (p.store.read a.key x) [field p a false] env =
      run (p.store.read a.key x) [field p a true] env := by
  cases h : certified p a with
  | false => simp [field,h]
  | true =>
    obtain ⟨yes,alt⟩ := Bool.and_eq_true_iff.mp h
    simp only [field,h,Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte,run,
      Packet.store,Field.accept,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none]
    cases e : p.data a.key x with
    | some v => simp [((p.supply a.key).exact a.test).mp yes v]
    | none =>
      simp only [Option.map_none]
      apply (a.fallback.sound a.test alt env).bind_eq
      intro v ok
      simp [ok]

theorem same_select (x : Nat) (env : Γ) (k : Kont n A) (next : Trace n B) :
    (lower p a false).select p.store env x k next =
      (lower p a true).select p.store env x k next := by
  simp only [Arm.select,lower,same_match]

variable (arms : List (Clause s Γ A B)) (base : Handler Unit (Value s) Γ A B)

def install (erase : Bool) : Handler Unit (Value s) Γ A B :=
  {base with store := p.store, arms := arms.map fun c => lower p c erase}

theorem same_choose (env : Γ) (o : Mark n) (x : Nat) (k : Kont n A) (next : Trace n B) :
    (install p arms base false).choose env o x k next (install p arms base false).arms =
      (install p arms base true).choose env o x k next (install p arms base true).arms := by
  suffices ∀ xs : List (Clause s Γ A B),
      (install p arms base false).choose env o x k next (xs.map fun c => lower p c false) =
        (install p arms base true).choose env o x k next (xs.map fun c => lower p c true) from
    this arms
  intro xs
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.map_cons,Handler.choose,Handler.choose,ih]
    split
    · rename_i hit
      rw [ite_eq_left (show o = raw (lower p c true).key from hit)]
      exact same_select p c x env k _
    · rename_i miss
      rw [ite_eq_right (show o ≠ raw (lower p c true).key from miss)]

theorem same_trace (env : Γ) :
    (install p arms base false).run (n := n) env =
      (install p arms base true).run env := by
  suffices ∀ action : Trace n A, (install p arms base false).handle env action =
      (install p arms base true).handle env action from this _
  intro action
  induction action with
  | ret => rfl
  | ask o x k ih =>
    rw [Handler.handle,Handler.handle,funext ih,same_choose]

/-- The bound inferred with tests erased applies to the original
    sequence of packet matches, including forwarded continuations. -/
theorem inferred {α κ : Type} [DecidableEq α] [DecidableEq κ] (ts : List Table)
    (ctx : Context α) (e : Form κ) (need : Products.Layout κ) (src : OpenRecord.Input κ)
    (allow : Atom → Permission) (ρ : Atom → Row n)
    {x y : Interval.UnionFlow.Ty α} {upper : Row n} {report : Report α}
    (localOp : ∀ o, (allow (.operation o)).allows o = true)
    (declared : ∀ o, ρ (.operation o) (raw o))
    (built : (install p arms base true).infer ts ctx e need src allow = some report)
    (offer : report.Offers x y ρ upper) (env : Γ) :
    ((install p arms base false).run env).Fits (fun z => upper (release z)) (fun _ => True) := by
  rw [same_trace]
  exact Handler.inferred _ ts ctx e need src allow ρ localOp declared built offer env

/-- The normal exit and operation packets can have different shapes.
    Use collective coverage only on the former and one certificate
    per operation clause on the latter. -/
theorem both (ops : List (Clause s Γ (Option (Value u)) B))
    (values : List (Normal.Product.Arm Γ B u)) (ok : Normal.Product.check values = true)
    (h : Handler Unit (Value s) Γ (Option (Value u)) B)
    (l r : Γ × Option (Value u) → B)
    {α κ : Type} [DecidableEq α] [DecidableEq κ] (ts : List Table)
    (ctx : Context α) (e : Form κ) (need : Products.Layout κ) (src : OpenRecord.Input κ)
    (allow : Atom → Permission) (ρ : Atom → Row n)
    {x y : Interval.UnionFlow.Ty α} {upper : Row n} {report : Report α}
    (localOp : ∀ o, (allow (.operation o)).allows o = true)
    (declared : ∀ o, ρ (.operation o) (raw o))
    (built : (install p ops (Normal.Product.withArms values h l) true).infer
      ts ctx e need src allow = some report)
    (offer : report.Offers x y ρ upper) (env : Γ) :
    ((install p ops (Normal.Product.withArms values h r) false).run env).Fits
      (fun z => upper (release z)) (fun _ => True) := by
  rw [same_trace]
  exact Normal.Product.inferred values ok (install p ops h true) l r
    ts ctx e need src allow ρ localOp declared built offer env

theorem closed (ops : List (Clause s Γ (Option (Value u)) B))
    (values : List (Normal.Product.Arm Γ B u)) (ok : Normal.Product.check values = true)
    (h : Handler Unit (Value s) Γ (Option (Value u)) B)
    (l r : Γ × Option (Value u) → B)
    {α κ : Type} [DecidableEq α] [DecidableEq κ] (ts : List Table)
    (ctx : Context α) (e : Form κ) (need : Products.Layout κ) (src : OpenRecord.Input κ)
    (allow : Atom → Permission)
    (localOp : ∀ o, (allow (.operation o)).allows o = true)
    (built : (install p ops (Normal.Product.withArms values h l) true).operations
      ts ctx e need src allow = some []) (env : Γ) :
    ∃ v, (install p ops (Normal.Product.withArms values h r) false).run (n := n+1) env =
      .ret v := by
  rw [same_trace]
  change ∃ v, (Normal.Product.withArms values (install p ops h true) r).run (n := n+1) env = .ret v
  rw [← Normal.Product.independent values ok (install p ops h true) l r]
  exact Handler.closed _ ts ctx e need src allow localOp built env

namespace Examples

def take : Key := ⟨0,0⟩
def ask : Key := ⟨1,0⟩
def required : Packet (.field .bit) where
  shape _ := .bit
  supply _ := .required .same
  data _ x := if x == 0 then none else some false

def optional : Packet (.field .bit) where
  shape _ := .field .bit
  supply _ := .same
  data _ x := if x == 0 then none else some none

def read : Clause (.field .bit) Bool Nat Nat where
  key := take
  test := (none,fun _ => true)
  fallback := .present (.known true)
  bind _ v := v.getD false
  guard := none
  body := .pure fun x => if x then 1 else 0
  port := 3

theorem discharges :
    (lower required read true).total required.store.required = true := by decide +kernel

theorem missing_child :
    (lower optional read true).total optional.store.required = false := by decide +kernel

theorem missing_replacement :
    (lower required {read with fallback := .known none} true).total required.store.required =
      false := by decide +kernel

theorem guarded :
    (lower required {read with guard := some (.pure id)} true).total required.store.required =
      false := by decide +kernel

def program (x : Nat) : Handler Unit (Value (.field .bit)) Bool Nat Nat :=
  ⟨required.store,.send take (fun _ => x),.pure Prod.snd,[],1,2,4⟩

theorem forwarded :
    (install optional [read] (program 1) true).run (n := 1) false = .ask (raw take) 1 Trace.ret := by
  rfl

theorem suspended :
    (install required [{read with fallback := .present (.expr
      (.bind (.send ask fun _ => 0) (.pure fun p => p.2 == 1)))}] (program 0) true).run (n := 1) false =
      .ask (raw ask) 0 (fun y => .ret (if y == 1 then 1 else 0)) := by
  rfl

end Examples

end Fresh.Effect.Packet.FieldMatch.Operation
