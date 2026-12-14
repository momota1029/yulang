import Fresh.ScriptFieldHandler

/-! §3b.3, §4.3, §5.2. Join records after control flow has selected a
    producer. An absent field needs no inhabitant of its payload type. -/
namespace Fresh.Effect.Packet.FieldMatch.Join
variable {F V Γ A B : Type} {n w : Nat}

/-- No column, or a presence bit and a possibly unwritten register.
    A missing outer option from 'load' means an invalid read. -/
inductive Cell (V : Type) where
  | vacant
  | slot (present : Bool) (payload : Option V)

def load : Cell V → Option (Option V)
  | .vacant | .slot false _ => some none
  | .slot true value => value.map some

/-- The selected predecessor is first. Reuse a one-sided column.
    If it is on the other side its contents can be arbitrary. With
    two columns, transfer a payload only after testing presence. -/
def transfer (stale : Option V) : Cell V → Cell V → Cell V
  | x, .vacant => x
  | .vacant, .slot .. => .slot false stale
  | .slot false _, .slot .. => .slot false none
  | .slot true v, .slot .. => .slot true v

theorem selected (stale : Option V) (x y : Cell V) :
    load (transfer stale x y) = load x := by
  cases x with
  | vacant => cases y <;> rfl
  | slot p v => cases p <;> cases y <;> rfl

/-- A path records already evaluated tests, one per visited fork.
    The arms may have different shapes and different depths. -/
inductive Plan (F V : Type) where
  | leaf (fields : F → Option V)
  | fork (left right : Plan F V)

namespace Plan

def source : Plan F V → List Bool → F → Option V
  | .leaf r, _, k => r k
  | .fork l r, b, k =>
    if b.headD false then l.source b.tail k else r.source b.tail k

def emit (stale : F → Option V) : Plan F V → List Bool → F → Cell V
  | .leaf r, _, k => match r k with
    | none => .vacant
    | some v => .slot true (some v)
  | .fork l r, b, k =>
    let x := emit stale l b.tail k
    let y := emit stale r b.tail k
    if b.headD false then transfer (stale k) x y else transfer (stale k) y x

variable (t : Plan F V) (stale : F → Option V) (b : List Bool) (k : F)

theorem safe : load (emit stale t b k) = some (t.source b k) := by
  induction t generalizing b with
  | leaf r => simp only [emit,source]; cases r k <;> rfl
  | fork l r il ir =>
    simp only [emit,source]
    split <;> rw [selected]
    · exact il _
    · exact ir _

/-- Every producer with the field contributes its payload bound.
    Only producers without the field contribute the default bound. -/
def demands (k : F) (fallback : V) (upper : V → Prop) : Plan F V → Prop
  | .leaf r => upper ((r k).getD fallback)
  | .fork l r => demands k fallback upper l ∧ demands k fallback upper r

theorem exact (fallback : V) (upper : V → Prop) :
    demands k fallback upper t ↔
      ∀ path, ∃ v, load (emit stale t path k) = some v ∧ upper (v.getD fallback) := by
  simp only [safe,Option.some.injEq]
  induction t with
  | leaf r =>
    refine ⟨fun h _ => ⟨r k,rfl,h⟩,fun h => ?_⟩
    obtain ⟨_,rfl,hv⟩ := h []
    exact hv
  | fork l r il ir =>
    rw [demands,il,ir]
    refine ⟨fun h path => ?_,fun h => ⟨fun p => h (true :: p),fun p => h (false :: p)⟩⟩
    rw [source]
    split
    · exact h.1 _
    · exact h.2 _

def unpack (layout : Layout F w) : F → Option V :=
  fun name => (load (read layout (pack layout (emit stale t b)) name)).join

theorem restored {layout : Layout F w} (valid : Valid layout) :
    t.unpack stale b layout = t.source b := by
  funext name
  rw [unpack,restore valid,safe]
  rfl

theorem matched {layout : Layout F w} (valid : Valid layout)
    (fs : List (Field F V Γ)) (env : Γ) :
    run (n := n) (t.unpack stale b layout) fs env = run (t.source b) fs env := by
  rw [restored _ _ _ valid]

end Plan
/-- A sender has a plan, a path through it, and a layout. No typed
    filler is required, even when the payload type is empty. -/
structure Sends (F V : Type) where
  plan : Key → Nat → Plan F V
  path : Key → Nat → List Bool
  stale : Key → Nat → F → Option V
  width : Key → Nat → Nat
  layout : ∀ o x, Layout F (width o x)
  valid : ∀ o x, Valid (layout o x)

variable (s : Sends F V) (p : Handler F V Γ A B)
    (given : ∀ o x, (s.plan o x).source (s.path o x) = p.store.read o x)

def received (s : Sends F V) (o : Key) (x : Nat) :=
  (s.plan o x).unpack (s.stale o x) (s.path o x) (s.layout o x)

include given in
theorem same : received s = p.store.read := by
  funext o x
  exact (Plan.restored _ _ _ (s.valid o x)).trans (given o x)

def lowered :
    Handler F V Γ A B :=
  { p with store := { p.store with
      read := received s
      present := by rw [same s p given]; exact p.store.present } }

private theorem store_eq {x y : Store F V}
    (req : x.required = y.required) (read : x.read = y.read) : x = y := by
  cases x
  cases y
  congr

include given in
theorem handler (env : Γ) :
    (lowered s p given).run (n := n) env = p.run env := by
  have eq : lowered s p given = p := by
    unfold lowered
    congr 1
    exact store_eq rfl (same s p given)
  rw [eq]

open ScriptRows ScriptRows.Clauses ScriptRows.OpenRecord

include given in
/-- Use the report for the original clauses, including their defaults
    and raw resumes. Joining and packing introduces no further request. -/
theorem inferred {α κ : Type} [DecidableEq α] [DecidableEq κ]
    (ts : List Table) (base : Context α) (e : Form κ) (need : Products.Layout κ)
    (src : OpenRecord.Input κ) (allow : Atom → Permission) (ρ : Atom → Row n)
    {x y : Interval.UnionFlow.Ty α} {upper : Row n} {report : Report α}
    (localOp : ∀ o, (allow (.operation o)).allows o = true)
    (declared : ∀ o, ρ (.operation o) (raw o))
    (built : p.infer ts base e need src allow = some report)
    (offer : report.Offers x y ρ upper) (env : Γ) :
    ((lowered s p given).run env).Fits (fun z => upper (release z)) (fun _ => True) := by
  rw [handler s p given]
  exact p.inferred ts base e need src allow ρ localOp declared built offer env

end Fresh.Effect.Packet.FieldMatch.Join
