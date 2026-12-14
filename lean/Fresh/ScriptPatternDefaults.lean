import Fresh.ScriptRecordDefault

/-! §3b.3. An irrefutable record pattern with defaults. The argument
    has already been evaluated. Each fallback has a value (including
    its latent row) and a separate row for evaluating the fallback at
    this stage. Only absence charges the latter to this stage. -/
namespace Fresh.Effect.ScriptRows.OpenRecord.Binding
open Products

structure Default where
  value : Nat
  action : Nat

variable {κ α : Type} [DecidableEq κ] {n : Nat}
    (defs : κ → Option Default) (need : Products.Layout κ) (src : Input κ)

/-- The pattern supplies one binding port per field. A field that
    is unused in the body still binds and can perform effects. -/
def read (b : Products.Layout κ) (k : κ) :=
  (field k b).or ((defs k).map Default.value)

def Admits (b : Products.Layout κ) :=
  (∀ k j, (k,j) ∈ need → ∃ i, read defs b k = some i) ∧
  match src with
  | .known a => b = a
  | .unknown port => ∀ k i, field k b = some i → i = port k

def Binds (s : Nat → α → Prop) :=
  ∀ b, Admits defs need src b → ∀ k i j, read defs b k = some i →
    (k,j) ∈ need → ∀ x, s i x → s j x

def Runs (stage : Nat) (r : Nat → Row n) :=
  ∀ b, Admits defs need src b → ∀ k j, (k,j) ∈ need → field k b = none →
    ∀ d, defs k = some d → ∀ x, r d.action x → r stage x

def missing (src : Input κ) (k : κ) : Bool :=
  match src with
  | .known b => (field k b).isNone
  | .unknown _ => true

variable (stage : Nat)

/-- Reuse the first-field-wins projection for the bound values.
    An inactive action contributes only a reflexive inclusion. -/
def add (e : Form κ) (p : κ × Nat) :=
  match defs p.1 with
  | none => e
  | some d => e.after p.1 d.value (if missing src p.1 then d.action else stage)

def form := need.foldl (add defs src stage) (.input stage)

omit [DecidableEq κ] in
private theorem snoc {P : Products.Layout κ → Prop} (nil : P [])
    (step : ∀ xs k i, P xs → P (xs ++ [(k,i)])) (xs : Products.Layout κ) : P xs := by
  suffices ∀ ys : Products.Layout κ, P ys.reverse by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons a ys ih =>
    obtain ⟨k,i⟩ := a
    rw [List.reverse_cons]
    exact step _ k i ih

theorem pick (k : κ) :
    (form defs need src stage).pick k =
      if k ∈ need.map Prod.fst then
        match defs k with
        | none => Pick.required
        | some d => Pick.optional d.value
      else Pick.required := by
  induction need using snoc with
  | nil => simp [form,Form.pick]
  | step xs l i ih =>
    have eq : form defs (xs ++ [(l,i)]) src stage =
        add defs src stage (form defs xs src stage) (l,i) := by simp [form]
    rw [eq]
    by_cases h : l = k
    · subst l
      cases m : defs k <;> by_cases mem : k ∈ xs.map Prod.fst <;>
        simp [add,Form.pick,ih,m,mem,Pick.orElse]
    · by_cases prior : k ∈ xs.map Prod.fst <;> cases m : defs l <;>
        simp [add,Form.pick,ih,m,h,prior,Ne.symm h]

theorem lookup (b : Products.Layout κ) (k : κ) (j : Nat) (mem : (k,j) ∈ need) :
    field k ((form defs need src stage).layout b) = read defs b k := by
  rw [← Form.lookup,pick,ite_eq_left (List.mem_map_of_mem mem : k ∈ need.map Prod.fst)]
  cases m : defs k <;> simp [Pick.select,read,m]

theorem allowed (b : Products.Layout κ) :
    Allowed (form defs need src stage) need src b ↔ Admits defs need src b := by
  have width : Products.accepts ((form defs need src stage).layout b) need = true ↔
      ∀ k j, (k,j) ∈ need → ∃ i, read defs b k = some i := by
    rw [Products.width]
    exact forall_congr' fun k => forall_congr' fun j => imp_congr_right fun mem => by
      rw [lookup defs need src stage b k j mem]
  cases src <;> simp only [Allowed,Compatible,Admits,width]

theorem binds (s : Nat → α → Prop) :
    Projects (form defs need src stage) need src s ↔ Binds defs need src s := by
  simp only [Projects,allowed,Binds]
  constructor
  · intro h b ok k i j hit mem
    exact h b ok k i j ((lookup defs need src stage b k j mem).trans hit) mem
  · intro h b ok k i j hit mem
    exact h b ok k i j ((lookup defs need src stage b k j mem).symm.trans hit) mem

/-- For a well-formed argument, a fallback contributes an immediate
    action exactly when at least one admitted layout omits its key. -/
theorem possible (ok : ∃ b, Admits defs need src b)
    (k : κ) (j : Nat) (mem : (k,j) ∈ need) (d : Default) (default : defs k = some d) :
    missing src k = true ↔ ∃ b, Admits defs need src b ∧ field k b = none := by
  cases src with
  | known a =>
    obtain ⟨b,h⟩ := ok
    have eq : b = a := h.2
    subst b
    constructor
    · exact fun m => ⟨a,h,by simpa [missing] using m⟩
    · rintro ⟨b,hb,notFound⟩
      have equal : b = a := hb.2
      subst b
      simp [missing,notFound]
  | unknown port =>
    let e := form defs need (.unknown port) 0
    have valid : ∃ b, Compatible e need port b := by
      obtain ⟨b,h⟩ := ok
      exact ⟨b,(allowed defs need (.unknown port) 0 b).mpr h⟩
    refine ⟨fun _ => ⟨_,(allowed defs need (.unknown port) 0 _).mp
      (samples e need port valid false),?_⟩,fun _ => rfl⟩
    rw [sample_lookup e need port false k j mem]
    have used : k ∈ need.map Prod.fst := List.mem_map_of_mem mem
    simp [e,pick,used,default,Pick.requiredKey]

theorem immediate (b : Products.Layout κ) (r : Nat → Row n) :
    (∀ j ∈ ((form defs need src stage).items b).map Records.Item.action,
      ∀ x, r j x → r stage x) ↔
    ∀ k j, (k,j) ∈ need → missing src k = true →
      ∀ d, defs k = some d → ∀ x, r d.action x → r stage x := by
  induction need using snoc with
  | nil => simp [form,Form.items,Records.Item.action]
  | step xs l i ih =>
    have eq : form defs (xs ++ [(l,i)]) src stage =
        add defs src stage (form defs xs src stage) (l,i) := by simp [form]
    rw [eq]
    cases m : defs l <;> cases absent : missing src l <;>
      simp only [add,m,Form.items,List.map_append,List.forall_mem_append,ih] <;>
      simp [m,absent,Records.Item.action,or_imp,forall_and]


theorem charged (ok : ∃ b, Admits defs need src b) (r : Nat → Row n) :
    (∀ b, Admits defs need src b →
      ∀ j ∈ ((form defs need src stage).items b).map Records.Item.action,
        ∀ x, r j x → r stage x) ↔ Runs defs need src stage r := by
  simp only [immediate]
  constructor
  · rintro h b arg k j mem miss d eq
    exact h b arg k j mem ((possible defs need src ok k j mem d eq).mpr ⟨b,arg,miss⟩) d eq
  · intro h _ _ k j mem missing d eq
    obtain ⟨b,arg,miss⟩ := (possible defs need src ok k j mem d eq).mp missing
    exact h b arg k j mem miss d eq

variable (p : Context α) (allow : Atom → Permission)

/-- One assignment for every possible argument of the open pattern.
    In particular the row bound is independent of which fields are
    present in an as yet unknown input. -/
def Typing (x y : Interval.UnionFlow.Ty α) (ρ : Atom → Row n) (upper : Row n) :=
  (∃ b, Admits defs need src b) ∧
  (∃ s, ((Interval.UnionFlow.Models p.values s ∧ Binds defs need src s) ∧
      Interval.UnionFlow.WeakCalls.Shared p.weak s) ∧
    Interval.UnionFlow.Sub x (s p.arg) ∧ Interval.UnionFlow.Sub (s p.result) y) ∧
  (∃ r, (p.rows.Admissible allow ρ r ∧ Binds defs need src r ∧
      Runs defs need src p.now r ∧ ∀ h ∈ p.handlers, Handler.Holds h r) ∧
    ∀ z, r p.observe z → upper (release z))

variable [DecidableEq α]

def infer := OpenRecord.infer (form defs need src p.now) need src p allow

theorem principal (x y : Interval.UnionFlow.Ty α) (ρ : Atom → Row n) (upper : Row n) :
    (∃ report, infer defs need src p allow = some report ∧ report.Offers x y ρ upper) ↔
      Typing defs need src p allow x y ρ upper := by
  rw [infer, OpenRecord.principal]
  simp only [OpenRecord.Typing,Rows,Typing,allowed,binds]
  apply and_congr_right
  intro possible
  simp only [charged defs need src p.now possible]

theorem accepted_iff (ρ : Atom → Row n) :
    (infer defs need src p allow).isSome = true ↔
      ∃ x y upper, Typing defs need src p allow x y ρ upper := by
  simp only [← principal, infer, OpenRecord.principal]
  exact OpenRecord.accepted_iff _ _ _ _ _ ρ

end Fresh.Effect.ScriptRows.OpenRecord.Binding
