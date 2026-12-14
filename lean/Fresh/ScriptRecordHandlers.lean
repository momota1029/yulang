import Fresh.ScriptRecordWidth
import Fresh.ScriptRowPermissions

/-! §4.3, §5.5. Use the same field choices for all payloads.
    Immediate rows include all right hand sides. Shallow handlers
    subtract only on the action edge, never on a resumption. -/
namespace Fresh.Effect.ScriptRows.OpenRecord
variable {κ : Type} [DecidableEq κ] {n : Nat} {α : Type}

/-- The demand on the first visible occurrence of each field, for
    every argument the scheme admits, with a single assignment s. -/
def Projects (e : Form κ) (need : Products.Layout κ) (src : Input κ) (s : Nat → α → Prop) :=
  ∀ b, Allowed e need src b → ∀ k i j,
    Products.field k (e.layout b) = some i → (k,j) ∈ need → ∀ x, s i x → s j x

theorem projects (e : Form κ) (need : Products.Layout κ) (src : Input κ)
    (ok : check e need src = true) (s : Nat → α → Prop) :
    (∀ a ∈ edges e need src, ∀ x, s a.1 x → s a.2 x) ↔ Projects e need src s := by
  constructor
  · exact fun h b valid k i j hit mem => h (i,j)
      ((routes e need src ok i j).mpr ⟨b,valid,k,mem,hit⟩)
  · rintro h ⟨i,j⟩ link
    obtain ⟨b,valid,k,mem,hit⟩ := (routes e need src ok i j).mp link
    exact h b valid k i j hit mem

structure Handler where
  key : Key
  pattern : Pattern
  action : Nat
  values : Nat
  arm : Nat
  result : Nat
  resume : Option Nat

def Handler.Holds (h : Handler) (r : Nat → Row n) : Prop :=
  (∀ x, residual (r h.action) (raw h.key) h.pattern x → r h.result x) ∧
  (∀ x, r h.values x → r h.result x) ∧ (∀ x, r h.arm x → r h.result x) ∧
  ∀ j, h.resume = some j → ∀ x, r h.action x → r j x

def Handler.compile (h : Handler) : List Edge :=
  [⟨h.action,h.result,if h.pattern.covers then [h.key] else []⟩,
   ⟨h.values,h.result,[]⟩,⟨h.arm,h.result,[]⟩] ++
    h.resume.toList.map fun j => ⟨h.action,j,[]⟩

def Copies (r : Nat → Row n) (a : Edge) :=
  ∀ x, r a.src x → a.forwards x → r a.dst x

theorem Handler.exact (h : Handler) (r : Nat → Row n) :
    (∀ a ∈ h.compile, Copies r a) ↔ h.Holds r := by
  cases h with
  | mk k pat a v o i j =>
    cases pat <;> cases j <;>
      simp [compile,Holds,Copies,Edge.forwards,Pattern.covers,residual,and_imp]

/-- Operational reading of the three incoming result edges.
    Coverage, payload typing and the arm's use of k remain explicit. -/
theorem Handler.sound (h : Handler) {r : Nat → Row n} (ok : h.Holds r)
    {β : Type} {P : α → Prop} {Q : β → Prop} (t : Trace n α) (body : t.Fits (r h.action) P)
    (value : α → Trace n β) (arm : Nat → (Nat → Trace n α) → Trace n β)
    (v : ∀ a, P a → (value a).Fits (r h.values) Q)
    (op : ∀ x k, h.pattern.matchesPayload x = true →
      (∀ y, (k y).Fits (r h.action) P) → (arm x k).Fits (r h.arm) Q) :
    (t.handle (raw h.key) h.pattern.matchesPayload value arm).Fits (r h.result) Q := by
  apply (body.handle_bound _ h.pattern value arm v op).mono _ (fun _ => id)
  rintro x (m | m | m)
  · exact ok.1 x m
  · exact ok.2.1 x m
  · exact ok.2.2.1 x m

variable (e : Form κ) (need : Products.Layout κ) (src : Input κ)
    (g : Filtered) (now : Nat) (hs : List Handler)

def generate : Filtered := { g with edges := g.edges ++
  ((edges e need src).map fun a => ⟨a.1,a.2,[]⟩) ++
  ((prepare e need).actions.map fun j => ⟨j,now,[]⟩) ++ hs.flatMap Handler.compile }

variable (allow : Atom → Permission) (ρ : Atom → Row n)

def Rows (r : Nat → Row (n+1)) :=
  g.Admissible allow ρ r ∧ Projects e need src r ∧
    (∀ b, Allowed e need src b → ∀ j ∈ (e.items b).map Records.Item.action,
      ∀ x, r j x → r now x) ∧ ∀ h ∈ hs, Handler.Holds h r

theorem generated (ok : check e need src = true) (r : Nat → Row (n+1)) :
    (generate e need src g now hs).Admissible allow ρ r ↔ Rows e need src g now hs allow ρ r := by
  have strict :
      (∀ j ∈ (prepare e need).actions, ∀ x, r j x → r now x) ↔
      (∀ b, Allowed e need src b → ∀ j ∈ (e.items b).map Records.Item.action,
        ∀ x, r j x → r now x) := by
    obtain ⟨b,valid⟩ := (feasible e need src).mp ok
    constructor
    · intro h a _
      rwa [← actions e need a]
    · intro h
      rw [actions e need b]
      exact h b valid
  change _ ∧ (∀ a ∈ (generate e need src g now hs).edges, Copies r a) ↔ _
  rw [Rows,← strict,← projects e need src ok]
  simp only [generate,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    Handler.exact]
  simp [Filtered.Admissible,Copies,Edge.forwards,and_assoc]

def Fits (summary : List (Atom × List Key)) (ρ : Atom → Row n) (upper : Row n) :=
  ∀ x, (∃ s ∈ summary, ρ s.1 x ∧ ∀ k ∈ s.2, x ≠ raw k) → upper x

theorem fits_iff (i : Nat) (upper : Row n) :
    Fits (g.summary allow i) ρ upper ↔
      ∃ r, g.Admissible allow ρ r ∧ ∀ y, r i y → upper (release y) := by
  constructor
  · refine fun h => ⟨_,g.admissible allow ρ,?_⟩
    intro y m
    exact h _ ((g.summary_exact allow ρ i _).mpr fun _ h' =>
      ⟨y,g.minimal allow ρ h' i y m,rfl⟩)
  · rintro ⟨r,h,bound⟩ x mem
    obtain ⟨y,m,rfl⟩ := (g.summary_exact allow ρ i x).mp mem r h
    exact bound y m

end Fresh.Effect.ScriptRows.OpenRecord
