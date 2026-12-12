import Fresh.EffectRecLower

/-! A demand is a finite graph of observations. Following a tag
    consumes one constructor. Several matching demands all apply.
    A failed local check propagates back along matching edges. -/
namespace Fresh.Effect.Branch.Regular
variable {N A Q : Type}

abbrev Symbol (A : Type) := Head Unit A

def Head.symbol : Head N A → Symbol A
  | .edge t _ => .edge t ()
  | .atom a => .atom a
  | .bit b => .bit b

def symbol : Data A → Symbol A
  | .tag t _ => .edge t ()
  | .int a => .atom a
  | .bit b => .bit b

theorem Den.symbol_eq {s : Rows N A} {h x} (m : Den s h x) : symbol x = h.symbol := by
  cases m <;> rfl

structure Demand (A Q : Type) where
  localOK : Q → Symbol A → Prop
  test : Q → Symbol A → Bool
  exact : ∀ q h, test q h = true ↔ localOK q h
  edges : List (Q × String × Q) := []

namespace Demand
variable (m : Demand A Q)

def Allows (q : Q) : Data A → Prop
  | .int a => m.localOK q (.atom a)
  | .bit b => m.localOK q (.bit b)
  | .tag t x => m.localOK q (.edge t ()) ∧ ∀ r, (q,t,r) ∈ m.edges → Allows r x

theorem local_of {q x} (ok : m.Allows q x) : m.localOK q (symbol x) := by
  cases x with
  | tag => exact ok.1
  | _ => exact ok

def states (start : Q) := start :: m.edges.map (fun e => e.2.2)

variable [DecidableEq Q]

def stop (q : Q) (a : N × Head N A) : List (Horn.Clause (N × Q)) :=
  if m.test q a.2.symbol then [] else [⟨(a.1,q),[]⟩]

def back (e : Q × String × Q) (a : N × Head N A) : List (Horn.Clause (N × Q)) :=
  match a.2 with
  | .edge t k => if t = e.2.1 then [⟨(a.1,e.1),[(k,e.2.2)]⟩] else []
  | _ => []

def rules (g : Table N A) (start : Q) :=
  (g.flatMap fun a => (m.states start).flatMap fun q => m.stop q a) ++
  (g.flatMap fun a => m.edges.flatMap fun e => back e a)

variable [DecidableEq N]
def bad (g : Table N A) (start) := Horn.close (m.rules g start) []

def check (g : Table N A) (i q) := decide ((i,q) ∉ m.bad g q)

theorem stopped {g : Table N A} {start i h q} (a : (i,h) ∈ g)
    (b : q ∈ m.states start) (no : m.test q h.symbol = false) :
    (i,q) ∈ m.bad g start := by
  apply Horn.closed (m.rules g start) [] ⟨(i,q),[]⟩ _ (by simp)
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,a,List.mem_flatMap.mpr
    ⟨q,b,by simp [stop,no]⟩⟩)

theorem backtrack {g : Table N A} {start i t k q r} (a : (i,.edge t k) ∈ g)
    (e : (q,t,r) ∈ m.edges) (b : (k,r) ∈ m.bad g start) : (i,q) ∈ m.bad g start := by
  apply Horn.closed (m.rules g start) [] ⟨(i,q),[(k,r)]⟩ _ (by simpa [bad] using b)
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,a,List.mem_flatMap.mpr
    ⟨_,e,by simp [back]⟩⟩)

end Demand
end Fresh.Effect.Branch.Regular
