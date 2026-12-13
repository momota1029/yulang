import Fresh.WeakSafe

/-! §4.7, §6.5. A nullary [] is generalized. A cons or a function
    application is a computation even when its result happens to be
    empty. This pass runs before allocating weak centers. -/
namespace Fresh.Weak
open Mono (Index)
open Mono.Index (height)
open Fresh.Interval.UnionFlow (Ty Env never)
open Fresh.Interval.UnionFlow.OpenFlow
open Fresh.Interval.UnionFlow.OpenFlow.Boundary (Ground)

/-- Independent instantiations of a generalized [] have no relation
    between their actual arguments, even for invariant list. -/
theorem nil_universal {α : Type} (i : Nat) (uses : List (Ty α)) :
    ∀ y ∈ uses, ∃ s : Env α, Builder.Spine i s never [] y := by
  intro y _
  exact ⟨fun _ => y,.nil⟩

/-- Two uses of the *same computation* must have equal arguments.
    This holds even for a call returning []. -/
theorem restricted {α : Type} {i : Nat} {s : Env α} {x es y z}
    (a : Builder.Spine i s x es y) (b : Builder.Spine i s x es z) : y = z :=
  ((Builder.spine_exact ..).mp a).1.trans ((Builder.spine_exact ..).mp b).1.symm

inductive Expr where
  | literal (site : Nat) (elements : List (Nat × Ground))
  | call (b : Build)
  deriving Repr, DecidableEq

abbrev Decl := Binding Expr Ground
abbrev Program := File Expr Ground

def emptyAt (site : Nat) : Build := ⟨site,[],.bottom⟩

def consAt (site : Nat) (xs : List (Nat × Ground)) : Build :=
  ⟨site,xs.map (fun x => .fixed x.1 x.2),.bottom⟩

/-- The only generalized list value here is ∀a. list a.
    Remember its site. Ordinary names remain for the lexical pass. -/
inductive Scheme where
  | poly (site : Nat)
  | mono (s : Source Build)

def classify (g : Names) : Source Expr → Scheme
  | .build (.literal n []) => .poly n
  | .build (.literal n (x::xs)) => .mono (.build (consAt n (x::xs)))
  | .build (.call b) => .mono (.build b)
  | .alias y => match g y with
    | some n => .poly n
    | none => .mono (.alias y)

def bindLet (g : Names) (x : Nat) (site : Option Nat) : Names :=
  fun y => if y = x then site else g y

abbrev Body := List (Binding Build Ground)

/-- A concrete use of a scheme instantiates it. Unannotated references
    to a generalized value can still be generalized. A result occurrence
    needs just one empty list, without fixing the public scheme. -/
inductive Specializes (last : Nat) : Names → List Decl → Body → Prop where
  | done : g last = none → Specializes last g [] []
  | result : g last = some site →
      Specializes last g [] [⟨last,.build (emptyAt site),none⟩]
  | generalize : classify g r = .poly site →
      Specializes last (bindLet g x (some site)) bs out →
      Specializes last g (⟨x,r,none⟩::bs) out
  | use : classify g r = .poly site →
      Specializes last (bindLet g x none) bs out →
      Specializes last g (⟨x,r,some t⟩::bs) (⟨x,.build (emptyAt site),some t⟩::out)
  | share : classify g r = .mono s →
      Specializes last (bindLet g x none) bs out →
      Specializes last g (⟨x,r,t⟩::bs) (⟨x,s,t⟩::out)

abbrev Table := Index (Option Nat)
def scope (g : Table) : Names := fun i => (g.read i).join

@[simp] theorem scope_write (g : Table) (i t) :
    scope (g.write i t) = bindLet (scope g) i t := by
  funext j
  by_cases h : j = i <;> simp [scope,bindLet,h]

def specialize (last : Nat) (g : Table) : List Decl → Body
  | [] => match scope g last with
    | none => []
    | some n => [⟨last,.build (emptyAt n),none⟩]
  | ⟨x,r,t⟩::bs =>
    match classify (scope g) r, t with
    | .poly n,none => specialize last (g.write x (some n)) bs
    | .poly n,some a => ⟨x,.build (emptyAt n),some a⟩::specialize last (g.write x none) bs
    | .mono s,t => ⟨x,s,t⟩::specialize last (g.write x none) bs

theorem specializes (last g bs) :
    Specializes last (scope g) bs (specialize last g bs) := by
  induction bs generalizing g with
  | nil =>
    rw [specialize]
    cases h : scope g last
    · exact .done h
    · exact .result h
  | cons b bs ih =>
    obtain ⟨x,r,t⟩ := b
    cases h : classify (scope g) r with
    | poly n =>
      cases t <;> simp only [specialize,h]
      · exact .generalize h (by simpa using ih (g.write x (some n)))
      · exact .use h (by simpa using ih (g.write x none))
    | mono s =>
      simp only [specialize,h]
      exact .share h (by simpa using ih (g.write x none))

theorem special_unique {last g bs out} (h : Specializes last g bs out)
    {table : Table} (eq : scope table = g) : specialize last table bs = out := by
  induction h generalizing table with
  | done h | result h => simp [specialize,eq,h]
  | generalize h _ ih | use h _ ih | share h _ ih =>
    simp only [specialize,eq,h]
    exact (by first | apply ih | apply congrArg (List.cons _) ; apply ih
              all_goals simp [eq])

def Program.lower (p : Program) : SourceFile := ⟨specialize p.result .empty p.body,p.result⟩

theorem lower_exact (p : Program) (bs) :
    p.lower.body = bs ↔ Specializes p.result (fun _ => none) p.body bs :=
  ⟨fun h => h ▸ specializes p.result .empty p.body,fun h => special_unique h rfl⟩

theorem expanded {last g bs out} (h : Specializes last g bs out) :
    out.length ≤ bs.length + 1 := by
  induction h <;> simp_all <;> omega

end Fresh.Weak
