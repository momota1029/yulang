import Std

/-! Site checks on a fixed syntax tree. The paths below distinguish the
ancestors outside a visited item from the frames opened during its walk.
The order of checks is local to an item (the whole root for a flat file). -/
namespace Yulang.UnifiedInference.SiteContext

inductive Kind where
  | bindingHeader | lambdaExpression | caseArm | catchArm | operatorChain
  | bindingStatement | roleDeclaration | implDeclaration
  | declarationCompanion | actDeclaration | castDeclaration
  | bracketRow | other

/- Parent lists in the reference checks start at the immediate parent. -/

def inMember (ancestors : List Kind) : Bool :=
  ancestors.any fun
    | .declarationCompanion | .actDeclaration | .castDeclaration => true
    | _ => false

def bindingPattern : List Kind → Bool
  | [] => false
  | .bindingHeader :: _ | .lambdaExpression :: _ => true
  | .caseArm :: _ | .catchArm :: _ | .operatorChain :: _ => false
  | _ :: rest => bindingPattern rest

def memberType (binding : Bool) : List Kind → Bool
  | [] => false
  | .bindingStatement :: rest => memberType true rest
  | .roleDeclaration :: _ | .implDeclaration :: _ => false
  | .declarationCompanion :: _ | .actDeclaration :: _ => binding
  | .castDeclaration :: _ => true
  | _ :: rest => memberType binding rest

def inRow (frames : List Kind) : Bool :=
  frames.any fun
    | .bracketRow => true
    | _ => false

/-- The three possible answers of the member test as a function of
whether a binding has already been seen closer to the written type. -/
inductive Member where
  | outside | needsBinding | inside

def Member.test (m : Member) (binding : Bool) : Bool :=
  match m with
  | .outside => false
  | .needsBinding => binding
  | .inside => true

structure Context where
  memberScope : Bool := false
  binding : Bool := false
  member : Member := .outside
  row : Bool := false

/-- Pushing one frame requires no ancestor traversal. -/
def Context.push (c : Context) (k : Kind) : Context :=
  match k with
  | .bindingHeader | .lambdaExpression => { c with binding := true }
  | .caseArm | .catchArm | .operatorChain => { c with binding := false }
  | .bindingStatement =>
    { c with member := if c.member.test true then .inside else .outside }
  | .roleDeclaration | .implDeclaration => { c with member := .outside }
  | .declarationCompanion | .actDeclaration =>
    { c with memberScope := true, member := .needsBinding }
  | .castDeclaration => { c with memberScope := true, member := .inside }
  | .bracketRow => { c with row := true }
  | .other => c

def Agrees (c : Context) (outer parents : List Kind) : Prop :=
  c.memberScope = inMember (parents ++ outer) ∧
  c.binding = bindingPattern (parents ++ outer) ∧
  (∀ b, c.member.test b = memberType b (parents ++ outer)) ∧
  c.row = inRow parents

theorem Agrees.push {c : Context} {outer parents : List Kind} (h : Agrees c outer parents)
    (k : Kind) : Agrees (c.push k) outer (k :: parents) := by
  rcases h with ⟨scope, binding, member, row⟩
  unfold Agrees
  simp only [List.cons_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold inMember at *
    cases k <;> simp [Context.push, scope]
  · cases k <;> simp [Context.push, bindingPattern, binding]
  · intro b
    cases k <;> simp [Context.push, memberType, ← member, Member.test]
    cases c.member <;> rfl
  · unfold inRow at *
    cases k <;> simp [Context.push, row]

/-- Push a path in root-to-leaf order. -/
theorem Agrees.descend {c : Context} {outer parents : List Kind} (h : Agrees c outer parents)
    (path : List Kind) :
    Agrees (path.foldl Context.push c) outer (path.reverse ++ parents) := by
  induction path generalizing c parents with
  | nil => simpa using h
  | cons k rest ih => simpa using ih (h.push k)

/-- Only the row flag starts afresh when visiting a subtree. -/
def start (outer : List Kind) : Context :=
  { outer.foldl Context.push {} with row := false }

/-- At each site, the three ancestor tests precede the push. The row
test includes the site itself, as in the sparse preorder walk. Both
input paths are ordered from the root down, excluding the site. -/
theorem site_exact (outer path : List Kind) (site : Kind) :
    let c := path.foldl Context.push (start outer)
    let parents := (outer ++ path).reverse
    c.memberScope = inMember parents ∧
    c.binding = bindingPattern parents ∧
    c.member.test false = memberType false parents ∧
    (c.push site).row = inRow (site :: path.reverse) := by
  have empty : Agrees {} [] [] := by
    simp [Agrees, inMember, bindingPattern, memberType, inRow, Member.test]
  have init : Agrees (start outer) outer.reverse [] := by
    have h := empty.descend outer
    simpa [Agrees, start, inRow] using And.intro h.1 (And.intro h.2.1 h.2.2.1)
  have h := init.descend path
  simpa using And.intro h.1
    (And.intro h.2.1 (And.intro (h.2.2.1 false) (h.push site).2.2.2))

/- A check returns its state even on failure. Non-pattern nodes use a
no-op pattern check. Candidate selection can read the occurrence and its
immutable context, but not the state being changed by pattern checks. -/
variable {σ α β ε : Type}

def run (check : σ → α → σ × Option ε) : σ → List α → σ × Option ε
  | s, [] => (s, none)
  | s, x :: xs =>
    match check s x with
    | (t, none) => run check t xs
    | (t, some e) => (t, some e)

variable (pattern : σ → α → σ × Option ε) (select : α → Option β)
    (written : σ → β → σ × Option ε)

/-- Reference order for one item. -/
def separate (s : σ) (sites : List α) : σ × Option ε :=
  match run pattern s sites with
  | (t, none) => run written t (sites.filterMap select)
  | (t, some e) => (t, some e)

/-- Visit the item once. The list in reverse order models pushing to
the end of a buffer and then reading it in insertion order. -/
def collect (s : σ) (pending : List β) : List α → σ × Option ε
  | [] => run written s pending.reverse
  | x :: xs =>
    match pattern s x with
    | (t, none) =>
      let more := match select x with
        | some candidate => candidate :: pending
        | none => pending
      collect t more xs
    | (t, some e) => (t, some e)

theorem collect_exact (s : σ) (pending : List β) (sites : List α) :
    collect pattern select written s pending sites =
      match run pattern s sites with
      | (t, none) => run written t (pending.reverse ++ sites.filterMap select)
      | (t, some e) => (t, some e) := by
  induction sites generalizing s pending with
  | nil => simp [collect, run]
  | cons x xs ih =>
    cases step : pattern s x with
    | mk t failure =>
      cases failure with
      | some e => simp [collect, run, step]
      | none => cases h : select x <;> simp [collect, run, step, h, ih]

def fused (s : σ) (sites : List α) : σ × Option ε :=
  collect pattern select written s [] sites

theorem fused_eq (s : σ) (sites : List α) :
    fused pattern select written s sites = separate pattern select written s sites := by
  simp [fused, collect_exact, separate]

/-- Each header or statement completes both phases before the next
one starts. This includes the singleton list of a whole flat file. -/
theorem items_eq (s : σ) (items : List (List α)) :
    run (fused pattern select written) s items =
    run (separate pattern select written) s items := by
  rw [show fused pattern select written = separate pattern select written from
    funext fun state => funext fun item => fused_eq pattern select written state item]

end Yulang.UnifiedInference.SiteContext
