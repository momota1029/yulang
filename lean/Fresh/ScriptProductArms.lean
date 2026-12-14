import Fresh.ProductTree
import Fresh.ScriptNormalArms

/-! §3b.3–4 and §5.2. A value arm tests one optional product.
    Check the missing path using its own builder. Calls in separate
    arms need not return the same result, even on the same input. -/
namespace Fresh.Effect.Packet.FieldMatch.Normal.Product
open ProductCoverage.Tree ProductCoverage.Matrix
open ScriptRows ScriptRows.Clauses ScriptRows.OpenRecord
abbrev Schema := ProductCoverage.Tree.Shape
variable {Γ B : Type} {s : Schema} {n : Nat}

/-- Unanalyzed leaves retain their actual computation. -/
inductive Build (Γ : Type) : Schema → Type 1 where
  | known {s : Schema} (x : Value s) : Build Γ s
  | expr {s : Schema} (t : Expr Γ (Value s)) : Build Γ s
  | pair {a b : Schema} (l : Build Γ a) (r : Build Γ b) : Build Γ (.pair a b)
  | present {a : Schema} (v : Build Γ a) : Build Γ (.field a)

def Build.term : {s : Schema} → Build Γ s → Expr Γ (Value s)
  | _, .known x => .pure fun _ => x
  | _, .expr t => t
  | _, .pair a b => .bind a.term (.bind (pull b.term Prod.fst)
      (.pure fun p => (p.1.2,p.2)))
  | _, .present v => .bind v.term (.pure fun p => some p.2)

def Build.covers : {s : Schema} → Build Γ s → Test s → Bool
  | s, .known x, t => ProductCoverage.Tree.accepts s t x
  | s, .expr _, t => ProductCoverage.Tree.check s (fun _ => t) [()] (fun _ => false)
  | _, .pair a b, t => a.covers t.1 && b.covers t.2
  | _, .present v, t => v.covers t.2

theorem Build.sound (b : Build Γ s) (t : Test s) (h : b.covers t = true) (env : Γ) :
    Always (b.term.eval (n := n) env) (fun v => ProductCoverage.Tree.accepts s t v = true) := by
  induction b with
  | known x => exact h
  | expr e =>
    apply Trace.Fits.mono (everything _) (fun _ => id)
    intro x _
    obtain ⟨_,_,_,ok⟩ := (ProductCoverage.Tree.exact_coverage ..).mp h x
    exact (ProductCoverage.Tree.accepts_iff ..).mpr ok
  | pair a b ha hb =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    rw [term]
    apply (ha _ l).bind
    intro x left
    simp only [Term.run,pull_run]
    exact (hb _ r).bind fun y right => Bool.and_eq_true_iff.mpr ⟨left,right⟩
  | present v hv =>
    rw [term]
    exact (hv _ h).bind fun _ yes => yes

structure Arm (Γ B : Type) (s : Schema) where
  test : Test s
  defaultValue : Option (Build Γ s)
  bind : Γ → Value s → Γ
  guard : Option (Expr Γ Bool)
  body : Expr Γ B

def Arm.lower (a : Arm Γ B s) : Normal.Arm Unit (Value s) Γ B :=
  ⟨[⟨(),a.defaultValue.map Build.term,some (ProductCoverage.Tree.accepts s a.test),a.bind⟩],a.guard,a.body⟩

def missing (a : Arm Γ B s) := a.defaultValue.any (fun b => b.covers a.test)
def axis (Γ B : Type) (s : Schema) : Axis (Arm Γ B s) := .optional missing (column s Arm.test)
def check (arms : List (Arm Γ B s)) :=
  unguarded [axis Γ B s] arms (fun a => a.guard.isSome)

def get (x : Option (Value s)) (_ : Unit) := x

theorem witness (arms : List (Arm Γ B s)) (ok : check arms = true) (x : Option (Value s)) :
    ∃ a ∈ arms.map Arm.lower, a.guard = none ∧ ∀ f ∈ a.fields, Covered (get x) f := by
  let input : (axis Γ B s).Domain := x.map (encode s Arm.test)
  obtain ⟨a,m,g,h⟩ := (coverage ..).mp ok (input,())
  refine ⟨a.lower,List.mem_map.mpr ⟨a,m,rfl⟩,by simpa [Arm.lower] using g,?_⟩
  intro f mem
  have yes : (axis Γ B s).accept a input = true := h.1
  obtain rfl := List.mem_singleton.mp mem
  cases x with
  | none =>
    change missing a = true at yes
    cases d : a.defaultValue with
    | none => simp [missing,d] at yes
    | some b =>
      have good : b.covers a.test = true := by simpa [missing,d] using yes
      simp only [Covered,get,Option.map]
      exact fun _ env => b.sound a.test good env
  | some v => exact (ProductCoverage.Tree.compiled s Arm.test v a).symm.trans yes

variable (arms : List (Arm Γ B s)) (ok : check arms = true)
    {F V : Type} (p : Handler F V Γ (Option (Value s)) B)
    (l r : Γ × Option (Value s) → B)

def withArms := {p with value := compile get l (arms.map Arm.lower)}

include ok in
theorem independent (env : Γ) :
    (withArms arms p l).run (n := n) env = (withArms arms p r).run env :=
  exhaustive_run get _ (witness arms ok) p l r env

include ok in
theorem inferred {α κ : Type} [DecidableEq α] [DecidableEq κ] (ts : List Table)
    (base : Context α) (e : Form κ) (need : Products.Layout κ) (src : OpenRecord.Input κ)
    (allow : Atom → Permission) (ρ : Atom → Row n)
    {x y : Interval.UnionFlow.Ty α} {upper : Row n} {report : Report α}
    (localOp : ∀ o, (allow (.operation o)).allows o = true)
    (declared : ∀ o, ρ (.operation o) (raw o))
    (built : (withArms arms p l).infer ts base e need src allow = some report)
    (offer : report.Offers x y ρ upper) (env : Γ) :
    ((withArms arms p r).run env).Fits (fun z => upper (release z)) (fun _ => True) := by
  rw [← independent arms ok p l r]
  exact Handler.inferred _ ts base e need src allow ρ localOp declared built offer env

namespace Examples

def query : Key := ⟨0,0⟩
abbrev payload : Schema := .pair .bit .int

def clause (flag : Bool) : Arm Int Int payload where
  test := ((· == flag),[⟨none,none⟩])
  defaultValue := if flag then
    some (.pair (.known true) (.expr (.bind (.send query fun _ => 0) (.pure fun p => Int.ofNat p.2))))
    else none
  bind _ x := x.2
  guard := none
  body := .pure id

def rows := [clause true,clause false]

def program (input : Option (Value payload)) :=
  let empty : Store Unit (Value payload) :=
    ⟨fun _ _ => false,fun _ _ _ => none,by simp⟩
  let p : Handler Unit (Value payload) Int (Option (Value payload)) Int :=
    ⟨empty,.pure fun _ => input,.pure Prod.fst,[],1,2,3⟩
  withArms rows p (fun _ => -1)

theorem covered : check rows = true := by decide +kernel

theorem hole : check [{clause true with defaultValue := some (.known (false,(0:Int)))},clause false] =
    false := by decide +kernel

theorem effects :
    (program none).operations [] (⟨{},[],⟨[],[]⟩,[],0,3,0,3⟩ : Context Nat)
      (Form.empty (κ := Nat)) [] (.known []) (fun _ => .glob) = some [query] := by decide +kernel

theorem present : (program (some (false,(7:Int)))).run (n := 1) 0 = .ret 7 := by rfl

theorem twice :
    ((program none).run (n := 1) 0).handle (raw query) (fun _ => true) .ret
      (fun _ k => (k 2).bind fun a => (k 3).bind fun b => .ret (a+b)) = .ret 5 := by rfl

end Examples
end Fresh.Effect.Packet.FieldMatch.Normal.Product
