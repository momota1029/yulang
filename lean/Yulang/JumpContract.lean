import Yulang.JumpSafety

/-!
# Inferred scalar signatures, original execution and prepared execution

Start with public_safe. For images without public captures every
published scalar signature covers all arguments in its upper mask,
for every depth and every ambient store. The local checker and the
tape comparison are independent. Each conclusion uses both results,
but neither check reads a single execution result.

For captured slots, signature_safe and initializer_safe quantify over
all cell values compatible with the explicitly supplied masks. This
keeps initialization order and assignment to those slots separate.
-/
namespace Yulang.Jump.VM.Typing
open Fresh (Base)
open Fresh.Interval.UnionFlow (Value Outcome)
open Fresh.WordMachine (pack)
open Replay (File Entry Signature source measured lookup address)

variable {δ : Env} {cells : Array Value} {i : Nat}

/-- The observable normal result, abort, timeout or invalid behavior.
The Safe field rules out invalid behavior and checks each normal tag.
The dispatch counts stop at the first terminal state. -/
def Contract (rs : File) (cells : Array Value) (i budget : Nat) (arg : Value)
    (post : Base → Prop) : Prop :=
  ∃ out n m,
    Dispatches (original (source rs cells)) (start (address i arg.kind) budget arg) n out ∧
    Dispatches (prepared (measured rs (cells.map pack)))
      (start (address i arg.kind) budget (pack arg)) m out ∧
    m ≤ n ∧ n ≤ 3*m ∧ out.Safe post

theorem contract (image : Replay.check δ.file = true) (valid : check δ = true)
    (store : Cells δ cells) (root : i ∈ δ.roots) (arg : Value) (budget : Nat)
    {e : Entry} (entry : lookup δ.file (address i arg.kind) = some e) {post : Base → Prop}
    (widen : ∀ a ∈ e.results, post a) : Contract δ.file cells i budget arg post := by
  obtain ⟨out,n,m,orig,fast,le,ub⟩ := Replay.all_inputs image cells i budget arg e entry
  let p : Proc := ⟨i,arg.kind,e.results⟩
  have live : Enabled δ p := ⟨root,e,entry,rfl⟩
  have result := safe valid store live arg rfl budget n out orig.1
  refine ⟨out,n,m,orig,fast,le,ub,?_⟩
  cases out with
  | ok x => exact widen _ result
  | abort | timeout => trivial
  | stuck => contradiction

theorem signature_safe (image : Replay.check δ.file = true) (valid : check δ = true)
    (store : Cells δ cells) (root : i ∈ δ.roots) {privateCount} {published : Array Signature}
    (inferred : Replay.signatures δ.file privateCount published = true)
    {sig} (row : published[i]? = some sig) (arg : Value) (budget : Nat)
    (domain : arg.kind ∈ sig.upper) :
    Contract δ.file cells i budget arg (fun b => b ∈ sig.lower ∨ sig.forwards = true ∧ b = arg.kind) := by
  obtain ⟨accepted,masks⟩ := Replay.specialized inferred row arg.kind
  obtain ⟨e,entry⟩ := accepted.mp domain
  exact contract image valid store root arg budget entry (fun b => (masks e entry b).mp)

/-- Main theorem used on whole public inference tables. Failed
specialization is also covered: exactly the excluded input tags lack
an entry. The frame budget is the requested positive depth minus one. -/
theorem public_safe {rs : File} {privateCount : Nat} {published : Array Signature}
    (image : Replay.check rs = true)
    (inferred : Replay.signatures rs privateCount published = true)
    (valid : check ⟨rs,#[],List.range published.size⟩ = true)
    (i : Nat) (sig : Signature) (row : published[i]? = some sig)
    (arg : Value) (budget : Nat) (cells : Array Value) :
    (arg.kind ∈ sig.upper ↔ ∃ e, lookup rs (address i arg.kind) = some e) ∧
    (arg.kind ∈ sig.upper →
      Contract rs cells i budget arg (fun b => b ∈ sig.lower ∨ sig.forwards = true ∧ b = arg.kind)) := by
  have env : Cells ⟨rs,#[],List.range published.size⟩ cells := by simp [Cells]
  exact ⟨(Replay.specialized inferred row arg.kind).1,
    signature_safe image valid env (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp row).choose)
      inferred row arg budget⟩

def privateEnv (rs : File) (publicCount i : Nat) (cellTags : Array Base) : Env :=
  ⟨rs,cellTags.map (fun b => [b]),i :: List.range publicCount⟩

def initializer (rs : File) (publicCount i : Nat) (cellTags : Array Base) : Bool :=
  (lookup rs (address i .bool)).isSome && check (privateEnv rs publicCount i cellTags)

/-- A separate judgment for each private initializer. The given tags
specify a class of stores, not concrete values or a computed result. -/
theorem initializer_safe {rs : File} (image : Replay.check rs = true)
    (publicCount i : Nat) (cellTags : Array Base)
    (valid : initializer rs publicCount i cellTags = true)
    (cells : Array Value) (env : cells.map Value.kind = cellTags) (budget : Nat) (arg : Bool) :
    ∃ e, lookup rs (address i .bool) = some e ∧
      Contract rs cells i budget (.bit arg) (· ∈ e.results) := by
  subst cellTags
  obtain ⟨present,checked⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨e,h⟩ := Option.isSome_iff_exists.mp present
  have store : Cells (privateEnv rs publicCount i (cells.map Value.kind)) cells := by
    intro j m hm
    simp only [privateEnv,Array.getElem?_map] at hm
    cases hit : cells[j]? with
    | none => simp [hit] at hm
    | some x =>
      simp [hit] at hm
      exact ⟨x,rfl,by simp [← hm]⟩
  exact ⟨e,h,contract image checked store (i := i) (by simp [privateEnv])
    (.bit arg) budget h (fun _ => id)⟩

end Yulang.Jump.VM.Typing
