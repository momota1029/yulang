import Fresh.EffectFromOnce

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults

/-- Two resolved operation signatures per family. Both take an integer
    payload, at weight zero. The operation fixes the reply type. -/
inductive Op where
  | number (family : Nat)
  | flag (family : Nat)
  deriving DecidableEq, Repr

def Op.parent : Op → Nat
  | .number i | .flag i => i

def Op.Reply : Op → Type
  | .number _ => Int
  | .flag _ => Bool

def Op.value : (o : Op) → o.Reply → Value
  | .number _, i => .num i
  | .flag _, b => .bit b

inductive Tree (A : Type) where
  | fail
  | done (result : A)
  | request (op : Op) (payload : Int) (resume : op.Reply → Tree A)

namespace Tree
variable {A B : Type}

def lift : Option A → Tree A
  | none => .fail
  | some v => .done v

def bind (t : Tree A) (f : A → Tree B) : Tree B :=
  match t with
  | .fail => .fail
  | .done v => f v
  | .request op i k => .request op i fun x => (k x).bind f

def Safe (row : List Op) (post : A → Prop) : Tree A → Prop
  | .fail => False
  | .done v => post v
  | .request op _ k => op ∈ row ∧ ∀ x, Safe row post (k x)

variable {row : List Op} {post : A → Prop} {t : Tree A}

theorem Safe.bind {f : A → Tree B} {q : B → Prop} (h : Safe row post t)
    (ok : ∀ v, post v → Safe row q (f v)) : Safe row q (t.bind f) := by
  induction t with
  | fail => contradiction
  | done v => exact ok v h
  | request _ _ _ ih => exact ⟨h.1,fun x => ih x (h.2 x)⟩

theorem Safe.map {q : A → Prop} (h : Safe row post t)
    (ok : ∀ v, post v → q v) : Safe row q t := by
  induction t with
  | fail => contradiction
  | done v => exact ok v h
  | request _ _ _ ih => exact ⟨h.1,fun x => ih x (h.2 x)⟩

theorem Safe.all {ι : Sort u} {P : ι → A → Prop} (w : ι)
    (h : ∀ i, Safe row (P i) t) : Safe row (fun r => ∀ i, P i r) t := by
  induction t with
  | fail => exact h w
  | done v => exact h
  | request _ _ _ ih => exact ⟨(h w).1,fun x => ih x fun i => (h i).2 x⟩

end Tree

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults
