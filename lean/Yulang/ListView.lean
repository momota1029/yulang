import Yulang.RecursiveTags

/-! Binary view of an already constructed list. The view stores lengths,
and leaves address the original array by absolute index. The expression
for each child is available as a computation in the combining arm, with
the same result type and effect bound as the whole traversal. -/

namespace Yulang.UnifiedInference.QualifiedExecution.ListView

open DictionaryParameters
open StoredArrows (Family Value Fits)
open StoredLists (Entry Item InstanceList Members)
open PartialEvaluation (Result Good thenDo stop)
open InfiniteOperationalCorrespondence (CoreComp Model)
open InfiniteRowHygiene (joinRow)
open RecursiveRows (SetRow)
open OperationalTyping (Env)
open FieldInference (Layout shapes)

variable {n : Nat} {Key Atom Tag α B : Type}

inductive View where
  | empty
  | leaf
  | branch (left right : Nat)
  deriving Repr, DecidableEq

structure Split where
  cut : Nat → Nat
  inside : ∀ len, 2 ≤ len → 0 < cut len ∧ cut len < len

def half : Split := ⟨fun len => len / 2, by intro len h; omega⟩

def Split.view (how : Split) (len : Nat) : View :=
  if len = 0 then .empty else if len = 1 then .leaf
  else .branch (how.cut len) (len - how.cut len)

def view := half.view

theorem Split.branch {how : Split} {len left right : Nat}
    (h : how.view len = .branch left right) :
    0 < left ∧ 0 < right ∧ left + right = len ∧ left < len ∧ right < len := by
  unfold view at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  have := how.inside len (by omega)
  omega

theorem view_exact (len : Nat) (h : 2 ≤ len) :
    view len = .branch (len / 2) (len / 2 + len % 2) := by
  simp only [view, Split.view, half, show len ≠ 0 by omega, show len ≠ 1 by omega,
    ↓reduceIte, View.branch.injEq]
  exact ⟨trivial, by omega⟩

def Split.fold (how : Split) (empty : B) (leaf : Nat → B) (branch : B → B → B)
    (start len : Nat) : B :=
  match _h : how.view len with
  | .empty => empty
  | .leaf => leaf start
  | .branch l r => branch (how.fold empty leaf branch start l)
      (how.fold empty leaf branch (start + l) r)
termination_by len
decreasing_by all_goals have := Split.branch _h; omega

def fold (empty : B) (leaf : Nat → B) (branch : B → B → B) (start len : Nat) : B :=
  half.fold empty leaf branch start len

/-- Concatenating the indices in the two subviews visits exactly the
original interval in order, for any proper split policy. -/
theorem indices (how : Split) (start len : Nat) :
    how.fold [] (fun i => [i]) List.append start len = List.range' start len := by
  induction len using Nat.strongRecOn generalizing start with
  | ind len ih =>
    rw [Split.fold]
    split
    · rename_i eq
      unfold Split.view at eq
      split at eq
      · rename_i h; simp [h]
      split at eq <;> contradiction
    · rename_i eq
      unfold Split.view at eq
      split at eq
      · contradiction
      split at eq
      · rename_i h; simp [h]
      · contradiction
    · rename_i l r eq
      obtain ⟨_,_,sum,hl,hr⟩ := Split.branch eq
      rw [ih l hl, ih r hr]
      simp [sum]

theorem fold_safe (how : Split) (empty : B) (leaf : Nat → B) (branch : B → B → B)
    (ok : B → Prop) (nil : ok empty) (size : Nat)
    (one : ∀ i, i < size → ok (leaf i))
    (step : ∀ x y, ok x → ok y → ok (branch x y))
    (start len : Nat) (bound : start + len ≤ size) :
    ok (how.fold empty leaf branch start len) := by
  induction len using Nat.strongRecOn generalizing start with
  | ind len ih =>
    rw [Split.fold]
    split
    · exact nil
    · rename_i eq
      apply one
      have : len ≠ 0 := by intro h; simp [Split.view,h] at eq
      omega
    · rename_i l r eq
      obtain ⟨_,_,_,hl,hr⟩ := Split.branch eq
      exact step _ _ (ih l hl start (by omega)) (ih r hr (start + l) (by omega))

variable (F : Family n Key Tag) (Γ : List Layout) (α Atom : Type) (l : Layout)

/-- Body indices zero and one are the left and right recursive calls.
The client chooses how often to use each call. -/
structure Arms where
  nilSrc : RecursiveExecution.Program n Key Atom
  nilCode : RecursiveExecution.Artifact n Key Atom Γ (Slots α)
  nilShape : nilCode.layout.shape = l.shape
  leaf : (i : Tag) → StoredArrows.Arm F Γ α Atom l.shape i
  nodeSrc : RecursiveExecution.Program n Key Atom
  nodeCode : RecursiveExecution.Artifact n Key Atom (l :: l :: Γ) (Option (Slots α))
  nodeShape : nodeCode.layout.shape = l.shape

variable {α Atom l Γ F}
  (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
  (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
  (σ : Assignment n Key α) (c : CoreComp n Key)
  (arms : Arms F Γ α Atom l)
  (env : Env (Result n Key Atom) (shapes Γ))

def children : RecursiveExecution.Ctx n Key (Option (Slots α)) :=
  RecursiveEffects.Scheme.mono (.var none) ::
    RecursiveEffects.Scheme.mono (.var none) :: (context [] ctx).lift

def Checked [DecidableEq Key] :=
  RecursiveExecution.infer δ.core (liftProtocol p) Γ (context [] ctx) arms.nilSrc =
    some arms.nilCode ∧
  UnifiedInference.Instance arms.nilCode.scheme (assign δ σ σ.nominal) c ∧
  StoredArrows.Checked F δ p ctx σ c arms.leaf ∧
  RecursiveExecution.infer δ.core ((liftProtocol p).rename some) (l :: l :: Γ)
    (children ctx) arms.nodeSrc = some arms.nodeCode ∧
  UnifiedInference.Instance arms.nodeCode.scheme
    (Inference.extend (m := Model n Key) (assign δ σ σ.nominal) c) c

variable [DecidableEq Key]

def empty (k : Nat) : Result n Key Atom l.shape :=
  arms.nilShape ▸ RecursiveExecution.run k env arms.nilCode.code

def combine (k : Nat) (x y : Result n Key Atom l.shape) : Result n Key Atom l.shape :=
  arms.nodeShape ▸ RecursiveExecution.run k (Env.cons x (Env.cons y env)) arms.nodeCode.code

def read (k : Nat) (xs : Array (Value F Atom)) (i : Nat) : Result n Key Atom l.shape :=
  match xs[i]? with
  | none => stop
  | some v => StoredArrows.runArm F arms.leaf env k v.1 v.2

def visit (how : Split) (k : Nat) (xs : Array (Value F Atom)) (start len : Nat) :=
  how.fold (empty arms env k) (read arms env k xs) (combine arms env k) start len


theorem visit_safe (inputs : EnvRel δ p Γ ctx σ env) (checked : Checked δ p ctx σ c arms)
    (how : Split) (k : Nat) (xs : Array (Value F Atom))
    (typed : ∀ v ∈ xs, Fits F (p.eval σ.outer) v) (start len : Nat)
    (bound : start + len ≤ xs.size) :
    Good (p.eval σ.outer) c (visit arms env how k xs start len) := by
  obtain ⟨_,rel,supplied⟩ := inputs
  obtain ⟨nilOk,nilTyped,leafOk,nodeOk,nodeTyped⟩ := checked
  have base := rel.rename Sum.inr (assign δ σ σ.nominal) rfl
  refine fold_safe how _ _ _ (fun x => Good (p.eval σ.outer) c (s := l.shape) x)
    ?_ xs.size ?_ ?_ start len bound
  · have valid := RecursiveExecution.valid _ _ _ _ _ _ _ _ env k nilOk nilTyped
    rw [protocol_eq] at valid
    exact MethodCallbacks.cast_good arms.nilShape (valid ⟨_,base,supplied⟩)
  · intro i h
    rw [read, getElem?_pos xs i h]
    exact StoredArrows.arm_safe F δ p ctx σ c arms.leaf env ⟨_,rel,supplied⟩ leafOk k _ _
      (typed _ (Array.getElem_mem h))
  · intro x y hx hy
    have valid := RecursiveExecution.valid _ _ _ _ _ _ _ _ (Env.cons x (Env.cons y env)) k
      nodeOk nodeTyped
    rw [OperationPackets.Protocol.lift, protocol_eq] at valid
    apply MethodCallbacks.cast_good arms.nodeShape
    apply valid
    exact ⟨_, ((base.lift c).mono (.var none)).mono (.var none),
      PartialEvaluation.Supplies.mono (supplied.mono c y hy) c x hx⟩

variable (owner : Nat) (row : SetRow n Key)

def run (how : Split) (k : Nat) (out : List (Item F δ Γ α)) :
    Option (Result n Key Atom l.shape) := do
  let built ← StoredLists.runList F δ Γ σ env k out
  return thenDo built fun vs => let xs := vs.toArray; visit arms env how k xs 0 xs.size

def SafePrefix (how : Split) (out : List (Item F δ Γ α)) (depth : Nat) :=
  ∀ k, ∃ t, run δ σ arms env how k out = some t ∧
    RecursiveExecution.Prefix (p.eval σ.outer) (c.1, joinRow row c.2) depth t

theorem sound (src : List (Entry n Key Atom Tag)) (out : List (Item F δ Γ α))
    (valid : ValidDecls δ) (ok : StoredLists.inferList F δ Γ p ctx owner src = some out)
    (typed : InstanceList F δ Γ σ row out) (inputs : EnvRel δ p Γ ctx σ env)
    (checked : Checked δ p ctx σ c arms) (how : Split) (depth : Nat) :
    SafePrefix δ p σ c arms env row how out depth := by
  intro k
  obtain ⟨_,built,found,good⟩ :=
    StoredLists.sound F δ Γ p ctx owner σ row env src out valid ok typed inputs k
  refine ⟨thenDo built (fun vs => let xs := vs.toArray; visit arms env how k xs 0 xs.size), ?_,
    RecursiveExecution.prefix_of_valid _ _ _ ?_⟩
  · simp [run, found]
  · apply good.bind
    intro vs hv
    exact visit_safe δ p ctx σ c arms env inputs checked how k vs.toArray
      (fun _ h => hv _ (List.mem_toArray.mp h)) _ _ (by simp)

end Yulang.UnifiedInference.QualifiedExecution.ListView
