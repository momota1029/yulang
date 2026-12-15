import Yulang.StoredLists

/-! Recursive nominal values. A branch can hide arbitrarily many child
blocks. Construct the whole tree before entering any of the arms. The
traversal interprets the same checked arms at every depth, in source
order, with a fresh binding for each selected payload. -/
namespace Yulang.UnifiedInference.QualifiedExecution.RecursiveTags

open DictionaryParameters
open StoredArrows (Family Value Fits)
open StoredLists (Entry Item InstanceList Members)
open PartialEvaluation (Trace Val Result Meets Member thenDo done stop)
open InfiniteOperationalCorrespondence (CoreComp)
open InfiniteRowHygiene (Included joinRow)
open RecursiveRows (SetRow)
open OperationalTyping (Env Shape)

variable {n : Nat} {Key Atom Tag α A B : Type}

inductive Tree (A : Type u) where
  | block (items : List A)
  | branch (left right : Tree A)

def All (P : A → Prop) : Tree A → Prop
  | .block xs => ∀ x ∈ xs, P x
  | .branch l r => All P l ∧ All P r

def pair (x y : Trace n Key Atom (Tree A)) :=
  thenDo x fun l => thenDo y fun r => done (Tree.branch l r)

variable {api : OperationPackets.Interface n Key Atom} {row : SetRow n Key}

theorem bind_same {P : A → Prop} {Q : B → Prop} {x : Trace n Key Atom A}
    {f : A → Trace n Key Atom B} (h : Meets api row P x)
    (step : ∀ v, P v → Meets api row Q (f v)) : Meets api row Q (thenDo x f) :=
  (h.bind step).mono (fun _ mark => mark.elim id id) (fun _ => id)

theorem pair_safe {P : A → Prop} {x y : Trace n Key Atom (Tree A)}
    (hx : Meets api row (All P) x) (hy : Meets api row (All P) y) :
    Meets api row (All P) (pair x y) :=
  bind_same hx fun _ l => bind_same hy fun _ r => ⟨l,r⟩

/-- A remaining slice is represented by a shared array and two offsets.
An in-range read of the slice is the same typed value as in the array. -/
theorem indexed {P : A → Prop} (xs : Array A) (typed : ∀ x ∈ xs, P x)
    (lo hi i : Nat) (bound : hi ≤ xs.size) (inside : i < hi - lo) :
    ∃ v, xs[lo + i]? = some v ∧ (xs.extract lo hi)[i]? = some v ∧ P v := by
  have valid : lo + i < xs.size := by omega
  have inSlice : i < (xs.extract lo hi).size := by simp; omega
  refine ⟨xs[lo+i], getElem?_pos xs (lo+i) valid, ?_, typed _ (Array.getElem_mem valid)⟩
  rw [getElem?_pos (xs.extract lo hi) i inSlice, Array.getElem_extract]

variable (F : Family n Key Tag) (δ : Decls n Key Atom) (Γ : List FieldInference.Layout)
  (p : OperationPackets.Protocol Key Atom α)
  (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (owner : Nat)
  (σ : Assignment n Key α) (env : Env (Result n Key Atom) (FieldInference.shapes Γ))
  [DecidableEq Key]

def inferTree : Tree (Entry n Key Atom Tag) → Option (Tree (Item F δ Γ α))
  | .block es => Tree.block <$> StoredLists.inferList F δ Γ p ctx owner es
  | .branch l r => do return .branch (← inferTree l) (← inferTree r)

def Instances (bound : SetRow n Key) : Tree (Item F δ Γ α) → Prop
  | .block xs => InstanceList F δ Γ σ bound xs
  | .branch l r => Instances bound l ∧ Instances bound r

def build (k : Nat) : Tree (Item F δ Γ α) → Option (Trace n Key Atom (Tree (Value F Atom)))
  | .block xs => do
    let t ← StoredLists.runList F δ Γ σ env k xs
    return thenDo t (fun vs => done (.block vs))
  | .branch l r => do return pair (← build k l) (← build k r)

theorem storage (src : Tree (Entry n Key Atom Tag)) (out : Tree (Item F δ Γ α))
    (valid : ValidDecls δ) (ok : inferTree F δ Γ p ctx owner src = some out)
    (typed : Instances F δ Γ σ row out) (inputs : EnvRel δ p Γ ctx σ env) (k : Nat) :
    All (fun e => e.owner = owner) src ∧
    ∃ t, build F δ Γ σ env k out = some t ∧
      Meets (p.eval σ.outer) row (All (Fits F (p.eval σ.outer))) t := by
  induction src generalizing out with
  | block es =>
    cases eq : StoredLists.inferList F δ Γ p ctx owner es with
    | none => simp [inferTree, eq] at ok
    | some xs =>
      simp [inferTree, eq] at ok
      subst out
      obtain ⟨own,t,found,good⟩ := StoredLists.sound F δ Γ p ctx owner σ row env es xs
        valid eq typed inputs k
      refine ⟨own, thenDo t (fun vs => done (.block vs)), ?_, bind_same good fun _ h => h⟩
      simp [build, found]
  | branch l r il ir =>
    simp only [inferTree] at ok
    cases el : inferTree F δ Γ p ctx owner l <;>
      cases er : inferTree F δ Γ p ctx owner r <;> simp [el, er] at ok
    subst out
    obtain ⟨ol,x,hx,goodx⟩ := il _ el typed.1
    obtain ⟨or',y,hy,goody⟩ := ir _ er typed.2
    exact ⟨⟨ol, or'⟩, pair x y, by simp [build, hx, hy], pair_safe goodx goody⟩

variable {s : Shape} (arms : (j : Tag) → StoredArrows.Arm F Γ α Atom s j)

def visit (k : Nat) : Nat → Tree (Value F Atom) → Trace n Key Atom (Tree (Val n Key Atom s))
  | 0, _ => stop
  | d + 1, .branch l r => pair (visit k d l) (visit k d r)
  | _ + 1, .block [] => done (.block [])
  | d + 1, .block (v :: vs) =>
    thenDo (StoredArrows.runArm F arms env k v.1 v.2) fun x =>
      pair (done (.block [x])) (visit k d (.block vs))

theorem sound (src : Tree (Entry n Key Atom Tag)) (out : Tree (Item F δ Γ α))
    (valid : ValidDecls δ) (ok : inferTree F δ Γ p ctx owner src = some out)
    (typed : Instances F δ Γ σ row out) (inputs : EnvRel δ p Γ ctx σ env)
    (c : CoreComp n Key) (checked : StoredArrows.Checked F δ p ctx σ c arms)
    (k depth : Nat) :
    ∃ t, build F δ Γ σ env k out = some t ∧
      Meets (p.eval σ.outer) (joinRow row c.2) (All (Member (p.eval σ.outer) c.1 s))
        (thenDo t (visit F Γ env arms k depth)) := by
  obtain ⟨_,t,found,good⟩ := storage F δ Γ p ctx owner σ env src out valid ok typed inputs k
  refine ⟨t,found,good.bind ?_⟩
  intro tree h
  induction depth generalizing tree with
  | zero => rw [visit]; trivial
  | succ d ih =>
    cases tree with
    | branch l r => rw [visit]; exact pair_safe (ih l h.1) (ih r h.2)
    | block xs =>
      cases xs with
      | nil => rw [visit]; show ∀ _ ∈ ([] : List (Val n Key Atom s)), _; simp
      | cons v vs =>
        rw [visit]
        apply bind_same (StoredArrows.arm_safe F δ p ctx σ c arms env inputs checked k _ _
          (h _ (.head _)))
        intro x hx
        refine pair_safe ?_ (ih (.block vs) (fun w hw => h w (.tail _ hw)))
        show ∀ y ∈ [x], Member (p.eval σ.outer) c.1 s y
        simpa using hx

end Yulang.UnifiedInference.QualifiedExecution.RecursiveTags
