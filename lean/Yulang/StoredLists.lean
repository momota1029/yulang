import Yulang.StoredArrows
import Yulang.ListCases

/-! Lists of resolved enum constructors. Every element shares the
declared owner. Each tag has its own code layout and payload type.
The list builder runs the producing expressions in order. It never
forces a closure stored by one of them. -/
namespace Yulang.UnifiedInference.QualifiedExecution.StoredLists

open DictionaryParameters
open StoredArrows (Family Value Fits)
open PartialEvaluation (Meets Trace thenDo done Result)
open InfiniteOperationalCorrespondence (CoreType CoreComp)
open InfiniteRowHygiene (Included joinRow)
open RecursiveRows (SetRow)
open OperationalTyping (Env Shape)

variable {n : Nat} {Key Atom Tag α : Type}

structure Entry (n : Nat) (Key Atom Tag : Type) where
  owner : Nat
  tag : Tag
  body : Source n Key Atom

variable (F : Family n Key Tag) (δ : Decls n Key Atom) (Γ : List FieldInference.Layout)

structure Item (α : Type) where
  tag : Tag
  result : Artifact δ Γ α
  layout : result.client.layout.shape = (F.layout tag).shape

variable (p : OperationPackets.Protocol Key Atom α)
  (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (owner : Nat)

def inferList [DecidableEq Key] :
    List (Entry n Key Atom Tag) → Option (List (Item F δ Γ α))
  | [] => some []
  | e :: es => if e.owner = owner then do
    let out ← infer δ p Γ ctx e.body
    if h : out.client.layout.shape = (F.layout e.tag).shape then
      let tail ← inferList es
      return ⟨e.tag, out, h⟩ :: tail
    else none
  else none

variable (σ : Assignment n Key α) (row : SetRow n Key)
  (env : Env (Result n Key Atom) (FieldInference.shapes Γ))

/-- Subtyping applies to each field at its construction site. The
element type of an existing list is never widened by this rule. -/
def InstanceList (items : List (Item F δ Γ α)) :=
  ∀ i ∈ items, ∃ t : CoreType n Key, Instance δ (scheme δ Γ i.result) σ (t, row) ∧
    StructuralBase.Subtype Included t (F.payload i.tag)

def Cons (x : Trace n Key Atom (Value F Atom)) (xs : Trace n Key Atom (List (Value F Atom))) :=
  thenDo x fun v => thenDo xs fun vs => done (v :: vs)

def runList [DecidableEq Key] (k : Nat) :
    List (Item F δ Γ α) → Option (Trace n Key Atom (List (Value F Atom)))
  | [] => some (done [])
  | i :: is => do
    let t ← run δ Γ i.result σ env k
    let rest ← runList k is
    return Cons F (StoredArrows.pack F i.tag (i.layout ▸ t)) rest

def Members (api : OperationPackets.Interface n Key Atom) (vs : List (Value F Atom)) :=
  ∀ v ∈ vs, Fits F api v

theorem cons_safe {api : OperationPackets.Interface n Key Atom}
    {x : Trace n Key Atom (Value F Atom)} {xs : Trace n Key Atom (List (Value F Atom))}
    (first : Meets api row (Fits F api) x) (rest : Meets api row (Members F api) xs) :
    Meets api row (Members F api) (Cons F x xs) := by
  have idem : Included (joinRow row row) row := fun _ h => h.elim id id
  apply Meets.mono _ idem (fun _ => id)
  apply first.bind
  intro v hv
  apply Meets.mono _ idem (fun _ => id)
  apply rest.bind
  intro vs hvs
  change Members F api (v :: vs)
  intro w hw
  rcases List.mem_cons.mp hw with rfl | h
  · exact hv
  · exact hvs _ h

/-- The entire middle segment has the same owner and field types,
including when it is empty. The two ends retain their order. -/
theorem split {api : OperationPackets.Interface n Key Atom} (pat : ListCases.Test)
    (vs : List (Value F Atom)) (typed : Members F api vs) (hit : pat.fits vs.length) :
    let r := ListCases.cut pat vs
    r.front ++ r.rest ++ r.back = vs ∧ Members F api r.front ∧
      Members F api r.rest ∧ Members F api r.back := by
  have eq := (ListCases.cut_exact pat vs hit).1
  refine ⟨eq, ?_⟩
  rw [← eq] at typed
  simpa only [Members, List.forall_mem_append, and_assoc] using typed

variable [DecidableEq Key]

theorem selected {s : Shape} (arms : (j : Tag) → StoredArrows.Arm F Γ α Atom s j)
    (c : CoreComp n Key) (inputs : EnvRel δ p Γ ctx σ env)
    (checked : StoredArrows.Checked F δ p ctx σ c arms)
    (vs : List (Value F Atom)) (typed : Members F (p.eval σ.outer) vs)
    (v : Value F Atom) (found : v ∈ vs) (depth k : Nat) :
    RecursiveExecution.Prefix (p.eval σ.outer) c depth
      (StoredArrows.runArm F arms env k v.1 v.2) :=
  RecursiveExecution.prefix_of_valid _ _ _
    (StoredArrows.arm_safe F δ p ctx σ c arms env inputs checked k _ _ (typed v found))

theorem sound (src : List (Entry n Key Atom Tag)) (out : List (Item F δ Γ α))
    (valid : ValidDecls δ) (ok : inferList F δ Γ p ctx owner src = some out)
    (typed : InstanceList F δ Γ σ row out) (inputs : EnvRel δ p Γ ctx σ env) (k : Nat) :
    (∀ e ∈ src, e.owner = owner) ∧
    ∃ xs, runList F δ Γ σ env k out = some xs ∧
      Meets (p.eval σ.outer) row (Members F (p.eval σ.outer)) xs := by
  induction src generalizing out with
  | nil =>
    simp only [inferList, Option.some.injEq] at ok
    subst out
    exact ⟨by simp, done [], rfl, show Members F _ [] from by simp [Members]⟩
  | cons e es ih =>
    rw [inferList] at ok
    by_cases same : e.owner = owner
    · simp only [same, ↓reduceIte] at ok
      cases evaluated : infer δ p Γ ctx e.body with
      | none => simp [evaluated] at ok
      | some item =>
        simp only [evaluated, Option.bind_eq_bind, Option.bind_some] at ok
        split at ok
        · rename_i layout
          cases tailEq : inferList F δ Γ p ctx owner es with
          | none => simp [tailEq] at ok
          | some tail =>
            simp [tailEq] at ok
            subst out
            obtain ⟨owners, xs, produced, rest⟩ := ih tail tailEq (fun i h => typed i (.tail _ h))
            obtain ⟨t, instanceOk, sub⟩ := typed _ (.head _)
            obtain ⟨x, found, good⟩ := MethodCallbacks.run_good δ p Γ ctx e.body item σ env
              (t, row) valid evaluated instanceOk inputs k
            refine ⟨by simp only [List.forall_mem_cons]; exact ⟨same, owners⟩, _, ?_, cons_safe F row
              (StoredArrows.store F e.tag sub (MethodCallbacks.cast_good layout good)) rest⟩
            simp only [runList, found, produced, pure]
            rfl
        · contradiction
    · simp [same] at ok

end Yulang.UnifiedInference.QualifiedExecution.StoredLists
