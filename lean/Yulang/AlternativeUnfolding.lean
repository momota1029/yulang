import Yulang.QualifiedUnfolding
import Yulang.ProductClosures

/-! The branch table can contain functions and closures. Relate them
extensionally on related arguments. In particular we cannot replace
the entire table by the one from the shorter unfolding. -/
namespace Yulang.UnifiedInference.QualifiedExecution.ProductPackets.Alternatives

open FieldInference (Layout)
open OperationalTyping (Env)
open RecursiveExecution (Extends ExtVal ExtEnv Ctx)
open DictionaryParameters (Assignment Decls)

variable {n : Nat} {Key Leaf α : Type}

theorem select_mono (out : Layout) (t : Family α)
    (x : Value n Key Leaf t.format) (fs gs : Table n Key Leaf t out)
    (related : ExtVal (t.table out).shape fs gs) :
    Extends (ExtVal out.shape) (select out t x fs) (select out t x gs) := by
  induction t with
  | leaf f =>
    exact related _ _ (.value ((extValue_iff f x x).mpr rfl))
  | fork i j apart l r first second =>
    cases (show Data Leaf from x) <;> simp only [select]
    all_goals first | exact .cut | skip
    rename_i k d
    split
    · cases unpack (n := n) (Key := Key) l.format d with
      | none => exact .cut
      | some y => exact first y fs.1 gs.1 related.1
    · split
      · cases unpack (n := n) (Key := Key) r.format d with
        | none => exact .cut
        | some y => exact second y fs.2 gs.2 related.2
      · exact .cut

theorem primitive_mono (p : Primitive α) :
    Extends (ExtVal (n := n) (Key := Key) (Atom := Data Leaf) p.layoutOf.shape) p.code p.code := by
  cases p with
  | @make t f path =>
    apply Extends.value
    intro x y h
    apply h.bind
    intro u v eq
    cases (extValue_iff f u v).mp eq
    exact .value ((extValue_iff t.format _ _).mpr rfl)
  | choose t out b =>
    apply Extends.value
    intro x y h
    apply h.bind
    intro u v eq
    have same := (extValue_iff t.format u.1 v.1).mp eq.1
    erw [same]
    exact select_mono out t v.1 u.2 v.2 eq.2

variable {Γ : List Layout} {left right : Registers n Key Leaf Γ}

theorem withValues_mono (ps : List (Primitive α)) (ext : ExtEnv left right) :
    ExtEnv (withValues left ps) (withValues right ps) := by
  induction ps with
  | nil => exact ext
  | cons p ps ih => exact ih.cons (primitive_mono p)

variable [DecidableEq Key]
  {ch : Channels Key α} {keys : List Key} {tag : Leaf → Inference.Base}
  {ps : List (Primitive α)} {δ : Decls n Key (Data Leaf)} {ctx : Ctx n Key (Nat ⊕ α)}
  {src : Source n Key (Data Leaf)} {out : Artifact δ (layouts ch.wire keys (withLayouts ps Γ)) α}
  {σ : Assignment n Key α} {k m : Nat}

theorem execute_mono (ok : prepare tag ch keys ps δ Γ ctx src = some out) (le : k ≤ m)
    (ext : ExtEnv left right) :
    Option.Rel (Extends (ExtVal out.client.layout.shape))
      (execute ch.wire keys δ (withLayouts ps Γ) out σ (withValues left ps) k)
      (execute ch.wire keys δ (withLayouts ps Γ) out σ (withValues right ps) m) :=
  ProductPackets.execute_mono ok le (withValues_mono ps ext)

theorem closed_mono {program : Artifact δ (layouts ch.wire keys (withLayouts ps [])) α}
    (ok : prepare tag ch keys ps δ [] ctx src = some program) (le : k ≤ m) :
    Option.Rel (Extends (ExtVal program.client.layout.shape))
      (execute ch.wire keys δ (withLayouts ps []) program σ (withValues Env.nil ps) k)
      (execute ch.wire keys δ (withLayouts ps []) program σ (withValues Env.nil ps) m) :=
  execute_mono ok le (fun i => nomatch i)

/-- The directly evaluated closure body, together with effectful capture
and argument evaluation, also respects extension of its external inputs.
The elaborated code is fixed independently of these two environments. -/
theorem Invocation.direct_mono {δ : FieldInference.Decls n Key (Data Leaf)}
    {op : Key} {f : Format α} {p : Path (ch.input op) f}
    {input output : Layout} {b : Inference.CompTerm α}
    (call : Invocation ch δ op p Γ input output b)
    (all : Covered keys call.term) (ext : ExtEnv left right) :
    Extends (ExtVal output.shape) (call.direct left) (call.direct right) := by
  obtain ⟨_, _, e, _, _, held, _⟩ := call.compile_exact keys all
  rw [← held left, ← held right]
  exact RecursiveExecution.run_extends e (install_mono _ (withValues_mono _ ext))

end Yulang.UnifiedInference.QualifiedExecution.ProductPackets.Alternatives
