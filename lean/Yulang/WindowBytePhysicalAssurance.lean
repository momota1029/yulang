import Yulang.WindowBytePhysicalLink
import Yulang.WindowByteControl

/-!
# §6 for the machine with private arrays

The instruction tables, array representation and source jobs agree at
the observed boundary. Every prefix starts at the physical linker, and
every intermediate state has a valid representation. Arbitrary imported
answers, including closures with saved resumptions, are covered by
`send_valid` and `decode_send`. Rust memory management and extraction
are outside this Lean theorem.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical

open Image (Word)
open OperationPackets (Interface)
open DictionaryParameters (Assignment ValidDecls)
open InfiniteOperationalCorrespondence (CoreComp CoreType)
open Session (Client)

variable {n : Nat} {Key α : Type} [DecidableEq Key]
variable {s : State n Key} {t : Bytecode.State n Key}

theorem drive_control (R : Runtime n Key) (extra : Nat) (rep : Related s t) :
    (drive R extra s).read = (Control.drive R.table extra t).1.tree.read := by
  rw [(Control.drive_spec R.table extra t).1,drive_eq R extra rep.1 rep.2]

theorem prefix_control (R : Runtime n Key) (api : Interface n Key Word) (depth : Nat)
    (c : CoreComp n Key) (rep : Related s t) :
    Prefix R api depth c s ↔ Control.Prefix R.table api depth c t := by
  rw [Control.prefix_iff,Bytecode.prefix_iff,prefix_iff R api depth c rep.1 rep.2]

theorem safe_iff (R : Runtime n Key) (api : Interface n Key Word) (depth : Nat)
    (c : CoreComp n Key) {p : Option (State n Key)} {q : Option (Bytecode.State n Key)}
    (rep : Option.Rel Related p q) :
    SafePrefix R api depth p c.1 c.2 ↔ Control.SafePrefix R.table api depth q c.1 c.2 := by
  cases rep with
  | none => simp [SafePrefix,Control.SafePrefix]
  | some ok => simp [SafePrefix,Control.SafePrefix,prefix_control R api depth c ok]

variable {Δ : Certified.Declarations n Key α} {Γ : Certified.Context n Key α}
    {e : Certified.Expr n Key} {σ : Assignment n Key α} {env : Certified.Env n Key}
    {c : CoreComp n Key} {I : Certified.Output n Key α}
    {left right : List (Client n Key Word α)} {cut : Nat}

theorem sound (depth : Nat)
    (valid : ValidDecls Δ.dictionaries)
    (ok : Certified.infer Δ Γ e left right cut = some I)
    (instanceOf : Certified.Instance Δ σ I.scheme c)
    (given : Certified.EnvRel Δ Γ σ env) :
    let code := lower Δ.dictionaries I.code
    SafePrefix (prepare code.runtime) (Δ.protocol.eval σ.outer) depth
      (run Δ code σ env) c.1 c.2 := by
  let code := lower Δ.dictionaries I.code
  exact (safe_iff (prepare code.runtime) _ depth c (run_eq σ Δ code env)).mpr
    (Control.sound depth valid ok instanceOf given)

theorem closed (depth : Nat)
    (valid : ValidDecls Δ.dictionaries)
    (ok : Certified.infer Δ [] e left right cut = some I)
    (instanceOf : Certified.Instance Δ σ I.scheme c) :
    let code := lower Δ.dictionaries I.code
    SafePrefix (prepare code.runtime) (Δ.protocol.eval σ.outer) depth
      (run Δ code σ []) c.1 c.2 :=
  sound depth valid ok instanceOf (Certified.empty Δ σ)

theorem launch_iff (code : Bytecode.Code n Key) (log : Transcript n Key Word)
    (z : Head n Key Word) :
    (∃ s, run Δ code σ env = some s ∧ Dialogue (prepare code.runtime) log s z) ↔
    (∃ t, Bytecode.run Δ code σ env = some t ∧ Bytecode.Dialogue code.runtime log t z) := by
  rcases options (run_eq σ Δ code env) with ⟨a,b⟩ | ⟨s,t,a,b,good,same⟩ <;> rw [a,b]
  · simp
  · simp [dialogue_iff _ log z good,Bytecode.dialogue_iff,same,prepare]

theorem observations (Δ : Certified.Declarations n Key α) (Γ : Certified.Context n Key α)
    (e : Certified.Expr n Key) (σ : Assignment n Key α) (left right : List (Client n Key Word α))
    (env : Certified.Env n Key) (log : Transcript n Key Word) (z : Head n Key Word) :
    let code := lower Δ.dictionaries (Certified.emit Δ e left right)
    (∃ s, run Δ code σ env = some s ∧ Dialogue (prepare code.runtime) log s z) ↔
    (∃ x, Certified.referenceRun Δ Γ e σ env = some x ∧
      Reference (Image.machine Δ.lib) log x z) :=
  (launch_iff _ log z).trans (Bytecode.observations Δ Γ e σ left right env log z)

omit [DecidableEq Key] in
theorem link_failed (Δ : Certified.Declarations n Key α) (Γ : Certified.Context n Key α)
    (e : Certified.Expr n Key) (σ : Assignment n Key α) (left right : List (Client n Key Word α))
    (env : Certified.Env n Key) :
    run Δ (lower Δ.dictionaries (Certified.emit Δ e left right)) σ env = none ↔
    Certified.referenceRun Δ Γ e σ env = none := by
  rw [← Bytecode.link_failed Δ Γ e σ left right env]
  rcases options (run_eq σ Δ (lower Δ.dictionaries (Certified.emit Δ e left right)) env) with
    ⟨a,b⟩ | ⟨_,_,a,b,_⟩ <;> simp [a,b]

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical
