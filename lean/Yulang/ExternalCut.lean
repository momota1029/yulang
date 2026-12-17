import Yulang.QualifiedUnfolding

/-! Why typing of an external environment alone cannot imply
monotonicity. The open source defines f x = probe f and calls f on
the answer to a boolean request. The host's probe inspects whether
the callback has returned true at the current approximation. This
operation is well typed as a total boolean-valued function but is
not definable in the source evaluator. -/
namespace Yulang.UnifiedInference.QualifiedExecution.ExternalCut

open OperationalTyping (Env Shape Expr)
open FieldInference (Layout shapes Term)
open RecursiveExecution (Ctx ExtEnv ExtVal Extends)
open PartialEvaluation (Val Result done stop thenDo Good)
open DictionaryParameters (Decls ValidDecls Assignment Slots liftProtocol assign context)
open InfiniteOperationalCorrespondence (CoreComp CoreBinding Model rowView)
open InfiniteRowHygiene (emptyRow)
open Inference (Comp CompTerm)
open OperationPackets (Related compile_exact erase)
open ProductPackets (Signature Data slots install execute)
open StrictApplication (forceApplication)

abbrev Atom := Data Bool
abbrev fn : Shape := .arrow .atom .atom
abbrev host : Shape := .arrow fn .atom
abbrev fnLayout : Layout := .arrow .atom .atom
abbrev locals : List Layout := [.arrow fnLayout .atom]
abbrev value (b : Bool) : Atom := .leaf b

def probe (arg : Result 1 Nat Atom fn) : Result 1 Nat Atom .atom :=
  match thenDo arg fun f => f (done (value true)) with
  | .pure (some (.leaf true)) => done (value false)
  | _ => done (value true)

def supplied : Env (Result 1 Nat Atom) (shapes locals) :=
  Env.cons (s := host) (done probe) Env.nil

theorem probe_not_monotone : ¬ ExtEnv supplied supplied := by
  intro ext
  have h : Extends (ExtVal host) (done probe : Result 1 Nat Atom host) (done probe) :=
    ext .here
  cases h with
  | value h =>
    let f : Val 1 Nat Atom fn := fun _ => stop
    let g : Val 1 Nat Atom fn := fun _ => done (value true)
    have more : ExtVal fn f g := fun _ _ _ => .cut
    have impossible := h _ _ (.value more)
    change Extends (ExtVal .atom) (done (value true) : Result 1 Nat Atom .atom)
      (done (value false)) at impossible
    cases impossible with
    | value bad => change value true = value false at bad; cases bad

def db : Decls 1 Nat Atom where
  core := {
    roles := {
      visible := ⟨[], by simp⟩
      decreasing := by intro i h; cases h
      roles := fun _ => {
        arity := 1
        assoc := fun _ => some none
        defaultsScoped := by simp }
      fields := fun _ => none
      layouts := fun _ => none
      result := fun _ => 0
      methods := fun _ => none
      references := fun _ => none }
    headers := []
    members := []
    references := fun _ => none }
  library := ⟨[], by simp⟩
  decreasing := by intro _ h; cases h
  layout _ := .atom
  meaning _ := .base .bool
  effects _ _ _ := emptyRow
  body _ := none

private theorem valid : ValidDecls db :=
  ⟨⟨fun _ h => (by cases h), fun _ => ⟨none, rfl⟩⟩, fun _ h => by cases h⟩

def caller : Assignment 1 Nat Empty where
  outer := Empty.elim
  nominal _ := .app 0 []
  visible _ := false
  output _ := .app 0 []
  row _ := emptyRow

def sig : Signature Nat Empty :=
  ⟨fun _ => .atom (.base .bool), fun _ => .atom (.base .bool)⟩

def tag : Bool → Inference.Base := fun _ => .bool

abbrev port := ProductPackets.protocol tag sig
abbrev api : OperationPackets.Interface 1 Nat Atom := port.eval caller.outer
abbrev atom : CoreComp 1 Nat := (.base .bool, emptyRow)
abbrev callback : CoreComp 1 Nat := (.arrow atom.1 emptyRow atom.1 emptyRow,emptyRow)
abbrev external : CoreComp 1 Nat := (.arrow callback.1 emptyRow atom.1 emptyRow,emptyRow)
abbrev output : CoreComp 1 Nat := (.base .bool, (RecursiveRows.algebra 1 Nat).head 7)
def hostTy : CompTerm (Nat ⊕ Empty) :=
  .pure (.arrow (.arrow (.base .bool) .empty (.base .bool) .empty) .empty (.base .bool) .empty)
def ctx : Ctx 1 Nat (Nat ⊕ Empty) := [.mono hostTy]

private theorem probe_ok : Good api external (s := host) (done probe) := by
  intro arg _
  unfold probe
  split <;> exact PartialEvaluation.atom_iff.mpr .scalar

private theorem inputs : EnvRel db port locals ctx caller supplied := by
  let η := assign db caller caller.nominal ∘ Sum.inr
  have base : PartialEvaluation.Supplies api [] (Env.nil : Env (Result 1 Nat Atom) []) :=
    fun i => nomatch i
  exact ⟨[.mono external], (RecursiveEffects.EnvRel.nil (Model 1 Nat) (rowView 1 Nat)
    api.ops η).mono hostTy, base.mono external (s := host) (done probe) probe_ok⟩

def rhs : Term 1 Nat Atom := .lam .atom (.app (.var 2) (.var 1))

def source : Source 1 Nat Atom :=
  ⟨[], .group fnLayout rhs
    (.finish (.last (.app (.var 0) (.request 7 (.lit (value false))))))⟩

abbrev frame := ProductPackets.layouts sig [7] locals
abbrev env := install supplied (slots sig [7])
abbrev scope := context [] (ProductPackets.extendCtx (slots sig [7]) ctx)
abbrev ρ := assign db caller caller.nominal
abbrev protocol := liftProtocol port

def body : Expr 1 Nat Atom (fn :: shapes frame) fn :=
  .lam (.pure .atom)
    (forceApplication (.var (.there (.there (.there (.there (.there (.there .here)))))))
      (.var (.there .here)))

def entry : Expr 1 Nat Atom (fn :: shapes frame) .atom :=
  forceApplication (.var .here)
    (forceApplication (.var (.there (.there (.there .here))))
      (.request 7 (forceApplication (.var (.there .here)) (.lit (value false)))))

def fixed := RecursiveExecution.tie
  (OperationPackets.compile (protocol.rename some) (RecursiveExecution.inside scope) (.last body))

def compiled : Artifact db frame Empty :=
  ⟨[], fun _ => none, ⟨.atom,.group body (.finish entry),
    RecursiveExecution.combine fixed
      (OperationPackets.compile protocol (RecursiveExecution.expose fixed :: scope) (.last entry))⟩⟩

private theorem checked :
    ProductPackets.compile sig [7] tag db locals ctx source = some compiled := by rfl

abbrev runAt (k : Nat) := execute sig [7] db locals compiled caller supplied k

def answer (b : Bool) : Result 1 Nat Atom .atom :=
  .request (Directed.raw 7) (value false) (fun _ => done (value b))

private theorem reflexive (c : CoreComp 1 Nat) : Comp.le (Model 1 Nat) c c :=
  ⟨.refl _, fun _ => id⟩

private def idTy : CompTerm (Slots Empty) :=
  .pure (.arrow (.base .bool) .empty (.base .bool) .empty)

private def frameTypes : List (CoreBinding 1 Nat) :=
  [.mono callback,.mono callback,.mono callback,.mono callback,.mono external]

private theorem related : Related api ρ scope frameTypes :=
  (((((RecursiveEffects.EnvRel.nil (Model 1 Nat) (rowView 1 Nat) api.ops ρ).mono
    (hostTy.rename Sum.inr)).mono idTy).mono idTy).mono idTy).mono idTy

private theorem frame_inputs : RecursiveExecution.EnvRel (protocol.eval ρ) scope ρ env := by
  have installed := ProductPackets.install_valid tag sig caller.outer (slots sig [7])
    (assign db caller caller.nominal ∘ Sum.inr) rfl inputs
  obtain ⟨bs, rel, goods⟩ := installed
  exact ⟨bs, rel.rename Sum.inr ρ rfl, goods⟩

private theorem body_instance : UnifiedInference.Instance fixed ρ callback := by
  apply (RecursiveExecution.tie_exact _ _ _).mpr
  apply (compile_exact (protocol.rename some) _ _
    (Inference.extend (m := Model 1 Nat) ρ callback) _ _
    ((related.lift callback).mono (.pure (.var none)))).mpr
  change OperationPackets.Typing api (.mono callback :: frameTypes)
    (erase api.describe body) callback
  apply RecursiveEffects.Typing.lam (a := atom) (b := atom) _ (reflexive _)
  apply RecursiveEffects.Typing.letComputed (a := external) (b := atom)
  · exact .var (b := .mono external) rfl (.mono (reflexive _))
  · apply RecursiveEffects.Typing.letComputed (a := callback) (b := atom)
    · exact .var (b := .mono callback) rfl (.mono (reflexive _))
    · apply RecursiveEffects.Typing.app (a := callback) (b := atom) (ef := emptyRow)
      · exact .var (b := .mono external) rfl (.mono (reflexive _))
      · exact .var (b := .mono callback) rfl (.mono (reflexive _))
      · exact ⟨.refl _, fun _ h => h.elim id id⟩
    · exact ⟨.refl _, fun _ h => h.elim id id⟩
  · exact ⟨.refl _, fun _ h => h.elim id id⟩

private theorem available :
    ∃ bs, Related api ρ (RecursiveExecution.expose fixed :: scope) bs := by
  let first : Val 1 Nat Atom fn := fun _ => stop
  have support := RecursiveExecution.extend_group (a := fn) frame_inputs
    ⟨_,body_instance⟩ first (by
      intro x hx
      have ok := RecursiveExecution.unroll_validUsing
        (stage := ProductPackets.conversion sig [7] 0) (depth := 1)
        (p := protocol) (δ := db.core) (Γ := frame) (l := fnLayout)
        (rhs := rhs) (expr := body) (scheme := OperationPackets.compile
          (protocol.rename some) (RecursiveExecution.inside scope) (.last body))
        rfl hx frame_inputs 1
      exact ok)
  obtain ⟨bs, rel, _⟩ := support
  exact ⟨bs, rel⟩

private theorem applied (bs : List (CoreBinding 1 Nat)) :
    OperationPackets.Typing api (.mono atom :: .mono callback :: bs)
      (.app (.var 1) (.var 0)) atom := by
  apply RecursiveEffects.Typing.app (a := atom) (b := atom) (ef := emptyRow)
  · exact .var (b := .mono callback) rfl (.mono (reflexive _))
  · exact .var (b := .mono atom) rfl (.mono (reflexive _))
  · exact ⟨.refl _, fun _ h => h.elim id id⟩

private theorem ask (bs : List (CoreBinding 1 Nat))
    (send : RecursiveEffects.BindingLookup (Model 1 Nat) (rowView 1 Nat) api.ops bs 1 callback)
    (receive : RecursiveEffects.BindingLookup (Model 1 Nat) (rowView 1 Nat) api.ops bs 3 callback) :
    OperationPackets.Typing api (.mono callback :: bs)
      (.letE (.var 4)
        (.letE (.request 7 (.letE (.var 3) (.letE (.lit .bool) (.app (.var 1) (.var 0)))))
          (.app (.var 1) (.var 0)))) output := by
  obtain ⟨_,sendAt,sendTyped⟩ := send
  obtain ⟨_,recvAt,recvTyped⟩ := receive
  apply RecursiveEffects.Typing.letComputed (a := callback) (b := output)
  · exact .var recvAt recvTyped
  · apply RecursiveEffects.Typing.letComputed (a := output) (b := atom)
    · apply RecursiveEffects.Typing.request (er := emptyRow)
      · apply RecursiveEffects.Typing.letComputed (a := callback) (b := atom)
        · exact .var sendAt sendTyped
        · apply RecursiveEffects.Typing.letComputed (a := atom) (b := atom)
          · exact .lit (reflexive _)
          · exact applied _
          · exact ⟨.refl _,fun _ h => h.elim id id⟩
        · exact ⟨.refl _,fun _ h => h.elim id id⟩
      · exact .refl _
      · exact fun _ h => h.elim (fun z => z.elim) (fun z => z.elim id (fun w => w.elim))
    · exact applied _
    · exact ⟨.refl _,fun _ h => h.elim id (fun z => z.elim)⟩
  · exact ⟨.refl _,fun _ h => h.elim (fun z => z.elim) id⟩

private theorem solution : Instance db (scheme db frame compiled) caller output := by
  constructor
  · intro g reachable
    have present := (DictionaryParameters.closure_exact _ _ _ _).mpr reachable
    change g ∈ ([] : List Roles.Goal) at present
    cases present
  apply (RecursiveExecution.combine_exact fixed _ ρ output).mpr
  refine ⟨⟨_,body_instance⟩, ?_⟩
  obtain ⟨bs,rel⟩ := available
  apply (compile_exact protocol _ (.last entry) ρ _ _ rel).mpr
  have self : RecursiveEffects.BindingLookup (Model 1 Nat) (rowView 1 Nat) api.ops bs 0 callback := by
    apply (rel 0 _).mp
    have self := (RecursiveExecution.expose_exact fixed ρ callback).mpr
      ⟨_,body_instance,reflexive _⟩
    unfold UnifiedInference.Instance at self
    exact self
  have adapter := (RecursiveEffects.Scheme.holds_mono (Model 1 Nat) (rowView 1 Nat)
    ρ idTy callback).mpr (reflexive _)
  obtain ⟨_,atSelf,ok⟩ := self
  change OperationPackets.Typing api bs (erase api.describe entry) output
  apply RecursiveEffects.Typing.letComputed (a := callback) (b := output)
  · exact .var atSelf ok
  · apply RecursiveEffects.Typing.letComputed (a := output) (b := atom)
    · exact ask bs ((rel 1 _).mp adapter) ((rel 3 _).mp adapter)
    · exact applied _
    · exact ⟨.refl _,fun _ h => h.elim id (fun z => z.elim)⟩
  · exact ⟨.refl _,fun _ h => h.elim (fun z => z.elim) id⟩

private theorem advance (k : Nat) (arg : Result 1 Nat Atom .atom) :
    thenDo (RecursiveExecution.unroll env body (k + 3)) (fun f => f arg) =
      probe (RecursiveExecution.unroll env body (k + 2)) := by with_unfolding_all rfl

private theorem sends (k : Nat) : runAt (k + 2) = some
    (Directed.Computation.request (Directed.raw (n := 1) (7 : Nat)) (value false)
      (fun d => thenDo (RecursiveExecution.unroll env body (k + 2)) (fun f => f (done d)))) := by
  with_unfolding_all rfl

def alternating : Nat → Bool
  | 0 => true
  | k + 1 => !(alternating k)

private theorem unrolled (k : Nat) (arg : Result 1 Nat Atom .atom) :
    thenDo (RecursiveExecution.unroll env body (k + 2)) (fun f => f arg) =
      done (value (alternating k)) := by
  induction k generalizing arg with
  | zero => rfl
  | succ k ih =>
    rw [advance]
    unfold probe
    rw [ih]
    rw [alternating]
    cases alternating k <;> rfl

theorem at_depth (k : Nat) : runAt (k + 2) = some (answer (alternating k)) := by
  rw [sends]
  simp only [unrolled]
  rfl

theorem changed (k : Nat) :
    ¬ Option.Rel (Extends (ExtVal .atom)) (runAt (k + 2)) (runAt (k + 3)) := by
  rw [at_depth k, at_depth (k + 1), Option.rel_some_some]
  intro bad
  cases bad with
  | request next =>
    have more := next (value false)
    cases more with
    | value impossible =>
      change value (alternating k) = value (!(alternating k)) at impossible
      generalize alternating k = b at impossible
      cases b <;> cases impossible

/-- No finite unfolding of a closed core program can produce this host
function, even in the absence of any typing requirements on that code. -/
theorem probe_not_internal (code : RecursiveExecution.Code 1 Nat Atom [] host) (k : Nat) :
    RecursiveExecution.run k Env.nil code ≠ done probe := by
  intro equal
  have mono := RecursiveExecution.closed_mono code (Nat.le_refl k)
  rw [equal] at mono
  have nil : ExtEnv (Env.nil : Env (Result 1 Nat Atom) []) Env.nil := fun i => nomatch i
  exact probe_not_monotone (nil.cons mono)

def trace : Nat → Result 1 Nat Atom .atom
  | 0 => stop
  | 1 => .request (Directed.raw 7) (value false) (fun _ => stop)
  | k + 2 => answer (alternating k)

theorem linked (k : Nat) : runAt k = some (trace k) := by
  cases k with
  | zero => rfl
  | succ k => cases k with
    | zero => rfl
    | succ j => exact at_depth j

/-- The very same signed operation, payload and admissible answer can
lead to either boolean at a finite unfolding. -/
theorem observed (b : Bool) :
    RecursiveExecution.Observed api trace [value false] (s := .atom) (done (value b)) := by
  cases b with
  | false => exact ⟨3, ⟨.scalar,True.intro⟩, rfl⟩
  | true => exact ⟨2, ⟨.scalar,True.intro⟩, rfl⟩

/-- All four premises of the open product theorem hold. Every finite
prefix is safe, but no final segment is monotone. -/
theorem counterexample :
    ValidDecls db ∧
    ProductPackets.compile sig [7] tag db locals ctx source = some compiled ∧
    Instance db (scheme db frame compiled) caller output ∧
    EnvRel db port locals ctx caller supplied ∧
    (∀ depth, ProductPackets.Safe sig [7] tag db locals compiled caller output supplied depth) ∧
    (∀ k, ¬ Option.Rel (Extends (ExtVal .atom)) (runAt (k + 2)) (runAt (k + 3))) :=
  ⟨valid,checked,solution,inputs,
    fun depth => (ProductPackets.sound sig [7] tag db locals ctx source compiled caller
      output supplied depth valid checked solution inputs).1, changed⟩

end Yulang.UnifiedInference.QualifiedExecution.ExternalCut
