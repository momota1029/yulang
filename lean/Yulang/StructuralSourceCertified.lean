import Yulang.StructuralSourceInterface
import Yulang.Certified

/-!
# From strict source interfaces to the certified client

A reading retains literal values. Erasing them to tags produces the
graph checker's input. The unmodified expression produces the executable
client. Neither a matching term nor a library, a scheme or a machine is
an additional parameter. The only lexical slots are the strict inputs.
-/
namespace Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay

open Call (Op)
open ArrowPackets.Windows
open ArrowPackets.Windows.Image (Word)
open InfiniteRowHygiene (Included emptyRow)
open StructuralBase (Subtype)
open ArrowPackets (Job)
open DictionaryParameters (ValidDecls)

structure Reading where
  scope : Scope
  body : Expr Word
  graph : Graphs
  formals : List (Nat × Option Region.Lower)
  publicResult : Output

namespace Reading

variable (r : Reading) {n : Nat}

def trial : Trial :=
  ⟨r.scope,(tagged Image.tag r.body).term,r.graph,r.formals,r.publicResult⟩

private def library : Roles.AssocEnv := ⟨[], by simp⟩

private def methods (n : Nat) : MethodInference.Decls n Op Word where
  visible := library
  roles _ := ⟨0, fun _ => some none, by simp⟩
  decreasing := by simp [Roles.WellFormed, library, Roles.AssocEnv.cores]
  fields _ := none
  layouts _ := none
  result _ := 0
  methods _ := none
  references _ := none

def dictionaries (n : Nat) : DictionaryParameters.Decls n Op Word where
  core := ⟨methods n, [], [], fun _ => none⟩
  library := library
  decreasing := by simp [Roles.WellFormed, library, Roles.AssocEnv.cores]
  layout _ := .atom
  meaning _ := .bottom
  effects _ _ _ := emptyRow
  body _ := none

theorem valid : ValidDecls (dictionaries n) := by
  constructor
  · constructor
    · intro _ h; cases h
    · intro _; exact ⟨none,rfl⟩
  · intro _ h; cases h

def machine (n : Nat) := Image.machine (n := n) (Key := Op) #[]

def declarations (n : Nat) : Certified.Declarations n Op Symbols :=
  ⟨dictionaries n,protocol (machine n),#[],fun _ => ⟨.var (.inl 0),.var (.inl 0)⟩⟩

def context (n : Nat) : Certified.Context n Op Symbols :=
  (frame r.scope n Word).outer.map formal

def expression (n : Nat) : Certified.Expr n Op :=
  ⟨[],[],fun _ => none,[],.finish r.body.term⟩

def valuation (τ : Parameters n) := assignment (bare r.scope) τ

def locals (τ : Parameters n) :=
  bindings (lexical (dictionaries n) (r.valuation τ) (frame r.scope n Word))

theorem related (τ : Parameters n) :
    Certified.Related (declarations n) (r.context n) (r.valuation τ) (r.locals τ) := by
  unfold Certified.Related locals lexical context
  generalize (frame r.scope n Word).outer = xs
  induction xs with
  | nil => exact RecursiveEffects.EnvRel.nil _ _ _ _
  | cons head _ ih =>
    cases head with
    | inl a => exact ih.mono (.var (.inr a))
    | inr t => exact ih.mono t

abbrev Clients (n : Nat) := List (ArrowPackets.Session.Client n Op Word Symbols)

variable (left right : Clients n) (cut : Nat) (units : List Nat)

def infer := Certified.infer (declarations n) (r.context n) (r.expression n) left right cut

def accepted (τ : Parameters n) (c : Computation n) :=
  Satisfies (unitInputs units) τ ∧
    Certified.Accepts (declarations n) (r.valuation τ) (r.infer left right cut) c

theorem query_eq (τ : Parameters n) (c : Computation n) :
    r.accepted left right cut units τ c ↔
      query (machine n) r.body (dictionaries n) cut left right r.trial units τ c := by
  rw [accepted,infer,Certified.infer_cases]
  have empty : Certified.Bodies (declarations n) (r.valuation τ) := by
    intro i body hit
    simp [declarations] at hit
  rw [and_iff_right empty]
  rfl

variable (ok : check r.trial)
include ok

theorem public_iff :
    maximal r.trial units ↔
      ∀ (τ : Parameters n) (c : Computation n), Public c.1 →
        (r.accepted left right cut units τ c ↔ claims r.trial τ c) := by
  simp only [query_eq]
  exact Replay.public_iff (machine n) r.body (dictionaries n) cut left right units ok rfl valid rfl

theorem raw_iff :
    (maximal r.trial units && exactTags r.trial) ↔
      ∀ (τ : Parameters n) (c : Computation n),
        r.accepted left right cut units τ c ↔ claims r.trial τ c := by
  simp only [query_eq]
  exact Replay.raw_iff (machine n) r.body (dictionaries n) cut left right units ok rfl valid rfl

omit ok

def inputs (ws : List Word) : Certified.Env n Op :=
  ws.map (fun w => .value (.leaf w))

/-- The caller supplies one concrete value per strict parameter. Only
the representation at that slot must belong to its argument type. -/
def Fits (τ : Parameters n) (ws : List Word) :=
  ws.length = r.scope.inputs.length ∧
  ∀ j x, r.scope.formal j = some x → ∃ w, ws[j]? = some w ∧
    Subtype Included (.base (Image.tag w)) (τ x).1

theorem environment (τ : Parameters n) (ws : List Word) (fit : r.Fits τ ws) :
    Certified.EnvRel (declarations n) (r.context n) (r.valuation τ) (inputs ws) := by
  refine ⟨_,r.related τ,?_⟩
  intro k j b hit c typed
  have slots : r.locals τ = bindings (args (bare r.scope) τ) := by
    simp [locals,lexical,valuation,instantiate,frame,args,assignment,bare,Function.comp_def]
  rw [slots,bindings,List.getElem?_map] at hit
  obtain ⟨d,mem,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [at_variable,bare_formal] at mem
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp mem
  obtain ⟨w,hw,sub⟩ := fit.2 j x hx
  simp only [inputs,List.getElem?_map,hw,Option.map_some,Option.getD_some]
  cases typed with
  | mono bound =>
    apply ArrowPackets.Safe.widen _ bound
    apply ArrowPackets.Member.value
    rw [argument,bare_cap]
    apply ArrowPackets.Member.widen _ sub
    rw [ArrowPackets.Member,ArrowPackets.valid]
    exact ⟨w,rfl,rfl⟩

/-- A finite input mask check suffices even though the machine's
environment relation quantifies over every observation depth. -/
def fits (q : Question) (ws : List Word) :=
  decide (ws.length = r.scope.inputs.length) &&
    (r.scope.inputs.zip ws).all fun (p,w) => containsTag (q.bound p.1) (Image.tag w)

theorem fits_iff (q : Question) (ws : List Word) :
    r.fits q ws ↔ r.Fits (q.arguments (n := n)) ws := by
  rw [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Fits]
  refine and_congr_right fun eq => ?_
  constructor
  · intro all j x mem
    rw [Scope.formal] at mem
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp mem
    have lt := (List.getElem?_eq_some_iff.mp hp).1
    have hj : j < ws.length := eq.symm ▸ lt
    refine ⟨ws[j],List.getElem?_eq_getElem hj,?_⟩
    apply (base_le_output (zero n) (q.bound p.1) _).mpr
    apply (contains_iff ..).mp
    apply all (p,ws[j])
    exact List.mem_iff_getElem?.mpr ⟨j,List.getElem?_zip_eq_some.mpr ⟨hp,List.getElem?_eq_getElem hj⟩⟩
  · rintro all ⟨p,w⟩ hit
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hit
    obtain ⟨hp,hw⟩ := List.getElem?_zip_eq_some.mp hj
    obtain ⟨_,eq,sub⟩ := all j p.1 (by rw [Scope.formal,hp]; rfl)
    cases Option.some.inj (eq.symm.trans hw)
    exact (contains_iff ..).mpr ((base_le_output (zero n) _ _).mp sub)

/-- The same output is compared to the declaration's solution family,
to the typing rules, and to every possible execution at its actual inputs.
Unit patterns constrain the caller independently of uses in the body. -/
structure Published (I : Certified.Output n Op Symbols) : Prop where
  contract : Certified.Contract (declarations n) (r.context n) (r.expression n) (some I)
  instances : ∀ (τ : Parameters n) (c : Computation n), Public c.1 →
    (claims r.trial τ c ↔ Satisfies (unitInputs units) τ ∧
      Certified.Instance (declarations n) (r.valuation τ) I.scheme c)
  typing : ∀ (τ : Parameters n) (c : Computation n), Public c.1 →
    (claims r.trial τ c ↔ Satisfies (unitInputs units) τ ∧
      Certified.Typing (declarations n) (r.context n) (r.expression n) (r.valuation τ)
        (r.locals τ) c)
  safety : ∀ (τ : Parameters n) ws, r.Fits τ ws →
    (∀ p ∈ r.formals, Subtype Included (τ p.1).1 (input τ p.1 p.2)) →
    ∃ start, Certified.run (declarations n) I.code (r.valuation τ) (inputs ws) = some start ∧
      ∀ c : Computation n, Public c.1 →
        Below (r.publicResult.meaning (bare r.scope) τ) c → ∀ depth,
          Certified.Prefix I.code.runtime (api (machine n) (bare r.scope) τ) depth c start

private def top (n : Nat) : Computation n := (.top,fun _ => True)

private theorem universal : Public (top n).1 := fun _ _ _ _ => .top _

private theorem greatest (c : Computation n) : Below c (top n) := ⟨.top _,fun _ _ => trivial⟩

include ok

/-- No success, well-formedness, agreement with an erased term,
implementation typing or machine input relation is assumed. An instance
at bottom inputs suffices to establish that compilation succeeded. -/
theorem certified (caps : maximal r.trial units) :
    ∃ I, r.infer left right cut = some I ∧ r.Published units I := by
  have all := (r.public_iff left right cut units ok).mp caps
  obtain ⟨_,I,built,_⟩ := (all (zero n) (top n) universal).mpr
    ⟨fun _ _ => .bottom _,greatest _⟩
  have result : Certified.Contract (declarations n) (r.context n) (r.expression n) (some I) := by
    rw [← built]
    exact Certified.verified ..
  have instances (τ : Parameters n) (c : Computation n) (pub : Public c.1) :
      claims r.trial τ c ↔ Satisfies (unitInputs units) τ ∧
        Certified.Instance (declarations n) (r.valuation τ) I.scheme c := by
    have h := (all τ c pub).symm
    simpa only [accepted,built,Certified.Accepts,Option.some.injEq,exists_eq_left'] using h
  refine ⟨I,built,result,instances,?_,?_⟩
  · intro τ c pub
    rw [← result.typing _ _ _ valid (r.related τ)]
    simpa only [Certified.Accepts,Option.some.injEq,exists_eq_left'] using instances τ c pub
  · intro τ ws fit legal
    have run (c : Computation n) (pub : Public c.1)
        (le : Below (r.publicResult.meaning (bare r.scope) τ) c) (depth : Nat) :=
      result.safety I (r.valuation τ) c (inputs ws) depth valid rfl
        ((instances τ c pub).mp ⟨legal,le⟩).2 (r.environment τ ws fit)
    obtain ⟨start,launch,_⟩ := run (top n) universal (greatest _) 0
    refine ⟨start,launch,?_⟩
    intro c pub le depth
    obtain ⟨_,eq,prefixOK⟩ := run c pub le depth
    cases Option.some.inj (eq.symm.trans launch)
    exact prefixOK

omit ok

theorem Published.answer {I : Certified.Output n Op Symbols}
    (h : r.Published units I) (q : Question) :
    q.answer r.trial ↔ q.valid r.trial ∧ Satisfies (n := n) (unitInputs units) q.arguments ∧
      Certified.Instance (declarations n) (r.valuation q.arguments) I.scheme q.candidate := by
  rw [q.answer_iff (n := n),h.instances _ _ (public_scalar q.result)]

theorem Published.safe {I : Certified.Output n Op Symbols} (h : r.Published units I)
    (q : Question) (ws : List Word) (accepted : q.answer r.trial) (fit : r.fits q ws) :
    ∃ start, Certified.run (declarations n) I.code (r.valuation q.arguments) (inputs ws) = some start ∧
      ∀ depth, Certified.Prefix I.code.runtime (api (machine n) (bare r.scope) q.arguments)
        depth q.candidate start := by
  obtain ⟨_,legal,le⟩ := (q.answer_iff (n := n) r.trial).mp accepted
  obtain ⟨start,launch,safe⟩ := h.safety q.arguments ws ((r.fits_iff q ws).mp fit) legal
  exact ⟨start,launch,safe _ (public_scalar q.result) le⟩

/-- A computational entry point for checking literal values and
payloads without reducing the scheme inference algorithm in the kernel.
Here the captured slots and dictionary requirements are both empty. -/
def observe (ws : List Word) (extra : Nat) (n : Nat) :=
  let code := Certified.emit (declarations n) (r.expression n) [] []
  let start := Certified.run (declarations n) code (r.valuation (zero n)) (inputs ws)
  start.map (Image.drive code.runtime extra)

theorem observe_eq {I : Certified.Output n Op Symbols}
    (built : r.infer left right cut = some I)
    (σ : DictionaryParameters.Assignment n Op Symbols) (ws : List Word) (extra : Nat) :
    (Certified.run (declarations n) I.code σ (inputs ws)).map (Image.drive I.code.runtime extra) =
      r.observe ws extra n := by
  rw [Certified.planned (declarations n) (r.context n) (r.expression n) left right built]
  rfl

end Reading
end Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay
