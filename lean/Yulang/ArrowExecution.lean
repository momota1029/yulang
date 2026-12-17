import Yulang.ArrowSafety
import Yulang.PacketConstraints

/-!
The same constraint generator and signed core judgment as for packet
calls. Only actual literals are erased to scalar tags. In particular an
operation signature may mention any free computation slot and can contain
an arrow at any depth in either polarity. The runtime takes the actual
argument and reply objects. See `infer_iff`, `sound` and `Typed.progress`.
-/
namespace Yulang.UnifiedInference.ArrowPackets

open Directed (Occurrence Capturable raw)
open OperationalTyping (Boundary)
open InfiniteOperationalCorrespondence (CoreType CoreComp CoreBinding Model rowView)
open InfiniteRowHygiene (Included emptyRow joinRow residualRow)
open RecursiveRows (SetRow algebra)
open OperationPackets (Interface Typing Binding)
open StructuralBase (Subtype)
open Inference (Comp)

variable {n : Nat} {Key Atom : Type} [DecidableEq Key]
    {M : Machine n Key Atom} {σ : Interface n Key Atom}
    {k i : Nat} {c d : CoreComp n Key} {v w : Object n Key Atom}
    {x y : Job n Key Atom} {a b : CoreType n Key} {l r : SetRow n Key}
    {env : List (Job n Key Atom)} {bs : List (CoreBinding n Key)}

def Supplies (M : Machine n Key Atom) (σ : Interface n Key Atom) (k : Nat)
    (bs : List (CoreBinding n Key)) (env : List (Job n Key Atom)) : Prop :=
  ∀ (i : Nat) b, bs[i]? = some b → ∀ c, Binding σ b c → Safe M σ k c (env[i]?.getD .stuck)

theorem Supplies.shorten (h : Supplies M σ k bs env) (le : i ≤ k) :
    Supplies M σ i bs env :=
  fun j b get c typed => (h j b get c typed).shorten le

theorem Supplies.cons (h : Supplies M σ k bs env) {head : CoreBinding n Key}
    (ok : ∀ t, Binding σ head t → Safe M σ k t x) :
    Supplies M σ k (head :: bs) (x :: env) := by
  intro i b hit t typed
  cases i with
  | zero => cases hit; exact ok t typed
  | succ i => exact h i b hit t typed

theorem Supplies.mono (h : Supplies M σ k bs env) (ok : Safe M σ k c x) :
    Supplies M σ k (.mono c :: bs) (x :: env) := by
  apply h.cons
  intro d typed
  cases typed with | mono sub => exact ok.widen sub

theorem Supplies.add (h : Supplies M σ k bs env) (ok : Member M σ k a v) :
    Supplies M σ k (.mono (a,emptyRow) :: bs) (.value v :: env) :=
  h.mono (Member.value ok)

theorem Member.field (h : Member M σ k a v) (hit : a.lookup i = some b) :
    ∃ w, v.lookup i = some w ∧ Member M σ k b w := by
  cases a with
  | record => rw [Member,valid] at h; exact h.2 i b hit
  | _ => contradiction

theorem Member.record (x : Member M σ k a v) (tail : Member M σ k b w) (i : Nat) :
    Member M σ k (.record i a b) (.record i v w) := by
  rw [Member,valid]
  refine ⟨trivial, fun label t hit => ?_⟩
  rw [StructuralBase.Ty.lookup] at hit
  split at hit
  · rename_i eq
    cases hit
    exact ⟨v,by simp [Object.lookup,eq],x⟩
  · rename_i ne
    obtain ⟨u,get,ok⟩ := tail.field hit
    exact ⟨u,by simp [Object.lookup,ne,get],ok⟩

private theorem Safe.apply {ef : SetRow n Key} (fn : Safe M σ k (.arrow a l b r, ef) x)
    (arg : Safe M σ k (a,l) y) :
    Safe M σ k (b,joinRow ef r) (.chain x (.apply y)) := by
  refine fn.bind (fun _ _ _ => rfl) (fun _ => Or.inl) ?_
  intro i hi f hf
  rw [Member,valid] at hf
  have callSafe := hf.2 i (by omega) y (arg.shorten (by omega))
  exact Safe.widen callSafe ⟨.refl _, fun _ => Or.inr⟩

private theorem Safe.boundary (body : Safe M σ k c x) (bd : Boundary n Key) :
    Safe M σ k (c.1, RowInference.Boundary.row (algebra n Key) bd c.2)
      (.chain x (.boundary bd)) := by
  apply body.frame
  · intro i _ v hv
    exact Member.value (hv.shorten (by omega))
  · intro i _ m payload stack mem _ _ send
    cases bd <;> exact send _ rfl ⟨m,mem,rfl⟩

private theorem Safe.handle {key : Key} {ret arm : Term n Key Atom}
    {input returned operated : CoreComp n Key}
    (action : Safe M σ k input x)
    (back : ∀ i < k, ∀ v, Member M σ i input.1 v →
      Safe M σ i returned (.eval ret (.value v :: env)))
    (caught : ∀ i < k, ∀ v s, Member M σ i (σ.input key) v →
      Member M σ i (.arrow (σ.output key) emptyRow input.1 input.2) (.resume s) →
      Safe M σ i operated (.eval arm (.value v :: .value (.resume s) :: env))) :
    Safe M σ k (.union returned.1 operated.1,
      joinRow (residualRow [key] input.2) (joinRow returned.2 operated.2))
      (.chain x (.handle key ret arm env)) := by
  apply action.frame
  · intro i hi v hv
    exact (back i hi v (hv.shorten (by omega))).widen
      ⟨.unionLeft _ _, fun _ h => .inr (.inl h)⟩
  · intro i hi m payload stack mem packet rest send
    rw [route]
    split
    · rename_i hit
      have eq := List.mem_singleton.mp hit.1
      have resume := rest.resume
      rw [eq] at packet resume
      exact (caught i hi payload stack packet resume).widen
        ⟨.unionRight _ _, fun _ h => .inr (.inr h)⟩
    · rename_i miss
      exact send m rfl (.inl ⟨mem,miss⟩)

/-- All uses of the pure binding see the very same evaluated object.
Follow the deterministic steps of one pure instance, carrying the
judgments at every other instance along that path. -/
theorem share {P : CoreType n Key → Prop} {fr : Frame n Key Atom}
    (one : P a) (all : ∀ t, P t → Safe M σ k (t,emptyRow) x)
    (finish : ∀ i < k, ∀ v, (∀ t, P t → Member M σ i t v) → Safe M σ i c (accept M fr v)) :
    Safe M σ k c (.chain x fr) := by
  induction k generalizing x with
  | zero => exact zero
  | succ k ih =>
    cases head : next M x with
    | error => exact (noError (all a one) head).elim
    | abort msg =>
      exact (aborted (msg := msg) (by rw [next,head,push])).mpr ((aborted head).mp (all a one))
    | request m d stack => exact False.elim ((request head).mp (all a one)).1
    | step y =>
      rw [step (y := .chain y fr) (by rw [next,head,push])]
      exact ih (fun t ht => (step head).mp (all t ht)) (fun i hi => finish i (by omega))
    | done v =>
      rw [step (y := accept M fr v) (by rw [next,head,push])]
      exact finish k (by omega) v fun t ht => ((done head).mp (all t ht)).shorten (by omega)

private theorem up (sub : Comp.le (Model n Key) c d) (ok : Safe M σ k c x) :
    Safe M σ k d x := ok.widen sub

private theorem enterSafe {e : Term n Key Atom} (body : Safe M σ k c (enter env e)) :
    Safe M σ (k+1) c (.eval e env) := (step rfl).mpr body

/-- The fundamental lemma is by induction on source syntax, not on a
particular typing derivation. A generalizable let must preserve every
typing of its bound expression simultaneously. -/
theorem term (e : Term n Key Atom) (typed : Typing σ bs (e.erase M.tag) c)
    (envOk : Supplies M σ k bs env) : Safe M σ k c (.eval e env) := by
  induction e generalizing k c bs env
  all_goals
    cases k
    · exact zero
    rename_i k
    apply enterSafe
    rw [Term.erase] at typed
    rw [enter]
    have now := envOk.shorten (Nat.le_succ k)
    clear envOk
  case var i =>
    cases typed with | var found instanceAt => exact now i _ found c instanceAt
  case lit a =>
    cases typed with
    | lit le =>
      apply up le
      apply Member.value
      erw [Member,valid]
      exact ⟨a,rfl,rfl⟩
  case lam body ih =>
    cases typed with
    | lam ok le =>
      apply up le
      apply Member.value
      erw [Member,valid]
      exact ⟨trivial,fun i hi _ arg => ih ok ((now.shorten (by omega)).mono arg)⟩
  case app f x ihf ihx =>
    cases typed with
    | app fn arg le => exact up le ((ihf fn now).apply (ihx arg now))
  case letE rhs body ihx ihb =>
    cases typed with
    | letComputed x body le =>
      apply up le
      refine (ihx x now).bind (fun _ _ _ => rfl) (fun _ => Or.inl) ?_
      intro i hi v ok
      exact (ihb body ((now.shorten (by omega)).add (ok.shorten (by omega)))).widen
        ⟨.refl _, fun _ => Or.inr⟩
    | letValue _ one rest =>
      apply share (P := fun t => Typing σ _ (rhs.erase M.tag) (t,emptyRow))
        one (fun _ proof => ihx proof now)
      intro i hi v all
      apply ihb rest
      apply (now.shorten (by omega)).cons
      intro d allowed
      cases allowed with
      | poly ok _ => exact Member.value (all _ ok)
  case branch cond yes no ihc ihy ihn =>
    cases typed with
    | branch guard left right le =>
      apply up le
      refine (ihc guard now).bind (fun _ _ _ => rfl) (fun _ => Or.inl) ?_
      intro i hi v ok
      erw [Member,valid] at ok
      obtain ⟨d,rfl,_⟩ := ok
      rw [accept]
      split
      · exact (ihy left (now.shorten (by omega))).widen
          ⟨.unionLeft _ _, fun _ h => .inr (.inl h)⟩
      · exact (ihn right (now.shorten (by omega))).widen
          ⟨.unionRight _ _, fun _ h => .inr (.inr h)⟩
  case pair left right ihx ihy =>
    cases typed with
    | pair x y le =>
      apply up le
      refine (ihx x now).bind (fun _ _ _ => rfl) (fun _ => Or.inl) ?_
      intro i hi v first
      rw [accept]
      refine (ihy y (now.shorten (by omega))).bind (fun _ _ _ => rfl) (fun _ => Or.inr) ?_
      intro j hj w second
      apply Member.value
      erw [Member,valid]
      exact ⟨v,w,rfl,first.shorten (by omega),second.shorten (by omega)⟩
  case fst p ih =>
    cases typed with
    | fst pair le =>
      apply up le
      refine (ih pair now).bind (fun _ _ _ => rfl) (fun _ => id) ?_
      intro i hi v ok
      erw [Member,valid] at ok
      obtain ⟨_,_,rfl,left,_⟩ := ok
      exact Member.value (Member.shorten left (by omega))
  case snd p ih =>
    cases typed with
    | snd pair le =>
      apply up le
      refine (ih pair now).bind (fun _ _ _ => rfl) (fun _ => id) ?_
      intro i hi v ok
      erw [Member,valid] at ok
      obtain ⟨_,_,rfl,_,right⟩ := ok
      exact Member.value (Member.shorten right (by omega))
  case emptyRecord =>
    cases typed with
    | emptyRecord le =>
      apply up le
      apply Member.value
      erw [Member,valid]; trivial
  case record label x tail ihx iht =>
    cases typed with
    | record x tail _ le =>
      apply up le
      refine (ihx x now).bind (fun _ _ _ => rfl) (fun _ => Or.inl) ?_
      intro i hi v first
      rw [accept]
      refine (iht tail (now.shorten (by omega))).bind (fun _ _ _ => rfl) (fun _ => Or.inr) ?_
      intro j hj w second
      exact Member.value ((first.shorten (by omega)).record (second.shorten (by omega)) label)
  case field label x ih =>
    cases typed with
    | field obj le =>
      apply up le
      refine (ih obj now).bind (fun _ _ _ => rfl) (fun _ => id) ?_
      intro i hi v ok
      rename_i a er
      obtain ⟨w,get,hw⟩ := ok.field (b := a) (i := label) (by erw [StructuralBase.Ty.lookup, ite_eq_left rfl])
      rw [accept,get]
      exact Member.value (hw.shorten (by omega))
  case variant label x ih =>
    cases typed with
    | variant payload le =>
      apply up le
      refine (ih payload now).bind (fun _ _ _ => rfl) (fun _ => id) ?_
      intro i hi v ok
      rw [accept]
      apply Member.value
      erw [Member,valid]
      exact ⟨v,rfl,ok.shorten (by omega)⟩
  case request key x ih =>
    cases typed with
    | request payload sub bound =>
      refine (ih payload now).bind (fun _ _ _ => rfl) (fun m h => bound m (.inl h)) ?_
      intro i hi v ok
      exact emit (key := key) (ok.shorten (by omega)) (bound _ (.inr (.inl rfl))) sub
  case boundary bd x ih =>
    cases typed with
    | boundary action sub bound =>
      exact ((ih action now).boundary bd).widen ⟨sub,bound⟩
  case handler key action ret arm iha ihr iho =>
    cases typed with
    | handler action ret arm sub bound =>
      apply up (c := (.union _ _, joinRow (residualRow [key] _) (joinRow _ _))) ⟨sub,bound⟩
      apply (iha action now).handle
      · intro i hi v ok
        exact ihr ret ((now.shorten (by omega)).add ok)
      · intro i hi v stack packet resume
        exact iho arm (((now.shorten (by omega)).add resume).add packet)

variable {α : Type} (M : Machine n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (ctx : RecursiveEffects.SchemeEnv Key (Fin n) α)

def infer (e : Term n Key Atom) : RecursiveEffects.Scheme Key (Fin n) α :=
  Projection.propagate (RecursiveEffects.principal p.terms ctx (e.erase M.tag))

theorem infer_iff (e : Term n Key Atom) (ρ : α → CoreComp n Key)
    (related : OperationPackets.Related (p.eval ρ) ρ ctx bs) (c : CoreComp n Key) :
    Instance (infer M p ctx e) ρ c ↔ Typing (p.eval ρ) bs (e.erase M.tag) c := by
  unfold Instance infer
  exact (Projection.propagate_exact _ _).trans
    (RecursiveEffects.principal_exact _ _ _ _ _ _ _ _ related (fun _ => rfl) _)

/-- Every outer binding supplies all its declared instances. The
operation protocol contributes types only. Literal tags come from the
machine, and internal and external replies need no packet encoding. -/
def EnvRel (ρ : α → CoreComp n Key) (env : List (Job n Key Atom)) :=
  ∃ bs, OperationPackets.Related (p.eval ρ) ρ ctx bs ∧ ∀ k, Supplies M (p.eval ρ) k bs env

theorem sound (e : Term n Key Atom) (ρ : α → CoreComp n Key) (c : CoreComp n Key)
    (typed : Instance (infer M p ctx e) ρ c)
    (supplied : EnvRel M p ctx ρ env) :
    Typed M (p.eval ρ) c (.eval e env) := by
  obtain ⟨bs, related, inputs⟩ := supplied
  exact fun k => term e ((infer_iff M p ctx e ρ related c).mp typed) (inputs k)

end Yulang.UnifiedInference.ArrowPackets
