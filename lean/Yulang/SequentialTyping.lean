import Yulang.SequentialAdequacy
import Yulang.ObservationLimit
import Yulang.RecursiveJudgment

/-!
# Machine adequacy with a typed interface

The packet decoder is partial outside its advertised domain. Unlike an
arbitrary shape-correct context, a typed caller cannot force that case.
This relation checks each response at the protocol boundary and each
function argument at the domain of its arrow. It carries an actual path
to every cut, including cuts inside higher-order arguments.
-/
namespace Yulang.UnifiedInference.SequentialExecution.TypedRun

open Directed OperationalTyping
open RecursiveExecution (Code)
open PartialEvaluation (Val Result thenDo continueWith stop done)
open InfiniteOperationalCorrespondence (CoreType CoreComp CoreBinding Model rowView)
open InfiniteRowHygiene (Included emptyRow joinRow residualRow)
open OperationPackets (Interface Protocol Fits erase)
open RecursiveRows (SetRow algebra)

variable {n : Nat} {Key Atom : Type} [DecidableEq Key] {Γ : List Shape}
  {a b s : Shape} {k : Nat}

inductive Tracks (k : Nat) (σ : Interface n Key Atom) (row : SetRow n Key)
    (p : Object n Key Atom s → Val n Key Atom s → Prop) :
    Job n Key Atom s → Result n Key Atom s → Prop
  | cut : Steps k j x → next x = .step (.unfoldAt k) y → Tracks k σ row p j stop
  | value : Steps k j x → next x = .finished v → p v w → Tracks k σ row p j (done w)
  | request {f : Atom → Job n Key Atom s} {g : Atom → Result n Key Atom s} :
      Steps k j x → next x = .request m d f → row m →
      Fits (σ.input m.key) (σ.describe d) →
      (∀ z, Fits (σ.output m.key) (σ.describe z) → Tracks k σ row p (f z) (g z)) →
      Tracks k σ row p j (.request m d g)

variable {σ : Interface n Key Atom} {l r : SetRow n Key} {j x y : Job n Key Atom s}
  {p q : Object n Key Atom s → Val n Key Atom s → Prop}
  {u : Object n Key Atom b → Val n Key Atom b → Prop} {t : Result n Key Atom s}

theorem Tracks.mono (h : Tracks k σ l p j t) (rows : Included l r)
    (vals : ∀ v w, p v w → q v w) : Tracks k σ r q j t := by
  induction h with
  | cut path atEnd => exact .cut path atEnd
  | value path atEnd rel => exact .value path atEnd (vals _ _ rel)
  | request path req member packet _ ih => exact .request path req (rows _ member) packet ih

theorem Tracks.prepend (front : Steps k j x) (h : Tracks k σ l p x t) :
    Tracks k σ l p j t := by
  cases h with
  | cut path step => exact .cut (front.append path) step
  | value path result rel => exact .value (front.append path) result rel
  | request path req m ok rest => exact .request (front.append path) req m ok rest

theorem Tracks.ordinary (step : next j = .step .ordinary x) (h : Tracks k σ l p x t) :
    Tracks k σ l p j t :=
  h.prepend (.step step (Nat.zero_le _) .here)

theorem Tracks.returned {v : Object n Key Atom s} {w : Val n Key Atom s} (rel : p v w) :
    Tracks k σ l p (.value v) (done w) := .value .here rfl rel

theorem Tracks.bind (h : Tracks k σ l p j t) (fr : Frame n Key Atom s b)
    (g : Val n Key Atom s → Result n Key Atom b)
    (ret : ∀ v w, p v w → Tracks k σ r u (accept fr v) (g w))
    (fwd : ∀ m d f, route m d f fr = .ask m d (fun z => .chain (f z) fr)) :
    Tracks k σ (joinRow l r) u (.chain j fr) (thenDo t g) := by
  induction h with
  | cut path stop => exact .cut (path.chain fr) (by rw [next, stop, push])
  | value path endAt rel =>
    exact ((ret _ _ rel).prepend (path.accept endAt fr)).mono (fun _ => Or.inr) (fun _ _ => id)
  | request path req m ok _ ih =>
    have seen := path.route req fr
    rw [fwd] at seen
    exact .request seen rfl (.inl m) ok ih

theorem Tracks.boundary (h : Tracks k σ l p j t) (bd : Boundary n Key) :
    Tracks k σ (RowInference.Boundary.row (algebra n Key) bd l) p
      (.chain j (.boundary bd)) (t.mapRequests bd.transform) := by
  induction h with
  | cut path stop => exact .cut (path.chain _) (by rw [next, stop, push])
  | value path endAt rel => exact .value (path.accept endAt _) rfl rel
  | request path req m ok _ ih =>
    cases bd <;> exact .request (path.route req _) rfl ⟨_,m,rfl⟩ ok ih

theorem Tracks.handle {o : SetRow n Key} (h : Tracks k σ l p j t) (key : Key)
    (ret : Expr n Key Atom (s :: Γ) b)
    (arm : Expr n Key Atom (.atom :: .arrow .atom s :: Γ) b)
    (env : Store n Key Atom Γ)
    (back : Val n Key Atom s → Result n Key Atom b)
    (op : Occurrence n Key → Atom → (Atom → Result n Key Atom s) → Result n Key Atom b)
    (onRet : ∀ v w, p v w → Tracks k σ r u (.eval ret (extend (.value v) env)) (back w))
    (onOp : ∀ m d f g, Capturable [key] m → Fits (σ.input m.key) (σ.describe d) →
      (∀ z, Fits (σ.output m.key) (σ.describe z) → Tracks k σ l p (f z) (g z)) →
      Tracks k σ o u (.eval arm (extend (.value (.atom d)) (extend (.value (.resume f)) env)))
        (op m d g)) :
    Tracks k σ (joinRow (residualRow [key] l) (joinRow r o)) u
      (.chain j (.handle key ret arm env)) (Computation.shallowHandle [key] (continueWith back) op t) := by
  induction h with
  | cut path stop => exact .cut (path.chain _) (by rw [next, stop, push])
  | value path endAt rel =>
    exact ((onRet _ _ rel).prepend (path.accept endAt (.handle key ret arm env))).mono
      (fun _ mem => .inr (.inl mem)) (fun _ _ => id)
  | request path req mem ok rest ih =>
    have seen := path.route req (.handle key ret arm env)
    rw [route] at seen
    rw [Computation.shallowHandle]
    split
    · rename_i capture
      rw [ite_eq_left capture] at seen
      exact ((onOp _ _ _ _ capture ok rest).prepend seen).mono
        (fun _ m => .inr (.inr m)) (fun _ _ => id)
    · rename_i pass
      rw [ite_eq_right pass] at seen
      exact .request seen rfl (.inl ⟨mem, pass⟩) ok ih

/-- In particular, forgetting a type to top still retains all the
public data of a returned product. -/
def Same (v : Object n Key Atom s) (w : Val n Key Atom s) : Prop :=
  RecursiveExecution.Limit.read s (read 0 v) = RecursiveExecution.Limit.read s w

def Related (k : Nat) (σ : Interface n Key Atom) :
    CoreType n Key → (s : Shape) → Object n Key Atom s → Val n Key Atom s → Prop
  | t, .atom, .atom x, y => x = y ∧ Fits t (σ.describe y)
  | .top, _, v, w => Same v w
  | .union a b, s, v, w => Related k σ a s v w ∨ Related k σ b s v w
  | .inter a b, s, v, w => Related k σ a s v w ∧ Related k σ b s v w
  | .pair a b, .pair i j, .pair v w, x => Related k σ a i v x.1 ∧ Related k σ b j w x.2
  | .arrow a l b r, .arrow i j, f, g =>
    ∀ x t, Tracks k σ l (Related k σ a i) x t →
      Tracks k σ r (Related k σ b j) (call f x) (g t)
  | _, _, _, _ => False

abbrev Executes (k : Nat) (σ : Interface n Key Atom) (c : CoreComp n Key) (j : Job n Key Atom s)
    (t : Result n Key Atom s) := Tracks k σ c.2 (Related k σ c.1 s) j t

theorem atom_iff {ty : CoreType n Key} {v w : Atom} :
    Related k σ ty .atom (.atom v) w ↔ v = w ∧ Fits ty (σ.describe w) := by
  cases ty <;> rfl

theorem Related.same {ty : CoreType n Key} {v : Object n Key Atom s} {w : Val n Key Atom s}
    (h : Related k σ ty s v w) : Same v w := by
  induction ty generalizing s
  all_goals cases s
  all_goals try exact h
  all_goals try cases v <;> exact h.1
  all_goals try rfl
  all_goals try exact h.elim
  case union.pair left right _ _ => exact Or.elim h left right
  case inter.pair left _ _ _ => exact left h.1
  case pair.pair left right _ _ =>
    cases v
    exact Prod.ext (left h.1) (right h.2)

theorem related_mono {x y : CoreType n Key} (le : StructuralBase.Subtype Included x y)
    (s : Shape) (v : Object n Key Atom s) (w : Val n Key Atom s)
    (ok : Related k σ x s v w) : Related k σ y s v w := by
  induction le generalizing s with
  | refl => exact ok
  | trans _ _ first second => exact second s v w (first s v w ok)
  | bottom =>
    cases s with
    | atom =>
      cases v
      exact False.elim (by cases (atom_iff.mp ok).2)
    | _ => exact False.elim ok
  | variant sub _ =>
    cases s with
    | atom =>
      cases v
      exact atom_iff.mpr ⟨ok.1, Fits.mono (.variant sub) ok.2⟩
    | _ => exact False.elim ok
  | top =>
    cases s with
    | atom =>
      cases v
      exact atom_iff.mpr ⟨(atom_iff.mp ok).1, .top⟩
    | _ => exact ok.same
  | unionLeft =>
    cases s with
    | atom =>
      cases v
      exact atom_iff.mpr ⟨(atom_iff.mp ok).1, .unionL (atom_iff.mp ok).2⟩
    | _ => exact Or.inl ok
  | unionRight =>
    cases s with
    | atom =>
      cases v
      exact atom_iff.mpr ⟨(atom_iff.mp ok).1, .unionR (atom_iff.mp ok).2⟩
    | _ => exact Or.inr ok
  | unionElim e f left right =>
    cases s with
    | atom =>
      cases v
      exact atom_iff.mpr ⟨ok.1, Fits.mono (.unionElim e f) ok.2⟩
    | _ => exact Or.elim ok (left _ v w) (right _ v w)
  | interLeft =>
    cases s with
    | atom =>
      cases v
      exact atom_iff.mpr ⟨ok.1, Fits.mono (.interLeft _ _) ok.2⟩
    | _ => exact ok.1
  | interRight =>
    cases s with
    | atom =>
      cases v
      exact atom_iff.mpr ⟨ok.1, Fits.mono (.interRight _ _) ok.2⟩
    | _ => exact ok.2
  | interIntro e f left right =>
    cases s with
    | atom =>
      cases v
      exact atom_iff.mpr ⟨(atom_iff.mp ok).1, Fits.mono (.interIntro e f) (atom_iff.mp ok).2⟩
    | _ => exact ⟨left _ v w ok, right _ v w ok⟩
  | pair e f left right =>
    cases s with
    | atom =>
      cases v
      exact atom_iff.mpr ⟨ok.1, Fits.mono (.pair e f) ok.2⟩
    | pair =>
      cases v
      exact ⟨left _ _ _ ok.1, right _ _ _ ok.2⟩
    | arrow => exact False.elim ok
  | arrow _ li _ lo i o =>
    cases s with
    | arrow =>
      intro arg ans valid
      exact (ok arg ans (valid.mono li (i _))).mono lo (o _)
    | atom =>
      cases v
      exact False.elim (by cases ok.2)
    | pair => exact False.elim ok
  | record src dst f e _ =>
    cases s with
    | atom =>
      cases v
      exact atom_iff.mpr ⟨(atom_iff.mp ok).1, Fits.mono (.record src dst f e) (atom_iff.mp ok).2⟩
    | _ => cases src <;> exact False.elim ok

theorem weaken {c d : CoreComp n Key}
    (le : Inference.Comp.le (Model n Key) c d) (h : Executes k σ c j t) : Executes k σ d j t :=
  h.mono le.2 (related_mono le.1 s)

theorem Tracks.after_step {label : Label} (h : Tracks k σ l p j t)
    (step : next j = .step label x) (ok : label.required ≤ k) : Tracks k σ l p x t := by
  cases h with
  | cut path last =>
    cases path with
    | here =>
      rw [step] at last
      cases last
      exact False.elim (Nat.not_succ_le_self _ ok)
    | step fst _ rest => rw [step] at fst; cases fst; exact .cut rest last
  | value path last rel =>
    cases path with
    | here => rw [step] at last; contradiction
    | step fst _ rest => rw [step] at fst; cases fst; exact .value rest last rel
  | request path last mem ok resp =>
    cases path with
    | here => rw [step] at last; contradiction
    | step fst _ rest => rw [step] at fst; cases fst; exact .request rest last mem ok resp

theorem Tracks.after (h : Tracks k σ l p j t) (path : Steps k j x) : Tracks k σ l p x t := by
  induction path with
  | here => exact h
  | step step ok _ ih => exact ih (h.after_step step ok)

def Returned (k : Nat) (j : Job n Key Atom s) (t : Result n Key Atom s)
    (v : Object n Key Atom s) (w : Val n Key Atom s) :=
  t = done w ∧ ∃ x, Steps k j x ∧ next x = .finished v

theorem Returned.atType {v : Object n Key Atom s} {w : Val n Key Atom s}
    (ret : Returned k j t v w) (h : Tracks k σ l p j t) : p v w := by
  obtain ⟨rfl, x, steps, endAt⟩ := ret
  cases h.after steps with
  | value path last rel =>
    cases path with
    | here => rw [endAt] at last; cases last; exact rel
    | step fst => rw [endAt] at fst; contradiction

/-- A computation shared at several instantiations runs once. Use the
same actual object and denotational value at all of those types. -/
theorem Tracks.share (h : Tracks k σ emptyRow p j t) (fr : Frame n Key Atom s b)
    (g : Val n Key Atom s → Result n Key Atom b)
    (ret : ∀ v w, Returned k j t v w → Tracks k σ r u (accept fr v) (g w)) :
    Tracks k σ r u (.chain j fr) (thenDo t g) := by
  cases h with
  | cut path stop => exact .cut (path.chain fr) (by rw [next, stop, push])
  | value path endAt rel =>
    exact (ret _ _ ⟨rfl, _, path, endAt⟩).prepend (path.accept endAt fr)
  | request _ _ mem => exact False.elim mem

def Supplies (k : Nat) (σ : Interface n Key Atom) (bs : List (CoreBinding n Key))
    (env : Store n Key Atom Γ) (ρ : Env (Result n Key Atom) Γ) :=
  ∀ {s} (i : Var Γ s) c, RecursiveEffects.BindingLookup (Model n Key) (rowView n Key) σ.ops
    bs (OperationalCorrespondence.varIndex i) c → Executes k σ c (env i) (ρ i)

variable {env : Store n Key Atom Γ} {ρ : Env (Result n Key Atom) Γ}
  {bs : List (CoreBinding n Key)}

theorem Supplies.cons (h : Supplies k σ bs env ρ) (binding : CoreBinding n Key)
    (j : Job n Key Atom s) (t : Result n Key Atom s)
    (first : ∀ c, OperationPackets.Binding σ binding c → Executes k σ c j t) :
    Supplies k σ (binding :: bs) (extend j env) (Env.cons t ρ) := by
  rintro _ i c ⟨selected, found, typed⟩
  cases i with
  | here =>
    simp only [OperationalCorrespondence.varIndex, List.getElem?_cons_zero] at found
    cases Option.some.inj found
    exact first c typed
  | there i => exact h i c ⟨_, found, typed⟩

theorem Supplies.mono (h : Supplies k σ bs env ρ) (c : CoreComp n Key)
    (first : Executes k σ c j t) :
    Supplies k σ (.mono c :: bs) (extend j env) (Env.cons t ρ) := by
  apply h.cons
  intro d valid
  cases valid with
  | mono le => exact weaken le first

theorem sequence {c d : CoreComp n Key} (h : Executes k σ c j t)
    (fr : Frame n Key Atom s b) (g : Val n Key Atom s → Result n Key Atom b)
    (ret : ∀ v w, Related k σ c.1 s v w → Executes k σ d (accept fr v) (g w))
    (fwd : ∀ m d f, route m d f fr = .ask m d (fun z => .chain (f z) fr)) :
    Executes k σ (d.1, joinRow c.2 d.2) (.chain j fr) (thenDo t g) :=
  h.bind fr g ret fwd

theorem sequence_pure {c : CoreComp n Key} {ty : CoreType n Key}
    (h : Executes k σ c j t)
    (fr : Frame n Key Atom s b) (g : Val n Key Atom s → Result n Key Atom b)
    (ret : ∀ v w, Related k σ c.1 s v w → Executes k σ (ty,emptyRow) (accept fr v) (g w))
    (fwd : ∀ m d f, route m d f fr = .ask m d (fun z => .chain (f z) fr)) :
    Executes k σ (ty, c.2) (.chain j fr) (thenDo t g) := by
  simpa only [InfiniteOperationalCorrespondence.join_empty] using
    (sequence (d := (ty,emptyRow)) h fr g ret fwd)

theorem shared {e : Expr n Key Atom Γ s} {ty : CoreType n Key} {d : CoreComp n Key}
    (fr : Frame n Key Atom s b) (g : Val n Key Atom s → Result n Key Atom b)
    (typed : ∀ c, OperationPackets.Typing σ bs (erase σ.describe e) c →
      Executes k σ c (.eval e env) (PartialEvaluation.run ρ e))
    (h : Supplies k σ bs env ρ) (one : OperationPackets.Typing σ bs (erase σ.describe e) (ty, emptyRow))
    (rest : ∀ v w, Supplies k σ (.poly (erase σ.describe e) bs :: bs)
      (extend (s := s) (.value v) env) (Env.cons (s := s) (done w) ρ) →
      Executes k σ d (accept fr v) (g w)) :
    Executes k σ d (.chain (.eval e env) fr) (thenDo (PartialEvaluation.run ρ e) g) := by
  apply (typed _ one).share
  intro v w result
  apply rest
  apply h.cons
  intro c allowed
  cases allowed with
  | poly inst _ => exact .returned (result.atType (typed (c.1, emptyRow) inst))

theorem term (e : Expr n Key Atom Γ s) :
    ∀ {bs : List (CoreBinding n Key)} {c : CoreComp n Key}
      {env : Store n Key Atom Γ} {ρ : Env (Result n Key Atom) Γ},
    OperationPackets.Typing σ bs (erase σ.describe e) c → Supplies k σ bs env ρ →
      Executes k σ c (.eval e env) (PartialEvaluation.run ρ e) := by
  induction e <;> intro bs c env ρ typed h
  all_goals rw [PartialEvaluation.run]
  all_goals refine Tracks.ordinary (by rw [next]) ?_
  all_goals rw [enter]
  case var i =>
    cases typed with
    | var lookup ok => exact h i c ⟨_, lookup, ok⟩
  case lit v => exact .returned (atom_iff.mpr ⟨rfl, OperationPackets.literal (σ.describe v) typed⟩)
  case lam input body ih =>
    cases typed with
    | lam bodyOk sub =>
      apply weaken sub
      apply Tracks.returned
      intro j t ok
      exact ih bodyOk (h.mono _ ok)
  case app f x ihf ihx =>
    cases typed with
    | app fOk xOk sub =>
      apply weaken sub
      apply sequence (ihf fOk h)
      · intro v w rel
        exact rel _ _ (ihx xOk h)
      · intros; rfl
  case pair l r ihl ihr =>
    cases typed with
    | pair left right sub =>
      rename_i lc rc
      apply weaken sub
      apply sequence (d := (.pair lc.1 rc.1, rc.2)) (ihl left h)
      · intro v w rel
        apply sequence_pure (ihr right h)
        · intro x y same
          exact .returned ⟨rel, same⟩
        · intros; rfl
      · intros; rfl
  case fst pair ih =>
    cases typed with
    | fst pairOk sub =>
      apply weaken sub
      apply sequence_pure (ih pairOk h)
      · intro v w rel
        cases v
        exact .returned rel.1
      · intros; rfl
  case snd pair ih =>
    cases typed with
    | snd pairOk sub =>
      apply weaken sub
      apply sequence_pure (ih pairOk h)
      · intro v w rel
        cases v
        exact .returned rel.2
      · intros; rfl
  case letE x body ihx ihb =>
    cases typed with
    | letComputed xOk bodyOk sub =>
      rename_i ca cb
      apply weaken sub
      apply sequence (d := cb) (ihx xOk h)
      · intro v w rel
        exact ihb bodyOk (h.mono (ca.1, emptyRow) (.returned rel))
      · intros; rfl
    | letValue _ xOk bodyOk =>
      apply shared _ _ (fun _ t => ihx t h) h xOk
      exact fun _ _ hs => ihb bodyOk hs
  case request key x ih =>
    cases typed with
    | request payload sub bound =>
      rename_i row
      apply weaken (c := (σ.output key, joinRow row ((algebra n Key).head key))) ⟨sub, ?_⟩
      · apply sequence (d := (σ.output key, (algebra n Key).head key)) (ih payload h)
        · intro v w rel
          cases v with
          | atom d =>
            obtain ⟨rfl, packet⟩ := atom_iff.mp rel
            exact .request .here rfl rfl packet (fun _ ok => .returned (atom_iff.mpr ⟨rfl, ok⟩))
        · intros; rfl
      · intro mark m
        exact bound mark (m.elim Or.inl (fun hit => Or.inr (Or.inl hit)))
  case boundary bd body ih =>
    cases typed with
    | boundary bodyOk sub bound =>
      rename_i input
      apply weaken (c := (input.1, RowInference.Boundary.row (algebra n Key) bd input.2)) ⟨sub, ?_⟩
      · exact (ih bodyOk h).boundary bd
      · cases bd <;> exact bound
  case handler key target x ret arm ihx ihr iho =>
    cases typed with
    | handler actionOk retOk armOk sub bound =>
      rename_i input r o
      apply weaken (c := (.union r.1 o.1,
        joinRow (residualRow [key] input.2) (joinRow r.2 o.2))) ⟨sub, bound⟩
      apply (ihx actionOk h).handle
      · intro v w rel
        exact (ihr retOk (h.mono (input.1, emptyRow) (.returned rel))).mono
          (fun _ => id) (related_mono (.unionLeft _ _) _)
      · intro mark payload f g hit packet good
        have eq : mark.key = key := List.mem_singleton.mp hit.1
        rw [eq] at packet good
        have res : Related k σ (.arrow (σ.output key) emptyRow input.1 input.2)
            (.arrow .atom _) (.resume f) (fun arg => thenDo arg g) := by
          intro j t arg
          apply arg.share (.resume f)
          intro v w ret
          cases v with
          | atom d =>
            obtain ⟨rfl, valid⟩ := atom_iff.mp (ret.atType arg)
            exact good _ valid
        exact (iho armOk (Supplies.mono (s := .atom)
          (h.mono (_,emptyRow) (.returned res)) (σ.input key, emptyRow)
          (.returned (atom_iff.mpr ⟨rfl,packet⟩)))).mono
          (fun _ => id) (related_mono (.unionRight _ _) _)
  case widen _ _ ih => exact ih typed h

theorem block (block : Block n Key Atom Γ s) {c : CoreComp n Key}
    (typed : OperationPackets.BlockTyping σ block bs c) (h : Supplies k σ bs env ρ) :
    Executes k σ c (.eval (code block) env) (PartialEvaluation.run ρ (code block)) := by
  induction block generalizing bs c with
  | last e => exact term e typed h
  | bind stages rhs body ih =>
    rw [code, PartialEvaluation.run]
    refine Tracks.ordinary (by rw [next]) ?_
    rw [enter]
    rw [OperationPackets.BlockTyping] at typed
    split at typed
    · obtain ⟨⟨_, one⟩, rest⟩ := typed
      apply shared _ _ (fun _ t => term rhs t h) h one
      exact fun _ _ hs => ih rest hs
    · obtain ⟨ca, cb, first, rest, sub⟩ := typed
      apply weaken sub
      apply sequence (d := cb) (term rhs first h)
      · intro v w rel
        exact ih rest (h.mono (ca.1, emptyRow) (.returned rel))
      · intros; rfl

section Recursive
open RecursiveExecution (Stage Ctx partUsing inferUsing pureType unroll)
open RecursiveJudgment (Component Family Typing)
open FieldInference (Layout shapes)
variable {α : Type} {stage : Stage n Key Atom} {depth : Nat}
  {δ : RecursiveExecution.Decls n Key Atom} {Δ : List Layout} {protocol : Protocol Key Atom α}
  {ctx : Ctx n Key α} {store : Store n Key Atom (shapes Δ)} {vals : Env (Result n Key Atom) (shapes Δ)}
  {c : CoreComp n Key}

theorem part {src : FieldInference.Program n Key Atom} {out : FieldInference.Artifact n Key Atom Δ α}
    (checked : partUsing stage depth δ protocol src Δ ctx = some out)
    (typed : Component stage depth δ σ Δ bs src out.layout c) (h : Supplies k σ bs store vals) :
    Executes k σ c (.eval out.code store) (PartialEvaluation.run vals out.code) := by
  obtain ⟨layout, expr, scheme⟩ := out
  obtain ⟨distinct, _, _, tree, placed, lowered, compiled, well⟩ := typed
  have place := (CompanionInference.place_exact _ _ _ _ _).mpr placed
  simp only [partUsing, RecursiveJudgment.distinct_iff.mpr distinct, place, lowered,
    compiled.complete, Option.bind_some, ↓reduceIte] at checked
  have e := eq_of_heq (FieldInference.Artifact.mk.inj (Option.some.inj checked)).2.1
  change Executes k σ c (.eval expr store) (PartialEvaluation.run vals expr)
  rw [← e]
  exact block tree well h

theorem unroll_tracks {rhs : FieldInference.Term n Key Atom} {l : Layout}
    {expr : Expr n Key Atom (shapes (l :: Δ)) l.shape}
    {scheme : RecursiveEffects.Scheme Key (Fin n) (Option α)} {ty : CoreType n Key}
    (checked : partUsing stage (depth+1) δ (protocol.rename some) (.last rhs) (l :: Δ)
      (RecursiveExecution.inside ctx) = some ⟨l, expr, scheme⟩)
    (typed : Family stage depth δ σ Δ bs l rhs ty) (h : Supplies k σ bs store vals)
    (used remaining : Nat) (total : used + remaining = k) :
    Executes k σ (pureType ty) (.fix used expr store) (unroll vals expr remaining) := by
  induction remaining generalizing used with
  | zero =>
    have eq : used = k := total
    subst used
    exact .cut .here rfl
  | succ r ih =>
    rw [unroll]
    have enough : (Label.unfoldAt used).required ≤ k := by rw [Label.required]; omega
    exact (part checked typed (h.mono _ (ih (used+1) (by omega)))).prepend (.step rfl enough .here)

theorem code_tracks {src : RecursiveExecution.Program n Key Atom}
    {out : RecursiveExecution.Artifact n Key Atom Δ α}
    (checked : inferUsing stage depth δ protocol Δ ctx src = some out)
    (typed : Typing stage depth δ σ Δ bs src out.layout c) (h : Supplies k σ bs store vals) :
    Executes k σ c (.code out.code store) (RecursiveExecution.run k vals out.code) := by
  induction src generalizing depth Δ ctx bs with
  | finish body =>
    rw [inferUsing] at checked
    obtain ⟨_, ok, eq⟩ := Option.bind_eq_some_iff.mp checked
    cases Option.some.inj eq
    cases typed with
    | finish valid => exact .ordinary rfl (part ok valid h)
  | group l rhs tail ih =>
    rw [inferUsing] at checked
    obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨⟨actual, expr, scheme⟩, body, checked⟩ := Option.bind_eq_some_iff.mp checked
    split at checked
    · rename_i same
      change actual = l at same
      subst actual
      obtain ⟨rest, link, eq⟩ := Option.bind_eq_some_iff.mp checked
      cases Option.some.inj eq
      cases typed with
      | group _ one offers restTy =>
        obtain ⟨t, well⟩ := one
        have all := fun ty ht => unroll_tracks (ty := ty) body ht h 0 k (Nat.zero_add _)
        change Executes k σ c (.code (.group expr rest.code) store)
          (RecursiveExecution.run k vals (.group expr rest.code))
        rw [RecursiveExecution.run]
        refine Tracks.ordinary (by rw [next]) ?_
        apply (all t well).share
        intro v w result
        apply ih link restTy
        apply h.cons
        intro d valid
        obtain ⟨ty, fst, le⟩ := (offers d).mp valid
        exact weaken le (.returned (result.atType (all ty fst)))
    · contradiction
end Recursive

open RecursiveExecution (Exchange Replay Permitted)
open RecursiveExecution.Limit (Event event)
variable {log : List (Exchange n Key Atom)} {c : CoreComp n Key} {t' : Result n Key Atom s}

/-- On a reply path, preserve the full relation on returned closures.
Only the answers actually supplied have to satisfy the protocol. -/
theorem Tracks.path (h : Tracks k σ l p j t) (steps : Path k j log x)
    (perm : Permitted σ log) :
    ∃ t', Replay t log t' ∧ Tracks k σ l p x t' := by
  induction steps generalizing t with
  | here => exact ⟨_, .done, h⟩
  | step actual enough _ ih => exact ih (h.after_step actual enough) perm
  | @answer _ _ _ e _ req _ ih =>
    cases h with
    | cut path last | value path last =>
      cases path with
      | here => rw [req] at last; contradiction
      | step fst => rw [req] at fst; contradiction
    | request path last mem packet resp =>
      cases path with
      | here =>
        rw [req] at last
        cases last
        obtain ⟨r, seen, hx⟩ := ih (resp e.reply (perm e (.head _)))
          (fun q hq => perm q (.tail _ hq))
        exact ⟨r, .step seen, hx⟩
      | step fst => rw [req] at fst; contradiction

theorem Tracks.replay (h : Tracks k σ l p j t) (seen : Replay t log t') (perm : Permitted σ log) :
    ∃ x, Path k j log x ∧ Tracks k σ l p x t' := by
  induction seen generalizing j with
  | done => exact ⟨_, .here, h⟩
  | @step _ _ e _ _ ih =>
    cases h with
    | request path req _ _ resp =>
      obtain ⟨x, tail, hx⟩ := ih (resp e.reply (perm e (.head _)))
        (fun q hq => perm q (.tail _ hq))
      exact ⟨x, Path.before path (.answer req tail), hx⟩

/-- The public observation at one sequential state. Absence of a visible
event at this depth requires a genuine, executable recursive redex. -/
def Reports (k : Nat) (x : Job n Key Atom s) : Option (Event n Key Atom s) → Prop
  | none => ∃ after, next x = .step (.unfoldAt k) after
  | some (.result data) =>
    ∃ v, next x = .finished v ∧ RecursiveExecution.Limit.read s (read 0 v) = data
  | some (.request mark d) => ∃ f, next x = .request mark d f

theorem reports (h : Executes k σ c j t) : ∃ x, Steps k j x ∧ Reports k x (event t) := by
  cases h with
  | cut path step => exact ⟨_, path, _, step⟩
  | value path last rel => exact ⟨_, path, _, last, rel.same⟩
  | request path req => exact ⟨_, path, _, req⟩

theorem reports_eq {e : Option (Event n Key Atom s)} (h : Executes k σ c j t)
    (here : Reports k j e) : event t = e := by
  cases e with
  | none =>
    obtain ⟨after, step⟩ := here
    cases h with
    | cut => rfl
    | request path last | value path last =>
      cases path with
      | here => rw [step] at last; contradiction
      | step fst enough =>
        rw [step] at fst
        cases fst
        exact False.elim (Nat.not_succ_le_self _ enough)
  | some e =>
    cases e with
    | result data =>
      obtain ⟨v, ret, rfl⟩ := here
      cases h with
      | cut path last | request path last =>
        cases path with
        | here => rw [ret] at last; contradiction
        | step fst => rw [ret] at fst; contradiction
      | value path last rel =>
        cases path with
        | here =>
          rw [ret] at last
          cases last
          exact congrArg (fun d => some (Event.result d)) rel.same.symm
        | step fst => rw [ret] at fst; contradiction
    | request m d =>
      obtain ⟨f, req⟩ := here
      cases h with
      | cut path last | value path last =>
        cases path with
        | here => rw [req] at last; contradiction
        | step fst => rw [req] at fst; contradiction
      | request path last =>
        cases path with
        | here => rw [req] at last; cases last; rfl
        | step fst => rw [req] at fst; contradiction

theorem event_iff {e : Option (Event n Key Atom s)} (h : Executes k σ c j t)
    (perm : Permitted σ log) :
    (∃ t', Replay t log t' ∧ event t' = e) ↔ ∃ x, Path k j log x ∧ Reports k x e := by
  constructor
  · rintro ⟨t', seen, rfl⟩
    obtain ⟨x, path, hx⟩ := h.replay seen perm
    obtain ⟨y, finish, result⟩ := reports hx
    exact ⟨y, path.after finish, result⟩
  · rintro ⟨x, path, seen⟩
    obtain ⟨t', replay, hx⟩ := h.path path perm
    exact ⟨_, replay, reports_eq hx seen⟩

theorem Tracks.stop_of_infinite (h : Tracks k σ l p j t) (inf : Infinite j) : t = stop := by
  cases h with
  | cut => rfl
  | value path last _ | request path last =>
    obtain ⟨_, _, step, _⟩ := path.infinite inf 1
    rw [step] at last
    contradiction

theorem infinite_of_cuts (cuts : ∃ i, ∀ k ≥ i, Executes k σ c j stop) : Infinite j := by
  intro m
  induction m generalizing j with
  | zero => trivial
  | succ m ih =>
    obtain ⟨i, cuts⟩ := cuts
    have move : ∃ l x, next j = .step l x := by
      cases cuts i (Nat.le_refl _) with
      | cut path step =>
        cases path with
        | here => exact ⟨_, _, step⟩
        | step first => exact ⟨_, _, first⟩
    obtain ⟨l,x,step⟩ := move
    exact ⟨l, x, step, ih ⟨max i l.required, fun k hk =>
      (cuts k (by omega)).after_step step (by omega)⟩⟩

theorem infinite_iff {seq : Nat → Result n Key Atom s}
    (total : ∀ k, Executes k σ c j (seq k)) : Infinite j ↔ ∀ k, seq k = stop := by
  refine ⟨fun inf k => (total k).stop_of_infinite inf, ?_⟩
  intro every
  exact infinite_of_cuts ⟨0, fun k _ => every k ▸ total k⟩

end Yulang.UnifiedInference.SequentialExecution.TypedRun
