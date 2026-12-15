import Yulang.SignedHandler
import Yulang.PacketConstraints

/-! Finite observations of recursive calls. Only an exhausted unfolding
can introduce a cut in a closed program. Bind and the return clause of
a shallow handler both propagate a cut without fabricating a value. -/
namespace Yulang.UnifiedInference.PartialEvaluation

open Directed OperationalTyping
open InfiniteOperationalCorrespondence (CoreType CoreComp Model CoreBinding rowView)
open OperationPackets (Interface Fits erase)
open InfiniteRowHygiene (Included emptyRow joinRow residualRow)
open OperationalCorrespondence (varIndex)
open RecursiveRows (SetRow algebra)

variable {n : Nat} {Key Atom A B : Type} {Γ : List Shape} {a b s : Shape}

abbrev Trace (n : Nat) (Key Atom A : Type) := Computation n Key Atom Atom (Option A)

def Val (n : Nat) (Key Atom : Type) : Shape → Type
  | .atom => Atom
  | .pair x y => Val n Key Atom x × Val n Key Atom y
  | .arrow x y => Trace n Key Atom (Val n Key Atom x) → Trace n Key Atom (Val n Key Atom y)

abbrev Result (n : Nat) (Key Atom : Type) (s : Shape) := Trace n Key Atom (Val n Key Atom s)

def stop : Trace n Key Atom A := .pure none
def done (x : A) : Trace n Key Atom A := .pure (some x)
def continueWith (f : A → Trace n Key Atom B) : Option A → Trace n Key Atom B
  | none => stop
  | some v => f v

def thenDo (x : Trace n Key Atom A) (f : A → Trace n Key Atom B) :=
  x.bind (continueWith f)

def run [DecidableEq Key] {Γ : List Shape} {s : Shape} (env : Env (Result n Key Atom) Γ) :
    Expr n Key Atom Γ s → Result n Key Atom s
  | .var i => env i
  | .lit v => done v
  | .lam _ body => done (fun arg => run (Env.cons arg env) body)
  | .app f x => thenDo (run env f) fun g => g (run env x)
  | .pair x y => thenDo (run env x) fun l => thenDo (run env y) fun r => done (l, r)
  | .fst pair => thenDo (run env pair) fun v => done v.1
  | .snd pair => thenDo (run env pair) fun v => done v.2
  | .letE x body => thenDo (run env x) fun v => run (Env.cons (done v) env) body
  | .request k x => thenDo (run env x) fun v => .request (raw k) v done
  | .boundary b x => (run env x).mapRequests b.transform
  | .handler k _ x ret arm =>
    Computation.shallowHandle [k]
      (continueWith fun v => run (Env.cons (done v) env) ret)
      (fun _ v resume =>
        run (Env.cons (s := .atom) (done v)
          (Env.cons (s := .arrow .atom _) (done (fun arg => thenDo arg resume)) env)) arm)
      (run env x)
  | .widen _ body => run env body

variable {σ : Interface n Key Atom}

/-- Check each emitted payload. Only answers in the declared response
type can be supplied by a well-typed handler. -/
def Meets (σ : Interface n Key Atom) (row : SetRow n Key) (p : A → Prop) :
    Trace n Key Atom A → Prop
  | .pure none => True
  | .pure (some v) => p v
  | .request mark d resume =>
    row mark ∧ Fits (σ.input mark.key) (σ.describe d) ∧
      ∀ x, Fits (σ.output mark.key) (σ.describe x) → Meets σ row p (resume x)

theorem Meets.mono {l r : SetRow n Key} {p q : A → Prop} {x : Trace n Key Atom A}
    (h : Meets σ l p x) (rows : Included l r) (values : ∀ v, p v → q v) : Meets σ r q x := by
  induction x with
  | pure o => cases o with
    | none => trivial
    | some v => exact values v h
  | request mark d k ih => exact ⟨rows _ h.1, h.2.1, fun v hv => ih v (h.2.2 v hv)⟩

theorem Meets.bind {l r : SetRow n Key} {p : A → Prop} {q : B → Prop}
    {x : Trace n Key Atom A} {f : A → Trace n Key Atom B}
    (h : Meets σ l p x) (next : ∀ v, p v → Meets σ r q (f v)) :
    Meets σ (joinRow l r) q (thenDo x f) := by
  induction x with
  | pure o => cases o with
    | none => trivial
    | some v => exact (next v h).mono (fun _ => Or.inr) (fun _ => id)
  | request mark d k ih => exact ⟨Or.inl h.1, h.2.1, fun v hv => ih v (h.2.2 v hv)⟩

theorem Meets.pure {p : A → Prop} {x : Trace n Key Atom A}
    (h : Meets σ emptyRow p x) : ∃ o, x = .pure o := by
  cases x with
  | pure o => exact ⟨o, rfl⟩
  | request => exact False.elim h.1

theorem Meets.shift [DecidableEq Key] {p : A → Prop} {x : Trace n Key Atom A}
    {r : SetRow n Key} (h : Meets σ r p x) (bd : Boundary n Key) :
    Meets σ (RowInference.Boundary.row (algebra n Key) bd r) p (x.mapRequests bd.transform) := by
  induction x with
  | pure o => cases o <;> exact h
  | request mark d k ih =>
    cases bd <;> exact ⟨⟨mark, h.1, rfl⟩, h.2.1, fun v hv => ih v (h.2.2 v hv)⟩

def Member (σ : Interface n Key Atom) : CoreType n Key → (s : Shape) → Val n Key Atom s → Prop
  | t, .atom, v => Fits t (σ.describe v)
  | .top, _, _ => True
  | .union x y, s, v => Member σ x s v ∨ Member σ y s v
  | .inter x y, s, v => Member σ x s v ∧ Member σ y s v
  | .pair x y, .pair l r, v => Member σ x l v.1 ∧ Member σ y r v.2
  | .arrow x ex y ey, .arrow l r, f =>
      ∀ arg, Meets σ ex (Member σ x l) arg → Meets σ ey (Member σ y r) (f arg)
  | _, _, _ => False

theorem atom_iff {t : CoreType n Key} {v : Atom} :
    Member σ t .atom v ↔ Fits t (σ.describe v) := by
  cases t <;> rfl

abbrev Good (σ : Interface n Key Atom) (c : CoreComp n Key) (x : Result n Key Atom s) :=
  Meets σ c.2 (Member σ c.1 s) x

theorem member_mono {x y : CoreType n Key} (h : StructuralBase.Subtype Included x y)
    (s : Shape) (v : Val n Key Atom s) (ok : Member σ x s v) : Member σ y s v := by
  induction h generalizing s with
  | refl => exact ok
  | trans _ _ first second => exact second s v (first s v ok)
  | bottom => cases s <;> cases ok
  | variant sub _ =>
    cases s with
    | atom => exact atom_iff.mpr (Fits.mono (.variant sub) (atom_iff.mp ok))
    | _ => exact False.elim ok
  | top =>
    cases s with
    | atom => exact Fits.top
    | _ => trivial
  | unionLeft =>
    cases s with
    | atom => exact atom_iff.mpr (Fits.unionL (atom_iff.mp ok))
    | _ => exact Or.inl ok
  | unionRight =>
    cases s with
    | atom => exact atom_iff.mpr (Fits.unionR (atom_iff.mp ok))
    | _ => exact Or.inr ok
  | unionElim e f l r =>
    cases s with
    | atom => exact atom_iff.mpr (Fits.mono (.unionElim e f) (atom_iff.mp ok))
    | _ => exact Or.elim ok (l _ v) (r _ v)
  | interLeft =>
    cases s with
    | atom => exact atom_iff.mpr (Fits.mono (.interLeft _ _) (atom_iff.mp ok))
    | _ => exact ok.1
  | interRight =>
    cases s with
    | atom => exact atom_iff.mpr (Fits.mono (.interRight _ _) (atom_iff.mp ok))
    | _ => exact ok.2
  | interIntro e f l r =>
    cases s with
    | atom => exact atom_iff.mpr (Fits.mono (.interIntro e f) (atom_iff.mp ok))
    | _ => exact ⟨l _ v ok, r _ v ok⟩
  | pair e f l r =>
    cases s with
    | atom => exact atom_iff.mpr (Fits.mono (.pair e f) (atom_iff.mp ok))
    | pair a b => exact ⟨l a _ ok.1, r b _ ok.2⟩
    | arrow => exact False.elim ok
  | arrow _ li _ lo i o =>
    cases s with
    | arrow a b =>
      intro arg valid
      exact (ok arg (valid.mono li (i a))).mono lo (o b)
    | atom => cases ok
    | pair => exact False.elim ok
  | record src dst f e _ =>
    cases s with
    | atom => exact atom_iff.mpr (Fits.mono (.record src dst f e) (atom_iff.mp ok))
    | _ => cases src <;> exact False.elim ok

theorem weaken {c d : CoreComp n Key} {x : Result n Key Atom s}
    (le : Inference.Comp.le (Model n Key) c d) (h : Good σ c x) : Good σ d x :=
  h.mono le.2 (member_mono le.1 s)

theorem returned (c : CoreComp n Key) (v : Val n Key Atom s)
    (h : Member σ c.1 s v) : Good σ (s := s) c (done v) := h

theorem sequence {c d : CoreComp n Key} {x : Result n Key Atom a}
    {f : Val n Key Atom a → Result n Key Atom b}
    (h : Good σ c x) (k : ∀ v, Member σ c.1 a v → Good σ d (f v)) :
    Good σ (s := b) (d.1, joinRow c.2 d.2) (thenDo x f) := h.bind k

theorem handle [DecidableEq Key] {keys : List Key} {c : CoreComp n Key}
    {t : CoreType n Key} {l r : SetRow n Key}
    {ret : Val n Key Atom a → Result n Key Atom b}
    {arm : Occurrence n Key → Atom → (Atom → Result n Key Atom a) → Result n Key Atom b}
    {x : Result n Key Atom a}
    (h : Good σ c x)
    (hr : ∀ v, Member σ c.1 a v → Good σ (t, l) (ret v))
    (ho : ∀ mark payload resume, Capturable keys mark →
      Fits (σ.input mark.key) (σ.describe payload) →
      (∀ answer, Fits (σ.output mark.key) (σ.describe answer) → Good σ c (resume answer)) → Good σ (t, r) (arm mark payload resume)) :
    Good σ (s := b) (t, joinRow (residualRow keys c.2) (joinRow l r))
      (Computation.shallowHandle keys (continueWith ret) arm x) := by
  induction x with
  | pure v =>
    cases v with
    | none => exact trivial
    | some v => exact (hr v h).mono (fun _ m => Or.inr (.inl m)) (fun _ => id)
  | request mark payload k ih =>
    by_cases hit : Capturable keys mark
    · simp only [Computation.shallowHandle, hit, ↓reduceIte]
      exact (ho mark payload k hit h.2.1 h.2.2).mono (fun _ m => Or.inr (.inr m)) (fun _ => id)
    · simp only [Computation.shallowHandle, hit, ↓reduceIte]
      exact ⟨Or.inl ⟨h.1, hit⟩, h.2.1, fun v hv => ih v (h.2.2 v hv)⟩

def Supplies (σ : Interface n Key Atom) (bs : List (CoreBinding n Key)) (env : Env (Result n Key Atom) Γ) : Prop :=
  ∀ {s} (i : OperationalTyping.Var Γ s) c,
    RecursiveEffects.BindingLookup (Model n Key) (rowView n Key) σ.ops
      bs (varIndex i) c → Good σ c (env i)

theorem Supplies.cons {bs : List (CoreBinding n Key)} {env : Env (Result n Key Atom) Γ}
    (h : Supplies σ bs env) (b : CoreBinding n Key) (x : Result n Key Atom s)
    (first : ∀ c, OperationPackets.Binding σ b c → Good σ c x) : Supplies σ (b :: bs) (Env.cons x env) := by
  rintro _ i c ⟨selected, found, typed⟩
  cases i with
  | here =>
    simp only [varIndex, List.getElem?_cons_zero] at found
    cases Option.some.inj found
    exact first c typed
  | there i => exact h i c ⟨_, found, typed⟩

theorem Supplies.mono {bs : List (CoreBinding n Key)} {env : Env (Result n Key Atom) Γ}
    (h : Supplies σ bs env) (c : CoreComp n Key) (x : Result n Key Atom s)
    (ok : Good σ c x) : Supplies σ (.mono c :: bs) (Env.cons x env) := by
  apply h.cons
  intro d valid
  cases valid with
  | mono le => exact weaken le ok

/-- A generalized binding can be cut, but it cannot expose a request.
Every use after a successful return observes the same value. -/
theorem shared [DecidableEq Key] {bs : List (CoreBinding n Key)} {env : Env (Result n Key Atom) Γ}
    {e : Expr n Key Atom Γ a} {t : CoreType n Key} {d : CoreComp n Key}
    {k : Val n Key Atom a → Result n Key Atom b}
    (typed : ∀ c, OperationPackets.Typing σ bs (erase σ.describe e) c → Good σ c (run env e))
    (h : Supplies σ bs env) (one : OperationPackets.Typing σ bs (erase σ.describe e) (t, emptyRow))
    (rest : ∀ v, Supplies σ (.poly (erase σ.describe e) bs :: bs) (Env.cons (s := a) (done v) env) →
      Good σ d (k v)) : Good σ (s := b) d (thenDo (run env e) k) := by
  obtain ⟨o, eq⟩ := Meets.pure (typed _ one)
  rw [eq]
  cases o with
  | none => exact trivial
  | some v =>
    apply rest
    apply h.cons
    intro c allowed
    cases allowed with
    | poly inst _ =>
      have ok := typed _ inst
      rw [eq] at ok
      exact ok


open InfiniteOperationalCorrespondence (join_empty)
variable [DecidableEq Key]

theorem term (e : Expr n Key Atom Γ s) :
    ∀ {bs : List (CoreBinding n Key)} {c : CoreComp n Key} {env : Env (Result n Key Atom) Γ},
    OperationPackets.Typing σ bs (erase σ.describe e) c → Supplies σ bs env → Good σ c (run env e) := by
  induction e <;> intro bs c env typed h <;> simp only [run]
  case var i =>
    cases typed with
    | var lookup ok => exact h i c ⟨_, lookup, ok⟩
  case lit v => exact atom_iff.mpr (OperationPackets.literal (σ.describe v) typed)
  case lam input body ih =>
    cases typed with
    | lam bodyOk sub =>
      apply weaken sub
      apply returned
      intro arg ok
      exact ih bodyOk (h.mono _ arg ok)
  case app f x ihf ihx =>
    cases typed with
    | app fOk xOk sub =>
      apply weaken sub
      apply sequence (ihf fOk h)
      intro g ok
      exact ok _ (ihx xOk h)
  case pair l r ihl ihr =>
    cases typed with
    | pair left right sub =>
      rename_i lc rc
      apply weaken sub
      apply sequence (d := (.pair lc.1 rc.1, rc.2)) (ihl left h)
      intro v hv
      have paired := sequence (b := .pair _ _) (d := (.pair lc.1 rc.1, emptyRow))
        (f := fun w => done (v, w)) (ihr right h) (fun _ hw => ⟨hv, hw⟩)
      simpa only [join_empty] using paired
  case fst pair ih =>
    cases typed with
    | fst pairOk sub =>
      rename_i x y row
      change SetRow n Key at row
      apply weaken sub
      have first := sequence (d := (x, emptyRow)) (ih pairOk h)
        (fun v hv => returned (x, emptyRow) v.1 hv.1)
      simpa only [join_empty] using first
  case snd pair ih =>
    cases typed with
    | snd pairOk sub =>
      rename_i x y row
      change SetRow n Key at row
      apply weaken sub
      have second := sequence (d := (y, emptyRow)) (ih pairOk h)
        (fun v hv => returned (y, emptyRow) v.2 hv.2)
      simpa only [join_empty] using second
  case letE x body ihx ihb =>
    cases typed with
    | letComputed xOk bodyOk sub =>
      rename_i ca cb
      apply weaken sub
      apply sequence (ihx xOk h)
      intro v hv
      exact ihb bodyOk (h.mono (ca.1, emptyRow) (done v) hv)
    | letValue _ xOk bodyOk =>
      apply shared (fun _ t => ihx t h) h xOk
      exact fun _ hs => ihb bodyOk hs
  case request key x ih =>
    cases typed with
    | request payload sub bound =>
      rename_i row
      apply weaken (c := (σ.output key, joinRow row ((algebra n Key).head key))) ⟨sub, ?_⟩
      · apply sequence (d := (σ.output key, (algebra n Key).head key)) (ih payload h)
        exact fun _ hv => ⟨rfl, atom_iff.mp hv, fun _ good => atom_iff.mpr good⟩
      · intro mark m
        exact bound mark (m.elim Or.inl (fun hit => Or.inr (Or.inl hit)))
  case boundary bd body ih =>
    cases typed with
    | boundary bodyOk sub bound =>
      rename_i input
      apply weaken (c := (input.1, RowInference.Boundary.row (algebra n Key) bd input.2)) ⟨sub, ?_⟩
      · exact (ih bodyOk h).shift bd
      · cases bd <;> exact bound
  case handler key target x ret arm ihx ihr iho =>
    cases typed with
    | handler actionOk retOk armOk sub bound =>
      rename_i input r o
      apply weaken (c := (.union r.1 o.1,
        joinRow (residualRow [key] input.2) (joinRow r.2 o.2))) ⟨sub, bound⟩
      apply handle (ihx actionOk h)
      · intro v hv
        exact (ihr retOk (h.mono (input.1, emptyRow) (done v) hv)).mono
          (fun _ => id) (member_mono (.unionLeft _ _) _)
      · intro mark payload resume hit packet good
        have eq : mark.key = key := List.mem_singleton.mp hit.1
        rw [eq] at packet good
        have k := returned (σ := σ) (s := .arrow .atom _)
          ((.arrow (σ.output key) emptyRow input.1 input.2, emptyRow) : CoreComp n Key)
          (fun arg => thenDo arg resume) (by
            intro arg ok
            have step := ok.bind (r := input.2) (q := Member σ input.1 _) (f := resume)
              (fun v hv => good v (atom_iff.mp hv))
            exact step.mono (fun _ m => m.elim (fun impossible => impossible.elim) id) (fun _ => id))
        exact (iho armOk (Supplies.mono (s := .atom) (h.mono _ _ k) (σ.input key, emptyRow) (done payload) (atom_iff.mpr packet))).mono
          (fun _ => id) (member_mono (.unionRight _ _) _)
  case widen _ _ ih => exact ih typed h

theorem block (p : Block n Key Atom Γ s) {bs : List (CoreBinding n Key)}
    {c : CoreComp n Key} {env : Env (Result n Key Atom) Γ}
    (typed : OperationPackets.BlockTyping σ p bs c) (h : Supplies σ bs env) : Good σ c (run env (code p)) := by
  induction p generalizing bs c with
  | last e => exact term e typed h
  | bind stages rhs body ih =>
    simp only [code, run]
    simp only [OperationPackets.BlockTyping] at typed
    split at typed
    · obtain ⟨⟨_, one⟩, rest⟩ := typed
      apply shared (fun _ t => term rhs t h) h one
      exact fun _ hs => ih rest hs
    · obtain ⟨ca, _, first, rest, sub⟩ := typed
      apply weaken sub
      apply sequence (term rhs first h)
      exact fun v hv => ih rest (h.mono (ca.1, emptyRow) (done v) hv)

end Yulang.UnifiedInference.PartialEvaluation
