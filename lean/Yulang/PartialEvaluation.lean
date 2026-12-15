import Yulang.SignedHandler

/-! Finite observations of recursive calls. Only an exhausted unfolding
can introduce a cut in a closed program. Bind and the return clause of
a shallow handler both propagate a cut without fabricating a value. -/
namespace Yulang.UnifiedInference.PartialEvaluation

open Directed OperationalTyping
open InfiniteOperationalCorrespondence (CoreType CoreComp Model CoreBinding CoreTyping
  CoreBindingTyping rowView signatures)
open InfiniteRowHygiene (Included emptyRow joinRow residualRow BoundedBy)
open OperationalCorrespondence (varIndex erase)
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

def Post (p : A → Prop) : Option A → Prop
  | none => True
  | some v => p v

def Meets (row : SetRow n Key) (p : A → Prop) (x : Trace n Key Atom A) : Prop :=
  BoundedBy row x ∧ AllReturns (Post p) x

theorem Meets.mono {l r : SetRow n Key} {p q : A → Prop} {x : Trace n Key Atom A}
    (h : Meets l p x) (rows : Included l r) (values : ∀ v, p v → q v) : Meets r q x := by
  refine ⟨InfiniteRowHygiene.bounded_mono l r rows _ h.1, allReturns_mono _ _ ?_ _ h.2⟩
  rintro (_ | v)
  · exact id
  · exact values v

theorem Meets.bind {l r : SetRow n Key} {p : A → Prop} {q : B → Prop}
    {x : Trace n Key Atom A} {f : A → Trace n Key Atom B}
    (h : Meets l p x) (next : ∀ v, p v → Meets r q (f v)) :
    Meets (joinRow l r) q (thenDo x f) := by
  apply InfiniteOperationalCorrespondence.bind_bounds_returns l r (Post p) (Post q) x
    (continueWith f) h.1 h.2
  rintro (_ | v)
  · exact fun _ => ⟨trivial, trivial⟩
  · exact next v

def Member : CoreType n Key → (s : Shape) → Val n Key Atom s → Prop
  | .base k, .atom, _ => k = .unit
  | .top, _, _ => True
  | .union x y, s, v => Member x s v ∨ Member y s v
  | .inter x y, s, v => Member x s v ∧ Member y s v
  | .pair x y, .pair l r, v => Member x l v.1 ∧ Member y r v.2
  | .arrow x ex y ey, .arrow l r, f =>
      ∀ arg, Meets ex (Member x l) arg → Meets ey (Member y r) (f arg)
  | _, _, _ => False

abbrev Good (c : CoreComp n Key) (x : Result n Key Atom s) := Meets c.2 (Member c.1 s) x

theorem member_mono {x y : CoreType n Key} (h : StructuralBase.Subtype Included x y)
    (s : Shape) (v : Val n Key Atom s) (ok : Member x s v) : Member y s v := by
  induction h generalizing s with
  | refl => exact ok
  | trans _ _ first second => exact second s v (first s v ok)
  | bottom | variant => exact False.elim ok
  | top => trivial
  | unionLeft => exact .inl ok
  | unionRight => exact .inr ok
  | unionElim _ _ l r => exact ok.elim (l s v) (r s v)
  | interLeft => exact ok.1
  | interRight => exact ok.2
  | interIntro _ _ l r => exact ⟨l s v ok, r s v ok⟩
  | pair _ _ l r =>
    cases s with
    | pair a b => exact ⟨l a _ ok.1, r b _ ok.2⟩
    | _ => exact False.elim ok
  | arrow _ li _ lo i o =>
    cases s with
    | arrow a b =>
      intro arg valid
      exact (ok arg (valid.mono li (i a))).mono lo (o b)
    | _ => exact False.elim ok
  | record recd _ _ _ _ => cases recd <;> exact False.elim ok

theorem weaken {c d : CoreComp n Key} {x : Result n Key Atom s}
    (le : Inference.Comp.le (Model n Key) c d) (h : Good c x) : Good d x :=
  h.mono le.2 (member_mono le.1 s)

theorem returned (c : CoreComp n Key) (v : Val n Key Atom s)
    (h : Member c.1 s v) : Good (s := s) c (done v) := ⟨trivial, h⟩

theorem sequence {c d : CoreComp n Key} {x : Result n Key Atom a}
    {f : Val n Key Atom a → Result n Key Atom b}
    (h : Good c x) (k : ∀ v, Member c.1 a v → Good d (f v)) :
    Good (s := b) (d.1, joinRow c.2 d.2) (thenDo x f) := h.bind k

theorem handle [DecidableEq Key] {keys : List Key} {c : CoreComp n Key}
    {t : CoreType n Key} {l r : SetRow n Key}
    {ret : Val n Key Atom a → Result n Key Atom b}
    {arm : Occurrence n Key → Atom → (Atom → Result n Key Atom a) → Result n Key Atom b}
    {x : Result n Key Atom a}
    (h : Good c x)
    (hr : ∀ v, Member c.1 a v → Good (t, l) (ret v))
    (ho : ∀ mark payload resume, Capturable keys mark →
      (∀ answer, Good c (resume answer)) → Good (t, r) (arm mark payload resume)) :
    Good (s := b) (t, joinRow (residualRow keys c.2) (joinRow l r))
      (Computation.shallowHandle keys (continueWith ret) arm x) := by
  induction x with
  | pure v =>
    cases v with
    | none => exact ⟨trivial, trivial⟩
    | some v => exact (hr v h.2).mono (fun _ m => Or.inr (.inl m)) (fun _ => id)
  | request mark payload k ih =>
    have rest (v : Atom) : Good c (k v) := ⟨h.1.2 v, h.2 v⟩
    by_cases hit : Capturable keys mark
    · simp only [Computation.shallowHandle, hit, ↓reduceIte]
      exact (ho mark payload k hit rest).mono (fun _ m => Or.inr (.inr m)) (fun _ => id)
    · simp only [Computation.shallowHandle, hit, ↓reduceIte]
      exact ⟨⟨Or.inl ⟨h.1.1, hit⟩, fun v => (ih v (rest v)).1⟩, fun v => (ih v (rest v)).2⟩

def Supplies (bs : List (CoreBinding n Key)) (env : Env (Result n Key Atom) Γ) : Prop :=
  ∀ {s} (i : OperationalTyping.Var Γ s) c,
    RecursiveEffects.BindingLookup (Model n Key) (rowView n Key) (signatures n Key)
      bs (varIndex i) c → Good c (env i)

theorem Supplies.cons {bs : List (CoreBinding n Key)} {env : Env (Result n Key Atom) Γ}
    (h : Supplies bs env) (b : CoreBinding n Key) (x : Result n Key Atom s)
    (first : ∀ c, CoreBindingTyping b c → Good c x) : Supplies (b :: bs) (Env.cons x env) := by
  rintro _ i c ⟨selected, found, typed⟩
  cases i with
  | here =>
    simp only [varIndex, List.getElem?_cons_zero] at found
    cases Option.some.inj found
    exact first c typed
  | there i => exact h i c ⟨_, found, typed⟩

theorem Supplies.mono {bs : List (CoreBinding n Key)} {env : Env (Result n Key Atom) Γ}
    (h : Supplies bs env) (c : CoreComp n Key) (x : Result n Key Atom s)
    (ok : Good c x) : Supplies (.mono c :: bs) (Env.cons x env) := by
  apply h.cons
  intro d valid
  cases valid with
  | mono le => exact weaken le ok

/-- A generalized binding can be cut, but it cannot expose a request.
Every use after a successful return observes the same value. -/
theorem shared [DecidableEq Key] {bs : List (CoreBinding n Key)} {env : Env (Result n Key Atom) Γ}
    {e : Expr n Key Atom Γ a} {t : CoreType n Key} {d : CoreComp n Key}
    {k : Val n Key Atom a → Result n Key Atom b}
    (typed : ∀ c, CoreTyping bs (erase e) c → Good c (run env e))
    (h : Supplies bs env) (one : CoreTyping bs (erase e) (t, emptyRow))
    (rest : ∀ v, Supplies (.poly (erase e) bs :: bs) (Env.cons (s := a) (done v) env) →
      Good d (k v)) : Good (s := b) d (thenDo (run env e) k) := by
  obtain ⟨o, eq⟩ := InfiniteOperationalCorrespondence.empty_bound_is_pure _ (typed _ one).1
  rw [eq]
  cases o with
  | none => exact ⟨trivial, trivial⟩
  | some v =>
    apply rest
    apply h.cons
    intro c allowed
    cases allowed with
    | poly inst _ =>
      have ok := typed _ inst
      rw [eq] at ok
      exact ⟨trivial, ok.2⟩


open InfiniteOperationalCorrespondence (join_empty)
variable [DecidableEq Key]

theorem term (e : Expr n Key Atom Γ s) :
    ∀ {bs : List (CoreBinding n Key)} {c : CoreComp n Key} {env : Env (Result n Key Atom) Γ},
    CoreTyping bs (erase e) c → Supplies bs env → Good c (run env e) := by
  induction e <;> intro bs c env typed h <;> simp only [run]
  case var i =>
    cases typed with
    | var lookup ok => exact h i c ⟨_, lookup, ok⟩
  case lit v =>
    cases typed with
    | lit sub => exact weaken sub (returned (s := .atom) (.base .unit, emptyRow) v rfl)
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
        (f := fun w => done (v, w)) (ihr right h) (fun _ hw => ⟨trivial, hv, hw⟩)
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
      exact ihb bodyOk (h.mono (ca.1, emptyRow) (done v) ⟨trivial, hv⟩)
    | letValue _ xOk bodyOk =>
      apply shared (fun _ t => ihx t h) h xOk
      exact fun _ hs => ihb bodyOk hs
  case request key x ih =>
    cases typed with
    | request payload sub bound =>
      rename_i row
      apply weaken (c := (.base .unit, joinRow row ((algebra n Key).head key))) ⟨sub, ?_⟩
      · apply sequence (d := (.base .unit, (algebra n Key).head key)) (ih payload h)
        exact fun _ _ => ⟨⟨rfl, fun _ => trivial⟩, fun _ => rfl⟩
      · intro mark m
        exact bound mark (m.elim Or.inl (fun hit => Or.inr (Or.inl hit)))
  case boundary bd body ih =>
    cases typed with
    | boundary bodyOk sub bound =>
      rename_i input
      apply weaken (c := (input.1, RowInference.Boundary.row (algebra n Key) bd input.2)) ⟨sub, ?_⟩
      · have valid := ih bodyOk h
        refine ⟨?_, (allReturns_mapRequests _ _ _).mpr valid.2⟩
        cases bd with
        | protect => exact (InfiniteRowHygiene.protect_bounded_iff _ _ _ _).mpr valid.1
        | release => exact (InfiniteRowHygiene.release_bounded_iff _ _ _ _).mpr valid.1
      · cases bd <;> exact bound
  case handler key target x ret arm ihx ihr iho =>
    cases typed with
    | handler actionOk retOk armOk sub bound =>
      rename_i input r o
      apply weaken (c := (.union r.1 o.1,
        joinRow (residualRow [key] input.2) (joinRow r.2 o.2))) ⟨sub, bound⟩
      apply handle (ihx actionOk h)
      · intro v hv
        exact (ihr retOk (h.mono (input.1, emptyRow) (done v) ⟨trivial, hv⟩)).mono
          (fun _ => id) (fun _ good => Or.inl good)
      · intro _ payload resume _ good
        have k := returned (s := .arrow .atom _)
          ((.arrow (.base .unit) emptyRow input.1 input.2, emptyRow) : CoreComp n Key)
          (fun arg => thenDo arg resume) (by
            intro arg ok
            have step := ok.bind (r := input.2) (q := Member input.1 _) (f := resume)
              (fun v _ => good v)
            exact step.mono (fun _ m => m.elim (fun impossible => impossible.elim) id) (fun _ => id))
        exact (iho armOk (Supplies.mono (s := .atom) (h.mono _ _ k) (.base .unit, emptyRow) (done payload) ⟨trivial, rfl⟩)).mono
          (fun _ => id) (fun _ good => Or.inr good)
  case widen _ _ ih => exact ih typed h

theorem block (p : Block n Key Atom Γ s) {bs : List (CoreBinding n Key)}
    {c : CoreComp n Key} {env : Env (Result n Key Atom) Γ}
    (typed : p.Typing bs c) (h : Supplies bs env) : Good c (run env (code p)) := by
  induction p generalizing bs c with
  | last e => exact term e typed h
  | bind stages rhs body ih =>
    simp only [code, run]
    simp only [Block.Typing] at typed
    split at typed
    · obtain ⟨⟨_, one⟩, rest⟩ := typed
      apply shared (fun _ t => term rhs t h) h one
      exact fun _ hs => ih rest hs
    · obtain ⟨ca, _, first, rest, sub⟩ := typed
      apply weaken sub
      apply sequence (term rhs first h)
      exact fun v hv => ih rest (h.mono (ca.1, emptyRow) (done v) ⟨trivial, hv⟩)

end Yulang.UnifiedInference.PartialEvaluation
