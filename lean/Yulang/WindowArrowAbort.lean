import Yulang.ArrowAbort
import Yulang.WindowArrowImageClosed

/-!
# Fatal observations and strict evaluation

The argument runs first, and can itself fail, terminate, diverge, or
raise a request. A string result becomes a fatal observation. There is
no handler entry point or caller action for this observation. The
characterization below works in both directions before any typing
assumption, including for a saved argument continuation used again.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Fatal

open ArrowPackets.Abort (applyAt)
open Image (Word)

variable {n : Nat} {Key Atom α : Type} [DecidableEq Key] {M : Machine n Key Atom}
    {x y : Job n Key Atom} {h z : Head n Key Atom} {msg : Atom}

private theorem step_iff (fin : Terminal z) (jump : next M x = .step y) :
    Shows M x z ↔ Shows M y z := by
  refine ⟨fun path => ?_, .later jump⟩
  cases path with
  | here e => rw [← e,jump] at fin; contradiction
  | later e tail => cases Head.step.inj (jump.symm.trans e); exact tail

private theorem last_iff (fin : Terminal h) (seen : next M x = h) :
    Shows M x z ↔ h = z := by
  refine ⟨fun path => ?_, fun same => .here (seen.trans same)⟩
  cases path with
  | here e => exact seen.symm.trans e
  | later e _ => rw [← seen,e] at fin; contradiction

private def finish (M : Machine n Key Atom) (z : Head n Key Atom) :
    Head n Key Atom → Prop
  | .step y => Shows M y z
  | h => h = z

private theorem finish_iff (fin : Terminal z) :
    Shows M x z ↔ finish M z (next M x) := by
  cases head : next M x with
  | step _ => exact step_iff fin head
  | _ => exact last_iff (seen := head) trivial

private theorem under (fr : Frame n Key Atom) (fin : Terminal z) :
    Shows M (.chain x fr) z ↔
      ∃ h, Shows M x h ∧ Terminal h ∧ finish M z (ArrowPackets.push M fr h) := by
  constructor
  · intro path
    generalize eq : Job.chain x fr = q at path
    induction path generalizing x with
    | here e =>
      cases eq
      rw [next] at e
      cases head : next M x <;> rw [head,ArrowPackets.push] at e
      all_goals first
        | rw [← e] at fin; contradiction
        | exact ⟨_,.here head,trivial,e⟩
    | later e tail ih =>
      cases eq
      rw [next] at e
      cases head : next M x <;> rw [head,ArrowPackets.push] at e <;> try contradiction
      · cases e; exact ⟨_,.here head,trivial,tail⟩
      · cases e; exact ⟨_,.here head,trivial,tail⟩
      · obtain ⟨h,p,f,r⟩ := ih fin (Head.step.inj e)
        exact ⟨h,.later head p,f,r⟩
  · rintro ⟨h,path,terminal,rest⟩
    induction path with
    | here e => rw [finish_iff fin,next,e]; exact rest
    | later e _ ih =>
      apply Shows.later _ (ih terminal rest)
      rw [next,e,ArrowPackets.push]

/-- Only a successful computation of a string issues a new diagnostic.
A request during evaluation keeps its mark, payload, and full stack,
with the pending application frame outside that stack. -/
def result (M : Machine n Key Atom) (fr : Frame n Key Atom) :
    Head n Key Atom → Head n Key Atom
  | .done (.leaf a) => if M.tag a = .str then .abort a else .error
  | .done _ => .error
  | .request m v k => .request m v (fr :: k)
  | h => h

private theorem direct (v : Object n Key Atom) :
    Shows M (ArrowPackets.accept M .abort v) z ↔
      result M .abort (.done v) = z := by
  apply last_iff
  · cases v <;> simp only [result] <;> try trivial
    split <;> trivial
  · cases v <;> rfl

private theorem strict_iff (fr : Frame n Key Atom) (fin : Terminal z) (pass : Forwards fr)
    (value : ∀ v, Shows M (ArrowPackets.accept M fr v) z ↔
      Shows M (ArrowPackets.accept M .abort v) z) :
    Shows M (.chain x fr) z ↔
      ∃ h, Shows M x h ∧ Terminal h ∧ result M fr h = z := by
  rw [under fr fin]
  apply exists_congr
  intro h
  apply and_congr_right
  intro _
  apply and_congr_right
  intro seen
  cases h with
  | done v =>
    rw [ArrowPackets.push,finish,value,direct]
    cases v <;> rfl
  | request m v k =>
    rw [ArrowPackets.push,finish,pass,result]
    exact last_iff (seen := rfl) trivial
  | step _ => contradiction
  | error | abort => rfl

theorem call_iff (fin : Terminal z) :
    Shows M (ArrowPackets.call M .abort x) z ↔
      ∃ h, Shows M x h ∧ Terminal h ∧ result M .abort h = z :=
  strict_iff .abort fin (fun _ _ _ => rfl) (fun _ => Iff.rfl)

def pending (i : Nat) (env : Link.Jobs n Key Atom) : Frame n Key Atom :=
  .letE (.app (.var (i+1)) (.var 0)) env

private theorem resume_iff {env : Link.Jobs n Key Atom} {i : Nat}
    (slot : env[i]? = some (.value .abort)) (fin : Terminal z) (v : Object n Key Atom) :
    Shows M (ArrowPackets.accept M (pending i env) v) z ↔
      Shows M (ArrowPackets.accept M .abort v) z := by
  let jobs : Link.Jobs n Key Atom := .value v :: env
  let f : Frame n Key Atom := .apply (.eval (.var 0) jobs)
  rw [step_iff (y := .chain (.eval (.var (i+1)) jobs) f) fin rfl,
      step_iff (y := .chain (.value .abort) f) fin
        (by simp [next,ArrowPackets.enter,jobs,slot,ArrowPackets.push]),
      step_iff (y := .chain (.eval (.var 0) jobs) .abort) fin rfl,
      step_iff (y := .chain (.value v) .abort) fin rfl,
      step_iff fin (show next M (.chain (.value v) .abort) =
        .step (ArrowPackets.accept M .abort v) from rfl)]

/-- Executing the source term in any actual environment with the
builtin at the declared index. The slot equality identifies this
particular function since several functions can share its type. -/
theorem source_iff {env : Link.Jobs n Key Atom} {i : Nat}
    (slot : env[i]? = some (.value .abort)) (arg : Term n Key Atom) (fin : Terminal z) :
    Shows M (.eval (applyAt i arg) env) z ↔
      ∃ h, Shows M (.eval arg env) h ∧ Terminal h ∧ result M (pending i env) h = z := by
  rw [step_iff (y := .chain (.eval arg env) (pending i env)) fin rfl]
  exact strict_iff _ fin (fun _ _ _ => rfl) (resume_iff slot fin)

omit [DecidableEq Key] in
private theorem terminal_result (fr : Frame n Key Atom) (seen : Terminal h) :
    Terminal (result M fr h) := by
  cases h with
  | done v =>
    cases v <;> simp only [result] <;> try trivial
    split <;> trivial
  | step _ => contradiction
  | _ => trivial

/-- No forced termination. An argument with no visible observation
still runs silently under the strict source application, and conversely. -/
theorem silent_iff {env : Link.Jobs n Key Atom} {i : Nat}
    (slot : env[i]? = some (.value .abort)) (arg : Term n Key Atom) :
    (¬ ∃ h, Shows M (.eval (applyAt i arg) env) h ∧ Terminal h) ↔
      (¬ ∃ h, Shows M (.eval arg env) h ∧ Terminal h) := by
  apply not_congr
  constructor
  · rintro ⟨z,shown,fin⟩
    obtain ⟨h,path,visible,_⟩ := (source_iff slot arg fin).mp shown
    exact ⟨_,path,visible⟩
  · rintro ⟨h,path,fin⟩
    have seen := terminal_result (M := M) (pending i env) fin
    exact ⟨_,(source_iff slot arg seen).mpr ⟨_,path,fin,rfl⟩,seen⟩

/-- The argument may suspend many times, and each resumption is an
independent strict application to the rest of that computation. -/
theorem reply_iff {env : Link.Jobs n Key Atom} {i : Nat}
    (slot : env[i]? = some (.value .abort)) (k : List (Frame n Key Atom))
    (v : Object n Key Atom) (fin : Terminal z) :
    Shows M (plug (pending i env :: k) v) z ↔
      ∃ h, Shows M (plug k v) h ∧ Terminal h ∧ result M (pending i env) h = z :=
  strict_iff _ fin (fun _ _ _ => rfl) (resume_iff slot fin)

theorem diagnostic (path : Shows M x (.abort msg)) : M.tag msg = .str := by
  generalize eq : Head.abort msg = z at path
  induction path with
  | here e => exact Abort.string (e.trans eq.symm)
  | later _ _ ih => exact ih eq

/-- No frame can turn a fatal outcome into a value, a request or a
call to an arm. This also covers a stack installed by a resumption. -/
theorem uncaught (stack : List (Frame n Key Atom)) (path : Shows M x (.abort msg)) :
    Shows M (attach stack x) (.abort msg) := by
  generalize eq : Head.abort msg = z at path
  induction path with
  | here e => exact .here ((lift_abort M _ (e.trans eq.symm)).trans eq)
  | later head _ ih => exact .later (lift_step M _ head) (ih eq)

omit [DecidableEq Key] in
theorem no_input (i : Input n Key Atom) : interact M (.abort msg) i = none := by
  cases i <;> rfl

omit [DecidableEq Key] in
theorem no_feed (i : Feed n Key Atom) : feed M (.abort msg) i = none := by
  cases i <;> rfl

theorem abort_iff (s : State n Key Atom) :
    Shows M s.read (.abort msg) ↔ Reaches M s (.abort msg) := by
  constructor
  · intro seen
    obtain ⟨pulse,path,eq⟩ := (terminal_iff s (M := M) (h := .abort msg) trivial).mp seen
    cases pulse <;> rw [Pulse.read] at eq <;> try contradiction
    cases eq
    exact path
  · intro path
    exact path.project

/-- A handler or continuation cannot produce a different observation,
even given a different step budget. -/
theorem only_diagnostic {stack : List (Frame n Key Atom)}
    (path : Shows M x (.abort msg)) (fin : Terminal z) :
    Shows M (attach stack x) z ↔ z = .abort msg := by
  have unique {a : Job n Key Atom} {u : Head n Key Atom} (shown : Shows M a u)
      (last : Terminal u) (other : Shows M a z) : z = u := by
    induction shown with
    | here e => exact ((last_iff last e).mp other).symm
    | later e _ ih => exact ih last ((step_iff fin e).mp other)
  exact ⟨unique (uncaught stack path) trivial, fun eq => eq.symm ▸ uncaught stack path⟩

theorem never_returns {api : OperationPackets.Interface n Key Atom}
    {row : RecursiveRows.SetRow n Key} {v : Object n Key Atom}
    (arg : Typed M api (.base .str,row) x)
    (path : Walk M api (ArrowPackets.call M .abort x) y) :
    ¬ Shows M y (.done v) := by
  intro shown
  obtain ⟨_,reach,head⟩ := shown.path path
  have bottom := reach.preserve (fun k => Abort.evaluate (arg k))
  have no := (done head).mp (bottom 1)
  rw [Member,valid] at no
  exact no

variable (R : Image.Runtime n Key)

theorem image_iff (s : State n Key Word) (a : Word) :
    Shows (Image.machine R.lib) s.read (.abort a) ↔
      ∃ extra, Image.drive R extra s = .abort a := by
  rw [Image.terminal_iff R s (h := .abort a) trivial]
  apply exists_congr
  intro extra
  cases Image.drive R extra s <;> simp [Pulse.read]

theorem text (s : State n Key Word) {m : Nat} {a : Word}
    (h : Image.drive R m s = .abort a) : ∃ d, a = .str d := by
  have ok := diagnostic ((image_iff R s a).mpr ⟨m,h⟩)
  change Image.tag a = .str at ok
  cases a <;> first | contradiction | exact ⟨_,rfl⟩

omit [DecidableEq Key] in
theorem no_response (i : Feed n Key Word) (a : Word) :
    Image.feed R (.abort a) i = none := by
  cases i <;> rfl

theorem sticky {extra : Nat} {s : State n Key Word} {a : Word}
    (seen : Image.drive R extra s = .abort a) (k : Nat) :
    Image.drive R (extra + k + 1) s = .abort a := by
  rw [Image.split,seen]
  rfl

variable {env : List (Work n Key Word)} {i : Nat}

omit [DecidableEq Key] in
private theorem found (slot : env[i]? = some (.value .abort)) :
    (env.map Work.read)[i]? = some (.value .abort) := by
  rw [List.getElem?_map,slot]
  simp [Work.read, Item.read]

/-- This statement compares two executions of the actual code image.
It includes requests, including the changed stack when the message
itself suspends, as well as malformed and non-terminating inputs. -/
theorem image_source_iff (slot : env[i]? = some (.value .abort)) (arg : Term n Key Word)
    {out : Head n Key Word} (fin : Terminal out) :
    (∃ m, (Image.drive R m ⟨.eval (applyAt i arg) env,[]⟩).read = out) ↔
      ∃ m, let observed := (Image.drive R m ⟨.eval arg env,[]⟩).read
           Terminal observed ∧
             result (Image.machine R.lib) (pending i (env.map Work.read)) observed = out := by
  rw [← Image.terminal_iff R _ fin,read_fresh,Work.read,source_iff (found slot) arg fin]
  constructor
  · rintro ⟨h,seen,last,same⟩
    obtain ⟨m,eq⟩ := (Image.terminal_iff R ⟨.eval arg env,[]⟩ last).mp
      (by rw [read_fresh,Work.read]; exact seen)
    refine ⟨m,?_⟩
    simp only [eq]
    exact ⟨last,same⟩
  · rintro ⟨m,last,same⟩
    have reached := Image.drive_exact R m ⟨.eval arg env,[]⟩
    rw [read_fresh,Work.read] at reached
    exact ⟨_,reached,last,same⟩

/-- Every installed window, including an active handler, is bypassed.
This statement works before and after re-entering a stored stack. -/
theorem image_uncaught {s : State n Key Word} {m : Nat} {a : Word}
    (seen : Image.drive R m s = .abort a) (outer : Stack n Key Word) :
    ∃ k, Image.drive R k ⟨s.focus, s.stack ++ outer⟩ = .abort a := by
  apply (image_iff R _ _).mp
  have original := (image_iff R s a).mpr ⟨_,seen⟩
  simp only [State.read,active,List.reverse_append,saved,List.flatMap_append,attach_append]
  exact uncaught _ original

theorem image_strict (slot : env[i]? = some (.value .abort)) (arg : Term n Key Word)
    {m : Nat} {d : String} (value : Image.drive R m ⟨.eval arg env,[]⟩ = .done (.leaf (.str d)))
    (outer : Stack n Key Word) :
    ∃ k, Image.drive R k ⟨.eval (applyAt i arg) env,outer⟩ = .abort (.str d) := by
  obtain ⟨k,seen⟩ := (image_source_iff R slot arg (out := .abort (.str d)) trivial).mpr
    ⟨m,by rw [value,Pulse.read,Item.read]; exact ⟨trivial,rfl⟩⟩
  have exactHead : Image.drive R k ⟨.eval (applyAt i arg) env,[]⟩ = .abort (.str d) := by
    cases eq : Image.drive R k ⟨.eval (applyAt i arg) env,[]⟩ <;>
      rw [eq,Pulse.read] at seen <;> try contradiction
    cases seen; rfl
  exact image_uncaught R exactHead outer

/-- Diagnostics can terminate a transcript but cannot occur as an
intermediate observation awaiting input. -/
theorem no_more {log : Transcript n Key Atom} (ok : Reference M log x h)
    (i : Input n Key Atom) : (.abort msg,i) ∉ log := by
  induction log generalizing x with
  | nil => simp
  | cons turn log ih =>
    obtain ⟨t,a⟩ := turn
    obtain ⟨_,_,_,sent,moves⟩ := ok
    intro member
    cases member with
    | head => rw [no_input] at sent; contradiction
    | tail _ m => exact ih moves m

theorem image_no_more {s : State n Key Word} {log : Transcript n Key Word}
    {out : Head n Key Word} (ok : Image.Dialogue R log s out) (i : Input n Key Word) (a : Word) :
    (.abort a,i) ∉ log :=
  no_more ((Image.dialogue_iff R log s out).mp ok) i

open DictionaryParameters (Decls Assignment)
open OperationPackets (Protocol)
open InfiniteOperationalCorrespondence (CoreComp)
open Session (Call)
open Assurance (Source query)
open Abort (provide)

variable {δ : Decls n Key Atom} {p : Protocol Key Atom α}
    {src : Source n Key Atom α} {left right : List (Call n Key Atom α)}
    {published : QualifiedExecution.Scheme n Key α}
    {σ : Assignment n Key α} {c : CoreComp n Key}

theorem sound {cut : Nat} {env : Link.Jobs n Key Atom}
    (valid : DictionaryParameters.ValidDecls δ)
    (ok : Assurance.compile δ M p (provide src) cut (left.map Call.query)
      (right.map Call.query) = some published)
    (typed : QualifiedExecution.Instance δ published σ c)
    (outer : Link.Outer δ σ M p σ.nominal (query src).ctx env) :
    Windows.Guarantee δ M p (provide src) left right published σ c (.value .abort :: env) :=
  implement (Abort.sound valid ok typed outer)

theorem image_sound {cut : Nat} {env : Link.Jobs n Key Word}
    {δ : Decls n Key Word} {lib : Image.Library n Key} {p : Protocol Key Word α}
    {src : Source n Key Word α} {left right : List (Call n Key Word α)}
    (valid : DictionaryParameters.ValidDecls δ)
    (ok : Assurance.compile δ (Image.machine lib) p (provide src) cut (left.map Call.query)
      (right.map Call.query) = some published)
    (typed : QualifiedExecution.Instance δ published σ c)
    (outer : Link.Outer δ σ (Image.machine lib) p σ.nominal (query src).ctx env) :
    Image.Guarantee δ lib p (provide src) left right published σ c (.value .abort :: env) :=
  Image.implement (sound valid ok typed outer)

end Yulang.UnifiedInference.ArrowPackets.Windows.Fatal
