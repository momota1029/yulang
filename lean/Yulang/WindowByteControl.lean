import Yulang.WindowByteDemand

/-!
# Execute a pulse and a feed from the finite control tables

The planning phase has no access to a memory interpreter. The second
phase reads one demand and consumes its typed response. A table can
reject a call or an exchange, with different outcomes. An ill-shaped
call creates the stuck job. An unavailable exchange returns none.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Control

open Image (Word)
open Byte (Op Addr Entry PC)

variable {n : Nat} {Key : Type}
open Directed (Occurrence Capturable raw)

def returnTable := lookup₂ PlainTag.book ItemTag.book accept
def completeTable := lookup WallTag.book complete
def dispatchTable := lookup₂ WallTag.book boolean dispatch
def focusTable := lookup WorkTag.book focus
def feedTable := lookup₂ PulseTag.book FeedTag.book feed

def returnValue (s : Stack n Key) (p : Plain n Key) (v : Item n Key) : Transition n Key :=
  let op := returnTable (plainTag p) (itemTag v)
  match p, v, op with
  | .group a env, _, .BindGroup => .ready ⟨.code a (.value v :: env),s⟩
  | .apply x, _, cmd => applyCommand x s cmd v
  | .letE a env, _, .BindLet => .ready ⟨.eval a (.value v :: env),s⟩
  | .branch yes no, .leaf w, .Choose => .ready ⟨if Image.truth w then yes else no,s⟩
  | .left y, _, .EvalRight => .ready ⟨y,push (.right v) s⟩
  | .right x, _, .Pair => .ready ⟨.value (.pair x v),s⟩
  | .fst, .pair x _, .Fst => .ready ⟨.value x,s⟩
  | .snd, .pair _ y, .Snd => .ready ⟨.value y,s⟩
  | .first i rest, _, .EvalRest => .ready ⟨rest,push (.rest i v) s⟩
  | .rest i x, _, .Record => .ready ⟨.value (.record i x v),s⟩
  | .field i, _, .Field => .ready ⟨((v.lookup i).map Work.value).getD .stuck,s⟩
  | .variant i, _, .Variant => .ready ⟨.value (.variant i v),s⟩
  | .emit k, _, .Request => .ready ⟨.ask (raw k) v [],s⟩
  | .resume k, _, .Reply => .ready (reply k v s)
  | .abort, .leaf w, .Raise => .ready ⟨.abort w,s⟩
  | _, _, _ => .ready ⟨.stuck,s⟩

theorem return_eq (R : Runtime n Key) (s : Stack n Key) (p : Plain n Key) (v : Item n Key) :
    (returnValue s p v).run R = Bytecode.accept R s p v := by
  simp only [returnValue,returnTable,lookup₂_eq]
  cases p with
  | apply x =>
    have h := applyValue_eq R v x s
    simp only [applyValue,callRow,lookup_eq] at h
    exact h
  | branch | fst | snd | abort => cases v <;> rfl
  | _ => rfl

def finish (v : Item n Key) : Stack n Key → Plan n Key
  | [] => .observed (.done v)
  | .block (p :: ps) w :: rest => .next (returnValue (.block ps w :: rest) p v)
  | .block [] w :: rest =>
    match w, completeTable (wallTag w) with
    | .seam, .SkipSeam => finish v rest
    | .boundary _, .ExitBoundary => .observed (.step ⟨.value v,rest⟩)
    | .handle _ ret _ env, .HandleReturn => .observed (.step ⟨.eval ret (.value v :: env),rest⟩)
    | _, _ => .observed .error

theorem finish_eq (R : Runtime n Key) (v : Item n Key) (s : Stack n Key) :
    (finish v s).run R = Bytecode.complete R v s := by
  induction s with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨ps,w⟩ := g
    cases ps with
    | nil =>
      cases w <;> simp only [finish,completeTable,wallTag,lookup_eq,complete,Bytecode.complete]
      · exact ih
      · rfl
      · rfl
    | cons p ps =>
      rw [finish,Plan.run_next,Bytecode.complete,return_eq]

variable [DecidableEq Key]

/-- The second input to dispatch is recomputed at the current wall.
It is independent of the code table and of the skipped plain frames. -/
def visible (m : Occurrence n Key) : Wall n Key → Bool
  | .handle key .. => decide (Capturable [key] m)
  | _ => false

def search (m : Occurrence n Key) (k : Stack n Key) : Stack n Key → Selection n Key
  | [] => .escape m k
  | g@(.block ps w) :: rest =>
    match w, dispatchTable (wallTag w) (visible m w) with
    | .boundary b, .Transform => search (b.transform m) (g :: k) rest
    | .handle _ _ arm env, .Catch => .caught (inside ps k) arm env rest
    | _, _ => search m (g :: k) rest

theorem search_eq (m : Occurrence n Key) (k s : Stack n Key) :
    search m k s = Bytecode.dispatch m k s := by
  induction s generalizing k m with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨ps,w⟩ := g
    cases w with
    | seam | boundary =>
      simp only [search,dispatchTable,visible,wallTag,lookup₂_eq,dispatch,Bytecode.dispatch,ih]
    | handle key ret arm env =>
      by_cases here : Capturable [key] m <;>
        simp [search,dispatchTable,visible,wallTag,lookup₂_eq,dispatch,Bytecode.dispatch,here,ih]

/-- Frame and Seal recurse on a strict subjob. A single step may skip
many stack cells, but only the demand returned here may fetch code. -/
def schedule (x : Work n Key) (s : Stack n Key) : Plan n Key :=
  match x, focusTable (workTag x) with
  | .value v, .Complete => finish v s
  | .ask m d k, .Dispatch => .observed ((search m k s).act d)
  | .eval a env, .FetchTerm => .eval a env s
  | .code p env, .FetchGroup => .start p env s
  | .fix a env, .Unroll => .observed (.step ⟨.eval a (.fix a env :: env),s⟩)
  | .frame y p, .Push => schedule y (push p s)
  | .seal y h, .Seal => schedule y (.block [] h :: s)
  | .abort a, .CheckAbort => .observed (if Image.tag a = .str then .abort a else .error)
  | _, _ => .observed .error

theorem schedule_eq (R : Runtime n Key) (x : Work n Key) (s : Stack n Key) :
    (schedule x s).run R = Bytecode.focus R x s := by
  cases x <;> simp only [schedule,focusTable,workTag,lookup_eq,focus,Bytecode.focus]
  · exact finish_eq R _ _
  · rw [search_eq]; rfl
  · exact Plan.run_eval R _ _ _
  · exact Plan.run_start R _ _ _
  · rfl
  · exact schedule_eq R _ _
  · exact schedule_eq R _ _
  · rfl
  · rfl

def tick (R : Runtime n Key) (s : State n Key) :=
  (schedule s.focus s.stack).run R

theorem tick_eq (R : Runtime n Key) (s : State n Key) :
    tick R s = Bytecode.tick R s := schedule_eq _ _ _

/-- A memory implementation can supply just the selected cell and
the globals. The plan is independent of the library being queried. -/
theorem tick_local (s : State n Key) {R S : Runtime n Key}
    (globals : R.globals = S.globals)
    (hit : (schedule s.focus s.stack).need.read R = (schedule s.focus s.stack).need.read S) :
    Bytecode.tick R s = Bytecode.tick S s := by
  rw [← tick_eq, ← tick_eq, tick, tick, Plan.run, Plan.run, globals, hit]

def respond (h : Pulse n Key) (f : Feed n Key) : Option (Transition n Key) :=
  match h, f, feedTable (pulseTag h) (feedTag f) with
  | .request _ _ k, .answer v, .Answer => some (.ready (reply k v))
  | .done v, .callResult x, .ApplyResult => some (applyValue v x [])
  | .request _ d _, .callPayload x, .ApplyPayload => some (applyValue d x [])
  | .request _ _ k, .callResume x, .ApplyResume => some (applyValue (.resume k) x [])
  | _, _, _ => none

def exchange (R : Runtime n Key) (h : Pulse n Key) (f : Feed n Key) :=
  (respond h f).map (Transition.run R)

omit [DecidableEq Key] in
theorem exchange_eq (R : Runtime n Key) (h : Pulse n Key) (f : Feed n Key) :
    exchange R h f = Bytecode.feed R h f := by
  cases h <;> cases f <;>
    simp only [exchange,respond,feedTable,lookup₂_eq,pulseTag,feedTag,feed,Bytecode.feed,
      Option.map_some,Option.map_none,applyValue_eq]
  rfl

omit [DecidableEq Key] in
theorem abort_disabled (R : Runtime n Key) (d : Word) (f : Feed n Key) :
    exchange R (.abort d) f = none := by rw [exchange_eq]; cases f <;> rfl

def exchangeCost (h : Pulse n Key) (f : Feed n Key) :=
  ((respond h f).map fun t => t.need.count).getD 0

omit [DecidableEq Key] in
theorem exchange_bound (h : Pulse n Key) (f : Feed n Key) : exchangeCost h f ≤ 1 := by
  rw [exchangeCost]
  cases respond h f with
  | none => exact Nat.zero_le _
  | some t => exact t.need.bound

/-- Count reads from term, group or global function arrays. Stack,
environment, field and constant control table accesses are separate.
A suspended result carries the exact state for the next pulse. -/
def loop (R : Runtime n Key) : Nat → State n Key → Nat → Pulse n Key × Nat
  | 0, s, acc =>
    let p := schedule s.focus s.stack
    (p.run R,acc + p.need.count)
  | extra + 1, s, acc =>
    let p := schedule s.focus s.stack
    let total := acc + p.need.count
    match p.run R with
    | .step t => loop R extra t total
    | h => (h,total)

theorem loop_spec (R : Runtime n Key) (extra : Nat) (s : State n Key) (acc : Nat) :
    (loop R extra s acc).1 = Bytecode.drive R extra s ∧
      (loop R extra s acc).2 ≤ acc + extra + 1 := by
  induction extra generalizing s acc with
  | zero => exact ⟨tick_eq R s,Nat.add_le_add_left (schedule s.focus s.stack).need.bound acc⟩
  | succ m ih =>
    have bound := (schedule s.focus s.stack).need.bound
    simp only [loop,Bytecode.drive,schedule_eq,Bytecode.tick]
    cases Bytecode.focus R s.focus s.stack with
    | step t =>
      obtain ⟨same,reads⟩ := ih t (acc + (schedule s.focus s.stack).need.count)
      exact ⟨same,Nat.le_trans reads (by omega)⟩
    | _ => exact ⟨rfl,by dsimp only; omega⟩

def drive (R : Runtime n Key) (extra : Nat) (s : State n Key) := loop R extra s 0

theorem drive_spec (R : Runtime n Key) (extra : Nat) (s : State n Key) :
    (drive R extra s).1 = Bytecode.drive R extra s ∧ (drive R extra s).2 ≤ extra + 1 := by
  simpa only [drive,Nat.zero_add] using loop_spec R extra s 0

theorem tree_drive (R : Runtime n Key) (extra : Nat) (s : State n Key) :
    (drive R extra s).1.tree = Image.drive R.tree extra s.tree := by
  rw [(drive_spec R extra s).1,Bytecode.drive_eq]

open OperationPackets (Interface)
open InfiniteOperationalCorrespondence (CoreComp CoreType)
open DictionaryParameters (Assignment ValidDecls)
open Session (Client)

/-- Count instruction reads only. Even an ill-typed exchange has at
most one demand. The four safety premises are needed only for progress
and preservation. -/
def Prefix (R : Runtime n Key) (api : Interface n Key Word) :
    Nat → CoreComp n Key → State n Key → Prop
  | 0, _, _ => True
  | depth+1, c, s => ∀ extra,
    let (h,reads) := drive R extra s
    reads ≤ extra + 1 ∧ Observed R api c h ∧
    (∀ t, h = .step t → Prefix R api depth c t) ∧
    ∀ f, exchangeCost h f ≤ 1 ∧
      ∀ d, Legal R api c h f d →
        ∃ t, exchange R h f = some t ∧ Prefix R api depth d t

def SafePrefix (R : Runtime n Key) (api : Interface n Key Word) (depth : Nat)
    (result : Option (State n Key)) (a : CoreType n Key) (row : RecursiveRows.SetRow n Key) :=
  ∃ start, result = some start ∧ Prefix R api depth (a,row) start

theorem prefix_iff (R : Runtime n Key) (api : Interface n Key Word) (depth : Nat)
    (c : CoreComp n Key) (s : State n Key) :
    Prefix R api depth c s ↔ Bytecode.Prefix R api depth c s := by
  induction depth generalizing c s with
  | zero => rfl
  | succ depth ih =>
    rw [Prefix, Bytecode.Prefix]
    apply forall_congr'
    intro extra
    obtain ⟨same,reads⟩ := drive_spec R extra s
    simp only [same,reads,exchange_bound,exchange_eq,ih,true_and]

theorem sound {α : Type} {Δ : Certified.Declarations n Key α}
    {Γ : Certified.Context n Key α} {e : Certified.Expr n Key}
    {σ : Assignment n Key α} {env : Certified.Env n Key}
    {I : Certified.Output n Key α} {c : CoreComp n Key}
    {left right : List (Client n Key Word α)} {cut : Nat} (depth : Nat)
    (valid : ValidDecls Δ.dictionaries)
    (ok : Certified.infer Δ Γ e left right cut = some I)
    (instanceOf : Certified.Instance Δ σ I.scheme c)
    (given : Certified.EnvRel Δ Γ σ env) :
    let code := lower Δ.dictionaries I.code
    SafePrefix code.runtime (Δ.protocol.eval σ.outer) depth (run Δ code σ env) c.1 c.2 := by
  obtain ⟨s,hit,good⟩ := Bytecode.sound depth valid ok instanceOf given
  exact ⟨s,hit,(prefix_iff _ _ _ _ _).mpr good⟩

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Control
