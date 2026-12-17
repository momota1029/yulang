import Yulang.MeasuredRequest
import Yulang.RequestDispatch

/-!
Top-level guarantee for looking up an effect request.

* `Specification` asks which **occurrence** of a clause is eligible. Its
  predicates are about the permitted handlers, earlier clauses and the
  initial transfer history. It mentions no loop, table check or trace.
* `resolve` computes that occurrence by two forward scans. It visits the
  physical links newest first and the immutable stack innermost first.
* `correct` is unconditional on this input domain. `withRoutes` relates
  compressed links to a supplied table and its original transfers.

The input is a decoded request, including the catalog's parent, grants
and the actual stack windows. This theorem does not type a source term
or prove that lowering or evaluation produced those inputs.
-/
namespace Yulang.HandlerLookup

open CallbackDenial (GrantStep GrantSource Token grantToken allows grantSelection)
open RequestCrossing (Frame State advance)
open MeasuredRequest (View Agrees init step walk cursor Winner Skipped Earliest fromLinks)
open RequestDispatch (Stop dispatch)

structure Request where
  op : Nat
  parent : Nat
  hidden : List Nat
  guards : List Nat
  sources : List GrantSource

/-- The preceding prefix is empty for a fresh send. A failed guard or
a failed pattern can restart within the current frame. -/
def view (q : Request) : View :=
  init q.hidden q.guards (fromLinks q.parent q.sources)

structure Specification (op start : Nat) (v : View) (fs : List Frame) (out : Stop) : Prop where
  selected : ∀ c, out.choice = some c ↔ Winner op start v fs c
  forwarded : out.choice = none ↔ Skipped op start v fs
  occurrence : ∀ before f after, fs = before ++ f :: after → ∀ c,
    out.seen = before.length + 1 ∧ out.choice = some c ↔
      Skipped op start v before ∧ Earliest op (cursor start before) (walk op v before) f c
  retained : Agrees out.state (walk op v (fs.take out.seen))
  within : out.seen ≤ fs.length
  exhausted : out.choice = none → out.seen = fs.length

/-- A denial encountered later during this scan is older. The initial
candidate is the current closure, including its tail stamp. -/
def installation (parent root : Nat) (links : List GrantStep) : Token :=
  links.foldl (fun last x => if allows parent x.2.1 then last else grantToken x)
    ((links.head?.map grantToken).getD (root, none))

def begin (q : Request) : State :=
  ⟨q.hidden, q.guards, q.sources.map fun x =>
    (x.1, some (installation q.parent x.2.1 x.2.2))⟩

def resolve (q : Request) (fs : List Frame) : Stop :=
  dispatch q.op 0 (begin q) fs

theorem earliest (parent root : Nat) (links : List GrantStep) :
    installation parent root links = grantSelection parent root links := by
  rw [← CallbackDenial.project_exact, CallbackDenial.selected, ← CallbackDenial.scan_exact]
  simp only [installation, CallbackDenial.scan, List.foldl_map, CallbackDenial.current,
    List.head?_map, Option.map_map]
  have same : (fun (b : Token) (x : GrantStep) =>
      if CallbackDenial.denies parent (CallbackDenial.project parent x) then
        CallbackDenial.token (CallbackDenial.project parent x) else b) =
      (fun b x => if allows parent x.2.1 then b else grantToken x) := by
    funext b x
    cases h : allows parent x.2.1 <;>
      simp [CallbackDenial.denies, CallbackDenial.project, h, CallbackDenial.token, grantToken]
  rw [same]
  rfl

theorem starts (q : Request) : Agrees (begin q) (view q) := by
  refine ⟨fun _ => .rfl, fun _ => .rfl, ?_⟩
  intro owner w
  rw [CallbackDenial.cross_iff]
  simp only [begin, view, init, fromLinks, CallbackDenial.Eligible, List.mem_map,
    earliest, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨_, ⟨⟨d,root,links⟩, mem, rfl⟩, rfl, hit⟩
    exact ⟨root, links, mem, hit _ rfl⟩
  · rintro ⟨root, links, mem, hit⟩
    exact ⟨_, ⟨(owner, root, links), mem, rfl⟩, rfl, by simpa using hit⟩

/-- The last state is the prefix through the chosen frame, or the full
transformation when every frame forwarded the request. -/
theorem cut (op start : Nat) (s : State) (fs : List Frame) (seen : Nat) :
    let r := RequestDispatch.loop op start s seen fs
    seen ≤ r.seen ∧ r.state = (fs.take (r.seen - seen)).foldl (advance op) s ∧
       (r.choice = none → r.seen = seen + fs.length) := by
  induction fs generalizing start s seen with
  | nil => simp [RequestDispatch.loop]
  | cons head rest ih =>
    simp only [RequestDispatch.loop]
    cases h : ClauseCursor.probe op start (advance op s head) head with
    | some c => simp
    | none =>
      obtain ⟨le,live,all⟩ := ih 0 (advance op s head) (seen+1)
      generalize hx : RequestDispatch.loop op 0 (advance op s head) (seen+1) rest = r at *
      rw [show r.seen - seen = (r.seen - (seen+1)) + 1 by omega]
      refine ⟨Nat.le_trans (Nat.le_succ seen) le, ?_, ?_⟩
      · simpa using live
      · intro miss
        rw [all miss,List.length_cons]
        omega

theorem stream {v : View} {s : State} (agreement : Agrees s v) (op start : Nat)
    (fs : List Frame) : Specification op start v fs (dispatch op start s fs) := by
  have exactSearch := MeasuredRequest.search_exact agreement op start fs
  have parts := cut op start s fs 0
  simp only [Nat.sub_zero, Nat.zero_add] at parts
  refine ⟨?_, ?_, ?_, ?_, ?_, parts.2.2⟩
  · rw [RequestDispatch.equivalent]
    exact exactSearch.choice
  · rw [RequestDispatch.equivalent]
    exact exactSearch.exhausted
  · rintro before f after rfl c
    rw [RequestDispatch.equivalent]
    simpa [RequestDispatch.collapse] using MeasuredRequest.choice_at agreement op start before f after c
  · rw [dispatch, parts.2.1]
    exact agreement.walk _ _
  · rw [RequestDispatch.equivalent]
    simpa [RequestDispatch.collapse] using exactSearch.size

theorem correct (q : Request) (frames : List Frame) :
    Specification q.op 0 (view q) frames (resolve q frames) :=
  stream (starts q) q.op 0 frames

/-- No return from a rejected clause recomputes the already crossed
windows. The caller can discard that prefix for the next lookup. -/
theorem retry {op start : Nat} {fs : List Frame} {v : View} {out : Stop}
    (ok : Specification op start v fs out) (remaining : List Frame) (cursor : Nat) :
    Specification op cursor (walk op v (fs.take out.seen)) remaining
      (dispatch op cursor out.state remaining) :=
  stream ok.retained op cursor remaining

theorem withRoutes (q : Request) (frames : List Frame)
    (paths : List (GrantSource × CallbackTransferHistory.Route))
    (supplied : q.sources = paths.map Prod.fst)
    (valid : MeasuredRequest.routesValid q.parent paths = true) :
    Specification q.op 0
      (init q.hidden q.guards (MeasuredRequest.fromRoutes q.parent paths))
      frames (resolve q frames) := by
  rw [MeasuredRequest.fromRoutes_eq valid, ← supplied]
  exact correct q frames

end Yulang.HandlerLookup
