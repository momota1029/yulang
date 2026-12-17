import Yulang.WindowPayments
import Yulang.PendingBarriers
import Yulang.RestoredFrames

/-!
# Permission-bearing suspended snapshots and their local inverse

The VM compiler retains snapshotted offers only for scopes relevant to
a current or suspended delimiter. It restores one stage per credit, by
identity. We retain each particular grant in the checker and validate
agreement at each erasure. The runtime stores only the barrier identity.

The correctness statements quantify over existing signed occurrences,
arbitrary placements of the same coordinate, and latent values. They
describe transport of the suspended stages. Establishing that every
source invocation gave rise to exactly these stages is separate.
-/

namespace Yulang.WindowPermissions.Recovery

open Directed OperationalTyping
open UnifiedInference.SignedHandler (cross back)

structure Stage where
  edge : Entry
  outside : List Frame
deriving DecidableEq

def installations (past : List Stage) (current : List Frame) : List (List Nat) :=
  (current ++ past.flatMap Stage.outside).map Frame.installed

def retained (past : List Stage) (current : List Frame) (ws : History) : History :=
  PendingBarriers.retain (installations past current) ws

def narrow (w : Entry) (f : Frame) : Frame :=
  if f.installed.contains w.1 then {f with grant := f.grant.meet w.2} else f

/-- The last update is immaterial. The new stage stores the offer
immediately *before* crossing its own barrier. -/
def stages : History → List Stage → List Frame → List Stage
  | [], past, _ => past
  | w :: ws, past, fs => stages ws (⟨w, fs⟩ :: past) (fs.map (narrow w))

def suspend (past : List Stage) (current : List Frame) (ws : History) : List Stage :=
  stages (retained past current ws) past current

theorem entries (ws : History) (past : List Stage) (fs : List Frame) :
    (stages ws past fs).map Stage.edge = ws.reverse ++ past.map Stage.edge := by
  induction ws generalizing past fs with
  | nil => rfl
  | cons w ws ih => simp [stages, ih]

theorem head (past : List Stage) (fs : List Frame) (pre rest : History) (w : Entry) :
    stages (pre ++ w :: rest) past fs =
      stages rest (⟨w, pre.foldl (fun v x => v.map (narrow x)) fs⟩ :: stages pre past fs)
        ((pre.foldl (fun v x => v.map (narrow x)) fs).map (narrow w)) := by
  induction pre generalizing past fs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.foldl_cons, stages]
    exact ih _ _

theorem offers_at (live : List Nat) (ws : History) (fs : List Frame)
    (h : ∀ w ∈ ws, w.1 ∈ live) :
    ws.foldl (fun v x => v.map (narrow x)) fs =
      fs.map (fun f => f.update live ws) := by
  induction ws generalizing fs with
  | nil =>
    simp [Frame.update, compose]
  | cons w ws ih =>
    rw [List.foldl_cons, ih _ (fun x hx => h x (.tail _ hx)), List.map_map]
    apply List.map_congr_left
    intro f _
    have here := h w (.head _)
    by_cases inst : w.1 ∈ f.installed <;>
      simp [narrow, Frame.update, compose, RustVisibility.keep, RustVisibility.Guard.eval,
        here, inst]

variable {n : Nat} (coord : Nat → Fin n)

/-- Compute only the suspensions relevant to a current or older frame.
The caller supplies no liveness proof. The actual barrier selector
provides it, for each occurrence in newest-first order. -/
theorem retained_exact (past : List Stage) (fs : List Frame) (live : List Nat)
    (hs : History) {installed : List Nat} (here : installed ∈ installations past fs) :
    let ws := barriers live hs
    let short := path coord live installed (retained past fs ws)
    let full := path coord live installed ws
    cross short = cross full ∧ back short = back full := by
  let ws := barriers live hs
  have active : ∀ w ∈ permissions ws, w.1 ∈ live := by
    intro w h
    obtain ⟨w,mem,rfl⟩ := List.mem_map.mp h
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).1
  have eq : permissions (retained past fs ws) =
      PendingBarriers.retain (installations past fs) (permissions ws) := by
    simp only [permissions, retained, PendingBarriers.retain, List.filter_map]
    rfl
  change cross (path coord live installed (retained past fs ws)) = _ ∧
    back (path coord live installed (retained past fs ws)) = _
  simp only [path, eq]
  exact PendingBarriers.signed here active coord

def overlay (prior current : List Frame) :=
  prior ++ current.filter (fun f => !prior.any (fun old => old.owner == f.owner))

structure Outcome where
  past : List Stage
  rest : History
  frames : List Frame
deriving DecidableEq

/-- Existing snapshots precede new frames. Stop at the first unmatched
stage, even if the next one could be repaid. Grant mismatch at an actual
erasure fails the checker. -/
def recover : List Stage → History → List Frame → Option Outcome
  | [], cs, fs => some ⟨[],cs,fs⟩
  | g :: gs, cs, fs =>
    (pay g.edge [] cs).bind fun t =>
      if t.windows = [] then recover gs t.credits (overlay g.outside fs)
      else some ⟨g :: gs,cs,fs⟩

/-- The runtime stores the residual identities in Rust vector order.
Do not infer their permissions from these identities. -/
def check (past : List Stage) (cs : History) (fs : List Frame)
    (after : List Stage) (rest : List Nat) (result : List Frame) :=
  (recover past cs fs).any fun r =>
    decide (r.past = after ∧ r.rest.reverse.map Prod.fst = rest ∧ r.frames = result)

def entriesIn (relevant : Nat → Bool) (past : List Stage) (cs : History) : State :=
  let keep := fun w : Entry => relevant w.1
  ⟨(past.map Stage.edge).reverse.filter keep, cs.filter keep⟩

variable {A : Type} (a : Action A)

def restricted (relevant : Nat → Bool) : Action A where
  push x v := if relevant x.1 then a.push x v else v
  pop y v := if relevant y.1 then a.pop y v else v
  undo x y same eq v := by
    rw [same]
    cases relevant y.1
    · rfl
    exact a.undo x y same eq v
  commute x y v := by
    cases relevant x.1 <;> cases relevant y.1 <;> try rfl
    exact a.commute x y v

def replay (gs : List Stage) (cs : History) (v : A) :=
  gs.foldl (fun x g => a.push g.edge x) (a.outwards cs v)

theorem replay_exact {gs : List Stage} {cs : History} {fs : List Frame} {r : Outcome}
    (ok : recover gs cs fs = some r) (v : A) :
    replay a gs cs v = replay a r.past r.rest v := by
  induction gs generalizing cs fs with
  | nil =>
    obtain rfl := Option.some.inj ok
    rfl
  | cons g gs ih =>
    obtain ⟨t,paid,more⟩ := Option.bind_eq_some_iff.mp ok
    split at more
    · rename_i empty
      have eq := a.pay_exact paid v
      unfold Action.apply at eq
      rw [empty] at eq
      rw [← ih more, replay, List.foldl_cons, replay]
      exact congrArg (gs.foldl _) eq.symm
    obtain rfl := Option.some.inj more
    rfl

private theorem commuting (x : Entry) (cs : History) (v : A) :
    a.push x (a.outwards cs v) = a.outwards cs (a.push x v) := by
  induction cs with
  | nil => rfl
  | cons c _ ih =>
    simp only [Action.outwards, List.foldr_cons] at *
    rw [a.commute, ih]

theorem replay_at (relevant : Nat → Bool) (gs : List Stage) (cs : History) (v : A) :
    replay (restricted a relevant) gs cs v = a.apply (entriesIn relevant gs cs) v := by
  have eq : (restricted a relevant).outwards cs v =
      a.outwards (cs.filter (fun x => relevant x.1)) v := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      change (if relevant c.1 then a.pop c ((restricted a relevant).outwards cs v)
        else (restricted a relevant).outwards cs v) = _
      cases val : relevant c.1 <;>
        simp only [List.filter_cons, val, Bool.false_eq_true, ite_false, ite_true]
      · exact ih
      · exact congrArg (a.pop c) ih
  have h (xs : List Stage) (x : A) :
      xs.foldl (fun y g => (restricted a relevant).push g.edge y) x =
      a.inwards ((xs.map Stage.edge).reverse.filter (fun w => relevant w.1)) x := by
    induction xs generalizing x with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons, ih]
      cases val : relevant g.edge.1 <;>
        simp [Action.inwards, restricted, val]
  rw [replay, h, eq, Action.apply, entriesIn]
  dsimp only
  generalize (List.filter _ _ : History) = ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [Action.inwards, List.foldr_cons] at *
    rw [ih, commuting]

variable {gs : List Stage} {cs : History} {fs : List Frame} {r : Outcome}

theorem apply_exact (ok : recover gs cs fs = some r) (relevant : Nat → Bool) (v : A) :
    a.apply (entriesIn relevant gs cs) v = a.apply (entriesIn relevant r.past r.rest) v := by
  rw [← replay_at, ← replay_at]
  exact replay_exact _ ok _

/-- Both directions, for every input weight, including at reused
coordinates. Choose relevant scopes separately for each delimiter. -/
theorem signed (ok : recover gs cs fs = some r) (relevant : Nat → Bool) :
    let first := transport coord (entriesIn relevant gs cs)
    let last := transport coord (entriesIn relevant r.past r.rest)
    cross first = cross last ∧ back first = back last := by
  intro first last
  have eq : cross first = cross last := by
    funext o
    unfold first last
    rw [← WindowPermissions.apply_exact, ← WindowPermissions.apply_exact]
    exact apply_exact _ ok _ _
  refine ⟨eq, ?_⟩
  funext o
  rw [← UnifiedInference.SignedHandler.back_cross last (back first o), ← eq,
    UnifiedInference.SignedHandler.cross_back]

variable {Atom : Type} {s : Shape}

theorem latent (ok : recover gs cs fs = some r) (relevant : Nat → Bool)
    (t : Tree n Nat Atom s) :
    deliver coord (entriesIn relevant gs cs) t =
      deliver coord (entriesIn relevant r.past r.rest) t := by
  unfold deliver
  congr 1 <;> exact funext (apply_exact _ ok relevant)

abbrev Payload := Grant × List Nat
def frames (fs : List Frame) : RestoredFrames.Frames Payload :=
  fs.map (fun f => (f.owner, f.grant, f.installed))

def groups (gs : List Stage) : RestoredFrames.History Payload :=
  gs.map (fun g => ([g.edge.1], frames g.outside))

def vector (cs : History) := cs.reverse.map Prod.fst

private theorem single (x : Nat) (cs : History) :
    RestoredFrames.multisetPay [x] (vector cs) =
      if x ∈ cs.map Prod.fst then some ((cs.map Prod.fst).erase x).reverse else none := by
  unfold RestoredFrames.multisetPay vector
  rw [List.map_reverse, List.reverse_reverse]
  change Option.map _ (if x ∈ cs.map Prod.fst then some ((cs.map Prod.fst).erase x)
    else none) = _
  split <;> rfl

private theorem effect {w : Entry} {t : State} (ok : pay w [] cs = some t) :
    RestoredFrames.multisetPay [w.1] (vector cs) =
      if t.windows = [] then some (vector t.credits) else none := by
  rw [single]
  induction cs generalizing t with
  | nil =>
    obtain rfl := Option.some.inj ok
    simp
  | cons c cs ih =>
    rw [pay] at ok
    split at ok
    · rename_i eq
      split at ok
      · obtain rfl := Option.some.inj ok
        simp [eq, vector]
      contradiction
    rename_i ne
    obtain ⟨old,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    specialize ih h
    by_cases due : w.1 ∈ cs.map Prod.fst <;> by_cases paid : old.windows = [] <;>
      simp [ne, Ne.symm ne, due, paid, vector] at ih ⊢
    rw [ih]

private theorem merge (outer inner : List Frame) :
    frames (overlay outer inner) = RestoredFrames.overlay (frames outer) (frames inner) := by
  simp [overlay, frames, RestoredFrames.overlay, List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

theorem erase_grants (ok : recover gs cs fs = some r) :
    RestoredFrames.restore RestoredFrames.multisetPay (groups gs) (vector cs) (frames fs) =
      (groups r.past, vector r.rest, frames r.frames) := by
  induction gs generalizing cs fs with
  | nil =>
    obtain rfl := Option.some.inj ok
    rfl
  | cons g gs ih =>
    obtain ⟨t,paid,more⟩ := Option.bind_eq_some_iff.mp ok
    change RestoredFrames.restore RestoredFrames.multisetPay
      (([g.edge.1], frames g.outside) :: groups gs) (vector cs) _ = _
    rw [RestoredFrames.restore, effect paid]
    split at more
    · rename_i cleared
      rw [ite_eq_left cleared, ← ih more, merge]
    rename_i remain
    obtain rfl := Option.some.inj more
    rw [ite_eq_right remain]
    rfl

theorem measured {after : List Stage} {ids : List Nat} {result : List Frame}
    (ok : check gs cs fs after ids result = true) :
    RestoredFrames.restore RestoredFrames.multisetPay (groups gs) (vector cs) (frames fs) =
      (groups after, ids, frames result) ∧
    ∃ rest : History, vector rest = ids ∧
      ∀ relevant : Nat → Bool,
        let old := entriesIn relevant gs cs
        let new := entriesIn relevant after rest
        cross (transport coord old) = cross (transport coord new) ∧
        back (transport coord old) = back (transport coord new) ∧
        ∀ (Atom : Type) (s : Shape) (t : Tree n Nat Atom s),
          deliver coord old t = deliver coord new t := by
  rw [check, Option.any_eq_true] at ok
  obtain ⟨r,run,yes⟩ := ok
  obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true yes
  exact ⟨erase_grants run, r.rest, rfl, fun relevant =>
    ⟨(signed coord run relevant).1, (signed coord run relevant).2,
      fun _ _ => latent coord run relevant⟩⟩

/-- Project a measured stage back to its prefix of original offers. -/
theorem before (past actual : List Stage) (fs : List Frame) (live : List Nat) (hs : History)
    (seen : suspend past fs (barriers live hs) = actual)
    (pre rest : History) (w : Entry)
    (split : retained past fs (barriers live hs) = pre ++ w :: rest) :
    let snapshot := fs.map (fun f => f.update live pre)
    actual = stages rest (⟨w,snapshot⟩ :: stages pre past fs) (snapshot.map (narrow w)) := by
  have liveBefore : ∀ e ∈ pre, e.1 ∈ live := by
    intro e mem
    have retainedEntry : e ∈ retained past fs (barriers live hs) := by
      rw [split]
      exact List.mem_append_left _ mem
    have selected := (List.mem_filter.mp retainedEntry).1
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp selected).2).1
  subst actual
  rw [suspend, split, head, offers_at live pre fs liveBefore]

end Yulang.WindowPermissions.Recovery
