import Yulang.WindowByteMachine

/-!
# A pulse-for-pulse correspondence on all valid addresses

No typing condition is needed here. The word in a closure or handler
may address a proper subtree. This matters on repeated resumptions
when the same code is present under different environments.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode

open Directed (Occurrence Capturable raw)
open Image (Word tag truth)
open Byte (Addr PC Op Entry)

variable {n : Nat} {Key : Type}

theorem push_eq (p : Plain n Key) (s : Stack n Key) :
    (push p s).map Segment.tree = Windows.push p.tree (s.map Segment.tree) := by
  cases s with
  | nil => simp [push,Windows.push,Segment.tree,Wall.tree]
  | cons g rest => cases g; simp [push,Windows.push,Segment.tree]

theorem reply_eq (k : Stack n Key) (v : Item n Key) (s : Stack n Key) :
    (reply k v s).tree = Windows.reply (k.map Segment.tree) v.tree (s.map Segment.tree) := by
  simp [reply,Windows.reply,restore,Windows.restore,State.tree,Work.tree]

theorem inside_eq (ps : List (Plain n Key)) (k : Stack n Key) :
    (inside ps k).map Segment.tree = Windows.inside (ps.map Plain.tree) (k.map Segment.tree) := by
  cases ps <;> simp [inside,Windows.inside,Segment.tree,Wall.tree]

def Selection.tree : Selection n Key → Windows.Selection n Key Word
  | .escape m k => .escape m (k.map Segment.tree)
  | .caught k a env s => .caught (k.map Segment.tree) a.read (env.map Work.tree) (s.map Segment.tree)

theorem act_eq (v : Item n Key) (u : Selection n Key) :
    (u.act v).tree = u.tree.act v.tree := by
  cases u <;> simp [Selection.tree,Selection.act,Windows.Selection.act,Pulse.tree,
    State.tree,Work.tree,Item.tree]

theorem dispatch_eq [DecidableEq Key] (m : Occurrence n Key) (k s : Stack n Key) :
    (dispatch m k s).tree = Windows.dispatch m (k.map Segment.tree) (s.map Segment.tree) := by
  induction s generalizing k m with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨ps,h⟩ := g
    cases h with
    | seam | boundary => simp only [dispatch,Windows.dispatch,Segment.tree,Wall.tree,List.map_cons,ih]
    | handle key ret arm env =>
      by_cases c : Capturable [key] m
      · simp only [dispatch,Windows.dispatch,Segment.tree,Wall.tree,List.map_cons,c,ite_true,
          Selection.tree,inside_eq]
      · simp only [dispatch,Windows.dispatch,Segment.tree,Wall.tree,List.map_cons,c,ite_false,ih]

theorem Item.lookup_eq (label : Nat) (v : Item n Key) :
    (v.lookup label).map Item.tree = v.tree.lookup label := by
  cases v with
  | record i x tail =>
    by_cases h : label = i
    · simp [lookup,tree,Windows.Item.lookup,h]
    · simp only [lookup,tree,Windows.Item.lookup,h,ite_false]
      exact Item.lookup_eq label tail
  | _ => simp [lookup,tree,Windows.Item.lookup]

theorem enter_eq (env : List (Work n Key)) (a : Addr n Key Word) :
    (enter env a.fetch).tree = Windows.enter (env.map Work.tree) a.read := by
  rw [← a.fetch_eq]
  cases a.fetch with
  | var i =>
    simp only [enter,Op.map,Op.attach,Op.term,Windows.enter,List.getElem?_map]
    cases env[i]? <;> simp [Work.tree]
  | _ => simp [enter,Op.map,Op.attach,Op.term,Windows.enter,Work.tree,Item.tree,Plain.tree,Wall.tree]

variable (R : Runtime n Key)

theorem target_eq (h : Word) :
    (target R h).map PC.read = Image.fetch R.tree.lib h := by
  cases h with
  | int i =>
    cases i <;> simp [target,Image.fetch,Runtime.tree,Array.getElem?_map]
  | _ => rfl

theorem invoke_eq (h : Word) (x : Work n Key) :
    (invoke R h x).tree = Image.invoke R.tree h x.tree := by
  rw [invoke,Image.invoke,← target_eq]
  cases target R h <;> simp [Work.tree,Runtime.tree]

theorem call_eq (v : Item n Key) (x : Work n Key) :
    (call R v x).tree = Image.call R.tree v.tree x.tree := by
  cases v <;> simp [call, Image.call, Item.tree, Work.tree, Plain.tree, invoke_eq]

theorem accept_eq (s : Stack n Key) (p : Plain n Key) (v : Item n Key) :
    (accept R s p v).tree = Image.accept R.tree (s.map Segment.tree) p.tree v.tree := by
  cases p with
  | field i =>
    simp only [accept,Image.accept,Plain.tree,← Item.lookup_eq,State.tree]
    cases v.lookup i <;> simp [Work.tree]
  | resume k => exact (reply_eq k v s).trans (by rw [Plain.tree,Image.accept])
  | branch | fst | snd | abort =>
    cases v <;> simp [accept, Image.accept, Plain.tree, Item.tree, State.tree, Work.tree,
      apply_ite Work.tree]
  | _ => simp [accept,Image.accept,Plain.tree,State.tree,Work.tree,Item.tree,push_eq,call_eq]

theorem complete_eq (v : Item n Key) (s : Stack n Key) :
    (complete R v s).tree = Image.complete R.tree v.tree (s.map Segment.tree) := by
  induction s with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨ps,h⟩ := g
    cases ps with
    | nil =>
      cases h with
      | seam => simp only [complete,Image.complete,Segment.tree,Wall.tree,List.map_cons,List.map_nil,ih]
      | _ => simp [complete,Image.complete,Segment.tree,Wall.tree,Pulse.tree,State.tree,Work.tree]
    | cons p ps =>
      simp only [complete,Image.complete,Segment.tree,List.map_cons,Pulse.tree,accept_eq]

variable [DecidableEq Key]

theorem focus_eq (x : Work n Key) (s : Stack n Key) :
    (focus R x s).tree = Image.focus R.tree x.tree (s.map Segment.tree) := by
  cases x with
  | value v => rw [focus,Work.tree,Image.focus,complete_eq]
  | ask m d k => rw [focus,Work.tree,Image.focus,act_eq,dispatch_eq]
  | eval a env => simp [focus,Work.tree,Image.focus,Pulse.tree,State.tree,enter_eq]
  | code p env =>
    rw [focus,Work.tree,← p.fetch_eq]
    cases p.fetch <;> simp [Entry.read,Image.focus,Pulse.tree,State.tree,Work.tree,
      push_eq,Plain.tree]
  | fix => simp [focus,Work.tree,Image.focus,Pulse.tree,State.tree]
  | frame y p => rw [focus, Work.tree, Image.focus, focus_eq y _, push_eq]
  | «seal» y w =>
    rw [focus,Work.tree,Image.focus,focus_eq y _,List.map_cons,Segment.tree,List.map_nil]
  | stuck => rw [focus,Work.tree,Pulse.tree,Image.focus]
  | abort a =>
    rw [focus,Work.tree,Image.focus]
    split <;> rfl

theorem tick_eq (s : State n Key) :
    (tick R s).tree = Image.tick R.tree s.tree := focus_eq R _ _

theorem drive_eq (extra : Nat) (s : State n Key) :
    (drive R extra s).tree = Image.drive R.tree extra s.tree := by
  induction extra generalizing s with
  | zero => exact tick_eq R s
  | succ i ih =>
    rw [drive,Image.drive,← tick_eq]
    cases tick R s with
    | step t => exact ih t
    | _ => rfl

omit [DecidableEq Key] in
theorem feed_eq (h : Pulse n Key) (f : Feed n Key) :
    (feed R h f).map State.tree = Image.feed R.tree h.tree (intent f) := by
  cases h <;> cases f <;>
    simp only [feed,Image.feed,intent,Pulse.tree,Option.map_some,Option.map_none]
  all_goals first
    | exact congrArg some (reply_eq _ _ [])
    | simp [State.tree,call_eq,Item.tree]

theorem drive_exact (extra : Nat) (s : State n Key) :
    Shows (Image.machine R.tree.lib) s.tree.read (drive R extra s).tree.read := by
  rw [drive_eq]
  exact Image.drive_exact _ _ _

theorem terminal_iff (s : State n Key) {h : Head n Key Word} (fin : Terminal h) :
    Shows (Image.machine R.tree.lib) s.tree.read h ↔
      ∃ extra, (drive R extra s).tree.read = h := by
  simp only [drive_eq,Image.terminal_iff _ _ fin]

theorem failure_iff (s : State n Key) :
    Shows (Image.machine R.tree.lib) s.tree.read .error ↔ ∃ extra, drive R extra s = .error := by
  rw [Image.failure_iff R.tree s.tree]
  apply exists_congr
  intro extra
  rw [← drive_eq]
  cases drive R extra s <;> simp [Pulse.tree]

theorem silent_iff (s : State n Key) :
    (¬ ∃ h, Shows (Image.machine R.tree.lib) s.tree.read h ∧ Terminal h) ↔
      ∀ extra, ∃ t, drive R extra s = .step t := by
  rw [Image.silent_iff]
  apply forall_congr'
  intro extra
  rw [← drive_eq]
  cases drive R extra s <;> simp [Pulse.tree]

/-- Compare actual exchanges, including saved higher-order payloads
and jobs supplied after the program has been assembled. -/
def Dialogue : Transcript n Key Word → State n Key → Head n Key Word → Prop
  | [], s, h => Terminal h ∧ ∃ extra, (drive R extra s).tree.read = h
  | (h,i) :: rest, s, z => Terminal h ∧ ∃ extra f t,
      (drive R extra s).tree.read = h ∧ decode (intent f) = i ∧ feed R (drive R extra s) f = some t ∧
      Dialogue rest t z

theorem dialogue_eq (log : Transcript n Key Word) (s : State n Key) (z : Head n Key Word) :
    Dialogue R log s z ↔ Image.Dialogue R.tree log s.tree z := by
  induction log generalizing s with
  | nil => simp only [Dialogue,drive_eq,Image.Dialogue]
  | cons hi rest ih =>
    obtain ⟨h,i⟩ := hi
    rw [Dialogue,Image.Dialogue]
    constructor
    · rintro ⟨fin,m,f,t,h1,h2,reply,path⟩
      refine ⟨fin,m,intent f,t.tree,?_,h2,?_,(ih t).mp path⟩
      · rwa [← drive_eq]
      · rw [← drive_eq,← feed_eq,reply]; rfl
    · rintro ⟨fin,m,f,t,h1,h2,reply,path⟩
      have step := feed_eq R (drive R m s) (send f)
      rw [intent_send,drive_eq,reply] at step
      obtain ⟨u,hit,rfl⟩ := Option.map_eq_some_iff.mp step
      refine ⟨fin,m,send f,u,?_,?_,hit,(ih u).mpr path⟩
      · rwa [drive_eq]
      · rwa [intent_send]

theorem dialogue_iff (log : Transcript n Key Word) (s : State n Key) (z : Head n Key Word) :
    Dialogue R log s z ↔ Reference (Image.machine R.tree.lib) log s.tree.read z := by
  rw [dialogue_eq,Image.dialogue_iff]

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode
