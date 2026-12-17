import Yulang.WindowByteEagerAssurance

/-!
# The data accepted by the direct driver

No frame is hidden in a closure, delayed argument, outstanding request
or stored continuation. This invariant covers *all* cells of each
retained array, including dead cells outside its live window. It does
not require well-typed terms or even well-formed slice bounds.

The return cells below have exactly the delayed operand shape used
by the physical reader. In particular both branches have a single
shared environment. An ask job starts with a raw key and no stack.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Eager

open Directed (raw)
variable {n : Nat} {Key : Type}

mutual
inductive BareItem : Item n Key → Prop where
  | leaf {a} : BareItem (.leaf a)
  | pair {x y} : BareItem x → BareItem y → BareItem (.pair x y)
  | emptyRecord : BareItem .emptyRecord
  | record {i x t} : BareItem x → BareItem t → BareItem (.record i x t)
  | variant {i x} : BareItem x → BareItem (.variant i x)
  | closure {body env} : (∀ v ∈ env, BareWork v) → BareItem (.closure body env)
  | resume {k} : BareSaved k → BareItem (.resume k)
  | external {h} : BareItem (.external h)
  | abort : BareItem .abort

inductive BareWork : Work n Key → Prop where
  | value {v} : BareItem v → BareWork (.value v)
  | ask {i d} : BareItem d → BareWork (.ask (raw i) d [])
  | eval {e env} : (∀ v ∈ env, BareWork v) → BareWork (.eval e env)
  | code {p env} : (∀ v ∈ env, BareWork v) → BareWork (.code p env)
  | fix {e env} : (∀ v ∈ env, BareWork v) → BareWork (.fix e env)
  | stuck : BareWork .stuck
  | abort {d} : BareWork (.abort d)

inductive BareCell : Cell n Key → Prop where
  | group {p env} : (∀ v ∈ env, BareWork v) → BareCell (.group p env)
  | apply {x env} : (∀ v ∈ env, BareWork v) → BareCell (.apply (.eval x env))
  | letE {e env} : (∀ v ∈ env, BareWork v) → BareCell (.letE e env)
  | branch {x y env} : (∀ v ∈ env, BareWork v) →
      BareCell (.branch (.eval x env) (.eval y env))
  | left {x env} : (∀ v ∈ env, BareWork v) → BareCell (.left (.eval x env))
  | right {x} : BareItem x → BareCell (.right x)
  | fst : BareCell .fst
  | snd : BareCell .snd
  | first {i t env} : (∀ v ∈ env, BareWork v) → BareCell (.first i (.eval t env))
  | rest {i x} : BareItem x → BareCell (.rest i x)
  | field {i} : BareCell (.field i)
  | variant {i} : BareCell (.variant i)
  | emit {i} : BareCell (.emit i)
  | resume {k} : BareSaved k → BareCell (.resume k)
  | abort : BareCell .abort
  | boundary {b} : BareCell (.boundary b)
  | handle {i r a env} : (∀ v ∈ env, BareWork v) → BareCell (.handle i r a env)

inductive BareSaved : Saved n Key → Prop where
  | mk {k} : (∀ w ∈ k, ∀ f ∈ w.frames, BareCell f) → BareSaved k
end


def BareStack (s : Stack n Key) : Prop :=
  BareSaved s.old.toList ∧ ∀ f ∈ s.fresh, BareCell f

def BareState (s : State n Key) := BareWork s.focus ∧ BareStack s.stack

def BarePulse : Pulse n Key → Prop
  | .done x => BareItem x
  | .request _ d k => BareItem d ∧ BareSaved k
  | .step t => BareState t
  | .error | .abort _ => True

def BareFeed : Feed n Key → Prop
  | .answer v => BareItem v
  | .callResult x | .callPayload x | .callResume x => BareWork x

def BareEnv (env : Env n Key) := ∀ x ∈ env, BareWork x

theorem BareEnv.nil : BareEnv (n := n) (Key := Key) [] := by simp [BareEnv]

theorem BareEnv.cons {x : Work n Key} {env : Env n Key}
    (a : BareWork x) (b : BareEnv env) : BareEnv (x::env) := by
  intro y mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact a
  · exact b _ h

theorem BareEnv.append {xs ys : Env n Key} (a : BareEnv xs) (b : BareEnv ys) :
    BareEnv (xs ++ ys) :=
  fun x h => (List.mem_append.mp h).elim (a x) (b x)

theorem BareEnv.get {env : Env n Key} (h : BareEnv env) (i : Nat) :
    BareWork (env[i]?.getD .stuck) := by
  cases eq : env[i]? with
  | none => exact .stuck
  | some x => exact h x (List.mem_of_getElem? eq)

theorem BareSaved.nil : BareSaved (n := n) (Key := Key) [] := ⟨by simp⟩

theorem BareStack.empty : BareStack (n := n) (Key := Key) .empty :=
  ⟨.nil,by simp [Storage.Stack.empty]⟩

variable {s t : Stack n Key} {k : Saved n Key} {w : Storage.Window (Cell n Key)}
    {f : Cell n Key}

theorem BareSaved.cons (h : BareSaved k) (a : ∀ f ∈ w.frames, BareCell f) :
    BareSaved (w::k) := by
  obtain ⟨old⟩ := h
  constructor
  intro u mem
  rcases List.mem_cons.mp mem with rfl | b
  · exact a
  · exact old _ b

theorem BareSaved.inside (h : BareSaved k) (a : ∀ f ∈ w.frames, BareCell f) :
    BareSaved (w.inside k) := by
  rw [Storage.Window.inside]
  split
  · exact h
  · exact h.cons a

theorem BareStack.saved (h : BareStack s) : BareSaved s.parts := by
  obtain ⟨⟨old⟩,fresh⟩ := h
  constructor
  intro w mem
  rw [Storage.Stack.parts,Storage.Stack.seal] at mem
  rcases List.mem_append.mp mem with b | b
  · exact old _ b
  · split at b
    · contradiction
    · cases List.mem_singleton.mp b
      exact fresh

theorem BareStack.restore (h : BareStack s) (b : BareSaved k) :
    BareStack (s.restore k) := by
  obtain ⟨old⟩ := h.saved
  obtain ⟨more⟩ := b
  refine ⟨⟨?_⟩,by simp [Storage.Stack.restore]⟩
  rw [Storage.Stack.restore]
  simp only [Array.toList_append,Storage.Stack.old_frozen]
  intro u m
  exact (List.mem_append.mp m).elim (old _) (more _)

theorem BareStack.push (h : BareStack s) (a : BareCell f) :
    BareStack (s.push f) := by
  refine ⟨h.1,?_⟩
  intro g m
  simp only [Storage.Stack.push,Array.mem_push] at m
  rcases m with m | rfl
  · exact h.2 _ m
  · exact a

theorem BareStack.delimiter (h : BareStack s) (a : BareCell f) :
    BareStack (s.delimiter f) :=
  BareStack.push (s := s.freeze) ⟨by rw [Storage.Stack.old_frozen]; exact h.saved,
    by simp [Storage.Stack.fresh_frozen]⟩ a

theorem BareStack.of_saved (h : BareSaved s.parts) : BareStack s := by
  obtain ⟨all⟩ := h
  refine ⟨⟨fun u m => all u (List.mem_append_left _ m)⟩,?_⟩
  by_cases e : s.fresh.size = 0
  · simp [Array.size_eq_zero_iff.mp e]
  · have live : (⟨s.fresh,0,s.fresh.size⟩ : Storage.Window (Cell n Key)) ∈ s.parts := by
      rw [Storage.Stack.parts,Storage.Stack.seal,ite_eq_right e]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    exact all _ live

theorem BareStack.cut (h : BareStack s) (found : s.cut = some (w,t)) :
    BareStack t ∧ ∀ g ∈ w.frames, BareCell g := by
  obtain ⟨all⟩ := h.saved
  rw [Storage.Stack.cut_some found] at all
  exact ⟨.of_saved ⟨fun u m => all _ (List.mem_append_left _ m)⟩,all _ (by simp)⟩

private theorem back {α : Type} {xs : Array α} {x : α} (e : xs.back? = some x) :
    x ∈ xs := Array.mem_of_getElem? (by rwa [← Array.back?_eq_getElem?])

private theorem shrink {α : Type} {xs : Array α} {x : α} (m : x ∈ xs.pop.toList) :
    x ∈ xs.toList := by
  rw [Array.toList_pop,List.dropLast_eq_take] at m
  exact List.mem_of_mem_take m

theorem BareStack.pop (h : BareStack s) (found : s.pop = some (f,t)) :
    BareCell f ∧ BareStack t := by
  unfold Storage.Stack.pop at found
  obtain ⟨⟨old⟩,fresh⟩ := h
  cases e : s.fresh.back? <;> rw [e] at found
  case some g =>
    cases found
    exact ⟨fresh _ (back e),⟨⟨old⟩,fun u m =>
      fresh _ (Array.mem_def.mpr (shrink (Array.mem_def.mp m)))⟩⟩
  cases b : s.old.back? with
  | none => rw [b] at found; contradiction
  | some a =>
    have all := old a (Array.mem_def.mp (back b))
    cases z : a.frames[a.hi-1]? with
    | none =>
      simp [b,z] at found
    | some g =>
      simp [b,z] at found
      obtain ⟨rfl,rfl⟩ := found
      refine ⟨all _ (Array.mem_of_getElem? z),⟨⟨?_⟩,by simp⟩⟩
      intro u m
      split at m
      · exact old _ (shrink m)
      · rw [Array.toList_push] at m
        rcases List.mem_append.mp m with h | h
        · exact old _ (shrink h)
        · cases List.mem_singleton.mp h
          exact all

/-- Forwarding retains the original backing array. Capturing may drop
a delimiter by raising the low endpoint of a saved descriptor. -/
theorem bare_dispatch [DecidableEq Key] (m : Directed.Occurrence n Key)
    (d : Item n Key) (k : Saved n Key) (s : Stack n Key)
    (vd : BareItem d) (vk : BareSaved k) (vs : BareStack s) :
    BarePulse (dispatch m d k s) := by
  rw [dispatch]
  split
  · exact ⟨vd,vk⟩
  next w t cut =>
    obtain ⟨vt,live⟩ := vs.cut cut
    have more (x : Directed.Occurrence n Key) :=
      bare_dispatch x d (w::k) t vd (vk.cons live) vt
    cases eq : w.first with
    | none => trivial
    | some f =>
      have vf := live f (Array.mem_of_getElem? eq)
      cases vf <;> try exact more m
      case boundary b => exact more (b.transform m)
      case handle env =>
        dsimp only
        split
        · exact ⟨.eval (BareEnv.cons (.value vd)
            (BareEnv.cons (.value (.resume (vk.inside live))) env)),vt⟩
        · exact more m
termination_by s.parts.length
decreasing_by apply Storage.Stack.cut_lt; assumption

theorem bare_globals (R : Runtime n Key) : BareEnv R.globals := by
  rw [R.installed]
  intro x mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact .value .external

theorem bare_normalize {x : State n Key} (h : BareState x) :
    normalize x = x := by
  obtain ⟨a,s⟩ := x
  obtain ⟨v,_⟩ := h
  cases v <;> rfl

theorem bare_pulse {h : Pulse n Key} (a : BarePulse h) : pulse h = h := by
  cases h with
  | step s => exact congrArg Pulse.step (bare_normalize a)
  | _ => rfl

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Eager
