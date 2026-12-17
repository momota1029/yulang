import Yulang.WindowBytePhysicalCost

/-!
# Matching arbitrary finite logs to physical schedules

Observation erases closures but the simulation invariant keeps their
complete contents. The next command may therefore call a closure or
continuation that was just observed as an opaque token. No typing or
successful-exchange assumption appears here. The only invariant is
that arrays in loaded values are valid representations.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Trace

open Image (Word)
open Replay (Value Output Measurement)

variable {n : Nat} {Key : Type}

def item : Item n Key → Value
  | .leaf w => .leaf w
  | .pair x y => .pair (item x) (item y)
  | .emptyRecord => .emptyRecord
  | .record i x r => .record i (item x) (item r)
  | .variant i x => .variant i (item x)
  | .closure .. => .closure
  | .resume .. => .resume
  | .external i => .external i
  | .abort => .abort

def payload : Object n Key Word → Value
  | .leaf w => .leaf w
  | .pair x y => .pair (payload x) (payload y)
  | .emptyRecord => .emptyRecord
  | .record i x r => .record i (payload x) (payload r)
  | .variant i x => .variant i (payload x)
  | .closure .. => .closure
  | .resume .. => .resume
  | .external i => .external i
  | .abort => .abort

def inspect : Pulse n Key → Output Key
  | .done x => .done (item x)
  | .request m x _ => .request m.key (List.ofFn m.weights) (item x)
  | .step _ => .step
  | .error => .error
  | .abort w => .abort w

def observe : Head n Key Word → Output Key
  | .done x => .done (payload x)
  | .request m x _ => .request m.key (List.ofFn m.weights) (payload x)
  | .step _ => .step
  | .error => .error
  | .abort w => .abort w


theorem item_read (x : Item n Key) : item x = payload x.read := by
  cases x <;> simp only [item,Item.read,payload]
  · next x y => rw [item_read x,item_read y]
  · next i x r => rw [item_read x,item_read r]
  · next i x => rw [item_read x]

theorem logical_read (x : Windows.Item n Key Word) :
    Replay.payload x = payload x.read := by
  cases x <;> simp only [Replay.payload,Windows.Item.read,payload]
  · next x y => rw [logical_read x,logical_read y]
  · next i x r => rw [logical_read x,logical_read r]
  · next i x => rw [logical_read x]

theorem inspect_read (p : Pulse n Key) : inspect p = observe p.read := by
  cases p <;> simp only [inspect,observe,Pulse.read,item_read]

theorem observe_read (q : Windows.Pulse n Key Word) : Replay.observe q = observe q.read := by
  cases q <;> simp only [Replay.observe,observe,Windows.Pulse.read,logical_read]

variable {p : Pulse n Key} {q : Bytecode.Pulse n Key}
variable {f : Option (Feed n Key)} {g : Option (Bytecode.Feed n Key)}

theorem inspect_eq (eq : Matches p q) : inspect p = Replay.inspect q := by
  rw [inspect_read,eq.2,Replay.inspect_tree,observe_read]

def Good (f : Option (Feed n Key)) := ∀ a, f = some a → FeedValid a

def Aligned (f : Option (Feed n Key)) (g : Option (Bytecode.Feed n Key)) :=
  Good f ∧ f.map decode = g.map (Windows.decode ∘ intent)

theorem exchange_eq (eq : Matches p q) (inputs : Aligned f g) :
    exchangeCost p f = Replay.cost q g := by
  rw [exchange_count,eq.2,inputs.2,Meter.exchange_count]

theorem advance_eqv (R : Runtime n Key) (eq : Matches p q) (inputs : Aligned f g) :
    Option.Rel Related (advance R p f) (Replay.advance R.table q g) := by
  obtain ⟨vf,same⟩ := inputs
  obtain ⟨vp,read⟩ := eq
  cases f <;> cases g <;> simp only [Option.map_none,Option.map_some,Function.comp_apply]
    at same <;> try contradiction
  · cases p <;> cases q <;>
      simp only [Pulse.read,Bytecode.Pulse.tree,Windows.Pulse.read] at read <;>
      first | exact .none | contradiction | exact .some ⟨vp,Head.step.inj read⟩
  · rename_i a b
    have via := feed_image R read (Option.some.inj same)
    rw [← Bytecode.feed_eq,Option.map_map] at via
    rw [advance_eq,Replay.advance,Control.exchange_eq]
    cases pa : feed R p a <;> cases qb : Bytecode.feed R.table q b <;>
      rw [pa,qb] at via <;> first | exact .none | contradiction | skip
    exact .some ⟨feed_valid R vp (vf _ rfl) pa,Option.some.inj via⟩

theorem continues_eq (R : Runtime n Key) (eq : Matches p q) (inputs : Aligned f g) :
    (advance R p f).isSome = (Replay.advance R.table q g).isSome := by
  rcases options (advance_eqv R eq inputs) with ⟨a,b⟩ | ⟨_,_,a,b,_⟩ <;> rw [a,b] <;> rfl

structure Turn (n : Nat) (Key : Type) where
  extra : Nat
  input : Option (Feed n Key)

inductive Schedule :
    List (Turn n Key) → List (Replay.Turn n Key) → Prop where
  | nil : Schedule [] []
  | cons {a b pre post steps} : Aligned a b → Schedule pre post →
      Schedule (⟨steps,a⟩::pre) (⟨steps,b⟩::post)

def load (t : Replay.Turn n Key) : Turn n Key :=
  ⟨t.extra,t.input.map (fun a => send (Windows.decode (intent a)))⟩

def exportTurn (t : Turn n Key) : Replay.Turn n Key :=
  ⟨t.extra,t.input.map (fun a => Bytecode.send (Windows.translate (decode a)))⟩

/-- Every replay schedule can be executed on physical data. -/
theorem loads (turns : List (Replay.Turn n Key)) : Schedule (turns.map load) turns := by
  induction turns with
  | nil => exact .nil
  | cons t ts ih =>
    obtain ⟨m,a⟩ := t
    apply Schedule.cons _ ih
    cases a <;> simp [Aligned,Good,send_valid,decode_send]

/-- Every representable physical schedule has a logical counterpart.
This includes programs deliberately trying to answer a value or a trap. -/
theorem exports (turns : List (Turn n Key)) (good : ∀ t ∈ turns, Good t.input) :
    Schedule turns (turns.map exportTurn) := by
  induction turns with
  | nil => exact .nil
  | cons t ts ih =>
    obtain ⟨m,a⟩ := t
    refine .cons ⟨good _ (List.mem_cons_self ..),?_⟩
      (ih (fun t h => good t (List.mem_cons_of_mem _ h)))
    cases a <;> simp [intent_send,Windows.decode_translate]

variable (R : Runtime n Key) [DecidableEq Key]

/-- Construct observations by executing the physical demands directly.
No term, environment or saved continuation is expanded for the log. -/
def measure : List (Turn n Key) → Option (State n Key) → List (Measurement Key)
  | [], _ | _::_, none => []
  | t::ts, some s =>
    let (p,gas) := drive R t.extra s
    let more := advance R p t.input
    ⟨⟨inspect p,more.isSome⟩,gas,exchangeCost p t.input⟩ :: measure ts more

theorem measure_eq {xs : List (Turn n Key)} {ys : List (Replay.Turn n Key)}
    {s : Option (State n Key)} {t : Option (Bytecode.State n Key)}
    (plan : Schedule xs ys) (rep : Option.Rel Related s t) :
    measure R xs s = Replay.measure R.table ys t := by
  induction plan generalizing s t with
  | nil => rfl
  | @cons a b pre post m inputs _ ih =>
    cases rep with
    | none => rfl
    | @some u v h =>
      obtain ⟨eq,gas,_⟩ := drive_spec R m h
      change Matches (drive R m u).1 (Control.drive R.table m v).1 at eq
      change (drive R m u).2 = (Control.drive R.table m v).2 at gas
      simp only [measure,Replay.measure]
      rw [inspect_eq eq,continues_eq R eq inputs,exchange_eq eq inputs,gas,
        ih (advance_eqv R eq inputs)]

theorem correspondence (turns : List (Replay.Turn n Key))
    {s : State n Key} {t : Bytecode.State n Key} (rep : Related s t) :
    measure R (turns.map load) (some s) = Replay.measure R.table turns (some t) :=
  measure_eq R (loads turns) (.some rep)

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Trace
