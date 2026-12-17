import Yulang.WindowByteRun

/-!
# Exact simulation with erasure of physical window boundaries

A well-formed machine state can be observed after any positive
number of pulses. Its readback, including any diagnostic and all
nested continuations, is determined by the same flat job as before.
No assumption about termination or typability is needed.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical

open Image (Word tag truth)
open Byte (Addr PC Op Entry)
open Windows (attach attach_append attach_one lift_step lift_error lift_abort)

variable {n : Nat} {Key : Type}

theorem reply_eq (k : Saved n Key) (v : Item n Key) (s : Stack n Key) :
    (reply k v s).read = attach (s.cells.map Cell.read) (plug (readSaved k) v.read) := by
  simp only [reply,State.read,Work.read,Storage.Stack.restore_eq,List.map_append,
    attach_append,saved_eq]
  rfl

theorem Item.lookup_eq (i : Nat) (v : Item n Key) :
    (v.lookup i).map Item.read = v.read.lookup i := by
  cases v with
  | record j x tail =>
    by_cases h : i = j
    · simp [lookup,read,Object.lookup,h]
    · simp only [lookup,read,Object.lookup,h,ite_false]
      exact lookup_eq i tail
  | _ => simp [lookup,read,Object.lookup]

theorem enter_eq (env : List (Work n Key)) (a : Addr n Key Word) :
    (enter env a.fetch).read = ArrowPackets.enter (env.map Work.read) a.read := by
  rw [← a.fetch_eq]
  cases a.fetch with
  | var i =>
    simp only [enter,Op.map,Op.attach,Op.term,ArrowPackets.enter,List.getElem?_map]
    cases env[i]? <;> simp [Work.read]
  | _ => simp [enter,Op.map,Op.attach,Op.term,ArrowPackets.enter,Work.read,Item.read,Cell.read]

variable (R : Runtime n Key)

theorem globals_eq : R.globals.map Work.read =
    Image.references (Image.slots R.table.tree.lib) := by
  simp [R.installed,handles,Image.references,Image.slots,Bytecode.Runtime.tree,
    Function.comp_def,Work.read,Item.read]

theorem invoke_eq (h : Word) (x : Work n Key) :
    (invoke R h x).read = (Image.machine R.table.tree.lib).invoke h x.read := by
  simp only [invoke,Image.machine,← Bytecode.target_eq]
  cases Bytecode.target R.table h <;> simp [Work.read,globals_eq]

theorem call_eq (v : Item n Key) (x : Work n Key) :
    (call R v x).read = ArrowPackets.call (Image.machine R.table.tree.lib) v.read x.read := by
  cases v <;> simp [call,ArrowPackets.call,Item.read,Work.read,Cell.read,invoke_eq]

theorem accept_eq (s : Stack n Key) (f : Cell n Key) (v : Item n Key) :
    (accept R s f v).read = attach (s.cells.map Cell.read)
      (ArrowPackets.accept (Image.machine R.table.tree.lib) f.read v.read) := by
  cases f with
  | field i =>
    simp only [accept,ArrowPackets.accept,Cell.read,← Item.lookup_eq,State.read]
    cases v.lookup i <;> simp [Work.read]
  | resume k => rw [accept,reply_eq,Cell.read,ArrowPackets.accept]
  | branch | fst | snd | abort =>
    cases v <;> simp [accept,ArrowPackets.accept,Cell.read,Item.read,State.read,Work.read,
      apply_ite Work.read,Image.machine] <;> rfl
  | emit =>
    simp [accept,ArrowPackets.accept,State.read,Work.read,Cell.read,readSaved]
  | _ => simp [accept,ArrowPackets.accept,Cell.read,State.read,Work.read,Item.read,
      push_eq,attach_one,call_eq]

theorem feed_eq (p : Pulse n Key) (f : Feed n Key) :
    (feed R p f).map State.read =
      Windows.interact (Image.machine R.table.tree.lib) p.read (decode f) := by
  cases p <;> cases f <;> simp [feed,Windows.interact,Pulse.read,decode,call_eq,
    State.read,Storage.Stack.empty_eq,Item.read,reply,Storage.Stack.restore_eq,
    Work.read,saved_eq,attach,plug]

variable [DecidableEq Key]

theorem complete_spec (v : Item n Key) (s : Stack n Key) (vv : v.Valid) (vs : StackValid s) :
    (complete R v s).Valid ∧ (complete R v s).read =
      next (Image.machine R.table.tree.lib) (attach (s.cells.map Cell.read) (.value v.read)) := by
  have pop := vs.pop
  unfold complete
  cases e : s.pop <;> rw [e] at pop
  · refine ⟨vv,?_⟩
    rw [pop]; rfl
  · rename_i pair
    obtain ⟨f,t⟩ := pair
    obtain ⟨vt,vf,eq⟩ := pop
    refine ⟨accept_valid R vt vf vv,?_⟩
    rw [eq,List.map_append,List.map_singleton,attach_one,Pulse.read,accept_eq]
    exact (lift_step _ _ (by rw [next,next,ArrowPackets.push])).symm

theorem focus_spec (x : Work n Key) (s : Stack n Key) (vx : x.Valid) (vs : StackValid s) :
    (focus R x s).Valid ∧ (focus R x s).read =
      Flat.pulse (Image.machine R.table.tree.lib) x.read (s.cells.map Cell.read) := by
  cases vx with
  | value v =>
    rw [focus,Work.read,Flat.pulse]
    exact complete_spec R _ _ v vs
  | ask vd vk =>
    rw [focus,Work.read,Flat.pulse]
    exact dispatch_spec _ _ _ _ vd vk vs
  | @eval a env h =>
    rw [focus,Work.read,Flat.pulse,Pulse.read,State.read,enter_eq]
    exact ⟨⟨enter_valid _ h,vs⟩,(lift_step _ _ (by rw [next])).symm⟩
  | @code p env h =>
    rw [focus,Work.read,← p.fetch_eq]
    cases p.fetch with
    | finish e =>
      rw [Flat.pulse,Entry.read,Pulse.read,State.read,Work.read]
      exact ⟨⟨.eval h,vs⟩,(lift_step _ _ (by rw [next])).symm⟩
    | group e tail =>
      simp only [Flat.pulse,Entry.read,Pulse.read,State.read,Work.read,push_eq,
        List.map_append,List.map_cons,List.map_nil,Cell.read,attach_one]
      exact ⟨⟨.fix h,vs.push (.group h)⟩,(lift_step _ _ (by rw [next])).symm⟩
  | fix h =>
    simp only [focus,Flat.pulse,Work.read,Pulse.read,State.read,List.map_cons]
    exact ⟨⟨.eval (EnvValid.cons (.fix h) h),vs⟩,(lift_step _ _ (by rw [next])).symm⟩
  | frame a b =>
    rw [focus,Work.read,Flat.pulse]
    simpa only [push_eq,List.map_append,List.map_singleton] using focus_spec _ _ a (vs.push b)
  | stuck =>
    rw [focus,Work.read,Flat.pulse,Pulse.read]
    exact ⟨trivial,(lift_error _ _ (by rw [next])).symm⟩
  | abort =>
    rw [focus,Work.read,Flat.pulse]
    split
    next str => exact ⟨trivial,(lift_abort _ _ (by simp [next,Image.machine,str])).symm⟩
    next bad => exact ⟨trivial,(lift_error _ _ (by simp [next,Image.machine,bad])).symm⟩

theorem tick_spec (s : State n Key) (vs : s.Valid) :
    (tick R s).Valid ∧ (tick R s).read =
      Flat.pulse (Image.machine R.table.tree.lib) s.read [] := by
  rw [State.read,Flat.attached,List.nil_append]
  exact focus_spec R _ _ vs.1 vs.2

theorem drive_spec (extra : Nat) (s : State n Key) (vs : s.Valid) :
    (drive R extra s).Valid ∧ (drive R extra s).read =
      Flat.drive (Image.machine R.table.tree.lib) extra s.read := by
  induction extra generalizing s with
  | zero => exact tick_spec R s vs
  | succ m ih =>
    obtain ⟨valid,eq⟩ := tick_spec R s vs
    rw [drive,Flat.drive,← eq]
    cases h : tick R s <;> rw [h] at valid
    · exact ⟨valid,rfl⟩
    · exact ⟨valid,rfl⟩
    · exact ih _ valid
    · exact ⟨valid,rfl⟩
    · exact ⟨valid,rfl⟩

/-- Compare any array state with any logical state having the same
ordinary job. The suspended physical state is again well-formed. -/
theorem drive_eq (extra : Nat) {s : State n Key} {t : Bytecode.State n Key}
    (valid : s.Valid) (same : s.read = t.tree.read) :
    (drive R extra s).read = (Bytecode.drive R.table extra t).tree.read := by
  rw [(drive_spec R extra s valid).2,Flat.drive_eq,same]

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical
