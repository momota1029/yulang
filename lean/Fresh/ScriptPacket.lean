import Fresh.EffectTrace

/-! §5.1–5.5. A request carries a reference to its already evaluated
    fields. Compile field selection to a frozen vector and a projection
    per field. The target arm receives the unwrapped continuation. -/
namespace Fresh.Effect.Packet

variable {F V A B : Type} {n w : Nat}

structure Layout (F : Type) (w : Nat) where
  field : Fin w → F
  slot : F → Fin w

def Valid (l : Layout F w) : Prop := ∀ f, l.field (l.slot f) = f

def pack (l : Layout F w) (v : F → V) : Vector V w :=
  ⟨(List.ofFn fun i => v (l.field i)).toArray, by rw [List.size_toArray,List.length_ofFn]⟩

def read (l : Layout F w) (v : Vector V w) (f : F) := v[(l.slot f).val]

theorem restore {l : Layout F w} (h : Valid l) (v : F → V) :
    read l (pack l v) = v := by
  funext f
  simp only [read,pack,Vector.getElem_mk,List.getElem_toArray,List.getElem_ofFn,Fin.eta,h f]

theorem criterion (l : Layout F w) :
    (∀ v : F → F, read l (pack l v) = v) ↔ Valid l := by
  refine ⟨fun eq f => ?_, fun h v => restore h v⟩
  simpa only [read,pack,Vector.getElem_mk,List.getElem_toArray,List.getElem_ofFn,Fin.eta,id_eq] using congrFun (eq id) f

theorem slots (l : Layout F w) (v : F → V) :
    (pack l v).toArray.size = w := (pack l v).size_toArray

/-- At each send site the field expressions may have been evaluated in a
    different order. Only the selected packet is decoded at a handler. -/
def run (o : Mark n) (values : Nat → F → V) (guard : (F → V) → Bool)
    (ret : A → Trace n B) (arm : (F → V) → (Nat → Trace n A) → Trace n B) :
    Trace n A → Trace n B
  | .ret a => ret a
  | .ask p i k =>
    if p = o ∧ guard (values i) then arm (values i) k
    else .ask p i fun y => run o values guard ret arm (k y)

def compiled (o : Mark n) (layout : Nat → Layout F w) (store : Nat → Vector V w)
    (guard : (F → V) → Bool) (ret : A → Trace n B)
    (arm : (F → V) → (Nat → Trace n A) → Trace n B) (t : Trace n A) :=
  let decode := fun i => read (layout i) (store i)
  t.handle o (guard ∘ decode) ret (arm ∘ decode)

theorem compile (o : Mark n) (layout : Nat → Layout F w) (valid : ∀ i, Valid (layout i))
    (values : Nat → F → V) (guard : (F → V) → Bool) (ret : A → Trace n B)
    (arm : (F → V) → (Nat → Trace n A) → Trace n B) (t : Trace n A) :
    compiled o layout (fun i => pack (layout i) (values i)) guard ret arm t =
      run o values guard ret arm t := by
  unfold compiled
  simp only [Function.comp_def,restore (valid _)]
  induction t with
  | ret => rfl
  | ask p i k ih =>
    rw [Trace.handle,run]
    split
    · rfl
    · exact congrArg (Trace.ask p i) (funext ih)

def Accept (o : Mark n) (values : Nat → F → V) (guard : (F → V) → Bool)
    (ret : A → Trace n B) (arm : (F → V) → (Nat → Trace n A) → Trace n B)
    (row : Row n) (post : B → Prop) : Trace n A → Prop
  | .ret a => (ret a).Fits row post
  | .ask p i k =>
    if p = o ∧ guard (values i) then (arm (values i) k).Fits row post
    else row p ∧ ∀ y, Accept o values guard ret arm row post (k y)

theorem exact (o : Mark n) (layout : Nat → Layout F w) (valid : ∀ i, Valid (layout i))
    (values : Nat → F → V) (guard : (F → V) → Bool) (ret : A → Trace n B)
    (arm : (F → V) → (Nat → Trace n A) → Trace n B) (row : Row n) (post : B → Prop)
    (t : Trace n A) :
    (compiled o layout (fun i => pack (layout i) (values i)) guard ret arm t).Fits row post ↔
      Accept o values guard ret arm row post t := by
  rw [compile o layout valid]
  induction t with
  | ret => rfl
  | ask p i k ih =>
    rw [run,Accept]
    split
    · rfl
    · simp only [Trace.Fits,ih]

end Fresh.Effect.Packet
