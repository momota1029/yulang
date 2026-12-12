import Fresh.NominalCase

/-! Evaluating a constructor preserves its nominal key. Its argument may
    suspend before the key is inspected. An escaping function may also
    perform effects each time a caller invokes it. -/
namespace Fresh.Effect.Branch.Nominal
variable {n : Nat}

inductive Datum (n : Nat) where
  | null
  | data (v : Value)
  | fn (g : Escape.FunctionValue n)

abbrev Result (n : Nat) := Option (Key × Datum n)

def wrap {α : Type} (k : Key) (f : α → Datum n) (v : Option α) : Trace n (Result n) :=
  .ret (v.map fun x => (k,f x))

def choose {α : Type} (a b : Trace n (Option α)) : Option Value → Trace n (Option α)
  | some (.bit test) => if test then a else b
  | _ => .ret none

def Subject.run : Subject n → Trace n (Result n)
  | .null k => .ret (some (k,.null))
  | .data k x => (x.run {}).bind (wrap k .data)
  | .fn k f => f.run.bind (wrap k .fn)
  | .branch test a b => (test.run {}).bind (choose a.run b.run)

inductive Holds (d : Decl) (u : Uses) (a : Info n) (k : Key) : Datum n → Prop where
  | null : d.field k = some none → Holds d u a k .null
  | data {i t v} : d.field k = some (some i) → (i,t) ∈ a.values →
      point v ∈ t → Holds d u a k (.data v)
  | fn {i s} {g : Escape.FunctionValue n} :
      d.field k = some (some i) → (i,s) ∈ a.functions →
      (∀ v, point v ∈ need u i → s.OK (g v)) → Holds d u a k (.fn g)

def Post (d : Decl) (u : Uses) (a : Info n) (r : Result n) :=
  ∃ k v, r = some (k,v) ∧ Holds d u a k v

theorem Post.mono {d u} {a b : Info n} {r} (ok : Post d u a r)
    (vals : ∀ p ∈ a.values, p ∈ b.values) (fns : ∀ p ∈ a.functions, p ∈ b.functions) :
    Post d u b r := by
  obtain ⟨k,v,rfl,h⟩ := ok
  refine ⟨_,_,rfl,?_⟩
  cases h with
  | null e => exact .null e
  | data e m hit => exact .data e (vals _ m) hit
  | fn e m hit => exact .fn e (fns _ m) hit

theorem map_ok {α β : Type} {t : Trace n α} {p : α → Prop} {row : Row n} {q : β → Prop}
    {f : α → Trace n β} (h : t.Fits row p) (ok : ∀ v, p v → (f v).Fits row q) :
    (t.bind f).Fits row q :=
  (Trace.Fits.bind h ok).mono (fun _ m => m.elim id id) (fun _ => id)

theorem Build.safe {d u} {x : Subject n} {a} (h : Build d u x a) :
    x.run.Fits (denotes a.row) (Post d u a) := by
  have init : Valid (n := n) {} {} := by simp [Valid]
  induction h with
  | null e => exact ⟨_,_,rfl,.null e⟩
  | data e t =>
    apply map_ok (Term.safety _ t init)
    rintro _ ⟨v,rfl,m⟩
    exact ⟨_,_,rfl,.data e (.head _) m⟩
  | fn e t =>
    apply map_ok (Escape.safe t)
    rintro _ ⟨g,rfl,ok⟩
    exact ⟨_,_,rfl,.fn e (.head _) ok⟩
  | @branch test s l r a b ty bits _ _ il ir =>
    rw [Subject.run]
    apply map_ok ((test.safety ty init).mono (t := denotes (Info.branch s a b).row)
      (fun _ m => List.mem_append_left _ m) (fun _ => id))
    rintro _ ⟨v,rfl,m⟩
    have bit := bits _ m
    cases v with
    | bit v =>
      cases v
      · exact ir.mono (fun _ h => List.mem_append_right _ (List.mem_append_right _ h))
          (fun _ p => p.mono (fun _ => List.mem_append_right _) (fun _ => List.mem_append_right _))
      · exact il.mono (fun _ h => List.mem_append_right _ (List.mem_append_left _ h))
          (fun _ p => p.mono (fun _ => List.mem_append_left _) (fun _ => List.mem_append_left _))
    | _ => simp [point,booleans] at bit

end Fresh.Effect.Branch.Nominal
