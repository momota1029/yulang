import Fresh.Settlement

namespace Fresh.Poly
open Flow Deferred Companion Fresh.Union

/-- Lower a shared argument and nominal applications to disjoint tags in the
    finite union solver. In particular, an empty bound set is not the argument. -/
def tag : Option Owner → Nat
  | none => 0
  | some o => o+1

def untag : Nat → Option Owner
  | 0 => none
  | n+1 => some n

@[simp] theorem tag_untag (n) : tag (untag n) = n := by cases n <;> rfl
@[simp] theorem untag_tag (o) : untag (tag o) = o := by cases o <;> rfl

def liftRegistry (d : Registry) : Registry where
  methods x k := match x with
    | 0 => []
    | o+1 => d.methods o k
  casts x y := match x, y with
    | i+1, j+1 => d.casts i j
    | _, _ => []

def encodeSeed (e : Term 0) : Term 0 :=
  match result e with
  | .leaf _ => .construct 0 .var
  | .nominal o (.leaf _) => .construct (o+1) .var
  | _ => e

def encode (r : Rule) : Rule :=
  match r.rhs with
  | .seed e => ⟨r.dst, .seed (encodeSeed e)⟩
  | _ => r

def shape : Option Owner → Result
  | none => .leaf ()
  | some o => .nominal o (.leaf ())

private theorem seed_exact (e n) :
    Union.constructor (encodeSeed e) = some n ↔
      evaluate Fin.elim0 (.leaf ()) e = shape (untag n) := by
  have idPlug (t : Result) : plug (.leaf ()) t = t := by
    induction t <;> simp_all [plug]
  rw [← result_exact, idPlug]
  unfold encodeSeed
  cases h : result e with
  | leaf =>
    change some 0 = some n ↔ _
    cases n <;> simp only [shape, untag, Option.some.injEq, reduceCtorEq]
  | nominal o v =>
    cases v with
    | leaf =>
      change some (Nat.succ o) = some n ↔ _
      cases n <;> simp only [shape, untag, Option.some.injEq, Tree.nominal.injEq,
        Nat.succ.injEq, reduceCtorEq, and_true]
    | nominal | field => cases n <;> simp [Union.constructor, h, shape, untag]
  | field => cases n <;> simp [Union.constructor, h, shape, untag]

/-- Reference rules over the original, untagged return expressions.
    none denotes the argument shared by all internal calls. -/
inductive ReturnsWith (a : α) (d : Registry) (rs : List Rule) : Nat → Option Owner → Prop where
  | seed : (⟨i,.seed e⟩ : Rule) ∈ rs →
      evaluate Fin.elim0 (.leaf a) e = plug (.leaf a) (shape o) → ReturnsWith a d rs i o
  | copy : (⟨i,.copy j⟩ : Rule) ∈ rs → ReturnsWith a d rs j o → ReturnsWith a d rs i o
  | dot : (⟨i,.dot j k⟩ : Rule) ∈ rs → ReturnsWith a d rs j (some o) →
      m ∈ d.methods o k → ReturnsWith a d rs m y → ReturnsWith a d rs i y

abbrev Returns := ReturnsWith ()

private theorem reindex {a : α} (b : β) {d rs i o} (h : ReturnsWith a d rs i o) :
    ReturnsWith b d rs i o := by
  induction h with
  | seed mem eq =>
    rw [← result_exact] at eq
    exact .seed mem (by rw [← result_exact, plug_leaf_injective a eq])
  | copy mem _ ih => exact .copy mem ih
  | dot mem _ hm _ ia ib => exact .dot mem ia hm ib

theorem substitution (x : Input) (d rs i o) :
    ReturnsWith x d rs i o ↔ Returns d rs i o :=
  ⟨reindex (), reindex x⟩

private theorem plug_shape (o) : plug (.leaf ()) (shape o) = shape o := by
  cases o <;> rfl

private theorem decode {d rs i n} (h : Has (liftRegistry d) (rs.map encode) i n) :
    Returns d rs i (untag n) := by
  induction h with
  | value mem eq =>
    obtain ⟨⟨i,rhs⟩, hr, he⟩ := List.mem_map.mp mem
    cases rhs with
    | seed e =>
      simp [encode] at he
      obtain ⟨rfl,rfl⟩ := he
      exact .seed hr (by rw [plug_shape]; exact (seed_exact _ _).mp eq)
    | copy | dot => simp [encode] at he
  | copy mem _ ih =>
    obtain ⟨⟨i,rhs⟩, hr, he⟩ := List.mem_map.mp mem
    cases rhs with
    | copy =>
      simp [encode] at he
      obtain ⟨rfl,rfl⟩ := he
      exact .copy hr ih
    | seed | dot => simp [encode] at he
  | @dot a j k x m b mem _ hm _ ia ib =>
    obtain ⟨⟨i,rhs⟩, hr, he⟩ := List.mem_map.mp mem
    cases rhs with
    | dot =>
      simp [encode] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      cases x with
      | zero => contradiction
      | succ o => exact .dot hr ia hm ib
    | seed | copy => simp [encode] at he

theorem parameter_exact (d rs i o) :
    Has (liftRegistry d) (rs.map encode) i (tag o) ↔ Returns d rs i o := by
  constructor
  · intro h; simpa using decode h
  · intro h
    induction h with
    | @seed i e o mem eq =>
      apply Has.value (e := encodeSeed e) (List.mem_map.mpr ⟨_,mem,rfl⟩)
      exact (seed_exact _ _).mpr (by simpa only [plug_shape, untag_tag] using eq)
    | copy mem _ ih => exact .copy (List.mem_map.mpr ⟨_,mem,rfl⟩) ih
    | dot mem _ hm _ ia ib => exact .dot (List.mem_map.mpr ⟨_,mem,rfl⟩) ia hm ib

end Fresh.Poly
