import Fresh.FoldLocal

/-! Type-check a local scope against an arbitrary ambient interval
    problem and export a single closed scalar entry. The initializer
    is its argument. The type of the last actual value selects the
    decoder, even if the shared storage interval is wide. -/
namespace Fresh.Effect.Fold.Local
open Interval Branch.FieldScalar Branch.Regular.Nested.Args.Source
variable {n : Nat}

inductive ScalarValue where
  | int (v : Nat)
  | bit (v : Bool)

def ScalarValue.kind : ScalarValue → Link.Scalar
  | .int _ => .int
  | .bit _ => .bool

def ScalarValue.word : ScalarValue → Nat
  | .int v => v
  | .bit v => if v then 1 else 0

def ScalarValue.toValue : ScalarValue → Value
  | .int v => .num v
  | .bit v => .bit v

theorem accepts (x : ScalarValue) : x.kind.Accepts x.toValue := by
  cases x <;> trivial

theorem encode (x : ScalarValue) : Mono.encode x.toValue = Int.ofNat x.word := by
  cases x with
  | int => rfl
  | bit b => cases b <;> rfl

def final (x : ScalarValue) : List Body → ScalarValue
  | [] => x
  | .arg :: bs => final x bs
  | .int i :: bs => final (.int i) bs
  | .bit v :: bs => final (.bit v) bs

def output (a : Link.Scalar) : List Body → Link.Scalar
  | [] => a
  | .arg :: bs => output a bs
  | .int _ :: bs => output .int bs
  | .bit _ :: bs => output .bool bs

theorem final_word (x bs) : (final x bs).word = result x.word bs := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => cases b <;> exact ih _

theorem final_kind (x bs) : (final x bs).kind = output x.kind bs := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => cases b <;> exact ih _

def signature (a : Link.Scalar) (bs : List Body) : Link.Signature := ⟨a,output a bs⟩

def image (a : Link.Scalar) (bs : List Body) (c : Mono.Code) : Mono.Image :=
  ⟨[(0,c)],[Mono.specialize 0 (signature a bs)]⟩

theorem linked {o : Ops n} {bs c} (ok : code o bs = some c) (a) :
    (image a bs c).Linked := by
  unfold code emit at ok
  split at ok
  · contradiction
  · rename_i v _
    cases ok
    cases v <;> simp [Mono.Image.Linked,image,Mono.specialized,Atom.code,
      Mono.Code.targets,Mono.Instr.targets]

theorem execute {o : Ops n} {bs c} (ok : code o bs = some c) (x : ScalarValue)
    (m : Mono.Machine) :
    (Mono.specialize 0 (signature x.kind bs)).run (fun _ => c.run m) x.toValue =
      .ok (final x bs).toValue := by
  have h : c.run m (Int.ofNat x.word) = .ok (Int.ofNat (result x.word bs)) :=
    correct o bs ok x.word m
  rw [Mono.entry_eq _ _ _ _ (accepts x),encode,h,← final_word,← encode]
  simp only [Link.Outcome.bind,signature,← final_kind]
  exact Mono.decoded (accepts _)

def generate (o : Ops n) (bs i) (a : Link.Scalar) (expected base d) :=
  (Center.solve d (system o bs i a.term expected base)).bind fun _ =>
    (code o bs).map (image a bs)

theorem complete (o : Ops n) (bs i a expected base d) :
    (∃ out, generate o bs i a expected base d = some out) ↔
    ∃ ρ, Accepts o bs i a.term expected base d ρ := by
  have eq (ρ) : Accepts o bs i a.term expected base d ρ ↔
      Center.Satisfies d (system o bs i a.term expected base) ρ := by
    rw [← principal,← Center.principal]
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (total o bs)
    exact ⟨fun ⟨t,_,h,k,_⟩ => ⟨t,h,k⟩,fun ⟨t,h,k⟩ => ⟨t,c,h,k,hc⟩⟩
  simp only [eq,← Center.solve_exact]
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (total o bs)
  unfold generate
  cases Center.solve d (system o bs i a.term expected base) <;> simp [hc]

theorem generated {o : Ops n} {bs i a expected base d out}
    (ok : generate o bs i a expected base d = some out) :
    out.Linked ∧ ∃ c, out = image a bs c ∧
      ∀ (x : ScalarValue), x.kind = a → ∀ m : Mono.Machine,
        (Mono.specialize 0 (signature a bs)).run (fun _ => c.run m) x.toValue =
          .ok (final x bs).toValue := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨linked hc a,c,rfl,fun x e m => e ▸ execute hc x m⟩

end Fresh.Effect.Fold.Local
