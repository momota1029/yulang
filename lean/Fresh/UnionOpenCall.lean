import Fresh.UnionOpenNamed

/-! One caller environment supplies all actual arguments. Names that
    pass through a generalized function keep their argument centers.
    Check demands on returned values in that same caller environment. -/
namespace Fresh.Interval.UnionFlow.OpenFlow.Named
open Fresh.Mono (Index)
variable {N : Type}

structure Call (N : Type) where
  caller : Problem (Head N)
  needs : Demands N := []
  body : Problem (Head N)
  uses : List Use
  expected : Demands N := []

namespace Call
variable (c : Call N)

/-- A separate instantiation per use, one shared choice for its ports. -/
def Supports (r : Env (Head N)) :=
  ∃ s out, Typed c.caller c.needs s ∧
    (∃ b, Models c.body b) ∧ (∀ u ∈ c.uses, Admit c.body u (s u.param) out) ∧
    (∀ i, Sub (out i) (r i)) ∧
    ∀ x ∈ c.expected, ∀ v, out x.1 v → Meets s x.2 v

variable [DecidableEq N]

def solve : Option (Index (List (Head N))) :=
  (Named.infer c.caller c.needs).bind fun t =>
  (OpenFlow.infer c.body c.uses (lower t)).bind fun m =>
  if c.expected.all fun x => ((sparse _).mask m x.1).all (test t x.2) then some m
  else none

theorem sound {m r} (ok : c.solve = some m) (incl : (sparse _).Contains m r) :
    c.Supports r := by
  obtain ⟨t,h,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,use,checked⟩ := Option.bind_eq_some_iff.mp next
  unfold Named.infer at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i pass
  cases h
  split at checked <;> try contradiction
  rename_i done
  cases checked
  simp only [Bool.and_eq_true] at pass
  let out := fun i => (sparse _).ty ((sparse _).mask m i)
  have typed := (OpenFlow.principal _ _ _ out).mp ⟨m,use,fun _ _ => id⟩
  refine ⟨_,out,⟨model pass.1,(accepts_eq ..).mp pass.2⟩,typed.1,typed.2,incl,?_⟩
  intro x e w mem
  exact (test_eq ..).mp (List.all_eq_true.mp (List.all_eq_true.mp done x e) w
    (of_decide_eq_true mem))

theorem complete {r} (h : c.Supports r) :
    ∃ m, c.solve = some m ∧ (sparse _).Contains m r := by
  obtain ⟨s,out,typed,modelled,uses,larger,needs⟩ := h
  have ok := (Named.complete ..).mpr ⟨s,typed⟩
  have valid : Valid c.body c.uses (lower (gather c.caller)) out := by
    refine ⟨modelled,fun u mem => ?_⟩
    obtain ⟨v,h,input,outputs⟩ := uses u mem
    exact ⟨v,h,fun a t => input _ (least typed.1 _ a t),outputs⟩
  obtain ⟨m,bind,sub⟩ := (OpenFlow.principal ..).mpr valid
  have check : (c.expected.all fun x =>
      ((sparse _).mask m x.1).all (test (gather c.caller) x.2)) = true := by
    apply List.all_eq_true.mpr
    intro x e
    apply List.all_eq_true.mpr
    intro w mem
    exact (test_eq ..).mpr (weaker (least typed.1) _ _
      (needs x e w (sub _ w (decide_eq_true mem))))
  exact ⟨m,by simp only [solve,ok,Option.bind_some,bind,check,↓reduceIte],
    fun i a v => larger i a (sub i a v)⟩

theorem principal (r) :
    (∃ m, c.solve = some m ∧ (sparse _).Contains m r) ↔ c.Supports r :=
  ⟨fun ⟨_,ok,h⟩ => c.sound ok h,c.complete⟩

theorem available :
    (∃ m, c.solve = some m) ↔ ∃ r, c.Supports r := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨fun i => (sparse _).ty ((sparse _).mask m i),c.sound h (fun _ _ => id)⟩
  · rintro ⟨r,h⟩
    obtain ⟨m,ok,_⟩ := c.complete h
    exact ⟨_,ok⟩

end Call
end Fresh.Interval.UnionFlow.OpenFlow.Named
