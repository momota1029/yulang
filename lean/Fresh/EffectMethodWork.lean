import Fresh.EffectMethodCall

/-! A method-table probe is counted once per owner. Charge the entire
    slot when checking a parent's position, including after an early hit.
    This does not charge the producer of rows or the block fixed point. -/
namespace Fresh.Effect.Dot
open Yulang.MethodResolution (candidates)

structure Work where
  coordinates : Nat
  probes : Nat
  choices : List Target

private def scan (x : Groups n) (z : Place n) (ps : List Nat) :=
  ps.foldr (fun p rest =>
    let us := x.slot p
    let hit := us.any fun u => decide (∀ i, u.weight i = z p i)
    (if hit then p :: rest.1 else rest.1, n * us.length + rest.2))
    (([],0) : List Nat × Nat)

private theorem scan_eq (x : Groups n) (z : Place n) (ps : List Nat) :
    scan x z ps =
      (ps.filter (fun p => (x.slot p).any fun u => decide (∀ i, u.weight i = z p i)),
       n * (ps.flatMap fun p => (x.slot p).map fun u => u.mark p).length) := by
  unfold scan
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons,List.filter_cons,ih,List.flatMap_cons,List.length_append,
      List.length_map,Nat.mul_add]

def measure (s : Site) (x : Groups n) (z : Place n) : Work :=
  let localHits := s.receiver.getD []
  if localHits = [] then
    let rs := candidates s.roles s.name
    let r := s.roles.visibleRoles.length
    if rs = [] then
      let (ps,c) := scan x z x.support
      ⟨c,r+ps.length,s.lastTier ps⟩
    else ⟨0,r,rs.map fun (p,d) => .role p d⟩
  else ⟨0,0,localHits.map .direct⟩

theorem work_bound (s : Site) (x : Groups n) (z : Place n) :
    let w := measure s x z
    Yulang.Methods.select w.choices = s.resolve (parents x z) ∧
    w.coordinates ≤ n * x.events.length ∧
    w.probes ≤ s.roles.visibleRoles.length + x.support.length := by
  have bound : (parents x z).length ≤ x.support.length := List.length_filter_le ..
  simp only [measure,scan_eq,Site.resolve,Site.choices]
  split
  · split
    · exact ⟨rfl,Nat.le_refl _,Nat.add_le_add_left bound _⟩
    · exact ⟨rfl,Nat.zero_le _,Nat.le_add_right ..⟩
  · exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩

end Fresh.Effect.Dot
