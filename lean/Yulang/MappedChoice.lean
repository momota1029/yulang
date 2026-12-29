import Yulang.FoldChoice

/-! §3c.1. A mapper can emit packets from different recipe tables.
The shared destination is chosen for this application. Only payloads
of the selected recipes are computed. -/
namespace Yulang.MappedChoice

open FoldChoice

variable {P : Nat → Type} {tags dst : List Nat}
variable {X Y Z : Type} {A : X → Type}

/-- The recipe id, including its associated payload, is observable.
A position in the local table need not be the same in the destination. -/
def Deliver (P : Nat → Type) (tags dst : List Nat) : Prop :=
  ∃ save : Arm P tags → Packet P dst, ∀ a, observe (restore (save a)) = observe a

theorem deliver_iff (inhabited : ∀ k ∈ tags, Nonempty (P k)) :
    Deliver P tags dst ↔ tags ⊆ dst := by
  constructor
  · rintro ⟨save, ok⟩ k hk
    let i : Fin tags.length := lookup ⟨k, hk⟩
    have tag : tags.get i = k := lookup_tag ⟨k, hk⟩
    obtain ⟨v⟩ := inhabited _ (tags.get_mem i)
    let a : Arm P tags := ⟨i, v⟩
    have key : dst.get (restore (save a)).1 = k :=
      (congrArg Sigma.fst (ok a)).trans tag
    exact key ▸ dst.get_mem (restore (save a)).1
  · intro included
    exact ⟨fun a => widen included (capture a), restore_widen included⟩

/-- A common table handles a finite family of possible replies exactly
when it contains every recipe reachable in that family. -/
theorem family_iff (routes : X → List Nat) (xs : List X)
    (inhabited : ∀ x ∈ xs, ∀ k ∈ routes x, Nonempty (P k)) :
    (∀ x ∈ xs, Deliver P (routes x) dst) ↔ xs.flatMap routes ⊆ dst := by
  constructor
  · intro all k member
    obtain ⟨x, hx, hk⟩ := List.mem_flatMap.mp member
    exact (deliver_iff (inhabited x hx)).mp (all x hx) hk
  · intro covered x hx
    refine (deliver_iff (inhabited x hx)).mpr ?_
    intro k hk
    exact covered (List.mem_flatMap.mpr ⟨x, hx, hk⟩)

variable {m : Type → Type} [Monad m] [LawfulMonad m]

def collect (f : ∀ x, m (A x)) (save : ∀ x, A x → Y) (xs : List X) (init : List Y) :=
  xs.foldlM (fun acc x => do pure (acc ++ [save x (← f x)])) init

/-- A read of the stored sequence observes the same effects and the
same order as one call per visit, including repeats and empty traces. -/
theorem read_collect (f : ∀ x, m (A x)) (save : ∀ x, A x → Y)
    (read : Y → Z) (want : ∀ x, A x → Z)
    (ok : ∀ x a, read (save x a) = want x a) (xs : List X) (init : List Y) :
    (do pure ((← collect f save xs init).map read)) =
      (do pure (init.map read ++ (← xs.mapM (fun x => want x <$> f x)))) := by
  induction xs generalizing init with
  | nil => simp [collect]
  | cons x xs ih =>
    simp only [collect, List.foldlM, List.mapM_cons, bind_assoc, pure_bind] at *
    simp [ih, ok, ← bind_pure_comp]

theorem observe_map {routes : X → List Nat}
    (covered : ∀ x, routes x ⊆ dst) (f : ∀ x, m (Arm P (routes x))) (xs : List X) :
    (do
      let slots ← collect f (fun x a => widen (covered x) (capture a)) xs []
      pure (slots.map (observe ∘ restore))) =
      xs.mapM (fun x => observe <$> f x) := by
  simpa using read_collect f (fun x a => widen (covered x) (capture a))
    (observe ∘ restore) (fun _ => observe) (fun x a => restore_widen (covered x) a) xs []

/-- The same mapper can be saved in unrelated destination tables.
No inclusion between the two destinations or agreement of ordinals
is required. -/
theorem independent {routes : X → List Nat} (left : ∀ x, routes x ⊆ tags)
    (right : ∀ x, routes x ⊆ dst) (f : ∀ x, m (Arm P (routes x))) (xs : List X) :
    (do
      let slots ← collect f (fun x a => widen (left x) (capture a)) xs []
      pure (slots.map (observe ∘ restore))) =
    (do
      let slots ← collect f (fun x a => widen (right x) (capture a)) xs []
      pure (slots.map (observe ∘ restore))) :=
  (observe_map left f xs).trans (observe_map right f xs).symm

/-- Position-sensitive observations require distinct recipes. Necessity
already follows from one pure call on a singleton. -/
theorem positions_iff (inhabited : ∀ k ∈ tags, Nonempty (P k)) :
    (∀ (M : Type → Type) [Monad M] [LawfulMonad M]
      (B : Type) (f : B → M (Arm P tags)) (xs : List B),
      (do pure ((← collect f (fun _ => capture) xs []).map restore)) = xs.mapM f) ↔
      tags.Nodup := by
  constructor
  · intro all
    apply (roundtrip_iff inhabited).mp
    intro a
    have eq : [restore (capture a)] = [a] := all Id Unit (fun _ => a) [()]
    exact List.cons.inj eq |>.1
  · intro distinct M inst law B f xs
    simpa using read_collect f (fun _ => capture) restore (fun _ => id)
      (fun _ => restore_capture distinct) xs []

end Yulang.MappedChoice
