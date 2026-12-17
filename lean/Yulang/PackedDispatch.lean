import Yulang.PackedReach
import Yulang.TransportReplay

/-!
# Dictionary evidence in one word per graph vertex

`pack` encodes two independent pairs of facts. `apply` combines the
precomputed body and a call. `apply_eq` relates every one of their four
bits to the separate searches, `result_iff` to all the admissible
substitutions of the original problem. No mixed term is evaluated here.
-/
namespace Yulang.UnifiedInference.PackedDispatch

open Fresh (Base)
open AssociatedBounds (Query)
open SccProjection
open SccProjection.Components (transpose transpose_path transpose_edge)
open SccProjection.Packed (Word)
open DispatchTransport (Bits Data add select atPort pass run key Models Exact body)
open DispatchRepresentation (Wider)
open InstantiatedDispatch (prepare)

def pack (w r : Bits) : Word :=
  (if w.hit then 1 else 0) ||| (if w.excluded then 2 else 0) |||
  (if r.hit then 4 else 0) ||| (if r.excluded then 8 else 0)

def encode (D : Data) (i : Nat) := pack (D i .float) (D i .rat)

def decode (x : Word) (b : Base) : Bits :=
  if b = .float then ⟨x.getLsbD 0, x.getLsbD 1⟩ else ⟨x.getLsbD 2,x.getLsbD 3⟩

def lookup (x : Word) : Option Base :=
  if x &&& 3 = 1 then some .float else if x &&& 12 = 4 then some .rat else none

def hot (x : Word) : Bool := x &&& 5 != 0

private theorem invert : ∀ a b c d : Bool,
    let x := pack ⟨a,b⟩ ⟨c,d⟩
    x.getLsbD 0 = a ∧ x.getLsbD 1 = b ∧ x.getLsbD 2 = c ∧ x.getLsbD 3 = d := by
  decide +kernel

theorem unpack (w r : Bits) :
    decode (pack w r) .float = w ∧ decode (pack w r) .rat = r := by
  obtain ⟨a,b,c,d⟩ := invert w.hit w.excluded r.hit r.excluded
  simp only [decode,a,b,c,d]; constructor <;> rfl

theorem lookup_eq : ∀ x, lookup x = key (fun _ => decode x) 0 := by decide +kernel

theorem hot_iff : ∀ x, hot x = ((decode x .float).hit || (decode x .rat).hit) :=
  by decide +kernel

theorem merge (x y : Word) (b : Base) :
    decode (x ||| y) b = add (decode x b) (decode y b) := by
  unfold decode
  split <;> simp [add]

variable {g : Graph} {i : Nat} {ι : Type} {q : Query ι}

private theorem reversed (ok : Bounded g) : Bounded (transpose g) := by
  intro a b e
  rw [show (transpose g).size = g.size by simp [transpose]]
  exact SccProjection.source_lt ((transpose_edge ok).mp e)

def propagate (rev : Graph) (D : Data) := (Packed.solve rev (encode D)).table

theorem bit (ok : Bounded g) (hi : i < g.size) (D : Data) (k : Nat) :
    (Packed.read (propagate (transpose g) D) i).getLsbD k =
    (SccProjection.Broadcast.marks g (fun j => (encode D j).getLsbD k))[i]?.getD false := by
  apply Bool.eq_iff_iff.mpr
  rw [propagate, Packed.solve_iff (reversed ok), SccProjection.Broadcast.marked _ ok hi]
  simp only [Packed.Has,transpose_path ok, show (transpose g).size = g.size by simp [transpose]]
  exact ⟨fun ⟨j,_,a,p⟩ => ⟨j,p,a⟩,fun ⟨j,p,a⟩ => ⟨j,p.lt ok hi,a,p⟩⟩

theorem propagate_eq (ok : Bounded g) (hi : i < g.size) (D : Data) (b : Base) (w : Wider b) :
    decode (Packed.read (propagate (transpose g) D) i) b = atPort (pass (transpose g) D) i b := by
  have facts (j : Nat) := invert (D j .float).hit (D j .float).excluded
    (D j .rat).hit (D j .rat).excluded
  have f0 (j : Nat) : (encode D j).getLsbD 0 = (D j .float).hit := (facts j).1
  have f1 (j : Nat) : (encode D j).getLsbD 1 = (D j .float).excluded := (facts j).2.1
  have f2 (j : Nat) : (encode D j).getLsbD 2 = (D j .rat).hit := (facts j).2.2.1
  have f3 (j : Nat) : (encode D j).getLsbD 3 = (D j .rat).excluded := (facts j).2.2.2
  rcases w with rfl | rfl <;> simp only [decode,bit ok hi,f0,f1,f2,f3] <;> rfl

structure Cache where
  after : Graph
  static : Array Word

def build (q : Query ι) : Cache :=
  let rev := transpose q.graph
  ⟨rev,propagate rev fun j => DispatchTransport.encode q.cap (q.terms j)⟩

def apply (c : Cache) (D : Data) : Nat → Word :=
  let dyn := propagate c.after D
  fun j => Packed.read c.static j ||| Packed.read dyn j

theorem apply_eq (ok : Bounded q.graph) (hi : i < q.graph.size)
    (D : Data) (b : Base) (w : Wider b) :
    decode (apply (build q) D i) b = run (prepare q) D i b := by
  simp only [apply,build,merge,propagate_eq ok hi _ b w]
  rfl

theorem same (ok : Bounded q.graph) (hi : i < q.graph.size) (D : Data) :
    lookup (apply (build q) D i) = key (run (prepare q) D) i := by
  simp only [lookup_eq,key, apply_eq ok hi D .float (.inl rfl), apply_eq ok hi D .rat (.inr rfl)]

theorem result_iff {D : Data} {M : DispatchTransport.Meaning ι}
    (ok : Bounded q.graph) (hi : i < q.graph.size) (model : Models q.cap q.graph.size M D)
    (b : Base) :
    lookup (apply (build q) D i) = some b ↔ Wider b ∧ Exact q.cap (body q M i) b := by
  rw [same ok hi]
  exact (model.run ok).key_iff hi b

theorem work (ok : Bounded g) (D : Data) :
    ∃ k, k ≤ g.size + 4 * SccProjection.Local.arcCount g ∧
      Packed.Finishes (transpose g) (Packed.initial (transpose g) (encode D)) k
        (Packed.solve (transpose g) (encode D)) := by
  obtain ⟨k,lim,h⟩ := Packed.linear (reversed ok) (encode D)
  refine ⟨k,?_,h⟩
  have := SccProjection.Local.transpose_le g
  rw [show (transpose g).size = g.size by simp [transpose]] at lim
  omega

/-- Aggregate across a shared dictionary. A node may supply only an
exclusion, so merging the chosen keys themselves would lose information. -/
def aggregate (words : Nat → Word) (group : List Nat) :=
  group.foldl (fun w j => w ||| words j) 0

theorem fold_step (words : Nat → Word) (group : List Nat) (w : Word) :
    group.foldl (fun u j => u ||| words j) w = w ||| aggregate words group := by
  have front (x u : Word) :
      group.foldl (fun y j => y ||| words j) (x ||| u) =
        x ||| group.foldl (fun y j => y ||| words j) u := by
    induction group generalizing u with
    | nil => rfl
    | cons j xs ih =>
      rw [List.foldl_cons, List.foldl_cons, BitVec.or_assoc]
      exact ih _
  simpa only [aggregate, show ∀ x : Word, x ||| 0 = x by decide +kernel] using front w 0

def grouped (M : DispatchTransport.Meaning ι) (group : List Nat) :
    DispatchTransport.Info ι := fun ξ t => ∃ j ∈ group, M j ξ t

theorem group_model {D : Data} {M : DispatchTransport.Meaning ι}
    (ok : Bounded q.graph) (model : Models q.cap q.graph.size M D)
    (group : List Nat) (valid : ∀ j ∈ group, j < q.graph.size) :
    Models q.cap 1 (fun _ => grouped (body q M) group)
      (fun _ => decode (aggregate (apply (build q) D) group)) := by
  intro _ _ b wide
  dsimp only
  induction group with
  | nil =>
    have empty : grouped (body q M) [] = DispatchTransport.EmptyInfo := by
      funext ξ t
      simp [grouped,DispatchTransport.EmptyInfo]
    rw [empty]
    have zero : decode 0 b = DispatchTransport.zero := by
      simp [decode,DispatchTransport.zero]
    rw [show aggregate (apply (build q) D) [] = 0 from rfl,zero]
    exact DispatchTransport.empty
  | cons i group ih =>
    have eq : grouped (body q M) (i::group) =
        DispatchTransport.plus (body q M i) (grouped (body q M) group) := by
      funext ξ t
      simp [grouped,DispatchTransport.plus,or_and_right,exists_or]
    have hi := valid i List.mem_cons_self
    rw [eq,aggregate,List.foldl_cons,show ∀ x : Word, 0 ||| x = x by decide +kernel,fold_step,merge,apply_eq ok hi D b wide]
    exact ((model.run ok) _ hi _ wide).plus
      (ih fun j p => valid j (List.mem_cons_of_mem i p))

theorem group_iff {D : Data} {M : DispatchTransport.Meaning ι}
    (ok : Bounded q.graph) (model : Models q.cap q.graph.size M D)
    (group : List Nat) (valid : ∀ j ∈ group, j < q.graph.size) (b : Base) :
    lookup (aggregate (apply (build q) D) group) = some b ↔
      Wider b ∧ Exact q.cap (grouped (body q M) group) b := by
  rw [lookup_eq]
  exact (group_model ok model group valid).key_iff (i := 0) (by decide) b

/-- The runtime keeps the low nibble in a byte. -/
def byte (w : Word) := w.setWidth 8

theorem byte_or : ∀ w v, byte (w ||| v) = byte w ||| byte v := by decide +kernel

theorem byte_injective : ∀ w v, byte w = byte v ↔ w = v := by decide +kernel

theorem byte_key : ∀ w, lookup w =
    (if byte w &&& 3 = 1 then some Base.float
     else if byte w &&& 12 = 4 then some Base.rat else none) := by decide +kernel

end Yulang.UnifiedInference.PackedDispatch
