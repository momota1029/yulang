import Fresh.ScalarClient

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
open Yulang Fresh.Interval

def initial (s : Store) : Env := fun i =>
  (s i).map fun | .num _ => .int | .bit _ => .bool

theorem initial_eq {k} (s : Store) : Poly.initial (k := k) s = locals (initial s) := by
  funext i
  cases h : s i with
  | none => simp [Poly.initial,Poly.frozen,h,locals,initial]
  | some a => cases a <;> simp [Poly.initial,Poly.frozen,h,locals,initial,Poly.tyOf,Scalar.ref]

theorem inhabited (k : Nat) : ∃ (m : Graph 0 (Ref k)),
    RegularNestedModels.Realizes (layout (fun _ => .var)) m Structural.rowLe id :=
  ⟨fun i => (RigidValueLayers.rigidLayer ((layout (fun _ => .var)) i)).map id,
    fun _ _ => ⟨RegularValueTypes.subtype_refl _,RegularValueTypes.subtype_refl _⟩⟩

def client (g : Scc.Group) (s : Store) (b : Uses []) : Block := ⟨g,[],b,s⟩

variable (g : Scc.Group) (s : Store) (b : Uses []) (r : Route)

theorem lower (mem : r ∈ b.routes) {S : Type} (rows)
    (m : Graph 0 S) (v : Ref (client g s b).size → S) (z) :
    Poly.Models ((client g s b).lower r) rows m v z ↔
      RegularNestedModels.Realizes (layout (fun _ => .var)) m Structural.rowLe v ∧
      ∃ c, run (initial s) b r = some c ∧ z = ⟨c.ref,0⟩ := by
  let e := client g s b
  change Poly.Models (e.lower r) rows m v z ↔ _
  have u : Unique (first (m := space e.fns) (l := e.body.count) (fresh e.count)) :=
    (unique _).split.1
  simp only [Block.lower,Poly.join_exact (n := space e.fns) (j := e.body.count) _ (unique _) _ _
    (fun _ h => declare_owned ((Poly.staged ..).mp h)) (fun _ => e.body.owns _ _ _ _ _),
    Poly.staged,initial_eq]
  constructor
  · rintro ⟨q,h,sat,rest⟩
    have bare := ((declare_exact _ _ _ u ..).mp ⟨q,h,sat⟩).bare
    exact ⟨bare,(models _ _ _ _ _ bare _ _ _ _ mem _).mp rest⟩
  · rintro ⟨bare,hit⟩
    obtain ⟨q,h,sat⟩ := (declare_exact (Poly.frozen s) _ _ u rows m v).mpr bare
    exact ⟨q,h,sat,(models _ _ _ _ _ bare _ _ _ _ mem _).mpr hit⟩

theorem feasible (mem : r ∈ b.routes) :
    (∃ c, run (initial s) b r = some c) ↔
      ∃ q n a, (client g s b).lower r = .ready (q,n) ∧ q.infer = some a := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨m,bare⟩ := inhabited (client g s b).size
    obtain ⟨q,ready,_,model⟩ :=
      (lower g s b r mem (fun _ _ => False) m id ⟨c.ref,0⟩).mpr ⟨bare,c,h,rfl⟩
    obtain ⟨a,ok⟩ := q.feasible.mpr ⟨_,m,id,_,model⟩
    exact ⟨q,0,a,ready,ok⟩
  · rintro ⟨q,n,a,ready,ok⟩
    have sat := q.sound ok (fun _ : Unit => .bottom) (fun _ => .bottom)
    obtain ⟨_,c,h,_⟩ := (lower g s b r mem _ _ _ ⟨q.focus,n⟩).mp ⟨q,ready,rfl,sat⟩
    exact ⟨c,h⟩

theorem inferred {x} (found : Scc.Online.infer g = some x) :
    (run (initial s) b r).isSome = true ∧ available x r = true ↔
      ∃ result ∈ (client g s b).infer, result.route = r := by
  constructor
  · rintro ⟨h,w⟩
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp h
    have mem := route _ _ _ hc
    obtain ⟨q,n,a,l,i⟩ := (feasible g s b r mem).mp ⟨_,hc⟩
    obtain ⟨w,ok⟩ := Option.isSome_iff_exists.mp w
    exact ⟨⟨x,r,w,⟨a,n,b.ops⟩⟩,((client g s b).inferred _).mpr
      ⟨found,mem,⟨q,l,i⟩,ok,rfl⟩,rfl⟩
  · rintro ⟨result,hit,rfl⟩
    obtain ⟨h,mem,⟨q,l,i⟩,w,_⟩ := ((client g s b).inferred _).mp hit
    cases h.symm.trans found
    exact ⟨Option.isSome_iff_exists.mpr ((feasible g s b _ mem).mpr ⟨_,_,_,l,i⟩),
      Option.isSome_iff_exists.mpr ⟨_,w⟩⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local
