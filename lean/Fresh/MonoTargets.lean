import Fresh.MonoAssemble

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

def Instr.targets : Instr → List Nat
  | .ret _ => []
  | .call i _ => [i]
  | .chain i j _ => [i,j]

def Code.targets : Code → List Nat
  | .one a => a.targets
  | .ifZero a b => a.targets ++ b.targets

variable {ds : Definitions} {plan : Scc.Plan} {i : Nat}

theorem arm_targets (res : Scc.Online.Resolves ds.group [] ds.group.dots plan)
    (mem : i ∈ ds.names) {a instr} (arm : a ∈ (ds.body i).arms)
    (ok : (prepare i (ds.param i).ty a).resolve plan = some instr) :
    instr.targets ⊆ ds.names := by
  have closed : (ds.group.program plan).Closed :=
    fun _ e => res.closed _ ((res.calls _).mpr e)
  cases a with
  | ret => cases ok; exact List.nil_subset _
  | call j a =>
    cases ok
    let c : Scc.Call := ⟨i,j,a.term (ds.param i).ty,.var i⟩
    have edge : c ∈ (ds.group.program plan).calls :=
      List.mem_append_left _ (List.mem_map.mpr ⟨⟨i,j,c.arg⟩,List.mem_flatMap.mpr ⟨i,mem,
        List.mem_flatMap.mpr ⟨.call j a,arm,.head _⟩⟩,rfl⟩)
    exact List.cons_subset.mpr ⟨(closed c edge).2,List.nil_subset _⟩
  | dot j k slot a =>
    obtain ⟨m,pick,hit⟩ := picks res mem arm
    let d := dotAt i j k slot (a.term (ds.param i).ty)
    have prod : Scc.Online.producer d ∈ (ds.group.program plan).calls :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨(d,m),hit,.head _⟩)
    have meth : Scc.Online.provider (d,m) ∈ (ds.group.program plan).calls :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨(d,m),hit,.tail _ (.head _)⟩)
    rw [prepare,Part.resolve,pick] at ok
    cases ok
    exact List.cons_subset.mpr ⟨(closed _ prod).2,List.cons_subset.mpr ⟨(closed _ meth).2,List.nil_subset _⟩⟩

theorem targets (res : Scc.Online.Resolves ds.group [] ds.group.dots plan)
    {code} (hit : (assemble ds plan).read i = some code) : code.targets ⊆ ds.names := by
  rw [assembled] at hit
  split at hit
  next mem =>
    unfold sketch at hit
    cases eq : ds.body i with
    | one a =>
      simp only [eq,Draft.resolve,Draft.collect] at hit
      obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact arm_targets res mem (by rw [eq]; exact .head _) h
    | ifZero a b =>
      simp only [eq,Draft.resolve,Draft.collect] at hit
      obtain ⟨_,h,g⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,t,rfl⟩ := Option.map_eq_some_iff.mp g
      exact List.append_subset.mpr ⟨arm_targets res mem (by rw [eq]; exact .head _) h,
        arm_targets res mem (by rw [eq]; exact .tail _ (.head _)) t⟩
  · contradiction

end Fresh.Mono
