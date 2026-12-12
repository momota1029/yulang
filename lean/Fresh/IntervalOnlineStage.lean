import Fresh.IntervalWave

/-!
All producer calls are present at the start. Method references are
appended in batches. A batch only adds calls out of unpublished
components, so it can merge SCCs without invalidating a saved scheme.
-/
namespace Fresh.Interval.Scc

namespace Program
variable {p : Program} {a : Cache}

theorem Ready.publish (ok : p.Closed) (h : p.Ready [] a) :
    p.publish a = p.compile := by
  have eq : fetch a = fetch p.schedule := by
    funext i
    by_cases dec : i ∈ p.names
    · exact h.built.canonical ok (h.full _ dec (by simp [Safe]))
    · have miss {c} (b : p.Built c) : fetch c i = none := by
        cases e : fetch c i with
        | none => rfl
        | some q => exact False.elim (dec (b.declared (i := i) (by simp [Known,e])))
      rw [miss h.built,miss (scheduled ok).1]
  have same : p.read a = p.read p.schedule := by funext i; simp [read,eq]
  have keys : p.representatives a = p.representatives p.schedule := by
    unfold representatives
    congr 1
    apply List.map_congr_left
    intro i dec
    have di := List.mem_eraseDups.mp dec
    exact (h.built.leader_eq (h.full _ di (by simp [Safe]))).trans
      ((scheduled ok).1.leader_eq ((scheduled ok).2 _ di)).symm
  have clauses : p.ambient a = p.ambient p.schedule := by funext i; simp [ambient,eq]
  simp only [compile,Program.publish,same,required,keys,clauses]

theorem Ready.finish (ok : p.Closed) (h : p.Ready [] a) :
    (p.publish a).validate = p.infer := by
  rw [h.publish ok,infer,ite_eq_left ((closed_exact _).mpr ok)]

end Program

namespace Online
open Method (Member)

def producer (d : Dot) : Call := ⟨d.site.caller,d.site.recv,d.arg,d.receiver⟩

def provider (pair : Dot × Member) : Call :=
  ⟨pair.1.site.caller,pair.2.target,pair.1.receiver,.var pair.1.site.caller⟩

def stage (g : Group) (plan : Plan) :=
  ((g.program []).extend (g.dots.map producer)).extend (plan.map provider)

theorem append_stage (g : Group) (plan more) :
    stage g (plan ++ more) = (stage g plan).extend (more.map provider) := by
  simp [stage,Program.extend,List.append_assoc]

variable {g : Group} {plan : Plan} {todo : List Dot} {r : Batch} {a : Cache}

theorem Round.fresh (h : Round (stage g plan) todo g.registry todo r)
    (clean : Clean a todo) : Program.FreshCalls a (r.chosen.map provider) := by
  intro c mem
  obtain ⟨⟨d,m⟩,e,rfl⟩ := List.mem_map.mp mem
  exact clean d (h.partition.mem_iff.mp (List.mem_append_left _ (List.mem_map.mpr ⟨_,e,rfl⟩)))

theorem Round.clean (h : Round (stage g plan) todo g.registry todo r)
    (old : Clean a todo) : Clean a r.pending :=
  fun d m => old d (h.partition.mem_iff.mp (List.mem_append_right _ m))

theorem Round.advance (h : Round (stage g plan) todo g.registry todo r)
    (ready : (stage g plan).Ready todo a) :
    (stage g (plan ++ r.chosen)).Built a := by
  rw [append_stage]
  exact ready.built.extend (h.fresh ready.clean)

theorem Round.owner (h : Round (stage g plan) todo g.registry todo r)
    {d m} (mem : (d,m) ∈ r.chosen) :
    ∃ x, g.param m.target = .method m.owner d.site.key x := by
  obtain ⟨_,_,⟨decl,name,_⟩,_⟩ := h.selected mem
  exact Group.registered decl name

/-- Declarative rounds. At each step classify every remaining dot.
    The judgment carries no cache and chooses no order for safe SCCs. -/
inductive Resolves (g : Group) : Plan → List Dot → Plan → Prop where
  | done {acc} : (stage g acc).Closed → Resolves g acc [] acc
  | step {acc ds batch final} : (stage g acc).Closed →
      Round (stage g acc) ds g.registry ds batch → batch.chosen ≠ [] →
      Resolves g (acc ++ batch.chosen) batch.pending final →
      Resolves g acc ds final

end Online
end Fresh.Interval.Scc
