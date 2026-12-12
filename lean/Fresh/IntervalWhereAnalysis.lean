import Fresh.IntervalWherePrefix

/-! The stack analysis decides existence of an infinite path in the
    very same relation used for ground resolution. No validity premise. -/
namespace Fresh.Interval.Where.Prefix
open Named (Value)

theorem wrap_tags (u) : wrap (tags u) (payload u) = u := by
  induction u with
  | app f t ih => rw [tags,payload,wrap,ih]
  | _ => rfl

theorem tags_wrap (w u) : tags (wrap w u) = w ++ tags u := by
  induction w with
  | nil => rfl
  | cons f fs ih => rw [wrap,tags,ih,List.cons_append]

theorem wrap_append (ws vs) (u : Value) : wrap (ws ++ vs) u = wrap ws (wrap vs u) := by
  induction ws with
  | nil => rfl
  | cons f fs ih => rw [List.cons_append,wrap,ih,wrap]

namespace Program

variable {p : Program}

theorem encode_edge {g b} (h : p.registry.Edge g b) :
    encode b ∈ p.system.next (encode g) := by
  have copy := h
  obtain ⟨i,σ,_,hit,_⟩ := h
  subst g
  obtain ⟨c,mem,rfl⟩ := (p.edge _ _ _ _).mp copy
  apply List.mem_map.mpr
  exact ⟨c,mem,by simp [embed,encode,Stack.extend,tags_wrap]⟩

theorem embed_edge {g b} (h : b ∈ p.system.next g) (u) :
    p.registry.Edge (embed u g) (embed u b) := by
  obtain ⟨q,_|⟨f,fs⟩⟩ := g
  · contradiction
  · obtain ⟨c,m,rfl⟩ := List.mem_map.mp h
    apply (p.edge _ _ _ _).mpr
    exact ⟨c,m,by simp [embed,Stack.extend,wrap_append]⟩

theorem loops_exact (p : Program) (q u) :
    p.loops q u = true ↔ p.registry.Infinite ⟨q,[u]⟩ := by
  rw [loops,Stack.loops_exact]
  constructor
  · rintro ⟨path,h,steps⟩
    refine ⟨fun n => embed (payload u) (path n),?_,fun n => embed_edge (steps n) _⟩
    simp [h,embed,wrap_tags]
  · rintro ⟨path,h,steps⟩
    exact ⟨fun n => encode (path n),by simp [encode,h],fun n => encode_edge (steps n)⟩

theorem checked (ok : p.registry.Valid) (q u) : p.loops q u = false :=
  Bool.eq_false_iff.mpr fun h => Registry.terminates ok _ ((p.loops_exact _ _).mp h)

/-- R (F a) requires R (F (F a)). No two requests on this branch agree. -/
def grow : Program :=
  ⟨[0],fun _ => {frame := (0,"F"),needs := [⟨0,["F","F"]⟩]}⟩

def tower : Nat → Value
  | 0 => .atom .int
  | n+1 => .app "F" (tower n)

theorem growth : grow.loops 0 (tower 1) = true ∧
    ∃ path : Nat → Goal, path 0 = ⟨0,[tower 1]⟩ ∧
      (∀ n, grow.registry.Edge (path n) (path (n+1))) ∧
      ∀ n, (path n).mass = n+2 := by
  let path := fun n => (⟨0,[tower (n+1)]⟩ : Goal)
  have edges (n) : grow.registry.Edge (path n) (path (n+1)) :=
    (grow.edge 0 "F" (tower n) _).mpr ⟨⟨0,["F","F"]⟩,by decide,rfl⟩
  refine ⟨(grow.loops_exact _ _).mpr ⟨path,rfl,edges⟩,path,rfl,edges,?_⟩
  have size (n) : nodes (tower n) = n+1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [tower,nodes,ih]
  intro n
  simp only [path,Goal.mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,size]

end Program
end Fresh.Interval.Where.Prefix
