import OrdinaryData

open C656OrdinaryData

namespace C656OrdinaryFrames
set_option maxRecDepth 24000
set_option maxHeartbeats 90000000

private theorem spellPart14 : "\n\n".intercalate ["my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] = "my a = [e::t].p ()\nmy b = ({n: j a}).v (x)" := by
  simp

private theorem spellPart13 : "\n\n".intercalate ["my j(k: e) = {n: j k}","my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] = "my j(k: e) = {n: j k}\n\nmy a = [e::t].p ()\nmy b = ({n: j a}).v (x)" := by
  rw [String.intercalate_cons_cons,spellPart14]
  rfl

private theorem spellPart12 : "\n\n".intercalate ["my x = A { f: f }","my j(k: e) = {n: j k}","my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] = "my x = A { f: f }\n\nmy j(k: e) = {n: j k}\n\nmy a = [e::t].p ()\nmy b = ({n: j a}).v (x)" := by
  rw [String.intercalate_cons_cons,spellPart13]
  rfl

private theorem spellPart11 : "\n\n".intercalate ["my f () = E::o()","my x = A { f: f }","my j(k: e) = {n: j k}","my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] = "my f () = E::o()\n\nmy x = A { f: f }\n\nmy j(k: e) = {n: j k}\n\nmy a = [e::t].p ()\nmy b = ({n: j a}).v (x)" := by
  rw [String.intercalate_cons_cons,spellPart12]
  rfl

private theorem spellPart10 : "\n\n".intercalate ["act E:\n    our o: () -> bool","my f () = E::o()","my x = A { f: f }","my j(k: e) = {n: j k}","my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] = "act E:\n    our o: () -> bool\n\nmy f () = E::o()\n\nmy x = A { f: f }\n\nmy j(k: e) = {n: j k}\n\nmy a = [e::t].p ()\nmy b = ({n: j a}).v (x)" := by
  rw [String.intercalate_cons_cons,spellPart11]
  rfl

private theorem spellPart9 : "\n\n".intercalate ["struct A 'r { f: () -> ['r] bool }","act E:\n    our o: () -> bool","my f () = E::o()","my x = A { f: f }","my j(k: e) = {n: j k}","my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] = "struct A 'r { f: () -> ['r] bool }\n\nact E:\n    our o: () -> bool\n\nmy f () = E::o()\n\nmy x = A { f: f }\n\nmy j(k: e) = {n: j k}\n\nmy a = [e::t].p ()\nmy b = ({n: j a}).v (x)" := by
  rw [String.intercalate_cons_cons,spellPart10]
  rfl

private theorem spellPart8 : "\n\n".intercalate ["role V 'x 'y:\n    our x.v: 'y -> str","struct A 'r { f: () -> ['r] bool }","act E:\n    our o: () -> bool","my f () = E::o()","my x = A { f: f }","my j(k: e) = {n: j k}","my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] = "role V 'x 'y:\n    our x.v: 'y -> str\n\nstruct A 'r { f: () -> ['r] bool }\n\nact E:\n    our o: () -> bool\n\nmy f () = E::o()\n\nmy x = A { f: f }\n\nmy j(k: e) = {n: j k}\n\nmy a = [e::t].p ()\nmy b = ({n: j a}).v (x)" := by
  rw [String.intercalate_cons_cons,spellPart9]
  rfl

private theorem spellPart7 : "\n\n".intercalate ["impl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t","role V 'x 'y:\n    our x.v: 'y -> str","struct A 'r { f: () -> ['r] bool }","act E:\n    our o: () -> bool","my f () = E::o()","my x = A { f: f }","my j(k: e) = {n: j k}","my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] = "impl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t\n\nrole V 'x 'y:\n    our x.v: 'y -> str\n\nstruct A 'r { f: () -> ['r] bool }\n\nact E:\n    our o: () -> bool\n\nmy f () = E::o()\n\nmy x = A { f: f }\n\nmy j(k: e) = {n: j k}\n\nmy a = [e::t].p ()\nmy b = ({n: j a}).v (x)" := by
  rw [String.intercalate_cons_cons,spellPart8]
  rfl

private theorem spellPart6 : "\n\n".intercalate ["impl R e","impl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t","role V 'x 'y:\n    our x.v: 'y -> str","struct A 'r { f: () -> ['r] bool }","act E:\n    our o: () -> bool","my f () = E::o()","my x = A { f: f }","my j(k: e) = {n: j k}","my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] = "impl R e\n\nimpl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t\n\nrole V 'x 'y:\n    our x.v: 'y -> str\n\nstruct A 'r { f: () -> ['r] bool }\n\nact E:\n    our o: () -> bool\n\nmy f () = E::o()\n\nmy x = A { f: f }\n\nmy j(k: e) = {n: j k}\n\nmy a = [e::t].p ()\nmy b = ({n: j a}).v (x)" := by
  rw [String.intercalate_cons_cons,spellPart7]
  rfl

private theorem spellPart5 : "\n\n".intercalate ["impl L e","impl R e","impl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t","role V 'x 'y:\n    our x.v: 'y -> str","struct A 'r { f: () -> ['r] bool }","act E:\n    our o: () -> bool","my f () = E::o()","my x = A { f: f }","my j(k: e) = {n: j k}","my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] = "impl L e\n\nimpl R e\n\nimpl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t\n\nrole V 'x 'y:\n    our x.v: 'y -> str\n\nstruct A 'r { f: () -> ['r] bool }\n\nact E:\n    our o: () -> bool\n\nmy f () = E::o()\n\nmy x = A { f: f }\n\nmy j(k: e) = {n: j k}\n\nmy a = [e::t].p ()\nmy b = ({n: j a}).v (x)" := by
  rw [String.intercalate_cons_cons,spellPart6]
  rfl

private theorem spellPart4 : "\n\n".intercalate ["role P 'x:\n    type n\n    type w\n    our x.p: () -> n","impl L e","impl R e","impl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t","role V 'x 'y:\n    our x.v: 'y -> str","struct A 'r { f: () -> ['r] bool }","act E:\n    our o: () -> bool","my f () = E::o()","my x = A { f: f }","my j(k: e) = {n: j k}","my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] = "role P 'x:\n    type n\n    type w\n    our x.p: () -> n\n\nimpl L e\n\nimpl R e\n\nimpl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t\n\nrole V 'x 'y:\n    our x.v: 'y -> str\n\nstruct A 'r { f: () -> ['r] bool }\n\nact E:\n    our o: () -> bool\n\nmy f () = E::o()\n\nmy x = A { f: f }\n\nmy j(k: e) = {n: j k}\n\nmy a = [e::t].p ()\nmy b = ({n: j a}).v (x)" := by
  rw [String.intercalate_cons_cons,spellPart5]
  rfl

private theorem spellPart3 : "\n\n".intercalate ["role R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"\"","role P 'x:\n    type n\n    type w\n    our x.p: () -> n","impl L e","impl R e","impl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t","role V 'x 'y:\n    our x.v: 'y -> str","struct A 'r { f: () -> ['r] bool }","act E:\n    our o: () -> bool","my f () = E::o()","my x = A { f: f }","my j(k: e) = {n: j k}","my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] = "role R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"\"\n\nrole P 'x:\n    type n\n    type w\n    our x.p: () -> n\n\nimpl L e\n\nimpl R e\n\nimpl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t\n\nrole V 'x 'y:\n    our x.v: 'y -> str\n\nstruct A 'r { f: () -> ['r] bool }\n\nact E:\n    our o: () -> bool\n\nmy f () = E::o()\n\nmy x = A { f: f }\n\nmy j(k: e) = {n: j k}\n\nmy a = [e::t].p ()\nmy b = ({n: j a}).v (x)" := by
  rw [String.intercalate_cons_cons,spellPart4]
  rfl

private theorem spellPart2 : "\n\n".intercalate ["role L 'x:\n    type a = e\n    our x.l: () -> str\n    our x.l u = \"\"","role R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"\"","role P 'x:\n    type n\n    type w\n    our x.p: () -> n","impl L e","impl R e","impl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t","role V 'x 'y:\n    our x.v: 'y -> str","struct A 'r { f: () -> ['r] bool }","act E:\n    our o: () -> bool","my f () = E::o()","my x = A { f: f }","my j(k: e) = {n: j k}","my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] = "role L 'x:\n    type a = e\n    our x.l: () -> str\n    our x.l u = \"\"\n\nrole R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"\"\n\nrole P 'x:\n    type n\n    type w\n    our x.p: () -> n\n\nimpl L e\n\nimpl R e\n\nimpl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t\n\nrole V 'x 'y:\n    our x.v: 'y -> str\n\nstruct A 'r { f: () -> ['r] bool }\n\nact E:\n    our o: () -> bool\n\nmy f () = E::o()\n\nmy x = A { f: f }\n\nmy j(k: e) = {n: j k}\n\nmy a = [e::t].p ()\nmy b = ({n: j a}).v (x)" := by
  rw [String.intercalate_cons_cons,spellPart3]
  rfl

private theorem spellPart1 : "\n\n".intercalate ["enum e = t","role L 'x:\n    type a = e\n    our x.l: () -> str\n    our x.l u = \"\"","role R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"\"","role P 'x:\n    type n\n    type w\n    our x.p: () -> n","impl L e","impl R e","impl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t","role V 'x 'y:\n    our x.v: 'y -> str","struct A 'r { f: () -> ['r] bool }","act E:\n    our o: () -> bool","my f () = E::o()","my x = A { f: f }","my j(k: e) = {n: j k}","my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] = "enum e = t\n\nrole L 'x:\n    type a = e\n    our x.l: () -> str\n    our x.l u = \"\"\n\nrole R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"\"\n\nrole P 'x:\n    type n\n    type w\n    our x.p: () -> n\n\nimpl L e\n\nimpl R e\n\nimpl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t\n\nrole V 'x 'y:\n    our x.v: 'y -> str\n\nstruct A 'r { f: () -> ['r] bool }\n\nact E:\n    our o: () -> bool\n\nmy f () = E::o()\n\nmy x = A { f: f }\n\nmy j(k: e) = {n: j k}\n\nmy a = [e::t].p ()\nmy b = ({n: j a}).v (x)" := by
  rw [String.intercalate_cons_cons,spellPart2]
  rfl

private theorem spellPart0 : "\n\n".intercalate ["mod h;","enum e = t","role L 'x:\n    type a = e\n    our x.l: () -> str\n    our x.l u = \"\"","role R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"\"","role P 'x:\n    type n\n    type w\n    our x.p: () -> n","impl L e","impl R e","impl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t","role V 'x 'y:\n    our x.v: 'y -> str","struct A 'r { f: () -> ['r] bool }","act E:\n    our o: () -> bool","my f () = E::o()","my x = A { f: f }","my j(k: e) = {n: j k}","my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] = "mod h;\n\nenum e = t\n\nrole L 'x:\n    type a = e\n    our x.l: () -> str\n    our x.l u = \"\"\n\nrole R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"\"\n\nrole P 'x:\n    type n\n    type w\n    our x.p: () -> n\n\nimpl L e\n\nimpl R e\n\nimpl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t\n\nrole V 'x 'y:\n    our x.v: 'y -> str\n\nstruct A 'r { f: () -> ['r] bool }\n\nact E:\n    our o: () -> bool\n\nmy f () = E::o()\n\nmy x = A { f: f }\n\nmy j(k: e) = {n: j k}\n\nmy a = [e::t].p ()\nmy b = ({n: j a}).v (x)" := by
  rw [String.intercalate_cons_cons,spellPart1]
  rfl

theorem spelled_entry : entryText = "\n\n".intercalate (entryBlocks.map (·.text)) ++ "\n" := by
  change entryText = "\n\n".intercalate ["mod h;","enum e = t","role L 'x:\n    type a = e\n    our x.l: () -> str\n    our x.l u = \"\"","role R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"\"","role P 'x:\n    type n\n    type w\n    our x.p: () -> n","impl L e","impl R e","impl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t","role V 'x 'y:\n    our x.v: 'y -> str","struct A 'r { f: () -> ['r] bool }","act E:\n    our o: () -> bool","my f () = E::o()","my x = A { f: f }","my j(k: e) = {n: j k}","my a = [e::t].p ()\nmy b = ({n: j a}).v (x)"] ++ "\n"
  rw [spellPart0]
  rfl

#print axioms spelled_entry
end C656OrdinaryFrames
