//! A later named argument suspends before a positional write. Resume
//! on both paths, using an intervening write to observe their order.
use super::*;

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str(
        r#"
def selectedLog (c : Selected.Choice) (out sel : Key) :=
  let test : Trace 0 Bool := .ask (raw sel) 0 fun n => .ret (n == 1)
  let arg : Trace 0 Nat := .ask (raw out) 7 fun _ => .ret 0
  let call := test.bind fun b => (c.select b).interpret arg
  let both := call.handle (raw sel) (fun _ => true) Trace.ret
    (fun _ k => (k 1).bind fun _ => .ask (raw out) 9 fun _ => k 0)
  observe out both []
"#,
    );
    for (i, (choice, expected)) in [
        ("if on: silent else: id", b"9\n7\n"),
        ("if on: id else: silent", b"7\n9\n"),
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!(
            "act sel:
    our pick: () -> bool
my silent (x:[out] _)=catch x: out::write _,k -> silent(k())
my id x=x
our h {{on=true}}={choice}
our write ()=say 7
our choose ()=sel::pick()
our log ()=h(write(),on=choose())
my both(x:[sel] _)=catch x: sel::pick(),k -> {{k true; say 9; k false}}
both (log ())"
        );
        let script = prelude.compile_script(src.into()).unwrap();
        let schemes = script.schemes();
        let h = &schemes[0].1;
        assert_eq!(h.to_string(), "{on?: bool} -> 'a ['e[out, 'e]] -> ['e] 'a");
        let graph = h.branches_report.as_deref().expect("console selection");
        let row = |i: usize| {
            schemes[i]
                .1
                .activate(&[], &[Row::new()])
                .unwrap()
                .steps
                .remove(0)
        };
        let (out, sel) = (row(1), row(2));
        let key = |r: &Row| {
            assert_eq!(r.len(), 1);
            let m = r.iter().next().unwrap();
            (m.parent, m.op)
        };
        let (o, s) = (key(&out), key(&sel));
        assert_ne!(o, s);
        assert_eq!(row(3), &out | &sel);
        let mut bytes = Vec::new();
        assert_eq!(script.run(&mut bytes, 128).unwrap(), ["()"]);
        assert_eq!(bytes, expected);
        let log = bytes
            .as_chunks::<2>()
            .0
            .iter()
            .map(|b| b[0] - b'0')
            .collect::<Vec<_>>();
        writeln!(
            proof,
            "def choice{i} : Selected.Choice := {graph}
theorem valid{i} : choice{i}.check = true := by decide +kernel
theorem merged{i} {{n : Nat}} (r : Row n) (x : Mark n) :
    choice{i}.family.output r x ↔ r x :=
  choice{i}.unchanged valid{i} (by decide +kernel) rfl r x
theorem minimal{i} {{n : Nat}} (r pre output : Row n) :
    choice{i}.Covers r pre output ↔ ∀ x, join r pre x → output x :=
  choice{i}.mixed valid{i} (by decide +kernel) rfl r pre output
theorem residual{i} {{n : Nat}} (r pre : Row n) (test : Trace n Bool) (arg : Trace n Nat)
    (hs : StateRows.safe pre test) (ha : StateRows.safe r arg) :
    (observe (key {o:?}) (test.bind fun b => (choice{i}.select b).interpret arg) []).Fits
      (Fresh.ScriptHost.close (key {o:?}) (join r pre)) (fun _ => True) := by
  have h := Trace.Fits.mono (choice{i}.execution valid{i} r pre test hs arg ha)
    (fun x h => Or.imp (merged{i} r x).mp id h) (fun _ => id)
  exact terminal (key {o:?}) _ h []
theorem selected{i} : selectedLog choice{i} (key {o:?}) (key {s:?}) =
    .ret ({log:?},0) := by rfl
#print axioms valid{i}
#print axioms merged{i}
#print axioms minimal{i}
#print axioms residual{i}
#print axioms selected{i}"
        )
        .unwrap();
    }
}
