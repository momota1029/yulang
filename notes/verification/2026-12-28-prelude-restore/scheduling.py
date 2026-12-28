"""Measure CPU service separately from wall time on the same OS thread."""
from pathlib import Path

p = Path("src/main.rs")
original = p.read_text()
a = original.index('    } else if mode == "time"')
b = original.index("    } else {\n        let (_, f) =", a)
p.write_text(original[:a] + '''    } else if mode == "time" {
        fn scheduled() -> [u64; 3] {
            let fields = std::fs::read_to_string("/proc/thread-self/schedstat").unwrap();
            let mut nums = fields.split_whitespace().map(|s| s.parse().unwrap());
            std::array::from_fn(|_| nums.next().unwrap())
        }
        let orders = [[0,1,3,2], [1,2,0,3], [2,3,1,0], [3,0,2,1]];
        println!("sample,position,variant,ns,cpu_ns,runqueue_ns,slices");
        for sample in 0..=24 {
            let order = if sample == 0 { [0,1,2,3] } else { orders[(sample-1)%4] };
            for (j, &index) in order.iter().enumerate() {
                let (v, f) = VARIANTS[index];
                let a = scheduled();
                let start = Instant::now();
                let result = black_box(restore(v, f));
                let ns = start.elapsed().as_nanos();
                let b = scheduled();
                drop(result);
                println!("{sample},{j},{v},{ns},{},{},{}",b[0]-a[0],b[1]-a[1],b[2]-a[2]);
            }
        }
''' + original[b:])
