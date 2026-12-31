"""Instrument a disposable archive of either side of the index change."""
import runpy
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
earlier = root / "2026-12-31-direct-ports" / "work.py"
main = root / "2026-12-31-main-inference" / "work.py"


def stages(script, insert, step):
    runpy.run_path(str(earlier))["stages"](script, insert, step)
    graph = script / "rows/graph"
    direct = graph / "direct.rs"
    lists = graph / "lists.rs"
    insert(lists, "fn root(&mut self, mut i: Id) -> Id {", step("roots"))
    insert(direct, "fn insert_list(&mut self, id: Id, item: Id) {", step("insert"))
    insert(direct, "fn list_or_insert(&mut self, id: Id, item: Id) -> Id {", step("entry"))
    insert(direct, "fn insert_join(&mut self, id: Id) {", step("joins"))
    if (graph / "slots.rs").exists():
        insert(lists, "for &owner in g.list_heads.values() {", step("owners"))
        insert(graph / "slots.rs", "fn save(&mut self, owner: Id, index: Id) {", step("wide"))
    else:
        insert(lists, "for item in centers.values_mut() {", step("owners"))
        insert(direct, "for item in physical.values_mut() {", step("extra_roots"))
        insert(direct, "lists.insert(key, item);", step("extra_insert"))
        insert(direct, "lists.entry(key).or_insert(item);", step("extra_entry"))
        insert(direct, ".insert(key);", step("extra_join"))


if __name__ == "__main__":
    runpy.run_path(str(main))["prepare"](Path(sys.argv[1]), stages)
