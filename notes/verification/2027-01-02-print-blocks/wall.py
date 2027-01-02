"""Keep the same paired CLI protocol and record wait4's CPU and paging detail."""
from pathlib import Path

path = Path("notes/verification/2027-01-02-bundled-print/measure.py")
source = path.read_text()
for find, replace in [
    ('"rss_kib"]', '"rss_kib", "user_ns", "system_ns", "minor", "major"]'),
    ('usage.ru_maxrss]', '''usage.ru_maxrss,
                  round(1e9 * usage.ru_utime), round(1e9 * usage.ru_stime),
                  usage.ru_minflt, usage.ru_majflt]'''),
]:
    assert source.count(find) == 1
    source = source.replace(find, replace)
exec(compile(source, str(path), "exec"), {"__name__": "__main__", "__file__": str(path)})
