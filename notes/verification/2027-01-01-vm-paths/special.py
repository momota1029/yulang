"""Exercise less common opcodes using the existing integration test programs."""
from pathlib import Path
import json
import re
import sys

folder = Path(sys.argv[1]) / 'special'
folder.mkdir()
tests = Path(__file__).resolve().parents[3] / 'crates/yu-core/tests/cps_runtime'
for file, name in [
    ('control', 'restoring_a_cut_keeps_the_address_of_the_outer_sub'),
    ('control', 'loop_labels_select_redo_next_and_last_without_rolling_back_state'),
    ('members', 'a_lexical_division_selects_its_width_before_evaluating_the_operator'),
    ('members', 'each_resume_restores_its_width_evidence'),
    ('members', 'a_width_slot_is_local_to_the_application'),
    ('members', 'each_read_of_a_lexical_alias_has_its_own_widths_after_the_captures'),
    ('errors', 'bound_error_values_are_built_before_throw'),
]:
    text = (tests / (file + '.rs')).read_text().split('fn ' + name + '()', 1)[1].split('\n}', 1)[0]
    block = re.search(r'r(#+)"(.*?)"\1,\s*("(?:[^"\\]|\\.)*")', text.replace('\\\n         ', ''), re.S)
    assert block, name
    (folder / (name + '.yu')).write_text(block[2])
    (folder / (name + '.out')).write_text(json.loads(block[3]))
