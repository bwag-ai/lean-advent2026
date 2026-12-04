#!/usr/bin/env python3
"""Add a new Advent of Code day to this project.

Usage:
    python3 new_day.py        # next day after the highest existing DayN folder
    python3 new_day.py 7      # a specific day

Creates DayN/ with Solution.lean, Spec.lean and Proofs.lean templates, and adds the
DayN library and dayN executable to lakefile.toml (plus defaultTargets).
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LAKEFILE = ROOT / "lakefile.toml"

SOLUTION = """\
import Batteries
import Std.Data.HashMap
import Std.Data.HashSet
open Std

namespace Day{n}

abbrev Input := List String

def parse (input : String) : Input :=
  input.trimAscii.toString.splitOn "\\n"

def part1 (input : Input) : Nat :=
  0

def part2 (input : Input) : Nat :=
  0

end Day{n}


open Day{n}

def main (args : List String) : IO Unit := do
  let input := parse (← IO.FS.readFile args[0]!)
  IO.println s!"Part 1: {{part1 input}}"
  IO.println s!"Part 2: {{part2 input}}"
"""

SPEC = """\
import Mathlib
import Day{n}.Solution

namespace Day{n}


end Day{n}
"""

PROOFS = """\
import Day{n}.Solution
import Day{n}.Spec
import Mathlib

namespace Day{n}


end Day{n}
"""

LIB_BLOCK = """\
[[lean_lib]]
name = "Day{n}"
globs = ["Day{n}.+"]

"""

EXE_BLOCK = """
[[lean_exe]]
name = "day{n}"
root = "Day{n}.Solution"
"""


def next_day() -> int:
    days = [int(m.group(1)) for p in ROOT.iterdir()
            if p.is_dir() and (m := re.fullmatch(r"Day(\d+)", p.name))]
    return max(days, default=0) + 1


def update_lakefile(n: int) -> None:
    text = LAKEFILE.read_text()
    if re.search(rf'^name = "Day{n}"$', text, re.M):
        sys.exit(f"lakefile.toml already has a Day{n} library; nothing changed.")

    # defaultTargets = [...]: append "DayN", "dayN"
    def add_targets(m: re.Match) -> str:
        items = m.group(1).strip()
        new = f'"Day{n}", "day{n}"'
        return f"defaultTargets = [{items + ', ' if items else ''}{new}]"
    text, count = re.subn(r"^defaultTargets = \[(.*)\]$", add_targets, text, count=1, flags=re.M)
    if count == 0:
        print("note: no defaultTargets line found; skipped it")

    # library block goes just before the first [[lean_exe]], keeping libs grouped
    lib = LIB_BLOCK.format(n=n)
    m = re.search(r"^\[\[lean_exe\]\]", text, re.M)  # a header line, not a mention in a comment
    text = text[:m.start()] + lib + text[m.start():] if m else text.rstrip("\n") + "\n\n" + lib

    # executable block goes at the end
    text = text.rstrip("\n") + "\n" + EXE_BLOCK.format(n=n)
    LAKEFILE.write_text(text)


def main() -> None:
    if len(sys.argv) > 2 or (len(sys.argv) == 2 and not sys.argv[1].isdigit()):
        sys.exit(__doc__)
    n = int(sys.argv[1]) if len(sys.argv) == 2 else next_day()

    folder = ROOT / f"Day{n}"
    if folder.exists():
        sys.exit(f"{folder.name}/ already exists; nothing changed.")

    update_lakefile(n)
    folder.mkdir()
    (folder / "Solution.lean").write_text(SOLUTION.format(n=n))
    (folder / "Spec.lean").write_text(SPEC.format(n=n))
    (folder / "Proofs.lean").write_text(PROOFS.format(n=n))

    print(f"Created Day{n}/ (Solution.lean, Spec.lean, Proofs.lean) and updated lakefile.toml.")
    print(f"Put your puzzle input in Day{n}/input, then: lake build day{n} && lake exe day{n} Day{n}/input")


if __name__ == "__main__":
    main()
