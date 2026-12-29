"""Run from the repository root after the locked Lean dependencies have been fetched."""
from pathlib import Path
import hashlib
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent / "lean"
CASES = {
    "Bond": ["Bond.endpoints", "Bond.unit_bond", "Bond.rows", "Bond.k4"],
    "Subdivision": ["Revision.row_sums", "Revision.form_update", "Revision.unchanged"],
    "Gram": ["Revision.gram_embedding", "Revision.dimension_count"],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check():
    print(subprocess.check_output(["lean", "--version"], cwd=ROOT, encoding="utf8").strip())
    for module, names in CASES.items():
        path = Path("Revision") / (module + ".lean")
        source = (ROOT / path).read_text(encoding="utf8")
        if re.search(r"\b(?:sorry|admit|axiom|sorryAx|native_decide|unsafe)\b", source):
            sys.exit(f"Review proof source: {path}")
        result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8")
        print(path.as_posix(), hashlib.sha256(source.encode()).hexdigest(), flush=True)
        print(result.stdout.strip(), flush=True)
        result.check_returncode()
        for name in names:
            reports = re.findall(re.escape(f"'{name}' depends on axioms: ") + r"\[([^\]]*)\]", result.stdout)
            if not reports or any(set(item.split(", ")) - ALLOWED for item in reports):
                sys.exit(f"Missing or unexpected axiom report for {name}")
    print("Passed 3 Lean files and 9 selected axiom reports. Scope is limited to the stated lemmas.")


if __name__ == "__main__":
    check()
