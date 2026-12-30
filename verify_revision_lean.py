"""Run from the repository root after the locked Lean dependencies have been fetched."""
from pathlib import Path
import hashlib
import os
import tempfile
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent / "lean"
CASES = {
    "Bond": ["Bond.endpoints", "Bond.unit_bond", "Bond.rows", "Bond.k4"],
    "Subdivision": ["Revision.row_sums", "Revision.form_update", "Revision.unchanged"],
    "Network": ["Revision.Network.canonical", "Revision.Network.unique", "Revision.Network.psd_test"],
    "Shore": ["Revision.Network.split_bonds", "Revision.Network.graph_psd"],
    "MatrixCriterion": ["Revision.Network.matrix_criterion"],
    "Deletion": ["Revision.Network.old_count", "Revision.Network.new_count"],
    "ClosedForm": ["Revision.Network.update_entry", "Revision.Network.closed_form",
                   "Revision.Network.deletion_criterion"],
    "Components": ["Revision.Network.component_count", "Revision.Network.gram_iff_deletion"],
    "CutVectors": ["Revision.Network.mem_bonds", "Revision.Network.vectors_iff_deletion"],
    "Products": ["Revision.stable_ratio", "Revision.product_ratio", "Revision.stable_product",
                 "Revision.direct_sum_iff"],
    "FivePoint": ["Revision.affine_solution", "Revision.polynomial_solution", "Revision.mixed_energy"],
    "Slice": ["Revision.diagonal_data", "Revision.slice_kernel"],
    "Reciprocal": ["Revision.clear_separate", "Revision.reciprocal_rigidity"],
    "Span": ["Revision.rank_one_mem"],
    "Size": ["Revision.projected_lower", "Revision.matrix_lower"],
    "UpperSize": ["Revision.matrix_upper"],
    "Space": ["Revision.compression_dim"],
    "Lower": ["Revision.realization_lower", "Revision.realization_span"],
    "Gram": ["Revision.gram_embedding", "Revision.dimension_count"],
    "Systems": ["Revision.kernel_from_slopes", "Revision.embed_of_kernel"],
    "Switched": ["Revision.Realizes.energy", "Revision.Realizes.polar"],
    "Comparison": ["Revision.same_kernel", "Revision.response_embedding"],
    "Determinant": ["Revision.rank_one_slope", "Revision.scalar_from_det", "Revision.Pencil.response",
                    "Revision.determinant_lower", "Revision.determinant_embedding"],
    "Construction": ["Revision.exists_response"],
    "Coordinates": ["Revision.normalized_basis"],
    "Attainment": ["Revision.transfer_det", "Revision.solution_pencil", "Revision.response_to_pencil",
                   "Revision.sharp_pencil", "Revision.slice_minimum"],
    "Universal": ["Revision.restrict_solution", "Revision.minimal_span",
                  "Revision.reciprocal_compression"],
    "SchurLift": ["Revision.corner_adj", "Revision.block_identity"],
    "Configurations": ["Revision.frame_identity", "Revision.frame_compression"],
    "FrameSize": ["Revision.frame_pd", "Revision.frame_step", "Revision.frame_sharp",
                  "Revision.frame_lower"],
    "Global": ["Revision.generic_weights", "Revision.connected_freeze",
               "Revision.trace_adj_positive", "Revision.frame_minimum"],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(build):
    modules = {p.stem for p in (ROOT / "Revision").glob("*.lean")}
    if modules != set(CASES):
        sys.exit("Update the verification targets for the Revision directory.")
    (build / "Revision").mkdir()
    env = os.environ.copy()
    env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
    print(subprocess.check_output(["lean", "--version"], cwd=ROOT, encoding="utf8").strip())
    for module, names in CASES.items():
        path = Path("Revision") / (module + ".lean")
        source = (ROOT / path).read_text(encoding="utf8")
        if re.search(r"\b(?:sorry|admit|axiom|sorryAx|native_decide|unsafe)\b", source):
            sys.exit(f"Review proof source: {path}")
        result = subprocess.run(["lean", "-o", str(build / path.with_suffix(".olean")), str(path)],
                                cwd=ROOT, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8")
        print(path.as_posix(), hashlib.sha256(source.encode()).hexdigest(), flush=True)
        print(result.stdout.strip(), flush=True)
        result.check_returncode()
        for name in names:
            reports = re.findall(re.escape(f"'{name}' depends on axioms: ") + r"\[([^\]]*)\]", result.stdout)
            if not reports or any(set(item.split(", ")) - ALLOWED for item in reports):
                sys.exit(f"Missing or unexpected axiom report for {name}")
    replay = subprocess.run(["leanchecker", "-v", "Revision"], cwd=ROOT, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8")
    print(replay.stdout.strip(), flush=True)
    replay.check_returncode()
    seen = set(re.findall(r"(?m)^replaying ([\w.]+)", replay.stdout))
    if seen != {"Revision." + m for m in CASES}:
        sys.exit("Kernel replay missed one or more Revision modules.")
    print(f"Passed {len(CASES)} Lean files and {sum(map(len, CASES.values()))} selected axiom reports.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--inside-lake"]:
        with tempfile.TemporaryDirectory(prefix="revision-lean-") as folder:
            check(Path(folder))
    else:
        subprocess.run(["lake", "env", sys.executable, "-X", "utf8", str(Path(__file__).resolve()),
                        "--inside-lake"], cwd=ROOT, check=True)
