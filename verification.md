# Verification guide for the extension results

Use [the manuscript](output/pdf/extensions.pdf) for theorem numbers. The source tree has two verification targets. The original [SAC](lean/SAC) project supplies fixed-matrix rigidity. The [Revision](lean/Revision) modules import it and treat networks, affine pencils and partially inverted variables.

## Reproduction

Use the locked toolchain in [lean/lean-toolchain](lean/lean-toolchain), Python 3.12, SymPy 1.14 and NetworkX 3.6. From a checkout with elan available, run the following commands. The first command inside `lean` fetches dependencies for a fresh installation. Omit `--fetch` when the dependencies are already available.

```sh
cd lean
python3 -B verify_lean.py --fetch
cd ..
python3 -B verify_revision_lean.py
python3 -B verify_revision.py
```

The [supplementary runner](verify_revision_lean.py) builds every Revision source in dependency order in a temporary directory. It checks the axiom reports of the listed declarations and the exact module set replayed by `leanchecker`. The only permitted axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. The [transcript](revision-lean.txt) gives a SHA-256 for each source after line ending normalization. Replay uses Lean's own kernel with the locked dependencies. The [exact computations](revision-checks.txt) are a separate test of the formulas.

## Where the proofs start and stop

| Manuscript | Entry point | Hypotheses and conclusion |
|---|---|---|
| Lemma 5.4 and the network test in Theorem 5.5 | [vectors_iff_deletion](lean/Revision/CutVectors.lean) | A network construction yields equivalence between the vertex-vector constraints and positivity of the deletion matrix. The columns of `L` are the vertex vectors. |
| Direct sum in Theorem 5.5 | [direct_sum_iff](lean/Revision/Products.lean) | For nonvanishing old factors whose imaginary ratios can be scaled by any positive number, stability of the displayed product expansion is equivalent to factorwise stability. |
| Proposition 6.4 | [determinant_lower](lean/Revision/Determinant.lean) and [slice_minimum](lean/Revision/Attainment.lean) | The lower bound uses one connected diagonal slice. The minimum and compression result also assumes positivity of the base matrix and of the trace at the normalization point. |
| Proposition 6.5 | [reciprocal_compression](lean/Revision/Universal.lean) | One isometry works at all positive tuples for every normalized minimum-order representation of a partially inverted pair. |
| Corollary 6.6 | [frame_minimum](lean/Revision/Global.lean) | For a configuration in basis coordinates with connected bipartite support and nonzero positive semidefinite lift, this gives the exact minimum, simultaneous compression and surjectivity in equal dimensions. |

### Graph conventions

[Built](lean/Revision/Shore.lean) records an inductive construction from two vertices. The edge relation keeps orientation for the construction. The cut and component definitions use its undirected equivalence closure. A subdivision requires connectivity after removing the selected edge. Parallel copies have the same effect on shore connectivity. [Components](lean/Revision/Components.lean) identifies the dimension of functions constant along surviving edges with the number of equivalence classes. The factor of two in the Gram equations converts squared unit lengths to the integral normalization of the matrix.

The reduction of a binary matroid to networks, the forest coefficient formula, and the equivalence between stability and the cut constraints still rely on the manuscript. The finite graph atlas cannot establish that reduction.

### Pencil conventions

[Pencil](lean/Revision/Determinant.lean) encodes the determinant identity for all positive old coordinates and all real values of the new variable. The old matrix is positive definite on this domain and normalized at one positive tuple. Its coordinate increments have fixed positive semidefinite slopes, which is equivalent on the orthant to an affine pencil. The new coefficient is positive semidefinite and the determinant has positive slope in the new variable at the normalization point.

For [ConfigPencil](lean/Revision/Configurations.lean), the equivalence `e` splits indices into basis and nonbasis columns of $[I_r\ C]$. The code uses the transpose of the manuscript's compression space. [SchurLift](lean/Revision/SchurLift.lean) proves the block determinant and trace identities. [Switched](lean/Revision/Switched.lean) proves the polarized identity with both evaluation points free. [Global](lean/Revision/Global.lean) chooses positive weights avoiding every nontrivial cancellation, so the lower bound does not require an extra connectivity assumption on a preselected slice.

The multiplier is an arbitrary real function of the old variables on the positive orthant. For Theorem 6.1 the passage from general coordinates, removal of loops, polynomial divisibility and degree statements still rely on the manuscript. Corollary 6.3 has additional exact subset tests. Neither a replay nor an exact computation establishes novelty.
