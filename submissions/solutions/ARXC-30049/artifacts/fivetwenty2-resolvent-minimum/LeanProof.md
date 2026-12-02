# Reviewing the ten-vertex minimum

Ten is the smallest number of vertices in a finite simple undirected graph for which two distinct resolvent-centrality functions agree at two different admissible positive parameters. This answers the minimum-size question about Figure 2 of Deniskin and Benzi. The proof allows disconnected graphs. [Source paper, Figure 2](https://arxiv.org/pdf/2111.06944#page=12)

The main theorem is `Resolvent.Minimum.ten_is_minimum` in `Proof/ResolventMinimum.lean`. For an adjacency matrix A, the score of vertex i at α is the i-th diagonal entry of (I − αA)⁻¹. An admissible parameter satisfies α > 0 and αρ(A) < 1, where ρ is the spectral radius. The Lean definition `HasTwoTies` requires equality at two such parameters and inequality at a third. That last condition excludes pairs whose scores agree throughout the interval. See `GlobalStatement.lean` for the definitions.

Within the namespace `Resolvent.Minimum`, the statement is

```lean
theorem ten_is_minimum :
    IsLeast {n : ℕ | ∃ G : SimpleGraph (Fin n), HasTwoTies G} 10
```

## Reproduce the complete proof

Use a Unix-like system with Python 3.9 or newer and Lean’s toolchain manager, elan, with Lake on your path. The project pins Lean and Mathlib to v4.36.0. Run these commands from the directory containing the archive.

```sh
tar -xzf ResolventMinimum.tar.gz
cd ResolventMinimum
lake exe cache get
python3 verify.py --jobs 2
```

The verifier builds the project modules from source, replays the final module with Lean’s `leanchecker`, and prints the axioms used by the theorem. Running the same command again resumes a previous build. Add `--fresh` to rebuild every project module or `--replay-all` to replay each project module separately.

The archive contains the complete multi-file proof and its finite certificates. The submission also supplies two standalone files for the site’s single-file Lean checks. `TenVertexWitness.lean` verifies the example, and `SmallGraphs.lean` proves the lower bound through five vertices. Use the archive to verify the exclusion through nine vertices and the resulting minimum.

## Follow the proof

The source files below are in the archive’s `Proof/` directory.

1. **Check the ten-vertex example.** In `Actual.lean`, `ten_vertex_witness` proves that the paper’s vertices 3 and 4 tie at α = (√6 − 2)/2 and α = 1/4, and have different scores at α = 1/5. Lean uses indices 2 and 3 for those vertices. `Spectral.lean` bounds the graph’s spectral radius by 39/10, which puts all three parameters inside the admissible interval.
2. **Reduce the lower bound to a finite search.** `Cofactor.lean` converts a tie into equality of two vertex-deleted characteristic polynomials at x = 1/α. On nine vertices, deleting both marked vertices leaves a seven-vertex graph. `CoreCoverage.lean` proves that 1,044 representatives cover every seven-vertex core. Each marked vertex has 128 possible neighborhoods in that core. Equal neighborhoods give identical scores, leaving 8,485,632 unordered pairs of distinct neighborhoods across the representatives. `Marked.lean` records how the two marked vertices attach to a representative, including their possible edge to each other.
3. **Check the polynomial calculations.** `SpokeSound.lean` proves the formula relating the computed coefficients to the characteristic polynomials of the vertex deletions. `ScreenRoots.lean` connects coefficient sign tests to bounds on positive roots. `TerminalSound.lean` proves the required bound for all 66 pairs on the final exception list. `TraceAll.lean` and `PencilCensus.lean` collect the per-representative certificates.
4. **Read the lower and upper bounds together.** `CompleteMinimum.lean` proves that two admissible ties in a graph of order at most nine force equality throughout the interval (`noDoubleTiesThroughNine`). Adding isolated vertices preserves the scores of the original vertices, so the order-nine result covers the smaller orders. `ResolventMinimum.lean` combines this with the ten-vertex example and prints the axioms of the final theorem.
