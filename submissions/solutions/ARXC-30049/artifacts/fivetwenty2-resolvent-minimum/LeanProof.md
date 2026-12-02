# Reviewing the ten-vertex minimum

Ten is the smallest number of vertices in a finite simple undirected graph for which two distinct resolvent-centrality functions agree at two different admissible positive parameters. This answers the minimum-size question about Figure 2 of Deniskin and Benzi. The proof allows disconnected graphs. [Source paper, Figure 2](https://arxiv.org/pdf/2111.06944#page=12)

The main theorem is `Resolvent.Minimum.ten_is_minimum` at the end of [ResolventMinimum.lean](ResolventMinimum.lean). For an adjacency matrix A, the score of vertex i at α is the i-th diagonal entry of (I − αA)⁻¹. An admissible parameter satisfies α > 0 and αρ(A) < 1, where ρ is the spectral radius. The Lean definition `HasTwoTies` requires equality at two such parameters and inequality at a third. That last condition excludes pairs whose scores agree throughout the interval. The `GlobalStatement` section defines the score and the admissible interval.

Within the namespace `Resolvent.Minimum`, the statement is

```lean
theorem ten_is_minimum :
    IsLeast {n : ℕ | ∃ G : SimpleGraph (Fin n), HasTwoTies G} 10
```

## Reproduce the complete proof

The primary proof is one Lean source file. It contains the graph witness, the lower bound for every smaller graph, and the finite certificates. It imports the repository’s pinned Mathlib libraries. No other submission file is needed to check the theorem.

With the repository checked out and the Lean 4.36.0 toolchain installed, run the following commands.

```sh
(cd formal && lake exe cache get)
python tools/lean_check.py --require-compile --require-kernel-recheck \
  submissions/solutions/ARXC-30049/artifacts/fivetwenty2-resolvent-minimum/ResolventMinimum.lean
```

The repository checker compiles the source, independently replays its declarations with Lean’s kernel, and audits their axioms.

The [earlier multi-file project](ResolventMinimum.tar.gz) contains a second way to replay the result. Extract it, run `lake exe cache get` in its project directory, then run `python3 verify.py --jobs 2`. The original [computational proof](proof.pdf) and its reproduction code are also included.

## Follow the proof

The names below identify the corresponding proof sections. The archive also supplies them as separate source files under `Proof/`.

1. **Check the ten-vertex example.** In `Actual`, `ten_vertex_witness` proves that the paper’s vertices 3 and 4 tie at α = (√6 − 2)/2 and α = 1/4, and have different scores at α = 1/5. Lean uses indices 2 and 3 for those vertices. `Spectral` bounds the graph’s spectral radius by 39/10, which puts all three parameters inside the admissible interval.
2. **Reduce the lower bound to a finite search.** `Cofactor` converts a tie into equality of two vertex-deleted characteristic polynomials at x = 1/α. On nine vertices, deleting both marked vertices leaves a seven-vertex graph. `CoreCoverage` proves that 1,044 representatives cover every seven-vertex core. Each marked vertex has 128 possible neighborhoods in that core. Equal neighborhoods give identical scores, leaving 8,485,632 unordered pairs of distinct neighborhoods across the representatives. `Marked` records how the two marked vertices attach to a representative, including their possible edge to each other.
3. **Check the polynomial calculations.** `SpokeSound` proves the formula relating the computed coefficients to the characteristic polynomials of the vertex deletions. `ScreenRoots` connects coefficient sign tests to bounds on positive roots. `TerminalSound` proves the required bound for all 66 pairs on the final exception list. `TraceAll` and `PencilCensus` collect the per-representative certificates.
4. **Read the lower and upper bounds together.** `CompleteMinimum` proves that two admissible ties in a graph of order at most nine force equality throughout the interval (`noDoubleTiesThroughNine`). Adding isolated vertices preserves the scores of the original vertices, so the order-nine result covers the smaller orders. `ResolventMinimum` combines this with the ten-vertex example and prints the axioms of the final theorem.
