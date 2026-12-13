# Checking the proofs

The [main statement](../Problems/DiskFive/Statement.lean) quantifies over a finite injective family of points of $\mathbb R^2$. A single closed disk of nonnegative radius strictly below one must contain all of them. Every map to four colours must give the same colour to some pair with squared distance exactly one.

The [threshold statement](../Problems/DiskFive/CriticalStatement.lean) uses arbitrary centres in `Achieved`. It includes the endpoint and the infimum. The [algebraic specification](../Problems/DiskFive/Algebraic/Statement.lean) additionally requires a rational enclosing radius with slack, a proper five-colouring and a four-colouring after each single vertex deletion.

## Lean

From this repository, run

```sh
lake build
lake env lean Check.lean
```

[Check.lean](../Check.lean) checks explicit goal types, prints the main definitions, and rejects transitive axioms outside `propext`, `Classical.choice` and `Quot.sound`. The joint [Bundle](../Problems/DiskFive/Release/Bundle.lean) is a conjunction with no external theorem hypotheses. The OpenAI spectral input is built from local Lean sources. See [its provenance](../Problems/DiskFive/OAI/README.md). The repository uses no SAT solver to prove the disk threshold.

## Kernel replays

The following are the original checks of the corresponding Lean sources in the research workspace, dated 13 December 2026. That workspace uses the same pinned Lean and Mathlib revisions. Its first build used a third-party Mathlib cache. The attached logs cover the indicated declarations and their transitive dependencies. A count measures the size of a single export. The exports overlap.

| Declaration under `Problems.DiskFive` | Check | Declarations | Log |
|---|---|---:|---|
| `Solution.Main` | Fixed goal `Statement.Main` and independent kernel | 80,475 | [main.log](main.log) |
| `Sharp.ExactResults` | Four radius statements and independent kernel | 80,562 | [exact.log](exact.log) |
| `Corollaries.Results` | Algebraic vertex-critical witnesses and disk spectrum | 80,631 | [corollaries.log](corollaries.log) |

All three runs used [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) and [nanoda](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929), with the same three permitted axioms. The fixed `Statement.lean` SHA-256 is `2c6e34bd7dae9b27e8279e299473ed8bc57d9796ee671d93ac1df92a5719c86d`.

## Map from the manuscript to the code

| Topic | Entry point |
|---|---|
| Local transfer for arbitrary colourings | [Transfer](../Problems/DiskFive/Transfer/Solution.lean) |
| Sampling and local transitions | [Sampling](../Problems/DiskFive/Forest/Sampling.lean) |
| Four directions and forests | [Endpoint](../Problems/DiskFive/Forest/Endpoint.lean) and [Forest](../Problems/DiskFive/Forest/Forest.lean) |
| Approximation and the annulus obstruction | [Approximation](../Problems/DiskFive/Topology/Approximation.lean) and [Components](../Problems/DiskFive/Components.lean) |
| Finite witnesses and infimum | [Critical](../Problems/DiskFive/Critical.lean) and [Sharp](../Problems/DiskFive/Sharp.lean) |
| Four and five colours, including the boundary | [Lower](../Problems/DiskFive/Lower/Borel.lean) and [Five](../Problems/DiskFive/Five/Borel.lean) |
| Algebraic coordinates and five-chromatic disks | [Corollaries](../Problems/DiskFive/Corollaries.lean) |

The paper and Lean development make some different intermediate choices. For example, the paper uses periodic copies of the disk. The formal argument uses a separated family of centres. They prove the same radius conclusions. The short alternative three-colour argument in the final section of the paper is a written proof outside this bundle.

To rebuild the paper with pdfLaTeX, latexmk and the required TeX packages installed, run `bash paper/build.sh`.
