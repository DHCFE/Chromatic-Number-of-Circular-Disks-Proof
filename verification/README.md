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

## Replay the complete bundle

The [replay script](replay.sh) builds the Lean project, runs [Check.lean](../Check.lean), checks the dependency revisions, exports all eleven conclusions together and checks the resulting proof term with **nanoda**, an independent kernel implementation written in Rust. Run it from the repository root with Git, Bash, Python 3, elan, Cargo, Zstandard and `sha256sum` on your path. The compiler, source dependencies and two pinned checker repositories require network access on first use.

```sh
# Optional Mathlib build cache
lake exe cache get
bash verification/replay.sh
```

The [configuration](nanoda.json) rejects all axioms except the three listed above and prints the statement definitions for inspection. An example [full kernel output](bundle.log) ends with `Checked 80706 declarations with no errors`. To inspect the mathematical claim itself, read the printed definitions of `Achieved`, `SharpThreshold`, `SharpInf`, `ExactInside` and `SharpAlgebraic` together with `Release.Bundle`.

On 13 December 2026 a fresh build of the standalone project reused the pinned packages and their compiled dependencies. We compared all 161 theorem modules, both Lean entry files, the toolchain, Lake configuration and dependency manifest with commit [498ebef](https://github.com/DHCFE/Chromatic-Number-of-Circular-Disks-Proof/tree/498ebeff88d24b25a8c4f49ebd1f79342a202175). The build completed and the exported bundle was byte-for-byte identical to the one from the research workspace. Both replays produced the same printed statements and final count.

The generated object stays in `.build/Bundle.ndjson.zst`. To recheck just this object, run

```sh
bash verification/replay.sh .build/Bundle.ndjson.zst
zstd -dc .build/Bundle.ndjson.zst | sha256sum
```

This shorter command checks the supplied proof object independently of the files in the working tree. Use the no-argument command to re-export from source. The SHA-256 of the **uncompressed** export in our two runs was `1d8f76744ddcc9fb26bb85ee0febf3f398705fb304f2890178d484110d4e4bd3`. Export order can vary between environments. The mathematical checks concern the statements, dependencies, accepted axioms and proof terms.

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
