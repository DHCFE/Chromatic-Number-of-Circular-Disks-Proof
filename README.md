# The exact five-colour threshold for Euclidean disks

[Read the manuscript (PDF)](paper/disk-five.pdf) · [LaTeX source](paper/disk-five.tex) · [中文证明](Problems/DiskFive/proofs/sharp.md) · [Lean theorem](Problems/DiskFive/Sharp.lean) · [Verification](verification/README.md)

How small can a disk be if it contains a finite set of points that **forces five colours** when every two points at distance exactly one must receive different colours?

Write $r_5$ for the infimum of the radii of such disks. The result proved here is

$$
\boxed{r_5 = R_\ast = \sqrt{\frac43-\frac1{\sqrt3}} = 0.869472865674201\ldots}
$$

**The infimum is not attained.** The closed disk of radius $R_\ast$ admits a proper Borel four-colouring. For every $R>R_\ast$, the open disk of radius $R$ about the origin contains a finite set with real algebraic coordinates whose full unit-distance graph has chromatic number exactly five. The set can be chosen so that deleting any one vertex leaves a four-colourable graph.

In particular, $R=0.87$ works. This is an existence proof by compactness. It gives neither a vertex count nor a table of coordinates for a particular graph.

## How the proof works

1. A local version of the spectral transfer in [OpenAI's plane-colouring work](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/paper.pdf) turns a putative colouring of the algebraic points into a measurable partition on the disk.
2. Look at which colours can appear on nearby unit circles. A cycle in the local graph of colour changes would force incompatible choices on four arcs, or a unit equilateral triangle strictly inside a disk smaller than its circumradius.
3. If the local graphs are all forests on a suitable annulus, smoothing and counting transitions on its two boundary circles give incompatible winding numbers.
4. Compactness gives a finite witness. The matching four-colouring is due to D. H. J. Polymath. The paper supplies a boundary rule that works for the entire closed disk.

## Reproduce the formal result

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The first command retrieves the Mathlib build cache and can be omitted for a source build.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

The toolchain is Lean **4.33.1**. The [manifest](lake-manifest.json) fixes the dependency revisions. Start with [the question](Problems/DiskFive/Statement.lean), [the exact threshold](Problems/DiskFive/CriticalStatement.lean) and [the algebraic witness specification](Problems/DiskFive/Algebraic/Statement.lean). The [bundle](Problems/DiskFive/Release/Bundle.lean) collects the conclusions, and [the verification notes](verification/README.md) distinguish the results checked by Lean and by the separate nanoda kernel.

## Context and attribution

OpenAI Codex generated the research draft and the disk-specific Lean proofs. The project initiator supplied the question, references and a geometric search idea. Page 14 of the manuscript details the use of AI in the arguments and literature review. This draft has not undergone external peer review. The [Polymath16 discussion](https://dustingmixon.wordpress.com/2021/02/01/polymath16-seventeenth-thread-declaring-victory/) and D. H. J. Polymath, *Geombinatorics* **30** (2021), 190–201, give the disk problem and the endpoint construction. The [adapted upstream Lean library](Problems/DiskFive/OAI/README.md) includes its [Apache 2.0 license](Problems/DiskFive/OAI/LICENSE) and a record of local changes.

An [unsigned draft preserved in the history of Aaryav Seth's repository](https://github.com/seth0aaryav/plane-colouring-data/blob/b9b3d89d31f56483f96445b9e2514b347deaed8c/r5/strict-radius/strict-radius.pdf) also proposes $r_5<1$ and uses a similar localization step. It gives no explicit smaller radius. The [subsequent removal](https://github.com/seth0aaryav/plane-colouring-data/commit/8f84940d66fef674e1086c0139ba47366ce69af0) does not establish its mathematical status. We make no priority claim for the strict inequality or the periodic localization.

## 中文摘要

规定平面上相距恰好 1 的点必须异色。我们证明，能容纳不可四色有限单位距离图的闭圆盘半径恰为开区间 $(R_\ast,\infty)$。临界闭盘仍能四色，半径只要再大一点就一定能找到有限五色图。证明允许任意染色，无须事先假定可测性。结论给出代数坐标见证的存在性，尚未提取具体点表。

- [阈值上界与有限性](Problems/DiskFive/proofs/sharp.md)
- [临界闭盘四色与边界处理](Problems/DiskFive/proofs/lower_algebra.md)
- [闭单位盘五色](Problems/DiskFive/proofs/lower_five.md)
- [半径不超过 1 时的开闭盘色数表](Problems/DiskFive/proofs/spectrum.md)
