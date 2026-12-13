# Source and compatibility record

These Lean files are adapted from OpenAI,
[*The Euclidean plane is not five-colorable*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/paper.pdf),
23 September 2026. The original code is in
[openai/math, lean/OAI](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI)
at revision `0a7d702ba75db81ba09de7600adeefcd637588c1`. The upstream
[Apache License 2.0](LICENSE) accompanies the files. Each adapted source is
marked at the top. The word “OAI” here denotes that upstream library.
Its spectral rigidity theorem and analysis of colour transitions are
prior work.

## Scope

The 67 modules are the upstream import closure of
`Geometry/PlaneColoring/{BorelTransfer,PaletteTransport,GraphPatches,ContinuumLimits}.lean`.
They supply, among other things, the proof about invariant character laws.
The radius theorem is not imported. Its assembly is in
[Sharp.lean](../Sharp.lean). Some imported modules have results that are
unnecessary for the final proof. The verifier exports only declarations
reachable from the acceptance theorem.

| Source | Lean | Mathlib revision |
|---|---|---|
| Upstream | 4.34.1 | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| OpenMath | 4.33.1 | `0df444a360eaa60ab8c11dca51a86af692955474` |

## Local changes

[The preparation script](../search/port.py) prefixes imports with
`Problems.DiskFive.` and adds the provenance header. Mathematical namespaces
are unchanged. [compat.patch](compat.patch) records all further changes
relative to that deterministic transformation. They cover changed lemma
names and proof syntax, explicit typeclass arguments, and a few replacement
proofs using the older API. For example,

* the probability measure on a pushforward is supplied explicitly by
  `Measure.isProbabilityMeasure_map` using the given measurability proof.
  In `Separability.lean`, the helper `covariance_mean_zero` has an explicit
  typeclass argument `[IsProbabilityMeasure (μ.map q)]`. It is derived
  at use in `AlgebraModels.lean`.
* commutativity of the closed star algebra uses
  `StarSubalgebra.commRingTopologicalClosure`.
* the closed membership relation in `ContinuumLimits.lean` is proved by
  separation of a compact set and a singleton, avoiding the later
  `NonemptyCompacts.lipschitz_infDist` API.

All adaptations are confined to the local copy. The project's dependency
checkouts and acceptance programs are unchanged.

## Source check

From `Problems/DiskFive`, with Python 3 and an internet connection, run

```sh
python3 -I search/port.py check
```

The script retrieves missing originals into the ignored
`literature/raw/oai/` directory, verifies the complete list in
[original.sha256](original.sha256), then checks the exact generated diff
against the patch. A warm source cache suffices offline. It does not write
adapted files in check mode. The SHA-256 digest of the manifest is
`fb307617b40db9ac2ad8d2d447c087f06df89592fc8938159ffc833e81291a3b`.
The upstream license has SHA-256 digest
`c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4`.
To reproduce the port from scratch in a separate copy containing only
the manifests and script, run `python3 -I search/port.py init`, then
`patch -p1 < OAI/compat.patch`, then the check above. No downloads are
required to build the bundled Lean sources with configured dependencies.
