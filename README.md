# Highest-frequency vertices in three-arm spiders

For a three-arm spider with ordered arm lengths `1 ≤ a ≤ b ≤ c`, a vertex's frequency counts the distinct vertex sets that are unions of edges and contain that vertex. `spider_edge_union_frequency_ties_iff` characterizes exactly when the maximum is shared. `spider_edge_union_frequency_tied_vertices` gives all maximizers in those cases.

| Arm lengths `(a, b, c)` | Arms whose leaf neighbors attain the maximum |
| --- | --- |
| `(3, 3, 3)` | First, second, third |
| `(4, 4, 4)` | First, second, third |
| `(3, b, b)`, `b ≥ 4` | Second, third |
| `(4, 4, c)`, `c ≥ 6` | First, second |
| `(4, 5, 5)` | Second, third |

A leaf neighbor is the vertex immediately adjacent to the leaf on that arm. Every other ordered triple has a unique maximizing vertex.

## Verify

Run from this directory with Python 3.9 or newer, Git, and Elan's `lake` on `PATH`. `lean-toolchain` pins Lean `v4.37.0-rc1`, and `lake-manifest.json` pins Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and its dependencies.

```sh
python -B interval_certificate.py
python -B verify_end_to_end.py
```

Run the integer certificate with Python assertions enabled. The end-to-end script checks the archive's SHA-256, prepares the port under `.lake/`, shares the pinned Mathlib dependencies, and checks the Lean entry point. It allows only `propext`, `Classical.choice`, and `Quot.sound` in the audited declarations. The first run may download dependencies and the Mathlib cache and compile the Baker–Wüstholz port. If `lake` is outside `PATH`, pass `--lake` with its absolute executable path.

To check the core library and the conditional Baker–Wüstholz reduction separately, run the following with the Mathlib cache in place.

```sh
lake build
lake env lean VerifySpiderFrequency.lean
```

## Third-party proof

The port of `Submission.bakerWustholz_linearForms_logs` comes from Alexander Skidanov's `leaneval-deepseek` repository (Copyright 2026 The leaneval-deepseek contributors). The port is based on `896822d055dbaee35de1ca04cf46c2bf203000c9`. Its Baker–Wüstholz subtree is identical to the LeanEval accepted submission at `767f73bdb83fa85d352ac33864fa05d8ef5f3e56`, with Git tree ID `e40999671a3f1c7d4e028fc3067be2f9ad2bfca9`. [Upstream proof](https://github.com/SkidanovAlex/leaneval-deepseek/tree/896822d055dbaee35de1ca04cf46c2bf203000c9/bakerWustholz_linearForms_logs) · [LeanEval acceptance](https://github.com/leanprover/lean-eval-submissions/issues/1866)

The upstream proof is licensed under Apache-2.0. Its [LICENSE](BakerWustholz/LICENSE) and [NOTICE](BakerWustholz/NOTICE) are included both alongside and inside `BakerWustholz/ported-896822d.zip`. `BakerWustholz/source-port.patch` records the files changed to support Lean and Mathlib `v4.37.0-rc1`. `BakerWustholz/ChallengeDeps.lean` comes from LeanEval at `0e093293afbe96be91504ae6e44947876d3fc84e` and is credited to Lean FRO, LLC under the upstream notice. [LeanEval benchmark source](https://github.com/leanprover/lean-eval/blob/0e093293afbe96be91504ae6e44947876d3fc84e/generated/bakerWustholz_linearForms_logs/ChallengeDeps.lean)

**Archive SHA-256** `dc88aed90a356bc0e2e16cc9068a716a5d32cbf6adf89d5edb4c69c3c4b123aa`

The accompanying third-party license applies to the upstream material. No license is specified here for the original spider proof and scripts.
