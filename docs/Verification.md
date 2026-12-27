# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module guide](Modules.md) · [Verify log](verification/verify.log) ·
[Comparator log](verification/comparator.log) ·
[Process-tree RSS log](verification/tree.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the complete Linux x86-64 verification executed on
2026-12-26 UTC (`09:03:32` to `09:22:05` UTC) together with the post-packaging
comment-only and metadata integrity checks on this standalone repository.

## Observed timings and resource usage

A single clean build and full local declaration audit
(`VERIFY_JOBS=4 scripts/verify.sh`, one thread per Lean worker, rebuilding all
367 buildable modules from source after moving any preexisting `.lake/build`
aside) ran directly into dual-kernel Lake Comparator replay inside `bubblewrap`
(`scripts/compare.sh`) with exit code `0` throughout and no sequential rerun.
The only compiler warnings observed were the 22 intentional `sorry` statement
slots in `Challenge.lean`.

| Check | Measured time | Outcome |
| --- | ---: | --- |
| Clean build and local audits (pre-comparator total) | 933.10 s | Exit 0 (including 914.08 s clean source build of `Challenge` and `Solution`) |
| Public theorem axioms (`Axioms.lean`) | 1.87 s | All 22 targets depend only on `[propext, Classical.choice, Quot.sound]` |
| Independent namespace restatement | 3.11 s | All 22 targets reapplied cleanly with identical axiom sets |
| Full declaration and model audit (`Interface.lean`) | 11.91 s | 7,247 local declarations in `Solution`, 95 non-slot declarations and 65 named model declarations in `Challenge` |
| Deterministic rational finite checks (`examples.py`) | 1.74 s | All finite-group, determinantal, and $3^3$ trace checks passed |
| `lake comparator` (`compare.sh`) | 180.36 s | `con-ron --jobs=2 --verified` accepted **67,941** declarations; Lean default kernel accepted; exit 0 |

The four middle checks ran in parallel inside the 933.10 s pre-comparator pass.
`/usr/bin/time -v` reported single-process peak RSS of `8,153,936` KiB
(`7.78` GiB) for the pre-comparator pass and `1,144,912` KiB (`1.09` GiB) for
the comparator invocation. From `09:16:32` UTC onward,
[`docs/verification/observe.py`](verification/observe.py) sampled the aggregate
`VmRSS` across the verification process tree at one-second intervals
([`tree.log`](verification/tree.log)), observing sampled tree peaks of
`12,504,180` KiB (`11.92` GiB) during late build/audit and `7,897,064` KiB
(`7.53` GiB) during comparison (`con-ron` first observed at `09:20:04` UTC and
already finished by `09:20:19` UTC). Aggregate tree RSS can double-count shared
pages and miss sub-second peaks; it is a resource estimate rather than a hard
upper bound.

## Standalone packaging updates after the timed run

The raw logs in [`docs/verification/verify.log`](verification/verify.log),
[`docs/verification/comparator.log`](verification/comparator.log), and
[`docs/verification/tree.log`](verification/tree.log) were recorded verbatim on
the pre-packaging Linux VM snapshot (`lean-sha256`:
`3a2e99d874ecf0b54233e64c1ac0b62087ba9e6bf965d4552583ac930e76ff68`,
`inputs-sha256`:
`e9677768d29348c71211131610e56896026837deaa3807edf31f4f2a7851baf3`,
`Challenge.lean` SHA-256
`b9b5c858dae85a0773f21f4a959c6fffe31c8fbe3583f5b3b28709131d897029`).
Standalone packaging for release and Palomar readiness applied strictly
non-mathematical changes:

1. **Comment-only cleanups in 8 Lean files:** cleaned docstrings and module
   headers in `Challenge.lean` (lines 193, 204, 268), `Solution.lean` (lines
   34, 48, 130), `BH/KineticControl.lean` (line 2068, removing `(M40)` so all
   five core `BH/` modules match `cubic-bose-hubbard-bec-lean` verbatim),
   `BH/Packets.lean`, `BH/SmallBox.lean`, `BH/Stopping.lean`,
   `Gas/PDsupport.lean`, and `Gas/ThermalLimit.lean`. Lexical comment-stripped
   hashing confirmed that 100% of executable Lean code, definitions, theorem
   statements, and proof terms across all 369 `.lean` files remain
   byte-for-byte identical (comment-stripped `Code SHA-256`:
   `dfe066f35ace31e9816d1905c14dfbde0a914d479c3ec56cdf206340f1f5f431`).
2. **Release metadata, scripts, and English documentation:** upgraded
   [`formalization.yaml`](../formalization.yaml) to Palomar v0.4 person-object
   format referencing the public companion repository
   `cubic-bose-hubbard-bec-lean` (`relationship: "adapts"`), updated
   [`CITATION.cff`](../CITATION.cff) and [`.gitignore`](../.gitignore), added
   [`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml),
   simplified the invocation wrappers in [`scripts/verify.sh`](../scripts/verify.sh) and
   [`scripts/compare.sh`](../scripts/compare.sh), updated
   [`scripts/check.py`](../scripts/check.py) and
   [`docs/verification/sources.sha256`](verification/sources.sha256), and
   replaced the Japanese documentation with the English suite (`README.md`,
   `docs/Proof.md`, `docs/Modules.md`, `docs/Verification.md`).
3. **Post-packaging offline checks:** on the final standalone tree,
   `python3 -B scripts/check.py --manifest`, `sha256sum -c` on
   [`docs/verification/sources.sha256`](verification/sources.sha256),
   `python3 -B scripts/examples.py`, and the official
   [`PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
   static validator plus live ORCID check
   ([`docs/verification/registry.log`](verification/registry.log),
   `2026-12-27T08:11:18Z`) all passed with exit code `0`.

## Scope of verification checks

1. **Static source and metadata audit.**
   All 369 `.lean` files (44,646 physical lines) begin with `module`, contain
   zero `native_decide` or prohibited metaprogramming tokens, and stay far
   below Palomar's 10,000-line per-file cap (longest file: `BH/Sectors.lean` at
   2,747 physical lines). [`Challenge.lean`](../Challenge.lean) is 290 physical
   lines and 13,918 bytes (within Palomar's preferred 300-line / 32 KiB review
   surface), imports only `Mathlib`, and contains the repository's only 22
   `by sorry` statement slots.
2. **Full local declaration and independent restatement audit.**
   [`Axioms.lean`](../Axioms.lean) checked all 22 public targets in `Solution`,
   and an independent restatement in a fresh `Restated` namespace (converting
   `Run` strictly by its four data fields) reapplied all 22 theorems with the
   same three standard axioms `[propext, Classical.choice, Quot.sound]`.
   [`scripts/Interface.lean`](../scripts/Interface.lean) loaded `Challenge` and
   `Solution` into separate environments forked from the same pinned Mathlib
   input, checked all 366 modules and all 7,247 local kernel declarations in
   `Solution` (5,868 theorems and 1,229 definitions), checked all 95 non-slot
   declarations (14 theorems and 78 definitions) and 65 named model
   declarations in `Challenge`, and verified exact type and dependency
   agreement via `Lake.Check.compareAt` and `Lake.Check.checkAxioms`.
3. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) checks that
   [`comparator.json`](../comparator.json) omits `external_kernels`, verifies
   the `con-ron` binary SHA-256 against `PalomarSubmission`'s
   `checker-revisions.json`, injects `con-ron --jobs=2 --verified` into a
   temporary configuration, and executes `lake comparator` inside `bubblewrap`.
   Both `con-ron` (67,941 exported declarations) and Lean's default kernel
   accepted the solution (`Your solution is okay!`).

## Independent deterministic rational finite checks

[`scripts/examples.py`](../scripts/examples.py) runs with zero Lean imports and
no randomization, using exact Python integers and `fractions.Fraction`:

* **Deletion and empirical cycle variance ($N = 6$):** enumerates all $720$
  permutations and $64$ subsets ($46,080$ pairs, reversing tag order), verifying
  exact uniform deletion, conjugacy-class sizes, cycle-length means, and the
  exact identity $\mathbb{E}\sum_v (q_v - p_v)^2 = (1 - P_2)(1/k - 1/6)$ on
  each of the $11$ conjugacy classes individually.
* **Determinantal missed-set identity ($N = 6$):** for colors
  $(0, 0, 1, 1, 2, 2)$ and $S = \lbrace 0, \dots, m-1 \rbrace$, checks every
  within-color row-permutation orbit and every subset $K \subseteq S$,
  confirming exact agreement between the count of permutations with missed set
  $K$ and the sum of averaged-row determinants $\det A(\mathbf{1}) \in [0, 1]$,
  including zero and fractional cases:

| $m$ | Orbits | Identities checked | Zero determinants | Determinants in $(0, 1)$ |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 720 | 720 | 0 | 0 |
| 4 | 180 | 2,880 | 448 | 896 |
| 5 | 180 | 5,760 | 1,272 | 864 |
| 6 | 90 | 5,760 | 4,320 | 0 |

* **Microscopic heat trace on the $3^3$ torus ($N = 2$):** on all $729$ ordered
  configurations, computes exact integer powers of $K = (12 + g)I - H$ using
  translation and signed-axis symmetry ($4$ representative differences of
  multiplicity $27 \binom{3}{r} 2^r$) with rigorous Taylor tail bound
  $\Delta = 729 \thinspace x^{m+1} / ((m+1)! \thinspace (1 - x/(m+2)))$
  with $x = \beta(12 + g)$, yielding rational enclosures of width $< 10^{-20}$
  (outwardly rounded to 16 decimal places below). For $g = 0$, the intervals
  overlap independent rational enclosures of
  $Z_1(2\beta) / (Z_1(\beta)^2 + Z_1(2\beta))$ with
  $Z_1(\beta) = (1 + 2 e^{-3\beta})^3$.

| $g$ | $\beta$ | Order $m$ | Rigorous enclosure for $P_2$ |
| ---: | ---: | ---: | --- |
| 0 | $1/2$ | 76 | $[0.1268482426177816,\thinspace 0.1268482426177817]$ |
| 0 | $9$ | 320 | $[0.4999999999943614,\thinspace 0.4999999999943615]$ |
| 1 | $1/2$ | 76 | $[0.1160998447408950,\thinspace 0.1160998447408951]$ |
| 1 | $9$ | 320 | $[0.4999999999923462,\thinspace 0.4999999999923463]$ |

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Linux verification host (2026-12-26 UTC) | Ubuntu 24.04.5 LTS, x86-64, Python `3.12.3` |
| Lean | `leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9 pinned packages) |
| Palomar `con-ron` (`v4.37.0-rc2`) SHA-256 | `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| `bwrap` SHA-256 | `edbc45ca6d36a62a20856a62a2120ca62d736b00bf5327262d5c23acd18bf0a` |
| Apache-2.0 [`LICENSE`](../LICENSE) SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| Submitted [`comparator.json`](../comparator.json) SHA-256 | `69922b3348f1f0235442fe4f39d3b81c19e2dc42ad6b7d1d91860732a02f2bfb` |
| Comment-stripped `Code SHA-256` (369 Lean files, unchanged) | `dfe066f35ace31e9816d1905c14dfbde0a914d479c3ec56cdf206340f1f5f431` |
| `lean-sha256` (369 Lean files, final standalone tree) | `1dc5877b92c4bde5df4b21d00c505e63fb2ce3267fb9928590f4bcb51d1db6a3` |
| `inputs-sha256` (382 verification inputs, final standalone tree) | `a700fe84a7842c5d3072d9b8eff7665d6870c1030e69414c21d60fb0ba6cbbd9` |
| `lean-sha256` (pre-packaging Linux VM timed run) | `3a2e99d874ecf0b54233e64c1ac0b62087ba9e6bf965d4552583ac930e76ff68` |
| `inputs-sha256` (pre-packaging Linux VM timed run, 381 inputs) | `e9677768d29348c71211131610e56896026837deaa3807edf31f4f2a7851baf3` |
| Saved `verify.log` SHA-256 | `d10cc70298fa21580d3a220f83da55b0a4101ad258e44a509aca4ddfebfc5f72` |
| Saved `comparator.log` SHA-256 | `ab6a91c1e7f381eb711e2051e1faed8e4c21f19fb49c6771a0eda3652c187a66` |
| `PalomarSubmission` VM check files (`checker-revisions.json` / `submission_contract.py` / `source_requirements.py` / `verify_submission.py`) | `ec6dd967...` / `264b7da5...` / `971950a4...` / `5671baeb...` |

## Reproducing the verification

Offline manifest and finite-example checks (Python 3 only, no Lean required):

```bash
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
python3 -B scripts/examples.py
```

Full clean verification and dual-kernel comparison on a Linux x86-64 host with
`/opt/palomar/PalomarSubmission` and `/opt/palomar/bin/{bwrap,con-ron}`:

```bash
export PATH="/opt/palomar/bin:$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONHASHSEED=0 GIT_OPTIONAL_LOCKS=0
lake exe cache get
VERIFY_JOBS=4 scripts/verify.sh
```

`scripts/verify.sh` invokes `scripts/compare.sh` at the end of the single pass,
so no second run is needed. Hosted Palomar runner timings, cold dependency
downloads, and external editorial review lie outside this local self-assessment.
