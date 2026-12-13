# The Fermat–Catalan conjecture (formal-conjectures statement) in Lean, from OpenAI's formal proof of the abc conjecture

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25149216.svg)](https://doi.org/10.5281/zenodo.25149216)

Version 1.0.0 · Fumito Chiba ([ORCID 0009-0004-3363-0065](https://orcid.org/0009-0004-3363-0065)), Independent
Researcher, Tokyo, Japan · Licence: Apache-2.0 · DOI: [10.5281/zenodo.25149216](https://doi.org/10.5281/zenodo.25149216)

This repository contains a Lean 4 proof of the statement `FermatCatalanConjecture.fermat_catalan` from
Google DeepMind's [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit
`8d74a57aadafa82413b97f04af34c2b363427eef`, where it is labelled `research open`), and of its variant
`FermatCatalanConjecture.fermat_catalan.variants.darmon_granville`. The proof composes a short bridge, proved in
Mathlib, with OpenAI's Lean theorem `OAI.NumberTheory.ABC.Effective.log_radical_bound`, an explicit form of the
abc conjecture ([openai/math](https://github.com/openai/math), commit `0a7d702ba75db81ba09de7600adeefcd637588c1`).

## What this is

* **What this repository adds.** The two formal-conjectures statements, `FermatCatalanConjecture.fermat_catalan`
  and its Darmon–Granville variant, are checked here with the official standalone Comparator against the
  formal-conjectures text itself: the statements are unchanged, and OpenAI's development is used unchanged at its
  pin `0a7d702`. A negative control is rejected, and the verification environment reproduced, byte for byte, the
  Comparator exports that A. Sutherland published for OpenAI's own challenges. The deduction of the Fermat–Catalan
  conjecture from the abc conjecture is classical: the argument formalized here is the one of Darmon and Granville
  (Bull. London Math. Soc. 27 (1995), §5b), including their bound 1/p + 1/q + 1/r ≤ 41/42. Lean proofs of
  Fermat–Catalan finiteness from OpenAI's abc theorem appeared shortly before this repository (see "Related work").
* **The foundation is OpenAI's development.** OpenAI's Lean development has been checked independently
  (A. Sutherland, MIT, <https://math.mit.edu/~drew/abc/>; and our replication); the informal argument behind it has
  not yet been refereed. The theorem here rests on Lean's kernel, Mathlib and that development.
* **No list of solutions.** The bound is astronomical: every value triple (a^m, b^n, c^k) of the Fermat–Catalan set
  has c^k < tow_4(134,400,002), where tow_0(t) = t and tow_{j+1}(t) = 2^{tow_j(t)}. Lean proves
  log(c^k) < `heightThreshold (1/42)`; the tower estimate is a hand computation (see "The bound"). Ten solutions
  are known.

## The theorems

| Lean name | Statement (informal) |
|---|---|
| `FermatCatalanConjecture.fermat_catalan` | The set of value triples (a^m, b^n, c^k), over positive integers a, b, c, m, n, k with a, b, c pairwise coprime (as indexed values), a^m + b^n = c^k and 1/m + 1/n + 1/k < 1, is finite. |
| `FermatCatalanConjecture.fermat_catalan.variants.darmon_granville` | For fixed positive m, n, k with 1/m + 1/n + 1/k < 1, the set of triples (a, b, c) of positive integers with a^m + b^n = c^k and the *set* {a, b, c} pairwise coprime is finite. |
| `FermatCatalanFromABC.fermat_catalan_outside_box_openai` | Every coprime solution of A^x + B^y = C^z in positive integers with 1/x + 1/y + 1/z < 1 has log(C^z) < `heightThreshold (1/42)` (OpenAI's threshold). |

The first two statements, and the three definitions they use (`FermatCatalanSet'`, `FermatCatalanSet`,
`fermatCatalanConjecture`), are the formal-conjectures text, unchanged. The variant's coprimality is
`Set.Pairwise` on the set {a, b, c}, which says nothing about two equal entries; the proof treats the cases a = b
explicitly (`all_equal_le_two`, and a = b ≠ c forces a = 1).

### The bridge (namespace `FermatCatalanFromABC` in `ComparatorChallenges/FermatCatalanSolution.lean`)

* `LogRadicalBoundOf T r`: the shape of OpenAI's `log_radical_bound`, generic in the threshold `T` and the radical
  `r`: for 0 < η < 1/2 and coprime a + b = c with T(η) ≤ log c, one has (1 − η) log c < log r(abc).
* `recip_sum_le_41_42`: if 1/x + 1/y + 1/z < 1 for positive integers, then 1/x + 1/y + 1/z ≤ 41/42.
* `gfe_outside_box_gen`, `fermat_catalan_outside_box_gen`: a coprime solution of A^x + B^y = C^z with
  1/x + 1/y + 1/z < 1 has log(C^z) < T(1/42), because rad(A^x B^y C^z) ≤ ABC ≤ (C^z)^{1/x+1/y+1/z}.
* `pow_le_bound`: hence C^z ≤ ⌈exp T(1/42)⌉.
* `fermatCatalan_of_logRadicalBound`, `darmonGranville_of_logRadicalBound`: the two formal-conjectures statements
  from any `LogRadicalBoundOf T r` with `r = radical`.
* The compared theorems and `fermat_catalan_outside_box_openai` instantiate
  `T := OAI.NumberTheory.ABC.Effective.heightThreshold`, `r := OAI.NumberTheory.ABC.radical` and apply
  `OAI.NumberTheory.ABC.Effective.log_radical_bound`.

The generic bridge theorems use only Mathlib and the axioms `propext`, `Classical.choice`, `Quot.sound`.

## What was checked

The checks were run in a network-isolated build on a consumer PC by AI systems set up by the author: Lean v4.34.1,
Mathlib `d13f23b7`, OpenAI's development at `0a7d702`, the standalone Comparator v4.34.0 with lean4export v4.34.0,
sandboxed with landrun v0.2.0.

| Check | Result |
|---|---|
| Comparator on `ComparatorChallenges/FermatCatalan.json`, for the files of this release | `Lean default kernel accepts the solution`, `Your solution is okay!`, exit 0 (2026-12-13, 18:20–18:27 JST). The three files had the same SHA-256 when placed, before and after judging |
| `#print axioms` (`supplementary/PrintAxioms.lean`: the two compared theorems, the two generic bridge theorems, `fermat_catalan_outside_box_openai`) | all five: `[propext, Classical.choice, Quot.sound]` |
| Negative control: the solution with `fermatCatalanConjecture` replaced by `True` (and the generic proof by `trivial`) | rejected, exit 1: `Const does not match between challenge and target 'FermatCatalanConjecture.fermatCatalanConjecture'` |
| Build outputs of the challenge and all package files, before vs. after building the solution | identical (about 144,000 files) |
| Clean build from this repository's layout, following "Reproducing the check" from an empty folder | passed (2026-12-13, 18:30–18:41 JST): `scripts/vendor_openai_closure.py` copied the 587 files; `lake build ComparatorChallenges.FermatCatalanSolution` succeeded (3 min 56 s, 9,493 jobs); Comparator `Your solution is okay!` (3 min 38 s); `#print axioms` standard for all five names. Two differences from the steps: Mathlib's build files were copied from an offline copy of the same packages instead of `lake exe cache get`, and the script was run just before a one-character fix of its content-hash separator (a space instead of the NUL byte that defines the value `227838df…`; the file set was the same) |
| Challenge vs. formal-conjectures file | exactly the four changes below; undoing them reproduces the original byte for byte (SHA-256 `8f64dcbc…d071`) |
| The same proof before release (earlier file names and comments; identical definitions, statements and proofs) | also passed Comparator (2026-12-13, 16:06–16:10 JST), with the same axioms and the same rejection of the negative control |
| OpenAI's abc development itself (9 theorems including `log_radical_bound`) | all checks passed in A. Sutherland's verification: kernel replay of 1,189 modules (leanchecker, lean4lean), nanoda, Lean paranoid, con-leche, con-ron, both Comparator versions; standard axioms only. Replicated in the environment above: build of the 585 modules without `sorry`, both of OpenAI's Comparator configurations pass, the four Comparator exports byte-identical to Sutherland's published SHA-256, four negative controls rejected |

No second kernel (nanoda, con-ron, …) has been run on the export of this solution (`enable_nanoda` is `false`, as
in OpenAI's own configurations).

### Comparator output (landrun warnings removed; the two export lists, identical, abbreviated)

```
Building ComparatorChallenges.FermatCatalanChallenge
⚠ [8924/8924] Replayed ComparatorChallenges.FermatCatalanChallenge
warning: ComparatorChallenges/FermatCatalanChallenge.lean:69:8: declaration uses `sorry`
warning: ComparatorChallenges/FermatCatalanChallenge.lean:77:8: declaration uses `sorry`
Build completed successfully (8924 jobs).
Exporting #[Quot, Quot.mk, Quot.lift, Quot.ind, FermatCatalanConjecture.fermat_catalan, FermatCatalanConjecture.fermat_catalan.variants.darmon_granville, propext, Quot.sound, Classical.choice, …] from ComparatorChallenges.FermatCatalanChallenge
Building ComparatorChallenges.FermatCatalanSolution
Build completed successfully (9493 jobs).
Exporting #[…] from ComparatorChallenges.FermatCatalanSolution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

The two `sorry` warnings are the challenge's deliberate holes.

## The challenge and the formal-conjectures statement

`ComparatorChallenges/FermatCatalanChallenge.lean` is formal-conjectures'
`FormalConjectures/Wikipedia/FermatCatalanConjecture.lean` at `8d74a57a` (2,583 bytes, SHA-256
`8f64dcbce7e19bbd289e07bc5a914415bca3d485fe1492ccf9b0ca32e9afd071`; a verbatim copy is in
`reference/formal-conjectures_8d74a57a/`) with four changes: a comment block, the import `FormalConjecturesUtil`
replaced by `Mathlib`, and the two `category` attribute lines removed (the `category` attribute comes from
`FormalConjecturesUtil`; with those two lines gone, the file compiles with Mathlib alone). The full diff
(`reference/upstream_vs_challenge.diff`):

```diff
--- a/FormalConjectures/Wikipedia/FermatCatalanConjecture.lean
+++ b/ComparatorChallenges/FermatCatalanChallenge.lean
@@ -13,9 +13,20 @@
 See the License for the specific language governing permissions and
 limitations under the License.
 -/
+/-
+Comparator challenge derived from formal-conjectures (see NOTICE).
+This file is formal-conjectures `FormalConjectures/Wikipedia/FermatCatalanConjecture.lean` at commit
+8d74a57aadafa82413b97f04af34c2b363427eef (2,583 bytes, SHA-256
+8f64dcbce7e19bbd289e07bc5a914415bca3d485fe1492ccf9b0ca32e9afd071), with exactly these changes:
+  1. `public import FormalConjecturesUtil`  →  `public import Mathlib`
+  2. the line `@[category research open, AMS 11]` before `fermat_catalan` is removed
+  3. the line `@[category research solved, AMS 11]` before `fermat_catalan.variants.darmon_granville` is removed
+  4. this comment block is added.
+Everything else (the license, the three definitions, the two statements with `sorry`) is unchanged.
+-/
 module
 
-public import FormalConjecturesUtil
+public import Mathlib
 
 /-!
 # Fermat-Catalan conjecture
@@ -55,7 +66,6 @@
 $(a^m, b^n, c^k)$ where $a, b, c$ are positive coprime integers and $m, n, k$ are positive integers satisfying
 $\frac 1 m + \frac 1 n + \frac 1 k < 1$.
 -/
-@[category research open, AMS 11]
 theorem fermat_catalan : fermatCatalanConjecture := by
   sorry
 
@@ -64,7 +74,6 @@
 for any fixed choice of positive integers m, n and k satisfying $\frac 1 m + \frac 1 n + \frac 1 k < 1$,
 only finitely many coprime triples $(a, b, c)$ solving $a^m + b^n = c^k$ exist.
 -/
-@[category research solved, AMS 11]
 theorem fermat_catalan.variants.darmon_granville
     (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
     (H : (1 / m : ℝ) + 1 / n + 1 / k < 1) :
```

formal-conjectures pins its own Mathlib and Lean (v4.33.1 at that commit); the challenge was elaborated with
Mathlib `d13f23b7` (Lean v4.34.1). The definitions used (`Set.Finite`, `Set.Pairwise`, `Nat.Coprime`,
`Finset.Icc`, `Function.onFun`, `Set.image`, real division) do not change meaning between these versions; strictly,
the check is against the statement as elaborated with `d13f23b7`.

## Related work

* M. V. Prizmic, *Unconditional Lean proofs from OpenAI's abc and ERH theorems*, commit
  [`54bf62b`](https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/54bf62b24ebd9ae34f989d375e2a3bff385fca89/lean/openai_unconditional/MarkPort/UnconditionalFermatCatalan.lean)
  (2026-12-12, 18:44 UTC); archived on Zenodo, [doi:10.5281/zenodo.25134529](https://doi.org/10.5281/zenodo.25134529)
  (version snapshot-2026-12-13). It proves formal-conjectures' `fermatCatalanConjecture` (definitions copied
  verbatim) from OpenAI's `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`, as
  `FermatCatalanUnconditional.fermat_catalan`. Its README at that commit states: "The official `comparator` tool
  was not run."
* P. Liu, *Effective Fermat–Catalan bounds* (JSP-000031), commit
  [`51641a4`](https://github.com/peilinliu66-dev/jsp-000031-lean/tree/51641a4469262c02a77102b2e742a3fd3720cf4b)
  (2026-12-12, 21:37 UTC). From OpenAI's `log_radical_bound` it formalizes the finiteness of the value triples in
  its own formulation (`FermatCatalan.finite_values`); the explicit bound C < T_4(3,200,000(d+2)+2) for the value
  C = z^r of a solution x^p + y^q = z^r, where T_4 is tow_4 above, d = ⌈1/(1−s)⌉ ≤ 42 and s = 1/p + 1/q + 1/r,
  including the tower estimate (`FermatCatalan.explicit`); and the correctness of a finite enumeration of the value
  triples below that bound (`FermatCatalan.correct`).
* Conditional formalizations, with the abc conjecture as an explicit hypothesis: M. V. Prizmic,
  [abc-consequences-lean @ `ba92742`](https://github.com/markprizmic1-source/abc-consequences-lean/tree/ba927429657e1f75d58e12a3aaba3fe10035d12a)
  (2026-12-09; Fermat–Catalan, weak Hall and Pillai from formal-conjectures' `ABC.abc`); S. Hrovat,
  [palomar-fermat-catalan-of-abc @ `3e8628d`](https://github.com/StevenHrovat/palomar-fermat-catalan-of-abc/tree/3e8628d1f48b015871c982c9a5049fcd5cf623f1)
  (2026-12-11); S. Hrovat,
  [abc-consequences-lean @ `035e0a3`](https://github.com/StevenHrovat/abc-consequences-lean/tree/035e0a3b2833e1aa86d45d617278e4f1032af6dc)
  (2026-12-12; moved out of formal-conjectures PR #9921).

## The bound

OpenAI defines (in `ComparatorChallenges/EffectiveABC.lean` at `0a7d702`)
`wittLength η = 2 ^ ⌈64000/η⌉₊`, `digitCount η = 2 ^ (wittLength η ^ 50)`,
`heightThreshold η = 2 ^ (digitCount η ^ 3)`. With η = 1/42 one gets m = ⌈64000·42⌉ = 2,688,000 and
heightThreshold(1/42) = 2^(2^(3·2^(50m))). Since e^x < 2^(2x) for x > 0 and 1 + 2^(3a) ≤ 2^(4a) for a ≥ 1,
exp(heightThreshold(1/42)) < tow_4(50m + 2) = tow_4(134,400,002). The Lean statement with OpenAI's threshold is
`FermatCatalanFromABC.fermat_catalan_outside_box_openai`; the tower estimate is not formalized. P. Liu has
formalized a tower bound of the same shape in Lean; in the notation used here it reads
c^k < tow_4(3,200,000(d+2)+2) with d ≤ 42, which is at most tow_4(140,800,002) (see "Related work").

## Reproducing the check

These steps were followed from an empty folder on 2026-12-13 (see "What was checked").

1. **Toolchain and judge.** Lean v4.34.1 (`lean-4.34.1-linux.tar.zst`, 580,432,872 bytes, SHA-256
   `47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4`; `lean --version` reports commit
   `5045d0056413266e57c625dcd7c365b10e377c52`); [leanprover/comparator](https://github.com/leanprover/comparator)
   tag v4.34.0 (`d03acab154d269c06e60e4de7e4cc85deebff94b`, the standalone version);
   [lean4export](https://github.com/leanprover/lean4export) v4.34.0 (`076e8e57707e813375e8f9da8bf989799ace9680`);
   [landrun](https://github.com/Zouuup/landrun) v0.2.0 (`landrun-linux-amd64`, SHA-256
   `2738aa171a83246d98a24ef8afa756512b1f013b6ca7dcc95313276f8d41a8d6`).
2. **OpenAI's files.** Fetch `lean/` of openai/math at `0a7d702ba75db81ba09de7600adeefcd637588c1`, e.g.
   ```sh
   git init math && cd math
   git remote add origin https://github.com/openai/math.git
   git sparse-checkout init --no-cone && git sparse-checkout set --no-cone '/lean/'
   git fetch --depth 1 --filter=blob:none origin 0a7d702ba75db81ba09de7600adeefcd637588c1
   git checkout FETCH_HEAD && cd ..
   ```
   then copy the import closure into this repository: `python3 scripts/vendor_openai_closure.py math/lean .`
   The script checks eleven pinned file hashes and that the closure has 587 files with content hash
   `227838df68bed62bf0a0198139e1c99f8c057ebb221927887e3c418471122933` (SHA-256 over the sorted list of
   `<posix path>`, a NUL byte, `<raw SHA-256 digest of the file>`), then copies them (585 under `OAI/`, plus
   OpenAI's two challenges `ComparatorChallenges/ClassicalABC.lean` and `EffectiveABC.lean`). `.gitignore` keeps
   them out of commits.
3. **Workspace.** `lakefile.toml` (package `OAI`, `autoImplicit = false`, requires only Mathlib at
   `d13f23b723b8a846827a245b89c10fc7d3f11612`), `lake-manifest.json` (OpenAI's manifest entries for Mathlib and its
   eight dependencies, unchanged) and `lean-toolchain` (`leanprover/lean4:v4.34.1`, byte-identical to OpenAI's).
   Then `lake exe cache get` (network; this trusts Mathlib's cache, as Comparator's README allows). Where no network
   is available, copying an already built `.lake/packages` for the same manifest works as well (this was done in
   the clean build).
4. **Build** (offline from here on): `lake build ComparatorChallenges.FermatCatalanChallenge`, record hashes of the
   build outputs and of `.lake/packages`, then `lake build ComparatorChallenges.FermatCatalanSolution` (this builds
   OpenAI's 585 modules; about 4 minutes with 6 threads on the machine above), and check that the recorded hashes
   are unchanged.
5. **Judge:** with `COMPARATOR_LEAN4EXPORT` and `COMPARATOR_LANDRUN` pointing at the two tools,
   `lake env <comparator> ComparatorChallenges/FermatCatalan.json`. Expected: `Your solution is okay!`.
6. **Axioms:** `lake env lean supplementary/PrintAxioms.lean`.
7. **Negative control:** replace the body of `def fermatCatalanConjecture` in the solution by `True` and the proof
   of `FermatCatalanFromABC.fermatCatalan_of_logRadicalBound` by `trivial`, point a copy of the JSON at that module,
   and run Comparator again. Expected: `Const does not match … 'FermatCatalanConjecture.fermatCatalanConjecture'`.

## Files

| Path | Bytes | SHA-256 | Role |
|---|---|---|---|
| `ComparatorChallenges/FermatCatalanChallenge.lean` | 3,236 | `2205efde9feac2d84f1881de539ea09aa02bdc648592e2db99f01b51d3d6baff` | challenge (formal-conjectures text, four changes) |
| `ComparatorChallenges/FermatCatalanSolution.lean` | 18,521 | `83120fad60dfc0777efc91d880d1d63eaba5d372b94bb76e27787b6aab9c618a` | solution (bridge, the two theorems, the explicit bound) |
| `ComparatorChallenges/FermatCatalan.json` | 419 | `3e46dec4d69eb1e6fd7292e89f6a196bf75a0c2606a8d8258363ed67692ca1fb` | Comparator configuration |
| `reference/formal-conjectures_8d74a57a/FermatCatalanConjecture.lean` | 2,583 | `8f64dcbce7e19bbd289e07bc5a914415bca3d485fe1492ccf9b0ca32e9afd071` | verbatim upstream statement (Apache-2.0) |
| `reference/upstream_vs_challenge.diff` | 1,775 | `a1c706650428925204c2bd3fc1389540c4885f0c5314d391a51a8b0ec69892d5` | diff of the challenge against the upstream file |
| `supplementary/PrintAxioms.lean` | 389 | `bbd0c5488d4aee8516d996ee04c1f93c658c74233ee09283fef15b300df626ba` | `#print axioms` helper |
| `scripts/vendor_openai_closure.py` | 6,195 | `288ae91d2fd29b85ef97bd0028bdc454b1bc38cb85c4b33f20f69d1619e18097` | copies OpenAI's import closure and checks its hashes |
| `lakefile.toml` | 814 | `f0072e3e22a603ae9b67065ebb42ac73556652b66c31dc1c589cad4e7dc6e4ee` | Lake workspace |
| `lake-manifest.json` | 3,223 | `499284caf8d0019ae511eae3f20b948409f3ba616750195e786767bf24e2fe54` | pinned dependencies (OpenAI's manifest entries) |
| `lean-toolchain` | 25 | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` | Lean version |
| `LICENSE` | 11,357 | `b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1` | Apache License 2.0 |
| `NOTICE` | 2,357 | `270da98b71ee8e5178fb336b277213eb18931c568beb15076457010b1a77f269` | third-party material |
| `CITATION.cff` | 1,279 | `62da6a0d0eb2c3dd6de41b1c9a2c54cea539b3fab569055d7751102fe9f2eda7` | citation metadata |
| `formalization.yaml` | 9,217 | `cde35ff0bf7f52e5392ab334067edd5221b47e8c6a43cbac1ede5263655fd883` | formalization metadata (v0.4) |

The complete list is in `SHA256SUMS` (`sha256sum -c SHA256SUMS`).

## Palomar Registry

Not registered. As of 2026-12-13 the registry requires a Lean toolchain no older than `v4.35.0-rc2`
(`toolchains.json` in PalomarRegistry/PalomarSubmission); this repository uses v4.34.1, OpenAI's pin. A
registration needs a port to a newer toolchain and a new Comparator run.

## Author and use of AI

Fumito Chiba conceived the project, directed the work and decided what to release. The Lean files, the scripts
and this README were written by AI systems (Claude models by Anthropic: Claude Opus 5.5) set up by the author and
working under the author's direction; the proofs are checked by the Lean kernel and by Comparator as described
above. OpenAI's abc development was produced and released by OpenAI and verified independently by A. Sutherland.

## How to cite

Fumito Chiba, *The Fermat–Catalan conjecture (formal-conjectures statement) in Lean, from OpenAI's formal proof of
the abc conjecture*, version 1.0.0, 2026. DOI [10.5281/zenodo.25149216](https://doi.org/10.5281/zenodo.25149216).
Source: <https://github.com/fchiba002-sys/fermat-catalan-lean>. See also `CITATION.cff`.

## Licence

Apache License 2.0 (`LICENSE`). Third-party material and its licences are listed in `NOTICE`.
