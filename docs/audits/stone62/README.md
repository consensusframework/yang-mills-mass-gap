# Stone 62 — independent evidence: QA1 reproduction with its addendum, the Kimi adversarial review with its errata, the construction report with its recovery addendum and two errata, and publication record

This directory preserves, byte for byte, the evidence produced around the
Stone 62 candidate `c262bfc335b157b3318ef1764905b427bedb8d54` (see
[`docs/stone62/RESULTS.md`](../../stone62/RESULTS.md)), integrated on `main` at
`43fc31fc1cc5581f21deeeb0035625d92eed9bb6` (PR #50): the audit evidence
package of the QA1 reproduction with its report, its two matrices and its
addendum A1, the adversarial review by Kimi together with its errata C1, the
construction report of the constructing instance together with its recovery
addendum and its errata C1 and C2, and the publication report of the
constructing/publishing instance with its operational package (the two CI
logs). It follows the organization of
[`docs/audits/stone61/`](../stone61/README.md), with three differences: the
auditor issued an addendum A1 to its own report (closing a pendency that
existed only because the constructor's report had not reached it); the
constructor's record carries, besides two errata, a recovery addendum
documenting the replacement of its session's container between the
construction and the audit; and the publication package also carries the
coordination's control scripts of the certificate maps. No complementary
execution on a third platform was received for this stone, and Gemini did
not participate. The QA1 package is the primary record of the audit; its
report and matrices are extracted here only for reading convenience and are
byte-identical to the copies inside the package. Nothing in this directory
is a Lean module: the packages contain disposable test files, build and CI
logs and matrices, and none of it enters the `LatticeGauge` library, the
`lakefile.toml` globs or the CI build.

The reports are in Portuguese, as written by their authors (the QA1
matrices are in English or mixed); they are not translated, normalized or
edited. The constructor's packages (`STONE62L_evidence.zip`, 746,622 bytes,
SHA-256 `bbca16411d2c2b62b17f5e95a4ac1e7e055803a108134ed3583ab2a3656c3e98`,
internal manifest 41/41, with its bundle `stone62_candidate.bundle`, 15,102
bytes, SHA-256 `d0de268ed963c9f47b704a5cb838e0b20ba717d530a3229c9f449da54117fefb`,
its diff `stone62_candidate.diff`, 55,796 bytes, SHA-256
`0347beddfd30dd8040c026c1484420519bd9a903aea608c6bf5dfa4f84748630`, the
matrices, the logs and the tests `T62L_api_tests.lean`; the feasibility
report `RELATORIO_62-A-VIABILIDADE.md`, 12,684 bytes, SHA-256
`b4ab89f7b3e814af3eb51f08656326d4b00e28b36b3d620a53e8a85ceee15101`, with
its package `STONE62A_evidence.zip`, 31,837 bytes, SHA-256
`4336f8cd6b1e300a86de9ac47d9d8ff19c76bbda2d7440f5c1c2ef1c22ca3480`,
internal manifest 17/17) are **not** part of this collection: they are the
implementer's material; the audit, the review and the publication cite them
by hash. The transport packages prepared by the coordination for the
reviewer, the auditor and the publishing instance, the rescue package used
after the container replacement, the screenshots and the private interface
identifiers are not public documents and are not in the tree. The later
local essays on a "common window" between two volumes (J2) are not part of
Stone 62 and are not in the tree either.

## Who did what, and how independent it is

| Role | Who | Instance / family | Method | Independence |
|---|---|---|---|---|
| Scientific architecture and review | GPT Astra / Can (AI model) | different model family from the constructor | tapes (feasibility 62-A, construction 62-L, integration 62-P, this consolidation 62-DOC-P); the rescue package after the container replacement; reading of the modules, the reports, the packages and the logs; conference of Git objects and publication metadata; the observations that prompted the reviewer's errata and the constructor's errata C2; the control scripts of the certificate maps used by the publication; no Lean build of its own | architect; not an auditor |
| Construction and publication | Claude Fable 5.1 (AI model) in Claude Code | one instance (one session, whose container was replaced between the construction and the audit) with an executable Lean bench | feasibility tests (gate 62-A, 2026-12-09), Lean implementation of the three modules, local commit and bundle with the constructor's API tests and a clean rebuild of the 125 modules (gate 62-L, 2026-12-12), a recovery addendum after the container replacement (2026-12-13), two errata to its own report (C1 and C2, 2026-12-14), then, after the QA1 with its addendum and the reading with its errata, push, pull request, merge and CI follow-up (62-P, 2026-12-14), and this consolidation, in the same instance | the constructor; its construction and publication reports are the implementer's records, not audits |
| QA1 reproduction | Claude (AI model), separate auditing instance, session model id `claude-fable-5-2` as the report declares (the same session that issued the Stone 60 and 61 audits) | **distinct instance and bench; same model family as the constructor** | reproduction by execution (the commit reconstructed from the bundle on the bench of the previous audits; dependencies copied from its Stone 61 worktree, originally from the Mathlib community cache at the nine manifest revisions, 9/9 checked, no `lake update`, not recompiled; no project artifact before the build; 125 modules built, 0 replayed, exit 0, 766 s; own `#print axioms` of the 82 declarations, the six `abbrev`s included; own tests S1–S4; the constructor's tests re-executed in a second pass); preliminary conclusions recorded before opening the constructor's second-pass material; one addendum A1 by the same instance | **not blind** (prior exposure to the earlier stones declared; the tape, the custody files, the three modules and the commit message read beforehand, with the constructor's reference numbers); not a different model family; not human review |
| Adversarial review and errata | Kimi (K-ADV), as the documents identify the reviewer | **different model family** from the constructor, the QA instance and the architect | review by reading and mathematical analysis of the three modules in full and of the interfaces consumed, read in the frozen sources of the parent, with own custody checks (the transport manifest; the base pack and the bundle reconstructed offline; the blobs and the three trees recomputed in Python and cross-checked against `git rev-parse`; the diff regenerated byte for byte; the public base read from the remote; the arithmetic 82 = 76 + 6); **no Lean execution**; one errata by the same instance, prompted by the coordination's observations, correcting points of its own report | **not blind** (the tape disclosed the target; the reviewer took part in the Stone 58–61 reviews); reading only; the SSH signature not verified; the Mathlib lemmas checked in their uses inside the modules, not in Mathlib's files; did not consult the QA1, the tests, the logs or the constructor's report (excluded by its tape) |
| Human coordination | Jucelha Carvalho | — | coordination, custody of credentials, relay of the materials, publication decisions, manual publication of Version 61; in this round, the rescue of the constructor's originals after the container replacement, the conference of the packages, the reports and the logs together with the architect, and the observations that prompted the reviewer's errata and the constructor's errata C2 | human coordination is not specialized human mathematical review of the proofs, which is not documented at this stage |

Claude Code is the execution environment; Claude Fable 5.1 is the model of
the constructing instance, and `claude-fable-5-2` is the session model id the
auditing instance declares for itself. No Lean execution is attributed to GPT
Astra / Can, to Kimi or to the coordination. The historical credits of "Kimi
3", "Kimi K3" and "Kimi (Moonshot AI)" are preserved as written; the Stone
60 to 62 documents identify the reviewer as "Kimi (K-ADV)" and no build or
version is inferred. The signature embedded in the candidate commit was
observed by the auditor and by the reviewer; neither authenticated it.

## Index

| # | Document | Path | SHA-256 | Producer | SHA examined | Literal verdict | Date |
|---|---|---|---|---|---|---|---|
| 1 | QA1 evidence package | [`packages/QA1_62_evidence.zip`](packages/QA1_62_evidence.zip) | `a7bd100eadf439b9c2605de280a8a29e811bd88c2134fa110038f3ccbec1d115` | Claude (`claude-fable-5-2`), QA instance | `c262bfc3…` (candidate, reconstructed from the bundle; published as [PR #50](https://github.com/consensusframework/yang-mills-mass-gap/pull/50), merge `43fc31fc…`) | `PASS NO ESCOPO` (with one documentary pendency, closed by item 5) | 2026-12-14 (clean build 14:20–14:33 UTC) |
| 2 | QA1 report (extracted) | [`reports/RELATORIO_62-QA1.md`](reports/RELATORIO_62-QA1.md) | `fb359b8cdf470d151ee944c7a94568d9593e5777143b8e3c152b4d121c3c3bce` | Claude (`claude-fable-5-2`), QA instance | `c262bfc3…` | `PASS NO ESCOPO, com pendência documental` (D-1: the constructor's report not received; D-2, D-3: limits of the constructor's materials) | 2026-12-14 |
| 3 | QA1 declaration matrix (extracted) | [`reports/62_QA1_DECLARATION_MATRIX.tsv`](reports/62_QA1_DECLARATION_MATRIX.tsv) | `e252c6599b0fc49832031bfe2fea48d32b6e47a11e7d2b7dfd09207a176b35cb` | Claude (`claude-fable-5-2`), QA instance | `c262bfc3…` | 82 items (63 `theorem`, 6 `def`, 1 `noncomputable def`, 1 `instance`, 5 `scoped instance`, 6 `abbrev`); which lines the README regex matches and which carry an in-file command; certificates of the rebuild and of S0 | 2026-12-14 |
| 4 | QA1 test matrix (extracted) | [`reports/62_QA1_TEST_MATRIX.tsv`](reports/62_QA1_TEST_MATRIX.tsv) | `0868e41b179d07f32c4745b837f614c37bd00f950dc9262ee3351b9218e29a96` | Claude (`claude-fable-5-2`), QA instance | `c262bfc3…` | S0–S4 positive; T1–T4 and the 19 `#check` (constructor's) re-executed | 2026-12-14 |
| 5 | QA1 addendum A1 | [`reports/ADENDO_62-QA1-A1.md`](reports/ADENDO_62-QA1-A1.md) | `bc8ea093840203eebdf64d7ff09d25bc08c213b4ceecfd92fb8a4beeb32ded10` | Claude (`claude-fable-5-2`), same instance | applies to items 1–4; the candidate unchanged | D-1 closed; D-2 and D-3 kept as non-blocking limits; five precisions recommended to the constructor (P-1 to P-5); two corrections to the auditor's own report (C-1, C-2); `PASS NO ESCOPO`, no documentary pendency | 2026-12-14 |
| 6 | Adversarial review (Kimi) | [`kimi/RELATORIO_62-K-ADV.md`](kimi/RELATORIO_62-K-ADV.md) | `7f2e5e0d34b477154bd6e61bd52e8f012df0a3d03efc80b0b047d1e10a6243b8` | Kimi (K-ADV) | `c262bfc3…` (candidate, from the bundle) and `ecc2e892…` (base, via the public Git objects and the frozen pack) | `PASS NO ESCOPO` | 2026-12-14 16:36 UTC (time zone declared) |
| 7 | Errata C1 of the Kimi review | [`kimi/ERRATA_62-K-ADV-C1.md`](kimi/ERRATA_62-K-ADV-C1.md) | `645500636465560505d858310a5fbfe8372de0932d5beed59f7d92c81a0c5a57` | Kimi (K-ADV), same instance | applies to item 6 (hash `7f2e5e0d…`); the scientific target unchanged | verdict `PASS NO ESCOPO` maintained; three points of scope and three short precisions of the report | 2026-12-14 17:06 UTC |
| 8 | Publication report (FITA 62-P) | [`publication/RELATORIO_62-P.md`](publication/RELATORIO_62-P.md) | `cc58f81ac26365a984ed58d4f32b6e76115d97305c2982c222d0ef1750230370` | Fable 5.1, constructing/publishing instance | `c262bfc3…` → `43fc31fc…` | n/a (record) | 2026-12-14 |
| 9 | Publication operational package (the two CI logs) | [`packages/STONE62P_evidence.zip`](packages/STONE62P_evidence.zip) | `8b2836359e2371cae285260de473a9ec34a1bf15bed79ccbf46db6761098c296` | Fable 5.1, constructing/publishing instance | runs 527 (checkout `3be6a2d3…`, the provisional merge) and 528 (checkout `43fc31fc…`) | n/a (record) | 2026-12-14 |
| 10 | Construction report (FITA 62-L) | [`construction/RELATORIO_62-L.md`](construction/RELATORIO_62-L.md) | `d25ce0d7048f7188a55ae13dab5c03b1009ebaf5c155d4c99e6f1bd57ea3a578` | Fable 5.1, constructing instance | `c262bfc3…` (the candidate it delivered) | n/a (implementer's record, not an audit) | 2026-12-12 |
| 11 | Recovery addendum to the construction report | [`construction/ADENDO_62-L_RECUPERACAO.md`](construction/ADENDO_62-L_RECUPERACAO.md) | `26a9c8ecd24cea4609257e3915e64474268bdd12dd13fa8418b78a75286476d9` | Fable 5.1, constructing instance (same session, new container) | applies to item 10; the candidate restored from the bundle as the same object | n/a (record: what was lost, what was recovered, the restoration; no Lean) | 2026-12-13 |
| 12 | Errata C1 of the construction report | [`construction/ERRATA_62-L-C1.md`](construction/ERRATA_62-L-C1.md) | `ab674abaad7d776c5bbc0f94548fc73173147ff6e0c238d2de498be7c265d8e4` | Fable 5.1, constructing instance | applies to item 10 (P-1 to P-5); the candidate unchanged | five documentary precisions taken up from item 5 | 2026-12-14 |
| 13 | Errata C2 of the construction report | [`construction/ERRATA_62-L-C2.md`](construction/ERRATA_62-L-C2.md) | `d684aa2b3a8816e01a7f66b71ab6aa1d2ace38784bbf28d4b5022af999ce05ac` | Fable 5.1, constructing instance | applies to item 12 (two sentences); the candidate unchanged | two corrections of C1's wording, prompted by the coordination, issued before the push | 2026-12-14 |

The hashes of the thirteen items were supplied as references in the
consolidation tape's custody table (`CUSTODIA.tsv`, 13 entries) and in its
transport manifest (20/20), and match the files received and copied here;
the hash of item 7 is the one measured by the coordination on reception of
the reviewer's errata, as the tape states, and is not an independent
attestation by the emitter. SHA-256 of every file of this directory except
the manifest itself: [`SHA256SUMS.txt`](SHA256SUMS.txt) (relative paths;
covers this README, `PROVENANCE.tsv` and the thirteen materials: 15 entries;
no self-inclusion). Machine-readable provenance:
[`PROVENANCE.tsv`](PROVENANCE.tsv) (12 columns, 13 materials).

## The QA1 package

`packages/QA1_62_evidence.zip` (58 entries: 54 files and 4 directories, the
root `QA1_62_evidence/` and its `tests/`, `tests/attempts/` and
`builder_tests_rerun/`; internal manifest `SHA256SUMS_62-QA1.txt`, 53
entries — every file of the package except the manifest itself). Contents:
the report, `PRELIMINARY_CONCLUSIONS_first_pass.md` (frozen before the
auditor opened the constructor's second-pass material), the two matrices,
`environment.txt` (the container of the Stone 60 and 61 audits; Lean 4.15.0,
Lake 5.0.0; a clone with the push URL disabled and a detached worktree at
the candidate `c262bfc3…`, reconstructed from the bundle over the exact
parent; manifest SHA-256 `c376bbe9…1227` before the dependencies, before
and after the build; the `.lake/packages` dependencies copied from the Stone
61 worktree of that bench, originally materialized from the Mathlib
community cache, 9/9 revisions checked, not recompiled),
`custody_package.txt`, `git_reconstruction.txt`, `diff_reconstruido.patch`
(byte-identical to the constructor's diff), `prebuild_artifacts.txt`
(none), `build_full_clean.log` (SHA-256
`448b494f128f5b0aadfc79ee20f0c0e1a824d0819470f02d10eda15704c43074`; single
integral `lake build` with no prior `.lake/build`, 2026-12-14T14:20:25Z →
14:33:11Z, exit 0, 766 s, **125 modules built, 125 distinct names, 0
replayed**, dependencies 0 built / 0 replayed, 0 errors, 509 certificates
audited by name and origin — 76 of the three modules, each exactly once from
the correct module, 12 + 35 + 29 — 165 of them printed across lines, 3 with
apostrophes, 2 without axioms, 0 `sorryAx`), its `.result`, instants and
counts, the three manifest hashes (identical), `deps_revisions.txt`,
`baseline_authentication.txt`, `compare_warning_blocks.py` and
`warnings_block_comparison.txt` (the full multi-line warning blocks against
the Stone 61 baseline — the QA1 log of Stone 61 inside
`docs/audits/stone61/packages/QA1_61_evidence.zip`, SHA-256 `63b624ec…402d`,
whose external and internal manifests the auditor validated first: 114
blocks of `LatticeGauge/`, identical multiset, 113 distinct file:line pairs,
**0 in the three new modules**), `certs_full_build.tsv` (the 509
certificates by name), `builder_certs_recomputed.tsv`, `hygiene.txt`,
`counts_readme_method.txt`, `tests/` (the `.lean` files S0–S4 with their
logs, and `attempts/` with the preserved first attempts — `s1` failed once
with four errors from the ambiguity of `flip` with Mathlib's `flip` when the
namespace is opened, and `s2b` needed three attempts for the σ-algebra
proof), `builder_tests_rerun/` (the log of the constructor's
`T62L_api_tests.lean` re-executed on the auditor's bench, with output
identical to the constructor's log), the second-pass comparison files and
`final_preservation.txt`. Logs are not duplicated outside the package. The
QA1 declaration matrix lists the 82 declarations of the three modules with
lines and names equal to the constructor's matrix, marks which lines the
README regex matches (77; the five `scoped instance` lines left out) and
which carry an in-file `#print axioms` (76; the six `abbrev`s left out), and
gives the certificate observed in the auditor's rebuild and in its test S0
for each item. The log `build_full_clean.log` of this package is the warning
baseline used by the publication (62-P) for the two CI logs.

Key results reported by the auditor (not re-executed here): 509/509
certificates in the clean build and **82/82** in the test S0 (the 76
declarations with a command plus the six `abbrev`s, the latter an auditor's
check that is not a command of the modules; the six depend on `[propext,
Quot.sound]`), every list a subset of `[propext, Classical.choice,
Quot.sound]`, no `sorryAx`; `#check` of the 82 signatures; the orientation of
`translate` and the return after `N` steps instantiated with the auditor's
own calculation in `N = 5`, three steps being **not** the identity (S1a–c);
both directions of the equivalence re-derived from a lemma of the auditor
(a quantity constant along `k + jN` and dominated by `Cc·e^{−m(k+jN)}` is
zero), **without** `hasLatticeMassGap_iff` or the periodicity theorem, with
general `β`, `χ`, `μm` and only `Group G` and `MeasurableSpace G` (S1d–f);
the predicate's quantification over every `p : List Step`, closed or not,
with the bound extracted for an open one-step path (S1g); the obstruction by
positive variance without the module's corollary (S1h); the law and the
one-link flip instantiated (S2a/b); variance `1` from the two moments and
the refutation by two routes (S2c/d); the minimal case `N = 2` and the
return in `N = 4` at `k = 4` and `k = 8` (S2e/f); the collapse in `N = 1`
(the loop constant `1`, not odd under the flip, variance `0`), so `2 ≤ N` is
really used (S2g); the scope of the instances — outside the scoped open Lean
finds Mathlib's `Units.instMeasurableSpace`, a different term for the same
σ-algebra, proved by the auditor; the probability instance of `signLaw` is
global (S2b-escopo); the path, the holonomy, the four links and the
translation in direction 2 (S3a); the separation `k − 1` for `2k ≤ N`
re-derived from the walk lemmas and the auditor's own negation lemma,
**without** `walkBarrierSeparated_sq(_half)` (S3b); `WalkBarrierSeparated
R₁ R₂ 1` for **any** regions, so the parameter `1` alone tests no length
(S3c); the coincidence of the supports at `k = 0` and `k = N` (S3d); the
excessive separation refuted at `k = 1` by the plaquette `(x, 0, 2)` and a
walk of length `0` (S3e); `N = 8`, `k = 4` from the coordinate `7`: arrival
`3`, disjointness, parameter `3`, hence length `≥ 2` (S3f); `N = 7`, `k = 3`:
arrival `1`, parameter `2` (S3g); beyond the half-turn (`N = 8`, `k = 7`) the
conclusion `k − 1` **false** by a walk of length `0`, so `2k ≤ N` is really
used (S3h); the four-link bound, `N = 1` having two links and `N = 2` four
(S4a); `6·(4 + 4)/113 = 48/113`, the coercion `((k − 1 : ℕ) : ℝ) = k − 1`
under `1 ≤ k` and the truncation at `k = 0` (S4b); the uniform bound
re-derived from the Version 50 theorem and the local lemmas **without** the
two final estimates (S4c); the two estimates applied to the predicate's own
pair with the instance `N = 8`, `k = 4` (S4d/e). The auditor reports 0
warnings in its own tests. The tests **T1–T4 and the 19 `#check`** belong to
the constructor (delivered in `STONE62L_evidence.zip`, re-executed by QA1 in
its second pass, which does not change their authorship; 10 certificates);
the tests **S0–S4** belong to QA1.

The audit's second pass (§6 of the report) compares with the constructor's
material: the constructor's final clean-build log (`263c8ed5…`) has the same
125/0, the same name → axiom-set map of the 509 outputs and the same 114
blocks; the environment difference (the constructor's dependencies compiled
from source once, hence 1,332 replayed targets and 4,599 dependency warning
blocks in its log; the auditor's from the cache, 0 / 0) does not affect the
project modules; the constructor's test file re-executed gives identical
output; the constructor's declaration matrix matches name, kind and line
for the 82 items; of the 82 declaration blocks, 58 appear literally in the
feasibility files and the remaining 23 differ in text and were not
adjudicated — the proof is the candidate's, which the auditor compiled. The
audit records **one documentary pendency** (D-1, the constructor's report
not received) and **two limits of the constructor's materials** (D-2, the
signature extract with 18 of the 19 outputs; D-3, the parameter `1` of
T2c/d), and five observations that are not defects (O-1 to O-5: the
coexistence of Mathlib's instance for `ℤˣ` outside the scope; the global
probability instance; the ambiguity of `flip`; the vacuity of `k − 1` for
`k ≤ 2`; the arithmetic aside that the bound is below the trivial `2` only
from `k = 3`).

**The addendum A1** (2026-12-14, by the same instance, documentary, no Lean
re-executed) closes D-1: the original `RELATORIO_62-L.md` received in bytes
equal to its reference (10,687 bytes, `d25ce0d7…a578`), read in full and
confronted section by section with the auditor's records (base, tag, trees,
manifest, the three modules' counts and hashes, the tests, the directed and
clean builds, the README counts, the commit, bundle and diff, the refs, the
package), everything conferring; three things not confrontable with the
auditor's material (the construction transport, the "0 open PRs" text and
the constructor's own bundle reconstruction, which the constructor's package
documents by its command and not by a dedicated output — the auditor's own
reconstruction gives the same result, as the auditor's evidence). D-2 and
D-3 are kept as non-blocking limits. Five precisions are recommended to the
constructor (P-1 to P-5, see the construction section below) and two points
of the auditor's own report are corrected: **C-1** — the sentence that the
constructor's three clean-rebuild logs "close with the same counts" is
imprecise: they agree in 125/0, 0 errors and 509 outputs, but have 120, 117
and 114 project warnings (6, 3 and 0 new, all "automatically included
section variable(s) unused" in the three new modules), the first two having
compiled earlier versions of the sources, so only the final log corresponds
to the candidate; **C-2** — the sentence that "the module already declares
that the loss of one unit is not optimal" is incorrect: the module says "it
is NOT claimed optimal", that is, it neither claims optimality nor proves
sub-optimality; the auditor's tests establish only that in `k = 1` the
largest valid parameter is `1` (above the theorem's `k − 1 = 0`) and nothing
for `k ≥ 2`. Final verdict `PASS NO ESCOPO`, no documentary pendency; the
earlier limitations maintained (execution independent but not blind, same
model family, prior exposure to the reference numbers; signature present and
not authenticated; pre-compiled dependencies; one bench, one Lean version;
nothing about infinite volume, the continuum or a mass gap).

## Reading the construction report together with its recovery addendum and errata C1 and C2

`construction/RELATORIO_62-L.md`, `construction/ADENDO_62-L_RECUPERACAO.md`,
`construction/ERRATA_62-L-C1.md` and `construction/ERRATA_62-L-C2.md` are the
**constructor's** report and the constructor's own additions and corrections;
they are preserved as the implementer's record, cited by the audit and the
publication, and are **not** an independent reproduction. Where an errata
corrects, it prevails; C2 prevails over C1 on its two sentences only.

The **report** (2026-12-12) records the construction of the three modules
from the feasibility files, the directed build (three attempts: two cycles of
unused-section-variable lints in the new modules removed by restructuring
sections and `omit`, without silencing any linter; the third with 0 warnings
in the new modules), the external API tests (`T62L_api_tests.lean`, 10
certificates, 19 `#check`; tentative 1 with 10 elaboration errors, the third
clean), the clean rebuild of the project (three executions; the final log
`263c8ed5…`: 125 built / 0 replayed, 1,332 dependency targets replayed from
the bench's own compilation from source, 0 errors, 509 outputs, 114 project
warning blocks equal to the Stone 61 QA1 baseline and 0 in the new modules),
the README-method counts, the commit `c262bfc3…` with its bundle and diff,
and the package.

The **recovery addendum** (2026-12-13T20:07Z) records that, between the
delivery of the report and the next message of the coordination, the
platform replaced the session's container: the local branch `stone62`, the
whole scratchpad (feasibility and construction sources, logs, evidence, the
original report), the toolchain and the compiled dependencies were lost from
that disk — none of it had been pushed, by the rule of the tape. From the
coordination's rescue package (3,413,471 bytes, manifest 8/8) the
constructor recovered the bundle, the diff and the package byte-identical to
their references, and the original report byte-identical to its announced
hash (so no reconstitution was needed), and restored the candidate from the
bundle in a fresh clone: the **same Git object** (same SHA-1, hence same
content, parent, author, date and signature), not a recreation, frozen in a
separate copy; it also records the 18-of-19 precision of the signature
extract and that no Lean was re-executed in the recovery (the results of
the report are those of the 2026-12-12 logs; the QA1 is the independent
re-execution).

The **errata C1** (2026-12-14, prompted by the five precisions of the QA1
addendum) gives the corrected wording of five points of the report: **P-1**
— the five instances on `ℤˣ` are `scoped`; the instance `IsProbabilityMeasure
signLaw` is global and specific to `signLaw`; "nothing installed globally"
reads "no instance on `ℤˣ` is installed globally"; the flip is the negation
of the sign on one link; **P-2** — the 19 `#check` commands and their 19
outputs are in `logs/tests_attempt3.log`; the extract
`evidence/signatures_checked.txt` has 18, `not_hasLatticeMassGap_signs_four`
being printed by Lean without the leading `@` and missed by the extractor;
the extract is preserved and the reference corrected; **P-3** — T2c/d
exercise the application of the two separation theorems at the half-turn
with parameter `1`, which holds for any regions and discriminates no walk
length; the QA1's S1–S4 are the auditor's; the bound stays `k − 1` without
any claim of optimality; **P-4** — zero forbidden constructs in the code;
the words `sorry` and `native_decide` occur once per module in the
"Hygiene:" line of the header comment; **P-5** — the bundle verification and
the reconstruction were executed in the construction but the package carries
no dedicated output of them (only the command and the bundle), so the
report's sentence is reported, not documented by its own log; the later
reconstructions by the QA1 and by the coordination are theirs; the "open
PRs: 0" record of the etapa-zero file is contemporaneous with the
construction and a current query would not reconstitute that instant. The
**errata C2** (2026-12-14, prompted by the coordination's reading of C1,
issued before the push) withdraws two sentences of C1: "in `ℤˣ` the two
operations coincide numerically" (false: multiplicative inversion fixes each
element, `u⁻¹ = u`, while negation swaps the two; the flip is a negation and
the proof uses the symmetry of the law under negation, with the references
`measurePreserving_neg_signLaw`, `flip` and `measurePreserving_flip` verified
in the source; the scoped instances "can be activated by" the scoped open,
not "only enter with" it), and "the discrimination of length is tested only
by T2b" (false: T2a verifies the arrival, T2b the disjointness and no length
bound, T2c/d the half-turn with the automatic parameter `1`; none of
T2a–T2d discriminates the walk length; the separations with content are the
QA1's S3). Nothing in the addendum or the errata concerns the candidate, the
proofs or the gates. The three errata of this dossier have different authors
and objects: C1 and C2 are the constructor's, on its own report and on its
own C1; the one under `kimi/` is the reviewer's, on its own review.

## Reading the Kimi review together with its errata C1

`kimi/RELATORIO_62-K-ADV.md` and `kimi/ERRATA_62-K-ADV-C1.md` are **two
documents of one review** and are to be read together; both are preserved
exactly as received, and no merged or silently corrected version is
produced. **The errata prevails over the report on its points.** The
reviewer identifies itself as "Kimi (Kairos), instância de revisão
adversarial K-ADV"; prior exposure is declared and the review is not blind.

The review records: its custody work — the transport package (SHA-256
`20d179cf…`), the offline reconstruction (index-pack of the base pack, the
shallow marker, the fetch of the bundle), the diff byte-identical to the one
received (+976/−1), the three sources byte-identical to the Git blobs, the
three trees recomputed in Python with names relative to the tree and
cross-checked against `git rev-parse`, the commit object read (author and
committer `Claude <noreply@anthropic.com>`, timestamp 2026-12-12T23:40:01Z,
SSH signature present and not verified), the parent present on the public
remote as `HEAD`, `main` and `zenodo-v61`, the candidate absent from the
remote (normal for a local candidate), and the arithmetic 82 declarations =
76 commands + 6 `abbrev`s confirmed; then four axes — **(1)** what the
predicate requires: the two directions of the equivalence confronted with
`Translation.lean`, the prefactor not varying with `k`, residue or turn and
the candidate using exactly that force, no non-zero periodic function
escaping the predicate as stated, `NeZero N` used effectively, the domain
`List Step`, and the distinction between excluding the predicate in an
instance and excluding the physical phenomenon; **(2)** the validity of the
witness: the law of the units of `ℤ` against the product measure and the
Gibbs normalization at `β = 0`, negating the sign versus taking the group
inverse, the first link read exactly once with `2 ≤ N` structural, parity,
mean, second moment, variance and return with the integral conventions; a
hygiene observation that `gibbsExpectation_zero_eq` restates a base lemma
(not a defect); **(3)** the geometry of the seam: the support of the
oriented path including the two negative edges, attempts at shortcuts
through the seam and through vertices ignored in the physical drawing,
incidence at both ends with the natural subtraction and the `+1`, the
requested battery of shifts (`0`, `1`, the even half-turn, the odd last step
before it, `N − 1`, `N`), disjointness distinguished from separation (both
discharged), and an independent analysis of sufficient parameter versus
optimality; **(4)** where the volume enters: the Version 50 theorem
re-applied hypothesis by hypothesis, the constant, rate and cardinality,
no hidden separation or symmetry hypothesis, which pair of observables and
which `k` are controlled, and whether the estimate could claim convergence
as `N` grows with `k` fixed (it cannot). Classified findings: no
mathematical defect; one documentation nit (the phrase "constants
independent of `N`, `x` and `k`" refers to the prefactor; the header's
"(2 ≤ N)" qualifies strictly one of the three link distinctions); no custody
occurrence; three future suggestions that do not block (a sharper parameter
`n = k` with a sketched witness walk; the strictness of the four-link bound
at `N = 1`; the duplicated `β = 0` lemma). What could not be confirmed: no
Lean execution (the 76 commands not executed, the absence of axioms beyond
the standard triple verified at source level only); the Mathlib lemmas read
by name and use; the base taken as audited by the chain of earlier stones;
the SSH signature not verified. Verdict `PASS NO ESCOPO`; no correction
proposed to the candidate.

**The errata C1** (2026-12-14, 17:06 UTC, by the same instance, prompted by
the coordination's observations, as the errata itself states — not findings
of the first pass) corrects points of the **report** and keeps the verdict:

1. **§3.3: "no refutation would be possible" in `N = 1`** is delimited to the
   elementary square, which collapses to the constant `1` there (correct and
   kept, the reason the formal chain requires `2 ≤ N`); on paper, the
   one-step closed path `[(dir0, true)]` — closed in `Fin 1`, allowed by the
   predicate which quantifies over every list of steps — has mean `0` and
   variance `1` and would refute the predicate at `N = 1` by the corollary;
   an observation of the review, not a statement of the module, which
   asserts nothing about `N = 1`.
2. **§§4.3–4.6, F-1 and the verdict: who establishes what.** On the domain
   `1 ≤ k`, `2k ≤ N` the four links of each square are distinct, so
   `D = 8` exactly and the uniform constant loses nothing there; the module
   neither claims optimality nor proves sub-optimality of `k − 1`; the
   reviewer's arguments for `n = k` (exact end-point sets and a witness
   walk) are on paper; in `k = 1` the supplied parameter `0` is not the
   maximal separation `1` (coherent with the declared non-optimality); the
   potential gain of sharpening `n` concerns the right-hand side (a factor
   `e^{−1/2}` in the constant), not a new rate nor any statement about the
   optimality of the correlation.
3. **§5.4: the full turn and the limit.** "The predicate dies at `k = 0`" is
   rectified: `c(0) = 1` alone satisfies the bound with any `Cc ≥ 1`; the
   contradiction for `m > 0` comes from the repetition at the full turns
   with the **same** `Cc`. "Impossible to control" for `k > N/2` is
   rectified: for `N/2 < k < N` the pair is controllable on paper by the
   cyclic distance, applying the estimate from the second face with step
   `N − k` and the symmetry of the covariance — not formalized in Stone 62;
   `k = N` remains outside any decay. Three regimes distinguished: fixed `k`
   with growing `N` (the bound constant, uniform, not tending to zero); `k`
   growing within `2k ≤ N` (the right-hand side tends to zero); `k = N`
   (periodic return).
4. **Three short precisions:** the `.blob` files named in §1.1 were local
   working copies, not entries of the package (the sources compared to the
   Git objects are the `.lean` files); "`Cc` is unique for all `k`" reads
   "one and the same `Cc` serves for all `k`" (uniformity, not uniqueness),
   and the trivialization example rests on the additional hypotheses of the
   base's a-priori bound; in §5.2 and F-3 the cardinality is exact on the
   domain and the `β = 0` lemma is named with its qualification.

The errata records the modality of its sources: no Lean execution; the new
arguments (the one-step witness at `N = 1`, the optimality `n = k` in both
directions, the cyclic control for `N/2 < k < N`) are established by reading
and are neither new formal statements nor modifications of the candidate.
The hash of the errata recorded in the custody table of this consolidation
was measured by the coordination on reception, as the consolidation tape
states; it is not presented as an independent attestation by the emitter.
Two further reading precisions were formulated by the **coordination** when
conferring the review — disjointness alone does not give `n ≥ 2`, whereas
`n ≥ 2` implies disjointness; identifying the two correlation names by
reduction in the same order does not dispense with commutativity if the
factors are swapped — and are the coordination's, not attributed to a new
errata of the reviewer.

## Publication

`publication/RELATORIO_62-P.md` and `packages/STONE62P_evidence.zip` are
preserved exactly as received from the publishing instance. The package (78
entries: 70 files and 8 directories, the root `STONE62P_evidence/` and its
`ci/`, `controls/`, `custody/`, `errata/`, `git/`, `github/` and `tools/`;
internal manifest `SHA256SUMS.txt`, 69 entries — every file except the
manifest itself) contains the two job logs as obtained through the GitHub
API (`run527_job151877653783.log`, 207,655 bytes, SHA-256
`b1a216ad11f343fa31225c35a08149d924485f4b031cf294a8fd0bd3ce914b3a`, and
`run528_job151885926975.log`, 211,880 bytes, SHA-256
`9fbe20dd0cf8ea37224059457c8600dfa5ae8a308c8812bac390a2d67774c372`), the
analyses of both runs and their warning multisets, the certificate maps of
the Version 61 CI log (run 524), the QA1 build, the constructor's build and
the two runs (`controls/`, with the coordination's two control scripts, the
index of the 509 commands by module and line and the list of the 13
principal names of Version 61, and the publisher's own analyzer under
`tools/`), the Git reconstruction of the candidate from the bundle in a
separate copy with the recomputed diff's hash, the records of the
provisional and definitive merge objects (extracts: tree and parents, and
for the definitive merge the author, committer and signature header — not
complete raw Git objects), the remote listings before the push, after the
push and after the merge with their delta, the GitHub state read through
the API (repository, branches, tags, releases, runs, the ruleset of `main`,
the branch-protection endpoint's 403, the pull request before and after the
merge, the check runs of the head, the merge result), the custody records
of the integration transport, the commands, and the constructor's errata C2.
The report records the custody of the materials, the Etapa Zero checks on a
fresh clone (the remote at the base, no `stone62` ref, no open pull request,
`main` protected by the ruleset: pull request required, merge method only,
the check `build-phase3` required with the strict policy; the
branch-protection endpoint not readable with the session's credential, a
limitation recorded and not circumvented), the pre-push control of the
certificate maps (the 13 principal names 13/13 in the Version 61 CI log;
the QA1 and constructor builds with identical maps of 509 names and
identical warning multisets), the push of the candidate by an explicit
refspec, PR #50, run 527 (id 49352593257, job 151877653783; effective
checkout `3be6a2d3…`, the provisional merge, fetched through
`refs/pull/50/merge` and verified locally: parents base + candidate in that
order, tree equal to the candidate's, diff empty), the merge `43fc31fc…`
with the head SHA locked (parents base + candidate, trees equal to the
candidate's, the diff candidate → merge empty, the diff base → merge limited
to the four paths with the same hash as the delivered diff; the only refs
changed being `main`, `stone62` and `refs/pull/50/head`), run 528 (id
49354901919, job 151885926975; effective checkout `43fc31fc…`), and the
inspection of both logs (125/0, manifest confirmed twice, nine revisions,
Lean 4.15.0, 114 warning blocks equal to the QA1 baseline and 0 in the new
modules, 512 outputs for 510 names, 76 of the three modules, 13/13 principal
names, no `sorryAx`, the three outputs of the separate step identified, the
certificate and warning maps of the two runs identical to each other and to
the QA1 and constructor builds). No Lean was executed in the publication.

## Records for the consolidation

- **No documentary record on the modules**: neither the QA1 nor the review
  found an imprecision in the candidate's statements; no reviewer requested
  any change to the candidate, and no code was changed after the audits.
  The review's documentation nit (the phrase on the constants) and its
  three suggestions concern wording and future work, not correctness.
- **Four errata-type documents with three authors and distinct objects**:
  the auditor's addendum A1 (closing its own pendency and correcting two of
  its own sentences), the constructor's C1 (five precisions of its own
  report) and C2 (two sentences of its own C1), and the reviewer's C1
  (points of its own review). The originals are not edited; the corrections
  are not defects of the code and not additional audits; the reviewer's
  errata and the constructor's C2 were prompted by the coordination and are
  not attributed to discoveries of a first pass.
- **CI count 512/510.** The runs 527 and 528 emit 512 axiom lists (509 of the
  build + 3 of the workflow step), all subsets of the standard triple, for
  510 distinct names: two workflow outputs repeat names of the build
  (multiplicity 2) and the third,
  `LatticeGauge.logPartition_eq_tsum_unrooted`, adds a name absent from the
  build's list (not a new theorem); of the 510 names 489 report the full
  triple, 18 `[propext, Quot.sound]`, 1 `[propext]` and 2 no axiom; the
  parsing recomposes each list up to its closing bracket, accepts empty
  lists, and checks names and multiplicities. The 76 commands of the three
  modules are included. The 82 certificates of S0 and those of the auditor's
  other tests are the auditor's own and are not added to the 512; the 10
  certificates of the constructor's test file are the constructor's own and
  are not added either. The workflow's dedicated step tests nominally only
  its three names; the 13 principal names of Version 61 and the 16 of this
  consolidation are cross-checks performed outside the workflow by the
  publication's control scripts, and the workflow was not modified.
- **Three counts of the new modules.** 82 real declarations (63 `theorem`,
  6 `def`, 1 `noncomputable def`, 1 `instance`, 5 `scoped instance`,
  6 `abbrev`); **77** lines recognized by the README's textual regex (it
  matches the `abbrev`s and does not match the `scoped instance` lines);
  **76** in-file `#print axioms` commands (the six `abbrev`s have none). The
  README method counts 2,026 declaration lines at `c262bfc3…` and at
  `43fc31fc…` (1,949 + 77) and 509 commands (433 + 76); the method is not
  changed.
- **Reporting precision on dependencies.** "125 built / 0 replayed" refers
  to the project modules in the clean builds of the constructor and of QA1
  and in the CI. The constructor's bench reuses the pinned dependencies
  compiled from source once as a preparation of that bench (the cache
  servers being denied by the session's network policy), so its clean
  rebuild records them as 0 built / 1,332 replayed with 4,599 dependency
  warning blocks replayed from that preparation, separate from the 114
  project blocks; the QA1 log records 0 / 0 with no dependency diagnostics
  (a reuse of the cache); on the CI runner (runs 527–528) the nine `Built`
  targets outside `LatticeGauge` are the Mathlib cache tool, not nine
  rebuilt packages; the nine package revisions are verified against the
  manifest in a separate step, and the remaining dependency artifacts are
  obtained from the cache.
- **Commit identity and container replacement.** The candidate `c262bfc3…`
  carries the identity configured in the publishing environment (`Claude
  <noreply@anthropic.com>`, SSH signature header present, trailers
  `Co-Authored-By: Claude Fable 5.1` and `Claude-Session`), accepted by the
  precedent of Stones 52–61; the QA1, the review, the publication and this
  consolidation record the signature as present, not as independently
  authenticated; identity and signature were not redone. The commit
  published from the integration clone is the object delivered in the
  bundle on 2026-12-12 (same SHA-1), restored after the constructor's
  container replacement and reconstructed again on a fresh clone for the
  publication; the clone of the recovery was not the source of the
  publication. The merge `43fc31fc…` was created by GitHub.

## What was verified in this consolidation, and what is reported

Verified in this repository at consolidation time (documentary, read-only):
the SHA-256 of the thirteen materials against the custody table and the
transport manifest of the consolidation tape (20/20), the hash of the
reviewer's errata being the one measured by the coordination on reception;
the internal manifests of the QA1 package (53 entries, all verified; 58
entries, 54 files and 4 directories; CRC without errors) and of the
publication package (69 entries, all verified; 78 entries, 70 files and 8
directories); the byte-identity of the standalone QA1 report and of the two
matrices with their copies inside the QA1 package, and of the constructor's
errata C2 with its copy inside the publication package; the baseline
`build_full_clean.log` of the QA1 package (`448b494f…4074`); the
correspondence between the candidate commit, the pull request, the merge
commit and the CI runs of `main` (PR #50; runs 527 and 528, the latter read
as `success` through the GitHub API at consolidation time; parents, root
tree, `Phase3/` and `Phase3/LatticeGauge/` trees of `43fc31fc…`; the diff
candidate → merge empty and base → merge limited to the four paths); the
re-reading of the two CI logs of the publication package with the
coordination's validator (checkout SHA present in each log, Lean 4.15.0,
the manifest recorded and confirmed twice, the nine revisions, 125 built and
0 replayed, no error line, the dedicated step present, the 114 inherited
warning blocks equal to the QA1 baseline as a multiset, the certificate map
of 510 names with the expected hash, the 16 principal names present with
the full triple); the Version 61 Release read through the GitHub API (tag
`zenodo-v61` → `ecc2e892…`, `draft = false`, published
2026-12-01T12:16:08Z, four assets with their sizes and digests); the
absence of any `zenodo-v62` tag or Release and of any open pull request; the
identity of the `Phase3/` tree of this documentary commit with that of
`43fc31fc…` (`0c19bd13…`); and the historical manifests of
`docs/audits/stone52/` to `stone61/` (20, 9, 8, 9, 9, 12, 9, 14, 12 and 12
entries, all verified, no self-inclusion). The Zenodo record of Version 61
was not consulted from the consolidating session; its published state is
recorded as informed by the coordinator and as stated in the Release body.

Reported by the auditor, the reviewer, the constructor and the publisher and
**not** re-executed here: the builds, the `#print axioms` runs, the tests and
the mathematical readings; no Lean was executed in this consolidation.
Internal manifest integrity is not by itself proof of authorship or of the
execution of those builds; the primary machine evidence for the integrated
code is the CI history of `main` (runs 527 and 528, see `RESULTS.md`).
