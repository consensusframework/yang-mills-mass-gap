# Stone 61 — independent evidence: QA1 reproduction, the Kimi adversarial review with its errata, the construction report with its errata, and publication record

This directory preserves, byte for byte, the evidence produced around the
Stone 61 candidate `bbff85082a694d9ca136b488e6d1a6973002c1bf` (see
[`docs/stone61/RESULTS.md`](../../stone61/RESULTS.md)), integrated on `main` at
`fea349beb4f5a773e379eee0a6aa96a457f2b759` (PR #48): the audit evidence
package of the QA1 reproduction with its report and its two matrices, the
adversarial review by Kimi together with its errata C1, the construction
report of the constructing instance together with its errata C1, and the
publication report of the constructing/publishing instance with its
operational package (the two CI logs). It follows the organization of
[`docs/audits/stone60/`](../stone60/README.md), with two differences: the
constructor's report and its errata are kept here under `construction/`
(they are the implementer's record, **not** an independent reproduction, and
are preserved because the QA1 flagged the sentence that the errata corrects),
and the Kimi review carries one errata. No complementary execution on a third
platform was received for this stone, Gemini did not participate, and no
addendum was issued by the auditor. The QA1 package is the primary record of
the audit; its report and matrices are extracted here only for reading
convenience and are byte-identical to the copies inside the package. Nothing
in this directory is a Lean module: the packages contain disposable test
files (including tests that are *expected to fail*), build and CI logs and
matrices, and none of it enters the `LatticeGauge` library, the
`lakefile.toml` globs or the CI build.

The reports are in Portuguese, as written by their authors (the QA1
matrices are in English or mixed); they are not translated, normalized or
edited. The constructor's packages (`STONE61L_evidence.zip`, 291,814 bytes,
SHA-256 `682b476fc3f55aca95da6929392ad2afebc641cc663eab1a950960e599aca0f1`,
internal manifest 38/38, with its bundle `stone61_candidate.bundle`, 6,639
bytes, SHA-256 `a7fb7b8b3ed2a5ed5839baa2f85d0e03d3e179d35eb0e8af83fa1d0f2417d7e5`,
diff, matrices, logs and tests `T61L_api_tests.lean`; the feasibility report
`RELATORIO_61-A-VIABILIDADE.md`, 7,445 bytes, SHA-256
`e7ad5fc39421b8ab42816498f89144c88350c96c8437b0b73bc8cb642f793ab3`, with its
package `STONE61A_evidence.zip`, 14,715 bytes, SHA-256
`71d97d06f1baf7cf68688c5a5ceb438eebe50f7f488a61864397258d4d6c25b8`, internal
manifest 8/8) are **not** part of this collection: they are the implementer's
material; the audit, the review and the publication cite them by hash. The
transport packages prepared by the coordination for the reviewer, the
auditor and the publishing instance, the screenshots and the private
interface identifiers are not public documents and are not in the tree.

## Who did what, and how independent it is

| Role | Who | Instance / family | Method | Independence |
|---|---|---|---|---|
| Scientific architecture and review | GPT Astra / Can (AI model) | different model family from the constructor | tapes (feasibility 61-A, construction 61-L, integration 61-P, this consolidation 61-DOC-P); reading of the module, the reports, the packages and the logs; conference of Git objects and publication metadata; the observations that prompted Kimi's errata; the precisions on the publication report recorded below; no Lean build of its own | architect; not an auditor |
| Construction and publication | Claude Fable 5.1 (AI model) in Claude Code | one instance with an executable Lean bench | feasibility tests (gate 61-A, two elaboration attempts, the second clean), Lean implementation of the module, local commit and bundle with the constructor's API tests and a clean rebuild of the 122 modules (gate 61-L), one errata to its own report, then, after QA1 and the reading with its errata, push, pull request, merge and CI follow-up (61-P), and this consolidation, in the same instance | the constructor; its construction and publication reports are the implementer's records, not audits |
| QA1 reproduction | Claude (AI model), separate auditing instance, session model id `claude-fable-5-2` as the report declares (the same session that issued the Stone 60 audit) | **distinct instance and bench; same model family as the constructor** | reproduction by execution (the commit reconstructed from the bundle through a temporary local ref; dependencies copied from its Stone 60 worktree, originally from the Mathlib community cache at the nine manifest revisions, 9/9 checked, no `lake update`, not recompiled; no project artifact before the build; 122 modules built, 0 replayed, exit 0, 840 s; own `#print axioms` of the 22 declarations with a command and of the `abbrev`; own tests R0–R5 and R5x; the constructor's tests re-executed in a second pass); preliminary conclusions recorded before opening the constructor's second-pass material | **not blind** (prior exposure to the earlier stones declared; the tape, the custody files, the module and the commit message read beforehand, with the constructor's reference numbers); not a different model family; not human review |
| Adversarial review and errata | Kimi (K-ADV), as the documents identify the reviewer | **different model family** from the constructor, the QA instance and the architect | review by reading and mathematical analysis of the module in full and of the Stone 56, 59 and 60 interfaces consumed, read in the frozen sources of the parent, with own custody checks (transport manifest 17/17; base pack and bundle reconstructed step by step; blob and three trees recomputed in Python and cross-checked against `git rev-parse`; diff regenerated byte for byte; the public base read from the remote); **no Lean execution**; one errata by the same instance, prompted by the coordination's observations, correcting two documentary points of its own report | **not blind** (the tape disclosed the target; the reviewer took part in the Stone 58–60 reviews); reading only; the SSH signature not verified; the Mathlib lemmas checked in their uses inside the module, not in Mathlib's files; did not consult the QA1, the tests, the logs or the constructor's report (excluded by its tape) |
| Human coordination | Jucelha Carvalho | — | coordination, custody of credentials, relay of the materials, publication decisions, manual publication of Version 60 and reservation of the Version 61 DOI; in this round, the conference of the packages, the reports and the logs together with the architect, and the observations that prompted Kimi's errata | human coordination is not specialized human mathematical review of the proofs, which is not documented at this stage |

Claude Code is the execution environment; Claude Fable 5.1 is the model of
the constructing instance, and `claude-fable-5-2` is the session model id the
auditing instance declares for itself. No Lean execution is attributed to GPT
Astra / Can, to Kimi or to the coordination. The historical credits of "Kimi
3", "Kimi K3" and "Kimi (Moonshot AI)" are preserved as written; the Stone 60
and 61 documents identify the reviewer as "Kimi (K-ADV)" and no build or
version is inferred. The signature embedded in the candidate commit was
observed by the auditor and by the reviewer; neither authenticated it.

## Index

| # | Document | Path | SHA-256 | Producer | SHA examined | Literal verdict | Date |
|---|---|---|---|---|---|---|---|
| 1 | QA1 evidence package | [`packages/QA1_61_evidence.zip`](packages/QA1_61_evidence.zip) | `a93cb2523ef191bd9f210a77a8f963db6c4327a0b22be4fc3540141ed3dc19fd` | Claude (`claude-fable-5-2`), QA instance | `bbff8508…` (candidate, reconstructed from the bundle; published as [PR #48](https://github.com/consensusframework/yang-mills-mass-gap/pull/48), merge `fea349be…`) | `PASS NO ESCOPO` | 2026-11-29 (clean build 10:46–11:00 UTC) |
| 2 | QA1 report (extracted) | [`reports/RELATORIO_61-QA1.md`](reports/RELATORIO_61-QA1.md) | `b25bb06153c825617b2707e89cd6ad8d3da5b9546b10e4c249847eb346fbd017` | Claude (`claude-fable-5-2`), QA instance | `bbff8508…` | `PASS NO ESCOPO` (documentation PASS with one imprecision to correct in the constructor's report; see item 10) | 2026-11-29 |
| 3 | QA1 declaration matrix (extracted) | [`reports/61_QA1_DECLARATION_MATRIX.tsv`](reports/61_QA1_DECLARATION_MATRIX.tsv) | `94f03445af25f09847dd3e2aaf3c8b538eb1d51f60648040162bdd8a47c285ec` | Claude (`claude-fable-5-2`), QA instance | `bbff8508…` | 23 items (19 theorems, 1 `abbrev`, 1 `def`, 1 `noncomputable def`, 1 `noncomputable instance`); which lines the README regex matches and which carry an in-file command; certificates of the rebuild and of R0 | 2026-11-29 |
| 4 | QA1 test matrix (extracted) | [`reports/61_QA1_TEST_MATRIX.tsv`](reports/61_QA1_TEST_MATRIX.tsv) | `ae338994bdf044ea91a6ba5e9ae806e8013745cb13a4f11a5ab33d949e9de1d0` | Claude (`claude-fable-5-2`), QA instance | `bbff8508…` | R0–R5 positive; R5x expected elaboration failure; T0–T4 (constructor's) re-executed | 2026-11-29 |
| 5 | Adversarial review (Kimi) | [`kimi/RELATORIO_61-K-ADV.md`](kimi/RELATORIO_61-K-ADV.md) | `ded8af597aa410be74ac17d930196a8580fba7b66065be12c086b9d5d4a62d67` | Kimi (K-ADV) | `bbff8508…` (candidate, from the bundle) and `3c91be1c…` (base, via the public Git objects and the frozen pack) | `PASS NO ESCOPO` | 2026-11-29 10:47 UTC (time zone declared) |
| 6 | Errata C1 of the Kimi review | [`kimi/ERRATA_61-K-ADV-C1.md`](kimi/ERRATA_61-K-ADV-C1.md) | `2e99deee35960083e4a3bbf4b852cdbf5b75f41803e09b3248804de4377f366a` | Kimi (K-ADV), same instance | applies to item 5 (hash `ded8af59…`); the scientific target unchanged | verdict `PASS NO ESCOPO` maintained; two precisions of the report | 2026-11-29 18:18 UTC |
| 7 | Publication report (FITA 61-P) | [`publication/RELATORIO_61-P.md`](publication/RELATORIO_61-P.md) | `94514991e41dbef7cd208b8b45118b6fe37b5cf8cc1359e4d5365876b662a2be` | Fable 5.1, constructing/publishing instance | `bbff8508…` → `fea349be…` | n/a (record) | 2026-11-29 |
| 8 | Publication operational package (the two CI logs) | [`packages/STONE61P_evidence.zip`](packages/STONE61P_evidence.zip) | `2d5624fa490dd9dd858ca1871ffdbd67a63d0daa8d3c804b2b336330d4d0ed46` | Fable 5.1, constructing/publishing instance | runs 523 (checkout `4fe2f566…`, the provisional merge) and 524 (checkout `fea349be…`) | n/a (record) | 2026-11-29 |
| 9 | Construction report (FITA 61-L) | [`construction/RELATORIO_61-L.md`](construction/RELATORIO_61-L.md) | `03d6888ccbccc4e5749b9962d7dd4cf0320ae955d7b69ac3ac15339e4c0da77f` | Fable 5.1, constructing instance | `bbff8508…` (the candidate it delivered) | n/a (implementer's record, not an audit) | 2026-11-29 |
| 10 | Errata C1 of the construction report | [`construction/ERRATA_61-L-C1.md`](construction/ERRATA_61-L-C1.md) | `401f76faf8bd8e7eee77de1a55d94e9aa90cefb131f68bbec2ed613193b360ff` | Fable 5.1, constructing instance | applies to item 9, §1; the candidate unchanged | one sentence corrected (the local branch existed at the end of the construction; the remote ref did not) | 2026-11-29 |

The hashes of items 1–5 and 7–10 were supplied as references in the
consolidation tape's transport manifest (9/9) and match the files received;
the hash of item 6 is the one observed by the publishing instance on the
original received separately during the integration (9,175 bytes), as the
consolidation tape records — the hash communicated by the emitter was not
transcribed in the relay, so the chain available for item 6 is the
reception at the integration and this consolidation, not an independent
confirmation by the reviewer (see the precisions below). SHA-256 of every
file of this directory except the manifest itself:
[`SHA256SUMS.txt`](SHA256SUMS.txt) (relative paths; covers this README,
`PROVENANCE.tsv` and the ten materials: 12 entries; no self-inclusion).
Machine-readable provenance: [`PROVENANCE.tsv`](PROVENANCE.tsv) (12 columns,
10 materials).

## The QA1 package

`packages/QA1_61_evidence.zip` (55 entries: 51 files and 4 directories, the
root `QA1_61_evidence/` and its `tests/`, `tests/attempts/` and
`builder_tests_rerun/`; internal manifest `SHA256SUMS_61-QA1.txt`, 50
entries — every file of the package except the manifest itself). Contents:
the report, `PRELIMINARY_CONCLUSIONS_first_pass.md` (frozen at
2026-11-29T11:03:23Z, before the auditor opened the constructor's
second-pass material), the two matrices, `environment.txt` (the same
container as the Stone 60 audit; elan 4.2.4; Lean 4.15.0, Lake
5.0.0-1165156; a clone with the push URL disabled and a detached worktree at
the candidate `bbff8508…`, reconstructed from the bundle through a temporary
local ref; manifest SHA-256 `c376bbe9…1227` before the dependencies, before
and after the build; the `.lake/packages` dependencies copied from the Stone
60 worktree of that bench, originally materialized from the Mathlib
community cache, 9/9 revisions checked, not recompiled),
`custody_package.txt`, `git_reconstruction.txt`, `diff_reconstruido.patch`
(byte-identical to the constructor's diff), `remote_read.txt`,
`prebuild_artifacts.txt` (none), `build_full_clean.log` (SHA-256
`63b624ecc13917499cf4ead27479f1f4ac36fc637fee175f002a86f96042402d`; single
integral `lake build` with no prior `.lake/build`, 2026-11-29T10:46:40Z →
11:00:40Z, exit 0, 840 s, **122 modules built, 122 distinct names, 0
replayed**, dependencies 0 built / 0 replayed, 0 errors, 433 certificates all
standard, 153 of them printed across lines, 0 `sorryAx`), its `.result`,
instants and counts, the three manifest hashes (identical),
`deps_revisions.txt`, `baseline_authentication.txt`,
`compare_warning_blocks.py` and `warnings_block_comparison.txt` (the full
multi-line warning blocks against the Stone 60 baseline — the QA1 log of
Stone 60 inside `docs/audits/stone60/packages/QA1_60_evidence.zip`, SHA-256
`69302a21…8e38`, whose external and internal manifests the auditor validated
first: 114 blocks of `LatticeGauge/`, identical multiset, 113 distinct
file:line pairs, **0 in `ActivityProfileDampingOptimalQuotient`**),
`certs_full_build.tsv` (the 433 certificates by name), `hygiene.txt`,
`counts_readme_method.txt`, `tests/` (the `.lean` files R0–R5 and R5x with
their logs, and `attempts/` with the preserved first attempts of R2 and R4,
which failed by the auditor's own slips — three `example`s lacking
`noncomputable`), `builder_tests_rerun/` (the log of the constructor's
`T61L_api_tests.lean` re-executed on the auditor's bench, with the same
results), the second-pass comparison files and `final_preservation.txt`.
Logs are not duplicated outside the package. The QA1 declaration matrix
lists the 23 declarations of the module with lines and names equal to the
constructor's matrix, marks which lines the README regex matches (22; the
`noncomputable instance` left out) and which carry an in-file `#print
axioms` (22; the `abbrev` left out), and gives the certificate observed in
the auditor's rebuild and in its test R0 for each item. The log
`build_full_clean.log` of this package is the warning baseline used by the
publication (61-P) for the two CI logs.

Key results reported by the auditor (not re-executed here): 433/433
certificates in the clean build and **23/23** in the test R0 (the 22
declarations with a command plus the `abbrev` `ProfileClass`, the latter an
auditor's check that is not a command of the module), all equal to
`[propext, Classical.choice, Quot.sound]`, no `sorryAx`; the 23 of R0 are
the auditor's checks and are not added to the 436 outputs of the CI;
`#check` of the 23 signatures and `#print` of the four definitions; the
equivalence "equal classes ⟺ equal effective factors on every polymer ⟺
`dist = 0`" re-derived from Mathlib (`mk_eq_mk`, `Metric.inseparable_iff`)
and the Stone 59 `minCost_eq_zero_iff`, **without** the Stone 61 theorems
(R1a); an explicit pair in the same class with raw profiles distinct on every
polymer off `R`, where `η₀ : Polymer N` is a parameter used to distinguish the
functions and both sides are proved (with a polymer off `R` the profiles
differ; with no polymer at all the two functions coincide) (R1b); the
instance found by inference equal to the module's and to Mathlib's (`rfl`), a
lemma requiring `MetricSpace` applied, the triangle inequality and the
symmetry on the quotient (R2a/b); the distance of classes equal to the Stone
59 `minCost` by the auditor's own route through `dist_mk` (R2c); the
**invariance under a change of representatives in both arguments**, proved on
the cost of the representatives from the Stone 60 four-point bound alone
(R2d); "distinct ⟺ positive cost" with the auditor's own direction from
`dist_pos` (R2e); the evaluation on representatives and the equality with
`profileExpectation` with general `β`, `χ`, `f`, `s` in a file where `G` has
only `Group G` and `MeasurableSpace G`, the four omitted instances being
unavailable (R3a); the auditor's own descent (`SeparationQuotient.lift` plus
the Stone 60 identity) equal to `classFunctional` by `rfl`, and the
independence of the representative (R3b); **both bounds on classes
re-derived** from `surjective_mk`, `dist_mk` and the Stone 60 bounds on
representatives, without the Stone 61 capstones (R4a); the two constants in
`ℝ≥0` with their expanded forms, `LipschitzWith` for both,
`UniformContinuous` and `Continuous` re-obtained, and the six Q4 theorems of
the module applied (R4b); the two recoveries equal to the Stone 60 theorems
by `rfl` (a compatibility of types by proof irrelevance, not an independence
of derivations) and the auditor's own recovery of the compact bound (R4c);
`R = ∅`: every component has one class, constructed members `1/2` and `1`
with distinct raw profiles and the same value for general `β`, `χ`, `f`, `s`
(R5A), and the positive counter-example that equal classes do not give equal
raw profiles (R5A, "uso indevido"); **distinct classes** with a positive
lower bound directly on `dist`, `|c − c′|·e^{−n₀/2} ≤ dist`, and for `1/4`
and `3/4`, `(1/2)·e^{−n₀/2} ≤ dist` and different classes — with `η₀` and
the incidences "`η₀` touches `R`" and "`η₀` touches `r 0`" as **hypotheses**,
no lattice constructed (R5B); no isolated scalar value determines the class:
with `Cf = 0` the functional is constant on the quotient while the two
classes of R5B are distinct — equality of values under hypotheses, the
common value not computed (R5C); the controlled failure of inferring
`x.prof = y.prof` from `toClass x = toClass y`, exit 1 and exactly one type
mismatch, an elaboration failure and not a refutation, the refutation being
R5A (R5x). The auditor reports 0 warnings in its own tests. The tests
**T0–T4** belong to the constructor (delivered in `STONE61L_evidence.zip`,
re-executed by QA1 in its second pass, which does not change their
authorship; 4 certificates); the tests **R0–R5x** belong to QA1. The
geometric tests are parameterized by `typedTouchesSupport` hypotheses; no
concrete lattice instance is constructed.

The audit's second pass (§6 of the report) compares with the constructor's
material: the constructor's full log (`17d32cef…`) has the same 122/0, the
same set of names and lists and the same 114 blocks; the environment
difference (the constructor's dependencies compiled from source once, hence
1,332 replayed targets and 4,599 dependency warning blocks in its log; the
auditor's from the cache, 0 / 0) does not affect the project modules; the
constructor's test file re-executed gives identical output; the
constructor's declaration matrix matches name, kind and line for the 23
items; the constructor's tests do not exercise the invariance under a change
of representatives, the re-derivation of the bounds without the capstones or
the misuse case, which are in R2, R4 and R5 — a limit of the constructor's
tests, not a defect of the candidate. The audit records **one documentary
imprecision in the constructor's report** (see item 10 below). No errata was
issued by the auditing instance, and none is attributed to it.

## Reading the construction report together with its errata C1

`construction/RELATORIO_61-L.md` and `construction/ERRATA_61-L-C1.md` are the
**constructor's** report and the constructor's correction of its own §1; they
are preserved as the implementer's record, cited by the audit and the
review, and are **not** an independent reproduction. The QA1 (§6 of its
report) found that the §1 sentence "no `stone61` ref (local or remote) before
or after" does not hold for the local branch: `git/refs_after.txt` of the
constructor's own package lists `refs/heads/stone61` at `bbff8508…`, as does
§5 of the same report. The errata, issued by the constructor after the
coordination relayed the finding, gives the correct wording: the **remote**
ref `stone61` was absent before and after the construction; at the end, the
**local** branch `refs/heads/stone61` existed at
`bbff85082a694d9ca136b488e6d1a6973002c1bf`, and the remote ref appeared only at
the integration (61-P). Where it corrects, the errata prevails. Nothing
concerns the candidate, the proofs or the gates. The two errata of this
dossier have different authors and different objects: this one is the
constructor's, on its own report; the one under `kimi/` is the reviewer's,
on its own review.

## Reading the Kimi review together with its errata C1

`kimi/RELATORIO_61-K-ADV.md` and `kimi/ERRATA_61-K-ADV-C1.md` are **two
documents of one review** and are to be read together; both are preserved
exactly as received, and no merged or silently corrected version is
produced. **The errata prevails over the report on its two points.** The
reviewer identifies itself as "Kimi (K-ADV)"; prior exposure is declared and
the review is not blind.

The review records: its custody work — the transport package
`PEDRA61_PARA_KIMI.zip` (2,422,248 bytes, SHA-256 `510435aa…`, manifest
17/17), the base pack indexed and the parent's root tree `013189b8…`
confirmed, `git bundle verify` passed, the candidate fetched from the bundle
with its parent, root tree `732c5d47…`, `Phase3/` `f7e04518…` and
`Phase3/LatticeGauge/` `0470c487…`, the commit object read (author and
committer `Claude <noreply@anthropic.com>`, timestamp 2026-11-29T10:10:20Z,
SSH signature present and not verified), the blob of the module and the three
trees recomputed in Python and cross-checked against `git rev-parse` (four of
four, the lesson of its Stone 60 errata C2), the diff regenerated and
byte-identical to the one received, the sources of Stones 56, 59 and 60
byte-identical to the parent's, the toolchain and manifest pins, and the
public remote (`HEAD` = `main` = `Zenodo-v60` = `3c91be1c…`; the candidate
not on the remote, normal for a local candidate); then the first pass — the
module in full (335 lines, 23 declarations, 22 commands, no forbidden
construction) with the reviewer's own re-derivation of the axes Q1–Q5: the
chain of biconditionals of `toClass_eq_iff`, verified in both directions,
with a witness polymer for raw profiles differing only off `R`; the metric
with the distance of classes definitionally the Stone 59 cost, the invariance
under a change of representatives through the Stone 60 four-point bound, the
impossibility of distinct classes at zero distance; the descent with its
hypothesis-free definition and the exact `omit`s; the recovery of the two
bounds through surjectivity, evaluation and exact coercions, with the
constants unchanged; the counter-example `f ≡ 0` to the undue converse "equal
value ⟹ equal class"; the comparison of the header with the statements; the
implicit hypotheses (all declared) and the degenerate cases; and seven
adversarial attempts, none successful. It records what the reviewer did
**not** do: **no Lean execution** (no toolchain in its environment; the
compilation claims of the commit message are the constructor's), the
feasibility and test files and the QA1 not consulted (excluded by its tape),
the SSH signature not verified. Verdict `PASS NO ESCOPO`; no correction
proposed to the candidate.

**The errata C1** (2026-11-29, 18:18 UTC, by the same instance, prompted by
the coordination's observations, as the errata itself states — not findings
of the first pass) corrects two points of the **report** and keeps the
verdict:

1. **§4: the empty family gives at most one class.** With `m = 0`, reach
   forces equal effective factors on every polymer, so all members of the
   component have the same class — **at most one**, not "one point".
   "Exactly one" needs an inhabited component, which does not follow from
   any hypothesis: a reference worth `2` on a polymer touching `R` (an
   explicit witness, built as in its Stone 60 errata C1) gives an empty
   component and zero classes; with `R = ∅` all effective factors are `1`,
   the zero profile is a member of the component of any reference, and
   there is exactly one class. The two cases are kept apart.
2. **§3.3 and §5.5: the `f ≡ 0` counter-example with explicit geometry and
   separated claims.** A link `ℓ`, an admissible plaquette through it, the
   singleton polymer `η₀`; `m = 1`, `R = r 0 = {ℓ}`, `n 0 = 0`, profiles `0`
   and `1`: every effective change is reached by the family (the `if` of
   `touchFactor {ℓ}` fires only on polymers touching `r 0`), the same `η₀`
   witnesses the difference of the factors in `R`, so the classes are
   distinct; the separation at scale zero is trivially satisfied. Two claims
   are separated: **equal values** by the Lipschitz bound with constant zero
   (`Cf = 0`), which already refutes the universal implication; **the value
   zero** by the marked numerator (`markedRawFamilyWeight` with `f ≡ 0`
   vanishes, so `profileExpectation` is zero for every profile), read in the
   sources. The example refutes the universal implication; it does not
   assert that every functional fails to be injective, and the module's
   "Limits" section is an absence of claim, not an impossibility theorem.

The errata also records the modality of its sources: the project sources
were read directly in the parent's checkout; the Mathlib lemmas used by the
module were checked in their uses inside the module and not in Mathlib's own
files, which the reviewer's package did not include — one more reason the
limitation L1 (no Lean execution) remains part of the verdict.

## Publication and the coordination's precisions C61-P1 to C61-P4

`publication/RELATORIO_61-P.md` and `packages/STONE61P_evidence.zip` are
preserved exactly as received from the publishing instance. The package (30
entries: 25 files and 5 directories, the root `STONE61P_evidence/` and its
`ci/`, `evidence/`, `inputs/` and `tools/`; internal manifest
`SHA256SUMS_61P.txt`, 24 entries — every file except the manifest itself)
contains the two job logs as obtained through the GitHub tool (the texts
extracted from the tool's JSON, `run523_job141446609559.log`, SHA-256
`2730265859302038575d82468c065e5eb0600b4d3e9073d4b7665f59ecae8a02`, and
`run524_job141451352533.log`, SHA-256
`74ca3c301b6d2dae6fc663c90fa5a24450cbbf120db4491de955172d530a4fa6`; their
versions with the timestamps removed), the analyses of both runs, the
certificate maps and name lists of both runs, the extracts of the provisional
and definitive merge objects, the diff base → candidate, the remote listings
frozen before the push, after the push and after the merge, the reception
record of Kimi's errata, the transport manifest of the integration tape, the
QA1 baseline log under `inputs/` and the three reading scripts. The report
records the custody of the materials, the Etapa Zero checks (the remote at
the base, no `stone61` ref, no open pull request, `main` protected; the
rulesets not readable with the tools of that session, the required check
observed through the pull-request state), the push of the candidate, PR #48,
run 523 (id 46294922102, job 141446609559; effective checkout `4fe2f566…`,
the provisional merge, fetched through `refs/pull/48/merge` and verified
locally: parents base + candidate, tree equal to the candidate's), the merge
`fea349be…` with the expected head locked (parents base + candidate, trees
equal to the candidate's, the diff candidate → merge empty, all other refs
preserved), run 524 (id 46296430203, job 141451352533; effective checkout
`fea349be…`), and the inspection of both logs (122/0, manifest confirmed
twice, nine revisions, 114 warning blocks equal to the QA1 baseline and 0 in
the new module, 436 outputs for 434 names, 154 multi-line lists, 22 of the
module, no `sorryAx`, the three outputs of the separate step identified, the
certificate and warning maps of the two runs identical). The direct download
host of the job logs was denied by the session's network policy; the logs
were obtained through the GitHub tool and are the texts preserved in the
package; the coordination later read the same runs through GitHub and found
the content equal to the originals up to one terminal line feed in the
consulted return.

Four precisions, **by the coordination (consolidation tape of 2026-11-29)**,
on the publication report — not errata by the publishing instance, the QA1
or Kimi — are recorded here and are to be read with the report:

- **C61-P1 — refs between the frozen listings.** Between the complete remote
  listing before the push and the one after the merge, `HEAD` and
  `refs/heads/main` advanced and **two** refs appeared, `refs/heads/stone61`
  and `refs/pull/48/head`; the report's sentence on "all other refs
  preserved" refers to those two changes, and the intermediate listing
  consulted only the branch `stone61`.
- **C61-P2 — the two paths of the diff.** The only **new** path is the
  module; the other path with a diff is `Phase3/lakefile.toml` (+1/−1).
- **C61-P3 — extracts, not objects.** The records of the merge objects in the
  package (`provisional_merge_object_run523.txt`, `merge_commit_object.txt`)
  are **extracts** (tree and parents; for the definitive merge also the
  author, committer and signature header), not complete raw Git objects; a
  conference of the complete object must use Git on the repository.
- **C61-P4 — the `module 50` label.** The field `module 50` in
  `run523_analysis.txt` and `run524_analysis.txt` is a count by the
  namespace filter of **Stone 60** (`ActivityProfileOptimalGeometry`) kept in
  the analysis script; the count in the namespace of **Stone 61**
  (`ActivityProfileOptimalQuotient`) is **22** in both logs, as the
  certificate maps of the package show. These are precisions of the
  operational record; they alter neither the code nor the verdict.

One more record of the chain of custody of item 6: the integration tape
foresaw a hash communicated by the emitter for Kimi's errata; that separate
value was not transcribed in the relay. The chain available is the reception
at the integration (9,175 bytes, SHA-256 `2e99deee…366a`, recorded in
`evidence/kimi_errata_reception.txt` of the publication package — a
**receipt**, not the errata), the identity of the file received for this
consolidation with that reception, and the consistency of the errata's own
citation of the report's hash. This is not an independent confirmation by
the reviewer.

## Records for the consolidation

- **No documentary record on the module**: neither the QA1 nor the review
  found an imprecision in the candidate or in its docstrings; no reviewer
  requested any change to the candidate, and no code was changed after the
  audits.
- **Two errata with different authors and objects** — the constructor's
  C1 (one sentence of its own report on the `stone61` refs) and Kimi's C1
  (two documentary precisions of its own review). The originals are not
  edited; the corrections are not defects of the code and not additional
  audits; Kimi's errata was prompted by the coordination's observations and
  is not attributed to discoveries of its first pass.
- **CI count 436/434.** The runs 523 and 524 emit 436 axiom lists (433 of
  the build + 3 of the workflow step), all standard, for 434 distinct names:
  two workflow outputs repeat names of the build (multiplicity 2) and the
  third, `LatticeGauge.logPartition_eq_tsum_unrooted`, adds a name absent
  from the build's list (not a new theorem); 154 of the 436 lists are printed
  across lines in those runs (153 of the 433 in the QA1 clean build and in
  the constructor's); the parsing recomposes each list up to its closing
  bracket and checks names and multiplicities, not only the total. The 22
  commands of the module are included. The 23 certificates of R0 and those
  of the auditor's other tests are the auditor's own and are not added to
  the 436; the 4 certificates of the constructor's test file are the
  constructor's own and are not added either.
- **Three counts of the new module.** 23 real declarations (19 theorems, 1
  `abbrev`, 1 `def`, 1 `noncomputable def`, 1 `noncomputable instance`);
  **22** lines recognized by the README's textual regex (it matches `abbrev`
  and does not match `noncomputable instance`); **22** in-file `#print
  axioms` commands (the `abbrev` has none). The README method counts 1,949
  declaration lines at `fea349be…` (1,927 + 22) and 433 commands (411 + 22);
  the method is not changed.
- **Reporting precision on dependencies.** "122 built / 0 replayed" refers
  to the project modules in the clean builds of the constructor and of QA1
  and in the CI. The constructor's bench reuses the pinned dependencies
  compiled from source once as a preparation of that bench (the cache
  servers being denied by the session's network policy), so its clean
  rebuild records them as 0 built / 1,332 replayed with 4,599 dependency
  warning blocks replayed from that preparation, separate from the 114
  project blocks; the QA1 log records 0 / 0 with no dependency diagnostics
  (a reuse of the cache); on the CI runner (runs 523–524) the nine `Built`
  targets outside `LatticeGauge` are the Mathlib cache tool — four Lean
  modules, their four C objects and the executable `cache` — not nine
  rebuilt packages; the nine package revisions are verified against the
  manifest in a separate step, and the remaining dependency artifacts are
  obtained from the cache.
- **Commit identity.** The candidate `bbff8508…` carries the identity
  configured in the publishing environment (`Claude <noreply@anthropic.com>`,
  SSH signature header present, trailers `Co-Authored-By: Claude Fable 5.1`
  and `Claude-Session`), accepted by the precedent of Stones 52–60; the QA1,
  the review, the publication and this consolidation record the signature as
  present, not as independently authenticated; identity and signature were
  not redone. The merge `fea349be…` was created by GitHub.

## What was verified in this consolidation, and what is reported

Verified in this repository at consolidation time (documentary, read-only):
the SHA-256 of the ten materials against the transport manifest of the
consolidation tape (9/9) and, for Kimi's errata, against the reception of the
integration (9,175 bytes, `2e99deee…366a`), the file being byte-identical to
the one then received; the internal manifests of the QA1 package (50
entries, all verified; 55 entries, 51 files and 4 directories; CRC without
errors) and of the publication package (24 entries, all verified; 30 entries,
25 files and 5 directories); the byte-identity of the standalone QA1 report
and of the two matrices with their copies inside the package; the baseline
`build_full_clean.log` of the QA1 package (`63b624ec…402d`); the
correspondence between the candidate commit, the pull request, the merge
commit and the CI runs of `main` (PR #48; runs 523 and 524, the latter read
as `success` through the GitHub API at consolidation time; parents, root
tree and `Phase3/` tree of `fea349be…`; the diff candidate → merge empty and
base → merge limited to the two paths); the Version 60 Release read through
the GitHub API (tag `Zenodo-v60` → `3c91be1c…`, `draft = false`, published
2026-11-23T13:57:16Z, four assets with the sizes and digests of the
packaging delivery); the absence of any `zenodo-v61` tag or Release; the
identity of the `Phase3/` tree of this documentary commit with that of
`fea349be…` (`f7e04518…`); and the historical manifests of
`docs/audits/stone52/` to `stone60/` (20, 9, 8, 9, 9, 12, 9, 14 and 12
entries, all verified, no self-inclusion). The Zenodo records of Version 60
and of the Version 61 reservation were not consulted from the consolidating
session; the published state of Version 60 is recorded as confirmed by the
coordinator and as stated in the Release body, and the Version 61 DOI as a
reservation communicated by the coordinator from a draft capture showing
zero files.

Reported by the auditor, the reviewer, the constructor and the publisher and
**not** re-executed here: the builds, the `#print axioms` runs, the tests and
the mathematical readings; no Lean was executed in this consolidation.
Internal manifest integrity is not by itself proof of authorship or of the
execution of those builds; the primary machine evidence for the integrated
code is the CI history of `main` (runs 523 and 524, see `RESULTS.md`).
