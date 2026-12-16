# Stone 63 — independent evidence: QA1 reproduction, the Kimi adversarial review with its errata, the construction report with its feasibility addendum and errata, and the publication record with its errata

This directory preserves, byte for byte, the evidence produced around the
Stone 63 candidate `50dec45890f977c4d75d85f750292b76a330d63c` (see
[`docs/stone63/RESULTS.md`](../../stone63/RESULTS.md)), integrated on `main`
at `45951349df8d6e239084e5d4dc4dae240a1c4d8f` (PR #53): the audit evidence
package of the QA1 reproduction with its report and its two matrices, the
adversarial review by Kimi together with its errata C1, the construction
report of the constructing instance together with the addendum C1 to its
feasibility report and its errata C1, and the publication report of the
constructing/publishing instance with its operational package (the two CI
logs) and its errata C1. It follows the organization of
[`docs/audits/stone62/`](../stone62/README.md), with three differences: the
auditor issued no addendum (its four documentary findings were taken up by
the constructor's errata); the constructor's record carries, instead of a
recovery addendum, the addendum to its **feasibility** report (gate 63-A,
whose report and package are not in the tree) and one errata covering both
the construction report and that addendum; and the publication record
carries an errata of its own, issued in this consolidation, on the coverage
of its package's internal manifest. No complementary execution on a third
platform was received for this stone, and Gemini did not participate. The
QA1 package is the primary record of the audit; its report and matrices are
extracted here only for reading convenience and are byte-identical to the
copies inside the package. Nothing in this directory is a Lean module: the
packages contain disposable test files, build and CI logs, maps and
matrices, and none of it enters the `LatticeGauge` library, the
`lakefile.toml` globs or the CI build.

The reports are in Portuguese, as written by their authors (the QA1
matrices are in English or mixed); they are not translated, normalized or
edited. The constructor's packages (`STONE63L_evidence.zip`, 1,004,697
bytes, SHA-256
`a9bff54e626668c88b04cf6a64a53c344d9b317fadf3a9f94aff5bfed437f966`,
internal manifest 66/66, with its bundle `stone63_candidate.bundle`, 30,592
bytes, SHA-256
`d1f7e56fd2846eb1dd627b621779bde8616eb95f31de665b5d9f7106478a5fd7`, its diff
`stone63_candidate.diff`, 125,863 bytes, SHA-256
`33d876e1bb0b2a1e7e6fb8c5fd8dfb992b038d23f6e886208dd03c6f4885eb7b`, the
matrices, the logs, the sources of the first slice and of the final modules
and the tests `T63L_api_tests.lean`; the feasibility report
`RELATORIO_63-A-VIABILIDADE.md`, 11,058 bytes, SHA-256
`5fd11205c2e4cd4f592b0a06156604b21b3b8f85ec7c91a91f34019b2fc0d792`, with
its package `STONE63A_evidence.zip`, 193,029 bytes, SHA-256
`6c66c182f2a53d548bfd6a65a09f633371784d59cf7cdbecdaf8ccef1690570d`,
internal manifest 33/33, and the earlier local essays on a "common window"
and a "growing window" between two volumes, on the Version 61 base, from
which the first three modules were promoted) are **not** part of this
collection: they are the implementer's material; the audit, the review and
the publication cite them by hash. The transport packages prepared by the
coordination for the reviewer, the auditor, the publishing instance and this
consolidation, the coordination's control scripts and reference files, the
screenshots and the private interface identifiers are not public documents
and are not in the tree.

## Who did what, and how independent it is

| Role | Who | Instance / family | Method | Independence |
|---|---|---|---|---|
| Scientific architecture and review | GPT Astra / Can (AI model) | different model family from the constructor | tapes (the "common window" and "growing window" essays on Version 61, 2026-12-10 to 2026-12-14; feasibility 63-A, its addendum 63-A-C1, construction 63-L, its errata 63-L-C1, integration 63-P, its errata 63-P-C1 and this consolidation 63-DOC-P); reading of the modules, the reports, the packages and the logs; conference of Git objects and publication metadata; the observations that prompted the reviewer's errata and the constructor's errata; the comparator and reference files used by the publication and by this consolidation; no Lean build of its own | architect; not an auditor |
| Construction and publication | Claude Fable 5.1 (AI model) in Claude Code | one instance (one session) with an executable Lean bench | the "common window" and "growing window" essays (2026-12-10 to 2026-12-14, on Version 61), the feasibility tests of gate 63-A (2026-12-15, on Version 62, with the control C0 re-verifying the essays' body), the addendum 63-A-C1 (2026-12-15), the Lean implementation of the five modules, local commit and bundle with the constructor's API tests and a clean rebuild of the 130 modules (gate 63-L, 2026-12-15), one errata to its own report and addendum after the audit (63-L-C1, 2026-12-15), then, after the QA1 and the reading with its errata, push, pull request, merge and CI follow-up (63-P, 2026-12-15), one errata to the publication report (63-P-C1, 2026-12-15) and this consolidation, in the same instance | the constructor; its construction and publication reports are the implementer's records, not audits |
| QA1 reproduction | Claude (AI model), separate auditing instance, session model id `claude-fable-5-2` as the report declares (the same session that issued the Stone 60, 61 and 62 audits) | **distinct instance and bench; same model family as the constructor** | reproduction by execution (the commit reconstructed from the bundle on the bench of the previous audits; dependencies copied from its Stone 62 worktree, originally from the Mathlib community cache at the nine manifest revisions, 9/9 checked, no `lake update`, not recompiled; no project artifact before the build; 130 modules built, 0 replayed, exit 0, 709 s; own `#print axioms` and `#check` of the 169 declarations (T0); own tests T1–T6 written before the second pass and T7–T8 in it; the constructor's tests re-executed); preliminary conclusions recorded before opening the constructor's second-pass material; no addendum | **not blind** (prior exposure to the earlier stones declared; the tape, the custody files, the five modules and the commit message read beforehand, with the constructor's reference numbers); not a different model family; not human review |
| Adversarial review and errata | Kimi (K-ADV), as the documents identify the reviewer | **different model family** from the constructor, the QA instance and the architect | review by reading and mathematical analysis of the five modules in full and of the interfaces consumed, read in the frozen sources of the parent, with own custody checks (the transport manifest; the base pack and the bundle reconstructed offline; the blobs and the trees recomputed and cross-checked against `git rev-parse`; the diff byte-identical; `fsck` clean); six axes of its tape, the passage to the limit as the special target; **no Lean execution**; one errata by the same instance, prompted by the coordination's tape, accepting six corrections of its own report | **not blind** (the tape disclosed the target; the reviewer took part in the Stone 58–62 reviews); reading only; the SSH signature not verified; did not consult the QA1 or the constructor's tests and logs (excluded by its tape) |
| Human coordination | Jucelha Carvalho | — | coordination, custody of credentials, relay of the materials, publication decisions, the manual publication of Version 62 (GitHub Release `zenodo-v62`, 2026-12-15); in this round, the conference of the packages, the reports and the logs together with the architect, and the observations that prompted the reviewer's errata and the constructor's errata | human coordination is not specialized human mathematical review of the proofs, which is not documented at this stage |

Claude Code is the execution environment; Claude Fable 5.1 is the model of
the constructing instance, and `claude-fable-5-2` is the session model id the
auditing instance declares for itself. No Lean execution is attributed to GPT
Astra / Can, to Kimi or to the coordination. The historical credits of "Kimi
3", "Kimi K3" and "Kimi (Moonshot AI)" are preserved as written; the Stone
60 to 63 documents identify the reviewer as "Kimi (K-ADV)" and no build or
version is inferred. The signature embedded in the candidate commit was
observed by the auditor and by the reviewer; neither authenticated it.

## Index

| # | Document | Path | SHA-256 | Producer | SHA examined | Literal verdict | Date |
|---|---|---|---|---|---|---|---|
| 1 | QA1 evidence package | [`packages/QA1_63_evidence.zip`](packages/QA1_63_evidence.zip) | `0c46d7c1f5abc8c50d1cdc9734b11db41c7242a3e6470e84192b6af5b0afe06d` | Claude (`claude-fable-5-2`), QA instance | `50dec458…` (candidate, reconstructed from the bundle; published as [PR #53](https://github.com/consensusframework/yang-mills-mass-gap/pull/53), merge `45951349…`) | `PASS NO ESCOPO` | 2026-12-15 (clean build 17:03–17:15 UTC) |
| 2 | QA1 report (extracted) | [`reports/RELATORIO_63-QA1.md`](reports/RELATORIO_63-QA1.md) | `b5cbc51c2a7aff106ae497126a16582b9df468bdfca2b8eb5e34dd0a46b47dc6` | Claude (`claude-fable-5-2`), QA instance | `50dec458…` | `PASS NO ESCOPO` (custody, execution, mathematics PASS; documentation PASS with four imprecisions in the constructor's materials, D-1 to D-4) | 2026-12-15 |
| 3 | QA1 declaration matrix (extracted) | [`reports/63_QA1_DECLARATION_MATRIX.tsv`](reports/63_QA1_DECLARATION_MATRIX.tsv) | `5e74c89070131b2568f1b3ed2acccb21233ebdf6c94953d8ef8cdb6ff73ed5d9` | Claude (`claude-fable-5-2`), QA instance | `50dec458…` | 169 items (126 `theorem`, 23 `def`, 13 `noncomputable def`, 7 `abbrev`); README-regex match and in-file command per item; certificates of the rebuild and of T0 | 2026-12-15 |
| 4 | QA1 test matrix (extracted) | [`reports/63_QA1_TEST_MATRIX.tsv`](reports/63_QA1_TEST_MATRIX.tsv) | `452139f62f803c69429d7ff1cc739a82e165e79c9838da2b84191075d6036d51` | Claude (`claude-fable-5-2`), QA instance | `50dec458…` | T0–T8 positive; the constructor's `T63L_api_tests.lean` re-executed with identical output | 2026-12-15 |
| 5 | Adversarial review (Kimi) | [`kimi/RELATORIO_63-K-ADV.md`](kimi/RELATORIO_63-K-ADV.md) | `d840ed23bc1ce847143667ecb825accb44512447e8b6b885fdb1c413ae278f96` | Kimi (K-ADV) | `50dec458…` (candidate, from the bundle) and `57893cf2…` (base, from the pack) | `PASS NO ESCOPO` (six axes PASS) | 2026-12-16 (time stamps in UTC+8, as declared) |
| 6 | Errata C1 of the Kimi review | [`kimi/ERRATA_63-K-ADV-C1.md`](kimi/ERRATA_63-K-ADV-C1.md) | `b2318eef440bb80c70e291fad27cead00a339d86c9d733a16613907214257b1b` | Kimi (K-ADV), same instance | applies to item 5 (hash `d840ed23…`); the candidate unchanged | verdict `PASS NO ESCOPO` maintained; six points of the report corrected (two factually wrong, four imprecise, by the errata's own count) | 2026-12-16 (UTC+8) |
| 7 | Publication report (FITA 63-P) | [`publication/RELATORIO_63-P.md`](publication/RELATORIO_63-P.md) | `810456a4755fbb0aef510d1f44383b86c3f5a5838ef04e30a660f8895aced127` | Fable 5.1, constructing/publishing instance | `50dec458…` → `45951349…` | n/a (record) | 2026-12-15 |
| 8 | Publication operational package (the two CI logs) | [`packages/STONE63P_evidence.zip`](packages/STONE63P_evidence.zip) | `e7cf23010bc528adaee66996f8439ed86011350d5b5ba11bc86a6140c6a0f0f3` | Fable 5.1, constructing/publishing instance | runs 533 (checkout `cbd767e6…`, the provisional merge) and 534 (checkout `45951349…`) | n/a (record) | 2026-12-15 |
| 9 | Errata C1 of the publication report | [`publication/ERRATA_63-P-C1.md`](publication/ERRATA_63-P-C1.md) | `c31483df941726d52d073110af0eb2b32e1c1cd3a541bc5d9f75d672aee02832` | Fable 5.1, constructing/publishing instance | applies to item 7 and describes item 8 | n/a (correction of a record: the package has 40 files and 12 directories, its manifest covers 38 of the 39 other files, the nested copy of the transport manifest being unlisted) | 2026-12-15 (UTC) |
| 10 | Construction report (FITA 63-L) | [`construction/RELATORIO_63-L.md`](construction/RELATORIO_63-L.md) | `80c56ba403a6d2b21ec59bf4bc24fe1dc11e0ed98adfe614c6612303b9a12a84` | Fable 5.1, constructing instance | `50dec458…` (the candidate it delivered) | n/a (implementer's record, not an audit) | 2026-12-15 |
| 11 | Addendum C1 to the feasibility report (gate 63-A) | [`construction/ADENDO_63-A-C1.md`](construction/ADENDO_63-A-C1.md) | `9d55b76ab5e0214d491a53711a1b7c544c43203e4bae15d9dc79ef687708fd80` | Fable 5.1, constructing instance | `57893cf2…` (the base of the feasibility essay) | n/a (record: five precisions to the feasibility report, the control completed 67/67 in a new execution) | 2026-12-15 |
| 12 | Errata C1 of the construction report and of the feasibility addendum | [`construction/ERRATA_63-L-C1.md`](construction/ERRATA_63-L-C1.md) | `b83ac45bc74480069d836584db6e5d8837a7b1b0f2219796311eca55e64260e9` | Fable 5.1, constructing instance | applies to items 10 and 11; the candidate unchanged | four documentary corrections taken up from the QA1's D-1 to D-4 | 2026-12-15 (UTC) |

The hashes of items 1–8 and 10–12 were supplied as references in the
consolidation tape's custody table (`CUSTODIA.tsv`, 11 entries) and in its
transport manifest (20/20), and match the files received and copied here;
the hashes of items 6 and 12 are the ones measured by the coordination on
reception of the two errata, as the tape states, and are not independent
attestations by their emitters; item 9 was issued in this consolidation and
its hash was computed by the constructor. SHA-256 of every file of this
directory except the manifest itself: [`SHA256SUMS.txt`](SHA256SUMS.txt)
(relative paths; covers this README, `PROVENANCE.tsv` and the twelve
materials: 14 entries; no self-inclusion). Machine-readable provenance:
[`PROVENANCE.tsv`](PROVENANCE.tsv) (12 columns, 12 materials).

## The QA1 package

`packages/QA1_63_evidence.zip` (68 entries: 64 files and 4 directories, the
root `QA1_63_evidence/` and its `tests/`, `tests/attempts/` and
`builder_tests_rerun/`; internal manifest `SHA256SUMS_63-QA1.txt`, 63
entries — every file of the package except the manifest itself). Contents:
the report, `PRELIMINARY_CONCLUSIONS_first_pass.md` (frozen at
2026-12-15T17:20:01Z, before the auditor opened the constructor's
second-pass material), the two matrices, `environment.txt` (the container of
the Stone 60–62 audits; Lean 4.15.0, Lake 5.0.0; a clone with the push URL
disabled and a detached worktree at the candidate `50dec458…`, reconstructed
from the bundle over the exact parent; manifest SHA-256 `c376bbe9…1227`
before the dependencies, before and after the build; the `.lake/packages`
dependencies copied from the Stone 62 worktree of that bench, originally
materialized from the Mathlib community cache, 9/9 revisions checked, not
recompiled), `custody_package.txt`, `git_reconstruction.txt`,
`diff_reconstruido.patch` (byte-identical to the constructor's diff),
`prebuild_artifacts.txt` (none), `build_full_clean.log` (SHA-256
`41423b64f9341b76142233ad2a59e661adf2e29aa7922c8d9638ce478e7b9a4e`; single
integral `lake build` with no prior `.lake/build`, 2026-12-15T17:03:28Z →
17:15:17Z, exit 0, 709 s, **130 modules built, 130 distinct names, 0
replayed**, dependencies 0 built / 0 replayed, 0 errors, 678 certificates
audited by name and origin — 169 of the five modules, each exactly once from
the module that declares it, 64 + 30 + 16 + 49 + 10 — 171 of them printed
across lines, 3 with apostrophes, 6 with non-ASCII characters, 10 without
axioms, 0 `sorryAx`; the 509 inherited outputs with the same name → axiom-set
map as the Stone 62 QA1 baseline), its `.result`, instants and counts, the
three manifest hashes (identical), `deps_revisions.txt`,
`baseline_authentication.txt` (the Stone 62 audit directory and its package
validated first), `compare_warning_blocks.py` and
`warnings_block_comparison.txt` (the full multi-line warning blocks against
the Stone 62 baseline — the QA1 log of Stone 62 inside
`docs/audits/stone62/packages/QA1_62_evidence.zip`: 114 blocks of
`LatticeGauge/`, identical multiset, 113 distinct file:line pairs, **0 in
the five new modules**, dependency blocks separated), `certs_full_build.tsv`
(the 678 certificates by name, with the format of each output),
`builder_certs_recomputed.tsv`, `hygiene.txt`, `counts_readme_method.txt`,
`decl_inventory.tsv`, `tests/` (the `.lean` files T0–T8 with their logs, and
`attempts/` with the preserved attempts of `t1_window`, which needed five
executions: a concrete test with a numeric literal exhausted the elaborator's
recursion and was rewritten in general form without changing any bound),
`builder_tests_rerun/` (the log of the constructor's `T63L_api_tests.lean`
re-executed on the auditor's bench, with Lean output identical to the
constructor's log), the second-pass comparison files (`second_pass_*.txt`)
and `final_preservation.txt`. Logs are not duplicated outside the package.
The QA1 declaration matrix lists the 169 declarations of the five modules
with lines and names equal to the constructor's matrix, marks that every
line is matched by the README regex and carries an in-file `#print axioms`
(in this stone the three counts coincide: 169 declarations, 169 regex
lines, 169 commands), and gives the certificate observed in the auditor's
rebuild and in its test T0 for each item. The log `build_full_clean.log` of
this package is the warning and certificate baseline used by the
publication (63-P) and by the coordination's comparator for the two CI logs.

Key results reported by the auditor (not re-executed here): 678/678
certificates in the clean build and **169/169** in the test T0 (own
`#print axioms` and `#check @` of every declaration of the five modules),
every list a subset of `[propext, Classical.choice, Quot.sound]`, no
`sorryAx`; the six points of its tape re-obtained by its own tests, by
re-derivation, instantiation or reading: **T1 (window)** — the transport
identity instantiated and re-derived, the role of `Good` at the seam, the
window of links; **T2 (geometry)** — the depth potential across the seam
with `B + 2 = L` (`L = 7`, `B = 5`: depth `0` at `L − 1` and `1` at `0`),
and its failure when the box exceeds the torus (`L = 3`, `B = 4`); **T3
(observable)** — what is measured is the Version 62 truncated correlation of
the pair, both faces on the same configuration, `c = p − u²`; **T4
(quantifiers)** — the order of the quantifiers in the comparison, the uniform
range and the limit; **T5 (limit)** — the Cauchy argument re-derived on the
whole sequence of sides `n + 1`, existence and uniqueness of the limit, the
finite-volume error with the second volume sent to the limit, the decay
inherited on the tail `n + 1 ≥ 2k`, all without the capstones; **T6
(quantitative control)** — new consequences written by the auditor:
`T6_KE14` (`K·E(14) < 1/100`), `T6_uniform` (for every `ε > 0` a threshold
`M₀` independent of `k` such that `|c_M(k) − c∞(k)| < ε` for all `M ≥ M₀`
and `1 ≤ k ≤ ⌊M/2⌋`), `T6_M59` (for **every** `M ≥ 59`, with `R = 14`, the
absolute error `|c_M(k) − c∞(k)| < 1/100` on the same range) and
`T6_M59_two` (the same bound directly between two finite volumes `M ≤ N`,
both `≥ 59`); **T7** (a private experiment of the second pass on which
binder of the pre-`omit` statement of `agree_iff` carried `Classical.choice`)
and **T8** (a private copy of the constructor's test file extended with the
seven items that have no individual command there). The auditor reports
0 warnings in its own tests. The tests **T1–T8 and the 194 `#check`** of
`T63L_api_tests.lean` belong to the constructor (delivered in
`STONE63L_evidence.zip`, re-executed by QA1 in its second pass, which does
not change their authorship; 18 individual certificates); the tests
**T0–T8 of the package** belong to QA1 (the same letters name different
files; the matrices keep them apart). The quantitative controls of the
auditor extend the constructor's external controls (the ε-threshold on the
window and the single case `M = 59`, `1 ≤ k ≤ 29`) to every `M ≥ 59`; they
are external tests on the published API of the candidate, not theorems of
the repository.

The audit's second pass (§5 of the report) compares with the constructor's
material: the constructor's clean-build log has the same 130/0 and 678
outputs, the name → axiom-set map identical to the auditor's, the 509
inherited equal to the baseline and the 114 blocks equal (the environment
difference — 1,332 dependency targets replayed on the constructor's bench,
which compiled the dependencies from source once; 0 on the auditor's, from
the cache — does not affect the project modules); the constructor's test
file re-executed gives identical Lean output; the coordination's map of 678
names agrees with the auditor's rebuild on every row; the change of the
axiom set of `agree_iff` from the full triple to `[propext, Quot.sound]`
between the constructor's first directed build and the final one is real and
coincides textually with the `omit` line, the auditor's private experiment
(T7) locating the binder responsible. The audit records **four documentary
imprecisions in the constructor's materials** (D-1: the derived files of
the construction package subcount 675/506 by a reader that stopped at the
first apostrophe, the raw log having 678/509; D-2: the constructor's warning
comparison is of sorted headers, not of full blocks, with the same result;
D-3: the feasibility addendum attributes to attempt 2 what entered in
attempt 3; D-4: the construction report's "18 theorems" for a test file of
23 theorems and 2 definitions with 18 individual commands) and three
observations that are not defects (O-1: the condition `R + k ≤ B` versus
the cast hypotheses `R + k < M` and `R + k + 1 < M`, all consistent; O-2:
`cinf` receives the proofs of its hypotheses as arguments, on which its
value does not depend; O-3: an arithmetic aside outside Lean, `K ≈ 17.7`,
so that `K·E(R)` is below the trivial `2` only from `R = 4`, that is
`M ≥ 19` on the uniform range). Verdict `PASS NO ESCOPO`, no addendum; the
limitations maintained (execution independent but not blind, same model
family, prior exposure to the reference numbers; signature present and not
authenticated; pre-compiled dependencies; one bench, one Lean version;
nothing about infinite-volume states, the continuum or a mass gap).

## Reading the construction report together with the feasibility addendum and the errata C1

`construction/RELATORIO_63-L.md`, `construction/ADENDO_63-A-C1.md` and
`construction/ERRATA_63-L-C1.md` are the **constructor's** report and the
constructor's own addendum and corrections; they are preserved as the
implementer's record, cited by the audit and the publication, and are
**not** an independent reproduction. Where the errata corrects, it
prevails.

The **report** (2026-12-15) records the reception checks (the feasibility
and essay packages, the controls of the coordination), the control
63-A-C1 (the feasibility body recompiled privately and the complete control
of the 67 declarations of the feasibility file, 67/67), the construction
of the five modules from the essay body and the feasibility file (the
namespaces renamed; English headers; the docstrings corrected), the
directed builds (six attempts: one with 20 unused-section-variable lints
in the new modules, one with five elaboration errors of the constructor's
own edits, then 12, 6, 1 and 0 lints, removed by `omit` with the exact scope
reported by the linter, by the removal of hypotheses that no proof used —
the measurability of `χ` and of the observables along the transport chain,
nine declarations, so that the transport identity requires no measurability
of `χ` — and by two binder renames; no linter silenced), the external API
tests (`T63L_api_tests.lean`, 23 theorems and 2 definitions, 18
certificates, 194 `#check`; four attempts, the fourth with 0 errors and 0
warnings), the clean rebuild of the project (one execution, 10 min 29 s:
130 built / 0 replayed, 1,332 dependency targets replayed from the bench's
own compilation from source, 0 errors, 678 outputs, 114 project warning
blocks equal to the Stone 62 QA1 baseline and 0 in the new modules), the
README-method counts, the commit `50dec458…` with its bundle and diff, and
the package. The **addendum 63-A-C1** (2026-12-15, to the feasibility
report of gate 63-A, which is not in the tree) records five precisions of
that report: the census of 67 explicit declarations (the `abbrev` `τ`
missed by an ASCII regex of the control generator, so that the gate
inspected 66 of 67), the control completed in a new execution on the
Version 62 base (67/67, `τ` with `[propext, Quot.sound]`), the signatures of
the feasibility tests T6–T8 (carrying the analytic hypotheses through an
`include`, although their proofs do not use them; corrected in the
construction), the docstrings and the order of `shiftAll`, and the timings.
The **errata C1** (2026-12-15, prompted by the four findings of the QA1)
gives the corrected wording of four points: **D-1** — the counts 678/509 of
the raw log and of the report are correct; the derived files
`cert_map_clean.tsv` and `warnings_and_certs_vs_QA1_62.txt` of the package
subcount three inherited names ending in an apostrophe (675/506) because
their reader stopped at the first apostrophe; the log prevails and the
derived files are not replaced; **D-2** — the constructor's comparator
confronts sorted warning headers (`file:line:column: message`), not full
blocks; the equality of the full blocks with multiplicity is the QA1's
verification; **D-3** — in the feasibility file the order of `shiftAll`
changed in attempt 2, whereas `shiftAll_shift2_origin` and the condition
`R + k ≤ B` in `sqLoop_agree_B`, `H_agree` and `restricted_H_eq` entered in
attempt 3 (attempts 1 and 2 carried `R + k + 1 ≤ B`); the cast lemma
`castSite_baseB` takes `R + k < M`, and `sqSupport_cast_B` and `S_cast`
take `R + k + 1 < M` — membership of the second face in the window versus
the absence of wrap-around in the cast; **D-4** — the external test file
has 23 theorems and 2 definitions, 18 with an individual `#print axioms`;
the 194 signatures are the 169 targets plus the 25 declarations of the
file, not 194 new certificates of the modules; the seven items without an
individual command were inspected by the QA1 in a private copy; the
constructor's external controls are the ε-threshold on the window and the
case `M = 59`, the extension to every `M ≥ 59` being the QA1's; the bound
`< 1/100` is an absolute error. Nothing in the addendum or the errata
concerns the candidate, the proofs or the gates.

## Reading the Kimi review together with its errata C1

`kimi/RELATORIO_63-K-ADV.md` and `kimi/ERRATA_63-K-ADV-C1.md` are **two
documents of one review** and are to be read together; both are preserved
exactly as received, and no merged or silently corrected version is
produced. **The errata prevails over the report on its six points.** The
reviewer identifies itself as "Kimi (K-ADV)"; prior exposure is declared and
the review is not blind; its time stamps are in UTC+8, as it declares.

The review records: its custody work — the transport package (SHA-256
`f08fc2fc…`), the base reconstructed by `index-pack` from the frozen pack,
`git bundle verify`, the diff byte-identical (+2,118/−1, six paths), `fsck`
clean, the trees recomputed independently and cross-checked against `git
rev-parse` at every level, the five sources byte-identical to the Git blobs
and to the text copies, the commit object read (author and committer
`Claude <noreply@anthropic.com>`, 2026-12-15T16:30:37Z, SSH signature present
and not verified), the manifest unchanged since Stone 58 — then the
integral reading of the five modules (2,117 lines) and of the interfaces
consumed (`ActivityRestrictedObservableGas`, `ActivityRestrictionStability`,
`PlaquetteActivity`, `WalkSeparation`, `Translation`, `WilsonExpectation`,
`ShiftedSquareSeparation`, among others), on **six axes** — E1, the
transport (the restricted functionals of two tori coincide when the mark
agrees on the common window, without any inclusion of one torus in the
other; the geometric hypothesis `Good` always discharged; the explicit
bijection of the allowed families); E2, the depth (the hypothesis
`B + 2 ≤ L` is exactly what keeps the exterior non-empty, the squares away
from the seam and the step across the seam controlled; in `R = 0` the
separation parameter `1` is automatic); E3, what is measured (exactly the
Version 62 truncated correlation of the pair of squares; `c = p − u²` by
full translation invariance; the product on the same configuration); E4,
the constants (`K = 4·exp(64/113) + 8·exp(32/113)`, `E(R) = exp(−(R+1)/2)`,
the support of the union at most `8`, the two Version 51 bounds); E5, the
limit (the special target: the Cauchy argument is by an explicit modulus,
the margin chosen from the tolerance before the two extents, no
"bounded implies convergent", no monotonicity, no infinite-volume measure;
the finite-volume error by continuity with `M` and `k` fixed; the Version 62
bound passed to the limit on the tail); E6, the scope. Classified findings:
no defect on any axis; six observations without impact (§10). O1 records
confidence from reading, not a Lean run. O2 asks whether `hw2` in
`sqLoop_agree_B` could be dispensed with; it occurs in the proof and no
such removal is asserted. O3 distinguishes the walk parameter, nontrivial
from `R = 1`, from the numerical bound `K·E(R) < 2`, first true at `R = 4`
(on paper; see C1). O4 contrasts arbitrary `Good` windows with the boxes
used here. O5 concerns the same stability estimate introduced in Version 51
and available in Version 61. O6 specifies uniqueness of the scalar limit,
not of a state. These six observations are distinct from the corrections
in C1. What could not be confirmed:
no Lean execution (the 169 commands not executed, the absence of axioms
beyond the standard triple verified at source level only); the Mathlib
lemmas read by name and use; the SSH signature not verified. Verdict `PASS
NO ESCOPO`; no correction proposed to the candidate.

**The errata C1** (2026-12-16, UTC+8, by the same instance, prompted by the
coordination's tape 63-K-ADV-C1 — not findings of the first pass) accepts
six corrections of the **report** and keeps the verdict: **(1)** the
Version 62 predicate: the report said that `HasLatticeMassGap` "fails in
every torus"; the `iff` of Version 62 requires `m > 0` **and** the
vanishing of every quantified correlation, so with `χ ≡ 0` the predicate
holds for every `m > 0` — the corrected formulation is that Version 62
refutes it **in the witness instance** (the two-sign law, `β = 0`, the sign
character, side `≥ 2`) for every `m`, because that instance has variance
`1`; the three roles of `k = 0` are distinguished (the variance `c_L(0)`,
defined but outside the domain of `cinf`; the vanishing condition of the
`iff`; the returns at multiples of the side); the Version 62 header says "it
is NOT claimed optimal", an absence of a claim and not a proof of
sub-optimality; **(2)** the whole sequence of sides, its tail and the
diagonal: for a fixed positive `k` the sides dividing `k` lie in the initial
segment of `cseq` (side = index + 1) and the tail `L ≥ 2k` avoids those
returns; a control of the coordination — in the two-sign law at `β = 0`,
`c_M(M) = 1` and `c_{2M}(M) = 0` for `M ≥ 2`, which refutes a uniform
extension to **every** `k` for the class and does **not** prove that
`2k ≤ M` is necessary or optimal — verified on paper, link by link, not in
Lean; **(3)** transport and measure: the conditions of the transport (the
order of the volumes, `Good`, the agreement, the support and the instances
of the statement) remain, no small `β` is required for the formal identity,
which implies neither integrability nor a positive denominator; the base is
a probability with the instances of the statement, without imposing Haar;
**(4)** window and depth: the window is one of links; `B = 2R + max 1 k`
meets the depth tests with `B + 2 ≤ L`; in `R = 0` the separation of
parameter `1` is automatic; **(5)** the intersection of the supports: the
disjointness in the domain holds even for `k = 1`; the proof uses `≤ 8` for
the union; **(6)** the observations O2 and O3: improving the trivial `2` with
`K·E(R)` begins at `R = 4`, by a calculation on paper. The errata records
that its new arguments are by reading and are neither formal statements nor
modifications of the candidate. The hash of the errata was measured by the
coordination on reception; it is not presented as an independent attestation
by the emitter. Two reading precisions were formulated by the
**coordination** when conferring the reviews — on the torus the Version 62
`iff` requires `m > 0` and the vanishing of all the quantified correlations,
so that `χ ≡ 0` satisfies the predicate for `m > 0` and the sign witness
excludes it for every `m`; and in the two-sign example at `β = 0`, `M ≥ 2`,
the control `c_M(M) = 1`, `c_{2M}(M) = 0` rules out convergence uniform
over all shifts in general without establishing the necessity
or optimality of `2k ≤ M` — and are the coordination's, not attributed to a
further errata of the reviewer.

## Publication

`publication/RELATORIO_63-P.md`, `packages/STONE63P_evidence.zip` and
`publication/ERRATA_63-P-C1.md` are preserved exactly as produced by the
publishing instance. The package (52 entries: 40 files and 12 directories,
the root `STONE63P_evidence/` and its `ci/`, `ci/run533/`,
`ci/run533/ANALISE_PR/`, `ci/run534/`, `ci/run534/ANALISE_MAIN/`,
`ci/compare/`, `controls/`, `custody/`, `pr/`, `reconstruction/` and
`state/`; internal manifest `SHA256SUMS.txt`, 38 entries, all verified,
covering 38 of the 39 other files — the nested
`custody/SHA256SUMS.txt`, 1,737 bytes, SHA-256 `25d3178a…`, is the copy of
the manifest of the integration transport and is not listed, because the
packaging command excluded every file of that name, as the errata C1 of
this publication records; the copy was checked against the coordination's
reference and the archive is preserved unchanged) contains the two job logs
as obtained through the GitHub API (`run533_job152795990984.log`, 240,894
bytes, SHA-256
`ce2bc09b77b5c5c720188a59f4e6b6b5ddb94c04d3ae90f28944be19e934ade0`, and
`run534_job152807117580.log`, 239,422 bytes, SHA-256
`c6e8fa6644855665e14eeafd4961503a7dae2f5f85ef0f60e5fad7d692ee1562`; raw job
logs with their byte-order mark, ISO time stamps and ANSI codes kept), the
coordination's comparator `conferir63.py` with its reference
`referencia63.json` (read before use; standard library only) and its outputs
on each log (`mapa.tsv`, 679 names, and `avisos.json`, 114 blocks; the two
pairs byte-identical to each other), the pre-publication control on the
Version 62 CI log of run 532 and on the clean builds of the constructor and
of the QA1, the lines of the workflow's dedicated certificate step, the Git
reconstruction of the candidate from the bundle in a fresh clone with the
diff compared byte for byte, the records of the provisional and definitive
merge objects (extracts: tree and parents, author, committer and signature
header), the remote state before and after read through the API (refs,
tags, releases, runs, the ruleset of `main`, the branch-protection
endpoint's 403, the pull request before and after the merge, the check runs
of the head, the merge result), the custody records of the integration
transport and the pull-request records. The report records the custody of
the materials, the Etapa Zero checks on a fresh clone (the remote at the
base, no `stone63` ref, no open pull request, `main` protected by the
ruleset: pull request required, merge method only, the check `build-phase3`
required with the strict policy; the branch-protection endpoint not readable
with the session's credential, a limitation recorded and not circumvented),
the pre-push control (the comparator PASS on the three logs: run 532 with
125/0, 114 blocks, 509 + 3 outputs and 510 names; the 63-L and QA1-63 clean
builds with 130/0, 114 blocks, 678 outputs and names), the push of the
candidate by an explicit refspec, PR #53, run 533 (id 49615442491, job
152795990984; effective checkout `cbd767e665c988ac3ce86a99d26356ffb2e1fb28`,
the provisional merge, fetched through `refs/pull/53/merge` and verified
locally: parents base + candidate in that order, tree equal to the
candidate's, diff empty), the merge `45951349…` with the head SHA locked
(parents base + candidate, trees equal to the candidate's, the diff
candidate → merge empty, the diff base → merge byte-identical to the
delivered diff; the only refs changed being `main`, `stone63` and
`refs/pull/53/head`), run 534 (id 49618540328, job 152807117580; effective
checkout `45951349…`), and the inspection of both logs (130/0, manifest
confirmed twice, nine revisions, Lean 4.15.0, 114 warning blocks equal to
the QA1 baseline and 0 in the new modules, 681 outputs for 679 names, 169 of
the five modules, the 16 principal names of Version 62 and, in this
consolidation, the 21 of Stone 63 with the full triple, no `sorryAx`, the
three outputs of the separate step identified, the certificate and warning
maps of the two runs identical to each other and to the QA1 and constructor
builds). No Lean was executed in the publication.

## Records for the consolidation

- **No documentary record on the modules**: neither the QA1 nor the review
  found an imprecision in the candidate's statements; no reviewer requested
  any change to the candidate, and no code was changed after the audits.
  The review's observations (compilation confidence without execution, a
  cosmetic suggestion, the numerical content at small `R`, the generality of
  the transport) concern wording, future work and the numerical range, not
  correctness.
- **Three errata-type documents with three authors and distinct objects**:
  the constructor's errata to its construction report and feasibility
  addendum (prompted by the QA1's four findings), the reviewer's errata to
  its own review (prompted by the coordination's tape, six points), and the
  publisher's errata to its publication report (prompted by the
  consolidation tape, the coverage of its package). The originals are not
  edited; the corrections are not defects of the code and not additional
  audits.
- **CI count 681/679.** The runs 533 and 534 emit 681 axiom lists (678 of the
  build + 3 of the workflow step), all subsets of the standard triple, for
  679 distinct names: two workflow outputs repeat names of the build
  (multiplicity 2) and the third,
  `LatticeGauge.logPartition_eq_tsum_unrooted`, adds a name absent from the
  build's list (not a new theorem). Of the 678 build outputs, 10 report no
  axiom (the two definitions `c3` and `cd` of Stone 62 and eight definitions
  of Stone 63), 3 names end in an apostrophe and 6 contain non-ASCII
  characters; the reading recomposes each list up to its closing bracket,
  accepts empty lists and apostrophes, and checks names and multiplicities.
  The 169 commands of the five modules are included. The certificates of the
  auditor's T0 and of its other tests are the auditor's own and are not
  added to the 681; the 18 certificates of the constructor's test file are
  the constructor's own and are not added either. The workflow's dedicated
  step tests nominally only its three names; the 16 principal names of
  Version 62 (checked by the publication) and the 21 of this consolidation
  (the 16 plus the five new principal names) are cross-checks performed
  outside the workflow by the coordination's comparator, and the workflow was
  not modified.
- **Three counts of the new modules coincide.** 169 real declarations (126
  `theorem`, 23 `def`, 13 `noncomputable def`, 7 `abbrev`); **169** lines
  recognized by the README's textual regex; **169** in-file `#print axioms`
  commands, exactly one per declaration (the `abbrev`s included: `F`, `τ`,
  `ιM`, `ιN` and the three directions and base sites of module II have their
  own commands). The README method counts 2,195 declaration lines at
  `50dec458…` and at `45951349…` (2,026 + 169) and 678 commands (509 + 169);
  the method is not changed.
- **Reporting precision on dependencies.** "130 built / 0 replayed" refers
  to the project modules in the clean builds of the constructor and of QA1
  and in the CI. The constructor's bench reuses the pinned dependencies
  compiled from source once as a preparation of that bench (the cache
  servers being denied by the session's network policy), so its clean
  rebuild records them as 0 built / 1,332 replayed, separate from the 114
  project blocks; the QA1 log records 0 / 0 with no dependency diagnostics
  (a reuse of the cache); on the CI runner (runs 533–534) the `Built`
  targets outside `LatticeGauge` are the Mathlib cache tool, not rebuilt
  packages; the nine package revisions are verified against the manifest in
  a separate step, and the remaining dependency artifacts are obtained from
  the cache.
- **Commit identity.** The candidate `50dec458…` carries the identity
  configured in the publishing environment (`Claude <noreply@anthropic.com>`,
  SSH signature header present, trailers `Co-Authored-By: Claude Fable 5.1`
  and `Claude-Session`), accepted by the precedent of Stones 52–62; the QA1,
  the review, the publication and this consolidation record the signature as
  present, not as independently authenticated. The commit published from the
  integration clone is the object delivered in the bundle on 2026-12-15 (same
  SHA-1), reconstructed on a fresh clone for the publication. The merge
  `45951349…` was created by GitHub.

## What was verified in this consolidation, and what is reported

Verified in this repository at consolidation time (documentary, read-only):
the SHA-256 of the eleven received materials against the custody table and
the transport manifest of the consolidation tape (20/20), the hashes of the
two errata of construction and review being the ones measured by the
coordination on reception; the internal manifests of the QA1 package (63
entries, all verified; 68 entries, 64 files and 4 directories; CRC without
errors) and of the publication package (38 entries, all verified; 52
entries, 40 files and 12 directories; the nested copy of the transport
manifest checked separately, and recorded in the publisher's errata issued
here); the byte-identity of the standalone QA1 report and of the two
matrices with their copies inside the QA1 package; the baseline
`build_full_clean.log` of the QA1 package (`41423b64…b4e`); the
correspondence between the candidate commit, the pull request, the merge
commit and the CI runs of `main` (PR #53; runs 533 and 534, read as
`success` through the GitHub API at consolidation time; parents, root tree,
`Phase3/` and `Phase3/LatticeGauge/` trees of `45951349…`; the diff
candidate → merge empty and base → merge limited to the six paths); the
re-reading of the two CI logs of the publication package with the
coordination's validator (checkout SHA witnessed in each log, Lean 4.15.0,
the manifest recorded and confirmed twice, the nine revisions, 130 built
and 0 replayed, no error line, the dedicated step present, the 114
inherited warning blocks equal to the QA1 baseline as a multiset, the
certificate map of 679 names with the expected hash, the 21 principal
names present with the full triple); the Version 62 Release read through
the GitHub API (tag `zenodo-v62` → `57893cf2…`, `draft = false`, published
2026-12-15T12:59:04Z, four assets with their sizes and digests); the absence
of any `zenodo-v63` tag or Release and of any open pull request; the
identity of the `Phase3/` tree of this documentary commit with that of
`45951349…` (`f39cd2bf…`); and the historical manifests of
`docs/audits/stone52/` to `stone62/` (20, 9, 8, 9, 9, 12, 9, 14, 12, 12 and
15 entries, all verified, no self-inclusion). The Zenodo record of Version
62 was not consulted from the consolidating session; its DOI is recorded as
reserved, as informed by the coordinator and stated in the Release body.

Reported by the auditor, the reviewer, the constructor and the publisher and
**not** re-executed here: the builds, the `#print axioms` runs, the tests and
the mathematical readings; no Lean was executed in this consolidation.
Internal manifest integrity is not by itself proof of authorship or of the
execution of those builds; the primary machine evidence for the integrated
code is the CI history of `main` (runs 533 and 534, see `RESULTS.md`).
