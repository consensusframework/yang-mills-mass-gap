# Stone 64 — independent evidence: QA1 reproduction with its addendum A1, the Kimi adversarial review with its errata, the construction report with its feasibility addendum and two errata, and the publication record

This directory preserves, byte for byte, the evidence produced around the
Stone 64 candidate `5c3ac0a7b9845ae575121fe7ce633053c8462c09` (see
[`docs/stone64/RESULTS.md`](../../stone64/RESULTS.md)), integrated on `main`
at `57fb42602ba73ccb425b14e36aca25566dec8bf1` (PR #56) and followed by the
one-line docstring correction `0bc42ed71118b24c5f4fa9423114f866cc89a2c1` (PR #57): the audit evidence package of
the QA1 reproduction with its report and its two matrices, the auditor's
addendum A1 with its package, the adversarial review by Kimi together with
its errata C1, the construction report of the constructing instance together
with the addendum C1 to its feasibility report and its two errata C1 and C2,
and the publication report of the constructing/publishing instance with its
operational package (the two CI logs of the scientific integration). It
follows the organization of [`docs/audits/stone63/`](../stone63/README.md),
with three differences: the auditor issued an addendum A1 (and a second
evidence package); the constructor's record carries two errata (C1 on the
docstring of `IsLocal.Tf`, C2 on a parenthesis of C1); and the publication
record has no errata, the correction of the docstring having been made in the
Lean tree itself by a separate pull request (PR #57, merge `0bc42ed71118b24c5f4fa9423114f866cc89a2c1`), whose
report and package are the constructor's material cited by hash and not in
the tree. No complementary execution on a third platform was received for this
stone, and Gemini did not participate. The QA1 packages are the primary record
of the audit; the report, the matrices and the addendum are extracted here
only for reading convenience and are byte-identical to the copies inside the
packages. Nothing in this directory is a Lean module: the packages contain
disposable test files, build and CI logs, maps and matrices, and none of it
enters the `LatticeGauge` library, the `lakefile.toml` globs or the CI build.

The reports are in Portuguese, as written by their authors (the QA1 matrices
are in English or mixed); they are not translated, normalized or edited. The
constructor's packages (`STONE64L_evidence.zip`, 388,938 bytes, SHA-256
`499b6dd943c64649c29f03396398228f2afe433729f4b2adcdf0d44ef406d712`, internal
manifest 68/68, with its bundle `stone64_candidate.bundle`, 27,173 bytes,
SHA-256 `206f2a16ab71090d5e40f02c3b505297af3832018b48829e675aa0f87f67b2ab`,
its diff `stone64_candidate.diff`, 102,286 bytes, SHA-256
`7c32ab36566ea1b20aa0f173ba7e4434a9b90ca66e10b7d3bd92e6c76ac50aa7`, the
matrices, the logs, the tests used and the five production files; the
feasibility report `RELATORIO_64-A-VIABILIDADE.md`, 15,304 bytes, SHA-256
`afb4ad19b145484b857a122fe1e9c8ad36b049d862a0105eed490dc11bde4c36`, with its
package `STONE64A_evidence.zip`, 330,413 bytes, SHA-256
`0075fa2ee2d9dd3902d48881c6f073ecb0b19d5cc3f52f5d4f4ddab69044312a`, internal
manifest 88/88; and the report and package of the docstring correction) are
**not** part of this collection: they are the implementer's material; the
audit, the review and the publication cite them by hash. The transport
packages prepared by the coordination for the reviewer, the auditor, the
publishing instance and this consolidation, the coordination's control
scripts and reference files, the screenshots and the private interface
identifiers are not public documents and are not in the tree.

## Who did what, and how independent it is

| Role | Who | Instance / family | Method | Independence |
|---|---|---|---|---|
| Scientific architecture and review | GPT Astra / Can (AI model) | different model family from the constructor | tapes (feasibility 64-A on the Version 63 base, 2026-12-16; construction 64-L with the addendum 64-A-C1; 64-L-C1; integration 64-P with 64-L-C2; the docstring correction 64-D1-P and this consolidation 64-DOC-P); reading of the modules, the reports, the packages and the logs; conference of Git objects and publication metadata; the Lean controls on projections and events proposed to the constructor and to the auditor; the observations that prompted the reviewer's errata and the constructor's errata; the comparator, reference files and validation scripts used by the publication, the correction and this consolidation; the one-line patch of the docstring; no Lean build of its own | architect; not an auditor |
| Construction, publication and correction | Claude Fable 5.1 (AI model) in Claude Code | one instance (one session) with an executable Lean bench | the feasibility essay of gate 64-A (2026-12-16, on Version 63: seven private files, 219 explicit declarations, an integrator of 227 names), the addendum 64-A-C1, the Lean promotion of the five modules with a directed build, the external tests of the essay redirected to the candidate, a probe of 227 names, the projection controls and 17 inspections, a clean rebuild of the 135 modules, local commit and bundle (gate 64-L, 2026-12-16), one errata to its own errata-prone report after the audit (64-L-C1) and one to that errata (64-L-C2, before the push), then push, pull request, merge and CI follow-up (64-P, 2026-12-16), the docstring correction in a second pull request (64-D1-P) and this consolidation, in the same instance | the constructor; its construction, publication and correction reports are the implementer's records, not audits |
| QA1 reproduction and addendum | Claude (AI model), separate auditing instance, session model id `claude-fable-5-2` as the report declares (the same session that issued the Stone 60–63 audits) | **distinct instance and bench; same model family as the constructor** | reproduction by execution (the commit reconstructed from the bundle; dependencies from the cache of its earlier audits, 9/9 revisions checked, no `lake update`; no constructor artifact used; 135 modules built, 0 replayed, exit 0, 936 s; own `#print axioms` and `#check` of the 175 declarations (u0); own tests u1–u6, 68 theorems, 4 definitions, 28 examples, written before the second pass; the constructor's tests re-executed); conclusions frozen before the second pass; an addendum A1 printing the 16 certificates missing in the first pass, executing two event tests proposed by the coordination and four precisions of its own, and correcting three formulations of the report | **not blind** (prior exposure to the earlier stones declared; the tape, the custody files, the five modules and the commit message read beforehand); not a different model family; not human review |
| Adversarial review and errata | Kimi (K-ADV), as the documents identify the reviewer | **different model family** from the constructor, the QA instance and the architect | review by reading and mathematical analysis of the five modules in full and of the interfaces consumed, with own custody checks (the base pack and the bundle reconstructed offline; the six trees recomputed and cross-checked against `git rev-parse`; the diff byte-identical; `fsck` clean); six axes of its tape; **no Lean execution**; one errata by the same instance, prompted by the coordination's tape, accepting five corrections of its own report and keeping the verdict | **not blind** (the tape disclosed the target; the reviewer took part in the Stone 58–63 reviews); reading only; the SSH signature not verified; did not consult the QA1 or the constructor's tests and logs (excluded by its tape) |
| Human coordination | Jucelha Carvalho | — | coordination, custody of credentials, relay of the materials, publication decisions, the manual publication of Version 63 (GitHub Release `zenodo-v63`, 2026-12-16); in this round, the conference of the packages, the reports and the logs together with the architect, and the authorization of the two pull requests | human coordination is not specialized human mathematical review of the proofs, which is not documented at this stage |

Claude Code is the execution environment; Claude Fable 5.1 is the model of
the constructing instance, and `claude-fable-5-2` is the session model id the
auditing instance declares for itself. No Lean execution is attributed to GPT
Astra / Can, to Kimi or to the coordination. The historical credits of "Kimi
3", "Kimi K3" and "Kimi (Moonshot AI)" are preserved as written; the Stone
60 to 64 documents identify the reviewer as "Kimi (K-ADV)" and no build or
version is inferred. The signature embedded in the candidate commit was
observed by the auditor and by the reviewer; neither authenticated it.

## Index

| # | Document | Path | SHA-256 | Producer | SHA examined | Literal verdict | Date |
|---|---|---|---|---|---|---|---|
| 1 | QA1 evidence package | [`packages/QA1_64_evidence.zip`](packages/QA1_64_evidence.zip) | `c7f9f9945921dd6332a137bdfeb0a1baf01fd7b0472f5c27ddbdbb9c258de2c6` | Claude (`claude-fable-5-2`), QA instance | `5c3ac0a7…` (candidate, reconstructed from the bundle; published as [PR #56](https://github.com/consensusframework/yang-mills-mass-gap/pull/56), merge `57fb4260…`) | `PASS NO ESCOPO` | 2026-12-16 (clean build 18:19–18:34 UTC) |
| 2 | QA1 report (extracted) | [`reports/RELATORIO_64-QA1.md`](reports/RELATORIO_64-QA1.md) | `25e3e6a721083c855a60a2c23a5d503ad5ce6f0f54ed2f58c9dcf3e8774cd47f` | Claude (`claude-fable-5-2`), QA instance | `5c3ac0a7…` | `PASS NO ESCOPO` (custody, execution and the six axes PASS; 0 blocking; L-1 to L-3; D-1 to D-4) | 2026-12-16 |
| 3 | QA1 declaration matrix (extracted) | [`reports/64_QA1_DECLARATION_MATRIX.tsv`](reports/64_QA1_DECLARATION_MATRIX.tsv) | `7c737632e10240d60323ad4a98a35a8dca7bf37371b58d61be7149e94d0c7db8` | Claude (`claude-fable-5-2`), QA instance | `5c3ac0a7…` | 175 items (145 `theorem`, 19 `def`, 6 `noncomputable def`, 3 `abbrev`, 2 `structure`); 26 re-derived, 79 applied, 70 read; certificates of the rebuild and of u0 | 2026-12-16 |
| 4 | QA1 test matrix (extracted) | [`reports/64_QA1_TEST_MATRIX.tsv`](reports/64_QA1_TEST_MATRIX.tsv) | `0051c2709d99a96058294a06d046344b102ecea3aa4527c6f760c0f64025a32b` | Claude (`claude-fable-5-2`), QA instance | `5c3ac0a7…` | u0–u6 positive; five own executions failed on elaboration and were rewritten; the constructor's tests re-executed with identical output | 2026-12-16 |
| 5 | QA1 addendum A1 (extracted) | [`reports/ADENDO_64-QA1-A1.md`](reports/ADENDO_64-QA1-A1.md) | `a7ff9f7657bf58a798a4e4b714c44386c5bff496e1b0b3ad5f1a5390ab1c41b1` | Claude (`claude-fable-5-2`), same QA instance | `5c3ac0a7…` (the `.olean` of its own rebuild; no new rebuild) | verdict `PASS NO ESCOPO` maintained; 16 certificates printed; two event tests of the coordination and four precisions executed; three formulations of the report corrected | 2026-12-16 (19:17–19:25 UTC) |
| 6 | QA1 addendum package | [`packages/QA1_64_A1_evidence.zip`](packages/QA1_64_A1_evidence.zip) | `dc2d5fa2ea9b211edaf15d3bab6487e2b72da26f78085110293e8484ee7cf56e` | Claude (`claude-fable-5-2`), same QA instance | `5c3ac0a7…` | n/a (record of item 5: logs, sources, matrix, census, custody) | 2026-12-16 |
| 7 | Adversarial review (Kimi) | [`kimi/RELATORIO_64-K-ADV.md`](kimi/RELATORIO_64-K-ADV.md) | `f538239c2ace43a67516c9d1cbe220c10651d60bb43cb2b5b181c2a4425b9e71` | Kimi (K-ADV) | `5c3ac0a7…` (candidate, from the bundle) and `509d79a3…` (base, from the pack) | `PASS NO ESCOPO` (six axes PASS; four observations without impact) | 2026-12-17 (time stamps in UTC+8, as declared) |
| 8 | Errata C1 of the Kimi review | [`kimi/ERRATA_64-K-ADV-C1.md`](kimi/ERRATA_64-K-ADV-C1.md) | `ee9bee234ee875cc3693e74dd891a1a12dcbe28fe6e3f947b0c6f31326386fe2` | Kimi (K-ADV), same instance | applies to item 7 (hash `f538239c…`); the candidate unchanged | verdict `PASS NO ESCOPO` maintained; five points of the report confirmed and rectified | 2026-12-17 (UTC+8) |
| 9 | Publication report (FITA 64-P) | [`publication/RELATORIO_64-P.md`](publication/RELATORIO_64-P.md) | `1b347578a12f84b0d59200556e3b5b78998134687de6a903614faeedfbaebfa6` | Fable 5.1, constructing/publishing instance | `5c3ac0a7…` → `57fb4260…` | n/a (record) | 2026-12-16 |
| 10 | Publication operational package (the two CI logs) | [`packages/STONE64P_evidence.zip`](packages/STONE64P_evidence.zip) | `51c14933186b9c432b17250a66ae9749dc9523e9a0ab66ee39f0de9a975308c9` | Fable 5.1, constructing/publishing instance | runs 539 (checkout `359e024f…`, the provisional merge) and 540 (checkout `57fb4260…`) | n/a (record; contains a copy of item 14) | 2026-12-16 |
| 11 | Construction report (FITA 64-L) | [`construction/RELATORIO_64-L.md`](construction/RELATORIO_64-L.md) | `c69421cdd6f09997242503d5398df7e06b860ca39a6a8eb7c574086ecc274e38` | Fable 5.1, constructing instance | `5c3ac0a7…` (the candidate it delivered) | n/a (implementer's record, not an audit) | 2026-12-16 |
| 12 | Addendum C1 to the feasibility report (gate 64-A) | [`construction/ADENDO_64-A-C1.md`](construction/ADENDO_64-A-C1.md) | `df2bbf59987b506906a09e3b93ded3b2cc9b5b36935589b55455594610e21f89` | Fable 5.1, constructing instance | `509d79a3…` (the base of the feasibility essay) | n/a (record: five precisions of the coordination confirmed) | 2026-12-16 |
| 13 | Errata C1 of the construction report (the docstring of `IsLocal.Tf`) | [`construction/ERRATA_64-L-C1.md`](construction/ERRATA_64-L-C1.md) | `8f0284be7b2ab502312f2589c1d2b1161bd61340708ecb9c7c9b21bb5da72e5c` | Fable 5.1, constructing instance | `5c3ac0a7…` (line 435 of module III); the candidate unchanged | the QA1's D-1 confirmed; the coordination's patch examined in a temporary copy, not applied | 2026-12-16 (UTC) |
| 14 | Errata C2 of the construction record (a parenthesis of C1) | [`construction/ERRATA_64-L-C2.md`](construction/ERRATA_64-L-C2.md) | `a9a44b640c657bc52c2e0c137eacb761b727740b6e151dccec8b05ac881edbd1` | Fable 5.1, constructing instance | applies to item 13; the candidate unchanged | the translation of `ℤ⁴` is a bijection and preserves `\|s\|`; the torus reduction may identify links; D-1 left pending | 2026-12-16 (20:20 UTC, sealed before the push of the candidate) |

The hashes of items 1–4, 7, 9–12 were supplied as references in the
consolidation tape's custody table (`CUSTODIA.tsv`, 14 entries, "informado e
recalculado") and in its transport manifest (24/24), and match the files
received and copied here; the hashes of items 5, 6, 8, 13 and 14 are the ones
observed by the coordination on reception, as the tape states, and are not
independent attestations by their emitters. SHA-256 of every file of this
directory except the manifest itself: [`SHA256SUMS.txt`](SHA256SUMS.txt)
(relative paths; covers this README, `PROVENANCE.tsv` and the fourteen
materials: 16 entries; no self-inclusion). Machine-readable provenance:
[`PROVENANCE.tsv`](PROVENANCE.tsv) (12 columns, 14 materials).

## The QA1 package and its addendum

`packages/QA1_64_evidence.zip` (78 entries: 74 files and 4 directories, the
root `QA1_64_evidence/` and its `tests/`, `tests/attempts/` and
`builder_tests_rerun/`; internal manifest `SHA256SUMS_64-QA1.txt`, 73 entries
— every file of the package except the manifest itself). Contents: the
report, the first-pass freeze (`PRELIMINARY_CONCLUSIONS_first_pass.md`,
SHA-256 `cb219474…73d6`, 2026-12-16T18:44:08Z, before the auditor opened the
constructor's second-pass material), the two matrices, `environment.txt`
(Linux x86_64, 2 CPUs; Lean 4.15.0, Lake 5.0.0; manifest `c376bbe9…1227`
before the dependencies, before and after the build; the dependencies copied
from the auditor's earlier benches, 9/9 revisions; a clone with push
disabled; no `.olean` of the constructor), the custody records of the
transport and of the bundle, `git_reconstruction.txt`,
`diff_reconstruido.patch` (byte-identical to the constructor's diff),
`build_full_clean.log` (single integral `lake build` with no prior
`.lake/build`, 2026-12-16 18:19–18:34 UTC, 936 s, exit 0, **135 modules built,
135 distinct names, 0 replayed**, 0 errors, 853 certificates audited by name
and origin — 175 of the five modules, each exactly once from the module that
declares it, 23 + 31 + 51 + 26 + 44 — 171 printed across lines, 17 without
axioms, 5 with apostrophes, 25 with non-ASCII characters, 0 `sorryAx`; the 678
inherited outputs with the same name → axiom-set map and the same ordered
sequence by module as the Stone 63 QA1 baseline), `build_counts.txt`,
`certs_full_build.tsv`, `builder_certs_recomputed.tsv`,
`baseline_authentication.txt` (the Stone 63 audit directory 14/14 and its
package authenticated in the tree), `warnings_block_comparison.txt` (114
full blocks, identical multiset to the Stone 63 baseline, **0 in the five new
modules**), `hygiene.txt`, `counts_readme_method.txt` (45,696 / 2,370 / 853),
`decl_inventory.tsv`, `tests/` (u0–u6 with their logs and `attempts/`),
`builder_tests_rerun/` (the constructor's `T64L_API`, `T64L_API_G`, probe,
projections, extras and inspections re-executed on the auditor's bench with
identical Lean output), the second-pass comparison files and
`final_preservation.txt`. Logs are not duplicated outside the package. The
QA1 declaration matrix lists the 175 declarations with lines and names equal
to the constructor's matrix, marks each as re-derived, applied or read, and
gives the certificate observed in the auditor's rebuild and in u0. The log
`build_full_clean.log` of this package is the warning and certificate
baseline used by the publication (64-P) and by the coordination's comparator
for the four CI logs.

`packages/QA1_64_A1_evidence.zip` (33 entries: 29 files and 4 directories,
the root `QA1_64_A1_evidence/` and its `input/`, `ensaios_attempt1/` and
`complement_QA1/`; internal manifest `SHA256SUMS.txt`, 28 entries) contains
the addendum, `environment_A1.txt` (the `.olean` of the first rebuild
identified by hash; no new rebuild), `custody_A1.txt`, `census_A1.txt`,
`commands_A1.sh`, `outputs_A1.txt`, the five re-executed essay files with
their logs (`ensaios_attempt1/`), the complement `a1_precisions.lean` with its
log, `VERIFICATION_MATRIX_A1.tsv` and `final_preservation_A1.txt`. On the
A1 logs the coordination made one precision: the five sources are literal
prefixes of the new ones, the five raw logs are not (0/5); after removing the
final `exit=0` line of the old log and normalizing the directory in the
warnings, 5/5 are prefixes and the 50 earlier outputs repeat in the same
order with the same names and lists; there is no conflict between
certificates. This precision is the coordination's, confirmed by the
publishing instance with the coordination's script, and is not attributed to
a further addendum of the auditor.

Key results reported by the auditor (not re-executed here): 853/853
certificates in the clean build and **175/175** in u0; the six axes of its
tape re-obtained by its own tests — **u1 (domain and translations)**:
`per ∘ translate` and `IsLocal.Tf` re-derived (the latter without the group
instances), `A_Tf` re-derived for a mixed-sign vector, the translate reads at
`l + v` and not `l − v`, the cast through the seam fails before recentring
and holds after; **u2 (window)**: the separation at the threshold on a
non-centred support with a negative extreme, the cardinality, the comparison
between `M ≤ N` re-derived without the candidate's comparison theorems, the
depth exactly `R + 1`, the whole box not `Good`; **u3 (existence and
uniformity)**: the tail, the Cauchy property, the convergence, the
uniqueness, the error and the uniform threshold re-derived end to end, the
class bound `|A_M f − ω f| < 3/1000` for `|s| ≤ 4`, `C ≤ 1`, radius `1`,
`M ≥ 32`; **u4 (functional)**: additivity and monotonicity re-derived,
`0 ≤ ω(f·f)`, `ω` not multiplicative; **u5 (squares)**: the pull-back, the
translation, the finite-volume identity, the limit `cinf`, the sign
variance, the collision at `k = L`, the product of two sign squares (`0` for
`0 < k < L`, `1` at `k = L`, limit `0`), and the obstruction `U5_obstruction`
(no uniform threshold for `|s| ≤ 8`, `C ≤ 1` without a diameter bound);
**u6 (events)**: finite additivity across two supports and continuity at `∅`
re-derived with the order `ε → R → L* → n`, the consistency of two routes to
`P A = P (A ∩ B) + P (A ∩ Bᶜ)`, the frontier `U6_no_common_support`. The
addendum adds `U6A1_no_common_events` and `U6A1_real_example` (one-link
cylinder events on an injective sequence of links admit no common finite
support when the set separates two values; `G = ℝ`, `B = {0}`), proposed by
the coordination, and `A1_class_empty`, `A1_exists_M0_no_sign`,
`A1_const_beta_one`, `A1_k_zero_mean_exists`. The constructor's tests
(T1–T10, 44 declarations; the probe of 227 names; the 12 projection controls
of the coordination with two elaboration corrections in the constructor's
copy; the 5 extra controls; 17 inspections) belong to the constructor and
were re-executed by QA1 in its second pass, which does not change their
authorship. All of these are external tests on the candidate API, not
theorems of the repository.

The audit records **four documentary observations** on the candidate and its
materials (D-1: the docstring of `IsLocal.Tf`, corrected afterwards in the
tree at `0bc42ed71118b24c5f4fa9423114f866cc89a2c1`; D-2: `IsLocal.Tf` carries `[Group G] [MeasurableMul₂ G]
[MeasurableInv G]` without need; D-3: `exists_M0` takes `0 ≤ C₀`, logically
dispensable because the class is empty for `C₀ < 0`, and used in the proof;
D-4: short public names `A`, `P`, `T`, `e`, `g`, `Ω`, `ω` in the namespace)
and **three limitations** (L-1: countable additivity and continuity at `∅`
only on one common finite support, no measure on `Ω`; L-2: `ω` is total and
meaningful only where convergence is proved, the uniformity of `M₀` is in
`(d, n, C₀, ε)` and false without a diameter bound; L-3: 70 of the 175
declarations only read, the signature not authenticated, one bench, cached
dependencies). Verdict `PASS NO ESCOPO`, maintained by A1. D-2 to D-4 changed
nothing in the tree.

## Reading the construction report together with the feasibility addendum and the errata C1 and C2

`construction/RELATORIO_64-L.md`, `construction/ADENDO_64-A-C1.md`,
`construction/ERRATA_64-L-C1.md` and `construction/ERRATA_64-L-C2.md` are
the **constructor's** report and the constructor's own addendum and
corrections; they are preserved as the implementer's record, cited by the
audit and the publication, and are **not** an independent reproduction.
Where an errata corrects, it prevails; C2 prevails over C1 on the
parenthesis it corrects.

The **report** (2026-12-16) records the reception checks, the addendum
64-A-C1, the clone at `509d79a3…`, the promotion of the five modules from the
final sources of the feasibility essay (the namespace renamed `S64 →
LocalLimit`; English headers; the 26 exploratory `#check` and 11
`#print axioms` replaced by one `#print axioms` per declaration; no change
of any proof), the directed build (5 built, 70 replayed, 0 warnings in the
new modules), the external tests (T1–T10 and the probe of 227 names of the
coordination without edit; the projection controls with two elaboration
corrections in a copy; the constructor's extra controls after one lint
round; 17 inspections), the clean rebuild (135 built / 0 replayed, 853
outputs, 114 blocks identical to the QA1-63 baseline, 0 in the new modules;
the coordination's comparator PASS), the README-method counts, the commit
`5c3ac0a7…` with its bundle and diff reconstructed in a second clone, and the
package. The **addendum 64-A-C1** (2026-12-16, to the feasibility report of
gate 64-A, which is not in the tree) confirms five precisions of the
coordination: a sentence of the feasibility report on the coverage of its
transport manifest was inverted (the nested manifest **was** listed); the
scope of `ω` (total by `limUnder`), of `exists_M0` (the threshold common to
`f` after fixing `d`, `n`, `C₀`, `ε` and the model), of `A_Tf`/`ω_Tf`
(identities with the structural instances) and of `A_smul` (scalar
factoring, not a term-wise translation identity); the test gaps (projections,
the negation with the cast, `ω(f·f) ≥ 0`) later covered by the controls of
the construction; the records (directory names, a stray timing file, the 70
replayed modules of the bench, the missing source of the first attempt of one
file, recorded as the executor's recollection); the definitions and
non-claims (product σ-algebra already present, one common support in the two
sequential statements, `MeasurableSingletonClass` only in a test). The
**errata C1** (2026-12-16, prompted by the QA1's D-1) records that the
docstring of `IsLocal.Tf` (line 435 of module III; line 399 of the
feasibility file) says `−v` while the statement, proof and header say `+v`,
traces it to the first attempt of the feasibility essay (whose statement had
`l.1 − v` and did not elaborate; the statement was corrected, the comment
was not), examines the coordination's one-line patch in a temporary copy
(the code identical with comments removed; the blob `5a1e8932…`) without
applying it, and leaves D-1 pending. The **errata C2** (2026-12-16, 20:20
UTC, sealed before the push of the candidate) corrects a parenthesis of C1:
the map `(z, i) ↦ (z + v, i)` is a bijection of `ZLink`, so the image of a
finite support has the same cardinality; the lemma gives a valid support
translated by `+v` without claiming minimality; the torus reduction `qLink`
is the operation that may identify links. Nothing in the addendum or the
errata concerns the proofs or the gates.

## Reading the Kimi review together with its errata C1

`kimi/RELATORIO_64-K-ADV.md` and `kimi/ERRATA_64-K-ADV-C1.md` are **two
documents of one review** and are to be read together; both are preserved
exactly as received, and no merged or silently corrected version is produced.
**The errata prevails over the report on its five points.** The reviewer
identifies itself as "Kimi (K-ADV)"; prior exposure is declared and the review
is not blind; its time stamps are in UTC+8, as it declares (2026-12-17 in
that zone, the evening of 2026-12-16 UTC).

The review records: its custody work (the transport manifest 33/33, the base
pack and the bundle reconstructed offline, the six trees recomputed and
cross-checked, the diff byte-identical, +1,797/−1 in six paths, `fsck` clean,
the five modules byte-identical to the blobs, the commit object read with
its SSH signature present and not verified, the manifest unchanged since
Stone 58), the integral reading of the five modules (1,796 lines) and of the
interfaces consumed, on **six axes** — E1, the object observed (negative
coordinates, the collapse at extent `1`, link orientations, asymmetric
boxes, the sense of the translation); E2, the comparison between volumes;
E3, the order of the limits, with a two-link observable in the two-sign model
showing that the geometric dependence of the threshold is irremovable; E4,
the domain of `ω`; E5, the link to Stones 62–63; E6, additivity, the central
point, with the delimitation that additivity across variable supports is
unproved and not false. Classified findings: no defect on any axis; four
observations without impact. Verdict `PASS NO ESCOPO`. What could not be
confirmed: no Lean execution (the 175 commands not executed; the absence of
axioms beyond the triple verified at source level only); the Mathlib lemmas
read by name and use; the SSH signature not verified.

**The errata C1** (same instance, prompted by the coordination's tape — not
findings of the first pass) confirms and rectifies five points of the
**report** and keeps the verdict: **(1)** the layout of its reading copies;
the collapse at extent `1` collapses sites, not directions, so the square
reads the character of a commutator (trivial in the abelian two-sign
instance), and the docstring of line 435 is recorded as a cosmetic defect of
the candidate, with no impact on the proofs; **(2)** the quantifiers of its
obstruction (`D = M₀ + 1` covers every proposed threshold) and its reach:
some geometric control is irremovable, without necessity, minimality or
optimality of the form `2(R + d) + 2`; the Version 62 parameter is used as it
stands, no optimality; **(3)** the mechanism of `limUnder` (Mathlib's
`Classical.epsilon`, read in the fixed Mathlib revision, not a `choose` on a
false existential), the structural instances retained by `ω_Tf`,
`ω_fZ_translate` and `restricted_g_eq` ("arbitrary `β`, `χ`" refers to
analytic hypotheses, not instances), and the constants `ω_const`/`ω_one`
without the small-β bound; **(4)** its two-link example of a model where
additivity across supports would hold is an external computation, not a
theorem, and additivity across variable supports remains unproved, not
false; **(5)** the Version 62 predicate is a decay statement whose
equivalence passes through the vanishing of all quantified correlations, not
a spectral statement; the Stone 64 bound for the limit covariance of one
family does not recover it, prove a spectral gap or address the continuum.
The hash of the errata was measured by the coordination on reception; it is
not presented as an independent attestation by the emitter. The obstruction
of the auditor (two squares, `U5_obstruction`) and the obstruction of the
reviewer (two links) are distinct arguments and are not conflated here.

## Publication and correction

`publication/RELATORIO_64-P.md` and `packages/STONE64P_evidence.zip` are
preserved exactly as produced by the publishing instance. The package (64
entries: 53 files and 11 directories, the root `STONE64P_evidence/` and its
`ci/`, `ci/pr/`, `ci/pr/ANALISE_PR/`, `ci/main/`, `ci/main/ANALISE_MAIN/`,
`controles/`, `custodia/`, `estado/`, `git/` and `transporte/`; internal
manifest `SHA256SUMS.txt`, 52 entries, every file except itself) contains
the two job logs as obtained through the GitHub API (run 539, job
153768719614, 276,272 bytes, SHA-256
`8a27db77d3bb82458d1e6aa2486905b17edf8783883a9b6731587b15c019fba8`; run 540,
job 153780380830, 274,307 bytes, SHA-256
`96510cdd9d247e54680f1d23358bdd08dc8b76408f046c9bbdddf0be59f18902`; raw job
logs with their byte-order mark, ISO time stamps and ANSI codes kept), the
coordination's comparator `conferir64.py` with its reference
`referencia64.json` and `conferir_a1.py` (read before use; standard library
only) and their outputs (`mapa.tsv`, 854 names, and `avisos.json`, 114
blocks; the two pairs byte-identical to each other), the pre-publication
control on the Version 63 CI log of run 538 and on the two clean builds, the
Git reconstruction of the candidate from the bundle in a fresh clone with the
diff compared byte for byte, the records of the provisional and definitive
merge objects, the remote state before and after read through the API (refs,
tags, the Release `zenodo-v63` as a draft at 20:17 UTC and as published at
20:17:27Z, the ruleset `22341147` of `main`, the branch-protection endpoint's
403, the pull request before and after the merge, the check runs of the head,
the merge result), the custody records and a copy of the errata C2 with its
closure time (20:20:55Z, before the pre-push reconfirmation at 20:21:13Z).
The report records the custody of the fourteen materials of its transport,
the Etapa Zero checks (both verdicts maintained on the same candidate; the
coordination's two controls PASS; the clone at `509d79a3…`; the bundle
reconstruction), the errata C2, the push of the candidate alone to
`refs/heads/stone64`, PR #56, run 539 on the provisional merge `359e024f…`
(parents `509d79a3…` and `5c3ac0a7…` in that order, tree of the candidate,
empty diff), the pre-merge reconfirmation, the merge locked on the candidate
SHA (`57fb4260…`, parents `509d79a3…` and `5c3ac0a7…`, trees of the candidate,
diff from the base byte-identical to the candidate's diff), run 540 on the
merge itself, the final refs, and D-1 as pending.

**The correction of the docstring** (D-1) was made afterwards by the same
instance under a separate tape and authorization: the patch of the
coordination (`D1.patch`, 789 bytes, SHA-256
`a6039d61b81d31696019a5cc05671aabacddb07943c4c27a0f9e3def6bc66dfe`) applied
through the index on a branch from `57fb4260…`, the commit `520fe4d6…` (single
parent `57fb4260…`; the trees `1d1d68bc…` / `84e0553c…` / `760b926a…` and the
blob `5a1e8932…` as predicted by the coordination), PR #57, run
541 on the provisional merge `180ba355578fda2193e46b416ea83432fc27723a`, the merge `0bc42ed71118b24c5f4fa9423114f866cc89a2c1`
locked on the head, and run 542 on the merge: in both runs 135
built / 0 replayed, 114 blocks, 856 outputs for 854 names, maps and blocks
byte-identical to those of runs 539 and 540. Its report
(`RELATORIO_64-D1-P.md`) and package (`STONE64D1_evidence.zip`) are the
constructor's material, cited by hash in the consolidation report, and not in
the tree. The correction changed one comment line and no proof, type,
command or line number; it is not a new revision by the auditors.

## Precedence and how to read

The Lean modules and the CI logs are the primary evidence; the QA1 packages
are the primary audit record; the reports and matrices are extracted copies;
the Kimi errata prevails over the Kimi report on its five points; the
constructor's errata C2 prevails over C1 on the parenthesis it corrects, and
C1 over the construction report on the docstring; the construction and
publication reports are the implementer's records. Dates are given as the
documents give them, with their declared time zones (the Kimi documents in
UTC+8, the others in UTC). Nothing in this directory asserts an
infinite-volume measure, a Gibbs property, a uniqueness of state, a spectral
gap or a continuum limit; the Version 63 Zenodo DOI is cited in the Release
and recorded as reserved, not confirmed as published.
