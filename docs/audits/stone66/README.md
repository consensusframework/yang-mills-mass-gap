# Stone 66 — independent evidence: QA1 reproduction with its addendum A1, the Kimi adversarial review with its errata, the construction report with its feasibility addendum and errata, and the publication record

This directory preserves, byte for byte, the evidence produced around the
Stone 66 candidate `74a4ed7325f6dee9fdf504b55064fd99360def15` (see
[`docs/stone66/RESULTS.md`](../../stone66/RESULTS.md)), integrated on `main`
at `04dd3f2b2911fc7c161145b548f45f7f9ba27fc4` (PR #64) and followed by the
one-line docstring correction `2366e4dda7ef3be1e005ad18ee0463e62a3c0a2c`
(PR #65): the audit evidence package of the QA1 reproduction with its report
and its two matrices, the auditor's addendum A1 with its package, the
adversarial review by Kimi together with its errata C1, the construction
report of the constructing instance together with the addendum C1 to its
feasibility report and its errata C1, and the publication report of the
constructing/publishing instance with its operational package (the two CI
logs of the scientific integration). It follows the organization of
[`docs/audits/stone65/`](../stone65/README.md). As for Stone 65, the
constructor's record carries one errata (C1) and the comment correction
after the publication touched one comment line of one module (PR #65, merge
`2366e4dda7ef3be1e005ad18ee0463e62a3c0a2c`), whose report and package are
the constructor's material cited by hash and not in the tree. No
complementary execution on a third platform was received for this stone, and
Gemini did not participate. The QA1 packages are the primary record of the
audit; the report, the matrices and the addendum are extracted here only for
reading convenience and are byte-identical to the copies inside the
packages. Nothing in this directory is a Lean module: the packages contain
disposable test files, build and CI logs, maps and matrices, and none of it
enters the `LatticeGauge` library, the `lakefile.toml` globs or the CI build.

The reports are in Portuguese, as written by their authors (the QA1 matrices
are in English); they are not translated, normalized or edited. The
constructor's packages (`STONE66L_evidence.zip`, 504,590 bytes, SHA-256
`9ae5c7f2be6cf582e2822429aae94cdb842ab6b0885495a1380eb7bea32caef6`, internal
manifest 59/59 with a nested manifest 15/15, with its bundle
`stone66_candidate.bundle`, 43,074 bytes, SHA-256
`25d535745ddb66bdd8337ad79f36de2abd75d769b293496e01d33822ceb18743`, its diff
`stone66_candidate.diff`, 177,207 bytes, SHA-256
`eb93c689bac24bf8a912b1c0dadbdca005c40ff6be6f724781a1acab7a94fa00`, the
matrices, the logs, the controls used and the six production files; the
feasibility report `RELATORIO_66-A-VIABILIDADE.md` with its package
`STONE66A_evidence.zip`; and the report and package of the comment
correction) are **not** part of this collection: they are the implementer's
material; the audit, the review and the publication cite them by hash. The
transport packages prepared by the coordination for the reviewer, the
auditor, the publishing instance and this consolidation, the coordination's
control scripts and reference files, and the private interface identifiers
are not public documents and are not in the tree.

## Who did what, and how independent it is

| Role | Who | Instance / family | Method | Independence |
|---|---|---|---|---|
| Scientific architecture and review | GPT Astra / Can (AI model) | different model family from the constructor | tapes (feasibility 66-A on the Version 65 base, 2026-12-18; construction 66-L with the addendum 66-A-C1; 66-L-C1; integration 66-P; the comment correction 66-D1-P and this consolidation 66-DOC-P); reading of the modules, the reports, the packages and the logs; conference of Git objects and publication metadata; the Lean controls C0–C2 and the Python control of the sign model of the feasibility tape; the eight Lean bridges P1–P8 proposed to the constructor and the probe `V5_A1.lean` proposed to the auditor; the readers, reference files and validation scripts used by the publication, the correction and the consolidation; the one-line comment patch | no Lean build of its own; reads and cross-checks; the observations that prompted the reviewer's errata, the auditor's addendum and the constructor's addendum and errata |
| Construction, publication and correction | Claude Code (AI model, constructing instance; the Stone 66 module headers credit "Claude Code (constructor instance)" without a model identifier, as accepted by the coordination; the project credits record the model family) | one instance (one session) with an executable Lean bench | the feasibility essay of gate 66-A (2026-12-18, on Version 65: six production files and a test file, 324 names in an integrator, a clean recompilation with 0 errors and 0 warnings), the addendum 66-A-C1, the Lean promotion of the six modules with a directed build, the external controls T1–T10 redirected to the candidate, the probe of 324 names, the eight bridges of the coordination (P4 repaired in a private copy), a clean rebuild of the 146 modules, local commit and bundle (gate 66-L, 2026-12-19), one errata to its construction record (66-L-C1), the publication 66-P (push, PR #64, two CI logs, merge), the comment correction (PR #65) and this consolidation | the implementer; its reports are records, not audits; the tests and bridges it ran are external controls, not theorems of the tree |
| QA1 reproduction and addendum | Claude (AI model), separate auditing instance, session model id `claude-fable-5-2` as the report declares (the same session that issued the Stone 60–65 audits) | **distinct instance and bench; same model family as the constructor** | reproduction by execution (the commit reconstructed from the bundle in an isolated repository without remote; dependencies at the nine manifest revisions, 9/9 checked, no `lake update`; no constructor artifact used; 146 modules built, 0 replayed, exit 0, 993 s; own reader of the 1,289 certificates; own tests v0–v9 in ten files with 138 individual certificates; first pass frozen before the second pass; 9 re-derived, 125 applied, 138 read); the addendum A1 answers five points of the coordination and compiles its probe `V5_A1.lean` unchanged (injectivity of the faces of a two-link block in `L = 4`) | prior exposure declared, not blind; the model family is the constructor's; the signature not authenticated; 138 declarations only read |
| Adversarial review and errata | Kimi (Moonshot AI), as the documents identify the reviewer; the exact model version is not exposed by its environment | **different model family** from the constructor, the QA instance and the architect | review by reading and mathematical analysis of the six modules in full and of the interfaces consumed, with own custody checks (the base pack and the bundle reconstructed, the trees recomputed, the six sources byte-identical to the blobs of the candidate, the commit object read with its SSH signature present and not authenticated); eight axes, a matrix of the dangerous alternatives tried, and an optional challenge (a non-exterior event `E` for which the identity fails in the Version 65 sign measure); the errata C1 confirms its four groups and rectifies the report (the one-unit margin, a rounding, the non-commutative test in `S₃`, one file name) | **no Lean execution** (no toolchain in its sandbox; the 272 `#print axioms` commands counted textually; numerical checks in Python); prior exposure to Stones 58–65 declared, not blind |
| Human coordination | Jucelha Carvalho | — | coordination, custody of credentials, relay of the materials, publication decisions, the manual publication of Version 65 (GitHub Release `zenodo-v65`, 2026-12-18); in this round, the conference of the packages, the reports and the logs together with the architect, and the authorization of the three pull requests | human coordination is not specialized human mathematical review of the proofs, which is not documented at this stage |

Claude Code is the execution environment of the constructing instance;
`claude-fable-5-2` is the session model id the auditing instance declares for
itself. No Lean execution is attributed to GPT Astra / Can, to Kimi or to the
coordination. The historical credits of "Kimi 3", "Kimi K3", "Kimi (Moonshot
AI)" and "Kimi (K-ADV)" are preserved as written; the Stone 66 documents
identify the reviewer as "Kimi (Moonshot AI)" without exposing the model
version, and no build or version is inferred beyond that. The signature
embedded in the candidate commit was observed by the auditor and by the
reviewer; neither authenticated it.

## Index

| # | Document | Path | SHA-256 | Producer | SHA examined | Literal verdict | Date |
|---|---|---|---|---|---|---|---|
| 1 | QA1 evidence package | [`packages/QA1_66_evidence.zip`](packages/QA1_66_evidence.zip) | `0de9cea83963ff6151d4dc77c849b4016c74d8853607c4ed91f1ee7577e41716` | Claude (`claude-fable-5-2`), QA instance | `74a4ed73…` (candidate, reconstructed from the bundle; published as [PR #64](https://github.com/consensusframework/yang-mills-mass-gap/pull/64), merge `04dd3f2b…`) | `PASS NO ESCOPO` | 2026-12-19 (clean build 13:54–14:10 UTC) |
| 2 | QA1 report (extracted) | [`reports/RELATORIO_66-QA1.md`](reports/RELATORIO_66-QA1.md) | `275812c48ccd43b85c1ea8248755fc72520be48273345f48d372ed0f15412395` | Claude (`claude-fable-5-2`), QA instance | `74a4ed73…` | `PASS NO ESCOPO` (custody, execution, the eight axes and the optional challenge PASS; 0 defects; D-1 to D-3; O-1 to O-5; limitations stated) | 2026-12-19 |
| 3 | QA1 declaration matrix (extracted) | [`reports/66_QA1_DECLARATION_MATRIX.tsv`](reports/66_QA1_DECLARATION_MATRIX.tsv) | `d3215d6823c865eaf5a5c32195c22b0a4b68091960d2ff290a74508eae094a4b` | Claude (`claude-fable-5-2`), QA instance | `74a4ed73…` | 272 items (228 `theorem`, 21 `def`, 19 `noncomputable def`, 1 `abbrev`, 2 `instance`, 1 `scoped instance`); 9 re-derived, 125 applied, 138 read; certificates of the rebuild and of v0 | 2026-12-19 |
| 4 | QA1 test matrix (extracted) | [`reports/66_QA1_TEST_MATRIX.tsv`](reports/66_QA1_TEST_MATRIX.tsv) | `037a0a38d61b20b65a122081f1439abed06365d194eafd5c8a904626088e7aef` | Claude (`claude-fable-5-2`), QA instance | `74a4ed73…` | 164 own items (frozen) plus 4 reproduction rows of the constructor's controls added after the freeze and marked as not own; v0–v9 positive | 2026-12-19 |
| 5 | QA1 addendum A1 (extracted) | [`reports/ADENDO_66-QA1-A1.md`](reports/ADENDO_66-QA1-A1.md) | `a026468a6bb47810e3ce0a7848d95cb67fe10666ce7db928e9b714923da2d1a3` | Claude (`claude-fable-5-2`), same QA instance | `74a4ed73…` (the `.olean` of its own rebuild; no new rebuild) | verdict `PASS NO ESCOPO` maintained; the matrix 9/125/138 maintained; five own formulations corrected; the probe `V5_A1.lean` compiled unchanged (6/6 certificates) | 2026-12-19 (as dated by the coordination's reception; the document carries no date of its own) |
| 6 | QA1 addendum package | [`packages/QA1_66_A1_evidence.zip`](packages/QA1_66_A1_evidence.zip) | `04c331f8a369196cb07be697a3528703b3523047e06c8db9f2778e9a1c4c5263` | Claude (`claude-fable-5-2`), same QA instance | `74a4ed73…` | n/a (record of item 5: the tape, the probe source and log, the commands, the environment and the custody) | 2026-12-19 |
| 7 | Adversarial review (Kimi) | [`kimi/RELATORIO_66-K-ADV.md`](kimi/RELATORIO_66-K-ADV.md) | `14d264703de474730424ce7d1604901449f4a45eb64359382713d3a3ae820343` | Kimi (Moonshot AI) | `74a4ed73…` (candidate, from the bundle) and `eb0a3d86…` (base, from the pack) | `PASS NO ESCOPO` (eight axes PASS; the optional challenge produced by construction; no question of merit) | 2026-12-19, about 14:20 UTC (22:20 in its declared UTC+8) |
| 8 | Errata C1 of the Kimi review | [`kimi/ERRATA_66-K-ADV-C1.md`](kimi/ERRATA_66-K-ADV-C1.md) | `8a3893660ca32c11a66a009f1d5b9e1d819b8e5a1e897951dc3c5ceda7d02383` | Kimi (Moonshot AI), same instance | applies to item 7 (hash `14d26470…`); the candidate unchanged | no real defect in C; the four groups confirmed with rectifications of the reviewer's own report | 2026-12-20, about 00:40 UTC (08:40 in its declared UTC+8) |
| 9 | Publication report (FITA 66-P) | [`publication/RELATORIO_66-P.md`](publication/RELATORIO_66-P.md) | `9623100bba275e3234fc4f5d1d2ac0d41582f3ed346d23acdafc28ffe45f2ef7` | Claude Code, constructing/publishing instance | `74a4ed73…` → `04dd3f2b…` | n/a (record) | 2026-12-19 |
| 10 | Publication operational package (the two CI logs) | [`packages/STONE66P_evidence.zip`](packages/STONE66P_evidence.zip) | `ccad73cfb5aa7b4e8367d0a85582e755c62571be6075fc7b9dce234e6cf561c8` | Claude Code, constructing/publishing instance | runs 556 (checkout `adf9fb4e…`, the provisional merge) and 557 (checkout `04dd3f2b…`) | n/a (record) | 2026-12-19 |
| 11 | Construction report (FITA 66-L) | [`construction/RELATORIO_66-L.md`](construction/RELATORIO_66-L.md) | `d116218eefd6951d4767775bd69050dd33fb7b2bb2bd0c9b300fbbda7c59c953` | Claude Code, constructing instance | `74a4ed73…` (the candidate it delivered) | n/a (implementer's record, not an audit) | 2026-12-19 |
| 12 | Addendum C1 to the feasibility report (gate 66-A) | [`construction/ADENDO_66-A-C1.md`](construction/ADENDO_66-A-C1.md) | `bcac4d06dc7e60cc40697c8944d6206c5c48726fd174472664085dbafe2232bf` | Claude Code, constructing instance | `eb0a3d86…` (the base of the feasibility essay) | n/a (record: the five groups of the coordination's reading confirmed as matters of wording, counts or reach) | 2026-12-19 |
| 13 | Errata C1 of the construction record | [`construction/ERRATA_66-L-C1.md`](construction/ERRATA_66-L-C1.md) | `e4435e94b92fbfe107b635a7cecefa87041e02e2e0638389a60b433eff35903f` | Claude Code, constructing instance | `74a4ed73…`; the candidate unchanged | the four points of the coordination accepted (counting scopes, the matrix snapshot, file locations, the P4 repair); the one-line docstring proposal (later PR #65) verified in a scratch copy, not applied | 2026-12-19 |

The hashes of items 1–4, 7, 9–13 were supplied as references in the
consolidation tape's custody table (`CUSTODIA.tsv`, 13 entries, "informado e
recalculado") and in its transport manifest (27/27), and match the files
received and copied here; the hash of item 8 is the one observed and
reconferred by the coordination on reception, and those of items 5 and 6 were
likewise recalculated by the coordination; none is an independent attestation
by its emitter. SHA-256 of every file of this directory except the manifest
itself: [`SHA256SUMS.txt`](SHA256SUMS.txt) (relative paths; covers this
README, `PROVENANCE.tsv` and the thirteen materials: 15 entries; no
self-inclusion). Machine-readable provenance:
[`PROVENANCE.tsv`](PROVENANCE.tsv) (12 columns, 13 materials).

## The QA1 package and its addendum

`packages/QA1_66_evidence.zip` (145 entries: 132 files and 13 directories,
the root `QA1_66_evidence/` counted, with `controls_rerun/` and its `logs/`,
`logs/attempt1_runner_error/`, `fixed/`, `orig/`, and `tests/` with
`attempts/` and its `try1/` to `try4/` and `pre_trace/`; internal manifest
`SHA256SUMS_66-QA1.txt`, 131 entries — every file of the package except the
manifest itself). Contents: the report, the first-pass freeze
(`first_pass_freeze.txt`, SHA-256 `883c8329…cca2d`, 103 files, 2026-12-19
14:27:24 UTC, and `PRELIMINARY_CONCLUSIONS_first_pass.md`, `72a7f45e…6613`,
before the auditor opened the constructor's second-pass material at
14:27:36 UTC), the two matrices, the environment record (Lean 4.15.0, Lake
5.0.0; manifest `c376bbe9…1227` identical before and after the build; the
nine dependency revisions checked against the manifest; no `lake update`, no
project artefact cache, no constructor `.olean`, no remote configured), the
custody records of the transport and of the bundle (the candidate
reconstructed from the bundle, its single parent, the trees, the diff
reconstructed byte-identical to the constructor's, 177,207 bytes, +3,128/−1
in seven paths), `build_full_clean.log` (single integral `lake build` with no
prior `.lake/build`, 2026-12-19 13:54:08–14:10:41 UTC, 993 s, exit 0, **146
modules built, 146 distinct names, 0 replayed**, 0 error lines, 1,289
certificates audited by name and origin — 272 of the six modules, each
exactly once from the module that declares it — 0 `sorryAx`; the 1,017
inherited outputs with the same name, module, line and axiom sets as the
Stone 65 QA1 baseline), the certificate tables, the warning comparison (114
full blocks, identical multiset to the Stone 65 baseline, **0 in the six new
modules**), the hygiene record, the census by the README method (50,423 /
2,805 / 1,289), `tests/` (v0–v9 with their logs and `attempts/`), and
`controls_rerun/` (the constructor's external controls — the tests T1–T10,
the probe of 324 names, the bridges P1–P8 in their original and effective
versions — re-executed on the auditor's bench, the original P4 failing on the
same elaboration detail as on the constructor's bench). Logs are not
duplicated outside the package. The QA1 declaration matrix lists the 272
declarations with lines and names equal to the constructor's matrix, marks
each as re-derived, applied or read, and gives the certificate observed in
the auditor's rebuild and in v0. The log `build_full_clean.log` of this
package is a warning and certificate baseline accepted by the publication
(66-P) and by the coordination's readers for the four CI logs.

`packages/QA1_66_A1_evidence.zip` (15 entries: 12 files and 3 directories,
the root `QA1_66_A1_evidence/` counted, with `probe/` and `probe/source/`;
internal manifest `SHA256SUMS_66-QA1-A1.txt`, 11 entries) contains the
addendum, the tape of the addendum, the probe `V5_A1.lean` of the
coordination (SHA-256 `b0941036…e83e`, compiled **without alteration**
against the `.olean` of the auditor's own rebuild of the candidate; no new
rebuild) with its raw log and summary (rc=0, 0 errors, 0 warnings, 0
`sorryAx`, six certificates: `blk` with `[propext]`, five theorems with the
triple), the commands, the environment and the custody records. The addendum
keeps the verdict `PASS NO ESCOPO` and the matrix 9/125/138; it answers five
points of the coordination (the counts and the delivery message — three D
items and five O items, 164 own items being 111 theorems, 26 definitions, 1
abbreviation and 26 anonymous examples, the 138 named ones with individual
certificates, the four reproduction rows not being own tests; the
attribution of the modality — 111 applied by the dependency tracer and 14 by
positive examples, of the 111 traced 71 theorems and 40 definitions,
abbreviations or instances; V5 as sufficiency versus necessity; the
hypotheses and the reading of V3 and V5; the reach of V9 — one neighbour
changed with the six faces kept, the local field `12 → 8`, not a decay
rate); the probe verifies four counts by `decide` and the injectivity of the
faces of a two-link block in `L = 4`, and does not formalize the equality of
increments in that case.

Key results reported by the auditor (not re-executed here): 1,289/1,289
certificates in the clean build and 272/272 in v0; the eight axes of its
tape re-obtained by its own tests — **incidence**: the seam link and `L = 2`
with six distinct torus images, `wilsonAction_update_sub` applied at `L =
2`; **product resampling**: own derivations of the preservation and of the
window coincidence, with the failure outside the box; **one link**: the sign
of the exponent re-derived (`aW = exp (+β·Hloc)` cancels the incident weight;
the wrong sign fails), the `Z` bounds re-derived, `K` fixing exterior
functions and idempotent, `Regime` and `HasLocalLaw` sufficing for the
identities; **the sign model**: the two masses, the sign of `d` and the
normalization re-derived, `pK(d) + pK(−d) = 1`, the difference of the two
conditional frequencies `2·pK β 12 − 1`, zero at `β = 0` and positive for `β
> 0` including `β = 1/40000`; **blocks**: `FΛ two` as the union with eleven
faces (by `decide`, without the candidate's theorem), the weight identity
`bW(two 0)·bW(two 1) = bΛ two · exp(−β·h(shared face))`, a witness `U1` with
shared-face energy 2 and unequal unnormalized weights when `β > 0`
(`V5_not_product`; no claim about factorization of normalized laws), the empty
block as the identity, the thresholds (two distinct faces with the same image
at `L = 3 = 2d + 1` for a block in the box `d = 1`; injectivity at `L = 5 =
2d + 3`); **the kernel**: total mass re-derived, the kernel not reading the
old value of the replaced link; **the exterior**: own exterior events and the
DLR identity applied; **consistency**: the identity pointwise and independent
of any measure; and the **optional challenge** (one perpendicular neighbour
changed: the local field `12 → 8`, two cylinders of positive mass with
conditional frequencies `pK β 8` and `pK β 12`, strictly ordered for `β > 0`
and equal at `β = 0`). The constructor's controls (T1–T10, 52 declarations;
the probe of 324 names; the eight bridges P1–P8) belong to the constructor
and were re-executed by QA1 in its second pass, which does not change their
authorship. All of these are external tests on the candidate API, not
theorems of the repository.

The audit records **three documentary observations** (D-1: the docstring of
`measure_inter_eq_integral_K` displaying the identity with `ofReal`,
corrected by PR #65; D-2: the scope of "146 built / 0 replayed" in the
construction report, which holds for the project modules while the log has
1,332 dependency replays, taken up by the constructor's errata C1; D-3: the
A→L matrix recording the full rebuild as pending, likewise), **five
observations** (O-1 the names `W66.P` next to `LocalLimit.P` and `range_one`
under `open Finset`; O-2 the sign module is a leaf; O-3 idempotence of `P`
and `KΛ` holds without measurability or bound, the consistency theorem
asking for them because the proper inclusion uses Fubini; O-4 the headers
carry no model identifier; O-5 the README of the candidate still described
Version 65, a matter for this consolidation), **limits of the model**
(everything conditioned on `Regime`; identities for measures with the local
law of Stone 65; the sign model as a witness; no uniqueness, mixing, gap or
continuum) and **limitations of the audit** (138 of the 272 declarations
only read, among them `A_aW_mul_eq`, `A_aΛ_mul_eq`, `wilsonAction_updF_sub`,
`updF_updF_of_subset` and `ratio_updF`; "applied" measured by presence in a
dependency closure; counterexamples as instances; type equality between the
essay and the candidate textual; the signature not authenticated). Verdict
`PASS NO ESCOPO`, maintained by A1. D-1 was closed by PR #65; D-2 and D-3 by
the constructor's errata; O-5 is closed by this consolidation.

## Reading the construction report together with the feasibility addendum and the errata C1

`construction/RELATORIO_66-L.md`, `construction/ADENDO_66-A-C1.md` and
`construction/ERRATA_66-L-C1.md` are the **constructor's** report and the
constructor's own addendum and correction; they are preserved as the
implementer's record, cited by the audit and the publication, and are
**not** an independent reproduction. Where the errata corrects, it prevails.

The **report** (2026-12-19) records the reception checks, the clone at
`eb0a3d86…`, the promotion of the six modules from the final sources of the
feasibility essay (the namespace `LatticeGauge.LocalLimit.Ext.W66`; English
headers; one `#print axioms` per declaration; no change of any proof; the
two authorized register changes — the `scoped` instance and the `theorem`
`ker_isProbabilityMeasure`), the directed build (0 errors, 0 warnings in the
six modules), the external controls (T1–T10 redirected to the candidate; the
probe of 324 names with types and axiom lists equal to the essay's; the eight
bridges P1–P8 of the coordination, P4 repaired in one proof line plus a
comment in a private copy, the candidate untouched), the clean rebuild in a
fresh copy (146 built / 0 project replays, 1,289 outputs, 114 blocks identical
to the QA1-65 baseline, 0 in the new modules; the coordination's reader
PASS), the README-method counts (271 new regex lines, the `scoped instance`
not matched; 146 / 50,423 / 2,805 / 1,289), the commit `74a4ed73…` with its
bundle and diff reconstructed in a second clone, and the package. The
**addendum 66-A-C1** (2026-12-19, to the feasibility report of gate 66-A,
which is not in the tree) answers the five groups of the coordination's
reading of the essay: dependencies and domains (`converge` and `transfer`
are theorems of the essay resting on Stone 65; the support of `isLocal_P`;
`2 ≤ L` and `2d + 1 ≤ L` for the single-link identity and `2(d + 1) + 1 ≤ L`
for blocks; `integral_ker` as an identity of Bochner integrals), the
interpretation (the measure, its DLR property, the consistency of kernels
and the absence of a packaged structure kept apart; the only invariance
proved is under the replacement), the reach of the tests, the census and
logs, and the attempts and records; all confirmed as matters of wording,
summary counts or reach. The **errata C1** (2026-12-19, prompted by the
coordination's reading after the delivery) accepts four precisions: the
`Built`/`Replayed` markers recounted by scope in the two logs (146/0 of the
project and 1,332 external replays in the clean rebuild; 6 built, 80 project
replays and 1,332 external ones in the directed build; 114 project warning
blocks and 4,599 external ones; 0 in the six); the `gates` column of the A→L
matrix as a snapshot taken while the full rebuild was running, completed by
the final result (rc=0, both readers PASS, the tree of the rebuilt copy equal
to the commit's); the working paths of the report mapped to the distributed
paths; the P4 repair restated; and the one-line docstring proposal of the
coordination read, its blobs verified in a scratch copy and **not applied**
to the candidate. Nothing in the addendum or the errata concerns the proofs
or the gates.

## Reading the Kimi review together with its errata C1

`kimi/RELATORIO_66-K-ADV.md` and `kimi/ERRATA_66-K-ADV-C1.md` are **two
documents of one review** and are to be read together; both are preserved
exactly as received, and no merged or silently corrected version is produced.
**The errata prevails over the report on its four groups.** The reviewer
identifies itself as "Kimi (Moonshot AI)", the exact model version not
exposed by its environment; prior exposure to Stones 58–65 is declared and
the review is not blind; its time stamps are given as declared (sandbox
UTC+8): the review issued at about 14:20 UTC on 2026-12-19, the errata at
about 00:40 UTC on 2026-12-20.

The review records: its custody work (the base pack and the bundle
reconstructed, the trees recomputed, the six sources byte-identical to the
blobs of the candidate, the commit object read with its SSH signature present
and not authenticated, the base `eb0a3d86…` compared blob by blob with the
audited Version 65 content), the integral reading of the six modules and of
the interfaces consumed, on **eight axes** — the incidence geometry and the
action identity; the product resampling; the Wilson weight and the
single-link law; the two-sign model; the block law; the probability kernel;
the exterior σ-algebra and the DLR identity; composition and absorption — a
**matrix of the dangerous alternatives tried** and where each is blocked
(among them a non-injective block, the wrong sign of the exponent, faces
counted twice, an exterior event replaced by a merely measurable one), and an
**optional challenge** (a counterexample with `E` measurable globally but not for
the exterior σ-algebra; see the corrected bound in C1). Classified findings: no question of merit; the headers' statements
of what is not claimed read as "do not claim", not "deny". Verdict `PASS NO
ESCOPO` on the eight axes and globally. What could not be confirmed: no Lean
execution (the 272 commands not executed; the absence of axioms beyond the
triple verified at source level only); the numerical checks are Python
arithmetic outside Lean; the SSH signature not verified.

**The errata C1** (same instance, prompted by the coordination's tape "which
box size does the counterexample really exclude?" — not findings of the first
pass) confirms its four groups and rectifies the **report**, keeping the
verdict: **(1)** the one-unit margin — a universal barrier `2d + 2` for
distinct face bases is an external improvement; the candidate is correct with
the sufficient condition `2d + 3`, and two overstated "exactly" are
withdrawn; **(2)** the challenge — an invalid rounding corrected (the safe
bound: a discrepancy greater than `99940009/399940000 > 0.24988`; at `β = 0`
the control gives `1/2` against `1/4` exactly), the infinite intersection of
singletons needing measurable singletons (valid in the sign model); **(3)**
the non-commutative test completed with its own computations in `S₃` (the
order of the factors matters; `L = 1` fails in `S₃` and survives in the
abelian case); **(4)** one factual correction (the configuration file is
`Phase3/lakefile.toml`), the `decide` of module I, and the precisions of
terms. For the two-link block `two` of the candidate the reviewer's
"12 → 5" is to be read as twelve incidences, eleven distinct faces and, by an
external count, five images in `L = 1`; the `d = 1` blocks examined by the
reviewers are different blocks with twelve faces. The hashes of the review
and of the errata were measured by the coordination on reception; they are
not presented as independent attestations by the emitter. The challenge of
the auditor (one neighbour changed, the field `12 → 8`) and the challenge of
the reviewer (a merely measurable `E`) are distinct arguments and are not
conflated here.

## Publication and correction

`publication/RELATORIO_66-P.md` and `packages/STONE66P_evidence.zip` are
preserved exactly as produced by the publishing instance. The package (54
entries: 43 files and 11 directories including the root `STONE66P_evidence/`,
with `00_custodia/`, `01_reconstrucao/`, `02_controles_pre/`,
`03_pr_e_refs/`, `04_ci_pr/` and its `analise/`, `05_merge/`, `06_ci_main/`
and its `analise/` and `07_scripts/`; internal manifest `SHA256SUMS.txt`, 42
entries, every file except itself) contains the two job logs as obtained
through the GitHub API (run 556, job 155915359567, checkout of the
provisional merge `adf9fb4e…`; run 557, job 155919264220, checkout of
`04dd3f2b…`; raw job logs with their time stamps kept), the coordination's
readers `conferir_a1.py` and `conferir66.py` with its reference
`referencia66.json` (read before use; standard library only) and their
outputs (`mapa.tsv`, 1,290 names, and `avisos.json`, 114 blocks; the two
pairs byte-identical to each other), the pre-publication controls (the
custody of the fourteen materials of its transport, the Version 65 CI log of
run 555 and the constructor's and the auditor's clean builds), the Git
reconstruction of the candidate from the bundle in a fresh clone with the
diff compared byte for byte against the constructor's and the auditor's, the
records of the provisional and definitive merge objects, the remote state
before and after read through the API (refs, the 21 tags, the Release
`zenodo-v65` as published, the ruleset `22341147` of `main`, the
branch-protection endpoint's 403, the pull request before and after the
merge, the check runs of the head, the merge result) and the custody records
(two of them record the hash of a received file together with its local path
in the publishing session's sandbox; paths, not credentials, preserved
because the package is kept byte for byte). The report records the Etapa Zero
checks (both verdicts maintained on the same candidate; the coordination's
two controls PASS; the clone at `eb0a3d86…`; the bundle reconstruction), the
push of the candidate alone to `refs/heads/stone66`, PR #64 (whose posted
body differs from the prepared file only by an attribution footer appended on
publication), run 556 on the provisional merge `adf9fb4e…` (parents
`eb0a3d86…` and `74a4ed73…` in that order, tree of the candidate, empty
diff), the pre-merge reconfirmation, the merge locked on the candidate SHA
(`04dd3f2b…`, parents `eb0a3d86…` and `74a4ed73…`, trees of the candidate,
diff from the base byte-identical to the candidate's diff), run 557 on the
merge itself, the final refs, and the comment correction as pending.

**The comment correction** (the D-1 of the coordination's tapes, which here
coincides with the D-1 of the QA1 report) was made afterwards by the same
instance under a separate tape and authorization: the patch of the
coordination (`D1.patch`, 915 bytes, SHA-256
`de1889a4106a83c6d237761afac1d5e6d28e8f87d116fa0cc343239f902c62fc`) applied
through the index on a branch from `04dd3f2b…`, the commit `eea34f9c…`
(single parent `04dd3f2b…`; the trees `4d01d7b5…` / `b047f9fe…` / `fbede2a2…`
and the blob `f59623b5…` as predicted by the coordination), PR #65, run 558
on the provisional merge `610e418792bb73676a45b72de8a1446d348f9dcb`, the
merge `2366e4dda7ef3be1e005ad18ee0463e62a3c0a2c` locked on the head, and run
559 on the merge: in both runs 146 built / 0 replayed, 114 blocks, 1,292
outputs for 1,290 names, maps and blocks byte-identical to those of runs 556
and 557. Its report (`RELATORIO_66-D1-P.md`) and package
(`STONE66D1_evidence.zip`) are the constructor's material, cited by hash in
the consolidation report, and not in the tree. The correction changed one
comment line of one module and no proof, type, command or line number; it is
not a new revision by the auditors.

## Precedence and how to read

The Lean modules and the CI logs are the primary evidence; the QA1 packages
are the primary audit record; the reports and matrices are extracted copies;
the Kimi errata prevails over the Kimi report on its four groups; the
constructor's errata C1 prevails over the construction report on the
counting scopes, the matrix snapshot and the file locations; the construction
and publication reports are the implementer's records. Dates are given as
the documents give them, with their declared time zones (the Kimi documents
in UTC+8, the others in UTC). Nothing in this directory asserts a uniqueness
among Gibbs measures, mixing, a spectral gap or a continuum limit: Stone 66
proves that every measure with the Stone 65 local laws satisfies the DLR
identities of the Wilson specification of a finite block on `ℤ⁴`, and the
Version 65 Zenodo DOI is cited in the release notes and recorded as
reserved, not confirmed as published.
