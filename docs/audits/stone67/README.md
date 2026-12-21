# Stone 67 — independent evidence: QA1 reproduction with its addendum A1, the Kimi adversarial review with its errata C1 and C2, the construction report with its feasibility addendum and errata, and the publication record

This directory preserves, byte for byte, the evidence produced around the
Stone 67 candidate `b30f4bce1e16bf94736ee27aa0087c5a0901e72a` (see
[`docs/stone67/RESULTS.md`](../../stone67/RESULTS.md)), integrated on `main`
at `10ae205c63a4fb478fbaeebe6bf9104fabd2b5b3` (PR #68) and followed by the
correction of 45 comment lines in its six modules at
`a0500892039a633e315d1518ed8868e3dfb5452e` (PR #69): the audit evidence
package of the QA1 reproduction with its report and its two matrices, the
auditor's addendum A1 with its package, the adversarial review by Kimi
together with its errata C1 and C2, the construction report of the
constructing instance together with the addendum C1 to its feasibility
report and its errata C1, and the publication report of the
constructing/publishing instance with its operational package (the two CI
logs of the scientific integration). It follows the organization of
[`docs/audits/stone66/`](../stone66/README.md). As for Stone 66, the
constructor's record carries one errata (C1), and the comment correction
after the publication touched only comments of the six new modules (PR #69,
merge `a0500892…`), whose report and package are the constructor's material
cited by hash and not in the tree. No complementary execution on a third
platform was received for this stone, and Gemini did not participate. The
QA1 packages are the primary record of the audit; the report, the matrices
and the addendum are extracted here only for reading convenience and are
byte-identical to the copies inside the packages. Nothing in this directory
is a Lean module: the packages contain disposable test files, build and CI
logs, maps and matrices, and none of it enters the `LatticeGauge` library,
the `lakefile.toml` globs or the CI build.

The reports are in Portuguese, as written by their authors (the QA1 matrices
are in English); they are not translated, normalized or edited. The
constructor's packages (`STONE67L_evidence.zip`, 474,207 bytes, SHA-256
`6f9b1d4d0de952ac9741fa31e5a3483422f1bbb87c9c6f72fd3b62c531d569f3`, internal
manifest 70/70 with a nested manifest 6/6, with its bundle
`stone67_candidate.bundle`, 36,344 bytes, SHA-256
`7c5b2a68897f73cd0c96e729a98386b6e157fa49e2eb7c58b002d20d7d5708b7`, its diff
`stone67_candidate.diff`, 143,742 bytes, SHA-256
`06fdc687ed9ad2c341fe460645a97d906614bfaeabbfe82260fb3d45979c1000`, the
matrices, the logs, the controls used and the six production files; the
feasibility report `RELATORIO_67-A-VIABILIDADE.md`, 14,812 bytes, SHA-256
`60dcb502e92f58509af24af7283b704970dc6688b470e8d173ee3f25d3f22159`, with its
package `STONE67A_evidence.zip`, 474,584 bytes, SHA-256
`024b7330b31acaf029cb86c72dc94c95e03871f6d37f6c3496282bfb279214b1`; and the
report and package of the comment correction) are **not** part of this
collection: they are the implementer's material; the audit, the review and
the publication cite them by hash. The transport packages prepared by the
coordination for the reviewer, the auditor, the publishing instance and this
consolidation, the coordination's control scripts, prototypes and reference
files, and the private interface identifiers are not public documents and
are not in the tree. The copy of the coordination's private note on the
publication (`NOTA_COORDENACAO.md`) inside `packages/STONE67P_evidence.zip`
is a historical input of the publication tape, preserved there because the
package is kept byte for byte; it is not published as a standalone document.

## Who did what, and how independent it is

| Role | Who | Instance / family | Method | Independence |
|---|---|---|---|---|
| Scientific architecture and review | GPT Astra / Can (AI model) | different model family from the constructor | tapes (feasibility 67-A on the Version 66 base, 2026-12-20; construction 67-L with the addendum 67-A-C1; 67-L-C1; integration 67-P; the comment correction 67-D1-P and this consolidation 67-DOC-P); reading of the modules, the reports, the packages and the logs; conference of Git objects and publication metadata; the API control C0 and the Lean prototypes `C2_Camadas` and `C3_SegundaBatida` of the feasibility tape (abstract prototypes adapted by the constructor, not compiled by the coordination) and the Python control of the pinball geometry; the nine Lean bridges P1–P9 proposed to the constructor and the probe `W67A1_Ordem.lean` proposed to the auditor; the readers, reference files and validation scripts used by the publication, the correction and the consolidation; the 45-line comment patch | no Lean build of its own; reads and cross-checks; the observations that prompted the reviewer's errata, the auditor's addendum and the constructor's addendum and errata |
| Construction, publication and correction | Claude Code (AI model, constructing instance; the Stone 67 module headers credit "Claude Code (constructor instance)" without a model identifier, as accepted by the coordination; the project credits record the model family) | one instance (one session) with an executable Lean bench | the feasibility essay of gate 67-A (2026-12-20, on Version 66: eight production files and a test file, 299 names in an integrator, a clean recompilation with 0 errors and 0 warnings), the addendum 67-A-C1, the Lean promotion of the six modules with a directed build, the 67 external tests of the essay redirected to the candidate, the probe of 299 names, the nine bridges of the coordination (the original failing in Lean on an identifier, two repaired copies in a private area), a clean rebuild of the 152 modules, local commit and bundle (gate 67-L, 2026-12-21), one errata to its construction record (67-L-C1), the publication 67-P (push, PR #68, two CI logs, merge), the comment correction (PR #69) and this consolidation | the implementer; its reports are records, not audits; the tests and bridges it ran are external controls, not theorems of the tree |
| QA1 reproduction and addendum | Claude (AI model), separate auditing instance, session model id `claude-fable-5-2` as the report declares (the same session that issued the Stone 60–66 audits) | **distinct instance and bench; same model family as the constructor** | reproduction by execution (the commit reconstructed from the bundle over the base pack in an isolated repository without remote; dependencies at the nine manifest revisions, 9/9 checked, no `lake update`; no constructor or essay `.olean`; 152 modules built, 0 replayed, exit 0, 1,139 s; own reader of the 1,509 certificates; own tests in nine files with 89 named declarations and 23 anonymous examples, 89 individual certificates, 14 mathematical negative controls; first pass frozen before the second pass; by declaration 10 re-derived, 79 applied, 10 named only in types, 121 read); the addendum A1 corrects seven of its own formulations (chiefly the label of a sequential draw), answers the coordination's points and compiles its probe `W67A1_Ordem.lean` unchanged | prior exposure declared, not blind (a construction transport that reached it by mistake was not opened, and was later found byte-identical to the second-pass item); the model family is the constructor's; the signature not authenticated; 121 declarations only read |
| Adversarial review and errata | Kimi (Moonshot AI), as the documents identify the reviewer; the exact model version is not exposed by its environment | **different model family** from the constructor, the QA instance and the architect | review by reading and mathematical analysis of the six modules in full and of the interfaces consumed, with own custody checks (the base pack and the bundle reconstructed, six trees recomputed in Python and equal to Git, the diff byte-identical, the commit object read with its SSH signature present and not authenticated); eight axes, a table of 19 attempts and where each is blocked, and the optional challenge "the third layer" (refuted in both arms); the errata C1 confirms the five groups of the coordination's tape and rectifies the report (the printed bounds and their rounding, several mechanisms cited, the completion of a counterexample, locations and inventories); the errata C2 records the provenance of C1 | **no Lean execution** (no toolchain in its sandbox; the 220 `#print axioms` commands counted textually; numerical checks in Python with exact fractions); prior exposure to Stones 58–66 declared, not blind; the original review independent of the QA1; in the C1 pass the QA1 addendum A1 had been read, and C1 labels its confirmations of A1 items as secondary, after reading; C1 used local Git on the supplied objects although its tape said "no Git" (a deviation declared in C2) |
| Human coordination | Jucelha Carvalho | — | coordination, custody of credentials, relay of the materials, publication decisions, the manual publication of Version 66 (GitHub Release `zenodo-v66`, 2026-12-20, and the Zenodo deposit); in this round, the conference of the packages, the reports and the logs together with the architect, and the authorization of the four pull requests | human coordination is not specialized human mathematical review of the proofs, which is not documented at this stage |

Claude Code is the execution environment of the constructing instance;
`claude-fable-5-2` is the session model id the auditing instance declares for
itself. No Lean execution is attributed to GPT Astra / Can, to Kimi or to the
coordination. The historical credits of "Kimi 3", "Kimi K3", "Kimi (Moonshot
AI)" and "Kimi (K-ADV)" are preserved as written; the Stone 67 documents
identify the reviewer as "Kimi (Moonshot AI)" without exposing the model
version, and no build or version is inferred beyond that. The signature
embedded in the candidate commit was observed by the auditor and by the
reviewer; neither authenticated it.

## Index

| # | Document | Path | SHA-256 | Producer | SHA examined | Literal verdict | Date |
|---|---|---|---|---|---|---|---|
| 1 | QA1 evidence package | [`packages/QA1_67_evidence.zip`](packages/QA1_67_evidence.zip) | `df6c43fd954151c68305a424b6ec3b1db552a4de3cf1d1a68d0c65d2b3548d6c` | Claude (`claude-fable-5-2`), QA instance | `b30f4bce…` (candidate, reconstructed from the bundle; published as [PR #68](https://github.com/consensusframework/yang-mills-mass-gap/pull/68), merge `10ae205c…`) | `PASS NO ESCOPO` | 2026-12-21 (clean build 12:05–12:24 UTC) |
| 2 | QA1 report (extracted) | [`reports/RELATORIO_67-QA1.md`](reports/RELATORIO_67-QA1.md) | `0f7335092c5782df7207c8e22bddffbea5def6c545cd031cbf732d16224adab5` | Claude (`claude-fable-5-2`), QA instance | `b30f4bce…` | `PASS NO ESCOPO` (identity, build, the eight axes and the optional challenge PASS; no defect of merit; D-1 to D-3; E-1 to E-4; O-1 to O-3; limits stated) | 2026-12-21 |
| 3 | QA1 declaration matrix (extracted) | [`reports/67_QA1_DECLARATION_MATRIX.tsv`](reports/67_QA1_DECLARATION_MATRIX.tsv) | `14e58acf84047efbc8c92e299f902591c9fa8d301f36cf4980d4e6a19e67a735` | Claude (`claude-fable-5-2`), QA instance | `b30f4bce…` | 220 items (196 `theorem`, 12 `def`, 9 `noncomputable def`, 3 `structure`); 10 re-derived, 79 applied, 10 type-only, 121 read; certificates of the clean build equal to the external `w0` | 2026-12-21 |
| 4 | QA1 test matrix (extracted) | [`reports/67_QA1_TEST_MATRIX.tsv`](reports/67_QA1_TEST_MATRIX.tsv) | `5c7edb4a6825ec85188eb883978f7c92c093fe0798d865dfdbc034bfc4bacb9b` | Claude (`claude-fable-5-2`), QA instance | `b30f4bce…` | 112 own items of the first pass (frozen) plus 6 rows of the second pass, 5 of them reproductions of the constructor's controls marked as not own and 1 an own post-freeze control; `w0`–`w9` positive | 2026-12-21 |
| 5 | QA1 addendum A1 (extracted) | [`reports/ADENDO_67-QA1-A1.md`](reports/ADENDO_67-QA1-A1.md) | `9ce7c747b5d7548998c01522148adeabb5b5103f5aa88988e0ce8685a7eee8ce` | Claude (`claude-fable-5-2`), same QA instance | `b30f4bce…` (the `.olean` of its own rebuild; no new rebuild) | verdict `PASS NO ESCOPO` maintained; seven own formulations corrected (E-1 to E-7); the modality 10/79/10/121 recounted, 10/79/12/119 under the inclusive criterion; the probe `W67A1_Ordem.lean` compiled unchanged (6/6 certificates) | 2026-12-21 (after the freeze; the document carries no date of its own) |
| 6 | QA1 addendum package | [`packages/QA1_67_A1_evidence.zip`](packages/QA1_67_A1_evidence.zip) | `ecbb116e82fefa89bd5007fa08488f1a040740cc61c6ea4d638fc14cf5f31438` | Claude (`claude-fable-5-2`), same QA instance | `b30f4bce…` | n/a (record of item 5: the tape, the probe and the own control with their logs, the unchanged copy of the own test, the commands, the environment and the custody) | 2026-12-21 |
| 7 | Adversarial review (Kimi) | [`kimi/RELATORIO_67-K-ADV.md`](kimi/RELATORIO_67-K-ADV.md) | `c03dcdb70e0dfa57437c1c53472aafe0bde2453f96318d853428195b34661a4a` | Kimi (Moonshot AI) | `b30f4bce…` (candidate, from the bundle) and `d0a907e8…` (base, from the pack) | `PASS NO ESCOPO` (eight axes PASS; the optional challenge refuted in both arms; no defect, no minimal correction required) | 2026-12-21, about 11:30–12:30 UTC (sandbox clock in UTC) |
| 8 | Errata C1 of the Kimi review | [`kimi/ERRATA_67-K-ADV-C1.md`](kimi/ERRATA_67-K-ADV-C1.md) | `760dd048054452b23c4cf3035ce3cb9f41191e1715a12b6a4bdbfcc376550689` | Kimi (Moonshot AI), same instance | applies to item 7 (hash `c03dcdb7…`); the candidate unchanged | no defect in C; the five groups confirmed with rectifications of the reviewer's own report; verdict maintained | 2026-12-21 (tape authorized 2026-12-21; no time of its own) |
| 9 | Errata C2 of the Kimi review | [`kimi/ERRATA_67-K-ADV-C2.md`](kimi/ERRATA_67-K-ADV-C2.md) | `2c75b72e9cf3d8ed5f3379636290fb4b5b75fafec225e96ea3e4ede9fb420f1d` | Kimi (Moonshot AI), same instance | applies to items 7 and 8; the candidate unchanged | position on C unchanged; provenance of the errata recorded; one label and three wordings of C1 corrected; the local-Git deviation of the C1 pass declared | 2026-12-21 (tape authorized 2026-12-21; no time of its own) |
| 10 | Publication report (FITA 67-P) | [`publication/RELATORIO_67-P.md`](publication/RELATORIO_67-P.md) | `0c674a364f56f9b9dca7e38dd20e1709df381639da5393c63856b86e26b4250f` | Claude Code, constructing/publishing instance | `b30f4bce…` → `10ae205c…` | n/a (record) | 2026-12-21 |
| 11 | Publication operational package (the two CI logs) | [`packages/STONE67P_evidence.zip`](packages/STONE67P_evidence.zip) | `0fc4c75a5807658c9e08dd6f85b735082e99e593c4c587328d05513d4c840435` | Claude Code, constructing/publishing instance | runs 564 (checkout `7ed3e647…`, the provisional merge) and 565 (checkout `10ae205c…`) | n/a (record) | 2026-12-21 |
| 12 | Construction report (FITA 67-L) | [`construction/RELATORIO_67-L.md`](construction/RELATORIO_67-L.md) | `9c82e99687002bfd61ab3ca91f3e8170cae1bdfa792c27f09d61bad52dcbd283` | Claude Code, constructing instance | `b30f4bce…` (the candidate it delivered) | n/a (implementer's record, not an audit) | 2026-12-21 |
| 13 | Addendum C1 to the feasibility report (gate 67-A) | [`construction/ADENDO_67-A-C1.md`](construction/ADENDO_67-A-C1.md) | `f10863a83e7fe7d362fe8f9c6f1cf235c9c0e06e15514aac1ff53d2abac4c644` | Claude Code, constructing instance | `d0a907e8…` (the base of the feasibility essay) and the essay's final sources | n/a (record: the five groups of the coordination's reading accepted, three with substitute wording and one additional form change registered) | 2026-12-21 |
| 14 | Errata C1 of the construction record | [`construction/ERRATA_67-L-C1.md`](construction/ERRATA_67-L-C1.md) | `771ec3fff642ed4222f8ce6bb78e06fd5176c401e9439f7363e6be57b0e7d9cf` | Claude Code, constructing instance | `b30f4bce…`; the candidate unchanged | the classification of the five diagnostics, the matrix conventions and the counts corrected; the 45-line comment proposal (later PR #69) reconstituted in memory and accepted with one refinement, not applied | 2026-12-21 |

The hashes of items 1–7 and 10–14 were supplied as references in the
consolidation tape's custody table (`CUSTODIA.tsv`, 14 entries, "informado e
recalculado") and in its transport manifest, and match the files received
and copied here; the hashes of items 8 and 9 are the ones observed and
reconferred by the coordination on reception; none is an independent
attestation by its emitter. SHA-256 of every file of this directory except
the manifest itself: [`SHA256SUMS.txt`](SHA256SUMS.txt) (relative paths;
covers this README, `PROVENANCE.tsv` and the fourteen materials: 16 entries;
no self-inclusion). Machine-readable provenance:
[`PROVENANCE.tsv`](PROVENANCE.tsv) (12 columns, 14 materials).

## The QA1 package and its addendum

`packages/QA1_67_evidence.zip` (126 entries: 114 files and 12 directory
entries, the root `QA1_67_evidence/` counted and 11 below it, with
`controls_rerun/` and its `logs/`, `orig/`, `copy2/`, `copy3/` and `own/`,
and `tests/` with its `attempts/` and their `pre_own_check/`, `try1/` and
`try2/`; internal manifest `SHA256SUMS_67-QA1.txt`,
113 entries — every file of the package except the manifest itself).
Contents: the report, the first-pass freeze (`first_pass_freeze.txt`, 82
entries, SHA-256 `5aaf8c8a…fd21`, 2026-12-21 12:34:28 UTC, and
`PRELIMINARY_CONCLUSIONS_first_pass.md`, before the auditor opened the
constructor's second-pass material at 12:34:35 UTC), the two matrices and
the frozen first-pass test matrix, the environment record (Lean 4.15.0, Lake
5.0.0; manifest `c376bbe9…1227` identical before and after the build; the
nine dependency revisions checked against the manifest; no `lake update`, no
project artefact cache, no constructor or essay `.olean`, no remote
configured), the custody records of the transport and of the bundle (the
candidate reconstructed from the bundle over the base pack, its single
parent, the trees, the diff reconstructed byte-identical to the
constructor's, 143,742 bytes, +2,399/−1 in seven paths, the 146 modules of
the base identical blob by blob), `build_full_clean.log` (single integral
`lake build` from a clean copy, 2026-12-21 12:05:40–12:24:39 UTC, 1,139 s,
exit 0, **152 modules built, 152 distinct names, 0 replayed**, 0 error
lines, 1,509 certificates audited by name and origin — 220 of the six
modules, each exactly once from the module that declares it, at the line of
its command — 0 `sorryAx`; the 1,289 inherited outputs with the same name,
module, line and axiom sets as the Stone 66 QA1 baseline), the certificate
tables, the warning comparison (114 full blocks, identical multiset to the
Stone 66 baseline, **0 in the six new modules**), the hygiene record (no
`sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `attribute`,
`instance`, `opaque`, `unsafe`, macro or silenced linter in the code; one
tactic option, `simp (config := {decide := true})`, four times in
`WilsonPinball`), the census by the README method (152 / 52,821 / 3,025 /
1,509; the regex matching 220 lines in the six modules), `tests/` (`w0`–`w9`
with their logs and `attempts/`: six of the nine files needed a second
attempt, all for elaboration slips of the auditor's own, no statement
changed), and `controls_rerun/` (the constructor's external controls — the
redirected tests `T67L_Tests`, the probe of 299 names, the bridges P1–P9 in
their original and two repaired copies — re-executed on the auditor's bench:
the original failing in Lean on the identifier `hλ`, `λ` being reserved, with
2 parse errors and 3 unsolved goals as consequence, P2 and P3 carrying
`sorryAx` only in that run; copy 2 passing Lean and tripping the
coordination's reader on the qualification of names; copy 3 passing both).
Logs are not duplicated outside the package. The QA1 declaration matrix lists
the 220 declarations with their lines, kinds and printed types, gives the
certificate observed in the auditor's rebuild and in its external `w0`, and
marks each as re-derived, applied, named only in types or read. The log
`build_full_clean.log` of this package is a warning and certificate baseline
accepted by the publication (67-P) and by the coordination's readers for the
four CI logs.

`packages/QA1_67_A1_evidence.zip` (20 entries: 17 files and 3 directory
entries, the root `QA1_67_A1_evidence/` counted and 2 below it, with
`probe/` and `probe/source/`; internal manifest `SHA256SUMS_67-QA1-A1.txt`,
16 entries) contains the addendum, the tape of the addendum, the
coordination's probe `W67A1_Ordem.lean` compiled **without alteration** in a
private directory against the auditor's own test module `w6_pinball`
(unchanged, recompiled against the `.olean` of its own rebuild of the
candidate; no new rebuild) with its raw log and summary (rc=0, 0 errors, 0
warnings, 0 `sorryAx`, six certificates in the triple: `A1_j_preserves_i`,
`A1_draw_i_then_j`, `A1_order_gap`, `A1_three_draws`, `A1_zero`,
`A1_overlap`), the auditor's complementary control `A1_own.lean` (three
certificates in the triple), the commands, the environment, the modality
check `point2_modality.txt` and the custody records. The addendum keeps the
verdict `PASS NO ESCOPO`; its main correction is a label of the auditor's
own: what the report called "first i, then j" is the composition
`K j (K i f) Up`, which forms the function `K i f` first and, as a draw of
configurations, **draws `j` before `i`**. With `a = pK β 12`, `b = pK β 8`
and `p` the marginal of the joint block draw, the three procedures give
`p` (joint), `b + (a − b)·a` (draw `j`, then `i`) and `a` (draw `i`, then
`j`), with **`p < b + (a − b)·a < a`** for `0 < β ≤ 1/40000` and all three
equal to `1/2` at `β = 0` — a prediction of the coordination confirmed in
Lean by the probe. The addendum also delimits `W9` (dependence of `i` and `j`
inside the block given the exterior `Up`, not a correlation between `i` and
`k` nor a covariance under a lattice measure; the two formulas coincide there
through `p = v`, not asserted for `Vm`), recounts the modality (10/79/10/121;
10/79/12/119 when a definition named in the signature of an own example
counts as type-only — `halo` and `FixedOne`), explains how the budget of
`cap_layers` pays a repeated neighbour twice without ever requiring
disjointness (`A1_overlap`: `{i} ∩ N(j) ≠ ∅`, `N(j) ∩ N(i) ≠ ∅`, `|N(j) ∪
N(i)| < |N(j)| + 18`), narrows its D-3 (withdrawing "positive linear
functional", a usual term), and records one linter warning in its own test
`w8` and five expected ones in its negative example of P6 (none in C).

Key results reported by the auditor (not re-executed here): 1,509/1,509
certificates in the clean build and 220/220 in `w0`; the eight axes of its
tape re-obtained by its own tests — **the common share**: `α·P ≤ K`
re-derived from `Z ≤ 1`, `exp(−12β) ≤ bW` and monotonicity, the remainder
exactly `δ·c` on constants, the swapped signs failing on the constant `1` for
`β > 0`, `q 1 ≥ 1` outside the regime; **which law is compared**: the bound
without factor `2` by another route (`α·m(D) ≤ π(D) = 1 − π(Dᶜ) ≤ α·m(D) +
δ`), a strict effect of flipping a neighbour within `δ`, the row sum exactly
`q` on the 18 neighbours of the tested link, the copied exterior
distinguishing whole configurations with gap `1`; **layers**: a `Pair` of two
pointwise evaluations built by hand, the step with `i ∈ t`, the budget redone
from scratch with effective overlap and no independence, `q < 1` reached only
in the limit `r → ∞` of the uniqueness argument; **blocks**: the absorption
order, `KΛ_frozen` false for a link inside the block (own negative), the four
kinds of link of the directed region, `r = 3` losing the hypothesis in the
pinball; **geometry**: the asymmetric displacement of the origin (`0` or `+1`
along the link, `−1`, `0` or `+1` transversally), the box controlling origins
and not endpoints, `inside 2 {i} = star i` with 19 links; **the pinball**: the
fields `12`, `8`, `12`, `12` by own lemmas, the marginal identity redone, the
joint draw distinct from the sequential ones, `first_hit_strict` with
`β > 0` only; **uniqueness** (the central target): an own proof of `μ = ν`
for two abstract DLR probabilities in three steps (the unit block with `E =
univ`, the layered estimate for every `r` then `r → ∞`, the π-system of
local events), and a dependency trace of `FixedOne.unique` and `DLR.unique`
over the whole project reaching neither `HasLocalLaw`, `muInf`, `lam`,
`Code`, `StandardBorelSpace` nor any existence theorem; **covariance**: an
own argument with three named uses of the local law (probability,
single-link invariance, the exterior factor), the bound independent of the
size of the exterior support, and the overlap `t = s = {i}` at `β = 0` giving
a **false** conclusion (covariance `1/4`, ceiling `0`), so the disjointness is
not decorative; and the **optional challenge** (in the sign model, block `two`
over `Up`, `P(A ∩ B) − P(A)P(B) = v·(pK β 12 − v)`, strictly positive for `0
< β ≤ 1/40000` and zero at `β = 0`). The constructor's controls (the 67
tests of the essay, the probe of 299 names, the nine bridges) belong to the
constructor and the coordination and were re-executed by QA1 in its second
pass, which does not change their authorship. All of these are external
tests on the candidate API, not theorems of the repository.

The audit records **three wording imprecisions** in C (D-1: the interior
comment of `WilsonSpatialCovariance.lean` line 45 saying that `HasLocalLaw`
"enters only" through the Stone 66 lemma that pulls `g` out, against the
header of the same module and the elaborated terms, which show three uses;
D-2: "the second entry of `HasLocalLaw`" at line 25, `HasLocalLaw` being a
single proposition, not a structure; D-3: "positive" where zero is admitted,
and "Meta C" against "Goal C"), **four scope points** (E-1: `K_i_Vm_eq_Up`
carries `0 ≤ β ≤ 1/40000` although the equality holds for every `β`; E-2:
`|N i| = 18` exact only in examples, the core using `≤ 18`, as the
constructor declares; E-3: the construction report's "5 errors, all of
syntax" being 2 of syntax and 3 consequent; E-4: the column `module_line`
with two meanings in the constructor's two matrices), **three observations**
(O-1: four `simp (config := {decide := true})` in `WilsonPinball`; O-2: the
Borel route of existence reaches `Code` in the terms, the code route does not
reach Borel; O-3: the README of C identical to that of Version 66, the
headers without model identifier), **the delimitation** (everything under
`Regime`; a spatial estimate by layers of plaquette incidence; at most one
DLR probability without existence hypotheses; exactly one by the two routes
of Versions 65–66; a covariance bound for measures with the local law; no
dynamics, mixing time, spectral gap or continuum limit) and **limitations of
the audit** (121 of the 220 declarations only read, among them `cap_layers`,
`pair_directed`, `fixed_ker`, `cov_core`, `p'_eq`, `v'_eq`,
`marginals_lt`; the re-derivations of axes 7 and 8 following the candidate's
mathematical route with the same Mathlib tools, independent in writing and
dependencies, not in method; the negatives as instances; type equality
between essay and candidate textual; the signature not authenticated; the
frozen test matrix with five axiom cells broken over three lines, corrected
only in the final matrix). Verdict `PASS NO ESCOPO`, maintained by A1. D-1,
D-2 and D-3 are among the comment lines corrected by PR #69; E-3 and E-4 are
taken up by the constructor's errata C1; O-3 is closed by this consolidation.

## Reading the construction report together with the feasibility addendum and the errata C1

`construction/RELATORIO_67-L.md`, `construction/ADENDO_67-A-C1.md` and
`construction/ERRATA_67-L-C1.md` are the **constructor's** report and the
constructor's own addendum and correction; they are preserved as the
implementer's record, cited by the audit and the publication, and are
**not** an independent reproduction. Where the errata corrects, it prevails.

The **report** (2026-12-21) records the reception checks (the three
originals of the feasibility gate byte-identical to the constructor's own
deliverables), the clone at `d0a907e8…`, the promotion of the eight final
sources of the feasibility essay into six modules (the namespace
`LatticeGauge.LocalLimit.Ext.W66.S67` and its sub-namespace `Flip`; English
headers in the pattern of Stone 66; one `#print axioms` per declaration; the
220 declaration blocks byte-identical to the essay's, only imports,
headers, comments and inspections changed; the precisions of the addendum
incorporated in the headers), the directed build (6 built, 0 errors, 0
warnings in the six, 220 certificates with the essay's axiom lists), the
external controls (the 67 tests of the essay redirected to the modules; the
probe of 299 names with printed types and axiom lists equal to the essay's;
the nine bridges P1–P9 of the coordination — the original failing in Lean
because the identifier `hλ` uses the reserved token `λ`, a second copy with
six local renames passing Lean and tripping the coordination's reader on the
qualification of names, a third copy with the inspections moved after `end`
passing both, with statements intact), the clean rebuild in a fresh copy
with only the index diff applied (152 built / 0 project replays, 1,332
dependency replays, 1,509 outputs, 114 blocks identical to the QA1-66
baseline, 0 in the new modules; the coordination's reader PASS), the
README-method counts (152 / 52,821 / 3,025 / 1,509), the commit `b30f4bce…`
with its bundle and diff reconstructed in a third clone, and the package.
The **addendum 67-A-C1** (2026-12-21, to the feasibility report of gate
67-A, which is not in the tree, written before the construction as the tape
required) answers the five groups of the coordination's reading of the
essay: sources and outputs (the prefix `107` of a custody file explained as
the output of a `grep -c` placed before the copied log of the API control
C0, which has 108 names; the line counts; 299 inspected names and 220
declarations to promote), what was compiled and when (three distinct
compilations delimited; the remote re-read during the recompilation; the
index of 29 attempts), the hypotheses in the publication (the entries of
`HasLocalLaw` restated: `fixed_hasLocalLaw` in D1, the F0 bounds, `cov_core`
and `cov_ind_le` in F, the existence routes and corollaries in E; **neither
probability of `FixedOne.unique` or `DLR.unique` enters with `HasLocalLaw`,
`Code` or Borel**; the opening sentence of the covariance module replaced by
the coordination's), layers, quantifiers and form changes (the order of the
quantifiers of `Pair.step`; the additional change from a conjunction to an
intersection in the block hypotheses, registered as equivalent), and what
each control separates (the arithmetic nature of the "erased face" control;
the exact `β` hypotheses of the pinball theorems; the bridges as external
proposals of the coordination, not compiled by it and not attributed to the
essay). All accepted, three with substitute wording. The **errata C1**
(2026-12-21, prompted by the coordination's reading after the delivery)
accepts the precisions: the five diagnostics of the original bridges
reclassified (2 parse errors at the token `λ` and 3 unsolved goals as a
consequence of the cut proof; `sorryAx` only in that invalid run), the two
meanings of the column `module_line` in the two matrices made explicit (the
line of the `#print axioms` command in one, the line of the declaration in
the other), the exclusivity "enters only" at line 45 and "the second entry
of `HasLocalLaw`" at line 25 of `WilsonSpatialCovariance` located as text
inherited from the essay's comments against the corrected headers, the
directed-build counts restated (6 built, 86 project replays, 1,137
certificates, 102 warning blocks visible in the dependency cone), and the
coordination's 45-line comment proposal read, reconstituted in memory over
the six sources (contexts matched, blobs and hashes before and after equal
to the coordination's table, no declaration, inspection, import, namespace,
variable, `omit` or credit line touched) and **not applied** to the
candidate, with one refinement (an explicit "every `x`" at line 17 of
`WilsonBlockComparison`) later adopted in PR #69. Nothing in the addendum or
the errata concerns the proofs or the gates.

## Reading the Kimi review together with its errata C1 and C2

`kimi/RELATORIO_67-K-ADV.md`, `kimi/ERRATA_67-K-ADV-C1.md` and
`kimi/ERRATA_67-K-ADV-C2.md` are **three documents of one review** and are to
be read together, in that order; all are preserved exactly as received, and
no merged or silently corrected version is produced. **The errata C1
prevails over the report on its five groups; the errata C2 prevails over C1
on the label and the three wordings it corrects.** The reviewer identifies
itself as "Kimi (Moonshot AI)", the exact model version not exposed by its
environment; prior exposure to Stones 58–66 is declared and the review is
not blind; its time stamps are given as declared (sandbox clock in UTC): the
review executed on 2026-12-21 between about 11:30 and 12:30 UTC, the two
errata on 2026-12-21 without a time of their own.

The review records: its custody work (the base pack unpacked with
`index-pack`, the bundle verified and unbundled, the detached checkout of
the candidate, six tree hashes recomputed in Python and equal to `git
rev-parse`, the diff byte-identical to the one delivered, `fsck` clean, the
commit object read with its SSH signature present and not authenticated, the
146 previous modules intact), the integral reading of the six modules and of
the interfaces of Stones 65–66 at their points of use, on **eight axes** —
the common share; what the instrument sees; quantifiers and induction;
the meaning of the layers; the undrawn exterior; the pinball; the
circularity of the central target; the spatial separation — a **table of 19
attempts** and where each is blocked (among them a point-mass or asymmetric
base law, a non-commutative group, inverted inequalities, `0/0` at `β = 0`,
two incompatible freezings, a hidden `i ∉ t`, a lost constant in the budget,
layers under-counted, the naive extension of `directed`, independence at
`r = 0`), an independent recomputation of the pinball weights from the faces
(`HΛ(Up) = (0, 12, 12, 20)`, `HΛ(Vm) = (2, 10, 14, 18)`; the four absorption
equations of the candidate matched) and the **optional challenge** "the
third layer" (replace the ceiling `q²` by `q³` for every `β > 0` in the
regime), **refuted in both arms**: the hypothesis of the directed version
fails at `r = 3` in the example, because `k₀ ∈ inside 3 {i}` lies outside the
directed region, and the cubic ceiling is false at small `β`, with a
certified counterexample at `β = 1/400000000` (see C1 for the valid bounds).
Classified findings: no defect, no imprecision of language altering content,
no minimal correction required; the headers' statements of what is not
claimed read as "do not claim". Verdict `PASS NO ESCOPO` on the eight axes
and globally. What could not be confirmed: no Lean execution (the 220
commands not executed; the absence of axioms beyond the triple verified at
source level only); the interfaces with the base checked textually; the
numerical checks are Python arithmetic outside Lean; the SSH signature not
verified.

**The errata C1** (same instance, prompted by the coordination's tape "the
third layer and the direction of the inequalities") confirms its five groups
and rectifies the **report**, keeping the verdict: **(1)** the printed
bounds — a slip in the indexing of the alternating Taylor sums found by the
reviewer itself (odd partial sums below, even above) and the decimal
presentation corrected with outward rounding: at `β = 1/40000`,
`6.24999983·10⁻¹⁰ < Δ < 6.24999984·10⁻¹⁰` and `2.9151253530·10⁻⁵ < q² <
2.9151253531·10⁻⁵` with `Δ < q²` certified between exact fractions; at `β =
1/400000000`, `6.25·10⁻¹⁸ > Δ > 6.24·10⁻¹⁸ > (216β)³ = 1.57464·10⁻¹⁹ ≥ q³`
with `39.69 < Δ/q³ < 39.70`; the exact factorization `Δ = p − p′ = t⁹(1 −
t²)²/(Z₊Z₋)` with `t = e^{−2β}`, hence `Δ ~ β²`, `Δ/q² → 1/46656` and `Δ/q³ →
∞` as `β → 0⁺` (the leading behaviour of this example, not an optimality
claim; the cubic ceiling refuted in this example at small `β`, not for every
`β`; `q₀³` not tested); **(2)** "`Z ≥ e^{−12β}` for every `β`" withdrawn (the
bound holds under `Regime`; the pointwise positivity of the weight holds for
every `β`), the mechanism of the bound without factor `2` corrected to
`R_nonneg` and `R_le` on each remainder (not `abs_R_le`, which would give
`2δ`), `sum_c_le` located (used only in `sum_c_N_le`, not in `cap_layers`),
and the singleton hypothesis `hg` of the negative control named (with the
trivial σ-algebra it is not available; in the sign model singletons are
measurable); **(3)** the budget identity distinguished from the cardinality
estimate (`|b ∪ N i| ≤ |b| + 18` may have slack: with `b = N(j)` inserting
`N(i)` adds 12 links and the budget pays 18 — more, never less; `|N(j) ∩
N(i)| = 6`, `|N(j) ∪ N(i)| = 30 < 36`, reconfirmed independently), the box
reach restated as sharp per link without optimality of the covering
criterion, the axis-5 counterexample completed with effective values (`U = V
= Up`, `e = one i`, `e′ = one j`: both branches of `Pair.step` fail for the
naive extension of `directed`, and the extended ceiling is refuted at `β =
0` by `|1/2 − 1| = 1/2 > 0`; the extension fails in general, which does not
make the original hypothesis necessary instance by instance), and the names
of the signed D2 and D3 versions separated (`gap_KΛ_of_abs` exists; the
signed directed version follows from `pair_directed` and `gap_le_of_abs`
without a declaration of its own); **(4)** the explicit pair {zero measure,
`muInf` of the sign model} showing that uniqueness collapses without the
probability clause, the index universe `Type` of `DLR` with the unit block
sufficing, and the "enters only" comment of line 45 recorded as a slip of
language (of the candidate and, by echo, of the reviewer) without effect on
types or proofs; **(5)** traceability — "byte-identical to the audited 66"
restated as "identical to S66" (the comparison with the Stone 66 candidate
`74a4ed73…` — 145 modules identical and one comment line changed — is the
coordination's record, not re-executable from the transport), the locations
`KΛ_one_eq` at `WilsonBlockLaw.lean:297` and `self_mem_star` at
`WilsonIncidentGeometry.lean:269`, the lakefile change as one glob line
replaced, and the inventory of `decide` in `WilsonPinball` (lines 79–84, 88,
92, 100, 412–413; `simp (config := {decide := true})` at 136, 220, 228, 236).
The errata also confirms independently, after reading the QA1 addendum A1
received as a standalone file with the C1 package, the inversion of the
draw-order label, the three values `p < b + (a − b)·a < a`, the trivial
direction `K (e x) (KΛ e f) U = KΛ e f U`, the algebra of `W9`, `A1_overlap`
and the observation on `P6_null`; C1 labels these as secondary
confirmations, and C2 records that they are confirmations after reading,
not blind discoveries.

**The errata C2** (same instance, strictly documentary) records the
provenance of C1: before the original review no text, summary or file of the
QA1 was in the reviewer's channel (the review is independent of the QA1);
between the review and C1 the QA1 addendum A1 arrived as a standalone file in
the same message as the C1 package, and C1 was written after reading both;
`A1_overlap` and the draw order were recomputed by the reviewer after that
reading with its own machinery built during the original review, `W9` and
`P6_null` checked by algebra and logic, `W2_c_not_exact` only read;
everything C1 records on the five groups of the tape stands without the A1
items. It corrects one label (the 12,040,470-byte transport is the one sent
to the QA1, not an evidence package returned by it) and three wordings of C1
(with the trivial σ-algebra the proposition is well formed and the
hypothesis `hg` is what is not available; the four fields of `Regime`; the
generic truncation estimate "~10⁻⁵²" withdrawn). It **declares a deviation**:
the C1 tape said "no Git, remote, Lean or new general investigation", but the
sandbox had cleared the workspace between turns and the reviewer rebuilt the
checkout from the supplied objects with local Git — read-only, without
remote, without Lean, without writing to C or to the originals — to perform
the rectifications; the line references of C1 come from that reading and,
where C2 supplies overlapping historical copies, agree with them; no
integral transcript of those commands is preserved beyond the session's call
records. In C2 itself no Git, local or remote, was used. The hashes of the
review and of the two errata were measured by the coordination on reception;
they are not presented as independent attestations by the emitter. The
challenge of the auditor (the joint block given `Up`) and the challenge of
the reviewer (the third layer) are distinct arguments and are not conflated
here; the refutation of the uniform cubic ceiling is the reviewer's external
computation, rectified in C1, not a target of C and not a counter-proof of
the directed version, whose hypothesis simply fails at `r = 3` in that
example.

## Publication and correction

`publication/RELATORIO_67-P.md` and `packages/STONE67P_evidence.zip` are
preserved exactly as produced by the publishing instance. The package (66
entries: 53 files and 13 directory entries including the root
`STONE67P_evidence/`, 12 below it, with `00_custodia_insumos/`,
`01_reconstrucao/`, `02_controles_externos/`, `03_push_pr/`, `04_ci_pr/` and
its `ANALISE_PR/`, `05_merge/`, `06_ci_main/` and its `ANALISE_MAIN/`,
`07_comparacoes/`, `08_scripts/` and `09_refs_regras/`; root manifest
`SHA256SUMS.txt`, 52 entries, every file except itself, and a nested manifest
`04_ci_pr/SHA256SUMS.txt`, 8 entries; `00_custodia_insumos/SHA256SUMS.txt` is
the historical input manifest of the 67-P transport, 23 entries, covering
another transport and not this package) contains the two job logs as
obtained through the GitHub API (run 564, job 156974339568, checkout of the
provisional merge `7ed3e647…`; run 565, job 156988050159, checkout of
`10ae205c…`; raw job logs with their time stamps kept), the coordination's
readers `conferir_a1.py` and `conferir67.py` with its reference
`referencia67.json` (read before use; standard library only) and their
outputs (`mapa.tsv`, 1,510 names, and `avisos.json`, 114 blocks; the two
pairs byte-identical to each other), the publishing instance's own reading
of each job, the pre-publication controls (the custody of the fifteen
materials of its transport, the raw log of run 563 of Version 66 —
byte-identical to the coordination's reference — and the constructor's and
the auditor's clean builds), the Git reconstruction of the candidate from
the bundle in a fresh clone with the diff compared byte for byte against the
constructor's and the auditor's, the records of the provisional and
definitive merge objects, the remote state before and after read through the
API (refs, all pages of branches, the 22 tags, the 18 Releases, the Release
`zenodo-v66` as published, the ruleset `22341147` of `main`, the
branch-protection endpoint's 403, the pull request before and after the
merge, the check runs of the head) and the custody records (five files
record local paths of the publishing session's sandbox together with hashes:
paths, not credentials, preserved because the package is kept byte for
byte). The report records the Etapa Zero checks (both verdicts maintained on
the same candidate; the coordination's two controls PASS; the clone at
`d0a907e8…`; the bundle reconstruction), the push of the candidate alone to
`refs/heads/stone67`, PR #68 (whose posted body differs from the prepared
file only by an attribution footer appended on publication), run 564 on the
provisional merge `7ed3e647…` (parents `d0a907e8…` and `b30f4bce…` in that
order, tree of the candidate, empty diff), the pre-merge reconfirmation, the
merge locked on the candidate SHA, run 565 on the merge itself, the final
refs, and the comment correction as pending. **One irregularity of
execution, without effect on the result**: the HTTP response of the merge
request was lost ("connection reset by peer"); the publishing instance
repeated no write and reconstituted the state in read mode
(`05_merge/postmerge_reconstitution.txt`, 17:52:19 UTC: PR #68 `merged =
true`, merge commit `10ae205c…`, `main` at it, parents `d0a907e8…` and
`b30f4bce…`, tree of the candidate, diff from the candidate empty, diff from
the base byte-identical to the candidate's). The first post-merge record
(`05_merge/postmerge.txt`) was written with an empty `H` and contains
invalid commands and spurious results; it is archived intact and
superseded by the reconstitution. A lost connection is not an HTTP success
response; the tree and the two parents of the merge were confirmed also by
the coordination.

**The comment correction** (the D-1 of the coordination's tapes, which
covers the three wording observations D-1 to D-3 of the QA1 report and the
constructor's own errata) was made afterwards by the same instance under a
separate tape and authorization: the patch of the coordination (`D1.patch`,
19,293 bytes, SHA-256
`eebbf6194b27bf98a77bf194e36fc4720c3cdfd4cb29c9da6bddced49682b576`; **45
comment lines** in the six modules — 13 in `WilsonCommonShare`, 7 in
`WilsonLayerEstimate`, 6 in `WilsonBlockComparison`, 6 in `WilsonPinball`, 3
in `WilsonDLRUniqueness`, 10 in `WilsonSpatialCovariance`; the refinement of
the construction errata on line 17 of `WilsonBlockComparison` included on
the same line, so 45 and not 46) applied through the index on a branch from
`10ae205c…`, the commit `0b170e2b1fd0f475059ce076810ec5f334a45618` (single
parent `10ae205c…`; root tree `fb83d5de…`, `Phase3/` tree `60b0748f…`,
`Phase3/LatticeGauge/` tree `d59c9c9e…`, the six blobs `5973cd85…`,
`069a32d3…`, `32d52aaa…`, `8428b0fe…`, `fc4f37ac…`, `d34dc90d…` as predicted
by the coordination), PR #69, run 566 on the provisional merge
`13dfc7844b6b6e26b6ac28bb941b673780500e86`, the merge
`a0500892039a633e315d1518ed8868e3dfb5452e` locked on the head, and run 567 on
the merge: in both runs 152 built / 0 replayed, 114 blocks, 1,512 outputs for
1,510 names, maps and blocks byte-identical to those of runs 564 and 565.
The code with comments removed is identical before and after; no
declaration, type, proof, inspection, import or line number changed, and no
credit line was touched. Its report (`RELATORIO_67-D1-P.md`) and package
(`STONE67D1_evidence.zip`) are the constructor's material, cited by hash in
the consolidation report, and not in the tree. The correction is not a new
revision by the auditors, who examined `b30f4bce…`; the second CI on
`a0500892…` belongs to the editorial phase.

## Precedence and how to read

The Lean modules and the CI logs are the primary evidence; the QA1 packages
are the primary audit record; the reports and matrices are extracted copies;
the Kimi errata C1 prevails over the Kimi report on its five groups and the
errata C2 over C1 on the label and the three wordings it corrects; the
constructor's errata C1 prevails over the construction report on the
classification of the diagnostics, the matrix conventions and the counts;
the construction and publication reports are the implementer's records.
Re-readings after an initial verdict (the auditor's addendum, the reviewer's
errata) do not replace that verdict; they correct the documents and keep it.
Dates are given as the documents give them, with their declared time zones
(all in UTC for this stone). Nothing in this directory asserts a mixing
rate, a spectral gap, a continuum limit or any statement about two different
specifications or about `β` outside `[0, 1/40000]`: Stone 67 proves, for
the Wilson specification of Stone 66 in that regime, a layered bound on the
influence of the exterior, the comparison of block kernels under arbitrary
exteriors, the uniqueness of the DLR probability (at most one without
existence hypotheses; exactly one through the Stone 65–66 routes) and a
spatial covariance bound for measures with the Stone 65 local laws; the
strict response of the pinball is an example in the sign model. Version 66
(commit `d0a907e8…`, tag `zenodo-v66`) is the most recent GitHub Release and
its Zenodo record is recorded as published, as informed by the coordination,
which checked the public record; Stone 67 is later than that snapshot and is
cited by its commits.
