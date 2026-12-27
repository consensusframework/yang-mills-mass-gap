# Stone 68 — independent evidence: QA1 reproduction with its addendum A1, the Kimi adversarial review with its errata C1, the construction report with its feasibility addendum and errata, and the publication record

This directory preserves, byte for byte, the evidence produced around the
Stone 68 candidate `29824ba7a89556405d2552a4c08366db3eb4be35` (see
[`docs/stone68/RESULTS.md`](../../stone68/RESULTS.md)), integrated on `main`
at `690adf64a0d13fe1e3c4dbe99e1f7dabcac5d82f` (PR #72) and followed by the
correction of two comment lines in the header of its module
`WilsonUnitaryReflection.lean` at `9412a7411485297b043cc01b72d8ce208efda1c9` (PR #73): the audit evidence package
of the QA1 reproduction with its report and its two matrices, the auditor's
addendum A1, the adversarial review by Kimi together with its errata C1, the
construction report of the constructing instance together with the addendum
C1 to its feasibility report and its errata C1, and the publication report of
the constructing/publishing instance with its operational package (the two
CI logs of the scientific integration). It follows the organization of
[`docs/audits/stone67/`](../stone67/README.md). The comment correction after
the publication touched only two comment lines of one module (PR #73, merge
`9412a7411485297b043cc01b72d8ce208efda1c9`), whose report and package are the constructor's material cited by
hash and not in the tree. No complementary execution on a third platform was
received for this stone, and Gemini did not participate. The QA1 package is
the primary record of the audit; the report and the matrices are extracted
here only for reading convenience and are byte-identical to the copies
inside the package; the addendum A1 was delivered standalone and has no
package of its own. Nothing in this directory is a Lean module: the packages
contain disposable test files, build and CI logs, maps and matrices, and none
of it enters the `LatticeGauge` library, the `lakefile.toml` globs or the CI
build.

The reports are in Portuguese, as written by their authors (the QA1 matrices
are in English); they are not translated, normalized or edited. The
constructor's packages (`STONE68L_evidence.zip`, 546,275 bytes, SHA-256
`17a9e6f36c1879613e18924193ccddf3bad8d3ebb412814667f430aa03295844`, internal
manifest 96/96; the bundle `stone68_candidate.bundle`, 36,309 bytes, SHA-256
`57316de9e227271fdfae668389e178693fbf4ca50877f9e201ceefe4110efd0f`, and the
diff `stone68_candidate.diff`, 146,337 bytes, SHA-256
`28b9c63175740e3247c8b1514727c369a69535d828bbb12dc2e099d28b32628a`,
delivered standalone and anchored by hash inside the package; the
feasibility report `RELATORIO_68-A-VIABILIDADE.md`, 13,152 bytes, SHA-256
`678b0ceb89298d6ac5ba9c681159a94388c0d94b170e643e7ea986c5281cd448`, with its
package `STONE68A_evidence.zip`, 534,054 bytes, SHA-256
`e9c07a05434757ee7cad48777895bbd75bdc751d277887291907addb5d076602`; and the
reports and packages of the comment correction and of this consolidation)
are **not** part of this collection: they are the implementer's material; the
audit, the review and the publication cite them by hash. The transport
packages prepared by the coordination for the reviewer, the auditor, the
publishing instance and this consolidation, the coordination's control
scripts, reference files, bridges and private notes are not public documents
and are not in the tree; the package `packages/STONE68P_evidence.zip`
contains the coordination's reader `conferir68.py` and its custody script as
they were used by the publication, and does not contain the coordination's
private note.

## Who did what, and how independent it is

| Role | Who | Instance / family | Method | Independence |
|---|---|---|---|---|
| Scientific architecture and review | GPT Astra / Can (AI model) | different model family from the constructor | tapes (feasibility 68-A on the Version 67 base, 2026-12-22; construction 68-L with the addendum 68-A-C1; 68-L-C1; integration 68-P; the comment correction 68-D1-P and this consolidation 68-DOC-P); reading of the modules, the reports, the packages and the logs; conference of Git objects and publication metadata; the API control C0, the Lean prototypes `C1_Reflexao`, `C2_Costura`, `C3_Previsao` and `C4_Fotografia` of the feasibility tape (abstract prototypes adapted by the constructor, not compiled by the coordination) and the Python controls of the mirror geometry, the S₃ word, the sign photograph and the finite block with interaction; the ten Lean bridges P1–P10 proposed to the constructor; the readers and validation scripts used by the publication, the correction and the consolidation; the two-line comment patch D-1 | no Lean build of its own; reads and cross-checks; the observations that prompted the reviewer's errata, the auditor's addendum and the constructor's addendum and errata |
| Construction, publication and correction | Claude Code (AI model, constructing instance; the Stone 68 module headers credit "Claude Code (constructor instance)" without a model identifier, as accepted by the coordination; the project credits record the model family) | one instance (one session) with an executable Lean bench | the feasibility essay of gate 68-A (2026-12-22, on Version 67: eight files promoted to production (including the optional `U(n)` specialization) and a test file, 351 names in an integrator, a clean recompilation with 0 errors and 0 warnings), the addendum 68-A-C1, the Lean promotion of the eight modules with a directed build, the 76 external tests redirected to the production modules, the probe of 351 names, the ten bridges of the coordination compiled unchanged, an integral rebuild of the 160 modules in a fresh copy, local commit and bundle (gate 68-L, 2026-12-22), one errata to its construction record (68-L-C1, 2026-12-27), the publication 68-P (push, PR #72, two CI logs, merge), the comment correction (PR #73) and this consolidation | the implementer; its reports are records, not audits; the tests and bridges it ran are external controls, not theorems of the tree |
| QA1 reproduction and addendum | Claude (AI model), separate auditing instance, session model id `claude-fable-5-2` as the report declares (the same session that issued the Stone 60–67 audits) | **distinct instance and bench; same model family as the constructor** | reproduction by execution (the candidate reconstructed from the bundle over the base pack in an isolated repository without remote; elan, Lean 4.15.0 and the nine dependencies reinstalled at the manifest revisions, no `lake update`; no constructor or essay `.olean`; 160 modules built, 0 replayed, exit 0, 1,313 s; own reader of the 1,784 certificates against the authenticated Stone 67 reference; own tests in nine files with 111 named declarations and 15 anonymous examples, 111 individual certificates; first pass frozen before the second pass; by declaration 26 re-derived, 117 applied, 10 named only in types, 122 read); the addendum A1 narrows four of its own formulations (the three symmetries are sufficient for the kernel transport, their necessity was not tested for the kernel; of 19 items labelled negative controls, 6 remove a hypothesis of a statement of the candidate, 4 completely and 2 with a reservation; the independence of the challenge concerns the closed halves that share the plane; the matrix errata counts 3 lines and 6 cells), withdraws its "not testable" claim about non-injective blocks and its observation O-3, and keeps the verdict | prior exposure declared, not blind (audits of Stones 60–67 in the same conversation; the modules read before the tests were written); the model family is the constructor's; the signature not authenticated; 122 declarations only read; the Python controls not executed; the remote not consulted |
| Adversarial review and errata | Kimi (Moonshot AI), as the documents identify the reviewer; the exact model version is not exposed by its environment | **different model family** from the constructor, the QA instance and the architect | review by reading and mathematical analysis of the eight modules in full (2,384 lines) and of the interfaces consumed, with own custody checks (the base pack indexed, the bundle verified, the trees recomputed, the diff reconstructed byte-identical, `fsck` clean) and own exact recomputations in Python (free-group reduction of the reflected word, height sweep of admissible faces, the 2¹² sign configurations); eight attempted refutations, all failed; the optional challenge resolved in both arms; the errata C1 rectifies its inventory wording ("400 intact" → "399 identical, `lakefile.toml` changed"), re-proves the plane arm with a common support `s ∪ t` (and by the factor `√(D² − h²)`) and justifies the out-of-plane counterexample `f = h = Y` in the measure itself | no Lean execution; identity of Git objects by hash, no authentication of the signature; no prior access to the target; point 3(b) of its errata C1 lists the values of `X, Y, Z, F, H` as `{±1, 0, 2}`, where `F` takes values in `{−2, 0, 2}` and the combined range is `{−2, −1, 0, 1, 2}` (`F = −2` when `X = 1`, `Y = −1`), a precision of the coordination that does not affect the finiteness used or the one-link proof |
| Human coordination | Jucelha Carvalho | — | coordination, custody of credentials, relay of the materials, publication decisions, the manual publication of Version 67 (GitHub Release `zenodo-v67`, 2026-12-22, and the Zenodo deposit); in this round, the conference of the packages, the reports and the logs together with the architect, and the authorization of the two pull requests of the integration and the comment correction and of the documentation | human coordinator; not a Lean reviewer |

## Index

| # | Document | Path | SHA-256 | Producer | SHA examined | Literal verdict | Date |
|---|---|---|---|---|---|---|---|
| 1 | QA1 evidence package | [`packages/QA1_68_evidence.zip`](packages/QA1_68_evidence.zip) | `0751e7295dd5ebd38d17bf3a8f05ed08c30fcc3b5db33ffa53878a5896f048cd` | Claude (`claude-fable-5-2`), QA instance | `29824ba7…` (candidate, reconstructed from the bundle; published as [PR #72](https://github.com/consensusframework/yang-mills-mass-gap/pull/72), merge `690adf64…`) | `PASS NO ESCOPO` | 2026-12-27 (clean build 10:12–10:34 UTC) |
| 2 | QA1 report (extracted) | [`reports/RELATORIO_68-QA1.md`](reports/RELATORIO_68-QA1.md) | `53982fd1182a68716b30a8f801ef2771149e6d11dd7942c659dfe42a598277e4` | Claude (`claude-fable-5-2`), QA instance | `29824ba7…` | `PASS NO ESCOPO` (identity, build, the eight axes and the optional challenge PASS; one comment imprecision D-1; O-1 to O-3; limits stated) | 2026-12-27 |
| 3 | QA1 declaration matrix (extracted) | [`reports/68_QA1_DECLARATION_MATRIX.tsv`](reports/68_QA1_DECLARATION_MATRIX.tsv) | `c46f918c48de4c37094f178daeb3ccbe4261820b2efaf7e59587c7d08ad8656d` | Claude (`claude-fable-5-2`), QA instance | `29824ba7…` | 275 items (236 `theorem`, 20 `def`, 16 `noncomputable def`, 3 `scoped instance`); 26 re-derived, 117 applied, 10 type-only, 122 read; certificates of the clean build equal to the external `w0` | 2026-12-27 |
| 4 | QA1 test matrix (extracted) | [`reports/68_QA1_TEST_MATRIX.tsv`](reports/68_QA1_TEST_MATRIX.tsv) | `611ec0fc921df10148eef40f491496ab4b086e81aef2a0cdfada78ac4bb9e9c6` | Claude (`claude-fable-5-2`), QA instance | `29824ba7…` | 126 rows of the first pass (frozen) plus 15 rows of the second pass labelled as external controls or conferences; `W1`–`W9` positive | 2026-12-27 |
| 5 | QA1 addendum A1 (standalone) | [`reports/ADENDO_68-QA1-A1.md`](reports/ADENDO_68-QA1-A1.md) | `37e40813466adfb012f42713e2d65d70fac02de808d55dd41395f46fbf598e1e` | Claude (`claude-fable-5-2`), same QA instance | `29824ba7…` (no new build) | verdict `PASS NO ESCOPO` maintained; four formulations narrowed, the "19 negative controls" delimited to 6 + 13, the matrix errata completed (3 lines, 6 cells), the "not testable" claim and the observation O-3 withdrawn | 2026-12-27 |
| 6 | Adversarial review (Kimi) | [`kimi/RELATORIO_68-K-ADV.md`](kimi/RELATORIO_68-K-ADV.md) | `8a1ddde77cf958e1ebcfd0fd90e51ccd876bd75364d053aff3bb4bfef330fa2d` | Kimi (Moonshot AI) | `29824ba7…` (candidate, from the bundle) and `cd862831…` (base, from the pack) | `PASS NO ESCOPO` (eight axes PASS; the optional challenge proved for plane factors and refuted outside the plane; one imprecision of language in a header comment) | 2026-12-27 (UTC) |
| 7 | Errata C1 of the Kimi review | [`kimi/ERRATA_68-K-ADV-C1.md`](kimi/ERRATA_68-K-ADV-C1.md) | `4cb30d4bf294734a73e3c09e94838feeb016f7bdc829c36dcfc4ee8a269b5644` | Kimi (Moonshot AI), same instance | applies to item 6 (hash `8a1ddde7…`); the candidate unchanged | the three points accepted; verdict maintained; the values listed in its point 3(b), `{±1, 0, 2}`, omit the value `−2` of `F` (precision of the coordination, recorded here) | 2026-12-27 (UTC) |
| 8 | Publication report (FITA 68-P) | [`publication/RELATORIO_68-P.md`](publication/RELATORIO_68-P.md) | `f62937b4a35f1722d3029e3181d9b84158d4d5d7b4f9fa74c56d51f052281caf` | Claude Code, constructing/publishing instance | `29824ba7…` → `690adf64…` | n/a (record) | 2026-12-27 |
| 9 | Publication operational package (the two CI logs) | [`packages/STONE68P_evidence.zip`](packages/STONE68P_evidence.zip) | `4b9d73e38f1aea0a74c560ea071ba35ca9f0ab6bbe14f76b6d3a8ea026d87b62` | Claude Code, constructing/publishing instance | runs 572 (checkout `90504689…`, the provisional merge) and 573 (checkout `690adf64…`) | n/a (record) | 2026-12-27 |
| 10 | Construction report (FITA 68-L) | [`construction/RELATORIO_68-L.md`](construction/RELATORIO_68-L.md) | `9f44f28d072fe654c6f2cee61416b90cda2dbd0ec67710bc814821d3d0699cb2` | Claude Code, constructing instance | `29824ba7…` (the candidate it delivered) | n/a (implementer's record, not an audit) | 2026-12-22 |
| 11 | Addendum C1 to the feasibility report (gate 68-A) | [`construction/ADENDO_68-A-C1.md`](construction/ADENDO_68-A-C1.md) | `28f09662402592e11ce234445b8a91e1d40517cd1c6fa93ed5aaffa2318d207c` | Claude Code, constructing instance | `cd862831…` (the base of the feasibility essay) and the essay's final sources | n/a (record: the five groups of the coordination's reading accepted with evidence) | 2026-12-22 |
| 12 | Errata C1 of the construction record | [`construction/ERRATA_68-L-C1.md`](construction/ERRATA_68-L-C1.md) | `75f44307c6bf18d3e6ad1fd43e7b43c3b7597bbc4944966254e128c9eda00753` | Claude Code, constructing instance | `29824ba7…`; the candidate unchanged | the standalone bundle and diff recorded; the wording `r ≠ k` of the bridge P1 and the count of T5 (5 + 1 + 2) corrected; the comment patch D-1 found correct and prose-only (later PR #73) | 2026-12-27 |

The hashes of the twelve items were supplied as references in the
consolidation tape's custody table (`CUSTODIA.tsv`, 12 entries, recalculated
by the coordination) and match the files received and copied here; the six
construction and publication items are byte-identical to the frozen
originals of the constructing/publishing instance; none of the hashes is an
independent attestation by its emitter. SHA-256 of every file of this
directory except the manifest itself: [`SHA256SUMS.txt`](SHA256SUMS.txt)
(relative paths; covers this README, `PROVENANCE.tsv` and the twelve
materials: 14 entries; no self-inclusion). Machine-readable provenance:
[`PROVENANCE.tsv`](PROVENANCE.tsv) (12 columns, 12 materials).

## The QA1 package and its addendum

`QA1_68_evidence.zip` (412,034 bytes; 156 entries = 145 files + 11 directory
entries, the root `QA1_68_evidence/` counted; internal manifest
`SHA256SUMS_68-QA1.txt` 144/144, no self-inclusion; the first-pass freeze list
`first_pass_freeze.txt`, 121 entries as the report states) contains the report, the two matrices, the
custody records (`custody_package.txt`, `git_reconstruction.txt`,
`baseline_authentication.txt`, `environment.txt`, `deps_fetch.log`,
`deps_revisions.txt`), the integral build log `build_full_clean.log` with its
counts, the hygiene census of the eight modules, the auditor's nine test files
with their attempts and logs, the reconstructed diff
`diff_reconstruido_68.patch` (byte-identical to the constructor's
`stone68_candidate.diff`), and the second-pass records (custody, promotion
name by name, the five groups of the constructor's addendum, the
constructor's logs read with the auditor's readers, and the constructor's
three controls re-run on the auditor's own `.olean` of the candidate with
byte-identical outputs). The report's verdict is **PASS NO ESCOPO** on each
of the eight axes (plane and orientation; transport of the law; photograph of
the plane; seam; gain; nullity; signs; `U(n)`) and on the optional challenge
(the events `{F = 0}` and `{Θ F = 0}` are the same event `{X = −1}` of
probability `1/2`; their intersection has probability `1/2` against the
product `1/4`). Its single finding, D-1, is the comment imprecision of the
header of `WilsonUnitaryReflection.lean` corrected by PR #73; its
observations O-1 (the README of the candidate still at Version 67) and O-2
(`Adm` not needed for the height bounds, needed for `faceLinks_ρP`) are not
defects, and O-3 was withdrawn by the addendum.

The addendum A1, a documentary return of the auditor on three points of the
coordination's reading, keeps the verdict and corrects the auditor's own
wording: the three symmetries are **sufficient** for the kernel transport
(`KΛ_reflect`, re-derived in `W2_KΛ_reflect_own`) and their individual
necessity for the kernel was not tested (the necessity shown concerns the
word identity, `W2_char_hyps_necessary`, and the base replacement,
`W2_inv_needed`; in degenerate cases — empty block, `β = 0`, groups with
`g⁻¹ = g` — the hypotheses are not needed); of the 19 items labelled negative
controls, 6 remove a hypothesis of a statement of the candidate
(`W1_adm_needed`, `W2_inv_needed`, `W3_pos_needed`, `W6_sep_needed`
completely; `W4_pos_needed` and `W1_Theta_moves` with a reservation) and 13
are witnesses, discriminators or general impossibilities; the independence
shown in the challenge is between readings of the two **closed** halves,
which share the plane, and passes entirely through the plane reading `X`;
the reclassification of three definitions after the freeze changes 3 lines
and 6 cells of the declaration matrix; the claim that the non-injective case
of `updF` is "not testable" is withdrawn (an argument that `θ_updF` may not
need injectivity is recorded as an uncompiled hand computation, not a
result); and the observation O-3 is withdrawn (`T5_A_zero` is a geometric
auxiliary and the constructor's count of five estimate cases was right).

## Reading the construction report together with the feasibility addendum and the errata C1

The construction report (FITA 68-L, 2026-12-22) records the promotion of the
eight files of the feasibility essay to production modules (bodies
byte-identical to the frozen sources outside the headers, the imports, three
`instance` → `scoped instance` prefixes and four removed `example`s), the
directed build of the eight (129 modules built including the eight, 0
replayed, 0 warnings in the eight, 275 certificates equal name by name to the
clean build of the essay), the two controls generated by the coordination's
script (the 76 tests and the probe of 351 names, both with 0 errors and 0
warnings; the probe byte-identical in names, types and axiom lists to the
clean integrator of the essay), the ten bridges P1–P10 compiled unchanged
against the production modules (all within the triple), the integral rebuild
of the 160 modules in a fresh copy of Version 67 with only the final diff
applied (0 errors, 114 inherited warning blocks as a multiset, 1,784 = 1,509
+ 275 certificates with the 1,509 old ones identical in module, line and
axiom set, 0 `sorryAx`), and the single local commit `29824ba7…` with its
bundle, verified and reconstructed in a second clean clone. The addendum
68-A-C1 answers, before the promotion, the five groups of the coordination's
reading of the feasibility essay. The errata 68-L-C1 (2026-12-27) corrects
three documentary points of these records: the bundle and the diff were
delivered standalone, anchored by hash inside the package, and not embedded
in it as the tape had asked; the phrase "raios `r ≠ k`" describing the bridge
P1 was a wording error (the two radii are independent and universally
quantified, `r = k` included); and the T5 section of the tests has 5 + 1 + 2
declarations (five applications of the estimate, one geometric auxiliary,
two applications of the gain bound). It also found the coordination's comment
patch D-1 correct and prose-only, with an alternative wording for the line
width; the patch was applied as supplied by PR #73.

## Reading the Kimi review together with its errata C1

The review (2026-12-27) reads the eight modules in full, reconstructs the
candidate from the bundle and the base pack, recomputes the diff byte for
byte, and attempts one refutation per axis: the literal inverse word without
conjugation (false in the free group; the conjugate is `reflected_word_group`
and the two character hypotheses are declared, not deduced); a non-symmetric
single-link law breaking `J` (the inversion invariance is hypothesised);
comparing `U` directly with `planeOnly U` (the candidate uses the splice);
independence smuggled into the seam (only the two exclusions and the local
law are used); an inflated error or an empty infimum (original blocks,
`ε²`, greatest lower bound without a minimiser); division by the diagonal
(the discriminant is used); an unjustified enumeration in the sign model
(the one-link cancellation is used; the reviewer's own enumeration of 2¹²
configurations confirms every moment); and extrapolation to `SU(n)`, a gap or
the continuum (none found). All eight failed; the optional challenge was
proved for plane factors and refuted outside the plane (`f = h = Y`:
`B(Y, Y) = 0` but `B(Y·Y, Y·Y) = B(1, 1) = 1`). The errata C1 accepts three
points of the coordination's reading: the inventory wording ("400 intact")
becomes "399 identical and `lakefile.toml` changed, eight additions, 152
modules intact"; the plane arm of the challenge is re-proved with the common
support `s ∪ t` in both approximations, and independently by the plane
factor `√(D² − h²)` and the positivity of the diagonal; the out-of-plane
counterexample is justified in the measure itself by the one-link
cancellation (`E[Y Z] = 0` for every measure with the local law at `β = 0`),
the enumeration being a confirmation and not the proof, and "fails in
general" is distinguished from "fails for every `h`". Its §8 flags the comment imprecision D-1 of the header
(line 29), and point 3(d) of the errata accepts the coordination's precision
on the use of `[NeZero n]`. One precision of the coordination to point 3(b)
of the errata is recorded here and not written into the original: `F = (1 + X) Y` takes values in `{−2, 0, 2}`; the combined range of
`X, Y, Z, F, H` is `{−2, −1, 0, 1, 2}` (`F = −2` when `X = 1` and
`Y = −1`), not `{−1, 0, 1, 2}`; the finiteness used by the argument and the
one-link proof are unaffected.

## Publication and correction

The publication report (FITA 68-P) and its package record the four writes of
the scientific integration (push of the exact object C to `stone68`, PR #72,
the merge locked to the SHA of C, nothing else), the two CI runs read in full
(run 572 on the provisional merge `9050468956cd9b45b40360dd8eacf17a64f1aabf`
with parents `cd862831…` and `29824ba7…` and the tree of C; run 573 on the
merge `690adf64…`), both with 160 modules built and 0 replayed, 0 errors, 114
inherited warning blocks and none in the eight new modules, 1,787 axiom
outputs = 1,784 in-file commands + 3 of the workflow step for 1,785 distinct
names, 29 empty lists, every list a subset of the three standard axioms and
no `sorryAx` in any certificate, the maps and warning files of the two jobs
byte-identical; the published PR body differed from the supplied body only by
an automatic attribution footer, recorded without inferring its origin. The
comment correction (PR #73, merge `9412a7411485297b043cc01b72d8ce208efda1c9`, two comment lines of
`WilsonUnitaryReflection.lean`, blob `cfcb6e83…` → `437defce…`, `+2/−2`, no
declaration or inspection line moved) and this consolidation are later than
the audited candidate and were not re-examined by the auditors; their reports
and packages are the constructor's material cited by hash.

## Precedence and how to read

The Lean modules and the CI logs are the primary evidence; the QA1 package
is the primary audit record; the report and the matrices are extracted
copies; the auditor's addendum A1 prevails over the QA1 report on the
formulations it corrects; the Kimi errata C1 prevails over the Kimi report
on its three points, and the coordination's precision on the values of `F`
is recorded here without altering either; the constructor's errata C1
prevails over the construction report and the feasibility addendum on the
points it corrects; the construction and publication reports are the
implementer's records. Re-readings after an initial verdict (the auditor's
addendum, the reviewer's errata) do not replace that verdict; they correct
the documents and keep it. Dates are given as the documents give them, with
their declared time zones (UTC for the audit and the review; the
coordination's tapes are dated in Florianópolis). Nothing in this directory
asserts transfer dynamics, a transfer matrix, an Osterwalder–Schrader
reconstruction, a spectral gap, a continuum limit or any statement about
`β` outside `[0, 1/40000]`, about `SU(n)` or about `HasLatticeMassGap`:
Stone 68 proves, for the Wilson specification of Stones 66–67 in that regime
and under three explicit symmetries of the single-link law and the
character, that the reflected form is symmetric and positive semidefinite on
bounded local observables of the closed positive half, that the infimum of
the quadratic risk over plane predictors is `E[f²] − B(f, f)` and the gain
over the mean is the reflected covariance, with the two-sided covariance
bound under layer separation, and exhibits in the sign model at `β = 0` an
observable whose reflected form vanishes while its modulus is a plane
variable; the auditor's and reviewer's external controls are not theorems of
the tree. Version 67 (commit `cd862831…`, tag `zenodo-v67`) is the most
recent GitHub Release and its Zenodo record is recorded as published, as
informed by the coordination; Stone 68 is later than that snapshot and is
cited by its commits.
