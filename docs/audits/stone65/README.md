# Stone 65 — independent evidence: QA1 reproduction with its addendum A1, the Kimi adversarial review with its errata, the construction report with its feasibility addendum and errata, and the publication record

This directory preserves, byte for byte, the evidence produced around the
Stone 65 candidate `7beefe015f4cec81b0cb653385d5e12acacb77be` (see
[`docs/stone65/RESULTS.md`](../../stone65/RESULTS.md)), integrated on `main`
at `d947cf40140bf0917a95efa8166fb162e266ab65` (PR #60) and followed by the
three-line comment correction `e971784bf4a530aed3578d9367e078b8dd65e409`
(PR #61): the audit evidence package of the QA1 reproduction with its report
and its two matrices, the auditor's addendum A1 with its package, the
adversarial review by Kimi together with its errata C1, the construction
report of the constructing instance together with the addendum C1 to its
feasibility report and its errata C1, and the publication report of the
constructing/publishing instance with its operational package (the two CI
logs of the scientific integration). It follows the organization of
[`docs/audits/stone64/`](../stone64/README.md), with two differences: the
constructor's record carries one errata (C1, on its own construction report
and its reader of certificates), not two; and the comment correction after
the publication touched three comment lines of two modules (PR #61, merge
`e971784bf4a530aed3578d9367e078b8dd65e409`), whose report and package are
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
constructor's packages (`STONE65L_evidence.zip`, 581,396 bytes, SHA-256
`7a416383b0d95bd28654793d2e5ae75bf98fa65d2f2967af5a26f5e1f00d52ce`, internal
manifest 118/118, with its bundle `stone65_candidate.bundle`, 24,034 bytes,
SHA-256 `2eb8b4fa7b9c3ba4a4bed5cbcd86a8ed7e721f6109acdec8b51d028ba75928a9`,
its diff `stone65_candidate.diff`, 94,260 bytes, SHA-256
`4448a0407a032e00ad45b8c902e93908b7673525ed31a2ead352ecbdfaaaa42e`, the
matrices, the logs, the tests used and the five production files; the
feasibility report `RELATORIO_65-A-VIABILIDADE.md` with its package
`STONE65A_evidence.zip`; and the report and package of the comment
correction) are **not** part of this collection: they are the implementer's
material; the audit, the review and the publication cite them by hash. The
transport packages prepared by the coordination for the reviewer, the
auditor, the publishing instance and this consolidation, the coordination's
control scripts and reference files, the screenshots and the private
interface identifiers are not public documents and are not in the tree.

## Who did what, and how independent it is

| Role | Who | Instance / family | Method | Independence |
|---|---|---|---|---|
| Scientific architecture and review | GPT Astra / Can (AI model) | different model family from the constructor | tapes (feasibility 65-A on the Version 64 base, 2026-12-17; construction 65-L with the addendum 65-A-C1; 65-L-C1; integration 65-P; the comment correction 65-D1-P and this consolidation 65-DOC-P); reading of the modules, the reports, the packages and the logs; conference of Git objects and publication metadata; the Lean bridges P1–P6 proposed to the constructor and the controls `muCorr` and `A1_preserves_rectangle` proposed to the auditor; the prototype `C1_Cantor.lean` of the coding route; the observations that prompted the reviewer's errata and the constructor's addendum and errata; the readers, reference files and validation scripts used by the publication, the correction and this consolidation; the three-line comment patch; no Lean build of its own | architect; not an auditor |
| Construction, publication and correction | Claude Fable 5.1 (AI model) in Claude Code | one instance (one session) with an executable Lean bench | the feasibility essay of gate 65-A (2026-12-17, on Version 64: seven private files, 237 explicit declarations, an integrator of 248 names), the addendum 65-A-C1, the Lean promotion of the five modules with a directed build, the external tests of the essay redirected to the candidate, a probe of 248 names, the six bridges of the coordination, a clean rebuild of the 140 modules, local commit and bundle (gate 65-L, 2026-12-17), one errata to its construction record after the audit (65-L-C1, 2026-12-18), then push, pull request, merge and CI follow-up (65-P, 2026-12-18), the comment correction in a second pull request (65-D1-P) and this consolidation, in the same instance | the constructor; its construction, publication and correction reports are the implementer's records, not audits |
| QA1 reproduction and addendum | Claude (AI model), separate auditing instance, session model id `claude-fable-5-2` as the report declares (the same session that issued the Stone 60–64 audits) | **distinct instance and bench; same model family as the constructor** | reproduction by execution (the commit reconstructed from the bundle in an isolated repository without remote; dependencies from the cache of its earlier audits, 9/9 revisions checked, no `lake update`; no constructor artifact used; 140 modules built, 0 replayed, exit 0, 829 s; own reader of the 1,017 certificates; own tests u0–u9, 136 theorem outputs, 27 definitions and 20 anonymous examples summed per file, written before the second pass; the constructor's tests re-executed); conclusions frozen before the second pass; an addendum A1 executing two controls proposed by the coordination on an artificial correlated law, recording two header imprecisions of the candidate and correcting five formulations of the report | **not blind** (prior exposure to the earlier stones declared; the tape, the custody files, the five modules and the commit message read beforehand); not a different model family; not human review |
| Adversarial review and errata | Kimi (K-ADV), as the documents identify the reviewer; the errata names the model "Kimi K3 (Moonshot AI)" | **different model family** from the constructor, the QA instance and the architect | review by reading and mathematical analysis of the five modules in full and of the interfaces consumed, with own custody checks (the base pack and the bundle reconstructed offline; the six trees recomputed in Python and cross-checked against `git rev-parse`; the diff byte-identical; `fsck` clean; the base compared by blobs with the Stone 64 commit it had audited); seven axes of its tape and an optional challenge; **no Lean execution**; one errata by the same instance, prompted by the coordination's tape, accepting six corrections of its own report and keeping the verdict | **not blind** (the tape disclosed the target; the reviewer took part in the Stone 58–64 reviews); reading only; the SSH signature not verified; did not consult the QA1 or the constructor's tests and logs (excluded by its tape) |
| Human coordination | Jucelha Carvalho | — | coordination, custody of credentials, relay of the materials, publication decisions, the manual publication of Version 64 (GitHub Release `zenodo-v64`, 2026-12-17); in this round, the conference of the packages, the reports and the logs together with the architect, and the authorization of the two pull requests | human coordination is not specialized human mathematical review of the proofs, which is not documented at this stage |

Claude Code is the execution environment; Claude Fable 5.1 is the model of
the constructing instance, and `claude-fable-5-2` is the session model id the
auditing instance declares for itself. No Lean execution is attributed to GPT
Astra / Can, to Kimi or to the coordination. The historical credits of "Kimi
3", "Kimi K3" and "Kimi (Moonshot AI)" are preserved as written; the Stone
60 to 65 documents identify the reviewer as "Kimi (K-ADV)", the Stone 65
errata adds "Kimi K3 (Moonshot AI)" as the only version known to it, and no
build or version is inferred beyond that. The signature embedded in the
candidate commit was observed by the auditor and by the reviewer; neither
authenticated it.

## Index

| # | Document | Path | SHA-256 | Producer | SHA examined | Literal verdict | Date |
|---|---|---|---|---|---|---|---|
| 1 | QA1 evidence package | [`packages/QA1_65_evidence.zip`](packages/QA1_65_evidence.zip) | `fe715bd0fdfc49df70261a30867ad967080e3404a7a9ef4b6f8159466eab0940` | Claude (`claude-fable-5-2`), QA instance | `7beefe01…` (candidate, reconstructed from the bundle; published as [PR #60](https://github.com/consensusframework/yang-mills-mass-gap/pull/60), merge `d947cf40…`) | `PASS NO ESCOPO` | 2026-12-17 (clean build 22:55–23:09 UTC) |
| 2 | QA1 report (extracted) | [`reports/RELATORIO_65-QA1.md`](reports/RELATORIO_65-QA1.md) | `dd4aa07abf336760980078d6b9697a11a5f77a786f3a2f7f57eaf10d8051a92e` | Claude (`claude-fable-5-2`), QA instance | `7beefe01…` | `PASS NO ESCOPO` (custody, execution, the seven axes and the second pass PASS; 0 defects; L-1 to L-3; D-1 to D-3; A-1 to A-7) | 2026-12-17 |
| 3 | QA1 declaration matrix (extracted) | [`reports/65_QA1_DECLARATION_MATRIX.tsv`](reports/65_QA1_DECLARATION_MATRIX.tsv) | `7b5bfbdd98763e50a8b59919dc011ebacfb3e0f139382aaaa6e6841f999c8386` | Claude (`claude-fable-5-2`), QA instance | `7beefe01…` | 164 items (135 `theorem`, 11 `def`, 9 `noncomputable def`, 4 `abbrev`, 3 `instance`, 2 `structure`); 50 re-derived, 60 applied, 54 read; certificates of the rebuild and of u0 | 2026-12-17 |
| 4 | QA1 test matrix (extracted) | [`reports/65_QA1_TEST_MATRIX.tsv`](reports/65_QA1_TEST_MATRIX.tsv) | `59e82d14af7f43c083850eabd178e0190079abac6d39996f350eef4d7254f4fb` | Claude (`claude-fable-5-2`), QA instance | `7beefe01…` | B0–B1 and u0–u9 positive; four own executions failed on elaboration and were rewritten; the constructor's tests re-executed | 2026-12-17 |
| 5 | QA1 addendum A1 (extracted) | [`reports/ADENDO_65-QA1-A1.md`](reports/ADENDO_65-QA1-A1.md) | `e3057676d0f42ffd3878136169775c1ee1badf0fe69a3f91889414d6fc1e20ac` | Claude (`claude-fable-5-2`), same QA instance | `7beefe01…` (the `.olean` of its own rebuild; no new rebuild) | verdict `PASS NO ESCOPO` maintained; two controls of the coordination executed on an artificial law; two header imprecisions of the candidate recorded (D-4, D-5); five formulations of the report corrected | 2026-12-18 (11:57–12:10 UTC) |
| 6 | QA1 addendum package | [`packages/QA1_65_A1_evidence.zip`](packages/QA1_65_A1_evidence.zip) | `240f66b223e61e91149da71c1a950ac7bfa7b98f900b174079678e4257fb9b7e` | Claude (`claude-fable-5-2`), same QA instance | `7beefe01…` | n/a (record of item 5: logs, sources, matrix, census, custody) | 2026-12-18 |
| 7 | Adversarial review (Kimi) | [`kimi/RELATORIO_65-K-ADV.md`](kimi/RELATORIO_65-K-ADV.md) | `3778adbb0f2e2721c6e0dff8ad18bfeda42a4dd7518c0d90523aad9d1cd919ef` | Kimi (K-ADV) | `7beefe01…` (candidate, from the bundle) and `465911cc…` (base, from the pack) | `PASS NO ESCOPO` (seven axes PASS; the optional challenge produced; four observations without impact) | 2026-12-17 23:11 UTC, that is 2026-12-18 in its declared UTC+8 (the header's "2026-12-17 … UTC+8" is rectified by the errata) |
| 8 | Errata C1 of the Kimi review | [`kimi/ERRATA_65-K-ADV-C1.md`](kimi/ERRATA_65-K-ADV-C1.md) | `785d52d8469035abd771ebee4022584bf9b041ef28f88411090967c895bad85d` | Kimi (K-ADV), same instance | applies to item 7 (hash `3778adbb…`); the candidate unchanged | verdict `PASS NO ESCOPO` maintained; six points of the report confirmed and rectified | 2026-12-18 (UTC+8) |
| 9 | Publication report (FITA 65-P) | [`publication/RELATORIO_65-P.md`](publication/RELATORIO_65-P.md) | `96b0c16ad50a6deb8dfca3884c527f9ed39fc79b3d5880136b4ae15e97bbff28` | Fable 5.1, constructing/publishing instance | `7beefe01…` → `d947cf40…` | n/a (record) | 2026-12-18 |
| 10 | Publication operational package (the two CI logs) | [`packages/STONE65P_evidence.zip`](packages/STONE65P_evidence.zip) | `832bd2132b6a60c2999097a4b8d62adbedb80149d7a31a89a702a07a9174af71` | Fable 5.1, constructing/publishing instance | runs 547 (checkout `9c4a8ed7…`, the provisional merge) and 548 (checkout `d947cf40…`) | n/a (record) | 2026-12-18 |
| 11 | Construction report (FITA 65-L) | [`construction/RELATORIO_65-L.md`](construction/RELATORIO_65-L.md) | `5908714b8c43576d4e7e56bb7826372d677a7a4ec8fd6c5dcfd61456c33e4740` | Fable 5.1, constructing instance | `7beefe01…` (the candidate it delivered) | n/a (implementer's record, not an audit) | 2026-12-17 |
| 12 | Addendum C1 to the feasibility report (gate 65-A) | [`construction/ADENDO_65-A-C1.md`](construction/ADENDO_65-A-C1.md) | `d58ae8270967949960a0c4d503370080834e9491170ed96e4e67883443495b5e` | Fable 5.1, constructing instance | `465911cc…` (the base of the feasibility essay) | n/a (record: five precisions of the coordination confirmed) | 2026-12-17 |
| 13 | Errata C1 of the construction record | [`construction/ERRATA_65-L-C1.md`](construction/ERRATA_65-L-C1.md) | `eb39e42d8f277ecd6e53ca7844028e67a0f641fc62b486716f16eff64e4b6d9f` | Fable 5.1, constructing instance | `7beefe01…`; the candidate unchanged | the QA1's D-2 and D-3 and two points of the coordination confirmed; the reader's two `False` lines explained and a reproducible comparator given; the three-line comment proposal (later PR #61) examined in a temporary copy, not applied | 2026-12-18 (UTC) |

The hashes of items 1–4, 7, 9–12 were supplied as references in the
consolidation tape's custody table (`CUSTODIA.tsv`, 13 entries, "informado e
recalculado") and in its transport manifest (24/24), and match the files
received and copied here; the hashes of items 5, 6, 8 and 13 are the ones
observed by the coordination on reception, as the tape states, and are not
independent attestations by their emitters. SHA-256 of every file of this
directory except the manifest itself: [`SHA256SUMS.txt`](SHA256SUMS.txt)
(relative paths; covers this README, `PROVENANCE.tsv` and the thirteen
materials: 15 entries; no self-inclusion). Machine-readable provenance:
[`PROVENANCE.tsv`](PROVENANCE.tsv) (12 columns, 13 materials).

## The QA1 package and its addendum

`packages/QA1_65_evidence.zip` (85 entries: 80 files and 5 directories, the
root `QA1_65_evidence/` and its `tests/`, `tests/attempts/`,
`tests/post_freeze/` and `builder_tests_rerun/`; internal manifest
`SHA256SUMS_65-QA1.txt`, 79 entries — every file of the package except the
manifest itself). Contents: the report, the first-pass freeze
(`PRELIMINARY_CONCLUSIONS_first_pass.md`, SHA-256 `fc350517…1d69`,
2026-12-17 23:15:44 UTC, with the inventory and hashes of 45 files, before
the auditor opened the constructor's second-pass material), the two matrices,
the environment record (Lean 4.15.0; manifest `c376bbe9…1227` identical before
the dependencies, before and after the build; the dependencies hard-linked
from the auditor's Stone 64 bench, 9/9 revisions; an isolated repository with
no remote; no `.olean` of the constructor), the custody records of the
transport and of the bundle (the base recomposed from the pack, the bundle
verified and unbundled, the candidate's single parent, the six trees, the
diff reconstructed byte-identical to the constructor's, 94,260 bytes,
+1,601/−1 in six paths, `fsck` clean), `build_full_clean.log` (single integral
`lake build` with no prior `.lake/build`, 2026-12-17 22:55–23:09 UTC, 829 s,
exit 0, **140 modules built, 140 distinct names, 0 replayed**, 0 errors,
1,017 certificates audited by name and origin — 164 of the five modules, each
exactly once from the module that declares it, 50 + 36 + 20 + 27 + 31 — 177
printed across lines, 19 without axioms, 7 with apostrophes, 41 with
non-ASCII characters, 0 `sorryAx`; the 853 inherited outputs with the same
name, module, line, multiplicity, per-module order and axiom sets as the
Stone 64 QA1 baseline read from inside the base commit), the certificate
tables, the warning comparison (114 full blocks, identical multiset to the
Stone 64 baseline, **0 in the five new modules**, 0 dependency blocks), the
hygiene record, the census by the README method (47,296 / 2,534 / 1,017),
`tests/` (u0–u9 with their logs, `attempts/` and the four individual
certificates printed after the freeze in `post_freeze/`), and
`builder_tests_rerun/` (the constructor's external tests re-executed on the
auditor's bench). Logs are not duplicated outside the package. The QA1
declaration matrix lists the 164 declarations with lines and names equal to
the constructor's matrix, marks each as re-derived, applied or read, and
gives the certificate observed in the auditor's rebuild and in u0. The log
`build_full_clean.log` of this package is the warning and certificate
baseline used by the publication (65-P) and by the coordination's readers for
the four CI logs.

`packages/QA1_65_A1_evidence.zip` (40 entries: 34 files and 6 directories,
the root `QA1_65_A1_evidence/` and its `input/`, `ensaio_attempt1/`,
`ensaio_attempt2/`, `complement_QA1/` and `complement_QA1/attempts/`;
internal manifest `SHA256SUMS.txt`, 33 entries, plus the manifest of its
input copied under `input/`) contains the addendum, the environment and
custody records (the `.olean` of the first rebuild identified by hash; no new
rebuild), the two attempts of the coordination's essay with their logs (the
first failing on two elaboration details, repaired in two lines without
touching the targets), the complement `a1_precisions.lean` with its log and
attempts, the matrix and the census. The addendum keeps the verdict; it
executes, on the artificial law `muCorr` of the sign model (one uniform sign
copied to every link), the controls `A1_marginal`, `A1_copied_both`,
`A1_detect_product` (the right one-link marginals; probability `1/2` of two
positive signs against `1/4` under the product of the marginals) and the
conditional `A1_preserves_rectangle` (if the prescribed local weights do not
factor on a rectangle, neither does the joint window law), none of which
concerns the candidate's own law at `β > 0`; it records the header
imprecisions D-4 (`Cover` "not assumed anywhere" in module II, while five
lemmas take it as a hypothesis) and D-5 ("a standard Borel space has a code"
in module III, while `exists_code` takes an inhabitant; `Empty` is standard
Borel without a code, an own executed test), later corrected by PR #61; and
it corrects five formulations of its own report (among them that the first
version of its dependency tracer followed only project constants, the
complete closure of `cover_of_code` — 34,549 constants, 1,494 of the project —
containing `ω`, `P` and `limUnder` and none of `StandardBorelSpace`,
`IsProjectiveLimit`, `lam`, `mstar`, `muInf`, `HasLocalLaw`, `exists_code`;
that the window laws are made of limit values over volumes, "finite window"
not being "finite volume"; and that the Borel hypothesis enters the standard
route only to produce the code).

Key results reported by the auditor (not re-executed here): 1,017/1,017
certificates in the clean build and 164/164 in u0; the seven axes of its
tape re-obtained by its own tests — **u1 (windows and joint law)**: an own
section by filling with an arbitrary constant, the cylinders and the
marginal of a window, the restriction law along a chain, the detection that
one-link marginals do not determine the joint law (a pure Mathlib control);
**u2 (outer measure and normalization)**: the non-local set with `q = ⊤`,
`w ≠ ⊤`, `mstar < q`; the Carathéodory split on local test sets; **u3
(covering)**: the dependency tracer showing that the proof of `cover_of_code`
reaches no global measure, no Borel hypothesis and no `exists_code`; **u4
(existence and uniqueness)**: own uniqueness by the π-system of measurable
cylinders; **u5 (events with variable windows)**: the first-hit family with
growing windows, no common finite window, and the equality with the global
measure on the left; **u6 (translation)**: the translated event local on
`{l + v}` and not on `{l − v}`; **u7 (integration and the link to Version
64)**: the two-sided error of the step approximation redone by monotonicity
and an own `∫ f dμ = ω f`; **u8–u9 (the sign model and the optional
challenge)**: the standard Borel instance of the two-sign group, the measure
of the set where `fZ = 1`, the integrals, the variance at `k = 0`, and the
event "some sign of an injective sequence of links is negative", not local
and of probability at least `1/2` under every measure with the local law.
The constructor's tests (T1–T10, 73 declarations; the probe of 248 names; the
six bridges P1–P6 of the coordination) belong to the constructor and were
re-executed by QA1 in its second pass, which does not change their
authorship. All of these are external tests on the candidate API, not
theorems of the repository.

The audit records **three documentary observations** (D-1: the README of the
candidate still carried the Version 64 counts, a matter for this
consolidation; D-2: two `False` lines of the constructor's own reader,
artifacts of a comparison by global index, and the missing generator of a
derived file, taken up by the constructor's errata C1; D-3: the `tree=` label
of the directed-build log designating a commit), **three limits of the
model** (L-1: uniqueness is of the extension of all finite-window laws, not
of Gibbs states, and the one-link laws do not determine it; L-2: existence
proved with a measurable code or a standard Borel group, otherwise only the
criterion, with no impossibility claimed; L-3: lattice translations only,
nothing about gauge; bounded local observables; covariance for `k ≥ 1`) and
**seven limitations of the audit** (A-1: 54 of the 164 declarations only read;
A-2: the detection test rejects a correlated law with the right marginals,
but no test separates the true law from the product at `β > 0`; A-3:
`StandardBorelSpace` instantiated only for the two-sign group; A-4: signature
not authenticated; A-5: a 2-CPU bench with a dependency cache; A-6: the
constructor's interrupted execution not verifiable; A-7: four own
certificates printed after the freeze). Verdict `PASS NO ESCOPO`, maintained
by A1. D-1 is closed by this consolidation; D-2 and D-3 changed nothing in
the tree; D-4 and D-5 of the addendum were corrected by PR #61.

## Reading the construction report together with the feasibility addendum and the errata C1

`construction/RELATORIO_65-L.md`, `construction/ADENDO_65-A-C1.md` and
`construction/ERRATA_65-L-C1.md` are the **constructor's** report and the
constructor's own addendum and correction; they are preserved as the
implementer's record, cited by the audit and the publication, and are
**not** an independent reproduction. Where the errata corrects, it prevails.

The **report** (2026-12-17) records the reception checks, the addendum
65-A-C1, the clone at `465911cc…`, the promotion of the five modules from the
final sources of the feasibility essay (the namespace
`LatticeGauge.LocalLimit.Ext`; English headers; one `#print axioms` per
declaration; no change of any proof), the directed build (0 errors, 0
warnings in the five modules), the external tests (T1–T10 redirected to the
candidate; the probe of 248 names with types and axioms equal to those of the
essay; the six bridges P1–P6 of the coordination closing on first execution),
the clean rebuild in a fresh copy (140 built / 0 replayed, 1,017 outputs, 114
blocks identical to the QA1-64 baseline, 0 in the new modules; the
coordination's reader PASS), the README-method counts, the commit
`7beefe01…` with its bundle and diff reconstructed in a second clone, and the
package; it also declares a `lake build` started by mistake in the working
directory and interrupted within seconds without altering any versioned file.
The **addendum 65-A-C1** (2026-12-17, to the feasibility report of gate 65-A,
which is not in the tree) confirms five precisions of the coordination: the
census of the essay (1,906 lines; 164 + 73 explicit declarations and 11
generated names); the names carrying `StandardBorelSpace`; the reach of the
controls T2, T8 and T9; the eight failed attempts, one by a command error;
the header extractor and an auxiliary inventory. The **errata C1**
(2026-12-18, prompted by the coordination's tape after the audit) confirms
four points: the constructor's own reader compared the inherited
certificates by global position in the build log, which the Lake scheduler
does not preserve (268 of the 853 names in a different global position than
in the QA1-64 baseline; the maps by module, line and axioms identical for all
853, the per-module order identical in the 54 modules), the two `False`
lines preserved and the correct comparator given in an appendix, the
generators of three derived files declared as unpreserved embedded scripts;
the `tree=` label of the directed-build log designating the base commit and
the interrupted build only declared; the 19 names with `StandardBorelSpace`
in their printed type being 17 of the core and 2 of the tests, one of which
provides the instance, with the statement about uniqueness rephrased (the
hypothesis is not needed to compare two given solutions; in `muInf_map_T` it
serves to dispose of the local law of the constructed measure); and the
agreement with the three-line comment patch of the coordination, tested in a
temporary copy (the blobs as proposed, only comments changed) and **not
applied** to the candidate. Nothing in the addendum or the errata concerns
the proofs or the gates.

## Reading the Kimi review together with its errata C1

`kimi/RELATORIO_65-K-ADV.md` and `kimi/ERRATA_65-K-ADV-C1.md` are **two
documents of one review** and are to be read together; both are preserved
exactly as received, and no merged or silently corrected version is produced.
**The errata prevails over the report on its six points.** The reviewer
identifies itself as "Kimi (K-ADV)" and, in the errata, as "Kimi K3 (Moonshot
AI)", the only version known to it; prior exposure is declared and the review
is not blind; its time stamps are in UTC+8, as it declares, and the errata
rectifies the header date of the review: written at 2026-12-18 07:11 in that
zone, that is 2026-12-17 23:11 UTC.

The review records: its custody work (the transport manifest 35/35, the base
pack and the bundle reconstructed offline by the manual route, the six trees
recomputed in Python and cross-checked, the diff byte-identical, +1,601/−1 in
six paths, `fsck` clean, the five modules byte-identical to the blobs, the
commit object read with its SSH signature present and not verified, the
manifest unchanged since Stone 58; the base `465911cc…` compared by blobs with
the Stone 64 commit it had audited, four modules identical and one differing
by the single corrected comment character of line 435), the integral reading
of the five modules (1,600 lines) and of the interfaces consumed, on **seven
axes** — the data of the windows and their joint law; where mass could
disappear along `P → w → q → mstar → lam`; the binary code as the central
attack; uniqueness of what; windows that escape; translations; the integral
representation — and an **optional challenge** (a partition of the
configurations of `Multiplicative ℤ` by the integer value of one link: a
countable cover by local events with no finite subcover, which hits the hasty
argument — compactifying the wrong space — and not the real proof, which
extracts the finite subcover from the enlarged open cylinders of the compact
code space). Classified findings: no defect on any axis; four observations
without impact (compilation confidence by reading only; the base is the
snapshot and not the Stone 64 commit audited; without a code and without a
standard Borel instance only the criterion remains; the header of module IV
on one-link laws). Verdict `PASS NO ESCOPO`. What could not be confirmed: no
Lean execution (the 164 commands not executed; the absence of axioms beyond
the triple verified at source level only); the Mathlib lemmas read by name
and use; the SSH signature not verified.

**The errata C1** (same instance, prompted by the coordination's tape — not
findings of the first pass) confirms and rectifies six points of the
**report** and keeps the verdict: **(1)** `fill` is a right inverse of `proj`
and `r` a left inverse of `b`; `Cover` is not a global premise of module II,
five lemmas take it as a hypothesis, and no effective loss of mass was
exhibited; **(2)** each weight `w (A n)` may be zero while the slack `δ n` is
positive, overlapping covers are allowed, and a concrete code of proper image
on the two-sign group is completed; **(3)** the instance of the challenge is
`Multiplicative ℤ`, its events are clopen in the product of discrete
topologies and the space is not compact, the partition sums exactly to `1`
with no slack, and no exclusivity of route is claimed; **(4)** `muInf` is a
definition and not an existence theorem, the hypotheses `Code` and
`StandardBorelSpace` are not interchangeable, preservation of the local law
under a translation differs from the equality of measures, and the line
without `Regime` is `HasLocalLaw.eq_w`; **(5)** the external numbers of its
sign-model examples are not formalized ones, `integral_ind` holds for any
measure, and the names are conferred; **(6)** the date of the header. The
hash of the errata was measured by the coordination on reception; it is not
presented as an independent attestation by the emitter. The challenge of the
auditor (the non-local event of probability at least `1/2`) and the challenge
of the reviewer (the partition without finite subcover) are distinct
arguments and are not conflated here.

## Publication and correction

`publication/RELATORIO_65-P.md` and `packages/STONE65P_evidence.zip` are
preserved exactly as produced by the publishing instance. The package (75
entries: 62 files and 13 directories, the root `STONE65P_evidence/` and its
`ci/`, `ci/pr/`, `ci/pr/ANALISE_PR/`, `ci/main/`, `ci/main/ANALISE_MAIN/`,
`controles/`, `custodia/`, `git/`, `pr/`, `recon/`, `remoto/` and
`transporte/`; internal manifest `SHA256SUMS.txt`, 61 entries, every file
except itself; a second manifest under `transporte/` is the copy of the
transport's) contains the two job logs as obtained through the GitHub API
(run 547, job 155150811951, checkout of the provisional merge `9c4a8ed7…`;
run 548, job 155158249589, checkout of `d947cf40…`; raw job logs with their
time stamps kept), the coordination's readers `conferir65.py` with its
reference `referencia65.json` and `conferir_a1.py` (read before use;
standard library only) and their outputs (`mapa.tsv`, 1,018 names, and
`avisos.json`, 114 blocks; the two pairs byte-identical to each other, and
the 854 lines of the Version 64 map contained in the new one), the
pre-publication control on the Version 64 CI log of run 546 and on the
constructor's and the auditor's clean builds, the Git reconstruction of the
candidate from the bundle in a fresh clone with the diff compared byte for
byte, the records of the provisional and definitive merge objects, the
remote state before and after read through the API (refs, the 20 tags, the
Release `zenodo-v64` as published, the ruleset `22341147` of `main`, the
branch-protection endpoint's 403, the pull request before and after the
merge, the check runs of the head, the merge result) and the custody records
of the fourteen materials of its transport (one of them,
`transporte/transport_zip.sha256`, records the hash of the received transport
together with its local path in the publishing session's sandbox; a path,
not a credential, preserved because the package is kept byte for byte). The
report records the Etapa
Zero checks (both verdicts maintained on the same candidate; the
coordination's two controls PASS; the clone at `465911cc…`; the bundle
reconstruction), the push of the candidate alone to `refs/heads/stone65`,
PR #60, run 547 on the provisional merge `9c4a8ed7…` (parents `465911cc…` and
`7beefe01…` in that order, tree of the candidate, empty diff), the pre-merge
reconfirmation, the merge locked on the candidate SHA (`d947cf40…`, parents
`465911cc…` and `7beefe01…`, trees of the candidate, diff from the base
byte-identical to the candidate's diff), run 548 on the merge itself, the
final refs, and the comment correction as pending.

**The comment correction** (the D-1 of the coordination's tapes, distinct
from the D-1 of the QA1 report) was made afterwards by the same instance
under a separate tape and authorization: the patch of the coordination
(`D1.patch`, 2,344 bytes, SHA-256
`427b23776e5d45238cedcc04622565ea4fb0f715948520e1a9e9896991c736f9`) applied
through the index on a branch from `d947cf40…`, the commit `26cdd3c8…`
(single parent `d947cf40…`; the trees `ae5c9ab5…` / `064c292d…` / `897fc5f7…`
and the blobs `71525286…` and `7edeb905…` as predicted by the coordination),
PR #61, run 549 on the provisional merge
`be29579159ef8e47a09b4ce096b688a2b5957e2d`, the merge
`e971784bf4a530aed3578d9367e078b8dd65e409` locked on the head, and run 550 on
the merge: in both runs 140 built / 0 replayed, 114 blocks, 1,020 outputs for
1,018 names, maps and blocks byte-identical to those of runs 547 and 548. Its
report (`RELATORIO_65-D1-P.md`) and package (`STONE65D1_evidence.zip`) are
the constructor's material, cited by hash in the consolidation report, and
not in the tree. The correction changed three comment lines of two modules
and no proof, type, command or line number; it is not a new revision by the
auditors.

## Precedence and how to read

The Lean modules and the CI logs are the primary evidence; the QA1 packages
are the primary audit record; the reports and matrices are extracted copies;
the Kimi errata prevails over the Kimi report on its six points; the
constructor's errata C1 prevails over the construction report on the reader
of certificates and on the `tree=` label; the construction and publication
reports are the implementer's records. Dates are given as the documents give
them, with their declared time zones (the Kimi documents in UTC+8, the others
in UTC). Nothing in this directory asserts a Gibbs or DLR property, a
uniqueness among Gibbs states, a spectral gap or a continuum limit: the
measure constructed by Stone 65 is the unique extension of the Stone 64
finite-window laws under the stated hypotheses, and the Version 64 Zenodo DOI
is cited in the Release and recorded as reserved, not confirmed as published.
