# Stone 68 — the memory of the mirror: time reflection of the lattice, transport of the block law, the reflected form, its symmetry and positivity, the optimal plane prediction and the sign photograph

Integrated state of `main` at commit
[`690adf64a0d13fe1e3c4dbe99e1f7dabcac5d82f`](https://github.com/consensusframework/yang-mills-mass-gap/commit/690adf64a0d13fe1e3c4dbe99e1f7dabcac5d82f)
(merge of [PR #72](https://github.com/consensusframework/yang-mills-mass-gap/pull/72);
parents `cd862831c98d5bbab8413d2bd6f0c389a2825700` (the Version 67 snapshot,
tag `zenodo-v67`) and the audited candidate
`29824ba7a89556405d2552a4c08366db3eb4be35`; root tree
`18428b9627408ed9048bf53cd84ef4b85154b627`, `Phase3/` tree
`3ef3fdd8298140ecfaef07fd7c1eff238ec49798`, `Phase3/LatticeGauge/` tree
`714341d7d0b42136014e61846e8ccef7c1200ee7`), followed by the editorial
correction of two comment lines in the header of `WilsonUnitaryReflection.lean`
[`9412a7411485297b043cc01b72d8ce208efda1c9`](https://github.com/consensusframework/yang-mills-mass-gap/commit/9412a7411485297b043cc01b72d8ce208efda1c9)
(merge of [PR #73](https://github.com/consensusframework/yang-mills-mass-gap/pull/73);
parents `690adf64…` and `5b968dbe908371de705e5a596648c2ca1152b5f6`; root tree
`ff3ab3fc46db92764f20c9a581f90104d44a5ca6`, `Phase3/` tree
`8148c2d4b8f09d02441c910f7f750ed37eb10501`, `Phase3/LatticeGauge/` tree
`d2e0fcd9522edea59d81d0144b169fd4d6ed7812`). Four states are to be kept
apart: the **candidate** `29824ba7…` (the audited commit, single parent
`cd862831…`, whose root tree is the scientific merge's), the **scientific
integration** `690adf64…` (the merge of PR #72, same tree as the candidate),
the **comment correction** `9412a7411485297b043cc01b72d8ce208efda1c9` (the merge of PR #73: a new tree that
differs from the candidate's only in two comment lines of one module, with
its own CI; the statements, proofs, types, certificate commands and line
numbers untouched; **not** a new revision by the auditors, who examined
`29824ba7…`), and the **documentary consolidation** (this document and the
audit records, merged after it). At consolidation time (2026-12-27) Stone 68
was integrated on `main`, audited, reviewed and CI-verified, but not part of
any release and without a deposit of its own: the most recent GitHub Release
is **Version 67** (commit `cd862831c98d5bbab8413d2bd6f0c389a2825700`, tag
`zenodo-v67`, GitHub Release published by the coordinator on 2026-12-22, read
through the GitHub API; Zenodo version DOI
[10.5281/zenodo.25505697](https://doi.org/10.5281/zenodo.25505697), recorded
here as **published**, as informed by the coordination, which checked both
channels; the consolidating session did not consult Zenodo; concept DOI
10.5281/zenodo.17397622 of all versions; see §8). Stone 68 is later than the
Version 67 snapshot and is not in it; it is cited by its commits. At
consolidation there was no Version 68 tag or GitHub Release.

**Continuity (added on 2026-12-29 by the Stone 69 consolidation; the record above is kept as written on 2026-12-27).** After this consolidation (merged at `69fb63f05a60547b8db71d0526f479901472e826`, [PR #74](https://github.com/consensusframework/yang-mills-mass-gap/pull/74), runs 576 and 577) and the editorial correction of 2026-12-27 ([`6b0fe0d833393aba69009f98ba1442b71952d77c`](https://github.com/consensusframework/yang-mills-mass-gap/commit/6b0fe0d833393aba69009f98ba1442b71952d77c), merge of [PR #75](https://github.com/consensusframework/yang-mills-mass-gap/pull/75), runs 578 and 579; root tree `6d47e073…`, `Phase3/` tree `8148c2d4…` and `Phase3/LatticeGauge/` tree `d2e0fcd9…` unchanged from `9412a741…`), the coordinator published the GitHub Release [`zenodo-v68`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v68) "Version 68 — Reflection Positivity and Optimal Plane Prediction on the Wilson Lattice" (simple tag `zenodo-v68` → `6b0fe0d8…`; Release id 500022968; `draft = false`, `prerelease = false`, `published_at` 2026-12-28T22:48:21Z; four assets: `yang-mills-mass-gap-zenodo-v68.zip`, 6,978,456 bytes, digest `sha256:c3f203de…e969`; `RELEASE_NOTES_PEDRA68.md`, 32,308 bytes, `93d834a4…fc2c`; `MANIFEST_v68.txt`, 71,692 bytes, `652a1f5e…5def`; `SHA256SUMS.txt`, 275 bytes, `c9da66dd…a784`; read through the GitHub API on 2026-12-29). Stone 68 is part of Version 68, the most recent GitHub Release. The Release body and the release notes asset cite the Zenodo version DOI [10.5281/zenodo.25692856](https://doi.org/10.5281/zenodo.25692856), recorded here as **reserved**, as informed by the coordinator on 2026-12-27; its publication on Zenodo is not asserted and was not consulted. Version 67 remains the most recent Zenodo record recorded as published. Stone 69 ([PR #76](https://github.com/consensusframework/yang-mills-mass-gap/pull/76), merge `802d9aed…` on 2026-12-29, runs 580 and 581) continues this development on the Version 68 base, reusing `B`, `Θ`, `ρ`, `Pos` and the two-sided covariance bound: see [`docs/stone69/RESULTS.md`](../stone69/RESULTS.md).

## 0. For the reader who is not a specialist

Put a mirror on the lattice, along the plane of sites `t = 0`. Every
configuration `U` of the whole lattice has a mirror image `θ U`: the links of
the spatial directions are read at the reflected place, and the links of the
time direction are read backwards, because they cross the mirror the other
way. Stone 68 asks what the half above the mirror knows about the half below
it, and how much of that fits in a *photograph* taken only on the mirror
plane.

The reflected form `B(f, g) = E[f · Θ g]` pairs an observable `f` of the
closed upper half with the mirror image of another one. Stone 68 proves,
under the small-coupling regime of Version 65 and three explicit
symmetries of the single-link law and of the character, that this form is
symmetric and positive semidefinite on the diagonal. It proves that the infimum of
quadratic risk over bounded local plane predictors of `f` is
`E[f²] − B(f, f)`, so the gain of the plane over the constant prediction by
the mean is exactly the reflected covariance `B(f, f) − E[f]²`. And it shows,
in the two-sign model at `β = 0`, that a zero reflected second moment can hide
dependence revealed by the modulus: the observable `F = (1 + X) Y` has `E[F²] = 2` and yet
`B(F, F) = 0`, so the plane does not improve the prediction of `F` over its
mean, while `H = |F| − 1 = X` is read from the plane without error and
`B(H, H) = 1`. The reflection is a geometric operation on sites and links of
`ℤ⁴`; it is not an evolution in time, and nothing here is a transfer matrix,
a spectral gap or a continuum limit.

## 1. The statements

### Setting, exactly as elaborated

For the general prediction results, `G` is a group with `[MeasurableSpace G] [MeasurableMul₂ G]
[MeasurableInv G]`, `μm : Measure G` a `[SigmaFinite]` `[IsProbabilityMeasure]`
single-link law, `β : ℝ`, `χ : G → ℝ`, and `hR : Regime β χ` the regime of
Version 65 (`0 ≤ β`, `Measurable χ`, `|χ| ≤ 1`, `β ≤ 1/40000`). The lattice
is `ℤ⁴` with `ZSite = ℤ × ℤ × ℤ × ℤ`, `ZLink = ZSite × Dir`, `Ω G = ZLink → G`
and the local observables `IsLocal f s C` of Stone 64 (measurable, `0 ≤ C`,
`|f| ≤ C`, depending only on the links of the finite set `s`). The measure on
configurations enters only through `hμ : HasLocalLaw μm β χ μ`, the local
laws of Version 65. Where stated, three further hypotheses appear and are
never deduced from the regime: `[μm.IsInvInvariant]` (the single-link law is
invariant under inversion), `hc : IsClassFunction χ` (conjugation invariance)
and `hi : ∀ g, χ g⁻¹ = χ g` (inversion invariance of the character).

The reflection (`WilsonReflectionGeometry`): `σ (t, x) = (−t, x)` on sites;
the **height** `z ℓ = 2t + [d = 0]` of a link `ℓ = ((t, x), d)`; the reflected
link `ρ ℓ = (σ (t, x) − e 0, 0)` for a temporal link and `(σ (t, x), d)` otherwise; the
reflected configuration `θ U ℓ = (U (ρ ℓ))⁻¹` for a temporal link and
`U (ρ ℓ)` otherwise; `Θ f = f ∘ θ`. `Pos s` means every link of `s` has height
`≥ 0` (the **closed positive half**, which contains the plane); `Plane s`
means height `0` (the spatial links based at `t = 0`; no temporal link lies in
the plane: the temporal link based at `t = 0` has height `1`, its reflection
`−1`). `Pos` is a geometric condition on supports, not a sign condition on
values. The positive block of a support at depth `r` is `A r s = (inside r
s).filter (0 < z)` with the layers `inside r s` of Stone 67; `Kp = KΛ
(blockOf (A r s))` and `Km = KΛ (ρ ∘ blockOf (A r s))` are the block kernels
of Stone 66 on that block and on its reflection; `planeOnly U` keeps the plane
and sets every other link to `1`; `hr r s f U = Kp f (planeOnly U)` is the
plane predictor; `ε β C s r = 2 C |s| q(β)^r` with the `q` of Stone 67
(`q = 18 (1 − e^{−12β}) ≤ 27/5000`). `B μ f g = ∫ f · Θ g dμ`; `IsPlane h`
means `IsLocal h t D` for some `t` with `Plane t` and some `D`; `Risk μ f h =
E[(f − h)²]`; `L μ f = E[f²] − B μ f f`; `riskSet μ f = {Risk μ f h : IsPlane
h}`; `Cov μ f = E[f Θf] − E[f] E[Θf]`.

### The sixteen principal results (67–82 of the README)

| # | Declaration | Module | Statement, as elaborated |
|---|---|---|---|
| 67 | `KΛ_reflect` | `WilsonReflectionTransport` | for an injective block `b : ι → ZLink`, under `[μm.IsInvInvariant]`, `hc` and `hi`, for every `f` and every `U`: `KΛ μm β χ (ρ ∘ b) (Θ f) U = KΛ μm β χ b f (θ U)` (no `Regime`, no measure on `Ω G`) |
| 68 | `B_eq_KK` | `WilsonReflectionSeam` | under `hR`, `hμ`, `Pos s`, `IsLocal f s C`, `Pos t`, `IsLocal g t D`, for **every** `r`: `B μ f g = ∫ Kp r s f U · Km r t (Θ g) U dμ` (the exact seam; none of the three symmetries) |
| 69 | `B_sub_hh_le` | `WilsonReflectionSeam` | with the three symmetries added: `\|B μ f g − ∫ hr r s f · hr r t g dμ\| ≤ D ε(β, C, s, r) + C ε(β, D, t, r)` |
| 70 | `B_symm` | `WilsonReflectionSeam` | same hypotheses: `B μ f g = B μ g f` |
| 71 | `B_self_nonneg` | `WilsonReflectionSeam` | same hypotheses on `f`: `0 ≤ B μ f f` |
| 72 | `integral_Θ_eq` | `WilsonReflectionSeam` | same hypotheses on `f`: `∫ Θ f dμ = ∫ f dμ` |
| 73 | `risk_hr_sub_L_le` | `WilsonReflectionGain` | same hypotheses on `f`, every `r`: `Risk μ f (hr r s f) − L μ f ≤ ε(β, C, s, r)²` (and `0 ≤` the left side, `risk_hr_sub_L_nonneg`) |
| 74 | `sInf_riskSet` | `WilsonReflectionGain` | same hypotheses on `f`: `sInf (riskSet μ f) = L μ f` |
| 75 | `gain_eq` | `WilsonReflectionGain` | `E[(f − E[f])²] − sInf (riskSet μ f) = B μ f f − E[f]²` |
| 76 | `gain_eq_cov` | `WilsonReflectionGain` | `B μ f f − E[f]² = E[f Θf] − E[f] E[Θf]` |
| 77 | `B_sq_le` | `WilsonReflectionZero` | with `Pos t`, `IsLocal g t D`: `B μ f g ² ≤ B μ f f · B μ g g` |
| 78 | `diag_eq_zero_iff_plane` | `WilsonReflectionZero` | `B μ f f = 0 ↔ ∀ h, IsPlane h → ∫ f h dμ = 0` |
| 79 | `cov_two_sided` | `WilsonReflectionZero` | with the layer separation `∀ l ∈ s.image ρ, l ∉ inside r s`: `0 ≤ Cov μ f ∧ Cov μ f ≤ 2 C² \|s\| q(β)^r` |
| 80 | `Foto.μ0_B_F_F` | `WilsonSignPhotograph` | on the Version 65 sign measure `μ0 = Pato.μsign` at `β = 0`: `B μ0 F F = 0` (with `E[F²] = 2`, `μ0_integral_F_sq`) |
| 81 | `Foto.μ0_B_H_H` | `WilsonSignPhotograph` | `B μ0 H H = 1`, with `H = \|F\| − 1 = X` pointwise (`H_eq_X`); the observable `H` of the sign model is not the merge commit `H` of the publication record, which this document names by its hash |
| 82 | `Unitary.unitary_cov_two_sided` | `WilsonUnitaryReflection` | for `n` with `[NeZero n]`, `0 ≤ β ≤ 1/40000`, the law `μU n = muInf (haarU n) …`, `Pos s`, `IsLocal f s C` and the layer separation: `0 ≤ Cov (μU n) f ∧ Cov (μU n) f ≤ 2 C² \|s\| q(β)^r` |

All sixteen report `[propext, Classical.choice, Quot.sound]` (CI runs 572,
573 and the audit's own build). The full printed types are in
`docs/audits/stone68/reports/68_QA1_DECLARATION_MATRIX.tsv` (whitespace normalized).

### Hypotheses, exactly as elaborated

* Result 67 uses `[Group G] [MeasurableSpace G] [MeasurableInv G]`, `μm` with
  `[SigmaFinite μm]` and `[μm.IsInvInvariant]`, `hc`, `hi`, and the
  injectivity of the block. It does **not** use `Regime`, `HasLocalLaw`,
  `[MeasurableMul₂ G]` or `[IsProbabilityMeasure μm]`.
* Result 68 uses `hR` and `hμ` (through the Stone 66 exterior-factor identity
  `integral_mul_eq_integral_mul_KΛ`) and the geometry of the two blocks; it
  does not use the three symmetries.
* Results 69–79 use `hR`, `hμ`, `[μm.IsInvInvariant]`, `hc` and `hi`; the
  local observables are real, measurable, bounded and local on finite sets
  of links of the closed positive half (`Pos`). Result 79's **upper** bound
  (`cov_le`) uses only `hR`, `hμ`, locality and the separation; the lower
  bound uses the symmetries.
* Results 80–81 fix `G = ℤˣ`, `μm = signLaw`, `χ = signChar`, `β = 0` and the
  measure `μ0 = Pato.μsign` of Version 65; the three symmetries are proved
  for `ℤˣ` (`instIsInvInvariantSignLaw`, a scoped instance;
  `signChar_isClassFunction`; `signChar_inv`).
* Result 82 fixes `G = UG n = U(n)` with `[NeZero n]`, `μm = haarU n`, `χ =
  uChar n`; inversion invariance of `haarU n` is an instance of the base
  (Stone 15), `uChar_isClassFunction` is of the base, `uChar_inv` is proved
  here; the Polish structure of `U(n)` (two scoped instances) gives the
  standard Borel route of Version 65 for `muInf`. `U(n)` is not `SU(n)`.
* The `[NeZero n]` of Result 82 is used for the Haar law and for the
  character lemmas of the base (`measurable_uChar`, `abs_uChar_le_one`,
  `uChar_isClassFunction`); neither `uChar` itself nor `uChar_inv` takes it
  (the comment correction of PR #73 states this; the header of the candidate
  said otherwise).

## 2. The route, as formalized

1. **Geometry (I).** Involutions `σ`, `ρ`, `θ`, `Θ`; `z (ρ ℓ) = −z ℓ`;
   `θ` measurable; `IsLocal (Θ f) (s.image ρ) C`; plane observables fixed by
   `Θ`. Admissible faces have their four links at heights in `[2t, 2t + 2]`,
   so no face crosses the plane strictly, and the energy support of a strictly
   positive block is nonnegative. On a temporal face the reflected word is
   `A⁻¹ D C B⁻¹ = A⁻¹ W⁻¹ A`; for a class function invariant under inversion,
   `h χ p (θ U) = h χ (ρP p) U`, and the block energy and Wilson weight
   transport to the reflected block.
2. **Transport (II).** `J b` inverts the drawn value on the temporal links of
   the block; `θ (updF (ρ ∘ b) U g) = updF b (θ U) (J b g)` for injective `b`;
   `J b` preserves the product law when `μm` is inversion-invariant; the base
   replacement, the normaliser and then the numerator transport, giving
   Result 67 as an identity of two Bochner integrals and two normalisers.
3. **Photograph (III).** Against the splice `splice U` (the closed negative
   half of `U`, `1` elsewhere), every link of `inside r s` is either in the
   positive block or a link where the two exteriors agree, so the directed
   estimate of Stone 67 gives `|Kp f U − Kp f (splice U)| ≤ ε` for **every**
   `s`; for `Pos s` the kernel reads only nonnegative links outside the block,
   where the splice and `planeOnly U` coincide, hence `|Kp f U − hr f U| ≤ ε`
   (`Kp_sub_hr_le`); by II, `Km (Θ f) U = Kp f (θ U)` and `planeOnly (θ U) =
   planeOnly U`, hence `|Km (Θ f) U − hr f U| ≤ ε`. Comparing `U` directly
   with `planeOnly U` through the same-block estimate is not available: a
   negative link of `inside r s` may lie outside the block where the two
   exteriors disagree.
4. **Seam (IV).** Result 68 by two applications of the Stone 66 identity
   (`Θ g` exterior to the positive block of `f`; `Kp f` exterior to the
   reflected block of `g`). The seam integrand is within `D ε(f) + C ε(g)`
   of `hr f · hr g` pointwise, hence Result 69; the right side is symmetric
   in `f, g` and a square on the diagonal, and `q^r → 0` gives Results 70–72.
5. **Gain (V).** `Risk μ f h − L μ f = B μ (f − h) (f − h)` for plane `h`
   (`Θ h = h`, symmetry, bilinearity), hence `L ≤ Risk`. With the predictor
   `hr r s f` and the **original** blocks of `f`, `B μ (f − hr f) (f − hr f) =
   ∫ (Kp f − hr f)(U) (Kp f − hr f)(θ U) dμ`, each factor bounded by `ε`,
   hence Result 73; `L` is the greatest lower bound of the risks
   (`isGLB_riskSet`) and Result 74 follows; completing the square gives
   Results 75–76. The set of plane predictors is nonempty (`h = 0`); no
   minimiser with a fixed finite support is claimed; the plane support of
   `hr r s f` may grow with `r`.
6. **Zero (VI).** `B μ (f + a g) (f + a g) = B μ g g a² + 2 B μ f g a + B μ f
   f ≥ 0` for all `a`, and the discriminant gives Result 77 without dividing
   by a diagonal. Result 78: forward by 77 on plane observables (`B μ f h =
   ∫ f h dμ`); converse by the risk expansion and Result 73. Result 79:
   `Cov μ f = B μ (f − m) (f − m) ≥ 0` with `m = E[f]`, and the upper bound is
   `cov_le_of_abs` of Stone 67 applied to `f` and `Θ f` with the separation.
7. **Photograph in signs (VII).** Three faces `((j, 0, 0, 0), 1, 2)`, `j = 0,
   1, −1`, read by `X, Y, Z`; `Θ X = X`, `Θ Y = Z`; `F = (1 + X) Y`, `Θ F =
   (1 + X) Z`, `H = |F| − 1 = X`. Every moment is computed by the **one-link
   cancellation** (`integral_mul_R_eq_zero`: a moment reading one face
   exactly once, with the other factor exterior to a link of that face,
   vanishes at `β = 0`, through `integral_mul_eq_integral_mul_K`,
   `K_beta_zero`, `P_one`, `word_update_sign` and `integral_signLaw`); no
   enumeration replaces the measure. `E[X] = E[F] = E[Θ F] = E[H] = 0`,
   `E[F²] = 2`, `B μ0 F F = 0`, `B μ0 H H = 1`, `E[(F² − 2)((Θ F)² − 2)] = 4`;
   `B μ0 F g = 0` for every bounded local `g` of the closed positive half
   (by VI); the gain of `F` over its mean is `0`, that of `H` is `1`.
8. **`U(n)` (VIII).** `uChar n g⁻¹ = uChar n g`; the regime for `uChar n`;
   `PolishSpace (UG n)` as a closed subset of the matrix space, hence the
   standard Borel route; `μU n = muInf (haarU n) …` with the local law; the
   instances of IV, V and VI for `U(n)`, Result 82 among them.

## 3. The modules and their declarations

Eight modules, 2,384 lines, 275 declarations with one `#print axioms` each
(275 commands), in the order of the `lakefile.toml` globs:

| Module | Lines | Declarations | Imports |
|---|---:|---:|---|
| `WilsonReflectionGeometry` | 480 | 75 | `WilsonSpatialCovariance`, `GaugeInvariance` |
| `WilsonReflectionTransport` | 196 | 18 | `WilsonReflectionGeometry` |
| `WilsonReflectionPhotograph` | 359 | 43 | `WilsonReflectionTransport` |
| `WilsonReflectionSeam` | 308 | 24 | `WilsonReflectionPhotograph` |
| `WilsonReflectionGain` | 304 | 20 | `WilsonReflectionSeam` |
| `WilsonReflectionZero` | 207 | 11 | `WilsonReflectionGain` |
| `WilsonSignPhotograph` | 387 | 69 | `WilsonReflectionZero` |
| `WilsonUnitaryReflection` | 143 | 15 | `WilsonReflectionZero`, `HaarUnitary` |

By kind: 236 `theorem`, 20 `def`, 16 `noncomputable def` and 3 `scoped
instance` (`Foto.instIsInvInvariantSignLaw`, `Unitary.instPolishSpaceMatrix`,
`Unitary.instPolishSpaceUG`). Three lemmas on local observables
(`IsLocal.sub'`, `IsLocal.neg'`, `IsLocal.sq'`) live in the namespace
`LatticeGauge.LocalLimit.IsLocal` and are counted among the 275. The README's
textual count matches 272 lines of the eight modules (the three `scoped
instance` lines are not matched by its regular expression). The census of
the library at the integration: 160 modules, 55,205 lines, 3,297 lines by
the README count, 1,784 in-file `#print axioms` commands. The 351 names of
the construction's probe (275 of the modules plus 76 tests outside the tree)
are not the increment of the project.

## 4. Interfaces, control cases and limits

* **Edge cases of the estimate** (proved in the construction's tests, outside
  the tree): `r = 0` gives `2 C |s|`; `s = ∅`, `C = 0`, or `β = 0` with `r ≥
  1` give `ε = 0` and equality of kernel and predictor; at `β = 1/40000`, `ε ≤
  2 C |s| (27/5000)^r`. In the module: `ε_zero_card`, `ε_beta_zero`.
* **The cut.** For `i = (0, direction 1)` and `r = 2`, the link `j = ((−1, 0,
  0, 0), 1)` lies in `inside 2 {i}`, outside the positive block, and a
  configuration negative only at `j` disagrees with `planeOnly` there while
  agreeing with the splice: the direct same-block comparison does not apply,
  the splice route does.
* **Entries may be negative.** `B μ (−1) (1) = −1`; positivity is semidefinite
  and on the diagonal. Outside the closed positive half it fails (the
  auditor's `B(Y − Z, Y − Z) = −2` in the sign model).
* **Separation is in layers.** A nonempty plane support never satisfies `∀ l ∈
  s.image ρ, l ∉ inside 1 s` (`ρ` fixes the plane). The rate `q^r` of the
  covariance differs from the `q^{2r}` of the prediction error; no optimality
  is claimed.
* **The sign example is about moments, not independence.** `F` is not the
  zero function (`F = 2` on the configuration `1`), `E[F²] = 2`, and the
  fourth moment `E[(F² − 2)((Θ F)² − 2)] = 4 ≠ 0`. The auditor's optional
  challenge (`W9`, outside the tree) shows that the events `{F = 0}` and
  `{Θ F = 0}` are the **same** event `{X = −1}`, of probability `1/2`, so
  their intersection has probability `1/2` against the product `1/4`: the
  two closed halves share the plane, and the dependence shown passes
  entirely through `X`. Nothing is inferred about the strict halves, about
  `β > 0` or about a loss of memory along the time axis.
* **Not claimed.** Transfer dynamics, a transfer matrix, Osterwalder–Schrader
  reconstruction, a spectral gap, a continuum limit, any statement about
  `HasLatticeMassGap` (unchanged, `not-formalized`), uniqueness beyond Stone
  67 (V), anything about `β` outside the regime, `SU(n)`.

## 5. Kernel certificates, CI and the comment correction

Every CI run builds the 160 modules from scratch (0 replayed), emits 1,784
in-file certificates plus the 3 of the dedicated workflow step (1,787
outputs, 1,785 distinct names), and reports no error. The 275 new
certificates: 229 report the triple `[propext, Classical.choice, Quot.sound]`,
29 report `[propext, Quot.sound]`, 16 report `[propext]` and 1 (the
definition `σ`) depends on no axiom; the 1,509 inherited certificates keep
their module, line and axiom set; the 114 inherited warning blocks are
unchanged as a multiset and none appears in the eight new modules; no
`sorryAx` in any certificate. The 82 declarations listed as principal
results (the 66 of Versions 49–67 and the 16 of Stone 68) report the triple.

| Event | Commit tested | Run | Job |
|---|---|---|---|
| PR #72 (`stone68` → `main`), `pull_request` | provisional merge `9050468956cd9b45b40360dd8eacf17a64f1aabf` (parents `cd862831…`, `29824ba7…`; tree of the candidate) | 572, id 52110421421, `success`, 2026-12-27 12:44–13:05 UTC | 161131901076 |
| merge of PR #72, `push` on `main` | `690adf64a0d13fe1e3c4dbe99e1f7dabcac5d82f` | 573, id 52113034591, `success`, 2026-12-27 13:06–13:26 UTC | 161140209881 |
| PR #73 (`stone68-d1` → `main`), `pull_request` | provisional merge `ddeab6bb14dd143a5bb7f44b5b0068ca09f3f158` (parents `690adf64…`, `5b968dbe…`; tree of E) | 574, id 52139602641, `success`, 2026-12-27 16:43–17:01 UTC | 161225198737 |
| merge of PR #73, `push` on `main` | `9412a7411485297b043cc01b72d8ce208efda1c9` | 575, id 52141922164, `success`, 2026-12-27 17:02–17:23 UTC | 161232633408 |

The comment correction (PR #73, merge `9412a7411485297b043cc01b72d8ce208efda1c9`) changed two lines of the header
comment of `WilsonUnitaryReflection.lean` (lines 29–30; blob `cfcb6e83…` →
`437defce…`; `+2/−2`): the candidate's header said that `[NeZero n]` "is
required by `uChar`'s definition except in `uChar_inv`"; neither `uChar` nor
`uChar_inv` takes that instance, which the results of the module use for the
Haar law and the character bounds. No declaration, proof, import, command or
line number changed; the certificate map of the two CI runs of PR #73 is
byte-identical to that of runs 572 and 573.

## 6. Relation to Versions 65–67

Stone 68 consumes the local laws of Version 65 (`HasLocalLaw`, `muInf`,
`Pato.μsign`), the block replacement of Stone 66 (`updF`, `piLaw`, `P`, `KΛ`,
`ZΛ`, the exterior-factor identities `integral_mul_eq_integral_mul_K/KΛ`) and
the layered estimates of Stone 67 (`inside`, `blockOf`, `pair_directed`,
`gap_le_of_abs`, `isLocal_KΛ`, `KΛ_add/smul/one/mul_left`, `cov_le_of_abs`,
`q`). It adds the reflection and nothing else to the base: no module before
it is touched (152 blobs identical to Version 67), the dependency manifest,
the toolchain and the workflow are unchanged.

## 7. Audits and review

Two independent readings of the same candidate `29824ba7…`, both **PASS NO
ESCOPO**, are preserved in [`docs/audits/stone68/`](../audits/stone68/README.md)
together with the constructor's records and the publication record:

* **QA1** (Claude, separate auditing instance, session model id
  `claude-fable-5-2` as declared; 2026-12-27): reproduction by execution in a
  fresh environment (candidate reconstructed from the bundle; dependencies at
  the nine manifest revisions; 160 modules built, 0 replayed, exit 0, 1,313 s;
  own reader of the 1,784 certificates; 111 named tests and 15 anonymous
  examples in nine files, first pass frozen before the second), with its
  addendum A1 (four of its own formulations narrowed: suffi­ciency, not
  necessity, of the three symmetries for the kernel transport; of 19 items
  labelled negative controls, 6 remove a hypothesis of a statement of the
  candidate, 4 completely and 2 with a reservation; the independence
  wording of the challenge delimited to the closed halves; the matrix errata
  completed to 3 lines and 6 cells; the "not testable" claim about
  non-injective blocks withdrawn; its observation O-3 withdrawn). The only
  finding is D-1, the comment imprecision corrected by PR #73.
* **Kimi** (Moonshot AI; 2026-12-27): adversarial reading of the eight modules
  in full with own exact recomputations (no Lean execution), eight attempted
  refutations failed, the optional challenge resolved in both arms, with its
  errata C1 (the inventory wording "400 intact" corrected to "399 identical
  and `lakefile.toml` changed"; the plane arm of the challenge re-proved with
  a common support `s ∪ t`; the out-of-plane counterexample `f = h = Y`
  justified in the measure itself). The coordination's precision to its §3(b):
  the range of `F` is `{−2, 0, 2}`; the combined range of `X, Y, Z, F, H` is `{−2, −1, 0, 1, 2}` (`F = −2` when `X = 1`,
  `Y = −1`); the finiteness used and the one-link proof are unaffected.
* **Construction** (Claude Code, constructing instance): the feasibility essay
  (gate 68-A, 2026-12-22) with its addendum A-C1, the construction report
  (gate 68-L) with its errata L-C1 (`r ≠ k` in the description of the bridge
  P1 was a wording error: the radii are independent and universally
  quantified; the T5 section counts 5 + 1 + 2 declarations; the bundle and
  the diff were delivered as standalone files anchored by hash), and the
  publication report (68-P).

The auditor's tests, the reviewer's recomputations and the coordination's
bridges and controls are external controls: none of them is a theorem of the
tree, and none is promoted here.

## 8. Version records

| Step | Record |
|---|---|
| Version 67 (the most recent GitHub Release at consolidation, 2026-12-27; see the Version 68 row added on 2026-12-29) | commit `cd862831c98d5bbab8413d2bd6f0c389a2825700` (merge of PR #71, the editorial correction after the consolidation of Stone 67 at `aceb207e…`, PR #70; Stone 67 itself integrated at `10ae205c…`, PR #68, and corrected in 45 comment lines at `a0500892…`, PR #69; root tree `ca06d776…`, `Phase3/` tree `60b0748f…`, 152 modules), tag **`zenodo-v67`** (→ `cd862831…`), **GitHub Release** [`zenodo-v67`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v67) "A Lean 4 Formalization Program Around the Yang–Mills Mass Gap — Version 67: Boundary Influence, DLR Uniqueness and Spatial Covariance on the Wilson Lattice", published by the coordinator on 2026-12-22 (`draft = false`, `published_at` 2026-12-22T10:28:49Z; read through the GitHub API by the Stone 68 construction, publishing, correcting and consolidating sessions) with four assets (`yang-mills-mass-gap-zenodo-v67.zip`, 6,192,068 bytes, digest `sha256:a7161b1a…18bf`; `RELEASE_NOTES_PEDRA67.md`, 39,428 bytes, `f2f581ee…0ef63`; `MANIFEST_v67.txt`, 67,231 bytes, `eee2475b…0501`; `SHA256SUMS.txt`, 275 bytes, `5ff95963…58eb`; sizes and digests as reported by the API; the snapshot and the manifest equal to those of the packaging delivery 67-RELEASE-PREP, the release notes in the final editorial revision by the coordinator and the checksum file updated with them); **Zenodo** version DOI [10.5281/zenodo.25505697](https://doi.org/10.5281/zenodo.25505697) (concept DOI 10.5281/zenodo.17397622), recorded as **published**, as informed by the coordination, which checked both channels before this consolidation; the consolidating session did not consult Zenodo. The snapshot contains Stones 52–67 and not Stone 68 |
| Stone 68 | **integrated** on `main` at `690adf64…` (2026-12-27, PR #72, from the audited candidate `29824ba7…`), audited (QA1 2026-12-27 with its addendum A1), reviewed (Kimi 2026-12-27 by reading, with its errata C1) and CI-verified (runs 572 and 573); two comment lines of `WilsonUnitaryReflection.lean` corrected at `9412a7411485297b043cc01b72d8ce208efda1c9` (PR #73, runs 574 and 575); **at consolidation on 2026-12-27: no v68 tag or GitHub Release** (no `zenodo-v68` tag or Release exists, as read through the GitHub API; the consolidation materials supplied no version DOI). Version 67 is the most recent GitHub Release and the most recent Zenodo record recorded as published. Stone 68 is cited by its commits; the release snapshot is a separate step |
| Version 68 (added on 2026-12-29) | commit [`6b0fe0d833393aba69009f98ba1442b71952d77c`](https://github.com/consensusframework/yang-mills-mass-gap/commit/6b0fe0d833393aba69009f98ba1442b71952d77c) (merge of PR #75, the editorial correction after this consolidation, merged at `69fb63f0…`, PR #74; root tree `6d47e073…`, `Phase3/` tree `8148c2d4…`, 160 modules; Stone 68 integrated at `690adf64…`, PR #72, corrected at `9412a741…`, PR #73), tag **`zenodo-v68`** (→ `6b0fe0d8…`), **GitHub Release** [`zenodo-v68`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v68) "Version 68 — Reflection Positivity and Optimal Plane Prediction on the Wilson Lattice", published by the coordinator on 2026-12-28 (`draft = false`, `published_at` 2026-12-28T22:48:21Z; read through the GitHub API by the Stone 69 integrating and consolidating sessions) with four assets (`yang-mills-mass-gap-zenodo-v68.zip`, 6,978,456 bytes, digest `sha256:c3f203de…e969`; `RELEASE_NOTES_PEDRA68.md`, 32,308 bytes, `93d834a4…fc2c`; `MANIFEST_v68.txt`, 71,692 bytes, `652a1f5e…5def`; `SHA256SUMS.txt`, 275 bytes, `c9da66dd…a784`; sizes and digests as reported by the API; the snapshot and the manifest equal to those of the packaging delivery 68-RELEASE-PREP, the release notes in the final editorial revision by the coordinator and the checksum file updated with them); **Zenodo** version DOI [10.5281/zenodo.25692856](https://doi.org/10.5281/zenodo.25692856) (concept DOI 10.5281/zenodo.17397622) cited in the Release body and in the release notes asset, recorded as **reserved** as informed by the coordinator on 2026-12-27; publication on Zenodo not asserted, not consulted. The snapshot contains Stones 52–68 and not Stone 69; the most recent GitHub Release |
| Stone 69 (added on 2026-12-29) | **integrated** on `main` at `802d9aed…` (2026-12-29, [PR #76](https://github.com/consensusframework/yang-mills-mass-gap/pull/76), from the audited candidate `92e6896f…` with sole parent `6b0fe0d8…`), audited (QA1 2026-12-29 with its addendum A1), reviewed (Kimi 2026-12-29 by reading with finite controls, with its errata C1) and CI-verified (runs 580 and 581); no comment correction; at its consolidation (2026-12-29) no v69 tag or GitHub Release; it is later than the Version 68 snapshot and not in it — see [`docs/stone69/RESULTS.md`](../stone69/RESULTS.md) |
