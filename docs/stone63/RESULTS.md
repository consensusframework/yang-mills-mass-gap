# Stone 63 — a scalar infinite-volume limit for the connected correlation of two translated squares, with finite-volume error bounds

Integrated state of `main` at commit
[`45951349df8d6e239084e5d4dc4dae240a1c4d8f`](https://github.com/consensusframework/yang-mills-mass-gap/commit/45951349df8d6e239084e5d4dc4dae240a1c4d8f)
(merge of [PR #53](https://github.com/consensusframework/yang-mills-mass-gap/pull/53);
parents `57893cf2d46ef7b8c58b569c0cdc87171638f3fa` and
`50dec45890f977c4d75d85f750292b76a330d63c`; root tree
`c29c4925fffe4997ee0d1808536d7771f4f21958`, `Phase3/` tree
`f39cd2bfe449921acb1b9a20dbc9ba117490afca`, `Phase3/LatticeGauge/` tree
`0029b3a163558fc22a447b61240e06d5574045e9`). Four states are to be kept
apart: the **candidate** `50dec458…` (the audited commit, single parent
`57893cf2…`, whose root tree is the merge's), the **scientific integration**
`45951349…` (the merge above), the **documentary consolidation** (this
document and the audit records, merged after it) and the **deposit**. At
consolidation time (2026-12-15) Stone 63 was integrated on `main`, audited,
reviewed and CI-verified, but not part of any release and without a deposit
of its own: the most recent GitHub Release is **Version 62** (commit
`57893cf2d46ef7b8c58b569c0cdc87171638f3fa`, tag `zenodo-v62`, GitHub Release
published on 2026-12-15, read through the GitHub API; Zenodo version DOI
[10.5281/zenodo.25234588](https://doi.org/10.5281/zenodo.25234588)
**reserved**, as informed by the coordinator and stated in the Release body —
not recorded here as a published Zenodo deposit; the most recent Zenodo record
recorded as published is Version 61, DOI
[10.5281/zenodo.24659882](https://doi.org/10.5281/zenodo.24659882); concept
DOI 10.5281/zenodo.17397622 of all versions; see §8 for the source of each
status). Stone 63 is later than the Version 62 snapshot and is not in it; it
is cited by its commit. No DOI has been reserved or communicated for a future
Version 63.

> **Note of 2026-12-16 (added by the Stone 64 consolidation).** The record
> above describes the state at the Stone 63 consolidation (2026-12-15) and is
> kept as written. Since then: the documentary correction of this record was
> merged at `509d79a3b75317bcdf9a197994815d8401d08571` (PR #55), tagged
> **`zenodo-v63`** and published as the GitHub Release **Version 63** by the
> coordinator on 2026-12-16 (`published_at` 2026-12-16T20:17:27Z, four
> assets, read through the GitHub API); the Zenodo version DOI
> [10.5281/zenodo.25293498](https://doi.org/10.5281/zenodo.25293498) is cited
> in that Release and recorded as **reserved**, not confirmed as published.
> Stone 64 (integrated at `57fb42602ba73ccb425b14e36aca25566dec8bf1`, PR #56,
> from the candidate `5c3ac0a7…`; one docstring corrected at `0bc42ed71118b24c5f4fa9423114f866cc89a2c1`, PR #57)
> extends the limit of this stone from the pair of squares to every bounded
> measurable local observable of `ℤ⁴`, with the constant
> `4·C·exp(8|s|/113)·exp(−(R+1)/2)`, recovers `c∞(k)` for `k ≥ 1` as the
> limit covariance of the two squares (`LatticeGauge.LocalLimit.ω_fZ_corr`),
> and proves finite additivity and countable additivity on a common finite
> support for local events; see [`docs/stone64/RESULTS.md`](../stone64/RESULTS.md).
> Where this record says that no limit for general loops or observables is
> given, that remains true of Stone 63 alone (§4, §8).

> **Scope.** Everything below is a theorem about finite periodic
> four-dimensional lattices, proved against the definitions of this
> repository. Stone 63 compares **two** tori of extents `M ≤ N` and lets the
> extent grow: for one fixed pair of observables — the elementary Wilson
> square in the (0,1) plane at the origin and its copy translated `k ≥ 1`
> steps in direction 2 — the connected correlation `c_L(k)` of Version 62
> changes by at most `K·exp(−(R+1)/2)` between two volumes that both contain
> a window of margin `R` around the pair, and for each fixed `k ≥ 1` the
> correlations converge along all positive extents to a real number `c∞(k)`,
> with a quantitative finite-volume error and with the Version 62 decay
> bound inherited in the limit. The analytic part is in the small-β
> (strong-coupling, Wilson convention) regime `0 ≤ β ≤ 1/40000`, for a
> probability base measure and a bounded measurable `χ` with `|χ| ≤ 1`; the
> transport identity behind it is combinatorial and needs no regime. It is a
> **scalar** limit for this family. No infinite-volume Gibbs state or measure
> is constructed or shown unique; no convergence uniform over all shifts, no
> limit for general loops, no continuum limit, no spectral mass gap, no
> recovery or restatement of the periodic predicate `HasLatticeMassGap`
> (unchanged, `not-formalized`) and no bibliographic priority is claimed. The
> physical Yang–Mills problem remains open. Nothing of the chain 49–62 is
> reopened.

## 1. The statements

Five new modules in `Phase3/LatticeGauge/`, registered by five globs
appended at the end of the list of `Phase3/lakefile.toml` (blob
`f39b0f5038f207d21638d571e0b74eaaa2ea0fb5`, previously `8ed0d64d…`; the only
pre-existing file touched, one line replaced):

| Module | Namespace | Lines | Bytes | SHA-256 | Blob |
|---|---|---:|---:|---|---|
| [`ActivityWindowTransport.lean`](../../Phase3/LatticeGauge/ActivityWindowTransport.lean) (I) | `LatticeGauge.ActivityWindow` | 844 | 44,376 | `ce7a502a164a2b71310017e9b0e6df910c7052940fabcf3809087e6411e4ca95` | `e5a6e1d68c8144452868eedb702d16761058d5ab` |
| [`SquareWindowSeparation.lean`](../../Phase3/LatticeGauge/SquareWindowSeparation.lean) (II) | `LatticeGauge.SquareWindow` | 302 | 13,926 | `167ba41f7e9e4302edf63ff72679cd53f2ade3880af0de48f6387985e4b24362` | `dc640880843a7de0269ecf5d47a2118f33624f30` |
| [`SquareWindowComparison.lean`](../../Phase3/LatticeGauge/SquareWindowComparison.lean) (III) | `LatticeGauge.SquareWindowComparison` | 267 | 14,973 | `d4c10698bff33a98b84f016e711f50ce33484cf8af92e55d8bb207a8ff1442a2` | `46542bb387d22c629e24039883a2b712b1a4bbdb` |
| [`SquareCorrelationComparison.lean`](../../Phase3/LatticeGauge/SquareCorrelationComparison.lean) (IV) | `LatticeGauge.SquareCorrelation` | 539 | 30,535 | `2717ed2118a9e5405a94d9dc26b084b912fc4f08f8354f686cd76314dfc1c76f` | `030657ffbc15072552b0973e70656d0b04a8fe64` |
| [`SquareCorrelationLimit.lean`](../../Phase3/LatticeGauge/SquareCorrelationLimit.lean) (V) | `LatticeGauge.SquareCorrelation` | 165 | 9,342 | `d8860377a1fcd2e8a4018b391b6f159bb937ff7564728ea6fc535a5cf667f44f` | `16f7083fb93ef0e478c07592c2c10f16cd3059b9` |

**What is fixed, what varies, what has a limit.** Fixed throughout: the
group `G` with its measurable structure and measurable operations
(`[Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]`), the
base measure `μm : Measure G` with the instances of the statements
(`[SigmaFinite μm] [IsProbabilityMeasure μm]` where the Version 50–51
theorems are applied), the real `β` and the function `χ : G → ℝ`. Varying:
the extent `L` of the torus (natural, positive, `NeZero L` wherever it
appears), the margin `R : ℕ` of the window and the distance `k : ℕ` (positive
in the results about the limit). With `F χ x U := sqLoop χ x U` the Wilson
loop of the face path `+0, +1, −0, −1` from the site `x` (the Version 62
`sqLoop` as a list of steps, `facePath_eq_sqLoop`), `τ := translate dir2`
and `o = (0,0,0,0)` the origin:

```
u_L     = E_L[F(o)]                                        (the mean of one square)
p_L(k)  = E_L[ U ↦ F(o, U) · F(o, τ^[k] U) ]                (the two faces on the SAME configuration)
c_L(k)  = truncatedCorrelation μm β χ (F(o)) (F(o) ∘ τ^[k])  (the Version 62 connected correlation)
c_L(k)  = p_L(k) − u_L²                                    (c_eq_p_sub_u_sq, by translation invariance)
E(R)    = exp(−(R+1)/2),     K = 4·exp(64/113) + 8·exp(32/113)
```

`c_L(k)` is exactly the quantity of the Version 62 theorem
`abs_truncatedCorrelation_sqLoop_le_uniform` at the origin (the test file of
the construction and the auditor's T3 state the equality of the two
functions and of the two correlations). The object that has a limit is the
real number `c_L(k)` for **fixed `k ≥ 1`**, as `L` runs through all positive
extents; the limit is a real number, not a state.

**Result 17 — finite comparison of two volumes (IV, `abs_c_sub_c_le`).**
For `M ≤ N`, `1 ≤ k` and `2R + k + 2 ≤ M`, under `0 ≤ β ≤ 1/40000`, `χ`
measurable with `|χ| ≤ 1` and the instances above,

```
|c_M(k) − c_N(k)| ≤ K · E(R) .
```

The right-hand side does not depend on `k`, `M` or `N`. The window condition
`2R + k + 2 ≤ M` places the box `[0, B]^4` with `B = 2R + max 1 k` inside the
smaller torus with the margin `B + 2 ≤ M`; it is **not** the half-turn
condition (for example `R = 14`, `M = 100`, `k = 70` satisfy it although
`2k > M`, a reading of the hypotheses by the coordination and not a test
that was executed).

**Result 18 — the uniform range (IV, `abs_c_sub_c_le_uniform`).** For
`M ≤ N` and `4R + 3 ≤ M`, the same bound `K·E(R)` holds **simultaneously for
every `k` with `1 ≤ k` and `2k ≤ M`** (`janela_da_meia_volta`: the half-turn
range is contained in the window range when `4R + 3 ≤ M`). Results 17 and
18 do not have the same hypotheses: the half-turn alone does not replace the
margin `4R + 3 ≤ M`, and the window condition of Result 17 alone does not
cover the whole half-turn range.

**Result 19 — convergence of the whole sequence (V, `cauchySeq_cseq`,
`cinf`, `tendsto_cseq`, `cinf_unique`).** For a fixed `k ≥ 1` (`hk : 1 ≤ k`
is an argument of `cinf`; only the finite-volume correlation is specified here at `k = 0`), the sequence
`cseq n := c_{n+1}(k)` over **all** positive extents `n + 1` is a Cauchy
sequence in `ℝ`: given `ε > 0`, `R` is chosen with `K·E(R) < ε`
(`exists_R_of_pos`, from `E(R) ≤ 2/(R+3)`, itself from `exp y ≥ 1 + y`), and
any two extents `≥ max(4R + 3, 2k)` are compared by Result 18 — the margin
is fixed from the tolerance **before** the two extents. `cinf μm hβ mχ hχabs
hsmall hk` is the limit (completeness of `ℝ`), `tendsto_cseq` states the
convergence, and `cinf_unique` that any limit of the sequence equals it:
the uniqueness is that of the limit of a sequence of real numbers.

**Result 20 — the finite-volume error (V, `abs_c_sub_cinf_le`).** For
`4R + 3 ≤ M`, `1 ≤ k` and `2k ≤ M`,

```
|c_M(k) − c∞(k)| ≤ K · E(R) ,
```

by letting `N → ∞` in Result 18 with `M` and `k` fixed: the same margin
controls the whole half-turn range of `M`.

**Result 21 — the inherited exponential bound (V, `abs_c_le`,
`abs_cinf_le`).** For `k ≥ 1`, the Version 62 bound holds at the origin in
every extent `L` with `2k ≤ L` (`abs_c_le`), and passes to the limit:

```
|c∞(k)| ≤ 3 · exp(48/113) · exp(−(k − 1)/2) ,
```

along the tail of extents `L ≥ 2k` (`abs_cinf_le`). The exponent keeps the
`k − 1` of Version 62; no optimality is claimed and the Version 62 estimate
is consumed, not re-proved; the bound in the limit is not a substitute for
the Cauchy argument.

### Hypotheses, exactly as elaborated

| Hypothesis | Where | Meaning |
|---|---|---|
| `[NeZero L]` (`M`, `N`, `n + 1`) | where a finite volume occurs | the tori have positive extent; `cseq` indexes the extents by `n + 1`, so every term is defined |
| `[Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]`, `μm : Measure G`, `[SigmaFinite μm] [IsProbabilityMeasure μm]` | Results 17–21 **and** `activityRestrictedExpectation_transport` | The final transport identity retains these instances. It compares `M ≤ N` under the window and agreement hypotheses below, for arbitrary `β` and `χ`. Individual auxiliary lemmas may need fewer instances. |
| `hβ : 0 ≤ β`, `hsmall : β ≤ 1/40000` | Results 17–21 | the small-β regime of the Version 51 stability bound, applied once in each volume |
| `mχ : Measurable χ`, `hχabs : ∀ g, \|χ g\| ≤ 1` | Results 17–21 | `χ : G → ℝ` bounded measurable; no character, Haar or invariance hypothesis; **not** required by the transport identity (`activityRestrictedExpectation_transport` takes `χ` as an explicit argument without measurability) |
| `1 ≤ k` | Results 17–21 | the shift count is positive; on a small torus it can wrap around |
| `2R + k + 2 ≤ M ≤ N` | Result 17 | the box window of margin `R` around both squares fits the smaller torus with the seam margin `B + 2 ≤ M` |
| `4R + 3 ≤ M`, `2k ≤ M` | Results 18 and 20 | the same margin covers the half-turn range; **only Result 18** also takes a second extent `N ≥ M` |
| `2k ≤ L` | proof of Result 21 | the Version 62 estimate applies eventually as `L` grows; this is not a hypothesis of the limit theorem |
| `Good W`, `AgreeOnWindow` | module I | the window's link origins stay away from the seam of the smaller torus (no coordinate equal to `M − 1`), and the two observables agree on configurations agreeing on the window |

Not required anywhere: an inclusion of one torus in the other (only the
window of links is identified), positivity of the restricted denominator or
integrability as hypotheses of the transport identity (they are results of
the analytic application), a Haar measure, a character, a uniform bound in
the loop, uniqueness of a state, a mixing estimate, or the existence of the
limit as an assumption.

## 2. The route, as formalized

Promoted from two disposable sources — the Version 61 essays on a "common
window" (2026-12-10 to 2026-12-13) and a "growing window" (J2, 2026-12-14,
whose body `T_J2_ALL.lean` was re-verified without edition on the Version 62
base as the control C0 of gate 63-A, 118/118), from which modules I–III
come, and the feasibility file `T63A.lean` of gate 63-A (2026-12-15: T, P,
C, U, D1–D4 and eight tests, three elaboration attempts, the errors being
elaboration slips, one hypothesis `R + k + 1 ≤ B` corrected to `R + k ≤ B`
in the third attempt because the former fails at `R = 0`, and the auxiliary
`shiftAll_shift2_origin` added there), from which modules IV–V come — to
the five modules (gate 63-L, 2026-12-15), with the Version 51 stability
theorem, the Version 62 periodicity and square modules and the published
`Translation.lean` as the scientific inputs. No hypothesis was added at any
step; nine declarations of the transport chain lost a measurability
hypothesis that no proof used, and 31 lost unused section instances by
`omit`, both documented in the construction record.

- **Transport (I).** The casts `castSite`, `castLink`, `castPlaq` by
  `Fin.castLE` on the four coordinates; `NoWrap` (no coordinate at the seam)
  and `castSite_shift` away from the seam. The interior faces `faces W` of a
  window of links are the admissible plaquettes whose links lie in `W`; the
  faces of the transported window `WN h W` are exactly the image of the faces
  of `W` (`faces_WN_eq_image`, with no enumeration of the lattice), the
  hypothesis `Good W` keeping the origins off the seam so that a cast
  plaquette's links are the cast links. Polymers (connected sets of
  compatible plaquettes), compatible families, incidence with a support and
  the polymer weights transport (`isPolymer_image_iff`, `liftPoly`,
  `lowerPoly`, `liftFam_mem`, `lowerFam_mem`, `polymerWeight_image`,
  `markedRawFamilyWeight_lift`): the weight of a polymer is an integral over
  the window coordinates only (`integral_eq_integral_window`,
  `integral_eq_of_window_agree`, by Mathlib's `piEquivPiSubtypeProd`
  measure-preserving splitting of the product measure into the window
  links and the rest, the rest integrating to `1` as a probability), so the
  marked and unmarked gases of the two tori coincide term by term
  (`activityRestrictedMarkedGas_transport`,
  `activityRestrictedPolymerGas_transport`) and so does their quotient
  (`activityRestrictedExpectation_transport`). The identity is exact and
  unconditional in `β` and `χ`; it says nothing about the sign of the
  denominator or the integrability of the observables.
- **Separation (II).** The box window `boxW B` (links in the four directions
  whose origin has every coordinate in `[0, B]`) and its exterior `ext B`;
  the depth potential `d B t = min (t + 1) (B + 1 − t)` and `depth B x`,
  the minimum over the four coordinates: zero outside the box, changing by
  at most one unit per cyclic step, **including the step across the seam
  when `B + 2 ≤ L`** (`d_succ`; the auditor's T2 instantiates `L = 7`,
  `B = 5`: depth `0` at `L − 1`, `1` at `0`, and shows the step failing when
  the box exceeds the torus, `L = 3`, `B = 4`), by at most one unit between
  two links of a plaquette (`depth_le_of_mem_plaq`) and per edge along a
  walk (`depth_le_of_walk`); the two squares at `baseA R = (R,R,R,R)` and
  `baseB R k = (R,R,R+k,R)` have depth `≥ R + 1` when `R + k ≤ B`
  (`depth_baseA_ge`, `depth_baseB_ge`, `depth_S_ge`), so every walk from a
  plaquette touching the union `S R k` of their supports to a plaquette
  touching the exterior has length `≥ R` and `WalkBarrierSeparated (S R k)
  (ext B) (R + 1)` holds for `B = 2R + max 1 k`, `B + 2 ≤ L`
  (`boxSeparated`; `squareA_separated` for the first square). The parameter
  `R + 1` measures the separation from the exterior of the window, not the
  Version 62 separation `k − 1` between the two squares; the loss of one
  unit relative to `R + 2` is not claimed optimal. The control of the
  "growing window" essay — the plaquette `((1,1,1,1), 0, 3)` in the fourth
  direction touches both the face and the exterior of the old cube window,
  so that window cannot separate beyond `1` — motivated the box in four
  directions and is kept outside the tree as a test.
- **One square in two volumes (III).** `good_boxW` (the box is a good
  window when `B + 2 ≤ M`), `boxW_image` (its image in the larger torus is
  the box there), `r_boxW_eq_ext` (the region of the restriction is the
  exterior), `castSite_baseA`; the loop `sqLoop χ x` with its support
  `sqSupport x` (four links), locality (`dependsOnlyOn_sqLoop`),
  measurability, majorant `1` (`abs_sqLoop_le`) and
  `card_supportLinkFinset_sq_le`; `sqLoop_agree` (the loop at `baseA R`
  reads only box links, `R + 1 ≤ B`) and `sqSupport_cast`; `restricted_eq`
  (the restricted values coincide in the two tori, by the transport); then
  `abs_gibbs_sub_gibbs_le`: `|G_M − G_N| ≤ 4·exp(32/113)·E(R)` for
  `B = 2R + max 1 k`, `B + 2 ≤ M ≤ N`, by the Version 51 bound
  `|gibbsExpectation f − activityRestrictedExpectation f s r| ≤
  2·Cf·exp(8·D_s/113)·exp(−n/2)` in each volume (`D_s = 4`, `n = R + 1`) and
  the equality of the two restricted values.
- **Recentring and the product of repositioned loops (IV).** `shiftAll R x` shifts a site
  by `R` in each of the four directions and `transAll R` translates a
  configuration accordingly; `shiftAll_origin` and `shiftAll_shift2_origin`
  send the origin to `baseA R` and the `k`-fold shift in direction 2 to
  `baseB R k`; `F_transAll` reads the loop at the shifted site, and
  `gibbsExpectation_transAll` (the translation invariance of the full Gibbs
  expectation iterated in the four directions, through the Version 62
  `gibbsExpectation_translate`) gives `gibbs_F_baseA`, `gibbs_F_baseB`
  (`u_L`) and `gibbs_H` (`p_L(k)` for the product `H χ R k U := F(baseA R, U)
  · F(baseB R k, U)` on the **same** configuration). `H` agrees on the window
  (`H_agree`, from `sqLoop_agree_B` with `R + 1 ≤ B`, `R + k ≤ B`, valid also
  for `R = 0`), depends only on the union `S R k` of the two supports
  (`dependsOnlyOn_H`), is measurable and bounded by `1`, and the union has
  at most `8` links (`card_supportLinkFinset_S_le`,
  `supportLinkFinset_union_card_le`; no disjointness of the two supports is
  used, the faces being disjoint in the domain anyway); `S_cast` transports
  the support when `R + k + 1 < M` and `R + 1 < M` (the absence of
  wrap-around in the cast, distinct from the membership `R + k ≤ B` of the
  second face in the window); `restricted_H_eq` (the restricted values of
  `H` coincide, by the transport) and `abs_gibbs_H_sub_restricted_le` (the
  Version 51 bound with `D_s ≤ 8` and separation `R + 1`) give
  `abs_gibbs_H_sub_gibbs_H_le`: `|E_M[H] − E_N[H]| ≤ 4·exp(64/113)·E(R)`.
  Then `abs_u_sub_u_le` (module III, the one-square comparison) and
  `|u_M² − u_N²| = |u_M − u_N|·|u_M + u_N| ≤ 2·|u_M − u_N|` (`abs_u_le_one`)
  give `abs_c_sub_c_le` through `c = p − u²`, with
  `K = 4·exp(64/113) + 8·exp(32/113)`; `janela_da_meia_volta` (`4R + 3 ≤ M`,
  `1 ≤ k`, `2k ≤ M` imply `2R + k + 2 ≤ M`) gives `abs_c_sub_c_le_uniform`.
- **The limit (V).** `E_le : E(R) ≤ 2/(R + 3)` (from `Real.add_one_le_exp`),
  `exists_R_of_pos`, `cauchySeq_cseq` by Mathlib's `Metric.cauchySeq_iff`
  with the index threshold `max(4R + 3, 2k) − 1`, `cinf` by
  `cauchySeq_tendsto_of_complete` (classical choice of the limit),
  `tendsto_cseq`, `cinf_unique` by `tendsto_nhds_unique`;
  `abs_c_sub_cinf_le` by `le_of_tendsto` applied to `n ↦ |c_M(k) − c_{n+1}(k)|`
  (eventually `≤ K·E(R)` for `n + 1 ≥ M`); `abs_c_le` from the Version 62
  theorem at the origin; `abs_cinf_le` by `le_of_tendsto` on the tail
  `n + 1 ≥ 2k`.

The dependency **Version 51 → I, III, IV** and **Version 62 → IV, V** is
intentional: the restricted functional, its stability bound, the translation
invariance and the square bound are consumed as published.

## 3. The modules and their declarations

**169 declarations** in the five modules (126 `theorem`, 23 `def`,
13 `noncomputable def`, 7 `abbrev`); **169** in-file `#print axioms`
commands, exactly one per declaration (in this stone the `abbrev`s `F`, `τ`,
`d0`, `d1`, `dir`s and the casts all carry their own command); **169** lines
recognized by the textual count of the README (`grep -cE` of lines beginning
with `theorem`, `lemma`, `def`, `abbrev`, `structure`, `noncomputable def`,
`instance`, `inductive` or `class` followed by a space). The three numbers
coincide here; the method is not changed.

| Module | Lines | Declarations | README regex | `#print axioms` |
|---|---:|---:|---:|---:|
| `ActivityWindowTransport` (I) | 844 | 64 (48 `theorem`, 9 `def`, 5 `noncomputable def`, 2 `abbrev`) | 64 | 64 |
| `SquareWindowSeparation` (II) | 302 | 30 (19 `theorem`, 8 `def`, 3 `abbrev`) | 30 | 30 |
| `SquareWindowComparison` (III) | 267 | 16 (13 `theorem`, 3 `def`) | 16 | 16 |
| `SquareCorrelationComparison` (IV) | 539 | 49 (38 `theorem`, 3 `def`, 6 `noncomputable def`, 2 `abbrev`) | 49 | 49 |
| `SquareCorrelationLimit` (V) | 165 | 10 (8 `theorem`, 2 `noncomputable def`) | 10 | 10 |
| Sum | 2,117 | 169 | 169 | 169 |

No pre-existing module was modified; the diff from the base is exactly the
five new files (mode `100644`) and the one replaced line of
`Phase3/lakefile.toml`, +2,118/−1 (125 → 130 modules). The textual count of
the README gives **2,195** declaration lines for the library at the candidate
and at the merge (2,026 + 169) and **678** commands (509 + 169) — 2,195 is
not a number of theorems.

Principal declarations and the lines they occupy:

| Module | Line | Kind | Declaration | Content |
|---|---|---|---|---|
| I | 83 | theorem | `integral_eq_integral_window` | the integral over the configurations equals the integral over the window coordinates |
| I | 139 | theorem | `integral_eq_of_window_agree` | two integrals in two volumes coincide when the integrands agree on the window |
| I | 284 | theorem | `faces_WN_eq_image` | the faces of the transported window are the image of the faces |
| I | 423 | theorem | `isPolymer_image_iff` | polymers transport |
| I | 619, 620 | def | `ιM`, `ιN` | the two embeddings of the window's links |
| I | 694 | theorem | `markedRawFamilyWeight_lift` | the marked weights coincide |
| I | 739, 754 | theorem | `activityRestrictedMarkedGas_transport`, `activityRestrictedPolymerGas_transport` | numerator and denominator coincide |
| I | 764 | theorem | `activityRestrictedExpectation_transport` | the restricted expectations coincide (the transport identity) |
| II | 59, 62 | def | `boxW`, `ext` | the box window and its exterior |
| II | 75, 78 | def | `d`, `depth` | the depth potential |
| II | 100 | theorem | `d_succ` | one unit per cyclic step, the seam included |
| II | 156 | theorem | `depth_le_of_walk` | one unit per edge along a walk |
| II | 184 | def | `S` | the union of the two supports |
| II | 239 | theorem | `boxSeparated` | `WalkBarrierSeparated (S R k) (ext B) (R + 1)` |
| II | 263 | theorem | `squareA_separated` | the first square alone |
| III | 107 | def | `sqLoop` | the square loop of the face path |
| III | 177 | theorem | `restricted_eq` | the restricted values coincide |
| III | 191 | theorem | `abs_gibbs_sub_gibbs_le` | one square in two volumes, `4·exp(32/113)·E(R)` |
| IV | 68, 71 | abbrev | `F`, `τ` | the observable and the translation |
| IV | 75, 79, 83 | noncomputable def | `u`, `p`, `c` | mean, product, connected correlation |
| IV | 102 | theorem | `c_eq_p_sub_u_sq` | `c = p − u²` |
| IV | 202 | theorem | `gibbsExpectation_transAll` | translation invariance iterated in four directions |
| IV | 235 | theorem | `gibbs_H` | the mean of the product of repositioned loops is `p_L(k)` |
| IV | 361 | theorem | `restricted_H_eq` | the restricted values of `H` coincide |
| IV | 393 | theorem | `abs_gibbs_H_sub_gibbs_H_le` | the product of repositioned loops in two volumes |
| IV | 430, 431 | noncomputable def | `E`, `K` | the error factor and the constant |
| IV | 447 | theorem | `abs_c_sub_c_le` | **Result 17** |
| IV | 475, 479 | theorem | `janela_da_meia_volta`, `abs_c_sub_c_le_uniform` | **Result 18** |
| V | 55 | noncomputable def | `cseq` | `c_{n+1}(k)` |
| V | 58, 69 | theorem | `E_le`, `exists_R_of_pos` | the tail of `E` |
| V | 82 | theorem | `cauchySeq_cseq` | the Cauchy property |
| V | 103, 107, 113 | noncomputable def, theorem | `cinf`, `tendsto_cseq`, `cinf_unique` | **Result 19** |
| V | 121 | theorem | `abs_c_sub_cinf_le` | **Result 20** |
| V | 134, 140 | theorem | `abs_c_le`, `abs_cinf_le` | **Result 21** |

Imports: module I imports `Mathlib`, `LatticeGauge.ActivityRestrictedObservableGas`,
`LatticeGauge.ActivityRestrictionStability`, `LatticeGauge.WilsonExpectation`
and `LatticeGauge.WalkSeparation`; module II imports `Mathlib`,
`LatticeGauge.WalkSeparation` and `LatticeGauge.Translation`; module III
imports `Mathlib`, modules I and II and `LatticeGauge.WilsonExpectation`;
module IV imports `Mathlib`, module III and
`LatticeGauge.ShiftedSquareSeparation`; module V imports `Mathlib` and module
IV. Real dependencies, in code: from Version 51 the restricted functional
`activityRestrictedExpectation` and its stability bound
`abs_gibbsExpectation_sub_activityRestrictedExpectation_le_local_exp_decay`;
from Version 62 `gibbsExpectation_translate`, `sqLoop`, `dir2`,
`abs_truncatedCorrelation_sqLoop_le_uniform` and
`truncatedCorrelation_translate_periodic` (the latter only in the tests);
from `WalkSeparation.lean` the predicate `WalkBarrierSeparated`; from
`Translation.lean` `shift`, `translate` and `truncatedCorrelation`; from
Mathlib `measurePreserving_piEquivPiSubtypeProd`, `MeasurableEquiv`,
`Finset.sum_nbij'`, `Metric.cauchySeq_iff`, `cauchySeq_tendsto_of_complete`,
`tendsto_nhds_unique`, `le_of_tendsto`, `Real.add_one_le_exp` and the usual
algebra. Hygiene in the code: 0 `sorry`, `admit`, `native_decide`,
scientific `axiom`, `unsafe`, `implemented_by`, `set_option`, `maxHeartbeats`,
`maxRecDepth`, linter silenced; the words `sorry`, `native_decide` and
`set_option` occur once in each module, in the "Hygiene:" line of the header
comment, and nowhere in a proof; linters active; 0 warnings in the five
modules.

Origin of the proposal: the scientific architecture of GPT Astra / Can (the
"common window" and "growing window" essays, tape 63-A, feasibility; tape
63-L, construction); the question of comparing two volumes through a common
local window arose from an exploratory dialogue acknowledged in the Version
62 release notes, which is not a test, a proof or a review of this stone;
the route was proposed on paper and compiled in Lean by the constructing
instance only. The tests were kept outside the tree (`T63L_api_tests.lean`,
23 theorems and 2 definitions, 18 certificates and 194 `#check`).

## 4. Interfaces, control cases and limits

| Case | Declaration or test | Content |
|---|---|---|
| the old window cannot separate beyond `1` | constructor's `control_touches_both`, `control_not_separated` (from the essay; outside the tree) | the plaquette `((1,1,1,1), 0, 3)` in the fourth direction touches both the face and the exterior of the cube window of the "common window" essay, so a separation parameter `2` is refuted by a walk of length `0`: the reason for the box in four directions |
| the box across the seam | `d_succ`; constructor's `test_R2_k1_L7`, `test_R2_k1_L8`, `seam_depth`; auditor's T2 | `(R, k, L) = (2, 1, 7)` and `(2, 1, 8)`: `B = 5`, separation `3`; in `L = 7` the value `6` is exterior (depth `0`) and its cyclic successor `0` has depth `1`; the step fails when the box exceeds the torus (`L = 3`, `B = 4`), so `B + 2 ≤ L` is really used |
| `R = 0` | constructor's `test_R0`; Kimi E2 and errata §4 | the separation `1` is automatic (`1 ≤ length + 1` for any two regions); the bound `K·e^{−1/2}` exceeds the trivial `\|c_M − c_N\| ≤ 2`; the content begins at larger `R` (`R = 4`, by the auditor's and the reviewer's calculations on paper) |
| the smallest positive window | constructor's `test_R0_M3_N4_k1` | `R = 0`, `M = 3`, `N = 4`, `k = 1`, with `B + 2 = M`: Result 17 applies |
| the last admitted distance on the odd side | constructor's `test_R1_M7_N8_k3` | `R = 1`, `M = 7`, `N = 8`, `k = 3`: `2R + k + 2 = 7 = M` |
| the even half-turn through the uniform range | constructor's `test_R1_M8_N9_k4_U` | `R = 1`, `M = 8`, `N = 9`, `k = 4`: `4R + 3 = 7 ≤ 8`, `2k = 8 ≤ 8` |
| the Version 62 bound and the limit at one instance | constructor's `test_M8_k4_v62`, `test_M8_k4_limit` | `\|c_8(4)\| ≤ 3·e^{48/113}·e^{−3/2}`; `\|c_8(4) − c∞(4)\| ≤ K·E(1)` |
| exclusions | constructor's `test_R1_M6_k3_excluded`, `test_k_eq_M_excluded` | `R = 1`, `M = 6`, `k = 3`: the window condition fails (`7 > 6`) although `2k = M`; `k = M`: `2k ≤ M` fails for `M > 0` — refutations of the hypotheses, not of the inequalities |
| the periodic return | constructor's `test_k_eq_M_return` (only `μm`, `β`, `χ`) | `c_M(M) = c_M(0)` by the Version 62 periodicity: the comparison and error bounds exclude that shift at extent `M`; a fixed positive `k` still has a limit as the extent grows |
| what the limit is a limit of | auditor's T3, T4, T5; Kimi E3, E5 | both faces on the same configuration, `c = p − u²`; the quantifier order of the comparison and of the limit; the Cauchy argument on the whole sequence re-derived without the capstones, with the margin fixed before the two extents; no "bounded implies convergent", no monotonicity, no infinite-volume measure |
| convergence need not be uniform over all shifts | coordination's control, verified on paper by Kimi (errata §2); not a theorem of this stone | in the two-sign law at `β = 0`, `c_M(M) = 1` (the variance, by the periodic return) and `c_{2M}(M) = 0` (disjoint supports under the product measure) for `M ≥ 2`; this rules out a Cauchy estimate tending to zero uniformly in **all** `k` in general and does **not** prove that `2k ≤ M` is necessary or optimal |
| the Version 62 predicate | coordination's precision; Kimi errata §1 | on the torus the predicate holds iff `m > 0` and every quantified correlation vanishes; with `χ ≡ 0` it holds for every `m > 0`; the sign witness excludes it for every `m`; Stone 63 does not touch it |
| quantitative controls | constructor's `eps_threshold`, `M59_within_one_percent`, `M59_KE14`; auditor's T6 (`T6_KE14`, `T6_uniform`, `T6_M59`, `T6_M59_two`) | the constructor: for every `ε > 0` a threshold `M₀ = 4R + 3` independent of `k` with `\|c_M(k) − c∞(k)\| < ε` on the window `1 ≤ k`, `2k ≤ M`; and at `M = 59` (`R = 14`), for `1 ≤ k ≤ 29`, `\|c_59(k) − c∞(k)\| < 1/100`, from `K·E(14) < 1/100` proved with `exp 1 > 2.718…` and `exp t ≥ 1 + t`; the auditor re-obtained and **extended** the second control to every `M ≥ 59` and to two finite volumes `N ≥ M ≥ 59`, in both cases for `1 ≤ k ≤ ⌊M/2⌋`. These are **absolute** errors, not relative ones, and bound the finite-volume error, not the correlation; they are external tests on the candidate API, not theorems of the repository |
| the axiom set of `agree_iff` | auditor's second pass and T7 | the set changed from the full triple (first directed build) to `[propext, Quot.sound]` when unused section instances were omitted; the auditor's private experiment located the binder; a weakening of the axiom set, not of the theorem; no causality beyond that is inferred |
| arithmetic aside (not a theorem) | auditor's O-3; Kimi O3 | `K ≈ 17.7`; `K·E(R)` is below the trivial `2` only from `R = 4`, that is `M ≥ 19` on the uniform range |

The result is of finite volume and of the limit of finite volumes, on
periodic four-dimensional lattices at fixed lattice spacing; the analytic
part is in the declared regime. It does not construct an infinite-volume
Gibbs state or measure, does not prove uniqueness of a state, does not give
a limit for general loops or uniformly over all shifts, does not construct a
continuum limit or a mass gap, does not prove the Clay problem, and does
not change or recover the periodic predicate. Where the Version 62 record
said that its estimate "does not give convergence in `N` for fixed `k`",
that statement remains true of the Version 62 estimate alone; the
convergence for this pair is the later result of this stone (§8 and the
dated note in the Version 62 record).

## 5. Kernel certificates and CI

- The five modules carry 169 in-file `#print axioms` commands (64 + 30 + 16 +
  49 + 10; one per declaration); the library carries 678 in-file commands at
  `50dec458…` and at `45951349…` (509 + 169). These are certificate commands,
  not a count of theorems and not a global inventory of the axioms of every
  declaration. Of the 169 new outputs, 117 report the full triple
  `[propext, Classical.choice, Quot.sound]`, 35 report `[propext, Quot.sound]`,
  9 report `[propext]` and 8 (definitions: `castSite`, `castLink`, `castPlaq`,
  `NoWrap`, `InBox`, `d`, `depth`, `facePath`) depend on no axiom; all are
  subsets of the three admissible axioms, none contains `sorryAx`; the five
  principal declarations of this stone report the full triple. The 509
  earlier outputs are unchanged (488 full triples, 18 `[propext,
  Quot.sound]`, 1 `[propext]`, 2 without axioms). The 18 certificates of the
  constructor's test file and the auditor's own certificates (T0, 169) are
  not added to the 678.
- The CI runs emit **681 axiom outputs = 678 of the build + 3 of the workflow
  step** on the Version 49–51 capstones, for **679 distinct names**: two of
  the three workflow outputs repeat names already certified by the build
  (`abs_gibbsCovariance_le_local_exp_decay`,
  `abs_gibbsExpectation_sub_activityRestrictedExpectation_le_local_exp_decay`,
  multiplicity 2 each), and the third,
  `LatticeGauge.logPartition_eq_tsum_unrooted`, adds a name to the list
  emitted by the build; it is not a new theorem added by the workflow. The
  reading recomposes each list up to its closing bracket, accepts empty lists
  and names with apostrophes (three inherited names end in one), and checks
  names and multiplicities. The workflow itself tests nominally only the
  three names of its dedicated step; the 16 `main_results` of Version 62 and
  the 21 of this consolidation (the 16 plus the five new principal names)
  are cross-checked against the same logs by the coordination's comparator
  outside the workflow (16/16 at the integration, 21/21 at this
  consolidation); nothing in the workflow was modified.
- Hygiene in the modules: 114 inherited build warnings (unchanged since
  Version 50), none in the five new modules.
- Publication protocol: one candidate commit over the then-current `main`
  (the Version 62 snapshot `57893cf2…`), delivered as a verifiable git
  bundle; the QA1 audit and the adversarial reading before publication, with
  the reviewer's errata and the constructor's errata received before the
  push; push of the audited commit, a non-draft pull request, `build-phase3`
  green on the pull-request head, a normal merge with the expected head SHA
  locked (no squash, no rebase), and `build-phase3` green again on `main` at
  the merge commit.

| Candidate | PR | PR run (`build-phase3`) | Merge commit on `main` | `main` run |
|---|---|---|---|---|
| `50dec45890f977c4d75d85f750292b76a330d63c` | [#53](https://github.com/consensusframework/yang-mills-mass-gap/pull/53) | [533](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/49615442491) (id 49615442491, job 152795990984) | `45951349df8d6e239084e5d4dc4dae240a1c4d8f` | [534](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/49618540328) (id 49618540328, job 152807117580) |

Custody note: the pull-request run 533 is associated with the head
`50dec458…`, but its effective checkout was the provisional merge commit
`cbd767e665c988ac3ce86a99d26356ffb2e1fb28` ("Merge 50dec458… into
57893cf2…"), as recorded in the job log read by the publishing instance
(`docs/audits/stone63/publication/RELATORIO_63-P.md`); the publishing
instance fetched that object through `refs/pull/53/merge` and verified
locally that its parents are the base and the candidate, in that order, and
its root tree is the candidate's; run 534 compiled the definitive merge
`45951349…` itself. The run metadata alone do not prove the effective
checkout; the attribution is to the log reading and to the fetched object.
Both runs (2026-12-15, 18:29–18:42 UTC and 18:44–18:54 UTC):
`Build completed successfully`; the dependency manifest `c376bbe9…1227`
recorded and verified after the resolution and after the build, the nine
dependencies checked out at the recorded revisions, no `lake update`; **130
`LatticeGauge` modules built, 130 distinct names, 0 replayed**; the `Built`
targets outside `LatticeGauge` are the Mathlib cache tool, not rebuilt
packages; 0 errors; 114 warnings, all in `LatticeGauge/`, none in the five
new modules, none from dependencies, the full warning blocks identical as a
multiset to the QA1 baseline of this stone; 681 axiom outputs, all
admissible, the 169 of the five modules included; no `sorryAx`; the
certificate maps and the warning multisets of the two runs identical to
each other and to the QA1 and constructor clean builds. The two logs are
preserved in `docs/audits/stone63/packages/STONE63P_evidence.zip`.

Toolchain at `45951349…`: Lean `4.15.0`, Mathlib `v4.15.0` (pinned in
`Phase3/lakefile.toml`; resolved manifest `Phase3/lake-manifest.json`,
SHA-256 `c376bbe93b56fd85fde0a790889f721c578e2a710c300de77b9de8a0c8dc1227`,
Mathlib `9837ca9d65d9de6fad1ef4381750ca688774e608`); the library has 130
modules, 43,900 Lean source lines and 2,195 top-level declaration lines by
the textual count (2,026 at Version 62 plus the 169 lines of the five
modules; the modules have 169 declarations and 126 theorems) — 2,195 is not
a number of theorems.

## 6. Relation to Versions 51 and 62

Version 51 proved that suppressing the polymer activities far from the
support of a local observable changes its Gibbs expectation by at most
`2·Cf·exp(8·D_s/113)·exp(−n/2)`, with `n` the walk separation; Version 62
proved, for the pair of translated squares in one torus, a decay bound in
`k` with a prefactor independent of the extent, and recorded explicitly that
it gave no convergence in the volume for a fixed shift. Stone 63 adds the
missing piece: set to zero the activities of polymers touching the exterior
of the common window. For observables agreeing on that window, the restricted
functional of Version 51 takes **the same value** in the two tori (module I).
Applying the stability estimate once in each volume bounds the difference
of the full expectations by twice the Version 51 error. The margin `R`
separates the squares from the exterior (module II). Comparing one square
(module III) and the product of both repositioned loops (module IV) gives
`|c_M(k) − c_N(k)| ≤ K·E(R)` throughout the half-turn range once
`4R + 3 ≤ M ≤ N`. For each fixed positive `k` this makes the sequence of
correlations Cauchy (module V). The
Version 62 bound then passes to the limit. Versions 51 and 62 are consumed
(one application of the stability theorem in each volume, one application of
the square bound along the tail); the earlier stability chain 52–61 is not
used and not reopened. The predicate `HasLatticeMassGap` is neither used nor
touched by this stone.

## 7. Audits and review

Recorded, with hashes and provenance, in
[`docs/audits/stone63/`](../audits/stone63/README.md). Three kinds of
evidence with distinct scopes, plus the constructor's own report with the
addendum to its feasibility report and one errata, and the publication
report with one errata; none is specialized human mathematical review. No
complementary execution on a third platform was received for this stone,
and Gemini did not participate.

- **Construction (63-L) with the feasibility addendum 63-A-C1 and the errata
  63-L-C1** — the constructor's own report and corrections, preserved as the
  implementer's record, **not** an independent reproduction: the constructor
  executed Lean (the control 63-A-C1 of the feasibility file, 67/67; six
  directed builds, the last with 0 warnings in the new modules; the external
  API tests in four attempts; one clean rebuild of the project with 130
  modules built, 0 replayed, 678 certificates, 114 inherited warnings and 0
  new) on its own bench on 2026-12-15. The addendum (2026-12-15) records five
  precisions of the feasibility report (the census of 67, the control
  completed, the signatures of T6–T8, the docstrings and the order of
  `shiftAll`, the timings). The errata (2026-12-15, prompted by the four
  findings of the QA1) corrects four points of the report and the addendum:
  the derived files of the construction package subcount three inherited
  names ending in an apostrophe (675/506) while the logs and the report have
  678/509; the constructor's warning comparison is of sorted headers, the
  full-block comparison being the QA1's; `shiftAll_shift2_origin` and the
  condition `R + k ≤ B` entered in attempt 3 of the feasibility file, not 2,
  and the cast hypotheses are `R + k < M` and `R + k + 1 < M`; the test file
  has 23 theorems and 2 definitions with 18 individual commands, the 194
  signatures including the 169 targets. Nothing concerns the candidate, the
  proofs or the gates.
- **63-QA1** — reproduction by execution of the candidate `50dec458…` by a
  separate Claude instance (session model id `claude-fable-5-2` as the report
  declares; same model family as the constructor; prior exposure declared,
  not blind; the tape, the custody files, the five modules and the commit
  message read before the build, with the constructor's reference numbers;
  the constructor's tests, logs and matrices opened only in a second pass
  after the auditor's own conclusions, recorded in
  `PRELIMINARY_CONCLUSIONS_first_pass.md`). Reconstruction of the commit from
  the bundle on the bench of the Stone 60–62 audits (dependencies copied
  from its Stone 62 worktree, originally from the Mathlib community cache at
  the nine manifest revisions, 9/9 checked, no `lake update`, not
  recompiled); no project artifact before the build; single integral `lake
  build` 2026-12-15, 17:03:28Z → 17:15:17Z, 709 s, exit 0, **130 modules
  built (130 distinct names), 0 replayed**, 0 errors, 678 certificates
  audited by name and origin (171 multi-line, 3 with apostrophes, 6 with
  non-ASCII characters, 10 without axioms), 0 `sorryAx`, manifest identical
  before the dependencies, before and after the build; 114 inherited warning
  blocks identical to the Stone 62 QA1 baseline, none in the five modules;
  own certificates and `#check` of the 169 declarations (T0) and own tests
  T1–T6 (the window; the geometry across the seam and its failure when the
  box exceeds the torus; the observable and `c = p − u²`; the quantifiers;
  the limit re-derived on the whole sequence without the capstones; the
  quantitative controls `T6_KE14`, `T6_uniform`, `T6_M59`, `T6_M59_two`),
  then in the second pass the private experiment T7 on the axiom set of
  `agree_iff` and the private copy T8 of the constructor's test file with
  seven extra inspections; the constructor's tests re-executed (same output;
  the re-execution does not transfer their authorship). Verdict `PASS NO
  ESCOPO`, with four documentary imprecisions in the constructor's materials
  (D-1 to D-4, taken up by the constructor's errata) and three observations
  that are not defects (O-1 to O-3); no addendum.
- **63-K-ADV with its errata C1** — adversarial review by **Kimi (K-ADV)**, as
  the documents identify the reviewer, a different model family, by reading
  and mathematical analysis of the five modules in full and of the interfaces
  consumed, read in the frozen sources of the parent, with own custody checks
  (the transport manifest, the base pack and the bundle reconstructed
  offline, the blobs and trees recomputed and cross-checked against `git
  rev-parse`, the diff byte-identical, `fsck` clean) **without any Lean
  execution**; prior exposure declared, not blind; the SSH signature of the
  commit observed, not authenticated; the QA1 and the constructor's tests and
  logs not consulted (excluded by its tape). Six axes (the transport; the
  depth; what is measured; the constants; the limit, as the special target of
  its tape, re-derived as an explicit Cauchy modulus; the scope), no
  mathematical defect, no custody finding, six observations without impact
  (O1–O6: confidence from reading, the role of `hw2`, geometric versus
  numerical thresholds, general windows versus boxes, the provenance of
  the stability estimate, and uniqueness of the scalar limit). Verdict `PASS NO
  ESCOPO` (2026-12-16, time stamps in UTC+8 as declared). One errata (C1,
  2026-12-16, by the same instance, prompted by the coordination's tape)
  accepts six corrections of the **report** and keeps the verdict: the
  Version 62 predicate fails in the witness instance, not in every torus (with
  `χ ≡ 0` it holds for every `m > 0`); the whole sequence of sides, its tail
  and the diagonal, with the coordination's control `c_M(M) = 1`,
  `c_{2M}(M) = 0` for the two-sign example at `β = 0`, `M ≥ 2`, verified on paper (refuting a uniform
  extension to every `k`, not proving the necessity of `2k ≤ M`); the
  transport's conditions and what the formal identity does not imply; the
  window of links and the depth tests; the disjointness in the domain even
  for `k = 1` and the `≤ 8` of the union; the observations O2 and O3. The
  hash of the errata was measured by the coordination on reception; it is not
  presented as an independent attestation by the emitter.
- **63-P with its errata C1** — the publication report of the
  constructing/publishing instance (a custody record, not an audit), with the
  operational package of the two CI logs, the Git reconstruction, the GitHub
  state and rules read through the API (the ruleset of `main`: pull request
  required, merge method only, the check `build-phase3` required with the
  strict policy; the branch-protection endpoint answered 403 for the
  session's credential, a limitation recorded and not circumvented), the
  coordination's comparator with its outputs (PASS on the Version 62 CI log
  and on the two clean builds before the push; 681 outputs, 679 names, 114
  blocks and the 16 principal names of Version 62 on each of the two CI logs;
  the two certificate maps and warning multisets byte-identical). The errata
  (2026-12-15, issued in this consolidation) corrects the deliverables line of
  the report: the package has 40 files and 12 directories, its internal
  manifest covers 38 of the 39 other files, the nested copy of the transport
  manifest being unlisted because the packaging command excluded every file
  of that name; the copy was checked against the coordination's reference,
  and the archive is preserved unchanged.
- **GPT Astra / Can** — scientific architecture and review: the "common
  window" and "growing window" essays on Version 61, the tapes 63-A
  (feasibility), 63-A-C1, 63-L (construction), 63-L-C1, 63-P (integration),
  63-P-C1 and this consolidation; the comparator and reference files used by
  the publication and this consolidation; the observations that prompted the
  reviewer's errata and the constructor's errata; no Lean build of its own.

## 8. Version records

For Version 62 the two publication statuses have different sources and are
kept apart: the **GitHub** state was read through the GitHub API by the
consolidating session; the **Zenodo** state is recorded as informed by the
coordinator and as stated in the body of the GitHub Release, the
consolidating session not having consulted Zenodo. The Version 62 DOI is
recorded as **reserved**, not as a published deposit.

| Step | Record |
|---|---|
| Version 61 (the most recent Zenodo record recorded as published) | commit `ecc2e892f86ee37575785ac92c654ff510534381` (merge of PR #49, the documentary consolidation of Stone 61), tag `zenodo-v61`, GitHub Release published on 2026-12-01 (`published_at` 2026-12-01T12:16:08Z, four assets), Zenodo version DOI [10.5281/zenodo.24659882](https://doi.org/10.5281/zenodo.24659882) published as informed by the coordinator and stated in the Release body (see `docs/stone62/RESULTS.md` §8 for the full record). The deposit contains Stones 52–61 |
| Version 62 (the most recent GitHub Release) | commit `57893cf2d46ef7b8c58b569c0cdc87171638f3fa` (merge of PR #52, the documentary correction after the consolidation of Stone 62 at `d3689b36…`, PR #51; Stone 62 itself integrated at `43fc31fc…`, PR #50), tag **`zenodo-v62`** (simple tag → `57893cf2…`; the series spelling, the tag `Zenodo-v60` of Version 60 keeping its capital Z as created), **GitHub Release** [`zenodo-v62`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v62) published by the coordinator on 2026-12-15 (`draft = false`, `published_at` 2026-12-15T12:59:04Z; read through the GitHub API by the consolidating session) with four assets (`yang-mills-mass-gap-zenodo-v62.zip`, 3,075,256 bytes, digest `sha256:c2fc390a…fe4b`; `RELEASE_NOTES_PEDRA62.md`, 26,061 bytes, `8f7ed735…b378`, as uploaded by the coordinator; `MANIFEST_v62.txt`, 47,761 bytes, `6888532a…ae72`; `SHA256SUMS.txt`, 275 bytes, `caf203c3…14d4`; sizes and digests as reported by the API, the snapshot and the manifest equal to those of the packaging delivery 62-RELEASE-PREP, the notes and the checksum file as uploaded; not a new comparison of downloaded bytes); **Zenodo** version DOI [10.5281/zenodo.25234588](https://doi.org/10.5281/zenodo.25234588) (concept DOI 10.5281/zenodo.17397622) **reserved**, as informed by the coordinator and stated in the Release body — its publication on Zenodo was not confirmed by the materials of this consolidation and is not inferred from the Release. The snapshot contains Stones 52–62 and the committed dependency manifest, and not Stone 63 |
| Stone 63 | **integrated** on `main` at `45951349…` (2026-12-15, PR #53), audited (QA1 2026-12-15), reviewed (Kimi, 2026-12-16 UTC+8, with its errata C1 of the same day) and CI-verified (runs 533 and 534); **publication state at consolidation time (2026-12-15): no tag, no Release, no deposit and no reserved DOI of its own** (no `zenodo-v63` tag or Release existed then, as read through the GitHub API; no Version 63 DOI had been communicated); Version 62 was the most recent GitHub Release and Version 61 the most recent Zenodo record recorded as published. Stone 63 is cited by its commit. A future Version 63, if deposited, will be packaged from the definitive documentary merge in a step of its own |
| Version 63 (added 2026-12-16 by the Stone 64 consolidation; the most recent GitHub Release) | commit `509d79a3b75317bcdf9a197994815d8401d08571` (merge of PR #55, the documentary correction after this consolidation at `3f2e08f7…`, PR #54), tag **`zenodo-v63`** (simple tag → `509d79a3…`), **GitHub Release** [`zenodo-v63`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v63) published by the coordinator on 2026-12-16 (`draft = false`, `published_at` 2026-12-16T20:17:27Z; read through the GitHub API by the Stone 64 publishing and consolidating sessions) with four assets (`yang-mills-mass-gap-zenodo-v63.zip`, 3,522,695 bytes; `RELEASE_NOTES_PEDRA63.md`, 24,463 bytes, as revised by the coordinator with the DOI; `MANIFEST_v63.txt`, 51,401 bytes; `SHA256SUMS.txt`, 275 bytes; sizes as reported by the API, the snapshot equal in size to the packaging delivery 63-RELEASE-PREP; not a new comparison of downloaded bytes); **Zenodo** version DOI [10.5281/zenodo.25293498](https://doi.org/10.5281/zenodo.25293498) (concept DOI 10.5281/zenodo.17397622) cited in the Release and recorded as **reserved**, as informed by the coordinator — its publication on Zenodo was not confirmed by the materials of the Stone 64 consolidation and is not inferred from the Release. The snapshot contains Stones 52–63 and the committed dependency manifest, and not Stone 64 |
| Stone 64 (added 2026-12-16 by the Stone 64 consolidation) | **integrated** on `main` at `57fb42602ba73ccb425b14e36aca25566dec8bf1` (2026-12-16, PR #56, from the audited candidate `5c3ac0a7…`), audited (QA1 2026-12-16 with its addendum A1), reviewed (Kimi, 2026-12-17 UTC+8, with its errata C1) and CI-verified (runs 539 and 540); the docstring of `IsLocal.Tf` corrected at `0bc42ed71118b24c5f4fa9423114f866cc89a2c1` (PR #57, runs 541 and 542); at the 2026-12-16 consolidation, no tag or Release existed and no deposit or version DOI had been reported; the limit of this stone for the pair of squares is recovered there as the limit covariance of the two squares for `k ≥ 1` — see [`docs/stone64/RESULTS.md`](../stone64/RESULTS.md) |
