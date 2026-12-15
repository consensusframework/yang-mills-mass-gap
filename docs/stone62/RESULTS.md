# Stone 62 — torus periodicity, the two-sign witness, and uniform decay for translated squares up to and including the half-turn

Integrated state of `main` at commit
[`43fc31fc1cc5581f21deeeb0035625d92eed9bb6`](https://github.com/consensusframework/yang-mills-mass-gap/commit/43fc31fc1cc5581f21deeeb0035625d92eed9bb6)
(merge of [PR #50](https://github.com/consensusframework/yang-mills-mass-gap/pull/50);
parents `ecc2e892f86ee37575785ac92c654ff510534381` and
`c262bfc335b157b3318ef1764905b427bedb8d54`; root tree
`ae040ff826ac1570be094118a494f08ea264d0fd`, `Phase3/` tree
`0c19bd132e64824e01b9a2048cb6f3d93e51b0b1`, `Phase3/LatticeGauge/` tree
`4234b50e59bc7eee2da3b03c9eba564385ee911f`). Four states are to be kept
apart: the **candidate** `c262bfc3…` (the audited commit, single parent
`ecc2e892…`, whose root tree is the merge's), the **scientific integration**
`43fc31fc…` (the merge above), the **documentary consolidation** (this
document and the audit records, merged after it) and the **deposit**. At
consolidation time (2026-12-14) Stone 62 was integrated on `main`, audited,
reviewed and CI-verified, but not part of any release and without a deposit
of its own: the most recent published version is **Version 61** (commit
`ecc2e892f86ee37575785ac92c654ff510534381`, tag `zenodo-v61`, GitHub Release
published on 2026-12-01, Zenodo version DOI
[10.5281/zenodo.24659882](https://doi.org/10.5281/zenodo.24659882), published
as informed by the coordinator and stated in the Release body — a version
DOI, distinct from the concept DOI 10.5281/zenodo.17397622 of all versions;
see §8 for the source of each status). Stone 62 is later than the Version 61
snapshot and is not in that deposit; it is cited by its commit. No DOI has
been reserved or communicated for a future Version 62.

> **Note added on 2026-12-15 (consolidation of Stone 63).** This record was
> written at the integration of Stone 62 (2026-12-14) and corrected on
> 2026-12-15 (PR #52); the statements of §§1–7 are kept as they were. Two
> later facts are recorded in §8 only: Version 62 was published as a GitHub
> Release (`zenodo-v62` → `57893cf2…`, 2026-12-15), with a Zenodo DOI
> reserved and not confirmed as published; and Stone 63 (integrated on
> `main` at `45951349…`, PR #53, 2026-12-15) proved, for the pair of
> translated squares of Result 16 and for each fixed `k ≥ 1`, that `c_N(k)`
> converges as `N` grows, with the finite-volume error
> `|c_M(k) − c∞(k)| ≤ K·exp(−(R+1)/2)` for `4R + 3 ≤ M`, `2k ≤ M`, and that
> the bound of Result 16 passes to the limit. The sentences of this record
> saying that Result 16 "does not give convergence in `N` for fixed `k`"
> remain true of Result 16 alone; the convergence is the later result of
> Stone 63, documented in [`docs/stone63/RESULTS.md`](../stone63/RESULTS.md),
> and it does not change the limits of Stone 62 (finite volume, one pair of
> squares, no infinite-volume state, no mass gap).

> **Scope.** Everything below is a theorem about a finite periodic
> four-dimensional lattice, proved against the definitions of this repository.
> The published target `HasLatticeMassGap` of `Translation.lean` is **used, not
> redefined**: on a periodic lattice the predicate holds if and only if
> `m > 0` and every correlation it quantifies over vanishes. Stone 62 exhibits a
> concrete instance in which it therefore fails, and proves, separately, a
> finite-volume decay estimate for one pair of translated elementary squares
> up to and including half a period, with constants that do not depend on the
> lattice size. The analytic part of that estimate is in the small-β
> (strong-coupling, Wilson convention) regime `0 ≤ β ≤ 1/40000`.
> Periodicity holds for any `β`; the witness uses `β = 0`. "Distance" is walk separation
> in the plaquette graph. The program is a formal, machine-checked study of
> finite-volume lattice gauge theory directed at the Yang–Mills existence and
> mass-gap problem: the two-sign instance is an obstruction to **that
> predicate in that instance**, not a counter-example to a physical mass gap;
> the physical problem remains open and is not claimed here. No thermodynamic
> or continuum limit, no convergence in the volume for a fixed shift, no
> extension of the decay estimate to arbitrary loops, no extension of the
> two-sign counterexample to other groups, no optimality of the
> separation parameter, no new target and no bibliographic priority is
> claimed. Nothing of the chain 49–61 is reopened.

## 1. The statements

Three new modules in `Phase3/LatticeGauge/`, registered by three globs in
`Phase3/lakefile.toml` (blob `8ed0d64d7faf6287f59a85d25b90274b0e3fb933`,
previously `3eab9b4b…`; the only pre-existing file touched, one line
replaced):

| Module | Namespace | Lines | Bytes | SHA-256 | Blob |
|---|---|---:|---:|---|---|
| [`TorusPeriodicity.lean`](../../Phase3/LatticeGauge/TorusPeriodicity.lean) (I) | `LatticeGauge.TorusPeriodicity` | 222 | 9,848 | `0d2c73474731ef71e979321c382ca6930a43d09dbe34945237785e1c6bd71217` | `9914283660a6504f6f08d5ed72a9be436858ed02` |
| [`ShiftedSquareSeparation.lean`](../../Phase3/LatticeGauge/ShiftedSquareSeparation.lean) (II) | `LatticeGauge.ShiftedSquareSeparation` | 479 | 22,728 | `a312bc2bac8f8e895cdc8101cc621a8b15f1e0715efddc68e6e48775f07d7cff` | `5ef6516c93eae89b2c1ffae868c877b9b3c24fa4` |
| [`SignWitness.lean`](../../Phase3/LatticeGauge/SignWitness.lean) (III) | `LatticeGauge.SignWitness` | 274 | 12,501 | `502a61f96efe3b3ecfb728ddb01d7e792f367a2f3e6f0e10703c2913c68f1d91` | `6b04549cf416719a7c7f4c99c3b533b010143991` |

The published objects, unchanged: the periodic lattice `Site N = Fin N ^ 4`
with its true `shift` and the configuration translation `translate d`
(`Translation.lean`); the Wilson loop `wilsonLoop χ U x p` of a list of steps
`p` from the site `x`; the connected correlation `truncatedCorrelation μm β χ
f g = ⟨f g⟩ − ⟨f⟩⟨g⟩` for the Gibbs expectation; and the target

```
HasLatticeMassGap μm β χ m :=
  0 < m ∧ ∀ (x : Site N) (p : List Step) (d : Dir), ∃ Cc : ℝ, ∀ k : ℕ,
    |truncatedCorrelation μm β χ (fun U => wilsonLoop χ U x p)
        (fun U => wilsonLoop χ ((translate d)^[k] U) x p)| ≤ Cc * exp(−m·k)
```

(`Translation.lean`, lines 177–185), in which the prefactor `Cc` may depend
on `x`, `p` and `d` but **not** on `k`, and `p` ranges over all lists of
steps, closed or not.

**Result 14 — periodic return and the characterization of the predicate (I).**
On the torus of extent `N > 0`, `N` shifts in any direction return every site
to itself and `(translate d)^[N] U = U` (`shift_iterate_self`,
`translate_iterate_self`; `translate_iterate_apply` records the orientation:
the `k`-fold translated configuration reads `U` at the `k`-fold shifted
site). Hence the connected correlation `c(k)` of the predicate's observable
pair is periodic, `c(k + j·N) = c(k)` for all natural `k` and `j`
(`truncatedCorrelation_translate_periodic`), and

```
hasLatticeMassGap_iff :
  HasLatticeMassGap μm β χ m ↔
    0 < m ∧ ∀ (x : Site N) (p : List Step) (d : Dir) (k : ℕ),
      truncatedCorrelation μm β χ (fun U => wilsonLoop χ U x p)
        (fun U => wilsonLoop χ ((translate d)^[k] U) x p) = 0 .
```

Forward: with `m > 0`, the same `Cc` bounds `|c(k)| = |c(k + jN)|` by
`Cc·exp(−m(k + jN))` for every `j`; shrinking along the progression forces
`c(k) = 0` for every residue `k`. Backward: `Cc = 0` serves when the
correlations vanish. **The predicate is equivalent to `m > 0` together with
the vanishing of every correlation it quantifies over.** The quantifiers are
preserved exactly (no closed-path hypothesis is added). Consequently a
strictly positive variance of one quantified Wilson observable refutes the
predicate in that instance for every `m` — by the periodic return, not by
the value at `k = 0` alone (`not_hasLatticeMassGap_of_variance_pos`). No
analytic regime is used.

**Result 15 — the two-sign witness (III).** For the group `ℤˣ = {−1, 1}` with
the discrete σ-algebra, the uniform law `signLaw = ½·δ₁ + ½·δ₋₁` (a
probability measure), `β = 0`, the sign character `signChar u = (u : ℝ)`,
the elementary square loop `sqLoop` at any site `x` and `N ≥ 2`:

```
not_hasLatticeMassGap_signs (hN : 2 ≤ N) (x : Site N) :
  ∀ m : ℝ, ¬ HasLatticeMassGap (N := N) signLaw 0 signChar m
```

and its instance `not_hasLatticeMassGap_signs_four` (`N = 4`, the loop at the
origin). Mechanism: the flip `flip ℓ₀ U` negates the sign on **one** link and
keeps the others; it preserves the product measure because the law is
symmetric under negation (`measurePreserving_neg_signLaw`,
`measurePreserving_flip`) — in `ℤˣ` multiplicative inversion fixes each
element while negation swaps them, and it is negation that the proof uses;
the loop is odd under the flip of its first link, which is read exactly once
while the other three links are distinct from it (this is where `2 ≤ N`
enters: it is needed for the mean, not for the pointwise identity of the
square of the value). Mean 0, second moment 1 (the sign squared is 1
pointwise), variance 1 (`truncatedCorrelation_sqLoop_self`), and by Result 14
`c(jN) = 1` at every full turn; for `N = 4`, `c(0) = c(4) = 1`. Nothing is
inferred for other groups, characters, values of `β` or observables, nor for
`0 < k < N`; the one-step closed path in `N = 1` discussed by the reviewer is
an observation on paper, not a fourth formal result.

**Result 16 — uniform bound for the shifted square up to and including the half-turn
(II).** For the elementary square in the (0,1) plane at a site `x`,
`sq x = (x, 0, 1)` with link support `sqSupport x` (four links), and its copy
`sqShift x k` shifted `k` steps in direction 2: the support of the copy is the
translation of the original (`sqSupport_shift_iterate`), and the second
observable of the predicate under the real translation is the loop read at
the shifted site (`wilsonLoop_sqLoop_translate_iterate`). For `0 < k < N`
the two supports are disjoint (`sqSupport_disjoint`); for `2k ≤ N` the
geometric lemma gives

```
walkBarrierSeparated_sq (x) (hk : 2 * k ≤ N) :
  WalkBarrierSeparated (sqSupport x) (sqSupport (sqShift x k)) (k − 1)
```

(natural subtraction; the half-turn `2k = N` included,
`walkBarrierSeparated_sq_half`), with neither disjointness nor separation as
a hypothesis: the coordinate-2 potential of a plaquette's site changes by at
most one unit per edge of the plaquette graph, with cyclic distance in
`Fin N`. The parameter `k − 1` is what this potential certifies; the module
states that it is **not claimed optimal** and does not prove that it is not.
Applying the Version 50 covariance theorem with the hypotheses it needs
(`dependsOnlyOn_sqLoop`, `dependsOnlyOn_sqLoop_translate`,
`abs_wilsonLoop_le_one`; each support has at most four links,
`card_supportLinkFinset_sq_le`, so `D = |s| + |s'| ≤ 8`):

```
abs_truncatedCorrelation_sqLoop_le_uniform
    (hβ : 0 ≤ β) (mχ : Measurable χ) (hχabs : ∀ g, |χ g| ≤ 1)
    (hsmall : β ≤ 1/40000) (x : Site N) (hk0 : 1 ≤ k) (hk : 2 * k ≤ N) :
  |truncatedCorrelation μm β χ (fun U => wilsonLoop χ U x sqLoop)
      (fun U => wilsonLoop χ ((translate dir2)^[k] U) x sqLoop)|
    ≤ 3 · exp(48/113) · exp(−(k − 1)/2) ,
```

the prefactor `3·exp(48/113)` independent of `N`, `x` and `k` in the domain
`1 ≤ k`, `2k ≤ N` (the decay factor carries `k`). The estimate is not a
monotonicity statement in `k`, is not extended to `k > N/2` or to `k = N`
(where the supports coincide and the correlation returns), does not give
convergence in `N` for fixed `k`, and the exponent is `−(k − 1)/2`, not
`−k/2`.

### Hypotheses, exactly as elaborated

| Hypothesis | Where | Meaning |
|---|---|---|
| `[NeZero N]` | everywhere | the torus has positive extent; used effectively (`0 < N` in the limit argument of Result 14 and in the cyclic arithmetic of Result 16) |
| `[Fintype (Site N)]` | Results 14–16 (expectations) | the finite lattice of the published expectation |
| `[Group G] [MeasurableSpace G]`, `μm : Measure G` | Results 14 and 16 | the data of the Gibbs expectation; Result 14 needs nothing more (no regime, no measurability of `χ`) |
| `2 ≤ N`, `x : Site N` | Result 15 | the first link of the square is read once and the other three are distinct from it (the mean); for `N = 1` the square collapses to the constant `1` and has variance `0` |
| the five `scoped` instances on `ℤˣ` | Result 15 | `MeasurableSpace`, `DiscreteMeasurableSpace`, `MeasurableMul₂`, `MeasurableInv`, `MeasurableNeg` on `ℤˣ`, activatable by `open scoped LatticeGauge.SignWitness`; the instance `IsProbabilityMeasure signLaw` is global and specific to `signLaw` |
| `[MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm]` | Result 16 only | the instances of the Version 50 theorem |
| `hβ : 0 ≤ β`, `hsmall : β ≤ 1/40000` | Result 16 only | small-β regime of the Version 50 theorem |
| `mχ : Measurable χ`, `hχabs : ∀ g, \|χ g\| ≤ 1` | Result 16 only | `χ : G → ℝ` bounded measurable; no character or invariance hypothesis |
| `1 ≤ k`, `2k ≤ N` | Result 16 only | the copy is a genuine shift (`k ≥ 1`, which with `2k ≤ N` gives `k < N`, hence disjointness) at or before the half-turn (separation) |

Not required anywhere: a closed path in Result 14, a character of `G`,
translation invariance of the measure, a uniform bound in the loop, any
hypothesis of disjointness or separation (both are proved), `k < N` as a
separate hypothesis, an optimality of `k − 1`.

## 2. The route, as formalized

Promoted from the feasibility file (gate 62-A, 2026-12-09: `T62A_P.lean`,
`T62A_G.lean`, `T62A_W.lean` and the integration file `T62A_All.lean`, 16
certificates; three elaboration attempts for P, two for W and two for the
integration file, the errors being elaboration slips corrected without
weakening any statement) to the three modules (gate 62-L, 2026-12-12), with
the Version 50 covariance theorem and the published `Translation.lean` as
the only scientific inputs. No hypothesis was added at any step.

- **Periodicity (I).** Coordinate by coordinate, `N` shifts return a site
  (`natCast_N_eq_zero`, the four `shift_iterate_*_coord` lemmas,
  `shift_iterate_self`); the translation iterates read the configuration at
  the iterated shift (`translate_iterate_apply`), hence return after `N`
  (`translate_iterate_self`) and after any `k + j·N`
  (`translate_iterate_add_mul_self`). The correlation is rewritten by that
  identity (`truncatedCorrelation_translate_periodic`); the forward direction
  of `hasLatticeMassGap_iff` bounds the fixed value `|c(k)|` by
  `Cc·exp(−m(k + jN))`, whose limit in `j` is `Cc·0` (Mathlib's
  `Real.tendsto_exp_neg_atTop_nhds_zero` composed with a linear map to
  `atTop`, `ge_of_tendsto'`), so `|c(k)| ≤ 0`; the backward direction takes
  `Cc = 0`. The corollary instantiates the vanishing at `k = 0` against a
  positive variance.
- **Geometry (II).** The square loop `[(0,+),(1,+),(0,−),(1,−)]` has
  end-point the base site (`pathEnd_sqLoop`) and holonomy read on the four
  links of `plaqLinkSet (sq x)` (`holonomy_sqLoop`); the link support of a
  shifted plaquette is the image of the support (`plaqLinkSet_shift`,
  `sqSupport_shift_iterate`); the coordinate-2 potential `c3` of a plaquette's
  site is constant or shifted by one on each link of the plaquette
  (`c3_of_mem_plaqLinkSet`, `c3_of_mem_sq`), two plaquettes sharing a link
  have potentials at cyclic distance at most one (`c3_step_of_shareLink`,
  `cd_sub_le_step`), and along a walk the cyclic distance `cd` grows by at
  most one per edge (`cd_le_of_walk`); with `cd (k : Fin N) = k` for `2k ≤ N`
  (`cd_natCast_of_two_mul_le`), every walk from a plaquette touching the first
  support to one touching the second has `k − 1 ≤ length + 1`
  (`walkBarrierSeparated_sq`). Disjointness for `0 < k < N` from the potential
  alone (`sqSupport_disjoint`).
- **Application (II).** `abs_gibbsCovariance_le_local_exp_decay` (Version 50)
  with `gibbsCovariance_eq_truncatedCorrelation` (`rfl` between identical
  definitions), the disjointness, the two `DependsOnlyOn`, the measurability
  of both loops (the second through
  `wilsonLoop_sqLoop_translate_iterate`), the majorants `1` and the
  separation `k − 1`; then `card_supportLinkFinset_sq_le` (`Finset.card_le_four`
  on the four-link insert) and `Real.exp_le_exp` give the uniform constant.
- **Witness (III).** `signLaw` is a probability measure
  (`ENNReal.inv_two_add_inv_two`); negation preserves it
  (`measurePreserving_neg_signLaw`); the one-link flip is a measurable
  involution (`flipEquiv`) preserving the product measure by Mathlib's
  `measurePreserving_pi` (`measurePreserving_flip`), so an odd integrand has
  integral zero (`integral_flip`, `integral_eq_zero_of_odd`); the square loop
  is odd under the flip of its first link (`wilsonLoop_sqLoop_flip`, using
  `shift_dir1_ne` for `2 ≤ N`); at `β = 0` the Gibbs expectation is the
  product-measure integral (`gibbsWeight_zero`, `gibbsExpectation_zero_eq`),
  the mean is `0`, the second moment `1` (`signChar_mul_self`), the variance
  `1`, and Result 14's corollary refutes the predicate.

The dependency **Translation.lean → I → III** and **Version 50 → II** is
intentional: the predicate is consumed as published, and the Version 50
estimate is the only analytic input.

## 3. The modules and their declarations

**82 declarations** in the three modules (63 `theorem`, 6 `def`,
1 `noncomputable def`, 1 `instance`, 5 `scoped instance`, 6 `abbrev`);
**76** in-file `#print axioms` commands (one per declaration except the six
`abbrev`s `dir0`, `dir1`, `dir2`, `sq`, `sqSupport`, `sqShift` of module II,
which have no command of their own; the QA1 certified them separately in its
test S0, an auditor's check and not a command of the modules); **77** lines
recognized by the textual count of the README (`grep -cE` of lines beginning
with `theorem`, `lemma`, `def`, `abbrev`, `structure`, `noncomputable def`,
`instance`, `inductive` or `class` followed by a space: it matches the
`abbrev`s and does not match the five `scoped instance` lines). The three
numbers differ and are all recorded; the method is not changed.

| Module | Lines | Declarations | README regex | `#print axioms` |
|---|---:|---:|---:|---:|
| `TorusPeriodicity` | 222 | 12 (12 `theorem`) | 12 | 12 |
| `ShiftedSquareSeparation` | 479 | 41 (32 `theorem`, 3 `def`, 6 `abbrev`) | 41 | 35 |
| `SignWitness` | 274 | 29 (19 `theorem`, 3 `def`, 1 `noncomputable def`, 1 `instance`, 5 `scoped instance`) | 24 | 29 |
| Sum | 975 | 82 | 77 | 76 |

No pre-existing module was modified; the diff from the base is exactly the
three new files (mode `100644`) and the one replaced line of
`Phase3/lakefile.toml`, +976/−1 (122 → 125 modules). The textual count of the
README gives **2,026** declaration lines for the library at the candidate and
at the merge (1,949 + 77) and **509** commands (433 + 76) — 2,026 is not a
number of theorems.

Principal declarations and the lines they occupy:

| Module | Line | Kind | Declaration | Content |
|---|---|---|---|---|
| I | 95 | theorem | `shift_iterate_self` | `(fun y => shift y d)^[N] x = x` |
| I | 105 | theorem | `translate_iterate_apply` | `(translate d)^[k] U ℓ = U ((shift · d)^[k] ℓ.1, ℓ.2)` |
| I | 115 | theorem | `translate_iterate_self` | `(translate d)^[N] U = U` |
| I | 121 | theorem | `translate_iterate_add_mul_self` | return after `k + j·N` |
| I | 135 | theorem | `truncatedCorrelation_translate_periodic` | `c(k + j·N) = c(k)` |
| I | 151 | theorem | `hasLatticeMassGap_iff` | Result 14 |
| I | 194 | theorem | `not_hasLatticeMassGap_of_variance_pos` | the corollary |
| II | 72–74, 80, 83, 86 | `abbrev` | `dir0`, `dir1`, `dir2`, `sq`, `sqSupport`, `sqShift` | the directions, the square, its support, its shift |
| II | 77, 89, 215 | `def` | `c3`, `sqLoop`, `cd` | the coordinate-2 potential, the loop, the cyclic distance |
| II | 122 | theorem | `sqSupport_shift_iterate` | the support of the copy is the translated support |
| II | 153 | theorem | `wilsonLoop_sqLoop_translate_iterate` | the second observable under the real translation |
| II | 162, 174 | theorem | `dependsOnlyOn_sqLoop`, `dependsOnlyOn_sqLoop_translate` | locality of the two loops |
| II | 277 | theorem | `cd_le_of_walk` | the potential along a walk |
| II | 314 | theorem | `sqSupport_disjoint` | disjointness for `0 < k < N` |
| II | 333, 358 | theorem | `walkBarrierSeparated_sq`, `walkBarrierSeparated_sq_half` | separation `k − 1` for `2k ≤ N`, the half-turn |
| II | 371 | theorem | `card_supportLinkFinset_sq_le` | at most four links |
| II | 389 | theorem | `abs_truncatedCorrelation_sqLoop_le` | the Version 50 bound with `D = \|s\| + \|s'\|` |
| II | 414 | theorem | `abs_truncatedCorrelation_sqLoop_le_uniform` | Result 16 |
| III | 59–64 | `scoped instance` | the five instances on `ℤˣ` | discrete σ-algebra and measurability |
| III | 67, 70 | `noncomputable def`, `instance` | `signLaw`, `instIsProbabilityMeasureSignLaw` | the uniform law, a probability measure (global instance) |
| III | 75 | `def` | `signChar` | the sign character |
| III | 91 | theorem | `measurePreserving_neg_signLaw` | symmetry of the law under negation |
| III | 107, 121 | `def` | `flip`, `flipEquiv` | the one-link negation, as a measurable involution |
| III | 131 | theorem | `measurePreserving_flip` | the flip preserves the product measure |
| III | 174 | theorem | `wilsonLoop_sqLoop_flip` | the loop is odd under the flip of its first link |
| III | 202, 209, 219 | theorem | `gibbsExpectation_sqLoop_zero`, `gibbsExpectation_sqLoop_sq`, `truncatedCorrelation_sqLoop_self` | mean 0, second moment 1, variance 1 |
| III | 231, 237 | theorem | `not_hasLatticeMassGap_signs`, `not_hasLatticeMassGap_signs_four` | Result 15 and its `N = 4` instance |

Imports: module I imports `Mathlib` and `LatticeGauge.Translation`; module II
imports `LatticeGauge.TorusPeriodicity`, `LatticeGauge.WalkSeparation`,
`LatticeGauge.CovarianceDecay` and `LatticeGauge.WilsonExpectation`; module
III imports `LatticeGauge.ShiftedSquareSeparation` and
`LatticeGauge.WilsonExpectation`. Real dependencies, in code: from
`Translation.lean` the definitions `shift`, `translate`,
`truncatedCorrelation` and `HasLatticeMassGap`; from Version 50
`abs_gibbsCovariance_le_local_exp_decay` and
`gibbsCovariance_eq_truncatedCorrelation`; from `WalkSeparation.lean` the
predicate `WalkBarrierSeparated`; from `WilsonExpectation.lean` the
measurability and the bound of Wilson loops; from `Beta0.lean` the product
form at `β = 0` (`gibbsExpectation_zero_eq` restates the base lemma locally,
a duplication recorded by the reviewer as a suggestion, not a defect); from
Mathlib `measurePreserving_pi`, `MeasurePreserving.integral_comp`,
`Real.tendsto_exp_neg_atTop_nhds_zero`, `ge_of_tendsto'`,
`Finset.card_le_four`, `Fin.val_cast_of_lt`, `Int.units_eq_one_or` and the
usual algebra. Hygiene in the code: 0 `sorry`, `admit`, `native_decide`,
scientific `axiom`, `unsafe`, `implemented_by`, `set_option`, `maxHeartbeats`,
linter silenced; the words `sorry` and `native_decide` occur once in each
module, in the "Hygiene:" line of the header comment, and nowhere in a proof;
linters active; 0 warnings in the three modules.

Origin of the proposal: the scientific architecture of GPT Astra / Can (tape
62-A, feasibility; tape 62-L, construction); the route was proposed on paper
and compiled in Lean by the constructing instance only. The feasibility file
was promoted to the three modules under the same names and gates; the tests
were kept outside the tree (`T62L_api_tests.lean`, 10 test certificates and
19 `#check` signatures).

## 4. Interfaces, control cases and limits

| Case | Declaration or test | Content |
|---|---|---|
| orientation and return | `translate_iterate_apply`, `translate_iterate_self`; T1 (constructor), S1a–c (auditor) | the translated configuration reads the shifted site; `N` steps return; in `N = 5` the residue `13 = 3 + 2·5` is the residue `3` and three steps are **not** the identity (auditor's own calculation) |
| the equivalence without the module | S1d–f (auditor) | a quantity constant along `k + jN` and dominated by `Cc·e^{−m(k+jN)}` is zero: both directions of Result 14 re-derived with the auditor's own lemma, without `hasLatticeMassGap_iff` or `truncatedCorrelation_translate_periodic`, with general `β`, `χ`, `μm` and only `Group G`, `MeasurableSpace G` |
| the domain of `p` | S1g (auditor); Kimi §2.4 | the predicate quantifies over every `p : List Step`, closed or not; the bound is extracted for an open one-step path. Preserved as published |
| sign witness, `N = 4` | T1 (constructor), S2e/f (auditor) | `c(0) = c(4) = 1` (and `c(8) = 1`): the correlation returns to `1` at every full turn, no decay; refutation for every `m`; nothing asserted for `0 < k < N` |
| `N = 2`, `N = 1` | S2e, S2g (auditor); Kimi §3.3 with its errata C1 §1 | `N = 2` is the minimal case of the witness; in `N = 1` the square loop is the constant `1`, is **not** odd under the flip and has variance `0`, so `2 ≤ N` is really used; the reviewer's errata records that in `N = 1` the one-step closed path `[(dir0, +)]` would refute the predicate on paper — an observation, not a formal statement of the module |
| negation vs. inversion | `measurePreserving_neg_signLaw`, `flip`; Kimi §3.2; constructor's errata C2 §1 | in `ℤˣ` the group inverse fixes each element (`u⁻¹ = u`), negation swaps them; the flip is a negation and the proof uses the symmetry of the law under negation |
| the scope of the instances | S2b (auditor); constructor's errata C1 §P-1 and C2 §1 | outside `open scoped LatticeGauge.SignWitness` Lean finds Mathlib's `Units.instMeasurableSpace` for `ℤˣ`, a different term for the same σ-algebra (proved by the auditor); `IsProbabilityMeasure signLaw` is a global instance specific to `signLaw`; `SignWitness.flip` is ambiguous with `_root_.flip` when the namespace is opened (the auditor qualified it) |
| support, disjointness, separation | T2a/b (constructor), S3a/b (auditor) | `sqShift (0,0,3,0) 2 = (0,0,1,0)` in `N = 4` (the border crossed) and the supports disjoint; the separation `k − 1` for `2k ≤ N` re-derived by the auditor from the walk lemmas and its own negation lemma, without `walkBarrierSeparated_sq(_half)` |
| what the parameter `1` tests | T2c/d (constructor); S3c (auditor); constructor's errata C2 §2 | `WalkBarrierSeparated R₁ R₂ 1` holds for **any** two regions (`1 ≤ length + 1` always): T2c/d instantiate the two theorems at the half-turn `2·2 = 4` and certify that they apply, not a walk length; none of T2a–T2d discriminates the length; T2b is informative for disjointness only |
| separations with content | S3f–h (auditor) | `N = 8`, `k = 4`, initial coordinate `7`: arrival `3`, disjoint, parameter `3`, which forces every walk to have length `≥ 2`; `N = 7`, `k = 3`: arrival `1`, parameter `2`; beyond the half-turn (`N = 8`, `k = 7`) the conclusion `k − 1` is **false** (a walk of length `0`), so `2k ≤ N` is really used — refutations by witness, not open goals |
| `k = 0` and `k = N` | T3 (constructor), S3d (auditor) | the supports coincide and the disjointness fails: the hypothesis `k < N` (implied by `1 ≤ k`, `2k ≤ N`) cannot be dropped |
| the parameter is not optimal, and not claimed so | S3e (auditor); Kimi §4.6 with its errata C1 §2; A1 C-2 | in `k = 1` the plaquette `(x, 0, 2)` touches both supports and the walk of length `0` refutes the parameter `2`: there the largest valid parameter is `1`, above the `k − 1 = 0` of the theorem; for `k ≥ 2` nothing is proved or refuted about a larger parameter; the module says "it is NOT claimed optimal" — it neither claims optimality nor proves sub-optimality; the reviewer's argument for `n = k` in both directions is on paper and is not promoted |
| the uniform constant | T4 (constructor), S4a–e (auditor) | at most four links per support (`N = 1` has two, `N = 2` four); `6·(4 + 4)/113 = 48/113`; `((k − 1 : ℕ) : ℝ) = k − 1` under `1 ≤ k` (in `k = 0` the natural subtraction would truncate, a case excluded); the bound re-derived from the Version 50 theorem and the local lemmas without the two final estimates; instance `N = 8`, `k = 4`: `3·e^{48/113}·e^{−3/2}`; on the domain `N ≥ 2` and the four links of each square are distinct, so `D = 8` exactly (Kimi C1 §4.3) |
| what the bound does and does not say | Kimi §5.4 with its errata C1 §3 | the pair is exactly the predicate's for `p = sqLoop`, `d = dir2`; controlled: `1 ≤ k`, `2k ≤ N`. For fixed `k` and growing `N` the bound is constant, uniform but not tending to zero (no convergence in the volume from this estimate alone); within `2k ≤ N` the right-hand side tends to zero as `k` grows; `k = N` is outside the domain and the correlation returns. The reviewer's control of `N/2 < k < N` by the cyclic distance through the second face is an argument on paper, not formalized here |
| the value at `k = 0` alone | Kimi errata C1 §3.1 | `c(0) = 1` alone satisfies the bound with any `Cc ≥ 1`; the contradiction for `m > 0` comes from the repetition at the full turns with the same `Cc` |
| arithmetic aside (not a theorem) | A1 / QA1 O-5 | since `\|corr\| ≤ 2` trivially, the bound `3·e^{48/113}·e^{−(k−1)/2}` is below `2` only from `k = 3` on (≈ 4.59 at `k = 1`, ≈ 2.78 at `k = 2`, ≈ 1.69 at `k = 3`) |

The result is of finite volume, on periodic four-dimensional lattices; the
analytic part is in the declared regime; it does not construct a
thermodynamic or continuum limit or a mass gap, does not prove the Clay
problem, and does not extend the two-sign witness to other groups,
characters or values of `β`. The decay bound does not cover arbitrary loops
or shifts beyond the half-turn. No claim is made about convergence in the
volume, monotonicity in `k`, optimality of the separation
parameter, a new or restated target, a new Gibbs measure, boundary condition,
new constant or bibliographic priority. The subsequent local essays on a
"common window" between two volumes (J2) are not part of Stone 62 and are not
prerequisites of it.

## 5. Kernel certificates and CI

- The three modules carry 76 in-file `#print axioms` commands (12 + 35 + 29;
  one per declaration except the six `abbrev`s); the library carries 509
  in-file commands at `c262bfc3…` and at `43fc31fc…` (433 + 76). These are
  certificate commands, not a count of theorems and not a global inventory
  of the axioms of every declaration. Of the 76 new outputs, 55 report the
  full triple `[propext, Classical.choice, Quot.sound]`, 18 report
  `[propext, Quot.sound]`, 1 reports `[propext]` and 2 (the definitions `c3`
  and `cd`) depend on no axiom; all are subsets of the three admissible
  axioms, none contains `sorryAx`; the three principal declarations of this
  stone report the full triple. The 433 earlier outputs all report the full
  triple. The 10 certificates of the constructor's test file and the
  auditor's own certificates (the six `abbrev`s included, which depend on
  `[propext, Quot.sound]`) are not added to the 509.
- The CI runs emit **512 axiom outputs = 509 of the build + 3 of the workflow
  step** on the Version 49–51 capstones, for **510 distinct names**: two of
  the three workflow outputs repeat names already certified by the build
  (`abs_gibbsCovariance_le_local_exp_decay`,
  `abs_gibbsExpectation_sub_activityRestrictedExpectation_le_local_exp_decay`,
  multiplicity 2 each), and the third,
  `LatticeGauge.logPartition_eq_tsum_unrooted`, adds a name to the list
  emitted by the build; it is not a new theorem added by the workflow. The
  reading recomposes each list up to its closing bracket, accepts empty lists
  and names with apostrophes, and checks names and multiplicities. The
  workflow itself tests nominally only the three names of its dedicated
  step; the 13 `main_results` of `formalization.yaml` at Version 61 and the
  16 of this consolidation (the 13 plus the three new principal names) are
  cross-checked against the same logs by the publication's control scripts
  (13/13 at the integration, 16/16 at this consolidation); nothing in the
  workflow was modified.
- Hygiene in the modules: 114 inherited build warnings (unchanged since
  Version 50), none in the three new modules.
- Publication protocol: one candidate commit over the then-current `main`
  (the Version 61 snapshot `ecc2e892…`), delivered as a verifiable git
  bundle; the QA1 audit and the adversarial reading before publication, with
  the auditor's addendum and the reviewer's errata received before the push,
  and the constructor's two errata to its own report issued before the push;
  push of the audited commit, a non-draft pull request, `build-phase3` green
  on the pull-request head, a normal merge with the expected head SHA locked
  (no squash, no rebase), and `build-phase3` green again on `main` at the
  merge commit.

| Candidate | PR | PR run (`build-phase3`) | Merge commit on `main` | `main` run |
|---|---|---|---|---|
| `c262bfc335b157b3318ef1764905b427bedb8d54` | [#50](https://github.com/consensusframework/yang-mills-mass-gap/pull/50) | [527](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/49352593257) (id 49352593257, job 151877653783) | `43fc31fc1cc5581f21deeeb0035625d92eed9bb6` | [528](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/49354901919) (id 49354901919, job 151885926975) |

Custody note: the pull-request run 527 is associated with the head
`c262bfc3…`, but its effective checkout was the provisional merge commit
`3be6a2d33f56ff7a91110a5aa1affbd417417913` ("Merge c262bfc3… into
ecc2e892…"), as recorded in the job log read by the publishing instance
(`docs/audits/stone62/publication/RELATORIO_62-P.md`); the publishing
instance fetched that object through `refs/pull/50/merge` and verified
locally that its parents are the base and the candidate, in that order, and
its root tree is the candidate's; run 528 compiled the definitive merge
`43fc31fc…` itself. The run metadata alone do not prove the effective
checkout; the attribution is to the log reading and to the fetched object.
Both runs (2026-12-14, 17:49–17:59 UTC and 18:01–18:11 UTC):
`Build completed successfully`; the dependency manifest `c376bbe9…1227`
recorded and verified after the resolution and after the build, the nine
dependencies checked out at the recorded revisions, no `lake update`; **125
`LatticeGauge` modules built, 125 distinct names, 0 replayed**; the nine
`Built` targets outside `LatticeGauge` are the Mathlib cache tool, not nine
rebuilt packages; 0 errors; 114 warnings, all in `LatticeGauge/`, none in
the three new modules, none from dependencies, the full warning blocks
identical as a multiset to the QA1 baseline of this stone and to the Version
61 CI log; 512 axiom outputs, all admissible, the 76 of the three modules
included; no `sorryAx`; the certificate maps and the warning multisets of
the two runs identical to each other and to the QA1 and constructor clean
builds. The two logs are preserved in
`docs/audits/stone62/packages/STONE62P_evidence.zip`.

Toolchain at `43fc31fc…`: Lean `4.15.0`, Mathlib `v4.15.0` (pinned in
`Phase3/lakefile.toml`; resolved manifest `Phase3/lake-manifest.json`,
SHA-256 `c376bbe93b56fd85fde0a790889f721c578e2a710c300de77b9de8a0c8dc1227`,
Mathlib `9837ca9d65d9de6fad1ef4381750ca688774e608`); the library has 125
modules, 41,783 Lean source lines and 2,026 top-level declaration lines by
the textual count (1,949 at Version 61 plus the 77 lines of the three
modules that the regex matches; the modules have 82 declarations and 63
theorems) — 2,026 is not a number of theorems.

## 6. Relation to the published target and to Version 50

In `Translation.lean` the rate `m` is a parameter of the predicate. The
predicate requires `m > 0` and, for each `x, p, d`, a prefactor `Cc`
independent of `k` such that `|c(k)| ≤ Cc · exp(−m·k)` at every shift.
Stone 62 keeps that definition. On the periodic lattice the correlation
returns at every full period, so the predicate holds exactly when `m > 0`
and all those correlations vanish. Stone 62 exhibits a
concrete instance (two signs, uniform law, `β = 0`, sign character, `N ≥ 2`)
in which one quantified observable has variance `1`, so that the target
fails there for every `m`; and it proves, from the Version 50 covariance
theorem, that for one pair of elementary squares translated by `k` steps,
`1 ≤ k`, `2k ≤ N`, the connected correlation decays as `exp(−(k − 1)/2)`
with a prefactor independent of the lattice size. The first two results
explain why a decay target on a periodic lattice has to be restated (the
restatement is not made here); the third is a finite-volume estimate whose
constant survives the growth of the box, for that family of observables and
up to the half-turn. Version 50 is consumed (one application of its theorem,
with the hypotheses discharged by this stone); the earlier stability chain
51–61 is not used and not reopened.

## 7. Audits and review

Recorded, with hashes and provenance, in
[`docs/audits/stone62/`](../audits/stone62/README.md). Three kinds of
evidence with distinct scopes, plus the constructor's own report with its
recovery addendum and two errata; none is specialized human mathematical
review. No complementary execution on a third platform was received for this
stone, and Gemini did not participate.

- **Construction (62-L) with its recovery addendum and errata C1 and C2** —
  the constructor's own report and its corrections, preserved as the
  implementer's record, **not** an independent reproduction: the constructor
  executed Lean (directed build, three clean rebuilds of the project, the
  last one corresponding to the candidate with 125 modules built, 0
  replayed, 509 certificates, 114 inherited warnings and 0 new; external API
  tests with 10 certificates and 19 `#check` signatures) on its own bench on
  2026-12-12. The addendum (2026-12-13) records that the session's container
  was replaced after the delivery, that the local branch, the bench and the
  original report were lost from that disk, and that the candidate was
  restored from the delivered bundle as the same Git object (same SHA-1) and
  the original report recovered byte-identical from the coordination's copy;
  no Lean was re-executed in the recovery. The errata C1 (2026-12-14, five
  precisions P-1 to P-5 prompted by the QA1 addendum: the scope of the
  instances, the 19 signature outputs versus the 18 of the extract, what the
  tests T2c/d exercise, the lexical mentions in the header comments, the
  absence of a dedicated log of the bundle verification in the package and
  the contemporaneity of the "0 PRs" record) and C2 (2026-12-14, two
  corrections of C1's wording prompted by the coordination: negation is not
  inversion in `ℤˣ`; none of T2a–T2d discriminates the walk length) prevail
  where they correct; nothing concerns the candidate, the proofs or the
  gates.
- **62-QA1 with its addendum A1** — reproduction by execution of the
  candidate `c262bfc3…` by a separate Claude instance (session model id
  `claude-fable-5-2` as the report declares; same model family as the
  constructor; prior exposure declared, not blind; the tape, the custody
  files, the three modules and the commit message read before the build,
  with the constructor's reference numbers; the constructor's tests, logs and
  matrices opened only in a second pass after the auditor's own conclusions,
  recorded in `PRELIMINARY_CONCLUSIONS_first_pass.md`). Reconstruction of the
  commit from the bundle on the bench of the Stone 60 and 61 audits
  (dependencies copied from its Stone 61 worktree, originally from the
  Mathlib community cache at the nine manifest revisions, 9/9 checked, no
  `lake update`, not recompiled); no project artifact before the build;
  single integral `lake build` 2026-12-14, 14:20:25Z → 14:33:11Z, 766 s,
  exit 0, **125 modules built (125 distinct names), 0 replayed**, 0 errors,
  509 certificates audited by name and origin (165 multi-line, 3 with
  apostrophes, 2 empty), 0 `sorryAx`, manifest identical before the
  dependencies, before and after the build; 114 inherited warning blocks
  identical to the Stone 61 QA1 baseline, none in the three modules; own
  certificates S0 of the 82 declarations (the six `abbrev`s included, an
  auditor's check) and `#check` of the 82 signatures; own tests S1–S4 (the
  equivalence re-derived without the module's theorems; the `N = 1` collapse;
  the scope of the instances; the separation re-derived without the module's
  theorems; the parameter `1` holding for any regions; the separations with
  content at `N = 8`, `k = 4` and `N = 7`, `k = 3`; the failure beyond the
  half-turn; the uniform constant re-derived without the two final
  estimates); the constructor's tests re-executed in the second pass (same
  results; the re-execution does not transfer their authorship). Verdict
  `PASS NO ESCOPO` with one documentary pendency, the constructor's report
  not having reached the auditor (D-1), and two documentary limits of the
  constructor's materials (D-2, the 18-of-19 extract; D-3, the parameter `1`
  in T2c/d). The addendum A1 (2026-12-14, by the same instance) closes D-1
  after reading the original report byte-identical to its reference,
  confirms its content against the auditor's records, keeps D-2 and D-3 as
  non-blocking limits, recommends five precisions to the constructor (P-1 to
  P-5, taken up by the constructor's errata C1), and corrects two points of
  the auditor's own report (C-1: the constructor's three clean-rebuild logs
  have 120, 117 and 114 project warnings, 6, 3 and 0 new, so only the last
  corresponds to the candidate; C-2: the module does not claim optimality
  and does not prove sub-optimality, the question being open outside
  `k = 1`). Final verdict `PASS NO ESCOPO`, no documentary pendency.
- **62-K-ADV with its errata C1** — adversarial review by **Kimi (K-ADV)**, as
  the documents identify the reviewer, a different model family, by reading
  and mathematical analysis of the three modules in full and of the
  interfaces consumed (`Translation.lean`, `WalkSeparation.lean`,
  `CovarianceDecay.lean`, `Beta0.lean`, `WilsonLoop.lean`), read in the
  frozen sources of the parent, with own custody checks (the transport
  manifest, the base pack and the bundle reconstructed offline, the three
  blobs and three trees recomputed in Python and cross-checked against `git
  rev-parse`, the diff regenerated byte for byte, the public base read from
  the remote, the arithmetic 82 = 76 + 6 confirmed) **without any Lean
  execution**; prior exposure declared, not blind; the SSH signature of the
  commit observed, not authenticated; the QA1, the constructor's tests, logs
  and report not consulted (excluded by its tape). Four axes (what the
  predicate requires; the validity of the witness; the geometry of the seam,
  with a battery of shifts `0`, `1`, the even half-turn, the odd last step
  before it, `N − 1` and `N`; where the volume enters), no mathematical
  defect, no custody finding, one documentation nit (the phrase "constants
  independent of `N`, `x` and `k`" refers to the prefactor), three future
  suggestions not blocking (a sharper parameter `n = k`, the strictness of
  the four-link bound at `N = 1`, the duplicated `β = 0` lemma). Verdict
  `PASS NO ESCOPO` (2026-12-14, 16:36 UTC). One errata (C1, 2026-12-14,
  17:06 UTC, by the same instance, prompted by the coordination's
  observations) corrects points of the **report** and keeps the verdict:
  the statement "no refutation would be possible" in `N = 1` is delimited to
  the elementary square (on paper a one-step closed path would refute the
  predicate there; not a formal statement of the module); the module does
  not claim optimality nor prove sub-optimality, and the reviewer's
  arguments for `n = k`, for the complementary step `N − k` and for `N = 1`
  are observations on paper; `c(0) = 1` alone does not contradict the bound
  — the contradiction comes from the repetition at the full turns with the
  same prefactor; "impossible to control" for `k > N/2` is retracted in
  favour of control by the cyclic distance on paper, with `k = N` outside
  any decay; and three short precisions (the `.blob` files were local
  working copies, not package entries; "one and the same `Cc`", not a unique
  one; on the domain the four links of each square are distinct, so `D = 8`
  exactly). The errata records that its new arguments are by reading and
  that Mathlib lemmas were checked in their uses inside the modules, not in
  Mathlib's files. The hash of the errata was measured by the coordination
  on reception; it is not presented as an independent attestation by the
  emitter. The coordination's own reading precisions — disjointness alone
  does not give `n ≥ 2`, whereas `n ≥ 2` implies disjointness; the
  identification of the two correlation names in the same order does not
  dispense with commutativity if the factors are swapped — are the
  coordination's and are not attributed to a further errata of the reviewer.
- **62-P** — the publication report of the constructing/publishing instance
  (a custody record, not an audit), with the operational package of the two
  CI logs, the Git reconstruction, the GitHub state and rules read through
  the API (the ruleset of `main`: pull request required, merge method only,
  the check `build-phase3` required with the strict policy; the
  branch-protection endpoint answered 403 for the session's credential, a
  limitation recorded and not circumvented), the control maps of the
  certificates (the 13 principal names of Version 61 found 13/13 in both
  logs; 510 names with the same axiom sets as the QA1 and constructor
  builds), and the constructor's errata C2 issued before the push.
- **GPT Astra / Can** — scientific architecture and review: the tapes 62-A
  (feasibility), 62-L (construction), 62-P (integration) and this
  consolidation; the recovery package after the container replacement; the
  observations that prompted the reviewer's errata and the constructor's
  errata C2; the control scripts of the publication; no Lean build of its
  own.

## 8. Version records

For Version 61 the two publication statuses have different sources and are
kept apart: the **GitHub** state was read through the GitHub API by the
consolidating session; the **Zenodo** state is recorded as informed by the
coordinator and as stated in the body of the GitHub Release, the
consolidating session not having consulted Zenodo. The exact Zenodo
publication date of Version 61 is not inferred from the GitHub Release date.

| Step | Record |
|---|---|
| Version 61 (the current published version) | commit `ecc2e892f86ee37575785ac92c654ff510534381` (merge of PR #49, the documentary consolidation of Stone 61; Stone 61 itself integrated at `fea349be…`, PR #48), tag **`zenodo-v61`** (simple tag → `ecc2e892…`; the series spelling, the tag `Zenodo-v60` of Version 60 keeping its capital Z as created), **GitHub Release** [`zenodo-v61`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v61) published on 2026-12-01 (`draft = false`, `published_at` 2026-12-01T12:16:08Z; read through the GitHub API by the consolidating session) with four assets (`yang-mills-mass-gap-zenodo-v61.zip`, 2,737,490 bytes, digest `sha256:163f831f…8f98`; `RELEASE_NOTES_PEDRA61.md`, 19,562 bytes, `071afb2c…0e2a`, as updated by the coordinator with the DOI after the original packaging of 19,137 bytes; `MANIFEST_v61.txt`, 44,386 bytes, `fd9be0a6…b324`; `SHA256SUMS.txt`, 275 bytes, `adfe2a63…549f`, updated with the notes; sizes and digests as reported by the API, the snapshot and the manifest equal to those of the packaging delivery 61-RELEASE-L; not a new comparison of downloaded bytes); **Zenodo** version DOI [10.5281/zenodo.24659882](https://doi.org/10.5281/zenodo.24659882) (concept DOI 10.5281/zenodo.17397622), **published**, as informed by the coordinator and as stated in the Release body — the DOI that Stone 61's consolidation recorded as a reservation; the exact Zenodo publication date was not established by the materials of this consolidation and is not inferred from the Release date. The deposit contains Stones 52–61 and the committed dependency manifest, and not Stone 62 |
| Stone 62 | **integrated** on `main` at `43fc31fc…` (2026-12-14, PR #50), audited (QA1 2026-12-14, with its addendum A1 of the same day), reviewed (Kimi, 2026-12-14 16:36 UTC, with its errata C1 of 17:06 UTC) and CI-verified (runs 527 and 528); **publication state: no tag, no Release, no deposit and no reserved DOI of its own** (no `zenodo-v62` tag or Release exists at consolidation time, as read through the GitHub API; no Version 62 DOI has been communicated); Version 61 remains the published version of reference. Stone 62 is cited by its commit. A future Version 62, if deposited, will be packaged from the definitive documentary merge in a step of its own |
| Version 62 (added 2026-12-15) | documentary consolidation of Stone 62 at `d3689b36f668466bbe9e31c4aa177390d6fb2b6a` (PR #51, 2026-12-14, CI runs 529 and 530) and documentary correction at `57893cf2d46ef7b8c58b569c0cdc87171638f3fa` (PR #52, 2026-12-15, CI runs 531 and 532); tag **`zenodo-v62`** (simple tag → `57893cf2…`), **GitHub Release** [`zenodo-v62`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v62) published by the coordinator on 2026-12-15 (`draft = false`, `published_at` 2026-12-15T12:59:04Z; read through the GitHub API by the Stone 63 consolidating session) with four assets (`yang-mills-mass-gap-zenodo-v62.zip`, 3,075,256 bytes, digest `sha256:c2fc390a…fe4b`; `RELEASE_NOTES_PEDRA62.md`, 26,061 bytes, `8f7ed735…b378`, as uploaded by the coordinator; `MANIFEST_v62.txt`, 47,761 bytes, `6888532a…ae72`; `SHA256SUMS.txt`, 275 bytes, `caf203c3…14d4`; sizes and digests as reported by the API, not a new comparison of downloaded bytes); **Zenodo** version DOI [10.5281/zenodo.25234588](https://doi.org/10.5281/zenodo.25234588) (concept DOI 10.5281/zenodo.17397622) **reserved**, as informed by the coordinator and stated in the Release body; its publication on Zenodo was not confirmed by the materials of the Stone 63 consolidation. The snapshot contains Stones 52–62 and the committed dependency manifest, and not Stone 63 |
| Stone 63 (added 2026-12-15) | **integrated** on `main` at `45951349df8d6e239084e5d4dc4dae240a1c4d8f` (PR #53, 2026-12-15; parents `57893cf2…` and `50dec458…`), audited, reviewed and CI-verified (runs 533 and 534); no tag, Release, deposit or reserved DOI of its own; see [`docs/stone63/RESULTS.md`](../stone63/RESULTS.md) |
