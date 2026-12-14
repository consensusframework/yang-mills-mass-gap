# Stone 61 — the metric quotient of a reach component by the optimal cost, and the descent of the profile functional to it

Integrated state of `main` at commit
[`fea349beb4f5a773e379eee0a6aa96a457f2b759`](https://github.com/consensusframework/yang-mills-mass-gap/commit/fea349beb4f5a773e379eee0a6aa96a457f2b759)
(merge of [PR #48](https://github.com/consensusframework/yang-mills-mass-gap/pull/48);
parents `3c91be1c44033638c9fd002ba6684ca5c736f10e` and
`bbff85082a694d9ca136b488e6d1a6973002c1bf`; root tree
`732c5d4776750b65be3241d177a7ff829ae5f039`, `Phase3/` tree
`f7e04518e81d134771fc453f3b8e10b4b9e29640`, `Phase3/LatticeGauge/` tree
`0470c4872550ba06b0eab536af5233d7dc5b8b9a`). Four states are to be kept
apart: the **candidate** `bbff8508…` (the audited commit, single parent
`3c91be1c…`, whose root tree is the merge's), the **scientific integration**
`fea349be…` (the merge above), the **documentary consolidation** (this
document and the audit records, merged after it) and the **deposit**. At
consolidation time (2026-11-29) Stone 61 was integrated on `main`, audited,
reviewed and CI-verified, but not part of any release and without a deposit
of its own: the most recent published version is **Version 60** (commit
`3c91be1c44033638c9fd002ba6684ca5c736f10e`, tag `Zenodo-v60` — written with a
capital Z, as created; it is preserved exactly and not renamed — GitHub
Release published on 2026-11-23, Zenodo record DOI
[10.5281/zenodo.24466952](https://doi.org/10.5281/zenodo.24466952), whose
publication is confirmed by the coordinator and stated in the Release body;
see §8 for the source of each status). Stone 61 is later than the Version 60
snapshot and is not in that deposit; it is cited by its commit. A DOI for the
future Version 61 is **reserved**, not published: `10.5281/zenodo.24659882`,
as communicated by the coordinator from a capture of a Zenodo new-version
draft showing zero files; this records a reservation and not a deposit (§8).

> **Note added on 2026-12-14 (consolidation of Stone 62).** After this
> consolidation, Version 61 was published from the documentary merge
> `ecc2e892f86ee37575785ac92c654ff510534381` (merge of PR #49): tag
> `zenodo-v61`, GitHub Release of 2026-12-01 and Zenodo version DOI
> 10.5281/zenodo.24659882, the DOI recorded above as reserved. The text of
> this document is kept as written at consolidation time; the publication
> record is added in §8. Stone 62 is later than the Version 61 snapshot and
> is recorded in [`docs/stone62/RESULTS.md`](../stone62/RESULTS.md).

> **Scope.** Everything below is a theorem about a finite periodic
> four-dimensional lattice; the analytic part is in the small-β
> (strong-coupling, Wilson convention) regime `0 ≤ β ≤ 1/40000`. "Distance"
> between regions is walk separation in the plaquette graph; "distance"
> between classes of profiles, in this stone, is the Stone 59 optimal cost of
> any representatives. The program is a formal, machine-checked study of
> finite-volume lattice gauge theory directed at the Yang–Mills existence and
> mass-gap problem: the finite-volume stability results are established; the
> thermodynamic and continuum limits and the mass gap remain open and are not
> claimed here. The object is the normalized polymer functional of Stones
> 55–60 with the damping region kept everywhere: no new Gibbs measure,
> boundary condition, modified action, per-link profile or physical
> switch-off is constructed or claimed. Stone 61 passes from the Stone 60
> **pseudometric** on a component of mutually reachable profiles to Mathlib's
> **metric** on the quotient of that **one** component (fixed family of
> regions, fixed scales, fixed reference) by zero distance. The generic
> metric is Mathlib's; the contribution of this stone is to identify the
> classes concretely (equal effective factors on every polymer), to prove the
> evaluation of the functional on representatives, and to transport the two
> Stone 60 estimates to the quotient with the same two constants. No
> completeness, compactness, equivalence with a product topology or a uniform
> norm, comparison across components or of pairs without reach, infinite
> volume, linear-programming duality, algorithm, differentiability,
> injectivity of the functional on classes, monotonicity, new Gibbs measure,
> thermodynamic or continuum limit, mass gap or bibliographic priority is
> claimed. The constants are those of Stones 59–60; nothing is improved
> numerically. Nothing of the chain 56–60 is reopened.

## 1. The statement

Principal declarations (module
[`Phase3/LatticeGauge/ActivityProfileDampingOptimalQuotient.lean`](../../Phase3/LatticeGauge/ActivityProfileDampingOptimalQuotient.lean),
blob `fa518c67090b504ce08d5590da657887ce3f8bf8`, SHA-256
`fc8218c635f0cc775a82f88726211dc04e3054f98dc8f53cb2a268d611bbecf6`,
18,928 bytes, 335 lines; all in the namespace
`LatticeGauge.ActivityProfileOptimalQuotient`):

```
ProfileClass R r n aref := SeparationQuotient (ProfileComponent R r n aref)
toClass_eq_iff
instMetricSpace : MetricSpace (ProfileClass R r n aref)
dist_toClass
classFunctional, classFunctional_toClass
lipschitzWith_classFunctional_two_terms, lipschitzWith_classFunctional
recover_abs_functional_sub_functional_le, recover_abs_functional_sub_functional_le_two_terms
```

Objects of Stones 55–60, unchanged: the damping region `R` stays in the
functional, `F_R(a) = profileExpectation μm β χ f s R a`; the effective factor
`b(η) = touchFactor R a η` is `a η` when the polymer `η` touches `R` and `1`
otherwise; the fixed family `r : Fin m → Set (Link N)` with scales
`n : Fin m → ℕ` (`m = 0` included); the Stone 59 admissible budgets, their
cost and the optimal cost `B* = minCost`; the Stone 60 component
`ProfileComponent R r n aref` of profiles with values in `[0, 1]` reached
from an arbitrary real reference `aref`, with its pseudometric
`optimalDist x y = B*(x.prof, y.prof)`, whose kernel is the equality of the
effective factors.

**The quotient and its points (Q1).** `ProfileClass R r n aref` is Mathlib's
`SeparationQuotient` of that pseudometric space: members at optimal cost `0`
are identified. `toClass : ProfileComponent R r n aref → ProfileClass R r n
aref` is the class map, surjective (`toClass_surjective`). **Two representatives
are in the same class if and only if their effective factors coincide on
every polymer** (`toClass_eq_iff`); equivalently, if and only if their
distance is `0` (`toClass_eq_iff_dist_eq_zero`). Raw profiles are not
compared: two members differing off `R` have the same class
(`toClass_eq_of_touchFactor_eq`).

**The metric (Q2).** `instMetricSpace` is Mathlib's `MetricSpace` instance on
the quotient — a metric, in which zero distance is equality
(`dist_eq_zero_iff_class`), not only a pseudometric. **The distance of two
classes is exactly the optimal cost of any representatives**,
`dist (toClass x) (toClass y) = optimalDist x y` (`dist_toClass`), that is the
Stone 59 `minCost R r n x.nonneg x.le_one y.nonneg y.le_one (x.reaches y)`
(`dist_toClass_eq_minCost`); classes are distinct exactly when that cost is
positive (`toClass_ne_iff`). Nothing is defined for pairs outside one
component.

**The descent of the functional (Q3).** `classFunctional μm β χ f s :
ProfileClass R r n aref → ℝ` is the descent of the Stone 60 `functional` to
the quotient, well defined by the **algebraic** identity of Stone 60
(`functional_eq_of_dist_eq_zero`, the Stone 56 identity for equal effective
factors). The descent requires no small-β regime, no separation, no
majorant and no measurability of `f` or `χ`: only the lattice structure
(`[NeZero N] [Fintype (Site N)]`) and the group and measurable-space data
needed to formulate the functional (`[Group G] [MeasurableSpace G]`,
`μm : Measure G`) remain; the instances `MeasurableMul₂ G`, `MeasurableInv G`,
`SigmaFinite μm` and `IsProbabilityMeasure μm` are omitted there. It
evaluates on representatives: `classFunctional μm β χ f s (toClass x) =
functional μm β χ f s x = profileExpectation μm β χ f s R x.prof`
(`classFunctional_toClass`, `classFunctional_toClass_eq_profileExpectation`),
and members of the same class have equal values (`functional_eq_of_toClass_eq`).
**A single value of the functional is not claimed to determine the class**:
with `f ≡ 0` the functional is constant on the quotient while distinct classes
exist (§4).

**The two bounds on the quotient (Q4).** Under exactly the analytic hypotheses
of the Stone 59–60 estimates — finite volume, `0 ≤ β ≤ 1/40000`, `χ : G → ℝ`
measurable with `|χ| ≤ 1`, `f` measurable with `|f| ≤ Cf` (`0 ≤ Cf` derived),
and `WalkBarrierSeparated s (r i) (n i)` for each region at its own scale —

```
|classFunctional p − classFunctional q| ≤ Cf · [exp(6·D_s/113) + exp(4·D_s/113)] · dist p q   (two-term form)
|classFunctional p − classFunctional q| ≤ (2 · Cf) · exp(6·D_s/113) · dist p q                 (compact form)
```

(`abs_classFunctional_sub_le_two_terms`, `abs_classFunctional_sub_le`), with
`D_s = card (supportLinkFinset s)`; `classFunctional` is `LipschitzWith` for the
two Stone 60 constants `twoTermConst hCf s` and `compactConst hCf s`, whose
coercions are exactly these expressions (`lipschitzWith_classFunctional_two_terms`,
`lipschitzWith_classFunctional`), hence `UniformContinuous` and `Continuous`
for the quotient metric and for no other topology
(`uniformContinuous_classFunctional`, `continuous_classFunctional`). The
constants are preserved; nothing is improved numerically.

**Recovery (Q5).** Both Stone 60 estimates on representatives are recovered by
applying the quotient bounds to the classes of the representatives
(`recover_abs_functional_sub_functional_le`,
`recover_abs_functional_sub_functional_le_two_terms`), with the types of the
Stone 60 theorems: a compatibility of types that depends on Stone 60, not an
independent derivation of it.

### Hypotheses, exactly as elaborated

Context of the module: `{N : ℕ} [NeZero N] [Fintype (Site N)]` and
`{R : Set (Link N)} {m : ℕ} {r : Fin m → Set (Link N)} {n : Fin m → ℕ}
{aref : Polymer N → ℝ}` throughout; for Q3–Q5 also `{G : Type*} [Group G]
[MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]`, `(μm : Measure G)
[SigmaFinite μm] [IsProbabilityMeasure μm]`, declared after Q2 so that the
geometric part cannot capture them.

| Hypothesis | Where | Meaning |
|---|---|---|
| `R`, `r`, `n`, `aref` | everywhere | one fixed component: the damping region, the fixed family with its scales (`m = 0` admitted; overlaps and repetitions allowed), the reference (arbitrary real; not required to be a member) |
| `[Group G] [MeasurableSpace G]`, `μm : Measure G` | Q3–Q5 | the data needed to formulate `profileExpectation`; in Q3 the four other instances are omitted |
| `hβ : 0 ≤ β`, `hsmall : β ≤ 1/40000` | Q4–Q5 only | small-β regime of the Stone 59–60 estimates |
| `mχ : Measurable χ`, `hχabs : ∀ g, \|χ g\| ≤ 1` | Q4–Q5 only | `χ : G → ℝ` bounded measurable; no character hypothesis |
| `mf : Measurable f`, `hCf : ∀ U, \|f U\| ≤ Cf` | Q4–Q5 only | measurability and absolute majorant; `0 ≤ Cf` derived inside the Stone 60 constants |
| `hsep : ∀ i, WalkBarrierSeparated s (r i) (n i)` | Q4–Q5 only | walk-barrier separation of `s` from each region at its own scale |

Not required anywhere: `m > 0`, a cover of all polymers, disjoint regions,
`r i ⊆ R`, a separation of `s` from `R`, a unit background,
`DependsOnlyOn f s`, `δ i ≤ 1` on the budgets compared, a unique minimizer,
`Cf > 0`, a non-empty component, a bound on the reference.

## 2. The route, as formalized

The chain promoted from the feasibility file (gate 61-A,
`T61A_quotient_tests.lean`, two elaboration attempts, the first with a single
error in a test `example` lacking `noncomputable`, the second clean) to the
module (gate 61-L), with Mathlib's quotient API, the Stone 60 pseudometric,
identity and bounds as the only inputs. No hypothesis was added at any step.

- **What Mathlib supplies.** The quotient `SeparationQuotient`; equal classes
  ⟺ inseparable points (`SeparationQuotient.mk_eq_mk`); inseparable ⟺ zero
  distance in a pseudometric space (`Metric.inseparable_iff`); the metric on
  the quotient (`SeparationQuotient.instMetricSpace`) with
  `dist (mk x) (mk y) = dist x y` (`SeparationQuotient.dist_mk`); the descent
  of a function constant on inseparable pairs (`SeparationQuotient.lift`,
  `lift_mk`); the surjectivity of the class map (`surjective_mk`);
  `dist_eq_zero`, `dist_pos`, `LipschitzWith.of_dist_le_mul` and the
  continuity corollaries.
- **What is proved here for the profiles.** `toClass_eq_iff` chains
  `mk_eq_mk`, `Metric.inseparable_iff`, the Stone 60 `dist_eq_optimalDist`
  and `optimalDist_eq_zero_iff` — a chain of biconditionals, so both
  directions hold; `dist_toClass` is `dist_mk` with the Stone 60 `dist`
  unfolding definitionally to `optimalDist` and `minCost`; `toClass_ne_iff`
  by `dist_pos`; `classFunctional` is `SeparationQuotient.lift` of the Stone
  60 `functional` with the well-definedness supplied by
  `functional_eq_of_dist_eq_zero` through `Metric.inseparable_iff`; the two
  bounds on classes by surjectivity (`obtain ⟨x, rfl⟩ := toClass_surjective
  p`), evaluation (`lift_mk`), `dist_toClass` and the exact coercions
  `coe_twoTermConst`, `coe_compactConst` of Stone 60, then the two Stone 60
  bounds on representatives; `LipschitzWith` by `of_dist_le_mul` with
  `Real.dist_eq`; the recoveries by applying the class bounds to `toClass x`,
  `toClass y` and rewriting back with `dist_eq_optimalDist`.

The dependency **60 → 61 → recovery of 60** is intentional: Stone 60 is the
input of the quotient bounds, and the recoveries are compatibility checks of
the interface, not an independent proof of Stone 60.

## 3. The module and its declarations

One new module (335 Lean lines; **23 declarations**: 19 `theorem`, 1 `abbrev`,
1 `def`, 1 `noncomputable def` and 1 `noncomputable instance`; **22** in-file
`#print axioms` commands — one per declaration except the `abbrev`
`ProfileClass`, which has no command of its own, as the module's certificate
section states), a leaf over Stone 60; no pre-existing module was modified;
the only change outside the new file is its glob in `Phase3/lakefile.toml`
(121 → 122 modules; blob `3eab9b4be8ab66d20628658b91024a9590ebcb97`,
previously `f9f902f7…`). The diff from the base is exactly these two paths,
+336/−1. The textual count of the README (`grep -cE` of lines beginning with
`theorem`, `lemma`, `def`, `abbrev`, `structure`, `noncomputable def`,
`instance`, `inductive` or `class` followed by a space) gives **22**
declaration lines for this module and 1,949 for the library at the candidate
and at the merge: the regex matches the `abbrev` line and does not match the
line `noncomputable instance instMetricSpace …`. The three numbers differ and
are all recorded: 23 real declarations, 22 lines recognized by the regex (the
instance left out), 22 certificate commands (the abbrev left out); the method
is not changed. The QA1 certified the `abbrev` separately in its own test R0,
a check of the auditor and not a command of the module.

| Line | Kind | Declaration | Content |
|---|---|---|---|
| 120 | `abbrev` | `ProfileClass` | `SeparationQuotient (ProfileComponent R r n aref)` |
| 125 | `def` | `toClass` | the class of a member (`SeparationQuotient.mk`) |
| 128 | theorem | `toClass_surjective` | |
| 134 | theorem | `toClass_eq_iff` | `toClass x = toClass y ↔ ∀ η, touchFactor R x.prof η = touchFactor R y.prof η` |
| 140 | theorem | `toClass_eq_iff_dist_eq_zero` | `toClass x = toClass y ↔ dist x y = 0` |
| 145 | theorem | `toClass_eq_of_touchFactor_eq` | |
| 152 | `noncomputable instance` | `instMetricSpace` | `MetricSpace (ProfileClass R r n aref)` (Mathlib's) |
| 156 | theorem | `dist_toClass` | `dist (toClass x) (toClass y) = optimalDist x y` |
| 160 | theorem | `dist_toClass_eq_minCost` | `… = minCost R r n x.nonneg x.le_one y.nonneg y.le_one (x.reaches y)` |
| 166 | theorem | `dist_eq_zero_iff_class` | `dist p q = 0 ↔ p = q` |
| 170 | theorem | `toClass_ne_iff` | `toClass x ≠ toClass y ↔ 0 < optimalDist x y` |
| 183 | `noncomputable def` | `classFunctional` | `SeparationQuotient.lift (functional μm β χ f s) …`; four instances omitted |
| 190 | theorem | `classFunctional_toClass` | evaluation on representatives |
| 196 | theorem | `classFunctional_toClass_eq_profileExpectation` | |
| 204 | theorem | `functional_eq_of_toClass_eq` | independence of the representative on the raw functional |
| 212 | theorem | `abs_classFunctional_sub_le_two_terms` | the two-term bound on classes |
| 226 | theorem | `abs_classFunctional_sub_le` | the compact bound on classes |
| 240 | theorem | `lipschitzWith_classFunctional_two_terms` | `LipschitzWith (twoTermConst hCf s)` |
| 252 | theorem | `lipschitzWith_classFunctional` | `LipschitzWith (compactConst hCf s)` |
| 263 | theorem | `uniformContinuous_classFunctional` | for the quotient metric only |
| 271 | theorem | `continuous_classFunctional` | for the quotient metric only |
| 283 | theorem | `recover_abs_functional_sub_functional_le` | the Stone 60 compact bound on representatives (transport) |
| 295 | theorem | `recover_abs_functional_sub_functional_le_two_terms` | the Stone 60 two-term bound on representatives (transport) |

Imports: `Mathlib` and `LatticeGauge.ActivityProfileDampingOptimalGeometry`
(Stone 60). Real dependencies, in code: from Stone 60 `ProfileComponent`,
`optimalDist`, `dist_eq_optimalDist`, `optimalDist_eq_zero_iff`,
`functional`, `functional_eq_of_dist_eq_zero`, `twoTermConst`,
`compactConst`, `coe_twoTermConst`, `coe_compactConst`,
`abs_functional_sub_functional_le_two_terms`,
`abs_functional_sub_functional_le`; from Stone 59 `minCost`; from Stone 55
`touchFactor`; from Mathlib the quotient API listed in §2. Hygiene: 0 `sorry`,
`admit`, `native_decide`, scientific `axiom`, `unsafe`, `implemented_by`,
`set_option`, `maxHeartbeats`; linters active; 0 warnings in the module.

Origin of the proposal: the scientific architecture of GPT Astra / Can (tape
61-A, feasibility; tape 61-L, construction); the route was proposed on paper
and compiled in Lean by the constructing instance only. The feasibility file
(the chain Q1–Q5 and the tests in a disposable file) was promoted to this
module with the 23 declarations under the same names and gates; the tests
were kept outside the tree (`T61L_api_tests.lean`, 4 test certificates).

## 4. Interfaces, control cases and limits

| Case | Declaration or test | Content |
|---|---|---|
| same class, distinct raw profiles | `toClass_eq_iff`; T1 (constructor), R1b, R5A (auditor) | with `R = ∅` every component has exactly one class and the zero profile is a member, so the component is inhabited; the constant profiles `0` and `1` (constructor) or `1/2` and `1` (auditor) are members at distance `0` with the same class and the same value of the functional, **with no analytic hypothesis**; distinguishing the two raw functions needs a witness polymer `η₀ : Polymer N`, taken as a parameter — no difference between two functions on an empty domain is asserted, and the auditor's R1b proves both sides (with a polymer off `R` the profiles differ; with no polymer at all the two functions coincide) |
| `m = 0` | `toClass_eq_iff` with the Stone 59 `Reaches`; Kimi §4 as corrected by its errata C1.1 | with an empty family, reach forces equal effective factors on every polymer, so all members have the same class: **at most one class** — exactly one if the component is inhabited, none if it is empty, which happens for a reference without the adequate bounds (a reference worth `2` on a polymer touching `R`); the formulation "at most one" is Kimi's errata C1.1 |
| the inferred instance | `instMetricSpace`; T0 (constructor), R2a (auditor) | the instance found by inference is the candidate's and is Mathlib's (`rfl`); a lemma requiring `MetricSpace` (`eq_of_dist_eq_zero`) applies |
| distance of classes | `dist_toClass`, `dist_toClass_eq_minCost`; T0 (constructor), R2c/R2d (auditor) | `dist (toClass x) (toClass y) = dist x y = minCost …`; the auditor re-derives it from `dist_mk` and proves the invariance under a change of representatives in both arguments from the Stone 60 four-point bound alone |
| distinct classes, positive lower bound | `toClass_ne_iff`; T2 (constructor), R5B (auditor) | one region, a witness polymer `η₀` **touching `R` and `r 0` by hypothesis**: `(1/4)·exp(−(n 0)/2) ≤ dist (toClass x) (toClass y)` (constructor, profiles `0` and `1/4`) and `(1/2)·exp(−(n 0)/2) ≤ dist` (auditor, profiles `1/4` and `3/4`), so the classes differ; the incidences are assumed and no lattice geometry is constructed; nothing is inferred about the functional separating these classes |
| one value does not determine the class | R5C (auditor); Kimi §3.3 with its errata C1.2 | the auditor's R5C proves, under its hypotheses with `Cf = 0`, that the functional takes equal values on the two distinct classes of R5B (the Lipschitz bound with constant zero); it does not compute the common value. Kimi's reading argument, with the explicit geometry of its errata C1.2 (a link `ℓ`, an admissible plaquette through it, the singleton polymer, `R = r 0 = {ℓ}`, `n 0 = 0`, profiles `0` and `1`), gives the counter-example to "equal value ⟹ equal class" and, with `f ≡ 0`, the value **zero** through the marked numerator — a separate route from the Lipschitz one. The two examples are attributed separately, as in the originals |
| recoveries and signatures | `recover_*`; T3 (constructor), R4c (auditor) | the recoveries have the types of the Stone 60 bounds in both directions (`rfl` between proof terms is proof irrelevance: a compatibility of types, not an identification of derivations) |
| the bounds without the final theorems | R4a (auditor) | both bounds on classes re-derived from `surjective_mk`, `dist_mk` and the Stone 60 bounds, without the Stone 61 capstones; constants written by the auditor and equal to the module's |
| expected failure | R5x (auditor) | inferring `x.prof = y.prof` from `toClass x = toClass y` fails with exactly one type mismatch (the hypothesis gives equality of `touchFactor`, the goal asks equality of `prof`): an elaboration failure, not a refutation; the refutation is the positive counter-example R5A |

The geometric tests are parameterized by `typedTouchesSupport` hypotheses
(which polymer touches which region); no concrete lattice instance is
constructed, and the coordination executed none of these tests in Lean. The
result is of finite volume, on periodic four-dimensional lattices; the
analytic part is in the declared regime; it does not construct a
thermodynamic or continuum limit or a mass gap, does not prove the Clay
problem, and claims no metric on raw profiles, completeness, compactness,
product or uniform topology, comparison across components, extension to
pairs without reach, linear-programming duality, algorithm,
differentiability, injectivity of the functional on classes, monotonicity,
new Gibbs measure, boundary condition, new constant or bibliographic
priority.

## 5. Kernel certificates and CI

- The module carries 22 in-file `#print axioms` commands (one per
  declaration except the `abbrev`); each reports `[propext,
  Classical.choice, Quot.sound]`. The library carries 433 in-file `#print
  axioms` commands at `bbff8508…` and at `fea349be…` (411 + 22); these are
  certificate commands, not a count of theorems and not a global inventory
  of the axioms of every declaration. The 4 certificates of the constructor's
  test file and the auditor's own certificates (the `abbrev` included) are
  not added to the 433.
- The CI runs emit **436 axiom outputs = 433 of the build + 3 of the workflow
  step** on the Version 49–51 capstones, for **434 distinct names**: two of
  the three workflow outputs repeat names already certified by the build
  (`abs_gibbsCovariance_le_local_exp_decay`,
  `abs_gibbsExpectation_sub_activityRestrictedExpectation_le_local_exp_decay`,
  multiplicity 2 each), and the third,
  `LatticeGauge.logPartition_eq_tsum_unrooted`, adds a name to the list
  emitted by the build; it is not a new theorem added by the workflow. In
  runs 523 and 524, 154 of the 436 lists are printed across more than one
  line (153 of the 433 in the auditor's and in the constructor's clean
  builds); the reading recomposes each list up to its closing bracket and
  accepts names with apostrophes. The number of line breaks is a property of
  the printing, observed and not imposed on future runs.
- Hygiene in the module: 114 inherited build warnings (unchanged since
  Version 50), none in the new module.
- Publication protocol: one candidate commit over the then-current `main`
  (the Version 60 snapshot `3c91be1c…`), delivered as a verifiable git
  bundle; the QA1 audit and the adversarial reading before publication, the
  reading's errata received before the push; push of the audited commit, a
  non-draft pull request, `build-phase3` green on the pull-request head, a
  normal merge with the expected head SHA locked (no squash, no rebase), and
  `build-phase3` green again on `main` at the merge commit.

| Candidate | PR | PR run (`build-phase3`) | Merge commit on `main` | `main` run |
|---|---|---|---|---|
| `bbff85082a694d9ca136b488e6d1a6973002c1bf` | [#48](https://github.com/consensusframework/yang-mills-mass-gap/pull/48) | [523](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/46294922102) (id 46294922102, job 141446609559) | `fea349beb4f5a773e379eee0a6aa96a457f2b759` | [524](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/46296430203) (id 46296430203, job 141451352533) |

Custody note: the pull-request run 523 is associated with the head
`bbff8508…`, but its effective checkout was the provisional merge commit
`4fe2f566037e0a09303d051ed6dcf4eb6aa74408` ("Merge bbff8508… into
3c91be1c…"), as recorded in the job log read by the publishing instance
(`docs/audits/stone61/publication/RELATORIO_61-P.md`); the publishing
instance fetched that object through `refs/pull/48/merge` and verified
locally that its parents are the base and the candidate and its root tree is
the candidate's; run 524 compiled the definitive merge `fea349be…` itself.
The run metadata alone do not prove the effective checkout; the attribution
is to the log reading and to the fetched object. Both runs (2026-11-29):
`Build completed successfully`; the dependency manifest `c376bbe9…1227`
recorded and verified after the resolution and after the build, the nine
dependencies checked out at the recorded revisions, no `lake update`; **122
`LatticeGauge` modules built, 122 distinct names, 0 replayed**; the nine
`Built` targets outside `LatticeGauge` are the Mathlib cache tool, not nine
rebuilt packages; 0 errors; 114 warnings, all in `LatticeGauge/`, none in
the new module, none from dependencies, the full warning blocks identical as
a multiset to the QA1 baseline of this stone; 436 axiom outputs, all
standard, the 22 of the new module included; no `sorryAx`; the certificate
multisets and the warning multisets of the two runs identical. The two logs
are preserved in `docs/audits/stone61/packages/STONE61P_evidence.zip`.

Toolchain at `fea349be…`: Lean `4.15.0`, Mathlib `v4.15.0` (pinned in
`Phase3/lakefile.toml`; resolved manifest `Phase3/lake-manifest.json`,
SHA-256 `c376bbe93b56fd85fde0a790889f721c578e2a710c300de77b9de8a0c8dc1227`,
Mathlib `9837ca9d65d9de6fad1ef4381750ca688774e608`); the library has 122
modules, 40,808 Lean source lines and 1,949 top-level declaration lines by
the textual count (1,927 at Version 60 plus the 22 lines of this module that
the regex matches; the module has 23 declarations and 19 theorems) — 1,949
is not a number of theorems.

## 6. Relation to Stone 60

Stone 60 makes the Stone 59 optimal cost a pseudometric on each component of
mutually reachable profiles and the functional Lipschitz for it; two members
can be at distance zero with distinct raw profiles. Stone 61 passes to the
quotient of one component by that kernel: the classes are exactly the sets
of members with equal effective factors on every polymer, the quotient
carries Mathlib's metric with the distance of classes equal to the optimal
cost of any representatives, and the functional descends to the classes —
by the algebraic identity, without regime — and stays Lipschitz for the two
Stone 60 constants. The generic metric is Mathlib's; the identification of
the classes, the evaluation on representatives and the transport of the two
estimates are the contribution. Stone 60 is consumed (one use of each bound
and one of the identity); the recoveries are compatibility checks, not an
independent proof of Stone 60, and nothing of the chain 56–60 is reopened.

## 7. Audits and review

Recorded, with hashes and provenance, in
[`docs/audits/stone61/`](../audits/stone61/README.md). Three kinds of
evidence with distinct scopes, plus the constructor's own report with its
errata; none is specialized human mathematical review. No complementary
execution on a third platform was received for this stone, and Gemini did
not participate.

- **Construction (61-L) with its errata C1** — the constructor's own report
  and its correction, preserved as the implementer's record, **not** an
  independent reproduction: the constructor executed Lean (directed build,
  clean rebuild of the 122 modules, external API tests) on its own bench.
  The errata `ERRATA_61-L-C1.md` corrects one sentence of §1 of the report:
  the local branch `stone61` existed at the end of the construction, in the
  candidate; the remote ref did not exist before or after the construction
  and appeared only at the integration (61-P).
- **61-QA1** — reproduction by execution of the candidate `bbff8508…` by a
  separate Claude instance (session model id `claude-fable-5-2` as the report
  declares; same model family as the constructor; prior exposure declared,
  not blind; the tape, the custody files, the module and the commit message
  read before the build; the constructor's tests, logs and matrices opened
  only in a second pass after the auditor's own conclusions, recorded in
  `PRELIMINARY_CONCLUSIONS_first_pass.md`). Reconstruction of the commit
  from the bundle on the auditor's bench (the one of the Stone 60 audit;
  dependencies copied from its Stone 60 worktree, originally from the
  Mathlib community cache at the nine manifest revisions, 9/9 checked, no
  `lake update`, not recompiled); no project artifact before the build;
  single integral `lake build` 2026-11-29, 10:46:40Z → 11:00:40Z, 840 s,
  exit 0, **122 modules built (122 distinct names), 0 replayed**, 0 errors,
  433 certificates standard (153 multi-line), 0 `sorryAx`, manifest
  identical before the dependencies, before and after the build; 114
  inherited warning blocks identical to the Stone 60 QA1 baseline, none in
  the new module; own certificates R0 of the 22 declarations with a command
  **and of the `abbrev`** (an auditor's check); own tests R1–R5 (the
  equivalence re-derived from Mathlib and Stone 59 without the Stone 61
  theorems; the metric, the exact distance and the invariance under a change
  of representatives; the descent with minimal instances and the auditor's
  own `lift` equal to the module's by `rfl`; both bounds re-derived without
  the Stone 61 capstones; the cases `R = ∅`, distinct classes with a
  positive lower bound, the constant functional with `Cf = 0`) and R5x (the
  controlled failure); the constructor's tests re-executed in the second
  pass (same results; the re-execution does not transfer their authorship).
  Verdict `PASS NO ESCOPO` (custody, execution, mathematics PASS;
  documentation PASS with one imprecision to correct in the **constructor's**
  report, the §1 sentence on the `stone61` refs, corrected by the
  constructor's errata). No errata was issued by the auditor.
- **61-K-ADV with its errata C1** — adversarial review by **Kimi (K-ADV)**, as
  the documents identify the reviewer, a different model family, by reading
  and mathematical analysis of the module in full and of the Stone 56, 59 and
  60 interfaces consumed, read in the frozen sources of the parent, with own
  custody checks (the transport manifest 17/17, the base pack and the bundle
  reconstructed step by step, the blob and the three trees recomputed in
  Python and cross-checked against `git rev-parse`, the diff regenerated byte
  for byte, the public base read from the remote) **without any Lean
  execution**; prior exposure declared, not blind; the SSH signature of the
  commit observed, not authenticated. Verdict `PASS NO ESCOPO`: seven
  adversarial attempts, no gap, no hidden hypothesis, no overclaim. One
  errata (C1, 2026-11-29 18:18 UTC, by the same instance, prompted by the
  coordination's observations) corrects two documentary points of the
  **report** and keeps the verdict: with `m = 0` the quotient has **at most**
  one class (exactly one if the component is inhabited; with `R = ∅` the
  component is always inhabited and there is exactly one class), not "one
  point"; and the `f ≡ 0` counter-example to "equal value ⟹ equal class" is
  restated with explicit geometry and with the two claims separated (equal
  values by the Lipschitz bound with constant zero; the value zero by the
  marked numerator). The errata also records that the Mathlib lemmas were
  checked in their uses inside the module and not in Mathlib's own files.
- **61-P** — the publication report of the constructing/publishing instance
  (a custody record, not an audit), with the operational package of the two
  CI logs; to be read with the coordination's precisions of the audit index
  (two new refs between the frozen listings, the two paths of the diff, the
  extracts of the merge objects, the `module 50` label of the analysis
  script).
- **GPT Astra / Can** — scientific architecture and review: the tapes 61-A
  (feasibility), 61-L (construction), 61-P (integration) and this
  consolidation; the observations that prompted Kimi's errata; no Lean build
  of its own.

## 8. Version records

For Version 60 the two publication statuses have different sources and are
kept apart: the **GitHub** state was read through the GitHub API by the
consolidating session; the **Zenodo** state is recorded as confirmed by the
coordinator and as stated in the body of the GitHub Release, the
consolidating session not having consulted Zenodo. The Version 61 DOI is a
**reservation** communicated by the coordinator, not a deposit. *(Added on
2026-12-14: the reservation became a deposit after this consolidation; see
the last row, recorded by the consolidation of Stone 62 with the same
separation of sources.)*

| Step | Record |
|---|---|
| Version 60 (the current published version) | commit `3c91be1c44033638c9fd002ba6684ca5c736f10e` (merge of PR #47, the documentary consolidation of Stone 60; Stone 60 itself integrated at `58eb3d1b…`, PR #46), tag **`Zenodo-v60`** (simple tag → `3c91be1c…`; written with a capital Z, as created, outside the `zenodo-vNN` spelling of the series; preserved exactly, not renamed, no alias created), **GitHub Release** [`Zenodo-v60`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/Zenodo-v60) published on 2026-11-23 (`draft = false`, `published_at` 2026-11-23T13:57:16Z; read through the GitHub API by the consolidating session) with four assets (`yang-mills-mass-gap-zenodo-v60.zip`, 2,461,416 bytes, digest `sha256:3af640ee…cda0`; `RELEASE_NOTES_PEDRA60.md`, 14,778 bytes, `6a244bdf…809c`; `MANIFEST_v60.txt`, 41,607 bytes, `3d2ad289…9bcb`; `SHA256SUMS.txt`, 275 bytes, `2005ed35…bc1d`; sizes and digests as reported by the API, equal to those of the packaging delivery 60-RELEASE-L; not a new comparison of downloaded bytes); **Zenodo** record DOI [10.5281/zenodo.24466952](https://doi.org/10.5281/zenodo.24466952) (concept DOI 10.5281/zenodo.17397622), **published**, as confirmed by the coordinator and as stated in the Release body — the exact Zenodo publication date was not established by the materials of this consolidation and is not inferred from the Release date. The deposit contains Stones 52–60 and the committed dependency manifest, and not Stone 61 |
| Stone 61 | **integrated** on `main` at `fea349be…` (2026-11-29, PR #48), audited (QA1 2026-11-29), reviewed (Kimi, 2026-11-29 UTC, with its errata C1 of the same day) and CI-verified (runs 523 and 524); **publication state: no tag, no Release and no deposit of its own** (no `zenodo-v61` tag or Release exists at consolidation time, as read through the GitHub API); a DOI is **reserved** for the future Version 61, `10.5281/zenodo.24659882`, as communicated by the coordinator from a capture of a Zenodo new-version draft showing zero files — a reservation, which does not prove a deposit; Version 60 remains the published version of reference while Version 61 is a draft. Stone 61 is cited by its commit. The future Version 61, if deposited, will be packaged from the definitive documentary merge in a step of its own |
| Version 61 (added on 2026-12-14, after this consolidation) | commit `ecc2e892f86ee37575785ac92c654ff510534381` (merge of PR #49, the documentary consolidation of Stone 61 that this document was part of; parents `fea349be…` and `4bb43bdc…`; root tree `e24d1d43…`, `Phase3/` tree `f7e04518…`, 122 modules), tag **`zenodo-v61`** (simple tag → `ecc2e892…`, the series spelling), **GitHub Release** [`zenodo-v61`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v61) published on 2026-12-01 (`draft = false`, `published_at` 2026-12-01T12:16:08Z; read through the GitHub API by the consolidating session of Stone 62) with four assets (`yang-mills-mass-gap-zenodo-v61.zip`, 2,737,490 bytes, digest `sha256:163f831f…8f98`; `RELEASE_NOTES_PEDRA61.md`, 19,562 bytes, `071afb2c…0e2a`, as updated by the coordinator with the DOI after the original packaging; `MANIFEST_v61.txt`, 44,386 bytes, `fd9be0a6…b324`; `SHA256SUMS.txt`, 275 bytes, `adfe2a63…549f`, updated with the notes; sizes and digests as reported by the API; not a new comparison of downloaded bytes); **Zenodo** version DOI [10.5281/zenodo.24659882](https://doi.org/10.5281/zenodo.24659882) (concept DOI 10.5281/zenodo.17397622), **published**, as informed by the coordinator and as stated in the Release body — the exact Zenodo publication date was not established by the materials of that consolidation and is not inferred from the Release date. The deposit contains Stones 52–61 and the committed dependency manifest, and not Stone 62 |
