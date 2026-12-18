# Stone 64 — infinite-volume limits of the finite-volume means of bounded local observables, the limit functional and the probability of local events on a common finite support

Integrated state of `main` at commit
[`57fb42602ba73ccb425b14e36aca25566dec8bf1`](https://github.com/consensusframework/yang-mills-mass-gap/commit/57fb42602ba73ccb425b14e36aca25566dec8bf1)
(merge of [PR #56](https://github.com/consensusframework/yang-mills-mass-gap/pull/56);
parents `509d79a3b75317bcdf9a197994815d8401d08571` and
`5c3ac0a7b9845ae575121fe7ce633053c8462c09`; root tree
`2f52117563b350ea800c128d5dd957669c04e00c`, `Phase3/` tree
`f20112d9579dec14f364723a119e3d856aa658b9`, `Phase3/LatticeGauge/` tree
`eb9e5128afd95dab637b589eb24e4a679ce74256`), followed by the one-line
docstring correction
[`0bc42ed71118b24c5f4fa9423114f866cc89a2c1`](https://github.com/consensusframework/yang-mills-mass-gap/commit/0bc42ed71118b24c5f4fa9423114f866cc89a2c1)
(merge of [PR #57](https://github.com/consensusframework/yang-mills-mass-gap/pull/57);
parents `57fb4260…` and `520fe4d60d05d571a628ff093d90b23c5610af5a`; root tree
`1d1d68bc8dd7aba4efc2a319864ce87fd5c7d671`, `Phase3/` tree
`84e0553c289032fb9f74d2f6022de770f4a5b2ab`, `Phase3/LatticeGauge/` tree
`760b926a13befbcbf9178caa3ed1fda9a6e87572`). Five states are to be kept
apart: the **candidate** `5c3ac0a7…` (the audited commit, single parent
`509d79a3…`, whose root tree is the scientific merge's), the **scientific
integration** `57fb4260…` (the merge of PR #56, same tree as the candidate),
the **docstring correction** `0bc42ed71118b24c5f4fa9423114f866cc89a2c1` (the merge of PR #57: a new tree that
differs from the candidate's by one comment line of one module, with its own
CI; the proofs and types untouched; **not** a new revision by the auditors, who
examined `5c3ac0a7…`), the **documentary consolidation** (this document and
the audit records, PR #58, merged as `6d8d3e74eb63a972d6c7fa0be83885c92a18bfe5`
with runs 543 and 544 successful) and a future **deposit**. At
consolidation time (2026-12-16) Stone 64 was integrated on `main`, audited,
reviewed and CI-verified, but not part of any release and without a deposit
of its own: the most recent GitHub Release is **Version 63** (commit
`509d79a3b75317bcdf9a197994815d8401d08571`, tag `zenodo-v63`, GitHub Release
published by the coordinator on 2026-12-16, read through the GitHub API; the
Zenodo version DOI [10.5281/zenodo.25293498](https://doi.org/10.5281/zenodo.25293498)
is cited in the Release and is recorded here as **reserved**, not as a
published Zenodo deposit — the Release does not by itself establish the state
on Zenodo; the most recent Zenodo record recorded as published is Version 61,
DOI [10.5281/zenodo.24659882](https://doi.org/10.5281/zenodo.24659882);
concept DOI 10.5281/zenodo.17397622 of all versions; see §8 for the source of
each status). Stone 64 is later than the Version 63 snapshot and is not in it;
it is cited by its commits. No version DOI for Stone 64 had been communicated to
the consolidating session as of 2026-12-16.

> **Note of 2026-12-18 (added by the Stone 65 consolidation).** The record
> above describes the state at the Stone 64 consolidation (2026-12-16) and is
> kept as written. Since then: the editorial correction of this record was
> merged at `465911cca8bee600cb3a301a08a70068d2f22e0a` (PR #59), tagged
> **`zenodo-v64`** and published as the GitHub Release **Version 64** by the
> coordinator on 2026-12-17 (`published_at` 2026-12-17T11:48:24Z, four
> assets, read through the GitHub API); the Zenodo version DOI
> [10.5281/zenodo.25322874](https://doi.org/10.5281/zenodo.25322874) is cited
> in that Release and recorded as **reserved**, not confirmed as published.
> Stone 65 (integrated at `d947cf40140bf0917a95efa8166fb162e266ab65`, PR #60,
> from the candidate `7beefe01…`; three comment lines corrected at
> `e971784bf4a530aed3578d9367e078b8dd65e409`, PR #61) constructs, from the
> finite-window laws of this stone and under its stated hypotheses, the
> unique probability measure on the configuration space with those laws; the
> sentences below saying that no measure on `Ω G` is constructed describe
> Stone 64 alone and remain true of it. See
> [`docs/stone65/RESULTS.md`](../stone65/RESULTS.md).

> **Scope.** Everything below is a theorem about finite periodic
> four-dimensional lattices and about limits of real numbers computed on
> them, proved against the definitions of this repository. Stone 64 takes any
> **bounded measurable observable of the infinite lattice `ℤ⁴`** that reads a
> finite set of links, evaluates it on the periodic extension of each torus
> configuration, and compares its means in two tori of extents `M ≤ N`: the
> difference is at most `4·C·exp(8|s|/113)·exp(−(R+1)/2)` once both tori
> contain a window of margin `R` around the support. For each such observable
> the whole sequence of finite-volume means converges to a real number
> `ω(f)`, with the same finite-volume error; one threshold serves every
> observable of a class fixed by the model, the accuracy, the box radius of
> the support, a bound on the number of links read and a bound on the
> magnitude. On that domain the limit functional is linear, positive,
> normalized, bounded and translation invariant. The elementary square
> covariance recovers the Stone 63 limit `c∞(k)` for `k ≥ 1` and its
> exponential bound. For measurable local events, the limit of the indicator
> means is finitely additive, continuous at `∅` and countably additive —
> **for sequences of events that read one common finite set of links**. The
> analytic part is in the small-β (strong-coupling, Wilson convention) regime
> `0 ≤ β ≤ 1/40000`, for a probability base measure and a bounded measurable
> `χ` with `|χ| ≤ 1`; the transport identity behind it and the translation
> identities need no regime. No infinite-volume Gibbs state or measure on the
> configuration space is constructed or shown unique. Countable additivity
> without a common finite support is left open here. There is no continuum
> limit, no spectral mass gap, no recovery or restatement
> of the periodic predicate `HasLatticeMassGap` (unchanged, `not-formalized`)
> and no bibliographic priority is claimed. The physical Yang–Mills problem
> remains open. Nothing of the chain 49–63 is reopened.

## 1. The statements

Five new modules in `Phase3/LatticeGauge/`, namespace
`LatticeGauge.LocalLimit`, registered by five globs appended at the end of
the list of `Phase3/lakefile.toml` (blob `c4d7adb30aad6e090435ef0a5a95b91d8041b184`,
previously `f39b0f50…`; the only pre-existing file touched, one line
replaced). Sizes and hashes at the candidate `5c3ac0a7…` and at the
scientific merge `57fb4260…`; after the docstring correction `0bc42ed71118b24c5f4fa9423114f866cc89a2c1` only
`LocalExpectationLimit.lean` changes (26,744 bytes, SHA-256
`b230d66440c148260deea31da1947653996b8a2acd3163f3f902807d1449cf28`, blob
`5a1e8932335b8f7bb3c7b20363e1a8bf8de231af`, 503 lines, line 435 only):

| Module | Lines | Bytes | SHA-256 | Blob |
|---|---:|---:|---|---|
| [`LocalObservableDomain.lean`](../../Phase3/LatticeGauge/LocalObservableDomain.lean) (I) | 204 | 9,301 | `0e104144fc0845876bb3d43c4668ced1ebe925669980d05b7f9caa56fb028a12` | `ad7a2de85a804f336ac05e2f1c9e9eabb71af307` |
| [`LocalWindowComparison.lean`](../../Phase3/LatticeGauge/LocalWindowComparison.lean) (II) | 375 | 18,507 | `a88aa02143b226286ed8d6d3d9d0bd939116c9bdf79c4dec00019ea38661e6b7` | `64a65ae08bca9b7d2476194a07552fcdfa4ac32c` |
| [`LocalExpectationLimit.lean`](../../Phase3/LatticeGauge/LocalExpectationLimit.lean) (III) | 503 | 26,746 | `c0d10b250728efca93de143a7edef37405a20438db62e2f00c9914b7a649928f` | `2107ab59a73b9c179e84986b46cd34efaf6b7de5` |
| [`LocalSquareCorrelation.lean`](../../Phase3/LatticeGauge/LocalSquareCorrelation.lean) (IV) | 276 | 13,018 | `ca62d22f58bb94fac682f98bb8cc9d4815a28efd5e722ba2dc095b0d016ab9e0` | `d9c817d0e245643237548527e837e8cb68fdbce1` |
| [`LocalEventProbability.lean`](../../Phase3/LatticeGauge/LocalEventProbability.lean) (V) | 438 | 21,962 | `1a9c2d42f26e8b3de85908d0640a43351935176f1c0a77f8fdeb98f3d17e9b9f` | `03b7f423c75c420f0d7e71f5ef6ef2b6217a3f8d` |

**What is fixed, what varies, what has a limit.** The configuration space
of the infinite lattice is `Ω G := ZLink → G` with `ZSite := ℤ × ℤ × ℤ × ℤ`
and `ZLink := ZSite × Dir` (a link is a site and one of the four positive
directions, the convention of the torus library); `Ω G` carries the product
measurable structure of Mathlib (`MeasurableSpace.pi`) and no limiting measure is
constructed on it. Fixed throughout: the group `G` with its measurable
structure and measurable operations (`[Group G] [MeasurableSpace G]
[MeasurableMul₂ G] [MeasurableInv G]`), the base measure `μm : Measure G`
with the instances of the statements (`[SigmaFinite μm]
[IsProbabilityMeasure μm]` where the Version 50–51 theorems are applied),
the real `β` and the function `χ : G → ℝ`. The observable is an
`f : Ω G → ℝ` with `IsLocal f s C` — measurable, `0 ≤ C`, `|f| ≤ C`, and
depending only on the finite set `s : Finset ZLink` (`DependsOnlyOnZ`) — whose
link origins lie in the box of radius `d` (`InBoxZ d`); `exists_box` shows
that every finite `s` fits in some box. Varying: the extent `L` of the torus
(natural, positive, `NeZero L` wherever it appears), the margin `R : ℕ`. With
`qSite L : ZSite → Site L` the reduction of each coordinate modulo `L`
(`modFin`; the remainder is non-negative, so `−1 ↦ L − 1`), `qLink L` the same
reduction keeping the direction, and

```
per L U        = U ∘ qLink L                  (the periodic extension of a torus configuration U to ℤ⁴)
pull L f       = f ∘ per L                    (the observable read on the torus)
A μm L β χ f   = gibbsExpectation μm β χ (pull L f)        (its finite-volume mean)
Aseq μm β χ f n = A μm (n + 1) β χ f          (the sequence over all positive extents)
ω μm β χ f     = limUnder atTop (Aseq μm β χ f)            (the limit functional, a total definition)
K64 C n        = 4·C·exp(8·n/113),   E R = exp(−(R+1)/2)   (E is the Stone 63 `SquareCorrelation.E`)
```

The projection `qLink L` can send distinct lattice links to the same torus
link. It is onto: each torus link has a representative with coordinates in
`[0,L)` and the same direction. Thus the map on configurations goes the other
way: `per L` is injective, since reading one such period recovers `U`.
This observation explains the two maps in module I; it is not a separate
Lean claim in this release. The object that has a limit is the
real number `A μm L β χ f` for a **fixed observable**, as `L` runs through all
positive extents; the limit is a real number, not a state, and `ω` is
defined for every `f` by `limUnder` — the convergence is a theorem under the
hypotheses below, not a consequence of the definition.

**Result 22 — finite comparison of two volumes (II, `abs_A_sub_A_le`).**
For `M ≤ N`, `IsLocal f s C`, `s` in the box of radius `d` and
`2(R + d) + 2 ≤ M`, under `0 ≤ β ≤ 1/40000`, `χ` measurable with `|χ| ≤ 1`
and the instances above,

```
|A_M f − A_N f| ≤ K64 C |s| · E R = 4·C·exp(8|s|/113)·exp(−(R+1)/2) .
```

The prefactor uses `C` and the support size `|s|`, not the number of
links in the window or either volume. The decay factor depends on `R`. The condition `2(R + d) + 2 ≤ M` places the
recentred support inside the box `[0, 2(R+d)]⁴` at depth at least `R + 1`
with the seam margin of Stone 63 (`B + 2 ≤ M`). The identification of the two
tori is **not** the direct one through the seam: a coordinate of `−1` projects to
`L − 1` in extent `L`, so the direct cast need not agree with reduction
in the larger torus (`Check64L.seam_before`, a control outside the tree,
and the auditor's `U1_cast_fails`); the proof first recentres by `R + d`
(`jLink`, `shiftAll_qSite`, `g_apply`), where the cast is exact
(`castLink_jLink`).

**Result 23 — convergence of the whole sequence (III, `cauchySeq_Aseq`,
`tendsto_Aseq`, `ω_unique`).** Under the same hypotheses on `f`, `s`, `d`,
`β`, `χ`, the sequence `Aseq μm β χ f` over **all** positive extents is Cauchy
in `ℝ`: given `ε > 0`, `R` is chosen with `K64 C |s| · E R < ε`
(`exists_R_of_pos64`, from `E R ≤ 2/(R+3)` of Stone 63, valid also for `C = 0`)
before the two extents, and any two extents `≥ 2(R + d) + 2` are compared by
Result 22 (in either order, `abs_A_sub_A_le'`). `tendsto_Aseq` states
`Tendsto (Aseq μm β χ f) atTop (𝓝 (ω μm β χ f))` and `ω_unique` that any
limit of the sequence equals `ω μm β χ f`: the uniqueness is that of the limit
of a sequence of real numbers.

**Result 24 — the finite-volume error (III, `abs_A_sub_ω_le`).** For
`2(R + d) + 2 ≤ M`, under the same hypotheses,

```
|A_M f − ω f| ≤ K64 C |s| · E R ,
```

by letting `N → ∞` in Result 22 with `M` fixed: the constant does not double
and only the condition on `M` remains.

**Result 25 — one threshold for a class (III, `exists_M0`).** Fix the model
(`μm`, `β`, `χ` with their hypotheses), the box radius `d`, a bound `n` on the
number of links, a bound `C₀ ≥ 0` on the magnitude and `ε > 0`. Then there is
`M₀` such that for **every** `f`, `s`, `C` with `IsLocal f s C`, `|s| ≤ n`,
`C ≤ C₀` and `s` in the box of radius `d`, and every `M ≥ M₀`,
`|A_M f − ω f| < ε`. The threshold is `2(R + d) + 2` with `R` chosen from
`K64 C₀ n · E R < ε`; it is uniform over the observable but **depends on the
geometry of the class**: `d` is part of the data, and no threshold works for
the class `|s| ≤ 8`, `C ≤ 1` without a bound on the diameter (the auditor's
`U5_obstruction` and the reviewer's two-link argument, both external to the
tree, §4). The quantifier order is `(d, n, C₀, ε) → M₀ → (f, s, C) → M`. No
optimality of the threshold or of the form `2(R + d) + 2` is claimed; the
binder `0 ≤ C₀` is used in the proof (it feeds `exists_R_of_pos64`) and the
statement would remain true without it, the class being empty for `C₀ < 0`
(the auditor's `A1_exists_M0_no_sign`, external).

**The limit functional (III).** On local observables in boxes, in the
regime: `ω_add` (additivity, each summand with its own support and box),
`ω_smul` (homogeneity), `ω_const` (`ω (fun _ => c) = c`, which needs only
`0 ≤ β`, `χ` measurable and `|χ| ≤ 1`, not the small-β bound) and `ω_one`,
`ω_nonneg` (positivity), `abs_ω_le` (`|ω f| ≤ C`), `ω_mono` (monotonicity),
`ω_congr` (extensionality, for pointwise equal functions). Finite-volume
counterparts `A_add`, `A_smul`, `A_const`, `A_nonneg`, `abs_A_le`. These are
individual identities and inequalities about `ω`; no object of type
`LinearMap`, `Measure` or state is constructed. `IsLocal.mono`: an
observable local on `s` with bound `C` is local on every `t ⊇ s` with every
`C' ≥ C` (inclusion of supports and comparison of bounds, not of
cardinalities; no minimality of the support is asserted anywhere).

**Result 26 — translation invariance for every `v ∈ ℤ⁴` (III, `A_Tf`,
`ω_Tf`).** With `T v U (z, i) := U (z + v, i)` the translation of a
configuration of `ℤ⁴` and `Tf v f := f ∘ T v` the translated observable,

```
A μm L β χ (Tf v f) = A μm L β χ f        and        ω μm β χ (Tf v f) = ω μm β χ f
```

for **every** `v ∈ ℤ⁴`, every `β`, `χ` and `f`, with the structural
instances of the statements (`[Group G] [MeasurableSpace G]`,
`μm : Measure G` with `[SigmaFinite μm]`, and `[NeZero L]` for `A_Tf`) and
**no analytic hypothesis**: the periodic extension intertwines the torus
translation `translate i` with `T (e i)` (`per_translate`, through
`qSite_add_e`), the translation invariance of the Gibbs expectation gives the
identity for each generator `e i` and its inverse, an induction over `ℤ`
extends it to `n • e i`, and the decomposition `v = v₀ e₀ + v₁ e₁ + v₂ e₂ +
v₃ e₃` (`vec_decomp`) to every `v`; `ω_Tf` follows because the two sequences
`Aseq (Tf v f)` and `Aseq f` coincide term by term. The `limUnder` values thus agree even without a convergence
hypothesis. No measure invariance is claimed. In particular, the scope
note in module III concerns general convergence: constants have their own
proof without the small-β upper bound. `IsLocal.Tf`: the translate of an observable local on `s` is
local on the image of `s` under `l ↦ (l.1 + v, l.2)` — the support translated
by `+v`, since `Tf v f` reads the configuration at `z + v`; that map is a
bijection of `ZLink` (inverse `l ↦ (l.1 − v, l.2)`), so the image has the same
cardinality as `s` (an elementary fact, not stated as a theorem of this
module); the reduction `qLink L` is the other operation, which can identify
positions congruent modulo `L` while keeping the direction. The docstring of
`IsLocal.Tf` in the candidate said "`−v`"; the statement, the proof and the
module header say `+v`; the comment was corrected in `0bc42ed71118b24c5f4fa9423114f866cc89a2c1` (§5, §7).

**Result 27 — the Stone 63 covariance recovered (IV, `A_fZ_corr`,
`ω_fZ_corr`).** With `fZ χ x U := χ (U (x,0) · U (x+e₀,1) · U (x+e₁,0)⁻¹ ·
U (x,1)⁻¹)` the elementary square at `x ∈ ℤ⁴` read through `χ`, `isLocal_fZ`
gives locality on `sqZ x` with bound `1` for measurable group operations and
measurable `χ` with `|χ| ≤ 1`. The identities `pull L (fZ χ x) = sqLoop χ
(qSite L x)` (the Version 62 square loop, `pull_fZ`) and
`fZ χ (x + v) = Tf v (fZ χ x)` (`fZ_add`) need no such bound or
measurability. For **every** positive `L` and every `β`, `χ`, `k`,

```
A_L (fZ χ 0 · fZ χ (k e₂)) − A_L (fZ χ 0) · A_L (fZ χ (k e₂)) = SquareCorrelation.c μm L β χ k
```

(the product of the two squares on the **same** configuration, equal to the
Stone 63 connected correlation `c_L(k)` at every `k`, `k = 0` included, where
the expression is the finite-volume variance under the probability and
integrability hypotheses). In the regime, for `k ≥ 1`,

```
ω (fZ χ 0 · fZ χ (k e₂)) − ω (fZ χ 0) · ω (fZ χ (k e₂)) = cinf μm hβ mχ hχabs hsmall hk
```

(`ω_fZ_corr`: the Stone 63 limit `c∞(k)` identified by `cinf_unique` from
the term-wise identity and Result 23 applied to the three observables). The
definition of `cinf` takes `1 ≤ k` and is not extended to `k = 0`; the
Stone 64 means of the three observables exist at `k = 0` too (external test
of the auditor, `A1_k_zero_mean_exists`), but nothing identifies them with a
Stone 63 limit there. `ω_fZ_translate`: the limit mean of the square does
not depend on the site.

**Result 28 — the Version 62 bound inherited by the limit covariance (IV,
`abs_ω_fZ_corr_le`).** For `k ≥ 1`, in the regime,

```
|ω (fZ χ 0 · fZ χ (k e₂)) − ω (fZ χ 0) · ω (fZ χ (k e₂))| ≤ 3·exp(48/113)·exp(−(k − 1)/2) ,
```

from Result 27 and the Stone 63 theorem `abs_cinf_le`; the exponent keeps the
`k − 1` of Version 62 and no optimality is claimed.

**The two-sign specialization (IV).** In the instance of Version 62 — the
group `ℤˣ = {±1}` with the discrete σ-algebra, the uniform law `signLaw`,
`β = 0`, `χ = signChar` (the `scoped` instances of `SignWitness` confined to a
section of the module) — `A_sign_zero` (`A_L (fZ signChar 0) = 0` for
`2 ≤ L`), `A_sign_sq` (`A_L (fZ · fZ) = 1` for every `L`), `ω_sign_zero`
(`ω (fZ) = 0`), `ω_sign_sq` (`ω (fZ · fZ) = 1`) and `ω_sign_var` (the limit
variance of the single square is `1`). These show that `ω` is **not**
multiplicative in general (`ω(f)² = 0 ≠ 1 = ω(f²)`) and say nothing about
other groups, characters or values of `β`; in extent `1` the square reads
the commutator of two orientations at the origin (trivial in this abelian
instance, which is why `A_sign_sq` needs no bound on `L` while `A_sign_zero`
needs `2 ≤ L`).

**Result 29 — countable additivity on a common finite support (V,
`hasSum_P_iUnion`).** For a set `A ⊆ Ω G`, `IsLocalEvent A s` means that `A`
is measurable and that membership depends only on the links of `s`; `ind A`
is its indicator (`isLocal_ind : IsLocal (ind A) s 1`) and
`P μm β χ A := ω μm β χ (ind A)` (by definition, `rfl`). In the regime, for
local events in boxes: `P_empty` (`P ∅ = 0`), `P_univ` (`P univ = 1`),
`P_nonneg`, `P_le_one`, `P_mono`, `P_compl` (`P Aᶜ = 1 − P A`) and
**`P_union_disjoint`**: for disjoint `A`, `B` local on supports `s`, `t`
(possibly different, each in its own box), `P (A ∪ B) = P A + P B`.
**`tendsto_P_antitone_empty`**: for a decreasing sequence `B_n` of events all
local on **one** support `s` in a box, with `⋂ B_n = ∅`, `P (B_n) → 0` — the
volume `2(R + d) + 2` is fixed first from the tolerance, the finite-volume
error of Result 24 is uniform in `n` (the class `C = 1`, `|s|`, `d` is common
to the sequence), and the dominated convergence theorem is applied at that
fixed volume (`tendsto_A_ind_antitone_empty`, dominant `gibbsWeight`).
**`hasSum_P_iUnion`**: for pairwise disjoint `B_n` all local on **one** `s`
in a box,

```
HasSum (fun n => P (B_n)) (P (⋃ n, B_n))
```

(the partial sums are `P (⋃_{i<N} B_i)` by finite additivity, `P_U_lt`, and
the tails `⋃_{i≥N} B_i` decrease to `∅`). The hypothesis is one finite
support for the **whole** sequence; "for each `n` there is some `s_n`" does
not supply it (a family of one-link cylinder events on an injective sequence
of links, testing the same measurable set separating two values, has no
common finite support, as the auditor's `U6A1_no_common_events`
shows; this does not disprove additivity for such a family and does not
prove it — it is outside the theorem). A finite union of supports is covered
when it fits in one `s`. No `MeasureTheory.Measure` on `Ω G` is constructed,
and no extension to supports growing without bound
is claimed.

### Hypotheses, exactly as elaborated

| Hypothesis | Where | Meaning |
|---|---|---|
| `[Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]`, `μm : Measure G`, `[SigmaFinite μm] [IsProbabilityMeasure μm]` | Results 22–25, 27–29, the functional identities under the regime, `restricted_g_eq` | the instances of the Version 50–51 theorems; the transport identity `restricted_g_eq` retains these instances and the support and window hypotheses for arbitrary `β`, `χ` |
| `[Group G] [MeasurableSpace G]`, `μm : Measure G` | `A`, `Aseq`, `ω`, `P`, `A_smul`, `ω_congr`, `A_fZ_corr` | no `[SigmaFinite μm]` binder; retain `[NeZero L]` for a specified torus |
| same, plus `[SigmaFinite μm]` | `A_Tf`, `ω_Tf`, `ω_fZ_translate` | no small-β, locality or convergence hypothesis; `A_Tf` also takes `[NeZero L]` |
| `hβ : 0 ≤ β`, `hsmall : β ≤ 1/40000` | Results 22–25, 27–29, `ω_add`, `ω_smul`, `ω_nonneg`, `abs_ω_le`, `ω_mono` | the small-β regime of the Version 51 stability bound; `ω_const`, `ω_one`, `A_const`, `P_empty` and `P_univ` keep `0 ≤ β`, measurability and the bound on `χ`, but omit `hsmall` |
| `mχ : Measurable χ`, `hχabs : ∀ g, \|χ g\| ≤ 1` | the analytic results above, including the constant identities | `χ : G → ℝ` bounded measurable; no character, Haar or invariance hypothesis; not required by `restricted_g_eq`, `A_Tf`, `ω_Tf`, `A_fZ_corr` |
| `IsLocal f s C` | Results 22–25, the functional, `IsLocal.mono`, `IsLocal.Tf` | `f` measurable, `0 ≤ C`, `\|f\| ≤ C`, `f` depends only on the links of the finite set `s` |
| `∀ l ∈ s, InBoxZ d l` | Results 22–25, 29 and the functional (for each support) | the origins of the links of `s` have all coordinates of absolute value `≤ d`; `exists_box` gives such a `d` for any finite `s`; two presentations `(s, C, d)` of one observable give two valid bounds and the same `ω f` |
| `2(R + d) + 2 ≤ M` (and `M ≤ N` in Result 22) | Results 22, 24; the threshold of Results 23, 25 | the box `[0, 2(R+d)]⁴` fits the smaller torus with the seam margin `B + 2 ≤ M` of Stone 63; the recentred support has depth `≥ R + 1` |
| `\|s\| ≤ n`, `C ≤ C₀`, `0 ≤ C₀` | Result 25 | the class over which one threshold works; `d` is fixed as part of the class |
| `1 ≤ k` | Results 27 (the limit identity), 28 | the Stone 63 limit `cinf` is defined for positive shifts only; the finite-volume identity of Result 27 holds for every `k` |
| `IsLocalEvent A s`, `Antitone`, `⋂ = ∅`, `Pairwise (Disjoint on Bs)` | Result 29 and the event lemmas | measurable events whose membership depends only on `s`; one `s` for the whole sequence in the two sequential statements |
| `[NeZero L]` (`M`, `N`, `n + 1`) | where a finite volume occurs | the tori have positive extent; `Aseq` indexes the extents by `n + 1`, so every term is defined |

Not assumed: global injectivity of `qLink L`, an inclusion of one
torus in the other, a cast through the seam, positivity of the restricted
denominator or integrability as hypotheses of the transport identity, a Haar
measure, a character, `MeasurableSingletonClass G` (used only in a one-link
cylinder test outside the tree), minimality of the support, a pre-existing
limit measure or convergence of the means in the proof of existence.

## 2. The route, as formalized

1. **Domain (I).** `ZSite`, `ZLink`, `Ω G`; `DependsOnlyOnZ`, `IsLocal`
   (a `structure` with four fields), `InBoxZ`, `exists_box` (induction on the
   finset with `max`); the reduction `modFin L : ℤ → Fin L` with
   `modFin_val`, `modFin_add_nat`, `modFin_add_one`, `modFin_val_of_lt`;
   `qSite`, `qLink`, `per`, `pull`, their measurability and the bound
   `abs_pull_le`; the unit vectors `e i` and `qSite_add_e : qSite L (z + e i)
   = shift (qSite L z) i`; `A` and `Aseq`.
2. **Window (II).** Recentring by `a = R + d`: `jSite`, `jLink`,
   `shiftAll_qSite` (the Stone 63 iterated translation `transAll` acts on the
   periodic extension as the translation by `(a,a,a,a)`), `g_apply`. For `l`
   in the box of radius `d` and `2(R+d)+2 ≤ L`: `inBox_jSite` (the recentred
   site lies in the Stone 63 box window `boxW (2(R+d))`), `depth_jSite` (its
   depth is `≥ R + 1`), `castLink_jLink` (for `M ≤ N` the cast `castLink` of
   Stone 63 maps the recentred link of `M` to the recentred link of `N`). The
   recentred support `sL L a s` (the image of `s`), `card_supportLinkFinset_sL_le`
   (at most `|s|` torus links: the constant counts links read, not the
   window), `dependsOnlyOn_g`, `sL_separated` (`WalkBarrierSeparated (sL L (R+d) s)
   (ext (2(R+d))) (R+1)`, from `depth_le_of_walk` and
   `depth_eq_zero_of_not_inBox` of Stone 63), `image_sL`, `g_agree`
   (agreement on the box window gives equality of the recentred observables
   in the two tori), **`restricted_g_eq`** (the exact equality of the two
   activity-restricted expectations, from
   `ActivityWindow.activityRestrictedExpectation_transport`, `good_boxW`,
   `boxW_image`, `r_boxW_eq_ext` of Stone 63 — for every `β`, `χ`), `gibbs_g`
   (the full mean of the recentred observable is `A μm L β χ f`, by
   `gibbsExpectation_transAll`). Then `abs_A_sub_restricted_le` (the Version
   51 bound `abs_gibbsExpectation_sub_activityRestrictedExpectation_le_local_exp_decay`
   in one volume, with `|s|` in the exponent through
   `card_supportLinkFinset_sL_le`) and **`abs_A_sub_A_le`** (two applications
   of it, the exact equality in the middle and the triangle inequality).
3. **Limit (III).** `exists_R_of_pos64` (the tail below any `ε`; `C = 0`
   allowed), `abs_A_sub_A_le'` (the comparison without an order on `M`, `N`),
   `cauchySeq_Aseq` (`Metric.cauchySeq_iff`, threshold `2(R+d)+2`), `ω` by
   `limUnder`, `tendsto_Aseq` (`CauchySeq.tendsto_limUnder`), `ω_unique`,
   `abs_A_sub_ω_le` (`le_of_tendsto` on `n ↦ |A_M f − Aseq f n|`), `exists_M0`
   (with `K64_le`, monotonicity of `K64` in `C` and `n`). The functional:
   `A_add` by `integral_add` with the integrability of the bounded measurable
   integrand against `gibbsWeight` (`integrable_pull_mul_weight`), `A_smul`
   by `integral_mul_left`, `A_const` and `A_nonneg`, `abs_A_le` from the
   Version 49–51 expectation lemmas with the Wilson-action bound
   `exists_wilsonAction_bound`; `ω_add`, `ω_smul`, `ω_const` by
   `Tendsto.limUnder_eq` and term-wise identities; `ω_nonneg`, `abs_ω_le` by
   `ge_of_tendsto'`, `le_of_tendsto'`; `ω_mono` from `ω_add`, `ω_smul`,
   `ω_nonneg`. Translations: `T`, `Tf`, `T_T`, `Tf_Tf`, `per_translate`,
   `A_Tf_e`, `A_Tf_neg_e`, `A_Tf_zsmul` (`Int.induction_on`), `vec_decomp`,
   `A_Tf`, `ω_Tf`, `IsLocal.Tf`. Locality is stable under `+`, `·`, scalars
   and constants (`IsLocal.add`, `.mul`, `.smul`, `.const`) and under
   enlargement of the support (`IsLocal.mono`).
4. **Squares (IV).** `fZ`, `sqZ`, `fZ_dependsOnlyOn`, `measurable_fZ`,
   `isLocal_fZ`, `inBoxZ_sqZ`, `fZ_add`; `pull_mul`, `pull_fZ` (through
   `holonomy_facePath` and `qSite_add_e`), `modFin_zero`, `qSite_zero`,
   `qSite_add_natCast_zsmul_e`, `pull_fZ_shift` (the second observable of
   Stone 63 as the pull-back of `fZ χ (k e₂)`, by `F_translate_iterate_dir`);
   `A_fZ_corr` (unfolding `truncatedCorrelation`), `ω_fZ_corr`
   (`cinf_unique` applied to the term-wise identity, the three convergences
   from `tendsto_Aseq` with `isLocal_fZ`, `IsLocal.mul` and `inBoxZ_union`),
   `abs_ω_fZ_corr_le` (`abs_cinf_le`), `ω_fZ_translate` (`fZ_add`, `ω_Tf`);
   the two-sign section from `gibbsExpectation_sqLoop_zero` and
   `gibbsExpectation_sqLoop_sq` of Version 62 (the sequence is eventually
   constant, `Tendsto.congr'`).
5. **Events (V).** `ind` and its lemmas (`ind_of_mem`, `ind_of_not_mem`,
   `ind_nonneg`, `abs_ind_le_one`, `ind_empty`, `ind_univ`,
   `ind_union_of_disjoint`, `ind_add_ind_compl`, `ind_le_ind_of_subset`),
   `IsLocalEvent` (a `structure` with two fields) with `.mono`, `.empty`,
   `.univ`, `.compl`, `.union`, `.inter`, `.iUnion_cond`, `.iUnion`,
   `measurable_ind`, `isLocal_ind`; `P` and `P_empty`, `P_univ`, `P_nonneg`,
   `P_le_one`, `P_union_disjoint` (from `ω_add` and `ind_union_of_disjoint`),
   `P_compl` (from `ω_add`, `ind_add_ind_compl`, `ω_one`), `P_mono`;
   `tendsto_A_ind_antitone_empty` (`tendsto_integral_of_dominated_convergence`
   with the pointwise limit from `⋂ = ∅` and `Antitone`),
   `tendsto_P_antitone_empty` (`Metric.tendsto_atTop`: `ε → R → L* =
   2(R+d)+2 → N`); the combinatorics of the partial unions `U_lt` and the
   tails `tail` (`U_lt_zero`, `U_lt_succ`, `disjoint_U_lt`,
   `iUnion_eq_U_lt_union_tail`, `disjoint_U_lt_tail`, `tail_antitone`,
   `iInter_tail_empty`, `isLocalEvent_U_lt`, `isLocalEvent_tail`), `P_U_lt`
   (induction on `N`) and `hasSum_P_iUnion`
   (`hasSum_iff_tendsto_nat_of_nonneg`).

The Version 51 stability theorem is consumed once in each volume; the Stone
63 transport identity, box window, depth potential, iterated translation and
limit theory are consumed as interfaces (`ActivityWindow`, `SquareWindow`,
`SquareWindowComparison`, `SquareCorrelation`); the Version 62 sign witness
and square loop are consumed in module IV. The earlier chain 52–61 is not
used and not reopened. The predicate `HasLatticeMassGap` is neither used nor
touched.

## 3. The modules and their declarations

**175 declarations** in the five modules (145 `theorem`, 19 `def`,
6 `noncomputable def`, 3 `abbrev`, 2 `structure`); **175** in-file
`#print axioms` commands, exactly one per declaration, placed at the end of
each module; **175** lines recognized by the textual count of the README
(`grep -cE` of lines beginning with `theorem`, `lemma`, `def`, `abbrev`,
`structure`, `noncomputable def`, `instance`, `inductive` or `class` followed
by a space). The three numbers coincide here (no `instance`, `scoped` or
`private` declarations); the two structures also generate their constructors
and fields (`IsLocal.mk`, `.measurable`, `.nonneg`, `.bound`, `.depends`;
`IsLocalEvent.mk`, `.measurable`, `.depends`), eight Lean-generated names
that are not counted and were inspected externally by the constructor and the
auditor.

| Module | Lines | Declarations | README regex | `#print axioms` |
|---|---:|---:|---:|---:|
| `LocalObservableDomain` (I) | 204 | 23 (9 `theorem`, 8 `def`, 2 `noncomputable def`, 3 `abbrev`, 1 `structure`) | 23 | 23 |
| `LocalWindowComparison` (II) | 375 | 31 (25 `theorem`, 5 `def`, 1 `noncomputable def`) | 31 | 31 |
| `LocalExpectationLimit` (III) | 503 | 51 (48 `theorem`, 2 `def`, 1 `noncomputable def`) | 51 | 51 |
| `LocalSquareCorrelation` (IV) | 276 | 26 (24 `theorem`, 2 `def`) | 26 | 26 |
| `LocalEventProbability` (V) | 438 | 44 (39 `theorem`, 2 `def`, 2 `noncomputable def`, 1 `structure`) | 44 | 44 |
| Sum | 1,796 | 175 | 175 | 175 |

No pre-existing module was modified; the diff from the base is exactly the
five new files (mode `100644`) and the one replaced line of
`Phase3/lakefile.toml`, +1,797/−1 (130 → 135 modules). The textual count of
the README gives **2,370** declaration lines for the library at the
candidate, at the scientific merge and at the docstring correction (2,195 +
175), **45,696** Lean source lines (43,900 + 1,796) and **853** commands
(678 + 175) — 2,370 is not a number of theorems.

Principal declarations and the lines they occupy (unchanged by the
correction `0bc42ed71118b24c5f4fa9423114f866cc89a2c1`, which replaced line 435 of module III in place):

| Module | Line | Kind | Declaration | Content |
|---|---|---|---|---|
| I | 59 | structure | `IsLocal` | measurable, `0 ≤ C`, `\|f\| ≤ C`, depends only on `s` |
| I | 70 | theorem | `exists_box` | every finite set of links lies in some box |
| I | 94, 128, 132 | def | `modFin`, `qSite`, `qLink` | reduction modulo `L`, coordinate by coordinate, direction kept |
| I | 135, 138 | def | `per`, `pull` | periodic extension of a torus configuration; the observable read on the torus |
| I | 158 | theorem | `qSite_add_e` | the unit step of `ℤ⁴` is the `shift` of the torus |
| I | 170, 174 | noncomputable def | `A`, `Aseq` | the finite-volume mean and the sequence over all positive extents |
| II | 76, 87 | theorem | `shiftAll_qSite`, `g_apply` | recentring commutes with the projection |
| II | 111, 123 | theorem | `inBox_jSite`, `depth_jSite` | the recentred support in the box, at depth `≥ R + 1` |
| II | 150 | theorem | `castLink_jLink` | the cast between two tori is exact on the recentred support |
| II | 202 | theorem | `card_supportLinkFinset_sL_le` | at most `\|s\|` torus links are read |
| II | 207 | theorem | `sL_separated` | walk separation `R + 1` from the exterior of the box |
| II | 241, 254 | theorem | `g_agree`, `restricted_g_eq` | agreement on the window; the exact transport of the restricted functional (any `β`, `χ`) |
| II | 266 | theorem | `gibbs_g` | the full mean of the recentred observable is `A_L f` |
| II | 281 | noncomputable def | `K64` | `4·C·exp(8n/113)` |
| II | 293 | theorem | `abs_A_sub_restricted_le` | the Version 51 bound in one volume with `\|s\|` |
| II | 316 | theorem | **`abs_A_sub_A_le`** | **Result 22** |
| III | 71 | theorem | `IsLocal.mono` | compatibility of restrictions (`s ⊆ t`, `C ≤ C'`) |
| III | 121, 153 | theorem | `exists_R_of_pos64`, `cauchySeq_Aseq` | the tail below `ε`; the whole sequence is Cauchy |
| III | 167 | noncomputable def | `ω` | the limit functional (`limUnder`) |
| III | 170, 177 | theorem | **`tendsto_Aseq`**, `ω_unique` | **Result 23** |
| III | 184 | theorem | **`abs_A_sub_ω_le`** | **Result 24** |
| III | 198 | theorem | **`exists_M0`** | **Result 25** |
| III | 232–270 | theorem | `A_add`, `A_smul`, `A_const`, `A_nonneg`, `abs_A_le` | the finite-volume functional |
| III | 277–343 | theorem | `ω_add`, `ω_smul`, `ω_const`, `ω_one`, `ω_nonneg`, `abs_ω_le`, `ω_mono`, `ω_congr` | the limit functional |
| III | 355, 358 | def | `T`, `Tf` | translation of configurations and of observables by `v ∈ ℤ⁴` |
| III | 423, 428 | theorem | `A_Tf`, **`ω_Tf`** | **Result 26** |
| III | 436 | theorem | `IsLocal.Tf` | the translate is local on the support translated by `+v` |
| IV | 56, 74 | def, theorem | `fZ`, `isLocal_fZ` | the elementary square on `ℤ⁴`, local with bound `1` |
| IV | 125, 151 | theorem | `pull_fZ`, `pull_fZ_shift` | the pull-backs are the Version 62 / Stone 63 square loops |
| IV | 166 | theorem | `A_fZ_corr` | the finite-volume covariance is `c_L(k)` for every `k` |
| IV | 174 | theorem | **`ω_fZ_corr`** | **Result 27** |
| IV | 191 | theorem | **`abs_ω_fZ_corr_le`** | **Result 28** |
| IV | 212–240 | theorem | `A_sign_zero`, `A_sign_sq`, `ω_sign_zero`, `ω_sign_sq`, `ω_sign_var` | the two-sign specialization |
| V | 55, 95, 102 | noncomputable def, structure, theorem | `ind`, `IsLocalEvent`, `isLocal_ind` | indicators and local events |
| V | 161 | noncomputable def | `P` | `P A = ω (ind A)` |
| V | 163–199 | theorem | `P_empty`, `P_univ`, `P_nonneg`, `P_le_one`, `P_union_disjoint`, `P_compl`, `P_mono` | finite additivity and its companions |
| V | 215, 247 | theorem | `tendsto_A_ind_antitone_empty`, `tendsto_P_antitone_empty` | continuity at `∅` at a fixed volume and in the limit |
| V | 372 | theorem | **`hasSum_P_iUnion`** | **Result 29** |

## 4. Interfaces, control cases and limits

| Case | Declaration or test | Content |
|---|---|---|
| negative coordinates | constructor's T1 (`modFin 8 (−1) = 7`, `modFin 9 (−1) = 8`); Kimi E1 | the remainder is non-negative; the same link of `ℤ⁴` projects differently in two tori |
| the seam before recentring | coordination's `seam_before` (executed by the constructor in `T64L_Projecoes`); auditor's `U1_cast_fails`, `U1_cast_recentred` | the cast `8 → 9` applied to the projection of `((−1,0,0,0), 0)` is **false**; after recentring by `R + d` it is exact (`castLink_jLink`): the reason for the recentring |
| the recentred window | constructor's T2 (`d = 1`, `R = 2`, `B = 6`, `M = 8`, `N = 9`: origins `−1`, `+1` recentre to `2`, `4`; depth `3`; separation `3`; cast exact); auditor's U2 (`L = 10`, `R = d = 2`, a non-centred support with a negative extreme) | `sL_separated` and `castLink_jLink` on concrete data |
| the smallest volume | constructor's T3 (`R = d = 0`, `M = 2`); `not_good_boxW` (the box window of Stone 63 is not `Good` when `L ≤ B + 1`) | `2(R+d)+2 = 2` is admissible; the seam margin `B + 2 ≤ L` is really used |
| collapse at extent `1` | constructor's T4 (`qSite 1 z = qSite 1 z'`); Kimi errata §1b | every site reads the origin, directions are kept: the square reads `χ` of a commutator of two link values; in the two-sign instance this gives `signChar 1 = 1` (hence `2 ≤ L` in `A_sign_zero`); no global injectivity of `qLink L` is needed |
| constants | constructor's T4 (`IsLocal (fun _ => c) ∅ \|c\|`, `A_1 c = c`); auditor's `A1_const_beta_one` | the empty support; `ω (const) = c` without the small-β bound, checked at `β = 1` |
| two presentations of one observable | constructor's T5, T10c; `IsLocal.mono`; coordination's `compatible_observable`, `compatible_event`, `posed`, `project` (constructor's `two_liftings_same_limit`, `two_liftings_local`) | `s ⊆ t` gives two valid bounds and the same `ω f`; an observable of the coordinates on `s`, lifted to `Ω` directly or through the coordinates on `t ⊇ s` by projection, is one function with two local presentations, and both sequences converge to the same value |
| linearity and translation | constructor's T6 (`ω (−2 f) = −2 ω f`; `ω (Tf (−1,2,−3,0) f) = ω f`; `fZ (−1,0,0,0) → fZ (1,0,0,0)`), `translate_support`, `translate_support_concrete`, `translate_reads_ahead`; auditor's U1 (`U1_Tf_support`, `U1_Tf_not_minus`, `A_Tf` re-derived for a mixed-sign vector from the two generator lemmas at `β = 7`) | a negative scalar; a translation crossing the origin; the translate reads at `l + v` and its support is the image under `+v`, never `−v` |
| the Stone 63 covariance | constructor's T7 (`A_fZ_corr`; `k = L`: `qSite L (L e₂) = qSite L 0`, so `c_L(L)` is the finite-volume variance of the square); auditor's U5 (`U5_collide`, `U5_prod_zero`, `U5_prod_one`, `U5_prod_limit_zero`) | the periodic return of Version 62 seen through the projection; the product of two sign squares has mean `0` for `0 < k < L`, `1` at `k = L`, limit `0` for `k ≥ 1` |
| the two-sign model | constructor's T8 (= `ω_sign_zero`, `ω_sign_sq`, `ω_sign_var`); auditor's U4, U5 | mean `0`, second moment `1`, variance `1` in the limit; `ω` is not multiplicative; nothing is deduced for positive distances from the value at the origin |
| quantitative control | constructor's T9 (`C ≤ 1`, `\|s\| ≤ 8`, `R = 14`, `M ≥ 2(d+14)+2 ⇒ \|A_M f − ω f\| < 1/100`; for the square at the origin `M ≥ 32`; `400 < exp(13/2)` from `exp 1 > 2.7182818283` and `exp(1/2) ≥ 3/2`, exact rational arithmetic); auditor's `U3_class_bound` (`\|s\| ≤ 4`, `C ≤ 1`, box of radius `1`, `M ≥ 32 ⇒ \|A_M f − ω f\| < 3/1000`) | absolute errors on the finite-volume mean, not on the observable; external tests on the candidate API, not theorems of the tree |
| no threshold without geometry | auditor's `U5_obstruction` (two squares); Kimi §6 and errata §2 (two links, `f_D = ρ(U(ℓ₀))·ρ(U(ℓ_D))` with `D = M₀ + 1` in the two-sign model at `β = 0`: `A_D f_D = 1`, `A_L f_D = 0` for `L > D`, so `ω f_D = 0` and the error at `M = D` is `1`) | in the class `\|s\| ≤ 8`, `C ≤ 1` **without** a bound on the diameter, no `M₀` works: some geometric control is irremovable in Result 25; this does not show that the form `2(R+d)+2` is necessary or optimal; the two obstructions use different observables and are not to be conflated |
| events | constructor's T10 (`P ∅ = 0`, `P univ = 1`, `P Aᶜ = 1 − P A`, two nested supports, two disjoint one-link cylinders, `∑' P (B_n) = P (⋃ B_n)` on a common support); coordination's `event_local`, `countable_on_coordinates` (pre-images of disjoint measurable sets of the coordinates on `s`); auditor's U6 (`U6_additive` across two supports, `U6_continuity` re-derived, `U6_consistency`: `P A = P (A ∩ B) + P (A ∩ Bᶜ)` by two routes) | the kind of additivity obtained: finite between two supports; countable on one common support |
| the frontier of the common support | auditor's `U6_no_common_support`, `U6A1_no_common_events`, `U6A1_real_example` (proposed by the coordination, executed by the auditor) | one-link cylinder events `{U \| U(ℓ_n) ∈ B}` on an injective sequence of links, each local on a singleton, admit **no** common finite support when `B` separates two values of `G`; the hypothesis of Result 29 is not supplied by individual locality; nothing is concluded about additivity for such a family |
| the binder `0 ≤ C₀` | auditor's `A1_class_empty`, `A1_exists_M0_no_sign` | the class is empty for `C₀ < 0`; the statement without the binder follows from `exists_M0`; `exists_M0` as stated uses the binder |
| `k = 0` | auditor's `A1_k_zero_mean_exists` | the Stone 64 means of the three square observables converge at `k = 0`; `cinf` is not extended there |

The result is of finite volume and of limits of finite volumes, on periodic
four-dimensional lattices at fixed lattice spacing; the analytic part is in
the declared regime. It does not construct an infinite-volume Gibbs state or
measure on `Ω G` (whose product σ-algebra already exists), does not identify
σ-algebras, does not prove uniqueness of a state or a Gibbs/DLR property,
does not extend additivity to events without a common finite support, does
not construct a continuum limit or a mass gap, does not prove the Clay
problem, and does not change or recover the periodic predicate. Where the
Stone 63 record said that no limit for general loops or general observables
was given, that statement remains true of Stone 63 alone; the limit for
bounded local observables is the later result of this stone (§8 and the dated
note in the Stone 63 record).

## 5. Kernel certificates, CI and the docstring correction

- The five modules carry 175 in-file `#print axioms` commands (23 + 31 + 51 +
  26 + 44; one per declaration); the library carries 853 in-file commands at
  `5c3ac0a7…`, at `57fb4260…` and at `0bc42ed71118b24c5f4fa9423114f866cc89a2c1` (678 + 175). These are
  certificate commands, not a count of theorems and not a global inventory of
  the axioms of every declaration. Of the 175 new outputs, **156** report the
  full triple `[propext, Classical.choice, Quot.sound]`, **11** report
  `[propext, Quot.sound]` (`e`, `translate_iterate_apply'`, `transAll_apply`,
  `T_T`, `e_zero`, `e_one`, `e_two`, `e_three`, `sqZ`, `U_lt_succ`,
  `iUnion_eq_U_lt_union_tail`), **1** reports `[propext]` (`InBoxZ`) and **7**
  (`ZSite`, `ZLink`, `Ω`, `vec`, `T`, `U_lt`, `tail`) depend on no axiom; all
  are subsets of the three admissible axioms, none contains `sorryAx`; the
  eight principal declarations of this stone (Results 22–29) report the full
  triple. The 678 earlier outputs are unchanged in position, name and list.
  The constructor's external certificates (44 test declarations, 17 extra
  controls, a probe of 227 names) and the auditor's own certificates are not
  added to the 853.
- The CI runs emit **856 axiom outputs = 853 of the build + 3 of the workflow
  step** on the Version 49–51 capstones, for **854 distinct names**: two of
  the three workflow outputs repeat names already certified by the build
  (`abs_gibbsCovariance_le_local_exp_decay`,
  `abs_gibbsExpectation_sub_activityRestrictedExpectation_le_local_exp_decay`,
  multiplicity 2 each) and the third,
  `LatticeGauge.logPartition_eq_tsum_unrooted`, adds a name; 17 outputs have
  the empty list (10 inherited, 7 new). The reading recomposes each list up
  to its closing bracket, accepts empty lists, names with apostrophes and
  non-ASCII names (`ω`), and checks names, positions and multiplicities. The
  workflow itself tests nominally only the three names of its dedicated step;
  the 21 `main_results` of the Version 63 inventory and the 29 of this
  consolidation (the 21 plus the eight new principal names) were cross-checked
  against the same logs by the coordination's comparator outside the workflow
  (21/21 at the integration, 29/29 at this consolidation); nothing in the
  workflow was modified.
- Hygiene in the modules: 114 inherited build warnings (unchanged since
  Version 50), none in the five new modules; no `sorry`, `admit`,
  `native_decide`, `set_option`, `axiom`, `instance` or lint suppression in
  the code (the words occur only in the hygiene line of the headers).
- Publication protocol: one candidate commit over the then-current `main`
  (the Version 63 snapshot `509d79a3…`), delivered as a verifiable git bundle;
  the QA1 audit with its addendum A1 and the adversarial reading with its
  errata C1 before publication, with the constructor's errata C1 and C2
  received before the push; push of the audited commit, a non-draft pull
  request, `build-phase3` green on the pull-request head, a normal merge
  with the head SHA locked (no squash, no rebase), and `build-phase3` green
  again on `main` at the merge commit. The docstring correction followed the
  same protocol in a separate pull request from the scientific merge.

| Step | Commit | PR | PR run (`build-phase3`) | Merge commit on `main` | `main` run |
|---|---|---|---|---|---|
| scientific integration | candidate `5c3ac0a7b9845ae575121fe7ce633053c8462c09` | [#56](https://github.com/consensusframework/yang-mills-mass-gap/pull/56) | [539](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/49895829692) (id 49895829692, job 153768719614; checkout of the provisional merge `359e024f77f499ce91c7ebbb7bf38d0295e835c4`) | `57fb42602ba73ccb425b14e36aca25566dec8bf1` | [540](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/49899018429) (id 49899018429, job 153780380830) |
| docstring correction (D-1) | `520fe4d60d05d571a628ff093d90b23c5610af5a` (single parent `57fb4260…`) | [#57](https://github.com/consensusframework/yang-mills-mass-gap/pull/57) | [541](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/49916784680) (id 49916784680, job 153844504573; checkout of the provisional merge `180ba355578fda2193e46b416ea83432fc27723a`) | `0bc42ed71118b24c5f4fa9423114f866cc89a2c1` | [542](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/49919774836) (id 49919774836, job 153854970412) |

Custody note: the pull-request runs are associated with the heads
`5c3ac0a7…` and `520fe4d6…`, but their effective checkouts were the
provisional merge commits `359e024f…` ("Merge 5c3ac0a7… into 509d79a3…") and
`180ba355578fda2193e46b416ea83432fc27723a`, as recorded in the job logs read by the publishing instance;
the publishing instance fetched those objects through `refs/pull/56/merge`
and `refs/pull/57/merge` and verified locally that their parents are the
base and the head, in that order, and their root trees are the heads'; runs
540 and 542 compiled the definitive merges themselves. All four
runs: `Build completed successfully`; the dependency manifest
`c376bbe9…1227` recorded and verified after the resolution and after the
build, the nine dependencies checked out at the recorded revisions, no `lake
update`, the toolchain `leanprover/lean4:v4.15.0` installed by `elan`; **135
`LatticeGauge` modules built, 135 distinct names, 0 replayed**; 0 errors; 114
warnings, all in `LatticeGauge/`, none in the five new modules, none from
dependencies, the full warning blocks identical as a multiset to the QA1
baseline of this stone and to the Version 63 CI (run 538); 856 axiom
outputs, 854 names, all admissible, no `sorryAx`; the certificate maps and
the warning multisets of the four runs identical to each other and to the
QA1 and constructor clean builds. The logs of runs 539 and 540 are preserved
in `docs/audits/stone64/packages/STONE64P_evidence.zip`; the logs of the
D-1 runs are in the constructor's D-1 package, cited by the publication
record and not in the tree.

**The docstring correction (D-1).** The QA1 observed (D-1 of its report) that
the docstring of `IsLocal.Tf` (module III, line 435) said "support translated
by `−v`" while the statement (lines 436–438), the proof (439–445) and the
module header (line 31) use `+v`; the constructor's errata 64-L-C1 confirmed
the origin (a comment left from the first attempt of the feasibility essay,
whose statement had `l.1 − v` and did not elaborate; the statement was
corrected in the second attempt, the comment was not) and its errata 64-L-C2
corrected a parenthesis of C1 on cardinalities (the translation of `ℤ⁴` is a
bijection and preserves `|s|`; the reduction on the torus is what may identify
links). The audited candidate was preserved exactly through the scientific
merge; the comment was corrected afterwards by the patch proposed by the
coordination (`D1.patch`, 789 bytes, SHA-256 `a6039d61…`), one line, `−v → +v`,
in the commit `520fe4d6…` over `57fb4260…`, merged as `0bc42ed71118b24c5f4fa9423114f866cc89a2c1` with its own
two CI runs. The source blob changed (`2107ab59…` → `5a1e8932…`, 26,746 →
26,744 bytes, 503 lines before and after, +1/−1); the statement, proof,
imports, commands and line numbers did not; the 853 certificates and the
114 warning blocks are identical. The correction is not a re-audit: the
auditors examined `5c3ac0a7…`. The other three QA1 observations (D-2: unused
instances in the signature of `IsLocal.Tf`; D-3: the binder `0 ≤ C₀` of
`exists_M0`; D-4: short public names in the namespace) are recorded and
changed nothing.

Toolchain at `57fb4260…` and `0bc42ed71118b24c5f4fa9423114f866cc89a2c1`: Lean `4.15.0`, Mathlib `v4.15.0`
(pinned in `Phase3/lakefile.toml`; resolved manifest
`Phase3/lake-manifest.json`, SHA-256
`c376bbe93b56fd85fde0a790889f721c578e2a710c300de77b9de8a0c8dc1227`, Mathlib
`9837ca9d65d9de6fad1ef4381750ca688774e608`); the library has 135 modules,
45,696 Lean source lines and 2,370 top-level declaration lines by the textual
count (2,195 at Version 63 plus the 175 lines of the five modules; the
modules have 175 declarations and 145 theorems) — 2,370 is not a number of
theorems.

## 6. Relation to Versions 51, 62 and 63

Version 51 proved that suppressing the polymer activities far from the
support of a local observable changes its Gibbs expectation by at most
`2·Cf·exp(8·D_s/113)·exp(−n/2)`; Stone 63 showed that the restricted
functional takes the same value in two tori for observables agreeing on a
common window of links, and used it for one pair of squares. Stone 64 makes
the observable general: any bounded measurable function of the infinite
lattice reading finitely many links, periodized to each torus. Recentring by
`R + d` places the whole support in the Stone 63 box window at depth
`≥ R + 1`, where the cast between the two tori is exact (module II); the
transport identity of Stone 63 and the Version 51 stability bound in each
volume give the comparison with the constant `4·C·exp(8|s|/113)` — the
Stone 63 constant `4·exp(64/113) + 8·exp(32/113)` is the special case of two
squares handled there by two separate comparisons. The same Cauchy argument
as in Stone 63, now on the whole sequence of extents, gives the limit `ω(f)`
(module III), which for the two squares equals the Stone 63 limit `c∞(k)`
(module IV). The limit functional inherits linearity, positivity,
normalization and translation invariance from the finite volumes; on
indicators of local events it gives a finitely additive set function that is
countably additive on a common finite support (module V). Versions 51, 62
and 63 are consumed, not re-proved; the earlier stability chain 52–61 is not
used and not reopened. The predicate `HasLatticeMassGap` is neither used nor
touched by this stone.

## 7. Audits and review

Recorded, with hashes and provenance, in
[`docs/audits/stone64/`](../audits/stone64/README.md). Three kinds of
evidence with distinct scopes, plus the constructor's own report with the
addendum to its feasibility report and two errata, and the publication
report; none is specialized human mathematical review. No complementary
execution on a third platform was received for this stone, and Gemini did not
participate.

- **Construction (64-L) with the feasibility addendum 64-A-C1 and the errata
  64-L-C1 and 64-L-C2** — the constructor's own report and corrections,
  preserved as the implementer's record, **not** an independent
  reproduction: the constructor executed Lean on its own bench on 2026-12-16
  (the feasibility essay of gate 64-A on the Version 63 base: seven private
  files, 219 explicit declarations, an integrator with `#check` and
  `#print axioms` for 227 names; the promotion of the five modules with a
  directed build, the external API tests T1–T10 of the essay redirected to
  the candidate, a probe of 227 names, the coordination's projection
  controls and the constructor's extra controls, 17 inspections; one clean
  rebuild of the project with 135 modules built, 0 replayed, 853
  certificates, 114 inherited warnings and 0 new). The addendum (64-A-C1,
  2026-12-16) confirms five precisions of the coordination on the
  feasibility report (an inverted sentence on the coverage of the transport
  manifest; the scope of `ω`, `exists_M0`, `A_Tf` and `A_smul`; the test
  gaps later covered by the controls of the construction; the records; the
  definitions and non-claims). The errata C1 (2026-12-16, prompted by the
  QA1's D-1) records the docstring of `IsLocal.Tf` and its origin; the
  errata C2 (2026-12-16, prompted by the coordination) corrects a
  parenthesis of C1: the translation of `ℤ⁴` is a bijection and preserves
  the cardinality of the support, the torus reduction being the operation
  that can identify links. Nothing concerns the proofs or the gates.
- **64-QA1 with its addendum A1** — reproduction by execution of the
  candidate `5c3ac0a7…` by a separate Claude instance (session model id
  `claude-fable-5-2` as the report declares; same model family as the
  constructor; prior exposure declared, not blind; dependencies from the
  cache of its earlier audits). Reconstruction of the commit from the bundle;
  single integral `lake build` 2026-12-16, 18:19–18:34 UTC, 936 s, exit 0,
  **135 modules built, 0 replayed**, 0 errors, 853 certificates audited by
  name and origin (171 multi-line, 17 without axioms, 5 with apostrophes, 25
  with non-ASCII characters), 0 `sorryAx`, manifest identical before and
  after; 114 inherited warning blocks identical to the Stone 63 QA1 baseline
  authenticated in the tree, none in the five modules; the census by the
  README method (45,696 / 2,370 / 853). Own tests u0–u6 (68 named theorems, 4
  definitions, 28 anonymous examples; 56 individual certificates in the
  first pass, the remaining 16 printed in the addendum), with conclusions
  frozen before the second pass; by declaration, 26 re-derived, 79 applied,
  70 read with their types printed. Highlights: `IsLocal.Tf` re-derived
  without the group instances; `A_Tf` re-derived for a mixed-sign vector from
  the two generator lemmas; the cast through the seam shown to fail before
  recentring and to hold after; the comparison re-derived without the
  candidate's two comparison theorems; the limit, the error and the uniform
  threshold re-derived end to end; the obstruction `U5_obstruction` (no
  uniform threshold for `|s| ≤ 8`, `C ≤ 1` without a diameter bound); the
  consequence `|A_M f − ω f| < 3/1000` for `|s| ≤ 4`, `C ≤ 1`, radius `1`,
  `M ≥ 32`; finite additivity across two supports and continuity at `∅`
  re-derived; the frontier `U6_no_common_support`; `ω` shown not
  multiplicative. Five executions of the auditor's own tests failed on
  elaboration details and were rewritten without weakening any target
  (preserved). Verdict `PASS NO ESCOPO`, 0 blocking findings, three
  limitations of scope (L-1 to L-3) and four documentary observations (D-1
  the docstring; D-2 unused instances in `IsLocal.Tf`; D-3 the binder `0 ≤
  C₀`; D-4 short public names). The addendum A1 (2026-12-16, 19:17–19:25
  UTC) keeps the verdict, prints the 16 missing certificates, executes the
  two event tests proposed by the coordination (`U6A1_no_common_events`,
  `U6A1_real_example`) and four precisions of its own
  (`A1_class_empty`, `A1_exists_M0_no_sign`, `A1_const_beta_one`,
  `A1_k_zero_mean_exists`), and corrects three formulations of its report
  (the individual certificates of the first pass; the level — positions
  versus events — of `U6_no_common_support`; the use of the binder in
  `exists_M0`). The coordination's precision on the "prefix" of the A1 logs
  (0/5 literal prefixes of the raw logs; 5/5 after removing the final
  `exit=0` line and normalizing the directory in the warnings; 50 earlier
  outputs repeated in the same order) was confirmed by the publishing
  instance with the coordination's script.
- **64-K-ADV with its errata C1** — adversarial review by **Kimi (K-ADV)**, a
  different model family, by reading and mathematical analysis of the five
  modules in full (1,796 lines) and of the interfaces consumed, with own
  custody checks (the base pack and the bundle reconstructed offline, the six
  trees recomputed and cross-checked against `git rev-parse`, the diff
  byte-identical, `fsck` clean) **without any Lean execution**; prior exposure
  declared, not blind; time stamps in UTC+8 as declared (2026-12-17 in that
  zone). Six axes (the object observed; the comparison; the order of the
  limits, with a two-link argument showing that the geometric dependence of
  the threshold is irremovable; the domain of `ω`; the link to Stones 62–63;
  additivity, with the delimitation that additivity across variable supports
  is unproved, not false), no defect, four observations without impact.
  Verdict `PASS NO ESCOPO`. One errata (C1, same instance, prompted by the
  coordination's tape) accepts five corrections of the **report** and keeps
  the verdict: the layout of its reading copies; the mechanism of the
  collapse at extent `1` (sites collapse, directions are kept; the square is
  a commutator); the docstring of line 435 recorded as a cosmetic defect of
  the candidate; the quantifiers and the reach of its obstruction (some
  geometric control is irremovable, without necessity or optimality of the
  form `2(R+d)+2`; the Version 62 parameter is used as it stands, with no
  optimality); the mechanism of `limUnder` (Mathlib's `Classical.epsilon`,
  read in the fixed Mathlib revision) and the structural instances retained
  by `ω_Tf`, `ω_fZ_translate` and `restricted_g_eq`; the scope of its
  examples (a computed two-link model is not a theorem) and of the Version 62
  predicate (not a spectral statement). The hashes of the review and of the
  errata were measured by the coordination on reception.
- **64-P** — the publication report of the constructing/publishing instance
  (a custody record, not an audit), with the operational package of the two
  CI logs, the Git reconstruction, the GitHub state and rules read through
  the API (the ruleset `22341147` of `main`: pull request required, merge
  method only, thread resolution required, the check `build-phase3` required
  with the strict policy; the branch-protection endpoint answered 403 for the
  session's credential, a limitation recorded and not circumvented), the
  coordination's comparator with its outputs (PASS on the Version 63 CI log of
  run 538 and on the two clean builds before the push; 856 outputs, 854
  names, 114 blocks on each of the two CI logs; the two certificate maps and
  warning multisets byte-identical) and the errata C2 issued before the push.
  The Release `zenodo-v63` was observed as a draft during the construction and
  the audit and as published (2026-12-16T20:17:27Z) at the integration.
- **GPT Astra / Can** — scientific architecture and review: the tapes 64-A
  (feasibility), 64-L with 64-A-C1 (construction), 64-L-C1, 64-P with 64-L-C2
  (integration), the D-1 correction and this consolidation; the comparator,
  reference files and validation scripts used by the publication, the
  correction and the consolidation; the Lean controls on projections and
  events proposed to the constructor and to the auditor; the observations
  that prompted the reviewer's errata and the constructor's errata; the
  proposed one-line patch of the docstring; no Lean build of its own.

## 8. Version records

For Version 63 the two publication statuses have different sources and are
kept apart: the **GitHub** state was read through the GitHub API by the
publishing and consolidating sessions; the **Zenodo** state is recorded as
stated in the body of the GitHub Release and as informed by the coordinator,
the sessions not having consulted Zenodo. The Version 63 DOI is recorded as
**reserved**, not as a published deposit. The table describes the state at
the Stone 64 consolidation (2026-12-16); the last row records, as added by the
Stone 65 consolidation on 2026-12-18, the Version 64 Release that followed.

| Step | Record |
|---|---|
| Version 61 (the most recent Zenodo record recorded as published) | commit `ecc2e892f86ee37575785ac92c654ff510534381` (merge of PR #49, the documentary consolidation of Stone 61), tag `zenodo-v61`, GitHub Release published on 2026-12-01 (`published_at` 2026-12-01T12:16:08Z, four assets), Zenodo version DOI [10.5281/zenodo.24659882](https://doi.org/10.5281/zenodo.24659882) published as informed by the coordinator and stated in the Release body (see `docs/stone62/RESULTS.md` §8 for the full record). The deposit contains Stones 52–61 |
| Version 62 | commit `57893cf2d46ef7b8c58b569c0cdc87171638f3fa` (merge of PR #52), tag `zenodo-v62`, GitHub Release published by the coordinator on 2026-12-15 (`published_at` 2026-12-15T12:59:04Z, four assets), Zenodo version DOI [10.5281/zenodo.25234588](https://doi.org/10.5281/zenodo.25234588) **reserved** as informed by the coordinator and stated in the Release body, not confirmed as published by the documentary sessions (see `docs/stone63/RESULTS.md` §8). The snapshot contains Stones 52–62 and not Stones 63–64 |
| Version 63 (the most recent GitHub Release) | commit `509d79a3b75317bcdf9a197994815d8401d08571` (merge of PR #55, the documentary correction after the consolidation of Stone 63 at `3f2e08f7…`, PR #54; Stone 63 itself integrated at `45951349…`, PR #53), tag **`zenodo-v63`** (simple tag → `509d79a3…`), **GitHub Release** [`zenodo-v63`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v63) published by the coordinator on 2026-12-16 (`draft = false`, `published_at` 2026-12-16T20:17:27Z; read through the GitHub API by the publishing session of Stone 64, which had observed it as a draft earlier that day) with four assets (`yang-mills-mass-gap-zenodo-v63.zip`, 3,522,695 bytes; `RELEASE_NOTES_PEDRA63.md`, 24,463 bytes, as uploaded by the coordinator; `MANIFEST_v63.txt`, 51,401 bytes; `SHA256SUMS.txt`, 275 bytes; sizes as reported by the API, the snapshot equal in size to the packaging delivery 63-RELEASE-PREP, the notes and manifest revised by the coordinator with the DOI (the original manifest was 51,361 bytes); not a new comparison of downloaded bytes); **Zenodo** version DOI [10.5281/zenodo.25293498](https://doi.org/10.5281/zenodo.25293498) (concept DOI 10.5281/zenodo.17397622) cited in the Release and recorded as **reserved**, as informed by the coordinator — its publication on Zenodo was not confirmed by the materials of this consolidation and is not inferred from the Release. The snapshot contains Stones 52–63 and the committed dependency manifest, and not Stone 64 |
| Stone 64 | **integrated** on `main` at `57fb4260…` (2026-12-16, PR #56), audited (QA1 2026-12-16, with its addendum A1), reviewed (Kimi, 2026-12-17 UTC+8, with its errata C1) and CI-verified (runs 539 and 540); the docstring of `IsLocal.Tf` corrected at `0bc42ed71118b24c5f4fa9423114f866cc89a2c1` (PR #57, runs 541 and 542); **at consolidation on 2026-12-16: no tag or Release, no deposit or version DOI reported** (no `zenodo-v64` tag or Release exists at consolidation time, as read through the GitHub API; no Version 64 DOI has been communicated); Version 63 is the most recent GitHub Release and Version 61 the most recent Zenodo record recorded as published. Stone 64 is cited by its commits. A future Version 64, if deposited, will be packaged from the definitive documentary merge in a step of its own |
| Version 64 (added 2026-12-18 by the Stone 65 consolidation) | commit `465911cca8bee600cb3a301a08a70068d2f22e0a` (merge of PR #59, the editorial correction after the consolidation of this stone at `6d8d3e74…`, PR #58), tag **`zenodo-v64`** (simple tag → `465911cc…`), **GitHub Release** [`zenodo-v64`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v64) published by the coordinator on 2026-12-17 (`draft = false`, `published_at` 2026-12-17T11:48:24Z; read through the GitHub API by the Stone 65 construction, publishing and consolidating sessions) with four assets (`yang-mills-mass-gap-zenodo-v64.zip`, 4,038,246 bytes, digest `sha256:18047fc7…36e4`; `RELEASE_NOTES_PEDRA64.md`, 29,542 bytes, `1b067e87…fe63`; `MANIFEST_v64.txt`, 55,776 bytes, `35838b74…04a4`; `SHA256SUMS.txt`, 275 bytes, `710a2e8e…0de9`; sizes and digests as reported by the API, equal to those of the packaging delivery 64-RELEASE-PREP); **Zenodo** version DOI [10.5281/zenodo.25322874](https://doi.org/10.5281/zenodo.25322874) cited in the Release and recorded as **reserved**, as informed by the coordinator — not confirmed as published by the Stone 65 consolidation, which did not consult Zenodo. The snapshot contains Stones 52–64 and not Stone 65 (see `docs/stone65/RESULTS.md` §8) |
