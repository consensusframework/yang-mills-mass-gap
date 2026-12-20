# Stone 65 — the unique infinite-volume probability of the Stone 64 local law

> **Continuity note (2026-12-19).** This record describes the state at the
> documentary consolidation of Stone 65 (2026-12-18) and is kept as written.
> Afterwards, the editorial correction `eb0a3d86b65997e0971ceb4255003e9e7c29ba49`
> (PR #63) became the Version 65 snapshot: tag `zenodo-v65` and GitHub
> Release published by the coordinator on 2026-12-18 with four assets, the
> Zenodo DOI 10.5281/zenodo.25392041 cited in the release notes asset and
> recorded as **reserved**; and Stone 66 was integrated on `main` at
> `04dd3f2b2911fc7c161145b548f45f7f9ba27fc4` (PR #64) and corrected in one
> docstring line at `2366e4dda7ef3be1e005ad18ee0463e62a3c0a2c` (PR #65). Stone
> 66 proves that every measure with the local laws of this stone satisfies the
> integral DLR identities of the Wilson specification of a finite block; the
> statements below that no DLR property is proved refer to Stone 65 itself
> and remain accurate for it. See §8 and
> [`docs/stone66/RESULTS.md`](../stone66/RESULTS.md).

Integrated state of `main` at commit
[`d947cf40140bf0917a95efa8166fb162e266ab65`](https://github.com/consensusframework/yang-mills-mass-gap/commit/d947cf40140bf0917a95efa8166fb162e266ab65)
(merge of [PR #60](https://github.com/consensusframework/yang-mills-mass-gap/pull/60);
parents `465911cca8bee600cb3a301a08a70068d2f22e0a` (the Version 64 snapshot,
tag `zenodo-v64`) and the audited candidate
`7beefe015f4cec81b0cb653385d5e12acacb77be`; root tree
`10d830782e017bdac19bc8fb39dc377085100868`, `Phase3/` tree
`816b73db496f0b6cb0dd34f68d603320537074ef`, `Phase3/LatticeGauge/` tree
`9fe448878a2bfb953722efade3caadd627569075`), followed by the editorial
correction of three comment lines
[`e971784bf4a530aed3578d9367e078b8dd65e409`](https://github.com/consensusframework/yang-mills-mass-gap/commit/e971784bf4a530aed3578d9367e078b8dd65e409)
(merge of [PR #61](https://github.com/consensusframework/yang-mills-mass-gap/pull/61);
parents `d947cf40…` and `26cdd3c878eb31490623c9cba9f3fd0be9686c01`; root tree
`ae5c9ab5e5edfed0dde272b2cdde8bb0ff7120a4`, `Phase3/` tree
`064c292d4f71bfcd180430a36f52ddcfba069b34`, `Phase3/LatticeGauge/` tree
`897fc5f7211722259d63a0a066e09e8c8462e8d1`). Four states are to be kept
apart: the **candidate** `7beefe01…` (the audited commit, single parent
`465911cc…`, whose root tree is the scientific merge's), the **scientific
integration** `d947cf40…` (the merge of PR #60, same tree as the candidate),
the **comment correction** `e971784bf4a530aed3578d9367e078b8dd65e409` (the merge of PR #61: a new tree that
differs from the candidate's by three comment lines of two modules, with its
own CI; the statements, proofs, types and certificate commands untouched;
**not** a new revision by the auditors, who examined `7beefe01…`), and the
**documentary consolidation** (this document and the audit records, merged
after it). At consolidation time (2026-12-18) Stone 65 was integrated on
`main`, audited, reviewed and CI-verified, but not part of any release and
without a deposit of its own: the most recent GitHub Release is **Version
64** (commit `465911cca8bee600cb3a301a08a70068d2f22e0a`, tag `zenodo-v64`,
GitHub Release published by the coordinator on 2026-12-17, read through the
GitHub API; the Zenodo version DOI
[10.5281/zenodo.25322874](https://doi.org/10.5281/zenodo.25322874) is cited
in the Release and is recorded here as **reserved**, not as a published
Zenodo deposit — the Release does not by itself establish the state on
Zenodo; the most recent Zenodo record recorded as published is Version 61,
DOI [10.5281/zenodo.24659882](https://doi.org/10.5281/zenodo.24659882);
concept DOI 10.5281/zenodo.17397622 of all versions; see §8 for the source of
each status). Stone 65 is later than the Version 64 snapshot and is not in
it; it is cited by its commits. No version DOI for a Version 65 had been
communicated to the consolidating session as of 2026-12-18.

> **Scope.** Everything below is a theorem about the product σ-algebra of the
> configurations of the infinite lattice `ℤ⁴` and about the finite-window
> laws obtained from the Stone 64 limits, proved against the definitions of
> this repository. Stone 64 gave, to every bounded measurable observable
> reading a finite set of links, the limit `ω(f)` of its finite-volume means,
> and to every measurable event depending on a finite window the number
> `P(A) = ω(1_A)`; it proved countable additivity of `P` only for sequences of
> events reading **one** common finite window. Stone 65 shows that these
> finite-window data are the marginals of **exactly one probability measure
> on the product σ-algebra of `Ω G = ZLink → G`**: the data of each finite
> window form a joint probability law (independence is not assumed), the
> family of these laws is projective, and under the Stone 64 regime
> `0 ≤ β ≤ 1/40000`, `χ` measurable with `|χ| ≤ 1`, for a standard Borel
> group `G` (or for any `G` with an explicit measurable code by binary
> sequences) there is one and only one probability measure giving every local
> event its Stone 64 value. That measure is invariant under every translation
> of `ℤ⁴`, it is countably additive on disjoint local events whose windows
> vary, it is continuous along decreasing local events with variable windows,
> and it integrates every bounded measurable local observable to `ω(f)`; for
> the two translated squares at distance `k ≥ 1` the covariance under it is
> the Stone 63 limit `c∞(k)`. Uniqueness is uniqueness of the extension of
> **all** the prescribed local laws; it is not a uniqueness of Gibbs states.
> No DLR equations, no uniqueness among Gibbs states, no independence of
> boundary conditions, no spectral mass gap, no continuum limit, no change of
> the periodic predicate `HasLatticeMassGap` (unchanged, `not-formalized`) and
> no bibliographic priority are claimed. The physical Yang–Mills problem
> remains open. Nothing of the chain 49–64 is reopened.

## 1. The statements

### The question and the picture

In Stone 64 every finite window of links had a law — a number for every
event that can be decided by looking at finitely many links — and the
countable additivity proved there used one and the same window for the whole
sequence. Two kinds of question tell the difference. "Is the first negative
sign of this row at position `n`?" is decided by reading a prefix of the
row: a finite window. "Is there some negative sign in this row?" cannot be
decided, for every configuration, by any fixed finite window: given the
all-positive configuration, one can flip a sign outside any candidate window.
Stone 65 constructs a single probability measure on the configurations of
the whole lattice that agrees with all the Stone 64 laws at once; that
measure evaluates the second kind of event (a countable disjoint union of
events of the first kind, with growing windows) even though no finite window
sees it. The theorem does not say what number that union receives beyond the
sum of the local values, and it does not assume independence of the links;
nor does it construct an infinite configuration by sampling.

### Setting, exactly as elaborated

`Ω G := ZLink → G` with `ZLink = ZSite × Dir`, `ZSite = ℤ⁴`, and Mathlib's
product measurable structure. The
group `G` carries `[Group G] [MeasurableSpace G] [MeasurableMul₂ G]
[MeasurableInv G]`; the base measure `μm : Measure G` carries
`[SigmaFinite μm] [IsProbabilityMeasure μm]` wherever the statements say so.
**`Regime β χ`** is the structure `0 ≤ β`, `Measurable χ`, `∀ g, |χ g| ≤ 1`,
`β ≤ 1/40000` (the Stone 64 regime; small `β` is strong coupling in the
Wilson convention). From Stone 64: `IsLocalEvent A s` (a measurable
`A ⊆ Ω G` whose membership depends only on the links of the finite set `s`),
`IsLocal f s C` (a measurable `f : Ω G → ℝ` with `|f| ≤ C`, depending only on
`s`), `P μm β χ A = ω μm β χ (1_A)`. New in Stone 65:

```
Win G s        = (i : s) → G                           the configurations seen through the window s
proj s         = s.restrict : Ω G → Win G s             (Mathlib's Finset.restrict)
cyl s S        = cylinder s S = proj s ⁻¹' S            (Mathlib's cylinder)
fill s x       = fun l => if l ∈ s then x ⟨l, _⟩ else 1  a section of proj s (proj_fill : proj s (fill s x) = x)
base s A       = fill s ⁻¹' A                           the base of a local event (eq_cyl_base : A = cyl s (base s A))
w μm β χ A     = ENNReal.ofReal (P μm β χ A)            the Stone 64 weight, in ℝ≥0∞
ν μm hR s      : Measure (Win G s),  ν s S = w (cyl s S) for measurable S (ν_apply)
Loc A          = ∃ s, IsLocalEvent A s
q μm β χ A     = if Loc A then w A else ⊤               the covering cost (⊤ is a cost, not a probability)
mstar μm hR    = OuterMeasure.ofFunction (q μm β χ)     the outer measure of the cost
lam μm hR      = mstar.toMeasure (pi ≤ caratheodory)   the Carathéodory measure, for every G
Cover μm β χ   = ∀ As : ℕ → Set (Ω G), (∀ n, Loc (As n)) → univ ⊆ ⋃ As → 1 ≤ ∑' n, w (As n)
Bits           = ℕ → Bool                               the compact metrizable code space
Code G         = ⟨b : G → Bits, r : Bits → G, Measurable b, Measurable r, ∀ g, r (b g) = g⟩
HasLocalLaw μm β χ μ = ∀ A s, IsLocalEvent A s → μ A = ENNReal.ofReal (P μm β χ A)
muInf μm hR    = lam μm hR                              read μ∞; a definition for every G, not a choice
```

Two maps go opposite ways and must not be confused: `proj s ∘ fill s = id`
on the window (`fill` is a right inverse of `proj`), and `r ∘ b = id` on `G`
(`r` is a left inverse of `b`; `b ∘ r = id` is **not** required, and the
external control T5 exhibits a code on `Bool` where it fails).

### The nine principal results (30–38 of the README)

**Result 30 — the marginals are compatible (`isProjectiveMeasureFamily_ν`,
module I).** Under `Regime β χ`, `ν μm hR : (s : Finset ZLink) → Measure
(Win G s)` is a family of probability measures (`ν_isProbabilityMeasure`)
such that for `J ⊆ I`, `ν J = (ν I).map (Finset.restrict₂ hJI)`
(`IsProjectiveMeasureFamily`). Each `ν s` is the **joint** law of the window
`s`, built from the Stone 64 values of the cylinder events by
`Measure.ofMeasurable`; its countable additivity on one window is exactly
`hasSum_P_iUnion` of Stone 64 passed to `ℝ≥0∞` (`w_iUnion_same`).
Projectivity is compatibility under restriction, not independence between
windows. Local events are exactly the measurable cylinders
(`loc_iff_mem_measurableCylinders`), which generate the product σ-algebra
(`generateFrom_loc`); every local event on `s` is the cylinder over `s` with
base `base s A`, measurable (`eq_cyl_base`, `measurableSet_base`), and
`ν s (base s A) = w A` (`ν_base`) — the weight of an event does not depend on
the window through which it is read.

**Result 31 — the covering criterion (`cover_iff_exists_projectiveLimit`,
module II).** Under `Regime β χ`, **`Cover μm β χ ↔ ∃ μ, IsProjectiveLimit μ
(ν μm hR)`**. No Borel hypothesis and no code enter here. The direction
`Cover → ∃` is the Carathéodory construction: `q` satisfies the splitting
inequality along every local event (`q_split`), so the product σ-algebra is
Carathéodory-measurable for `mstar` (`pi_le_caratheodory`) and `lam` is a
measure on `Ω G` for **every** `G` with `lam A ≤ w A` on local events
(`lam_le_w`); `Cover` gives `1 ≤ mstar univ`, hence `lam univ = 1`
(`lam_univ`), and the two upper bounds for `A` and `Aᶜ` adding up to `1` on
both sides force `lam A = w A` on every local event (`lam_loc`), which is
`IsProjectiveLimit (lam μm hR) (ν μm hR)` (`isProjectiveLimit_lam`). The
converse is `measure_iUnion_le` for any projective limit
(`cover_of_projectiveLimit`). The construction of `lam` does **not** assume
`Cover`; five conditional lemmas of module II take `hC : Cover μm β χ`
(`one_le_mstar_univ`, `lam_univ`, `lam_isProbabilityMeasure`, `lam_loc`,
`isProjectiveLimit_lam`); the comment correction of PR #61 says so in the
header of the module.

**Result 32 — paying for an infinite cover (`cover_of_code`, module III).**
Under `Regime β χ`, **`Code G → Cover μm β χ`**. Given a countable cover of
`Ω G` by local events `A n = cyl (s n) (B n)` of total weight `W < 1`, choose
costs `δ n > 0` with `∑' δ n < 1 − W`; push the law of each window to the
compact code space of the window, `ρ n = (ν (s n)).map (encW c (s n))`
(finite), where `ρ n (decW ⁻¹' B n) = w (A n)` because `r ∘ b = id`
(`ρ_decW_preimage`); enlarge each decoded base to an open set `O n` with
`ρ n (O n) < w (A n) + δ n` (outer regularity of a finite measure on a
metrizable space, `Set.exists_isOpen_lt_add`); the open cylinders
`restrict (s n) ⁻¹' O n` cover the whole compact product `ZLink → Bits`
because the decoder `r` is total, so that every family of codes decodes to a
configuration covered by some `A n` — including codes outside the image of
`b`; a finite subcover (`IsCompact.elim_finite_subcover`) pulled back through
`b` is a finite cover of `Ω G` by local events `D n = cyl (s n) (encW ⁻¹' O n)`
with `w (D n) = ρ n (O n)`; the finite subadditivity of Stone 65 (II)
(`one_le_sum_w_of_finite_cover`, from `w_union_le` by induction) gives
`1 ≤ ∑_{n ∈ t} w (D n) ≤ ∑' (w (A n) + δ n) = W + ∑' δ n < 1`, a
contradiction. The subcover is of the **enlarged** open cylinders in the code
space, not of the original events: a cover by original local events need not
admit a finite subcover (the reviewer's one-link partition by an integer
value, §7), and the proof never claims it. Neither `G` nor the image of `b`
is assumed compact; each weight `w (A n)` may be zero, the slack `δ n` is
strictly positive; the regularity used is that of the coded window laws, not
of the global measure sought; no independence between links is used, and the
existence of the projective limit is not assumed while paying for the cover.

**Result 33 — existence and uniqueness with an explicit code
(`existsUnique_of_code`, module IV).** Under `Regime β χ` and `Code G`,

```
∃! μ : Measure (Ω G), IsProbabilityMeasure μ ∧
    ∀ (A : Set (Ω G)) (s : Finset ZLink), IsLocalEvent A s → μ A = ENNReal.ofReal (P μm β χ A).
```

Existence is `lam` (through Results 31–32, `hasLocalLaw_lam_of_code`);
uniqueness is `IsProjectiveLimit.unique` of Mathlib through the bridge
`hasLocalLaw_iff_isProjectiveLimit` (`HasLocalLaw.unique`). No standard Borel
instance enters this route; the QA1's complete dependency closure of
`existsUnique_of_code` confirms the absence of `StandardBorelSpace` (§7).

**Result 34 — existence and uniqueness for a standard Borel group
(`existsUnique_measure`, module IV).** The same conclusion under `Regime β χ`
and `[StandardBorelSpace G]`: `exists_code (1 : G)` produces a code from
Mathlib's countable separation (`measurable_injection_nat_bool_of_countablySeparated`,
`Measurable.measurableEmbedding`, `Function.extend`), using the identity
element to make the decoder total — a **nonempty** standard Borel space has a
code, and a group is nonempty (the comment correction of PR #61 says so in
the header and docstring of module III); `cover_of_standardBorel` then
gives `Cover`. The solution is **`muInf μm hR := lam μm hR`**, a definition
for every `G` (no Borel instance in its type); its normalization and its
local law on the standard Borel route are the theorems `muInf_isProbabilityMeasure`
and `hasLocalLaw_muInf`, which carry the instance; any measure with the local
law equals `muInf` (`eq_muInf_of_hasLocalLaw`), so the result does not depend
on the code chosen. Nineteen declarations of the sonda carry
`StandardBorelSpace` in their printed type: seventeen of the production
modules (`exists_code`, `cover_of_standardBorel`, `hasLocalLaw_muInf`,
`muInf_isProbabilityMeasure`, `muInf_local`, `muInf_local_toReal`,
`isProjectiveLimit_muInf`, `existsUnique_measure`, `eq_muInf_of_hasLocalLaw`,
`muInf_map_T`, `muInf_preimage_T`, `integrable_muInf`, `integral_muInf`,
`integral_muInf_const`, `integral_muInf_const_eq`, `integral_muInf_ind`,
`integral_muInf_fZ_corr`), all as a binder, and two external test
declarations, one of which **provides** the instance for the two-sign group.
`muInf` is not among them.

**Result 35 — countable additivity with variable windows
(`HasLocalLaw.measure_iUnion_local`, module IV).** With `[Group G]
[MeasurableSpace G]` and `μm` only — **no `Regime`, no Borel instance, no
σ-finiteness binder** — for any `μ` with `HasLocalLaw μm β χ μ` and any
pairwise disjoint local events `As n` with windows `s n` that may vary,

```
μ (⋃ n, As n) = ∑' n, ENNReal.ofReal (P μm β χ (As n)).
```

The left-hand side is the **measure** of the union, local or not; `P` of the
union is not written, and when the union happens to be local the identity
`w (⋃ As n) = ∑' w (As n)` (`HasLocalLaw.w_iUnion`) and the real `HasSum
(fun n => P (As n)) (P (⋃ As n))` (`HasLocalLaw.hasSum_P`, in the regime)
follow. Companion: `HasLocalLaw.tendsto_P_antitone` — for decreasing local
events with variable windows and empty intersection, `P (As n) → 0` (in the
regime). The Stone 64 statements with one common window are the special
case; Stone 65 removes the common window by measuring the union with the
global measure.

**Result 36 — translation invariance (`muInf_map_T`, module IV).** Under
`Regime β χ` and `[StandardBorelSpace G]`, for every `v : ZSite`,
`(muInf μm hR).map (T v) = muInf μm hR`, with `T v U l = U (l.1 + v, l.2)`
the translation of Stone 64. Route: the preimage of a local event on `s` is
local on `s.image (l ↦ (l.1 + v, l.2))` (a sufficient window, not claimed
minimal; `isLocalEvent_preimage_T`), its indicator is the translated
indicator (`ind_preimage_T`), so its Stone 64 value is unchanged by `ω_Tf`
(`P_preimage_T`, structural instances only); hence the push-forward of any
measure with the local law has the local law (`HasLocalLaw.map_T`, with
`[SigmaFinite μm]` and without `Regime`), and the **equality of measures** is
the separate step of uniqueness (`eq_muInf_of_hasLocalLaw`). No invariance of
the base measure `μm` is assumed. The external bridge P1 (§4) gives the same
conclusion for `lam` through an explicit code, without the Borel instance.

**Result 37 — the integral is `ω` (`integral_eq_ω`, module V).** Under
`Regime β χ`, for **any** `μ` with `HasLocalLaw μm β χ μ` and any
`IsLocal f s C`, `f` is integrable (`integrable_of_isLocal`) and

```
∫ U, f U ∂μ = ω μm β χ f.
```

Route by step functions: `stepF ε f = ε·⌊f/ε⌋` is a finite combination of
indicators of the level sets, which are local events on the same window
(`isLocalEvent_level`, `stepF_eq_sum`, with indices in `Finset.Icc ⌊−C/ε⌋
⌊C/ε⌋`); on it the integral and `ω` agree by the local law and the linearity
of both sides (`integral_stepF`, `ω_stepF`, `ω_finset_sum`); the uniform
error `ε` costs at most `ε` on each side (`abs_ω_sub_ω_stepF_le` from
`abs_ω_le`; `abs_integral_sub_integral_stepF_le` from
`norm_integral_le_of_norm_le_const`); `ε → 0` closes. `C = 0` needs no
special case. No code and no Borel instance enter; the specialization
`integral_muInf` (and `integral_muInf_const_eq`, `integral_muInf_ind`) is
the instance `μ = muInf` under `[StandardBorelSpace G]`.

**Result 38 — the two squares (`integral_muInf_fZ_corr`, module V).** Under
`Regime β χ`, `[StandardBorelSpace G]` and `k ≥ 1`,

```
∫ fZ 0 · fZ (k e₂) ∂μ∞ − (∫ fZ 0 ∂μ∞) · (∫ fZ (k e₂) ∂μ∞) = cinf μm … hk,
```

the Stone 63 limit `c∞(k)`: the product of the two observables on the same
configuration, before the subtraction of the means. The bound
`3·exp(48/113)·exp(−(k−1)/2)` of Stones 62–64 transfers by this equality;
nothing is improved, `k = 0` is not covered (there the finite-volume quantity
is a variance and `cinf` is not extended), and no spectral statement is made.

### Hypotheses, exactly as elaborated

| Hypothesis | Where | Meaning |
|---|---|---|
| `[Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]`, `μm : Measure G`, `[SigmaFinite μm] [IsProbabilityMeasure μm]` | Results 30–34, 36–38, the marginals, the costs, `lam`, the bridges | the instances of the Stone 64 statements; `w`, `q`, `mstar`, `lam`, `muInf` are defined under them for every `G` |
| `[Group G] [MeasurableSpace G]`, `μm` only | `HasLocalLaw`, `HasLocalLaw.eq_w`, **Result 35** (`measure_iUnion_local`), `w_iUnion` | no analytic instance beyond the structural ones |
| `[SigmaFinite μm]` without `Regime` | `HasLocalLaw.map_T`, `measurable_T`, `isLocalEvent_preimage_T`, `P_preimage_T` | the structural instances of `ω_Tf` |
| `Regime β χ` (`0 ≤ β ≤ 1/40000`, `χ` measurable, `\|χ\| ≤ 1`) | everything analytic: `ν`, `q_empty`, `q_univ`, the splitting, `Cover` results, uniqueness, Results 30–34, 36–38, `hasSum_P`, `tendsto_P_antitone`, the integral | the Stone 64 regime, as a structure |
| `Cover μm β χ` | the five conditional lemmas of module II only | never assumed globally; proved in module III under a code or a standard Borel instance |
| `Code G` | Results 32–33, `hasLocalLaw_lam_of_code`, `isProjectiveLimit_lam_of_code`, `ρ` | measurable `b`, total measurable `r`, `r ∘ b = id`; `b ∘ r = id` not required |
| `[StandardBorelSpace G]` | the seventeen production names listed under Result 34 | produces the code (`exists_code`, with the inhabitant `1`); not in the type of `muInf`, `HasLocalLaw.unique`, `HasLocalLaw.map_T`, `existsUnique_of_code`, `integral_eq_ω` |
| `IsLocalEvent A s`, `Pairwise (Disjoint on As)`, `Antitone`, `⋂ = ∅` | Results 30, 33–36 and the event lemmas | measurable events depending on finite windows; the windows of a sequence may vary |
| `IsLocal f s C` | Results 37–38 and the step lemmas | bounded measurable observable reading finitely many links |
| `1 ≤ k` | Result 38 | the domain of `cinf` |

Not assumed anywhere: compactness of `G` or of the image of `b`, a right
inverse of `b`, independence between links, invariance of `μm`, a Haar
measure or a character, the existence of the projective limit while proving
`Cover`, DLR equations, uniqueness among Gibbs states.

## 2. The route, as formalized

1. **Windows (I, `LocalWindowMarginals`).** `fib`, `Win`, `proj`, `cyl` and
   the cylinder algebra (`cyl_iUnion`, `cyl_inter`, `cyl_compl`, `cyl_diff`,
   `cyl_empty`, `cyl_univ`, `proj_eq_of_agree`, `measurable_proj`,
   `isLocalEvent_cyl`); the section `fill` with `measurable_fill`,
   `proj_fill`, `fill_proj_agree`; `base`, `measurableSet_base`,
   `eq_cyl_base`, `isLocalEvent_iff_exists_cyl`,
   `loc_iff_mem_measurableCylinders`, `generateFrom_loc`; `Regime`; `w` with
   `w_empty`, `w_univ`, `w_le_one`, `w_ne_top`, `toReal_w`,
   `w_union_disjoint`, `w_add_w_compl`, `w_mono`, `w_iUnion_same`; `ν` with
   `ν_apply`, `ν_apply_real`, `ν_isProbabilityMeasure`, `ν_base`;
   `cyl_restrict₂`, `isProjectiveMeasureFamily_ν`; the conditional
   consequences `projectiveLimit_unique`, `projectiveLimit_isProbabilityMeasure`,
   `projectiveLimit_local`, `isProjectiveLimit_of_local`.
2. **Extension (II, `LocalMeasureExtension`).** `Loc` and its closures
   (`.inter`, `.union`, `.compl`, `.diff`, `loc_biUnion`); `q` with
   `q_of_loc`, `q_of_not_loc`, `q_empty`, `q_univ`; `w_union_disjoint'`,
   `w_mono'`, `w_union_le`, `w_biUnion_le`, `one_le_sum_w_of_finite_cover`
   (D0); `q_split`; `mstar`, `mstar_le_q`, `mstar_le_w`, `carath_of_loc`,
   `pi_le_caratheodory`, `lam`, `lam_apply`, `lam_le_w`; `Cover`;
   `one_le_mstar_univ`, `lam_univ`, `lam_isProbabilityMeasure`, `lam_loc`,
   `isProjectiveLimit_lam`, `cover_of_projectiveLimit`,
   `cover_iff_exists_projectiveLimit`.
3. **Compactness (III, `LocalCoverCompactness`).** `Bits`, `Code`, the
   coordinatewise maps `encW`, `decW`, `encAll`, `decAll` with their
   measurability and `decW_encW`, `proj_decAll`, `proj_encAll`,
   `encW_preimage_decW_preimage`; `ρ`, `ρ_isFiniteMeasure`, `ρ_apply`,
   `ρ_decW_preimage`; `cover_of_code`; `isProjectiveLimit_lam_of_code`;
   `exists_code`; `cover_of_standardBorel`. The prototype `C1_Cantor.lean`
   of the coordination (the code, coordinatewise measurability, the
   enlargement step and the finite subcover) was executed by the constructor
   and its four steps reused as constructions.
4. **Limit (IV, `LocalInfiniteMeasure`).** `HasLocalLaw`, `HasLocalLaw.eq_w`,
   `hasLocalLaw_iff_isProjectiveLimit`, `HasLocalLaw.isProbabilityMeasure`,
   `HasLocalLaw.unique`, `hasLocalLaw_lam_of_cover`,
   `hasLocalLaw_lam_of_code`, `existsUnique_of_code`; `muInf`,
   `hasLocalLaw_muInf`, `muInf_isProbabilityMeasure`, `muInf_local`,
   `muInf_local_toReal`, `isProjectiveLimit_muInf`, `existsUnique_measure`,
   `eq_muInf_of_hasLocalLaw`; `HasLocalLaw.measure_iUnion_local`,
   `HasLocalLaw.w_iUnion`, `HasLocalLaw.hasSum_P`,
   `HasLocalLaw.tendsto_P_antitone`; `measurable_T`,
   `isLocalEvent_preimage_T`, `ind_preimage_T`, `P_preimage_T`,
   `HasLocalLaw.map_T`, `muInf_map_T`, `muInf_preimage_T`.
5. **Integral (V, `LocalIntegralRepresentation`).** `stepF`, `level`, `idx`,
   `stepF_le`, `lt_stepF_add`, `abs_sub_stepF_le`, `measurable_floorIdx`,
   `measurable_stepF`, `isLocalEvent_level`, `floorIdx_mem_idx`,
   `stepF_eq_sum`, `isLocal_stepF`, `isLocal_sub_stepF`;
   `isLocal_finset_sum`, `ω_finset_sum`, `ω_stepF`, `abs_ω_sub_ω_stepF_le`;
   `integrable_of_bound`, `integrable_of_isLocal`, `integrable_ind`,
   `integral_ind`, `integral_stepF`, `integral_stepF_eq_ω`,
   `abs_integral_sub_integral_stepF_le`, `integral_eq_ω`;
   `integrable_muInf`, `integral_muInf`, `integral_muInf_const`,
   `integral_muInf_const_eq`, `integral_muInf_ind`,
   `integral_muInf_fZ_corr`.

Mathlib supplies the cylinders, the projective-limit vocabulary and its
uniqueness and probability lemmas, `Measure.ofMeasurable`, the Carathéodory
construction from a set function, outer regularity of finite measures on
metrizable spaces, compactness of products, the sums in `ℝ≥0∞`, the
measurable injection into `ℕ → Bool` of a countably separated space and the
measurable `Function.extend`; the project supplies the identification of
local events with cylinders, the marginals from the Stone 64 values, the
covering criterion and its proof by coded compactness, and the consequences.
Stone 64 is consumed, not re-proved.

## 3. The modules and their declarations

**164 declarations** in the five modules (135 `theorem`, 11 `def`,
9 `noncomputable def`, 4 `abbrev`, 3 `instance`, 2 `structure`); **164**
in-file `#print axioms` commands, exactly one per declaration, placed at the
end of each module; **164** lines recognized by the textual count of the
README. The two structures (`Regime`, `Code`) also generate their constructors
and fields (`Regime.mk`, `.hβ`, `.mχ`, `.hχabs`, `.hsmall`; `Code.mk`, `.b`,
`.r`, `.mb`, `.mr`, `.left`), eleven Lean-generated names that are not
counted and were inspected externally by the constructor (the probe of 248
names = 164 + 73 external test declarations + 11 generated) and by the
auditor; the 73 test declarations of the external controls are not in the
tree.

| Module | Lines | Declarations | README regex | `#print axioms` |
|---|---:|---:|---:|---:|
| `LocalWindowMarginals` (I) | 393 | 50 (40 `theorem`, 3 `def`, 2 `noncomputable def`, 3 `abbrev`, 1 `structure`, 1 `instance`) | 50 | 50 |
| `LocalMeasureExtension` (II) | 303 | 36 (31 `theorem`, 2 `def`, 3 `noncomputable def`) | 36 | 36 |
| `LocalCoverCompactness` (III) | 247 | 20 (12 `theorem`, 4 `def`, 1 `noncomputable def`, 1 `abbrev`, 1 `structure`, 1 `instance`; `exists_code` and `cover_of_standardBorel` are among the theorems) | 20 | 20 |
| `LocalInfiniteMeasure` (IV) | 290 | 27 (24 `theorem`, 1 `def`, 1 `noncomputable def`, 1 `instance`) | 27 | 27 |
| `LocalIntegralRepresentation` (V) | 367 | 31 (28 `theorem`, 1 `def`, 2 `noncomputable def`) | 31 | 31 |
| total | 1,600 | 164 | 164 | 164 |

The per-module kinds above are counted in the sources (one declaration keyword per line) and agree with the QA1 matrix; the authoritative
per-declaration record (name, kind, file and line, printed type, axioms,
audit modality) is the QA1 declaration matrix
[`docs/audits/stone65/reports/65_QA1_DECLARATION_MATRIX.tsv`](../audits/stone65/reports/65_QA1_DECLARATION_MATRIX.tsv)
(164 data rows). Imports: module I imports `LatticeGauge.LocalEventProbability`
and `LatticeGauge.LocalSquareCorrelation` (the two imports of the feasibility
file); each later module imports its predecessor. The five globs were appended
to the single globs line of `Phase3/lakefile.toml` (135 → 140); no earlier
module, workflow, dependency pin or document was changed by the scientific
commit.

## 4. Interfaces, control cases and limits

External controls (not theorems of the tree; `T65L_Tests.lean`,
`T65L_TestsSign.lean`, `T65L_Sonda.lean`, `T65L_Pontes.lean`, preserved in
the construction package and re-executed by the auditor):

| Case | Where | What it shows |
|---|---|---|
| the empty window | T1 | `Win G ∅` is a subsingleton; `∅` costs `0`, `univ` costs `1`; the marginal of `∅` is the unit mass; a one-link event at a negative coordinate is the cylinder over its link |
| one event, several windows | T2, P4 | the same event read through `s` and `t ⊇ s` (strict inclusion exhibited in P4) and through two incomparable windows sharing one link has the same mass in every marginal; filling the outside of the window with an arbitrary constant recovers the event |
| the restriction law along a chain; joint versus marginal laws | T3 | three nested windows, including the composition; the equality event of two links is local on the pair; a pure Mathlib control: two laws on `Bool × Bool` with the same one-coordinate marginals disagree on the equality event (marginals alone do not determine the joint law; nothing about Gibbs measures) |
| the Carathéodory split, the non-local branch, redundant covers | T4 | the split is an equality for local test sets; the all-ones configuration set is not local and costs `⊤`; a redundant finite cover (`A`, `Aᶜ`, `univ`) gives `1 ≤ 2`; without `Cover` only `lam univ ≤ 1` |
| a code with `r ∘ b = id` but `b ∘ r ≠ id` | T5 | constant sequences read at the first bit; the alternating sequence is not in the image of `b`, yet every decoded cover reaches it |
| the two-sign model | T6, T10 | `StandardBorelSpace ℤˣ` from the countable discrete instance; `regime_sign`; `μsign := muInf signLaw regime_sign` with no external existence hypothesis; `μsign {fZ = 1} = 1/2` through `fZ = 2·1_{fZ=1} − 1` and `ω_sign_zero`; `∫ fZ = 0`, `∫ fZ² = 1`, variance `1` at `k = 0` (no `cinf`), the covariance for `k ≥ 1` equal to `cinf` |
| the first `−1` along a row | T7, P6 | disjoint local events with growing windows, no common finite window, a union that is not local; `μsign (⋃ Bₙ) = ∑' ofReal (P (Bₙ))` with the measure on the left; two solutions agree on that union; no numerical value and no independence asserted |
| a decreasing family with no common window | T8, P5 | `Cₙ` from a measurable `h : G → ℕ`: antitone, empty intersection, no common finite window when `h` is surjective, `P (Cₙ) → 0` under any local law (P5 combines both for the same family); the sign-model example empties at `n = 2` and illustrates the form only |
| translations | T9, P1 | `v = (1, −2, 0, 3)` and its inverse; the sufficient window is `s + v`; two solutions agree on every set; P1: via a code and without a Borel instance, `lam` has mass `1` and is translation invariant |
| the whole torus sequence and the finite-volume error | P2, P3 | `Aseq f → ∫ f ∂μ∞` (no box hypothesis in the statement); `\|A_M f − ∫ f ∂μ\| ≤ K64 C \|s\| · E R` under any local law, the Stone 64 bound with no extra factor |

Limits of the stone, as stated by the modules and the audits: existence is
proved under a measurable code or a standard Borel instance; with neither,
only the criterion of Result 31 remains and no impossibility is claimed.
Uniqueness is of the extension of all local laws; one-link laws alone need not
determine a joint law (T3). Translation invariance concerns the lattice translations;
nothing about gauge transformations. The integral representation is for
bounded measurable local observables; the covariance identity is for
`k ≥ 1`. No DLR equations, no uniqueness of a Gibbs state, no independence
of boundary conditions, no mass gap, no continuum limit, no change of the
periodic predicate `HasLatticeMassGap`.

## 5. Kernel certificates, CI and the comment correction

- The five modules carry 164 in-file `#print axioms` commands (50 + 36 + 20
  + 27 + 31; one per declaration); the library carries 1,017 in-file commands
  at `7beefe01…`, at `d947cf40…` and at `e971784bf4a530aed3578d9367e078b8dd65e409` (853 + 164). Of the 164 new
  outputs, **142** report the full triple `[propext, Classical.choice,
  Quot.sound]`, **20** report `[propext, Quot.sound]` and **2** (`fib`,
  `Bits`) depend on no axiom; all are subsets of the three admissible axioms,
  none contains `sorryAx`; the nine principal declarations of this stone
  (Results 30–38) report the full triple. The 853 earlier outputs are
  unchanged in name, module, line and list; the order of printing **within**
  each of the 54 modules that emit certificates is unchanged, while the
  interleaving of modules in a build log depends on the order in which Lake
  finishes them (268 of the 853 inherited names appear at a different global
  position in the constructor's clean log than in the QA1-64 baseline, 76 in
  the auditor's; this is not a change of any certificate, and the readers
  compare by name, module and line). The constructor's external certificates
  (73 test declarations, six bridges, a probe of 248 names) and the auditor's
  own certificates are not added to the 1,017.
- The CI runs emit **1,020 axiom outputs = 1,017 of the build + 3 of the
  workflow step** on the Version 49–51 capstones, for **1,018 distinct
  names**: two of the three workflow outputs repeat names already certified
  by the build (`abs_gibbsCovariance_le_local_exp_decay`,
  `abs_gibbsExpectation_sub_activityRestrictedExpectation_le_local_exp_decay`)
  and the third, `LatticeGauge.logPartition_eq_tsum_unrooted`, adds a name;
  19 outputs have the empty list (17 inherited, 2 new). The workflow itself
  tests nominally only the three names of its dedicated step; the 29
  `main_results` of the Version 64 inventory and the 38 of this consolidation
  (the 29 plus the nine new principal names) were cross-checked against the
  logs by the coordination's readers outside the workflow (29/29 at the
  integration, 38/38 at this consolidation); nothing in the workflow was
  modified.
- Hygiene in the modules: 114 inherited build warnings (unchanged since
  Version 50), none in the five new modules; no `sorry`, `admit`,
  `native_decide`, `set_option`, `axiom`, `unsafe`, `implemented_by` or lint
  suppression in the code (the words occur only in the hygiene line of the
  headers); unused section instances are omitted with `omit … in` of exact
  scope.
- Publication protocol: one candidate commit over the then-current `main`
  (the Version 64 snapshot `465911cc…`), delivered as a verifiable git
  bundle; the QA1 audit with its addendum A1 and the adversarial reading with
  its errata C1 before publication, with the constructor's addendum 65-A-C1
  and errata 65-L-C1 received before the push; push of the audited commit, a
  non-draft pull request, `build-phase3` green on the pull-request head, a
  normal merge with the head SHA locked (no squash, no rebase), and
  `build-phase3` green again on `main` at the merge commit. The comment
  correction followed the same protocol in a separate pull request from the
  scientific merge.

| Step | Commit | PR | PR run (`build-phase3`) | Merge commit on `main` | `main` run |
|---|---|---|---|---|---|
| scientific integration | candidate `7beefe015f4cec81b0cb653385d5e12acacb77be` | [#60](https://github.com/consensusframework/yang-mills-mass-gap/pull/60) | [547](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/50299846716) (id 50299846716, job 155150811951; checkout of the provisional merge `9c4a8ed771a6b4061dca3ee634e02f3691f94a43`, parents `465911cc…` and `7beefe01…`, tree of the candidate) | `d947cf40140bf0917a95efa8166fb162e266ab65` (parents `465911cc…`, `7beefe01…`; tree `10d83078…`; merged 2026-12-18T13:09:59Z) | [548](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/50302043323) (id 50302043323, job 155158249589; checkout of `d947cf40…`) |
| comment correction (D-1 of the coordination) | `26cdd3c878eb31490623c9cba9f3fd0be9686c01` (single parent `d947cf40…`) | [#61](https://github.com/consensusframework/yang-mills-mass-gap/pull/61) | [549](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/50309324816) (id 50309324816, job 155183215255; checkout of the provisional merge `be29579159ef8e47a09b4ce096b688a2b5957e2d`, parents `d947cf40…` and `26cdd3c8…`, tree of the head) | `e971784bf4a530aed3578d9367e078b8dd65e409` (parents `d947cf40…`, `26cdd3c8…`; tree `ae5c9ab5…`; merged 2026-12-18T14:04:09Z) | [550](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/50311201034) (id 50311201034, job 155189627647; checkout of `e971784bf4a530aed3578d9367e078b8dd65e409`) |

Custody note: the pull-request runs are associated with the heads
`7beefe01…` and `26cdd3c8…`, but their effective checkouts were the
provisional merge commits `9c4a8ed7…` and `be295791…`, as recorded in the
job logs read by the publishing instance, which fetched those objects
through `refs/pull/60/merge` and `refs/pull/61/merge` and verified locally
that their parents are the base and the head, in that order, and their root
trees are the heads'; runs 548 and 550 compiled the definitive
merges themselves. All four runs: `Build completed successfully`; the
dependency manifest `c376bbe9…1227` recorded and verified after the
resolution and after the build, the nine dependencies checked out at the
recorded revisions, no `lake update`, the toolchain `leanprover/lean4:v4.15.0`
installed by `elan`; **140 `LatticeGauge` modules built, 140 distinct names,
0 replayed**; 0 errors; 114 warnings, all in `LatticeGauge/`, none in the five
new modules, none from dependencies, the full warning blocks identical as a
multiset to the QA1-64 baseline and to the Version 64 CI (run 546); 1,020
axiom outputs, 1,018 names, all admissible, no `sorryAx`; the certificate maps
and the warning multisets of the four runs identical to each other and to the
QA1 and constructor clean builds. The logs of runs 547 and 548 are preserved
in `docs/audits/stone65/packages/STONE65P_evidence.zip`; the logs of the
comment-correction runs are in the constructor's D-1 package, cited by the
consolidation record and not in the tree.

**The comment correction (D-1 of the coordination).** Two editorial
imprecisions of the module headers were observed after the audit (the QA1
addendum A1, D-4 and D-5; the coordination's reading L-C1): the header of
module II said that `Cover` "is not assumed anywhere in this module", while
five lemmas of the module take it as an explicit hypothesis (it is not
assumed globally — not an axiom, a section variable or an instance — and the
construction of `lam` does not use it); and the header and the docstring of
`exists_code` in module III said "a standard Borel space has a code", while
the statement takes an inhabitant `g₀ : G` (the empty type is a standard
Borel space without a code, since the decoder is total; groups provide `1`).
The audited candidate was preserved exactly through the scientific merge;
the comments were corrected afterwards by the patch proposed by the
coordination (`D1.patch`, 2,344 bytes, SHA-256 `427b2377…`), three comment
lines in two modules (`LocalMeasureExtension.lean:31`,
`LocalCoverCompactness.lean:25, 202`), in the commit `26cdd3c8…` over
`d947cf40…`, merged as `e971784bf4a530aed3578d9367e078b8dd65e409` with its own two CI runs. The source blobs
changed (`9f372ed5…` → `71525286…`, 15,356 → 15,333 bytes;
`6d62cf03…` → `7edeb905…`, 12,097 → 12,115 bytes; 303 and 247 lines before
and after; +3/−3); the statements, proofs, imports, commands and line numbers
did not; the 1,017 certificates and the 114 warning blocks are identical. The
correction is not a re-audit: the auditors examined `7beefe01…`. This D-1 is
the coordination's internal label and is distinct from the D-1 of the QA1
report, which observed that the README of the candidate still carried the
Version 64 counts (a matter for this documentary consolidation).

Toolchain at `7beefe01…`, `d947cf40…` and `e971784bf4a530aed3578d9367e078b8dd65e409`: Lean `4.15.0`, Mathlib
`v4.15.0` (pinned in `Phase3/lakefile.toml`; resolved manifest
`Phase3/lake-manifest.json`, SHA-256
`c376bbe93b56fd85fde0a790889f721c578e2a710c300de77b9de8a0c8dc1227`, Mathlib
`9837ca9d65d9de6fad1ef4381750ca688774e608`); the library has 140 modules,
47,296 Lean source lines and 2,534 top-level declaration lines by the textual
count (2,370 at Version 64 plus the 164 lines of the five modules; the modules
have 164 declarations and 135 theorems) — 2,534 is not a number of theorems.

## 6. Relation to Versions 63 and 64

Stone 63 proved a scalar limit for one pair of squares; Stone 64 proved the
limit `ω(f)` for every bounded measurable local observable and the countable
additivity of `P` on one common window, and recorded that no measure on the
configuration space was constructed. Stone 65 constructs that measure from
the Stone 64 data alone: the windows' joint laws are made of limit values
(`P = ω(1_A)`), not of a single finite volume; the Carathéodory extension
reduces existence to the covering inequality; coded compactness pays the
cover; Mathlib's uniqueness of projective limits gives uniqueness. The
earlier sentences "no measure on `Ω G` is constructed" in the Stone 64
records describe Stone 64 alone and are kept as written; Stone 65 constructs
the measure under the hypotheses stated above. Stone 64 is consumed, not
re-proved (`P_*`, `hasSum_P_iUnion`, `ω_add`, `ω_smul`, `ω_const`,
`abs_ω_le`, `ω_Tf`, `ω_fZ_corr`, `exists_box`, `isLocal_fZ`,
`ω_sign_zero`, `ω_sign_sq`); the chain 49–63 is not reopened. The predicate
`HasLatticeMassGap` is neither used nor touched by this stone.

## 7. Audits and review

Recorded, with hashes and provenance, in
[`docs/audits/stone65/`](../audits/stone65/README.md). Three kinds of
evidence with distinct scopes, plus the constructor's own report with the
addendum to its feasibility report and its errata, and the publication
report; none is specialized human mathematical review. No complementary
execution on a third platform was received for this stone, and Gemini did
not participate.

- **Construction (65-L) with the feasibility addendum 65-A-C1 and the errata
  65-L-C1** — the constructor's own report and corrections, preserved as the
  implementer's record, **not** an independent reproduction: the constructor
  executed Lean on its own bench on 2026-12-17 (the feasibility essay of gate
  65-A on the Version 64 base: seven private files, 237 explicit declarations
  — 164 of production and 73 of tests — with an integrator of 248 names; the
  promotion of the five modules with a directed build, the external controls
  T1–T10 redirected to the candidate, a probe of 248 names and the six bridges
  P1–P6 proposed by the coordination, all closing on first execution; one
  clean rebuild of the project in a fresh copy with 140 modules built,
  0 replayed, 1,017 certificates, 114 inherited warnings and 0 new). The
  addendum (65-A-C1, 2026-12-17) confirms five precisions of the coordination
  on the feasibility report (the census of 1,906 lines and of 164 + 73 + 11
  names; the names carrying `StandardBorelSpace`; the reach of the controls
  T2, T8, T9; the eight failed attempts, one by a command error; the header
  extractor and an auxiliary inventory). The errata (65-L-C1, 2026-12-18)
  confirms four points of the coordination on the construction record: the
  constructor's own reader compared the inherited certificates by global
  position (two `False` lines, preserved; the correct comparison by name,
  module, line and per-module order, with the 268 displaced positions
  counted, is given with a reproducible comparator), the label `tree=` of the
  directed-build log designates the base commit, the interrupted full build
  is only declared, the 19 occurrences of `StandardBorelSpace` are 17 of the
  core and 2 of the tests (one providing the instance), and the three-line
  comment proposal (later the D-1 of PR #61) is agreed and not part of the
  candidate. Nothing concerns the proofs.
- **65-QA1 with its addendum A1** — reproduction by execution of the
  candidate `7beefe01…` by a separate Claude instance (session model id
  `claude-fable-5-2` as the report declares; same model family as the
  constructor; prior exposure declared, not blind; dependencies from the
  cache of its earlier audits, no project artefact reused). Reconstruction
  of the commit from the bundle in an isolated repository without remote;
  single integral `lake build` 2026-12-17, 22:55–23:09 UTC, 829 s, exit 0,
  **140 modules built, 0 replayed**, 0 errors, 1,017 certificates audited by
  name and origin (177 multi-line, 19 without axioms, 7 with apostrophes, 41
  with non-ASCII characters), 0 `sorryAx`, manifest identical before and
  after; 114 inherited warning blocks identical to the QA1-64 baseline read
  from inside X, none in the five modules; the census by the README method
  (47,296 / 2,534 / 1,017). Own tests u0–u9 (136 theorem outputs, 27
  definitions, 20 anonymous examples summed per file; 159 individual
  certificates at the freeze and 4 after), with conclusions frozen before the
  second pass; by declaration of the candidate, **50 re-derived, 60 applied,
  54 read** with their types printed (`65_QA1_DECLARATION_MATRIX.tsv`).
  Highlights: an own section by filling with an arbitrary constant; the
  non-local set with `q = ⊤`, `w ≠ ⊤`, `mstar < q`; an own dependency tracer
  showing that `cover_of_code` reaches no `StandardBorelSpace`,
  `IsProjectiveLimit`, `lam`, `mstar`, `q`, `muInf`, `HasLocalLaw` or
  `exists_code`; own uniqueness by the π-system of measurable cylinders; the
  first-hit family with growing windows and the equality with the global
  measure on the left; the translated event local on `{l + v}` and not on
  `{l − v}`; the two-sided error of the step approximation redone by
  monotonicity and an own `∫ f dμ = ω f`; an optional challenge in the sign
  model (the event "some sign of a sequence is negative" is not local and has
  probability at least `1/2` under every measure with the local law, by
  monotonicity only). Four of its own executions failed on elaboration
  details and were rewritten without weakening any target (preserved).
  Verdict `PASS NO ESCOPO` on every axis and globally, 0 defects, three
  documentary observations (D-1 the README counts of the candidate, for this
  consolidation; D-2 the two `False` lines of the constructor's reader and the
  missing generator of a derived file; D-3 the `tree=` label), three limits
  of the model (L-1 to L-3, as in §4 above) and limitations of the audit
  (A-1 to A-7: 54 declarations only read; the detection test rejects a
  correlated law with the right marginals but no test separates the true law
  from the product at `β > 0`; `StandardBorelSpace` instantiated only for the
  two-sign group; signature not authenticated; a 2-CPU bench with a
  dependency cache; the constructor's interrupted execution not verifiable;
  four own certificates printed after the freeze). The addendum A1
  (2026-12-18, 11:57–12:10 UTC) keeps the verdict, executes two controls
  proposed by the coordination on the artificial law `muCorr` (one uniform
  sign copied to every link: right one-link marginals, probability `1/2` of
  two positive signs against `1/4` under the product of the marginals; a
  control, not the law of the candidate) and the conditional
  `A1_preserves_rectangle` (if the prescribed local weights do not factor on a
  rectangle, neither does the joint window law; not instantiated for
  `β > 0`), after one failed attempt repaired in two lines of elaboration
  (the targets untouched; the `sorryAx` of the failed log are not proofs);
  records the two header imprecisions of C (D-4, D-5, later corrected by PR
  #61); and corrects five formulations of its own report (among them: the
  38 original outputs are an exact prefix of the new log only after removing
  the final `exit=0` marker of the old log; the tracer's first version
  followed only project constants, and the complete closure of
  `cover_of_code` — 34,549 constants, 1,494 of the project — contains `ω`,
  `P` and `limUnder` and none of the global constants sought; the Borel
  hypothesis enters the standard route only to produce the code). The
  addendum did not repeat the rebuild.
- **65-K-ADV with its errata C1** — adversarial review by **Kimi (K-ADV)**, a
  different model family, by reading and mathematical analysis of the five
  modules in full (1,600 lines) and of the interfaces consumed, with own
  custody checks (the base pack and the bundle reconstructed offline, the
  six trees recomputed, the diff byte-identical, `fsck` clean; the base X
  recomposed from archived commit bytes and compared by blobs with the Stone
  64 commit it had audited) **without any Lean execution**; prior exposure
  declared, not blind; time stamps in UTC+8 as declared (the errata corrects
  the date of the review to 2026-12-18 UTC+8, that is 2026-12-17 23:11 UTC).
  Seven axes (the data of the windows and their joint law; where mass could
  disappear; the binary code as the central attack; uniqueness of what;
  windows that escape; translations; the integral representation) and an
  optional challenge (a partition of `Ω ℤ` by the integer value of one link:
  a countable cover by local events with no finite subcover, which hits the
  hasty argument — compactifying the wrong space — and not the real proof,
  which extracts the subcover from the enlarged open cylinders of the compact
  code space); no defect; four observations without impact (compilation
  confidence by reading only; the base X is the snapshot and not the Stone 64
  commit audited; without a code and without a standard Borel instance only
  the criterion remains; the header of module IV on one-link laws). Verdict
  `PASS NO ESCOPO`. One errata (C1, same instance, prompted by the
  coordination's tape) accepts six corrections of the **report** and keeps
  the verdict: `fill` is a right inverse of `proj` and `r` a left inverse of
  `b`; `Cover` is not a global premise but five lemmas take it, and no
  effective loss of mass was exhibited; each weight may be zero while the
  slack is positive, overlapping covers are allowed, and a concrete code of
  proper image is completed; the challenge's instance is `Multiplicative ℤ`,
  its events are clopen in the product of discrete topologies and the space
  is not compact, and the partition sums exactly to `1` with no slack; `muInf`
  is a definition and not an existence theorem, the hypotheses are not
  interchangeable, preservation of the law differs from equality of measures;
  external numbers are not formalized ones, and `integral_ind` holds for any
  measure. The hashes of the review and of the errata were measured by the
  coordination on reception.
- **65-P** — the publication report of the constructing/publishing instance
  (a custody record, not an audit), with the operational package of the two
  CI logs, the Git reconstruction, the GitHub state and rules read through
  the API (the ruleset `22341147` of `main`: pull request required, merge
  method only, thread resolution required, the check `build-phase3` required
  with the strict policy; the branch-protection endpoint answered 403 for the
  session's credential, a limitation recorded and not circumvented), the
  coordination's readers with their outputs (PASS on the Version 64 CI log
  of run 546, on the two clean builds before the push and on the two CI
  logs; 1,020 outputs, 1,018 names, 114 blocks on each CI log; the two
  certificate maps and warning multisets byte-identical). The Release
  `zenodo-v64` was published (2026-12-17T11:48:24Z) before the construction
  began and is the base of this stone.
- **GPT Astra / Can** — scientific architecture and review: the tapes 65-A
  (feasibility: the question, the Daniell–Kolmogorov-type route with
  Carathéodory, regularity and compactness, the prototype `C1_Cantor.lean`
  and the API probe), 65-L with 65-A-C1 (construction), 65-L-C1 (precisions),
  65-P (integration), the D-1 correction and this consolidation; the Lean
  bridges P1–P6 proposed to the constructor and the controls `muCorr` and
  `A1_preserves_rectangle` proposed to the auditor; the readers, reference
  files and validation scripts used by the publication, the correction and
  the consolidation; the observations that prompted the reviewer's errata and
  the constructor's addendum and errata; the three-line comment patch; no
  Lean build of its own.

## 8. Version records

For Version 64 the two publication statuses have different sources and are
kept apart: the **GitHub** state was read through the GitHub API by the
publishing and consolidating sessions; the **Zenodo** state is recorded as
stated in the body of the GitHub Release and as informed by the coordinator,
the sessions not having consulted Zenodo. The Version 64 DOI is recorded as
**reserved**, not as a published deposit.

| Step | Record |
|---|---|
| Version 61 (the most recent Zenodo record recorded as published) | commit `ecc2e892f86ee37575785ac92c654ff510534381` (merge of PR #49), tag `zenodo-v61`, GitHub Release published on 2026-12-01 (`published_at` 2026-12-01T12:16:08Z, four assets), Zenodo version DOI [10.5281/zenodo.24659882](https://doi.org/10.5281/zenodo.24659882) published as informed by the coordinator and stated in the Release body (see `docs/stone62/RESULTS.md` §8). The deposit contains Stones 52–61 |
| Version 62 | commit `57893cf2d46ef7b8c58b569c0cdc87171638f3fa` (merge of PR #52), tag `zenodo-v62`, GitHub Release published by the coordinator on 2026-12-15 (`published_at` 2026-12-15T12:59:04Z, four assets), Zenodo version DOI [10.5281/zenodo.25234588](https://doi.org/10.5281/zenodo.25234588) **reserved** as informed by the coordinator and stated in the Release body, not confirmed as published by the documentary sessions (see `docs/stone63/RESULTS.md` §8). The snapshot contains Stones 52–62 |
| Version 63 | commit `509d79a3b75317bcdf9a197994815d8401d08571` (merge of PR #55), tag `zenodo-v63`, GitHub Release published by the coordinator on 2026-12-16 (`published_at` 2026-12-16T20:17:27Z, four assets), Zenodo version DOI [10.5281/zenodo.25293498](https://doi.org/10.5281/zenodo.25293498) cited in the Release and recorded as **reserved** as informed by the coordinator (see `docs/stone64/RESULTS.md` §8). The snapshot contains Stones 52–63 |
| Version 64 (the most recent GitHub Release) | commit `465911cca8bee600cb3a301a08a70068d2f22e0a` (merge of PR #59, the editorial correction after the consolidation of Stone 64 at `6d8d3e74…`, PR #58; Stone 64 itself integrated at `57fb4260…`, PR #56, and corrected in one docstring at `0bc42ed7…`, PR #57), tag **`zenodo-v64`** (simple tag → `465911cc…`), **GitHub Release** [`zenodo-v64`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v64) published by the coordinator on 2026-12-17 (`draft = false`, `published_at` 2026-12-17T11:48:24Z; read through the GitHub API by the Stone 65 construction, publication and consolidation sessions) with four assets (`yang-mills-mass-gap-zenodo-v64.zip`, 4,038,246 bytes, digest `sha256:18047fc7…36e4`; `RELEASE_NOTES_PEDRA64.md`, 29,542 bytes, `1b067e87…fe63`; `MANIFEST_v64.txt`, 55,776 bytes, `35838b74…04a4`; `SHA256SUMS.txt`, 275 bytes, `710a2e8e…0de9`; sizes and digests as reported by the API, equal to those of the packaging delivery 64-RELEASE-PREP); **Zenodo** version DOI [10.5281/zenodo.25322874](https://doi.org/10.5281/zenodo.25322874) (concept DOI 10.5281/zenodo.17397622) cited in the Release and recorded as **reserved**, as informed by the coordinator — its publication on Zenodo was not confirmed by the materials of this consolidation and is not inferred from the Release. The snapshot contains Stones 52–64 and the committed dependency manifest, and not Stone 65 |
| Stone 65 | **integrated** on `main` at `d947cf40…` (2026-12-18, PR #60, from the audited candidate `7beefe01…`), audited (QA1 2026-12-17 with its addendum A1 of 2026-12-18), reviewed (Kimi, 2026-12-17/18 in its declared UTC+8, by reading, with its errata C1) and CI-verified (runs 547 and 548); three comment lines corrected at `e971784bf4a530aed3578d9367e078b8dd65e409` (PR #61, runs 549 and 550); **at consolidation on 2026-12-18: no tag or Release, no deposit or version DOI reported** (no `zenodo-v65` tag or Release exists at consolidation time, as read through the GitHub API; no Version 65 DOI has been communicated); Version 64 is the most recent GitHub Release and Version 61 the most recent Zenodo record recorded as published. Stone 65 is cited by its commits. A future Version 65, if deposited, will be packaged from the definitive documentary merge in a step of its own |
| Version 65 (added 2026-12-19, after the consolidation above) | commit `eb0a3d86b65997e0971ceb4255003e9e7c29ba49` (merge of PR #63, the editorial correction after the consolidation of this stone at `5f488d0b…`, PR #62), tag **`zenodo-v65`** (simple tag → `eb0a3d86…`), **GitHub Release** [`zenodo-v65`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v65) published by the coordinator on 2026-12-18 (`draft = false`, `published_at` 2026-12-18T20:26:43Z; read through the GitHub API by the Stone 66 construction, publication and consolidation sessions) with four assets (`yang-mills-mass-gap-zenodo-v65.zip`, 4,600,806 bytes, digest `sha256:0ae2cd1b…997d`; `RELEASE_NOTES_PEDRA65.md`, 31,102 bytes, `f52cb845…2c27`, in the final editorial revision by the coordinator; the reserved DOI was already present in the preliminary notes; `MANIFEST_v65.txt`, 59,432 bytes, `9a0f0796…e9a4`; `SHA256SUMS.txt`, 275 bytes, `11359b9c…5c9d`, updated with the notes); **Zenodo** version DOI [10.5281/zenodo.25392041](https://doi.org/10.5281/zenodo.25392041) (concept DOI 10.5281/zenodo.17397622) cited in the release notes asset and recorded as **reserved**, as informed by the coordinator on 2026-12-18 — not confirmed as published. The snapshot contains Stones 52–65 and not Stone 66, integrated later at `04dd3f2b…` (PR #64) and corrected at `2366e4dd…` (PR #65); see [`docs/stone66/RESULTS.md`](../stone66/RESULTS.md) §8 |
