# Stone 67 — the memory of the boundary: a layered influence estimate, block comparison under arbitrary exteriors, the pinball, uniqueness of the DLR probability and the spatial covariance bound

> **Continuity note (2026-12-27, Stone 68 consolidation).** This document is
> kept as written at the Stone 67 consolidation (2026-12-21) and its editorial
> correction (2026-12-22); only this note and the two rows at the end of §8
> were added. Since 2026-12-22 Stone 67 is part of **Version 67**: tag
> `zenodo-v67` → commit `cd862831c98d5bbab8413d2bd6f0c389a2825700` (the editorial
> correction after this consolidation, PR #71), GitHub Release published by
> the coordinator on 2026-12-22 with four assets, Zenodo version DOI
> [10.5281/zenodo.25505697](https://doi.org/10.5281/zenodo.25505697)
> recorded as published as informed by the coordination. Stone 68 (time
> reflection, the reflected form and the optimal plane prediction) was
> integrated later at `690adf64a0d13fe1e3c4dbe99e1f7dabcac5d82f` and is documented in
> [`docs/stone68/RESULTS.md`](../stone68/RESULTS.md); it is not part of
> Version 67. Statements in the body such as "no v67 tag or GitHub Release"
> describe the state at the time of writing.

Integrated state of `main` at commit
[`10ae205c63a4fb478fbaeebe6bf9104fabd2b5b3`](https://github.com/consensusframework/yang-mills-mass-gap/commit/10ae205c63a4fb478fbaeebe6bf9104fabd2b5b3)
(merge of [PR #68](https://github.com/consensusframework/yang-mills-mass-gap/pull/68);
parents `d0a907e83905381a95f6d43c9916cc1ea24b8d6d` (the Version 66 snapshot,
tag `zenodo-v66`) and the audited candidate
`b30f4bce1e16bf94736ee27aa0087c5a0901e72a`; root tree
`fda7be630cdde4897bf193cc8c5284f27995ea00`, `Phase3/` tree
`4644599637d30c89fd256721822b1c36d848f292`, `Phase3/LatticeGauge/` tree
`2bb69f71d3e51ebcc1ab5fc6aabf05469bc92354`), followed by the editorial
correction of 45 comment lines in the six new modules
[`a0500892039a633e315d1518ed8868e3dfb5452e`](https://github.com/consensusframework/yang-mills-mass-gap/commit/a0500892039a633e315d1518ed8868e3dfb5452e)
(merge of [PR #69](https://github.com/consensusframework/yang-mills-mass-gap/pull/69);
parents `10ae205c…` and `0b170e2b1fd0f475059ce076810ec5f334a45618`; root tree
`fb83d5de83373b68f1f4d0522e3d42bb0dc20651`, `Phase3/` tree
`60b0748ff2a83cd5d060cc8ae5a96a4e91ce82d5`, `Phase3/LatticeGauge/` tree
`d59c9c9ec6f0ac27f223a567508103b8f27d559c`). Four states are to be kept
apart: the **candidate** `b30f4bce…` (the audited commit, single parent
`d0a907e8…`, whose root tree is the scientific merge's), the **scientific
integration** `10ae205c…` (the merge of PR #68, same tree as the candidate),
the **comment correction** `a0500892…` (the merge of PR #69: a new tree that
differs from the candidate's only in comments of the six new modules, with
its own CI; the statements, proofs, types, certificate commands and line
numbers untouched; **not** a new revision by the auditors, who examined
`b30f4bce…`), and the **documentary consolidation** (this document and the
audit records, merged after it). At consolidation time (2026-12-21) Stone
67 was integrated on `main`, audited, reviewed and CI-verified, but not part
of any release and without a deposit of its own: the most recent GitHub
Release is **Version 66** (commit `d0a907e83905381a95f6d43c9916cc1ea24b8d6d`,
tag `zenodo-v66`, GitHub Release published by the coordinator on 2026-12-20,
read through the GitHub API; the Zenodo version DOI
[10.5281/zenodo.25428698](https://doi.org/10.5281/zenodo.25428698) is cited
in the Release notes asset as reserved at packaging time and is recorded
here as **published**, as informed by the coordination, which checked the
public record (date displayed by Zenodo: 2026-12-19); the consolidating
session did not consult Zenodo; concept DOI 10.5281/zenodo.17397622 of all
versions; see §8 for the source of each status). Stone 67 is later than the
Version 66 snapshot and is not in it; it is cited by its commits. At
consolidation there was no Version 67 tag or GitHub Release. The materials
for that step supplied no version DOI.

The audits and the review examined the candidate `b30f4bce…`: the QA1
reproduction by execution with its addendum A1, and the adversarial review
by Kimi (K-ADV) by reading with its errata C1 and C2. Their verdicts
(`PASS NO ESCOPO`) are preserved in
[`docs/audits/stone67/`](../audits/stone67/README.md) together with the
constructor's construction report, its addendum to the feasibility report
and its errata, and the publication report with its operational package.

## 1. The statements

### The question and the picture

Fix three links `i`, `j`, `k` of `ℤ⁴`: `i` and `j` share a plaquette, `j` and
`k` share a plaquette, but `k` does not belong to the star of `i` (the links
of the six plaquettes through `i`). In the two-sign model of Stone 66,
changing only `k` does not alter the law of `i` when `i` alone is redrawn:
the single-link law reads only the star. Redraw `i` and `j` **together** and
the change at `k` becomes detectable at `i`. How much of a perturbation
outside can reach the centre? Stone 67 answers in terms of the number of
layers of links connected through plaquettes: the two-link block responds
strictly for positive `β` in the regime, and in general the response of a
local test is bounded by a ceiling that shrinks with the number of layers
between the test and the perturbation. The difference need not be strict in
general; the pinball example is where it is.

Stone 64 gave the local limit of the finite-volume means; Stone 65 built the
probability on the product σ-algebra of the configurations of `ℤ⁴`, unique
for the prescribed local laws; Stone 66 proved that it obeys the Wilson rule
on every finite injective block (the identity of Dobrushin, Lanford and
Ruelle). Stone 67 compares any two probabilities that obey the same
specification, without prescribing their local laws: since the number of
layers can be increased without bound, the difference of their local means
is zero, the local events determine the whole measure, and there is at most
one DLR probability. Existence comes only afterwards, from Stones 65 and 66
under their hypotheses. The same layered estimate, applied to the block
kernel against a measure with the Stone 65 local laws, gives a covariance
bound for two local observables with separated supports.

### Setting, exactly as elaborated

Namespace `LatticeGauge.LocalLimit.Ext.W66.S67` (the pinball in the
sub-namespace `Flip`), six modules on top of the Stone 66 API
(`LatticeGauge.WilsonDLRSpec`, `WilsonSignResponse`). Lattice of links of
`ℤ⁴` at fixed spacing. `Regime β χ`: `0 ≤ β ≤ 1/40000`, `χ` real-valued and
measurable, `|χ| ≤ 1`. The structural instances — `G` a group with
`[MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]`, `μm : Measure G`
with `[SigmaFinite μm] [IsProbabilityMeasure μm]` — are separate hypotheses
and vary from lemma to lemma; no Haar measure, compactness, symmetry or
commutativity is assumed. Local tests are `IsLocal f s C` (`f` is measurable,
`0 ≤ C`, `|f| ≤ C`, and `f` depends only on the links of `s`); the factor-`1` statements take `0 ≤ f ≤
C`, the signed ones `|f| ≤ C`.

- Parameters (module I, `WilsonCommonShare`): `α β = exp (−12 β)`, `δ β = 1
  − α β` (`δ ≤ 12 β`), `q β = 18 · δ β` (`q ≤ 216 β`; in the regime `q ≤ q₀ =
  27/5000 < 1`, `q_le_q₀`, `q_lt_one`; `q 0 = 0`). The upper bound on `β`
  enters only through `q_le_q₀`/`q_lt_one` and through `Regime` in the Stone
  66 lemmas.
- The common share (I): `R μm β χ i f U = K μm β χ i f U − α β · P μm (one i)
  f U`, the remainder of the single-link law after its boundary-blind share
  `α · P i f` is removed (`K_eq_αP_add_R`); for `0 ≤ f ≤ C` measurable, `0 ≤
  R i f ≤ δ C` (`R_nonneg`, `R_le`), `|R i f| ≤ δ C` for `|f| ≤ C`
  (`abs_R_le`), `R i c = δ c` on constants, `R = 0` at `β = 0`.
- Neighbours and influence (I): `N i = (star i).erase i` (`= Pato.nbr i`),
  `(N i).card ≤ 18` (`card_N_le`); `cylD i D = {W | W i ∈ D}`; `π μm β χ i D U
  = K μm β χ i (ind (cylD i D)) U`, the probability that the kernel `ker (one
  i) U` gives to the cylinder (`π_eq_ker`); `c β i j = if j ∈ N i then δ β
  else 0`.
- Layers (module II, `WilsonLayerEstimate`): `grow s = s ∪ s.biUnion N`;
  `inside 0 s = ∅`, `inside (n+1) s = s ∪ inside n (grow s)`; `halo 0 s = s`,
  `halo (n+1) s = halo n (grow s)`; `inside (r+1) s = halo r s`
  (`inside_succ_eq_halo`), so `inside 1 s = s`, `inside 2 s = grow s`, `inside
  2 {i} = star i`.
- Functionals (II): `Lin Φ` — `Φ c = c`, `0 ≤ Φ f` for nonnegative bounded
  measurable `f`, additivity on bounded measurable tests, `Φ (a · f) = a · Φ
  f` for every `f` (each field with its own domain; integration against a
  probability is a `Lin`, `Lin.of_measure`). `Fixed μm β χ Φ A`: a `Lin` with
  `Φ (K i f) = Φ f` for every `i ∈ A` and every nonnegative local `f`. `Pair
  μm β χ Φ Ψ A`: two `Lin` such that for every `i ∈ A` and every nonnegative
  local `f`, either both are fixed by `K i` on `f`, or there is a value `g :
  G` (which may depend on `i` and on `f`) with both fixed by freezing `i` to
  `g` on `f`. `Cap Φ Ψ t b`: `|Φ f − Ψ f| ≤ b · C` for every `0 ≤ f ≤ C` local
  in `t`.
- Blocks (module III, `WilsonBlockComparison`): `blockOf t : t → ZLink` the
  inclusion of a finset (injective, `blockOf_injective`, `range_blockOf`);
  `directed e e' U V = (range e ∩ range e') ∪ {i | i ∉ range e ∧ i ∉ range e'
  ∧ U i = V i}`; `InBoxZ d l` the origin of `l` in the box `[−d, d]⁴`.
- The pinball (module IV, `WilsonPinball`, namespace `Flip`): the sign model
  of Stone 66 (`G = ℤˣ`, `μm = signLaw`, `χ = signChar`), `i = two 0`, `j =
  two 1` (the two perpendicular links at the origin), `k₀ = (e 2, 1)`;
  `Up` the all-`+` background, `Vm = Up` with `k₀` flipped, `Uj = Up` with `j`
  flipped; the event `Aev (two 0) = {W | W i = 1}`; `a = pK β 12`, `b = pK β
  8`, `c = pK β 4` with `pK β d = 1/(1 + exp (−β d))`.
- Uniqueness (module V, `WilsonDLRUniqueness`): `FixedOne μm β χ μ` —
  `IsProbabilityMeasure μ` and `∫ K i f dμ = ∫ f dμ` for every link `i` and
  every nonnegative local test `f`; `DLR μm β χ μ` — `IsProbabilityMeasure μ`
  and, for every finite injective block `e : ι → ZLink` with `ι : Type`,
  every `E` measurable for the exterior σ-algebra `extσ e` and every
  measurable `B`, `μ (E ∩ B) = ∫⁻ U in E, ker μm β χ e U B ∂μ` (`E` is not
  required to have positive mass). `DLR.of_hasLocalLaw` is the Stone 66
  theorem `measure_inter_eq_lintegral_ker`.
- Covariance (module VI, `WilsonSpatialCovariance`): no new definition; the
  hypothesis `HasLocalLaw μm β χ μ` of Stone 65 (the measure gives every
  local event the Stone 64 weight) supplies the probability property, the
  single-link invariance and the exterior-factor identity of Stone 66.

### The sixteen principal results (51–66 of the README)

51. **Influence of one link on the redrawn value** (`abs_π_sub_le_c`, I).
    Under `Regime β χ`, for a measurable `D ⊆ G` and exteriors `U`, `V` that
    agree off `j`: `|π μm β χ i D U − π μm β χ i D V| ≤ c β i j`, that is, `δ`
    if `j ∈ N i` and `0` otherwise. It bounds the response of the law of the
    **new value at `i`** to a change of one other link; it is not a distance
    between the laws of the whole configuration (the exterior copied by the
    kernel distinguishes two exteriors with gap `1`, `ker_whole_config_gap`,
    for `k ≠ i`, `U k ≠ V k` and a measurable singleton `{U k}`). Companion: `|π i D U −
    π i D V| ≤ δ` for any two exteriors, without a factor `2`
    (`abs_π_sub_le`).
52. **Row sums of the influence coefficients** (`sum_c_le`, I). For `0 ≤ β`
    and every finite `T`, `∑ j ∈ T, c β i j ≤ q β`. Only `0 ≤ β` is used. The
    coefficient is a majorant: the proof uses `(N i).card ≤ 18` and does not
    claim equality in general. The external tests `T1_two_card` and
    `T1_dir3_card` attain 18 for two specific links.
53. **The layered estimate** (`gap_le_of_nonneg`, II). Under `Regime β χ`,
    for `Pair μm β χ Φ Ψ A`, `inside r s ⊆ A`, `f` local in `s` with `0 ≤ f ≤
    C`: `|Φ f − Ψ f| ≤ C · |s| · q β ^ r`. In the freezing alternative of
    `Pair.step` the same `g` serves both functionals; the alternative and the
    value may depend on the test. Companions: `|s| · q^r` for indicators
    (`gap_le_ind`), `2 C |s| q^r` for `|f| ≤ C` (`gap_le_of_abs`), equality at
    `β = 0` with one active layer (`gap_eq_zero_beta_zero`, `1 ≤ r`); `q⁰ =
    1`, so `r = 0` gives only the trivial bound.
54. **Absorption of a link into its block** (`KΛ_K_mem`, III). Under
    `Regime β χ`, for a finite injective `e : ι → ZLink`, every `x : ι`, every
    measurable `f` with `|f| ≤ C` and every `U`: `KΛ μm β χ e (K μm β χ (e x)
    f) U = KΛ μm β χ e f U`. As operators, `K (e x) f` is formed first; as a
    draw of configurations, the block is drawn first and the link redrawn
    afterwards. The order is not to be inverted in the statement (the other
    composition also equals the block, for the trivial reason that the block
    draw overwrites the link — a fact outside the tree).
55. **Two blocks, two exteriors, nonnegative tests** (`gap_KΛ_of_nonneg`,
    III). Under `Regime β χ`, for injective `e`, `e'` with `inside r s ⊆ range
    e ∩ range e'`, any `U`, `V` and `0 ≤ f ≤ C` local in `s`: `|KΛ e f U − KΛ
    e' f V| ≤ C · |s| · q β ^ r`. No agreement between `U` and `V`, no average
    over the boundary, no volume factor.
56. **Two blocks, two exteriors, signed tests** (`gap_KΛ_of_abs`, III). Same
    geometry, `|f| ≤ C` local in `s`: `|KΛ e f U − KΛ e' f V| ≤ 2 C · |s| · q
    β ^ r`.
57. **The directed version for events** (`gap_directed_ind`, III). Under
    `Regime β χ`, for injective `e`, `e'`, exteriors `U`, `V` and a local
    event `B` on `s` with `inside r s ⊆ directed e e' U V`: `|KΛ e (ind B) U −
    KΛ e' (ind B) V| ≤ |s| · q β ^ r`. A link outside **both** blocks on which
    `U` and `V` agree counts as active; a link of only one block does not,
    even when the exteriors agree there (the naive extension fails, as the
    reviewer's completed counterexample shows).
58. **The pinball at `β = 0`** (`Flip.second_hit_zero`, IV). In the sign
    model with `β = 0`, `KΛ signLaw 0 signChar two (ind (Aev (two 0))) Vm =
    KΛ … Up`: the two block probabilities of `i = +1` coincide. The common
    value `1/2` is not part of this statement (it is obtained separately
    from `pK_beta_zero` in the external bridge P8).
59. **The pinball in the regime** (`Flip.second_hit_window`, IV). For `0 <
    β ≤ 1/40000`, with `p = KΛ two (ind (Aev (two 0))) Up` and `p' = KΛ two
    (ind (Aev (two 0))) Vm` (the joint draw of the block `{i, j}`): `0 < p −
    p' ≤ q β ^ 2 ≤ (27/5000)^2`. The strict inequality comes from the four
    marginal identities read off the real block law by absorption (`p_eq`,
    `v_eq`, `p'_eq`, `v'_eq`; `p = b + (a − b) v`, `v = b + (a − b) p`, `p' =
    b + (a − b) v'`, `v' = c + (b − c) p'`) and `marginals_lt`; the ceiling is
    the directed version with `r = 2`, since `Up` and `Vm` differ only at `k₀
    ∉ star i = inside 2 {i}` (`gap_le_q_sq`); the two-exterior version alone
    gives only `r = 1` (`star i ⊄ range two`, `star_i_not_subset_two`,
    `gap_le_q_D2`). One hit, for contrast: `K i (ind A) Vm = K i (ind A) Up`
    for `0 ≤ β ≤ 1/40000` (`K_i_Vm_eq_Up`, as stated), while flipping `j` lowers the field of
    `i` from `12` to `8` and `K i (ind A) Uj < K i (ind A) Up` for every `β >
    0` (`first_hit_strict`, no upper bound on `β`), equal at `β = 0`.
60. **Uniqueness among fixed probabilities** (`FixedOne.unique`, V). Under
    `Regime β χ`, two probabilities `μ`, `ν` with `FixedOne μm β χ` coincide
    as measures: `μ = ν`. Route: `Pair.of_fixed` with the universal active
    region at every depth `r`, the layered estimate, `q^r → 0` from `q < 1`
    (`FixedOne.integral_eq`), equality on local events, then the π-system of
    local events generating the product σ-algebra (`generateFrom_loc` of
    Stone 65, `Loc.inter`). The probability condition is internal to
    `FixedOne` and is used (`Lin.of_measure`, `μ univ = ν univ`).
61. **Uniqueness among DLR probabilities** (`DLR.unique`, V). Under `Regime
    β χ`, two probabilities with `DLR μm β χ` coincide. Route: `E = univ` gives
    `μ.bind (ker e) = μ` (`DLR.bind_eq`), hence `∫ KΛ e f dμ = ∫ f dμ` for
    nonnegative bounded measurable `f` (`DLR.integral_KΛ`), hence `FixedOne`
    through the unit block (`DLR.fixedOne`), then Result 60. **Neither
    probability enters with `HasLocalLaw`, a witness measure, a `Code` or
    `StandardBorelSpace`**; the dependency closure of Results 60 and 61 over
    the whole project reaches none of them (the auditor's trace).
62. **Existence and uniqueness, Borel route**
    (`existsUnique_DLR_of_standardBorel`, V). With `[StandardBorelSpace G]`
    and `Regime β χ`: `∃! μ : Measure (Ω G), DLR μm β χ μ`, the witness being
    `muInf` of Stone 65 with the DLR identities of Stone 66.
63. **Existence and uniqueness, code route** (`existsUnique_DLR_of_code`,
    V). With an explicit `code : Code G` and `Regime β χ`: `∃! μ, DLR μm β χ
    μ`, the witness being `lam`. The two routes are sufficient conditions for
    existence, not a proved necessity and not two independent constructions
    of the uniqueness. Corollaries under `[StandardBorelSpace G]`: every DLR
    probability and every fixed probability has the Stone 65 local laws
    (`DLR.hasLocalLaw`, `FixedOne.hasLocalLaw`).
64. **Block kernel against the infinite-volume law** (`KΛ_sub_integral_le_of_abs`,
    VI). Under `Regime β χ`, for `μ` with `HasLocalLaw μm β χ μ`, an injective
    `e` covering `inside r s`, any exterior `U` and `|f| ≤ C` local in `s`:
    `|KΛ e f U − ∫ f dμ| ≤ 2 C · |s| · q β ^ r` (factor `C` for `0 ≤ f ≤ C`,
    `KΛ_sub_integral_le_of_nonneg`). Uses `fixed_KΛ` and `fixed_hasLocalLaw`
    (integration against `μ` is `Fixed` on every link).
65. **The spatial covariance bound** (`cov_le_of_abs`, VI). Under `Regime β
    χ`, for `μ` with `HasLocalLaw μm β χ μ`, `|f| ≤ C` local in `s`, `|g| ≤ D`
    local in `t`, and `t` disjoint from `inside r s`: `|∫ f g dμ − (∫ f dμ)(∫ g
    dμ)| ≤ 2 C D · |s| · q β ^ r`; with factor `C D |s| q^r` when `0 ≤ f ≤ C`
    (`cov_le_of_nonneg`). No factor `|t|`; the exterior support may be of any
    finite size. The common core `cov_core` pulls `g` out of the block draw
    of `blockOf (inside r s)` with the Stone 66 theorem
    `integral_mul_eq_integral_mul_KΛ`.
66. **The covariance bound for events** (`cov_ind_le`, VI). Same hypotheses,
    for local events `A` on `s` and `B` on `t`: `|(μ (A ∩ B)).toReal − (μ
    A).toReal · (μ B).toReal| ≤ |s| · q β ^ r`. The probability property of `μ`
    is used again.

Three uses of `HasLocalLaw` appear in Results 64–66 and in the auxiliary
`fixed_hasLocalLaw` of module III: the probability property, the
single-link invariance (for the comparison of the kernel with `μ`) and the
exterior-factor identity of Stone 66 (in `cov_core`). The uniqueness
results 60–61 do not rest on it; the existence results 62–63 obtain it for
their witnesses from Stones 65–66.

### Hypotheses, exactly as elaborated

| Hypothesis | Where it enters | Where it does not |
|---|---|---|
| `[Group G]` and the measurable structure (`[MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]`) | the Wilson operators `K`, `KΛ`, `ker` (Results 51, 53–57, 60–66); the sign model fixes `G = ℤˣ` | Result 52; the combinatorics of layers and boxes (`grow`, `inside`, `halo`, `star_near`, `inBox_halo`), the budget lemma, `Lin`, `Cap` |
| `μm : Measure G`, `[SigmaFinite μm]`, `[IsProbabilityMeasure μm]` | Results 51, 53–57 and 60–66 (the sign model fixes `signLaw`) | the combinatorial lemmas; `sum_c_le` (52) takes only `β` |
| `Regime β χ` | Results 51, 53–57, 60–66; the uniqueness argument uses `q < 1` to pass to the limit, and Results 62–63 reuse uniqueness | Result 52 (only `0 ≤ β`); Result 58 (`β = 0`); Result 59 takes `0 < β` and `β ≤ 1/40000` directly; `first_hit_strict` takes only `0 < β` |
| `HasLocalLaw μm β χ μ` | Results 64, 65, 66 and the auxiliary `fixed_hasLocalLaw`; the corollaries `DLR.hasLocalLaw`, `FixedOne.hasLocalLaw` have it as conclusion | Results 51–61 (neither probability of 60–61 has it); Results 62–63 assume no candidate measure on configurations and obtain the local laws of their witnesses inside the proof from Stones 65–66 |
| injectivity of the block | Results 54, 55, 56, 57, 64 (and the blocks quantified in `DLR`) | Results 51–53, 58–61, 65–66 (whose proofs use `blockOf`, injective by construction) |
| `[StandardBorelSpace G]` / `Code G` | Standard Borel: Result 62 and the two corollaries; explicit code: Result 63 | Results 51–61 and 64–66 |
| the sign model (`ℤˣ`, `signLaw`, `signChar`) | module IV only (Results 58, 59) | modules I–III, V, VI |
| measurability of `D`, locality and bounds of the tests | 51 (`MeasurableSet D`); 53, 55–56, 64–65 (bounded local tests, nonnegative where stated); 57 and 66 (`IsLocalEvent`); 54 (`Measurable f`, `|f| ≤ C`) | 52, 58–63 |
| the separation `t ∩ inside r s = ∅` | 65, 66 (not decorative: with `r = 1`, `t = s = {i}` and `β = 0` the bound can fail, the auditor's negative) | 51–64 |

## 2. The route, as formalized

1. **The common share (I).** `bW = exp (−β · Hloc) ∈ [α, 1]` in the regime
   and `Z ≤ 1`, hence `α · P i f ≤ K i f` for measurable `0 ≤ f ≤ C` (`α_P_le_K`) and `0 ≤ R i
   f ≤ δ C`; `P i f` is local on `s.erase i`, `R i f` on `s.erase i ∪ N i`
   (`isLocal_P_erase`, `isLocal_R`), both lifting to `t` and `t ∪ N i` when `s
   ⊆ insert i t`. The degree bound `(N i).card ≤ 18` from six faces with at
   most three other links each. Part II: `π = α · (μm D).toReal + R`
   (`P_ind_cylD`, `π_eq_add_R`); agreement on `N i` gives equality
   (`π_congr_N`); the bound `δ` by `R_nonneg` and `R_le` on each remainder;
   the coefficients `c` and their row sums; the negative control on the copied
   exterior.
2. **Layers (II).** `Cap t |t|` for any two `Lin` (`cap_base`); the
   single-link step `Cap t u → Cap (t ∪ N i) v → Cap (insert i t) (α u + δ
   v)` for `i ∈ A`, paid with `K i f = α P i f + R i f` on tests and the two
   alternatives of `Pair.step` (`cap_step`; `i ∈ t` allowed, `Function.update`
   handling the frozen link); the budget inequality `(1 − δ) z (q a + b) + δ z (q
   a + b + 18) ≤ z (q (a + 1) + b)` when `18 δ ≤ q` and `0 ≤ z` (`budget`); the double
   induction `Cap (a ∪ b) (qⁿ (q |a| + |b|))` for `a ⊆ s`, `b ⊆ grow s`
   (`cap_layers`), the cardinality of unions paying a repeated neighbour
   twice and never requiring disjointness; `inside (r+1) s = halo r s`.
3. **Blocks (III).** The absorption `KΛ e (K (e x) f) = KΛ e f` by the Stone
   66 consistency `KΛ_KΛ_of_subset` with the unit block reindexed into `e`
   (`KΛ_K_mem`); `f ↦ KΛ e f U` is `Fixed` on `range e` (`fixed_KΛ`), as is
   integration against `ker e U` (`fixed_ker`) and against a measure with the
   local laws, on every link (`fixed_hasLocalLaw`); the operator algebra of
   `KΛ` (`KΛ_add`, `KΛ_smul`, `KΛ_const`, `KΛ_le`, `KΛ_congr_fun`, `KΛ_frozen`
   — a link outside the block is frozen at its exterior value); two block
   functionals form a `Pair` on `range e ∩ range e'` and, directed, on
   `directed e e' U V` (`pair_directed`: the frozen value is `U i = V i`);
   Results 55–57 by the layered estimate. Part II, geometry: a link of `star
   i` has its origin displaced by at most one unit in each coordinate
   (`star_near`), so `halo n s ⊆ box (d + n)` when `s ⊆ box d` (`inBox_halo`)
   and a block covering the box of radius `d + n` pays `n + 1` layers
   (`inside_subset_of_box`) — sufficient, not optimal.
4. **The pinball (IV).** The incidences of `i`, `j`, `k₀` decided
   (`incident_i_eq`, `incident_j_eq`, `k_not_mem_star_i`); the fields `d i Up
   = 12`, `d i Vm = 12`, `d i Uj = 8`, and inside the block draw `12`/`8` for
   `i` according to the drawn `j`, `12`/`8` for `j` on `Up`, `8`/`4` for `j` on
   `Vm` (`d_i_updF_Up`, `d_i_updF_Vm`, `d_j_updF_Up`, `d_j_updF_Vm`); the four
   marginal identities by absorption (`KΛ_K_mem`), `K_ind_eq_pK` and
   `KΛ_affine`; `marginals_lt` (the algebraic lemma adapted from the
   coordination's prototype `via_absorption`) gives `p' < p`; the directed
   version with `r = 2` gives the ceiling `q²`.
5. **Uniqueness (V).** `Pair.of_fixed` for two `FixedOne` probabilities on
   the universal region; `|∫ f dμ − ∫ f dν| ≤ 2 C |s| q^r` for every `r`,
   hence equality (`FixedOne.integral_eq`); equality on local events
   (`FixedOne.measure_eq`); `MeasureTheory.ext_of_generate_finite` on the
   π-system of local events (`FixedOne.unique`). From `DLR`: `E = univ` gives
   `μ.bind (ker e) = μ`, `lintegral_bind` and `integral_ker` give `∫ KΛ e f dμ =
   ∫ f dμ`, the unit block gives `FixedOne` (`DLR.fixedOne`), hence
   `DLR.unique`. Existence only now: `muInf` (`hasLocalLaw_muInf`) and `lam`
   (`hasLocalLaw_lam_of_code`) with `DLR.of_hasLocalLaw`.
6. **Covariance (VI).** With `e = blockOf (inside r s)`: `fixed_KΛ` and
   `fixed_hasLocalLaw` make `f ↦ KΛ e f U` and `f ↦ ∫ f dμ` a `Pair` on
   `inside r s`, so `|KΛ e f U − ∫ f dμ| ≤ C |s| q^r` pointwise in `U` (F0);
   `cov_core` writes `∫ f g dμ − (∫ f dμ)(∫ g dμ) = ∫ g · (KΛ e f − ∫ f dμ) dμ`
   by the Stone 66 identity `integral_mul_eq_integral_mul_KΛ` (valid because
   `t` avoids `range e`) and `integral_sub`/`integral_mul_right` with
   integrability from the bounds; Results 65–66 follow with `D` times the
   pointwise ceiling.

## 3. The modules and their declarations

Six modules in `Phase3/LatticeGauge/`, appended as six globs after
`"LatticeGauge.WilsonDLRSpec"` in `Phase3/lakefile.toml` (146 → 152 modules);
no pre-existing module modified. Import graph `WilsonCommonShare →
WilsonLayerEstimate → WilsonBlockComparison → {WilsonPinball,
WilsonDLRUniqueness, WilsonSpatialCovariance}`. Each module header credits the
scientific architecture (GPT Astra / Can) and the construction ("Claude Code
(constructor instance)", without a model identifier, as accepted by the
coordination; the project credits record the model family), states the base
commit, the question, the statement and what is and is not claimed; the
adaptations of the coordination's abstract prototypes (`C2_Camadas` for the
double induction, `absorb` and `via_absorption` of `C3_SegundaBatida` for
the absorption and the pinball algebra) are credited in the headers without
attributing any Lean execution to the coordination.

| Module | Lines (at `b30f4bce…` and at `a0500892…`) | Declarations | `theorem` / `def` / `noncomputable def` / `structure` | Imports | `#print axioms` |
|---|---:|---:|---|---|---:|
| `WilsonCommonShare` (I) | 614 | 73 | 64 / 2 / 7 / 0 | `WilsonDLRSpec`, `WilsonSignResponse` | 73 |
| `WilsonLayerEstimate` (II) | 491 | 41 | 34 / 4 / 0 / 3 | `WilsonCommonShare` | 41 |
| `WilsonBlockComparison` (III) | 432 | 35 | 33 / 2 / 0 / 0 | `WilsonLayerEstimate` | 35 |
| `WilsonPinball` (IV) | 480 | 49 | 45 / 2 / 2 / 0 | `WilsonBlockComparison` | 49 |
| `WilsonDLRUniqueness` (V) | 220 | 16 | 14 / 2 / 0 / 0 | `WilsonBlockComparison` | 16 |
| `WilsonSpatialCovariance` (VI) | 161 | 6 | 6 / 0 / 0 / 0 | `WilsonBlockComparison` | 6 |
| Total | 2,398 | 220 | 196 / 12 / 9 / 3 | | 220 |

The 220 declarations are matched by the README's textual count (`grep -cE`
of lines beginning with the declaration keywords): 3,025 lines at
`10ae205c…` and at `a0500892…` (2,805 at the Version 66 commit `d0a907e8…`).
The library census at both commits: 152 modules, 52,821 Lean source lines,
3,025 declaration lines by that count (not a count of theorems), 1,509
in-file `#print axioms` commands. The six module files are regular files
(mode 100644); at `10ae205c…` the 146 earlier modules are byte-identical to the
Version 66 snapshot (`d0a907e8…`); at `a0500892…` only the six new files differ from
the candidate, in 45 comment lines (13 + 7 + 6 + 6 + 3 + 10), with unchanged
line counts.

## 4. Interfaces, control cases and limits

- **Consumed from Stones 65 and 66:** `Regime`, `HasLocalLaw` (with
  `isProbabilityMeasure`), `IsLocal`, `IsLocalEvent`, `ind`, `generateFrom_loc`
  and `Loc.inter`, `muInf`, `lam`, `Code`, `hasLocalLaw_muInf`,
  `hasLocalLaw_lam_of_code` (Stone 65); `incident`, `star`, `faceLinks`,
  `Hloc`, `updF`, `P`, `one`, `K`, `Z`, `KΛ`, `bΛ`, `ZΛ`, `ker`, `extσ`,
  `integral_ker`, `measurable_ker`, `ker_isProbabilityMeasure`,
  `measure_inter_eq_lintegral_ker`, `KΛ_KΛ_of_subset`, `KΛ_one_eq`,
  `integral_eq_integral_K`, `integral_mul_eq_integral_mul_KΛ`, `exp_neg_le_Z`,
  `Z_pos`, `Z_le_one`, the sign model (`signLaw`, `signChar`, `regime_sign`,
  `Aev`, `Pato.nbr`, `d`, `pK`, `K_ind_eq_pK`, `K_ind_update_far`, `two`,
  `two_injective`) (Stone 66). No interface of Stones 65–66 was modified.
- **Control cases (external, not in the tree):** the constructor's 67 tests
  of the feasibility essay redirected to the modules and its probe of 299
  names (220 + 67 + 12 generated), the nine bridges P1–P9 proposed by the
  coordination (P1 mixed uniqueness `FixedOne`/`DLR`; P2 `FixedOne ↔ DLR`
  under a `Code`; P3 the covariance for any DLR probability by that route; P4
  block against `FixedOne` on a local event; P5 the limit along any sequence
  of exteriors and blocks covering `inside r s`; P6 `|μ (E ∩ B) − μ E · μ B| ≤
  μ E · |s| · q^r` with real-valued masses (`toReal`), for `B` local on `s`
  and `E` exterior to a finite block `t` containing `inside r s`, directly
  from `DLR`, without division; P7 `k₀ ∉ inside 2 {i}`, `k₀ ∈ inside 3 {i}`, `k₀ ∉ directed two two
  Up Vm`; P8 the two block probabilities equal to `1/2` at `β = 0`; P9 the
  exact identity `p − p' = x (x p + y (1 − p'))`, with `x = a − b` and
  `y = b − c` in the regime), the auditor's own tests
  (89 named declarations and 23 anonymous examples, including an own proof of
  `μ = ν` for two abstract DLR probabilities and the sequential draws `K j (K
  i f) Up = b + (a − b) a` and `K i (K j f) Up = a` against the joint `p`), the
  coordination's probe `W67A1_Ordem.lean` compiled by the auditor (`p < b +
  (a − b) a < a` for `0 < β ≤ 1/40000`; all three `1/2` at `β = 0`), and the
  reviewer's Python recomputations (the block weights `HΛ(Up) = (0, 12, 12,
  20)`, `HΛ(Vm) = (2, 10, 14, 18)`; the exact factorization `p − p' = t⁹ (1 −
  t²)² / (Z₊ Z₋)`, `t = e^{−2β}`; the refutation of a uniform cubic ceiling
  `q³` in this example at small `β`). None of these is a theorem of the
  repository; the refutation of `q³` is an external computation, not a target
  of the candidate and not a counter-proof of the directed version, whose
  hypothesis fails at `r = 3` in that example because `k₀ ∈ inside 3 {i}`.
- **Limits of the model (as stated by the modules, the auditors and the
  coordination):** everything under `Regime β χ` (`0 ≤ β ≤ 1/40000`) unless a
  statement says otherwise; the "distance" is incidence through plaquettes,
  in layers, not Euclidean distance; the comparison of two block kernels is
  pointwise in the exteriors and conditional, with no average over the
  boundary; the pinball response is spatial and conditional on the exteriors
  — no time, update order, trajectory, spontaneous correlation between `i`
  and `k`, update dynamics, temporal rate or dynamical mixing; the
  influence bound of one link on the redrawn value does not control the
  copied exterior; the coefficients `c` and the box covering are majorants
  and sufficient conditions, with no optimality of the rate `q^r`, of the
  constant or of the window; the uniqueness is of the DLR probability for
  **this** specification (`μm`, `β`, `χ`) in the regime, not for two
  different specifications, not for general `β`; no finite-volume Gibbs
  measures with boundary conditions are defined in the tree, so no statement
  about their limit is made; no factorization or general independence; no
  spectral gap, no continuum limit, no new statement about
  `HasLatticeMassGap` (unchanged, `not-formalized`; the periodic obstruction
  of Stone 62 is not reversed). The two degree equalities cited above are
  external tests, not general theorems in the six modules.

## 5. Kernel certificates, CI and the comment correction

- The six modules carry 220 in-file `#print axioms` commands (73 + 41 + 35 +
  49 + 16 + 6; one per declaration); the library carries 1,509 in-file
  commands at `b30f4bce…`, at `10ae205c…` and at `a0500892…` (1,289 + 220).
  Of the 220 new outputs, **211** report the full triple `[propext,
  Classical.choice, Quot.sound]`, **6** report `[propext, Quot.sound]`
  (`card_faceLinks_le`, `blockOf`, `blockOf_injective`, `range_blockOf`,
  `mem_range_blockOf`, `Flip.k₀`), **1** reports `[propext]` (`Flip.Up`) and
  **2** depend on no axiom (the definitions `cylD` and `directed`); all are
  subsets of the three admissible axioms, none contains `sorryAx`; the
  sixteen principal declarations (Results 51–66) report the full triple. The
  1,289 earlier outputs are unchanged in name, module, line and list (the
  readers compare by name, module and line, not by global position in the
  log). The constructor's external certificates (the 67 tests, the probe of
  299 names, the bridges) and the auditor's own certificates are not added
  to the 1,509.
- The CI runs emit **1,512 axiom outputs = 1,509 of the build + 3 of the
  workflow step** on the Version 49–51 capstones, for **1,510 distinct
  names** (two of the three workflow outputs repeat names already certified
  by the build; `LatticeGauge.logPartition_eq_tsum_unrooted` adds a name);
  28 outputs have the empty list (26 inherited, 2 new). The workflow itself
  tests nominally only the three names of its dedicated step; the 50
  `main_results` of the Version 66 inventory and the 66 of this
  consolidation (the 50 plus the sixteen new principal names) were
  cross-checked against the logs by the coordination's readers outside the
  workflow (50/50 at the integration, 66/66 at the correction and at this
  consolidation); nothing in the workflow was modified (`.github` tree
  `657f1fd0954ddf3400652e863dca622ed10e2d36` at every commit named here).
- Hygiene in the modules: 114 inherited build warnings (unchanged since
  Version 50), none in the six new modules; no `sorry`, `admit`,
  `native_decide`, `set_option`, `axiom`, `unsafe`, `implemented_by` or lint
  suppression in the code (the words occur only in the hygiene line of the
  headers); unused section instances are omitted with `omit … in` of exact
  scope; the only tactic option is `simp (config := {decide := true})`, four
  times in `WilsonPinball`.
- Publication protocol: one candidate commit over the then-current `main`
  (the Version 66 snapshot `d0a907e8…`), delivered as a verifiable git
  bundle with its diff (+2,399/−1 in seven paths, 143,742 bytes,
  reconstructed byte-identical by the auditor and by the publishing clone);
  pushed alone to `refs/heads/stone67` after the two verdicts; PR #68 (the
  posted body differing from the file sent only by an attribution footer
  appended on publication); the CI of the pull request, run 564 (id
  50858667380, job 156974339568, `pull_request`, 2026-12-21 17:31–17:50 UTC)
  on the provisional merge `7ed3e6470abefe40d374490882afa0a2e6452b26`
  (parents `d0a907e8…` and `b30f4bce…` in that order, tree of the candidate,
  empty diff from the candidate); the merge locked on the candidate SHA by
  the ruleset of `main` (pull request required, merge commits only, the
  required check `build-phase3`), giving `10ae205c…` (parents `d0a907e8…`
  and `b30f4bce…`, tree of the candidate, diff from the base byte-identical
  to the candidate's); the CI of `main`, run 565 (id 50862576444, job
  156988050159, `push`, 17:51–18:03 UTC) on `10ae205c…`. In both runs: Lean
  4.15.0, the manifest `c376bbe9…1227` checked byte-identical before and
  after, the nine dependency revisions as pinned, 152 modules built, 0
  replayed, 0 errors, 114 inherited warning blocks (0 in the six), 1,512
  outputs for 1,510 names, no `sorryAx`; the coordination's reader
  (`conferir67.py ci`) and the publishing instance's own reading agree, and
  `mapa.tsv` and `avisos.json` are byte-identical between the two jobs. The
  HTTP response of the merge request was lost ("connection reset by peer");
  no write was repeated and the state was reconstituted in read mode (PR #68
  `merged = true` at 17:51:50 UTC, `main` at `10ae205c…`); see the
  publication record in [`docs/audits/stone67/`](../audits/stone67/README.md).
- **The comment correction.** After the integration, the coordination's
  45-line comment patch (13 lines in `WilsonCommonShare`, 7 in
  `WilsonLayerEstimate`, 6 in `WilsonBlockComparison`, 6 in `WilsonPinball`,
  3 in `WilsonDLRUniqueness`, 10 in `WilsonSpatialCovariance`; the refinement
  of the construction errata on line 17 of `WilsonBlockComparison` included
  on the same line) was applied through the index on a branch from
  `10ae205c…`: it makes the interior comments agree with the headers — the
  cylinder reads the drawn configuration, the negative control states its
  singleton hypothesis, the docstring of `Pair` states the order of its
  quantifiers, "nonnegative" where zero is admitted and "Goal C" for "Meta
  C", the absorption described as "draw the block, then the link" for
  bounded measurable `f`, the pinball hypotheses on `β` stated per theorem,
  `second_hit_zero` described as a coincidence of the two block
  probabilities, and the three uses of `HasLocalLaw` in the covariance module
  named in place of "enters only" and "the second entry". Commit
  `0b170e2b1fd0f475059ce076810ec5f334a45618` (single parent `10ae205c…`; root
  tree `fb83d5de…`, `Phase3/` tree `60b0748f…`, `Phase3/LatticeGauge/` tree
  `d59c9c9e…`; the six blobs as predicted by the coordination), PR #69, run
  566 (id 50891024425, job 157087022526, `pull_request`, 20:23–20:42 UTC) on
  the provisional merge `13dfc7844b6b6e26b6ac28bb941b673780500e86`, the
  merge `a0500892…` locked on the head (parents `10ae205c…` and
  `0b170e2b…`; merged 20:43:25 UTC), run 567 (id 50894742444, job
  157099750353, `push`, 20:43–21:01 UTC) on `a0500892…`: the same counts as
  runs 564 and 565, with `mapa.tsv` and `avisos.json` byte-identical to
  theirs. The code with comments removed is identical before and after; no
  declaration, type, proof, certificate command, import or line number
  changed, and no credit line was touched. It is not a new revision by the
  auditors.

## 6. Relation to Versions 65 and 66

Stone 65 (Version 65) constructed, for a standard Borel group or an explicit
code, the unique probability on the product σ-algebra of `Ω G` with the Stone
64 finite-window laws. Stone 66 (Version 66) proved that every measure with
those laws is invariant under the joint Wilson replacement of any finite
injective block and satisfies the integral DLR identity for the exterior
σ-algebra of the block, with consistency for nested blocks; it left open,
and said so, whether a second solution of the DLR identities could exist,
since a second solution does not come with the local laws. Stone 67 closes
that question in the regime: any two probabilities satisfying the DLR
identities of the same specification coincide, without assuming the local
laws of either, and the Stone 65 measure is therefore **the** DLR
probability for `0 ≤ β ≤ 1/40000` (under the Borel or code hypotheses that
give existence). It also quantifies, in layers of plaquette incidence, how
far a change of the exterior can be felt by a local test under the block
kernel, and turns that into a covariance bound without any independence
hypothesis. What it does not do: nothing outside the regime; nothing about
two specifications; no limit of finite-volume Gibbs measures with boundary
conditions (none is defined); no mixing rate in a dynamical sense; no
spectral gap; no continuum limit; `HasLatticeMassGap` untouched. The
dependency on Stones 65–66 is through their public API only; no earlier
module was changed.

## 7. Audits and review

Recorded, with hashes and provenance, in
[`docs/audits/stone67/`](../audits/stone67/README.md). Three kinds of
evidence with distinct scopes, plus the constructor's own report with the
addendum to its feasibility report and its errata, and the publication
report; none is specialized human mathematical review. No complementary
execution on a third platform was received for this stone, and Gemini did
not participate.

- **Construction (67-L) with the feasibility addendum 67-A-C1 and the errata
  67-L-C1** — the constructor's own report and corrections, preserved as the
  implementer's record, **not** an independent reproduction: the constructor
  executed Lean on its own bench on 2026-12-20/21 (the feasibility essay of
  gate 67-A on the Version 66 base: eight production files and a test file,
  299 names in an integrator — 220 of production, 67 of tests and 12
  generated — closing with 0 errors and 0 warnings in a clean recompilation;
  the promotion of the six modules with a directed build, the 67 tests
  redirected to the candidate, the probe of 299 names and the nine bridges
  P1–P9 proposed by the coordination, whose original failed in Lean on the
  identifier `hλ` — `λ` is reserved — and whose two repaired copies closed in
  a private area with statements intact; one clean rebuild of the project in
  a fresh copy with 152 modules built, 0 project replays, 1,332 dependency
  replays, 1,509 certificates, 114 inherited warning blocks and 0 new). The
  addendum (67-A-C1, 2026-12-21, written before the construction as the tape
  required) confirms the five groups of the coordination's reading of the
  feasibility report (sources and outputs, including the `107` prefix of a
  custody file explained as a `grep -c` count; what was compiled and when;
  the hypotheses in the publication — the entries of `HasLocalLaw` restated
  and the opening sentence of the covariance module replaced by the
  coordination's; layers, quantifiers and the form change from a conjunction
  to an intersection; what each control separates) as matters of wording,
  counts or reach. The errata (67-L-C1, 2026-12-21, prompted by the
  coordination's reading after the delivery) reclassifies the five
  diagnostics of the original bridges (2 parse errors, 3 consequent unsolved
  goals), makes explicit the two meanings of the column `module_line` in its
  two matrices, locates the exclusivity "enters only" and "the second entry
  of `HasLocalLaw`" in the covariance module as text inherited from the
  essay against the corrected headers, restates the directed-build counts,
  and gives a favourable opinion on the coordination's 45-line comment
  proposal (reconstituted in memory, blobs matching, no code or credit
  touched) with one refinement, **not applied** to the candidate. Nothing in
  the addendum or the errata concerns the proofs or the gates.
- **67-QA1 with its addendum A1** — reproduction by execution of the
  candidate by a separate Claude instance (session model id `claude-fable-5-2`
  as it declares; same model family as the constructor, distinct instance and
  bench; prior exposure declared, not blind; a construction transport that
  reached it by mistake was not opened), 2026-12-21: the candidate
  reconstructed from the bundle over the base pack without remote; the nine
  dependency revisions as in the manifest, no `lake update`, no constructor
  or essay `.olean`; one integral `lake build` from a clean copy (12:05:40 →
  12:24:39 UTC, 1,139 s, exit 0, 152 built, 0 replayed, 0 errors, 0
  `sorryAx`); its own reader of the 1,509 certificates (1,289 inherited equal
  to the Stone 66 baseline by name, module, line and list; 220 new, once each
  from the declaring module); 114 warning blocks equal to the baseline, 0 in
  the six; the census 152 / 52,821 / 3,025 / 1,509; hygiene clean; own tests
  in nine files (80 theorems, 7 definitions, 2 abbreviations — 89 named with
  individual certificates, 14 of them mathematical negative controls — and
  23 anonymous examples; six files needing a second attempt for elaboration
  slips of the auditor's own, no statement changed) covering eight axes and
  the optional challenge (the joint-block dependence `v (pK β 12 − v)`,
  positive for `0 < β ≤ 1/40000`, zero at `β = 0`), with an own proof of `μ =
  ν` for two abstract DLR probabilities and a dependency trace showing that
  `FixedOne.unique` and `DLR.unique` reach neither `HasLocalLaw`, `muInf`,
  `lam`, `Code`, `StandardBorelSpace` nor any existence theorem; the first
  pass frozen (12:34:28 UTC) before the constructor's second-pass material
  was opened; by declaration 10 re-derived, 79 applied, 10 named only in
  types, 121 read; the constructor's controls re-executed in the second
  pass. Verdict `PASS NO ESCOPO`: no defect of merit; three wording
  imprecisions in C (D-1 to D-3, all among the comment lines corrected by PR
  #69), four scope points (E-1 to E-4) and three observations (O-1 to O-3);
  121 declarations only read, among them `cap_layers`, `pair_directed`,
  `fixed_ker`, `cov_core`, `p'_eq`, `v'_eq`, `marginals_lt`. The addendum A1
  (same instance, after the freeze; no recompilation of C) corrects seven of
  its own formulations — chiefly the label of a sequential draw: `K j (K i f)
  Up` draws `j` first, then `i` — accepts the coordination's reading of the
  draw order with the three values `p < b + (a − b) a < a` for `0 < β ≤
  1/40000` (all `1/2` at `β = 0`), confirmed in Lean by the coordination's
  probe `W67A1_Ordem.lean` compiled unchanged (six certificates in the triple)
  and by an own control, delimits `W9` (dependence inside the block given
  `Up`), recounts the modality (10/79/12/119 under the inclusive criterion),
  explains the overlap in the budget of `cap_layers` and narrows its D-3;
  verdict maintained.
- **67-K-ADV with its errata C1 and C2** — adversarial review by **Kimi
  (Moonshot AI)** (the exact model version not exposed; a different model
  family from the constructor, the QA instance and the architect; prior
  exposure to Stones 58–66 declared, not blind) by reading and mathematical
  analysis of the six modules in full and of the interfaces consumed, with
  own custody checks (the base pack and the bundle reconstructed, six trees
  recomputed in Python and equal to Git, the diff byte-identical, the
  signature present and not authenticated), on 2026-12-21 about 11:30–12:30
  UTC; eight axes, a table of 19 attempts and where each is blocked, an
  independent recomputation of the pinball weights and the four absorption
  equations, and the optional challenge "the third layer" refuted in both
  arms (the directed hypothesis fails at `r = 3` in the example; the uniform
  cubic ceiling is false at small `β`). **No Lean execution**; the 220
  commands counted textually; numerical checks in Python with exact
  fractions. Verdict `PASS NO ESCOPO`: no defect, no imprecision of language
  altering content, no minimal correction required. The errata C1 (prompted
  by the coordination's tape "the third layer and the direction of the
  inequalities") confirms the five groups and rectifies the reviewer's own
  text — the printed bounds and their rounding (with a Taylor-indexing slip
  found by the reviewer itself and valid intervals restated), the mechanism
  of the bound without factor `2`, the use of `sum_c_le`, the singleton
  hypothesis of the negative control, the budget identity against the
  cardinality slack (pays more, never less), the box reach, the axis-5
  counterexample completed with effective values, the names of the signed
  versions, the explicit pair of the zero measure and `muInf`, the index
  universe of `DLR`, the "enters only" slip, the comparison limited to S66,
  locations and inventories — keeping the verdict; it also confirms
  independently, after reading the QA1 addendum A1 received as a standalone
  file with its tape, several A1 items, labelled as secondary confirmations.
  The errata C2 (strictly documentary) records the provenance of C1 (the
  original review independent of the QA1; the A1 items confirmed after
  reading, not blind discoveries), corrects one label and three wordings of
  C1, and declares a deviation of the C1 pass: its tape said "no Git", but
  the reviewer, its workspace having been cleared between turns, rebuilt the
  checkout from the supplied objects with local Git, read-only, without
  remote or Lean, to perform the rectifications; no Git at all in C2.
  Position on C unchanged.
- **67-P** — the publication report of the constructing/publishing instance
  with its operational package (the two CI logs of runs 564 and 565, the
  coordination's readers and their outputs, the publishing instance's own
  reading, the Git reconstruction, the remote state and the merge records,
  including the lost merge response and its read-mode reconstitution), as
  described in §5; the constructor's reports of the comment correction and
  of this consolidation are cited by hash and not in the tree.
- **GPT Astra / Can** — scientific architecture and review: the tapes 67-A
  (feasibility, 2026-12-20, on Version 66), 67-L with the addendum 67-A-C1,
  67-L-C1, 67-P, 67-D1-P and 67-DOC-P; the API control C0 and the abstract
  Lean prototypes `C2_Camadas` and `C3_SegundaBatida` of the feasibility tape
  (adapted by the constructor; not compiled by the coordination) and the
  Python control of the pinball geometry; the nine Lean bridges P1–P9
  proposed to the constructor and the probe `W67A1_Ordem.lean` proposed to
  the auditor; the readers, reference files and validation scripts of the
  certificate maps used by the publication, the correction and the
  consolidation; the reading of the modules, the reports, the packages and
  the logs, the conference of Git objects and publication metadata, and the
  observations that prompted the reviewer's errata, the auditor's addendum
  and the constructor's addendum and errata; the 45-line comment patch; no
  Lean build of its own.

## 8. Version records

For Version 66 the two publication statuses have different sources and are
kept apart: the **GitHub** state was read through the GitHub API by the
Stone 67 construction, publishing, correcting and consolidating sessions;
the **Zenodo** state is recorded as informed by the coordination, which
checked the public record before this consolidation, the sessions not
having consulted Zenodo (the host is not reachable from their environment).
The Version 66 release notes asset, written at packaging time, still calls
the DOI reserved; that is the historical voice of the asset, not the current
state. The statuses of Versions 62–65 on Zenodo are carried over as recorded
in `docs/stone66/RESULTS.md` §8 and are not re-examined here.

| Step | Record |
|---|---|
| Version 61 | commit `ecc2e892f86ee37575785ac92c654ff510534381` (merge of PR #49), tag `zenodo-v61`, GitHub Release published on 2026-12-01 (`published_at` 2026-12-01T12:16:08Z, four assets), Zenodo version DOI [10.5281/zenodo.24659882](https://doi.org/10.5281/zenodo.24659882) published as informed by the coordinator and stated in the Release body (see `docs/stone62/RESULTS.md` §8). The deposit contains Stones 52–61 |
| Versions 62, 63, 64 and 65 | tags `zenodo-v62` (→ `57893cf2…`, Release of 2026-12-15, DOI 10.5281/zenodo.25234588 recorded as reserved), `zenodo-v63` (→ `509d79a3…`, Release of 2026-12-16, DOI 10.5281/zenodo.25293498 recorded as reserved), `zenodo-v64` (→ `465911cc…`, Release of 2026-12-17, DOI 10.5281/zenodo.25322874 recorded as reserved) and `zenodo-v65` (→ `eb0a3d86…`, Release of 2026-12-18, DOI 10.5281/zenodo.25392041 recorded as reserved), each with four assets, as recorded in `docs/stone65/RESULTS.md` §8 and `docs/stone66/RESULTS.md` §8; the Zenodo statuses of these four versions were not re-examined by this consolidation |
| Version 66 (the most recent GitHub Release; the most recent Zenodo record recorded as published) | commit `d0a907e83905381a95f6d43c9916cc1ea24b8d6d` (merge of PR #67, the editorial correction after the consolidation of Stone 66 at `6e3ae992…`, PR #66; Stone 66 itself integrated at `04dd3f2b…`, PR #64, and corrected in one docstring line at `2366e4dd…`, PR #65; root tree `6249764d…`, `Phase3/` tree `b047f9fe…`, 146 modules), tag **`zenodo-v66`** (simple tag → `d0a907e8…`), **GitHub Release** [`zenodo-v66`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v66) "A Lean 4 Formalization Program Around the Yang–Mills Mass Gap — Version 66: Wilson Resampling and the DLR Identity on the Infinite Lattice", published by the coordinator on 2026-12-20 (`draft = false`, `published_at` 2026-12-20T18:57:49Z; read through the GitHub API by the Stone 67 construction, publishing, correcting and consolidating sessions) with four assets (`yang-mills-mass-gap-zenodo-v66.zip`, 5,372,702 bytes, digest `sha256:b650600e…939d`; `RELEASE_NOTES_PEDRA66.md`, 33,489 bytes, `bf463180…bb9d`; `MANIFEST_v66.txt`, 63,179 bytes, `c015cbc4…5065`; `SHA256SUMS.txt`, 275 bytes, `8b98dd78…f2ea`; sizes and digests as reported by the API; the snapshot and the manifest equal to those of the packaging delivery 66-RELEASE-PREP, the release notes in the final editorial revision by the coordinator and the checksum file updated with them); **Zenodo** version DOI [10.5281/zenodo.25428698](https://doi.org/10.5281/zenodo.25428698) (concept DOI 10.5281/zenodo.17397622), record [zenodo.org/records/25428698](https://zenodo.org/records/25428698) **published**, as informed by the coordination, which checked the public record before this consolidation (date displayed by Zenodo: 2026-12-19); the release notes asset calls the DOI reserved as of its packaging. The snapshot contains Stones 52–66 and the committed dependency manifest, and not Stone 67 |
| Stone 67 | **integrated** on `main` at `10ae205c…` (2026-12-21, PR #68, from the audited candidate `b30f4bce…`), audited (QA1 2026-12-21 with its addendum A1), reviewed (Kimi, 2026-12-21 about 11:30–12:30 UTC, by reading, with its errata C1 and C2 of 2026-12-21) and CI-verified (runs 564 and 565); 45 comment lines of the six new modules corrected at `a0500892039a633e315d1518ed8868e3dfb5452e` (PR #69, runs 566 and 567); **at consolidation on 2026-12-21: no v67 tag or GitHub Release, no version DOI supplied in the consolidation materials** (no `zenodo-v67` tag or Release exists, as read through the GitHub API); Version 66 is the most recent GitHub Release and the most recent Zenodo record recorded as published. Stone 67 is cited by its commits; the release snapshot is a separate step |
| Version 67 (added 2026-12-27; the most recent GitHub Release; the most recent Zenodo record recorded as published) | commit `cd862831c98d5bbab8413d2bd6f0c389a2825700` (merge of PR #71 with parents `aceb207e…` and `b6ec869b…`, the editorial correction after the consolidation of Stone 67 at `aceb207e…`, PR #70; root tree `ca06d776…`, `Phase3/` tree `60b0748f…`, 152 modules), tag **`zenodo-v67`** (simple tag → `cd862831…`), **GitHub Release** [`zenodo-v67`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v67) "A Lean 4 Formalization Program Around the Yang–Mills Mass Gap — Version 67: Boundary Influence, DLR Uniqueness and Spatial Covariance on the Wilson Lattice", published by the coordinator on 2026-12-22 (`draft = false`, `published_at` 2026-12-22T10:28:49Z; read through the GitHub API by the Stone 68 construction, publishing, correcting and consolidating sessions) with four assets (`yang-mills-mass-gap-zenodo-v67.zip`, 6,192,068 bytes, digest `sha256:a7161b1a…18bf`; `RELEASE_NOTES_PEDRA67.md`, 39,428 bytes, `f2f581ee…0ef63`; `MANIFEST_v67.txt`, 67,231 bytes, `eee2475b…0501`; `SHA256SUMS.txt`, 275 bytes, `5ff95963…58eb`; sizes and digests as reported by the API; the snapshot and the manifest equal to those of the packaging delivery 67-RELEASE-PREP, the release notes in the final editorial revision by the coordinator and the checksum file updated with them); **Zenodo** version DOI [10.5281/zenodo.25505697](https://doi.org/10.5281/zenodo.25505697) (concept DOI 10.5281/zenodo.17397622), recorded as **published**, as informed by the coordination, which checked both channels before the Stone 68 consolidation; the consolidating session did not consult Zenodo. The snapshot contains Stones 52–67 and not Stone 68 |
| Stone 68 (added 2026-12-27) | **integrated** on `main` at `690adf64a0d13fe1e3c4dbe99e1f7dabcac5d82f` (2026-12-27, PR #72, from the audited candidate `29824ba7…`), audited, reviewed and CI-verified (runs 572 and 573); two comment lines corrected at `9412a7411485297b043cc01b72d8ce208efda1c9` (PR #73, runs 574 and 575); no v68 tag, GitHub Release or DOI at its consolidation; see [`docs/stone68/RESULTS.md`](../stone68/RESULTS.md) |
