# Stone 66 — the Wilson single-link and block laws, the replacement kernel and the DLR identity on the infinite lattice

Integrated state of `main` at commit
[`04dd3f2b2911fc7c161145b548f45f7f9ba27fc4`](https://github.com/consensusframework/yang-mills-mass-gap/commit/04dd3f2b2911fc7c161145b548f45f7f9ba27fc4)
(merge of [PR #64](https://github.com/consensusframework/yang-mills-mass-gap/pull/64);
parents `eb0a3d86b65997e0971ceb4255003e9e7c29ba49` (the Version 65 snapshot,
tag `zenodo-v65`) and the audited candidate
`74a4ed7325f6dee9fdf504b55064fd99360def15`; root tree
`35b4861b43638b6b94afa1cd4fdabe5c4c67f9a3`, `Phase3/` tree
`493cf72a6dbc1a88ccb24733c0aa3c14bac48402`, `Phase3/LatticeGauge/` tree
`33dd3eba8cb1eb1e64c7523a2e615228331c172c`), followed by the editorial
correction of one docstring line
[`2366e4dda7ef3be1e005ad18ee0463e62a3c0a2c`](https://github.com/consensusframework/yang-mills-mass-gap/commit/2366e4dda7ef3be1e005ad18ee0463e62a3c0a2c)
(merge of [PR #65](https://github.com/consensusframework/yang-mills-mass-gap/pull/65);
parents `04dd3f2b…` and `eea34f9cf4c43de6e468526c0a22c824caefea55`; root tree
`4d01d7b589953dee67ab199e70017099ec816a51`, `Phase3/` tree
`b047f9feaf94aff9da4857ebf2fedc93178c2e62`, `Phase3/LatticeGauge/` tree
`fbede2a2aebdd770b3d47900ec58b4b356cc78c2`). Four states are to be kept
apart: the **candidate** `74a4ed73…` (the audited commit, single parent
`eb0a3d86…`, whose root tree is the scientific merge's), the **scientific
integration** `04dd3f2b…` (the merge of PR #64, same tree as the candidate),
the **comment correction** `2366e4dd…` (the merge of PR #65: a new tree that
differs from the candidate's by one comment line of one module, with its own
CI; the statements, proofs, types and certificate commands untouched; **not**
a new revision by the auditors, who examined `74a4ed73…`), and the
**documentary consolidation** (this document and the audit records, merged
after it). At consolidation time (2026-12-19) Stone 66 was integrated on
`main`, audited, reviewed and CI-verified, but not part of any release and
without a deposit of its own: the most recent GitHub Release is **Version
65** (commit `eb0a3d86b65997e0971ceb4255003e9e7c29ba49`, tag `zenodo-v65`,
GitHub Release published by the coordinator on 2026-12-18, read through the
GitHub API; the Zenodo version DOI
[10.5281/zenodo.25392041](https://doi.org/10.5281/zenodo.25392041) is cited
in the Release notes asset and is recorded here as **reserved**, not as a
published Zenodo deposit — the Release does not by itself establish the state
on Zenodo; the most recent Zenodo record recorded as published is Version 61,
DOI [10.5281/zenodo.24659882](https://doi.org/10.5281/zenodo.24659882);
concept DOI 10.5281/zenodo.17397622 of all versions; see §8 for the source of
each status). Stone 66 is later than the Version 65 snapshot and is not in
it; it is cited by its commits. The coordination had reserved a Version 66 DOI; it was not part of the
consolidation package. The identifier belongs in the external release materials.

**Continuity note (2026-12-21, added by the Stone 67 documentary
consolidation).** The paragraph above describes the state at the Stone 66
consolidation (2026-12-19) and is kept as written. Afterwards, the editorial
correction `d0a907e83905381a95f6d43c9916cc1ea24b8d6d`
([PR #67](https://github.com/consensusframework/yang-mills-mass-gap/pull/67))
became the Version 66 snapshot; the coordinator published the GitHub Release
[`zenodo-v66`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v66)
on 2026-12-20 (`published_at` 2026-12-20T18:57:49Z, four assets, read through
the GitHub API by the Stone 67 sessions), and the Zenodo version DOI
[10.5281/zenodo.25428698](https://doi.org/10.5281/zenodo.25428698) is recorded
as **published**, as informed by the coordination, which checked the public
record (date displayed by Zenodo: 2026-12-19; the release notes asset,
written at packaging, calls it reserved; the Stone 67 sessions did not
consult Zenodo). Version 66 is therefore the most recent GitHub Release and
the most recent Zenodo record recorded as published, superseding Version 61
in that role. Stone 67 (integrated at `10ae205c…`, PR #68; 45 comment lines
corrected at `a0500892…`, PR #69) proves the uniqueness among DLR
probabilities of this specification in the regime, which this document
lists below as not claimed by Stone 66; see
[`docs/stone67/RESULTS.md`](../stone67/RESULTS.md) and §8.

The audits and the review examined the candidate `74a4ed73…`: the QA1
reproduction by execution with its addendum A1, and the adversarial review
by Kimi (K-ADV) by reading with its errata C1. Their verdicts
(`PASS NO ESCOPO`) are preserved in
[`docs/audits/stone66/`](../audits/stone66/README.md) together with the
constructor's construction report, its addendum to the feasibility report
and its errata, and the publication report with its operational package.

## 1. The statements

### The question and the picture

Stone 65 constructed, from the finite-window laws of Stone 64, the unique
probability measure on the configurations `Ω G = ZLink → G` of the whole
lattice `ℤ⁴` with those laws. Stone 66 asks what those laws say about one
elementary operation: fix everything outside a finite set of links and
redraw that set. Take two links starting at the same site in the directions
`0` and `1`. Each touches six plaquettes; one plaquette is common to both,
so the block of the two links has **eleven** faces, not twelve
(`card_FΛ_two`), and `Hloc (two 0) + Hloc (two 1) = HΛ two + h sharedFace`
identifies the term a naive sum would count twice (`Hloc_add_Hloc_two`).
Redrawing the two links with the exterior fixed means drawing them jointly
from the base law weighted by the normalized Wilson weight of those eleven
faces. Stone 66 proves that every measure with the Stone 65 local laws is
left invariant by this joint replacement, for every finite injective block,
and that the replacement is the conditional law of the block given its
exterior in the integral sense of Dobrushin, Lanford and Ruelle: for an
event `E` measurable for the exterior σ-algebra of the block and any
measurable event `B`, the probability of `E ∩ B` is the integral over `E` of
the replacement probability of `B`. Nested blocks are consistent. In the
two-sign model at positive coupling the law of one link does depend on its
eighteen neighbours taken together, and a rule that omits one of the six
incident faces is refuted by the measure itself; at `β = 0` nothing is
detected.

The lattice is `ℤ⁴` at fixed spacing; nothing is sent to a continuum. The
measure is the one already constructed by Stone 65; Stone 66 adds no
structure called `Gibbs`, identifies nothing with Mathlib's `condExp`, and
does not divide by the probability of an individual exterior configuration.
Uniqueness in Stone 65 fixes the entire family of local laws; Stone 66 does
not show that every solution of the DLR identities has those laws, and
claims no uniqueness among Gibbs measures, no mixing, no mass gap and no
continuum limit.

### Setting, exactly as elaborated

Namespace `LatticeGauge.LocalLimit.Ext.W66` (the sign model in
`LatticeGauge.LocalLimit.Ext.W66.Pato`), six modules, on top of the Stone 65
API (`LatticeGauge.LocalIntegralRepresentation`, `LocalGeometry`,
`PlaquetteActivity`).

- Faces and energies (module I, `WilsonIncidentGeometry`): `ZPlaq := ZSite
  × Dir × Dir`; `Adm p` (`p.2.1 < p.2.2`); `faceLinks p` the four links of
  the face; `word p U = U(x,a) · U(x+eₐ,b) · (U(x+e_b,a))⁻¹ · (U(x,b))⁻¹`
  (the order of `Basic.plaquette`, non-commutative factors kept); `h χ p U =
  1 − χ (word p U)`, `0 ≤ h ≤ 2` when `|χ| ≤ 1`; `incident ℓ` the explicit
  six-element finset of admissible faces whose four links contain `ℓ`
  (`mem_incident`, `card_incident`); `star ℓ` their links; `Hloc χ ℓ U =
  ∑_{p ∈ incident ℓ} h χ p U`, `0 ≤ Hloc ≤ 12` when `|χ| ≤ 1`; `toTorus L` the projection of
  a face to the torus of side `L`.
- Replacement (module II, `WilsonProductResampling`): `updF e U g` replaces
  the coordinates in the range of `e : ι → X` by `g : ι → G` and keeps the
  others; `piLaw μm ι := Measure.pi (fun _ : ι => μm)`; `P μm e f U := ∫ g,
  f (updF e U g) ∂piLaw μm ι` the replacement by the base law.
- One link (module III, `WilsonSingleLinkLaw`): `one ℓ : Unit → ZLink`;
  `aW = exp (β · Hloc)`, `bW = exp (−β · Hloc)`; `Z μm β χ ℓ U = P μm (one ℓ)
  bW U`; `K μm β χ ℓ f U = P μm (one ℓ) (bW · f) U / Z μm β χ ℓ U`.
- The sign model (module IV, `WilsonSignResponse`): `G = ℤˣ`, `signLaw`,
  `signChar` (Stone 62); `Aev ℓ = {U | U ℓ = 1}`; `nbr ℓ = (star ℓ).erase ℓ`
  (18 links); `Bev ℓ σ = {U | ∀ l ∈ nbr ℓ, U l = σ}`; `d ℓ U = Hloc (U[ℓ ←
  −1]) − Hloc (U[ℓ ← 1])`; `pK β d = 1/(1 + exp (−β d))`; `μsign := muInf
  signLaw (regime_sign hβ hs)`; the instance `StandardBorelSpace ℤˣ` is
  `scoped` to the namespace.
- Blocks (module V, `WilsonBlockLaw`): `FΛ e = (Finset.univ.image
  e).biUnion incident` (a set of faces, no multiplicity); `HΛ χ e U = ∑_{p ∈
  FΛ e} h χ p U`; `aΛ`, `bΛ`, `ZΛ = P e bΛ`, `KΛ μm β χ e f U = P μm e (bΛ ·
  f) U / ZΛ μm β χ e U`; `two = ![((0,0,0,0),0), ((0,0,0,0),1)]`,
  `sharedFace = ((0,0,0,0),0,1)`.
- The kernel and the exterior (module VI, `WilsonDLRSpec`): `dens μm β χ e U
  g = Real.toNNReal (bΛ (updF e U g) / ZΛ U)`; `ker μm β χ e U =
  ((piLaw μm ι).withDensity dens).map (updF e U)`; `restOut e U` the
  restriction of `U` to the links outside the range of `e`; `extσ e =
  MeasurableSpace.comap (restOut e) inferInstance`, with `extσ e ≤` the
  product σ-algebra.

`Regime β χ` is the structure `0 ≤ β`, `Measurable χ`, `|χ| ≤ 1`, `β ≤
1/40000` (Stone 65). `HasLocalLaw μm β χ μ` says `μ A = ENNReal.ofReal (LocalLimit.P μm β χ A)`
on every local event `A`. This event functional is distinct from the replacement
operator `W66.P`. The structural instances (`[Group G]
[MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]`, `μm : Measure G`
with `[SigmaFinite μm] [IsProbabilityMeasure μm]`) are separate hypotheses
and vary from lemma to lemma; `Regime` is not a hypothesis of module I, and
several lemmas of modules II, V and VI take only part of the structure.

### The twelve principal results (39–50 of the README)

**Result 39 — the increment of the torus action under one link
(`wilsonAction_update_sub`, module I).** For every group `G`, every `χ : G →
ℝ`, every `L ≥ 2`, every link `ℓ`, every torus configuration `V` and value
`g`: `wilsonAction χ (V[qLink L ℓ ← g]) − wilsonAction χ V = Hloc χ ℓ (per L
V[qLink L ℓ ← g]) − Hloc χ ℓ (per L V)`. The torus faces using `qLink L ℓ`
are exactly the image of `incident ℓ`, injectively for `L ≥ 2`
(`toTorus_injOn`, `image_toTorus`), the periodized word is the torus
plaquette for every `L` (`word_per`), and the other local actions cancel
(`localPlaquetteAction_update_of_not_mem`). No `β`, no measurability of
`χ`, no measure. The action is global; its increment is local.

**Result 40 — product resampling (`measurePreserving_updF`, module II).**
For finite `X`, finite `ι`, injective `e : ι → X` and a σ-finite probability
measure `μm` on a measurable space `G`, `(V, g)
↦ updF e V g` carries `(Measure.pi fun _ : X => μm).prod (piLaw μm ι)` to
`Measure.pi fun _ : X => μm`; hence `integral_updF`. On the infinite lattice,
on bounded measurable functions, `P μm e` preserves measurability and the
bound of `f`, is linear and monotone,
preserves constants, pulls out factors not reading the replaced links
(`P_mul_left`) and is local on `s.filter (· ∉ range e)` when `f` is local on
`s` (`isLocal_P`, a sufficient support). The window coincidence
`per_updF_eq`: for `2d + 1 ≤ L`, `e` injective with values in `[−d, d]⁴` and
`l` in the box, `per L (updF (qLink L ∘ e) V g) l = updF e (per L V) g l`;
outside the box the periodization is not injective (an explicit failure at
`4 e₀` for `L = 4` is among the constructor's controls). Not yet the
invariance of a law with interaction.

**Result 41 — the single-link law (`integral_eq_integral_K`, module III).**
With the structural instances, `hR : Regime β χ`, any `μ` with `HasLocalLaw
μm β χ μ`, any `ℓ` and any `IsLocal f s C`: `∫ f dμ = ∫ K μm β χ ℓ f dμ`, with
`Z ∈ [exp (−12β), 1]` (`exp_neg_le_Z`, `Z_le_one`, `Z_pos`). Route:
`A_aW_mul_eq` at finite volume (`2 ≤ L` for the increment and `2d + 1 ≤ L`
for the window coincidence, `ℓ` and `s` in the box): `A_L (aW · f) = A_L (aW
· P f)`; `integral_aW_mul_eq` in the limit through `converge` (`Aseq μm β χ f
→ ∫ f dμ`, from `tendsto_Aseq` and `integral_eq_ω` of Stone 65) and
`transfer`; the weight reinstated with the normalization (`K_update`,
`aW_mul_bW`). Companions: `integral_mul_eq_integral_mul_K` (an exterior
factor not reading `ℓ`), `measure_inter_eq_integral_K` (`(μ (A ∩ B)).toReal
= ∫ U, ind B U * K μm β χ ℓ (ind A) U ∂μ` for a local event `A` and an
exterior local event `B`; its docstring, which displayed the identity with
`ofReal`, was aligned with the statement by PR #65; statement and proof
unchanged), `integral_muInf_eq_integral_K` (`[StandardBorelSpace G]`) and
`integral_lam_eq_integral_K` (`Code G`). `Regime` and `HasLocalLaw` suffice
for the identities; the Borel instance or the code only provide the
existence of the Stone 65 measure.

**Result 42 — the neighbours matter (`Pato.not_independent_of_neighbours`,
module IV).** In the sign model, for `0 < β ≤ 1/40000`, any `μ` with the
local law and any `ℓ`: `μ(A ∩ B₋)/μ(B₋) < μ(A ∩ B₊)/μ(B₊)`, both cylinders of
strictly positive mass (`measure_Bev_pos`, from `integral_ind_prescribed_ge`:
a prescription of signs on `t` has mass at least `(exp (−12β)/2)^|t|`).
Route: `K_ind_eq_pK` (`K ℓ 1_A U = pK β (d ℓ U)`, `d = 2 ∑_p t_p`, `|d| ≤ 12`),
`d_of_Bev_plus` (`12`), `d_of_Bev_minus` (`−12`), the joint identities
`measure_A_inter_Bplus`, `measure_A_inter_Bminus` from
`measure_inter_eq_integral_K`, and `conditional_above_half`,
`conditional_below_half`. At `β = 0` both frequencies are `1/2`
(`beta_zero_blind`). Two whole environments are compared: not eighteen
individual influences, not pairwise correlations; `K_ind_update_far` shows
that a link outside `star ℓ` does not change `K ℓ 1_A`.

**Result 43 — detection in the measure (`Pato.detect_in_measure`, module
IV).** Same setting with `0 < β`: for every `d' ≠ 12`, `pK β d' · μ(B₊) ≠ μ(A
∩ B₊)`. A rule omitting one incident face predicts `10` on `B₊` and is
refuted; `detect_pointwise` is the pointwise form; `pK_injective` for `β >
0`; `pK 0 d = 1/2` makes the omission invisible at `β = 0`.
`duck_at_regime_edge`: the strict ordering of Result 42 at `β = 1/40000`
exactly for `μsign`, the Stone 65 measure of the sign model.

**Result 44 — the increment under a block (`wilsonAction_updF_sub`, module
V).** For every `G`, `χ`, a finite family `e` with origins in `[−d, d]⁴` and
`2(d + 1) + 1 ≤ L`: `wilsonAction χ (updF (qLink L ∘ e) V g) − wilsonAction χ
V = HΛ χ e (per …) − HΛ χ e (per L V)`; `image_toTorus_FΛ`,
`toTorus_injOn_FΛ` (the faces of `FΛ` reach the bases `x − e_j`, hence `2d +
3` and not `2d + 1`; `inBoxZ_sub_e`). Injectivity of `e` is not needed by
this lemma. The threshold is sufficient; no optimality is claimed. For
`two`: `card_FΛ_two = 11`, `Hloc_add_Hloc_two`. The separate bounds
`0 ≤ HΛ ≤ 12 · |ι|` use `|χ| ≤ 1` (`HΛ_nonneg`, `HΛ_le`).

**Result 45 — the block law (`integral_eq_integral_KΛ`, module V).** With
the hypotheses of Result 41, finite `ι`, injective `e` and `IsLocal f s C`:
`∫ f dμ = ∫ KΛ μm β χ e f dμ`; `A_aΛ_mul_eq` (finite volume, `2(d + 1) + 1 ≤
L`), `integral_aΛ_mul_eq` (limit), `ZΛ_pos`; `KΛ_one_eq` (`KΛ (one ℓ) = K
ℓ`), `FΛ_one`, `HΛ_one`; `integral_mul_eq_integral_mul_KΛ`. The block is
replaced jointly.

**Result 46 — the kernel is a probability (`ker_isProbabilityMeasure`,
module VI).** Under `Regime β χ`, for every finite `e` (no injectivity) and
every `U`, `ker μm β χ e U` is a probability measure; a theorem used by
`haveI`, not a global instance. `measurable_ker`, `integral_ker` (`∫ f d(ker
e U) = KΛ e f U` for measurable `f`, an identity of Bochner integrals, no
integrability claimed), `ker_apply_eq`.

**Result 47 — invariance (`bind_ker_eq`, module VI).** With `Regime`, `HasLocalLaw` and an injective finite block: `μ.bind (ker μm β χ e) = μ`. `hasLocalLaw_bind_ker` gives the
local laws of the bound measure from Result 45 on indicators; the uniqueness
of Stone 65 (`HasLocalLaw.unique`) gives the equality. `measure_eq_lintegral_ker`:
`μ B = ∫⁻ U, ker e U B ∂μ` for every measurable `B`.

**Result 48 — exterior measurability (`measurable_ext_ker`, module VI).**
With `Measurable χ` (not the full regime), for finite `e` and measurable `B`,
`U ↦ ker μm β χ e U B` is `Measurable[extσ e]`; `extσ_le`, `ker_fillOut`,
`updF_fillOut_restOut`; `ker_inter_ext`: `ker e U (E ∩ B) = 1_E U · ker e U B`
for `E` exterior. The printed type does not show the σ-algebra; the source
has `Measurable[extσ e]`.

**Result 49 — the DLR identity (`measure_inter_eq_lintegral_ker`, module
VI).** With `Regime`, `HasLocalLaw` and an injective finite block, for every `E` with
`MeasurableSet[extσ e] E` and every measurable `B`: `μ (E ∩ B) = ∫⁻ U in E,
ker μm β χ e U B ∂μ`. `E` and `B` are not interchangeable; `B` is any
measurable event; the Stone 65 measure satisfies the identity for every
finite set of links (`finite_DLR`, `code_fixed` among the external bridges
P1–P8 of the construction, not in the tree).

**Result 50 — consistency (`KΛ_KΛ_of_subset`, module VI).** Under `Regime β
χ`, for injective `e`, `e'` with `e' ∘ j = e`, measurable `f` with `|f| ≤ C`
and any `U`: `KΛ e' (KΛ e f) U = KΛ e' f U`; `P_P_of_subset` (absorption, by
Fubini), `bΛ_eq_bΛ_mul_ratio`, `ratio_updF`. Pointwise; no `HasLocalLaw`; the
order matters. The finset version (`finite_nested`) is P3 of the
construction.

### Hypotheses, exactly as elaborated

| Hypothesis | Where it enters | Where it does not |
|---|---|---|
| `[Group G]` | Wilson words, energies and theorems 39 and 41–50 (specialized to signs in 42–43) | `updF` and Result 40 |
| Measurable structure on `G` | Result 40 needs `[MeasurableSpace G]`; Results 41, 45–50 also use measurable multiplication and inversion, as does the sign model | the increment identities 39 and 44 |
| `μm : Measure G`, `[SigmaFinite μm]`, `[IsProbabilityMeasure μm]` | Result 40, the Wilson integral and kernel results and consistency (the sign model fixes its base law) | the algebraic identities 39 and 44; the definition of `piLaw` does not itself require normalization |
| `Regime β χ` | Results 41, 45, 46, 47, 49, 50; Results 42–43 use positive β up to 1/40000 in the sign model | Results 39, 40, 44; Result 48 requires measurability of χ, not the full regime |
| `HasLocalLaw μm β χ μ` | Results 41, 42, 43, 45, 47, 49 | Results 39, 40, 44, 46, 48, 50 |
| injectivity of the family | Results 40, 45, 47, 49, 50 | Results 44, 46, 48 |
| torus side `L` | `2 ≤ L` in 39, `2d + 3 ≤ L` in 44; `2d + 1 ≤ L` for the auxiliary window coincidence | no side-length parameter in 40 or in the limiting identities |
| `[StandardBorelSpace G]` / `Code G` | specializations to the Stone 65 measures `muInf` / `lam` | the identities for a given `μ` with the local law |
| the sign model (`ℤˣ`, `signLaw`, `signChar`) | module IV only (Results 42, 43) | modules I–III, V, VI |

## 2. The route, as formalized

1. **Geometry (I).** The six incident faces of a link are listed
   explicitly and characterized (`mem_incident`); `card_incident = 6`;
   `Hloc` depends only on `star ℓ`. The torus bridge: `word_per` is exact
   for every `L`; for `L ≥ 2` the projection is injective on `incident ℓ`
   and onto `plaquettesUsingLink (qLink L ℓ)`; the increment identity
   follows by cancellation of the non-incident faces.
2. **Replacement (II).** `updF` with its measurability; the product
   resampling by `Measure.pi_eq` (every product of measurable rectangles
   has the right measure under the push-forward); `P` and its calculus; the
   window coincidence from the injectivity of `qSite` on the box
   (`qSite_injOn_box`, `qLink_injOn_box`).
3. **One link (III).** At finite volume, the resampling of the torus link
   turns `A_L (aW · f)` into `A_L (aW · P f)` because `aW` cancels the
   incident Wilson weight (`aW_gibbsWeight_update`); the limit uses the
   locality of `aW · f` and `aW · P f` and the Stone 65 convergence; the
   normalized rule `K` is obtained by multiplying by `bW` and dividing by
   `Z`.
4. **The sign model (IV).** `word_update_sign` (`word p (U[ℓ ← u]) = u ·
   word p (U[ℓ ← 1])` for incident faces); `d`, `pK`; the law in the
   measure from `measure_inter_eq_integral_K`; the positive mass of finite
   prescriptions; the strict inequalities for `β > 0` and the blindness at
   `β = 0`; the Stone 65 measure at `β = 1/40000`.
5. **Blocks (V).** `FΛ` as a union; the torus faces of the block as the
   injective image of `FΛ` under `2(d + 1) + 1 ≤ L`; the block versions of
   steps 1 and 3 with a joint replacement; the two-link example.
6. **The kernel and DLR (VI).** `ker` as a probability kernel integrating to
   `KΛ`; `μ.bind (ker e)` has the local laws, hence equals `μ`; the
   exterior σ-algebra and the factorization of the indicator of an exterior
   event out of the kernel; the DLR identity; the absorption of base
   replacements and the consistency of nested blocks.

## 3. The modules and their declarations

**272 declarations** in the six modules (228 `theorem`, 21 `def`, 19
`noncomputable def`, 1 `abbrev`, 2 `instance`, 1 `scoped instance`); **272**
in-file `#print axioms` commands, exactly one per declaration, at the end of
each module; **271** lines recognized by the textual count of the README,
whose regex does not match the `scoped instance` line. No `structure` is
declared, so no generated names are involved.

| Module | Lines | Declarations | README regex | `#print axioms` |
|---|---:|---:|---:|---:|
| `WilsonIncidentGeometry` (I) | 523 | 42 (31 `theorem`, 9 `def`, 1 `abbrev`, 1 `instance`) | 42 | 42 |
| `WilsonProductResampling` (II) | 405 | 31 (27 `theorem`, 3 `noncomputable def`, 1 `instance`) | 31 | 31 |
| `WilsonSingleLinkLaw` (III) | 518 | 47 (42 `theorem`, 1 `def`, 4 `noncomputable def`) | 47 | 47 |
| `WilsonSignResponse` (IV) | 590 | 58 (49 `theorem`, 4 `def`, 4 `noncomputable def`, 1 `scoped instance`) | 57 | 58 |
| `WilsonBlockLaw` (V) | 626 | 57 (48 `theorem`, 5 `def`, 4 `noncomputable def`) | 57 | 57 |
| `WilsonDLRSpec` (VI) | 465 | 37 (31 `theorem`, 2 `def`, 4 `noncomputable def`) | 37 | 37 |
| total | 3,127 | 272 | 271 | 272 |

The per-module kinds are counted in the sources (one declaration keyword per
line) and agree with the QA1 matrix; the authoritative per-declaration record
(name, kind, file and line, printed type, axioms, audit modality) is the QA1
declaration matrix
[`docs/audits/stone66/reports/66_QA1_DECLARATION_MATRIX.tsv`](../audits/stone66/reports/66_QA1_DECLARATION_MATRIX.tsv)
(272 data rows). Imports: module I imports
`LatticeGauge.LocalIntegralRepresentation`, `LatticeGauge.LocalGeometry` and
`LatticeGauge.PlaquetteActivity`; module II imports the first two; module III
imports I and II; modules IV and V import III; module VI imports V (the sign
module is a leaf, not imported by VI). The six globs were appended to the
single globs line of `Phase3/lakefile.toml` (140 → 146); no earlier module,
workflow, dependency pin or document was changed by the scientific commit.
Two register changes were made at promotion, both authorized by the
construction tape: the `StandardBorelSpace ℤˣ` instance of module IV is
`scoped` (no new global instance on `ℤˣ`), and `ker_isProbabilityMeasure` is
a `theorem` (its hypothesis `hR` is an explicit datum; the proof is used
locally by `haveI`). The 324 printed types and axiom lists of the
feasibility essay (272 of the core and 52 of the external tests) were
verified unchanged by the constructor's probe.

## 4. Interfaces, control cases and limits

- **Consumed from Stone 65 and earlier:** `Regime`, `HasLocalLaw`,
  `HasLocalLaw.unique`, `HasLocalLaw.isProbabilityMeasure`, `muInf`,
  `hasLocalLaw_muInf`, `lam`, `hasLocalLaw_lam_of_code`, `integral_eq_ω`,
  `tendsto_Aseq`, `integral_ind`, `integrable_of_isLocal`, `IsLocal`,
  `IsLocalEvent`, `ind`, `InBoxZ`, `exists_box`, `qSite`, `qLink`, `per`, `e`
  (Stones 64–65); `plaquette`, `wilsonAction`,
  `wilsonAction_eq_sum_localPlaquetteAction`, `admissiblePlaquettes`,
  `localPlaquetteAction`, `plaqLinkSet`, `plaquettesUsingLink`,
  `configMeasure`, `gibbsWeight`, `realZ`, `gibbsExpectation` (the torus
  model); `signLaw`, `signChar` (Stone 62). Nothing consumed is modified.
- **Control cases (external, not in the tree):** the constructor's tests
  T1–T10 (52 declarations: the six faces and the eighteen neighbours; the
  window coincidence for `L = 4` and the failure of the global equality at
  the copy `4 e₀`; the increment with the real action, at a seam origin and
  with a distant change that alters the action but not the increment; a
  Dirac base; the three routes to C and D; `d = 12`, `−12`, `0`; the omitted
  face at `β = 1/40000`; the positive masses; the eleven faces and the
  double-counting values `12` and `14`; the empty block, idempotence,
  nested blocks, an exterior event and a non-local event), the probe of 324
  names and the eight bridges P1–P8 of the coordination (the DLR identity
  for the Stone 65 measure on any finset of links; the fixed point of `lam`
  under a code; nested finsets; the deleted face giving `10` and violating
  the joint identity; the non-local event `Neg` as an exterior factor of the
  origin link; one pair of configurations with the exact global change `12`,
  the unchanged remote star and equal increments for every distant
  replacement), all closing on first execution except P4 (a one-line
  elaboration repair in a private copy); the auditor's tests v0–v9 (164
  items) and its probe `V5_A1.lean` (injectivity of the faces of a two-link
  block in `L = 4`); the reviewer's arithmetic in Python. None of these is a
  theorem of the repository.
- **Limits of the model (as stated by the auditors and the coordination):**
  the Wilson DLR conclusion assumes `Regime` and the prescribed local laws;
  the individual hypotheses vary as in §1. The sign model is a witness, not a general
  statement; no uniqueness among DLR solutions, no independence of boundary
  conditions, no mixing or forgetting rate, no dynamics, no gauge statement,
  no spectral gap, no continuum limit; `HasLatticeMassGap` unchanged
  (`not-formalized`); the Stone 62 periodic obstruction unchanged; the
  the side-length thresholds are sufficient, with no claim of optimality.
  The coordination's `2d + 2` argument for distinct bases (checked by Kimi)
  and the external `S₃` examples are not theorems of Stone 66.

## 5. Kernel certificates, CI and the comment correction

- The six modules carry 272 in-file `#print axioms` commands (42 + 31 + 47
  + 58 + 57 + 37; one per declaration); the library carries 1,289 in-file
  commands at `74a4ed73…`, at `04dd3f2b…` and at `2366e4dd…` (1,017 + 272).
  Of the 272 new outputs, **254** report the full triple `[propext,
  Classical.choice, Quot.sound]`, **10** report `[propext, Quot.sound]`, **1**
  reports `[propext]` and **7** depend on no axiom; all are subsets of the
  three admissible axioms, none contains `sorryAx`; the twelve principal
  declarations (Results 39–50) report the full triple. The 1,017 earlier
  outputs are unchanged in name, module, line and list (the readers compare
  by name, module and line, not by global position in the log). The
  constructor's external certificates (52 test declarations, the eight
  bridges, the probe of 324 names) and the auditor's own certificates are
  not added to the 1,289.
- The CI runs emit **1,292 axiom outputs = 1,289 of the build + 3 of the
  workflow step** on the Version 49–51 capstones, for **1,290 distinct
  names** (two of the three workflow outputs repeat names already certified
  by the build; `LatticeGauge.logPartition_eq_tsum_unrooted` adds a name);
  26 outputs have the empty list (19 inherited, 7 new). The workflow itself
  tests nominally only the three names of its dedicated step; the 38
  `main_results` of the Version 65 inventory and the 50 of this
  consolidation (the 38 plus the twelve new principal names) were
  cross-checked against the logs by the coordination's readers outside the
  workflow (38/38 at the integration, 50/50 at the correction and at this
  consolidation); nothing in the workflow was modified.
- Hygiene in the modules: 114 inherited build warnings (unchanged since
  Version 50), none in the six new modules; no `sorry`, `admit`,
  `native_decide`, `set_option`, `axiom`, `unsafe`, `implemented_by` or lint
  suppression in the code (the words occur only in the hygiene line of the
  headers); unused section instances are omitted with `omit … in` of exact
  scope.
- Publication protocol: one candidate commit over the then-current `main`
  (the Version 65 snapshot `eb0a3d86…`), delivered as a verifiable git
  bundle; the QA1 audit with its addendum A1 and the adversarial reading with
  its errata C1 before publication, with the constructor's addendum 66-A-C1
  and errata 66-L-C1 received before the push; push of the audited commit, a
  non-draft pull request, `build-phase3` green on the pull-request head, a
  normal merge with the head SHA locked (no squash, no rebase), and
  `build-phase3` green again on `main` at the merge commit. The comment
  correction followed the same protocol in a separate pull request from the
  scientific merge.

| Step | Commit | PR | PR run (`build-phase3`) | Merge commit on `main` | `main` run |
|---|---|---|---|---|---|
| scientific integration | candidate `74a4ed7325f6dee9fdf504b55064fd99360def15` | [#64](https://github.com/consensusframework/yang-mills-mass-gap/pull/64) | [556](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/50530393034) (id 50530393034, job 155915359567; checkout of the provisional merge `adf9fb4ef6cb6268be03e5d5cb78833cf14825f8`, parents `eb0a3d86…` and `74a4ed73…`, tree of the candidate) | `04dd3f2b2911fc7c161145b548f45f7f9ba27fc4` (parents `eb0a3d86…`, `74a4ed73…`; trees of the candidate) | [557](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/50531645598) (id 50531645598, job 155919264220; checkout `04dd3f2b…`) |
| comment correction (D-1 of the coordination) | `eea34f9cf4c43de6e468526c0a22c824caefea55` (single parent `04dd3f2b…`) | [#65](https://github.com/consensusframework/yang-mills-mass-gap/pull/65) | [558](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/50537075945) (id 50537075945, job 155936289121; checkout of the provisional merge `610e418792bb73676a45b72de8a1446d348f9dcb`, parents `04dd3f2b…` and `eea34f9c…`, tree of the head) | `2366e4dda7ef3be1e005ad18ee0463e62a3c0a2c` (parents `04dd3f2b…`, `eea34f9c…`; trees of the head) | [559](https://github.com/consensusframework/yang-mills-mass-gap/actions/runs/50538656107) (id 50538656107, job 155941217662; checkout `2366e4dd…`) |

Custody note: the pull-request runs are associated with the heads
`74a4ed73…` and `eea34f9c…`, but their effective checkouts were the
provisional merge commits `adf9fb4e…` and `610e4187…`, as recorded in the
job logs read by the publishing instance, which fetched those objects
through `refs/pull/64/merge` and `refs/pull/65/merge` and verified locally
that their parents are the base and the head, in that order, and their root
trees are the heads'; runs 557 and 559 compiled the definitive merges
themselves. All four runs: `Build completed successfully`; the dependency
manifest `c376bbe9…1227` recorded and verified after the resolution and after
the build, the nine dependencies checked out at the recorded revisions, no
`lake update`, the toolchain `leanprover/lean4:v4.15.0`; **146 `LatticeGauge`
modules built, 146 distinct names, 0 replayed** (the dependencies came from
the Mathlib cache, 9 external `Built` lines and no external replay); 0
errors; 114 warning blocks, all in `LatticeGauge/`, none in the six new
modules, none from dependencies, identical as a multiset to the QA1-65
baseline and to the Version 65 CI (run 555); 1,292 axiom outputs, 1,290
names, all admissible, no `sorryAx`. All four CI maps coincide. Restricted
to the 1,289 in-file names, they agree with the QA1 and constructor clean
builds; the three extra outputs are specific to CI. The project warning
multisets agree throughout. The logs of runs 556 and 557 are preserved in
`docs/audits/stone66/packages/STONE66P_evidence.zip`; the logs of the
comment-correction runs are in the constructor's D-1 package, cited by the
consolidation record and not in the tree.

**The comment correction (D-1 of the coordination).** One editorial
imprecision was observed after the audit (the QA1 report's D-1; the
coordination's reading L-C1; the constructor's errata 66-L-C1): the docstring
of `measure_inter_eq_integral_K` in module III displayed the identity as
`μ (A ∩ B) = ofReal (∫ 1_B · K ℓ 1_A dμ)`, while the statement takes `.toReal`
on the measure of the intersection and equates it to a real integral. The
audited candidate was preserved exactly through the scientific merge; the
comment was corrected afterwards by the patch proposed by the coordination
(`D1.patch`, 915 bytes, SHA-256 `de1889a4…`), one line of
`WilsonSingleLinkLaw.lean` (line 442) reproducing the statement literally, in
the commit `eea34f9c…` over `04dd3f2b…`, merged as `2366e4dd…` with its own two
CI runs. The source blob changed (`30efa024…` → `f59623b5…`, 28,064 → 28,088
bytes; 518 lines before and after; +1/−1); the statements, proofs, imports,
commands and line numbers did not; the 1,289 certificates and the 114 warning
blocks are identical. The correction is not a re-audit: the auditors examined
`74a4ed73…`. This D-1 of the coordination coincides with the D-1 of the QA1
report.

Toolchain at `74a4ed73…`, `04dd3f2b…` and `2366e4dd…`: Lean `4.15.0`, Mathlib
`v4.15.0` (pinned in `Phase3/lakefile.toml`; resolved manifest
`Phase3/lake-manifest.json`, SHA-256
`c376bbe93b56fd85fde0a790889f721c578e2a710c300de77b9de8a0c8dc1227`, Mathlib
`9837ca9d65d9de6fad1ef4381750ca688774e608`); the library has 146 modules,
50,423 Lean source lines and 2,805 top-level declaration lines by the textual
count (2,534 at Version 65 plus the 271 lines of the six modules recognized
by the regex; the modules have 272 declarations and 228 theorems) — 2,805 is
not a number of theorems.

## 6. Relation to Versions 64 and 65

Version 64 gave the limit of every bounded local observable and the
probability of local events; Version 65 the unique measure with those
finite-window laws, together with `integral_eq_ω`, `HasLocalLaw.unique` and
the two existence routes (`muInf`, `lam`). Stone 66 consumes exactly these:
the convergence of torus means (`tendsto_Aseq`, `integral_eq_ω`) to pass the
finite-volume replacement identity to the measure, and the uniqueness to turn
the preservation of all local laws under the replacement kernel into the
equality `μ.bind (ker e) = μ`. The torus side of the argument uses the Stone
64 periodization `per` and the window coincidence in a box, with the
thresholds listed in §1. Nothing of Versions 64 and 65 is modified; the
statement of Version 65 that its uniqueness is of the extension of all local
laws, not among Gibbs states, remains true and is now made precise: the
measure satisfies the DLR identities of the Wilson specification, and the
converse (that every DLR solution has the local laws) is not proved.

## 7. Audits and review

Recorded, with hashes and provenance, in
[`docs/audits/stone66/`](../audits/stone66/README.md). Three kinds of
evidence with distinct scopes, plus the constructor's own report with the
addendum to its feasibility report and its errata, and the publication
report; none is specialized human mathematical review. No complementary
execution on a third platform was received for this stone, and Gemini did
not participate.

- **Construction (66-L) with the feasibility addendum 66-A-C1 and the errata
  66-L-C1** — the constructor's own report and corrections, preserved as the
  implementer's record, **not** an independent reproduction: the constructor
  executed Lean on its own bench on 2026-12-18/19 (the feasibility essay of
  gate 66-A on the Version 65 base: six production files and a test file,
  324 names in an integrator — 272 of production and 52 of tests — closing
  with 0 errors and 0 warnings in a clean recompilation; the promotion of the
  six modules with a directed build, the external controls T1–T10 redirected
  to the candidate, the probe of 324 names and the eight bridges P1–P8
  proposed by the coordination, P4 repaired in one proof line plus a comment
  in a private copy; one clean rebuild of the project in a fresh copy with
  146 modules built, 0 project replays, 1,332 dependency replays, 1,289
  certificates, 114 inherited warning blocks and 0 new). The addendum
  (66-A-C1, 2026-12-19, written before the construction as the tape
  required) confirms the five groups of the coordination's reading of the
  feasibility report (dependencies and domains — `converge`/`transfer` are
  the essay's own theorems resting on Stone 65, the support of `isLocal_P`,
  the two thresholds of the single-link identity and the `2d + 3` of blocks,
  the reach of `integral_ker`; interpretation — four distinct things: the
  measure, its DLR property, the consistency of kernels, the absence of a
  packaged structure; the reach of the tests; census and logs; attempts and
  records). The errata (66-L-C1, 2026-12-19) accepts four precisions of the
  coordination on the construction record: the `Built`/`Replayed` markers
  recounted by scope (146/0 of the project, 1,332 external replays, 114
  project warning blocks and 4,599 external ones; 0 in the six); the
  `gates` column of the A→L matrix as a snapshot taken while the full
  rebuild was running, completed by the final result; the working paths of
  the report mapped to the distributed paths of the package; the P4 repair
  restated; and the one-line docstring proposal read and verified in a
  scratch copy without being applied (later PR #65). Nothing concerns the
  proofs.
- **66-QA1 with its addendum A1** — reproduction by execution of the
  candidate `74a4ed73…` by a separate Claude instance (session model id
  `claude-fable-5-2` as the report declares; same model family as the
  constructor; prior exposure to Stones 60–65 declared, not blind; the
  dependencies at the nine manifest revisions, no project artefact reused).
  Reconstruction of the commit from the bundle in an isolated repository
  without remote; single integral `lake build` 2026-12-19, 13:54–14:10 UTC,
  993 s, exit 0, **146 modules built, 0 replayed**, 0 error lines, 1,289
  certificates audited by name and origin, 0 `sorryAx`, manifest identical
  before and after; 114 inherited warning blocks identical to the QA1-65
  baseline, none in the six modules; the census by the README method
  (50,423 / 2,805 / 1,289). Own tests v0–v9 in ten files (164 items: 111
  theorems, 26 definitions, 1 abbreviation and 26 anonymous examples; the 138
  named items with individual certificates in the triple), with conclusions
  frozen at 14:27:24 UTC before the second pass; by declaration of the
  candidate, **9 re-derived, 125 applied, 138 read** with their types printed
  (`66_QA1_DECLARATION_MATRIX.tsv`; of the 125, 111 by a dependency tracer
  and 14 by positive examples). Highlights: the eleven faces of `two` and the
  weight identity `bW(two 0) · bW(two 1) = bΛ two · exp (−β · h(shared
  face))` and an explicit sign configuration `U1` with shared-face energy
  2, for which the unnormalized weights differ at `β > 0` (`V5_not_product`);
  this is not a comparison of normalized laws; the sign of the exponent (`aW = exp (+β · Hloc)`)
  re-derived, the wrong sign failing; `Z` bounds re-derived; `K` fixing
  exterior functions and idempotent; the two masses and the normalization of
  the sign model re-derived; a block in the box `d = 1` with two distinct
  faces of the same torus image at `L = 3 = 2d + 1` and injectivity at `L =
  5 = 2d + 3`; the kernel's total mass re-derived; the optional challenge
  (one perpendicular neighbour changed, the six faces kept: the local field
  `12 → 8`, two cylinders of positive mass with conditional frequencies `pK
  β 8` and `pK β 12`, strictly ordered for `β > 0` and equal at `β = 0` — a
  local field, not a decay rate). Verdict `PASS NO ESCOPO` on every axis and
  globally, 0 defects, three documentary observations (D-1 the docstring
  with `ofReal`, corrected by PR #65; D-2 the scope of "146/0" in the
  construction report, taken up by the errata 66-L-C1; D-3 the pending gates
  column of the matrix, likewise), five observations (O-1 the name `W66.P`
  next to `LocalLimit.P` and `range_one` under `open Finset`; O-2 the sign
  module is a leaf; O-3 idempotence of `P` and `KΛ` holds without
  measurability or bound, the consistency theorem asking for them because
  the proper inclusion uses Fubini; O-4 the headers carry no model
  identifier; O-5 the README of the candidate still described Version 65, a
  matter for this consolidation) and limitations of the audit (138
  declarations only read; "applied" measured by presence in a dependency
  closure; counterexamples as instances; type equality textual; the
  signature not authenticated). The addendum A1 (2026-12-19) keeps the
  verdict and the matrix 9/125/138, corrects five of its own formulations
  (the count of D and O items, the composition and certification of its
  164 items — 138 named, 26 anonymous examples —, the four reproduction
  rows added after the freeze, the reading of V3/V5, the reach of V9), and
  compiles unchanged the coordination's probe `V5_A1.lean` (SHA-256
  `b0941036…`): four counts by `decide` and the injectivity of the faces of
  a two-link block in `L = 4` (six certificates: one `propext`, five triples;
  rc=0, 0 errors, 0 warnings, 0 `sorryAx`), which verifies injectivity in
  that case and does not formalize the equality of increments there.
- **66-K-ADV with its errata C1** — adversarial review by **Kimi (Moonshot
  AI)**, a different model family, by reading and mathematical analysis of
  the six modules in full and of the interfaces consumed, with own custody
  checks (the base pack and the bundle reconstructed, the trees recomputed,
  the six sources byte-identical to the blobs of `C`, the commit object read
  with its SSH signature present and not authenticated) **without any Lean
  execution** (no toolchain in its sandbox; the 272 `#print axioms` commands
  counted textually; numerical checks in Python); prior exposure to Stones
  58–65 declared, not blind; time stamps as declared (sandbox UTC+8; issued
  2026-12-19 about 14:20 UTC). Eight axes (the incidence geometry and the
  action identity; the product resampling; the Wilson weight and the
  single-link law; the two-sign model; the block law; the probability
  kernel; the exterior σ-algebra and the DLR identity; composition and
  absorption), a matrix of the dangerous alternatives tried and where each
  is blocked (a non-injective block; the wrong sign of the exponent; faces
  counted twice; `E` only globally measurable), and an optional challenge:
  a particular non-exterior `E` violates the identity for the Version 65
  sign measure (see the corrected lower bound below). No question
  of merit; the overstatements of the headers read as "do not claim" rather
  than "deny". Verdict `PASS NO ESCOPO`. One errata (C1, same instance,
  prompted by the coordination's tape, issued 2026-12-20 about 00:40 UTC)
  confirms its four groups and rectifies the **report**, keeping the
  verdict: the one-unit margin (the universal barrier `2d + 2` for distinct
  bases is an external improvement; `C` is correct with the sufficient
  condition `2d + 3`; two overstated "exactly" withdrawn); the challenge's
  rounding (the safe bound: a discrepancy greater than
  `99940009/399940000 > 0.24988`; at `β = 0` the control gives `1/2` against
  `1/4` exactly); the non-commutative test completed with its own
  computations in `S₃` (the order of the factors matters; `L = 1` fails in
  `S₃` and survives in the abelian case); one factual correction (the
  configuration file is `Phase3/lakefile.toml`). For the two-link block
  `two` of `C`: twelve incidences, eleven distinct faces, and five images in
  `L = 1` by an external count; the `d = 1` blocks examined by the reviewers
  are different blocks with twelve faces. The hashes of the review and of
  the errata were measured by the coordination on reception.
- **66-P** — the publication report of the constructing/publishing instance
  (a custody record, not an audit), with the operational package of the two
  CI logs, the Git reconstruction, the GitHub state and rules read through
  the API (the ruleset `22341147` of `main`: pull request required, merge
  method only, thread resolution required, the check `build-phase3` required
  with the strict policy; the branch-protection endpoint answered 403 for the
  session's credential, a limitation recorded and not circumvented), the
  coordination's readers with their outputs (PASS on the custody and on the
  Version 65 CI log of run 555, on the two clean builds before the push and
  on the two CI logs; 1,292 outputs, 1,290 names, 114 blocks on each CI log;
  the two certificate maps and warning multisets byte-identical). The
  posted body of PR #64 differs from the file prepared by the coordination
  only by an attribution footer appended on publication. The Release
  `zenodo-v65` was published (2026-12-18T20:26:43Z) before the 66-L build. Its snapshot is the base of Stone 66.
- **GPT Astra / Can** — scientific architecture and review: the tapes 66-A
  (feasibility: the question, the route from the torus increment to the
  measure, the controls C0–C2 and the Python control of the sign model),
  66-L with 66-A-C1 (construction), 66-L-C1 (precisions), 66-P
  (integration), the D-1 correction and this consolidation; the eight Lean
  bridges P1–P8 proposed to the constructor and the probe `V5_A1.lean`
  proposed to the auditor; the readers, reference files and validation
  scripts used by the publication, the correction and the consolidation; the
  observations that prompted the reviewer's errata, the auditor's addendum
  and the constructor's addendum and errata; the one-line comment patch; no
  Lean build of its own.

## 8. Version records

For Version 65 the two publication statuses have different sources and are
kept apart: the **GitHub** state was read through the GitHub API by the
construction, publishing and consolidating sessions; the **Zenodo** state is
recorded as stated in the release notes asset of the GitHub Release and as
informed by the coordinator, the sessions not having consulted Zenodo. The
Version 65 DOI is recorded as **reserved**, not as a published deposit. The
rows through "Stone 66" are the record at the Stone 66 consolidation
(2026-12-19), kept as written; the last row was added on 2026-12-21 by the
Stone 67 consolidation.

| Step | Record |
|---|---|
| Version 61 (the most recent Zenodo record recorded as published) | commit `ecc2e892f86ee37575785ac92c654ff510534381` (merge of PR #49), tag `zenodo-v61`, GitHub Release published on 2026-12-01 (`published_at` 2026-12-01T12:16:08Z, four assets), Zenodo version DOI [10.5281/zenodo.24659882](https://doi.org/10.5281/zenodo.24659882) published as informed by the coordinator and stated in the Release body (see `docs/stone62/RESULTS.md` §8). The deposit contains Stones 52–61 |
| Versions 62, 63 and 64 | tags `zenodo-v62` (→ `57893cf2…`, Release of 2026-12-15, DOI 10.5281/zenodo.25234588 reserved), `zenodo-v63` (→ `509d79a3…`, Release of 2026-12-16, DOI 10.5281/zenodo.25293498 reserved) and `zenodo-v64` (→ `465911cc…`, Release of 2026-12-17, DOI 10.5281/zenodo.25322874 reserved), each with four assets, as recorded in `docs/stone65/RESULTS.md` §8 |
| Version 65 (the most recent GitHub Release) | commit `eb0a3d86b65997e0971ceb4255003e9e7c29ba49` (merge of PR #63, the editorial correction after the consolidation of Stone 65 at `5f488d0b…`, PR #62; Stone 65 itself integrated at `d947cf40…`, PR #60, and corrected in three comment lines at `e971784b…`, PR #61), tag **`zenodo-v65`** (simple tag → `eb0a3d86…`), **GitHub Release** [`zenodo-v65`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v65) published by the coordinator on 2026-12-18 (`draft = false`, `published_at` 2026-12-18T20:26:43Z; read through the GitHub API by the Stone 66 construction, publication and consolidation sessions) with four assets (`yang-mills-mass-gap-zenodo-v65.zip`, 4,600,806 bytes, digest `sha256:0ae2cd1b…997d`; `RELEASE_NOTES_PEDRA65.md`, 31,102 bytes, `f52cb845…2c27`, in the final editorial revision by the coordinator; the reserved DOI was already present in the preliminary notes; `MANIFEST_v65.txt`, 59,432 bytes, `9a0f0796…e9a4`; `SHA256SUMS.txt`, 275 bytes, `11359b9c…5c9d`, updated with the notes; sizes and digests as reported by the API); **Zenodo** version DOI [10.5281/zenodo.25392041](https://doi.org/10.5281/zenodo.25392041) (concept DOI 10.5281/zenodo.17397622) cited in the release notes asset as reserved and recorded as **reserved**, as informed by the coordinator on 2026-12-18 — its publication on Zenodo was not confirmed by the materials of this consolidation and is not inferred from the Release. The snapshot contains Stones 52–65 and the committed dependency manifest, and not Stone 66 |
| Stone 66 | **integrated** on `main` at `04dd3f2b…` (2026-12-19, PR #64, from the audited candidate `74a4ed73…`), audited (QA1 2026-12-19 with its addendum A1), reviewed (Kimi, 2026-12-19 about 14:20 UTC, by reading, with its errata C1 of 2026-12-20 about 00:40 UTC) and CI-verified (runs 556 and 557); one docstring line corrected at `2366e4dda7ef3be1e005ad18ee0463e62a3c0a2c` (PR #65, runs 558 and 559); **at consolidation on 2026-12-19: no tag or Release, no published deposit confirmed** (no `zenodo-v66` tag or Release exists at consolidation time, as read through the GitHub API; the reserved Version 66 DOI was not in the consolidation package); Version 65 is the most recent GitHub Release and Version 61 the most recent Zenodo record recorded as published. Stone 66 is cited by its commits. The documentary merge was `6e3ae9925a9d031e9dc54370ae593d071061d1d1` ([PR #66](https://github.com/consensusframework/yang-mills-mass-gap/pull/66), runs 560 and 561); the release snapshot is a separate step |
| Version 66 and Stone 67 (added 2026-12-21) | after the consolidation above, the editorial correction `d0a907e83905381a95f6d43c9916cc1ea24b8d6d` (merge of PR #67; root tree `6249764d…`, `Phase3/` tree `b047f9fe…`, 146 modules) became the **Version 66** snapshot: tag `zenodo-v66` (simple tag → `d0a907e8…`), **GitHub Release** [`zenodo-v66`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v66) published by the coordinator on 2026-12-20 (`draft = false`, `published_at` 2026-12-20T18:57:49Z; read through the GitHub API by the Stone 67 construction, publishing, correcting and consolidating sessions) with four assets (`yang-mills-mass-gap-zenodo-v66.zip`, 5,372,702 bytes, digest `sha256:b650600e…939d`; `RELEASE_NOTES_PEDRA66.md`, 33,489 bytes, `bf463180…bb9d`; `MANIFEST_v66.txt`, 63,179 bytes, `c015cbc4…5065`; `SHA256SUMS.txt`, 275 bytes, `8b98dd78…f2ea`; sizes and digests as reported by the API); **Zenodo** version DOI [10.5281/zenodo.25428698](https://doi.org/10.5281/zenodo.25428698) (concept DOI 10.5281/zenodo.17397622), record [zenodo.org/records/25428698](https://zenodo.org/records/25428698) **published**, as informed by the coordination, which checked the public record (date displayed 2026-12-19); the release notes asset calls the DOI reserved as of its packaging. The snapshot contains Stones 52–66 and the committed dependency manifest, and not Stone 67. **Stone 67** was integrated on `main` at `10ae205c…` (2026-12-21, PR #68, from the audited candidate `b30f4bce…`), corrected in 45 comment lines at `a0500892…` (PR #69), audited, reviewed and CI-verified (runs 564–567), with no tag or GitHub Release at its consolidation on 2026-12-21 and no v67 DOI in the consolidation materials; see `docs/stone67/RESULTS.md` §8 |
