/-
# Stone 66 (VI) — The Wilson kernel of a block, invariance of the measure and the DLR identity

Scientific architecture: GPT Astra / Can (tape 66-A, feasibility; tape 66-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W66_DLR.lean`
(gate 66-A, 2026-12-18). Base: commit eb0a3d86b65997e0971ceb4255003e9e7c29ba49 (Version 65).

## The question

Is the joint replacement of Stone 66 (V) a probability kernel that leaves every solution of the Version 65
local laws invariant, and does it give the conditional law of the block given the exterior?

## The statement

For an injective block `e : ι → ZLink` and `U : Ω G`:

* **F1.** `ker μm β χ e U : Measure (Ω G)`, the law of `updF e U g` with `g` drawn from `piLaw μm ι` weighted
  by `dens = bΛ (updF e U g) / ZΛ U`: a probability measure when `Regime β χ` (`ker_isProbabilityMeasure`, a
  theorem since `hR` is an explicit datum, used locally by `haveI`), measurable in `U` (`measurable_ker`),
  integrating measurable `f` to `KΛ e f U` (`integral_ker`, an identity of Bochner integrals, no
  integrability claim), with `ker e U B = ofReal (KΛ e 1_B U)` (`ker_apply_eq`).
* **F2.** `hasLocalLaw_bind_ker`: `μ.bind (ker e)` has the Version 65 local laws whenever `μ` has them;
  by the uniqueness of Stone 65, **`bind_ker_eq`**: `μ.bind (ker μm β χ e) = μ`. `measure_eq_lintegral_ker`:
  `μ B = ∫⁻ U, ker e U B ∂μ` for every measurable `B`.
* **F3.** `extσ e`: the σ-algebra on `Ω G` induced (`comap`) by the restriction to the links outside
  `range e`; `measurable_ext_ker` (`U ↦ ker e U B` is `extσ`-measurable); `ker_inter_ext`
  (`ker e U (E ∩ B) = 1_E U · ker e U B` for `E` exterior); **`measure_inter_eq_lintegral_ker`**: for every
  `μ` with `HasLocalLaw`, every measurable `B` and every `E` measurable for `extσ e`,
  `μ (E ∩ B) = ∫⁻ U in E, ker e U B ∂μ`.
* **F4.** `P_P_of_subset` (absorption of base replacements) and **`KΛ_KΛ_of_subset`**: for injective `e`, `e'`
  with `range e ⊆ range e'` (witnessed by `j` with `e' ∘ j = e`) and bounded measurable `f`,
  `KΛ e' (KΛ e f) = KΛ e' f` pointwise, without any `HasLocalLaw` hypothesis.

## What is and is not claimed

The DLR identity is the integral form above, for the σ-algebra `extσ e`; it is not an identification with
Mathlib's `condExp`, and it attributes no ratio of masses to an individual exterior of probability zero. The
invariance proved is invariance under the replacement kernel; translations are treated in Stone 65. A
hypothetical second solution of the DLR identities does not come with `HasLocalLaw`: uniqueness of the Gibbs
measure for this specification is open. No general gauge statement, no spectral gap, no continuum limit.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import LatticeGauge.WilsonBlockLaw

open MeasureTheory Finset
open scoped ENNReal

namespace LatticeGauge.LocalLimit.Ext.W66

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}
variable {ι : Type*} [Fintype ι]

theorem KΛ_nonneg (hR : Regime β χ) (e : ι → ZLink) {f : Ω G → ℝ} (hf : ∀ U, 0 ≤ f U) (U : Ω G) :
    0 ≤ KΛ μm β χ e f U := by
  unfold KΛ
  exact div_nonneg (P_nonneg μm e (fun V => mul_nonneg (bΛ_pos e V).le (hf V)) U) (ZΛ_pos μm hR e U).le

/-! ## F1 — the kernel as a measure-valued function -/

/-- The density of the block replacement (as an `ℝ≥0` function of the draw). -/
noncomputable def dens (β : ℝ) (χ : G → ℝ) (e : ι → ZLink) (U : Ω G) (g : ι → G) : NNReal :=
  (bΛ β χ e (updF e U g) / ZΛ μm β χ e U).toNNReal

theorem dens_coe (hR : Regime β χ) (e : ι → ZLink) (U : Ω G) (g : ι → G) :
    ((dens μm β χ e U g : NNReal) : ℝ) = bΛ β χ e (updF e U g) / ZΛ μm β χ e U := by
  unfold dens
  rw [Real.coe_toNNReal]
  exact div_nonneg (bΛ_pos e _).le (ZΛ_pos μm hR e U).le

theorem measurable_dens (mχ : Measurable χ) (e : ι → ZLink) :
    Measurable fun q : Ω G × (ι → G) => dens μm β χ e q.1 q.2 := by
  unfold dens
  refine Measurable.real_toNNReal ?_
  refine Measurable.div ?_ ?_
  · exact (measurable_bΛ mχ e).comp (measurable_updF e)
  · rw [show (fun q : Ω G × (ι → G) => ZΛ μm β χ e q.1) = (ZΛ μm β χ e) ∘ Prod.fst from rfl]
    exact (measurable_P μm e (measurable_bΛ mχ e)).comp measurable_fst

/-- **The kernel**: the law of `U[e ← g]` under the weighted product law of `g`. -/
noncomputable def ker (β : ℝ) (χ : G → ℝ) (e : ι → ZLink) (U : Ω G) : Measure (Ω G) :=
  ((piLaw μm ι).withDensity fun g => ((dens μm β χ e U g : NNReal) : ℝ≥0∞)).map (fun g => updF e U g)

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem ker_apply (e : ι → ZLink) (U : Ω G) {B : Set (Ω G)} (hB : MeasurableSet B) :
    ker μm β χ e U B
      = ∫⁻ g, ((fun g => updF e U g) ⁻¹' B).indicator (fun g => ((dens μm β χ e U g : NNReal) : ℝ≥0∞)) g
          ∂(piLaw μm ι) := by
  unfold ker
  rw [Measure.map_apply (measurable_updF_right e U) hB, withDensity_apply _ ((measurable_updF_right e U) hB),
    ← lintegral_indicator ((measurable_updF_right e U) hB)]

/-- The kernel integrates measurable functions to `KΛ` (the bound is not needed for the identity). -/
theorem integral_ker (hR : Regime β χ) (e : ι → ZLink) (U : Ω G) {f : Ω G → ℝ}
    (mf : Measurable f) :
    ∫ V, f V ∂(ker μm β χ e U) = KΛ μm β χ e f U := by
  unfold ker
  have hm : Measurable fun g : ι → G => dens μm β χ e U g := by
    unfold dens
    exact Measurable.real_toNNReal (((measurable_bΛ hR.mχ e).comp (measurable_updF_right e U)).div measurable_const)
  have h1 : ∫ V, f V ∂(((piLaw μm ι).withDensity fun g => ((dens μm β χ e U g : NNReal) : ℝ≥0∞)).map
      (fun g => updF e U g))
      = ∫ g, f (updF e U g) ∂((piLaw μm ι).withDensity fun g => ((dens μm β χ e U g : NNReal) : ℝ≥0∞)) :=
    integral_map (measurable_updF_right e U).aemeasurable mf.aestronglyMeasurable
  have h2 : ∫ g, f (updF e U g) ∂((piLaw μm ι).withDensity fun g => ((dens μm β χ e U g : NNReal) : ℝ≥0∞))
      = ∫ g, (dens μm β χ e U g : NNReal) • f (updF e U g) ∂(piLaw μm ι) :=
    integral_withDensity_eq_integral_smul hm (fun g => f (updF e U g))
  rw [h1, h2]
  unfold KΛ
  have hZ := ZΛ_pos μm hR e U
  unfold P
  rw [div_eq_inv_mul, ← integral_mul_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show (dens μm β χ e U g : ℝ) • f (updF e U g) = (ZΛ μm β χ e U)⁻¹ * (bΛ β χ e (updF e U g) * f (updF e U g))
  rw [dens_coe μm hR, smul_eq_mul]
  field_simp

theorem ker_univ (hR : Regime β χ) (e : ι → ZLink) (U : Ω G) : ker μm β χ e U Set.univ = 1 := by
  have h := integral_ker μm hR e U (f := fun _ => (1 : ℝ)) measurable_const
  rw [KΛ_one μm hR, integral_const, smul_eq_mul, mul_one] at h
  exact (ENNReal.toReal_eq_one_iff _).mp h

theorem ker_isProbabilityMeasure (hR : Regime β χ) (e : ι → ZLink) (U : Ω G) :
    IsProbabilityMeasure (ker μm β χ e U) := ⟨ker_univ μm hR e U⟩

/-- `ker e U B = ofReal (KΛ 1_B U)` for measurable `B`. -/
theorem ker_apply_eq (hR : Regime β χ) (e : ι → ZLink) (U : Ω G) {B : Set (Ω G)} (hB : MeasurableSet B) :
    ker μm β χ e U B = ENNReal.ofReal (KΛ μm β χ e (ind B) U) := by
  haveI := ker_isProbabilityMeasure μm hR e U
  rw [← integral_ker μm hR e U (measurable_ind hB), integral_ind hB,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Measurability of `U ↦ ker e U B`. -/
theorem measurable_ker_apply (mχ : Measurable χ) (e : ι → ZLink) {B : Set (Ω G)} (hB : MeasurableSet B) :
    Measurable fun U => ker μm β χ e U B := by
  have hrw : (fun U => ker μm β χ e U B) = fun U =>
      ∫⁻ g, ((fun g => updF e U g) ⁻¹' B).indicator (fun g => ((dens μm β χ e U g : NNReal) : ℝ≥0∞)) g
        ∂(piLaw μm ι) := funext fun U => ker_apply μm e U hB
  rw [hrw]
  have hset : MeasurableSet {q : Ω G × (ι → G) | updF e q.1 q.2 ∈ B} := (measurable_updF e) hB
  have hF : Measurable fun q : Ω G × (ι → G) =>
      ({q : Ω G × (ι → G) | updF e q.1 q.2 ∈ B}).indicator
        (fun q => ((dens μm β χ e q.1 q.2 : NNReal) : ℝ≥0∞)) q :=
    (measurable_dens μm mχ e).coe_nnreal_ennreal.indicator hset
  have hlp := hF.lintegral_prod_right' (ν := piLaw μm ι)
  have heq : (fun U => ∫⁻ g, ((fun g => updF e U g) ⁻¹' B).indicator
      (fun g => ((dens μm β χ e U g : NNReal) : ℝ≥0∞)) g ∂(piLaw μm ι))
      = fun U => ∫⁻ g, ({q : Ω G × (ι → G) | updF e q.1 q.2 ∈ B}).indicator
          (fun q => ((dens μm β χ e q.1 q.2 : NNReal) : ℝ≥0∞)) (U, g) ∂(piLaw μm ι) := by
    funext U
    refine lintegral_congr fun g => ?_
    by_cases hg : updF e U g ∈ B <;> simp [Set.indicator, hg]
  rw [heq]
  exact hlp

theorem measurable_ker (mχ : Measurable χ) (e : ι → ZLink) : Measurable (ker μm β χ e) :=
  Measure.measurable_of_measurable_coe _ fun _ hB => measurable_ker_apply μm mχ e hB

/-! ## F2 — the composed measure has the local laws, hence equals `μ` -/

theorem bind_ker_apply (hR : Regime β χ) (e : ι → ZLink) (μ : Measure (Ω G)) {B : Set (Ω G)}
    (hB : MeasurableSet B) :
    (μ.bind (ker μm β χ e)) B = ∫⁻ U, ENNReal.ofReal (KΛ μm β χ e (ind B) U) ∂μ := by
  rw [Measure.bind_apply hB (measurable_ker μm hR.mχ e)]
  exact lintegral_congr fun U => ker_apply_eq μm hR e U hB

/-- **F2.** The composed measure has all the finite-window laws of Version 65. -/
theorem hasLocalLaw_bind_ker (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {e : ι → ZLink} (he_inj : Function.Injective e) : HasLocalLaw μm β χ (μ.bind (ker μm β χ e)) := by
  intro B s hB
  haveI : IsProbabilityMeasure μ := hμ.isProbabilityMeasure μm hR
  rw [bind_ker_apply μm hR e μ hB.measurable]
  have hK := isLocal_KΛ μm hR e (isLocal_ind hB)
  have hnn : ∀ U, 0 ≤ KΛ μm β χ e (ind B) U := fun U => KΛ_nonneg μm hR e (ind_nonneg B) U
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_isLocal hK) (Filter.Eventually.of_forall hnn),
    ← integral_eq_integral_KΛ μm hR hμ he_inj (isLocal_ind hB), integral_ind hB.measurable,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact hμ B s hB

/-- **The measure is invariant under the block kernel: `μ.bind (ker e) = μ`.** -/
theorem bind_ker_eq (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {e : ι → ZLink} (he_inj : Function.Injective e) : μ.bind (ker μm β χ e) = μ :=
  HasLocalLaw.unique μm hR (hasLocalLaw_bind_ker μm hR hμ he_inj) hμ

/-- Consequently `μ B = ∫⁻ U, ker e U B dμ` for **every** measurable `B`, local or not. -/
theorem measure_eq_lintegral_ker (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {e : ι → ZLink} (he_inj : Function.Injective e) {B : Set (Ω G)} (hB : MeasurableSet B) :
    μ B = ∫⁻ U, ker μm β χ e U B ∂μ := by
  conv_lhs => rw [← bind_ker_eq μm hR hμ he_inj]
  exact Measure.bind_apply hB (measurable_ker μm hR.mχ e)

/-! ## F3 — the exterior σ-algebra -/

/-- The restriction to the links outside the block. -/
def restOut (e : ι → ZLink) (U : Ω G) : {l : ZLink // l ∉ Set.range e} → G := fun l => U l.1

/-- The exterior σ-algebra: events decided by the links outside the block. -/
def extσ (e : ι → ZLink) : MeasurableSpace (Ω G) :=
  MeasurableSpace.comap (restOut (G := G) e) inferInstance

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] [Fintype ι] in
theorem measurable_restOut (e : ι → ZLink) : Measurable (restOut (G := G) e) :=
  measurable_pi_lambda _ fun l => measurable_pi_apply l.1

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] [Fintype ι] in
/-- The exterior σ-algebra is coarser than the product σ-algebra. -/
theorem extσ_le (e : ι → ZLink) : extσ (G := G) e ≤ MeasurableSpace.pi :=
  measurable_iff_comap_le.mp (measurable_restOut e)

omit [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [Fintype ι] in
theorem restOut_updF (e : ι → ZLink) (U : Ω G) (g : ι → G) : restOut e (updF e U g) = restOut e U := by
  funext l; exact updF_apply_of_not_mem U g l.2

/-- A filling of the block with the identity: a measurable section of `restOut`. -/
noncomputable def fillOut (e : ι → ZLink) (y : {l : ZLink // l ∉ Set.range e} → G) : Ω G :=
  fun l => if h : l ∉ Set.range e then y ⟨l, h⟩ else 1

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem measurable_fillOut (e : ι → ZLink) : Measurable (fillOut (G := G) e) := by
  refine measurable_pi_lambda _ fun l => ?_
  unfold fillOut
  by_cases h : l ∉ Set.range e
  · simp only [dif_pos h]; exact measurable_pi_apply _
  · simp only [dif_neg h]; exact measurable_const

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem updF_fillOut_restOut (e : ι → ZLink) (U : Ω G) (g : ι → G) :
    updF e (fillOut e (restOut e U)) g = updF e U g := by
  apply updF_congr_off
  intro l hl
  unfold fillOut restOut
  rw [dif_pos hl]

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- The kernel depends on `U` only through the exterior. -/
theorem ker_fillOut (e : ι → ZLink) (U : Ω G) : ker μm β χ e (fillOut e (restOut e U)) = ker μm β χ e U := by
  unfold ker
  have h1 : ZΛ μm β χ e (fillOut e (restOut e U)) = ZΛ μm β χ e U := by
    rw [ZΛ_def, ZΛ_def]
    exact P_congr_off μm e _ fun l hl => by unfold fillOut restOut; rw [dif_pos hl]
  have h2 : ∀ g, dens μm β χ e (fillOut e (restOut e U)) g = dens μm β χ e U g := fun g => by
    unfold dens; rw [updF_fillOut_restOut, h1]
  simp only [h2, updF_fillOut_restOut]

/-- **F3 (measurability).** `U ↦ ker e U B` is measurable for the exterior σ-algebra. -/
theorem measurable_ext_ker (mχ : Measurable χ) (e : ι → ZLink) {B : Set (Ω G)} (hB : MeasurableSet B) :
    Measurable[extσ e] fun U => ker μm β χ e U B := by
  have hΦ : Measurable fun y : {l : ZLink // l ∉ Set.range e} → G => ker μm β χ e (fillOut e y) B :=
    (measurable_ker_apply μm mχ e hB).comp (measurable_fillOut e)
  have : (fun U => ker μm β χ e U B) = (fun y => ker μm β χ e (fillOut e y) B) ∘ restOut e := by
    funext U; simp only [Function.comp, ker_fillOut]
  rw [this]
  exact hΦ.comp (comap_measurable (restOut e))

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] [Fintype ι] in
/-- Exterior events are decided by the exterior coordinates. -/
theorem mem_ext_iff {e : ι → ZLink} {E : Set (Ω G)} (hE : MeasurableSet[extσ e] E) (U : Ω G) (g : ι → G) :
    updF e U g ∈ E ↔ U ∈ E := by
  obtain ⟨E', _, rfl⟩ := hE
  simp only [Set.mem_preimage, restOut_updF]

omit [SigmaFinite μm] [IsProbabilityMeasure μm] in
omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- **F3 (the exterior is kept).** `ker e U (E ∩ B) = 1_E U · ker e U B` for exterior `E`. -/
theorem ker_inter_ext (e : ι → ZLink) (U : Ω G) {E B : Set (Ω G)}
    (hE : MeasurableSet[extσ e] E) (hB : MeasurableSet B) :
    ker μm β χ e U (E ∩ B) = E.indicator (fun _ => (1 : ℝ≥0∞)) U * ker μm β χ e U B := by
  have hE' : MeasurableSet E := extσ_le e _ hE
  rw [ker_apply μm e U (hE'.inter hB), ker_apply μm e U hB]
  by_cases hU : U ∈ E
  · rw [Set.indicator_of_mem hU, one_mul]
    refine lintegral_congr fun g => ?_
    by_cases hg : updF e U g ∈ B <;> simp [Set.indicator, Set.mem_preimage, hg, hU, mem_ext_iff hE]
  · rw [Set.indicator_of_not_mem hU, zero_mul]
    refine (lintegral_congr fun g => ?_).trans lintegral_zero
    have : updF e U g ∉ E ∩ B := fun h => hU ((mem_ext_iff hE U g).mp h.1)
    simp only [Set.indicator, Set.mem_preimage, this, if_false]

/-- **F3 — the DLR identity for the Wilson specification of the block.** For every measurable `B` and
every exterior `E`: `μ (E ∩ B) = ∫⁻ U in E, ker e U B dμ`. -/
theorem measure_inter_eq_lintegral_ker (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {e : ι → ZLink} (he_inj : Function.Injective e) {E B : Set (Ω G)} (hE : MeasurableSet[extσ e] E)
    (hB : MeasurableSet B) :
    μ (E ∩ B) = ∫⁻ U in E, ker μm β χ e U B ∂μ := by
  have hE' : MeasurableSet E := extσ_le e _ hE
  rw [measure_eq_lintegral_ker μm hR hμ he_inj (hE'.inter hB), ← lintegral_indicator hE']
  refine lintegral_congr fun U => ?_
  rw [ker_inter_ext μm e U hE hB]
  by_cases hU : U ∈ E
  · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU, one_mul]
  · rw [Set.indicator_of_not_mem hU, Set.indicator_of_not_mem hU, zero_mul]

/-! ## F4 — consistency of the specification -/

section Consistency
variable {ι' : Type*} [Fintype ι']

omit [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- Composing two block updates when the first block sits inside the second. -/
theorem updF_updF_of_subset {e : ι → ZLink} (he : Function.Injective e) {e' : ι' → ZLink}
    (he' : Function.Injective e') {j : ι → ι'} (hj : ∀ i, e' (j i) = e i) (U : Ω G) (g' : ι' → G)
    (g : ι → G) : updF e (updF e' U g') g = updF e' U (updF j g' g) := by
  have hj_inj : Function.Injective j := fun i i' h => he (by rw [← hj, ← hj, h])
  funext l
  by_cases hl : l ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hl
    rw [updF_apply_of_injective he, ← hj i, updF_apply_of_injective he', updF_apply_of_injective hj_inj]
  · rw [updF_apply_of_not_mem _ g hl]
    by_cases hl' : l ∈ Set.range e'
    · obtain ⟨k, rfl⟩ := hl'
      rw [updF_apply_of_injective he', updF_apply_of_injective he']
      rw [updF_apply_of_not_mem]
      rintro ⟨i, rfl⟩
      exact hl ⟨i, (hj i).symm⟩
    · rw [updF_apply_of_not_mem _ g' hl', updF_apply_of_not_mem _ _ hl']

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- **Absorption.** Replacing a sub-block and then the block is replacing the block. -/
theorem P_P_of_subset {e : ι → ZLink} (he : Function.Injective e) {e' : ι' → ZLink}
    (he' : Function.Injective e') {j : ι → ι'} (hj : ∀ i, e' (j i) = e i) {f : Ω G → ℝ} {C : ℝ}
    (mf : Measurable f) (hf : ∀ V, |f V| ≤ C) (U : Ω G) :
    P μm e' (P μm e f) U = P μm e' f U := by
  have hj_inj : Function.Injective j := fun i i' h => he (by rw [← hj, ← hj, h])
  have hΦm : Measurable fun g' : ι' → G => f (updF e' U g') := mf.comp (measurable_updF_right e' U)
  have hΦb : ∀ g' : ι' → G, |f (updF e' U g')| ≤ C := fun g' => hf _
  have key := integral_updF (X := ι') μm hj_inj hΦm hΦb
  unfold P
  show ∫ g', ∫ g, f (updF e (updF e' U g') g) ∂(piLaw μm ι) ∂(piLaw μm ι') = ∫ g', f (updF e' U g') ∂(piLaw μm ι')
  unfold piLaw at key ⊢
  rw [key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g' => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show f (updF e (updF e' U g') g) = f (updF e' U (updF j g' g))
  rw [updF_updF_of_subset he he' hj]

/-- Faces of the big block not touching the small block do not read its links. -/
theorem FΛ_subset {e : ι → ZLink} {e' : ι' → ZLink} {j : ι → ι'} (hj : ∀ i, e' (j i) = e i) :
    FΛ e ⊆ FΛ e' := by
  intro p hp
  rw [mem_FΛ] at hp ⊢
  obtain ⟨i, hi⟩ := hp
  exact ⟨j i, by rw [hj]; exact hi⟩

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem h_updF_of_not_mem_FΛ {e : ι → ZLink} {p : ZPlaq} (hadm : Adm p) (hp : p ∉ FΛ e) (U : Ω G)
    (g : ι → G) : h χ p (updF e U g) = h χ p U := by
  apply h_depends
  intro l hl
  apply updF_apply_of_not_mem
  rintro ⟨i, rfl⟩
  exact hp (mem_FΛ.mpr ⟨i, mem_incident_of hadm hl⟩)

/-- The energy ratio `exp (−β (HΛ e' − HΛ e))` does not read the small block. -/
noncomputable def ratio (β : ℝ) (χ : G → ℝ) (e : ι → ZLink) (e' : ι' → ZLink) (U : Ω G) : ℝ :=
  Real.exp (-β * (HΛ χ e' U - HΛ χ e U))

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem bΛ_eq_bΛ_mul_ratio (e : ι → ZLink) (e' : ι' → ZLink) (U : Ω G) :
    bΛ β χ e' U = bΛ β χ e U * ratio β χ e e' U := by
  unfold bΛ ratio; rw [← Real.exp_add]; congr 1; ring

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem ratio_updF {e : ι → ZLink} {e' : ι' → ZLink} {j : ι → ι'} (hj : ∀ i, e' (j i) = e i) (U : Ω G)
    (g : ι → G) : ratio β χ e e' (updF e U g) = ratio β χ e e' U := by
  classical
  unfold ratio
  congr 2
  unfold HΛ
  rw [← Finset.sum_sdiff (FΛ_subset hj), ← Finset.sum_sdiff (FΛ_subset hj)]
  simp only [add_sub_cancel_right]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_sdiff] at hp
  have hadm : Adm p := by
    obtain ⟨i, hi⟩ := mem_FΛ.mp hp.1
    exact (incident_adm_mem hi).1
  exact h_updF_of_not_mem_FΛ hadm hp.2 U g

/-- **F4 — consistency.** For `range e ⊆ range e'` (through `j`), `KΛ e' (KΛ e f) = KΛ e' f`
pointwise, for every bounded measurable `f`. -/
theorem KΛ_KΛ_of_subset (hR : Regime β χ) {e : ι → ZLink} (he : Function.Injective e) {e' : ι' → ZLink}
    (he' : Function.Injective e') {j : ι → ι'} (hj : ∀ i, e' (j i) = e i) {f : Ω G → ℝ} {C : ℝ}
    (mf : Measurable f) (hf : ∀ V, |f V| ≤ C) (U : Ω G) :
    KΛ μm β χ e' (KΛ μm β χ e f) U = KΛ μm β χ e' f U := by
  show P μm e' (fun V => bΛ β χ e' V * KΛ μm β χ e f V) U / ZΛ μm β χ e' U
    = P μm e' (fun V => bΛ β χ e' V * f V) U / ZΛ μm β χ e' U
  congr 1
  -- the numerators agree: P e' (bΛ e' · KΛ e f) = P e' (bΛ e' · f)
  have hKm : Measurable (KΛ μm β χ e f) := measurable_KΛ μm hR.mχ e mf
  have hKb : ∀ V, |KΛ μm β χ e f V| ≤ C := abs_KΛ_le μm hR e mf hf
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hf U)
  -- bounded measurable integrands for the absorption lemma
  have hb1 : ∀ V, |bΛ β χ e' V * KΛ μm β χ e f V| ≤ C := fun V => by
    rw [abs_mul, abs_of_pos (bΛ_pos e' V)]
    calc bΛ β χ e' V * |KΛ μm β χ e f V| ≤ 1 * C := mul_le_mul (bΛ_le_one hR e' V) (hKb V) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have hb2 : ∀ V, |bΛ β χ e' V * f V| ≤ C := fun V => by
    rw [abs_mul, abs_of_pos (bΛ_pos e' V)]
    calc bΛ β χ e' V * |f V| ≤ 1 * C := mul_le_mul (bΛ_le_one hR e' V) (hf V) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have hm1 : Measurable fun V => bΛ β χ e' V * KΛ μm β χ e f V := (measurable_bΛ hR.mχ e').mul hKm
  have hm2 : Measurable fun V => bΛ β χ e' V * f V := (measurable_bΛ hR.mχ e').mul mf
  rw [← P_P_of_subset μm he he' hj hm1 hb1, ← P_P_of_subset μm he he' hj hm2 hb2]
  -- inner replacement of the small block: P e (bΛ e' · KΛ e f) = P e (bΛ e' · f)
  have hinner : ∀ V, P μm e (fun W => bΛ β χ e' W * KΛ μm β χ e f W) V
      = P μm e (fun W => bΛ β χ e' W * f W) V := by
    intro V
    have hext : ∀ W (g : ι → G), (fun W => ratio β χ e e' W * KΛ μm β χ e f W) (updF e W g)
        = (fun W => ratio β χ e e' W * KΛ μm β χ e f W) W := fun W g => by
      simp only; rw [ratio_updF hj, KΛ_updF]
    have hext2 : ∀ W (g : ι → G), ratio β χ e e' (updF e W g) = ratio β χ e e' W := fun W g => ratio_updF hj W g
    have e1 : (fun W => bΛ β χ e' W * KΛ μm β χ e f W)
        = fun W => (ratio β χ e e' W * KΛ μm β χ e f W) * bΛ β χ e W := by
      funext W; rw [bΛ_eq_bΛ_mul_ratio e e']; ring
    have e2 : (fun W => bΛ β χ e' W * f W) = fun W => ratio β χ e e' W * (bΛ β χ e W * f W) := by
      funext W; rw [bΛ_eq_bΛ_mul_ratio e e']; ring
    rw [e1, e2, P_mul_left μm e hext, P_mul_left μm e hext2]
    -- ratio · KΛ e f · P e (bΛ e) = ratio · P e (bΛ e · f)
    unfold KΛ
    rw [← ZΛ_def, mul_assoc, div_mul_cancel₀ _ (ZΛ_pos μm hR e V).ne']
  refine integral_congr_ae (Filter.Eventually.of_forall fun g' => ?_)
  exact hinner _

end Consistency

end LatticeGauge.LocalLimit.Ext.W66

#print axioms LatticeGauge.LocalLimit.Ext.W66.KΛ_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.dens
#print axioms LatticeGauge.LocalLimit.Ext.W66.dens_coe
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_dens
#print axioms LatticeGauge.LocalLimit.Ext.W66.ker
#print axioms LatticeGauge.LocalLimit.Ext.W66.ker_apply
#print axioms LatticeGauge.LocalLimit.Ext.W66.integral_ker
#print axioms LatticeGauge.LocalLimit.Ext.W66.ker_univ
#print axioms LatticeGauge.LocalLimit.Ext.W66.ker_isProbabilityMeasure
#print axioms LatticeGauge.LocalLimit.Ext.W66.ker_apply_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_ker_apply
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_ker
#print axioms LatticeGauge.LocalLimit.Ext.W66.bind_ker_apply
#print axioms LatticeGauge.LocalLimit.Ext.W66.hasLocalLaw_bind_ker
#print axioms LatticeGauge.LocalLimit.Ext.W66.bind_ker_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.measure_eq_lintegral_ker
#print axioms LatticeGauge.LocalLimit.Ext.W66.restOut
#print axioms LatticeGauge.LocalLimit.Ext.W66.extσ
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_restOut
#print axioms LatticeGauge.LocalLimit.Ext.W66.extσ_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.restOut_updF
#print axioms LatticeGauge.LocalLimit.Ext.W66.fillOut
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_fillOut
#print axioms LatticeGauge.LocalLimit.Ext.W66.updF_fillOut_restOut
#print axioms LatticeGauge.LocalLimit.Ext.W66.ker_fillOut
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_ext_ker
#print axioms LatticeGauge.LocalLimit.Ext.W66.mem_ext_iff
#print axioms LatticeGauge.LocalLimit.Ext.W66.ker_inter_ext
#print axioms LatticeGauge.LocalLimit.Ext.W66.measure_inter_eq_lintegral_ker
#print axioms LatticeGauge.LocalLimit.Ext.W66.updF_updF_of_subset
#print axioms LatticeGauge.LocalLimit.Ext.W66.P_P_of_subset
#print axioms LatticeGauge.LocalLimit.Ext.W66.FΛ_subset
#print axioms LatticeGauge.LocalLimit.Ext.W66.h_updF_of_not_mem_FΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.ratio
#print axioms LatticeGauge.LocalLimit.Ext.W66.bΛ_eq_bΛ_mul_ratio
#print axioms LatticeGauge.LocalLimit.Ext.W66.ratio_updF
#print axioms LatticeGauge.LocalLimit.Ext.W66.KΛ_KΛ_of_subset
