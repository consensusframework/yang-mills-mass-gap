/-
# Stone 67 (V) — Uniqueness of the DLR probability in the regime, without circularity

Scientific architecture: GPT Astra / Can (tape 67-A, feasibility; tape 67-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W67_Unique.lean`
(gate 67-A, 2026-12-20). Base: commit d0a907e83905381a95f6d43c9916cc1ea24b8d6d (Version 66).

## The question

Is there at most one probability on `Ω G` satisfying the DLR identities of Stone 66 — without assuming that
either candidate has the local laws of Version 65, and without a third measure?

## The statement

* **`FixedOne μm β χ μ`**: `μ` is a probability and `∫ K i f dμ = ∫ f dμ` for every link `i` and every
  **nonnegative** local test `f`. `FixedOne.of_hasLocalLaw`.
* **E1.** `FixedOne.integral_eq`: two fixed probabilities give the same integral to every local test (Stone 67
  (II) with the universal active region at every depth `r`, then `q^r → 0` using `q < 1`);
  `FixedOne.measure_eq` on local events; **`FixedOne.unique`**: `μ = ν`, through the π-system of local events
  and `generateFrom_loc` (Version 65). **Neither probability enters with `HasLocalLaw`, `Code` or
  `StandardBorelSpace`.**
* **`DLR μm β χ μ`**: `μ` is a probability and, for every finite injective block `e : ι → ZLink` with
  `ι : Type` (the small universe; every finite set of links, in particular every singleton, is covered), every
  `E` measurable for the exterior σ-algebra `extσ e` and every measurable `B`,
  `μ (E ∩ B) = ∫⁻_E ker e U B dμ`. `E` is not required to have positive mass. `DLR.of_hasLocalLaw` is the
  Stone 66 theorem `measure_inter_eq_lintegral_ker`.
* **E2.** `DLR.bind_eq` (`E = univ`): `μ.bind (ker e) = μ`; `DLR.integral_KΛ`: `∫ KΛ e f dμ = ∫ f dμ` for
  nonnegative bounded measurable `f` (through `lintegral_bind` and `integral_ker`); **`DLR.fixedOne`** and
  **`DLR.unique`**: two DLR probabilities coincide. Again without `HasLocalLaw`, `Code` or Borel.
* **E3 (existence, only now, from Versions 65–66).** `existsUnique_DLR_of_standardBorel` (`muInf`) and
  `existsUnique_DLR_of_code` (`lam`, with an explicit `Code G`): `∃! μ, DLR μm β χ μ`. These are two
  **sufficient** routes to existence, not a proved necessity. Corollaries under `StandardBorelSpace G`:
  `DLR.hasLocalLaw`, `FixedOne.hasLocalLaw`.

## What is and is not claimed

"At most one" (E1, E2) is proved without any existence hypothesis; "exactly one" (E3) uses the existence
theorems of Versions 65–66. This is uniqueness of the Gibbs probability for **this** specification in the
regime `0 ≤ β ≤ 1/40000`; nothing is claimed for two different specifications, for general `β`, for the
continuum, for a spectral gap, or about a time evolution. `HasLatticeMassGap` is untouched.
-/

import LatticeGauge.WilsonBlockComparison

/-! ## Block E: uniqueness, without circularity

`FixedOne μ`: a probability fixed by every single-link Wilson replacement on
nonnegative local tests.  Two such probabilities give the same integral to every
local test (Block C with the universal active region, then `r → ∞`), hence agree
on local events, hence are equal (π-system of local events, `generateFrom_loc`).
No `HasLocalLaw` of either, no third measure.

`DLR μ`: the integral identity of the 66 for every finite injective block, every
exterior event and every measurable `B`.  `DLR → FixedOne` through
`μ.bind (ker e) = μ` and `integral_ker`.  Existence only now, from the 66:
`muInf` under `StandardBorelSpace`, `lam` under a `Code`.
-/

namespace LatticeGauge.LocalLimit.Ext.W66.S67

open MeasureTheory Finset Filter Topology

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-- A probability fixed by every single-link Wilson replacement (nonnegative local tests). -/
def FixedOne (β : ℝ) (χ : G → ℝ) (μ : Measure (Ω G)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (i : ZLink) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ},
    IsLocal f s C → (∀ U, 0 ≤ f U) → ∫ U, K μm β χ i f U ∂μ = ∫ U, f U ∂μ

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem FixedOne.fixed {μ : Measure (Ω G)} (h : FixedOne μm β χ μ) :
    Fixed μm β χ (fun f : Ω G → ℝ => ∫ U, f U ∂μ) Set.univ := by
  haveI := h.1
  exact ⟨Lin.of_measure μ, fun i _ _ _ _ hf h0 => h.2 i hf h0⟩

theorem FixedOne.of_hasLocalLaw (hR : Regime β χ) {μ : Measure (Ω G)}
    (hμ : HasLocalLaw μm β χ μ) : FixedOne μm β χ μ :=
  ⟨hμ.isProbabilityMeasure μm hR, fun i _ _ _ hf _ => (integral_eq_integral_K μm hR hμ i hf).symm⟩

/-- **E1a.** Two fixed probabilities give the same integral to every local test. -/
theorem FixedOne.integral_eq (hR : Regime β χ) {μ ν : Measure (Ω G)} (hμ : FixedOne μm β χ μ)
    (hν : FixedOne μm β χ ν) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) :
    ∫ U, f U ∂μ = ∫ U, f U ∂ν := by
  have hP := Pair.of_fixed μm hμ.fixed hν.fixed
  have hb : ∀ r : ℕ, |∫ U, f U ∂μ - ∫ U, f U ∂ν| ≤ 2 * C * s.card * q β ^ r := fun r =>
    gap_le_of_abs μm hR hP (r := r) (fun _ _ => Set.mem_univ _) hf
  have hlim : Tendsto (fun r : ℕ => 2 * C * (s.card : ℝ) * q β ^ r) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (q_nonneg hR.hβ) (q_lt_one hR.hsmall)
    simpa using this.const_mul (2 * C * (s.card : ℝ))
  have h0 : |∫ U, f U ∂μ - ∫ U, f U ∂ν| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hb
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- **E1b.** Two fixed probabilities agree on every local event. -/
theorem FixedOne.measure_eq (hR : Regime β χ) {μ ν : Measure (Ω G)} (hμ : FixedOne μm β χ μ)
    (hν : FixedOne μm β χ ν) {B : Set (Ω G)} {s : Finset ZLink} (hB : IsLocalEvent B s) :
    μ B = ν B := by
  haveI := hμ.1; haveI := hν.1
  have h := hμ.integral_eq μm hR hν (isLocal_ind hB)
  rw [integral_ind hB.measurable, integral_ind hB.measurable] at h
  exact (ENNReal.toReal_eq_toReal (measure_ne_top μ B) (measure_ne_top ν B)).mp h

/-- **E1. Uniqueness among fixed probabilities**, with no `HasLocalLaw` and no third measure:
local events form a π-system generating the product σ-algebra. -/
theorem FixedOne.unique (hR : Regime β χ) {μ ν : Measure (Ω G)} (hμ : FixedOne μm β χ μ)
    (hν : FixedOne μm β χ ν) : μ = ν := by
  haveI := hμ.1; haveI := hν.1
  refine MeasureTheory.ext_of_generate_finite {A : Set (Ω G) | ∃ s, IsLocalEvent A s}
    generateFrom_loc.symm ?_ ?_ ?_
  · intro A hA B hB _
    exact Loc.inter hA hB
  · rintro A ⟨s, hA⟩
    exact hμ.measure_eq μm hR hν hA
  · simp [measure_univ]

/-! ## The DLR specification -/

/-- **The DLR predicate**: probability, and for every finite injective block `e : ι → ZLink`
(`ι : Type`, so every finite set of links and in particular every singleton is covered), every
event `E` of the exterior σ-algebra and every measurable `B`:
`μ (E ∩ B) = ∫⁻_E ker e U B dμ`. -/
def DLR (β : ℝ) (χ : G → ℝ) (μ : Measure (Ω G)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ {ι : Type} [Fintype ι] (e : ι → ZLink), Function.Injective e →
    ∀ {E B : Set (Ω G)}, MeasurableSet[extσ e] E → MeasurableSet B →
      μ (E ∩ B) = ∫⁻ U in E, ker μm β χ e U B ∂μ

/-- A measure with the local laws of the 66 satisfies DLR (this is the 66's theorem). -/
theorem DLR.of_hasLocalLaw (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ) :
    DLR μm β χ μ :=
  ⟨hμ.isProbabilityMeasure μm hR,
    fun _e he _ _ hE hB => measure_inter_eq_lintegral_ker μm hR hμ he hE hB⟩

/-- Specialising to `E = univ`: the kernel composed with `μ` is `μ` again. -/
theorem DLR.bind_eq (hR : Regime β χ) {μ : Measure (Ω G)} (hD : DLR μm β χ μ) {ι : Type}
    [Fintype ι] {e : ι → ZLink} (he : Function.Injective e) : μ.bind (ker μm β χ e) = μ := by
  ext B hB
  rw [Measure.bind_apply hB (measurable_ker μm hR.mχ e)]
  have h := hD.2 e he (E := Set.univ) MeasurableSet.univ hB
  rw [Set.univ_inter, Measure.restrict_univ] at h
  exact h.symm

/-- Passage to nonnegative bounded measurable tests: `∫ KΛ e f dμ = ∫ f dμ` for a DLR probability. -/
theorem DLR.integral_KΛ (hR : Regime β χ) {μ : Measure (Ω G)} (hD : DLR μm β χ μ) {ι : Type}
    [Fintype ι] {e : ι → ZLink} (he : Function.Injective e) {f : Ω G → ℝ} {C : ℝ}
    (mf : Measurable f) (hf : ∀ U, |f U| ≤ C) (h0 : ∀ U, 0 ≤ f U) :
    ∫ U, KΛ μm β χ e f U ∂μ = ∫ U, f U ∂μ := by
  haveI := hD.1
  have hK0 : ∀ U, 0 ≤ KΛ μm β χ e f U := fun U => KΛ_nonneg μm hR e h0 U
  have hKm : Measurable (KΛ μm β χ e f) := measurable_KΛ μm hR.mχ e mf
  conv_rhs => rw [← hD.bind_eq μm hR he]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) mf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hK0) hKm.aestronglyMeasurable,
    Measure.lintegral_bind (measurable_ker μm hR.mχ e)
      (f := fun x => ENNReal.ofReal (f x)) (ENNReal.measurable_ofReal.comp mf)]
  congr 1
  refine lintegral_congr fun U => ?_
  haveI := ker_isProbabilityMeasure μm hR e U
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_bound mf hf) (Eventually.of_forall h0),
    integral_ker μm hR e U mf]

/-- **E2. DLR → FixedOne** (the singleton block `one i`). -/
theorem DLR.fixedOne (hR : Regime β χ) {μ : Measure (Ω G)} (hD : DLR μm β χ μ) :
    FixedOne μm β χ μ := by
  refine ⟨hD.1, fun i f s C hf h0 => ?_⟩
  have h := hD.integral_KΛ μm hR (one_injective i) hf.measurable hf.bound h0
  simpa only [KΛ_one_eq] using h

/-- **Uniqueness among DLR probabilities.** -/
theorem DLR.unique (hR : Regime β χ) {μ ν : Measure (Ω G)} (hμ : DLR μm β χ μ)
    (hν : DLR μm β χ ν) : μ = ν :=
  FixedOne.unique μm hR (hμ.fixedOne μm hR) (hν.fixedOne μm hR)

/-! ## Existence, only now, from the 66 -/

/-- **E3 (Borel route).** Existence and uniqueness of the DLR probability. -/
theorem existsUnique_DLR_of_standardBorel [StandardBorelSpace G] (hR : Regime β χ) :
    ∃! μ : Measure (Ω G), DLR μm β χ μ :=
  ⟨muInf μm hR, DLR.of_hasLocalLaw μm hR (hasLocalLaw_muInf μm hR),
    fun _ hν => DLR.unique μm hR hν (DLR.of_hasLocalLaw μm hR (hasLocalLaw_muInf μm hR))⟩

/-- **E3 (code route).** The same with an explicit `Code G` instead of `StandardBorelSpace`. -/
theorem existsUnique_DLR_of_code (code : Code G) (hR : Regime β χ) :
    ∃! μ : Measure (Ω G), DLR μm β χ μ :=
  ⟨lam μm hR, DLR.of_hasLocalLaw μm hR (hasLocalLaw_lam_of_code μm hR code),
    fun _ hν => DLR.unique μm hR hν (DLR.of_hasLocalLaw μm hR (hasLocalLaw_lam_of_code μm hR code))⟩

/-- Consequently every DLR probability has the local laws of the 66 (Borel route). -/
theorem DLR.hasLocalLaw [StandardBorelSpace G] (hR : Regime β χ) {μ : Measure (Ω G)}
    (hμ : DLR μm β χ μ) : HasLocalLaw μm β χ μ := by
  rw [DLR.unique μm hR hμ (DLR.of_hasLocalLaw μm hR (hasLocalLaw_muInf μm hR))]
  exact hasLocalLaw_muInf μm hR

/-- Every fixed probability has the local laws of the 66 (Borel route). -/
theorem FixedOne.hasLocalLaw [StandardBorelSpace G] (hR : Regime β χ) {μ : Measure (Ω G)}
    (hμ : FixedOne μm β χ μ) : HasLocalLaw μm β χ μ := by
  rw [FixedOne.unique μm hR hμ (FixedOne.of_hasLocalLaw μm hR (hasLocalLaw_muInf μm hR))]
  exact hasLocalLaw_muInf μm hR

end LatticeGauge.LocalLimit.Ext.W66.S67

/-! ## Axiom certificates -/

#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.FixedOne
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.FixedOne.fixed
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.FixedOne.of_hasLocalLaw
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.FixedOne.integral_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.FixedOne.measure_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.FixedOne.unique
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.DLR
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.DLR.of_hasLocalLaw
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.DLR.bind_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.DLR.integral_KΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.DLR.fixedOne
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.DLR.unique
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.existsUnique_DLR_of_standardBorel
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.existsUnique_DLR_of_code
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.DLR.hasLocalLaw
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.FixedOne.hasLocalLaw
