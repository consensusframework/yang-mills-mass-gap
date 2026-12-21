/-
# Stone 67 (VI) — The spatial covariance bound

Scientific architecture: GPT Astra / Can (tape 67-A, feasibility; tape 67-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W67_Cov.lean`
(gate 67-A, 2026-12-20). Base: commit d0a907e83905381a95f6d43c9916cc1ea24b8d6d (Version 66).

## The question

For a probability `μ` with the local laws of Version 65, how fast does the covariance of two local
observables decay with the number of layers separating their supports?

## The statement

The local-law assumption supplies probability and single-link invariance for comparison with the block
kernel, and the exterior-factor identity used to bound the covariance.

* **F0.** For a block `e ⊇ inside r s` and every exterior `U`: `|KΛ e f U - ∫ f dμ| ≤ C |s| q^r` for
  `0 ≤ f ≤ C` local in `s` (`KΛ_sub_integral_le_of_nonneg`) and `2 C |s| q^r` for `|f| ≤ C`
  (`KΛ_sub_integral_le_of_abs`); both use `fixed_KΛ` and `fixed_hasLocalLaw` of Stone 67 (III).
* **F.** If `|f| ≤ C` is local in `s`, `|g| ≤ D` is local in `t`, and `t` is disjoint from `inside r s`, then
  **`|μ(f g) - μ(f) μ(g)| ≤ 2 C D |s| q^r`** (`cov_le_of_abs`); with factor `C D |s| q^r` when the test `f`
  is nonnegative, `0 ≤ f ≤ C` (`cov_le_of_nonneg`); and `|μ(A ∩ B) - μ(A) μ(B)| ≤ |s| q^r` for local events
  (`cov_ind_le`). The common core `cov_core` pulls `g` out of the block draw with the Stone 66 theorem
  `integral_mul_eq_integral_mul_KΛ` under `HasLocalLaw`. The event bound `cov_ind_le` again uses that
  `μ` is a probability.

## What is and is not claimed

No independence, no factorisation, no bound on `|t|` beyond finiteness. The rate `q^r` is in layers of
plaquette incidence, not Euclidean distance; no optimality is claimed. By Stone 67 (V), under
`StandardBorelSpace G` every DLR probability has `HasLocalLaw`, so these bounds apply to it; `HasLocalLaw`
remains the stated hypothesis here. No spectral gap, no continuum limit.
-/

import LatticeGauge.WilsonBlockComparison

/-! ## Block F: the spatial consequence

For `μ` with the Version 65 local laws, `|f| ≤ C` local on `s`, and an injective block `e` covering `inside r s`,
`|KΛ e f U − μ f| ≤ 2 C |s| q^r` for every exterior `U`. The local laws give both the probability
property and single-link invariance used in this comparison. For `|g| ≤ D` local on a finite
support `t` disjoint from `inside r s`, they also give the Stone 66 identity for pulling `g`
out of the block draw. Hence `|μ(f g) − μ(f) μ(g)| ≤ 2 C D |s| q^r` without independence,
factorisation or any dependence of the bound on `|t|`.
-/

namespace LatticeGauge.LocalLimit.Ext.W66.S67

open MeasureTheory Finset

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ} {ι : Type*} [Fintype ι]

/-- **F0 (nonnegative tests).** Block kernel versus infinite-volume law, pointwise in `U`. -/
theorem KΛ_sub_integral_le_of_nonneg (hR : Regime β χ) {μ : Measure (Ω G)}
    (hμ : HasLocalLaw μm β χ μ) {e : ι → ZLink} (he : Function.Injective e) (U : Ω G) {r : ℕ}
    {s : Finset ZLink} (ok : ∀ i ∈ inside r s, i ∈ Set.range e) {C : ℝ} {f : Ω G → ℝ}
    (hf : IsLocal f s C) (h0 : ∀ U, 0 ≤ f U) (hC : ∀ U, f U ≤ C) :
    |KΛ μm β χ e f U - ∫ V, f V ∂μ| ≤ C * s.card * q β ^ r :=
  gap_le_of_nonneg μm hR (Pair.of_fixed μm (A := Set.range e) (fixed_KΛ μm hR he U)
    (Fixed.mono μm (fixed_hasLocalLaw μm hR hμ) (Set.subset_univ _))) ok hf h0 hC

/-- **F0 (signed tests).** -/
theorem KΛ_sub_integral_le_of_abs (hR : Regime β χ) {μ : Measure (Ω G)}
    (hμ : HasLocalLaw μm β χ μ) {e : ι → ZLink} (he : Function.Injective e) (U : Ω G) {r : ℕ}
    {s : Finset ZLink} (ok : ∀ i ∈ inside r s, i ∈ Set.range e) {C : ℝ} {f : Ω G → ℝ}
    (hf : IsLocal f s C) :
    |KΛ μm β χ e f U - ∫ V, f V ∂μ| ≤ 2 * C * s.card * q β ^ r :=
  gap_le_of_abs μm hR (Pair.of_fixed μm (A := Set.range e) (fixed_KΛ μm hR he U)
    (Fixed.mono μm (fixed_hasLocalLaw μm hR hμ) (Set.subset_univ _))) ok hf

/-- The common core: `|∫ g (KΛ e f − μ f) dμ| ≤ D · b` when `|KΛ e f U − μ f| ≤ b` pointwise. -/
theorem cov_core (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ) {r : ℕ}
    {s : Finset ZLink} {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) {t : Finset ZLink} {D : ℝ}
    {g : Ω G → ℝ} (hg : IsLocal g t D) (hdisj : ∀ l ∈ t, l ∉ inside r s) {b : ℝ}
    (hb : ∀ U, |KΛ μm β χ (blockOf (inside r s)) f U - ∫ V, f V ∂μ| ≤ b) :
    |∫ U, f U * g U ∂μ - (∫ U, f U ∂μ) * ∫ U, g U ∂μ| ≤ D * b := by
  haveI := hμ.isProbabilityMeasure μm hR
  set e := blockOf (inside r s) with he_def
  have he : Function.Injective e := blockOf_injective _
  have ht : ∀ l ∈ t, l ∉ Set.range e := fun l hl h => by
    rw [he_def, range_blockOf] at h
    exact hdisj l hl (Finset.mem_coe.mp h)
  set m := ∫ V, f V ∂μ with hm
  have h1 : ∫ U, g U * f U ∂μ = ∫ U, g U * KΛ μm β χ e f U ∂μ :=
    integral_mul_eq_integral_mul_KΛ μm hR hμ he hg ht hf
  have hKm : Measurable (KΛ μm β χ e f) := measurable_KΛ μm hR.mχ e hf.measurable
  have hKb := abs_KΛ_le μm hR e hf.measurable hf.bound
  have hi1 : Integrable (fun U => g U * KΛ μm β χ e f U) μ :=
    integrable_of_bound (hg.measurable.mul hKm) (C := D * C) fun U => by
      rw [abs_mul]; exact mul_le_mul (hg.bound U) (hKb U) (abs_nonneg _) hg.nonneg
  have hi2 : Integrable (fun U => g U * m) μ :=
    integrable_of_bound (hg.measurable.mul_const m) (C := D * |m|) fun U => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hg.bound U) (abs_nonneg _)
  have h2 : ∫ U, g U * KΛ μm β χ e f U ∂μ - m * ∫ U, g U ∂μ
      = ∫ U, g U * (KΛ μm β χ e f U - m) ∂μ := by
    rw [mul_comm m, ← integral_mul_right, ← integral_sub hi1 hi2]
    congr 1; funext U; ring
  have h3 : |∫ U, g U * (KΛ μm β χ e f U - m) ∂μ| ≤ D * b := by
    have := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun U => g U * (KΛ μm β χ e f U - m)) (C := D * b)
      (Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hg.bound U) (hb U) (abs_nonneg _) hg.nonneg)
    rwa [Real.norm_eq_abs, measure_univ, ENNReal.one_toReal, mul_one] at this
  have h4 : ∫ U, f U * g U ∂μ = ∫ U, g U * f U ∂μ := by
    congr 1; funext U; ring
  rw [h4, h1, h2]
  exact h3

/-- **F (signed tests).** `|μ(f g) − μ(f) μ(g)| ≤ 2 C D |s| q^r` when the support of `g`
is disjoint from `inside r s`. -/
theorem cov_le_of_abs (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ) {r : ℕ}
    {s : Finset ZLink} {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) {t : Finset ZLink} {D : ℝ}
    {g : Ω G → ℝ} (hg : IsLocal g t D) (hdisj : ∀ l ∈ t, l ∉ inside r s) :
    |∫ U, f U * g U ∂μ - (∫ U, f U ∂μ) * ∫ U, g U ∂μ| ≤ 2 * C * D * s.card * q β ^ r := by
  have h := cov_core μm hR hμ hf hg hdisj (b := 2 * C * s.card * q β ^ r) fun U =>
    KΛ_sub_integral_le_of_abs μm hR hμ (blockOf_injective _) U
      (fun _ hi => mem_range_blockOf hi) hf
  calc _ ≤ D * (2 * C * s.card * q β ^ r) := h
    _ = 2 * C * D * s.card * q β ^ r := by ring

/-- **F (nonnegative tests).** Factor `1`: `|μ(f g) − μ(f) μ(g)| ≤ C D |s| q^r` for `0 ≤ f ≤ C`. -/
theorem cov_le_of_nonneg (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ) {r : ℕ}
    {s : Finset ZLink} {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) (h0 : ∀ U, 0 ≤ f U)
    (hC : ∀ U, f U ≤ C) {t : Finset ZLink} {D : ℝ} {g : Ω G → ℝ} (hg : IsLocal g t D)
    (hdisj : ∀ l ∈ t, l ∉ inside r s) :
    |∫ U, f U * g U ∂μ - (∫ U, f U ∂μ) * ∫ U, g U ∂μ| ≤ C * D * s.card * q β ^ r := by
  have h := cov_core μm hR hμ hf hg hdisj (b := C * s.card * q β ^ r) fun U =>
    KΛ_sub_integral_le_of_nonneg μm hR hμ (blockOf_injective _) U
      (fun _ hi => mem_range_blockOf hi) hf h0 hC
  calc _ ≤ D * (C * s.card * q β ^ r) := h
    _ = C * D * s.card * q β ^ r := by ring

/-- **F (events).** Two local events with `t ∩ inside r s = ∅`: `|μ(A ∩ B) − μ(A) μ(B)| ≤ |s| q^r`. -/
theorem cov_ind_le (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ) {r : ℕ}
    {s : Finset ZLink} {A : Set (Ω G)} (hA : IsLocalEvent A s) {t : Finset ZLink} {B : Set (Ω G)}
    (hB : IsLocalEvent B t) (hdisj : ∀ l ∈ t, l ∉ inside r s) :
    |(μ (A ∩ B)).toReal - (μ A).toReal * (μ B).toReal| ≤ s.card * q β ^ r := by
  haveI := hμ.isProbabilityMeasure μm hR
  have h := cov_le_of_nonneg μm hR hμ (isLocal_ind hA) (ind_nonneg A)
    (fun U => (abs_le.mp (abs_ind_le_one A U)).2) (isLocal_ind hB) hdisj
  have hprod : (fun U => ind A U * ind B U) = ind (A ∩ B) := by
    funext U; unfold ind
    rw [Set.inter_indicator_one]; rfl
  rw [hprod, integral_ind (hA.measurable.inter hB.measurable), integral_ind hA.measurable,
    integral_ind hB.measurable] at h
  simpa using h

end LatticeGauge.LocalLimit.Ext.W66.S67

/-! ## Axiom certificates -/

#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.KΛ_sub_integral_le_of_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.KΛ_sub_integral_le_of_abs
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.cov_core
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.cov_le_of_abs
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.cov_le_of_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.cov_ind_le
