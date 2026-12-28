/-
# Stone 69 (D) — Contraction of the reflected form under the time step, without prefactor

Scientific architecture: GPT Astra / Can (tape 69-A, feasibility). Construction: Claude Code (constructor
instance), promoted from 69-A (2026-12-28). Human coordination: Jucelha Carvalho.
Base: commit 6b0fe0d833393aba69009f98ba1442b71952d77c (Version 68).

## The statement

Write `Q f = B μ f f` for the reflected form of Stone 68 on its diagonal and `m f = ∫ f dμ`. Under the local laws
in the regime, the three symmetries, `Pos s` and `IsLocal f s C`:

* **D1 (log-convexity).** `Q (Tn (n+1) f)² ≤ Q (Tn n f) · Q (Tn (n+2) f)` (`Q_logconvex`), because
  `Q (Tn (n+1) f) = B (Tn n f) (Tn (n+2) f)` by the transport of block B and `B_sq_le`.
* **D2 (centred).** If `m f = 0`: `Q (Tn n f) ≤ ((q β)²)^n · Q f` for every `n` (`Q_Tn_le_pow`), in particular
  `Q (Tn 1 f) ≤ (q β)² · Q f` (`Q_Tn_one_le`), by the scalar lemma `geom_all` applied to the sequence
  `Q (Tn n f)`, which is nonnegative, log-convex and dominated by `2 C² |s| ((q β)²)^n` (block C).
* **D3 (general).** `Q (Tn n f) ≤ (m f)² + ((q β)²)^n · (Q f − (m f)²)` and `Q (Tn n f) ≤ Q f`
  (`Q_Tn_le_general`, `Q_Tn_le_Q`), by `cov_eq_B_centred`, `gain_eq_cov`, the invariance of the mean, D2
  for `f − m f`, `cov_nonneg` and `q β ∈ [0, 1)`.

## What is and is not claimed

The contraction is of the semidefinite form `Q`, uniformly in the support `s` and in the bound `C`: the
constants of block C disappear. Nothing is said about the sign of `B (Tn 1 f) f`, about a spectrum, a transfer
matrix or a dynamics; `Tn` is a translation of observables.
-/
import LatticeGauge.WilsonReflectedLayers
import LatticeGauge.WilsonReflectedScalar

open MeasureTheory Finset

namespace LatticeGauge.LocalLimit.Ext.W66.S69

open S67 S68

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-! ## D1 — log-convexity of `n ↦ Q (Tn n f)` -/

theorem Q_logconvex [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) (n : ℕ) :
    B μ (Tn (n + 1) f) (Tn (n + 1) f) ^ 2 ≤ B μ (Tn n f) (Tn n f) * B μ (Tn (n + 2) f) (Tn (n + 2) f) := by
  have h1 : B μ (Tn (n + 1) f) (Tn (n + 1) f) = B μ (Tn n f) (Tn (n + 2) f) := by
    rw [B_Tn_Tn μm hR hμ hf.measurable hf.measurable, B_Tn_Tn μm hR hμ hf.measurable hf.measurable,
      show n + 1 + (n + 1) = n + (n + 2) by omega]
  rw [h1]
  exact B_sq_le μm hR hμ hc hi (pos_shift hs n) (isLocal_Tn hf n) (pos_shift hs (n + 2)) (isLocal_Tn hf (n + 2))

/-! ## D2 — the centred contraction -/

theorem Q_Tn_le_pow [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C)
    (hm : ∫ V, f V ∂μ = 0) (n : ℕ) :
    B μ (Tn n f) (Tn n f) ≤ (S67.q β ^ 2) ^ n * B μ f f := by
  have h := geom_all (a := fun n => B μ (Tn n f) (Tn n f)) (M := 2 * C ^ 2 * (s.card : ℝ))
    (d := S67.q β ^ 2) (fun n => (Q_Tn_le μm hR hμ hc hi hs hf hm n).1)
    (fun n => Q_logconvex μm hR hμ hc hi hs hf n) (sq_nonneg _)
    (fun n => (Q_Tn_le μm hR hμ hc hi hs hf hm n).2) n
  simpa [Tn_zero] using h

/-- **Main target.** One time step contracts the centred reflected form by `(q β)²`, uniformly in `s` and `C`. -/
theorem Q_Tn_one_le [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C)
    (hm : ∫ V, f V ∂μ = 0) :
    B μ (Tn 1 f) (Tn 1 f) ≤ S67.q β ^ 2 * B μ f f := by
  simpa using Q_Tn_le_pow μm hR hμ hc hi hs hf hm 1

/-! ## D3 — the general observable -/

theorem integral_sub_mean (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {s : Finset ZLink} {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    ∫ V, (f V - ∫ W, f W ∂μ) ∂μ = 0 := by
  haveI := hμ.isProbabilityMeasure μm hR
  rw [integral_sub (integrable_of_isLocal hf) (integrable_const _), integral_const, measure_univ,
    ENNReal.one_toReal, one_smul, sub_self]

/-- `Q (Tn n f) − (m f)² = Q (Tn n (f − m f))`. -/
theorem Q_Tn_sub_sq [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) (n : ℕ) :
    B μ (Tn n f) (Tn n f) - (∫ V, f V ∂μ) ^ 2 =
      B μ (Tn n (fun U => f U - ∫ W, f W ∂μ)) (Tn n (fun U => f U - ∫ W, f W ∂μ)) := by
  have e1 := gain_eq_cov μm hR hμ hc hi (pos_shift hs n) (isLocal_Tn hf n)
  have e2 := cov_eq_B_centred μm hR hμ hc hi (pos_shift hs n) (isLocal_Tn hf n)
  unfold Cov at e2
  rw [integral_Tn μm hR hμ hf.measurable] at e1 e2
  rw [e1, e2]
  rfl

theorem Q_Tn_le_general [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) (n : ℕ) :
    B μ (Tn n f) (Tn n f) ≤
      (∫ V, f V ∂μ) ^ 2 + (S67.q β ^ 2) ^ n * (B μ f f - (∫ V, f V ∂μ) ^ 2) := by
  have hg : IsLocal (fun U => f U - ∫ W, f W ∂μ) (s ∪ ∅) (C + |∫ W, f W ∂μ|) :=
    hf.sub' (IsLocal.const _)
  have hgs : Pos (s ∪ ∅) := hs.union pos_empty
  have hgm := integral_sub_mean μm hR hμ hf
  have hA := Q_Tn_sub_sq μm hR hμ hc hi hs hf n
  have hA0 := Q_Tn_sub_sq μm hR hμ hc hi hs hf 0
  rw [Tn_zero, Tn_zero] at hA0
  have hB := Q_Tn_le_pow μm hR hμ hc hi hgs hg hgm n
  rw [hA0]
  linarith

theorem Q_Tn_le_Q [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) (n : ℕ) :
    B μ (Tn n f) (Tn n f) ≤ B μ f f := by
  have h1 := Q_Tn_le_general μm hR hμ hc hi hs hf n
  have hcov : 0 ≤ B μ f f - (∫ V, f V ∂μ) ^ 2 := by
    rw [gain_eq_cov μm hR hμ hc hi hs hf]
    exact cov_nonneg μm hR hμ hc hi hs hf
  have hq : (S67.q β ^ 2) ^ n ≤ 1 :=
    pow_le_one₀ (sq_nonneg _) (by nlinarith [S67.q_nonneg hR.hβ, S67.q_lt_one hR.hsmall])
  nlinarith

end LatticeGauge.LocalLimit.Ext.W66.S69

#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Q_logconvex
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Q_Tn_le_pow
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Q_Tn_one_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.integral_sub_mean
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Q_Tn_sub_sq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Q_Tn_le_general
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Q_Tn_le_Q
