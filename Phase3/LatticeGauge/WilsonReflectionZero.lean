/-
# Stone 68 (VI) — Cauchy–Schwarz for the reflected form and the two-sided covariance bound

Scientific architecture: GPT Astra / Can (tape 68-A, feasibility; tape 68-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W68_Zero.lean`
(gate 68-A, 2026-12-22). Human coordination: Jucelha Carvalho. Base: commit cd862831c98d5bbab8413d2bd6f0c389a2825700
(Version 67).

## The question

What does a vanishing diagonal `B(f, f) = 0` imply, and how large can the reflected covariance `Cov(f, Θf)` be?

## The statement

* **F1.** `B μ (f + a g) (f + a g) = B μ g g · a² + 2 B μ f g · a + B μ f f` (`B_quadratic`), so by the
  discriminant **`B μ f g ² ≤ B μ f f · B μ g g`** (`B_sq_le`), without dividing by the diagonal. If
  `B μ f f = 0` then `B μ f g = 0` for every bounded local `g` of the closed positive half (`B_eq_zero_of_diag`,
  `diag_eq_zero_iff_row`), and **`B μ f f = 0 ↔ ∀ h, IsPlane h → ∫ f h dμ = 0`** (`diag_eq_zero_iff_plane`: the
  forward direction by F1 on plane observables, the converse by the risk expansion and E2 of Stone 68 (V)).
* **F2.** `Cov μ f = E[f Θf] − E[f] E[Θf]` equals `B μ (f − m) (f − m)` with `m = E[f]` (`cov_eq_B_centred`),
  hence **`0 ≤ Cov μ f`** (`cov_nonneg`); and for `∀ l ∈ s.image ρ, l ∉ inside r s`,
  **`Cov μ f ≤ 2 C² |s| q(β)^r`** by `cov_le_of_abs` of Stone 67 (VI) on the original readings (`cov_le`);
  together `cov_two_sided`. `Cov μ f = E[(f − m)²] − sInf (riskSet μ f)` (`cov_eq_gain`).

## What is and is not claimed

The lower bound uses the three symmetries and `HasLocalLaw`; the upper bound `cov_le` uses `Regime`,
`HasLocalLaw`, locality and the layer separation only (neither `Pos s` nor the symmetries). Separation is in
layers of plaquette incidence (`inside r s`), not Euclidean distance; a nonempty plane support never satisfies it
at `r = 1`. The rate `q^r` of the covariance is distinct from the `q^{2r}` of the prediction error; no optimality
and no strict decay are claimed. Adapts the prototype `C3_Previsao.discriminant` of the feasibility tape
(abstract prototype, not compiled by the coordination).
-/
import LatticeGauge.WilsonReflectionGain

open MeasureTheory Finset Filter Topology

namespace LatticeGauge.LocalLimit.Ext.W66.S68

open S67

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

section Zero
variable {β : ℝ} {χ : G → ℝ}

/-- The quadratic expansion `B(f + a g, f + a g) = B(g,g) a² + 2 B(f,g) a + B(f,f)`. -/
theorem B_quadratic [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C)
    {t : Finset ZLink} (ht : Pos t) {D : ℝ} {g : Ω G → ℝ} (hg : IsLocal g t D) (a : ℝ) :
    B μ (fun U => f U + a * g U) (fun U => f U + a * g U) =
      B μ g g * (a * a) + (2 * B μ f g) * a + B μ f f := by
  haveI := hμ.isProbabilityMeasure μm hR
  have hag : IsLocal (fun U => a * g U) t (|a| * D) := hg.smul a
  rw [B_add_left hf hag (hf.add hag), B_add_right hf hf hag, B_add_right hag hf hag, B_smul_left, B_smul_right,
    B_smul_right, B_smul_left, B_symm μm hR hμ hc hi ht hg hs hf]
  ring

/-- **F1 (Cauchy–Schwarz).** `B(f,g)² ≤ B(f,f) B(g,g)`. -/
theorem B_sq_le [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C)
    {t : Finset ZLink} (ht : Pos t) {D : ℝ} {g : Ω G → ℝ} (hg : IsLocal g t D) :
    B μ f g ^ 2 ≤ B μ f f * B μ g g := by
  have hq : ∀ a : ℝ, 0 ≤ B μ g g * (a * a) + (2 * B μ f g) * a + B μ f f := fun a => by
    rw [← B_quadratic μm hR hμ hc hi hs hf ht hg a]
    exact B_self_nonneg μm hR hμ hc hi (hs.union ht) (hf.add (hg.smul a))
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith

/-- **F1 (consequence).** A zero diagonal kills every entry of the row. -/
theorem B_eq_zero_of_diag [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) (h0 : B μ f f = 0)
    {t : Finset ZLink} (ht : Pos t) {D : ℝ} {g : Ω G → ℝ} (hg : IsLocal g t D) : B μ f g = 0 := by
  have := B_sq_le μm hR hμ hc hi hs hf ht hg
  rw [h0, zero_mul] at this
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))

/-- The converse direction is the case `g = f`. -/
theorem diag_eq_zero_iff_row [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    B μ f f = 0 ↔ ∀ {t : Finset ZLink} {D : ℝ} {g : Ω G → ℝ}, Pos t → IsLocal g t D → B μ f g = 0 :=
  ⟨fun h0 _ _ _ ht hg => B_eq_zero_of_diag μm hR hμ hc hi hs hf h0 ht hg, fun h => h hs hf⟩

/-- **F1 (plane characterisation).** `B(f,f) = 0` iff `f` is orthogonal to every plane observable. -/
theorem diag_eq_zero_iff_plane [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    B μ f f = 0 ↔ ∀ h, IsPlane h → ∫ U, f U * h U ∂μ = 0 := by
  haveI := hμ.isProbabilityMeasure μm hR
  constructor
  · rintro h0 h ⟨t, D, hh, ht⟩
    rw [← B_plane_right μ f hh ht]
    exact B_eq_zero_of_diag μm hR hμ hc hi hs hf h0 (Plane.pos ht) hh
  · intro horth
    refine le_antisymm ?_ (B_self_nonneg μm hR hμ hc hi hs hf)
    refine le_of_forall_le_add_pow (S67.q_nonneg hR.hβ) (S67.q_lt_one hR.hsmall) (a := (2 * C * (s.card : ℝ)) ^ 2) fun r => ?_
    set h := hr μm β χ r s f with hh_def
    have hh : IsLocal h (planeSupp r s) C := isLocal_hr μm hR r hs hf
    have hpl : Plane (planeSupp r s) := plane_planeSupp r s
    have h1 := risk_hr_sub_L_le μm hR hμ hc hi r hs hf
    -- Risk(h) = E[f²] − 2 E[f h] + E[h²] = E[f²] + E[h²] ≥ E[f²]
    have I2 : Integrable (fun U => f U ^ 2) μ := integrable_of_isLocal hf.sq'
    have I4 : Integrable (fun U => f U * h U) μ := integrable_of_isLocal (hf.mul hh)
    have I6 : Integrable (fun U => h U ^ 2) μ := integrable_of_isLocal hh.sq'
    have hrisk : Risk μ f h = (∫ U, f U ^ 2 ∂μ) - 2 * ∫ U, f U * h U ∂μ + ∫ U, h U ^ 2 ∂μ := by
      unfold Risk
      have e : (fun U => (f U - h U) ^ 2) = fun U => (f U ^ 2 - 2 * (f U * h U)) + h U ^ 2 := by
        funext U; ring
      have J1 : Integrable (fun U => f U ^ 2 - 2 * (f U * h U)) μ := I2.sub (I4.const_mul _)
      have J2 : Integrable (fun U => 2 * (f U * h U)) μ := I4.const_mul _
      rw [e, integral_add J1 I6, integral_sub I2 J2, integral_mul_left]
    have horth' : ∫ U, f U * h U ∂μ = 0 := horth h ⟨_, _, hh, hpl⟩
    have hh2 : 0 ≤ ∫ U, h U ^ 2 ∂μ := integral_nonneg fun U => sq_nonneg _
    have hq0 : 0 ≤ S67.q β ^ r := pow_nonneg (S67.q_nonneg hR.hβ) r
    have hq1 : S67.q β ^ r ≤ 1 := pow_le_one₀ (S67.q_nonneg hR.hβ) (S67.q_lt_one hR.hsmall).le
    have h3 : ε β C s r ^ 2 ≤ (2 * C * (s.card : ℝ)) ^ 2 * S67.q β ^ r := by
      unfold ε
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    unfold L at h1
    rw [hrisk, horth'] at h1
    linarith

/-- The reflected covariance. -/
noncomputable def Cov (μ : Measure (Ω G)) (f : Ω G → ℝ) : ℝ :=
  (∫ U, f U * Θ f U ∂μ) - (∫ U, f U ∂μ) * ∫ U, Θ f U ∂μ

/-- `Cov(f, Θf) = B(f − m, f − m)` with `m = E[f]`. -/
theorem cov_eq_B_centred [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    Cov μ f = B μ (fun U => f U - ∫ V, f V ∂μ) (fun U => f U - ∫ V, f V ∂μ) := by
  haveI := hμ.isProbabilityMeasure μm hR
  set m := ∫ V, f V ∂μ with hm
  have hmΘ : ∫ U, Θ f U ∂μ = m := integral_Θ_eq μm hR hμ hc hi hs hf
  have I1 : Integrable f μ := integrable_of_isLocal hf
  have IΘ : Integrable (Θ f) μ := integrable_of_isLocal (isLocal_Θ hf)
  have I3 : Integrable (fun U => f U * Θ f U) μ := integrable_of_isLocal (hf.mul (isLocal_Θ hf))
  have e : (fun U => (f U - m) * Θ (fun U => f U - m) U) =
      fun U => ((f U * Θ f U - m * Θ f U) - m * f U) + m * m := by
    funext U; simp only [Θ]; ring
  have J1 : Integrable (fun U => (f U * Θ f U - m * Θ f U) - m * f U) μ := (I3.sub (IΘ.const_mul _)).sub (I1.const_mul _)
  have J2 : Integrable (fun U => f U * Θ f U - m * Θ f U) μ := I3.sub (IΘ.const_mul _)
  have J3 : Integrable (fun U => m * f U) μ := I1.const_mul _
  have J4 : Integrable (fun U => m * Θ f U) μ := IΘ.const_mul _
  unfold Cov B
  rw [e, integral_add J1 (integrable_const _), integral_sub J2 J3, integral_sub I3 J4,
    integral_mul_left, integral_mul_left, integral_const, measure_univ, ENNReal.one_toReal, one_smul, hmΘ, ← hm]
  ring

/-- **F2 (left).** `0 ≤ Cov(f, Θf)`, by positivity of the centred observable. -/
theorem cov_nonneg [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) : 0 ≤ Cov μ f := by
  rw [cov_eq_B_centred μm hR hμ hc hi hs hf]
  have hloc : IsLocal (fun U => f U - ∫ V, f V ∂μ) (s ∪ ∅) (C + |∫ V, f V ∂μ|) := hf.sub' (IsLocal.const _)
  exact B_self_nonneg μm hR hμ hc hi (hs.union pos_empty) hloc

/-- **F2 (right).** For layer-separated supports, `Cov(f, Θf) ≤ 2 C² |s| q^r` (Stone 67, original readings). -/
theorem cov_le (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ) {r : ℕ}
    {s : Finset ZLink} {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C)
    (hsep : ∀ l ∈ s.image ρ, l ∉ inside r s) :
    Cov μ f ≤ 2 * C ^ 2 * (s.card : ℝ) * S67.q β ^ r := by
  have h := cov_le_of_abs μm hR hμ hf (isLocal_Θ hf) hsep
  unfold Cov
  calc _ ≤ |(∫ U, f U * Θ f U ∂μ) - (∫ U, f U ∂μ) * ∫ U, Θ f U ∂μ| := le_abs_self _
    _ ≤ 2 * C * C * (s.card : ℝ) * S67.q β ^ r := h
    _ = 2 * C ^ 2 * (s.card : ℝ) * S67.q β ^ r := by ring

/-- **F2.** The two-sided bound. Separation is a hypothesis only on the right. -/
theorem cov_two_sided [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) {r : ℕ}
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C)
    (hsep : ∀ l ∈ s.image ρ, l ∉ inside r s) :
    0 ≤ Cov μ f ∧ Cov μ f ≤ 2 * C ^ 2 * (s.card : ℝ) * S67.q β ^ r :=
  ⟨cov_nonneg μm hR hμ hc hi hs hf, cov_le μm hR hμ hf hsep⟩

/-- `Cov(f, Θf) = B(f,f) − m_f²`: the gain of E4 is exactly the reflected covariance. -/
theorem cov_eq_gain [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    Cov μ f = (∫ U, (f U - ∫ V, f V ∂μ) ^ 2 ∂μ) - sInf (riskSet μ f) := by
  rw [gain_eq μm hR hμ hc hi hs hf, gain_eq_cov μm hR hμ hc hi hs hf]; rfl

end Zero

end LatticeGauge.LocalLimit.Ext.W66.S68

/-! ## Certificates -/

#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_quadratic
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_sq_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_eq_zero_of_diag
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.diag_eq_zero_iff_row
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.diag_eq_zero_iff_plane
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Cov
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.cov_eq_B_centred
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.cov_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.cov_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.cov_two_sided
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.cov_eq_gain
