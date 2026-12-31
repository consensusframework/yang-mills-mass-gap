/-
# Stone 70 (G) — The one-step covariance identity in the sign model

Scientific architecture: GPT Astra / Can. Construction: Fable (promoted from 70-A).
Human coordination: Jucelha Carvalho.
Base: commit 121378ea4a976be432efdc514d3e304ac1da7203 (Version 69).

For the specific spatial plaquettes X and Y of Stone 68 at consecutive time levels,
the connected diagonal at JX equals E[XY] − E[X]E[Y]. This is an identity under
the stated sign-model local law and parameter bounds. At β = 0 it vanishes.
Nonzero covariance would distinguish T from PH and force survival of the centred
vector through all positive finite powers. These implications are conditional.
Neither nonvanishing nor positivity at any positive β is established here.
-/
import LatticeGauge.WilsonReflectedPlane
import LatticeGauge.WilsonSignPhotograph

open MeasureTheory
open scoped InnerProductSpace
open LatticeGauge.SignWitness
open scoped LatticeGauge.SignWitness

namespace LatticeGauge.LocalLimit.Ext.W66.S70.Frontier
open S67 S68 S69 S70 S68.Foto Pato
open scoped LatticeGauge.LocalLimit.Ext.W66.S68.Foto

noncomputable section

/-! ## G-a — the one-step translation of the photograph -/

/-- The holonomy word of a translated configuration is the word of the translated face. -/
theorem word_translate {G : Type*} [Group G] (p : ZPlaq) (v : ZSite) (U : Ω G) :
    word p (LocalLimit.T v U) = word (p.1 + v, p.2) U := by
  unfold word LocalLimit.T
  simp only [add_right_comm _ v]

theorem p_zero_add_e0 : (p 0).1 + e 0 = (p 1).1 := by
  simp only [p, e]; rfl

/-- The time step carries the reading of the face `p 0` to the face `p 1`: `Tn 1 X = Y`. -/
theorem Tn_one_X : Tn 1 X = Y := by
  funext U
  show Foto.R 0 (LocalLimit.T (1 • e 0) U) = Foto.R 1 U
  unfold Foto.R
  rw [one_smul, word_translate, p_zero_add_e0]
  rfl

/-! ## G-b — the detector reads the covariance -/

variable {β : ℝ} {μ : Measure (Ω ℤˣ)}

/-- `X` as an element of the domain. -/
def Xv : V ℤˣ := ⟨X, faceLinks (p 0), 1, pos_p0, isLocal_X⟩

/-- The covariance of the two consecutive readings. -/
def cov : ℝ := (∫ U, X U * Y U ∂μ) - (∫ U, X U ∂μ) * (∫ U, Y U ∂μ)

theorem integral_Y_eq_integral_X (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) (hμ : HasLocalLaw signLaw β signChar μ) :
    ∫ U, Y U ∂μ = ∫ U, X U ∂μ := by
  rw [← Tn_one_X]; exact integral_Tn signLaw (regime_sign hβ hs) hμ isLocal_X.measurable 1

/-- The detector of F1 evaluated at `JX` is the covariance of `X` and `Y`. -/
theorem detector_X (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) (hμ : HasLocalLaw signLaw β signChar μ) :
    ⟪(S70.T signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv -
        PH signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv)
        (J signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv Xv),
      J signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv Xv⟫_ℝ = cov (μ := μ) := by
  rw [ContinuousLinearMap.sub_apply, inner_sub_left,
    inner_T_J_plane signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv
      (g := Xv) isLocal_X plane_p0,
    inner_PH_J, cov, integral_Y_eq_integral_X hβ hs hμ]
  have hX : ((Xv : V ℤˣ) : Ω ℤˣ → ℝ) = X := rfl
  simp only [hX]
  rw [Tn_one_X, sq]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => mul_comm _ _)

/-- If the covariance is nonzero, the step is not the projection. -/
theorem T_ne_PH_of_cov_ne_zero (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) (hμ : HasLocalLaw signLaw β signChar μ) (h : cov (μ := μ) ≠ 0) :
    S70.T signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv ≠
      PH signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv := by
  intro e
  apply h
  rw [← detector_X hβ hs hμ, e, sub_self, ContinuousLinearMap.zero_apply, inner_zero_left]

/-- If the covariance is nonzero, the centred vector survives the first step … -/
theorem T_J_X_ne_PH_of_cov_ne_zero (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) (hμ : HasLocalLaw signLaw β signChar μ) (h : cov (μ := μ) ≠ 0) :
    S70.T signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv
        (J signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv Xv) ≠
      PH signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv
        (J signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv Xv) := by
  intro e
  apply h
  rw [← detector_X hβ hs hμ, ContinuousLinearMap.sub_apply, e, sub_self, inner_zero_left]

/-- … and, by the no-delay property (F2), every finite step. -/
theorem pow_T_J_X_ne_PH_of_cov_ne_zero (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) (hμ : HasLocalLaw signLaw β signChar μ) (h : cov (μ := μ) ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (S70.T signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv ^ k)
        (J signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv Xv) ≠
      PH signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv
        (J signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv Xv) := by
  intro e
  apply T_J_X_ne_PH_of_cov_ne_zero hβ hs hμ h
  have e' : (S70.T signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv ^ k)
      (J signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv Xv) =
      (S70.T signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv ^ k)
      (PH signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv
        (J signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv Xv)) := by
    rw [e, pow_T_PH]
  have := (pow_T_eq_iff' signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv hk _ _).mp e'
  rwa [T_PH] at this

/-- Strict positivity of the covariance for the specified measure; no existence is asserted. -/
def CovPos : Prop := 0 < cov (μ := μ)

/-- Conditional reading: a positive covariance would give the witness. -/
theorem witness_of_CovPos (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) (hμ : HasLocalLaw signLaw β signChar μ) (h : CovPos (μ := μ)) {k : ℕ} (hk : 1 ≤ k) :
    (S70.T signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv ^ k)
        (J signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv Xv) ≠
      PH signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv
        (J signLaw (regime_sign hβ hs) hμ signChar_isClassFunction signChar_inv Xv) :=
  pow_T_J_X_ne_PH_of_cov_ne_zero hβ hs hμ (ne_of_gt h) hk

/-! ## Consistency at `β = 0`: the detector must read zero -/

/-- At `β = 0` the covariance vanishes (the detector reads `0` because `T = PH`). -/
theorem cov_zero_of_beta_zero {μ : Measure (Ω ℤˣ)} (hμ0 : HasLocalLaw signLaw 0 signChar μ) :
    cov (μ := μ) = 0 := by
  rw [← detector_X le_rfl (by norm_num) hμ0, T_eq_PH_of_q_zero _ _ _ _ _ S67.q_zero, sub_self,
    ContinuousLinearMap.zero_apply, inner_zero_left]

/-- Hence `E[XY] = E[X]E[Y]` at `β = 0`, obtained through the Hilbert space rather than by direct integration. -/
theorem integral_X_mul_Y_of_beta_zero {μ : Measure (Ω ℤˣ)} (hμ0 : HasLocalLaw signLaw 0 signChar μ) :
    ∫ U, X U * Y U ∂μ = (∫ U, X U ∂μ) * (∫ U, Y U ∂μ) :=
  sub_eq_zero.mp (cov_zero_of_beta_zero hμ0)

end

end LatticeGauge.LocalLimit.Ext.W66.S70.Frontier

#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.word_translate
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.p_zero_add_e0
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.Tn_one_X
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.Xv
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.cov
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.integral_Y_eq_integral_X
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.detector_X
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.T_ne_PH_of_cov_ne_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.T_J_X_ne_PH_of_cov_ne_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.pow_T_J_X_ne_PH_of_cov_ne_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.CovPos
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.witness_of_CovPos
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.cov_zero_of_beta_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.integral_X_mul_Y_of_beta_zero
