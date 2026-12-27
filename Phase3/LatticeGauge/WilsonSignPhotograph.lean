/-
# Stone 68 (VII) — The photograph: three plaquettes in the sign model at `β = 0`

Scientific architecture: GPT Astra / Can (tape 68-A, feasibility; tape 68-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W68_Signs.lean`
(gate 68-A, 2026-12-22). Human coordination: Jucelha Carvalho. Base: commit cd862831c98d5bbab8413d2bd6f0c389a2825700
(Version 67).

## The question

On the Version 65 measure of the sign model at `β = 0`, can an observable have a nonzero second moment and a
vanishing reflected form, while its modulus is recovered exactly from the plane?

## The statement

* The three symmetries for `ℤˣ`: `signLaw` is inversion-invariant (`instIsInvInvariantSignLaw`, a scoped
  instance), `signChar` is a class function (`signChar_isClassFunction`) and invariant under inversion
  (`signChar_inv`); `Regime 0 signChar` (`regime_zero`).
* The faces `p j = ((j,0,0,0), 1, 2)` for `j = 0, 1, −1`, with readings `R j U = signChar (word (p j) U)`,
  `X = R 0`, `Y = R 1`, `Z = R (−1)`: local on four links each (`isLocal_R`, `faceLinks_p`), pairwise disjoint
  supports, `X` on the plane, `R j ² = 1`; `ρP (p 0) = p 0`, `ρP (p 1) = p (−1)`; `Θ X = X`, `Θ Y = Z`, `Θ Z = Y`.
* `F = (1 + X) Y`, `Θ F = (1 + X) Z`, `H = |F| − 1`; **`H = X` pointwise** (`H_eq_X`).
* **One-link cancellation** (`integral_mul_R_eq_zero`): for any `μ` with `HasLocalLaw signLaw 0 signChar μ`, a
  moment reading one face exactly once, with the other factor exterior to a link of that face, vanishes
  (`integral_mul_eq_integral_mul_K`, `K_beta_zero`, `P_one`, `word_update_sign`, `integral_signLaw`).
  Hence `E[X] = E[F] = E[Θ F] = E[H] = 0`, `E[F²] = 2` (`F² = 2 + 2X`), **`B μ F F = 0`**, **`B μ H H = 1`**,
  `E[(F² − 2)((ΘF)² − 2)] = 4`; `B μ F g = 0` for every bounded local `g` of the closed positive half
  (`B_F_eq_zero`, by Stone 68 (VI)); the gain of `F` over its mean is `0` and that of `H` is `1`
  (`gain_F`, `gain_H`).
* All of it instantiated on `μ0 = Pato.μsign` at `β = 0` (`μ0_hasLocalLaw`, `μ0_B_F_F`, `μ0_B_H_H`, …).

## What is and is not claimed

`F` is not the zero function (`F = 2` on the configuration `1`): a vanishing reflected form is not a vanishing
observable, and no independence is concluded. The plane is part of the support of `F` on purpose; the mean zero
already attains the least quadratic risk among plane predictors of `F`, while the modulus `H = X` is predicted
with zero risk. Nothing is claimed at `β > 0` or for other groups; the sign model at `β = 0` has independent
links, but the proofs use only the one-link identity under the local law. Adapts the prototypes
`C4_Fotografia.avgFace/oddMoment/recover/square` of the feasibility tape (abstract prototypes, not compiled by
the coordination).
-/
import LatticeGauge.WilsonReflectionZero

open MeasureTheory Finset
open LatticeGauge.SignWitness
open scoped LatticeGauge.SignWitness

namespace LatticeGauge.LocalLimit.Ext.W66.S68.Foto

open S67 Pato

/-! ## The three symmetries for the two-sign group -/

/-- The two-sign law is inversion-invariant (inversion is the identity on `ℤˣ`). -/
scoped instance instIsInvInvariantSignLaw : signLaw.IsInvInvariant := by
  constructor
  have : (Inv.inv : ℤˣ → ℤˣ) = id := by funext u; exact Int.units_inv_eq_self u
  rw [Measure.inv, this, Measure.map_id]

theorem signChar_isClassFunction : IsClassFunction signChar := by
  intro h u
  rw [mul_right_comm, mul_inv_cancel, one_mul]

theorem signChar_inv (u : ℤˣ) : signChar u⁻¹ = signChar u := by rw [Int.units_inv_eq_self]

theorem regime_zero : Regime 0 signChar := regime_sign le_rfl (by norm_num)

/-! ## The three faces -/

/-- The face `((j,0,0,0), 1, 2)`. -/
def p (j : ℤ) : ZPlaq := (((j, 0, 0, 0) : ZSite), (1 : Dir), (2 : Dir))

theorem adm_p (j : ℤ) : Adm (p j) := by
  show (1 : Dir).val < (2 : Dir).val
  decide

/-- The reading of a face in the sign model. -/
noncomputable def R (j : ℤ) : Ω ℤˣ → ℝ := fun U => signChar (word (p j) U)

noncomputable def X : Ω ℤˣ → ℝ := R 0
noncomputable def Y : Ω ℤˣ → ℝ := R 1
noncomputable def Z : Ω ℤˣ → ℝ := R (-1)

theorem isLocal_R (j : ℤ) : IsLocal (R j) (faceLinks (p j)) 1 where
  measurable := measurable_signChar.comp (measurable_word _)
  nonneg := zero_le_one
  bound U := abs_signChar_le _
  depends U V h := by simp only [R]; rw [word_depends _ h]

theorem R_sq (j : ℤ) (U : Ω ℤˣ) : R j U * R j U = 1 := signChar_mul_self _

theorem R_eq_one_or (j : ℤ) (U : Ω ℤˣ) : R j U = 1 ∨ R j U = -1 := by
  unfold R
  rcases Int.units_eq_one_or (word (p j) U) with h | h <;> rw [h]
  · exact Or.inl signChar_one
  · exact Or.inr signChar_neg_one

/-- The supports are the four links of each face, at time `j`; they are pairwise disjoint. -/
theorem faceLinks_p (j : ℤ) : faceLinks (p j) =
    {(((j, 0, 0, 0) : ZSite), (1 : Dir)), (((j, 1, 0, 0) : ZSite), (2 : Dir)),
      (((j, 0, 1, 0) : ZSite), (1 : Dir)), (((j, 0, 0, 0) : ZSite), (2 : Dir))} := by
  simp [faceLinks, p, e]

theorem disjoint_p01 : Disjoint (faceLinks (p 0)) (faceLinks (p 1)) := by
  rw [faceLinks_p, faceLinks_p]; decide
theorem disjoint_p0m : Disjoint (faceLinks (p 0)) (faceLinks (p (-1))) := by
  rw [faceLinks_p, faceLinks_p]; decide
theorem disjoint_p1m : Disjoint (faceLinks (p 1)) (faceLinks (p (-1))) := by
  rw [faceLinks_p, faceLinks_p]; decide

theorem plane_p0 : Plane (faceLinks (p 0)) := by
  rw [faceLinks_p]; unfold Plane; decide
theorem pos_p1 : Pos (faceLinks (p 1)) := by
  rw [faceLinks_p]; unfold Pos; decide
theorem pos_p0 : Pos (faceLinks (p 0)) := plane_p0.pos

/-- The plane face is fixed and the two others are exchanged by the reflection. -/
theorem ρP_p0 : ρP (p 0) = p 0 := by decide
theorem ρP_p1 : ρP (p 1) = p (-1) := by decide
theorem ρP_pm : ρP (p (-1)) = p 1 := by decide

theorem Θ_X : Θ X = X := by
  funext U
  simp only [Θ, X, R]
  rw [word_θ_space (by decide) (by decide), ρP_p0]

theorem Θ_Y : Θ Y = Z := by
  funext U
  simp only [Θ, Y, Z, R]
  rw [word_θ_space (by decide) (by decide), ρP_p1]

theorem Θ_Z : Θ Z = Y := by
  funext U
  simp only [Θ, Y, Z, R]
  rw [word_θ_space (by decide) (by decide), ρP_pm]

/-! ## The observables of the photograph -/

noncomputable def F : Ω ℤˣ → ℝ := fun U => (1 + X U) * Y U
noncomputable def H : Ω ℤˣ → ℝ := fun U => |F U| - 1

theorem Θ_F : Θ F = fun U => (1 + X U) * Z U := by
  funext U
  have hX := congrFun Θ_X U
  have hY := congrFun Θ_Y U
  simp only [Θ, F] at *
  rw [hX, hY]

/-- **`H = X` pointwise**: the modulus recovers the plane reading without error. -/
theorem H_eq_X : H = X := by
  funext U
  simp only [H, F]
  have hY : |Y U| = 1 := by
    rcases R_eq_one_or 1 U with h | h <;> simp [Y, h]
  rw [abs_mul, hY, mul_one]
  rcases R_eq_one_or 0 U with h | h
  · simp [X, h]; norm_num
  · simp [X, h]

theorem isLocal_X : IsLocal X (faceLinks (p 0)) 1 := isLocal_R 0
theorem isLocal_Y : IsLocal Y (faceLinks (p 1)) 1 := isLocal_R 1
theorem isLocal_Z : IsLocal Z (faceLinks (p (-1))) 1 := isLocal_R (-1)

theorem isLocal_onePlusX : IsLocal (fun U => 1 + X U) (faceLinks (p 0)) 2 := by
  have h := (IsLocal.const (1 : ℝ)).add isLocal_X
  refine h.mono ?_ ?_
  · simp
  · simp; norm_num

theorem isLocal_F : IsLocal F (faceLinks (p 0) ∪ faceLinks (p 1)) 2 := by
  have h := isLocal_onePlusX.mul isLocal_Y
  refine h.mono (Finset.Subset.refl _) ?_
  norm_num

theorem isLocal_H : IsLocal H (faceLinks (p 0)) 1 := by rw [H_eq_X]; exact isLocal_X

theorem pos_supp_F : Pos (faceLinks (p 0) ∪ faceLinks (p 1)) := pos_p0.union pos_p1

/-! ## Moments by one link at `β = 0` -/

/-- **The one-link cancellation.** A moment that reads one face exactly once, with the other factor exterior
to a link of that face, vanishes at `β = 0`. -/
theorem integral_mul_R_eq_zero {μ : Measure (Ω ℤˣ)} (hμ : HasLocalLaw signLaw 0 signChar μ) {j : ℤ}
    {ℓ : ZLink} (hℓ : ℓ ∈ faceLinks (p j)) {r : Ω ℤˣ → ℝ} {t : Finset ZLink} {D : ℝ} (hr : IsLocal r t D)
    (hℓt : ℓ ∉ t) : ∫ U, r U * R j U ∂μ = 0 := by
  have hp : p j ∈ incident ℓ := mem_incident_of (adm_p j) hℓ
  rw [integral_mul_eq_integral_mul_K signLaw regime_zero hμ ℓ hr hℓt (isLocal_R j)]
  have hK : ∀ U, K signLaw 0 signChar ℓ (R j) U = 0 := fun U => by
    rw [K_beta_zero, P_one, integral_signLaw]
    simp only [R]
    rw [word_update_sign hp U (-1), signChar_mul, signChar_neg_one]
    ring
  simp only [hK, mul_zero, integral_zero]

section Moments
variable {μ : Measure (Ω ℤˣ)} (hμ : HasLocalLaw signLaw 0 signChar μ)

/-- A link of the face at time `1` read by neither other face. -/
def ℓ1 : ZLink := (((1, 0, 0, 0) : ZSite), (1 : Dir))
def ℓ0 : ZLink := (((0, 0, 0, 0) : ZSite), (1 : Dir))
def ℓm : ZLink := (((-1, 0, 0, 0) : ZSite), (1 : Dir))

theorem ℓ1_mem : ℓ1 ∈ faceLinks (p 1) := by rw [faceLinks_p]; decide
theorem ℓ0_mem : ℓ0 ∈ faceLinks (p 0) := by rw [faceLinks_p]; decide
theorem ℓm_mem : ℓm ∈ faceLinks (p (-1)) := by rw [faceLinks_p]; decide
theorem ℓ1_not_mem_0 : ℓ1 ∉ faceLinks (p 0) := by rw [faceLinks_p]; decide
theorem ℓ1_not_mem_0m : ℓ1 ∉ faceLinks (p 0) ∪ faceLinks (p (-1)) := by
  rw [faceLinks_p, faceLinks_p]; decide
theorem ℓm_not_mem_0 : ℓm ∉ faceLinks (p 0) := by rw [faceLinks_p]; decide

theorem F_sq (U : Ω ℤˣ) : F U * F U = 2 + 2 * X U := by
  simp only [F]
  have hX := R_sq 0 U
  have hY := R_sq 1 U
  simp only [X, Y] at *
  nlinarith [hX, hY]

include hμ

theorem integral_X : ∫ U, X U ∂μ = 0 := by
  have := integral_mul_R_eq_zero hμ ℓ0_mem (IsLocal.const (1 : ℝ)) (not_mem_empty ℓ0)
  simpa [X] using this

theorem integral_F : ∫ U, F U ∂μ = 0 :=
  integral_mul_R_eq_zero hμ ℓ1_mem isLocal_onePlusX ℓ1_not_mem_0

theorem integral_ΘF : ∫ U, Θ F U ∂μ = 0 := by
  rw [Θ_F]
  exact integral_mul_R_eq_zero hμ ℓm_mem isLocal_onePlusX ℓm_not_mem_0

theorem integral_F_sq : ∫ U, F U * F U ∂μ = 2 := by
  haveI := hμ.isProbabilityMeasure signLaw regime_zero
  have e : (fun U => F U * F U) = fun U => 2 + 2 * X U := funext F_sq
  rw [e, integral_add (integrable_const _) ((integrable_of_isLocal isLocal_X).const_mul _), integral_mul_left,
    integral_X hμ, integral_const, measure_univ]
  simp

/-- **`B(F,F) = 0`**: the reflected form of `F` vanishes although `F` is not the zero function. -/
theorem B_F_F : B μ F F = 0 := by
  unfold B
  rw [Θ_F]
  have e : (fun U => F U * ((1 + X U) * Z U)) = fun U => ((1 + X U) * (1 + X U) * Z U) * Y U := by
    funext U; simp only [F]; ring
  rw [e]
  have hr : IsLocal (fun U => (1 + X U) * (1 + X U) * Z U) (faceLinks (p 0) ∪ faceLinks (p (-1))) (2 * 2 * 1) := by
    have h := (isLocal_onePlusX.mul isLocal_onePlusX).mul isLocal_Z
    refine h.mono ?_ le_rfl
    simp
  exact integral_mul_R_eq_zero hμ ℓ1_mem hr ℓ1_not_mem_0m

theorem integral_H : ∫ U, H U ∂μ = 0 := by rw [H_eq_X]; exact integral_X hμ

/-- **`B(H,H) = 1`**: the modulus recovers the plane and its reflected form is one. -/
theorem B_H_H : B μ H H = 1 := by
  haveI := hμ.isProbabilityMeasure signLaw regime_zero
  unfold B
  rw [H_eq_X, Θ_X]
  have e : (fun U => X U * X U) = fun _ => (1 : ℝ) := funext (R_sq 0)
  rw [e, integral_const, measure_univ]; simp

/-- Complementary control: `E[(F² − 2)((ΘF)² − 2)] = 4`. -/
theorem integral_fourth : ∫ U, (F U * F U - 2) * (Θ F U * Θ F U - 2) ∂μ = 4 := by
  haveI := hμ.isProbabilityMeasure signLaw regime_zero
  have hΘsq : ∀ U, Θ F U * Θ F U = 2 + 2 * X U := fun U => by
    rw [Θ_F]
    simp only
    have hX := R_sq 0 U
    have hZ := R_sq (-1) U
    simp only [X, Z] at *
    nlinarith [hX, hZ]
  have e : (fun U => (F U * F U - 2) * (Θ F U * Θ F U - 2)) = fun _ => (4 : ℝ) := by
    funext U
    rw [F_sq, hΘsq]
    have hX := R_sq 0 U
    simp only [X] at *
    nlinarith [hX]
  rw [e, integral_const, measure_univ]; simp

/-- **F1 applied to `F`**: `B(F, g) = 0` for every bounded local `g` of the closed positive half. -/
theorem B_F_eq_zero {t : Finset ZLink} (ht : Pos t) {D : ℝ} {g : Ω ℤˣ → ℝ} (hg : IsLocal g t D) :
    B μ F g = 0 :=
  B_eq_zero_of_diag signLaw regime_zero hμ signChar_isClassFunction signChar_inv pos_supp_F isLocal_F (B_F_F hμ)
    ht hg

/-- The gain of `F` over its mean is zero: the plane does not improve the quadratic prediction of `F`. -/
theorem gain_F : (∫ U, (F U - ∫ V, F V ∂μ) ^ 2 ∂μ) - sInf (riskSet μ F) = 0 := by
  rw [gain_eq signLaw regime_zero hμ signChar_isClassFunction signChar_inv pos_supp_F isLocal_F, B_F_F hμ,
    integral_F hμ]
  ring

/-- The gain of `H` over its mean is one: the modulus is predicted exactly by the plane. -/
theorem gain_H : (∫ U, (H U - ∫ V, H V ∂μ) ^ 2 ∂μ) - sInf (riskSet μ H) = 1 := by
  rw [gain_eq signLaw regime_zero hμ signChar_isClassFunction signChar_inv pos_p0 isLocal_H, B_H_H hμ,
    integral_H hμ]
  ring

end Moments

/-! ## On the Version 65 measure itself -/

/-- The sign measure of Version 65 at `β = 0`. -/
noncomputable def μ0 : Measure (Ω ℤˣ) := μsign (β := 0) le_rfl (by norm_num)

theorem μ0_hasLocalLaw : HasLocalLaw signLaw 0 signChar μ0 := μsign_hasLocalLaw _ _

theorem μ0_integral_X : ∫ U, X U ∂μ0 = 0 := integral_X μ0_hasLocalLaw
theorem μ0_integral_F : ∫ U, F U ∂μ0 = 0 := integral_F μ0_hasLocalLaw
theorem μ0_integral_ΘF : ∫ U, Θ F U ∂μ0 = 0 := integral_ΘF μ0_hasLocalLaw
theorem μ0_integral_F_sq : ∫ U, F U * F U ∂μ0 = 2 := integral_F_sq μ0_hasLocalLaw
theorem μ0_B_F_F : B μ0 F F = 0 := B_F_F μ0_hasLocalLaw
theorem μ0_integral_H : ∫ U, H U ∂μ0 = 0 := integral_H μ0_hasLocalLaw
theorem μ0_B_H_H : B μ0 H H = 1 := B_H_H μ0_hasLocalLaw
theorem μ0_integral_fourth : ∫ U, (F U * F U - 2) * (Θ F U * Θ F U - 2) ∂μ0 = 4 := integral_fourth μ0_hasLocalLaw

end LatticeGauge.LocalLimit.Ext.W66.S68.Foto

/-! ## Certificates -/

#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.instIsInvInvariantSignLaw
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.signChar_isClassFunction
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.signChar_inv
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.regime_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.p
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.adm_p
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.R
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.X
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.Y
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.Z
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.isLocal_R
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.R_sq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.R_eq_one_or
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.faceLinks_p
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.disjoint_p01
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.disjoint_p0m
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.disjoint_p1m
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.plane_p0
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.pos_p1
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.pos_p0
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.ρP_p0
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.ρP_p1
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.ρP_pm
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.Θ_X
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.Θ_Y
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.Θ_Z
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.F
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.H
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.Θ_F
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.H_eq_X
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.isLocal_X
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.isLocal_Y
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.isLocal_Z
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.isLocal_onePlusX
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.isLocal_F
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.isLocal_H
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.pos_supp_F
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.integral_mul_R_eq_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.ℓ1
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.ℓ0
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.ℓm
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.ℓ1_mem
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.ℓ0_mem
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.ℓm_mem
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.ℓ1_not_mem_0
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.ℓ1_not_mem_0m
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.ℓm_not_mem_0
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.F_sq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.integral_X
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.integral_F
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.integral_ΘF
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.integral_F_sq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.B_F_F
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.integral_H
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.B_H_H
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.integral_fourth
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.B_F_eq_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.gain_F
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.gain_H
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.μ0
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.μ0_hasLocalLaw
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.μ0_integral_X
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.μ0_integral_F
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.μ0_integral_ΘF
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.μ0_integral_F_sq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.μ0_B_F_F
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.μ0_integral_H
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.μ0_B_H_H
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Foto.μ0_integral_fourth
