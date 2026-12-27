/-
# Stone 68 (V) — The optimal prediction gain of the plane

Scientific architecture: GPT Astra / Can (tape 68-A, feasibility; tape 68-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W68_Gain.lean`
(gate 68-A, 2026-12-22). Human coordination: Jucelha Carvalho. Base: commit cd862831c98d5bbab8413d2bd6f0c389a2825700
(Version 67).

## The question

Among all bounded observables local on the plane, what is the least quadratic risk in predicting an observable of
the closed positive half, and what does the gain over the mean measure?

## The statement

* `IsPlane h`: `h` is local on some finite set of links of height `0`, with some bound. `Risk μ f h = E[(f − h)²]`,
  `L μ f = E[f²] − B μ f f`, `riskSet μ f = {Risk μ f h : IsPlane h}`.
* **E1.** For `Pos s`, `IsLocal f s C` and a plane `h`: `Risk μ f h − L μ f = B μ (f − h) (f − h)` (`risk_sub_L`,
  using `Θ h = h`, symmetry and bilinearity of Stone 68 (IV)); hence `L μ f ≤ Risk μ f h` (`L_le_risk`).
* **E2.** With the predictor `hr r s f` of Stone 68 (III) and the **original** blocks of `f`:
  `B μ (f − hr f) (f − hr f) = ∫ (Kp f − hr f)(U) · (Kp f − hr f)(θ U) dμ` (`B_residual_eq`; the plane predictor
  is fixed by both kernels), hence **`0 ≤ Risk μ f (hr r s f) − L μ f ≤ ε(β, C, s, r)²`**
  (`risk_hr_sub_L_nonneg`, `risk_hr_sub_L_le`). The bound is an upper bound on the excess risk, not an equality.
* **E3.** `L μ f` is the greatest lower bound of `riskSet μ f` (`isGLB_riskSet`) and
  **`sInf (riskSet μ f) = L μ f`** (`sInf_riskSet`); the set is nonempty (`h = 0`). No minimiser with a fixed
  finite support is claimed; the infimum is approached by `hr r s f`, whose plane support may grow with `r`.
* **E4.** `E[(f − c)²] = E[(f − m)²] + (c − m)²` with `m = E[f]` (`risk_const`, `risk_mean_le`,
  `integral_sq_sub_mean`); **`E[(f − m)²] − sInf (riskSet μ f) = B μ f f − m²`** (`gain_eq`) and
  `B μ f f − m² = E[f Θf] − E[f] E[Θf]` (`gain_eq_cov`); the gain over the zero predictor is `B μ f f` (`gain_zero_eq`).

## What is and is not claimed

Hypotheses as in Stone 68 (IV). The infimum is over all `IsPlane` predictors, each with its own support and
bound; the plane supports are sets of links, not of sites. The gain over the best constant is the reflected
covariance `B(f,f) − E[f]²`, which is not `B(f,f)` unless `E[f] = 0`. Adapts the prototypes
`C3_Previsao.riskInf/riskGap/centeredGain` of the feasibility tape (abstract prototypes, not compiled by the
coordination).
-/
import LatticeGauge.WilsonReflectionSeam

open MeasureTheory Finset Filter Topology

namespace LatticeGauge.LocalLimit.Ext.W66.S68

open S67

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

/-- A plane observable: some finite support of height zero and some bound. -/
def IsPlane {G : Type*} [MeasurableSpace G] (h : Ω G → ℝ) : Prop := ∃ t D, IsLocal h t D ∧ Plane t

theorem isPlane_zero {G : Type*} [MeasurableSpace G] : IsPlane (fun _ : Ω G => (0 : ℝ)) :=
  ⟨∅, |0|, IsLocal.const 0, plane_empty⟩

/-- The quadratic risk of predicting `f` by `h`. -/
noncomputable def Risk (μ : Measure (Ω G)) (f h : Ω G → ℝ) : ℝ := ∫ U, (f U - h U) ^ 2 ∂μ

/-- The lower value `L = E[f²] − B(f,f)`. -/
noncomputable def L (μ : Measure (Ω G)) (f : Ω G → ℝ) : ℝ := (∫ U, f U ^ 2 ∂μ) - B μ f f

/-- The set of risks over plane predictors. -/
def riskSet (μ : Measure (Ω G)) (f : Ω G → ℝ) : Set ℝ := {x | ∃ h, IsPlane h ∧ x = Risk μ f h}

section Gain
variable {β : ℝ} {χ : G → ℝ}

/-- **E1.** For a plane predictor, `Risk(h) − L = B(f−h, f−h)`. -/
theorem risk_sub_L [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C)
    {t : Finset ZLink} {D : ℝ} {h : Ω G → ℝ} (hh : IsLocal h t D) (ht : Plane t) :
    Risk μ f h - L μ f = B μ (fun U => f U - h U) (fun U => f U - h U) := by
  haveI := hμ.isProbabilityMeasure μm hR
  have hΘh : Θ h = h := Θ_of_plane hh ht
  have hΘhU : ∀ U, h (θ U) = h U := fun U => congrFun hΘh U
  have I1 : Integrable (fun U => (f U - h U) ^ 2) μ := integrable_of_isLocal (hf.sub' hh).sq'
  have I2 : Integrable (fun U => f U ^ 2) μ := integrable_of_isLocal hf.sq'
  have I3 : Integrable (fun U => f U * Θ f U) μ := integrable_of_isLocal (hf.mul (isLocal_Θ hf))
  have I4 : Integrable (fun U => f U * h U) μ := integrable_of_isLocal (hf.mul hh)
  have I5 : Integrable (fun U => h U * Θ f U) μ := integrable_of_isLocal (hh.mul (isLocal_Θ hf))
  have key : (fun U => (f U - h U) * Θ (fun U => f U - h U) U) =
      fun U => (((f U - h U) ^ 2 - f U ^ 2) + f U * Θ f U) + (f U * h U - h U * Θ f U) := by
    funext U; simp only [Θ]; rw [hΘhU U]; ring
  have hsym : ∫ U, f U * h U ∂μ = ∫ U, h U * Θ f U ∂μ := by
    have h1 : B μ f h = ∫ U, f U * h U ∂μ := B_plane_right μ f hh ht
    have h2 : B μ h f = ∫ U, h U * Θ f U ∂μ := rfl
    rw [← h1, ← h2]
    exact B_symm μm hR hμ hc hi hs hf (Plane.pos ht) hh
  have J1 : Integrable (fun U => ((f U - h U) ^ 2 - f U ^ 2) + f U * Θ f U) μ := (I1.sub I2).add I3
  have J2 : Integrable (fun U => f U * h U - h U * Θ f U) μ := I4.sub I5
  have J3 : Integrable (fun U => (f U - h U) ^ 2 - f U ^ 2) μ := I1.sub I2
  unfold Risk L B
  rw [key, integral_add J1 J2, integral_add J3 I3, integral_sub I1 I2, integral_sub I4 I5, hsym]
  ring

/-- **E1 (sign).** `L ≤ Risk(h)` for every plane predictor. -/
theorem L_le_risk [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C)
    {t : Finset ZLink} {D : ℝ} {h : Ω G → ℝ} (hh : IsLocal h t D) (ht : Plane t) :
    L μ f ≤ Risk μ f h := by
  have h1 := risk_sub_L μm hR hμ hc hi hs hf hh ht
  have h2 := B_self_nonneg μm hR hμ hc hi (hs.union (Plane.pos ht)) (hf.sub' hh)
  linarith

/-- Subtraction under the block kernel. -/
theorem KΛ_sub' (hR : Regime β χ) {ι : Type*} [Fintype ι] (e : ι → ZLink) {f h : Ω G → ℝ} {C D : ℝ}
    (mf : Measurable f) (hf : ∀ U, |f U| ≤ C) (mh : Measurable h) (hh : ∀ U, |h U| ≤ D) (U : Ω G) :
    KΛ μm β χ e (fun V => f V - h V) U = KΛ μm β χ e f U - KΛ μm β χ e h U := by
  have e1 : (fun V => f V - h V) = fun V => f V + (fun V => (-1 : ℝ) * h V) V := by funext V; ring
  rw [e1, KΛ_add μm hR e mf hf (mh.const_mul _) (D := D) (fun V => by simp only [neg_one_mul, abs_neg]; exact hh V),
    KΛ_smul]
  ring

/-- **E2 (seam for the residual on the original blocks of `f`).**
`B(f−hᵣf, f−hᵣf) = E[(K₊f − hᵣf)(U) · (K₊f − hᵣf)(θU)]`. -/
theorem B_residual_eq [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (r : ℕ)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    B μ (fun U => f U - hr μm β χ r s f U) (fun U => f U - hr μm β χ r s f U) =
      ∫ U, (Kp μm β χ r s f U - hr μm β χ r s f U) * (Kp μm β χ r s f (θ U) - hr μm β χ r s f (θ U)) ∂μ := by
  set h := hr μm β χ r s f with hh_def
  have hh : IsLocal h (planeSupp r s) C := isLocal_hr μm hR r hs hf
  have hpl : Plane (planeSupp r s) := plane_planeSupp r s
  have hres : IsLocal (fun U => f U - h U) (s ∪ planeSupp r s) (C + C) := hf.sub' hh
  have hΘres := isLocal_Θ hres
  -- the block of f and its reflection
  set e := blockOf (A r s) with he_def
  have he : Function.Injective e := blockOf_injective _
  have he' : Function.Injective (ρ ∘ e) := injective_ρA r s
  -- K e (f − h) = Kp f − h
  have hKe : ∀ U, KΛ μm β χ e (fun V => f V - h V) U = Kp μm β χ r s f U - h U := fun U => by
    rw [KΛ_sub' μm hR e hf.measurable hf.bound hh.measurable hh.bound]
    unfold Kp
    rw [KΛ_of_not_reads μm hR e hh (fun l hl => not_mem_range_A_of_nonpos (hpl l hl).le)]
  -- step 1: the reflected residual is exterior to the positive block
  have step1 : ∫ U, (f U - h U) * Θ (fun U => f U - h U) U ∂μ =
      ∫ U, Θ (fun U => f U - h U) U * KΛ μm β χ e (fun V => f V - h V) U ∂μ := by
    have e1 : (fun U => (f U - h U) * Θ (fun U => f U - h U) U) =
        fun U => Θ (fun U => f U - h U) U * (f U - h U) := by funext U; ring
    rw [e1]
    exact integral_mul_eq_integral_mul_KΛ μm hR hμ he hΘres
      (fun l hl => not_mem_range_A_of_nonpos (image_ρ_nonpos (hs.union (Plane.pos hpl)) l hl)) hres
  -- the exterior factor Kp f − h is local on nonnegative links
  have hext : IsLocal (fun U => Kp μm β χ r s f U - h U)
      (((s ∪ starΛ e).filter fun l => l ∉ Set.range e) ∪ planeSupp r s) (C + C) :=
    (isLocal_Kp μm hR r hf).sub' hh
  have hext_nonneg : ∀ l ∈ ((s ∪ starΛ e).filter fun l => l ∉ Set.range e) ∪ planeSupp r s, 0 ≤ z l :=
    fun l hl => by
      rcases mem_union.mp hl with h1 | h1
      · exact Kp_supp_nonneg r hs l h1
      · exact (hpl l h1).ge
  -- step 2: the exterior factor is exterior to the negative block
  have step2 : ∫ U, (Kp μm β χ r s f U - h U) * Θ (fun U => f U - h U) U ∂μ =
      ∫ U, (Kp μm β χ r s f U - h U) * KΛ μm β χ (ρ ∘ e) (Θ (fun U => f U - h U)) U ∂μ :=
    integral_mul_eq_integral_mul_KΛ μm hR hμ he' hext
      (fun l hl => not_mem_range_ρA_of_nonneg (hext_nonneg l hl)) hΘres
  have hKe' : ∀ U, KΛ μm β χ (ρ ∘ e) (Θ (fun U => f U - h U)) U = Kp μm β χ r s f (θ U) - h (θ U) := fun U => by
    rw [KΛ_reflect μm hc hi he, hKe]
  unfold B
  rw [step1]
  have e2 : (fun U => Θ (fun U => f U - h U) U * KΛ μm β χ e (fun V => f V - h V) U) =
      fun U => (Kp μm β χ r s f U - h U) * Θ (fun U => f U - h U) U := by
    funext U; rw [hKe]; ring
  rw [e2, step2]
  congr 1; funext U; rw [hKe']

/-- **E2 (the bound).** `0 ≤ Risk(hᵣ f) − L ≤ εᵣ(f)²`, on the original blocks of `f`. -/
theorem risk_hr_sub_L_le [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (r : ℕ)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    Risk μ f (hr μm β χ r s f) - L μ f ≤ ε β C s r ^ 2 := by
  haveI := hμ.isProbabilityMeasure μm hR
  rw [risk_sub_L μm hR hμ hc hi hs hf (isLocal_hr μm hR r hs hf) (plane_planeSupp r s),
    B_residual_eq μm hR hμ hc hi r hs hf]
  have hε := ε_nonneg hR.hβ hf.nonneg s r
  have hpt : ∀ U, ‖(Kp μm β χ r s f U - hr μm β χ r s f U) * (Kp μm β χ r s f (θ U) - hr μm β χ r s f (θ U))‖ ≤
      ε β C s r ^ 2 := fun U => by
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (Kp_sub_hr_le μm hR r hs hf U) (Kp_sub_hr_le μm hR r hs hf (θ U)) (abs_nonneg _) hε
  have := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hpt)
  rw [Real.norm_eq_abs, measure_univ, ENNReal.one_toReal, mul_one] at this
  exact (le_abs_self _).trans this

theorem risk_hr_sub_L_nonneg [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (r : ℕ)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    0 ≤ Risk μ f (hr μm β χ r s f) - L μ f := by
  have := L_le_risk μm hR hμ hc hi hs hf (isLocal_hr μm hR r hs hf) (plane_planeSupp r s)
  linarith

/-- **E3 (the infimum).** `L` is the greatest lower bound of the risks over plane predictors. -/
theorem isGLB_riskSet [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    IsGLB (riskSet μ f) (L μ f) := by
  constructor
  · rintro x ⟨h, ⟨t, D, hh, ht⟩, rfl⟩
    exact L_le_risk μm hR hμ hc hi hs hf hh ht
  · intro b hb
    refine le_of_forall_le_add_pow (S67.q_nonneg hR.hβ) (S67.q_lt_one hR.hsmall) (a := (2 * C * (s.card : ℝ)) ^ 2) fun r => ?_
    have h1 : b ≤ Risk μ f (hr μm β χ r s f) := hb ⟨hr μm β χ r s f, isPlaneLocal_hr μm hR r hs hf, rfl⟩
    have h2 := risk_hr_sub_L_le μm hR hμ hc hi r hs hf
    have hq0 : 0 ≤ S67.q β ^ r := pow_nonneg (S67.q_nonneg hR.hβ) r
    have hq1 : S67.q β ^ r ≤ 1 := pow_le_one₀ (S67.q_nonneg hR.hβ) (S67.q_lt_one hR.hsmall).le
    have h3 : ε β C s r ^ 2 ≤ (2 * C * (s.card : ℝ)) ^ 2 * S67.q β ^ r := by
      unfold ε
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    linarith

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem riskSet_nonempty (μ : Measure (Ω G)) (f : Ω G → ℝ) : (riskSet μ f).Nonempty :=
  ⟨Risk μ f (fun _ => 0), fun _ => 0, isPlane_zero, rfl⟩

/-- **E3.** `sInf {Risk(h) : h plane} = L`. -/
theorem sInf_riskSet [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    sInf (riskSet μ f) = L μ f :=
  (isGLB_riskSet μm hR hμ hc hi hs hf).csInf_eq (riskSet_nonempty μ f)

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- The quadratic risk of a constant: `E[(f − c)²] = E[(f − m)²] + (c − m)²`, `m = E[f]`. -/
theorem risk_const {μ : Measure (Ω G)} [IsProbabilityMeasure μ] {s : Finset ZLink} {C : ℝ} {f : Ω G → ℝ}
    (hf : IsLocal f s C) (c : ℝ) :
    ∫ U, (f U - c) ^ 2 ∂μ = (∫ U, (f U - ∫ V, f V ∂μ) ^ 2 ∂μ) + (c - ∫ V, f V ∂μ) ^ 2 := by
  set m := ∫ V, f V ∂μ
  have I2 : Integrable (fun U => f U ^ 2) μ := integrable_of_isLocal hf.sq'
  have I1 : Integrable f μ := integrable_of_isLocal hf
  have e : ∀ c : ℝ, (fun U => (f U - c) ^ 2) = fun U => (f U ^ 2 - (2 * c) * f U) + c ^ 2 := by
    intro c; funext U; ring
  have hc : ∀ c : ℝ, ∫ U, (f U - c) ^ 2 ∂μ = (∫ U, f U ^ 2 ∂μ) - 2 * c * m + c ^ 2 := fun c => by
    have J1 : Integrable (fun U => f U ^ 2 - 2 * c * f U) μ := I2.sub (I1.const_mul _)
    have J2 : Integrable (fun U => 2 * c * f U) μ := I1.const_mul _
    rw [e c, integral_add J1 (integrable_const _), integral_sub I2 J2, integral_mul_left, integral_const,
      measure_univ, ENNReal.one_toReal, one_smul]
  rw [hc c, hc m]; ring

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- **E4 (the mean is the best constant).** -/
theorem risk_mean_le {μ : Measure (Ω G)} [IsProbabilityMeasure μ] {s : Finset ZLink} {C : ℝ} {f : Ω G → ℝ}
    (hf : IsLocal f s C) (c : ℝ) :
    ∫ U, (f U - ∫ V, f V ∂μ) ^ 2 ∂μ ≤ ∫ U, (f U - c) ^ 2 ∂μ := by
  rw [risk_const hf c]; nlinarith [sq_nonneg (c - ∫ V, f V ∂μ)]

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem integral_sq_sub_mean {μ : Measure (Ω G)} [IsProbabilityMeasure μ] {s : Finset ZLink} {C : ℝ} {f : Ω G → ℝ}
    (hf : IsLocal f s C) :
    ∫ U, (f U - ∫ V, f V ∂μ) ^ 2 ∂μ = (∫ U, f U ^ 2 ∂μ) - (∫ V, f V ∂μ) ^ 2 := by
  have := risk_const (μ := μ) hf 0
  simp only [sub_zero, zero_sub, neg_sq] at this
  linarith

/-- **E4 (what the gain measures).** `E[(f − m_f)²] − inf_h Risk(h) = B(f,f) − m_f²`. -/
theorem gain_eq [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    (∫ U, (f U - ∫ V, f V ∂μ) ^ 2 ∂μ) - sInf (riskSet μ f) = B μ f f - (∫ V, f V ∂μ) ^ 2 := by
  haveI := hμ.isProbabilityMeasure μm hR
  rw [sInf_riskSet μm hR hμ hc hi hs hf, integral_sq_sub_mean hf]
  unfold L; ring

/-- **E4 (the gain is the reflected covariance).** `B(f,f) − m_f² = E[f Θf] − E[f] E[Θf]`. -/
theorem gain_eq_cov [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    B μ f f - (∫ V, f V ∂μ) ^ 2 = (∫ U, f U * Θ f U ∂μ) - (∫ U, f U ∂μ) * ∫ U, Θ f U ∂μ := by
  rw [integral_Θ_eq μm hR hμ hc hi hs hf]; unfold B; ring

/-- The gain over the zero predictor is `B(f,f)` itself (no centring). -/
theorem gain_zero_eq [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    Risk μ f (fun _ => 0) - sInf (riskSet μ f) = B μ f f := by
  rw [sInf_riskSet μm hR hμ hc hi hs hf]; unfold Risk L; simp

end Gain

end LatticeGauge.LocalLimit.Ext.W66.S68

/-! ## Certificates -/

#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.IsPlane
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.isPlane_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Risk
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.L
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.riskSet
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.risk_sub_L
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.L_le_risk
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.KΛ_sub'
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_residual_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.risk_hr_sub_L_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.risk_hr_sub_L_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.isGLB_riskSet
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.riskSet_nonempty
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.sInf_riskSet
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.risk_const
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.risk_mean_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.integral_sq_sub_mean
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.gain_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.gain_eq_cov
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.gain_zero_eq
