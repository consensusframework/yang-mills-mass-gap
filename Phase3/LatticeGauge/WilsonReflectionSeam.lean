/-
# Stone 68 (IV) — The reflected form: exact seam, symmetry and semidefinite positivity

Scientific architecture: GPT Astra / Can (tape 68-A, feasibility; tape 68-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W68_Seam.lean`
(gate 68-A, 2026-12-22). Human coordination: Jucelha Carvalho. Base: commit cd862831c98d5bbab8413d2bd6f0c389a2825700
(Version 67).

## The question

For a probability `μ` with the local laws of Version 65, is the reflected form `B(f, g) = E[f · Θ g]` symmetric
and positive semidefinite on the bounded local observables of the closed positive half?

## The statement

* **Helpers.** Three real-analysis lemmas: a bound `a q^r` valid for every `r` with `0 ≤ q < 1` forces equality,
  nonnegativity or a limit inequality (`eq_of_forall_abs_sub_le_pow`, `nonneg_of_forall_neg_pow_le`,
  `le_of_forall_le_add_pow`). Subtraction, negation and square of local observables (`IsLocal.sub'`,
  `IsLocal.neg'`, `IsLocal.sq'`, in the namespace of `IsLocal`).
* **D1 (exact seam).** For `Pos s`, `Pos t`, `IsLocal f s C`, `IsLocal g t D` and **any** `r`:
  **`B μ f g = ∫ Kp r s f U · Km r t (Θ g) U dμ`** (`B_eq_KK`), by two applications of the Stone 66 exterior-factor
  identity `integral_mul_eq_integral_mul_KΛ`: `Θ g` is exterior to the positive block of `f`, and `Kp f` is
  exterior to the reflected block of `g`. Only the two exclusions and `HasLocalLaw` are used; the three symmetries
  do not enter here.
* **D2.** Pointwise, the seam integrand is within `D ε(f) + C ε(g)` of the product of the two plane predictors
  (`KK_sub_hh_le`), hence `|B μ f g − ∫ hr f · hr g dμ| ≤ D ε(f) + C ε(g)` (`B_sub_hh_le`). Letting `r → ∞`:
  **`B μ f g = B μ g f`** (`B_symm`), **`0 ≤ B μ f f`** (`B_self_nonneg`) and **`∫ Θ f dμ = ∫ f dμ`**
  (`integral_Θ_eq`, the case `g = 1`).
* **Bilinearity** over bounded local observables (`B_add_left`, `B_sub_left`, `B_smul_left`, `B_add_right`,
  `B_sub_right`, `B_smul_right`), and `B μ f h = ∫ f h dμ` for a plane `h` (`B_plane_right`).

## What is and is not claimed

Positivity is semidefinite and holds on the diagonal for real, measurable, bounded observables local on a finite
set of links of the closed positive half (height `≥ 0`); cross entries may be negative. The hypotheses are
`Regime β χ`, `HasLocalLaw μm β χ μ`, `[μm.IsInvInvariant]`, `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`; the
last three are explicit and are not provided by the regime. No reflection symmetry of `μ` on events is assumed
or claimed; no transfer-matrix, spectral or continuum statement follows. Adapts the prototypes
`C3_Previsao.productResidual` and `C3_Previsao.gramNonneg` of the feasibility tape (abstract prototypes, not
compiled by the coordination).
-/
import LatticeGauge.WilsonReflectionPhotograph

open MeasureTheory Finset Filter Topology

namespace LatticeGauge.LocalLimit.Ext.W66.S68

open S67

/-! ## Real-analysis helpers: a bound `a q^r` for every `r` forces zero -/

theorem le_of_forall_le_add_pow {b c a q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ r : ℕ, b ≤ c + a * q ^ r) : b ≤ c := by
  have ht : Tendsto (fun r : ℕ => c + a * q ^ r) atTop (𝓝 (c + a * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul a).const_add c
  rw [mul_zero, add_zero] at ht
  exact ge_of_tendsto' ht h

theorem eq_of_forall_abs_sub_le_pow {x y a q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ r : ℕ, |x - y| ≤ a * q ^ r) : x = y := by
  have ht : Tendsto (fun r : ℕ => a * q ^ r) atTop (𝓝 (a * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul a
  rw [mul_zero] at ht
  have : |x - y| ≤ 0 := ge_of_tendsto' ht h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

theorem nonneg_of_forall_neg_pow_le {x a q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ r : ℕ, -(a * q ^ r) ≤ x) : 0 ≤ x := by
  have ht : Tendsto (fun r : ℕ => -(a * q ^ r)) atTop (𝓝 (-(a * 0))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul a).neg
  rw [mul_zero, neg_zero] at ht
  exact le_of_tendsto' ht h

/-! ## Local observables: subtraction -/

theorem _root_.LatticeGauge.LocalLimit.IsLocal.sub' {G : Type*} [MeasurableSpace G] {f g : Ω G → ℝ} {s t : Finset ZLink} {C D : ℝ}
    (hf : IsLocal f s C) (hg : IsLocal g t D) : IsLocal (fun U => f U - g U) (s ∪ t) (C + D) where
  measurable := hf.measurable.sub hg.measurable
  nonneg := add_nonneg hf.nonneg hg.nonneg
  bound U := le_trans (abs_sub _ _) (add_le_add (hf.bound U) (hg.bound U))
  depends U V h := by
    show f U - g U = f V - g V
    rw [hf.depends U V fun l hl => h l (mem_union_left _ hl), hg.depends U V fun l hl => h l (mem_union_right _ hl)]

theorem _root_.LatticeGauge.LocalLimit.IsLocal.neg' {G : Type*} [MeasurableSpace G] {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) : IsLocal (fun U => -f U) s C where
  measurable := hf.measurable.neg
  nonneg := hf.nonneg
  bound U := by rw [abs_neg]; exact hf.bound U
  depends U V h := by show -f U = -f V; rw [hf.depends U V h]


theorem _root_.LatticeGauge.LocalLimit.IsLocal.sq' {G : Type*} [MeasurableSpace G] {f : Ω G → ℝ} {s : Finset ZLink}
    {C : ℝ} (hf : IsLocal f s C) : IsLocal (fun U => f U ^ 2) s (C * C) := by
  have h := hf.mul hf
  simp only [union_self] at h
  convert h using 1; funext U; ring

/-- **The reflected form** `B μ f g = E[f · Θ g]`. -/
noncomputable def B {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure (Ω G)) (f g : Ω G → ℝ) : ℝ :=
  ∫ U, f U * Θ g U ∂μ

section Bilinear
variable {G : Type*} [Group G] [MeasurableSpace G]

theorem B_const_right (μ : Measure (Ω G)) (f : Ω G → ℝ) (c : ℝ) : B μ f (fun _ => c) = ∫ U, f U * c ∂μ := rfl

theorem B_one_right (μ : Measure (Ω G)) (f : Ω G → ℝ) : B μ f (fun _ => 1) = ∫ U, f U ∂μ := by
  unfold B; simp [Θ]

theorem B_one_left (μ : Measure (Ω G)) (f : Ω G → ℝ) : B μ (fun _ => 1) f = ∫ U, Θ f U ∂μ := by
  unfold B; simp

/-! ## Bilinearity over bounded local observables -/

theorem B_smul_left (μ : Measure (Ω G)) (f g : Ω G → ℝ) (a : ℝ) :
    B μ (fun U => a * f U) g = a * B μ f g := by
  unfold B
  rw [← integral_mul_left]
  congr 1; funext U; ring

theorem B_smul_right (μ : Measure (Ω G)) (f g : Ω G → ℝ) (a : ℝ) :
    B μ f (fun U => a * g U) = a * B μ f g := by
  unfold B
  rw [← integral_mul_left]
  congr 1; funext U; simp only [Θ]; ring

/-- The form on a plane observable is the plain product: `B(f,h) = E[f h]`. -/
theorem B_plane_right (μ : Measure (Ω G)) (f : Ω G → ℝ) {h : Ω G → ℝ} {t : Finset ZLink} {D : ℝ}
    (hh : IsLocal h t D) (ht : Plane t) : B μ f h = ∫ U, f U * h U ∂μ := by
  unfold B; rw [Θ_of_plane hh ht]


variable [MeasurableInv G]

theorem B_add_left {μ : Measure (Ω G)} [IsFiniteMeasure μ] {f f' g : Ω G → ℝ} {s s' t : Finset ZLink} {C C' D : ℝ}
    (hf : IsLocal f s C) (hf' : IsLocal f' s' C') (hg : IsLocal g t D) :
    B μ (fun U => f U + f' U) g = B μ f g + B μ f' g := by
  unfold B
  rw [← integral_add (integrable_of_isLocal (hf.mul (isLocal_Θ hg))) (integrable_of_isLocal (hf'.mul (isLocal_Θ hg)))]
  congr 1; funext U; ring

theorem B_sub_left {μ : Measure (Ω G)} [IsFiniteMeasure μ] {f f' g : Ω G → ℝ} {s s' t : Finset ZLink} {C C' D : ℝ}
    (hf : IsLocal f s C) (hf' : IsLocal f' s' C') (hg : IsLocal g t D) :
    B μ (fun U => f U - f' U) g = B μ f g - B μ f' g := by
  unfold B
  rw [← integral_sub (integrable_of_isLocal (hf.mul (isLocal_Θ hg))) (integrable_of_isLocal (hf'.mul (isLocal_Θ hg)))]
  congr 1; funext U; ring

theorem B_add_right {μ : Measure (Ω G)} [IsFiniteMeasure μ] {f g g' : Ω G → ℝ} {s t t' : Finset ZLink} {C D D' : ℝ}
    (hf : IsLocal f s C) (hg : IsLocal g t D) (hg' : IsLocal g' t' D') :
    B μ f (fun U => g U + g' U) = B μ f g + B μ f g' := by
  unfold B
  rw [← integral_add (integrable_of_isLocal (hf.mul (isLocal_Θ hg))) (integrable_of_isLocal (hf.mul (isLocal_Θ hg')))]
  congr 1; funext U; simp only [Θ]; ring

theorem B_sub_right {μ : Measure (Ω G)} [IsFiniteMeasure μ] {f g g' : Ω G → ℝ} {s t t' : Finset ZLink} {C D D' : ℝ}
    (hf : IsLocal f s C) (hg : IsLocal g t D) (hg' : IsLocal g' t' D') :
    B μ f (fun U => g U - g' U) = B μ f g - B μ f g' := by
  unfold B
  rw [← integral_sub (integrable_of_isLocal (hf.mul (isLocal_Θ hg))) (integrable_of_isLocal (hf.mul (isLocal_Θ hg')))]
  congr 1; funext U; simp only [Θ]; ring

end Bilinear

section Seam
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-- **D1 (exact seam).** For positive supports and any `r`: `B(f,g) = E[(K₊ f)(K₋ Θg)]`, each kernel on the
block of its own observable. Uses only the two exclusions and the local law. -/
theorem B_eq_KK (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ) (r : ℕ)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C)
    {t : Finset ZLink} (ht : Pos t) {D : ℝ} {g : Ω G → ℝ} (hg : IsLocal g t D) :
    B μ f g = ∫ U, Kp μm β χ r s f U * Km μm β χ r t (Θ g) U ∂μ := by
  unfold B Kp Km
  have e1 : (fun U => f U * Θ g U) = fun U => Θ g U * f U := by funext U; ring
  have step1 : ∫ U, Θ g U * f U ∂μ = ∫ U, Θ g U * KΛ μm β χ (blockOf (A r s)) f U ∂μ :=
    integral_mul_eq_integral_mul_KΛ μm hR hμ (blockOf_injective _) (isLocal_Θ hg)
      (fun l hl => not_mem_range_A_of_nonpos (image_ρ_nonpos ht l hl)) hf
  have e2 : (fun U => Θ g U * KΛ μm β χ (blockOf (A r s)) f U) =
      fun U => KΛ μm β χ (blockOf (A r s)) f U * Θ g U := by funext U; ring
  have step2 : ∫ U, KΛ μm β χ (blockOf (A r s)) f U * Θ g U ∂μ =
      ∫ U, KΛ μm β χ (blockOf (A r s)) f U * KΛ μm β χ (ρ ∘ blockOf (A r t)) (Θ g) U ∂μ :=
    integral_mul_eq_integral_mul_KΛ μm hR hμ (injective_ρA r t) (isLocal_KΛ μm hR _ hf)
      (fun l hl => not_mem_range_ρA_of_nonneg (Kp_supp_nonneg r hs l hl)) (isLocal_Θ hg)
  rw [e1, step1, e2, step2]

/-- **D2 (pointwise).** The seam integrand is within `D εᵣ(f) + C εᵣ(g)` of the product of predictors. -/
theorem KK_sub_hh_le [μm.IsInvInvariant] (hR : Regime β χ) (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    (r : ℕ) {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C)
    {t : Finset ZLink} (ht : Pos t) {D : ℝ} {g : Ω G → ℝ} (hg : IsLocal g t D) (U : Ω G) :
    |Kp μm β χ r s f U * Km μm β χ r t (Θ g) U - hr μm β χ r s f U * hr μm β χ r t g U| ≤
      D * ε β C s r + C * ε β D t r := by
  have h1 := Kp_sub_hr_le μm hR r hs hf U
  have h2 := Km_Θ_sub_hr_le μm hR hc hi r ht hg U
  have h3 := abs_Km_le μm hR r t (isLocal_Θ hg).measurable (isLocal_Θ hg).bound U
  have h4 := abs_hr_le μm hR r s hf.measurable hf.bound U
  have key : Kp μm β χ r s f U * Km μm β χ r t (Θ g) U - hr μm β χ r s f U * hr μm β χ r t g U =
      (Kp μm β χ r s f U - hr μm β χ r s f U) * Km μm β χ r t (Θ g) U +
        hr μm β χ r s f U * (Km μm β χ r t (Θ g) U - hr μm β χ r t g U) := by ring
  rw [key]
  calc _ ≤ |(Kp μm β χ r s f U - hr μm β χ r s f U) * Km μm β χ r t (Θ g) U| +
        |hr μm β χ r s f U * (Km μm β χ r t (Θ g) U - hr μm β χ r t g U)| := abs_add _ _
    _ = |Kp μm β χ r s f U - hr μm β χ r s f U| * |Km μm β χ r t (Θ g) U| +
        |hr μm β χ r s f U| * |Km μm β χ r t (Θ g) U - hr μm β χ r t g U| := by rw [abs_mul, abs_mul]
    _ ≤ ε β C s r * D + C * ε β D t r :=
        add_le_add (mul_le_mul h1 h3 (abs_nonneg _) (ε_nonneg hR.hβ hf.nonneg s r))
          (mul_le_mul h4 h2 (abs_nonneg _) hf.nonneg)
    _ = D * ε β C s r + C * ε β D t r := by ring

theorem integrable_KK (hR : Regime β χ) {μ : Measure (Ω G)} [IsFiniteMeasure μ] (r : ℕ) (s t : Finset ZLink)
    {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) {D : ℝ} {g : Ω G → ℝ} (hg : IsLocal g t D) :
    Integrable (fun U => Kp μm β χ r s f U * Km μm β χ r t (Θ g) U) μ :=
  integrable_of_bound ((measurable_KΛ μm hR.mχ _ hf.measurable).mul
      (measurable_KΛ μm hR.mχ _ (isLocal_Θ hg).measurable)) (C := C * D) fun U => by
    rw [abs_mul]
    exact mul_le_mul (abs_Kp_le μm hR r s hf.measurable hf.bound U)
      (abs_Km_le μm hR r t (isLocal_Θ hg).measurable (isLocal_Θ hg).bound U) (abs_nonneg _) hf.nonneg

/-- **D2 (integrated).** `|B(f,g) − E[hᵣ(f) hᵣ(g)]| ≤ D εᵣ(f) + C εᵣ(g)`. -/
theorem B_sub_hh_le [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (r : ℕ)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C)
    {t : Finset ZLink} (ht : Pos t) {D : ℝ} {g : Ω G → ℝ} (hg : IsLocal g t D) :
    |B μ f g - ∫ U, hr μm β χ r s f U * hr μm β χ r t g U ∂μ| ≤ D * ε β C s r + C * ε β D t r := by
  haveI := hμ.isProbabilityMeasure μm hR
  rw [B_eq_KK μm hR hμ r hs hf ht hg]
  have hInt2 : Integrable (fun U => hr μm β χ r s f U * hr μm β χ r t g U) μ :=
    integrable_of_isLocal ((isLocal_hr μm hR r hs hf).mul (isLocal_hr μm hR r ht hg))
  rw [← integral_sub (integrable_KK μm hR r s t hf hg) hInt2]
  have := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun U => Kp μm β χ r s f U * Km μm β χ r t (Θ g) U - hr μm β χ r s f U * hr μm β χ r t g U)
    (C := D * ε β C s r + C * ε β D t r)
    (Filter.Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact KK_sub_hh_le μm hR hc hi r hs hf ht hg U)
  rwa [Real.norm_eq_abs, measure_univ, ENNReal.one_toReal, mul_one] at this

/-- **D (symmetry).** `B(f,g) = B(g,f)` on positive supports. -/
theorem B_symm [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C)
    {t : Finset ZLink} (ht : Pos t) {D : ℝ} {g : Ω G → ℝ} (hg : IsLocal g t D) :
    B μ f g = B μ g f := by
  refine eq_of_forall_abs_sub_le_pow (S67.q_nonneg hR.hβ) (S67.q_lt_one hR.hsmall)
    (a := 2 * (D * (2 * C * (s.card : ℝ)) + C * (2 * D * (t.card : ℝ)))) fun r => ?_
  have h1 := B_sub_hh_le μm hR hμ hc hi r hs hf ht hg
  have h2 := B_sub_hh_le μm hR hμ hc hi r ht hg hs hf
  have e : ∫ U, hr μm β χ r t g U * hr μm β χ r s f U ∂μ = ∫ U, hr μm β χ r s f U * hr μm β χ r t g U ∂μ := by
    congr 1; funext U; ring
  rw [e] at h2
  set I := ∫ U, hr μm β χ r s f U * hr μm β χ r t g U ∂μ
  calc |B μ f g - B μ g f| = |(B μ f g - I) - (B μ g f - I)| := by congr 1; ring
    _ ≤ |B μ f g - I| + |B μ g f - I| := abs_sub _ _
    _ ≤ (D * ε β C s r + C * ε β D t r) + (C * ε β D t r + D * ε β C s r) := add_le_add h1 h2
    _ = 2 * (D * (2 * C * (s.card : ℝ)) + C * (2 * D * (t.card : ℝ))) * S67.q β ^ r := by unfold ε; ring

/-- **D (semidefinite positivity).** `0 ≤ B(f,f)` on a positive support. -/
theorem B_self_nonneg [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) : 0 ≤ B μ f f := by
  refine nonneg_of_forall_neg_pow_le (S67.q_nonneg hR.hβ) (S67.q_lt_one hR.hsmall) (a := 2 * C * (2 * C * (s.card : ℝ)))
    fun r => ?_
  have h1 := B_sub_hh_le μm hR hμ hc hi r hs hf hs hf
  have hI : 0 ≤ ∫ U, hr μm β χ r s f U * hr μm β χ r s f U ∂μ := integral_nonneg fun U => mul_self_nonneg _
  have h2 := (abs_le.mp h1).1
  calc -(2 * C * (2 * C * (s.card : ℝ)) * S67.q β ^ r) = -(C * ε β C s r + C * ε β C s r) := by unfold ε; ring
    _ ≤ B μ f f - ∫ U, hr μm β χ r s f U * hr μm β χ r s f U ∂μ := h2
    _ ≤ B μ f f := by linarith

/-- **D (reflection invariance of the mean).** `E[Θ f] = E[f]` on a positive support. -/
theorem integral_Θ_eq [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    ∫ U, Θ f U ∂μ = ∫ U, f U ∂μ := by
  rw [← B_one_left, ← B_one_right]
  exact B_symm μm hR hμ hc hi pos_empty (IsLocal.const 1) hs hf

end Seam

end LatticeGauge.LocalLimit.Ext.W66.S68

/-! ## Certificates -/

#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.le_of_forall_le_add_pow
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.eq_of_forall_abs_sub_le_pow
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.nonneg_of_forall_neg_pow_le
#print axioms LatticeGauge.LocalLimit.IsLocal.sub'
#print axioms LatticeGauge.LocalLimit.IsLocal.neg'
#print axioms LatticeGauge.LocalLimit.IsLocal.sq'
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_const_right
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_one_right
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_one_left
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_smul_left
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_smul_right
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_plane_right
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_add_left
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_sub_left
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_add_right
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_sub_right
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_eq_KK
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.KK_sub_hh_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.integrable_KK
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_sub_hh_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_symm
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.B_self_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.integral_Θ_eq
