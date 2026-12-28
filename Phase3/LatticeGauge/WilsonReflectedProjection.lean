/-
# Stone 69 (F) — The projection on the constants, its commutation with the time step, the centred decay and the
fixed classes

Scientific architecture: GPT Astra / Can (tape 69-A, feasibility). Construction: Claude Code (constructor
instance), promoted from 69-A (2026-12-28). Human coordination: Jucelha Carvalho.
Base: commit 6b0fe0d833393aba69009f98ba1442b71952d77c (Version 68).

## The statement

On the quotient `Hq` of block E, with `Ω₀ = cls 1` and `P x = m x • Ω₀`:

* **F1.** `m Ω₀ = 1`, `TnQ n Ω₀ = Ω₀`, `P ∘ P = P`, `P ∘ TnQ n = TnQ n ∘ P = P` (`P_P`, `P_TnQ`, `TnQ_P`).
* **F2.** `Bq (P x, y) = m x · m y = Bq (x, P y)` and `Bq (x − P x, P y) = 0`: `P` is the orthogonal projection for
  `Bq` on the line of `Ω₀` (`Bq_P_left`, `Bq_P_symm`, `Bq_sub_P_P`); `Bq (x, x) = (m x)² + Bq (x − P x, x − P x)`.
* **F3.** `Bq (TnQ n x − P x, TnQ n x − P x) ≤ ((q β)²)^n · Bq (x − P x, x − P x)` (`Bq_TnQ_sub_P_le`).
* **F4.** A class fixed by some `TnQ k` with `k ≥ 1` is `P x` (`eq_P_of_fixed`); `TnQ 1 x = −x` forces `x = 0`
  (`eq_zero_of_TnQ_eq_neg`, so `−1` is not an eigenvalue on `Hq`); `Bq (TnQ 2 x, x) = Bq (TnQ 1 x, TnQ 1 x) ≥ 0`
  (`Bq_TnQ_two_self_nonneg`).

## What is and is not claimed

No statement is made about the sign of `Bq (TnQ 1 x, x)` (positivity of the single step), about a spectrum, an
operator norm or a completion; `P` is a projection in the algebraic sense on a space with a definite bilinear
form, and the fixed classes are determined modulo the null space already quotiented out.
-/
import LatticeGauge.WilsonReflectedQuotient

open MeasureTheory Finset Filter Topology

namespace LatticeGauge.LocalLimit.Ext.W66.S69

open S67 S68

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-! ## F1 — the vacuum class and the projection -/

/-- The class of the constant `1`. -/
noncomputable def Ω₀ [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) : Hq μm hR hμ hc hi :=
  cls μm hR hμ hc hi oneV

theorem mq_Ω₀ [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) :
    mq μm hR hμ hc hi (Ω₀ μm hR hμ hc hi) = 1 := by
  haveI := hμ.isProbabilityMeasure μm hR
  rw [Ω₀, mq_cls, oneV_val]
  simp

theorem TnQ_Ω₀ [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (n : ℕ) :
    TnQ μm hR hμ hc hi n (Ω₀ μm hR hμ hc hi) = Ω₀ μm hR hμ hc hi := by
  rw [Ω₀, TnQ_cls]
  congr 1

/-- The projection on the constants: `P x = m x • Ω₀`. -/
noncomputable def P [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) : Hq μm hR hμ hc hi →ₗ[ℝ] Hq μm hR hμ hc hi :=
  (mq μm hR hμ hc hi).smulRight (Ω₀ μm hR hμ hc hi)

theorem P_apply [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (x : Hq μm hR hμ hc hi) :
    P μm hR hμ hc hi x = mq μm hR hμ hc hi x • Ω₀ μm hR hμ hc hi := rfl

theorem mq_P [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (x : Hq μm hR hμ hc hi) :
    mq μm hR hμ hc hi (P μm hR hμ hc hi x) = mq μm hR hμ hc hi x := by
  rw [P_apply, _root_.map_smul, mq_Ω₀, smul_eq_mul, mul_one]

theorem P_P [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (x : Hq μm hR hμ hc hi) :
    P μm hR hμ hc hi (P μm hR hμ hc hi x) = P μm hR hμ hc hi x := by
  rw [P_apply, mq_P, ← P_apply]

theorem P_TnQ [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (n : ℕ) (x : Hq μm hR hμ hc hi) :
    P μm hR hμ hc hi (TnQ μm hR hμ hc hi n x) = P μm hR hμ hc hi x := by
  rw [P_apply, mq_TnQ, ← P_apply]

theorem TnQ_P [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (n : ℕ) (x : Hq μm hR hμ hc hi) :
    TnQ μm hR hμ hc hi n (P μm hR hμ hc hi x) = P μm hR hμ hc hi x := by
  rw [P_apply, _root_.map_smul, TnQ_Ω₀]

/-! ## F2 — `P` is the orthogonal projection for `B` -/

theorem Bq_Ω₀_left [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (y : Hq μm hR hμ hc hi) :
    Bq μm hR hμ hc hi (Ω₀ μm hR hμ hc hi) y = mq μm hR hμ hc hi y := by
  rw [Bq_symm, Ω₀, Bq_cls_oneV]

theorem Bq_P_left [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (x y : Hq μm hR hμ hc hi) :
    Bq μm hR hμ hc hi (P μm hR hμ hc hi x) y = mq μm hR hμ hc hi x * mq μm hR hμ hc hi y := by
  rw [P_apply, _root_.map_smul, LinearMap.smul_apply, Bq_Ω₀_left, smul_eq_mul]

theorem Bq_P_right [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (x y : Hq μm hR hμ hc hi) :
    Bq μm hR hμ hc hi x (P μm hR hμ hc hi y) = mq μm hR hμ hc hi x * mq μm hR hμ hc hi y := by
  rw [Bq_symm, Bq_P_left, mul_comm]

theorem Bq_P_symm [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (x y : Hq μm hR hμ hc hi) :
    Bq μm hR hμ hc hi (P μm hR hμ hc hi x) y = Bq μm hR hμ hc hi x (P μm hR hμ hc hi y) := by
  rw [Bq_P_left, Bq_P_right]

theorem Bq_sub_P_P [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (x y : Hq μm hR hμ hc hi) :
    Bq μm hR hμ hc hi (x - P μm hR hμ hc hi x) (P μm hR hμ hc hi y) = 0 := by
  rw [_root_.map_sub, LinearMap.sub_apply, Bq_P_right, Bq_P_left, mq_P, sub_self]

theorem mq_sub_P [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (x : Hq μm hR hμ hc hi) :
    mq μm hR hμ hc hi (x - P μm hR hμ hc hi x) = 0 := by
  rw [_root_.map_sub, mq_P, sub_self]

/-- Pythagoras: `Bq (x, x) = (m x)² + Bq (x − P x, x − P x)`. -/
theorem Bq_self_eq_sq_add [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (x : Hq μm hR hμ hc hi) :
    Bq μm hR hμ hc hi x x = mq μm hR hμ hc hi x ^ 2 +
      Bq μm hR hμ hc hi (x - P μm hR hμ hc hi x) (x - P μm hR hμ hc hi x) := by
  have h1 : Bq μm hR hμ hc hi (x - P μm hR hμ hc hi x) (x - P μm hR hμ hc hi x) =
      Bq μm hR hμ hc hi x x - mq μm hR hμ hc hi x * mq μm hR hμ hc hi x := by
    simp only [_root_.map_sub, LinearMap.sub_apply, Bq_P_right, Bq_P_left, mq_P]
    ring
  rw [h1]; ring

/-! ## F3 — the centred decay -/

theorem TnQ_sub_P [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (n : ℕ) (x : Hq μm hR hμ hc hi) :
    TnQ μm hR hμ hc hi n x - P μm hR hμ hc hi x = TnQ μm hR hμ hc hi n (x - P μm hR hμ hc hi x) := by
  rw [_root_.map_sub, TnQ_P]

/-- **F3.** `Bq (TnQ n x − P x, TnQ n x − P x) ≤ ((q β)²)^n Bq (x − P x, x − P x)`. -/
theorem Bq_TnQ_sub_P_le [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (n : ℕ) (x : Hq μm hR hμ hc hi) :
    Bq μm hR hμ hc hi (TnQ μm hR hμ hc hi n x - P μm hR hμ hc hi x)
        (TnQ μm hR hμ hc hi n x - P μm hR hμ hc hi x) ≤
      (S67.q β ^ 2) ^ n * Bq μm hR hμ hc hi (x - P μm hR hμ hc hi x) (x - P μm hR hμ hc hi x) := by
  rw [TnQ_sub_P]
  exact Bq_TnQ_le_pow μm hR hμ hc hi n (mq_sub_P μm hR hμ hc hi x)

/-! ## F4 — fixed classes -/

theorem TnQ_mul_fixed [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (k : ℕ) {x : Hq μm hR hμ hc hi}
    (hx : TnQ μm hR hμ hc hi k x = x) (n : ℕ) : TnQ μm hR hμ hc hi (k * n) x = x := by
  induction n with
  | zero => rw [Nat.mul_zero, TnQ_zero]; rfl
  | succ n ih => rw [Nat.mul_succ, ← TnQ_TnQ, hx, ih]

/-- **F4.** A class fixed by a positive power of the step is its projection. -/
theorem eq_P_of_fixed [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) {k : ℕ} (hk : 1 ≤ k) {x : Hq μm hR hμ hc hi}
    (hx : TnQ μm hR hμ hc hi k x = x) : x = P μm hR hμ hc hi x := by
  have hy : TnQ μm hR hμ hc hi k (x - P μm hR hμ hc hi x) = x - P μm hR hμ hc hi x := by
    rw [_root_.map_sub, hx, TnQ_P]
  have hyn : ∀ n, TnQ μm hR hμ hc hi (k * n) (x - P μm hR hμ hc hi x) = x - P μm hR hμ hc hi x :=
    fun n => TnQ_mul_fixed μm hR hμ hc hi k hy n
  have hb : ∀ n, Bq μm hR hμ hc hi (x - P μm hR hμ hc hi x) (x - P μm hR hμ hc hi x) ≤
      ((S67.q β ^ 2) ^ k) ^ n * Bq μm hR hμ hc hi (x - P μm hR hμ hc hi x) (x - P μm hR hμ hc hi x) := by
    intro n
    have := Bq_TnQ_le_pow μm hR hμ hc hi (k * n) (mq_sub_P μm hR hμ hc hi x)
    rwa [hyn n, pow_mul] at this
  have hq1 : S67.q β ^ 2 < 1 := by nlinarith [S67.q_nonneg hR.hβ, S67.q_lt_one hR.hsmall]
  have hlt : (S67.q β ^ 2) ^ k < 1 := pow_lt_one₀ (sq_nonneg _) hq1 (by omega)
  have hlim : Tendsto (fun n : ℕ => ((S67.q β ^ 2) ^ k) ^ n *
      Bq μm hR hμ hc hi (x - P μm hR hμ hc hi x) (x - P μm hR hμ hc hi x)) atTop
      (𝓝 (0 * Bq μm hR hμ hc hi (x - P μm hR hμ hc hi x) (x - P μm hR hμ hc hi x))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg (sq_nonneg _) k) hlt).mul_const _
  have h0 := ge_of_tendsto' hlim hb
  rw [zero_mul] at h0
  have hz : Bq μm hR hμ hc hi (x - P μm hR hμ hc hi x) (x - P μm hR hμ hc hi x) = 0 :=
    le_antisymm h0 (Bq_self_nonneg μm hR hμ hc hi _)
  have hy0 := (Bq_self_eq_zero_iff μm hR hμ hc hi _).mp hz
  exact (sub_eq_zero.mp hy0)

/-- **F4.** `−1` is not an eigenvalue of the step on the quotient. -/
theorem eq_zero_of_TnQ_eq_neg [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)}
    (hμ : HasLocalLaw μm β χ μ) (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) {x : Hq μm hR hμ hc hi}
    (hx : TnQ μm hR hμ hc hi 1 x = -x) : x = 0 := by
  have h2 : TnQ μm hR hμ hc hi 2 x = x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← TnQ_TnQ, hx, _root_.map_neg, hx, neg_neg]
  have hP : x = P μm hR hμ hc hi x := eq_P_of_fixed μm hR hμ hc hi (k := 2) (by norm_num) h2
  have h1 : TnQ μm hR hμ hc hi 1 x = x := by
    conv_lhs => rw [hP]
    rw [TnQ_P, ← hP]
  have hneg : -x = x := by rw [← hx, h1]
  have h2x : x + x = 0 := by
    calc x + x = -x + x := by rw [hneg]
      _ = 0 := neg_add_cancel x
  have h2s : (2 : ℝ) • x = 0 := by rw [two_smul]; exact h2x
  calc x = (2 : ℝ)⁻¹ • ((2 : ℝ) • x) := by rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    _ = 0 := by rw [h2s, smul_zero]

/-- **F4.** The diagonal of the double step is nonnegative: `Bq (TnQ 2 x, x) = Bq (TnQ 1 x, TnQ 1 x) ≥ 0`. -/
theorem Bq_TnQ_two_self_nonneg [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)}
    (hμ : HasLocalLaw μm β χ μ) (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (x : Hq μm hR hμ hc hi) :
    0 ≤ Bq μm hR hμ hc hi (TnQ μm hR hμ hc hi 2 x) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← TnQ_TnQ μm hR hμ hc hi 1 1 x, Bq_TnQ_left]
  exact Bq_self_nonneg μm hR hμ hc hi _

end LatticeGauge.LocalLimit.Ext.W66.S69

#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Ω₀
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.mq_Ω₀
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.TnQ_Ω₀
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.P
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.P_apply
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.mq_P
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.P_P
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.P_TnQ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.TnQ_P
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_Ω₀_left
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_P_left
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_P_right
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_P_symm
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_sub_P_P
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.mq_sub_P
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_self_eq_sq_add
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.TnQ_sub_P
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_TnQ_sub_P_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.TnQ_mul_fixed
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.eq_P_of_fixed
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.eq_zero_of_TnQ_eq_neg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_TnQ_two_self_nonneg
