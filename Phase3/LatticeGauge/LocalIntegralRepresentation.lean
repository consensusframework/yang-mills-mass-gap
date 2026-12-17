/-
# Stone 65 (V) — The integral against the infinite-volume probability is the Stone 64 functional `ω`

Scientific architecture: GPT Astra / Can (tape 65-A, feasibility; tape 65-L, construction).
Construction: Claude Fable 5.1 (Claude Code), promoted from the feasibility file `S65_Integral.lean`
(gate 65-A, 2026-12-17). Base: commit 465911cca8bee600cb3a301a08a70068d2f22e0a (Version 64).

## The question

Does the probability of Stone 65 (IV) integrate every bounded measurable local observable to the Stone 64 limit `ω`?

## The statement

* Step approximations: `stepF ε f := ε · ⌊f/ε⌋`, `level ε f k`, `idx ε C := Finset.Icc ⌊−C/ε⌋ ⌊C/ε⌋`;
  `stepF_le`, `lt_stepF_add`, `abs_sub_stepF_le`, `isLocalEvent_level` (levels are local on the same window),
  `stepF_eq_sum` (a finite combination of indicators), `isLocal_stepF`, `isLocal_sub_stepF`.
* `isLocal_finset_sum`, **`ω_finset_sum`** (additivity of `ω` over finite sums on one window in a box), `ω_stepF`,
  `abs_ω_sub_ω_stepF_le` (error at most `ε`, from `abs_ω_le`).
* `integrable_of_bound`, `integrable_of_isLocal`, `integrable_ind`, `integral_ind`, `integral_stepF`,
  `integral_stepF_eq_ω`, `abs_integral_sub_integral_stepF_le` (error at most `ε`, from
  `norm_integral_le_of_norm_le_const`).
* **`integral_eq_ω`**: for any `μ` with the local law and any `IsLocal f s C`, `∫ U, f U ∂μ = ω μm β χ f`.
* For `[StandardBorelSpace G]`: `integrable_muInf`, **`integral_muInf`**, `integral_muInf_const`,
  `integral_muInf_const_eq`, `integral_muInf_ind` (`= P A`), **`integral_muInf_fZ_corr`** (the covariance of the two
  squares on the same configuration for `k ≥ 1` is the Stone 63 limit `cinf`).

## What is and is not claimed

The representation holds for bounded measurable observables reading finitely many links; `C = 0` needs no special
case. The covariance identity is for `k ≥ 1`; at `k = 0` the finite-volume quantity is a variance and `cinf` is not
extended. No Gibbs or DLR property, no uniqueness of a state, no spectral gap, no continuum limit.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import LatticeGauge.LocalInfiniteMeasure

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatticeGauge
namespace LocalLimit
namespace Ext

/-! ## G1 — step approximations of a local observable -/

section Step
variable {G : Type*} [MeasurableSpace G]

/-- The step approximation `ε · ⌊f/ε⌋` of a real observable. -/
noncomputable def stepF (ε : ℝ) (f : Ω G → ℝ) (U : Ω G) : ℝ := ε * ((⌊f U / ε⌋ : ℤ) : ℝ)

/-- The level set of the step index. -/
def level (ε : ℝ) (f : Ω G → ℝ) (k : ℤ) : Set (Ω G) := {U | ⌊f U / ε⌋ = k}

/-- The finite range of step indices for a bound `C`. -/
noncomputable def idx (ε C : ℝ) : Finset ℤ := Finset.Icc ⌊-C / ε⌋ ⌊C / ε⌋

omit [MeasurableSpace G] in
theorem stepF_le {ε : ℝ} (hε : 0 < ε) (f : Ω G → ℝ) (U : Ω G) : stepF ε f U ≤ f U := by
  unfold stepF
  calc ε * ((⌊f U / ε⌋ : ℤ) : ℝ) ≤ ε * (f U / ε) :=
        mul_le_mul_of_nonneg_left (Int.floor_le _) hε.le
    _ = f U := mul_div_cancel₀ _ hε.ne'

omit [MeasurableSpace G] in
theorem lt_stepF_add {ε : ℝ} (hε : 0 < ε) (f : Ω G → ℝ) (U : Ω G) : f U < stepF ε f U + ε := by
  unfold stepF
  have h := Int.lt_floor_add_one (f U / ε)
  have h2 : f U / ε * ε < (((⌊f U / ε⌋ : ℤ) : ℝ) + 1) * ε := mul_lt_mul_of_pos_right h hε
  rw [div_mul_cancel₀ _ hε.ne'] at h2
  linarith

omit [MeasurableSpace G] in
theorem abs_sub_stepF_le {ε : ℝ} (hε : 0 < ε) (f : Ω G → ℝ) (U : Ω G) :
    |f U - stepF ε f U| ≤ ε := by
  have h1 := stepF_le hε f U
  have h2 := lt_stepF_add hε f U
  rw [abs_le]; constructor <;> linarith

theorem measurable_floorIdx {f : Ω G → ℝ} (hf : Measurable f) (ε : ℝ) :
    Measurable fun U => ⌊f U / ε⌋ :=
  (hf.div_const ε).floor

theorem measurable_stepF {f : Ω G → ℝ} (hf : Measurable f) (ε : ℝ) : Measurable (stepF ε f) :=
  measurable_const.mul ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
    (measurable_floorIdx hf ε))

/-- The level sets of a local observable are local events on its window. -/
theorem isLocalEvent_level {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) (ε : ℝ)
    (k : ℤ) : IsLocalEvent (level ε f k) s where
  measurable := measurable_floorIdx hf.measurable ε (MeasurableSet.singleton k)
  depends := by
    intro U V h
    simp only [level, mem_setOf_eq]
    rw [hf.depends U V h]

/-- The step index of a bounded observable lies in the finite range `idx ε C`. -/
theorem floorIdx_mem_idx {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) {ε : ℝ}
    (hε : 0 < ε) (U : Ω G) : ⌊f U / ε⌋ ∈ idx ε C := by
  have hb := abs_le.mp (hf.bound U)
  rw [idx, Finset.mem_Icc]
  constructor
  · exact Int.floor_le_floor (div_le_div_of_nonneg_right hb.1 hε.le)
  · exact Int.floor_le_floor (div_le_div_of_nonneg_right hb.2 hε.le)

/-- The step approximation as a finite combination of indicators of level sets. -/
theorem stepF_eq_sum {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) {ε : ℝ}
    (hε : 0 < ε) (U : Ω G) :
    stepF ε f U = ∑ k ∈ idx ε C, (ε * (k : ℝ)) * ind (level ε f k) U := by
  rw [Finset.sum_eq_single ⌊f U / ε⌋]
  · rw [ind_of_mem (show U ∈ level ε f ⌊f U / ε⌋ from rfl), mul_one]; rfl
  · intro k _ hk
    rw [ind_of_not_mem (show U ∉ level ε f k from fun h => hk (by simpa [level] using h.symm)),
      mul_zero]
  · intro h; exact absurd (floorIdx_mem_idx hf hε U) h

/-- The step approximation is local on the same window, with bound `C + ε`. -/
theorem isLocal_stepF {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) {ε : ℝ}
    (hε : 0 < ε) : IsLocal (stepF ε f) s (C + ε) where
  measurable := measurable_stepF hf.measurable ε
  nonneg := add_nonneg hf.nonneg hε.le
  bound U := by
    have hb := abs_le.mp (hf.bound U)
    have h1 := stepF_le hε f U
    have h2 := lt_stepF_add hε f U
    rw [abs_le]; constructor <;> linarith
  depends U V h := by
    unfold stepF; rw [hf.depends U V h]

/-- The error of the step approximation is local on the same window, with bound `ε`. -/
theorem isLocal_sub_stepF {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) {ε : ℝ}
    (hε : 0 < ε) : IsLocal (fun U => f U - stepF ε f U) s ε where
  measurable := hf.measurable.sub (measurable_stepF hf.measurable ε)
  nonneg := hε.le
  bound U := abs_sub_stepF_le hε f U
  depends U V h := by
    unfold stepF; rw [hf.depends U V h]

end Step

/-! ## G2 — `ω` of a finite combination of indicators -/

section OmegaSum
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- A finite sum of local observables on one window is local on it. -/
theorem isLocal_finset_sum {ι : Type*} (K : Finset ι) {g : ι → Ω G → ℝ} {s : Finset ZLink}
    {c : ι → ℝ} (hg : ∀ k ∈ K, IsLocal (g k) s (c k)) :
    IsLocal (fun U => ∑ k ∈ K, g k U) s (∑ k ∈ K, c k) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (IsLocal.const 0).mono (Finset.empty_subset s) (by simp)
  | insert hat ih =>
    rename_i a K
    simp only [Finset.sum_insert hat]
    exact ((hg a (Finset.mem_insert_self a K)).add
      (ih fun k hk => hg k (Finset.mem_insert_of_mem hk))).mono (by simp) le_rfl

/-- `ω` is additive over finite sums of local observables on one window in a box. -/
theorem ω_finset_sum (hR : Regime β χ) {ι : Type*} (K : Finset ι) {g : ι → Ω G → ℝ}
    {s : Finset ZLink} {c : ι → ℝ} (hg : ∀ k ∈ K, IsLocal (g k) s (c k)) {d : ℕ}
    (hs : ∀ l ∈ s, InBoxZ d l) :
    ω μm β χ (fun U => ∑ k ∈ K, g k U) = ∑ k ∈ K, ω μm β χ (g k) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ω_const μm hR.hβ hR.mχ hR.hχabs 0
  | insert hat ih =>
    rename_i a K
    simp only [Finset.sum_insert hat]
    rw [ω_add μm hR.hβ hR.mχ hR.hχabs hR.hsmall (hg a (Finset.mem_insert_self a K))
      (isLocal_finset_sum K fun k hk => hg k (Finset.mem_insert_of_mem hk)) hs hs,
      ih fun k hk => hg k (Finset.mem_insert_of_mem hk)]

/-- `ω` of the step approximation: the finite combination of the Stone 64 values of the levels. -/
theorem ω_stepF (hR : Regime β χ) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C)
    {d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) {ε : ℝ} (hε : 0 < ε) :
    ω μm β χ (stepF ε f) = ∑ k ∈ idx ε C, (ε * (k : ℝ)) * P μm β χ (level ε f k) := by
  rw [ω_congr μm β χ (stepF_eq_sum hf hε),
    ω_finset_sum μm hR (idx ε C) (g := fun k U => (ε * (k : ℝ)) * ind (level ε f k) U)
      (c := fun k => |ε * (k : ℝ)| * 1)
      (fun k _ => (isLocal_ind (isLocalEvent_level hf ε k)).smul (ε * (k : ℝ))) hs]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ω_smul μm hR.hβ hR.mχ hR.hχabs hR.hsmall (isLocal_ind (isLocalEvent_level hf ε k)) hs]
  rfl

/-- The one-step error of `ω`: at most `ε`. -/
theorem abs_ω_sub_ω_stepF_le (hR : Regime β χ) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) {d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) {ε : ℝ} (hε : 0 < ε) :
    |ω μm β χ f - ω μm β χ (stepF ε f)| ≤ ε := by
  have hsplit : ω μm β χ f = ω μm β χ (stepF ε f) + ω μm β χ (fun U => f U - stepF ε f U) := by
    rw [← ω_add μm hR.hβ hR.mχ hR.hχabs hR.hsmall (isLocal_stepF hf hε) (isLocal_sub_stepF hf hε)
      hs hs]
    exact ω_congr μm β χ fun U => by ring
  rw [hsplit, add_sub_cancel_left]
  exact abs_ω_le μm hR.hβ hR.mχ hR.hχabs hR.hsmall (isLocal_sub_stepF hf hε) hs

end OmegaSum

/-! ## G3 — the integral against a measure with the local law -/

section Integral
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- A bounded measurable function is integrable against a finite measure. -/
theorem integrable_of_bound {μ : Measure (Ω G)} [IsFiniteMeasure μ] {f : Ω G → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ U, |f U| ≤ C) : Integrable f μ :=
  (Memℒp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun U => by
    rw [Real.norm_eq_abs]; exact hb U)).integrable le_top

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem integrable_of_isLocal {μ : Measure (Ω G)} [IsFiniteMeasure μ] {f : Ω G → ℝ}
    {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) : Integrable f μ :=
  integrable_of_bound hf.measurable hf.bound

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem integrable_ind {μ : Measure (Ω G)} [IsFiniteMeasure μ] {A : Set (Ω G)}
    (hA : MeasurableSet A) : Integrable (ind A) μ :=
  (integrable_const (1 : ℝ)).indicator hA

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem integral_ind {μ : Measure (Ω G)} {A : Set (Ω G)} (hA : MeasurableSet A) :
    ∫ U, ind A U ∂μ = (μ A).toReal :=
  integral_indicator_one hA

/-- The integral of the step approximation against a measure with the local law. -/
theorem integral_stepF (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) {ε : ℝ} (hε : 0 < ε) :
    ∫ U, stepF ε f U ∂μ = ∑ k ∈ idx ε C, (ε * (k : ℝ)) * P μm β χ (level ε f k) := by
  haveI : IsProbabilityMeasure μ := HasLocalLaw.isProbabilityMeasure μm hR hμ
  have hfun : stepF ε f = fun U => ∑ k ∈ idx ε C, (ε * (k : ℝ)) * ind (level ε f k) U :=
    funext (stepF_eq_sum hf hε)
  rw [hfun, integral_finset_sum (idx ε C) fun k _ =>
    (integrable_ind (isLocalEvent_level hf ε k).measurable).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_left, integral_ind (isLocalEvent_level hf ε k).measurable,
    HasLocalLaw.eq_w μm hμ (isLocalEvent_level hf ε k), toReal_w μm hR (isLocalEvent_level hf ε k)]

/-- On step approximations the integral and `ω` agree. -/
theorem integral_stepF_eq_ω (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) {d : ℕ}
    (hs : ∀ l ∈ s, InBoxZ d l) {ε : ℝ} (hε : 0 < ε) :
    ∫ U, stepF ε f U ∂μ = ω μm β χ (stepF ε f) := by
  rw [integral_stepF μm hR hμ hf hε, ω_stepF μm hR hf hs hε]

/-- The one-step error of the integral: at most `ε`. -/
theorem abs_integral_sub_integral_stepF_le (hR : Regime β χ) {μ : Measure (Ω G)}
    (hμ : HasLocalLaw μm β χ μ) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C)
    {ε : ℝ} (hε : 0 < ε) :
    |∫ U, f U ∂μ - ∫ U, stepF ε f U ∂μ| ≤ ε := by
  haveI : IsProbabilityMeasure μ := HasLocalLaw.isProbabilityMeasure μm hR hμ
  rw [← integral_sub (integrable_of_isLocal hf) (integrable_of_isLocal (isLocal_stepF hf hε))]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun U => f U - stepF ε f U) (C := ε)
    (Filter.Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact abs_sub_stepF_le hε f U)
  rwa [measure_univ, ENNReal.one_toReal, mul_one, Real.norm_eq_abs] at h

/-- **G.** The integral of a local observable against a measure with the local law is the
Stone 64 functional `ω`. -/
theorem integral_eq_ω (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) :
    ∫ U, f U ∂μ = ω μm β χ f := by
  obtain ⟨d, hs⟩ := exists_box s
  by_contra hne
  have hpos : 0 < |∫ U, f U ∂μ - ω μm β χ f| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set ε := |∫ U, f U ∂μ - ω μm β χ f| / 4 with hε
  have hεpos : 0 < ε := by positivity
  have h1 := abs_integral_sub_integral_stepF_le μm hR hμ hf hεpos
  have h2 := integral_stepF_eq_ω μm hR hμ hf hs hεpos
  have h3 := abs_ω_sub_ω_stepF_le μm hR hf hs hεpos
  have : |∫ U, f U ∂μ - ω μm β χ f| ≤ 2 * ε := by
    calc |∫ U, f U ∂μ - ω μm β χ f|
        = |(∫ U, f U ∂μ - ∫ U, stepF ε f U ∂μ) - (ω μm β χ f - ω μm β χ (stepF ε f))| := by
          rw [h2]; ring_nf
      _ ≤ |∫ U, f U ∂μ - ∫ U, stepF ε f U ∂μ| + |ω μm β χ f - ω μm β χ (stepF ε f)| :=
          abs_sub _ _
      _ ≤ ε + ε := add_le_add h1 h3
      _ = 2 * ε := by ring
  linarith

end Integral

/-! ## G4 — consequences for the infinite-volume probability -/

section Consequences
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [StandardBorelSpace G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

theorem integrable_muInf (hR : Regime β χ) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) : Integrable f (muInf μm hR) :=
  integrable_of_isLocal hf

/-- **G (instantiated).** `∫ f ∂μ∞ = ω f` for every local observable. -/
theorem integral_muInf (hR : Regime β χ) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) : ∫ U, f U ∂(muInf μm hR) = ω μm β χ f :=
  integral_eq_ω μm hR (hasLocalLaw_muInf μm hR) hf

theorem integral_muInf_const (hR : Regime β χ) (c : ℝ) :
    ∫ _, c ∂(muInf μm hR) = ω μm β χ (fun _ : Ω G => c) :=
  integral_muInf μm hR (IsLocal.const c)

theorem integral_muInf_const_eq (hR : Regime β χ) (c : ℝ) : ∫ _, c ∂(muInf μm hR) = c := by
  rw [integral_muInf_const μm hR c]; exact ω_const μm hR.hβ hR.mχ hR.hχabs c

theorem integral_muInf_ind (hR : Regime β χ) {A : Set (Ω G)} {s : Finset ZLink}
    (hA : IsLocalEvent A s) : ∫ U, ind A U ∂(muInf μm hR) = P μm β χ A :=
  integral_muInf μm hR (isLocal_ind hA)

/-- The two squares on the same configuration: the limit covariance is the Stone 63 limit. -/
theorem integral_muInf_fZ_corr (hR : Regime β χ) {k : ℕ} (hk : 1 ≤ k) :
    (∫ U, fZ χ 0 U * fZ χ ((k : ℤ) • e ShiftedSquareSeparation.dir2) U ∂(muInf μm hR)) -
      (∫ U, fZ χ 0 U ∂(muInf μm hR)) *
        (∫ U, fZ χ ((k : ℤ) • e ShiftedSquareSeparation.dir2) U ∂(muInf μm hR)) =
      SquareCorrelation.cinf μm hR.hβ hR.mχ hR.hχabs hR.hsmall hk := by
  rw [integral_muInf μm hR ((isLocal_fZ hR.mχ hR.hχabs 0).mul
      (isLocal_fZ hR.mχ hR.hχabs ((k : ℤ) • e ShiftedSquareSeparation.dir2))),
    integral_muInf μm hR (isLocal_fZ hR.mχ hR.hχabs 0),
    integral_muInf μm hR (isLocal_fZ hR.mχ hR.hχabs ((k : ℤ) • e ShiftedSquareSeparation.dir2))]
  exact ω_fZ_corr μm hR.hβ hR.mχ hR.hχabs hR.hsmall hk

end Consequences

end Ext
end LocalLimit
end LatticeGauge

#print axioms LatticeGauge.LocalLimit.Ext.stepF
#print axioms LatticeGauge.LocalLimit.Ext.level
#print axioms LatticeGauge.LocalLimit.Ext.idx
#print axioms LatticeGauge.LocalLimit.Ext.stepF_le
#print axioms LatticeGauge.LocalLimit.Ext.lt_stepF_add
#print axioms LatticeGauge.LocalLimit.Ext.abs_sub_stepF_le
#print axioms LatticeGauge.LocalLimit.Ext.measurable_floorIdx
#print axioms LatticeGauge.LocalLimit.Ext.measurable_stepF
#print axioms LatticeGauge.LocalLimit.Ext.isLocalEvent_level
#print axioms LatticeGauge.LocalLimit.Ext.floorIdx_mem_idx
#print axioms LatticeGauge.LocalLimit.Ext.stepF_eq_sum
#print axioms LatticeGauge.LocalLimit.Ext.isLocal_stepF
#print axioms LatticeGauge.LocalLimit.Ext.isLocal_sub_stepF
#print axioms LatticeGauge.LocalLimit.Ext.isLocal_finset_sum
#print axioms LatticeGauge.LocalLimit.Ext.ω_finset_sum
#print axioms LatticeGauge.LocalLimit.Ext.ω_stepF
#print axioms LatticeGauge.LocalLimit.Ext.abs_ω_sub_ω_stepF_le
#print axioms LatticeGauge.LocalLimit.Ext.integrable_of_bound
#print axioms LatticeGauge.LocalLimit.Ext.integrable_of_isLocal
#print axioms LatticeGauge.LocalLimit.Ext.integrable_ind
#print axioms LatticeGauge.LocalLimit.Ext.integral_ind
#print axioms LatticeGauge.LocalLimit.Ext.integral_stepF
#print axioms LatticeGauge.LocalLimit.Ext.integral_stepF_eq_ω
#print axioms LatticeGauge.LocalLimit.Ext.abs_integral_sub_integral_stepF_le
#print axioms LatticeGauge.LocalLimit.Ext.integral_eq_ω
#print axioms LatticeGauge.LocalLimit.Ext.integrable_muInf
#print axioms LatticeGauge.LocalLimit.Ext.integral_muInf
#print axioms LatticeGauge.LocalLimit.Ext.integral_muInf_const
#print axioms LatticeGauge.LocalLimit.Ext.integral_muInf_const_eq
#print axioms LatticeGauge.LocalLimit.Ext.integral_muInf_ind
#print axioms LatticeGauge.LocalLimit.Ext.integral_muInf_fZ_corr
