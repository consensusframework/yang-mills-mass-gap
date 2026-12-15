/-
# Stone 63 (V) — The scalar limit of the connected correlation of two translated squares
# as the torus grows, with the error at finite volume and the exponential bound in the limit

Scientific architecture: GPT Astra / Can (tape 63-A, feasibility; tape 63-L, construction).
Construction: Claude Fable 5.1 (Claude Code), promoted from the feasibility file `T63A.lean`
(gate 63-A, 2026-12-15). Base: commit 57893cf2d46ef7b8c58b569c0cdc87171638f3fa (Version 62).

## The question

For a fixed distance `k ≥ 1`, does the connected correlation `c_L(k)` of Stone 63 (IV) converge
as the extent `L` grows, and what survives in the limit?

## The statement

With `G`, `μm`, `β`, `χ` fixed, `cseq n = c_{n+1}(k)` (every extent `n + 1` is positive):
* `cauchySeq_cseq`: for each `k ≥ 1`, under `0 ≤ β ≤ 1/40000`, `χ` measurable, `|χ| ≤ 1`, the
  sequence is Cauchy in `ℝ` — the margin `R` is chosen from the tolerance BEFORE the two
  extents, through `E(R) ≤ 2/(R+3)` and the uniform range of Stone 63 (IV).
* `cinf`: the limit (by completeness of `ℝ`), `tendsto_cseq`, and `cinf_unique` (any limit of
  the sequence is `cinf`). The definition takes `hk : 1 ≤ k`; nothing is defined at `k = 0`.
* `abs_c_sub_cinf_le`: `|c_M(k) − c∞(k)| ≤ K·E(R)` for `4R + 3 ≤ M`, `1 ≤ k`, `2k ≤ M`, by
  letting `N → ∞` with `M` and `k` fixed; the right-hand side does not depend on `k`.
* `abs_c_le`, `abs_cinf_le`: the Version 62 bound `3·exp(48/113)·exp(−(k−1)/2)` holds for
  `c_L(k)` at the origin whenever `2k ≤ L`, and passes to the limit for every `k ≥ 1`.

## What is and is not claimed

A scalar limit of the connected correlations of this pair of squares, in the stated regime and
direction, at fixed lattice spacing; the uniqueness is that of the limit of a sequence. No
infinite-volume Gibbs state is constructed or shown unique, no limit for general loops, no
continuum limit, no spectral gap, no recovery of `HasLatticeMassGap`, no bibliographic priority.
The exponential bound in the limit is inherited from Version 62 and is not a substitute for the
Cauchy argument.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`.
-/
import Mathlib
import LatticeGauge.SquareCorrelationComparison

open MeasureTheory

namespace LatticeGauge
namespace SquareCorrelation

open ActivityWindow SquareWindow SquareWindowComparison

/-! ## 5. D — the scalar limit -/

section Limit
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

/-- The sequence of volumes `n ↦ c_{n+1}(k)` (the side `n+1` is never zero). -/
noncomputable def cseq (β : ℝ) (χ : G → ℝ) (k : ℕ) (n : ℕ) : ℝ := c μm (n + 1) β χ k

/-- `E(R) ≤ 2/(R+3)` (from `exp y ≥ 1 + y`): the tail can be made small by choosing `R`. -/
theorem E_le (R : ℕ) : E R ≤ 2 / ((R : ℝ) + 3) := by
  unfold E
  have hy : ((R + 1 : ℕ) : ℝ) / 2 + 1 ≤ Real.exp (((R + 1 : ℕ) : ℝ) / 2) := Real.add_one_le_exp _
  have hneg : -((R + 1 : ℕ) : ℝ) / 2 = -(((R + 1 : ℕ) : ℝ) / 2) := by ring
  rw [hneg, Real.exp_neg]
  have hpos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) / 2 + 1 := by positivity
  rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  calc (2 / ((R : ℝ) + 3))⁻¹ = ((R : ℝ) + 3) / 2 := by rw [inv_div]
    _ = ((R + 1 : ℕ) : ℝ) / 2 + 1 := by push_cast; ring
    _ ≤ Real.exp (((R + 1 : ℕ) : ℝ) / 2) := hy

theorem exists_R_of_pos {ε : ℝ} (hε : 0 < ε) : ∃ R : ℕ, K * E R < ε := by
  obtain ⟨R, hR⟩ := exists_nat_gt (2 * K / ε)
  refine ⟨R, ?_⟩
  have hK := K_pos
  have h1 : K * E R ≤ K * (2 / ((R : ℝ) + 3)) := mul_le_mul_of_nonneg_left (E_le R) hK.le
  have h2 : K * (2 / ((R : ℝ) + 3)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    have : 2 * K < ε * (R : ℝ) := by
      have := (div_lt_iff₀ hε).mp hR; linarith
    nlinarith [hε]
  exact lt_of_le_of_lt h1 h2

/-- **D1 — Cauchy:** for each fixed `k ≥ 1`, `n ↦ c_{n+1}(k)` is a Cauchy sequence in `ℝ`. -/
theorem cauchySeq_cseq {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {k : ℕ} (hk : 1 ≤ k) :
    CauchySeq (cseq μm β χ k) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_R_of_pos hε
  refine ⟨max (4 * R + 3) (2 * k), fun m hm n hn => ?_⟩
  -- both sides m+1, n+1 are ≥ 4R+3 and ≥ 2k
  have key : ∀ a b : ℕ, max (4 * R + 3) (2 * k) ≤ a → a ≤ b →
      |c μm (a + 1) β χ k - c μm (b + 1) β χ k| ≤ K * E R := by
    intro a b ha hab
    have h1 : 4 * R + 3 ≤ a + 1 := by have := le_max_left (4 * R + 3) (2 * k); omega
    have h2 : 2 * k ≤ a + 1 := by have := le_max_right (4 * R + 3) (2 * k); omega
    exact abs_c_sub_c_le_uniform μm (Nat.succ_le_succ hab) h1 hβ mχ hχabs hsmall k hk h2
  rw [Real.dist_eq]
  unfold cseq
  rcases le_total m n with hmn | hnm
  · exact lt_of_le_of_lt (key m n hm hmn) hR
  · rw [abs_sub_comm]; exact lt_of_le_of_lt (key n m hn hnm) hR

/-- **D2 — the limit:** `c∞(k)`, the limit of `c_{n+1}(k)`, defined for `k ≥ 1` (the hypothesis `hk` is an argument; nothing is defined at `k = 0`). -/
noncomputable def cinf {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {k : ℕ} (hk : 1 ≤ k) : ℝ :=
  (cauchySeq_tendsto_of_complete (cauchySeq_cseq μm hβ mχ hχabs hsmall hk)).choose

theorem tendsto_cseq {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (cseq μm β χ k) Filter.atTop (nhds (cinf μm hβ mχ hχabs hsmall hk)) :=
  (cauchySeq_tendsto_of_complete (cauchySeq_cseq μm hβ mχ hχabs hsmall hk)).choose_spec

/-- Uniqueness: any limit of the sequence is `cinf`. -/
theorem cinf_unique {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {k : ℕ} (hk : 1 ≤ k) {ℓ : ℝ}
    (hℓ : Filter.Tendsto (cseq μm β χ k) Filter.atTop (nhds ℓ)) :
    ℓ = cinf μm hβ mχ hχabs hsmall hk :=
  tendsto_nhds_unique hℓ (tendsto_cseq μm hβ mχ hχabs hsmall hk)

/-- **D3 — error at finite volume:** for `4R+3 ≤ M` and `1 ≤ k`, `2k ≤ M`: `|c_M(k) − c∞(k)| ≤ K·E(R)`
    (the right-hand side does not depend on `k`). -/
theorem abs_c_sub_cinf_le {M : ℕ} [NeZero M] {R : ℕ} (hM : 4 * R + 3 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {k : ℕ} (hk : 1 ≤ k) (hkM : 2 * k ≤ M) :
    |c μm M β χ k - cinf μm hβ mχ hχabs hsmall hk| ≤ K * E R := by
  have hT := tendsto_cseq μm hβ mχ hχabs hsmall hk
  have hT' : Filter.Tendsto (fun n => |c μm M β χ k - cseq μm β χ k n|) Filter.atTop
      (nhds |c μm M β χ k - cinf μm hβ mχ hχabs hsmall hk|) :=
    (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hT)
  refine le_of_tendsto hT' (Filter.eventually_atTop.2 ⟨M, fun n hn => ?_⟩)
  unfold cseq
  exact abs_c_sub_c_le_uniform μm (by omega : M ≤ n + 1) hM hβ mχ hχabs hsmall k hk hkM

/-- The v62 uniform bound, read for `c_L(k)` at the origin: `1 ≤ k`, `2k ≤ L`. -/
theorem abs_c_le {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (hsmall : β ≤ (1 : ℝ) / 40000) {k : ℕ} (hk : 1 ≤ k) (hkL : 2 * k ≤ L) :
    |c μm L β χ k| ≤ 3 * Real.exp (48 / 113) * Real.exp (-((k - 1 : ℕ) : ℝ) / 2) :=
  ShiftedSquareSeparation.abs_truncatedCorrelation_sqLoop_le_uniform μm hβ mχ hχabs hsmall (origin L) hk hkL

/-- **D4 — the limit inherits the v62 bound:** `|c∞(k)| ≤ 3·exp(48/113)·exp(−(k−1)/2)`. -/
theorem abs_cinf_le {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {k : ℕ} (hk : 1 ≤ k) :
    |cinf μm hβ mχ hχabs hsmall hk| ≤ 3 * Real.exp (48 / 113) * Real.exp (-((k - 1 : ℕ) : ℝ) / 2) := by
  have hT := tendsto_cseq μm hβ mχ hχabs hsmall hk
  have hT' : Filter.Tendsto (fun n => |cseq μm β χ k n|) Filter.atTop (nhds |cinf μm hβ mχ hχabs hsmall hk|) :=
    (continuous_abs.tendsto _).comp hT
  refine le_of_tendsto hT' (Filter.eventually_atTop.2 ⟨2 * k, fun n hn => ?_⟩)
  unfold cseq
  exact abs_c_le μm hβ mχ hχabs hsmall hk (by omega)

end Limit

end SquareCorrelation
end LatticeGauge

/-! ## Kernel certificates -/
#print axioms LatticeGauge.SquareCorrelation.cseq
#print axioms LatticeGauge.SquareCorrelation.E_le
#print axioms LatticeGauge.SquareCorrelation.exists_R_of_pos
#print axioms LatticeGauge.SquareCorrelation.cauchySeq_cseq
#print axioms LatticeGauge.SquareCorrelation.cinf
#print axioms LatticeGauge.SquareCorrelation.tendsto_cseq
#print axioms LatticeGauge.SquareCorrelation.cinf_unique
#print axioms LatticeGauge.SquareCorrelation.abs_c_sub_cinf_le
#print axioms LatticeGauge.SquareCorrelation.abs_c_le
#print axioms LatticeGauge.SquareCorrelation.abs_cinf_le
