/-
# Stone 69 (D, scalar part) — A log-convex sequence dominated by a geometric one contracts at the first step

Scientific architecture: GPT Astra / Can (tape 69-A, feasibility). Construction: Claude Code (constructor
instance), promoted from 69-A (2026-12-28). Human coordination: Jucelha Carvalho.
Base: commit 6b0fe0d833393aba69009f98ba1442b71952d77c (Version 68).

## The statement

For a sequence `a : ℕ → ℝ` with `0 ≤ a n`, `a (n+1)² ≤ a n · a (n+2)` for every `n` and `a n ≤ M · d^n`
with `0 ≤ d`: `a 1 ≤ d · a 0` (`geom_step`), hence `a (n+1) ≤ d · a n` and `a n ≤ d^n · a 0` for every `n`
(`geom_all`). The prefactor `M` disappears. Pure real analysis; nothing about the lattice.

## Route

If `a 1 > d · a 0` then `a 0 > 0` (otherwise `a 1 = 0`), `c = a 1 / a 0 > d`, and by induction
`a n > 0` and `c · a n ≤ a (n+1)` without dividing by zero; so `c^n · a 0 ≤ a n ≤ M · d^n`, hence
`a 0 ≤ M · (d/c)^n → 0`, absurd.
-/
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Topology

namespace LatticeGauge.LocalLimit.Ext.W66.S69

/-- **D (scalar).** A nonnegative log-convex sequence dominated by `M d^n` satisfies `a 1 ≤ d a 0`. -/
theorem geom_step {a : ℕ → ℝ} {M d : ℝ} (h0 : ∀ n, 0 ≤ a n)
    (hlc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) (hd : 0 ≤ d) (hb : ∀ n, a n ≤ M * d ^ n) :
    a 1 ≤ d * a 0 := by
  by_contra hcon
  push_neg at hcon
  have ha0 : 0 < a 0 := by
    rcases (h0 0).lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := hlc 0
      rw [← h, zero_mul] at h1
      have h2 : a 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))
      rw [h2, ← h, mul_zero] at hcon
      exact lt_irrefl _ hcon
  have hcd : d < a 1 / a 0 := by rw [lt_div_iff₀ ha0]; exact hcon
  have hcpos : 0 < a 1 / a 0 := lt_of_le_of_lt hd hcd
  have hstep : ∀ n, 0 < a n ∧ a 1 / a 0 * a n ≤ a (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨ha0, by rw [div_mul_cancel₀ _ ha0.ne']⟩
    | succ n ih =>
      obtain ⟨hpos, hle⟩ := ih
      have hpos' : 0 < a (n + 1) := lt_of_lt_of_le (mul_pos hcpos hpos) hle
      refine ⟨hpos', ?_⟩
      have h2 := hlc n
      have h3 : a n * (a 1 / a 0 * a (n + 1)) ≤ a n * a (n + 2) := by
        nlinarith [mul_le_mul_of_nonneg_right hle (h0 (n + 1))]
      exact le_of_mul_le_mul_left h3 hpos
  have hpow : ∀ n, (a 1 / a 0) ^ n * a 0 ≤ a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc (a 1 / a 0) ^ (n + 1) * a 0 = a 1 / a 0 * ((a 1 / a 0) ^ n * a 0) := by ring
        _ ≤ a 1 / a 0 * a n := mul_le_mul_of_nonneg_left ih hcpos.le
        _ ≤ a (n + 1) := (hstep n).2
  have hratio : ∀ n, a 0 ≤ M * (d / (a 1 / a 0)) ^ n := by
    intro n
    have h1 := (hpow n).trans (hb n)
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hcpos n)]
    linarith [h1]
  have hlim : Tendsto (fun n : ℕ => M * (d / (a 1 / a 0)) ^ n) atTop (𝓝 (M * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hd hcpos.le)
      ((div_lt_one hcpos).mpr hcd)).const_mul M
  have : a 0 ≤ M * 0 := ge_of_tendsto' hlim hratio
  linarith

/-- The step inequality at every index: `a (n+1) ≤ d a n`. -/
theorem geom_succ {a : ℕ → ℝ} {M d : ℝ} (h0 : ∀ n, 0 ≤ a n)
    (hlc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) (hd : 0 ≤ d) (hb : ∀ n, a n ≤ M * d ^ n) (n : ℕ) :
    a (n + 1) ≤ d * a n := by
  have := geom_step (a := fun k => a (k + n)) (M := M * d ^ n) (d := d) (fun k => h0 _)
    (fun k => by
      have h := hlc (k + n)
      rwa [show k + n + 1 = k + 1 + n by omega, show k + n + 2 = k + 2 + n by omega] at h)
    hd
    (fun k => by
      calc a (k + n) ≤ M * d ^ (k + n) := hb _
        _ = M * d ^ n * d ^ k := by rw [pow_add]; ring)
  simpa [add_comm] using this

/-- **D (scalar, iterated).** `a n ≤ d^n a 0`. -/
theorem geom_all {a : ℕ → ℝ} {M d : ℝ} (h0 : ∀ n, 0 ≤ a n)
    (hlc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) (hd : 0 ≤ d) (hb : ∀ n, a n ≤ M * d ^ n) :
    ∀ n, a n ≤ d ^ n * a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc a (n + 1) ≤ d * a n := geom_succ h0 hlc hd hb n
      _ ≤ d * (d ^ n * a 0) := mul_le_mul_of_nonneg_left ih hd
      _ = d ^ (n + 1) * a 0 := by ring

end LatticeGauge.LocalLimit.Ext.W66.S69

#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.geom_step
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.geom_succ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.geom_all
