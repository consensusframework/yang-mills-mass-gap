/-
# Stone 64 (IV) — The plaquette observable on `ℤ⁴`: identification with the Stone 63 correlation
# and its limit, and the two-sign specialization

Scientific architecture: GPT Astra / Can (tape 64-A, feasibility; tape 64-L, construction).
Construction: Claude Fable 5.1 (Claude Code), promoted from the feasibility file `S64D_Reunion.lean`
(gate 64-A, 2026-12-16). Base: commit 509d79a3b75317bcdf9a197994815d8401d08571 (Version 63).

## The question

Does the general construction of Stone 64 (I)–(III) recover, for the elementary square, the connected correlation
`c_L(k)` of Stone 63 (IV) and its limit `c∞(k)` of Stone 63 (V)?

## The statement

* `fZ χ x`: the oriented square `+0, +1, −0, −1` at `x ∈ ℤ⁴` read through `χ`; `sqZ x`: its four links;
  `isLocal_fZ : IsLocal (fZ χ x) (sqZ x) 1` (for `χ` measurable with `|χ| ≤ 1`); `fZ_add : fZ χ (x+v) = Tf v (fZ χ x)`;
  `inBoxZ_sqZ`: the four links lie in the box of radius `d + 1` when `x` lies in the box of radius `d`.
* `pull_fZ`: the pull-back is the Version 62 square loop at the projected site; `pull_fZ_shift`: the second
  observable of Stone 63 (IV) is the pull-back of `fZ χ (k • e₂)`.
* **`A_fZ_corr`** (finite volume, any `L`, `β`, `χ`, `k`): `A_L(f₀ · f_{k e₂}) − A_L f₀ · A_L f_{k e₂} = SquareCorrelation.c μm L β χ k`.
* **`ω_fZ_corr`** (regime `0 ≤ β ≤ 1/40000`, `χ` measurable, `|χ| ≤ 1`, `k ≥ 1`): the limit covariance equals
  `cinf`; `abs_ω_fZ_corr_le`: it inherits the Version 62 bound `3 exp(48/113) exp(−(k−1)/2)`;
  `ω_fZ_translate`: the limit mean of the plaquette does not depend on the site.
* Two-sign specialization (instances of `SignWitness` confined to the section; `ℤˣ`, `β = 0`, `signChar`):
  `A_sign_zero`, `A_sign_sq`, `ω_sign_zero` (`ω f₀ = 0`), `ω_sign_sq` (`ω (f₀ · f₀) = 1`), `ω_sign_var` (variance `1`).

## What is and is not claimed

The finite-volume identity holds for every `k`; the identification with `cinf` needs `k ≥ 1` as in Stone 63 (V), and
at `k = 0` the finite-volume quantity is the variance of `f₀`. The two-sign results are one instance and say nothing
about other groups, characters or `β`. No spectral gap, no continuum limit.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import Mathlib
import LatticeGauge.SignWitness
import LatticeGauge.LocalObservableDomain
import LatticeGauge.LocalWindowComparison
import LatticeGauge.LocalExpectationLimit

open MeasureTheory Filter Topology

namespace LatticeGauge
namespace LocalLimit

open SquareCorrelation
open ShiftedSquareSeparation (dir0 dir1 dir2)

/-! ## F1 — the plaquette observable on `ℤ⁴` -/

section Plaquette
variable {G : Type*} [Group G]

/-- The oriented square `+0, +1, −0, −1` at `x ∈ ℤ⁴`, read through `χ`. -/
def fZ (χ : G → ℝ) (x : ZSite) (U : Ω G) : ℝ :=
  χ (U (x, dir0) * U (x + e dir0, dir1) * (U (x + e dir1, dir0))⁻¹ * (U (x, dir1))⁻¹)

/-- Its four links. -/
def sqZ (x : ZSite) : Finset ZLink := {(x, dir0), (x + e dir0, dir1), (x + e dir1, dir0), (x, dir1)}

theorem fZ_dependsOnlyOn (χ : G → ℝ) (x : ZSite) : DependsOnlyOnZ (fZ χ x) (sqZ x) := by
  intro U V h
  unfold fZ
  rw [h (x, dir0) (by simp [sqZ]), h (x + e dir0, dir1) (by simp [sqZ]),
    h (x + e dir1, dir0) (by simp [sqZ]), h (x, dir1) (by simp [sqZ])]

theorem measurable_fZ [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {χ : G → ℝ} (mχ : Measurable χ)
    (x : ZSite) : Measurable (fZ χ x) :=
  mχ.comp ((((measurable_pi_apply (x, dir0)).mul (measurable_pi_apply (x + e dir0, dir1))).mul
    (measurable_pi_apply (x + e dir1, dir0)).inv).mul (measurable_pi_apply (x, dir1)).inv)

/-- `f_x` is a local observable with bound `1` and support `sqZ x`. -/
theorem isLocal_fZ [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (x : ZSite) : IsLocal (fZ χ x) (sqZ x) 1 where
  measurable := measurable_fZ mχ x
  nonneg := zero_le_one
  bound _ := hχabs _
  depends := fZ_dependsOnlyOn χ x

theorem abs_add_one_le {z : ℤ} {d : ℕ} (h : |z| ≤ d) : |z + 1| ≤ ((d + 1 : ℕ) : ℤ) := by
  rw [abs_le] at h ⊢; push_cast; omega

theorem abs_le_succ {z : ℤ} {d : ℕ} (h : |z| ≤ d) : |z| ≤ ((d + 1 : ℕ) : ℤ) :=
  le_trans h (by exact_mod_cast Nat.le_succ d)

/-- The four links of `f_x` lie in the box of radius `d + 1` when `x` lies in the box of radius `d`. -/
theorem inBoxZ_sqZ {x : ZSite} {d : ℕ} (hx : InBoxZ d (x, dir0)) : ∀ l ∈ sqZ x, InBoxZ (d + 1) l := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  simp only at h1 h2 h3 h4
  intro l hl
  simp only [sqZ, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨abs_le_succ h1, abs_le_succ h2, abs_le_succ h3, abs_le_succ h4⟩
  · rw [e_zero]
    exact ⟨abs_add_one_le h1, by simpa using abs_le_succ h2, by simpa using abs_le_succ h3,
      by simpa using abs_le_succ h4⟩
  · rw [e_one]
    exact ⟨by simpa using abs_le_succ h1, abs_add_one_le h2, by simpa using abs_le_succ h3,
      by simpa using abs_le_succ h4⟩
  · exact ⟨abs_le_succ h1, abs_le_succ h2, abs_le_succ h3, abs_le_succ h4⟩

theorem inBoxZ_zero : InBoxZ 0 ((0 : ZSite), dir0) := by
  simp [InBoxZ]

theorem inBoxZ_zsmul_e (k : ℕ) : InBoxZ k (((k : ℤ) • e dir2), dir0) := by
  rw [e_two]
  simp [InBoxZ]

/-- Translation covariance of the family: `f_{x+v} = T_v f_x`. -/
theorem fZ_add (χ : G → ℝ) (x v : ZSite) : fZ χ (x + v) = Tf v (fZ χ x) := by
  funext U
  simp only [fZ, Tf, T, add_right_comm x v]

end Plaquette

/-! ## F2 — the pull-back of `f_x` is the v62 square loop at the projected site -/

section PullBack
variable {G : Type*} [Group G] {L : ℕ} [NeZero L]

omit [Group G] in
theorem pull_mul (f g : Ω G → ℝ) : pull L (fun U => f U * g U) = fun U => pull L f U * pull L g U := rfl

theorem pull_fZ (χ : G → ℝ) (x : ZSite) : pull L (fZ χ x) = SquareWindowComparison.sqLoop χ (qSite L x) := by
  funext U
  simp only [pull, per, fZ, qLink, SquareWindowComparison.sqLoop, wilsonLoop,
    SquareWindowComparison.holonomy_facePath, qSite_add_e]

theorem modFin_zero : modFin L 0 = 0 := by
  apply Fin.ext
  apply Nat.cast_injective (R := ℤ)
  rw [modFin_val]
  simp

theorem qSite_zero : qSite L 0 = origin L := by
  unfold qSite origin
  simp only [Prod.fst_zero, Prod.snd_zero, modFin_zero]

theorem qSite_add_natCast_zsmul_e (z : ZSite) (i : Dir) (k : ℕ) :
    qSite L (z + (k : ℤ) • e i) = (fun y : Site L => shift y i)^[k] (qSite L z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, ← qSite_add_e]
    congr 1
    push_cast
    rw [add_smul, one_smul, add_assoc]

/-- The second observable of Stone 63, as the pull-back of `f_{k e₂}`. -/
theorem pull_fZ_shift (χ : G → ℝ) (k : ℕ) :
    pull L (fZ χ ((k : ℤ) • e dir2)) = fun U => F χ (origin L) ((τ)^[k] U) := by
  funext U
  rw [pull_fZ, F_translate_iterate_dir, ← qSite_zero, ← qSite_add_natCast_zsmul_e, zero_add]

end PullBack

/-! ## F3 — identification with Stone 63 at finite volume and in the limit -/

section Identify
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- **F3 (finite volume):** `A_L(f_0 f_{k e₂}) − A_L(f_0) A_L(f_{k e₂}) = c_L(k)` (the Stone 63 correlation). -/
theorem A_fZ_corr (L : ℕ) [NeZero L] (β : ℝ) (χ : G → ℝ) (k : ℕ) :
    A μm L β χ (fun U => fZ χ 0 U * fZ χ ((k : ℤ) • e dir2) U)
      - A μm L β χ (fZ χ 0) * A μm L β χ (fZ χ ((k : ℤ) • e dir2)) = c μm L β χ k := by
  have h0 : pull L (fZ χ 0) = F χ (origin L) := by rw [pull_fZ, qSite_zero]
  unfold A c truncatedCorrelation
  rw [pull_mul, h0, pull_fZ_shift]

/-- **F3 (limit):** `ω(f_0 f_{k e₂}) − ω(f_0) ω(f_{k e₂}) = c∞(k)` for `k ≥ 1`. -/
theorem ω_fZ_corr {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {k : ℕ} (hk : 1 ≤ k) :
    ω μm β χ (fun U => fZ χ 0 U * fZ χ ((k : ℤ) • e dir2) U)
      - ω μm β χ (fZ χ 0) * ω μm β χ (fZ χ ((k : ℤ) • e dir2)) = cinf μm hβ mχ hχabs hsmall hk := by
  apply cinf_unique μm hβ mχ hχabs hsmall hk
  have h1 := tendsto_Aseq μm hβ mχ hχabs hsmall (isLocal_fZ mχ hχabs 0) (inBoxZ_sqZ inBoxZ_zero)
  have h2 := tendsto_Aseq μm hβ mχ hχabs hsmall (isLocal_fZ mχ hχabs ((k : ℤ) • e dir2))
    (inBoxZ_sqZ (inBoxZ_zsmul_e k))
  have h3 := tendsto_Aseq μm hβ mχ hχabs hsmall
    ((isLocal_fZ mχ hχabs 0).mul (isLocal_fZ mχ hχabs ((k : ℤ) • e dir2)))
    (inBoxZ_union (inBoxZ_sqZ inBoxZ_zero) (inBoxZ_sqZ (inBoxZ_zsmul_e k)))
  refine (h3.sub (h1.mul h2)).congr ?_
  intro n
  unfold Aseq cseq
  exact A_fZ_corr μm (n + 1) β χ k

/-- **F3 (corollary):** the limit correlation of the plaquette family inherits the v62 bound. -/
theorem abs_ω_fZ_corr_le {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {k : ℕ} (hk : 1 ≤ k) :
    |ω μm β χ (fun U => fZ χ 0 U * fZ χ ((k : ℤ) • e dir2) U)
      - ω μm β χ (fZ χ 0) * ω μm β χ (fZ χ ((k : ℤ) • e dir2))|
      ≤ 3 * Real.exp (48 / 113) * Real.exp (-((k - 1 : ℕ) : ℝ) / 2) := by
  rw [ω_fZ_corr μm hβ mχ hχabs hsmall hk]
  exact abs_cinf_le μm hβ mχ hχabs hsmall hk

omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure μm] in
/-- The limit mean of the plaquette observable does not depend on the site. -/
theorem ω_fZ_translate (β : ℝ) (χ : G → ℝ) (x v : ZSite) : ω μm β χ (fZ χ (x + v)) = ω μm β χ (fZ χ x) := by
  rw [fZ_add, ω_Tf]

end Identify

/-! ## F4 — the sign test (two signs, `β = 0`, sign character): `ω(f) = 0`, `ω(f·f) = 1`, variance `1` -/

section SignTest
open scoped LatticeGauge.SignWitness
open LatticeGauge.SignWitness

theorem A_sign_zero (L : ℕ) [NeZero L] (hL : 2 ≤ L) : A signLaw L 0 signChar (fZ signChar 0) = 0 := by
  unfold A
  rw [pull_fZ, qSite_zero]
  exact gibbsExpectation_sqLoop_zero hL (origin L)

theorem A_sign_sq (L : ℕ) [NeZero L] :
    A signLaw L 0 signChar (fun U => fZ signChar 0 U * fZ signChar 0 U) = 1 := by
  unfold A
  rw [pull_mul, pull_fZ, qSite_zero]
  exact gibbsExpectation_sqLoop_sq (origin L)

/-- **T8a:** `ω(f_0) = 0` in the sign model. -/
theorem ω_sign_zero : ω signLaw 0 signChar (fZ signChar 0) = 0 := by
  unfold ω
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  unfold Aseq
  exact (A_sign_zero (n + 1) (by omega)).symm

/-- **T8b:** `ω(f_0 · f_0) = 1` in the sign model. -/
theorem ω_sign_sq : ω signLaw 0 signChar (fun U => fZ signChar 0 U * fZ signChar 0 U) = 1 := by
  unfold ω
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr (fun n => ?_)
  unfold Aseq
  exact (A_sign_sq (n + 1)).symm

/-- **T8:** the limit variance of the plaquette observable is `1` in the sign model. -/
theorem ω_sign_var :
    ω signLaw 0 signChar (fun U => fZ signChar 0 U * fZ signChar 0 U)
      - ω signLaw 0 signChar (fZ signChar 0) * ω signLaw 0 signChar (fZ signChar 0) = 1 := by
  rw [ω_sign_sq, ω_sign_zero]; ring

end SignTest

end LocalLimit
end LatticeGauge

/-! One `#print axioms` per explicit declaration of this module (certification in the build log). -/
#print axioms LatticeGauge.LocalLimit.fZ
#print axioms LatticeGauge.LocalLimit.sqZ
#print axioms LatticeGauge.LocalLimit.fZ_dependsOnlyOn
#print axioms LatticeGauge.LocalLimit.measurable_fZ
#print axioms LatticeGauge.LocalLimit.isLocal_fZ
#print axioms LatticeGauge.LocalLimit.abs_add_one_le
#print axioms LatticeGauge.LocalLimit.abs_le_succ
#print axioms LatticeGauge.LocalLimit.inBoxZ_sqZ
#print axioms LatticeGauge.LocalLimit.inBoxZ_zero
#print axioms LatticeGauge.LocalLimit.inBoxZ_zsmul_e
#print axioms LatticeGauge.LocalLimit.fZ_add
#print axioms LatticeGauge.LocalLimit.pull_mul
#print axioms LatticeGauge.LocalLimit.pull_fZ
#print axioms LatticeGauge.LocalLimit.modFin_zero
#print axioms LatticeGauge.LocalLimit.qSite_zero
#print axioms LatticeGauge.LocalLimit.qSite_add_natCast_zsmul_e
#print axioms LatticeGauge.LocalLimit.pull_fZ_shift
#print axioms LatticeGauge.LocalLimit.A_fZ_corr
#print axioms LatticeGauge.LocalLimit.ω_fZ_corr
#print axioms LatticeGauge.LocalLimit.abs_ω_fZ_corr_le
#print axioms LatticeGauge.LocalLimit.ω_fZ_translate
#print axioms LatticeGauge.LocalLimit.A_sign_zero
#print axioms LatticeGauge.LocalLimit.A_sign_sq
#print axioms LatticeGauge.LocalLimit.ω_sign_zero
#print axioms LatticeGauge.LocalLimit.ω_sign_sq
#print axioms LatticeGauge.LocalLimit.ω_sign_var
