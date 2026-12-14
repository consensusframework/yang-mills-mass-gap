/-
# Stone 62 (I) — Periodicity of the lattice translation and the obstruction in
# the published mass-gap predicate

Scientific architecture: GPT Astra / Can (tape 62-A, feasibility; tape 62-L,
construction). Construction: Claude Fable 5.1 (Claude Code), promoted from the
feasibility file `T62A_P.lean` (gate 62-A, 2026-12-09), whose chain elaborated
unchanged. Base: commit ecc2e892f86ee37575785ac92c654ff510534381 (Version 61).

## The question

The library's lattice is a finite periodic torus of extent `N`. What does the
TRUE translation `translate` (Translation.lean) do after a full turn, and what
does that imply for the predicate `HasLatticeMassGap` as published there?

## The statement

1. `shift_iterate_self`: `N` shifts in any direction return every site to itself;
   `translate_iterate_self`: `(translate d)^[N] U = U` for every configuration.
   `translate_iterate_apply` records the orientation of `translate`: the k-fold
   translated configuration reads `U` at the k-fold shifted site.
2. `truncatedCorrelation_translate_periodic`: for every residue `k` and every
   number `j` of full turns, the connected correlation of the predicate's
   observable pair at `k + j·N` equals the one at `k`.
3. `hasLatticeMassGap_iff`: on the torus, `HasLatticeMassGap μm β χ m` holds if
   and only if `0 < m` and EVERY connected correlation quantified in the
   predicate vanishes. The published predicate is used, not redefined.
4. `not_hasLatticeMassGap_of_variance_pos`: a positive autocorrelation at `k = 0`
   (the variance of one Wilson loop of the predicate) excludes the predicate for
   every `m`, in that instance `(μm, β, χ, N)`.

## What is and is not claimed

The results are theorems about the definitions of this repository on a finite
periodic lattice. Nothing is said about other models, about an infinite-volume
limit, about a mass gap, or about replacing the predicate: the equivalence
explains why the target has to be restated on a periodic lattice, and no new
target is defined here.

Hygiene: no `sorry`, no project axioms, no `native_decide`.
-/
import Mathlib
import LatticeGauge.Translation

open MeasureTheory Filter Topology

namespace LatticeGauge
namespace TorusPeriodicity

variable {N : ℕ} {G : Type*}

/-! ## The true shift returns after N steps -/

theorem shift_iterate_zero_coord [NeZero N] (x : Site N) (k : ℕ) :
    (fun y : Site N => shift y ⟨0, by omega⟩)^[k] x
      = (x.1 + (k : Fin N), x.2.1, x.2.2.1, x.2.2.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [shift, Nat.cast_succ, add_assoc]

theorem shift_iterate_one_coord [NeZero N] (x : Site N) (k : ℕ) :
    (fun y : Site N => shift y ⟨1, by omega⟩)^[k] x
      = (x.1, x.2.1 + (k : Fin N), x.2.2.1, x.2.2.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [shift, Nat.cast_succ, add_assoc]

theorem shift_iterate_two_coord [NeZero N] (x : Site N) (k : ℕ) :
    (fun y : Site N => shift y ⟨2, by omega⟩)^[k] x
      = (x.1, x.2.1, x.2.2.1 + (k : Fin N), x.2.2.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [shift, Nat.cast_succ, add_assoc]

theorem shift_iterate_three_coord [NeZero N] (x : Site N) (k : ℕ) :
    (fun y : Site N => shift y ⟨3, by omega⟩)^[k] x
      = (x.1, x.2.1, x.2.2.1, x.2.2.2 + (k : Fin N)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [shift, Nat.cast_succ, add_assoc]

/-- `N` vanishes in `Fin N`. -/
theorem natCast_N_eq_zero [NeZero N] : ((N : ℕ) : Fin N) = 0 := by
  ext; simp [Fin.val_natCast]

/-- **Sites:** `N` shifts in any direction return to the start. -/
theorem shift_iterate_self [NeZero N] (d : Dir) (x : Site N) :
    (fun y : Site N => shift y d)^[N] x = x := by
  fin_cases d
  · rw [shift_iterate_zero_coord, natCast_N_eq_zero]; simp
  · rw [shift_iterate_one_coord, natCast_N_eq_zero]; simp
  · rw [shift_iterate_two_coord, natCast_N_eq_zero]; simp
  · rw [shift_iterate_three_coord, natCast_N_eq_zero]; simp

/-- **Orientation of `translate`:** the k-fold translated configuration reads `U`
    at the k-fold shifted site (`translate d U ℓ = U (shift ℓ.1 d, ℓ.2)`). -/
theorem translate_iterate_apply [NeZero N] (d : Dir) (k : ℕ)
    (U : Config N G) (ℓ : Link N) :
    (translate d)^[k] U ℓ = U ((fun y : Site N => shift y d)^[k] ℓ.1, ℓ.2) := by
  induction k generalizing U with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [translate, Function.iterate_succ_apply']

/-- **Configurations:** `N` translations return to the start. -/
theorem translate_iterate_self [NeZero N] (d : Dir) (U : Config N G) :
    (translate d)^[N] U = U := by
  funext ℓ
  rw [translate_iterate_apply, shift_iterate_self]

/-- Any residue, any number of full turns. -/
theorem translate_iterate_add_mul_self [NeZero N] (d : Dir) (k j : ℕ)
    (U : Config N G) :
    (translate d)^[k + j * N] U = (translate d)^[k] U := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← add_assoc, Function.iterate_add_apply,
      translate_iterate_self, ih]

section Measure
variable [Group G] [MeasurableSpace G] (μm : Measure G)

/-- **Periodicity of the connected correlation** of the predicate's observable
    pair: the value at `k + j·N` is the value at `k`. -/
theorem truncatedCorrelation_translate_periodic [NeZero N] [Fintype (Site N)]
    (β : ℝ) (χ : G → ℝ) (x : Site N) (p : List Step) (d : Dir) (k j : ℕ) :
    truncatedCorrelation (N := N) μm β χ
        (fun U => wilsonLoop χ U x p)
        (fun U => wilsonLoop χ ((translate d)^[k + j * N] U) x p)
      = truncatedCorrelation (N := N) μm β χ
        (fun U => wilsonLoop χ U x p)
        (fun U => wilsonLoop χ ((translate d)^[k] U) x p) := by
  simp only [translate_iterate_add_mul_self]

/-! ## The obstruction in the published predicate -/

/-- **The published predicate on the torus** is equivalent to "`0 < m` and every
    quantified connected correlation vanishes". Forward direction: fix the residue
    `k` and go around full turns; the bound `Cc·exp(−m(k + jN))` tends to zero
    while the correlation does not move. Backward: `Cc = 0`. -/
theorem hasLatticeMassGap_iff [NeZero N] [Fintype (Site N)]
    (β : ℝ) (χ : G → ℝ) (m : ℝ) :
    HasLatticeMassGap (N := N) μm β χ m ↔
      0 < m ∧ ∀ (x : Site N) (p : List Step) (d : Dir) (k : ℕ),
        truncatedCorrelation (N := N) μm β χ
          (fun U => wilsonLoop χ U x p)
          (fun U => wilsonLoop χ ((translate d)^[k] U) x p) = 0 := by
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun x p d k => ?_⟩
    obtain ⟨Cc, hC⟩ := h x p d
    set c := truncatedCorrelation (N := N) μm β χ
      (fun U => wilsonLoop χ U x p)
      (fun U => wilsonLoop χ ((translate d)^[k] U) x p) with hc
    have hbound : ∀ j : ℕ,
        |c| ≤ Cc * Real.exp (-m * ((k : ℝ) + (j : ℝ) * (N : ℝ))) := by
      intro j
      have := hC (k + j * N)
      rw [truncatedCorrelation_translate_periodic] at this
      simpa [hc, Nat.cast_add, Nat.cast_mul] using this
    have hNpos : (0 : ℝ) < N := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hlim : Tendsto (fun j : ℕ => Cc * Real.exp (-m * ((k : ℝ) + (j : ℝ) * (N : ℝ))))
        atTop (𝓝 (Cc * 0)) := by
      refine Tendsto.const_mul Cc ?_
      have h1 : Tendsto (fun j : ℕ => m * ((k : ℝ) + (j : ℝ) * (N : ℝ))) atTop atTop :=
        Tendsto.const_mul_atTop hm
          (tendsto_atTop_add_const_left _ _
            (Tendsto.atTop_mul_const hNpos tendsto_natCast_atTop_atTop))
      have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      refine h2.congr fun j => ?_
      simp [Function.comp, neg_mul]
    rw [mul_zero] at hlim
    have hle : |c| ≤ 0 := ge_of_tendsto' hlim hbound
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg c))
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun x p d => ⟨0, fun k => ?_⟩⟩
    rw [h x p d k]
    simp

/-- **Corollary:** a positive autocorrelation at `k = 0` — the variance of a Wilson
    loop of the predicate — excludes the published predicate for every `m`, in
    this instance. Nothing is said about other models. -/
theorem not_hasLatticeMassGap_of_variance_pos [NeZero N] [Fintype (Site N)]
    (β : ℝ) (χ : G → ℝ) (x : Site N) (p : List Step)
    (hvar : 0 < truncatedCorrelation (N := N) μm β χ
      (fun U => wilsonLoop χ U x p) (fun U => wilsonLoop χ U x p)) :
    ∀ m : ℝ, ¬ HasLatticeMassGap (N := N) μm β χ m := by
  intro m hgap
  obtain ⟨_, h⟩ := (hasLatticeMassGap_iff μm β χ m).mp hgap
  have h0 := h x p ⟨0, by omega⟩ 0
  simp only [Function.iterate_zero, id] at h0
  rw [h0] at hvar
  exact lt_irrefl _ hvar

end Measure
end TorusPeriodicity
end LatticeGauge

/-! ## Kernel certificates -/
#print axioms LatticeGauge.TorusPeriodicity.shift_iterate_zero_coord
#print axioms LatticeGauge.TorusPeriodicity.shift_iterate_one_coord
#print axioms LatticeGauge.TorusPeriodicity.shift_iterate_two_coord
#print axioms LatticeGauge.TorusPeriodicity.shift_iterate_three_coord
#print axioms LatticeGauge.TorusPeriodicity.natCast_N_eq_zero
#print axioms LatticeGauge.TorusPeriodicity.shift_iterate_self
#print axioms LatticeGauge.TorusPeriodicity.translate_iterate_apply
#print axioms LatticeGauge.TorusPeriodicity.translate_iterate_self
#print axioms LatticeGauge.TorusPeriodicity.translate_iterate_add_mul_self
#print axioms LatticeGauge.TorusPeriodicity.truncatedCorrelation_translate_periodic
#print axioms LatticeGauge.TorusPeriodicity.hasLatticeMassGap_iff
#print axioms LatticeGauge.TorusPeriodicity.not_hasLatticeMassGap_of_variance_pos
