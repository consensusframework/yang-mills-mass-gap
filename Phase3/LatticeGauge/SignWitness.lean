/-
# Stone 62 (III) — The two-sign witness: a Wilson loop with positive variance at
# β = 0, and the refutation of the published predicate in that instance

Scientific architecture: GPT Astra / Can (tape 62-A, feasibility; tape 62-L,
construction). Construction: Claude Fable 5.1 (Claude Code), promoted from the
feasibility file `T62A_W.lean` and the integration section of `T62A_All.lean`
(gate 62-A, 2026-12-09). Base: commit ecc2e892f86ee37575785ac92c654ff510534381
(Version 61).

## The question

Is there a concrete instance of the library's objects in which a Wilson loop of
the predicate `HasLatticeMassGap` has positive variance, so that, by Stone 62 (I),
the published predicate fails for every `m`?

## The statement

The group `ℤˣ = {±1}` with the discrete σ-algebra (instances of EXPLICIT scope:
`open scoped LatticeGauge.SignWitness`), the uniform law
`signLaw = ½·δ₁ + ½·δ₋₁` (a probability measure), `β = 0`, the sign character
`signChar u = (u : ℝ)`, and the elementary square loop `sqLoop` at any site `x`
of a lattice with `2 ≤ N`.

* `measurePreserving_flip`: inverting the sign of the variable on ONE link
  preserves the product measure (`measurePreserving_pi`); the loop is odd under
  the flip of its first link (`wilsonLoop_sqLoop_flip`), because that link is read
  exactly once and the other three links are distinct from it (`2 ≤ N`).
* `gibbsExpectation_sqLoop_zero`: mean zero (by that symmetry, with no
  enumeration of the lattice); `gibbsExpectation_sqLoop_sq`: second moment one
  (pointwise, the sign squared is one); `truncatedCorrelation_sqLoop_self`: the
  variance — the connected autocorrelation at `k = 0` — equals `1`.
* `not_hasLatticeMassGap_signs` (`2 ≤ N`, any `x`) and
  `not_hasLatticeMassGap_signs_four` (`N = 4`, the loop at the origin): the
  published predicate fails for every `m` in this instance.

## What is and is not claimed

One instance (two signs, β = 0, the sign character), finite volume. The result
says nothing about other groups, other β, other characters or other models, and
nothing about a mass gap; it exhibits a case in which the published predicate
cannot hold, for the reason proved in Stone 62 (I).

Hygiene: no `sorry`, no project axioms, no `native_decide`.
-/
import Mathlib
import LatticeGauge.ShiftedSquareSeparation
import LatticeGauge.WilsonExpectation

open MeasureTheory

namespace LatticeGauge
namespace SignWitness

open TorusPeriodicity ShiftedSquareSeparation

/-! ## The two-sign group with the discrete σ-algebra (scoped instances) -/

scoped instance instMeasurableSpaceUnitsInt : MeasurableSpace ℤˣ := ⊤
scoped instance instDiscreteMeasurableSpaceUnitsInt : DiscreteMeasurableSpace ℤˣ :=
  ⟨fun _ => trivial⟩
scoped instance instMeasurableMul₂UnitsInt : MeasurableMul₂ ℤˣ := ⟨Measurable.of_discrete⟩
scoped instance instMeasurableInvUnitsInt : MeasurableInv ℤˣ := ⟨Measurable.of_discrete⟩
scoped instance instMeasurableNegUnitsInt : MeasurableNeg ℤˣ := ⟨Measurable.of_discrete⟩

/-- The uniform law on the two signs. -/
noncomputable def signLaw : Measure ℤˣ :=
  (2 : ENNReal)⁻¹ • Measure.dirac (1 : ℤˣ) + (2 : ENNReal)⁻¹ • Measure.dirac (-1 : ℤˣ)

instance instIsProbabilityMeasureSignLaw : IsProbabilityMeasure signLaw := by
  constructor
  simp [signLaw, ENNReal.inv_two_add_inv_two]

/-- The sign character `χ(u) = u ∈ {±1} ⊂ ℝ`. -/
def signChar (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

theorem signChar_neg (u : ℤˣ) : signChar (-u) = - signChar u := by
  simp [signChar]

theorem signChar_mul_self (u : ℤˣ) : signChar u * signChar u = 1 := by
  unfold signChar
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

theorem abs_signChar_le (u : ℤˣ) : |signChar u| ≤ 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [signChar]

theorem measurable_signChar : Measurable signChar := Measurable.of_discrete

/-- Negation preserves the two-sign law. -/
theorem measurePreserving_neg_signLaw :
    MeasurePreserving (fun u : ℤˣ => -u) signLaw signLaw := by
  refine ⟨Measurable.of_discrete, ?_⟩
  unfold signLaw
  rw [Measure.map_add _ _ Measurable.of_discrete, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac Measurable.of_discrete, Measure.map_dirac Measurable.of_discrete]
  simp [add_comm]

variable {N : ℕ} [NeZero N]

/-! ## The one-link sign flip -/

section Flip
omit [NeZero N]

/-- Flip the sign of the variable on one link `ℓ₀`. -/
def flip (ℓ₀ : Link N) (U : Config N ℤˣ) : Config N ℤˣ :=
  fun ℓ => if ℓ = ℓ₀ then -U ℓ else U ℓ

theorem flip_flip (ℓ₀ : Link N) (U : Config N ℤˣ) : flip ℓ₀ (flip ℓ₀ U) = U := by
  funext ℓ; unfold flip; split_ifs <;> simp

theorem measurable_flip (ℓ₀ : Link N) : Measurable (flip (N := N) ℓ₀) := by
  refine measurable_pi_lambda _ fun ℓ => ?_
  unfold flip
  split_ifs
  · exact (measurable_pi_apply ℓ).neg
  · exact measurable_pi_apply ℓ

/-- The flip as a measurable equivalence (an involution). -/
def flipEquiv (ℓ₀ : Link N) : Config N ℤˣ ≃ᵐ Config N ℤˣ where
  toFun := flip ℓ₀
  invFun := flip ℓ₀
  left_inv := flip_flip ℓ₀
  right_inv := flip_flip ℓ₀
  measurable_toFun := measurable_flip ℓ₀
  measurable_invFun := measurable_flip ℓ₀

/-- **The flip preserves the product of the two-sign laws** (Mathlib's
    `measurePreserving_pi`, factor by factor). -/
theorem measurePreserving_flip (ℓ₀ : Link N) :
    MeasurePreserving (flip (N := N) ℓ₀)
      (configMeasure signLaw N) (configMeasure signLaw N) := by
  unfold configMeasure
  have h := measurePreserving_pi (fun _ : Link N => signLaw) (fun _ : Link N => signLaw)
    (f := fun ℓ (u : ℤˣ) => if ℓ = ℓ₀ then -u else u) (fun ℓ => ?_)
  · exact h
  · show MeasurePreserving (fun u : ℤˣ => if ℓ = ℓ₀ then -u else u) signLaw signLaw
    by_cases hℓ : ℓ = ℓ₀
    · simp only [hℓ, if_true]; exact measurePreserving_neg_signLaw
    · simp only [hℓ, if_false]; exact MeasurePreserving.id _

theorem integral_flip (ℓ₀ : Link N) (f : Config N ℤˣ → ℝ) :
    ∫ U, f (flip ℓ₀ U) ∂(configMeasure signLaw N)
      = ∫ U, f U ∂(configMeasure signLaw N) :=
  (measurePreserving_flip ℓ₀).integral_comp (flipEquiv ℓ₀).measurableEmbedding f

/-- Observables odd under the flip integrate to zero. -/
theorem integral_eq_zero_of_odd (ℓ₀ : Link N) (f : Config N ℤˣ → ℝ)
    (hodd : ∀ U, f (flip ℓ₀ U) = - f U) :
    ∫ U, f U ∂(configMeasure signLaw N) = 0 := by
  have h := integral_flip ℓ₀ f
  simp only [hodd, integral_neg] at h
  linarith

end Flip

/-! ## The square loop is odd under the flip of its first link -/

theorem shift_dir1_ne (hN : 2 ≤ N) (x : Site N) : shift x dir1 ≠ x := by
  intro h
  have h2 := congrArg (fun y : Site N => y.2.1) h
  simp only [shift] at h2
  have : (1 : Fin N) ≠ 0 := by
    intro h1
    have := congrArg Fin.val h1
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt hN] at this
    exact one_ne_zero this
  exact this (add_left_cancel (a := x.2.1) (by rw [add_zero]; exact h2))

/-- The square-loop observable is odd under the flip of the link `(x, 0)`: that
    link is read exactly once, and the other three links are distinct from it
    (which uses `2 ≤ N`). -/
theorem wilsonLoop_sqLoop_flip (hN : 2 ≤ N) (x : Site N) (U : Config N ℤˣ) :
    wilsonLoop signChar (flip (x, dir0) U) x sqLoop
      = - wilsonLoop signChar U x sqLoop := by
  unfold wilsonLoop
  rw [holonomy_sqLoop, holonomy_sqLoop, ← signChar_neg]
  congr 1
  have h1 : flip (x, dir0) U (x, dir0) = -U (x, dir0) := by simp [flip]
  have h2 : flip (x, dir0) U (shift x dir0, dir1) = U (shift x dir0, dir1) := by
    simp [flip]
  have h3 : flip (x, dir0) U (shift x dir1, dir0) = U (shift x dir1, dir0) := by
    unfold flip; rw [if_neg]
    intro h; exact shift_dir1_ne hN x (congrArg Prod.fst h)
  have h4 : flip (x, dir0) U (x, dir1) = U (x, dir1) := by simp [flip]
  rw [h1, h2, h3, h4]
  simp [neg_mul]

/-! ## β = 0: the Gibbs expectation is the plain integral -/

theorem gibbsWeight_zero [Fintype (Site N)] (χ : ℤˣ → ℝ) (U : Config N ℤˣ) :
    gibbsWeight 0 χ U = 1 := by simp [gibbsWeight]

theorem gibbsExpectation_zero_eq [Fintype (Site N)] (χ : ℤˣ → ℝ) (f : Config N ℤˣ → ℝ) :
    gibbsExpectation (N := N) signLaw 0 χ f = ∫ U, f U ∂(configMeasure signLaw N) := by
  unfold gibbsExpectation realZ
  simp [gibbsWeight_zero]

/-- **Mean zero** of the square loop at `β = 0`, by the sign-flip symmetry of one
    link (no enumeration of the lattice). -/
theorem gibbsExpectation_sqLoop_zero [Fintype (Site N)] (hN : 2 ≤ N) (x : Site N) :
    gibbsExpectation (N := N) signLaw 0 signChar
      (fun U => wilsonLoop signChar U x sqLoop) = 0 := by
  rw [gibbsExpectation_zero_eq]
  exact integral_eq_zero_of_odd (x, dir0) _ (wilsonLoop_sqLoop_flip hN x)

/-- **Second moment one** (pointwise: the sign squared is `1`). -/
theorem gibbsExpectation_sqLoop_sq [Fintype (Site N)] (x : Site N) :
    gibbsExpectation (N := N) signLaw 0 signChar
      (fun U => wilsonLoop signChar U x sqLoop * wilsonLoop signChar U x sqLoop) = 1 := by
  rw [gibbsExpectation_zero_eq]
  have : (fun U : Config N ℤˣ =>
      wilsonLoop signChar U x sqLoop * wilsonLoop signChar U x sqLoop) = fun _ => (1 : ℝ) := by
    funext U; exact signChar_mul_self _
  rw [this]; simp

/-- **Variance one:** the connected autocorrelation at `k = 0` equals `1 > 0`. -/
theorem truncatedCorrelation_sqLoop_self [Fintype (Site N)] (hN : 2 ≤ N) (x : Site N) :
    truncatedCorrelation (N := N) signLaw 0 signChar
      (fun U => wilsonLoop signChar U x sqLoop)
      (fun U => wilsonLoop signChar U x sqLoop) = 1 := by
  unfold truncatedCorrelation
  rw [gibbsExpectation_sqLoop_sq, gibbsExpectation_sqLoop_zero hN]
  ring

/-! ## The refutation of the published predicate in this instance -/

/-- **Theorem (`2 ≤ N`, any site):** in the two-sign model at `β = 0` with the sign
    character, the published predicate fails for every `m`. -/
theorem not_hasLatticeMassGap_signs [Fintype (Site N)] (hN : 2 ≤ N) (x : Site N) :
    ∀ m : ℝ, ¬ HasLatticeMassGap (N := N) signLaw 0 signChar m :=
  not_hasLatticeMassGap_of_variance_pos signLaw 0 signChar x sqLoop
    (by rw [truncatedCorrelation_sqLoop_self hN x]; exact one_pos)

/-- **Instance `N = 4`, the loop at the origin.** -/
theorem not_hasLatticeMassGap_signs_four :
    ∀ m : ℝ, ¬ HasLatticeMassGap (N := 4) signLaw 0 signChar m :=
  not_hasLatticeMassGap_signs (N := 4) (by norm_num)
    ((0 : Fin 4), (0 : Fin 4), (0 : Fin 4), (0 : Fin 4))

end SignWitness
end LatticeGauge

/-! ## Kernel certificates -/
#print axioms LatticeGauge.SignWitness.instMeasurableSpaceUnitsInt
#print axioms LatticeGauge.SignWitness.instDiscreteMeasurableSpaceUnitsInt
#print axioms LatticeGauge.SignWitness.instMeasurableMul₂UnitsInt
#print axioms LatticeGauge.SignWitness.instMeasurableInvUnitsInt
#print axioms LatticeGauge.SignWitness.instMeasurableNegUnitsInt
#print axioms LatticeGauge.SignWitness.signLaw
#print axioms LatticeGauge.SignWitness.instIsProbabilityMeasureSignLaw
#print axioms LatticeGauge.SignWitness.signChar
#print axioms LatticeGauge.SignWitness.signChar_neg
#print axioms LatticeGauge.SignWitness.signChar_mul_self
#print axioms LatticeGauge.SignWitness.abs_signChar_le
#print axioms LatticeGauge.SignWitness.measurable_signChar
#print axioms LatticeGauge.SignWitness.measurePreserving_neg_signLaw
#print axioms LatticeGauge.SignWitness.flip
#print axioms LatticeGauge.SignWitness.flip_flip
#print axioms LatticeGauge.SignWitness.measurable_flip
#print axioms LatticeGauge.SignWitness.flipEquiv
#print axioms LatticeGauge.SignWitness.measurePreserving_flip
#print axioms LatticeGauge.SignWitness.integral_flip
#print axioms LatticeGauge.SignWitness.integral_eq_zero_of_odd
#print axioms LatticeGauge.SignWitness.shift_dir1_ne
#print axioms LatticeGauge.SignWitness.wilsonLoop_sqLoop_flip
#print axioms LatticeGauge.SignWitness.gibbsWeight_zero
#print axioms LatticeGauge.SignWitness.gibbsExpectation_zero_eq
#print axioms LatticeGauge.SignWitness.gibbsExpectation_sqLoop_zero
#print axioms LatticeGauge.SignWitness.gibbsExpectation_sqLoop_sq
#print axioms LatticeGauge.SignWitness.truncatedCorrelation_sqLoop_self
#print axioms LatticeGauge.SignWitness.not_hasLatticeMassGap_signs
#print axioms LatticeGauge.SignWitness.not_hasLatticeMassGap_signs_four
