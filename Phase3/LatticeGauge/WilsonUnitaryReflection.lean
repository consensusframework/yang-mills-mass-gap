/-
# Stone 68 (VIII) — The unitary group `U(n)`: the three symmetries and the Version 65 law

Scientific architecture: GPT Astra / Can (tape 68-A, feasibility; tape 68-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W68_Unitary.lean`
(gate 68-A, 2026-12-22). Human coordination: Jucelha Carvalho. Base: commit cd862831c98d5bbab8413d2bd6f0c389a2825700
(Version 67).

## The question

Do the hypotheses of Stones 68 (II)–(VI) hold for the unitary group `U(n)` with the Haar probability and the
normalised real trace, and is the Version 65 law available there?

## The statement

* **`uChar_inv`**: `uChar n g⁻¹ = uChar n g` (`Re tr g⁻¹ = Re tr g* = Re (conj (tr g))`); `uChar_classFunction`
  is `uChar_isClassFunction` of the base; `haarU_isInvInvariant` records that the inversion invariance of
  `haarU n` is an instance of the base (Stone 15). `regime_uChar`: `Regime β (uChar n)` for `0 ≤ β ≤ 1/40000`.
* The measurable group structure (`MeasurableMul₂`, `MeasurableInv`) and `SigmaFinite (haarU n)` are derived
  from the topology and the probability instances of the base. `instPolishSpaceMatrix` and `instPolishSpaceUG`
  (scoped instances): the matrix space is Polish and `U(n)` is a closed (compact) subset, hence Polish, hence a
  standard Borel space; this is what the standard-Borel route of Version 65 needs.
* `μU n hβ hs = muInf (haarU n) (regime_uChar n hβ hs)` has the local law (`μU_hasLocalLaw`). Instances of the
  general theorems: `unitary_B_symm`, `unitary_B_self_nonneg`, `unitary_integral_Θ` (Stone 68 (IV)),
  `unitary_sInf_riskSet`, `unitary_gain_eq_cov` (V), `unitary_B_sq_le`, `unitary_cov_two_sided` (VI).

## What is and is not claimed

`U(n)` is not `SU(n)`. Neither `uChar` nor `uChar_inv` takes `[NeZero n]`; the results below use it for
the Haar law and the character bounds. The concrete law `μU` is the chosen instance of the existence theorem of Version 65; it is not an extra
hypothesis of the general theorems, which take any `μ` with `HasLocalLaw`. Nothing is claimed about `β` outside
the regime, nor about the continuum, the spectrum or the uniqueness beyond Stone 67 (V).
-/
import LatticeGauge.WilsonReflectionZero
import LatticeGauge.HaarUnitary

open MeasureTheory

namespace LatticeGauge.LocalLimit.Ext.W66.S68.Unitary

open S67

variable (n : ℕ) [NeZero n]

/-! ## The three symmetries -/

omit [NeZero n] in
/-- **Inversion invariance of the character:** `Re tr (g⁻¹) = Re tr (g*) = Re (conj (tr g)) = Re tr g`. -/
theorem uChar_inv (g : UG n) : uChar n g⁻¹ = uChar n g := by
  unfold uChar
  congr 1
  have h : ((g⁻¹ : UG n) : Matrix (Fin n) (Fin n) ℂ) = Star.star (g : Matrix (Fin n) (Fin n) ℂ) := rfl
  rw [h, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem uChar_classFunction : IsClassFunction (uChar n) := uChar_isClassFunction n

/-- Available as an instance of the base (Stone 15): `haarU n` is inversion-invariant. -/
theorem haarU_isInvInvariant : (haarU n).IsInvInvariant := inferInstance

/-- The regime for the normalised real trace: measurable, bounded by one, `β` small. -/
theorem regime_uChar {β : ℝ} (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) : Regime β (uChar n) :=
  ⟨hβ, measurable_uChar n, abs_uChar_le_one n, hs⟩

/-! ## Instances needed by the chain: measurable group structure and the standard Borel route

The measurable multiplication and inversion of `UG n` and the σ-finiteness of `haarU n` are derived by instance
search from the topological and probability instances of the base; the two scoped instances below supply the
Polish structure, from which the standard Borel structure follows by instance search. -/

scoped instance instPolishSpaceMatrix : PolishSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (PolishSpace (Fin n → Fin n → ℂ))

/-- `U(n)` is a closed (indeed compact) subset of the matrix space, hence Polish. -/
scoped instance instPolishSpaceUG : PolishSpace (UG n) := by
  have hc : IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace (UG n)))
  exact hc.isClosed.polishSpace

/-! ## The Version 65 measure for `U(n)` and the instances of D and E -/

/-- The infinite-volume law of Version 65 for `U(n)`, Haar, normalised real trace, `β` in the regime. -/
noncomputable def μU {β : ℝ} (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) : Measure (Ω (UG n)) :=
  muInf (haarU n) (regime_uChar n hβ hs)

theorem μU_hasLocalLaw {β : ℝ} (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) :
    HasLocalLaw (haarU n) β (uChar n) (μU n hβ hs) := hasLocalLaw_muInf _ _

/-- **D for `U(n)`:** symmetry and semidefinite positivity of the reflected form. -/
theorem unitary_B_symm {β : ℝ} (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {s : Finset ZLink} (hsP : Pos s) {C : ℝ}
    {f : Ω (UG n) → ℝ} (hf : IsLocal f s C) {t : Finset ZLink} (ht : Pos t) {D : ℝ} {g : Ω (UG n) → ℝ}
    (hg : IsLocal g t D) : B (μU n hβ hs) f g = B (μU n hβ hs) g f :=
  B_symm (haarU n) (regime_uChar n hβ hs) (μU_hasLocalLaw n hβ hs) (uChar_classFunction n) (uChar_inv n) hsP hf ht hg

theorem unitary_B_self_nonneg {β : ℝ} (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {s : Finset ZLink} (hsP : Pos s) {C : ℝ}
    {f : Ω (UG n) → ℝ} (hf : IsLocal f s C) : 0 ≤ B (μU n hβ hs) f f :=
  B_self_nonneg (haarU n) (regime_uChar n hβ hs) (μU_hasLocalLaw n hβ hs) (uChar_classFunction n) (uChar_inv n) hsP hf

theorem unitary_integral_Θ {β : ℝ} (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {s : Finset ZLink} (hsP : Pos s) {C : ℝ}
    {f : Ω (UG n) → ℝ} (hf : IsLocal f s C) : ∫ U, Θ f U ∂(μU n hβ hs) = ∫ U, f U ∂(μU n hβ hs) :=
  integral_Θ_eq (haarU n) (regime_uChar n hβ hs) (μU_hasLocalLaw n hβ hs) (uChar_classFunction n) (uChar_inv n) hsP hf

/-- **E for `U(n)`:** the infimum of the plane risks and the gain identity. -/
theorem unitary_sInf_riskSet {β : ℝ} (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {s : Finset ZLink} (hsP : Pos s) {C : ℝ}
    {f : Ω (UG n) → ℝ} (hf : IsLocal f s C) : sInf (riskSet (μU n hβ hs) f) = L (μU n hβ hs) f :=
  sInf_riskSet (haarU n) (regime_uChar n hβ hs) (μU_hasLocalLaw n hβ hs) (uChar_classFunction n) (uChar_inv n) hsP hf

theorem unitary_gain_eq_cov {β : ℝ} (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {s : Finset ZLink} (hsP : Pos s) {C : ℝ}
    {f : Ω (UG n) → ℝ} (hf : IsLocal f s C) :
    (∫ U, (f U - ∫ V, f V ∂(μU n hβ hs)) ^ 2 ∂(μU n hβ hs)) - sInf (riskSet (μU n hβ hs) f) = Cov (μU n hβ hs) f :=
  (cov_eq_gain (haarU n) (regime_uChar n hβ hs) (μU_hasLocalLaw n hβ hs) (uChar_classFunction n) (uChar_inv n)
    hsP hf).symm

/-- **F for `U(n)`:** Cauchy–Schwarz and the two-sided covariance bound. -/
theorem unitary_B_sq_le {β : ℝ} (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {s : Finset ZLink} (hsP : Pos s) {C : ℝ}
    {f : Ω (UG n) → ℝ} (hf : IsLocal f s C) {t : Finset ZLink} (ht : Pos t) {D : ℝ} {g : Ω (UG n) → ℝ}
    (hg : IsLocal g t D) : B (μU n hβ hs) f g ^ 2 ≤ B (μU n hβ hs) f f * B (μU n hβ hs) g g :=
  B_sq_le (haarU n) (regime_uChar n hβ hs) (μU_hasLocalLaw n hβ hs) (uChar_classFunction n) (uChar_inv n) hsP hf ht hg

theorem unitary_cov_two_sided {β : ℝ} (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {r : ℕ} {s : Finset ZLink} (hsP : Pos s)
    {C : ℝ} {f : Ω (UG n) → ℝ} (hf : IsLocal f s C) (hsep : ∀ l ∈ s.image ρ, l ∉ inside r s) :
    0 ≤ Cov (μU n hβ hs) f ∧ Cov (μU n hβ hs) f ≤ 2 * C ^ 2 * (s.card : ℝ) * S67.q β ^ r :=
  cov_two_sided (haarU n) (regime_uChar n hβ hs) (μU_hasLocalLaw n hβ hs) (uChar_classFunction n) (uChar_inv n)
    hsP hf hsep

end LatticeGauge.LocalLimit.Ext.W66.S68.Unitary

/-! ## Certificates -/

#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.uChar_inv
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.uChar_classFunction
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.haarU_isInvInvariant
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.regime_uChar
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.instPolishSpaceMatrix
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.instPolishSpaceUG
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.μU
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.μU_hasLocalLaw
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.unitary_B_symm
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.unitary_B_self_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.unitary_integral_Θ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.unitary_sInf_riskSet
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.unitary_gain_eq_cov
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.unitary_B_sq_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.unitary_cov_two_sided
