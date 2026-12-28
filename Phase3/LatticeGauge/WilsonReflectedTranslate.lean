/-
# Stone 69 (A, B) — Translation along the time axis and its transport across the mirror

Scientific architecture: GPT Astra / Can (tape 69-A, feasibility). Construction: Claude Code (constructor
instance), promoted from 69-A (2026-12-28). Human coordination: Jucelha Carvalho.
Base: commit 6b0fe0d833393aba69009f98ba1442b71952d77c (Version 68).

## The question

Let `Tn n f = Tf (n • e 0) f` be the observable `f` read `n` time steps later. Does the mean survive the
translation, and does the reflected form `B` of Stone 68 move the translation from one argument to the other?

## The statement

* **A.** `Tn 0 f = f`, `Tn m (Tn n f) = Tn (m + n) f`; `IsLocal (Tn n f) (shift n s) C` with `shift n s` the
  image of `s` under the shift of the base by `n • e 0`, whose heights are those of `s` plus `2n`
  (`z_sh`); hence `Pos s → Pos (shift n s)` and `(shift n s).card = s.card`. For `μ` with the Version 65
  local laws in the regime, `μ.map (T v) = μ` (`map_T_eq`, by `HasLocalLaw.map_T` and `HasLocalLaw.unique`;
  no standard Borel hypothesis), hence `∫ Tf v f dμ = ∫ f dμ` for measurable `f` (`integral_Tf`,
  `integral_Tn`).
* **B.** `T v (θ U) = θ (T (σ v) U)` and `Θ (Tf v g) = Tf (σ v) (Θ g)` (the reflection sends a translation
  by `v` to the translation by `σ v`; on the time axis `σ (n • e 0) = −(n • e 0)`). Therefore
  `B μ (Tn n f) g = B μ f (Tn n g)` for measurable `f`, `g` (`B_Tn_left`), and
  `B μ (Tn m f) (Tn n g) = B μ f (Tn (m + n) g)` (`B_Tn_Tn`).

## What is and is not claimed

For the two observables in the transport identity only measurability is required; the hypotheses are `Regime β χ` and `HasLocalLaw μm β χ μ` (for the invariance
of `μ`). No symmetry of `μm` or `χ` enters this file. The translation is an operation on observables; nothing
is said about operators on a quotient here.
-/
import LatticeGauge.WilsonSignPhotograph
import LatticeGauge.WilsonUnitaryReflection

open MeasureTheory Finset Filter Topology

namespace LatticeGauge.LocalLimit.Ext.W66.S69

open S67 S68

/-! ## A — the time step on links and supports -/

theorem e0_eq : (e 0 : ZSite) = (1, 0, 0, 0) := rfl

/-- The link shifted by `n` time steps. -/
def sh (n : ℕ) (l : ZLink) : ZLink := (l.1 + n • e 0, l.2)

/-- The support shifted by `n` time steps. -/
def shift (n : ℕ) (s : Finset ZLink) : Finset ZLink := s.image (sh n)

theorem sh_injective (n : ℕ) : Function.Injective (sh n) := by
  intro l l' h
  simp only [sh, Prod.mk.injEq] at h
  exact Prod.ext (add_right_cancel h.1) h.2

theorem card_shift (n : ℕ) (s : Finset ZLink) : (shift n s).card = s.card :=
  card_image_of_injective _ (sh_injective n)

theorem nsmul_e0 (n : ℕ) : (n • e 0 : ZSite) = ((n : ℤ), 0, 0, 0) := by
  rw [e0_eq]; ext <;> simp

theorem z_sh (n : ℕ) (l : ZLink) : z (sh n l) = z l + 2 * (n : ℤ) := by
  obtain ⟨⟨t, a, b, c⟩, d⟩ := l
  simp only [sh, z, nsmul_e0, Prod.mk_add_mk, add_zero]
  ring

/-- Every link of `s` has height at least `a`. -/
def LowZ (a : ℤ) (s : Finset ZLink) : Prop := ∀ l ∈ s, a ≤ z l

theorem lowZ_shift {a : ℤ} {s : Finset ZLink} (hs : LowZ a s) (n : ℕ) :
    LowZ (a + 2 * (n : ℤ)) (shift n s) := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := mem_image.mp hl
  rw [z_sh]; linarith [hs l' hl']

theorem pos_lowZ {s : Finset ZLink} (hs : Pos s) : LowZ 0 s := hs

theorem lowZ_shift_of_pos {s : Finset ZLink} (hs : Pos s) (n : ℕ) : LowZ (2 * (n : ℤ)) (shift n s) := by
  have := lowZ_shift (pos_lowZ hs) n; simpa using this

theorem pos_shift {s : Finset ZLink} (hs : Pos s) (n : ℕ) : Pos (shift n s) := fun l hl => by
  have := lowZ_shift_of_pos hs n l hl; omega

/-! ## A — the time step on observables -/

variable {G : Type*}

/-- The observable read `n` time steps later: `Tn n f = Tf (n • e 0) f`. -/
def Tn (n : ℕ) (f : Ω G → ℝ) : Ω G → ℝ := Tf (n • e 0) f

theorem Tn_apply (n : ℕ) (f : Ω G → ℝ) (U : Ω G) : Tn n f U = f (T (n • e 0) U) := rfl

theorem Tn_zero (f : Ω G → ℝ) : Tn 0 f = f := by
  unfold Tn; rw [zero_nsmul, Tf_zero]

theorem Tn_Tn (m n : ℕ) (f : Ω G → ℝ) : Tn m (Tn n f) = Tn (m + n) f := by
  unfold Tn; rw [Tf_Tf, add_nsmul, add_comm (m • e 0)]

theorem Tn_add (n : ℕ) (f g : Ω G → ℝ) : Tn n (fun U => f U + g U) = fun U => Tn n f U + Tn n g U := rfl
theorem Tn_smul (n : ℕ) (f : Ω G → ℝ) (a : ℝ) : Tn n (fun U => a * f U) = fun U => a * Tn n f U := rfl
theorem Tn_sub (n : ℕ) (f g : Ω G → ℝ) : Tn n (fun U => f U - g U) = fun U => Tn n f U - Tn n g U := rfl
theorem Tn_const (n : ℕ) (c : ℝ) : Tn n (fun _ : Ω G => c) = fun _ => c := rfl

theorem T_neg_T (v : ZSite) (W : Ω G) : T (-v) (T v W) = W := by
  rw [T_T, neg_add_cancel, T_zero]

section Measurable
variable [MeasurableSpace G]

theorem isLocal_Tn [Group G] [MeasurableMul₂ G] [MeasurableInv G] {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) (n : ℕ) : IsLocal (Tn n f) (shift n s) C :=
  hf.Tf (n • e 0)

theorem measurable_Tn {f : Ω G → ℝ} (hf : Measurable f) (n : ℕ) : Measurable (Tn n f) :=
  hf.comp (measurable_T _)

end Measurable

/-! ## A — invariance of the measure and of the mean -/

section Measure
variable [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-- A measure with the Version 65 local laws is invariant under every translation (by uniqueness of the
extension; no standard Borel hypothesis). -/
theorem map_T_eq (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ) (v : ZSite) :
    μ.map (T v) = μ :=
  HasLocalLaw.unique μm hR (HasLocalLaw.map_T μm hμ v) hμ

theorem integral_Tf (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {f : Ω G → ℝ} (hf : Measurable f) (v : ZSite) :
    ∫ U, Tf v f U ∂μ = ∫ U, f U ∂μ := by
  have h : ∫ U, f (T v U) ∂μ = ∫ x, f x ∂(μ.map (T v)) :=
    (integral_map (measurable_T v).aemeasurable hf.aestronglyMeasurable).symm
  rw [show (fun U => Tf v f U) = fun U => f (T v U) from rfl, h, map_T_eq μm hR hμ]

theorem integral_Tn (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {f : Ω G → ℝ} (hf : Measurable f) (n : ℕ) :
    ∫ U, Tn n f U ∂μ = ∫ U, f U ∂μ :=
  integral_Tf μm hR hμ hf _

end Measure

/-! ## B — transport of the translation across the mirror -/

theorem σ_add (x y : ZSite) : σ (x + y) = σ x + σ y := by
  obtain ⟨t, a, b, c⟩ := x; obtain ⟨t', a', b', c'⟩ := y
  ext <;> simp [σ]
  ring

theorem σ_nsmul_e0 (n : ℕ) : σ (n • e 0) = -(n • e 0) := by
  rw [nsmul_e0]; ext <;> simp [σ]

section Group
variable [Group G]

theorem T_θ (v : ZSite) (U : Ω G) : T v (θ U) = θ (T (σ v) U) := by
  funext ℓ
  obtain ⟨x, d⟩ := ℓ
  by_cases hd : d = 0
  · subst hd
    show θ U (x + v, 0) = θ (T (σ v) U) (x, 0)
    rw [θ_mk_time, θ_mk_time]
    show (U (σ (x + v) - e 0, 0))⁻¹ = (U (σ x - e 0 + σ v, 0))⁻¹
    rw [σ_add, add_sub_right_comm]
  · show θ U (x + v, d) = θ (T (σ v) U) (x, d)
    rw [θ_mk_space U _ hd, θ_mk_space _ _ hd]
    show U (σ (x + v), d) = U (σ x + σ v, d)
    rw [σ_add]

theorem Θ_Tf (v : ZSite) (g : Ω G → ℝ) : Θ (Tf v g) = Tf (σ v) (Θ g) := by
  funext U; show g (T v (θ U)) = g (θ (T (σ v) U)); rw [T_θ]

theorem Θ_Tn (n : ℕ) (g : Ω G → ℝ) : Θ (Tn n g) = Tf (-(n • e 0)) (Θ g) := by
  unfold Tn; rw [Θ_Tf, σ_nsmul_e0]

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-- **B.** The translation moves across the reflected form: `B (Tn n f) g = B f (Tn n g)`. -/
theorem B_Tn_left (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {f g : Ω G → ℝ} (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    B μ (Tn n f) g = B μ f (Tn n g) := by
  have h1 : (fun W => Tn n f W * Θ g W) =
      Tf (n • e 0) (fun W => f W * Tf (-(n • e 0)) (Θ g) W) := by
    funext W
    show f (T (n • e 0) W) * g (θ W) = f (T (n • e 0) W) * g (θ (T (-(n • e 0)) (T (n • e 0) W)))
    rw [T_neg_T]
  have hmeas : Measurable (fun W => f W * Tf (-(n • e 0)) (Θ g) W) :=
    hf.mul ((hg.comp measurable_θ).comp (measurable_T _))
  unfold B
  rw [h1, integral_Tf μm hR hμ hmeas, Θ_Tn]

theorem B_Tn_right (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {f g : Ω G → ℝ} (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    B μ f (Tn n g) = B μ (Tn n f) g :=
  (B_Tn_left μm hR hμ hf hg n).symm

theorem B_Tn_Tn (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {f g : Ω G → ℝ} (hf : Measurable f) (hg : Measurable g) (m n : ℕ) :
    B μ (Tn m f) (Tn n g) = B μ f (Tn (m + n) g) := by
  rw [B_Tn_left μm hR hμ hf (measurable_Tn hg n) m, Tn_Tn]

end Group

end LatticeGauge.LocalLimit.Ext.W66.S69

#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.e0_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.sh
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.shift
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.sh_injective
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.card_shift
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.nsmul_e0
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.z_sh
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.LowZ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.lowZ_shift
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.pos_lowZ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.lowZ_shift_of_pos
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.pos_shift
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Tn
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Tn_apply
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Tn_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Tn_Tn
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Tn_add
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Tn_smul
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Tn_sub
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Tn_const
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.T_neg_T
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.isLocal_Tn
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.measurable_Tn
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.map_T_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.integral_Tf
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.integral_Tn
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.σ_add
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.σ_nsmul_e0
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.T_θ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Θ_Tf
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Θ_Tn
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.B_Tn_left
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.B_Tn_right
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.B_Tn_Tn
