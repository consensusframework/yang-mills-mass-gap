/-
# Stone 68 (II) — Changing side without changing the law of the draw

Scientific architecture: GPT Astra / Can (tape 68-A, feasibility; tape 68-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W68_Transport.lean`
(gate 68-A, 2026-12-22). Human coordination: Jucelha Carvalho. Base: commit cd862831c98d5bbab8413d2bd6f0c389a2825700
(Version 67).

## The question

Does the joint Wilson replacement of a finite block of links (Stone 66) commute with the reflection of Stone 68 (I)?

## The statement

* **B1.** `J b g` inverts the `i`-th drawn value exactly when the link `b i` is temporal; it is an involution,
  measurable, and `θ (updF (ρ ∘ b) U g) = updF b (θ U) (J b g)` for every injective block `b`, every exterior
  `U` and every draw `g` (`θ_updF`), without any implicit random sample.
* **B2.** When the single-link law `μm` is inversion-invariant, `J b` preserves the product law `piLaw μm ι`
  (`measurePreserving_J`, through `measurePreserving_pi` and `Measure.measurePreserving_inv`), as a measurable
  equivalence `Jequiv b`; this holds for an empty index type as well. Integrals against the product law are
  invariant (`integral_J`).
* **B3–B6.** `P (ρ ∘ b) (Θ f) U = P b f (θ U)` (`P_reflect`); the block energy and Wilson weight of the
  reflected block are those of the block at the reflected configuration (`HΛ_reflect`, `bΛ_reflect`,
  `bΛ_reflect_fun`, from Stone 68 (I) under the two character hypotheses); the normaliser transports
  (`ZΛ_reflect`) and then the numerator, so that **`KΛ μm β χ (ρ ∘ b) (Θ f) U = KΛ μm β χ b f (θ U)`** for every
  `f` and every `U` (`KΛ_reflect`, `KΛ_θ`, `KΛ_reflect_fun`).

## What is and is not claimed

The identity of the kernels is an identity of the two Bochner integrals and of the two normalisers; it needs
`[μm.IsInvInvariant]`, `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, and nothing about `β` or about a measure on
`Ω G`. No global reflection symmetry of any infinite-volume law is assumed. `J b` adapts the prototype
`C1_Reflexao.turn/mpTurn/integralTurn` of the feasibility tape (an abstract prototype on an abstract product,
adapted by the constructor to the real `updF`; not compiled by the coordination).
-/
import LatticeGauge.WilsonReflectionGeometry

open MeasureTheory Finset

namespace LatticeGauge.LocalLimit.Ext.W66.S68

variable {G : Type*} [Group G]
variable {ι : Type*} [Fintype ι]

/-- `J b g`: invert the `i`-th draw exactly when `b i` is temporal. -/
def J (b : ι → ZLink) (g : ι → G) : ι → G := fun i => if (b i).2 = 0 then (g i)⁻¹ else g i

omit [Fintype ι] in
theorem J_apply_time (b : ι → ZLink) (g : ι → G) {i : ι} (h : (b i).2 = 0) : J b g i = (g i)⁻¹ := by
  simp [J, h]
omit [Fintype ι] in
theorem J_apply_space (b : ι → ZLink) (g : ι → G) {i : ι} (h : (b i).2 ≠ 0) : J b g i = g i := by
  simp [J, h]

omit [Fintype ι] in
theorem J_J (b : ι → ZLink) (g : ι → G) : J b (J b g) = g := by
  funext i
  by_cases h : (b i).2 = 0
  · rw [J_apply_time _ _ h, J_apply_time _ _ h, inv_inv]
  · rw [J_apply_space _ _ h, J_apply_space _ _ h]

/-- **B1.** Replacing the reflected block by `g` and reflecting is replacing the block by `J b g` in the
reflected configuration. -/
theorem θ_updF {b : ι → ZLink} (hb : Function.Injective b) (U : Ω G) (g : ι → G) :
    θ (updF (ρ ∘ b) U g) = updF b (θ U) (J b g) := by
  have hb' : Function.Injective (ρ ∘ b) := ρ_injective.comp hb
  funext ℓ
  by_cases hℓ : ∃ i, b i = ℓ
  · obtain ⟨i, rfl⟩ := hℓ
    rw [updF_apply_of_injective hb]
    have hg : updF (ρ ∘ b) U g (ρ (b i)) = g i := updF_apply_of_injective hb' U g i
    by_cases hd : (b i).2 = 0
    · rw [θ_apply_time _ hd, hg, J_apply_time _ _ hd]
    · rw [θ_apply_space _ hd, hg, J_apply_space _ _ hd]
  · have hnot : ℓ ∉ Set.range b := fun ⟨i, hi⟩ => hℓ ⟨i, hi⟩
    have hnot' : ρ ℓ ∉ Set.range (ρ ∘ b) := fun ⟨i, hi⟩ => hℓ ⟨i, ρ_injective hi⟩
    rw [updF_apply_of_not_mem _ _ hnot]
    have hU : updF (ρ ∘ b) U g (ρ ℓ) = U (ρ ℓ) := updF_apply_of_not_mem _ _ hnot'
    by_cases hd : ℓ.2 = 0
    · rw [θ_apply_time _ hd, θ_apply_time _ hd, hU]
    · rw [θ_apply_space _ hd, θ_apply_space _ hd, hU]

/-- **B4.** The block energy of the reflected block is the energy of the block at the reflected configuration. -/
theorem HΛ_reflect {χ : G → ℝ} (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (b : ι → ZLink) (U : Ω G) :
    HΛ χ (ρ ∘ b) U = HΛ χ b (θ U) := (HΛ_θ hc hi b U).symm

theorem bΛ_reflect {β : ℝ} {χ : G → ℝ} (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (b : ι → ZLink) (U : Ω G) :
    bΛ β χ (ρ ∘ b) U = bΛ β χ b (θ U) := (bΛ_θ hc hi b U).symm

/-- The Wilson weight of the reflected block is the reflection of the weight of the block. -/
theorem bΛ_reflect_fun {β : ℝ} {χ : G → ℝ} (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (b : ι → ZLink) :
    bΛ β χ (ρ ∘ b) = Θ (bΛ β χ b) := by
  funext U; exact bΛ_reflect hc hi b U

section Measure
variable [MeasurableSpace G] [MeasurableInv G]

omit [Fintype ι] in
theorem measurable_J (b : ι → ZLink) : Measurable (J (G := G) b) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : (b i).2 = 0
  · simp only [J, if_pos h]; exact (measurable_pi_apply i).inv
  · simp only [J, if_neg h]; exact measurable_pi_apply i

/-- `J b` as a measurable equivalence (an involution). -/
def Jequiv (b : ι → ZLink) : (ι → G) ≃ᵐ (ι → G) where
  toFun := J b
  invFun := J b
  left_inv := J_J b
  right_inv := J_J b
  measurable_toFun := measurable_J b
  measurable_invFun := measurable_J b

omit [Fintype ι] in
theorem Jequiv_apply (b : ι → ZLink) (g : ι → G) : Jequiv b g = J b g := rfl

variable (μm : Measure G) [SigmaFinite μm]

/-- **B2.** `J b` preserves the product law when the single-link law is inversion-invariant. -/
theorem measurePreserving_J [μm.IsInvInvariant] (b : ι → ZLink) :
    MeasurePreserving (J (G := G) b) (piLaw μm ι) (piLaw μm ι) := by
  unfold piLaw
  have h : ∀ i : ι, MeasurePreserving (fun x : G => if (b i).2 = 0 then x⁻¹ else x) μm μm := fun i => by
    by_cases hd : (b i).2 = 0
    · simp only [if_pos hd]; exact Measure.measurePreserving_inv μm
    · simp only [if_neg hd]; exact MeasurePreserving.id μm
  have := measurePreserving_pi (fun _ : ι => μm) (fun _ : ι => μm) h
  convert this using 1

/-- Integrals against the product law are invariant under `J b`. -/
theorem integral_J [μm.IsInvInvariant] (b : ι → ZLink) (φ : (ι → G) → ℝ) :
    ∫ g, φ (J b g) ∂(piLaw μm ι) = ∫ g, φ g ∂(piLaw μm ι) :=
  (measurePreserving_J μm b).integral_comp' (f := Jequiv b) φ

/-- **B3 (base replacement).** `P (ρ ∘ b) (Θ f) U = P b f (θ U)`. -/
theorem P_reflect [μm.IsInvInvariant] {b : ι → ZLink} (hb : Function.Injective b) (f : Ω G → ℝ) (U : Ω G) :
    P μm (ρ ∘ b) (Θ f) U = P μm b f (θ U) := by
  unfold P
  rw [← integral_J μm b (fun g => f (updF b (θ U) g))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show f (θ (updF (ρ ∘ b) U g)) = f (updF b (θ U) (J b g))
  rw [θ_updF hb]

variable {β : ℝ} {χ : G → ℝ}

/-- **B5 (normaliser).** `ZΛ (ρ ∘ b) U = ZΛ b (θ U)`. -/
theorem ZΛ_reflect [μm.IsInvInvariant] (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) {b : ι → ZLink}
    (hb : Function.Injective b) (U : Ω G) : ZΛ μm β χ (ρ ∘ b) U = ZΛ μm β χ b (θ U) := by
  rw [ZΛ_def, ZΛ_def, bΛ_reflect_fun hc hi, P_reflect μm hb]

/-- **B6 (the kernel).** `KΛ (ρ ∘ b) (Θ f) U = KΛ b f (θ U)`, for every `f` and every `U`. -/
theorem KΛ_reflect [μm.IsInvInvariant] (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) {b : ι → ZLink}
    (hb : Function.Injective b) (f : Ω G → ℝ) (U : Ω G) :
    KΛ μm β χ (ρ ∘ b) (Θ f) U = KΛ μm β χ b f (θ U) := by
  have hnum : P μm (ρ ∘ b) (fun V => bΛ β χ (ρ ∘ b) V * Θ f V) U = P μm b (fun V => bΛ β χ b V * f V) (θ U) := by
    have e : (fun V => bΛ β χ (ρ ∘ b) V * Θ f V) = Θ (fun V => bΛ β χ b V * f V) := by
      funext V; simp only [Θ]; rw [bΛ_reflect hc hi]
    rw [e]; exact P_reflect μm hb _ U
  unfold KΛ
  rw [hnum, ZΛ_reflect μm hc hi hb]

/-- The same identity read from the block side: `KΛ b f (θ U) = KΛ (ρ ∘ b) (Θ f) U`. -/
theorem KΛ_θ [μm.IsInvInvariant] (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) {b : ι → ZLink}
    (hb : Function.Injective b) (f : Ω G → ℝ) (U : Ω G) :
    KΛ μm β χ b f (θ U) = KΛ μm β χ (ρ ∘ b) (Θ f) U := (KΛ_reflect μm hc hi hb f U).symm

/-- As functions: `KΛ (ρ ∘ b) (Θ f) = Θ (KΛ b f)`. -/
theorem KΛ_reflect_fun [μm.IsInvInvariant] (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) {b : ι → ZLink}
    (hb : Function.Injective b) (f : Ω G → ℝ) :
    KΛ μm β χ (ρ ∘ b) (Θ f) = Θ (KΛ μm β χ b f) := by
  funext U; exact KΛ_reflect μm hc hi hb f U

end Measure

end LatticeGauge.LocalLimit.Ext.W66.S68

/-! ## Certificates -/

#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.J
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.J_apply_time
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.J_apply_space
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.J_J
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.θ_updF
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.HΛ_reflect
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.bΛ_reflect
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.bΛ_reflect_fun
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.measurable_J
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Jequiv
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Jequiv_apply
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.measurePreserving_J
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.integral_J
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.P_reflect
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ZΛ_reflect
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.KΛ_reflect
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.KΛ_θ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.KΛ_reflect_fun
