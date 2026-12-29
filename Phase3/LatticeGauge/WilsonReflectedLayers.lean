/-
# Stone 69 (C) — Heights across the layers, separation of the shifted support from its mirror image, and the
geometric bound on the reflected form of a centred translated observable

Scientific architecture: GPT Astra / Can (tape 69-A, feasibility). Construction: Claude Code (constructor
instance), promoted from 69-A (2026-12-28). Human coordination: Jucelha Carvalho.
Base: commit 6b0fe0d833393aba69009f98ba1442b71952d77c (Version 68).

## The statement

* **C1.** A link of `N i` (the other links sharing an admissible face with `i`) has height within `2` of `z i`
  (`z_mem_N`, from `z_faceLinks_bounds` applied twice). Hence `grow` lowers the minimal height by at most `2`
  and `inside r s` by at most `2 (r − 1)` for `r ≥ 1` (`lowZ_grow`, `lowZ_inside`; `inside 0 s = ∅`).
* **C2.** For `Pos s`, the shifted support `shift n s` has heights `≥ 2n`, its reflection heights `≤ −2n`, so
  `(shift n s).image ρ` is disjoint from `inside (2 n) (shift n s)` (`sep_shift`): the separation hypothesis
  of `cov_two_sided` holds with `r = 2 n`.
* **C3.** For `μ` with the local laws in the regime, the three symmetries, `Pos s`, `IsLocal f s C` and
  `∫ f dμ = 0`: `0 ≤ B μ (Tn n f) (Tn n f) ≤ 2 C² |s| ((q β)²)^n` (`Q_Tn_le`), by `cov_two_sided`,
  `cov_eq_B_centred`, the invariance of the mean and `card_shift`.

## What is and is not claimed

The bound of C3 carries the prefactor `2 C² |s|`; its removal is proved in block D. The depth `2n` is a
sufficient choice; no general optimality claim is made.
-/
import LatticeGauge.WilsonReflectedTranslate

open MeasureTheory Finset

namespace LatticeGauge.LocalLimit.Ext.W66.S69

open S67 S68

/-! ## C1 — heights across one layer -/

theorem z_mem_N {i l : ZLink} (hl : l ∈ N i) : z i - 2 ≤ z l ∧ z l ≤ z i + 2 := by
  obtain ⟨-, hstar⟩ := mem_N_iff.mp hl
  simp only [star, mem_biUnion] at hstar
  obtain ⟨p, hp, hlp⟩ := hstar
  obtain ⟨hadm, hip⟩ := mem_incident.mp hp
  have h1 := z_faceLinks_bounds hadm hlp
  have h2 := z_faceLinks_bounds hadm hip
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem lowZ_grow {a : ℤ} {s : Finset ZLink} (hs : LowZ a s) : LowZ (a - 2) (grow s) := by
  intro l hl
  simp only [grow, mem_union, mem_biUnion] at hl
  rcases hl with h | ⟨i, hi, hli⟩
  · linarith [hs l h]
  · linarith [hs i hi, (z_mem_N hli).1]

theorem lowZ_inside : ∀ (r : ℕ) (a : ℤ) (s : Finset ZLink), LowZ a s →
    LowZ (a - 2 * (r : ℤ) + 2) (inside r s)
  | 0, _, _, _ => fun l hl => absurd hl (by rw [inside_zero]; exact not_mem_empty l)
  | r + 1, a, s, hs => fun l hl => by
      rw [inside_succ] at hl
      rcases mem_union.mp hl with h | h
      · have := hs l h; push_cast; linarith
      · have := lowZ_inside r (a - 2) (grow s) (lowZ_grow hs) l h
        push_cast at this ⊢; linarith

/-! ## C2 — separation of the shifted support from its mirror image -/

theorem sep_shift {s : Finset ZLink} (hs : Pos s) (n : ℕ) :
    ∀ l ∈ (shift n s).image S68.ρ, l ∉ inside (2 * n) (shift n s) := by
  intro l hl hin
  obtain ⟨l', hl', rfl⟩ := mem_image.mp hl
  have h1 : (2 * (n : ℤ)) ≤ z l' := lowZ_shift_of_pos hs n l' hl'
  have h2 := lowZ_inside (2 * n) (2 * (n : ℤ)) (shift n s) (lowZ_shift_of_pos hs n) (S68.ρ l') hin
  rw [z_ρ] at h2
  push_cast at h2
  linarith

/-! ## C3 — the geometric bound with its prefactor -/

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

theorem Q_Tn_le [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C)
    (hm : ∫ V, f V ∂μ = 0) (n : ℕ) :
    0 ≤ B μ (Tn n f) (Tn n f) ∧
      B μ (Tn n f) (Tn n f) ≤ 2 * C ^ 2 * (s.card : ℝ) * (S67.q β ^ 2) ^ n := by
  have hloc := isLocal_Tn hf n
  have hpos := pos_shift hs n
  have hcov := cov_two_sided μm hR hμ hc hi hpos hloc (sep_shift hs n)
  have hmU : ∫ V, Tn n f V ∂μ = 0 := by rw [integral_Tn μm hR hμ hf.measurable, hm]
  have hQ : Cov μ (Tn n f) = B μ (Tn n f) (Tn n f) := by
    rw [cov_eq_B_centred μm hR hμ hc hi hpos hloc, hmU]
    simp only [sub_zero]
  rw [← hQ]
  refine ⟨hcov.1, hcov.2.trans ?_⟩
  rw [card_shift, ← pow_mul]

end LatticeGauge.LocalLimit.Ext.W66.S69

#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.z_mem_N
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.lowZ_grow
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.lowZ_inside
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.sep_shift
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Q_Tn_le
