/-
# Stone 65 (III) — Paying for an infinite cover: compact codes, outer regularity and the covering inequality

Scientific architecture: GPT Astra / Can (tape 65-A, feasibility; tape 65-L, construction; the prototype
`C1_Cantor.lean` of the coordination for the code and the enlargement step).
Construction: Claude Fable 5.1 (Claude Code), promoted from the feasibility file `S65_Cover.lean`
(gate 65-A, 2026-12-17). Base: commit 465911cca8bee600cb3a301a08a70068d2f22e0a (Version 64).

## The question

Why does a countable cover of `Ω G` by local events cost at least `1`, when the covering events may read ever larger
windows and no limit measure is available yet?

## The statement

* `Bits := ℕ → Bool` (compact metrizable). **`Code G`**: `b : G → Bits`, `r : Bits → G` measurable with
  `∀ g, r (b g) = g` (`b ∘ r = id` is not required). Coordinatewise maps `encW`, `decW`, `encAll`, `decAll`;
  `decW_encW`, `encW_preimage_decW_preimage`.
* `ρ μm hR c s := (ν μm hR s).map (encW c s)` (finite); `ρ_decW_preimage : ρ s (decW ⁻¹' base s A) = w A`.
* **`cover_of_code`**: with a code, `Cover μm β χ` holds. Route: choose windows and bases for the covering events;
  take costs `δₙ` of total less than `1 − W`; enlarge each decoded base to an open set of the window's code space with
  `ρ (O n) < w (A n) + δ n` (outer regularity of a finite measure on a metrizable space); the open cylinders cover the
  compact product `ZLink → Bits` because `r` is total; a finite subcover pulled back through `b` is a finite cover of
  `Ω G` by local events of total weight below `1`, contradicting the finite subadditivity of Stone 65 (II).
* `isProjectiveLimit_lam_of_code`. **`exists_code`**: a nonempty standard Borel space has a code (Mathlib's countable
  separation and `Function.extend`); **`cover_of_standardBorel`**: for `[StandardBorelSpace G]`, `Cover` holds.

## What is and is not claimed

Neither `G` nor the image of `b` is assumed compact; no independence between links is used; the existence of the
projective limit is not assumed while paying for the cover. Without a code and without a standard Borel instance only
the criterion of Stone 65 (II) remains; no impossibility is claimed in that case. No Gibbs or DLR property, no
uniqueness of a state, no spectral gap, no continuum limit.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import LatticeGauge.LocalMeasureExtension

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatticeGauge
namespace LocalLimit
namespace Ext

/-- The compact metrizable code space. -/
abbrev Bits := ℕ → Bool

/-- An explicit measurable code of `G` by binary sequences with a measurable left inverse.
`b ∘ r = id` is not required. -/
structure Code (G : Type*) [MeasurableSpace G] where
  b : G → Bits
  r : Bits → G
  mb : Measurable b
  mr : Measurable r
  left : ∀ g, r (b g) = g

section CodeMaps
variable {G : Type*} [MeasurableSpace G] (c : Code G)

/-- Encoding a window configuration coordinate by coordinate. -/
def encW (s : Finset ZLink) (x : Win G s) : Win Bits s := fun i => c.b (x i)

/-- Decoding a window of codes coordinate by coordinate. -/
def decW (s : Finset ZLink) (y : Win Bits s) : Win G s := fun i => c.r (y i)

/-- Encoding a whole configuration. -/
def encAll (U : Ω G) : ZLink → Bits := fun l => c.b (U l)

/-- Decoding a whole family of codes. -/
def decAll (y : ZLink → Bits) : Ω G := fun l => c.r (y l)

theorem measurable_encW (s : Finset ZLink) : Measurable (encW c s) :=
  measurable_pi_lambda _ fun i => c.mb.comp (measurable_pi_apply i)

theorem measurable_decW (s : Finset ZLink) : Measurable (decW c s) :=
  measurable_pi_lambda _ fun i => c.mr.comp (measurable_pi_apply i)

theorem decW_encW (s : Finset ZLink) (x : Win G s) : decW c s (encW c s x) = x := by
  funext i; exact c.left (x i)

theorem proj_decAll (s : Finset ZLink) (y : ZLink → Bits) :
    proj s (decAll c y) = decW c s (Finset.restrict (π := fun _ => Bits) s y) := rfl

theorem proj_encAll (s : Finset ZLink) (U : Ω G) :
    Finset.restrict (π := fun _ => Bits) s (encAll c U) = encW c s (proj s U) := rfl

/-- The preimage under `encW` of the preimage under `decW` is the set itself. -/
theorem encW_preimage_decW_preimage (s : Finset ZLink) (B : Set (Win G s)) :
    encW c s ⁻¹' (decW c s ⁻¹' B) = B := by
  ext x
  simp only [mem_preimage, decW_encW]

end CodeMaps

section CoverOfCode
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-- The law of the codes of a window: the marginal pushed forward by the encoding. -/
noncomputable def ρ (hR : Regime β χ) (c : Code G) (s : Finset ZLink) : Measure (Win Bits s) :=
  (ν μm hR s).map (encW c s)

instance ρ_isFiniteMeasure (hR : Regime β χ) (c : Code G) (s : Finset ZLink) :
    IsFiniteMeasure (ρ μm hR c s) :=
  Measure.isFiniteMeasure_map _ _

theorem ρ_apply (hR : Regime β χ) (c : Code G) (s : Finset ZLink) {O : Set (Win Bits s)}
    (hO : MeasurableSet O) : ρ μm hR c s O = ν μm hR s (encW c s ⁻¹' O) :=
  Measure.map_apply (measurable_encW c s) hO

/-- The decoded preimage of the base of a local event has exactly the weight of the event. -/
theorem ρ_decW_preimage (hR : Regime β χ) (c : Code G) {A : Set (Ω G)} {s : Finset ZLink}
    (hA : IsLocalEvent A s) :
    ρ μm hR c s (decW c s ⁻¹' base s A) = w μm β χ A := by
  rw [ρ_apply μm hR c s (measurable_decW c s (measurableSet_base hA)),
    encW_preimage_decW_preimage, ν_base μm hR hA]

/-- **D1.** With an explicit code, every countable cover of `Ω G` by local events has total
weight at least `1`. -/
theorem cover_of_code (hR : Regime β χ) (c : Code G) : Cover μm β χ := by
  intro As hAs hcov
  by_contra hlt
  push_neg at hlt
  set W := ∑' n, w μm β χ (As n) with hW
  have hWtop : W ≠ ⊤ := ne_top_of_lt hlt
  have hpos : (1 : ℝ≥0∞) - W ≠ 0 := (tsub_pos_iff_lt.mpr hlt).ne'
  -- windows and bases of the events
  choose s hs using hAs
  -- the small costs
  obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hpos ℕ
  -- enlarge each decoded base to an open set of the window's code space
  have hopen : ∀ n, ∃ O : Set (Win Bits (s n)), decW c (s n) ⁻¹' base (s n) (As n) ⊆ O ∧
      IsOpen O ∧ ρ μm hR c (s n) O < w μm β χ (As n) + δ n := by
    intro n
    obtain ⟨O, hsub, hO, hlt'⟩ := (decW c (s n) ⁻¹' base (s n) (As n)).exists_isOpen_lt_add
      (μ := ρ μm hR c (s n)) (measure_ne_top _ _) (hδpos n).ne'
    exact ⟨O, hsub, hO, by rwa [ρ_decW_preimage μm hR c (hs n)] at hlt'⟩
  choose O hOsub hOopen hOlt using hopen
  -- the open cylinders of the code space cover the compact product of codes
  let Ucode : ℕ → Set (ZLink → Bits) := fun n => Finset.restrict (π := fun _ => Bits) (s n) ⁻¹' O n
  have hUopen : ∀ n, IsOpen (Ucode n) := fun n =>
    (hOopen n).preimage (Finset.continuous_restrict (π := fun _ => Bits) (s n))
  have hUcov : (univ : Set (ZLink → Bits)) ⊆ ⋃ n, Ucode n := by
    intro y _
    have hy : decAll c y ∈ ⋃ n, As n := hcov (mem_univ _)
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨n, ?_⟩
    show Finset.restrict (π := fun _ => Bits) (s n) y ∈ O n
    apply hOsub n
    show decW c (s n) (Finset.restrict (π := fun _ => Bits) (s n) y) ∈ base (s n) (As n)
    rw [← proj_decAll]
    have := (eq_cyl_base (hs n)) ▸ hn
    exact (mem_cyl.mp this)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover Ucode hUopen hUcov
  -- pull the finite subcover back to local events of `Ω G`
  let D : ℕ → Set (Ω G) := fun n => cyl (s n) (encW c (s n) ⁻¹' O n)
  have hDloc : ∀ n ∈ t, Loc (D n) := fun n _ =>
    ⟨s n, isLocalEvent_cyl (s n) (measurable_encW c (s n) (hOopen n).measurableSet)⟩
  have hDcov : (univ : Set (Ω G)) ⊆ ⋃ n ∈ t, D n := by
    intro U _
    have hU : encAll c U ∈ ⋃ n ∈ t, Ucode n := ht (mem_univ _)
    obtain ⟨n, hn, hmem⟩ := mem_iUnion₂.mp hU
    refine mem_iUnion₂.mpr ⟨n, hn, ?_⟩
    show encW c (s n) (proj (s n) U) ∈ O n
    rw [← proj_encAll]
    exact hmem
  have hDw : ∀ n, w μm β χ (D n) = ρ μm hR c (s n) (O n) := fun n => by
    rw [ρ_apply μm hR c (s n) (hOopen n).measurableSet,
      ν_apply μm hR (s n) (measurable_encW c (s n) (hOopen n).measurableSet)]
  -- D0 and the arithmetic
  have h1 : (1 : ℝ≥0∞) ≤ ∑ n ∈ t, w μm β χ (D n) := one_le_sum_w_of_finite_cover μm hR t hDloc hDcov
  have h2 : ∑ n ∈ t, w μm β χ (D n) ≤ ∑ n ∈ t, (w μm β χ (As n) + δ n) :=
    Finset.sum_le_sum fun n _ => by rw [hDw n]; exact (hOlt n).le
  have h3 : ∑ n ∈ t, (w μm β χ (As n) + δ n) ≤ ∑' n, (w μm β χ (As n) + δ n) := ENNReal.sum_le_tsum t
  have h4 : ∑' n, (w μm β χ (As n) + δ n) = W + ∑' n, δ n := ENNReal.tsum_add
  have h5 : W + ∑' n, δ n < W + (1 - W) := ENNReal.add_lt_add_left hWtop hδsum
  have h6 : W + (1 - W) = 1 := add_tsub_cancel_of_le hlt.le
  have : (1 : ℝ≥0∞) < 1 := by
    calc (1 : ℝ≥0∞) ≤ ∑ n ∈ t, w μm β χ (D n) := h1
      _ ≤ ∑ n ∈ t, (w μm β χ (As n) + δ n) := h2
      _ ≤ ∑' n, (w μm β χ (As n) + δ n) := h3
      _ = W + ∑' n, δ n := h4
      _ < W + (1 - W) := h5
      _ = 1 := h6
  exact lt_irrefl _ this

/-- **D1 (existence).** With an explicit code, the Carathéodory measure is a projective limit of
the Stone 64 marginals. -/
theorem isProjectiveLimit_lam_of_code (hR : Regime β χ) (c : Code G) :
    IsProjectiveLimit (lam μm hR) (ν μm hR) :=
  isProjectiveLimit_lam μm hR (cover_of_code μm hR c)

end CoverOfCode

/-! ## D2 — standard Borel groups have a code -/

section StandardBorel
variable {G : Type*} [MeasurableSpace G]

/-- A code for a nonempty standard Borel space, from Mathlib's countable separation (the prototype
`C1_Cantor.code` of the coordination, kept as a construction). -/
theorem exists_code [StandardBorelSpace G] (g₀ : G) : Nonempty (Code G) := by
  classical
  obtain ⟨b, hb, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated G
  have he : MeasurableEmbedding b := hb.measurableEmbedding hinj
  refine ⟨⟨b, Function.extend b id (fun _ => g₀), hb,
    he.measurable_extend measurable_id measurable_const, fun x => ?_⟩⟩
  exact hinj.extend_apply id (fun _ => g₀) x

variable [Group G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-- **D2.** For a standard Borel group, the covering inequality holds. -/
theorem cover_of_standardBorel [StandardBorelSpace G] (hR : Regime β χ) : Cover μm β χ := by
  obtain ⟨c⟩ := exists_code (G := G) (1 : G)
  exact cover_of_code μm hR c

end StandardBorel

end Ext
end LocalLimit
end LatticeGauge

#print axioms LatticeGauge.LocalLimit.Ext.Bits
#print axioms LatticeGauge.LocalLimit.Ext.Code
#print axioms LatticeGauge.LocalLimit.Ext.encW
#print axioms LatticeGauge.LocalLimit.Ext.decW
#print axioms LatticeGauge.LocalLimit.Ext.encAll
#print axioms LatticeGauge.LocalLimit.Ext.decAll
#print axioms LatticeGauge.LocalLimit.Ext.measurable_encW
#print axioms LatticeGauge.LocalLimit.Ext.measurable_decW
#print axioms LatticeGauge.LocalLimit.Ext.decW_encW
#print axioms LatticeGauge.LocalLimit.Ext.proj_decAll
#print axioms LatticeGauge.LocalLimit.Ext.proj_encAll
#print axioms LatticeGauge.LocalLimit.Ext.encW_preimage_decW_preimage
#print axioms LatticeGauge.LocalLimit.Ext.ρ
#print axioms LatticeGauge.LocalLimit.Ext.ρ_isFiniteMeasure
#print axioms LatticeGauge.LocalLimit.Ext.ρ_apply
#print axioms LatticeGauge.LocalLimit.Ext.ρ_decW_preimage
#print axioms LatticeGauge.LocalLimit.Ext.cover_of_code
#print axioms LatticeGauge.LocalLimit.Ext.isProjectiveLimit_lam_of_code
#print axioms LatticeGauge.LocalLimit.Ext.exists_code
#print axioms LatticeGauge.LocalLimit.Ext.cover_of_standardBorel
