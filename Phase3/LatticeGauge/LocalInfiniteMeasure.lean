/-
# Stone 65 (IV) — The unique infinite-volume probability, variable windows and translation invariance

Scientific architecture: GPT Astra / Can (tape 65-A, feasibility; tape 65-L, construction).
Construction: Claude Fable 5.1 (Claude Code), promoted from the feasibility file `S65_Limit.lean`
(gate 65-A, 2026-12-17). Base: commit 465911cca8bee600cb3a301a08a70068d2f22e0a (Version 64).

## The question

Is there exactly one probability on the product σ-algebra of `Ω G` giving every local event its Stone 64 value, and
what does it say about events whose windows vary, and about translations of the lattice?

## The statement

* **`HasLocalLaw μm β χ μ`**: `μ A = ENNReal.ofReal (P μm β χ A)` for every local event. `hasLocalLaw_iff_isProjectiveLimit`,
  `HasLocalLaw.isProbabilityMeasure`, **`HasLocalLaw.unique`** (two measures with the local law coincide),
  `hasLocalLaw_lam_of_cover`, `hasLocalLaw_lam_of_code`, **`existsUnique_of_code`** (explicit code).
* **`muInf μm hR := lam μm hR`** (read `μ∞`; a construction, not a choice). For `[StandardBorelSpace G]`:
  `hasLocalLaw_muInf`, `muInf_isProbabilityMeasure`, `muInf_local`, `muInf_local_toReal`, `isProjectiveLimit_muInf`,
  **`existsUnique_measure`** (`∃! μ, IsProbabilityMeasure μ ∧ ∀ A s, IsLocalEvent A s → μ A = ofReal (P A)`),
  `eq_muInf_of_hasLocalLaw`.
* Variable windows, for any `μ` with the local law: **`HasLocalLaw.measure_iUnion_local`** (pairwise disjoint local
  events with variable windows: `μ (⋃ Aₙ) = ∑' ofReal (P (Aₙ))`, the union measured by `μ`, local or not),
  `HasLocalLaw.w_iUnion`, **`HasLocalLaw.hasSum_P`** (the real `HasSum` when the union is local),
  **`HasLocalLaw.tendsto_P_antitone`** (decreasing local events with variable windows and empty intersection:
  `P (Aₙ) → 0`).
* Translations: `measurable_T`, `isLocalEvent_preimage_T` (sufficient window `s.image (l ↦ (l.1 + v, l.2))`, no
  minimality), `ind_preimage_T`, `P_preimage_T` (from `ω_Tf`, structural instances only), `HasLocalLaw.map_T`,
  **`muInf_map_T : (muInf μm hR).map (T v) = muInf μm hR`** for every `v : ZSite`, `muInf_preimage_T`.

## What is and is not claimed

Uniqueness is uniqueness of the extension of **all** the prescribed local laws; the one-link laws alone do not
determine it. Translation invariance of `muInf` needs no invariance of the base measure `μm`. No Gibbs or DLR
property, no uniqueness among Gibbs states, no independence of boundary conditions, no spectral gap, no continuum
limit, no change of `HasLatticeMassGap`.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import LatticeGauge.LocalCoverCompactness

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatticeGauge
namespace LocalLimit
namespace Ext

section LocalLaw
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-- A measure on `Ω G` has the **local law** of Stone 64 when every local event receives
`ENNReal.ofReal (P μm β χ A)`. -/
def HasLocalLaw (β : ℝ) (χ : G → ℝ) (μ : Measure (Ω G)) : Prop :=
  ∀ (A : Set (Ω G)) (s : Finset ZLink), IsLocalEvent A s → μ A = ENNReal.ofReal (P μm β χ A)

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem HasLocalLaw.eq_w {μ : Measure (Ω G)} (h : HasLocalLaw μm β χ μ) {A : Set (Ω G)}
    {s : Finset ZLink} (hA : IsLocalEvent A s) : μ A = w μm β χ A := h A s hA

theorem hasLocalLaw_iff_isProjectiveLimit (hR : Regime β χ) {μ : Measure (Ω G)} :
    HasLocalLaw μm β χ μ ↔ IsProjectiveLimit μ (ν μm hR) :=
  ⟨fun h => isProjectiveLimit_of_local μm hR fun A s hA => h A s hA,
   fun h _ _ hA => projectiveLimit_local μm hR h hA⟩

/-- A measure with the local law is a probability measure. -/
theorem HasLocalLaw.isProbabilityMeasure (hR : Regime β χ) {μ : Measure (Ω G)}
    (h : HasLocalLaw μm β χ μ) : IsProbabilityMeasure μ :=
  projectiveLimit_isProbabilityMeasure μm hR ((hasLocalLaw_iff_isProjectiveLimit μm hR).mp h)

/-- **E (uniqueness).** Two measures with the local law coincide. -/
theorem HasLocalLaw.unique (hR : Regime β χ) {μ₁ μ₂ : Measure (Ω G)}
    (h₁ : HasLocalLaw μm β χ μ₁) (h₂ : HasLocalLaw μm β χ μ₂) : μ₁ = μ₂ :=
  projectiveLimit_unique μm hR ((hasLocalLaw_iff_isProjectiveLimit μm hR).mp h₁)
    ((hasLocalLaw_iff_isProjectiveLimit μm hR).mp h₂)

theorem hasLocalLaw_lam_of_cover (hR : Regime β χ) (hC : Cover μm β χ) :
    HasLocalLaw μm β χ (lam μm hR) :=
  fun _ s hA => lam_loc μm hR hC ⟨s, hA⟩

theorem hasLocalLaw_lam_of_code (hR : Regime β χ) (c : Code G) :
    HasLocalLaw μm β χ (lam μm hR) :=
  hasLocalLaw_lam_of_cover μm hR (cover_of_code μm hR c)

/-- **E (existence and uniqueness, explicit code).** -/
theorem existsUnique_of_code (hR : Regime β χ) (c : Code G) :
    ∃! μ : Measure (Ω G), IsProbabilityMeasure μ ∧
      ∀ (A : Set (Ω G)) (s : Finset ZLink), IsLocalEvent A s → μ A = ENNReal.ofReal (P μm β χ A) := by
  refine ⟨lam μm hR, ⟨lam_isProbabilityMeasure μm hR (cover_of_code μm hR c),
    hasLocalLaw_lam_of_code μm hR c⟩, ?_⟩
  rintro μ ⟨_, hμ⟩
  exact HasLocalLaw.unique μm hR hμ (hasLocalLaw_lam_of_code μm hR c)

end LocalLaw

section Infinite
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [StandardBorelSpace G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-- **The infinite-volume probability.** The Carathéodory measure of block C, which for a standard
Borel group is a probability measure with the local law (a construction, not a choice). -/
noncomputable def muInf (hR : Regime β χ) : Measure (Ω G) := lam μm hR

theorem hasLocalLaw_muInf (hR : Regime β χ) : HasLocalLaw μm β χ (muInf μm hR) :=
  hasLocalLaw_lam_of_cover μm hR (cover_of_standardBorel μm hR)

instance muInf_isProbabilityMeasure (hR : Regime β χ) : IsProbabilityMeasure (muInf μm hR) :=
  lam_isProbabilityMeasure μm hR (cover_of_standardBorel μm hR)

/-- Every local event receives its Stone 64 value. -/
theorem muInf_local (hR : Regime β χ) {A : Set (Ω G)} {s : Finset ZLink} (hA : IsLocalEvent A s) :
    muInf μm hR A = ENNReal.ofReal (P μm β χ A) :=
  hasLocalLaw_muInf μm hR A s hA

theorem muInf_local_toReal (hR : Regime β χ) {A : Set (Ω G)} {s : Finset ZLink}
    (hA : IsLocalEvent A s) : (muInf μm hR A).toReal = P μm β χ A := by
  rw [muInf_local μm hR hA]; exact toReal_w μm hR hA

/-- `muInf` is the projective limit of the marginals. -/
theorem isProjectiveLimit_muInf (hR : Regime β χ) : IsProjectiveLimit (muInf μm hR) (ν μm hR) :=
  (hasLocalLaw_iff_isProjectiveLimit μm hR).mp (hasLocalLaw_muInf μm hR)

/-- **E.** For a standard Borel group there is exactly one probability measure on the product
σ-algebra of `Ω G` giving every local event its Stone 64 value. -/
theorem existsUnique_measure (hR : Regime β χ) :
    ∃! μ : Measure (Ω G), IsProbabilityMeasure μ ∧
      ∀ (A : Set (Ω G)) (s : Finset ZLink), IsLocalEvent A s → μ A = ENNReal.ofReal (P μm β χ A) := by
  refine ⟨muInf μm hR, ⟨inferInstance, hasLocalLaw_muInf μm hR⟩, ?_⟩
  rintro μ ⟨_, hμ⟩
  exact HasLocalLaw.unique μm hR hμ (hasLocalLaw_muInf μm hR)

/-- Any measure with the local law is `muInf`: the construction does not depend on any code. -/
theorem eq_muInf_of_hasLocalLaw (hR : Regime β χ) {μ : Measure (Ω G)} (h : HasLocalLaw μm β χ μ) :
    μ = muInf μm hR :=
  HasLocalLaw.unique μm hR h (hasLocalLaw_muInf μm hR)

end Infinite

/-! ## F1 — windows that grow: additivity and continuity across variable supports -/

section Variable
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- **F1a.** For pairwise disjoint local events with **variable** windows, the measure of the
union is the sum of the Stone 64 weights, whether or not the union is local. -/
theorem HasLocalLaw.measure_iUnion_local {μ : Measure (Ω G)} (h : HasLocalLaw μm β χ μ)
    {As : ℕ → Set (Ω G)} {s : ℕ → Finset ZLink} (hAs : ∀ n, IsLocalEvent (As n) (s n))
    (hdisj : Pairwise (Disjoint on As)) :
    μ (⋃ n, As n) = ∑' n, ENNReal.ofReal (P μm β χ (As n)) := by
  rw [MeasureTheory.measure_iUnion hdisj fun n => (hAs n).measurable]
  exact tsum_congr fun n => h _ _ (hAs n)

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- **F1b.** If the union is also local (on any window), its weight is the sum. -/
theorem HasLocalLaw.w_iUnion {μ : Measure (Ω G)} (h : HasLocalLaw μm β χ μ)
    {As : ℕ → Set (Ω G)} {s : ℕ → Finset ZLink} (hAs : ∀ n, IsLocalEvent (As n) (s n))
    (hdisj : Pairwise (Disjoint on As)) {t : Finset ZLink} (hU : IsLocalEvent (⋃ n, As n) t) :
    w μm β χ (⋃ n, As n) = ∑' n, w μm β χ (As n) := by
  rw [← HasLocalLaw.eq_w μm h hU, HasLocalLaw.measure_iUnion_local μm h hAs hdisj]
  rfl

/-- **F1c.** The real version: `HasSum` of the Stone 64 values when the union is local. -/
theorem HasLocalLaw.hasSum_P (hR : Regime β χ) {μ : Measure (Ω G)} (h : HasLocalLaw μm β χ μ)
    {As : ℕ → Set (Ω G)} {s : ℕ → Finset ZLink} (hAs : ∀ n, IsLocalEvent (As n) (s n))
    (hdisj : Pairwise (Disjoint on As)) {t : Finset ZLink} (hU : IsLocalEvent (⋃ n, As n) t) :
    HasSum (fun n => P μm β χ (As n)) (P μm β χ (⋃ n, As n)) := by
  have hw := HasLocalLaw.w_iUnion μm h hAs hdisj hU
  have hne : ∑' n, w μm β χ (As n) ≠ ⊤ := by rw [← hw]; exact w_ne_top μm _
  have hsum : Summable fun n => (w μm β χ (As n)).toReal := ENNReal.summable_toReal hne
  have heq : ∑' n, (w μm β χ (As n)).toReal = P μm β χ (⋃ n, As n) := by
    rw [← ENNReal.tsum_toReal_eq fun n => w_ne_top μm _, ← hw, toReal_w μm hR hU]
  have hcongr : (fun n => (w μm β χ (As n)).toReal) = fun n => P μm β χ (As n) :=
    funext fun n => toReal_w μm hR (hAs n)
  rw [← hcongr, ← heq]
  exact hsum.hasSum

/-- **F1d.** Continuity along a decreasing sequence of local events with **variable** windows
and empty intersection: the Stone 64 values tend to `0`. -/
theorem HasLocalLaw.tendsto_P_antitone (hR : Regime β χ) {μ : Measure (Ω G)}
    (h : HasLocalLaw μm β χ μ) {As : ℕ → Set (Ω G)} {s : ℕ → Finset ZLink}
    (hAs : ∀ n, IsLocalEvent (As n) (s n)) (hanti : Antitone As) (hempty : ⋂ n, As n = ∅) :
    Tendsto (fun n => P μm β χ (As n)) atTop (𝓝 0) := by
  haveI : IsProbabilityMeasure μ := HasLocalLaw.isProbabilityMeasure μm hR h
  have hμ := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hAs n).measurable.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at hμ
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hμ
  rw [ENNReal.zero_toReal] at h2
  refine h2.congr fun n => ?_
  show (μ (As n)).toReal = P μm β χ (As n)
  rw [HasLocalLaw.eq_w μm h (hAs n)]; exact toReal_w μm hR (hAs n)

end Variable

/-! ## F2 — translation invariance of the infinite-volume probability -/

section Translation
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem measurable_T (v : ZSite) : Measurable (T (G := G) v) :=
  measurable_pi_lambda _ fun l => measurable_pi_apply (l.1 + v, l.2)

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- The preimage of a local event under the translation `T v` is local on the window translated
by `+v` (a sufficient window, not claimed minimal). -/
theorem isLocalEvent_preimage_T {A : Set (Ω G)} {s : Finset ZLink} (hA : IsLocalEvent A s)
    (v : ZSite) : IsLocalEvent (T v ⁻¹' A) (s.image fun l => (l.1 + v, l.2)) where
  measurable := measurable_T v hA.measurable
  depends := by
    intro U V h
    simp only [mem_preimage]
    apply hA.depends
    intro l hl
    exact h (l.1 + v, l.2) (Finset.mem_image_of_mem _ hl)

omit [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- The indicator of the translated event is the translated indicator. -/
theorem ind_preimage_T (A : Set (Ω G)) (v : ZSite) : ind (T v ⁻¹' A) = Tf v (ind A) := by
  funext U
  simp only [ind, Tf, indicator, mem_preimage]
  rfl

omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure μm] in
/-- The Stone 64 value is translation invariant (`ω_Tf`, with the structural instances only). -/
theorem P_preimage_T (A : Set (Ω G)) (v : ZSite) : P μm β χ (T v ⁻¹' A) = P μm β χ A := by
  unfold P
  rw [ind_preimage_T, ω_Tf]

omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure μm] in
/-- The push-forward of a measure with the local law by a translation has the local law. -/
theorem HasLocalLaw.map_T {μ : Measure (Ω G)} (h : HasLocalLaw μm β χ μ) (v : ZSite) :
    HasLocalLaw μm β χ (μ.map (T v)) := by
  intro A s hA
  rw [Measure.map_apply (measurable_T v) hA.measurable, h _ _ (isLocalEvent_preimage_T hA v),
    P_preimage_T]

/-- **F2.** The infinite-volume probability is invariant under every translation of `ℤ⁴`. No
invariance of the base measure `μm` is assumed. -/
theorem muInf_map_T [StandardBorelSpace G] (hR : Regime β χ) (v : ZSite) :
    (muInf μm hR).map (T v) = muInf μm hR :=
  eq_muInf_of_hasLocalLaw μm hR (HasLocalLaw.map_T μm (hasLocalLaw_muInf μm hR) v)

/-- The invariance, read on measurable sets. -/
theorem muInf_preimage_T [StandardBorelSpace G] (hR : Regime β χ) (v : ZSite) {A : Set (Ω G)}
    (hA : MeasurableSet A) : muInf μm hR (T v ⁻¹' A) = muInf μm hR A := by
  rw [← Measure.map_apply (measurable_T v) hA, muInf_map_T]

end Translation

end Ext
end LocalLimit
end LatticeGauge

#print axioms LatticeGauge.LocalLimit.Ext.HasLocalLaw
#print axioms LatticeGauge.LocalLimit.Ext.HasLocalLaw.eq_w
#print axioms LatticeGauge.LocalLimit.Ext.hasLocalLaw_iff_isProjectiveLimit
#print axioms LatticeGauge.LocalLimit.Ext.HasLocalLaw.isProbabilityMeasure
#print axioms LatticeGauge.LocalLimit.Ext.HasLocalLaw.unique
#print axioms LatticeGauge.LocalLimit.Ext.hasLocalLaw_lam_of_cover
#print axioms LatticeGauge.LocalLimit.Ext.hasLocalLaw_lam_of_code
#print axioms LatticeGauge.LocalLimit.Ext.existsUnique_of_code
#print axioms LatticeGauge.LocalLimit.Ext.muInf
#print axioms LatticeGauge.LocalLimit.Ext.hasLocalLaw_muInf
#print axioms LatticeGauge.LocalLimit.Ext.muInf_isProbabilityMeasure
#print axioms LatticeGauge.LocalLimit.Ext.muInf_local
#print axioms LatticeGauge.LocalLimit.Ext.muInf_local_toReal
#print axioms LatticeGauge.LocalLimit.Ext.isProjectiveLimit_muInf
#print axioms LatticeGauge.LocalLimit.Ext.existsUnique_measure
#print axioms LatticeGauge.LocalLimit.Ext.eq_muInf_of_hasLocalLaw
#print axioms LatticeGauge.LocalLimit.Ext.HasLocalLaw.measure_iUnion_local
#print axioms LatticeGauge.LocalLimit.Ext.HasLocalLaw.w_iUnion
#print axioms LatticeGauge.LocalLimit.Ext.HasLocalLaw.hasSum_P
#print axioms LatticeGauge.LocalLimit.Ext.HasLocalLaw.tendsto_P_antitone
#print axioms LatticeGauge.LocalLimit.Ext.measurable_T
#print axioms LatticeGauge.LocalLimit.Ext.isLocalEvent_preimage_T
#print axioms LatticeGauge.LocalLimit.Ext.ind_preimage_T
#print axioms LatticeGauge.LocalLimit.Ext.P_preimage_T
#print axioms LatticeGauge.LocalLimit.Ext.HasLocalLaw.map_T
#print axioms LatticeGauge.LocalLimit.Ext.muInf_map_T
#print axioms LatticeGauge.LocalLimit.Ext.muInf_preimage_T
