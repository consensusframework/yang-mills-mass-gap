/-
# Stone 65 (I) — Windows, cylinders and the marginals of the Stone 64 local law

Scientific architecture: GPT Astra / Can (tape 65-A, feasibility; tape 65-L, construction).
Construction: Claude Fable 5.1 (Claude Code), promoted from the feasibility file `S65_Windows.lean`
(gate 65-A, 2026-12-17). Base: commit 465911cca8bee600cb3a301a08a70068d2f22e0a (Version 64).

## The question

Do the Stone 64 values `P μm β χ A` of local events define compatible probability laws on every finite window of
links, and are the local events exactly the measurable cylinders of the product σ-algebra of `Ω G = ZLink → G`?

## The statement

* `Win G s := (i : s) → G`, `proj s := s.restrict`, `cyl s S := cylinder s S` (Mathlib). `isLocalEvent_cyl`: a cylinder with
  measurable base is local on its window. `fill s` (copy inside `s`, `1` outside) is a section of `proj s`;
  `eq_cyl_base`: every local event on `s` is `cyl s (base s A)` with `base s A := fill s ⁻¹' A` measurable;
  `isLocalEvent_iff_exists_cyl`, **`loc_iff_mem_measurableCylinders`**, `generateFrom_loc` (the local events generate
  the product σ-algebra).
* `Regime β χ`: `0 ≤ β ≤ 1/40000`, `χ` measurable with `|χ| ≤ 1` (the Stone 64 regime, as a structure).
  `w μm β χ A := ENNReal.ofReal (P μm β χ A)`: `w_empty`, `w_univ`, `w_le_one`, `w_union_disjoint` (different windows
  allowed), `w_add_w_compl`, `w_mono`, **`w_iUnion_same`** (countable additivity on one window, from `hasSum_P_iUnion`).
* **`ν μm hR s : Measure (Win G s)`**, by `Measure.ofMeasurable` with `ν s S = w (cyl s S)` (`ν_apply`, `ν_apply_real`);
  `ν_isProbabilityMeasure`; `ν_base : ν s (base s A) = w A` for `A` local on `s`.
* **`isProjectiveMeasureFamily_ν`**: the marginals form a projective family (`cyl_restrict₂`). Conditional consequences
  for any projective limit `μ` of `ν`: `projectiveLimit_unique`, `projectiveLimit_isProbabilityMeasure`,
  `projectiveLimit_local` (`μ A = w A` on local events) and the converse `isProjectiveLimit_of_local`.

## What is and is not claimed

Marginals and compatibility only; nothing here constructs a measure on `Ω G` or asserts that a projective limit
exists. `fill` uses the unit `1` of `G` as the outside value; any constant would do (see the external controls).
No Gibbs or DLR property, no uniqueness of a state, no spectral gap, no continuum limit.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import LatticeGauge.LocalEventProbability
import LatticeGauge.LocalSquareCorrelation

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatticeGauge
namespace LocalLimit
namespace Ext

/-! ## A1 — the window, the projection and cylinder events -/

section Cylinders
variable {G : Type*}

/-- The constant family of fibres over the links, for Mathlib's dependent APIs. -/
abbrev fib (G : Type*) : ZLink → Type _ := fun _ => G

/-- The configurations seen through the window `s`. -/
abbrev Win (G : Type*) (s : Finset ZLink) := (i : s) → G

/-- The projection on the window `s` (Mathlib's `Finset.restrict`). -/
def proj (s : Finset ZLink) : Ω G → Win G s := s.restrict (π := fib G)

theorem proj_apply (s : Finset ZLink) (U : Ω G) (i : s) : proj s U i = U i := rfl

/-- The cylinder over `s` with base `S`, as Mathlib's `cylinder`. -/
abbrev cyl (s : Finset ZLink) (S : Set (Win G s)) : Set (Ω G) := cylinder (α := fib G) s S

theorem mem_cyl {s : Finset ZLink} {S : Set (Win G s)} {U : Ω G} : U ∈ cyl s S ↔ proj s U ∈ S :=
  Iff.rfl

theorem cyl_eq_preimage (s : Finset ZLink) (S : Set (Win G s)) : cyl s S = proj s ⁻¹' S := rfl

theorem cyl_iUnion {ι : Sort*} (s : Finset ZLink) (S : ι → Set (Win G s)) :
    cyl s (⋃ i, S i) = ⋃ i, cyl s (S i) := by
  simp only [cyl_eq_preimage, preimage_iUnion]

theorem cyl_inter (s : Finset ZLink) (S T : Set (Win G s)) : cyl s (S ∩ T) = cyl s S ∩ cyl s T := rfl

theorem cyl_compl (s : Finset ZLink) (S : Set (Win G s)) : cyl s Sᶜ = (cyl s S)ᶜ := rfl

theorem cyl_diff (s : Finset ZLink) (S T : Set (Win G s)) : cyl s (S \ T) = cyl s S \ cyl s T := rfl

theorem cyl_empty (s : Finset ZLink) : cyl s (∅ : Set (Win G s)) = ∅ := cylinder_empty s

theorem cyl_univ (s : Finset ZLink) : cyl s (univ : Set (Win G s)) = univ := cylinder_univ s

/-- Two configurations agreeing on `s` have the same projection. -/
theorem proj_eq_of_agree {s : Finset ZLink} {U V : Ω G} (h : ∀ l ∈ s, U l = V l) :
    proj s U = proj s V := by
  funext ⟨l, hl⟩
  exact h l hl

variable [MeasurableSpace G]

theorem measurable_proj (s : Finset ZLink) : Measurable (proj (G := G) s) :=
  Finset.measurable_restrict (π := fib G) s

/-- A cylinder with measurable base is a local event on its window. -/
theorem isLocalEvent_cyl (s : Finset ZLink) {S : Set (Win G s)} (hS : MeasurableSet S) :
    IsLocalEvent (cyl s S) s where
  measurable := hS.cylinder (α := fib G) s
  depends := by
    intro U V h
    simp only [mem_cyl, proj_eq_of_agree h]

end Cylinders

/-! ## A2 — the converse: every local event is a cylinder over its own window -/

section Fill
variable {G : Type*} [One G]

/-- The section of `proj s`: inside `s` copy the coordinate, outside `s` put `1`. -/
def fill (s : Finset ZLink) (x : Win G s) : Ω G := fun l => if h : l ∈ s then x ⟨l, h⟩ else 1

theorem fill_of_mem (s : Finset ZLink) (x : Win G s) {l : ZLink} (hl : l ∈ s) :
    fill s x l = x ⟨l, hl⟩ := by
  simp [fill, hl]

theorem fill_of_not_mem (s : Finset ZLink) (x : Win G s) {l : ZLink} (hl : l ∉ s) :
    fill s x l = 1 := by
  simp [fill, hl]

theorem proj_fill (s : Finset ZLink) (x : Win G s) : proj s (fill s x) = x := by
  funext ⟨l, hl⟩
  exact fill_of_mem s x hl

/-- `fill s (proj s U)` agrees with `U` on `s`. -/
theorem fill_proj_agree (s : Finset ZLink) (U : Ω G) : ∀ l ∈ s, fill s (proj s U) l = U l := by
  intro l hl
  rw [fill_of_mem s _ hl]
  rfl

variable [MeasurableSpace G]

theorem measurable_fill (s : Finset ZLink) : Measurable (fill (G := G) s) := by
  refine measurable_pi_lambda _ fun l => ?_
  by_cases hl : l ∈ s
  · simp only [fill, hl, dite_true]
    exact measurable_pi_apply (⟨l, hl⟩ : s)
  · simp only [fill, hl, dite_false]
    exact measurable_const

/-- The base of a local event: its preimage under the section. -/
def base (s : Finset ZLink) (A : Set (Ω G)) : Set (Win G s) := fill s ⁻¹' A

theorem measurableSet_base {s : Finset ZLink} {A : Set (Ω G)} (hA : IsLocalEvent A s) :
    MeasurableSet (base s A) :=
  measurable_fill s hA.measurable

/-- A local event on `s` is the cylinder over `s` with base `base s A`. -/
theorem eq_cyl_base {s : Finset ZLink} {A : Set (Ω G)} (hA : IsLocalEvent A s) :
    A = cyl s (base s A) := by
  ext U
  rw [mem_cyl]
  show U ∈ A ↔ fill s (proj s U) ∈ A
  exact hA.depends U (fill s (proj s U)) (fun l hl => (fill_proj_agree s U l hl).symm)

/-- Local events on `s` are exactly the cylinders over `s` with measurable base. -/
theorem isLocalEvent_iff_exists_cyl {s : Finset ZLink} {A : Set (Ω G)} :
    IsLocalEvent A s ↔ ∃ S : Set (Win G s), MeasurableSet S ∧ A = cyl s S := by
  constructor
  · intro hA
    exact ⟨base s A, measurableSet_base hA, eq_cyl_base hA⟩
  · rintro ⟨S, hS, rfl⟩
    exact isLocalEvent_cyl s hS

/-- The local events (for some window) are exactly Mathlib's measurable cylinders. -/
theorem loc_iff_mem_measurableCylinders {A : Set (Ω G)} :
    (∃ s, IsLocalEvent A s) ↔ A ∈ measurableCylinders (fib G) := by
  rw [mem_measurableCylinders]
  constructor
  · rintro ⟨s, hA⟩
    exact ⟨s, base s A, measurableSet_base hA, eq_cyl_base hA⟩
  · rintro ⟨s, S, hS, rfl⟩
    exact ⟨s, isLocalEvent_cyl s hS⟩

/-- The local events generate the product σ-algebra of `Ω G`. -/
theorem generateFrom_loc :
    MeasurableSpace.generateFrom {A : Set (Ω G) | ∃ s, IsLocalEvent A s} = MeasurableSpace.pi := by
  have : {A : Set (Ω G) | ∃ s, IsLocalEvent A s} = measurableCylinders (fib G) := by
    ext A
    exact loc_iff_mem_measurableCylinders
  rw [this]
  exact generateFrom_measurableCylinders

end Fill

/-! ## A3 — the marginal on a window, from the Stone 64 values -/

/-- The regime of Stone 64: `0 ≤ β ≤ 1/40000`, `χ` measurable with `|χ| ≤ 1`. -/
structure Regime (β : ℝ) {G : Type*} [MeasurableSpace G] (χ : G → ℝ) : Prop where
  hβ : 0 ≤ β
  mχ : Measurable χ
  hχabs : ∀ g : G, |χ g| ≤ 1
  hsmall : β ≤ (1 : ℝ) / 40000

section Marginal
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-- The weight of an event: the Stone 64 value `P`, in `ℝ≥0∞`. Meaningful for local events. -/
noncomputable def w (β : ℝ) (χ : G → ℝ) (A : Set (Ω G)) : ℝ≥0∞ := ENNReal.ofReal (P μm β χ A)

theorem w_empty (hR : Regime β χ) : w μm β χ (∅ : Set (Ω G)) = 0 := by
  simp [w, P_empty μm hR.hβ hR.mχ hR.hχabs]

theorem w_univ (hR : Regime β χ) : w μm β χ (univ : Set (Ω G)) = 1 := by
  simp [w, P_univ μm hR.hβ hR.mχ hR.hχabs]

theorem w_le_one (hR : Regime β χ) {A : Set (Ω G)} {s : Finset ZLink} (hA : IsLocalEvent A s) :
    w μm β χ A ≤ 1 := by
  obtain ⟨d, hd⟩ := exists_box s
  unfold w
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (P_le_one μm hR.hβ hR.mχ hR.hχabs hR.hsmall hA hd)

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem w_ne_top (A : Set (Ω G)) : w μm β χ A ≠ ⊤ := ENNReal.ofReal_ne_top

theorem toReal_w (hR : Regime β χ) {A : Set (Ω G)} {s : Finset ZLink} (hA : IsLocalEvent A s) :
    (w μm β χ A).toReal = P μm β χ A := by
  obtain ⟨d, hd⟩ := exists_box s
  exact ENNReal.toReal_ofReal (P_nonneg μm hR.hβ hR.mχ hR.hχabs hR.hsmall hA hd)

/-- Finite additivity of `w` for disjoint local events (possibly on different windows). -/
theorem w_union_disjoint (hR : Regime β χ) {A B : Set (Ω G)} {s t : Finset ZLink}
    (hA : IsLocalEvent A s) (hB : IsLocalEvent B t) (hAB : Disjoint A B) :
    w μm β χ (A ∪ B) = w μm β χ A + w μm β χ B := by
  obtain ⟨d, hd⟩ := exists_box s
  obtain ⟨d', hd'⟩ := exists_box t
  unfold w
  rw [P_union_disjoint μm hR.hβ hR.mχ hR.hχabs hR.hsmall hA hB hd hd' hAB,
    ENNReal.ofReal_add (P_nonneg μm hR.hβ hR.mχ hR.hχabs hR.hsmall hA hd)
      (P_nonneg μm hR.hβ hR.mχ hR.hχabs hR.hsmall hB hd')]

theorem w_add_w_compl (hR : Regime β χ) {A : Set (Ω G)} {s : Finset ZLink} (hA : IsLocalEvent A s) :
    w μm β χ A + w μm β χ Aᶜ = 1 := by
  rw [← w_union_disjoint μm hR hA hA.compl disjoint_compl_right, union_compl_self, w_univ μm hR]

theorem w_mono (hR : Regime β χ) {A B : Set (Ω G)} {s t : Finset ZLink}
    (hA : IsLocalEvent A s) (hB : IsLocalEvent B t) (hAB : A ⊆ B) : w μm β χ A ≤ w μm β χ B := by
  obtain ⟨d, hd⟩ := exists_box s
  obtain ⟨d', hd'⟩ := exists_box t
  exact ENNReal.ofReal_le_ofReal (P_mono μm hR.hβ hR.mχ hR.hχabs hR.hsmall hA hB hd hd' hAB)

/-- Countable additivity of `w` on one window: the Stone 64 `hasSum_P_iUnion` passed to `ℝ≥0∞`. -/
theorem w_iUnion_same (hR : Regime β χ) {Bs : ℕ → Set (Ω G)} {s : Finset ZLink}
    (hBs : ∀ n, IsLocalEvent (Bs n) s) (hdisj : Pairwise (Disjoint on Bs)) :
    w μm β χ (⋃ n, Bs n) = ∑' n, w μm β χ (Bs n) := by
  obtain ⟨d, hd⟩ := exists_box s
  have hsum := hasSum_P_iUnion μm hR.hβ hR.mχ hR.hχabs hR.hsmall hBs hd hdisj
  unfold w
  rw [← hsum.tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg
    (fun n => P_nonneg μm hR.hβ hR.mχ hR.hχabs hR.hsmall (hBs n) hd) hsum.summable

/-- The marginal of the Stone 64 values on the window `s`. -/
noncomputable def ν (hR : Regime β χ) (s : Finset ZLink) : Measure (Win G s) :=
  Measure.ofMeasurable (fun S _ => w μm β χ (cyl s S))
    (by show w μm β χ (cyl s ∅) = 0; rw [cyl_empty]; exact w_empty μm hR)
    (by
      intro S hS hdisj
      show w μm β χ (cyl s (⋃ n, S n)) = ∑' n, w μm β χ (cyl s (S n))
      rw [cyl_iUnion]
      exact w_iUnion_same μm hR (fun n => isLocalEvent_cyl s (hS n))
        (fun i j hij => (hdisj hij).preimage (proj s)))

theorem ν_apply (hR : Regime β χ) (s : Finset ZLink) {S : Set (Win G s)} (hS : MeasurableSet S) :
    ν μm hR s S = w μm β χ (cyl s S) :=
  Measure.ofMeasurable_apply S hS

theorem ν_apply_real (hR : Regime β χ) (s : Finset ZLink) {S : Set (Win G s)} (hS : MeasurableSet S) :
    (ν μm hR s S).toReal = P μm β χ (cyl s S) := by
  rw [ν_apply μm hR s hS]
  exact toReal_w μm hR (isLocalEvent_cyl s hS)

instance ν_isProbabilityMeasure (hR : Regime β χ) (s : Finset ZLink) :
    IsProbabilityMeasure (ν μm hR s) :=
  ⟨by rw [ν_apply μm hR s MeasurableSet.univ, cyl_univ, w_univ μm hR]⟩

/-- Every local event has the mass its own marginal gives to its base. -/
theorem ν_base (hR : Regime β χ) {A : Set (Ω G)} {s : Finset ZLink} (hA : IsLocalEvent A s) :
    ν μm hR s (base s A) = w μm β χ A := by
  rw [ν_apply μm hR s (measurableSet_base hA), ← eq_cyl_base hA]

end Marginal

/-! ## B — compatibility of the marginals and the conditional consequences -/

section Projective
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

omit [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem cyl_restrict₂ {s t : Finset ZLink} (hst : s ⊆ t) (S : Set (Win G s)) :
    cyl t (Finset.restrict₂ (π := fib G) hst ⁻¹' S) = cyl s S := by
  simp only [cyl_eq_preimage, proj, ← preimage_comp, Finset.restrict₂_comp_restrict]

/-- **B1.** The marginals form a projective family: restricting the law of a larger window to a
smaller one gives the law of the smaller window. -/
theorem isProjectiveMeasureFamily_ν (hR : Regime β χ) :
    IsProjectiveMeasureFamily (α := fib G) (ν μm hR) := by
  intro I J hJI
  ext S hS
  rw [Measure.map_apply (Finset.measurable_restrict₂ (π := fib G) hJI) hS, ν_apply μm hR J hS,
    ν_apply μm hR I (Finset.measurable_restrict₂ (π := fib G) hJI hS), cyl_restrict₂ hJI]

/-- **B2 (conditional).** Two projective limits of `ν` coincide. -/
theorem projectiveLimit_unique (hR : Regime β χ) {μ₁ μ₂ : Measure (Ω G)}
    (h₁ : IsProjectiveLimit μ₁ (ν μm hR)) (h₂ : IsProjectiveLimit μ₂ (ν μm hR)) : μ₁ = μ₂ :=
  h₁.unique h₂

/-- **B3 (conditional).** A projective limit of `ν` is a probability measure. -/
theorem projectiveLimit_isProbabilityMeasure (hR : Regime β χ) {μ : Measure (Ω G)}
    (h : IsProjectiveLimit μ (ν μm hR)) : IsProbabilityMeasure μ :=
  h.isProbabilityMeasure

/-- **B4 (conditional).** A projective limit of `ν` gives every local event its Stone 64 weight. -/
theorem projectiveLimit_local (hR : Regime β χ) {μ : Measure (Ω G)}
    (h : IsProjectiveLimit μ (ν μm hR)) {A : Set (Ω G)} {s : Finset ZLink} (hA : IsLocalEvent A s) :
    μ A = w μm β χ A := by
  have h1 : μ (cyl s (base s A)) = ν μm hR s (base s A) :=
    IsProjectiveLimit.measure_cylinder (α := fib G) h s (measurableSet_base hA)
  rw [← eq_cyl_base hA] at h1
  rw [h1, ν_base μm hR hA]

/-- **B5 (conditional).** Conversely, a measure giving every local event its weight is a projective
limit of `ν`. -/
theorem isProjectiveLimit_of_local (hR : Regime β χ) {μ : Measure (Ω G)}
    (h : ∀ (A : Set (Ω G)) (s : Finset ZLink), IsLocalEvent A s → μ A = w μm β χ A) :
    IsProjectiveLimit μ (ν μm hR) := by
  intro s
  ext S hS
  rw [Measure.map_apply (Finset.measurable_restrict (π := fib G) s) hS, ν_apply μm hR s hS]
  exact h _ s (isLocalEvent_cyl s hS)

end Projective

end Ext
end LocalLimit
end LatticeGauge

#print axioms LatticeGauge.LocalLimit.Ext.fib
#print axioms LatticeGauge.LocalLimit.Ext.Win
#print axioms LatticeGauge.LocalLimit.Ext.proj
#print axioms LatticeGauge.LocalLimit.Ext.proj_apply
#print axioms LatticeGauge.LocalLimit.Ext.cyl
#print axioms LatticeGauge.LocalLimit.Ext.mem_cyl
#print axioms LatticeGauge.LocalLimit.Ext.cyl_eq_preimage
#print axioms LatticeGauge.LocalLimit.Ext.cyl_iUnion
#print axioms LatticeGauge.LocalLimit.Ext.cyl_inter
#print axioms LatticeGauge.LocalLimit.Ext.cyl_compl
#print axioms LatticeGauge.LocalLimit.Ext.cyl_diff
#print axioms LatticeGauge.LocalLimit.Ext.cyl_empty
#print axioms LatticeGauge.LocalLimit.Ext.cyl_univ
#print axioms LatticeGauge.LocalLimit.Ext.proj_eq_of_agree
#print axioms LatticeGauge.LocalLimit.Ext.measurable_proj
#print axioms LatticeGauge.LocalLimit.Ext.isLocalEvent_cyl
#print axioms LatticeGauge.LocalLimit.Ext.fill
#print axioms LatticeGauge.LocalLimit.Ext.fill_of_mem
#print axioms LatticeGauge.LocalLimit.Ext.fill_of_not_mem
#print axioms LatticeGauge.LocalLimit.Ext.proj_fill
#print axioms LatticeGauge.LocalLimit.Ext.fill_proj_agree
#print axioms LatticeGauge.LocalLimit.Ext.measurable_fill
#print axioms LatticeGauge.LocalLimit.Ext.base
#print axioms LatticeGauge.LocalLimit.Ext.measurableSet_base
#print axioms LatticeGauge.LocalLimit.Ext.eq_cyl_base
#print axioms LatticeGauge.LocalLimit.Ext.isLocalEvent_iff_exists_cyl
#print axioms LatticeGauge.LocalLimit.Ext.loc_iff_mem_measurableCylinders
#print axioms LatticeGauge.LocalLimit.Ext.generateFrom_loc
#print axioms LatticeGauge.LocalLimit.Ext.Regime
#print axioms LatticeGauge.LocalLimit.Ext.w
#print axioms LatticeGauge.LocalLimit.Ext.w_empty
#print axioms LatticeGauge.LocalLimit.Ext.w_univ
#print axioms LatticeGauge.LocalLimit.Ext.w_le_one
#print axioms LatticeGauge.LocalLimit.Ext.w_ne_top
#print axioms LatticeGauge.LocalLimit.Ext.toReal_w
#print axioms LatticeGauge.LocalLimit.Ext.w_union_disjoint
#print axioms LatticeGauge.LocalLimit.Ext.w_add_w_compl
#print axioms LatticeGauge.LocalLimit.Ext.w_mono
#print axioms LatticeGauge.LocalLimit.Ext.w_iUnion_same
#print axioms LatticeGauge.LocalLimit.Ext.ν
#print axioms LatticeGauge.LocalLimit.Ext.ν_apply
#print axioms LatticeGauge.LocalLimit.Ext.ν_apply_real
#print axioms LatticeGauge.LocalLimit.Ext.ν_isProbabilityMeasure
#print axioms LatticeGauge.LocalLimit.Ext.ν_base
#print axioms LatticeGauge.LocalLimit.Ext.cyl_restrict₂
#print axioms LatticeGauge.LocalLimit.Ext.isProjectiveMeasureFamily_ν
#print axioms LatticeGauge.LocalLimit.Ext.projectiveLimit_unique
#print axioms LatticeGauge.LocalLimit.Ext.projectiveLimit_isProbabilityMeasure
#print axioms LatticeGauge.LocalLimit.Ext.projectiveLimit_local
#print axioms LatticeGauge.LocalLimit.Ext.isProjectiveLimit_of_local
