/-
# Stone 65 (II) — The Carathéodory extension of the local law and the covering criterion

Scientific architecture: GPT Astra / Can (tape 65-A, feasibility; tape 65-L, construction).
Construction: Claude Fable 5.1 (Claude Code), promoted from the feasibility file `S65_Extension.lean`
(gate 65-A, 2026-12-17). Base: commit 465911cca8bee600cb3a301a08a70068d2f22e0a (Version 64).

## The question

Can the existence of a probability on `Ω G` with the Stone 64 values on all local events be reduced to one
inequality about countable covers, without assuming that such a probability exists?

## The statement

* `Loc A := ∃ s, IsLocalEvent A s`, closed under `∩`, `∪`, complement, difference and finite unions
  (`loc_biUnion`). `q μm β χ A := if Loc A then w A else ⊤` (a covering cost, not a probability):
  `q_empty`, `q_univ`, `q_split` (the Carathéodory inequality along every local event).
* `w_union_le`, **`w_biUnion_le`** and **`one_le_sum_w_of_finite_cover`**: finite subadditivity of the local
  weights; a finite family of local events covering `Ω G` has total weight at least `1`.
* `mstar := OuterMeasure.ofFunction q`; `carath_of_loc`, `pi_le_caratheodory` (the product σ-algebra is
  Carathéodory-measurable); **`lam := mstar.toMeasure …`**, `lam_apply`, `lam_le_w` (an upper bound on local events;
  mass may be lost at this stage).
* **`Cover μm β χ`**: every countable family of local events covering `Ω G` has total weight at least `1` (no
  disjointness, no common window). Under `Cover`: `one_le_mstar_univ`, `lam_univ = 1`, `lam_isProbabilityMeasure`,
  **`lam_loc : lam A = w A`** on local events, **`isProjectiveLimit_lam`**.
* `cover_of_projectiveLimit` and **`cover_iff_exists_projectiveLimit`**: `Cover` is equivalent to the existence of a
  projective limit of the marginals. This is a criterion; it does not prove `Cover`.

## What is and is not claimed

The existence question is reduced exactly to `Cover`; `Cover` is not assumed anywhere in this module and is proved in
Stone 65 (III) under a measurable code or for a standard Borel group. `lam` is a measure on the product σ-algebra for
every `G`; it is called a probability only under `Cover`. No Gibbs or DLR property, no uniqueness of a state, no
spectral gap, no continuum limit.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import LatticeGauge.LocalWindowMarginals

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatticeGauge
namespace LocalLimit
namespace Ext

section Loc
variable {G : Type*} [MeasurableSpace G]

/-- A local event: local on some finite window. -/
def Loc (A : Set (Ω G)) : Prop := ∃ s : Finset ZLink, IsLocalEvent A s

theorem Loc.measurableSet {A : Set (Ω G)} (h : Loc A) : MeasurableSet A := h.choose_spec.measurable

theorem loc_empty : Loc (∅ : Set (Ω G)) := ⟨∅, IsLocalEvent.empty ∅⟩

theorem loc_univ : Loc (univ : Set (Ω G)) := ⟨∅, IsLocalEvent.univ ∅⟩

theorem Loc.inter {A B : Set (Ω G)} (hA : Loc A) (hB : Loc B) : Loc (A ∩ B) := by
  obtain ⟨s, hs⟩ := hA; obtain ⟨t, ht⟩ := hB; exact ⟨s ∪ t, hs.inter ht⟩

theorem Loc.union {A B : Set (Ω G)} (hA : Loc A) (hB : Loc B) : Loc (A ∪ B) := by
  obtain ⟨s, hs⟩ := hA; obtain ⟨t, ht⟩ := hB; exact ⟨s ∪ t, hs.union ht⟩

theorem Loc.compl {A : Set (Ω G)} (hA : Loc A) : Loc Aᶜ := by
  obtain ⟨s, hs⟩ := hA; exact ⟨s, hs.compl⟩

theorem Loc.diff {A B : Set (Ω G)} (hA : Loc A) (hB : Loc B) : Loc (A \ B) := hA.inter hB.compl

theorem loc_biUnion {As : ℕ → Set (Ω G)} (t : Finset ℕ) (h : ∀ n ∈ t, Loc (As n)) :
    Loc (⋃ n ∈ t, As n) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using loc_empty
  | insert hat ih =>
    rename_i a t
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a t)).union
      (ih fun n hn => h n (Finset.mem_insert_of_mem hn))

end Loc

section Carath
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-- The covering cost: the Stone 64 weight on local events, `⊤` on every other set. `⊤` is a
cost, not a probability. -/
noncomputable def q (β : ℝ) (χ : G → ℝ) (A : Set (Ω G)) : ℝ≥0∞ :=
  open scoped Classical in if Loc A then w μm β χ A else ⊤

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem q_of_loc {A : Set (Ω G)} (hA : Loc A) : q μm β χ A = w μm β χ A := by
  simp [q, hA]

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem q_of_not_loc {A : Set (Ω G)} (hA : ¬ Loc A) : q μm β χ A = ⊤ := by
  simp [q, hA]

theorem q_empty (hR : Regime β χ) : q μm β χ (∅ : Set (Ω G)) = 0 := by
  rw [q_of_loc μm loc_empty, w_empty μm hR]

theorem q_univ (hR : Regime β χ) : q μm β χ (univ : Set (Ω G)) = 1 := by
  rw [q_of_loc μm loc_univ, w_univ μm hR]

/-- Finite additivity of `w` on local events, in the `Loc` form. -/
theorem w_union_disjoint' (hR : Regime β χ) {A B : Set (Ω G)} (hA : Loc A) (hB : Loc B)
    (hAB : Disjoint A B) : w μm β χ (A ∪ B) = w μm β χ A + w μm β χ B := by
  obtain ⟨s, hs⟩ := hA; obtain ⟨t, ht⟩ := hB
  exact w_union_disjoint μm hR hs ht hAB

theorem w_mono' (hR : Regime β χ) {A B : Set (Ω G)} (hA : Loc A) (hB : Loc B) (hAB : A ⊆ B) :
    w μm β χ A ≤ w μm β χ B := by
  obtain ⟨s, hs⟩ := hA; obtain ⟨t, ht⟩ := hB
  exact w_mono μm hR hs ht hAB

/-- Subadditivity of `w` for two local events, overlapping or not. -/
theorem w_union_le (hR : Regime β χ) {A B : Set (Ω G)} (hA : Loc A) (hB : Loc B) :
    w μm β χ (A ∪ B) ≤ w μm β χ A + w μm β χ B := by
  have h1 : A ∪ B = A ∪ (B \ A) := (union_diff_self).symm
  rw [h1, w_union_disjoint' μm hR hA (hB.diff hA) disjoint_sdiff_self_right]
  exact add_le_add le_rfl (w_mono' μm hR (hB.diff hA) hB diff_subset)

/-- **D0 (finite subadditivity).** A finite union of local events costs at most the sum. -/
theorem w_biUnion_le (hR : Regime β χ) {As : ℕ → Set (Ω G)} (t : Finset ℕ)
    (h : ∀ n ∈ t, Loc (As n)) : w μm β χ (⋃ n ∈ t, As n) ≤ ∑ n ∈ t, w μm β χ (As n) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [w_empty μm hR]
  | insert hat ih =>
    rename_i a t
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    exact (w_union_le μm hR (h a (Finset.mem_insert_self a t))
      (loc_biUnion t fun n hn => h n (Finset.mem_insert_of_mem hn))).trans
      (add_le_add le_rfl (ih fun n hn => h n (Finset.mem_insert_of_mem hn)))

/-- **D0.** A finite family of local events covering `Ω` has total weight at least `1`. -/
theorem one_le_sum_w_of_finite_cover (hR : Regime β χ) {As : ℕ → Set (Ω G)} (t : Finset ℕ)
    (h : ∀ n ∈ t, Loc (As n)) (hcov : (univ : Set (Ω G)) ⊆ ⋃ n ∈ t, As n) :
    1 ≤ ∑ n ∈ t, w μm β χ (As n) := by
  have hU : (⋃ n ∈ t, As n) = univ := univ_subset_iff.mp hcov
  calc (1 : ℝ≥0∞) = w μm β χ (univ : Set (Ω G)) := (w_univ μm hR).symm
    _ = w μm β χ (⋃ n ∈ t, As n) := by rw [hU]
    _ ≤ ∑ n ∈ t, w μm β χ (As n) := w_biUnion_le μm hR t h

/-- The Carathéodory splitting inequality of `q` along a local event, for every test set. -/
theorem q_split (hR : Regime β χ) {A : Set (Ω G)} (hA : Loc A) (T : Set (Ω G)) :
    q μm β χ (T ∩ A) + q μm β χ (T \ A) ≤ q μm β χ T := by
  by_cases hT : Loc T
  · rw [q_of_loc μm hT, q_of_loc μm (hT.inter hA), q_of_loc μm (hT.diff hA),
      ← w_union_disjoint' μm hR (hT.inter hA) (hT.diff hA) disjoint_sdiff_inter.symm,
      inter_union_diff]
  · rw [q_of_not_loc μm hT]; exact le_top

/-- The outer measure of the covering cost. -/
noncomputable def mstar (hR : Regime β χ) : OuterMeasure (Ω G) :=
  OuterMeasure.ofFunction (q μm β χ) (q_empty μm hR)

theorem mstar_le_q (hR : Regime β χ) (A : Set (Ω G)) : mstar μm hR A ≤ q μm β χ A :=
  OuterMeasure.ofFunction_le A

theorem mstar_le_w (hR : Regime β χ) {A : Set (Ω G)} (hA : Loc A) : mstar μm hR A ≤ w μm β χ A :=
  (mstar_le_q μm hR A).trans (le_of_eq (q_of_loc μm hA))

/-- Every local event is Carathéodory-measurable for `mstar`. -/
theorem carath_of_loc (hR : Regime β χ) {A : Set (Ω G)} (hA : Loc A) :
    MeasurableSet[(mstar μm hR).caratheodory] A :=
  OuterMeasure.ofFunction_caratheodory (fun T => q_split μm hR hA T)

/-- The product σ-algebra is contained in the Carathéodory σ-algebra of `mstar`. -/
theorem pi_le_caratheodory (hR : Regime β χ) :
    (inferInstance : MeasurableSpace (Ω G)) ≤ (mstar μm hR).caratheodory := by
  show MeasurableSpace.pi ≤ _
  rw [← generateFrom_loc]
  exact MeasurableSpace.generateFrom_le fun A hA => carath_of_loc μm hR hA

/-- **C2.** The Carathéodory measure of the covering cost. It may lose mass; nothing is asserted
about `lam univ` until the covering inequality is available. -/
noncomputable def lam (hR : Regime β χ) : Measure (Ω G) :=
  (mstar μm hR).toMeasure (pi_le_caratheodory μm hR)

theorem lam_apply (hR : Regime β χ) {A : Set (Ω G)} (hA : MeasurableSet A) :
    lam μm hR A = mstar μm hR A :=
  toMeasure_apply _ _ hA

theorem lam_le_w (hR : Regime β χ) {A : Set (Ω G)} (hA : Loc A) : lam μm hR A ≤ w μm β χ A := by
  rw [lam_apply μm hR hA.measurableSet]; exact mstar_le_w μm hR hA

/-! ## C3 — the covering inequality -/

/-- **Cover.** Every countable family of local events covering `Ω` has total weight at least `1`.
No disjointness and no common window are required. -/
def Cover (β : ℝ) (χ : G → ℝ) : Prop :=
  ∀ As : ℕ → Set (Ω G), (∀ n, Loc (As n)) → (univ : Set (Ω G)) ⊆ ⋃ n, As n →
    1 ≤ ∑' n, w μm β χ (As n)

theorem one_le_mstar_univ (hR : Regime β χ) (hC : Cover μm β χ) :
    1 ≤ mstar μm hR (univ : Set (Ω G)) := by
  unfold mstar
  rw [OuterMeasure.ofFunction_apply]
  refine le_iInf₂ fun t ht => ?_
  by_cases hall : ∀ n, Loc (t n)
  · calc (1 : ℝ≥0∞) ≤ ∑' n, w μm β χ (t n) := hC t hall ht
      _ = ∑' n, q μm β χ (t n) := tsum_congr fun n => (q_of_loc μm (hall n)).symm
  · push_neg at hall
    obtain ⟨n, hn⟩ := hall
    calc (1 : ℝ≥0∞) ≤ ⊤ := le_top
      _ = q μm β χ (t n) := (q_of_not_loc μm hn).symm
      _ ≤ ∑' n, q μm β χ (t n) := ENNReal.le_tsum n

theorem lam_univ (hR : Regime β χ) (hC : Cover μm β χ) : lam μm hR (univ : Set (Ω G)) = 1 := by
  apply le_antisymm
  · exact (lam_le_w μm hR loc_univ).trans (le_of_eq (w_univ μm hR))
  · rw [lam_apply μm hR MeasurableSet.univ]; exact one_le_mstar_univ μm hR hC

theorem lam_isProbabilityMeasure (hR : Regime β χ) (hC : Cover μm β χ) :
    IsProbabilityMeasure (lam μm hR) :=
  ⟨lam_univ μm hR hC⟩

/-- Under `Cover`, the Carathéodory measure gives every local event exactly its Stone 64 weight:
the two upper bounds for `A` and `Aᶜ` add up to `1` on both sides. -/
theorem lam_loc (hR : Regime β χ) (hC : Cover μm β χ) {A : Set (Ω G)} (hA : Loc A) :
    lam μm hR A = w μm β χ A := by
  obtain ⟨s, hs⟩ := hA
  have h1 : lam μm hR A ≤ w μm β χ A := lam_le_w μm hR ⟨s, hs⟩
  have h2 : lam μm hR Aᶜ ≤ w μm β χ Aᶜ := lam_le_w μm hR ⟨s, hs.compl⟩
  have hsum : lam μm hR A + lam μm hR Aᶜ = 1 := by
    rw [measure_add_measure_compl hs.measurable, lam_univ μm hR hC]
  have wsum : w μm β χ A + w μm β χ Aᶜ = 1 := w_add_w_compl μm hR hs
  by_contra hne
  have hlt : lam μm hR A < w μm β χ A := lt_of_le_of_ne h1 hne
  have : lam μm hR A + lam μm hR Aᶜ < w μm β χ A + w μm β χ Aᶜ :=
    ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (w_ne_top μm Aᶜ) h2) hlt h2
  rw [hsum, wsum] at this
  exact lt_irrefl _ this

/-- **C3.** Under `Cover`, `lam` is a projective limit of the marginals. -/
theorem isProjectiveLimit_lam (hR : Regime β χ) (hC : Cover μm β χ) :
    IsProjectiveLimit (lam μm hR) (ν μm hR) :=
  isProjectiveLimit_of_local μm hR fun _ s hA => lam_loc μm hR hC ⟨s, hA⟩

/-- **C4.** Conversely, a projective limit forces the covering inequality. -/
theorem cover_of_projectiveLimit (hR : Regime β χ) {μ : Measure (Ω G)}
    (h : IsProjectiveLimit μ (ν μm hR)) : Cover μm β χ := by
  intro As hAs hcov
  haveI : IsProbabilityMeasure μ := projectiveLimit_isProbabilityMeasure μm hR h
  calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
    _ ≤ μ (⋃ n, As n) := measure_mono hcov
    _ ≤ ∑' n, μ (As n) := measure_iUnion_le As
    _ = ∑' n, w μm β χ (As n) := tsum_congr fun n => by
        obtain ⟨s, hs⟩ := hAs n
        exact projectiveLimit_local μm hR h hs

/-- **C (criterion).** The covering inequality is equivalent to the existence of a projective
limit of the Stone 64 marginals. This is a criterion; it does not prove `Cover`. -/
theorem cover_iff_exists_projectiveLimit (hR : Regime β χ) :
    Cover μm β χ ↔ ∃ μ : Measure (Ω G), IsProjectiveLimit μ (ν μm hR) :=
  ⟨fun hC => ⟨lam μm hR, isProjectiveLimit_lam μm hR hC⟩,
   fun ⟨_, h⟩ => cover_of_projectiveLimit μm hR h⟩

end Carath

end Ext
end LocalLimit
end LatticeGauge

#print axioms LatticeGauge.LocalLimit.Ext.Loc
#print axioms LatticeGauge.LocalLimit.Ext.Loc.measurableSet
#print axioms LatticeGauge.LocalLimit.Ext.loc_empty
#print axioms LatticeGauge.LocalLimit.Ext.loc_univ
#print axioms LatticeGauge.LocalLimit.Ext.Loc.inter
#print axioms LatticeGauge.LocalLimit.Ext.Loc.union
#print axioms LatticeGauge.LocalLimit.Ext.Loc.compl
#print axioms LatticeGauge.LocalLimit.Ext.Loc.diff
#print axioms LatticeGauge.LocalLimit.Ext.loc_biUnion
#print axioms LatticeGauge.LocalLimit.Ext.q
#print axioms LatticeGauge.LocalLimit.Ext.q_of_loc
#print axioms LatticeGauge.LocalLimit.Ext.q_of_not_loc
#print axioms LatticeGauge.LocalLimit.Ext.q_empty
#print axioms LatticeGauge.LocalLimit.Ext.q_univ
#print axioms LatticeGauge.LocalLimit.Ext.w_union_disjoint'
#print axioms LatticeGauge.LocalLimit.Ext.w_mono'
#print axioms LatticeGauge.LocalLimit.Ext.w_union_le
#print axioms LatticeGauge.LocalLimit.Ext.w_biUnion_le
#print axioms LatticeGauge.LocalLimit.Ext.one_le_sum_w_of_finite_cover
#print axioms LatticeGauge.LocalLimit.Ext.q_split
#print axioms LatticeGauge.LocalLimit.Ext.mstar
#print axioms LatticeGauge.LocalLimit.Ext.mstar_le_q
#print axioms LatticeGauge.LocalLimit.Ext.mstar_le_w
#print axioms LatticeGauge.LocalLimit.Ext.carath_of_loc
#print axioms LatticeGauge.LocalLimit.Ext.pi_le_caratheodory
#print axioms LatticeGauge.LocalLimit.Ext.lam
#print axioms LatticeGauge.LocalLimit.Ext.lam_apply
#print axioms LatticeGauge.LocalLimit.Ext.lam_le_w
#print axioms LatticeGauge.LocalLimit.Ext.Cover
#print axioms LatticeGauge.LocalLimit.Ext.one_le_mstar_univ
#print axioms LatticeGauge.LocalLimit.Ext.lam_univ
#print axioms LatticeGauge.LocalLimit.Ext.lam_isProbabilityMeasure
#print axioms LatticeGauge.LocalLimit.Ext.lam_loc
#print axioms LatticeGauge.LocalLimit.Ext.isProjectiveLimit_lam
#print axioms LatticeGauge.LocalLimit.Ext.cover_of_projectiveLimit
#print axioms LatticeGauge.LocalLimit.Ext.cover_iff_exists_projectiveLimit
