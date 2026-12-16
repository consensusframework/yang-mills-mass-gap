/-
# Stone 64 (V) — Local events: the limit probability, finite additivity, continuity at `∅`
# and countable additivity on a common support

Scientific architecture: GPT Astra / Can (tape 64-A, feasibility; tape 64-L, construction).
Construction: Claude Fable 5.1 (Claude Code), promoted from the feasibility file `S64G_Events.lean`
(gate 64-A, 2026-12-16). Base: commit 509d79a3b75317bcdf9a197994815d8401d08571 (Version 63).

## The question

Does the limit functional of Stone 64 (III) define a probability of local events, and how far does its additivity reach?

## The statement

* `ind A := A.indicator 1`; `IsLocalEvent A s`: `A` is measurable and membership depends only on the links of `s`;
  `isLocal_ind : IsLocal (ind A) s 1`; closure under complement, union, intersection and countable unions on a
  common support (`IsLocalEvent.compl`, `.union`, `.inter`, `.iUnion_cond`, `.iUnion`), and `IsLocalEvent.mono`.
* `P μm β χ A := ω μm β χ (ind A)`. In the regime `0 ≤ β ≤ 1/40000`, `χ` measurable, `|χ| ≤ 1`, for local events in
  boxes: `P_empty`, `P_univ`, `P_nonneg`, `P_le_one`, `P_mono`, `P_compl`, and **`P_union_disjoint`** (finite additivity;
  the two events may have different finite supports).
* **`tendsto_A_ind_antitone_empty`**: at a fixed volume `L`, for measurable `B_n ↓ ∅`, `A_L (ind B_n) → 0`
  (dominated convergence, dominant `gibbsWeight`).
* **`tendsto_P_antitone_empty`**: for `B_n ↓ ∅` all local on **one** support `s` in a box, `P (B_n) → 0`
  (a volume `2(R+d)+2` fixed first, the uniform error of Stone 64 (III), then the dominated limit).
* `U_lt`, `tail` and their combinatorics; `P_U_lt`; **`hasSum_P_iUnion`**: for pairwise disjoint `B_n` all local on
  **one** support `s` in a box, `HasSum (fun n => P (B_n)) (P (⋃ n, B_n))`.

## What is and is not claimed

Finite additivity between two local events, and countable additivity only for sequences with a common finite support;
a finite union of supports is covered when it fits in one `s`. No `MeasureTheory.Measure` on `Ω G` is constructed, no
σ-algebra is identified, no extension to supports growing without bound, no marginal law, no DLR state, no uniqueness,
no spectral gap, no continuum limit.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import Mathlib
import LatticeGauge.LocalObservableDomain
import LatticeGauge.LocalWindowComparison
import LatticeGauge.LocalExpectationLimit

open MeasureTheory Filter Topology

namespace LatticeGauge
namespace LocalLimit

open SquareCorrelation

/-! ## G1 — local events and their indicators -/

section Indicators
variable {G : Type*}

/-- The indicator observable of an event. -/
noncomputable def ind (A : Set (Ω G)) : Ω G → ℝ := A.indicator 1

theorem ind_of_mem {A : Set (Ω G)} {U : Ω G} (h : U ∈ A) : ind A U = 1 := by
  unfold ind; rw [Set.indicator_of_mem h]; rfl

theorem ind_of_not_mem {A : Set (Ω G)} {U : Ω G} (h : U ∉ A) : ind A U = 0 := by
  unfold ind; rw [Set.indicator_of_not_mem h]

theorem ind_nonneg (A : Set (Ω G)) (U : Ω G) : 0 ≤ ind A U :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) U

theorem abs_ind_le_one (A : Set (Ω G)) (U : Ω G) : |ind A U| ≤ 1 := by
  by_cases h : U ∈ A
  · rw [ind_of_mem h]; norm_num
  · rw [ind_of_not_mem h]; norm_num

theorem ind_empty : ind (∅ : Set (Ω G)) = fun _ => 0 := by
  funext U; unfold ind; simp

theorem ind_univ : ind (Set.univ : Set (Ω G)) = fun _ => 1 := by
  funext U; unfold ind; simp

theorem ind_union_of_disjoint {A B : Set (Ω G)} (h : Disjoint A B) :
    ind (A ∪ B) = fun U => ind A U + ind B U := by
  unfold ind
  exact Set.indicator_union_of_disjoint h 1

theorem ind_add_ind_compl (A : Set (Ω G)) : (fun U => ind A U + ind Aᶜ U) = fun _ => 1 := by
  funext U
  exact Set.indicator_self_add_compl_apply A (1 : Ω G → ℝ) U

theorem ind_le_ind_of_subset {A B : Set (Ω G)} (h : A ⊆ B) (U : Ω G) : ind A U ≤ ind B U :=
  Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) U

end Indicators

section LocalEvents
variable {G : Type*} [MeasurableSpace G]

/-- A local event: measurable, and membership depends only on the links in `s`. -/
structure IsLocalEvent (A : Set (Ω G)) (s : Finset ZLink) : Prop where
  measurable : MeasurableSet A
  depends : ∀ U V : Ω G, (∀ l ∈ s, U l = V l) → (U ∈ A ↔ V ∈ A)

theorem measurable_ind {A : Set (Ω G)} (hA : MeasurableSet A) : Measurable (ind A) :=
  measurable_one.indicator hA

theorem isLocal_ind {A : Set (Ω G)} {s : Finset ZLink} (hA : IsLocalEvent A s) : IsLocal (ind A) s 1 where
  measurable := measurable_ind hA.measurable
  nonneg := zero_le_one
  bound := abs_ind_le_one A
  depends U V h := by
    by_cases hU : U ∈ A
    · rw [ind_of_mem hU, ind_of_mem ((hA.depends U V h).mp hU)]
    · rw [ind_of_not_mem hU, ind_of_not_mem (fun hV => hU ((hA.depends U V h).mpr hV))]

theorem IsLocalEvent.mono {A : Set (Ω G)} {s t : Finset ZLink} (hA : IsLocalEvent A s) (hst : s ⊆ t) :
    IsLocalEvent A t :=
  ⟨hA.measurable, fun U V h => hA.depends U V (fun l hl => h l (hst hl))⟩

theorem IsLocalEvent.empty (s : Finset ZLink) : IsLocalEvent (∅ : Set (Ω G)) s :=
  ⟨MeasurableSet.empty, fun _ _ _ => Iff.rfl⟩

theorem IsLocalEvent.univ (s : Finset ZLink) : IsLocalEvent (Set.univ : Set (Ω G)) s :=
  ⟨MeasurableSet.univ, fun _ _ _ => Iff.rfl⟩

theorem IsLocalEvent.compl {A : Set (Ω G)} {s : Finset ZLink} (hA : IsLocalEvent A s) : IsLocalEvent Aᶜ s :=
  ⟨hA.measurable.compl, fun U V h => by simp only [Set.mem_compl_iff]; rw [hA.depends U V h]⟩

theorem IsLocalEvent.union {A B : Set (Ω G)} {s t : Finset ZLink} (hA : IsLocalEvent A s) (hB : IsLocalEvent B t) :
    IsLocalEvent (A ∪ B) (s ∪ t) :=
  ⟨hA.measurable.union hB.measurable, fun U V h => by
    simp only [Set.mem_union]
    rw [hA.depends U V (fun l hl => h l (Finset.mem_union_left _ hl)),
      hB.depends U V (fun l hl => h l (Finset.mem_union_right _ hl))]⟩

theorem IsLocalEvent.inter {A B : Set (Ω G)} {s t : Finset ZLink} (hA : IsLocalEvent A s) (hB : IsLocalEvent B t) :
    IsLocalEvent (A ∩ B) (s ∪ t) :=
  ⟨hA.measurable.inter hB.measurable, fun U V h => by
    simp only [Set.mem_inter_iff]
    rw [hA.depends U V (fun l hl => h l (Finset.mem_union_left _ hl)),
      hB.depends U V (fun l hl => h l (Finset.mem_union_right _ hl))]⟩

/-- Countable unions (restricted by a predicate) of local events on a common support. -/
theorem IsLocalEvent.iUnion_cond {ι : Type*} [Countable ι] {Bs : ι → Set (Ω G)} {s : Finset ZLink}
    (p : ι → Prop) (h : ∀ i, IsLocalEvent (Bs i) s) : IsLocalEvent (⋃ i, ⋃ (_ : p i), Bs i) s :=
  ⟨MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (h i).measurable, fun U V hUV => by
    simp only [Set.mem_iUnion]
    exact exists_congr fun i => exists_congr fun _ => (h i).depends U V hUV⟩

theorem IsLocalEvent.iUnion {Bs : ℕ → Set (Ω G)} {s : Finset ZLink} (h : ∀ n, IsLocalEvent (Bs n) s) :
    IsLocalEvent (⋃ n, Bs n) s :=
  ⟨MeasurableSet.iUnion fun n => (h n).measurable, fun U V hUV => by
    simp only [Set.mem_iUnion]
    exact exists_congr fun n => (h n).depends U V hUV⟩

end LocalEvents

/-! ## G2 — the limit probability and its finite additivity -/

section Probability
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure μm] in
/-- `P(A) := ω(1_A)`. -/
noncomputable def P (β : ℝ) (χ : G → ℝ) (A : Set (Ω G)) : ℝ := ω μm β χ (ind A)

theorem P_empty {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1) :
    P μm β χ (∅ : Set (Ω G)) = 0 := by
  unfold P; rw [ind_empty]; exact ω_const μm hβ mχ hχabs 0

theorem P_univ {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1) :
    P μm β χ (Set.univ : Set (Ω G)) = 1 := by
  unfold P; rw [ind_univ]; exact ω_one μm hβ mχ hχabs

theorem P_nonneg {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {A : Set (Ω G)} {s : Finset ZLink} (hA : IsLocalEvent A s)
    {d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) : 0 ≤ P μm β χ A :=
  ω_nonneg μm hβ mχ hχabs hsmall (isLocal_ind hA) hs (ind_nonneg A)

theorem P_le_one {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {A : Set (Ω G)} {s : Finset ZLink} (hA : IsLocalEvent A s)
    {d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) : P μm β χ A ≤ 1 :=
  (abs_le.mp (abs_ω_le μm hβ mχ hχabs hsmall (isLocal_ind hA) hs)).2

/-- **G2 — finite additivity.** -/
theorem P_union_disjoint {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {A B : Set (Ω G)} {s t : Finset ZLink} (hA : IsLocalEvent A s)
    (hB : IsLocalEvent B t) {d d' : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (ht : ∀ l ∈ t, InBoxZ d' l)
    (hAB : Disjoint A B) : P μm β χ (A ∪ B) = P μm β χ A + P μm β χ B := by
  unfold P
  rw [← ω_add μm hβ mχ hχabs hsmall (isLocal_ind hA) (isLocal_ind hB) hs ht, ind_union_of_disjoint hAB]

/-- Complements. -/
theorem P_compl {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {A : Set (Ω G)} {s : Finset ZLink} (hA : IsLocalEvent A s)
    {d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) : P μm β χ Aᶜ = 1 - P μm β χ A := by
  have h := ω_add μm hβ mχ hχabs hsmall (isLocal_ind hA) (isLocal_ind hA.compl) hs hs
  rw [ind_add_ind_compl, ω_one μm hβ mχ hχabs] at h
  unfold P
  linarith

/-- Monotonicity. -/
theorem P_mono {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {A B : Set (Ω G)} {s t : Finset ZLink} (hA : IsLocalEvent A s)
    (hB : IsLocalEvent B t) {d d' : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (ht : ∀ l ∈ t, InBoxZ d' l)
    (hAB : A ⊆ B) : P μm β χ A ≤ P μm β χ B :=
  ω_mono μm hβ mχ hχabs hsmall (isLocal_ind hA) (isLocal_ind hB) hs ht (ind_le_ind_of_subset hAB)

end Probability

/-! ## G3 — continuity at `∅` -/

section Continuity
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

/-- At fixed volume, the means of a decreasing sequence of events with empty intersection tend to `0`
    (dominated convergence, dominated by the Gibbs weight). -/
theorem tendsto_A_ind_antitone_empty (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) {Bs : ℕ → Set (Ω G)} (hBs : ∀ n, MeasurableSet (Bs n))
    (hanti : Antitone Bs) (hempty : ⋂ n, Bs n = ∅) :
    Tendsto (fun n => A μm L β χ (ind (Bs n))) atTop (𝓝 0) := by
  have key : Tendsto (fun n => ∫ U, pull L (ind (Bs n)) U * gibbsWeight β χ U ∂(configMeasure μm L)) atTop
      (𝓝 (∫ _U : Config L G, (0 : ℝ) ∂(configMeasure μm L))) := by
    refine tendsto_integral_of_dominated_convergence (fun U => gibbsWeight β χ U) ?_ ?_ ?_ ?_
    · intro n
      exact ((measurable_pull (measurable_ind (hBs n))).mul (measurable_gibbsWeight mχ β)).aestronglyMeasurable
    · exact integrable_gibbsWeight (N := L) μm mχ hβ (chi_le_one hχabs)
    · intro n
      refine ae_of_all _ (fun U => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gibbsWeight_pos β χ U)]
      exact mul_le_of_le_one_left (gibbsWeight_pos β χ U).le (abs_pull_le (abs_ind_le_one (Bs n)) U)
    · refine ae_of_all _ (fun U => ?_)
      have hex : ∃ N, per L U ∉ Bs N := by
        by_contra hcon
        push_neg at hcon
        have hmem : per L U ∈ ⋂ n, Bs n := Set.mem_iInter.mpr hcon
        rw [hempty] at hmem
        exact hmem
      obtain ⟨N, hN⟩ := hex
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
      have hnot : per L U ∉ Bs n := fun hmem => hN (hanti hn hmem)
      simp only [pull, ind, Set.indicator_of_not_mem hnot, zero_mul]
  rw [integral_zero] at key
  have := key.div_const (realZ (N := L) μm β χ)
  rw [zero_div] at this
  exact this

/-- **G3 — continuity at `∅`:** a decreasing sequence of local events on a common support with empty
    intersection has `P(B_n) → 0`. -/
theorem tendsto_P_antitone_empty {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {Bs : ℕ → Set (Ω G)} {s : Finset ZLink} (hBs : ∀ n, IsLocalEvent (Bs n) s)
    {d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (hanti : Antitone Bs) (hempty : ⋂ n, Bs n = ∅) :
    Tendsto (fun n => P μm β χ (Bs n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_R_of_pos64 zero_le_one s.card (half_pos hε)
  haveI : NeZero (2 * (R + d) + 2) := ⟨by omega⟩
  have hAM := tendsto_A_ind_antitone_empty μm (2 * (R + d) + 2) hβ mχ hχabs (fun n => (hBs n).measurable)
    hanti hempty
  rw [Metric.tendsto_atTop] at hAM
  obtain ⟨N, hN⟩ := hAM (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have h1 := abs_A_sub_ω_le μm hβ mχ hχabs hsmall (isLocal_ind (hBs n)) hs (le_refl (2 * (R + d) + 2))
  have h2 := hN n hn
  rw [Real.dist_eq, sub_zero] at h2
  unfold P
  calc |ω μm β χ (ind (Bs n))|
      = |A μm (2 * (R + d) + 2) β χ (ind (Bs n))
          - (A μm (2 * (R + d) + 2) β χ (ind (Bs n)) - ω μm β χ (ind (Bs n)))| := by rw [sub_sub_cancel]
    _ ≤ |A μm (2 * (R + d) + 2) β χ (ind (Bs n))|
          + |A μm (2 * (R + d) + 2) β χ (ind (Bs n)) - ω μm β χ (ind (Bs n))| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 (lt_of_le_of_lt h1 hR)
    _ = ε := by ring

end Continuity

/-! ## G4 — countable additivity on a common support -/

section Countable
variable {G : Type*}

/-- The union of the first `N` events. -/
def U_lt (Bs : ℕ → Set (Ω G)) (N : ℕ) : Set (Ω G) := ⋃ n, ⋃ (_ : n < N), Bs n
/-- The union of the events from `N` on. -/
def tail (Bs : ℕ → Set (Ω G)) (N : ℕ) : Set (Ω G) := ⋃ n, ⋃ (_ : N ≤ n), Bs n

theorem U_lt_zero (Bs : ℕ → Set (Ω G)) : U_lt Bs 0 = ∅ := by
  ext U; simp [U_lt]

theorem U_lt_succ (Bs : ℕ → Set (Ω G)) (N : ℕ) : U_lt Bs (N + 1) = U_lt Bs N ∪ Bs N := by
  ext U
  simp only [U_lt, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro ⟨n, hn, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
    · exact Or.inl ⟨n, hn, h⟩
    · exact Or.inr h
  · rintro (⟨n, hn, h⟩ | h)
    · exact ⟨n, Nat.lt_succ_of_lt hn, h⟩
    · exact ⟨N, Nat.lt_succ_self N, h⟩

theorem disjoint_U_lt {Bs : ℕ → Set (Ω G)} (hdisj : Pairwise (Disjoint on Bs)) (N : ℕ) :
    Disjoint (U_lt Bs N) (Bs N) := by
  rw [Set.disjoint_left]
  intro U hU hUN
  simp only [U_lt, Set.mem_iUnion] at hU
  obtain ⟨n, hn, hUn⟩ := hU
  exact Set.disjoint_left.mp (hdisj (ne_of_lt hn)) hUn hUN

theorem iUnion_eq_U_lt_union_tail (Bs : ℕ → Set (Ω G)) (N : ℕ) : (⋃ n, Bs n) = U_lt Bs N ∪ tail Bs N := by
  ext U
  simp only [U_lt, tail, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro ⟨n, h⟩
    rcases lt_or_le n N with hn | hn
    · exact Or.inl ⟨n, hn, h⟩
    · exact Or.inr ⟨n, hn, h⟩
  · rintro (⟨n, _, h⟩ | ⟨n, _, h⟩) <;> exact ⟨n, h⟩

theorem disjoint_U_lt_tail {Bs : ℕ → Set (Ω G)} (hdisj : Pairwise (Disjoint on Bs)) (N : ℕ) :
    Disjoint (U_lt Bs N) (tail Bs N) := by
  rw [Set.disjoint_left]
  intro U hU hT
  simp only [U_lt, tail, Set.mem_iUnion] at hU hT
  obtain ⟨n, hn, hUn⟩ := hU
  obtain ⟨m, hm, hUm⟩ := hT
  exact Set.disjoint_left.mp (hdisj (by omega : n ≠ m)) hUn hUm

theorem tail_antitone (Bs : ℕ → Set (Ω G)) : Antitone (tail Bs) := by
  intro N N' hNN' U hU
  simp only [tail, Set.mem_iUnion] at hU ⊢
  obtain ⟨n, hn, h⟩ := hU
  exact ⟨n, le_trans hNN' hn, h⟩

theorem iInter_tail_empty {Bs : ℕ → Set (Ω G)} (hdisj : Pairwise (Disjoint on Bs)) : ⋂ N, tail Bs N = ∅ := by
  rw [Set.eq_empty_iff_forall_not_mem]
  intro U hU
  rw [Set.mem_iInter] at hU
  have h0 := hU 0
  simp only [tail, Set.mem_iUnion] at h0
  obtain ⟨n, _, hUn⟩ := h0
  have h1 := hU (n + 1)
  simp only [tail, Set.mem_iUnion] at h1
  obtain ⟨m, hm, hUm⟩ := h1
  exact Set.disjoint_left.mp (hdisj (by omega : n ≠ m)) hUn hUm

theorem isLocalEvent_U_lt [MeasurableSpace G] {Bs : ℕ → Set (Ω G)} {s : Finset ZLink}
    (hBs : ∀ n, IsLocalEvent (Bs n) s) (N : ℕ) : IsLocalEvent (U_lt Bs N) s :=
  IsLocalEvent.iUnion_cond (fun n => n < N) hBs

theorem isLocalEvent_tail [MeasurableSpace G] {Bs : ℕ → Set (Ω G)} {s : Finset ZLink}
    (hBs : ∀ n, IsLocalEvent (Bs n) s) (N : ℕ) : IsLocalEvent (tail Bs N) s :=
  IsLocalEvent.iUnion_cond (fun n => N ≤ n) hBs

end Countable

section CountableAdditivity
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

theorem P_U_lt {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {Bs : ℕ → Set (Ω G)} {s : Finset ZLink} (hBs : ∀ n, IsLocalEvent (Bs n) s)
    {d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (hdisj : Pairwise (Disjoint on Bs)) (N : ℕ) :
    P μm β χ (U_lt Bs N) = ∑ n in Finset.range N, P μm β χ (Bs n) := by
  induction N with
  | zero => rw [U_lt_zero, Finset.sum_range_zero]; exact P_empty μm hβ mχ hχabs
  | succ N ih =>
    rw [U_lt_succ, Finset.sum_range_succ, ← ih]
    exact P_union_disjoint μm hβ mχ hχabs hsmall (isLocalEvent_U_lt hBs N) (hBs N) hs hs
      (disjoint_U_lt hdisj N)

/-- **G4 — countable additivity on a common support:** for pairwise disjoint local events `B_n` on the same
    support, `∑ P(B_n) = P(⋃ B_n)`. -/
theorem hasSum_P_iUnion {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {Bs : ℕ → Set (Ω G)} {s : Finset ZLink} (hBs : ∀ n, IsLocalEvent (Bs n) s)
    {d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (hdisj : Pairwise (Disjoint on Bs)) :
    HasSum (fun n => P μm β χ (Bs n)) (P μm β χ (⋃ n, Bs n)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => P_nonneg μm hβ mχ hχabs hsmall (hBs n) hs)]
  have hsum : ∀ N, ∑ i in Finset.range N, P μm β χ (Bs i) = P μm β χ (⋃ n, Bs n) - P μm β χ (tail Bs N) := by
    intro N
    rw [← P_U_lt μm hβ mχ hχabs hsmall hBs hs hdisj N, iUnion_eq_U_lt_union_tail Bs N,
      P_union_disjoint μm hβ mχ hχabs hsmall (isLocalEvent_U_lt hBs N) (isLocalEvent_tail hBs N) hs hs
        (disjoint_U_lt_tail hdisj N)]
    ring
  have hT := tendsto_P_antitone_empty μm hβ mχ hχabs hsmall (isLocalEvent_tail hBs) hs (tail_antitone Bs)
    (iInter_tail_empty hdisj)
  have := (tendsto_const_nhds (x := P μm β χ (⋃ n, Bs n))).sub hT
  rw [sub_zero] at this
  exact this.congr (fun N => (hsum N).symm)

end CountableAdditivity

end LocalLimit
end LatticeGauge

/-! One `#print axioms` per explicit declaration of this module (certification in the build log). -/
#print axioms LatticeGauge.LocalLimit.ind
#print axioms LatticeGauge.LocalLimit.ind_of_mem
#print axioms LatticeGauge.LocalLimit.ind_of_not_mem
#print axioms LatticeGauge.LocalLimit.ind_nonneg
#print axioms LatticeGauge.LocalLimit.abs_ind_le_one
#print axioms LatticeGauge.LocalLimit.ind_empty
#print axioms LatticeGauge.LocalLimit.ind_univ
#print axioms LatticeGauge.LocalLimit.ind_union_of_disjoint
#print axioms LatticeGauge.LocalLimit.ind_add_ind_compl
#print axioms LatticeGauge.LocalLimit.ind_le_ind_of_subset
#print axioms LatticeGauge.LocalLimit.IsLocalEvent
#print axioms LatticeGauge.LocalLimit.measurable_ind
#print axioms LatticeGauge.LocalLimit.isLocal_ind
#print axioms LatticeGauge.LocalLimit.IsLocalEvent.mono
#print axioms LatticeGauge.LocalLimit.IsLocalEvent.empty
#print axioms LatticeGauge.LocalLimit.IsLocalEvent.univ
#print axioms LatticeGauge.LocalLimit.IsLocalEvent.compl
#print axioms LatticeGauge.LocalLimit.IsLocalEvent.union
#print axioms LatticeGauge.LocalLimit.IsLocalEvent.inter
#print axioms LatticeGauge.LocalLimit.IsLocalEvent.iUnion_cond
#print axioms LatticeGauge.LocalLimit.IsLocalEvent.iUnion
#print axioms LatticeGauge.LocalLimit.P
#print axioms LatticeGauge.LocalLimit.P_empty
#print axioms LatticeGauge.LocalLimit.P_univ
#print axioms LatticeGauge.LocalLimit.P_nonneg
#print axioms LatticeGauge.LocalLimit.P_le_one
#print axioms LatticeGauge.LocalLimit.P_union_disjoint
#print axioms LatticeGauge.LocalLimit.P_compl
#print axioms LatticeGauge.LocalLimit.P_mono
#print axioms LatticeGauge.LocalLimit.tendsto_A_ind_antitone_empty
#print axioms LatticeGauge.LocalLimit.tendsto_P_antitone_empty
#print axioms LatticeGauge.LocalLimit.U_lt
#print axioms LatticeGauge.LocalLimit.tail
#print axioms LatticeGauge.LocalLimit.U_lt_zero
#print axioms LatticeGauge.LocalLimit.U_lt_succ
#print axioms LatticeGauge.LocalLimit.disjoint_U_lt
#print axioms LatticeGauge.LocalLimit.iUnion_eq_U_lt_union_tail
#print axioms LatticeGauge.LocalLimit.disjoint_U_lt_tail
#print axioms LatticeGauge.LocalLimit.tail_antitone
#print axioms LatticeGauge.LocalLimit.iInter_tail_empty
#print axioms LatticeGauge.LocalLimit.isLocalEvent_U_lt
#print axioms LatticeGauge.LocalLimit.isLocalEvent_tail
#print axioms LatticeGauge.LocalLimit.P_U_lt
#print axioms LatticeGauge.LocalLimit.hasSum_P_iUnion
