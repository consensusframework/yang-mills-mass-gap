/-
# Stone 64 (III) — The limit of the finite-volume means of a local observable, its uniform error,
# and the limit functional: linear, positive, normalized and translation invariant

Scientific architecture: GPT Astra / Can (tape 64-A, feasibility; tape 64-L, construction).
Construction: Claude Fable 5.1 (Claude Code), promoted from the feasibility file `S64C_Limit.lean`
(gate 64-A, 2026-12-16). Base: commit 509d79a3b75317bcdf9a197994815d8401d08571 (Version 63).

## The question

Do the finite-volume means `A_{n+1} f` of a local observable converge as the torus grows, with an error that does
not depend on the observable, and what structure does the limit carry?

## The statement

Locality is stable under `+`, `·`, scalars and constants (`IsLocal.add`, `IsLocal.mul`, `IsLocal.smul`,
`IsLocal.const`); `IsLocal.mono`: an observable local on `s` is local on every `t ⊇ s` with any `C' ≥ C`.
* Regime for convergence: `0 ≤ β ≤ 1/40000`, `χ` measurable, `|χ| ≤ 1`, `IsLocal f s C`, `s` in the box of radius `d`.
  `exists_R_of_pos64`: the tail `K64 C n * E R` is below any `ε` for some `R` (also for `C = 0`).
  `cauchySeq_Aseq`: the full sequence `n ↦ A_{n+1} f` is Cauchy (threshold `2(R+d)+2`).
* `ω μm β χ f := limUnder atTop (Aseq μm β χ f)` is a **total definition** (it needs only `Group G`,
  `MeasurableSpace G`, `μm`, `SigmaFinite μm`); `tendsto_Aseq` and `ω_unique` identify it as the limit **under the
  regime**; `abs_A_sub_ω_le`: `2(R+d)+2 ≤ M ⇒ |A_M f − ω f| ≤ K64 C s.card * E R` (no further factor);
  `exists_M0`: after fixing `d`, `n`, `C₀`, `ε` and the model, one threshold `M₀` serves every `f` with
  `|s| ≤ n`, `C ≤ C₀`, support in the box of radius `d`.
* Finite volume: `A_add` (measurable bounded summands), `A_smul` (scalar factoring, no hypothesis), `A_const`,
  `A_nonneg`, `abs_A_le`. Limit, under the regime: `ω_add`, `ω_smul`, `ω_const`, `ω_one`, `ω_nonneg`, `abs_ω_le`,
  `ω_mono`; `ω_congr` (extensionality, no hypothesis).
* Translations `T v`, `Tf v` for `v ∈ ℤ⁴` (`T_T`, `Tf_Tf`, `per_translate`, `vec_decomp`):
  **`A_Tf`** and **`ω_Tf`** are identities for every `β`, `χ`, `f` and `v` (the two sequences coincide term by term);
  `IsLocal.Tf`: the translate is local on the support translated by `+v`.

## What is and is not claimed

A scalar limit for each local observable and the algebraic properties of the limit, proved as individual identities
under the stated hypotheses; `ω` outside the regime is a number without a proved meaning. No infinite-volume Gibbs
measure is constructed, no uniqueness among possible limit states, no invariance of a measure, no spectral gap, no
continuum limit.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import Mathlib
import LatticeGauge.LocalObservableDomain
import LatticeGauge.LocalWindowComparison

open MeasureTheory Filter Topology

namespace LatticeGauge
namespace LocalLimit

open SquareCorrelation

/-! ## Locality is stable under the algebraic operations (used by E and F) -/

section LocalAlgebra
variable {G : Type*} [MeasurableSpace G]

theorem InBoxZ.mono {d d' : ℕ} (h : d ≤ d') {l : ZLink} (hl : InBoxZ d l) : InBoxZ d' l := by
  obtain ⟨h1, h2, h3, h4⟩ := hl
  have : (d : ℤ) ≤ d' := by exact_mod_cast h
  exact ⟨le_trans h1 this, le_trans h2 this, le_trans h3 this, le_trans h4 this⟩

theorem inBoxZ_union {s t : Finset ZLink} {d d' : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (ht : ∀ l ∈ t, InBoxZ d' l) :
    ∀ l ∈ s ∪ t, InBoxZ (max d d') l := by
  intro l hl
  rcases Finset.mem_union.mp hl with h | h
  · exact (hs l h).mono (le_max_left _ _)
  · exact (ht l h).mono (le_max_right _ _)

/-- **Compatibility of restrictions**: a local observable on `s` is local on every `t ⊇ s`, with any `C' ≥ C`. -/
theorem IsLocal.mono {f : Ω G → ℝ} {s t : Finset ZLink} {C C' : ℝ} (hf : IsLocal f s C) (hst : s ⊆ t) (hC : C ≤ C') :
    IsLocal f t C' where
  measurable := hf.measurable
  nonneg := le_trans hf.nonneg hC
  bound U := le_trans (hf.bound U) hC
  depends U V h := hf.depends U V (fun l hl => h l (hst hl))

theorem IsLocal.add {f g : Ω G → ℝ} {s t : Finset ZLink} {C C' : ℝ} (hf : IsLocal f s C) (hg : IsLocal g t C') :
    IsLocal (fun U => f U + g U) (s ∪ t) (C + C') where
  measurable := hf.measurable.add hg.measurable
  nonneg := add_nonneg hf.nonneg hg.nonneg
  bound U := le_trans (abs_add _ _) (add_le_add (hf.bound U) (hg.bound U))
  depends U V h := by
    rw [hf.depends U V (fun l hl => h l (Finset.mem_union_left _ hl)),
      hg.depends U V (fun l hl => h l (Finset.mem_union_right _ hl))]

theorem IsLocal.mul {f g : Ω G → ℝ} {s t : Finset ZLink} {C C' : ℝ} (hf : IsLocal f s C) (hg : IsLocal g t C') :
    IsLocal (fun U => f U * g U) (s ∪ t) (C * C') where
  measurable := hf.measurable.mul hg.measurable
  nonneg := mul_nonneg hf.nonneg hg.nonneg
  bound U := by
    rw [abs_mul]
    exact mul_le_mul (hf.bound U) (hg.bound U) (abs_nonneg _) hf.nonneg
  depends U V h := by
    rw [hf.depends U V (fun l hl => h l (Finset.mem_union_left _ hl)),
      hg.depends U V (fun l hl => h l (Finset.mem_union_right _ hl))]

theorem IsLocal.smul {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) (a : ℝ) :
    IsLocal (fun U => a * f U) s (|a| * C) where
  measurable := hf.measurable.const_mul a
  nonneg := mul_nonneg (abs_nonneg a) hf.nonneg
  bound U := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf.bound U) (abs_nonneg a)
  depends U V h := by rw [hf.depends U V h]

theorem IsLocal.const (c : ℝ) : IsLocal (fun _ : Ω G => c) ∅ |c| where
  measurable := measurable_const
  nonneg := abs_nonneg c
  bound _ := le_refl _
  depends _ _ _ := rfl

end LocalAlgebra

/-! ## D — the limit -/

section Limit
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

omit [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- **D0** — the tail can be made as small as wanted by the choice of `R` (any `C ≥ 0`, any `n`). -/
theorem exists_R_of_pos64 {C : ℝ} (hC : 0 ≤ C) (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℕ, K64 C n * E R < ε := by
  obtain ⟨R, hR⟩ := exists_nat_gt (2 * K64 C n / ε)
  refine ⟨R, ?_⟩
  have hK := K64_nonneg hC n
  have h1 : K64 C n * E R ≤ K64 C n * (2 / ((R : ℝ) + 3)) := mul_le_mul_of_nonneg_left (E_le R) hK
  have h2 : K64 C n * (2 / ((R : ℝ) + 3)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    have : 2 * K64 C n < ε * (R : ℝ) := by
      have := (div_lt_iff₀ hε).mp hR; linarith
    nlinarith [hε]
  exact lt_of_le_of_lt h1 h2

omit [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem K64_le {C C' : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C') {n m : ℕ} (h : n ≤ m) : K64 C n ≤ K64 C' m := by
  refine le_trans (K64_mono hC h) ?_
  unfold K64
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

omit [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem E_nonneg (R : ℕ) : 0 ≤ E R := (Real.exp_pos _).le

/-- The comparison without an order on the two volumes. -/
theorem abs_A_sub_A_le' {M N : ℕ} [NeZero M] [NeZero N] {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (hsmall : β ≤ (1 : ℝ) / 40000)
    {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C)
    {R d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (hM : 2 * (R + d) + 2 ≤ M) (hN : 2 * (R + d) + 2 ≤ N) :
    |A μm M β χ f - A μm N β χ f| ≤ K64 C s.card * E R := by
  rcases le_total M N with h | h
  · exact abs_A_sub_A_le μm h hβ mχ hχabs hsmall hf hs hM
  · rw [abs_sub_comm]; exact abs_A_sub_A_le μm h hβ mχ hχabs hsmall hf hs hN

/-- **D1 — Cauchy:** the full sequence `n ↦ A_{n+1}(f)` is Cauchy. -/
theorem cauchySeq_Aseq {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C)
    {d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) : CauchySeq (Aseq μm β χ f) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_R_of_pos64 hf.nonneg s.card hε
  refine ⟨2 * (R + d) + 2, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  unfold Aseq
  exact lt_of_le_of_lt (abs_A_sub_A_le' μm hβ mχ hχabs hsmall hf hs (by omega) (by omega)) hR

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- **D2 — the limit functional** `ω(f) := lim_n A_{n+1}(f)`. It is defined for every `f` (as `limUnder`);
    the hypotheses enter only in the theorems that identify it as the limit. -/
noncomputable def ω (β : ℝ) (χ : G → ℝ) (f : Ω G → ℝ) : ℝ := limUnder atTop (Aseq μm β χ f)

/-- **D2 — convergence** to `ω(f)`. -/
theorem tendsto_Aseq {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C)
    {d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) :
    Tendsto (Aseq μm β χ f) atTop (𝓝 (ω μm β χ f)) :=
  (cauchySeq_Aseq μm hβ mχ hχabs hsmall hf hs).tendsto_limUnder

/-- **D2 — uniqueness:** every limit of the sequence is `ω(f)`. -/
theorem ω_unique {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C)
    {d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) {ℓ : ℝ} (hℓ : Tendsto (Aseq μm β χ f) atTop (𝓝 ℓ)) :
    ℓ = ω μm β χ f :=
  tendsto_nhds_unique hℓ (tendsto_Aseq μm hβ mχ hχabs hsmall hf hs)

/-- **D3 — finite-volume error:** `2(R+d)+2 ≤ M ⇒ |A_M(f) − ω(f)| ≤ K(C,|s|)·E(R)`. -/
theorem abs_A_sub_ω_le {M : ℕ} [NeZero M] {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (hsmall : β ≤ (1 : ℝ) / 40000)
    {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C)
    {R d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (hM : 2 * (R + d) + 2 ≤ M) :
    |A μm M β χ f - ω μm β χ f| ≤ K64 C s.card * E R := by
  have hT := tendsto_Aseq μm hβ mχ hχabs hsmall hf hs
  have hT' : Tendsto (fun n => |A μm M β χ f - Aseq μm β χ f n|) atTop
      (𝓝 |A μm M β χ f - ω μm β χ f|) :=
    (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hT)
  refine le_of_tendsto hT' (eventually_atTop.2 ⟨2 * (R + d) + 2, fun n hn => ?_⟩)
  unfold Aseq
  exact abs_A_sub_A_le' μm hβ mχ hχabs hsmall hf hs hM (by omega)

/-- **D4 — uniform threshold:** `M₀` depends only on `(ε, d, n, C₀)`, never on the observable. -/
theorem exists_M0 {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) (d n : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ (f : Ω G → ℝ) (s : Finset ZLink) (C : ℝ), IsLocal f s C → s.card ≤ n → C ≤ C₀ →
      (∀ l ∈ s, InBoxZ d l) → ∀ (M : ℕ) [NeZero M], M₀ ≤ M → |A μm M β χ f - ω μm β χ f| < ε := by
  obtain ⟨R, hR⟩ := exists_R_of_pos64 hC₀ n hε
  refine ⟨2 * (R + d) + 2, fun f s C hf hsn hCC hs M _ hM => ?_⟩
  have b := abs_A_sub_ω_le μm hβ mχ hχabs hsmall hf hs hM
  have hK : K64 C s.card * E R ≤ K64 C₀ n * E R :=
    mul_le_mul_of_nonneg_right (K64_le hf.nonneg hCC hsn) (E_nonneg R)
  exact lt_of_le_of_lt (le_trans b hK) hR

end Limit

/-! ## E — the limit functional: linear, positive, normalized, bounded, translation invariant -/

section Functional
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

omit [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem chi_le_one {χ : G → ℝ} (hχabs : ∀ g : G, |χ g| ≤ 1) : ∀ g : G, χ g ≤ 1 :=
  fun g => (abs_le.mp (hχabs g)).2

omit [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem neg_one_le_chi {χ : G → ℝ} (hχabs : ∀ g : G, |χ g| ≤ 1) : ∀ g : G, -1 ≤ χ g :=
  fun g => (abs_le.mp (hχabs g)).1

theorem integrable_pull_mul_weight (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) {f : Ω G → ℝ} {C : ℝ} (mf : Measurable f) (hfC : ∀ U, |f U| ≤ C) :
    Integrable (fun U : Config L G => pull L f U * gibbsWeight β χ U) (configMeasure μm L) :=
  (integrable_gibbsWeight (N := L) μm mχ hβ (chi_le_one hχabs)).bdd_mul
    (measurable_pull mf).aestronglyMeasurable ⟨C, fun U => by rw [Real.norm_eq_abs]; exact hfC _⟩

/-- **E1 — additivity at finite volume.** -/
theorem A_add (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) {f g : Ω G → ℝ} {C C' : ℝ} (mf : Measurable f) (hf : ∀ U, |f U| ≤ C)
    (mg : Measurable g) (hg : ∀ U, |g U| ≤ C') :
    A μm L β χ (fun U => f U + g U) = A μm L β χ f + A μm L β χ g := by
  unfold A gibbsExpectation
  rw [← add_div]
  congr 1
  rw [← integral_add (integrable_pull_mul_weight μm L hβ mχ hχabs mf hf)
    (integrable_pull_mul_weight μm L hβ mχ hχabs mg hg)]
  congr 1
  funext U
  simp only [pull]
  ring

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- **E1 — homogeneity at finite volume** (no hypothesis). -/
theorem A_smul (L : ℕ) [NeZero L] (β : ℝ) (χ : G → ℝ) (a : ℝ) (f : Ω G → ℝ) :
    A μm L β χ (fun U => a * f U) = a * A μm L β χ f := by
  unfold A gibbsExpectation
  rw [← mul_div_assoc, ← integral_mul_left]
  congr 1
  exact integral_congr_ae (ae_of_all _ (fun U => by simp only [pull]; ring))

/-- **E2 — normalization at finite volume.** -/
theorem A_const (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (c : ℝ) : A μm L β χ (fun _ => c) = c := by
  obtain ⟨B, hB⟩ := exists_wilsonAction_bound (N := L) (neg_one_le_chi hχabs)
  exact gibbsExpectation_const (N := L) μm mχ hβ (chi_le_one hχabs) hB c

/-- **E3 — positivity at finite volume.** -/
theorem A_nonneg (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) {f : Ω G → ℝ} {C : ℝ} (mf : Measurable f) (hfC : ∀ U, |f U| ≤ C)
    (hf0 : ∀ U, 0 ≤ f U) : 0 ≤ A μm L β χ f := by
  obtain ⟨B, hB⟩ := exists_wilsonAction_bound (N := L) (neg_one_le_chi hχabs)
  exact gibbsExpectation_nonneg (N := L) μm mχ hβ (chi_le_one hχabs) hB (measurable_pull mf)
    (fun U => hf0 _) (abs_pull_le hfC)

/-- **E4 — boundedness at finite volume.** -/
theorem abs_A_le (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) {f : Ω G → ℝ} {C : ℝ} (mf : Measurable f) (hfC : ∀ U, |f U| ≤ C) :
    |A μm L β χ f| ≤ C := by
  obtain ⟨B, hB⟩ := exists_wilsonAction_bound (N := L) (neg_one_le_chi hχabs)
  exact abs_gibbsExpectation_le (N := L) μm mχ hβ (chi_le_one hχabs) hB (measurable_pull mf) (abs_pull_le hfC)

/-- **E1 — ω is additive.** -/
theorem ω_add {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {f g : Ω G → ℝ} {s t : Finset ZLink} {C C' : ℝ}
    (hf : IsLocal f s C) (hg : IsLocal g t C') {d d' : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (ht : ∀ l ∈ t, InBoxZ d' l) :
    ω μm β χ (fun U => f U + g U) = ω μm β χ f + ω μm β χ g := by
  unfold ω
  apply Tendsto.limUnder_eq
  refine ((tendsto_Aseq μm hβ mχ hχabs hsmall hf hs).add (tendsto_Aseq μm hβ mχ hχabs hsmall hg ht)).congr ?_
  intro n
  unfold Aseq
  rw [A_add μm (n + 1) hβ mχ hχabs hf.measurable hf.bound hg.measurable hg.bound]

/-- **E1 — ω is homogeneous.** -/
theorem ω_smul {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) {d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (a : ℝ) :
    ω μm β χ (fun U => a * f U) = a * ω μm β χ f := by
  unfold ω
  apply Tendsto.limUnder_eq
  refine ((tendsto_Aseq μm hβ mχ hχabs hsmall hf hs).const_mul a).congr ?_
  intro n
  unfold Aseq
  rw [A_smul]

/-- **E2 — ω is normalized:** `ω(1) = 1`; more generally `ω(c) = c`. -/
theorem ω_const {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1) (c : ℝ) :
    ω μm β χ (fun _ => c) = c := by
  unfold ω
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr ?_
  intro n
  unfold Aseq
  rw [A_const μm (n + 1) hβ mχ hχabs]

theorem ω_one {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1) :
    ω μm β χ (fun _ => 1) = 1 := ω_const μm hβ mχ hχabs 1

/-- **E3 — ω is positive.** -/
theorem ω_nonneg {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) {d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (hf0 : ∀ U, 0 ≤ f U) :
    0 ≤ ω μm β χ f :=
  ge_of_tendsto' (tendsto_Aseq μm hβ mχ hχabs hsmall hf hs)
    (fun n => A_nonneg μm (n + 1) hβ mχ hχabs hf.measurable hf.bound hf0)

/-- **E4 — ω is bounded by the bound of the observable.** -/
theorem abs_ω_le {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) {d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) :
    |ω μm β χ f| ≤ C :=
  le_of_tendsto' ((continuous_abs.tendsto _).comp (tendsto_Aseq μm hβ mχ hχabs hsmall hf hs))
    (fun n => abs_A_le μm (n + 1) hβ mχ hχabs hf.measurable hf.bound)

/-- **E3' — monotonicity.** -/
theorem ω_mono {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) {f g : Ω G → ℝ} {s t : Finset ZLink} {C C' : ℝ}
    (hf : IsLocal f s C) (hg : IsLocal g t C') {d d' : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (ht : ∀ l ∈ t, InBoxZ d' l)
    (hfg : ∀ U, f U ≤ g U) : ω μm β χ f ≤ ω μm β χ g := by
  have h1 : ω μm β χ (fun U => g U + (-1) * f U) = ω μm β χ g + (-1) * ω μm β χ f := by
    rw [ω_add μm hβ mχ hχabs hsmall hg (hf.smul (-1)) ht hs, ω_smul μm hβ mχ hχabs hsmall hf hs]
  have h2 : 0 ≤ ω μm β χ (fun U => g U + (-1) * f U) :=
    ω_nonneg μm hβ mχ hχabs hsmall (hg.add (hf.smul (-1))) (inBoxZ_union ht hs) (fun U => by
      have := hfg U; linarith)
  linarith

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- **Extensionality** (ω depends only on the function, not on the support or the constant). -/
theorem ω_congr (β : ℝ) (χ : G → ℝ) {f g : Ω G → ℝ} (h : ∀ U, f U = g U) : ω μm β χ f = ω μm β χ g := by
  have : f = g := funext h
  rw [this]

end Functional

/-! ## E5 — translation invariance for every `v ∈ ℤ⁴` -/

section TranslationCombinatorics
variable {G : Type*}

/-- Translation of the whole lattice by `v ∈ ℤ⁴`: `(T_v U)(z, i) = U(z + v, i)`. -/
def T (v : ZSite) (U : Ω G) : Ω G := fun l => U (l.1 + v, l.2)

/-- The translated observable `(T_v f)(U) = f(T_v U)`. -/
def Tf (v : ZSite) (f : Ω G → ℝ) : Ω G → ℝ := fun U => f (T v U)

theorem T_T (v w : ZSite) (U : Ω G) : T v (T w U) = T (v + w) U := by
  funext l; simp only [T, add_assoc]

theorem T_zero (U : Ω G) : T 0 U = U := by
  funext l; simp only [T, add_zero]

theorem Tf_Tf (v w : ZSite) (f : Ω G → ℝ) : Tf v (Tf w f) = Tf (w + v) f := by
  funext U; simp only [Tf, T_T]

theorem Tf_zero (f : Ω G → ℝ) : Tf 0 f = f := by
  funext U; simp only [Tf, T_zero]

theorem per_translate {L : ℕ} [NeZero L] (i : Dir) (U : Config L G) :
    per L (translate i U) = T (e i) (per L U) := by
  funext l
  simp only [per, translate, qLink, T, qSite_add_e]

theorem e_zero : e ⟨0, by omega⟩ = (1, 0, 0, 0) := rfl
theorem e_one : e ⟨1, by omega⟩ = (0, 1, 0, 0) := rfl
theorem e_two : e ⟨2, by omega⟩ = (0, 0, 1, 0) := rfl
theorem e_three : e ⟨3, by omega⟩ = (0, 0, 0, 1) := rfl

/-- Every `v ∈ ℤ⁴` is an integer combination of the four unit vectors. -/
theorem vec_decomp (v : ZSite) :
    v = v.1 • e ⟨0, by omega⟩ + v.2.1 • e ⟨1, by omega⟩ + v.2.2.1 • e ⟨2, by omega⟩ + v.2.2.2 • e ⟨3, by omega⟩ := by
  rw [e_zero, e_one, e_two, e_three]
  ext <;> simp

end TranslationCombinatorics

section TranslationInvariance
variable {G : Type*} [Group G] [MeasurableSpace G]
variable (μm : Measure G) [SigmaFinite μm]

/-- One generator: the finite-volume mean is invariant under `T_{e_i}`. -/
theorem A_Tf_e (L : ℕ) [NeZero L] (β : ℝ) (χ : G → ℝ) (i : Dir) (f : Ω G → ℝ) :
    A μm L β χ (Tf (e i) f) = A μm L β χ f := by
  unfold A
  have h : pull L (Tf (e i) f) = fun U => pull L f (translate i U) := by
    funext U; simp only [pull, Tf, per_translate]
  rw [h]
  exact gibbsExpectation_translate (N := L) μm (χ := χ) β i (pull L f)

theorem A_Tf_neg_e (L : ℕ) [NeZero L] (β : ℝ) (χ : G → ℝ) (i : Dir) (f : Ω G → ℝ) :
    A μm L β χ (Tf (-e i) f) = A μm L β χ f := by
  have h := A_Tf_e μm L β χ i (Tf (-e i) f)
  rw [Tf_Tf, neg_add_cancel, Tf_zero] at h
  exact h.symm

theorem A_Tf_zsmul (L : ℕ) [NeZero L] (β : ℝ) (χ : G → ℝ) (i : Dir) (n : ℤ) :
    ∀ f : Ω G → ℝ, A μm L β χ (Tf (n • e i) f) = A μm L β χ f := by
  induction n using Int.induction_on with
  | hz => intro f; rw [zero_smul, Tf_zero]
  | hp n ih =>
    intro f
    have hv : ((n : ℤ) + 1) • e i = (n : ℤ) • e i + e i := by rw [add_smul, one_smul]
    rw [hv, ← Tf_Tf, A_Tf_e, ih]
  | hn n ih =>
    intro f
    have hv : (-(n : ℤ) - 1) • e i = (-(n : ℤ)) • e i + -e i := by rw [sub_smul, one_smul, sub_eq_add_neg]
    rw [hv, ← Tf_Tf, A_Tf_neg_e, ih]

/-- **E5 — translation invariance at finite volume, for every `v ∈ ℤ⁴`** (no hypothesis on `β`, `χ`, `f`). -/
theorem A_Tf (L : ℕ) [NeZero L] (β : ℝ) (χ : G → ℝ) (v : ZSite) (f : Ω G → ℝ) :
    A μm L β χ (Tf v f) = A μm L β χ f := by
  rw [vec_decomp v, ← Tf_Tf, ← Tf_Tf, ← Tf_Tf, A_Tf_zsmul, A_Tf_zsmul, A_Tf_zsmul, A_Tf_zsmul]

/-- **E5 — ω is translation invariant for every `v ∈ ℤ⁴`** (unconditional: the sequences coincide). -/
theorem ω_Tf (β : ℝ) (χ : G → ℝ) (v : ZSite) (f : Ω G → ℝ) : ω μm β χ (Tf v f) = ω μm β χ f := by
  unfold ω
  congr 1
  funext n
  unfold Aseq
  exact A_Tf μm (n + 1) β χ v f

/-- The translate of a local observable is local (support translated by `−v`, same bound). -/
theorem IsLocal.Tf [MeasurableMul₂ G] [MeasurableInv G] {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) (v : ZSite) :
    IsLocal (Tf v f) (s.image (fun l => (l.1 + v, l.2))) C where
  measurable := hf.measurable.comp (measurable_pi_lambda _ (fun l => measurable_pi_apply (l.1 + v, l.2)))
  nonneg := hf.nonneg
  bound U := hf.bound _
  depends U V h := by
    apply hf.depends
    intro l hl
    exact h (l.1 + v, l.2) (Finset.mem_image_of_mem _ hl)

end TranslationInvariance

end LocalLimit
end LatticeGauge

/-! One `#print axioms` per explicit declaration of this module (certification in the build log). -/
#print axioms LatticeGauge.LocalLimit.InBoxZ.mono
#print axioms LatticeGauge.LocalLimit.inBoxZ_union
#print axioms LatticeGauge.LocalLimit.IsLocal.mono
#print axioms LatticeGauge.LocalLimit.IsLocal.add
#print axioms LatticeGauge.LocalLimit.IsLocal.mul
#print axioms LatticeGauge.LocalLimit.IsLocal.smul
#print axioms LatticeGauge.LocalLimit.IsLocal.const
#print axioms LatticeGauge.LocalLimit.exists_R_of_pos64
#print axioms LatticeGauge.LocalLimit.K64_le
#print axioms LatticeGauge.LocalLimit.E_nonneg
#print axioms LatticeGauge.LocalLimit.abs_A_sub_A_le'
#print axioms LatticeGauge.LocalLimit.cauchySeq_Aseq
#print axioms LatticeGauge.LocalLimit.ω
#print axioms LatticeGauge.LocalLimit.tendsto_Aseq
#print axioms LatticeGauge.LocalLimit.ω_unique
#print axioms LatticeGauge.LocalLimit.abs_A_sub_ω_le
#print axioms LatticeGauge.LocalLimit.exists_M0
#print axioms LatticeGauge.LocalLimit.chi_le_one
#print axioms LatticeGauge.LocalLimit.neg_one_le_chi
#print axioms LatticeGauge.LocalLimit.integrable_pull_mul_weight
#print axioms LatticeGauge.LocalLimit.A_add
#print axioms LatticeGauge.LocalLimit.A_smul
#print axioms LatticeGauge.LocalLimit.A_const
#print axioms LatticeGauge.LocalLimit.A_nonneg
#print axioms LatticeGauge.LocalLimit.abs_A_le
#print axioms LatticeGauge.LocalLimit.ω_add
#print axioms LatticeGauge.LocalLimit.ω_smul
#print axioms LatticeGauge.LocalLimit.ω_const
#print axioms LatticeGauge.LocalLimit.ω_one
#print axioms LatticeGauge.LocalLimit.ω_nonneg
#print axioms LatticeGauge.LocalLimit.abs_ω_le
#print axioms LatticeGauge.LocalLimit.ω_mono
#print axioms LatticeGauge.LocalLimit.ω_congr
#print axioms LatticeGauge.LocalLimit.T
#print axioms LatticeGauge.LocalLimit.Tf
#print axioms LatticeGauge.LocalLimit.T_T
#print axioms LatticeGauge.LocalLimit.T_zero
#print axioms LatticeGauge.LocalLimit.Tf_Tf
#print axioms LatticeGauge.LocalLimit.Tf_zero
#print axioms LatticeGauge.LocalLimit.per_translate
#print axioms LatticeGauge.LocalLimit.e_zero
#print axioms LatticeGauge.LocalLimit.e_one
#print axioms LatticeGauge.LocalLimit.e_two
#print axioms LatticeGauge.LocalLimit.e_three
#print axioms LatticeGauge.LocalLimit.vec_decomp
#print axioms LatticeGauge.LocalLimit.A_Tf_e
#print axioms LatticeGauge.LocalLimit.A_Tf_neg_e
#print axioms LatticeGauge.LocalLimit.A_Tf_zsmul
#print axioms LatticeGauge.LocalLimit.A_Tf
#print axioms LatticeGauge.LocalLimit.ω_Tf
#print axioms LatticeGauge.LocalLimit.IsLocal.Tf
