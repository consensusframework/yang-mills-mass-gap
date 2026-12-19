/-
# Stone 66 (IV) — The two-sign model with `β > 0`: the conditional response of one link to its neighbours

Scientific architecture: GPT Astra / Can (tape 66-A, feasibility; tape 66-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W66_Pato.lean`
(gate 66-A, 2026-12-18). Base: commit eb0a3d86b65997e0971ceb4255003e9e7c29ba49 (Version 65).

## The question

In the sign model (`G = ℤˣ`, `μm = signLaw`, `χ = signChar`), does the probability of `U ℓ = +1` depend on the
18 neighbouring links, and can an omitted incident face be detected in the measure itself?

## The statement

* `word_update_sign`: for `p ∈ incident ℓ`, `word p (U[ℓ ← u]) = u · word p (U[ℓ ← 1])`.
* `d ℓ U = Hloc (U[ℓ ← −1]) − Hloc (U[ℓ ← 1]) = 2 ∑_{p ∈ incident ℓ} t_p U`, `t_p = ±1`, so `|d| ≤ 12`;
  `pK β d = 1 / (1 + exp (−β d))`, injective in `d` for `β > 0`, `pK 0 d = 1/2`.
* **`K_ind_eq_pK`**: `K signLaw β signChar ℓ 1_{Aev ℓ} U = pK β (d ℓ U)`, with `Aev ℓ = {U ℓ = 1}`.
* Exterior cylinders `Bev ℓ σ` (the 18 links of `nbr ℓ = (star ℓ).erase ℓ` read `σ`): `d = 12` on `Bev ℓ 1`,
  `d = −12` on `Bev ℓ (−1)`.
* **`measure_A_inter_Bplus`**, **`measure_A_inter_Bminus`**: for `0 ≤ β ≤ 1/40000` and every `μ` with
  `HasLocalLaw signLaw β signChar μ`, `μ (A ∩ B₊) = pK β 12 · μ (B₊)` and `μ (A ∩ B₋) = pK β (−12) · μ (B₋)`.
* **`measure_Bev_pos`** (non-vacuity): a finite prescription of signs on `t` has mass at least
  `(exp (−12β)/2)^|t|` (`integral_ind_prescribed_ge`); hence `μ (B₊) > 0`, `μ (B₋) > 0`.
* `conditional_above_half`, `conditional_below_half`, **`not_independent_of_neighbours`** (`0 < β`): the
  conditional frequency of `+1` on `B₊` exceeds `1/2`, on `B₋` is below `1/2`.
* **`detect_in_measure`** (`0 < β`): any `d' ≠ 12` gives `pK β d' · μ (B₊) ≠ μ (A ∩ B₊)`; `beta_zero_blind`:
  at `β = 0` both conditional frequencies are `1/2`.
* `K_ind_update_far`: a link outside `star ℓ` does not change `K ℓ 1_A`.
* `μsign`, `μsign_hasLocalLaw`, **`duck_at_regime_edge`**: the strict inequality on the Stone 65 measure
  `muInf signLaw` at `β = 1/40000` exactly.

## What is and is not claimed

The identities hold for `0 ≤ β ≤ 1/40000`; the strict statements need `0 < β`. The comparison is between
two whole environments (`B₊`, `B₋`), not 18 individual influences nor pairwise correlations. The numbers
`12`, `−12`, `10` are local fields, not probabilities. The `StandardBorelSpace ℤˣ` instance is scoped to this
namespace. Nothing is claimed about other groups, about the vertex symmetry, or about `β > 1/40000`.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import LatticeGauge.WilsonSingleLinkLaw

open MeasureTheory Finset
open LatticeGauge.SignWitness
open scoped LatticeGauge.SignWitness

namespace LatticeGauge.LocalLimit.Ext.W66.Pato

scoped instance instStandardBorelSpaceSign : StandardBorelSpace ℤˣ := inferInstance

/-- The Version 65 regime for the sign character and any `0 ≤ β ≤ 1/40000`. -/
theorem regime_sign {β : ℝ} (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) : Regime β signChar :=
  ⟨hβ, measurable_signChar, abs_signChar_le, hs⟩

theorem signChar_mul (u v : ℤˣ) : signChar (u * v) = signChar u * signChar v := by
  simp [signChar, Units.val_mul]

theorem signChar_one : signChar 1 = 1 := by simp [signChar]
theorem signChar_neg_one : signChar (-1) = -1 := by simp [signChar]

/-- Integrals against the fair two-sign law. -/
theorem integral_signLaw (φ : ℤˣ → ℝ) : ∫ u, φ u ∂signLaw = (φ 1 + φ (-1)) / 2 := by
  have hI : Integrable φ signLaw := by
    refine (Memℒp.of_bound (Measurable.of_discrete).aestronglyMeasurable (max |φ 1| |φ (-1)|)
      (Filter.Eventually.of_forall fun u => ?_)).integrable le_top
    rw [Real.norm_eq_abs]
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hI' : Integrable φ ((2 : ENNReal)⁻¹ • Measure.dirac (1 : ℤˣ) + (2 : ENNReal)⁻¹ • Measure.dirac (-1 : ℤˣ)) := hI
  unfold signLaw
  rw [integral_add_measure hI'.left_of_add_measure hI'.right_of_add_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-! ## The word with one link replaced -/

theorem e_add_ne (x : ZSite) (a : Dir) : x + e a ≠ x := by
  intro h; exact e_ne_zero a (add_left_cancel (h.trans (add_zero x).symm))

theorem e_add_ne' (x : ZSite) {a b : Dir} (hab : a ≠ b) : x + e a ≠ x + e b := by
  intro h; exact hab (e_injective (add_left_cancel h))

/-- For a face incident on `ℓ`, replacing `ℓ` by `u` multiplies the word by `u` (two-sign group). -/
theorem word_update_sign {ℓ : ZLink} {p : ZPlaq} (hp : p ∈ incident ℓ) (U : Ω ℤˣ) (u : ℤˣ) :
    word p (Function.update U ℓ u) = u * word p (Function.update U ℓ 1) := by
  obtain ⟨ha, hl⟩ := incident_adm_mem hp
  obtain ⟨x, a, b⟩ := p
  have hab : a ≠ b := ne_of_lt (show a < b from ha)
  have h12 : (x, a) ≠ (x + e a, b) := fun h => hab (Prod.mk.inj h).2
  have h13 : (x, a) ≠ (x + e b, a) := fun h => e_add_ne x b (Prod.mk.inj h).1.symm
  have h14 : (x, a) ≠ (x, b) := fun h => hab (Prod.mk.inj h).2
  have h23 : (x + e a, b) ≠ (x + e b, a) := fun h => hab.symm (Prod.mk.inj h).2
  have h24 : (x + e a, b) ≠ (x, b) := fun h => e_add_ne x a (Prod.mk.inj h).1
  have h34 : (x + e b, a) ≠ (x, b) := fun h => hab (Prod.mk.inj h).2
  unfold faceLinks at hl
  simp only [mem_insert, mem_singleton] at hl
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · unfold word
    rcases hl with rfl | rfl | rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne h12.symm, Function.update_of_ne h13.symm,
        Function.update_of_ne h14.symm]
      rw [Units.ext_iff]
      simp only [Int.units_inv_eq_self, Units.val_mul, Units.val_neg, Units.val_one]
      ring
    · simp only [Function.update_self, Function.update_of_ne h12, Function.update_of_ne h23.symm,
        Function.update_of_ne h24.symm]
      rw [Units.ext_iff]
      simp only [Int.units_inv_eq_self, Units.val_mul, Units.val_neg, Units.val_one]
      ring
    · simp only [Function.update_self, Function.update_of_ne h13, Function.update_of_ne h23,
        Function.update_of_ne h34.symm]
      rw [Units.ext_iff]
      simp only [Int.units_inv_eq_self, Units.val_mul, Units.val_neg, Units.val_one]
      ring
    · simp only [Function.update_self, Function.update_of_ne h14, Function.update_of_ne h24,
        Function.update_of_ne h34]
      rw [Units.ext_iff]
      simp only [Int.units_inv_eq_self, Units.val_mul, Units.val_neg, Units.val_one]
      ring

/-- The product of the three other readings of the face `p`, as a real sign. -/
noncomputable def tp (ℓ : ZLink) (p : ZPlaq) (U : Ω ℤˣ) : ℝ := signChar (word p (Function.update U ℓ 1))

theorem tp_eq_one_or (ℓ : ZLink) (p : ZPlaq) (U : Ω ℤˣ) : tp ℓ p U = 1 ∨ tp ℓ p U = -1 := by
  unfold tp
  rcases Int.units_eq_one_or (word p (Function.update U ℓ 1)) with h | h <;> rw [h]
  · exact Or.inl signChar_one
  · exact Or.inr signChar_neg_one

theorem h_update_sign {ℓ : ZLink} {p : ZPlaq} (hp : p ∈ incident ℓ) (U : Ω ℤˣ) (u : ℤˣ) :
    h signChar p (Function.update U ℓ u) = 1 - signChar u * tp ℓ p U := by
  unfold h tp; rw [word_update_sign hp, signChar_mul]

/-- The energy difference `d = Hloc (U[ℓ ← −1]) − Hloc (U[ℓ ← +1])`. -/
noncomputable def d (ℓ : ZLink) (U : Ω ℤˣ) : ℝ :=
  Hloc signChar ℓ (Function.update U ℓ (-1)) - Hloc signChar ℓ (Function.update U ℓ 1)

theorem d_eq (ℓ : ZLink) (U : Ω ℤˣ) : d ℓ U = 2 * ∑ p ∈ incident ℓ, tp ℓ p U := by
  unfold d Hloc
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [h_update_sign hp, h_update_sign hp, signChar_neg_one, signChar_one]; ring

theorem abs_d_le (ℓ : ZLink) (U : Ω ℤˣ) : |d ℓ U| ≤ 12 := by
  rw [d_eq, abs_mul, abs_two]
  have : |∑ p ∈ incident ℓ, tp ℓ p U| ≤ 6 := by
    calc |∑ p ∈ incident ℓ, tp ℓ p U| ≤ ∑ p ∈ incident ℓ, |tp ℓ p U| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ incident ℓ, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
          rcases tp_eq_one_or ℓ p U with h | h <;> rw [h] <;> simp
      _ = 6 := by rw [Finset.sum_const, card_incident]; norm_num
  linarith

/-! ## The pointwise law of the replaced link -/

/-- `pK β d = 1 / (1 + exp (−β d))`: the probability of `+1` from the energy difference. -/
noncomputable def pK (β d : ℝ) : ℝ := 1 / (1 + Real.exp (-β * d))

theorem pK_beta_zero (d : ℝ) : pK 0 d = 1 / 2 := by norm_num [pK]

theorem pK_pos (β d : ℝ) : 0 < pK β d := by
  unfold pK; positivity

theorem pK_lt_one (β d : ℝ) : pK β d < 1 := by
  unfold pK
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-β * d)]

theorem pK_gt_half {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) : 1 / 2 < pK β d := by
  unfold pK
  have h1 : Real.exp (-β * d) < 1 := by
    calc Real.exp (-β * d) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
      _ = 1 := Real.exp_zero
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

theorem pK_lt_half {β d : ℝ} (hβ : 0 < β) (hd : d < 0) : pK β d < 1 / 2 := by
  unfold pK
  have h1 : 1 < Real.exp (-β * d) := by
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp (-β * d) := Real.exp_lt_exp.mpr (by nlinarith)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- `pK β` is injective in `d` for `β > 0` (so an omitted face, shifting `d` by `±2`, is detected). -/
theorem pK_injective {β : ℝ} (hβ : 0 < β) {d d' : ℝ} (h : pK β d = pK β d') : d = d' := by
  unfold pK at h
  have e : 1 + Real.exp (-β * d) = 1 + Real.exp (-β * d') := by
    simpa only [one_div, inv_inj] using h
  have e' : -β * d = -β * d' := Real.exp_injective (add_left_cancel e)
  have := mul_left_cancel₀ (neg_ne_zero.mpr hβ.ne') e'
  exact this

theorem detect_pointwise {β d t : ℝ} (hβ : 0 < β) (ht : t ≠ 0) : pK β d ≠ pK β (d - 2 * t) := by
  intro he
  have := pK_injective hβ he
  exact ht (by linarith)

/-- The event "the link `ℓ` reads `+1`". -/
def Aev (ℓ : ZLink) : Set (Ω ℤˣ) := {U | U ℓ = 1}

theorem Aev_isLocalEvent (ℓ : ZLink) : IsLocalEvent (Aev ℓ) {ℓ} where
  measurable := by
    show MeasurableSet ((fun U : Ω ℤˣ => U ℓ) ⁻¹' {1})
    exact (measurable_pi_apply ℓ) (measurableSet_singleton (1 : ℤˣ))
  depends U V h := by
    have := h ℓ (mem_singleton_self ℓ)
    simp only [Aev, Set.mem_setOf_eq, this]

theorem ind_Aev_update (ℓ : ZLink) (U : Ω ℤˣ) (u : ℤˣ) :
    ind (Aev ℓ) (Function.update U ℓ u) = if u = 1 then 1 else 0 := by
  classical
  unfold ind
  rw [Set.indicator_apply]
  simp only [Aev, Set.mem_setOf_eq, Function.update_self, Pi.one_apply]

variable {β : ℝ}

/-- **The pointwise law of one link in the sign model**: `K ℓ 1_A (U) = pK β (d ℓ U)`. -/
theorem K_ind_eq_pK (ℓ : ZLink) (U : Ω ℤˣ) :
    K signLaw β signChar ℓ (ind (Aev ℓ)) U = pK β (d ℓ U) := by
  unfold K
  rw [Z_def, P_one, P_one]
  simp only [ind_Aev_update]
  rw [integral_signLaw, integral_signLaw]
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [if_true, hne, if_false, mul_one, mul_zero, add_zero]
  set Hp := Hloc signChar ℓ (Function.update U ℓ 1) with hHp
  set Hm := Hloc signChar ℓ (Function.update U ℓ (-1)) with hHm
  have hbp : bW β signChar ℓ (Function.update U ℓ 1) = Real.exp (-β * Hp) := rfl
  have hbm : bW β signChar ℓ (Function.update U ℓ (-1)) = Real.exp (-β * Hm) := rfl
  rw [hbp, hbm]
  unfold pK d
  rw [← hHp, ← hHm]
  have hp := Real.exp_pos (-β * Hp)
  have hm := Real.exp_pos (-β * Hm)
  have hratio : Real.exp (-β * (Hm - Hp)) = Real.exp (-β * Hm) / Real.exp (-β * Hp) := by
    rw [eq_div_iff hp.ne', ← Real.exp_add]; congr 1; ring
  rw [hratio]
  field_simp

/-! ## The two exterior cylinders -/

/-- The 18 neighbouring links of `ℓ`. -/
def nbr (ℓ : ZLink) : Finset ZLink := (star ℓ).erase ℓ

/-- All neighbours read `σ`. -/
def Bev (ℓ : ZLink) (σ : ℤˣ) : Set (Ω ℤˣ) := {U | ∀ l ∈ nbr ℓ, U l = σ}

theorem Bev_isLocalEvent (ℓ : ZLink) (σ : ℤˣ) : IsLocalEvent (Bev ℓ σ) (nbr ℓ) where
  measurable := by
    have : Bev ℓ σ = ⋂ l ∈ nbr ℓ, {U : Ω ℤˣ | U l = σ} := by
      ext U; simp [Bev]
    rw [this]
    refine MeasurableSet.biInter (nbr ℓ).countable_toSet fun l _ => ?_
    show MeasurableSet ((fun U : Ω ℤˣ => U l) ⁻¹' {σ})
    exact (measurable_pi_apply l) (measurableSet_singleton σ)
  depends U V h := by
    simp only [Bev, Set.mem_setOf_eq]
    exact ⟨fun hU l hl => (h l hl).symm.trans (hU l hl), fun hV l hl => (h l hl).trans (hV l hl)⟩

theorem ℓ_not_mem_nbr (ℓ : ZLink) : ℓ ∉ nbr ℓ := by simp [nbr]

/-- On `B σ`, the word of an incident face with `ℓ` set to `1` is the word of the configuration
    equal to `σ` off `ℓ` and to `1` at `ℓ`. -/
theorem word_update_of_Bev {ℓ : ZLink} {σ : ℤˣ} {U : Ω ℤˣ} (hU : U ∈ Bev ℓ σ) {p : ZPlaq}
    (hp : p ∈ incident ℓ) :
    word p (Function.update U ℓ 1) = word p (Function.update (fun _ => σ) ℓ 1) := by
  apply word_depends
  intro l hl
  by_cases hlℓ : l = ℓ
  · subst hlℓ; simp
  · rw [Function.update_of_ne hlℓ, Function.update_of_ne hlℓ]
    exact hU l (by simp [nbr, hlℓ, mem_star_of hp hl])

theorem word_const_one (p : ZPlaq) : word p (fun _ : ZLink => (1 : ℤˣ)) = 1 := by
  simp [word]

theorem word_const_neg_one (p : ZPlaq) : word p (fun _ : ZLink => (-1 : ℤˣ)) = 1 := by
  simp [word]

theorem tp_of_Bev_plus {ℓ : ZLink} {U : Ω ℤˣ} (hU : U ∈ Bev ℓ 1) {p : ZPlaq} (hp : p ∈ incident ℓ) :
    tp ℓ p U = 1 := by
  unfold tp
  rw [word_update_of_Bev hU hp]
  have : Function.update (fun _ : ZLink => (1 : ℤˣ)) ℓ 1 = fun _ => 1 := by
    funext l; by_cases h : l = ℓ <;> simp [h]
  rw [this, word_const_one, signChar_one]

theorem tp_of_Bev_minus {ℓ : ZLink} {U : Ω ℤˣ} (hU : U ∈ Bev ℓ (-1)) {p : ZPlaq} (hp : p ∈ incident ℓ) :
    tp ℓ p U = -1 := by
  unfold tp
  rw [word_update_of_Bev hU hp]
  -- word p (U₀[ℓ ← −1]) = (−1) · word p (U₀[ℓ ← 1]) with U₀ ≡ −1, and U₀[ℓ ← −1] = U₀
  have h1 := word_update_sign hp (fun _ : ZLink => (-1 : ℤˣ)) (-1)
  have h2 : Function.update (fun _ : ZLink => (-1 : ℤˣ)) ℓ (-1) = fun _ => -1 := by
    funext l; by_cases h : l = ℓ <;> simp [h]
  rw [h2, word_const_neg_one] at h1
  -- 1 = (−1) · w  ⇒  w = −1
  have : word p (Function.update (fun _ : ZLink => (-1 : ℤˣ)) ℓ 1) = -1 := by
    have h3 := congrArg (fun v : ℤˣ => (-1) * v) h1
    simpa using h3.symm
  rw [this, signChar_neg_one]

theorem d_of_Bev_plus {ℓ : ZLink} {U : Ω ℤˣ} (hU : U ∈ Bev ℓ 1) : d ℓ U = 12 := by
  rw [d_eq, Finset.sum_congr rfl fun p hp => tp_of_Bev_plus hU hp, Finset.sum_const, card_incident]
  norm_num

theorem d_of_Bev_minus {ℓ : ZLink} {U : Ω ℤˣ} (hU : U ∈ Bev ℓ (-1)) : d ℓ U = -12 := by
  rw [d_eq, Finset.sum_congr rfl fun p hp => tp_of_Bev_minus hU hp, Finset.sum_const, card_incident]
  norm_num

/-! ## The observable law in the measure -/

/-- `μ (A ∩ B σ) = pK β dσ · μ (B σ)` whenever `d = dσ` on `B σ`. -/
theorem measure_A_inter_Bev (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {μ : Measure (Ω ℤˣ)}
    (hμ : HasLocalLaw signLaw β signChar μ) (ℓ : ZLink) (σ : ℤˣ) (dσ : ℝ) (hd : ∀ U ∈ Bev ℓ σ, d ℓ U = dσ) :
    (μ (Aev ℓ ∩ Bev ℓ σ)).toReal = pK β dσ * (μ (Bev ℓ σ)).toReal := by
  have hR := regime_sign hβ hs
  haveI : IsProbabilityMeasure μ := hμ.isProbabilityMeasure signLaw hR
  rw [measure_inter_eq_integral_K signLaw hR hμ ℓ (Aev_isLocalEvent ℓ) (Bev_isLocalEvent ℓ σ) (ℓ_not_mem_nbr ℓ)]
  rw [← integral_ind (Bev_isLocalEvent ℓ σ).measurable, ← integral_mul_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show ind (Bev ℓ σ) U * K signLaw β signChar ℓ (ind (Aev ℓ)) U = pK β dσ * ind (Bev ℓ σ) U
  by_cases hU : U ∈ Bev ℓ σ
  · rw [ind_of_mem hU, K_ind_eq_pK, hd U hU]; ring
  · rw [ind_of_not_mem hU]; ring

theorem measure_A_inter_Bplus (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {μ : Measure (Ω ℤˣ)}
    (hμ : HasLocalLaw signLaw β signChar μ) (ℓ : ZLink) :
    (μ (Aev ℓ ∩ Bev ℓ 1)).toReal = pK β 12 * (μ (Bev ℓ 1)).toReal :=
  measure_A_inter_Bev hβ hs hμ ℓ 1 12 fun _ hU => d_of_Bev_plus hU

theorem measure_A_inter_Bminus (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {μ : Measure (Ω ℤˣ)}
    (hμ : HasLocalLaw signLaw β signChar μ) (ℓ : ZLink) :
    (μ (Aev ℓ ∩ Bev ℓ (-1))).toReal = pK β (-12) * (μ (Bev ℓ (-1))).toReal :=
  measure_A_inter_Bev hβ hs hμ ℓ (-1) (-12) fun _ hU => d_of_Bev_minus hU

/-! ## Non-vacuity: finite prescriptions have positive mass -/

/-- The event "the links of `t` read the prescribed signs `σ`". -/
def Pres (t : Finset ZLink) (σ : ZLink → ℤˣ) : Set (Ω ℤˣ) := {U | ∀ l ∈ t, U l = σ l}

theorem Pres_isLocalEvent (t : Finset ZLink) (σ : ZLink → ℤˣ) : IsLocalEvent (Pres t σ) t where
  measurable := by
    have : Pres t σ = ⋂ l ∈ t, {U : Ω ℤˣ | U l = σ l} := by ext U; simp [Pres]
    rw [this]
    refine MeasurableSet.biInter t.countable_toSet fun l _ => ?_
    show MeasurableSet ((fun U : Ω ℤˣ => U l) ⁻¹' {σ l})
    exact (measurable_pi_apply l) (measurableSet_singleton _)
  depends U V h := by
    simp only [Pres, Set.mem_setOf_eq]
    exact ⟨fun hU l hl => (h l hl).symm.trans (hU l hl), fun hV l hl => (h l hl).trans (hV l hl)⟩

theorem Pres_empty (σ : ZLink → ℤˣ) : Pres ∅ σ = Set.univ := by ext U; simp [Pres]

theorem ind_Pres_insert {t : Finset ZLink} {ℓ' : ZLink} (σ : ZLink → ℤˣ) (U : Ω ℤˣ) :
    ind (Pres (insert ℓ' t) σ) U = ind (Pres t σ) U * ind (Pres {ℓ'} σ) U := by
  classical
  unfold ind Pres
  have h3 : (∀ l ∈ insert ℓ' t, U l = σ l) ↔ (U ℓ' = σ ℓ' ∧ ∀ l ∈ t, U l = σ l) :=
    Finset.forall_mem_insert _ _ _
  simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply, Finset.mem_singleton, forall_eq, h3]
  by_cases h1 : (∀ l ∈ t, U l = σ l) <;> by_cases h2 : U ℓ' = σ ℓ'
  · rw [if_pos ⟨h2, h1⟩, if_pos h1, if_pos h2]; ring
  · rw [if_neg (fun h => h2 h.1), if_pos h1, if_neg h2]; ring
  · rw [if_neg (fun h => h1 h.2), if_neg h1, if_pos h2]; ring
  · rw [if_neg (fun h => h1 h.2), if_neg h1, if_neg h2]; ring

theorem ind_Pres_single_update (ℓ' : ZLink) (σ : ZLink → ℤˣ) (U : Ω ℤˣ) (u : ℤˣ) :
    ind (Pres {ℓ'} σ) (Function.update U ℓ' u) = if u = σ ℓ' then 1 else 0 := by
  unfold ind
  by_cases hu : u = σ ℓ'
  · rw [if_pos hu]
    exact Set.indicator_of_mem (by simp [Pres, hu]) _
  · rw [if_neg hu]
    exact Set.indicator_of_not_mem (by simp [Pres, hu]) _

/-- `K ℓ' 1_{U ℓ' = σ} ≥ exp (−12β) / 2`: the replaced link takes the prescribed sign with
    probability at least `exp(−12β)/2`. -/
theorem K_ind_single_ge (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) (ℓ' : ZLink) (σ : ZLink → ℤˣ) (U : Ω ℤˣ) :
    Real.exp (-(12 * β)) / 2 ≤ K signLaw β signChar ℓ' (ind (Pres {ℓ'} σ)) U := by
  have hR := regime_sign hβ hs
  unfold K
  rw [P_one]
  simp only [ind_Pres_single_update]
  rw [integral_signLaw]
  have hZ1 := Z_le_one signLaw hR ℓ' U
  have hZ0 := Z_pos signLaw hR ℓ' U
  have hnum : Real.exp (-(12 * β)) / 2 ≤
      (bW β signChar ℓ' (Function.update U ℓ' 1) * (if (1 : ℤˣ) = σ ℓ' then 1 else 0)
        + bW β signChar ℓ' (Function.update U ℓ' (-1)) * (if (-1 : ℤˣ) = σ ℓ' then 1 else 0)) / 2 := by
    rcases Int.units_eq_one_or (σ ℓ') with h | h <;> rw [h]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [if_true, hne, if_false, mul_one, mul_zero, add_zero]
      exact div_le_div_of_nonneg_right (exp_neg_le_bW hR ℓ' _) (by norm_num)
    · have hne : (1 : ℤˣ) ≠ -1 := by decide
      simp only [if_true, hne, if_false, mul_one, mul_zero, zero_add]
      exact div_le_div_of_nonneg_right (exp_neg_le_bW hR ℓ' _) (by norm_num)
  calc Real.exp (-(12 * β)) / 2 ≤ _ := hnum
    _ = _ / 1 := (div_one _).symm
    _ ≤ _ / Z signLaw β signChar ℓ' U := by
        apply div_le_div_of_nonneg_left _ hZ0 hZ1
        exact le_trans (by positivity) hnum

/-- **Non-vacuity.** `∫ 1_{Pres t σ} dμ ≥ (exp (−12β) / 2)^|t|`. -/
theorem integral_ind_prescribed_ge (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {μ : Measure (Ω ℤˣ)}
    (hμ : HasLocalLaw signLaw β signChar μ) (σ : ZLink → ℤˣ) (t : Finset ZLink) :
    (Real.exp (-(12 * β)) / 2) ^ t.card ≤ ∫ U, ind (Pres t σ) U ∂μ := by
  classical
  have hR := regime_sign hβ hs
  haveI : IsProbabilityMeasure μ := hμ.isProbabilityMeasure signLaw hR
  induction t using Finset.induction_on with
  | empty =>
    rw [Pres_empty, ind_univ, card_empty, pow_zero]
    show (1 : ℝ) ≤ ∫ _, (1 : ℝ) ∂μ
    rw [integral_const, measure_univ, ENNReal.one_toReal, smul_eq_mul, one_mul]
  | insert hnot ih =>
    rename_i ℓ' t
    rw [card_insert_of_not_mem hnot, pow_succ]
    have hstep : ∫ U, ind (Pres (insert ℓ' t) σ) U ∂μ
        = ∫ U, ind (Pres t σ) U * K signLaw β signChar ℓ' (ind (Pres {ℓ'} σ)) U ∂μ := by
      rw [← integral_mul_eq_integral_mul_K signLaw hR hμ ℓ' (isLocal_ind (Pres_isLocalEvent t σ)) hnot
        (isLocal_ind (Pres_isLocalEvent {ℓ'} σ))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U => ind_Pres_insert σ U)
    rw [hstep]
    have hK : IsLocal (K signLaw β signChar ℓ' (ind (Pres {ℓ'} σ))) (({ℓ'} ∪ star ℓ').erase ℓ') 1 :=
      isLocal_K signLaw hR ℓ' (isLocal_ind (Pres_isLocalEvent {ℓ'} σ))
    have hlow : ∀ U, ind (Pres t σ) U * (Real.exp (-(12 * β)) / 2)
        ≤ ind (Pres t σ) U * K signLaw β signChar ℓ' (ind (Pres {ℓ'} σ)) U := fun U =>
      mul_le_mul_of_nonneg_left (K_ind_single_ge hβ hs ℓ' σ U) (ind_nonneg _ _)
    have hint1 : Integrable (fun U => ind (Pres t σ) U * (Real.exp (-(12 * β)) / 2)) μ :=
      (integrable_of_isLocal (isLocal_ind (Pres_isLocalEvent t σ))).mul_const _
    have hint2 : Integrable (fun U => ind (Pres t σ) U * K signLaw β signChar ℓ' (ind (Pres {ℓ'} σ)) U) μ :=
      integrable_of_isLocal ((isLocal_ind (Pres_isLocalEvent t σ)).mul hK)
    calc (Real.exp (-(12 * β)) / 2) ^ t.card * (Real.exp (-(12 * β)) / 2)
        ≤ (∫ U, ind (Pres t σ) U ∂μ) * (Real.exp (-(12 * β)) / 2) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = ∫ U, ind (Pres t σ) U * (Real.exp (-(12 * β)) / 2) ∂μ := (integral_mul_right _ _).symm
      _ ≤ _ := integral_mono hint1 hint2 hlow

theorem measure_Bev_pos (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {μ : Measure (Ω ℤˣ)}
    (hμ : HasLocalLaw signLaw β signChar μ) (ℓ : ZLink) (σ : ℤˣ) : 0 < (μ (Bev ℓ σ)).toReal := by
  have hR := regime_sign hβ hs
  haveI : IsProbabilityMeasure μ := hμ.isProbabilityMeasure signLaw hR
  have : Bev ℓ σ = Pres (nbr ℓ) (fun _ => σ) := by ext U; simp [Bev, Pres]
  rw [this, ← integral_ind (Pres_isLocalEvent _ _).measurable]
  exact lt_of_lt_of_le (by positivity) (integral_ind_prescribed_ge hβ hs hμ _ _)

/-! ## The Duck's conclusions -/

/-- **Illuminating the neighbours (β > 0).** With all 18 neighbours `+1`, the conditional frequency of
`+1` at `ℓ` is strictly above `1/2`. -/
theorem conditional_above_half (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {μ : Measure (Ω ℤˣ)}
    (hμ : HasLocalLaw signLaw β signChar μ) (hpos : 0 < β) (ℓ : ZLink) :
    1 / 2 < (μ (Aev ℓ ∩ Bev ℓ 1)).toReal / (μ (Bev ℓ 1)).toReal := by
  rw [measure_A_inter_Bplus hβ hs hμ ℓ, mul_div_assoc,
    div_self (measure_Bev_pos hβ hs hμ ℓ 1).ne', mul_one]
  exact pK_gt_half hpos (by norm_num)

/-- With all 18 neighbours `−1`, strictly below `1/2`. -/
theorem conditional_below_half (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {μ : Measure (Ω ℤˣ)}
    (hμ : HasLocalLaw signLaw β signChar μ) (hpos : 0 < β) (ℓ : ZLink) :
    (μ (Aev ℓ ∩ Bev ℓ (-1))).toReal / (μ (Bev ℓ (-1))).toReal < 1 / 2 := by
  rw [measure_A_inter_Bminus hβ hs hμ ℓ, mul_div_assoc,
    div_self (measure_Bev_pos hβ hs hμ ℓ (-1)).ne', mul_one]
  exact pK_lt_half hpos (by norm_num)

/-- **The central sign is not independent of the joint neighbourhood** when `β > 0`. -/
theorem not_independent_of_neighbours (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {μ : Measure (Ω ℤˣ)}
    (hμ : HasLocalLaw signLaw β signChar μ) (hpos : 0 < β) (ℓ : ZLink) :
    (μ (Aev ℓ ∩ Bev ℓ (-1))).toReal / (μ (Bev ℓ (-1))).toReal
      < (μ (Aev ℓ ∩ Bev ℓ 1)).toReal / (μ (Bev ℓ 1)).toReal :=
  lt_trans (conditional_below_half hβ hs hμ hpos ℓ) (conditional_above_half hβ hs hμ hpos ℓ)

/-- **Detection in the measure.** For `β > 0`, a rule that predicts `pK β d'` with `d' ≠ 12` on `B₊`
(for instance a missing face, `d' = 10`) contradicts the measure, because `μ (B₊) > 0`. -/
theorem detect_in_measure (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) {μ : Measure (Ω ℤˣ)}
    (hμ : HasLocalLaw signLaw β signChar μ) (hpos : 0 < β) (ℓ : ZLink) {d' : ℝ} (hd' : d' ≠ 12) :
    pK β d' * (μ (Bev ℓ 1)).toReal ≠ (μ (Aev ℓ ∩ Bev ℓ 1)).toReal := by
  rw [measure_A_inter_Bplus hβ hs hμ ℓ]
  intro h
  have hB := measure_Bev_pos hβ hs hμ ℓ 1
  have := mul_right_cancel₀ hB.ne' h
  exact hd' (pK_injective hpos this)

/-- At `β = 0` the two conditional laws coincide (both `1/2`): the Duck is invisible there. -/
theorem beta_zero_blind {μ : Measure (Ω ℤˣ)} (hμ0 : HasLocalLaw signLaw 0 signChar μ) (ℓ : ZLink) :
    (μ (Aev ℓ ∩ Bev ℓ 1)).toReal = 1 / 2 * (μ (Bev ℓ 1)).toReal ∧
    (μ (Aev ℓ ∩ Bev ℓ (-1))).toReal = 1 / 2 * (μ (Bev ℓ (-1))).toReal := by
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have hs0 : (0 : ℝ) ≤ 1 / 40000 := by norm_num
  constructor
  · rw [measure_A_inter_Bplus h0 hs0 hμ0 ℓ, pK_beta_zero]
  · rw [measure_A_inter_Bminus h0 hs0 hμ0 ℓ, pK_beta_zero]

/-- **Locality (T8).** A link outside `star ℓ` does not change `K ℓ 1_A`. -/
theorem K_ind_update_far (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) (ℓ : ZLink) {l : ZLink} (hl : l ∉ star ℓ)
    (U : Ω ℤˣ) (v : ℤˣ) :
    K signLaw β signChar ℓ (ind (Aev ℓ)) (Function.update U l v) = K signLaw β signChar ℓ (ind (Aev ℓ)) U := by
  have hK := isLocal_K signLaw (regime_sign hβ hs) ℓ (isLocal_ind (Aev_isLocalEvent ℓ))
  apply hK.depends
  intro l' hl'
  rw [mem_erase, mem_union, mem_singleton] at hl'
  have : l' ≠ l := by
    rintro rfl
    rcases hl'.2 with h | h
    · exact hl'.1 h
    · exact hl h
  exact Function.update_of_ne this v U

/-! ## Existence: the sign measure of Version 65 satisfies all of the above -/

/-- The Version 65 probability of the sign model at `β`. -/
noncomputable def μsign (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) : Measure (Ω ℤˣ) :=
  muInf signLaw (regime_sign hβ hs)

theorem μsign_hasLocalLaw (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) : HasLocalLaw signLaw β signChar (μsign hβ hs) :=
  hasLocalLaw_muInf signLaw (regime_sign hβ hs)

/-- The Duck at `β = 1/40000`, exactly, on the Version 65 measure. -/
theorem duck_at_regime_edge (ℓ : ZLink) :
    let μ := μsign (β := 1 / 40000) (by norm_num) le_rfl
    (μ (Aev ℓ ∩ Bev ℓ (-1))).toReal / (μ (Bev ℓ (-1))).toReal
      < (μ (Aev ℓ ∩ Bev ℓ 1)).toReal / (μ (Bev ℓ 1)).toReal :=
  not_independent_of_neighbours (by norm_num) le_rfl (μsign_hasLocalLaw _ _) (by norm_num) ℓ

end LatticeGauge.LocalLimit.Ext.W66.Pato

#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.instStandardBorelSpaceSign
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.regime_sign
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.signChar_mul
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.signChar_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.signChar_neg_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.integral_signLaw
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.e_add_ne
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.e_add_ne'
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.word_update_sign
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.tp
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.tp_eq_one_or
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.h_update_sign
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.d
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.d_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.abs_d_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.pK
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.pK_beta_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.pK_pos
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.pK_lt_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.pK_gt_half
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.pK_lt_half
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.pK_injective
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.detect_pointwise
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.Aev
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.Aev_isLocalEvent
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.ind_Aev_update
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.K_ind_eq_pK
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.nbr
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.Bev
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.Bev_isLocalEvent
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.ℓ_not_mem_nbr
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.word_update_of_Bev
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.word_const_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.word_const_neg_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.tp_of_Bev_plus
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.tp_of_Bev_minus
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.d_of_Bev_plus
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.d_of_Bev_minus
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.measure_A_inter_Bev
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.measure_A_inter_Bplus
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.measure_A_inter_Bminus
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.Pres
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.Pres_isLocalEvent
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.Pres_empty
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.ind_Pres_insert
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.ind_Pres_single_update
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.K_ind_single_ge
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.integral_ind_prescribed_ge
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.measure_Bev_pos
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.conditional_above_half
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.conditional_below_half
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.not_independent_of_neighbours
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.detect_in_measure
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.beta_zero_blind
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.K_ind_update_far
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.μsign
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.μsign_hasLocalLaw
#print axioms LatticeGauge.LocalLimit.Ext.W66.Pato.duck_at_regime_edge
