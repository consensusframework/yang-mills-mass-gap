/-
# Stone 67 (IV) — The pinball: two hits, three links and a negative control, in the fair sign model

Scientific architecture: GPT Astra / Can (tape 67-A, feasibility; tape 67-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W67_Fliperama.lean`
(gate 67-A, 2026-12-20). Base: commit d0a907e83905381a95f6d43c9916cc1ea24b8d6d (Version 66).
`marginals_lt` adapts the coordination prototype `via_absorption` of `C3_SegundaBatida` (not compiled by the
coordination); the geometry and the polynomial checks of the coordination script `fliperama67.py` are not
used as hypotheses.

## The question

In the sign model of Stone 66 (`G = ℤˣ`, `μm = signLaw`, `χ = signChar`), with `i = two 0`, `j = two 1`,
`k = (e₂, 1)` (`i ~ j ~ k`, `k ∉ star i`), the all-`+` background `Up`, the exterior `Vm` differing from `Up`
only at `k`, and the event `A = {W i = +1}`: is the change at `k`, which `i` does not read, detected when the
block `{i, j}` is resampled jointly with the real operators?

## The statement

* **One hit.** `d i Up = 12`, `d i Vm = 12` (`k ∉ star i`), `d i Uj = 8` where `Uj` flips `j`
  (`d_i_Uj`: one face of six, not a removed face). `K i 1_A Vm = K i 1_A Up` (`K_i_Vm_eq_Up`, for
  `0 ≤ β ≤ 1/40000`); `K i 1_A Uj < K i 1_A Up` for every `0 < β` (`first_hit_strict`, **no upper bound on
  `β` needed**); equality at `β = 0` (`first_hit_zero`).
* **Two hits.** Inside the block draw the fields read `12`/`8` for `i` according to `σ 1` (`d_i_updF_Up`,
  `d_i_updF_Vm`), `12`/`8` for `j` on `Up` (`d_j_updF_Up`) and `8`/`4` for `j` on `Vm` (`d_j_updF_Vm`). With
  `a = pK β 12`, `b = pK β 8`, `c = pK β 4` the four marginal identities are read off the real block law by
  absorption (`KΛ_K_mem`), `K_ind_eq_pK` and `KΛ_affine`: `p = b + (a-b) v`, `v = b + (a-b) p`,
  `p' = b + (a-b) v'`, `v' = c + (b-c) p'` (`p_eq`, `v_eq`, `p'_eq`, `v'_eq`). Hence
  **`KΛ two 1_A Vm < KΛ two 1_A Up` for `0 < β ≤ 1/40000`** (`second_hit_strict`) and equality at `β = 0`
  (`second_hit_zero`).
* **Reach.** `star i ⊄ range two` (`star_i_not_subset_two`): D2 alone gives only `r = 1` (`gap_le_q_D2`). The
  directed version D3 applies with `r = 2` because `Up` and `Vm` differ only at `k ∉ star i = inside 2 {i}`:
  `|p - p'| ≤ q²` (`gap_le_q_sq`), and `0 < p - p' ≤ q² ≤ (27/5000)²` for `0 < β ≤ 1/40000`
  (`second_hit_window`).

## What is and is not claimed

The comparison is spatial (links sharing plaquettes) and conditional on the exteriors; it is not a time, a
trajectory, a spontaneous correlation between `i` and `k`, or the mass of an infinite configuration. The
example is a strict response in the sign model; the ceiling is the general one of Stone 67 (III).
-/

import LatticeGauge.WilsonBlockComparison

/-! ## The pinball: two hits, three links, one negative control

Fair sign model of the 66 (`G = ℤˣ`, `μm = signLaw`, `χ = signChar`).
`i = two 0 = (0,0)`, `j = two 1 = (0,1)`, `k = (e₂, 1)`: `i ~ j ~ k`, `k ∉ star i`.
`Up` is the all-`+` background, `Vm` differs only at `k`, the event is `A = {W | W i = +1}`.

* One hit: `K i 1_A Up = K i 1_A Vm` for `0 ≤ β ≤ 1/40000`. In contrast, flipping `j`
  lowers the field of `i` from `12` to `8`: strictly smaller response for `β > 0`, equal at `β = 0`.
* Two hits: resampling `two` **jointly**, `KΛ two 1_A Vm < KΛ two 1_A Up` for `0 < β ≤ 1/40000`
  and equality at `β = 0`, through the four marginal identities read off the real operators.
* Reach: for `0 < β ≤ 1/40000`, strict response and D3 give `0 < KΛ two 1_A Up − KΛ two 1_A Vm ≤ q²`.
-/

namespace LatticeGauge.LocalLimit.Ext.W66.S67

open MeasureTheory Finset LatticeGauge.SignWitness
open LatticeGauge.LocalLimit.Ext.W66.Pato

namespace Flip

/-- The third link `k = (e₂, 1)`. -/
def k₀ : ZLink := (e 2, 1)

/-- All-`+` background. -/
def Up : Ω ℤˣ := fun _ => 1

/-- The exterior differing from `Up` only at `k`. -/
noncomputable def Vm : Ω ℤˣ := Function.update Up k₀ (-1)

/-- `Up` with `j` flipped (the first hit). -/
noncomputable def Uj : Ω ℤˣ := Function.update Up (two 1) (-1)

/-! ### Geometry, decided -/

theorem k_not_mem_star_i : k₀ ∉ star (two 0) := by decide
theorem j_mem_N_i : two 1 ∈ N (two 0) := by decide
theorem k_mem_N_j : k₀ ∈ N (two 1) := by decide
theorem k_ne_i : k₀ ≠ two 0 := by decide
theorem k_ne_j : k₀ ≠ two 1 := by decide
theorem i_ne_j : two 0 ≠ two 1 := by decide

theorem incident_i_eq : incident (two 0) =
    {((0, 0, 0, 0), 0, 1), ((0, -1, 0, 0), 0, 1), ((0, 0, 0, 0), 0, 2), ((0, 0, -1, 0), 0, 2),
      ((0, 0, 0, 0), 0, 3), ((0, 0, 0, -1), 0, 3)} := by decide

theorem incident_j_eq : incident (two 1) =
    {((0, 0, 0, 0), 0, 1), ((-1, 0, 0, 0), 0, 1), ((0, 0, 0, 0), 1, 2), ((0, 0, -1, 0), 1, 2),
      ((0, 0, 0, 0), 1, 3), ((0, 0, 0, -1), 1, 3)} := by decide

theorem updF_two_apply (U : Ω ℤˣ) (σ : Fin 2 → ℤˣ) (l : ZLink) :
    updF two U σ l = if l = two 0 then σ 0 else if l = two 1 then σ 1 else U l := by
  by_cases h0 : l = two 0
  · subst h0; rw [updF_apply_of_injective two_injective]; simp
  by_cases h1 : l = two 1
  · subst h1; rw [updF_apply_of_injective two_injective]
    rw [if_neg (by decide), if_pos rfl]
  rw [if_neg h0, if_neg h1]
  apply updF_eq_of_not_mem
  intro i; fin_cases i
  · exact fun h => h0 h.symm
  · exact fun h => h1 h.symm

/-! ### The fields -/

theorem Up_mem_Bev : Up ∈ Bev (two 0) 1 := fun _ _ => rfl

theorem d_i_Up : d (two 0) Up = 12 := d_of_Bev_plus Up_mem_Bev

theorem Vm_mem_Bev : Vm ∈ Bev (two 0) 1 := by
  intro l hl
  unfold Vm
  rw [Function.update_of_ne]
  · rfl
  · rintro rfl; exact k_not_mem_star_i (mem_N_iff.mp hl).2

theorem d_i_Vm : d (two 0) Vm = 12 := d_of_Bev_plus Vm_mem_Bev

/-- The first hit: with `j` flipped the configuration read by `i` is `+` except at `j`. -/
theorem update_Uj_i : Function.update Uj (two 0) 1 = fun l => if l = two 1 then (-1 : ℤˣ) else 1 := by
  funext l; unfold Uj Up
  by_cases h : l = two 0
  · subst h; rw [Function.update_self, if_neg i_ne_j]
  · rw [Function.update_of_ne h]
    by_cases hj : l = two 1
    · subst hj; simp
    · rw [Function.update_of_ne hj, if_neg hj]

/-- **The field of `i` drops from `12` to `8`** when `j` is flipped (one face of six). -/
theorem d_i_Uj : d (two 0) Uj = 8 := by
  rw [d_eq, incident_i_eq]
  simp only [tp, update_Uj_i]
  simp (config := {decide := true}) [Finset.sum_insert, word, two, signChar]
  norm_num

/-! ### One hit -/

variable {β : ℝ}

theorem K_i_Up : K signLaw β signChar (two 0) (ind (Aev (two 0))) Up = pK β 12 := by
  rw [K_ind_eq_pK, d_i_Up]

theorem K_i_Uj : K signLaw β signChar (two 0) (ind (Aev (two 0))) Uj = pK β 8 := by
  rw [K_ind_eq_pK, d_i_Uj]

/-- The flip at `k` is invisible to the single-link law of `i`. -/
theorem K_i_Vm_eq_Up (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) :
    K signLaw β signChar (two 0) (ind (Aev (two 0))) Vm
      = K signLaw β signChar (two 0) (ind (Aev (two 0))) Up :=
  K_ind_update_far hβ hs (two 0) k_not_mem_star_i Up (-1)

theorem pK_lt_pK (hβ : 0 < β) {x y : ℝ} (h : x < y) : pK β x < pK β y := by
  unfold pK
  have : Real.exp (-β * y) < Real.exp (-β * x) := Real.exp_lt_exp.mpr (by nlinarith)
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- **First hit, `β > 0`.** Flipping the neighbour `j` strictly lowers the response of `i`. -/
theorem first_hit_strict (hβ : 0 < β) :
    K signLaw β signChar (two 0) (ind (Aev (two 0))) Uj
      < K signLaw β signChar (two 0) (ind (Aev (two 0))) Up := by
  rw [K_i_Uj, K_i_Up]; exact pK_lt_pK hβ (by norm_num)

/-- **First hit, `β = 0`.** No response. -/
theorem first_hit_zero :
    K signLaw 0 signChar (two 0) (ind (Aev (two 0))) Uj
      = K signLaw 0 signChar (two 0) (ind (Aev (two 0))) Up := by
  rw [K_i_Uj, K_i_Up, pK_beta_zero, pK_beta_zero]

/-! ### The fields inside the block draw -/

theorem update_updF_Up_i (σ : Fin 2 → ℤˣ) :
    Function.update (updF two Up σ) (two 0) 1 = fun l => if l = two 1 then σ 1 else 1 := by
  funext l
  by_cases h : l = two 0
  · subst h; rw [Function.update_self, if_neg i_ne_j]
  · rw [Function.update_of_ne h, updF_two_apply, if_neg h]
    by_cases hj : l = two 1
    · rw [if_pos hj, if_pos hj]
    · rw [if_neg hj, if_neg hj]; rfl

theorem update_updF_Up_j (σ : Fin 2 → ℤˣ) :
    Function.update (updF two Up σ) (two 1) 1 = fun l => if l = two 0 then σ 0 else 1 := by
  funext l
  by_cases h : l = two 1
  · subst h; rw [Function.update_self, if_neg i_ne_j.symm]
  · rw [Function.update_of_ne h, updF_two_apply]
    by_cases hi : l = two 0
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi, if_neg h]; rfl

theorem update_updF_Vm_j (σ : Fin 2 → ℤˣ) :
    Function.update (updF two Vm σ) (two 1) 1
      = fun l => if l = two 0 then σ 0 else if l = k₀ then -1 else 1 := by
  funext l
  by_cases h : l = two 1
  · subst h; rw [Function.update_self, if_neg i_ne_j.symm, if_neg k_ne_j.symm]
  · rw [Function.update_of_ne h, updF_two_apply]
    by_cases hi : l = two 0
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi, if_neg h]
      unfold Vm Up
      by_cases hk : l = k₀
      · subst hk; rw [Function.update_self, if_pos rfl]
      · rw [Function.update_of_ne hk, if_neg hk]

theorem signChar_cases (u : ℤˣ) : (u = 1 ∧ signChar u = 1) ∨ (u = -1 ∧ signChar u = -1) := by
  rcases Int.units_eq_one_or u with h | h
  · exact Or.inl ⟨h, by rw [h]; exact signChar_one⟩
  · exact Or.inr ⟨h, by rw [h]; exact signChar_neg_one⟩

/-- Under the block draw on `Up`, the field of `i` reads `12` or `8` according to `σ 1`. -/
theorem d_i_updF_Up (σ : Fin 2 → ℤˣ) :
    d (two 0) (updF two Up σ) = if σ 1 = 1 then 12 else 8 := by
  rw [d_eq, incident_i_eq]
  simp only [tp, update_updF_Up_i]
  rcases signChar_cases (σ 1) with ⟨h, hs⟩ | ⟨h, hs⟩ <;>
    simp (config := {decide := true}) [Finset.sum_insert, word, two, hs, h, signChar_one, signChar_neg_one] <;> norm_num

/-- Symmetrically, the field of `j` reads `12` or `8` according to `σ 0`. -/
theorem d_j_updF_Up (σ : Fin 2 → ℤˣ) :
    d (two 1) (updF two Up σ) = if σ 0 = 1 then 12 else 8 := by
  rw [d_eq, incident_j_eq]
  simp only [tp, update_updF_Up_j]
  rcases signChar_cases (σ 0) with ⟨h, hs⟩ | ⟨h, hs⟩ <;>
    simp (config := {decide := true}) [Finset.sum_insert, word, two, hs, h, signChar_one, signChar_neg_one] <;> norm_num

/-- With `k` flipped, the field of `j` reads `8` or `4` according to `σ 0`: the second hit. -/
theorem d_j_updF_Vm (σ : Fin 2 → ℤˣ) :
    d (two 1) (updF two Vm σ) = if σ 0 = 1 then 8 else 4 := by
  rw [d_eq, incident_j_eq]
  simp only [tp, update_updF_Vm_j]
  rcases signChar_cases (σ 0) with ⟨h, hs⟩ | ⟨h, hs⟩ <;>
    simp (config := {decide := true}) [Finset.sum_insert, word, two, k₀, e, hs, h, signChar_one, signChar_neg_one] <;> norm_num

/-- The field of `i` does not see `k`, also inside the block draw. -/
theorem d_i_updF_Vm (σ : Fin 2 → ℤˣ) :
    d (two 0) (updF two Vm σ) = if σ 1 = 1 then 12 else 8 := by
  rw [← d_i_updF_Up σ]
  unfold d
  have hoff : ∀ l ∈ star (two 0), updF two Vm σ l = updF two Up σ l := by
    intro l hl
    rw [updF_two_apply, updF_two_apply]
    have hlk : l ≠ k₀ := fun h => k_not_mem_star_i (h ▸ hl)
    unfold Vm
    rw [Function.update_of_ne hlk]
  have h1 : ∀ u : ℤˣ, Hloc signChar (two 0) (Function.update (updF two Vm σ) (two 0) u)
      = Hloc signChar (two 0) (Function.update (updF two Up σ) (two 0) u) := by
    intro u
    apply Hloc_depends
    intro l hl
    by_cases h : l = two 0
    · subst h; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hoff l hl
  rw [h1, h1]

/-! ### Two hits: the four marginal identities on the real block -/

theorem ind_Aev_updF_i (U : Ω ℤˣ) (σ : Fin 2 → ℤˣ) :
    ind (Aev (two 0)) (updF two U σ) = if σ 0 = 1 then 1 else 0 := by
  classical
  unfold ind Aev
  rw [Set.indicator_apply]
  simp only [Set.mem_setOf_eq, Pi.one_apply, updF_two_apply, if_true]

theorem ind_Aev_updF_j (U : Ω ℤˣ) (σ : Fin 2 → ℤˣ) :
    ind (Aev (two 1)) (updF two U σ) = if σ 1 = 1 then 1 else 0 := by
  classical
  unfold ind Aev
  rw [Set.indicator_apply]
  simp only [Set.mem_setOf_eq, Pi.one_apply, updF_two_apply, if_neg i_ne_j.symm, if_true]

theorem isLocal_ind_Aev (ℓ : ZLink) : IsLocal (ind (Aev ℓ)) {ℓ} 1 := isLocal_ind (Aev_isLocalEvent ℓ)

/-- Reading a conditional law `pK β (d ℓ ·)` that takes two values on the block fibre as an
affine function of an indicator, then integrating with the block law. -/
theorem KΛ_affine (hR : Regime β signChar) (U : Ω ℤˣ) {φ : Ω ℤˣ → ℝ} (ℓ : ZLink) (a b : ℝ)
    (h : ∀ σ, φ (updF two U σ) = b + (a - b) * ind (Aev ℓ) (updF two U σ)) :
    KΛ signLaw β signChar two φ U = b + (a - b) * KΛ signLaw β signChar two (ind (Aev ℓ)) U := by
  rw [KΛ_congr_fun signLaw two U (g := fun W => b + (a - b) * ind (Aev ℓ) W) h]
  rw [KΛ_add signLaw hR two measurable_const (C := |b|) (fun _ => le_rfl)
    ((measurable_ind (Aev_isLocalEvent ℓ).measurable).const_mul _) (D := |a - b| * 1)
    (fun W => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_ind_le_one _ W) (abs_nonneg _)),
    KΛ_const signLaw hR, KΛ_smul]

/-- `p = b + (a − b) v` on `Up`. -/
theorem p_eq (hR : Regime β signChar) :
    KΛ signLaw β signChar two (ind (Aev (two 0))) Up
      = pK β 8 + (pK β 12 - pK β 8) * KΛ signLaw β signChar two (ind (Aev (two 1))) Up := by
  rw [← KΛ_K_mem signLaw hR two_injective 0 (isLocal_ind_Aev (two 0)).measurable
    (isLocal_ind_Aev (two 0)).bound Up]
  have h1 : K signLaw β signChar (two 0) (ind (Aev (two 0))) = fun W => pK β (d (two 0) W) :=
    funext fun W => K_ind_eq_pK (two 0) W
  rw [h1]
  apply KΛ_affine hR Up (two 1)
  intro σ
  rw [d_i_updF_Up, ind_Aev_updF_j]
  split_ifs <;> ring

/-- `v = b + (a − b) p` on `Up`. -/
theorem v_eq (hR : Regime β signChar) :
    KΛ signLaw β signChar two (ind (Aev (two 1))) Up
      = pK β 8 + (pK β 12 - pK β 8) * KΛ signLaw β signChar two (ind (Aev (two 0))) Up := by
  rw [← KΛ_K_mem signLaw hR two_injective 1 (isLocal_ind_Aev (two 1)).measurable
    (isLocal_ind_Aev (two 1)).bound Up]
  have h1 : K signLaw β signChar (two 1) (ind (Aev (two 1))) = fun W => pK β (d (two 1) W) :=
    funext fun W => K_ind_eq_pK (two 1) W
  rw [h1]
  apply KΛ_affine hR Up (two 0)
  intro σ
  rw [d_j_updF_Up, ind_Aev_updF_i]
  split_ifs <;> ring

/-- `p' = b + (a − b) v'` on `Vm`: `i` still does not see `k`. -/
theorem p'_eq (hR : Regime β signChar) :
    KΛ signLaw β signChar two (ind (Aev (two 0))) Vm
      = pK β 8 + (pK β 12 - pK β 8) * KΛ signLaw β signChar two (ind (Aev (two 1))) Vm := by
  rw [← KΛ_K_mem signLaw hR two_injective 0 (isLocal_ind_Aev (two 0)).measurable
    (isLocal_ind_Aev (two 0)).bound Vm]
  have h1 : K signLaw β signChar (two 0) (ind (Aev (two 0))) = fun W => pK β (d (two 0) W) :=
    funext fun W => K_ind_eq_pK (two 0) W
  rw [h1]
  apply KΛ_affine hR Vm (two 1)
  intro σ
  rw [d_i_updF_Vm, ind_Aev_updF_j]
  split_ifs <;> ring

/-- `v' = c + (b − c) p'` on `Vm`: `j` sees `k` (fields `8` or `4`). -/
theorem v'_eq (hR : Regime β signChar) :
    KΛ signLaw β signChar two (ind (Aev (two 1))) Vm
      = pK β 4 + (pK β 8 - pK β 4) * KΛ signLaw β signChar two (ind (Aev (two 0))) Vm := by
  rw [← KΛ_K_mem signLaw hR two_injective 1 (isLocal_ind_Aev (two 1)).measurable
    (isLocal_ind_Aev (two 1)).bound Vm]
  have h1 : K signLaw β signChar (two 1) (ind (Aev (two 1))) = fun W => pK β (d (two 1) W) :=
    funext fun W => K_ind_eq_pK (two 1) W
  rw [h1]
  apply KΛ_affine hR Vm (two 0)
  intro σ
  rw [d_j_updF_Vm, ind_Aev_updF_i]
  split_ifs <;> ring

/-- The arithmetic of the four identities (adapted from the coordination prototype
`via_absorption`): `p' < p`. -/
theorem marginals_lt {a b c p v p' v' : ℝ} (hab : b < a) (hbc : c < b) (hb : 0 < b)
    (hv : 0 ≤ v) (hp' : p' ≤ 1) (hi : p = b + (a - b) * v) (hj : v = b + (a - b) * p)
    (hi' : p' = b + (a - b) * v') (hj' : v' = c + (b - c) * p') : p' < p := by
  have gap : 0 < a - b := sub_pos.mpr hab
  have hp : 0 < p := by
    rw [hi]; exact add_pos_of_pos_of_nonneg hb (mul_nonneg gap.le hv)
  have h1 : b < v := by
    rw [hj]; exact lt_add_of_pos_right _ (mul_pos gap hp)
  have h2 : v' ≤ b := by
    rw [hj']
    have : (b - c) * p' ≤ (b - c) * 1 := mul_le_mul_of_nonneg_left hp' (sub_pos.mpr hbc).le
    linarith
  rw [hi, hi']
  exact add_lt_add_left (mul_lt_mul_of_pos_left (lt_of_le_of_lt h2 h1) gap) b

/-- **Second hit, `0 < β ≤ 1/40000`.** Resampling `i` and `j` jointly, the flip at `k` — which `i` does
not read — strictly lowers the probability that `i` comes out `+`. -/
theorem second_hit_strict (hβ : 0 < β) (hs : β ≤ 1 / 40000) :
    KΛ signLaw β signChar two (ind (Aev (two 0))) Vm
      < KΛ signLaw β signChar two (ind (Aev (two 0))) Up := by
  have hR : Regime β signChar := regime_sign hβ.le hs
  refine marginals_lt (a := pK β 12) (b := pK β 8) (c := pK β 4)
    (pK_lt_pK hβ (by norm_num)) (pK_lt_pK hβ (by norm_num)) (pK_pos β 8)
    (KΛ_nonneg signLaw hR two (ind_nonneg _) Up)
    (KΛ_le signLaw hR two (isLocal_ind_Aev (two 0)).measurable (abs_ind_le_one _) Vm)
    (p_eq hR) (v_eq hR) (p'_eq hR) (v'_eq hR)

/-- **Second hit, `β = 0`.** The two block probabilities coincide. -/
theorem second_hit_zero :
    KΛ signLaw 0 signChar two (ind (Aev (two 0))) Vm
      = KΛ signLaw 0 signChar two (ind (Aev (two 0))) Up := by
  have hR : Regime 0 signChar := regime_sign le_rfl (by norm_num)
  rw [p_eq hR, p'_eq hR, pK_beta_zero, pK_beta_zero]; ring

/-! ### Reach: the D3 ceiling on the same example -/

theorem inside_two_singleton_i : inside 2 {two 0} = star (two 0) := by
  rw [inside_two, ← halo_one_singleton, halo_succ, halo_zero]

/-- **D3 on the pinball.** The exteriors differ only at `k ∉ star i`, so `r = 2` is allowed
for the block `two` (which does **not** contain `star i`): `|p − p'| ≤ q²`. -/
theorem gap_le_q_sq (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) :
    |KΛ signLaw β signChar two (ind (Aev (two 0))) Up
      - KΛ signLaw β signChar two (ind (Aev (two 0))) Vm| ≤ q β ^ 2 := by
  have hR : Regime β signChar := regime_sign hβ hs
  have h := gap_same_block_directed_ind signLaw hR two_injective Up Vm (r := 2) (s := {two 0})
    (fun l hl _ => by
      rw [inside_two_singleton_i] at hl
      have hlk : l ≠ k₀ := fun h => k_not_mem_star_i (h ▸ hl)
      unfold Vm; rw [Function.update_of_ne hlk]) (Aev_isLocalEvent (two 0))
  rwa [card_singleton, Nat.cast_one, one_mul] at h

/-- Only D2 (no directed step): the block `two` covers `inside 1 {i} = {i}`, so `r = 1`. -/
theorem gap_le_q_D2 (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) :
    |KΛ signLaw β signChar two (ind (Aev (two 0))) Up
      - KΛ signLaw β signChar two (ind (Aev (two 0))) Vm| ≤ q β ^ 1 := by
  have hR : Regime β signChar := regime_sign hβ hs
  have h := gap_KΛ_ind signLaw hR two_injective two_injective Up Vm (r := 1) (s := {two 0})
    (fun l hl => by
      rw [inside_one, mem_singleton] at hl
      subst hl; exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩) (Aev_isLocalEvent (two 0))
  rwa [card_singleton, Nat.cast_one, one_mul] at h

/-- `star i ⊄ range two`: D2 alone cannot be invoked with `r = 2` here. -/
theorem star_i_not_subset_two : ¬ (∀ l ∈ star (two 0), l ∈ Set.range two) := by
  intro h
  obtain ⟨x, hx⟩ := h ((1, 0, 0, 0), 1) (by decide)
  fin_cases x <;> exact absurd hx (by decide)

/-- **Second hit for `0 < β ≤ 1/40000`**: `0 < p − p' ≤ q² ≤ (27/5000)²`. -/
theorem second_hit_window (hβ : 0 < β) (hs : β ≤ 1 / 40000) :
    0 < KΛ signLaw β signChar two (ind (Aev (two 0))) Up
        - KΛ signLaw β signChar two (ind (Aev (two 0))) Vm ∧
    KΛ signLaw β signChar two (ind (Aev (two 0))) Up
        - KΛ signLaw β signChar two (ind (Aev (two 0))) Vm ≤ q β ^ 2 ∧
    q β ^ 2 ≤ (27 / 5000 : ℝ) ^ 2 := by
  refine ⟨sub_pos.mpr (second_hit_strict hβ hs), ?_, ?_⟩
  · exact le_trans (le_abs_self _) (gap_le_q_sq hβ.le hs)
  · exact pow_q_le_pow_q₀ hβ.le hs 2

end Flip

end LatticeGauge.LocalLimit.Ext.W66.S67

/-! ## Axiom certificates -/

#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.k₀
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.Up
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.Vm
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.Uj
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.k_not_mem_star_i
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.j_mem_N_i
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.k_mem_N_j
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.k_ne_i
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.k_ne_j
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.i_ne_j
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.incident_i_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.incident_j_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.updF_two_apply
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.Up_mem_Bev
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.d_i_Up
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.Vm_mem_Bev
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.d_i_Vm
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.update_Uj_i
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.d_i_Uj
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.K_i_Up
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.K_i_Uj
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.K_i_Vm_eq_Up
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.pK_lt_pK
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.first_hit_strict
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.first_hit_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.update_updF_Up_i
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.update_updF_Up_j
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.update_updF_Vm_j
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.signChar_cases
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.d_i_updF_Up
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.d_j_updF_Up
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.d_j_updF_Vm
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.d_i_updF_Vm
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.ind_Aev_updF_i
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.ind_Aev_updF_j
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.isLocal_ind_Aev
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.KΛ_affine
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.p_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.v_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.p'_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.v'_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.marginals_lt
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.second_hit_strict
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.second_hit_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.inside_two_singleton_i
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.gap_le_q_sq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.gap_le_q_D2
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.star_i_not_subset_two
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Flip.second_hit_window
