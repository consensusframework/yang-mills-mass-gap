/-
# Stone 67 (I) — The boundary-blind share of the single-link law and the influence of the surroundings

Scientific architecture: GPT Astra / Can (tape 67-A, feasibility; tape 67-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility files `W67_Common.lean`, `W67_Influence.lean`
(gate 67-A, 2026-12-20). Base: commit d0a907e83905381a95f6d43c9916cc1ea24b8d6d (Version 66).

## The question

How much of the Wilson single-link law of Stone 66 can no boundary alter, and how far can one link be
influenced by its surroundings when only the **new value at that link** is compared?

## The statement

Throughout: `G` a group with `MeasurableSpace`, `MeasurableMul₂`, `MeasurableInv`; `μm` a σ-finite probability
on `G`; `Regime β χ` (χ measurable, `|χ| ≤ 1`, `0 ≤ β ≤ 1/40000`). No Haar, compactness, symmetry,
commutativity, trace or centrality. Local tests are `IsLocal f s C`; the factor-`1` statements take
`0 ≤ f ≤ C`, the signed ones `|f| ≤ C`.

* **Parameters.** `α = exp(-12β)`, `δ = 1 - α ≤ 12 β` (from `1 + x ≤ exp x`), `q = 18 δ ≤ 216 β`; in the
  regime `q ≤ q₀ = 27/5000 < 1` (`q_le_q₀`, `q_lt_one`); `q 0 = 0`. The upper bound on `β` enters **only**
  through `q_le_q₀`/`q_lt_one` and through `Regime` in the Stone 66 lemmas.
* **The common share.** `R i f = K i f - α · P i f`. For `0 ≤ f ≤ C` measurable, `α · P i f ≤ K i f`
  (`α_P_le_K`), hence `0 ≤ R i f ≤ δ C` (`R_nonneg`, `R_le`); `|R i f| ≤ δ C` for `|f| ≤ C` (`abs_R_le`);
  `R i c = δ c` (`R_const`); at `β = 0`, `K = P` and `R = 0` (`K_beta_zero`, `R_beta_zero`), with no `0/0`.
* **Locality.** `P i f` is local on `s.erase i` with bound `C` (`isLocal_P_erase`); `R i f` on
  `s.erase i ∪ N i` with bound `δ C` (`isLocal_R`), where `N i = (star i).erase i` (= `Pato.nbr i`); both lift
  to `t` and `t ∪ N i` when `s ⊆ insert i t` (`isLocal_P_of_subset_insert`, `isLocal_R_of_subset_insert`).
* **Degree.** `(N i).card ≤ 18` (`card_N_le`: six faces, at most three other links each); sharing a face is
  symmetric (`mem_N_comm`). The exact value `18` is not claimed in general.
* **Influence (Part II).** For measurable `D ⊆ G`, `π i D U = K i 1_{W | W i ∈ D} U` is the probability
  of the cylinder (`π_eq_ker`); `P i 1_{W | W i ∈ D} U = (μm D).toReal` (`P_ind_cylD`). B1: agreement on `N i` gives equality
  (`π_congr_N`). B2: `|π i D U - π i D V| ≤ δ` always (`abs_π_sub_le`, no factor `2`). B3: if `U, V` agree off
  `j`, the gap is at most `c i j = δ · [j ∈ N i]` (`abs_π_sub_le_c`, `c_diag = 0`), and every row sums to at
  most `q` over any finite set (`sum_c_le`). The coefficients bound the response to changing one link;
  no optimality is claimed.
* **Negative control.** If `k ≠ i`, `U k ≠ V k` and the singleton `{U k}` is measurable, the exterior
  cylinder `{W | W k = U k}` has probability `1` under `ker (one i) U` and `0` under `ker (one i) V`
  (`ker_whole_config_gap`). B2 concerns the resampled value, not the full configuration.

## What is and is not claimed

The distance is incidence on a common plaquette, not Euclidean distance; nothing here is a time, an update
order or a trajectory. No spectral gap, no continuum limit, no statement outside the regime.
`HasLatticeMassGap` is untouched.
-/

import LatticeGauge.WilsonDLRSpec
import LatticeGauge.WilsonSignResponse

/-! ## Block A: the share that no boundary can alter

`α = exp(-12β)`, `δ = 1 - α`, `q = 18 δ`.
`R i f = K i f - α · P i f` is the remainder of the single-link law after the
boundary-blind share `α · P i f` is removed.  For `0 ≤ f ≤ C` we prove
`0 ≤ R i f ≤ δ C`; `P i f` is local in `s.erase i` and `R i f` in
`s.erase i ∪ N i`, where `N i = (star i).erase i` has at most 18 links.
-/

namespace LatticeGauge.LocalLimit.Ext.W66.S67

open MeasureTheory Finset

/-! ## Parameters -/

/-- The boundary-blind share `α = exp(-12β)`. -/
noncomputable def α (β : ℝ) : ℝ := Real.exp (-(12 * β))

/-- The loss `δ = 1 - α`. -/
noncomputable def δ (β : ℝ) : ℝ := 1 - α β

/-- The contraction factor `q = 18 δ`. -/
noncomputable def q (β : ℝ) : ℝ := 18 * δ β

/-- The rational ceiling `q₀ = 27/5000` valid in the whole regime. -/
noncomputable def q₀ : ℝ := 27 / 5000

theorem α_pos (β : ℝ) : 0 < α β := Real.exp_pos _

theorem α_le_one {β : ℝ} (hβ : 0 ≤ β) : α β ≤ 1 := by
  unfold α; exact Real.exp_le_one_iff.mpr (by linarith)

theorem δ_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ δ β := by
  unfold δ; linarith [α_le_one hβ]

theorem δ_le_one (β : ℝ) : δ β ≤ 1 := by unfold δ; linarith [α_pos β]

/-- `δ ≤ 12 β`, from `1 + x ≤ exp x`. -/
theorem δ_le (β : ℝ) : δ β ≤ 12 * β := by
  unfold δ α; have := Real.add_one_le_exp (-(12 * β)); linarith

theorem α_add_δ (β : ℝ) : α β + δ β = 1 := by unfold δ; ring

theorem q_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ q β := by
  unfold q; linarith [δ_nonneg hβ]

theorem q_le (β : ℝ) : q β ≤ 216 * β := by unfold q; linarith [δ_le β]

theorem q₀_lt_one : q₀ < 1 := by unfold q₀; norm_num

theorem q₀_pos : 0 < q₀ := by unfold q₀; norm_num

/-- In the regime `β ≤ 1/40000` the contraction factor is at most `27/5000`. -/
theorem q_le_q₀ {β : ℝ} (hs : β ≤ 1 / 40000) : q β ≤ q₀ := by
  unfold q₀; linarith [q_le β]

theorem q_lt_one {β : ℝ} (hs : β ≤ 1 / 40000) : q β < 1 :=
  lt_of_le_of_lt (q_le_q₀ hs) q₀_lt_one

theorem α_zero : α 0 = 1 := by simp [α]

theorem δ_zero : δ 0 = 0 := by simp [δ, α_zero]

theorem q_zero : q 0 = 0 := by simp [q, δ_zero]

/-! ## The neighbourhood `N i` -/

/-- The 18 (at most) links sharing a face with `i`, without `i` itself. -/
def N (i : ZLink) : Finset ZLink := (star i).erase i

theorem N_eq_nbr (i : ZLink) : N i = Pato.nbr i := rfl

theorem not_mem_N (i : ZLink) : i ∉ N i := Finset.not_mem_erase i _

theorem mem_N_iff {i l : ZLink} : l ∈ N i ↔ l ≠ i ∧ l ∈ star i := Finset.mem_erase

theorem N_eq_biUnion (i : ZLink) :
    N i = (incident i).biUnion fun p => (faceLinks p).erase i := by
  ext l
  simp only [N, star, mem_erase, mem_biUnion]
  constructor
  · rintro ⟨hne, p, hp, hl⟩; exact ⟨p, hp, hne, hl⟩
  · rintro ⟨p, hp, hne, hl⟩; exact ⟨hne, p, hp, hl⟩

theorem card_faceLinks_le (p : ZPlaq) : (faceLinks p).card ≤ 4 := by
  unfold faceLinks
  refine le_trans (card_insert_le _ _) ?_
  refine Nat.succ_le_succ (le_trans (card_insert_le _ _) ?_)
  refine Nat.succ_le_succ (le_trans (card_insert_le _ _) ?_)
  rw [card_singleton]

theorem card_faceLinks_erase_le {i : ZLink} {p : ZPlaq} (hp : p ∈ incident i) :
    ((faceLinks p).erase i).card ≤ 3 := by
  rw [card_erase_of_mem (incident_adm_mem hp).2]
  have := card_faceLinks_le p
  omega

/-- **Degree bound.** `|N i| ≤ 18`: six faces, each with at most three other links. -/
theorem card_N_le (i : ZLink) : (N i).card ≤ 18 := by
  rw [N_eq_biUnion]
  refine le_trans (card_biUnion_le) ?_
  calc ∑ p ∈ incident i, ((faceLinks p).erase i).card
      ≤ ∑ _p ∈ incident i, 3 := sum_le_sum fun p hp => card_faceLinks_erase_le hp
    _ = 18 := by rw [sum_const, card_incident]; rfl

/-- Sharing a face is symmetric: `l ∈ N i ↔ i ∈ N l`. -/
theorem mem_N_comm {i l : ZLink} : l ∈ N i ↔ i ∈ N l := by
  simp only [N_eq_biUnion, mem_biUnion, mem_erase]
  constructor
  · rintro ⟨p, hp, hne, hl⟩
    exact ⟨p, mem_incident_of (incident_adm_mem hp).1 hl, hne.symm, (incident_adm_mem hp).2⟩
  · rintro ⟨p, hp, hne, hl⟩
    exact ⟨p, mem_incident_of (incident_adm_mem hp).1 hl, hne.symm, (incident_adm_mem hp).2⟩

theorem erase_subset_of_subset_insert {s t : Finset ZLink} {i : ZLink} (h : s ⊆ insert i t) :
    s.erase i ⊆ t := by
  intro l hl
  rw [mem_erase] at hl
  rcases mem_insert.mp (h hl.2) with h' | h'
  · exact absurd h' hl.1
  · exact h'

theorem erase_union_star_eq (s : Finset ZLink) (i : ZLink) :
    (s ∪ star i).erase i = s.erase i ∪ N i := by
  ext l; simp only [N, mem_erase, mem_union]; tauto

/-! ## Operator algebra of `K` under the regime -/

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem abs_bW_mul_le (hR : Regime β χ) (ℓ : ZLink) {f : Ω G → ℝ} {C : ℝ} (hf : ∀ U, |f U| ≤ C)
    (U : Ω G) : |bW β χ ℓ U * f U| ≤ C := by
  rw [abs_mul, abs_of_pos (bW_pos ℓ U)]
  calc bW β χ ℓ U * |f U| ≤ 1 * |f U| :=
        mul_le_mul_of_nonneg_right (bW_le_one hR ℓ U) (abs_nonneg _)
    _ ≤ C := by rw [one_mul]; exact hf U

theorem K_add (hR : Regime β χ) (ℓ : ZLink) {f g : Ω G → ℝ} {C D : ℝ} (mf : Measurable f)
    (hf : ∀ U, |f U| ≤ C) (mg : Measurable g) (hg : ∀ U, |g U| ≤ D) (U : Ω G) :
    K μm β χ ℓ (fun V => f V + g V) U = K μm β χ ℓ f U + K μm β χ ℓ g U := by
  unfold K
  rw [← add_div]
  congr 1
  have : (fun V => bW β χ ℓ V * (f V + g V)) = fun V => bW β χ ℓ V * f V + bW β χ ℓ V * g V := by
    funext V; ring
  rw [this]
  exact P_add μm (one ℓ) ((measurable_bW hR.mχ ℓ).mul mf) (abs_bW_mul_le hR ℓ hf)
    ((measurable_bW hR.mχ ℓ).mul mg) (abs_bW_mul_le hR ℓ hg) U

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem K_smul (ℓ : ZLink) (f : Ω G → ℝ) (a : ℝ) (U : Ω G) :
    K μm β χ ℓ (fun V => a * f V) U = a * K μm β χ ℓ f U := by
  unfold K
  rw [← mul_div_assoc]
  congr 1
  have : (fun V => bW β χ ℓ V * (a * f V)) = fun V => a * (bW β χ ℓ V * f V) := by
    funext V; ring
  rw [this, P_smul]

theorem K_const (hR : Regime β χ) (ℓ : ZLink) (c : ℝ) (U : Ω G) :
    K μm β χ ℓ (fun _ => c) U = c := by
  have : (fun _ : Ω G => c) = fun V => c * (fun _ : Ω G => (1 : ℝ)) V := by funext V; simp
  rw [this, K_smul, K_one μm hR ℓ U, mul_one]

theorem K_sub (hR : Regime β χ) (ℓ : ZLink) {f g : Ω G → ℝ} {C D : ℝ} (mf : Measurable f)
    (hf : ∀ U, |f U| ≤ C) (mg : Measurable g) (hg : ∀ U, |g U| ≤ D) (U : Ω G) :
    K μm β χ ℓ (fun V => f V - g V) U = K μm β χ ℓ f U - K μm β χ ℓ g U := by
  have : (fun V => f V - g V) = fun V => f V + (-1) * g V := by funext V; ring
  rw [this, K_add μm hR ℓ mf hf (mg.const_mul _) (fun U => by
    rw [abs_mul, abs_neg, abs_one, one_mul]; exact hg U) U, K_smul]
  ring

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem P_sub (ℓ : ZLink) {f g : Ω G → ℝ} {C D : ℝ} (mf : Measurable f)
    (hf : ∀ U, |f U| ≤ C) (mg : Measurable g) (hg : ∀ U, |g U| ≤ D) (U : Ω G) :
    P μm (one ℓ) (fun V => f V - g V) U = P μm (one ℓ) f U - P μm (one ℓ) g U := by
  have : (fun V => f V - g V) = fun V => f V + (-1) * g V := by funext V; ring
  rw [this, P_add μm (one ℓ) mf hf (mg.const_mul _) (fun U => by
    rw [abs_mul, abs_neg, abs_one, one_mul]; exact hg U) U, P_smul]
  ring

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- `β = 0`: the Wilson law of one link is the blind replacement, `K = P`. No `0/0`. -/
theorem K_beta_zero (ℓ : ZLink) (f : Ω G → ℝ) (U : Ω G) :
    K μm 0 χ ℓ f U = P μm (one ℓ) f U := by
  unfold K Z bW
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  rw [P_const, div_one]

/-! ## The common share and the remainder -/

/-- **The common share.** For `0 ≤ f` bounded and measurable, `α · P i f ≤ K i f`. -/
theorem α_P_le_K (hR : Regime β χ) (ℓ : ZLink) {f : Ω G → ℝ} {C : ℝ} (mf : Measurable f)
    (h0 : ∀ U, 0 ≤ f U) (hC : ∀ U, f U ≤ C) (U : Ω G) :
    α β * P μm (one ℓ) f U ≤ K μm β χ ℓ f U := by
  have habs : ∀ U, |f U| ≤ C := fun U => by rw [abs_of_nonneg (h0 U)]; exact hC U
  have hZ := Z_pos μm hR ℓ U
  unfold K
  rw [le_div_iff₀ hZ]
  have hPf : 0 ≤ P μm (one ℓ) f U := P_nonneg μm (one ℓ) h0 U
  calc α β * P μm (one ℓ) f U * Z μm β χ ℓ U
      ≤ α β * P μm (one ℓ) f U * 1 := by
        apply mul_le_mul_of_nonneg_left (Z_le_one μm hR ℓ U)
        exact mul_nonneg (α_pos β).le hPf
    _ = P μm (one ℓ) (fun V => α β * f V) U := by rw [mul_one, P_smul]
    _ ≤ P μm (one ℓ) (fun V => bW β χ ℓ V * f V) U := by
        refine P_mono μm (one ℓ) (mf.const_mul _) (C := C) (fun U => ?_)
          ((measurable_bW hR.mχ ℓ).mul mf) (abs_bW_mul_le hR ℓ habs) (fun U => ?_) U
        · rw [abs_mul, abs_of_pos (α_pos β), abs_of_nonneg (h0 U)]
          calc α β * f U ≤ 1 * f U := mul_le_mul_of_nonneg_right (α_le_one hR.hβ) (h0 U)
            _ ≤ C := by rw [one_mul]; exact hC U
        · exact mul_le_mul_of_nonneg_right (exp_neg_le_bW hR ℓ U) (h0 U)

/-- The remainder `R i f = K i f − α P i f`. -/
noncomputable def R (β : ℝ) (χ : G → ℝ) (ℓ : ZLink) (f : Ω G → ℝ) (U : Ω G) : ℝ :=
  K μm β χ ℓ f U - α β * P μm (one ℓ) f U

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem K_eq_αP_add_R (ℓ : ZLink) (f : Ω G → ℝ) (U : Ω G) :
    K μm β χ ℓ f U = α β * P μm (one ℓ) f U + R μm β χ ℓ f U := by unfold R; ring

theorem R_nonneg (hR : Regime β χ) (ℓ : ZLink) {f : Ω G → ℝ} {C : ℝ} (mf : Measurable f)
    (h0 : ∀ U, 0 ≤ f U) (hC : ∀ U, f U ≤ C) (U : Ω G) : 0 ≤ R μm β χ ℓ f U := by
  unfold R; linarith [α_P_le_K μm hR ℓ mf h0 hC U]

/-- The remainder of a constant is `δ c`. -/
theorem R_const (hR : Regime β χ) (ℓ : ZLink) (c : ℝ) (U : Ω G) :
    R μm β χ ℓ (fun _ => c) U = δ β * c := by
  unfold R; rw [K_const μm hR, P_const, δ]; ring

/-- **The remainder costs at most `δ C`.** -/
theorem R_le (hR : Regime β χ) (ℓ : ZLink) {f : Ω G → ℝ} {C : ℝ} (mf : Measurable f)
    (h0 : ∀ U, 0 ≤ f U) (hC : ∀ U, f U ≤ C) (U : Ω G) : R μm β χ ℓ f U ≤ δ β * C := by
  have habs : ∀ U, |f U| ≤ C := fun U => by rw [abs_of_nonneg (h0 U)]; exact hC U
  have hC0 : 0 ≤ C := le_trans (h0 U) (hC U)
  -- apply the lower bound to `g = C - f`
  have hg := R_nonneg μm hR ℓ (f := fun V => C - f V) (C := C) (measurable_const.sub mf)
    (fun U => by dsimp only; linarith [hC U]) (fun U => by dsimp only; linarith [h0 U]) U
  have hsplit : R μm β χ ℓ (fun V => C - f V) U = δ β * C - R μm β χ ℓ f U := by
    unfold R
    rw [K_sub μm hR ℓ measurable_const (C := C) (fun _ => by rw [abs_of_nonneg hC0]) mf habs U,
      P_sub μm ℓ measurable_const (C := C) (fun _ => by rw [abs_of_nonneg hC0]) mf habs U,
      K_const μm hR, P_const, δ]
    ring
  linarith

/-- Signed version: `|R i f| ≤ δ C` whenever `|f| ≤ C`. -/
theorem abs_R_le (hR : Regime β χ) (ℓ : ZLink) {f : Ω G → ℝ} {C : ℝ} (mf : Measurable f)
    (hf : ∀ U, |f U| ≤ C) (U : Ω G) : |R μm β χ ℓ f U| ≤ δ β * C := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hf U)
  -- shift: f + C ∈ [0, 2C]
  have h1 := R_nonneg μm hR ℓ (f := fun V => f V + C) (C := 2 * C) (mf.add_const _)
    (fun U => by dsimp only; linarith [(abs_le.mp (hf U)).1]) (fun U => by dsimp only; linarith [(abs_le.mp (hf U)).2]) U
  have h2 := R_le μm hR ℓ (f := fun V => f V + C) (C := 2 * C) (mf.add_const _)
    (fun U => by dsimp only; linarith [(abs_le.mp (hf U)).1]) (fun U => by dsimp only; linarith [(abs_le.mp (hf U)).2]) U
  have hsplit : R μm β χ ℓ (fun V => f V + C) U = R μm β χ ℓ f U + δ β * C := by
    unfold R
    rw [K_add μm hR ℓ mf hf measurable_const (C := C) (fun _ => by rw [abs_of_nonneg hC0]) U,
      P_add μm (one ℓ) mf hf measurable_const (C := C) (fun _ => by rw [abs_of_nonneg hC0]) U,
      K_const μm hR, P_const, δ]
    ring
  rw [abs_le]; constructor <;> linarith

theorem measurable_R (hR : Regime β χ) (ℓ : ZLink) {f : Ω G → ℝ} (mf : Measurable f) :
    Measurable (R μm β χ ℓ f) :=
  (measurable_K μm hR.mχ ℓ mf).sub ((measurable_P μm (one ℓ) mf).const_mul _)

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- `β = 0`: the remainder vanishes identically. -/
theorem R_beta_zero (ℓ : ZLink) (f : Ω G → ℝ) (U : Ω G) : R μm 0 χ ℓ f U = 0 := by
  unfold R; rw [K_beta_zero, α_zero, one_mul, sub_self]

/-! ## Locality of the two pieces -/

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- `P i f` is local in `s.erase i`, with the same bound. -/
theorem isLocal_P_erase (ℓ : ZLink) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) : IsLocal (P μm (one ℓ) f) (s.erase ℓ) C := by
  have h := isLocal_P μm (one ℓ) hf
  have hs : s.filter (fun l => l ∉ Set.range (one ℓ)) = s.erase ℓ := by
    ext l; simp [range_one, mem_erase, and_comm]
  rwa [hs] at h

/-- `R i f` is local in `s.erase i ∪ N i`, with the bound `δ C`. -/
theorem isLocal_R (hR : Regime β χ) (ℓ : ZLink) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) : IsLocal (R μm β χ ℓ f) (s.erase ℓ ∪ N ℓ) (δ β * C) where
  measurable := measurable_R μm hR ℓ hf.measurable
  nonneg := mul_nonneg (δ_nonneg hR.hβ) hf.nonneg
  bound := abs_R_le μm hR ℓ hf.measurable hf.bound
  depends U V h := by
    unfold R
    have hK := (isLocal_K μm hR ℓ hf).depends U V (by rwa [erase_union_star_eq])
    have hP := (isLocal_P_erase μm ℓ hf).depends U V fun l hl => h l (mem_union_left _ hl)
    rw [hK, hP]

/-- `K i f` is local in `s.erase i ∪ N i` (restatement of the 66 lemma). -/
theorem isLocal_K' (hR : Regime β χ) (ℓ : ZLink) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) : IsLocal (K μm β χ ℓ f) (s.erase ℓ ∪ N ℓ) C := by
  have h := isLocal_K μm hR ℓ hf; rwa [erase_union_star_eq] at h

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- Lifting the supports: if `s ⊆ insert i t` then `P i f` lives on `t` and `R i f` on `t ∪ N i`. -/
theorem isLocal_P_of_subset_insert (ℓ : ZLink) {f : Ω G → ℝ} {s t : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) (hst : s ⊆ insert ℓ t) : IsLocal (P μm (one ℓ) f) t C :=
  (isLocal_P_erase μm ℓ hf).mono (erase_subset_of_subset_insert hst) le_rfl

theorem isLocal_R_of_subset_insert (hR : Regime β χ) (ℓ : ZLink) {f : Ω G → ℝ}
    {s t : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) (hst : s ⊆ insert ℓ t) :
    IsLocal (R μm β χ ℓ f) (t ∪ N ℓ) (δ β * C) :=
  (isLocal_R μm hR ℓ hf).mono (union_subset_union (erase_subset_of_subset_insert hst) (Finset.Subset.refl _)) le_rfl

end LatticeGauge.LocalLimit.Ext.W66.S67

/-! ## Part II — Block B: the influence of the surroundings on one link

Only the **new value at `i`** is compared: `π i D U = K i 1_{U i ∈ D} (U)`.
B1: agreement on `N i` gives equality.  B2: `|π U − π V| ≤ δ` always.
B3: if `U, V` differ at most at `j`, the gap is at most `c i j = δ·[j ∈ N i]`,
and every row sums to at most `q = 18 δ`.
Negative control: if `k ≠ i`, `U k ≠ V k` and `{U k}` is measurable, the copied
exterior distinguishes the full laws under `ker (one i)` with gap `1`.
-/

namespace LatticeGauge.LocalLimit.Ext.W66.S67

open MeasureTheory Finset

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-- The cylinder "the value at `i` lies in `D`". -/
def cylD (i : ZLink) (D : Set G) : Set (Ω G) := {U | U i ∈ D}

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem cylD_isLocalEvent (i : ZLink) {D : Set G} (hD : MeasurableSet D) :
    IsLocalEvent (cylD i D) {i} where
  measurable := by
    show MeasurableSet ((fun U : Ω G => U i) ⁻¹' D)
    exact measurable_pi_apply i hD
  depends U V h := by
    simp only [cylD, Set.mem_setOf_eq]; rw [h i (mem_singleton_self i)]

omit [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem ind_cylD_update (i : ZLink) (D : Set G) (U : Ω G) (u : G) :
    ind (cylD i D) (Function.update U i u) = D.indicator 1 u := by
  classical
  unfold ind cylD
  rw [Set.indicator_apply, Set.indicator_apply]
  simp only [Set.mem_setOf_eq, Function.update_self, Pi.one_apply]

omit [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem ind_cylD_le_one (i : ZLink) (D : Set G) (U : Ω G) : ind (cylD i D) U ≤ 1 :=
  (abs_le.mp (abs_ind_le_one _ U)).2

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- The blind replacement gives exactly `m(D)`. -/
theorem P_ind_cylD (i : ZLink) {D : Set G} (hD : MeasurableSet D) (U : Ω G) :
    P μm (one i) (ind (cylD i D)) U = (μm D).toReal := by
  rw [P_one]
  simp only [ind_cylD_update]
  exact integral_indicator_one hD

/-- The influence functional `π i D U = K i 1_{cylD i D} U`. -/
noncomputable def π (β : ℝ) (χ : G → ℝ) (i : ZLink) (D : Set G) (U : Ω G) : ℝ :=
  K μm β χ i (ind (cylD i D)) U

/-- `π` is the probability that the kernel `ker (one i) U` gives to the cylinder. -/
theorem π_eq_ker (hR : Regime β χ) (i : ZLink) {D : Set G} (hD : MeasurableSet D) (U : Ω G) :
    π μm β χ i D U = (ker μm β χ (one i) U (cylD i D)).toReal := by
  unfold π
  rw [ker_apply_eq μm hR (one i) U (cylD_isLocalEvent i hD).measurable, KΛ_one_eq,
    ENNReal.toReal_ofReal (K_nonneg μm hR i (ind_nonneg _) U)]

theorem π_nonneg (hR : Regime β χ) (i : ZLink) (D : Set G) (U : Ω G) : 0 ≤ π μm β χ i D U :=
  K_nonneg μm hR i (ind_nonneg _) U

theorem π_le_one (hR : Regime β χ) (i : ZLink) {D : Set G} (hD : MeasurableSet D) (U : Ω G) :
    π μm β χ i D U ≤ 1 :=
  (abs_le.mp (abs_K_le μm hR i (isLocal_ind (cylD_isLocalEvent i hD)).measurable
    (abs_ind_le_one _) U)).2

/-- **B1.** Agreement on `N i` (the old value at `i` may differ) gives the same law. -/
theorem π_congr_N (hR : Regime β χ) (i : ZLink) {D : Set G} (hD : MeasurableSet D) {U V : Ω G}
    (h : ∀ l ∈ N i, U l = V l) : π μm β χ i D U = π μm β χ i D V := by
  unfold π
  have hloc := isLocal_K' μm hR i (isLocal_ind (cylD_isLocalEvent i hD))
  apply hloc.depends
  intro l hl
  rw [erase_singleton, empty_union] at hl
  exact h l hl

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- `π = α·m(D) + R i 1_D`: the share `α m(D)` is blind to the boundary. -/
theorem π_eq_add_R (i : ZLink) {D : Set G} (hD : MeasurableSet D) (U : Ω G) :
    π μm β χ i D U = α β * (μm D).toReal + R μm β χ i (ind (cylD i D)) U := by
  unfold π; rw [K_eq_αP_add_R, P_ind_cylD μm i hD]

/-- **B2.** For any two configurations the gap is at most `δ` (no factor 2). -/
theorem abs_π_sub_le (hR : Regime β χ) (i : ZLink) {D : Set G} (hD : MeasurableSet D)
    (U V : Ω G) : |π μm β χ i D U - π μm β χ i D V| ≤ δ β := by
  rw [π_eq_add_R μm i hD, π_eq_add_R μm i hD]
  have hl := isLocal_ind (cylD_isLocalEvent i hD)
  have a1 := R_nonneg μm hR i hl.measurable (ind_nonneg _) (ind_cylD_le_one i D) U
  have a2 := R_le μm hR i hl.measurable (ind_nonneg _) (ind_cylD_le_one i D) U
  have b1 := R_nonneg μm hR i hl.measurable (ind_nonneg _) (ind_cylD_le_one i D) V
  have b2 := R_le μm hR i hl.measurable (ind_nonneg _) (ind_cylD_le_one i D) V
  rw [mul_one] at a2 b2
  rw [abs_le]; constructor <;> linarith

/-- **B3.** The influence coefficient of `j` on `i`: `δ` if they share a face, else `0`. -/
noncomputable def c (β : ℝ) (i j : ZLink) : ℝ := if j ∈ N i then δ β else 0

theorem c_diag (β : ℝ) (i : ZLink) : c β i i = 0 := by
  unfold c; rw [if_neg (not_mem_N i)]

theorem c_nonneg {β : ℝ} (hβ : 0 ≤ β) (i j : ZLink) : 0 ≤ c β i j := by
  unfold c; split_ifs
  · exact δ_nonneg hβ
  · exact le_rfl

theorem c_of_not_mem {β : ℝ} {i j : ZLink} (h : j ∉ N i) : c β i j = 0 := by
  unfold c; rw [if_neg h]

theorem c_of_mem {β : ℝ} {i j : ZLink} (h : j ∈ N i) : c β i j = δ β := by
  unfold c; rw [if_pos h]

/-- If `U` and `V` agree off `j`, the gap is at most `c i j`. -/
theorem abs_π_sub_le_c (hR : Regime β χ) (i : ZLink) {D : Set G} (hD : MeasurableSet D)
    {j : ZLink} {U V : Ω G} (h : ∀ l, l ≠ j → U l = V l) :
    |π μm β χ i D U - π μm β χ i D V| ≤ c β i j := by
  unfold c; split_ifs with hj
  · exact abs_π_sub_le μm hR i hD U V
  · rw [π_congr_N μm hR i hD (fun l hl => h l (fun hlj => hj (hlj ▸ hl))), sub_self, abs_zero]

/-- **Row sum.** For every finite `T`, `∑_{j ∈ T} c i j ≤ q = 18 δ`. -/
theorem sum_c_le {β : ℝ} (hβ : 0 ≤ β) (i : ZLink) (T : Finset ZLink) :
    ∑ j ∈ T, c β i j ≤ q β := by
  unfold c
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hsub : T.filter (fun j => j ∈ N i) ⊆ N i := fun j hj => (mem_filter.mp hj).2
  have hcard : ((T.filter (fun j => j ∈ N i)).card : ℝ) ≤ 18 := by
    exact_mod_cast le_trans (card_le_card hsub) (card_N_le i)
  unfold q
  exact mul_le_mul_of_nonneg_right hcard (δ_nonneg hβ)

/-- Row sum over the neighbourhood itself. -/
theorem sum_c_N_le {β : ℝ} (hβ : 0 ≤ β) (i : ZLink) : ∑ j ∈ N i, c β i j ≤ q β :=
  sum_c_le hβ i (N i)

/-! ## Negative control: the whole configuration is not the right object -/

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- `K i f U` only reads `f` on the fibre `{U[i ← u]}`. -/
theorem K_congr_update (i : ZLink) {f g : Ω G → ℝ} (U : Ω G)
    (h : ∀ u, f (Function.update U i u) = g (Function.update U i u)) :
    K μm β χ i f U = K μm β χ i g U := by
  unfold K
  congr 1
  rw [P_one, P_one]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only; rw [h u]

/-- **The copied exterior distinguishes with gap `1`.** Suppose `k ≠ i`, `U k ≠ V k` and
the singleton `{U k}` is measurable. The cylinder `{W | W k = U k}` has probability `1`
under `ker (one i) U` and `0` under `ker (one i) V`. Thus B2 need not hold for the full
law of the configuration; it compares the new value at `i`. -/
theorem ker_whole_config_gap (hR : Regime β χ) (i k : ZLink) (hki : k ≠ i) (U V : Ω G)
    (hUV : U k ≠ V k) (hg : MeasurableSet ({U k} : Set G)) :
    ker μm β χ (one i) U (cylD k {U k}) = 1 ∧ ker μm β χ (one i) V (cylD k {U k}) = 0 := by
  have hm := (cylD_isLocalEvent k hg).measurable
  constructor
  · rw [ker_apply_eq μm hR _ _ hm, KΛ_one_eq,
      K_congr_update μm i U (g := fun _ => (1 : ℝ)) (fun u => ?_), K_const μm hR, ENNReal.ofReal_one]
    apply ind_of_mem
    show Function.update U i u k ∈ ({U k} : Set G)
    rw [Function.update_of_ne hki]; exact Set.mem_singleton _
  · rw [ker_apply_eq μm hR _ _ hm, KΛ_one_eq,
      K_congr_update μm i V (g := fun _ => (0 : ℝ)) (fun u => ?_), K_const μm hR, ENNReal.ofReal_zero]
    apply ind_of_not_mem
    show Function.update V i u k ∉ ({U k} : Set G)
    rw [Function.update_of_ne hki, Set.mem_singleton_iff]
    exact fun h => hUV h.symm

end LatticeGauge.LocalLimit.Ext.W66.S67

/-! ## Axiom certificates -/

#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.α
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.δ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.q
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.q₀
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.α_pos
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.α_le_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.δ_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.δ_le_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.δ_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.α_add_δ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.q_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.q_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.q₀_lt_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.q₀_pos
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.q_le_q₀
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.q_lt_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.α_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.δ_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.q_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.N
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.N_eq_nbr
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.not_mem_N
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.mem_N_iff
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.N_eq_biUnion
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.card_faceLinks_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.card_faceLinks_erase_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.card_N_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.mem_N_comm
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.erase_subset_of_subset_insert
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.erase_union_star_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.abs_bW_mul_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.K_add
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.K_smul
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.K_const
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.K_sub
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.P_sub
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.K_beta_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.α_P_le_K
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.R
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.K_eq_αP_add_R
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.R_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.R_const
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.R_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.abs_R_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.measurable_R
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.R_beta_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.isLocal_P_erase
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.isLocal_R
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.isLocal_K'
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.isLocal_P_of_subset_insert
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.isLocal_R_of_subset_insert
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.cylD
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.cylD_isLocalEvent
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.ind_cylD_update
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.ind_cylD_le_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.P_ind_cylD
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.π
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.π_eq_ker
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.π_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.π_le_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.π_congr_N
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.π_eq_add_R
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.abs_π_sub_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.c
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.c_diag
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.c_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.c_of_not_mem
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.c_of_mem
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.abs_π_sub_le_c
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.sum_c_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.sum_c_N_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.K_congr_update
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.ker_whole_config_gap
