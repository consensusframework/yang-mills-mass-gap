/-
# Stone 64 (II) — The recentred window, the exact transport of the restricted functional,
# and the comparison of two periodic volumes for a general local observable

Scientific architecture: GPT Astra / Can (tape 64-A, feasibility; tape 64-L, construction).
Construction: Claude Fable 5.1 (Claude Code), promoted from the feasibility file `S64B_Compare.lean`
(gate 64-A, 2026-12-16). Base: commit 509d79a3b75317bcdf9a197994815d8401d08571 (Version 63).

## The question

Given a local observable `f` of `ℤ⁴` with support in the box of radius `d`, how far apart can two finite-volume
means `A_M f`, `A_N f` be, with a bound depending on the number of links read and not on the volume?

## The statement

Recentring by `a = R + d` (`jSite`, `jLink`, `shiftAll_qSite`, `g_apply`) places the projected support inside the box
`[0, 2(R+d)]⁴` at depth `≥ R + 1` (`inBox_jSite`, `depth_jSite`) whenever `2(R+d) + 2 ≤ L`, and the cast between two
tori is exact on it (`castLink_jLink`, for `M ≤ N`).
* `sL L a s`: the recentred support; `card_supportLinkFinset_sL_le`: at most `|s|` torus links — the constant
  counts the links read, never the window.
* `sL_separated`: `WalkBarrierSeparated (sL L (R+d) s) (ext (2(R+d))) (R+1)`.
* `restricted_g_eq`: for `2(R+d)+2 ≤ M ≤ N` and **any** `β`, `χ`, the two activity-restricted expectations of
  the recentred observable (`ActivityWindow.activityRestrictedExpectation_transport`) are equal.
* `gibbs_g`: the full mean of the recentred observable is `A μm L β χ f` (translation invariance of Stone 63 (IV)).
* `abs_A_sub_restricted_le`: in the regime `0 ≤ β ≤ 1/40000`, `χ` measurable, `|χ| ≤ 1`, the Version 51 local
  bound gives `|A_L f − restricted| ≤ 2 C exp(8|s|/113) E R`, with `E R = exp(−(R+1)/2)` of Stone 63 (V).
* **`abs_A_sub_A_le`**: with `K64 C n = 4 C exp(8 n / 113)`, for `2(R+d)+2 ≤ M ≤ N`:
  `|A μm M β χ f − A μm N β χ f| ≤ K64 C s.card * E R` (two local bounds plus the exact transport).

## What is and is not claimed

A comparison of two finite volumes in the stated regime, for one observable at a time, at fixed lattice spacing.
No limit is taken here, no infinite-volume object is defined, and nothing is claimed outside the regime.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import Mathlib
import LatticeGauge.LocalObservableDomain

open MeasureTheory

namespace LatticeGauge
namespace LocalLimit

open ActivityWindow SquareWindow SquareWindowComparison SquareCorrelation

/-! ## B1 — recentring the whole lattice by `a = R + d` -/

section Recentre
variable {L : ℕ} [NeZero L]

/-- The constant vector `(a, a, a, a)`. -/
def vec (a : ℕ) : ZSite := ((a : ℤ), (a : ℤ), (a : ℤ), (a : ℤ))

/-- The recentred projection: `j_L(z) = q_L(z + (a,a,a,a))`. -/
def jSite (L : ℕ) [NeZero L] (a : ℕ) (z : ZSite) : Site L := qSite L (z + vec a)
def jLink (L : ℕ) [NeZero L] (a : ℕ) (l : ZLink) : Link L := (jSite L a l.1, l.2)

/-- `(translate d)^[n] U` reads `U` at the `n`-fold shifted site (same orientation as the base). -/
theorem translate_iterate_apply' {G : Type*} (d : Dir) (n : ℕ) (U : Config L G) (ℓ : Link L) :
    (translate d)^[n] U ℓ = U ((fun y : Site L => shift y d)^[n] ℓ.1, ℓ.2) := by
  induction n generalizing ℓ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply' (translate d) n U,
      Function.iterate_succ_apply (fun y : Site L => shift y d) n ℓ.1]
    exact ih (shift ℓ.1 d, ℓ.2)

/-- `transAll a U ℓ = U (shiftAll a ℓ.1, ℓ.2)`. -/
theorem transAll_apply {G : Type*} (a : ℕ) (U : Config L G) (ℓ : Link L) :
    transAll a U ℓ = U (shiftAll a ℓ.1, ℓ.2) := by
  unfold transAll shiftAll
  rw [translate_iterate_apply', translate_iterate_apply', translate_iterate_apply', translate_iterate_apply']

/-- `shiftAll a (q z) = q (z + (a,a,a,a))`: the recentring commutes with the projection. -/
theorem shiftAll_qSite (a : ℕ) (z : ZSite) : shiftAll a (qSite L z) = jSite L a z := by
  unfold shiftAll jSite qSite vec
  rw [shift_iterate_coord3, shift_iterate_coord2, shift_iterate_coord1, shift_iterate_coord0]
  simp only [Prod.mk.injEq]
  exact ⟨(modFin_add_nat _ _).symm, (modFin_add_nat _ _).symm, (modFin_add_nat _ _).symm, (modFin_add_nat _ _).symm⟩

/-- The recentred pullback `g_L(U) = f_L(transAll a U)`. -/
def g (L : ℕ) [NeZero L] {G : Type*} (f : Ω G → ℝ) (a : ℕ) (U : Config L G) : ℝ :=
  pull L f (transAll a U)

/-- `g_L(U) = f (l ↦ U (j_L l))`. -/
theorem g_apply {G : Type*} (f : Ω G → ℝ) (a : ℕ) (U : Config L G) :
    g L f a U = f (fun l => U (jLink L a l)) := by
  unfold g pull per
  congr 1
  funext l
  unfold qLink jLink
  rw [transAll_apply, shiftAll_qSite]

end Recentre

/-! ## B2 — the recentred support sits inside the box, with depth `≥ R + 1` -/

section Box
variable {L : ℕ} [NeZero L]

/-- A recentred coordinate `w = z + a` with `|z| ≤ d`, `a = R + d`: `R ≤ w ≤ B − R` and `w < L`. -/
theorem coord_val {R d : ℕ} {z : ℤ} (hz : |z| ≤ d) (hL : 2 * (R + d) + 2 ≤ L) :
    ((modFin L (z + ((R + d : ℕ) : ℤ))).val : ℤ) = z + ((R + d : ℕ) : ℤ) ∧
    (R : ℤ) ≤ z + ((R + d : ℕ) : ℤ) ∧ z + ((R + d : ℕ) : ℤ) ≤ (2 * (R + d) : ℕ) - R := by
  have h1 := abs_le.mp hz
  have h0 : (0 : ℤ) ≤ z + ((R + d : ℕ) : ℤ) := by push_cast; omega
  have hlt : z + ((R + d : ℕ) : ℤ) < L := by push_cast at h0 ⊢; omega
  refine ⟨modFin_val_of_lt h0 hlt, ?_, ?_⟩ <;> push_cast <;> omega

theorem inBox_jSite {R d : ℕ} {z : ZSite} (hz : InBoxZ d (z, (0 : Dir))) (hL : 2 * (R + d) + 2 ≤ L) :
    InBox (2 * (R + d)) (jSite L (R + d) z) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  simp only at h1 h2 h3 h4
  have c1 := coord_val (L := L) (R := R) h1 hL
  have c2 := coord_val (L := L) (R := R) h2 hL
  have c3 := coord_val (L := L) (R := R) h3 hL
  have c4 := coord_val (L := L) (R := R) h4 hL
  unfold InBox jSite qSite vec
  simp only [Prod.fst_add, Prod.snd_add]
  omega

theorem depth_jSite {R d : ℕ} {z : ZSite} (hz : InBoxZ d (z, (0 : Dir))) (hL : 2 * (R + d) + 2 ≤ L) :
    R + 1 ≤ depth (2 * (R + d)) (jSite L (R + d) z) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  simp only at h1 h2 h3 h4
  have c1 := coord_val (L := L) (R := R) h1 hL
  have c2 := coord_val (L := L) (R := R) h2 hL
  have c3 := coord_val (L := L) (R := R) h3 hL
  have c4 := coord_val (L := L) (R := R) h4 hL
  unfold depth SquareWindow.d jSite qSite vec
  simp only [Prod.fst_add, Prod.snd_add]
  omega

end Box

/-! ## B3 — the cast between the two tori on the recentred support -/

section Cast
variable {M N : ℕ} [NeZero M] [NeZero N]

theorem castLE_modFin (h : M ≤ N) {w : ℤ} (h0 : 0 ≤ w) (hw : w < M) :
    Fin.castLE h (modFin M w) = modFin N w := by
  apply Fin.ext
  simp only [Fin.coe_castLE]
  apply Nat.cast_injective (R := ℤ)
  rw [modFin_val_of_lt h0 hw, modFin_val_of_lt h0 (lt_of_lt_of_le hw (by exact_mod_cast h))]

/-- On the recentred support the cast is exact: `castLink h (j_M l) = j_N l`. -/
theorem castLink_jLink (h : M ≤ N) {R d : ℕ} {l : ZLink} (hl : InBoxZ d l) (hM : 2 * (R + d) + 2 ≤ M) :
    castLink h (jLink M (R + d) l) = jLink N (R + d) l := by
  obtain ⟨h1, h2, h3, h4⟩ := hl
  have c1 := coord_val (L := M) (R := R) h1 hM
  have c2 := coord_val (L := M) (R := R) h2 hM
  have c3 := coord_val (L := M) (R := R) h3 hM
  have c4 := coord_val (L := M) (R := R) h4 hM
  have hlt : ∀ w : ℤ, (R : ℤ) ≤ w → w ≤ (2 * (R + d) : ℕ) - R → 0 ≤ w ∧ w < M := by
    intro w hw1 hw2; push_cast at hw2; omega
  unfold castLink castSite jLink jSite qSite vec
  simp only [Prod.mk.injEq, Prod.fst_add, Prod.snd_add]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, trivial⟩
  · exact castLE_modFin h (hlt _ c1.2.1 c1.2.2).1 (hlt _ c1.2.1 c1.2.2).2
  · exact castLE_modFin h (hlt _ c2.2.1 c2.2.2).1 (hlt _ c2.2.1 c2.2.2).2
  · exact castLE_modFin h (hlt _ c3.2.1 c3.2.2).1 (hlt _ c3.2.1 c3.2.2).2
  · exact castLE_modFin h (hlt _ c4.2.1 c4.2.2).1 (hlt _ c4.2.1 c4.2.2).2

end Cast

/-! ## B4 — the support, its size, its transport and its separation -/

section Support
variable {L : ℕ} [NeZero L]

/-- The recentred support `s_L = j_L(s)`. -/
def sL (L : ℕ) [NeZero L] (a : ℕ) (s : Finset ZLink) : Set (Link L) := ↑(s.image (jLink L a))

theorem dependsOnlyOn_g {G : Type*} {f : Ω G → ℝ} {s : Finset ZLink} (hf : DependsOnlyOnZ f s) (a : ℕ) :
    DependsOnlyOn (g L f a) (sL L a s) := by
  intro U V hUV
  rw [g_apply, g_apply]
  apply hf
  intro l hl
  exact hUV _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hl))

theorem measurable_transAll {G : Type*} [MeasurableSpace G] (a : ℕ) :
    Measurable (transAll (L := L) (G := G) a) :=
  measurable_pi_lambda _ (fun ℓ => by
    simp only [transAll_apply]
    exact measurable_pi_apply _)

theorem measurable_g {G : Type*} [MeasurableSpace G] {f : Ω G → ℝ} (mf : Measurable f) (a : ℕ) :
    Measurable (g L f a) := (measurable_pull mf).comp (measurable_transAll a)

theorem abs_g_le {G : Type*} {f : Ω G → ℝ} {C : ℝ} (hf : ∀ U, |f U| ≤ C) (a : ℕ) (U : Config L G) :
    |g L f a U| ≤ C := hf _

theorem supportLinkFinset_sL (a : ℕ) (s : Finset ZLink) :
    supportLinkFinset (N := L) (sL L a s) = s.image (jLink L a) := by
  ext ℓ; rw [mem_supportLinkFinset]; exact Finset.mem_coe

/-- **The constant depends on the number of links read, not on the window.** -/
theorem card_supportLinkFinset_sL_le (a : ℕ) (s : Finset ZLink) :
    (supportLinkFinset (N := L) (sL L a s)).card ≤ s.card := by
  rw [supportLinkFinset_sL]; exact Finset.card_image_le

/-- Separation of the recentred support from the exterior of the box: parameter `R + 1`. -/
theorem sL_separated {R d : ℕ} {s : Finset ZLink} (hs : ∀ l ∈ s, InBoxZ d l) (hL : 2 * (R + d) + 2 ≤ L) :
    WalkBarrierSeparated (N := L) (sL L (R + d) s) (ext (2 * (R + d))) (R + 1) := by
  intro p q hp hq w
  unfold plaquetteTouchesRegion at hp hq
  rw [Set.not_disjoint_iff] at hp hq
  obtain ⟨a, ha, haS⟩ := hp
  obtain ⟨b, hb, hbE⟩ := hq
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp haS)
  have h1 : R + 1 ≤ depth (2 * (R + d)) (jLink L (R + d) l).1 :=
    depth_jSite (z := l.1) (hs l hl) hL
  have h2 : depth (2 * (R + d)) b.1 = 0 := depth_eq_zero_of_not_inBox (mem_ext.mp hbE)
  have h3 := depth_le_of_walk hL w _ (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb)
  omega

end Support

section Transport
variable {M N : ℕ} [NeZero M] [NeZero N]

/-- The recentred links of the support lie in the box window. -/
theorem jLink_mem_boxW {R d : ℕ} {l : ZLink} (hl : InBoxZ d l) (hM : 2 * (R + d) + 2 ≤ M) :
    jLink M (R + d) l ∈ boxW (L := M) (2 * (R + d)) :=
  mem_boxW.mpr (inBox_jSite (z := l.1) hl hM)

/-- The image of the recentred support of `M` is the recentred support of `N`. -/
theorem image_sL (h : M ≤ N) {R d : ℕ} {s : Finset ZLink} (hs : ∀ l ∈ s, InBoxZ d l) (hM : 2 * (R + d) + 2 ≤ M) :
    castLink h '' sL M (R + d) s = sL N (R + d) s := by
  unfold sL
  rw [Finset.coe_image, Finset.coe_image, Set.image_image]
  apply Set.image_congr
  intro l hl
  exact castLink_jLink h (hs l (Finset.mem_coe.mp hl)) hM

/-- **B5 — agreement on the window gives equality of the recentred observables.** -/
theorem g_agree {G : Type*} (h : M ≤ N) {f : Ω G → ℝ} {s : Finset ZLink} (hf : DependsOnlyOnZ f s)
    {R d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (hM : 2 * (R + d) + 2 ≤ M)
    (U : Config M G) (V : Config N G) (hU : AgreeOnWindow h (boxW (L := M) (2 * (R + d))) U V) :
    g M f (R + d) U = g N f (R + d) V := by
  rw [g_apply, g_apply]
  apply hf
  intro l hl
  rw [hU _ (jLink_mem_boxW (hs l hl) hM), castLink_jLink h (hs l hl) hM]

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

/-- **B5' — exact equality of the two restricted functionals** (arbitrary `β`, `χ`). -/
theorem restricted_g_eq (h : M ≤ N) {f : Ω G → ℝ} {s : Finset ZLink} (hf : DependsOnlyOnZ f s)
    {R d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (hM : 2 * (R + d) + 2 ≤ M) (β : ℝ) (χ : G → ℝ) :
    activityRestrictedExpectation μm β χ (g N f (R + d)) (sL N (R + d) s) (ext (2 * (R + d)))
      = activityRestrictedExpectation μm β χ (g M f (R + d)) (sL M (R + d) s) (ext (2 * (R + d))) := by
  have hW := good_boxW (M := M) hM
  have := activityRestrictedExpectation_transport μm h hW β χ
    (fun U V hU => g_agree h hf hs hM U V hU) (sL M (R + d) s)
  rw [boxW_image h hM, r_boxW_eq_ext, r_boxW_eq_ext, image_sL h hs hM] at this
  exact this

omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure μm] in
/-- The full mean of the recentred observable is `A_L(f)`. -/
theorem gibbs_g (L : ℕ) [NeZero L] (β : ℝ) (χ : G → ℝ) (f : Ω G → ℝ) (a : ℕ) :
    gibbsExpectation (N := L) μm β χ (g L f a) = A μm L β χ f := by
  unfold A g
  exact gibbsExpectation_transAll μm β χ a (pull L f)

end Transport

/-! ## C — the finite comparison between two volumes -/

section Compare
variable {M N : ℕ} [NeZero M] [NeZero N]
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

/-- `K(C, n) = 4 · C · exp(8 n / 113)`. -/
noncomputable def K64 (C : ℝ) (n : ℕ) : ℝ := 4 * C * Real.exp (8 * (n : ℝ) / 113)

theorem K64_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ K64 C n := by unfold K64; positivity

theorem K64_mono {C : ℝ} (hC : 0 ≤ C) {n m : ℕ} (h : n ≤ m) : K64 C n ≤ K64 C m := by
  unfold K64
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have : (n : ℝ) ≤ m := by exact_mod_cast h
  linarith

/-- One-volume bound: `|A_L(f) − restricted| ≤ 2 C exp(8|s|/113) E(R)`. -/
theorem abs_A_sub_restricted_le (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (hsmall : β ≤ (1 : ℝ) / 40000)
    {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C)
    {R d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (hL : 2 * (R + d) + 2 ≤ L) :
    |A μm L β χ f - activityRestrictedExpectation μm β χ (g L f (R + d)) (sL L (R + d) s) (ext (2 * (R + d)))|
      ≤ 2 * C * Real.exp (8 * (s.card : ℝ) / 113) * E R := by
  have hsep := sL_separated (L := L) (R := R) hs hL
  have b := abs_gibbsExpectation_sub_activityRestrictedExpectation_le_local_exp_decay μm hβ mχ hχabs hsmall
    (dependsOnlyOn_g hf.depends (R + d)) (measurable_g hf.measurable (R + d)) hf.nonneg
    (abs_g_le hf.bound (R + d)) hsep
  rw [gibbs_g] at b
  refine le_trans b ?_
  unfold E
  have hposE : 0 ≤ Real.exp (-((R + 1 : ℕ) : ℝ) / 2) := (Real.exp_pos _).le
  have hc : Real.exp (8 * ((supportLinkFinset (N := L) (sL L (R + d) s)).card : ℝ) / 113)
      ≤ Real.exp (8 * (s.card : ℝ) / 113) := by
    apply Real.exp_le_exp.mpr
    have : ((supportLinkFinset (N := L) (sL L (R + d) s)).card : ℝ) ≤ s.card := by
      exact_mod_cast card_supportLinkFinset_sL_le (R + d) s
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith [hf.nonneg])) hposE

/-- **C — the general comparison:** `2(R+d)+2 ≤ M ≤ N ⇒ |A_M(f) − A_N(f)| ≤ K(C,|s|) E(R)`. -/
theorem abs_A_sub_A_le (h : M ≤ N) {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (hsmall : β ≤ (1 : ℝ) / 40000)
    {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C)
    {R d : ℕ} (hs : ∀ l ∈ s, InBoxZ d l) (hM : 2 * (R + d) + 2 ≤ M) :
    |A μm M β χ f - A μm N β χ f| ≤ K64 C s.card * E R := by
  have hN : 2 * (R + d) + 2 ≤ N := le_trans hM h
  have bM := abs_A_sub_restricted_le μm M hβ mχ hχabs hsmall hf hs hM
  have bN := abs_A_sub_restricted_le μm N hβ mχ hχabs hsmall hf hs hN
  have hA := restricted_g_eq μm h hf.depends hs hM β χ
  set GM := A μm M β χ f
  set GN := A μm N β χ f
  set AM := activityRestrictedExpectation μm β χ (g M f (R + d)) (sL M (R + d) s) (ext (2 * (R + d)))
  set AN := activityRestrictedExpectation μm β χ (g N f (R + d)) (sL N (R + d) s) (ext (2 * (R + d)))
  have hAeq : AN = AM := hA
  have htri : |GM - GN| ≤ |GM - AM| + |GN - AN| := by
    rw [hAeq]
    calc |GM - GN| = |(GM - AM) - (GN - AM)| := by ring_nf
      _ ≤ |GM - AM| + |GN - AM| := abs_sub _ _
  calc |GM - GN| ≤ |GM - AM| + |GN - AN| := htri
    _ ≤ 2 * C * Real.exp (8 * (s.card : ℝ) / 113) * E R + 2 * C * Real.exp (8 * (s.card : ℝ) / 113) * E R :=
        add_le_add bM bN
    _ = K64 C s.card * E R := by unfold K64; ring

end Compare

end LocalLimit
end LatticeGauge

/-! One `#print axioms` per explicit declaration of this module (certification in the build log). -/
#print axioms LatticeGauge.LocalLimit.vec
#print axioms LatticeGauge.LocalLimit.jSite
#print axioms LatticeGauge.LocalLimit.jLink
#print axioms LatticeGauge.LocalLimit.translate_iterate_apply'
#print axioms LatticeGauge.LocalLimit.transAll_apply
#print axioms LatticeGauge.LocalLimit.shiftAll_qSite
#print axioms LatticeGauge.LocalLimit.g
#print axioms LatticeGauge.LocalLimit.g_apply
#print axioms LatticeGauge.LocalLimit.coord_val
#print axioms LatticeGauge.LocalLimit.inBox_jSite
#print axioms LatticeGauge.LocalLimit.depth_jSite
#print axioms LatticeGauge.LocalLimit.castLE_modFin
#print axioms LatticeGauge.LocalLimit.castLink_jLink
#print axioms LatticeGauge.LocalLimit.sL
#print axioms LatticeGauge.LocalLimit.dependsOnlyOn_g
#print axioms LatticeGauge.LocalLimit.measurable_transAll
#print axioms LatticeGauge.LocalLimit.measurable_g
#print axioms LatticeGauge.LocalLimit.abs_g_le
#print axioms LatticeGauge.LocalLimit.supportLinkFinset_sL
#print axioms LatticeGauge.LocalLimit.card_supportLinkFinset_sL_le
#print axioms LatticeGauge.LocalLimit.sL_separated
#print axioms LatticeGauge.LocalLimit.jLink_mem_boxW
#print axioms LatticeGauge.LocalLimit.image_sL
#print axioms LatticeGauge.LocalLimit.g_agree
#print axioms LatticeGauge.LocalLimit.restricted_g_eq
#print axioms LatticeGauge.LocalLimit.gibbs_g
#print axioms LatticeGauge.LocalLimit.K64
#print axioms LatticeGauge.LocalLimit.K64_nonneg
#print axioms LatticeGauge.LocalLimit.K64_mono
#print axioms LatticeGauge.LocalLimit.abs_A_sub_restricted_le
#print axioms LatticeGauge.LocalLimit.abs_A_sub_A_le
