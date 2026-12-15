/-
# Stone 63 (III) — The box window transports between two tori, and the finite comparison
# of the Gibbs value of one square loop in two volumes

Scientific architecture: GPT Astra / Can (tape of the "common window" and "growing window"
essays, 2026-12-10 to 2026-12-14; tape 63-A, feasibility, and tape 63-L, construction, 2026-12-15).
Construction: Claude Fable 5.1 (Claude Code), promoted from the disposable essay file
`T_J2_ALL.lean` (growing-window essay on Version 61, 2026-12-14; re-verified on Version 62 as the
control C0 of gate 63-A, 2026-12-15). Base: commit 57893cf2d46ef7b8c58b569c0cdc87171638f3fa
(Version 62).

## The question

Combining the transport of Stone 63 (I) with the box window of Stone 63 (II): do the restricted
values of the square loop coincide in two tori, and how far apart can the two full Gibbs values be?

## The statement

* `good_boxW`, `boxW_image`: the box window satisfies the hypothesis of the transport and its
  image in the larger torus is the box window there; `castSite_baseA`.
* `sqLoop χ x` (the Wilson loop of the face path `+0,+1,−0,−1`), its support, locality,
  measurability, majorant `1` and support cardinality `≤ 4`; `sqLoop_agree` (the loop at
  `baseA R` reads only box links); `restricted_eq` (the restricted values coincide).
* `abs_gibbs_sub_gibbs_le`: for `B = 2R + max 1 k`, `B + 2 ≤ M ≤ N`, `0 ≤ β ≤ 1/40000`,
  `χ` measurable with `|χ| ≤ 1`,
  `|G_M(sqLoop at baseA R) − G_N(sqLoop at baseA R)| ≤ 4·exp(32/113)·exp(−(R+1)/2)`,
  by the Version 51 stability bound in each volume and the equality of the restricted values.

## What is and is not claimed

A finite comparison of two volumes for one observable, centred at `(R,R,R,R)`; the analytic
part in the small-β regime of Versions 50–51. No limit, no infinite-volume state, no mass gap.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`.
-/
import Mathlib
import LatticeGauge.ActivityWindowTransport
import LatticeGauge.SquareWindowSeparation
import LatticeGauge.WilsonExpectation

namespace LatticeGauge
namespace SquareWindowComparison
open ActivityWindow SquareWindow
open MeasureTheory
open scoped Classical

section BoxTransport
variable {M N : ℕ} [NeZero M] [NeZero N]

omit [NeZero M] in
/-- The box window satisfies the hypothesis of A (origins away from the seam). -/
theorem good_boxW {B : ℕ} (hM : B + 2 ≤ M) : Good (boxW (L := M) B) := by
  intro ℓ hℓ
  have h := mem_boxW.mp hℓ
  unfold NoWrap; unfold InBox at h; omega

omit [NeZero M] [NeZero N] in
/-- The box window of the torus N is the transport of the box window of the torus M. -/
theorem boxW_image (h : M ≤ N) {B : ℕ} (hM : B + 2 ≤ M) :
    WN h (boxW (L := M) B) = boxW (L := N) B := by
  ext ℓ'
  constructor
  · intro hℓ'
    unfold WN at hℓ'
    obtain ⟨ℓ, hℓW, rfl⟩ := Finset.mem_image.mp hℓ'
    have hb := mem_boxW.mp hℓW
    refine mem_boxW.mpr ?_
    obtain ⟨⟨a, b, c, d⟩, μ⟩ := ℓ
    simpa [castLink, castSite, InBox] using hb
  · intro hℓ'
    have hb := mem_boxW.mp hℓ'
    obtain ⟨⟨a, b, c, d⟩, μ⟩ := ℓ'
    simp only [InBox] at hb
    obtain ⟨h1, h2, h3, h4⟩ := hb
    refine Finset.mem_image.mpr ⟨((⟨a.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩, ⟨d.val, by omega⟩), μ), ?_, ?_⟩
    · exact mem_boxW.mpr ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    · simp only [castLink, castSite, Prod.mk.injEq]
      exact ⟨⟨Fin.ext rfl, Fin.ext rfl, Fin.ext rfl, Fin.ext rfl⟩, trivial⟩

omit [NeZero M] in
theorem r_boxW_eq_ext (B : ℕ) : r (boxW (L := M) B) = ext B := rfl

theorem castSite_baseA (h : M ≤ N) {R : ℕ} (hR : R < M) : castSite h (baseA (L := M) R) = baseA (L := N) R := by
  simp only [castSite, baseA]
  have : ∀ (K : ℕ) [NeZero K] (hK : R < K), ((R : Fin K)).val = R := fun K _ hK => Fin.val_cast_of_lt hK
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> apply Fin.ext <;>
    simp [Fin.coe_castLE, this M hR, this N (lt_of_lt_of_le hR h)]

end BoxTransport

section Compare
variable {M N : ℕ} [NeZero M] [NeZero N]
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

/-- The oriented loop of a face `(x, μ, ν)`: `+μ, +ν, −μ, −ν`. -/
def facePath (μ ν : Dir) : List Step := [(μ, true), (ν, true), (μ, false), (ν, false)]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem holonomy_facePath {K : ℕ} [NeZero K] (U : Config K G) (x : Site K) (μ ν : Dir) :
    holonomy U x (facePath μ ν)
      = U (x, μ) * U (shift x μ, ν) * (U (shift x ν, μ))⁻¹ * (U (x, ν))⁻¹ := by
  simp only [facePath, holonomy, shift_comm x μ ν, shiftBack_shift, mul_one]
  group

/-- The Wilson loop of the square `(x, 0, 1)` and its support. -/
def sqLoop {K : ℕ} [NeZero K] (χ : G → ℝ) (x : Site K) (U : Config K G) : ℝ :=
  wilsonLoop χ U x (facePath d0 d1)
def sqSupport {K : ℕ} [NeZero K] (x : Site K) : Set (Link K) :=
  ↑(plaqLinkSet (N := K) (x, d0, d1))

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem dependsOnlyOn_sqLoop {K : ℕ} [NeZero K] (χ : G → ℝ) (x : Site K) :
    DependsOnlyOn (sqLoop χ x) (sqSupport x) := by
  intro U V h
  show χ (holonomy U x (facePath d0 d1)) = χ (holonomy V x (facePath d0 d1))
  rw [holonomy_facePath, holonomy_facePath]
  have m1 : ((x, d0) : Link K) ∈ sqSupport x := by simp [sqSupport, plaqLinkSet]
  have m2 : ((shift x d0, d1) : Link K) ∈ sqSupport x := by simp [sqSupport, plaqLinkSet]
  have m3 : ((shift x d1, d0) : Link K) ∈ sqSupport x := by simp [sqSupport, plaqLinkSet]
  have m4 : ((x, d1) : Link K) ∈ sqSupport x := by simp [sqSupport, plaqLinkSet]
  rw [h _ m1, h _ m2, h _ m3, h _ m4]

theorem measurable_sqLoop {K : ℕ} [NeZero K] {χ : G → ℝ} (mχ : Measurable χ) (x : Site K) :
    Measurable (sqLoop χ x) := measurable_wilsonLoop mχ _ _

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem abs_sqLoop_le {K : ℕ} [NeZero K] {χ : G → ℝ} (hχabs : ∀ g : G, |χ g| ≤ 1) (x : Site K)
    (U : Config K G) : |sqLoop χ x U| ≤ 1 := hχabs _

theorem card_supportLinkFinset_sq_le {K : ℕ} [NeZero K] (x : Site K) :
    (supportLinkFinset (N := K) (sqSupport x)).card ≤ 4 := by
  have : supportLinkFinset (N := K) (sqSupport x) = plaqLinkSet (N := K) (x, d0, d1) := by
    ext ℓ; rw [mem_supportLinkFinset]; exact Finset.mem_coe
  rw [this]
  simp only [plaqLinkSet]
  exact Finset.card_le_four

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- The square loop at `baseA R` reads only box links, so the two loops agree on the window. -/
theorem sqLoop_agree (h : M ≤ N) {B R : ℕ} (hRB : R + 1 ≤ B) (hM : B + 2 ≤ M) (χ : G → ℝ)
    (U₁ : Config M G) (U₂ : Config N G) (hU : AgreeOnWindow h (boxW (L := M) B) U₁ U₂) :
    sqLoop χ (baseA (L := M) R) U₁ = sqLoop χ (baseA (L := N) R) U₂ := by
  have hRM : R < M := by omega
  have hnw : NoWrap M (baseA (L := M) R) := by
    unfold NoWrap baseA; simp [Fin.val_cast_of_lt hRM]; omega
  have hcast := castSite_baseA (N := N) h hRM
  have hv : ((R : Fin M)).val = R := Fin.val_cast_of_lt hRM
  have hv1 : ((R : Fin M) + 1).val = R + 1 := by
    rw [Fin.val_add, hv, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega)]
  have hin : ∀ ℓ ∈ plaqLinkSet (N := M) (baseA (L := M) R, d0, d1), ℓ ∈ boxW (L := M) B := by
    intro ℓ hℓ
    refine mem_boxW.mpr ?_
    rcases origin_of_mem_sq hℓ with e | e | e <;> rw [e] <;> unfold InBox <;> simp only [shift, baseA] <;>
      simp only [hv1, hv] <;> omega
  set x := baseA (L := M) R with hx
  have e1 : U₁ (x, d0) = U₂ (castSite h x, d0) := hU (x, d0) (hin _ (by simp [plaqLinkSet]))
  have e2 : U₁ (shift x d0, d1) = U₂ (castSite h (shift x d0), d1) := hU _ (hin _ (by simp [plaqLinkSet]))
  have e3 : U₁ (shift x d1, d0) = U₂ (castSite h (shift x d1), d0) := hU _ (hin _ (by simp [plaqLinkSet]))
  have e4 : U₁ (x, d1) = U₂ (castSite h x, d1) := hU (x, d1) (hin _ (by simp [plaqLinkSet]))
  unfold sqLoop wilsonLoop
  rw [holonomy_facePath, holonomy_facePath, ← hcast, ← castSite_shift h hnw d0, ← castSite_shift h hnw d1,
    e1, e2, e3, e4]

/-- The transported support of the square at `baseA R` is the support of the square at
    `baseA R` in the torus N. -/
theorem sqSupport_cast (h : M ≤ N) {R : ℕ} (hR : R + 1 < M) :
    castLink h '' sqSupport (K := M) (baseA (L := M) R) = sqSupport (K := N) (baseA (L := N) R) := by
  have hnw : NoWrap M (baseA (L := M) R) := by
    unfold NoWrap baseA; simp [Fin.val_cast_of_lt (by omega : R < M)]; omega
  unfold sqSupport
  rw [← Finset.coe_image, ← plaqLinkSet_castPlaq h hnw]
  simp only [castPlaq]
  rw [castSite_baseA h (by omega)]

/-- **A applied to the box window and the square loop:** the restricted values coincide. -/
theorem restricted_eq (h : M ≤ N) {B R : ℕ} (hRB : R + 1 ≤ B) (hM : B + 2 ≤ M) (β : ℝ) (χ : G → ℝ) :
    activityRestrictedExpectation μm β χ (sqLoop χ (baseA (L := N) R)) (sqSupport (baseA (L := N) R)) (ext B)
      = activityRestrictedExpectation μm β χ (sqLoop χ (baseA (L := M) R)) (sqSupport (baseA (L := M) R)) (ext B) := by
  have hW := good_boxW (M := M) hM
  have := activityRestrictedExpectation_transport μm h hW β χ
    (fun U₁ U₂ hU => sqLoop_agree h hRB hM χ U₁ U₂ hU) (sqSupport (baseA (L := M) R))
  rw [boxW_image h hM, r_boxW_eq_ext, r_boxW_eq_ext, sqSupport_cast h (by omega)] at this
  exact this

/-- **C — finite comparison of the Gibbs values of the square loop in two volumes:**
    for `B = 2R + max 1 k`, `B + 2 ≤ M ≤ N`, `0 ≤ β ≤ 1/40000`, `χ` measurable with `|χ| ≤ 1`,
        |G_M(f_M) − G_N(f_N)| ≤ 4 · exp(8·4/113) · exp(−(R+1)/2),
    the middle (restricted) term vanishing by A, each side bounded by the v61 lemma with the
    separation of B. Centred comparison; nothing about Cauchy, infinite volume or a gap. -/
theorem abs_gibbs_sub_gibbs_le (h : M ≤ N) {B R k : ℕ} (hB : B = 2 * R + max 1 k) (hM : B + 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) :
    |gibbsExpectation (N := M) μm β χ (sqLoop χ (baseA (L := M) R))
        - gibbsExpectation (N := N) μm β χ (sqLoop χ (baseA (L := N) R))|
      ≤ 4 * Real.exp (8 * 4 / 113) * Real.exp (-((R + 1 : ℕ) : ℝ) / 2) := by
  have hN : B + 2 ≤ N := le_trans hM h
  have hRB : R + 1 ≤ B := by have := le_max_left 1 k; omega
  -- the two one-volume bounds (v61), with the separation of B
  have hsepM : WalkBarrierSeparated (N := M) (sqSupport (baseA (L := M) R)) (ext B) (R + 1) :=
    squareA_separated hB hM
  have hsepN : WalkBarrierSeparated (N := N) (sqSupport (baseA (L := N) R)) (ext B) (R + 1) :=
    squareA_separated hB hN
  have bM := abs_gibbsExpectation_sub_activityRestrictedExpectation_le_local_exp_decay μm hβ mχ hχabs hsmall
    (dependsOnlyOn_sqLoop χ (baseA R)) (measurable_sqLoop mχ (baseA R)) zero_le_one
    (abs_sqLoop_le hχabs (baseA R)) hsepM
  have bN := abs_gibbsExpectation_sub_activityRestrictedExpectation_le_local_exp_decay μm hβ mχ hχabs hsmall
    (dependsOnlyOn_sqLoop χ (baseA R)) (measurable_sqLoop mχ (baseA R)) zero_le_one
    (abs_sqLoop_le hχabs (baseA R)) hsepN
  have hA := restricted_eq μm h hRB hM β χ
  -- the exponential prefactors are bounded by the card bound 4
  have hposE : 0 ≤ Real.exp (-((R + 1 : ℕ) : ℝ) / 2) := (Real.exp_pos _).le
  have hcM : Real.exp (8 * ((supportLinkFinset (N := M) (sqSupport (baseA (L := M) R))).card : ℝ) / 113)
      ≤ Real.exp (8 * 4 / 113) := by
    apply Real.exp_le_exp.mpr
    have : ((supportLinkFinset (N := M) (sqSupport (baseA (L := M) R))).card : ℝ) ≤ 4 := by
      exact_mod_cast card_supportLinkFinset_sq_le (baseA R)
    linarith
  have hcN : Real.exp (8 * ((supportLinkFinset (N := N) (sqSupport (baseA (L := N) R))).card : ℝ) / 113)
      ≤ Real.exp (8 * 4 / 113) := by
    apply Real.exp_le_exp.mpr
    have : ((supportLinkFinset (N := N) (sqSupport (baseA (L := N) R))).card : ℝ) ≤ 4 := by
      exact_mod_cast card_supportLinkFinset_sq_le (baseA R)
    linarith
  set GM := gibbsExpectation (N := M) μm β χ (sqLoop χ (baseA (L := M) R))
  set GN := gibbsExpectation (N := N) μm β χ (sqLoop χ (baseA (L := N) R))
  set AM := activityRestrictedExpectation μm β χ (sqLoop χ (baseA (L := M) R)) (sqSupport (baseA (L := M) R)) (ext B)
  set AN := activityRestrictedExpectation μm β χ (sqLoop χ (baseA (L := N) R)) (sqSupport (baseA (L := N) R)) (ext B)
  have hAeq : AN = AM := hA
  have htri : |GM - GN| ≤ |GM - AM| + |GN - AN| := by
    rw [hAeq]
    calc |GM - GN| = |(GM - AM) - (GN - AM)| := by ring_nf
      _ ≤ |GM - AM| + |GN - AM| := abs_sub _ _
  have bM' : |GM - AM| ≤ 2 * Real.exp (8 * 4 / 113) * Real.exp (-((R + 1 : ℕ) : ℝ) / 2) := by
    refine le_trans bM ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcM (by norm_num : (0:ℝ) ≤ 2 * 1)) hposE
    simpa using this
  have bN' : |GN - AN| ≤ 2 * Real.exp (8 * 4 / 113) * Real.exp (-((R + 1 : ℕ) : ℝ) / 2) := by
    refine le_trans bN ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcN (by norm_num : (0:ℝ) ≤ 2 * 1)) hposE
    simpa using this
  calc |GM - GN| ≤ |GM - AM| + |GN - AN| := htri
    _ ≤ 2 * Real.exp (8 * 4 / 113) * Real.exp (-((R + 1 : ℕ) : ℝ) / 2)
        + 2 * Real.exp (8 * 4 / 113) * Real.exp (-((R + 1 : ℕ) : ℝ) / 2) := add_le_add bM' bN'
    _ = 4 * Real.exp (8 * 4 / 113) * Real.exp (-((R + 1 : ℕ) : ℝ) / 2) := by ring

end Compare
end SquareWindowComparison
end LatticeGauge

/-! ## Kernel certificates -/
#print axioms LatticeGauge.SquareWindowComparison.good_boxW
#print axioms LatticeGauge.SquareWindowComparison.boxW_image
#print axioms LatticeGauge.SquareWindowComparison.r_boxW_eq_ext
#print axioms LatticeGauge.SquareWindowComparison.castSite_baseA
#print axioms LatticeGauge.SquareWindowComparison.facePath
#print axioms LatticeGauge.SquareWindowComparison.holonomy_facePath
#print axioms LatticeGauge.SquareWindowComparison.sqLoop
#print axioms LatticeGauge.SquareWindowComparison.sqSupport
#print axioms LatticeGauge.SquareWindowComparison.dependsOnlyOn_sqLoop
#print axioms LatticeGauge.SquareWindowComparison.measurable_sqLoop
#print axioms LatticeGauge.SquareWindowComparison.abs_sqLoop_le
#print axioms LatticeGauge.SquareWindowComparison.card_supportLinkFinset_sq_le
#print axioms LatticeGauge.SquareWindowComparison.sqLoop_agree
#print axioms LatticeGauge.SquareWindowComparison.sqSupport_cast
#print axioms LatticeGauge.SquareWindowComparison.restricted_eq
#print axioms LatticeGauge.SquareWindowComparison.abs_gibbs_sub_gibbs_le
