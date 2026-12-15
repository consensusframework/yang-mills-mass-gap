/-
# Stone 63 (IV) — The connected correlation of two translated squares in two volumes:
# recentring, the centred product, the finite comparison and the uniform range

Scientific architecture: GPT Astra / Can (tape 63-A, feasibility; tape 63-L, construction).
Construction: Claude Fable 5.1 (Claude Code), promoted from the feasibility file `T63A.lean`
(gate 63-A, 2026-12-15). Base: commit 57893cf2d46ef7b8c58b569c0cdc87171638f3fa (Version 62).

## The question

Keep two elementary squares at distance `k` (direction 2) and grow the torus. How much does
their connected correlation change between the extents `M ≤ N`, uniformly in `k` up to the
half-turn?

## The statement

With `G`, `μm`, `β`, `χ` fixed in all volumes, `F_L(x, U)` the square loop at `x`,
`τ = translate dir2`, and at the origin `o`: `u_L = E_L[F(o)]`, `p_L(k) = E_L[F(o,U)·F(o,τ^[k]U)]`,
`c_L(k)` the `truncatedCorrelation` of Version 62 for exactly these two observables.
* `c_eq_p_sub_u_sq`: `c_L(k) = p_L(k) − u_L²`.
* Recentring (`gibbs_F_baseA`, `gibbs_F_baseB`, `gibbs_H`): the mean of each face at
  `baseA R`, `baseB R k` is `u_L`, and the mean of the product `H = F(A)·F(D)` on the SAME
  configuration is `p_L(k)`, by the translation invariance of the full Gibbs expectation
  iterated in the four directions (`gibbsExpectation_transAll`).
* The centred product in two volumes (`abs_gibbs_H_sub_gibbs_H_le`):
  `|E_M[H] − E_N[H]| ≤ 4·exp(64/113)·E(R)`, `E(R) = exp(−(R+1)/2)`, for `1 ≤ k`,
  `B = 2R + max 1 k`, `B + 2 ≤ M ≤ N` (support of the union `≤ 8`, no disjointness used;
  separation `R + 1` from the exterior of the box; the restricted values equal by transport).
* The correlation in two volumes (`abs_c_sub_c_le`): `|c_M(k) − c_N(k)| ≤ K·E(R)` with
  `K = 4·exp(64/113) + 8·exp(32/113)`, for `1 ≤ k`, `2R + k + 2 ≤ M ≤ N`.
* The uniform range (`janela_da_meia_volta`, `abs_c_sub_c_le_uniform`): for `4R + 3 ≤ M ≤ N`
  the same bound holds for every `k` with `1 ≤ k` and `2k ≤ M`.

Analytic hypotheses, where used: `0 ≤ β ≤ 1/40000`, `χ : G → ℝ` measurable with `|χ| ≤ 1`, and
the measurable-group and probability-measure instances of Versions 50–51. No Haar measure,
character, uniqueness of a state, mixing estimate or existence of a limit is assumed.

## What is and is not claimed

Finite comparisons between two volumes for this pair of observables; the right-hand sides do
not depend on `k` in the uniform range. The spatial bound of Version 62 (rate in `k − 1`) is a
different statement. No infinite-volume state, no limit for general loops, no continuum limit,
no spectral gap, no statement about `HasLatticeMassGap`.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`.
-/
import Mathlib
import LatticeGauge.SquareWindowComparison
import LatticeGauge.ShiftedSquareSeparation

open MeasureTheory

namespace LatticeGauge
namespace SquareCorrelation

open ActivityWindow SquareWindow SquareWindowComparison

/-! ## 1. Objects -/

section Objects
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

/-- The origin of the torus of extent `L`. -/
def origin (L : ℕ) [NeZero L] : Site L := (0, 0, 0, 0)

/-- `F_L(x, U)`: the Wilson loop of the oriented square `+0,+1,−0,−1` at `x` (`SquareWindowComparison.sqLoop`). -/
abbrev F {L : ℕ} [NeZero L] (χ : G → ℝ) (x : Site L) (U : Config L G) : ℝ := sqLoop χ x U

/-- `τ`: the real translation in direction 2 of the v62 module. -/
abbrev τ {L : ℕ} [NeZero L] (U : Config L G) : Config L G :=
  translate (ShiftedSquareSeparation.dir2) U

/-- `u_L = E_L[F_L(o)]`. -/
noncomputable def u (L : ℕ) [NeZero L] (β : ℝ) (χ : G → ℝ) : ℝ :=
  gibbsExpectation (N := L) μm β χ (F χ (origin L))

/-- `p_L(k) = E_L[F_L(o, U) · F_L(o, τ^[k] U)]`. -/
noncomputable def p (L : ℕ) [NeZero L] (β : ℝ) (χ : G → ℝ) (k : ℕ) : ℝ :=
  gibbsExpectation (N := L) μm β χ (fun U => F χ (origin L) U * F χ (origin L) ((τ)^[k] U))

/-- `c_L(k)`: the v62 `truncatedCorrelation` of exactly the two observables of the predicate. -/
noncomputable def c (L : ℕ) [NeZero L] (β : ℝ) (χ : G → ℝ) (k : ℕ) : ℝ :=
  truncatedCorrelation (N := L) μm β χ (F χ (origin L)) (fun U => F χ (origin L) ((τ)^[k] U))

/-- The face path of J2 is the v62 square loop (same list of steps). -/
theorem facePath_eq_sqLoop : facePath d0 d1 = ShiftedSquareSeparation.sqLoop := rfl

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- `F` is the v62 Wilson loop of `sqLoop`. -/
theorem F_eq {L : ℕ} [NeZero L] (χ : G → ℝ) (x : Site L) (U : Config L G) :
    F χ x U = wilsonLoop χ U x ShiftedSquareSeparation.sqLoop := rfl

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- The second observable under the real translation is the loop at the shifted site. -/
theorem F_translate_iterate {L : ℕ} [NeZero L] (χ : G → ℝ) (x : Site L) (k : ℕ) (U : Config L G) :
    F χ x ((τ)^[k] U) = F χ ((fun y : Site L => shift y ShiftedSquareSeparation.dir2)^[k] x) U :=
  ShiftedSquareSeparation.wilsonLoop_sqLoop_translate_iterate χ _ k U x

omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure μm] in
/-- **The bridge:** `c_L(k) = p_L(k) − u_L²`. Note `E[F(o) ∘ τ^k] = E[F(o)]` by translation invariance. -/
theorem c_eq_p_sub_u_sq (L : ℕ) [NeZero L] (β : ℝ) (χ : G → ℝ) (k : ℕ) :
    c μm L β χ k = p μm L β χ k - (u μm L β χ) ^ 2 := by
  unfold c p u truncatedCorrelation
  have hinv : gibbsExpectation (N := L) μm β χ (fun U => F χ (origin L) ((τ)^[k] U))
      = gibbsExpectation (N := L) μm β χ (F χ (origin L)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := gibbsExpectation_translate (N := L) μm (χ := χ) β ShiftedSquareSeparation.dir2
        (fun U => F χ (origin L) ((τ)^[k] U))
      simp only [Function.iterate_succ_apply] at *
      exact this.trans ih
  rw [hinv]; ring

end Objects

/-! ## 2. T — recentring by the full translation -/

section Recentre
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {L : ℕ} [NeZero L]

/-- Shift a site `R` steps in each of the four directions. -/
def shiftAll (R : ℕ) (x : Site L) : Site L :=
  (fun y => shift y ⟨0, by omega⟩)^[R] ((fun y => shift y ⟨1, by omega⟩)^[R]
    ((fun y => shift y ⟨2, by omega⟩)^[R] ((fun y => shift y ⟨3, by omega⟩)^[R] x)))

/-- The corresponding translation of configurations. -/
def transAll (R : ℕ) (U : Config L G) : Config L G :=
  (translate ⟨3, by omega⟩)^[R] ((translate ⟨2, by omega⟩)^[R]
    ((translate ⟨1, by omega⟩)^[R] ((translate ⟨0, by omega⟩)^[R] U)))

theorem shift_iterate_coord0 (R : ℕ) (x : Site L) :
    (fun y : Site L => shift y ⟨0, by omega⟩)^[R] x = (x.1 + R, x.2.1, x.2.2.1, x.2.2.2) := by
  induction R with
  | zero => simp
  | succ R ih => rw [Function.iterate_succ_apply', ih]; simp [shift]; ring
theorem shift_iterate_coord1 (R : ℕ) (x : Site L) :
    (fun y : Site L => shift y ⟨1, by omega⟩)^[R] x = (x.1, x.2.1 + R, x.2.2.1, x.2.2.2) := by
  induction R with
  | zero => simp
  | succ R ih => rw [Function.iterate_succ_apply', ih]; simp [shift]; ring
theorem shift_iterate_coord2 (R : ℕ) (x : Site L) :
    (fun y : Site L => shift y ⟨2, by omega⟩)^[R] x = (x.1, x.2.1, x.2.2.1 + R, x.2.2.2) := by
  induction R with
  | zero => simp
  | succ R ih => rw [Function.iterate_succ_apply', ih]; simp [shift]; ring
theorem shift_iterate_coord3 (R : ℕ) (x : Site L) :
    (fun y : Site L => shift y ⟨3, by omega⟩)^[R] x = (x.1, x.2.1, x.2.2.1, x.2.2.2 + R) := by
  induction R with
  | zero => simp
  | succ R ih => rw [Function.iterate_succ_apply', ih]; simp [shift]; ring

/-- `shiftAll R o = baseA R`. -/
theorem shiftAll_origin (R : ℕ) : shiftAll R (origin L) = baseA (L := L) R := by
  unfold shiftAll origin baseA
  rw [shift_iterate_coord3, shift_iterate_coord2, shift_iterate_coord1, shift_iterate_coord0]
  simp

/-- `shiftAll R ((shift · 2)^[k] o) = baseB R k`. -/
theorem shiftAll_shift2_origin (R k : ℕ) :
    shiftAll R ((fun y : Site L => shift y ShiftedSquareSeparation.dir2)^[k] (origin L)) = baseB (L := L) R k := by
  have : (ShiftedSquareSeparation.dir2 : Dir) = ⟨2, by omega⟩ := rfl
  rw [this]
  unfold shiftAll origin baseB
  rw [shift_iterate_coord2, shift_iterate_coord3, shift_iterate_coord2, shift_iterate_coord1, shift_iterate_coord0]
  simp [Nat.cast_add, add_comm]

/-- `(shift · 2)^[k] (baseA R) = baseB R k`. -/
theorem shift2_iterate_baseA (R k : ℕ) :
    (fun y : Site L => shift y ShiftedSquareSeparation.dir2)^[k] (baseA (L := L) R) = baseB (L := L) R k := by
  have : (ShiftedSquareSeparation.dir2 : Dir) = ⟨2, by omega⟩ := rfl
  rw [this, shift_iterate_coord2]; unfold baseA baseB; simp [Nat.cast_add]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- Reading a loop on the translated configuration = reading it at the translated site (any direction, any count). -/
theorem F_translate_iterate_dir (χ : G → ℝ) (d : Dir) (k : ℕ) (x : Site L) (U : Config L G) :
    F χ x ((translate d)^[k] U) = F χ ((fun y : Site L => shift y d)^[k] x) U :=
  ShiftedSquareSeparation.wilsonLoop_sqLoop_translate_iterate χ d k U x

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- `F(x, transAll R U) = F(shiftAll R x, U)`. -/
theorem F_transAll (χ : G → ℝ) (R : ℕ) (x : Site L) (U : Config L G) :
    F χ x (transAll R U) = F χ (shiftAll R x) U := by
  unfold transAll shiftAll
  rw [F_translate_iterate_dir, F_translate_iterate_dir, F_translate_iterate_dir, F_translate_iterate_dir]

omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure μm] in
/-- Translation invariance of the full Gibbs expectation under `transAll` (iterated `gibbsExpectation_translate`). -/
theorem gibbsExpectation_iterate_translate (β : ℝ) (χ : G → ℝ) (d : Dir) (R : ℕ) (f : Config L G → ℝ) :
    gibbsExpectation (N := L) μm β χ (fun U => f ((translate d)^[R] U)) = gibbsExpectation (N := L) μm β χ f := by
  induction R with
  | zero => simp
  | succ R ih =>
    have := gibbsExpectation_translate (N := L) μm (χ := χ) β d (fun U => f ((translate d)^[R] U))
    simp only [Function.iterate_succ_apply] at *
    exact this.trans ih

omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure μm] in
theorem gibbsExpectation_transAll (β : ℝ) (χ : G → ℝ) (R : ℕ) (f : Config L G → ℝ) :
    gibbsExpectation (N := L) μm β χ (fun U => f (transAll R U)) = gibbsExpectation (N := L) μm β χ f := by
  have h0 := gibbsExpectation_iterate_translate μm β χ ⟨0, by omega⟩ R
    (fun V => f ((translate ⟨3, by omega⟩)^[R] ((translate ⟨2, by omega⟩)^[R] ((translate ⟨1, by omega⟩)^[R] V))))
  have h1 := gibbsExpectation_iterate_translate μm β χ ⟨1, by omega⟩ R
    (fun V => f ((translate ⟨3, by omega⟩)^[R] ((translate ⟨2, by omega⟩)^[R] V)))
  have h2 := gibbsExpectation_iterate_translate μm β χ ⟨2, by omega⟩ R
    (fun V => f ((translate ⟨3, by omega⟩)^[R] V))
  have h3 := gibbsExpectation_iterate_translate μm β χ ⟨3, by omega⟩ R f
  exact h0.trans (h1.trans (h2.trans h3))

omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure μm] in
/-- **T1:** the mean of the face at `baseA R` is `u_L`. -/
theorem gibbs_F_baseA (β : ℝ) (χ : G → ℝ) (R : ℕ) :
    gibbsExpectation (N := L) μm β χ (F χ (baseA (L := L) R)) = u μm L β χ := by
  unfold u
  rw [← gibbsExpectation_transAll μm β χ R (F χ (origin L))]
  congr 1; funext U; simp only [F_transAll, shiftAll_origin]

omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure μm] in
/-- **T1':** the mean of the face at `baseB R k` is `u_L` too. -/
theorem gibbs_F_baseB (β : ℝ) (χ : G → ℝ) (R k : ℕ) :
    gibbsExpectation (N := L) μm β χ (F χ (baseB (L := L) R k)) = u μm L β χ := by
  rw [← gibbs_F_baseA μm β χ R]
  rw [← gibbsExpectation_iterate_translate μm β χ ShiftedSquareSeparation.dir2 k (F χ (baseA (L := L) R))]
  congr 1; funext U; simp only [F_translate_iterate_dir, shift2_iterate_baseA]

/-- `H_L(U) = F_L(A, U) · F_L(D, U)`, the product on the SAME configuration. -/
noncomputable def H (χ : G → ℝ) (R k : ℕ) (U : Config L G) : ℝ :=
  F χ (baseA (L := L) R) U * F χ (baseB (L := L) R k) U

omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure μm] in
/-- **T2:** the mean of the product is `p_L(k)`. -/
theorem gibbs_H (β : ℝ) (χ : G → ℝ) (R k : ℕ) :
    gibbsExpectation (N := L) μm β χ (H χ R k) = p μm L β χ k := by
  unfold p
  rw [← gibbsExpectation_transAll μm β χ R (fun U => F χ (origin L) U * F χ (origin L) ((τ)^[k] U))]
  congr 1; funext U
  unfold H
  simp only [F_transAll, F_translate_iterate, shiftAll_origin, shiftAll_shift2_origin]

/-- `|u_L| ≤ 1` by the Wilson/Gibbs capstone. -/
theorem abs_u_le_one {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1) :
    |u μm L β χ| ≤ 1 :=
  abs_wilsonLoopExpectation_le_one μm mχ hβ hχabs (origin L) (facePath d0 d1)

end Recentre

/-! ## 3. P — the centred product in two volumes -/

section Product
variable {M N : ℕ} [NeZero M] [NeZero N]
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

theorem castSite_baseB (h : M ≤ N) {R k : ℕ} (hRk : R + k < M) :
    castSite h (baseB (L := M) R k) = baseB (L := N) R k := by
  simp only [castSite, baseB]
  have hR : R < M := by omega
  have e1 : ∀ (K : ℕ) [NeZero K] (hK : R < K), ((R : Fin K)).val = R := fun K _ hK => Fin.val_cast_of_lt hK
  have e2 : ∀ (K : ℕ) [NeZero K] (hK : R + k < K), (((R + k : ℕ) : Fin K)).val = R + k :=
    fun K _ hK => Fin.val_cast_of_lt hK
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> apply Fin.ext <;> simp only [Fin.coe_castLE] <;>
    first
    | rw [e1 M hR, e1 N (lt_of_lt_of_le hR h)]
    | rw [e2 M hRk, e2 N (lt_of_lt_of_le hRk h)]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- The loop at `baseB R k` reads only box links (`R+1 ≤ B`, `R+k ≤ B`; valid also for `R = 0`), so the two loops agree. -/
theorem sqLoop_agree_B (h : M ≤ N) {B R k : ℕ} (hRB : R + 1 ≤ B) (hRkB : R + k ≤ B) (hM : B + 2 ≤ M)
    (χ : G → ℝ) (U₁ : Config M G) (U₂ : Config N G) (hU : AgreeOnWindow h (boxW (L := M) B) U₁ U₂) :
    sqLoop χ (baseB (L := M) R k) U₁ = sqLoop χ (baseB (L := N) R k) U₂ := by
  have hRM : R < M := by omega
  have hRkM : R + k < M := by omega
  have hv : ((R : Fin M)).val = R := Fin.val_cast_of_lt hRM
  have hw : (((R + k : ℕ) : Fin M)).val = R + k := Fin.val_cast_of_lt hRkM
  have hv1 : ((R : Fin M) + 1).val = R + 1 := by
    rw [Fin.val_add, hv, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt (by omega)]
  have hw2 : ((R : Fin M) + (k : Fin M)).val = R + k := by
    rw [Fin.val_add, hv, Fin.val_cast_of_lt (by omega : k < M), Nat.mod_eq_of_lt hRkM]
  have hnw : NoWrap M (baseB (L := M) R k) := by
    unfold NoWrap baseB; simp only [hv, hw, hw2]; omega
  have hcast := castSite_baseB (N := N) h hRkM
  have hin : ∀ ℓ ∈ plaqLinkSet (N := M) (baseB (L := M) R k, d0, d1), ℓ ∈ boxW (L := M) B := by
    intro ℓ hℓ
    refine mem_boxW.mpr ?_
    rcases origin_of_mem_sq hℓ with e | e | e <;> rw [e] <;> unfold InBox <;> simp only [shift, baseB] <;>
      simp only [hv1, hv, hw, hw2] <;> omega
  set x := baseB (L := M) R k with hx
  have e1 : U₁ (x, d0) = U₂ (castSite h x, d0) := hU (x, d0) (hin _ (by simp [plaqLinkSet]))
  have e2 : U₁ (shift x d0, d1) = U₂ (castSite h (shift x d0), d1) := hU _ (hin _ (by simp [plaqLinkSet]))
  have e3 : U₁ (shift x d1, d0) = U₂ (castSite h (shift x d1), d0) := hU _ (hin _ (by simp [plaqLinkSet]))
  have e4 : U₁ (x, d1) = U₂ (castSite h x, d1) := hU (x, d1) (hin _ (by simp [plaqLinkSet]))
  unfold sqLoop wilsonLoop
  rw [holonomy_facePath, holonomy_facePath, ← hcast, ← castSite_shift h hnw d0, ← castSite_shift h hnw d1,
    e1, e2, e3, e4]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- **P1:** the products agree on the window. -/
theorem H_agree (h : M ≤ N) {B R k : ℕ} (hRB : R + 1 ≤ B) (hRkB : R + k ≤ B) (hM : B + 2 ≤ M)
    (χ : G → ℝ) (U₁ : Config M G) (U₂ : Config N G) (hU : AgreeOnWindow h (boxW (L := M) B) U₁ U₂) :
    H χ R k U₁ = H χ R k U₂ := by
  unfold H F
  rw [sqLoop_agree h hRB hM χ U₁ U₂ hU, sqLoop_agree_B h hRB hRkB hM χ U₁ U₂ hU]

theorem sqSupport_cast_B (h : M ≤ N) {R k : ℕ} (hRk : R + k + 1 < M) (hR : R + 1 < M) :
    castLink h '' sqSupport (K := M) (baseB (L := M) R k) = sqSupport (K := N) (baseB (L := N) R k) := by
  have hnw : NoWrap M (baseB (L := M) R k) := by
    have hv : ((R : Fin M)).val = R := Fin.val_cast_of_lt (by omega)
    have hw : (((R + k : ℕ) : Fin M)).val = R + k := Fin.val_cast_of_lt (by omega)
    have hw2 : ((R : Fin M) + (k : Fin M)).val = R + k := by
      rw [Fin.val_add, hv, Fin.val_cast_of_lt (by omega : k < M), Nat.mod_eq_of_lt (by omega)]
    unfold NoWrap baseB; simp only [hv, hw, hw2]; omega
  unfold sqSupport
  rw [← Finset.coe_image, ← plaqLinkSet_castPlaq h hnw]
  simp only [castPlaq]
  rw [castSite_baseB h (by omega)]

/-- `S R k` is the union of the two square supports (definitional). -/
theorem S_eq_union {L : ℕ} [NeZero L] (R k : ℕ) :
    S (L := L) R k = sqSupport (baseA (L := L) R) ∪ sqSupport (baseB (L := L) R k) := rfl

/-- **P1':** the image of the union of supports in M is the union in N. -/
theorem S_cast (h : M ≤ N) {R k : ℕ} (hRk : R + k + 1 < M) (hR : R + 1 < M) :
    castLink h '' S (L := M) R k = S (L := N) R k := by
  rw [S_eq_union, S_eq_union, Set.image_union, sqSupport_cast h hR, sqSupport_cast_B h hRk hR]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- **P2a:** `H` depends only on the links of `S R k`. -/
theorem dependsOnlyOn_H {L : ℕ} [NeZero L] (χ : G → ℝ) (R k : ℕ) :
    DependsOnlyOn (H (L := L) χ R k) (S (L := L) R k) := by
  intro U V hUV
  unfold H F
  rw [dependsOnlyOn_sqLoop χ (baseA R) U V (fun ℓ hℓ => hUV ℓ (Or.inl hℓ)),
    dependsOnlyOn_sqLoop χ (baseB R k) U V (fun ℓ hℓ => hUV ℓ (Or.inr hℓ))]

theorem measurable_H {L : ℕ} [NeZero L] {χ : G → ℝ} (mχ : Measurable χ) (R k : ℕ) :
    Measurable (H (L := L) χ R k) :=
  (measurable_sqLoop mχ _).mul (measurable_sqLoop mχ _)

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem abs_H_le {L : ℕ} [NeZero L] {χ : G → ℝ} (hχabs : ∀ g : G, |χ g| ≤ 1) (R k : ℕ) (U : Config L G) :
    |H χ R k U| ≤ 1 := by
  unfold H
  rw [abs_mul]
  exact mul_le_one₀ (abs_sqLoop_le hχabs _ U) (abs_nonneg _) (abs_sqLoop_le hχabs _ U)

/-- **P2b:** the union of the two supports has at most 8 links (no disjointness used). -/
theorem card_supportLinkFinset_S_le {L : ℕ} [NeZero L] (R k : ℕ) :
    (supportLinkFinset (N := L) (S (L := L) R k)).card ≤ 8 := by
  rw [S_eq_union]
  calc (supportLinkFinset (N := L) (sqSupport (baseA (L := L) R) ∪ sqSupport (baseB (L := L) R k))).card
      ≤ (supportLinkFinset (N := L) (sqSupport (baseA (L := L) R))).card
        + (supportLinkFinset (N := L) (sqSupport (baseB (L := L) R k))).card :=
        supportLinkFinset_union_card_le _ _
    _ ≤ 4 + 4 := add_le_add (card_supportLinkFinset_sq_le _) (card_supportLinkFinset_sq_le _)
    _ = 8 := by norm_num

/-- **P2c (A applied):** the restricted values of the product coincide in the two volumes. -/
theorem restricted_H_eq (h : M ≤ N) {B R k : ℕ} (hRB : R + 1 ≤ B) (hRkB : R + k ≤ B) (hM : B + 2 ≤ M)
    (β : ℝ) (χ : G → ℝ) :
    activityRestrictedExpectation μm β χ (H (L := N) χ R k) (S (L := N) R k) (ext B)
      = activityRestrictedExpectation μm β χ (H (L := M) χ R k) (S (L := M) R k) (ext B) := by
  have hW := good_boxW (M := M) hM
  have := activityRestrictedExpectation_transport μm h hW β χ
    (fun U₁ U₂ hU => H_agree h hRB hRkB hM χ U₁ U₂ hU) (S (L := M) R k)
  rw [boxW_image h hM, r_boxW_eq_ext, r_boxW_eq_ext, S_cast h (by omega) (by omega)] at this
  exact this

/-- one-volume bound for the product, separation `R+1` from the exterior of the box -/
theorem abs_gibbs_H_sub_restricted_le {L : ℕ} [NeZero L] {B R k : ℕ} (hB : B = 2 * R + max 1 k) (hL : B + 2 ≤ L)
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) :
    |gibbsExpectation (N := L) μm β χ (H χ R k)
        - activityRestrictedExpectation μm β χ (H (L := L) χ R k) (S (L := L) R k) (ext B)|
      ≤ 2 * Real.exp (8 * 8 / 113) * Real.exp (-((R + 1 : ℕ) : ℝ) / 2) := by
  have hsep : WalkBarrierSeparated (N := L) (S (L := L) R k) (ext B) (R + 1) := boxSeparated hB hL
  have b := abs_gibbsExpectation_sub_activityRestrictedExpectation_le_local_exp_decay μm hβ mχ hχabs hsmall
    (dependsOnlyOn_H χ R k) (measurable_H mχ R k) zero_le_one (abs_H_le hχabs R k) hsep
  refine le_trans b ?_
  have hposE : 0 ≤ Real.exp (-((R + 1 : ℕ) : ℝ) / 2) := (Real.exp_pos _).le
  have hc : Real.exp (8 * ((supportLinkFinset (N := L) (S (L := L) R k)).card : ℝ) / 113)
      ≤ Real.exp (8 * 8 / 113) := by
    apply Real.exp_le_exp.mpr
    have : ((supportLinkFinset (N := L) (S (L := L) R k)).card : ℝ) ≤ 8 := by
      exact_mod_cast card_supportLinkFinset_S_le R k
    linarith
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2 * 1)) hposE
  simpa using this

/-- **P — the centred product in two volumes:** `|E_M[H_M] − E_N[H_N]| ≤ 4·exp(64/113)·E(R)`. -/
theorem abs_gibbs_H_sub_gibbs_H_le (h : M ≤ N) {B R k : ℕ} (hB : B = 2 * R + max 1 k) (hk : 1 ≤ k)
    (hM : B + 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) :
    |gibbsExpectation (N := M) μm β χ (H χ R k) - gibbsExpectation (N := N) μm β χ (H χ R k)|
      ≤ 4 * Real.exp (8 * 8 / 113) * Real.exp (-((R + 1 : ℕ) : ℝ) / 2) := by
  have hN : B + 2 ≤ N := le_trans hM h
  have hmax : max 1 k = k := max_eq_right hk
  have hB' : B = 2 * R + k := by rw [hB, hmax]
  have hRB : R + 1 ≤ B := by omega
  have hRkB : R + k ≤ B := by omega
  have bM := abs_gibbs_H_sub_restricted_le μm hB hM hβ mχ hχabs hsmall
  have bN := abs_gibbs_H_sub_restricted_le μm hB hN hβ mχ hχabs hsmall
  have hA := restricted_H_eq μm h hRB hRkB hM β χ
  set GM := gibbsExpectation (N := M) μm β χ (H χ R k)
  set GN := gibbsExpectation (N := N) μm β χ (H χ R k)
  set AM := activityRestrictedExpectation μm β χ (H (L := M) χ R k) (S (L := M) R k) (ext B)
  set AN := activityRestrictedExpectation μm β χ (H (L := N) χ R k) (S (L := N) R k) (ext B)
  have hAeq : AN = AM := hA
  have htri : |GM - GN| ≤ |GM - AM| + |GN - AN| := by
    rw [hAeq]
    calc |GM - GN| = |(GM - AM) - (GN - AM)| := by ring_nf
      _ ≤ |GM - AM| + |GN - AM| := abs_sub _ _
  calc |GM - GN| ≤ |GM - AM| + |GN - AN| := htri
    _ ≤ 2 * Real.exp (8 * 8 / 113) * Real.exp (-((R + 1 : ℕ) : ℝ) / 2)
        + 2 * Real.exp (8 * 8 / 113) * Real.exp (-((R + 1 : ℕ) : ℝ) / 2) := add_le_add bM bN
    _ = 4 * Real.exp (8 * 8 / 113) * Real.exp (-((R + 1 : ℕ) : ℝ) / 2) := by ring

end Product

/-! ## 4. C — the correlation in two volumes; U — the uniform range -/

section Compare
variable {M N : ℕ} [NeZero M] [NeZero N]
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

/-- `E(R) = exp(−(R+1)/2)` and the constant `K`. -/
noncomputable def E (R : ℕ) : ℝ := Real.exp (-((R + 1 : ℕ) : ℝ) / 2)
noncomputable def K : ℝ := 4 * Real.exp (8 * 8 / 113) + 8 * Real.exp (8 * 4 / 113)

theorem E_pos (R : ℕ) : 0 < E R := Real.exp_pos _
theorem K_pos : 0 < K := by unfold K; positivity

/-- **C':** the one-face comparison of J2 with T: `|u_M − u_N| ≤ 4·exp(32/113)·E(R)`. -/
theorem abs_u_sub_u_le (h : M ≤ N) {B R k : ℕ} (hB : B = 2 * R + max 1 k) (hM : B + 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) :
    |u μm M β χ - u μm N β χ| ≤ 4 * Real.exp (8 * 4 / 113) * E R := by
  have := abs_gibbs_sub_gibbs_le μm h hB hM hβ mχ hχabs hsmall
  rw [show gibbsExpectation (N := M) μm β χ (sqLoop χ (baseA (L := M) R)) = u μm M β χ from gibbs_F_baseA μm β χ R,
    show gibbsExpectation (N := N) μm β χ (sqLoop χ (baseA (L := N) R)) = u μm N β χ from gibbs_F_baseA μm β χ R] at this
  exact this

/-- **C — the correlation in two volumes:** `|c_M(k) − c_N(k)| ≤ K·E(R)` for `1 ≤ k`, `2R+k+2 ≤ M ≤ N`. -/
theorem abs_c_sub_c_le (h : M ≤ N) {R k : ℕ} (hk : 1 ≤ k) (hM : 2 * R + k + 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) :
    |c μm M β χ k - c μm N β χ k| ≤ K * E R := by
  have hB : 2 * R + k = 2 * R + max 1 k := by rw [max_eq_right hk]
  have hp := abs_gibbs_H_sub_gibbs_H_le μm h hB hk hM hβ mχ hχabs hsmall
  rw [gibbs_H μm β χ R k, gibbs_H μm β χ R k] at hp
  have hu := abs_u_sub_u_le μm h hB hM hβ mχ hχabs hsmall
  have huM := abs_u_le_one (L := M) μm hβ mχ hχabs
  have huN := abs_u_le_one (L := N) μm hβ mχ hχabs
  rw [c_eq_p_sub_u_sq, c_eq_p_sub_u_sq]
  set pM := p μm M β χ k; set pN := p μm N β χ k; set uM := u μm M β χ; set uN := u μm N β χ
  have hsq : |uM ^ 2 - uN ^ 2| ≤ 2 * |uM - uN| := by
    have : uM ^ 2 - uN ^ 2 = (uM - uN) * (uM + uN) := by ring
    rw [this, abs_mul]
    have : |uM + uN| ≤ 2 := by
      calc |uM + uN| ≤ |uM| + |uN| := abs_add _ _
        _ ≤ 1 + 1 := add_le_add huM huN
        _ = 2 := by norm_num
    nlinarith [abs_nonneg (uM - uN)]
  have hE : 0 < E R := E_pos R
  calc |pM - uM ^ 2 - (pN - uN ^ 2)| = |(pM - pN) - (uM ^ 2 - uN ^ 2)| := by ring_nf
    _ ≤ |pM - pN| + |uM ^ 2 - uN ^ 2| := abs_sub _ _
    _ ≤ 4 * Real.exp (8 * 8 / 113) * E R + 2 * (4 * Real.exp (8 * 4 / 113) * E R) := by
        exact add_le_add hp (le_trans hsq (by linarith))
    _ = K * E R := by unfold K; ring

/-- **U (arithmetic):** one `R` serves the whole range `2k ≤ M` as soon as `4R+3 ≤ M`. -/
theorem janela_da_meia_volta {R M k : ℕ} (hM : 4 * R + 3 ≤ M) (hk : 2 * k ≤ M) : 2 * R + k + 2 ≤ M := by
  omega

/-- **U applied to C:** for `4R+3 ≤ M ≤ N`, the same bound for every `k` with `1 ≤ k`, `2k ≤ M`. -/
theorem abs_c_sub_c_le_uniform (h : M ≤ N) {R : ℕ} (hM : 4 * R + 3 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ) (hχabs : ∀ g : G, |χ g| ≤ 1)
    (hsmall : β ≤ (1 : ℝ) / 40000) :
    ∀ k : ℕ, 1 ≤ k → 2 * k ≤ M → |c μm M β χ k - c μm N β χ k| ≤ K * E R :=
  fun _ hk hkM => abs_c_sub_c_le μm h hk (janela_da_meia_volta hM hkM) hβ mχ hχabs hsmall

end Compare

end SquareCorrelation
end LatticeGauge

/-! ## Kernel certificates -/
#print axioms LatticeGauge.SquareCorrelation.origin
#print axioms LatticeGauge.SquareCorrelation.F
#print axioms LatticeGauge.SquareCorrelation.τ
#print axioms LatticeGauge.SquareCorrelation.u
#print axioms LatticeGauge.SquareCorrelation.p
#print axioms LatticeGauge.SquareCorrelation.c
#print axioms LatticeGauge.SquareCorrelation.facePath_eq_sqLoop
#print axioms LatticeGauge.SquareCorrelation.F_eq
#print axioms LatticeGauge.SquareCorrelation.F_translate_iterate
#print axioms LatticeGauge.SquareCorrelation.c_eq_p_sub_u_sq
#print axioms LatticeGauge.SquareCorrelation.shiftAll
#print axioms LatticeGauge.SquareCorrelation.transAll
#print axioms LatticeGauge.SquareCorrelation.shift_iterate_coord0
#print axioms LatticeGauge.SquareCorrelation.shift_iterate_coord1
#print axioms LatticeGauge.SquareCorrelation.shift_iterate_coord2
#print axioms LatticeGauge.SquareCorrelation.shift_iterate_coord3
#print axioms LatticeGauge.SquareCorrelation.shiftAll_origin
#print axioms LatticeGauge.SquareCorrelation.shiftAll_shift2_origin
#print axioms LatticeGauge.SquareCorrelation.shift2_iterate_baseA
#print axioms LatticeGauge.SquareCorrelation.F_translate_iterate_dir
#print axioms LatticeGauge.SquareCorrelation.F_transAll
#print axioms LatticeGauge.SquareCorrelation.gibbsExpectation_iterate_translate
#print axioms LatticeGauge.SquareCorrelation.gibbsExpectation_transAll
#print axioms LatticeGauge.SquareCorrelation.gibbs_F_baseA
#print axioms LatticeGauge.SquareCorrelation.gibbs_F_baseB
#print axioms LatticeGauge.SquareCorrelation.H
#print axioms LatticeGauge.SquareCorrelation.gibbs_H
#print axioms LatticeGauge.SquareCorrelation.abs_u_le_one
#print axioms LatticeGauge.SquareCorrelation.castSite_baseB
#print axioms LatticeGauge.SquareCorrelation.sqLoop_agree_B
#print axioms LatticeGauge.SquareCorrelation.H_agree
#print axioms LatticeGauge.SquareCorrelation.sqSupport_cast_B
#print axioms LatticeGauge.SquareCorrelation.S_eq_union
#print axioms LatticeGauge.SquareCorrelation.S_cast
#print axioms LatticeGauge.SquareCorrelation.dependsOnlyOn_H
#print axioms LatticeGauge.SquareCorrelation.measurable_H
#print axioms LatticeGauge.SquareCorrelation.abs_H_le
#print axioms LatticeGauge.SquareCorrelation.card_supportLinkFinset_S_le
#print axioms LatticeGauge.SquareCorrelation.restricted_H_eq
#print axioms LatticeGauge.SquareCorrelation.abs_gibbs_H_sub_restricted_le
#print axioms LatticeGauge.SquareCorrelation.abs_gibbs_H_sub_gibbs_H_le
#print axioms LatticeGauge.SquareCorrelation.E
#print axioms LatticeGauge.SquareCorrelation.K
#print axioms LatticeGauge.SquareCorrelation.E_pos
#print axioms LatticeGauge.SquareCorrelation.K_pos
#print axioms LatticeGauge.SquareCorrelation.abs_u_sub_u_le
#print axioms LatticeGauge.SquareCorrelation.abs_c_sub_c_le
#print axioms LatticeGauge.SquareCorrelation.janela_da_meia_volta
#print axioms LatticeGauge.SquareCorrelation.abs_c_sub_c_le_uniform
