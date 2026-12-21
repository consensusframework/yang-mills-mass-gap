/-
# Stone 67 (III) — From the calculus to the real block: two exteriors, two blocks, and the halo in ℤ⁴

Scientific architecture: GPT Astra / Can (tape 67-A, feasibility; tape 67-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility files `W67_Block.lean`, `W67_Geometry.lean`
(gate 67-A, 2026-12-20). Base: commit d0a907e83905381a95f6d43c9916cc1ea24b8d6d (Version 66).
`KΛ_K_mem` adapts the coordination prototype `absorb` of `C3_SegundaBatida` (not compiled by the
coordination).

## The question

Does the layered estimate of Stone 67 (II) apply to the block kernel `KΛ` of Stone 66 with arbitrary
exterior conditions, and how do the layers sit in the boxes of `ℤ⁴`?

## The statement

* **D1 (absorption).** For an injective block `e`, every `x` and bounded measurable `f`, `KΛ e (K (e x) f) U = KΛ e f U`
  (`KΛ_K_mem`: draw the block, then the link). Hence `f ↦ KΛ e f U` is `Fixed` on `range e` (`fixed_KΛ`), as is
  integration against `ker e U` (`fixed_ker`, through `integral_ker`). `fixed_hasLocalLaw`: integration against
  a measure with `HasLocalLaw` is `Fixed` on every link (this is the **only** declaration of this module
  using `HasLocalLaw`; it is consumed in Stone 67 (VI)). Operator algebra of `KΛ`: `KΛ_add`, `KΛ_smul`,
  `KΛ_const`, `KΛ_le`, `KΛ_congr_fun`, `KΛ_frozen` (a link outside the block is frozen at its exterior value).
* **D2 (two blocks, two exteriors).** If every link of `inside r s` lies in `range e ∩ range e'`, then for
  **any** `U, V`, `|KΛ e f U - KΛ e' f V| ≤ C |s| q^r` for `0 ≤ f ≤ C` local in `s` (`gap_KΛ_of_nonneg`),
  `|s| q^r` for indicators (`gap_KΛ_ind`), `2 C |s| q^r` for `|f| ≤ C` (`gap_KΛ_of_abs`). No agreement
  between `U` and `V`, no average over the boundary, no volume factor. For the block `blockOf (inside r s)`
  itself: `gap_block_inside`, `gap_block_inside_abs`; for any block containing `inside r s`:
  `gap_block_of_subset`.
* **D3 (directed version).** `directed e e' U V = (range e ∩ range e') ∪ {i ∉ range e, i ∉ range e', U i = V i}`.
  The two block functionals form a `Pair` on it (`pair_directed`): a link outside both blocks on which the two
  exteriors agree counts as active. `gap_directed_of_nonneg`, `gap_directed_ind`; for the same block only the
  links where the exteriors differ have to be avoided (`gap_same_block_directed`, `_ind`).
* **Geometry (Part II).** A link of `star i` has its origin displaced from that of `i` by at most one unit in
  each coordinate (`star_near`). If `s ⊆ box d` (origins) then `halo n s ⊆ box (d+n)` (`inBox_halo`) and
  `inside (n+1) s ⊆ box (d+n)` (`inBox_inside`); a block covering the box of radius `d + n` pays `n + 1` passes
  (`inside_subset_of_box`). Covering the box is sufficient, not an optimal threshold; this box of `ℤ⁴` is not
  the threshold used to transport faces to the torus in Stone 66.

## What is and is not claimed

The ceiling falls with `r` for every choice of exterior; it is pointwise in `U, V`, not an equality under a
mean. The distance is incidence on plaquettes. No spectral gap, no continuum limit.
-/

import LatticeGauge.WilsonLayerEstimate

/-! ## Block D: from the calculus to the real block

D1. For a finite injective block `e` and any exterior `U`, the functional
`f ↦ KΛ e f U` is fixed by the Wilson replacement of each link of the block
(`KΛ e (K (e x) f) U = KΛ e f U`: first form the link observable, then average over
the block; in sampling order, draw the block first). The same holds for integration
against `ker e U`. A measure with the Version 65 local laws is fixed at every link.
D2. Two blocks `e, e'`, two arbitrary exteriors `U, V`: if `inside r s ⊆ range e ∩ range e'`
then `|KΛ e f U − KΛ e' f V| ≤ C |s| q^r` for `0 ≤ f ≤ C` local in `s`.
D3. Directed version: a link outside both blocks on which `U` and `V` agree is active too.
-/

namespace LatticeGauge.LocalLimit.Ext.W66.S67

open MeasureTheory Finset

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ} {ι : Type*} [Fintype ι] {ι' : Type*} [Fintype ι']

/-! ## Operator algebra of `KΛ` -/

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem abs_bΛ_mul_le (hR : Regime β χ) (e : ι → ZLink) {f : Ω G → ℝ} {C : ℝ}
    (hf : ∀ U, |f U| ≤ C) (U : Ω G) : |bΛ β χ e U * f U| ≤ C := by
  rw [abs_mul, abs_of_pos (bΛ_pos e U)]
  calc bΛ β χ e U * |f U| ≤ 1 * |f U| :=
        mul_le_mul_of_nonneg_right (bΛ_le_one hR e U) (abs_nonneg _)
    _ ≤ C := by rw [one_mul]; exact hf U

theorem KΛ_add (hR : Regime β χ) (e : ι → ZLink) {f g : Ω G → ℝ} {C D : ℝ} (mf : Measurable f)
    (hf : ∀ U, |f U| ≤ C) (mg : Measurable g) (hg : ∀ U, |g U| ≤ D) (U : Ω G) :
    KΛ μm β χ e (fun V => f V + g V) U = KΛ μm β χ e f U + KΛ μm β χ e g U := by
  unfold KΛ
  rw [← add_div]
  congr 1
  have : (fun V => bΛ β χ e V * (f V + g V)) = fun V => bΛ β χ e V * f V + bΛ β χ e V * g V := by
    funext V; ring
  rw [this]
  exact P_add μm e ((measurable_bΛ hR.mχ e).mul mf) (abs_bΛ_mul_le hR e hf)
    ((measurable_bΛ hR.mχ e).mul mg) (abs_bΛ_mul_le hR e hg) U

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem KΛ_smul (e : ι → ZLink) (f : Ω G → ℝ) (a : ℝ) (U : Ω G) :
    KΛ μm β χ e (fun V => a * f V) U = a * KΛ μm β χ e f U := by
  unfold KΛ
  rw [← mul_div_assoc]
  congr 1
  have : (fun V => bΛ β χ e V * (a * f V)) = fun V => a * (bΛ β χ e V * f V) := by
    funext V; ring
  rw [this, P_smul]

theorem KΛ_const (hR : Regime β χ) (e : ι → ZLink) (c : ℝ) (U : Ω G) :
    KΛ μm β χ e (fun _ => c) U = c := by
  have : (fun _ : Ω G => c) = fun V => c * (fun _ : Ω G => (1 : ℝ)) V := by funext V; simp
  rw [this, KΛ_smul, KΛ_one μm hR e U, mul_one]

theorem KΛ_le (hR : Regime β χ) (e : ι → ZLink) {f : Ω G → ℝ} {C : ℝ} (mf : Measurable f)
    (hf : ∀ U, |f U| ≤ C) (U : Ω G) : KΛ μm β χ e f U ≤ C :=
  (abs_le.mp (abs_KΛ_le μm hR e mf hf U)).2

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- `P e f U` reads `f` only on the fibre `{updF e U g}`. -/
theorem P_congr_fun (e : ι → ZLink) {f g : Ω G → ℝ} (U : Ω G)
    (h : ∀ h', f (updF e U h') = g (updF e U h')) : P μm e f U = P μm e g U := by
  unfold P
  exact integral_congr_ae (Filter.Eventually.of_forall fun h' => h h')

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem KΛ_congr_fun (e : ι → ZLink) {f g : Ω G → ℝ} (U : Ω G)
    (h : ∀ h', f (updF e U h') = g (updF e U h')) : KΛ μm β χ e f U = KΛ μm β χ e g U := by
  unfold KΛ
  congr 1
  exact P_congr_fun μm e U fun h' => by rw [h h']

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- A link outside the block is frozen at its exterior value under the block draw. -/
theorem KΛ_frozen (e : ι → ZLink) {i : ZLink} (hi : i ∉ Set.range e) (f : Ω G → ℝ) (U : Ω G) :
    KΛ μm β χ e (fun W => f (Function.update W i (U i))) U = KΛ μm β χ e f U := by
  apply KΛ_congr_fun
  intro h'
  have : Function.update (updF e U h') i (U i) = updF e U h' := by
    rw [← updF_apply_of_not_mem U h' hi, Function.update_eq_self]
  rw [this]

/-- The functional `f ↦ KΛ e f U` is a `Lin`. -/
theorem lin_KΛ (hR : Regime β χ) (e : ι → ZLink) (U : Ω G) :
    Lin (fun f : Ω G → ℝ => KΛ μm β χ e f U) where
  const c := KΛ_const μm hR e c U
  nonneg _ _ h0 := KΛ_nonneg μm hR e h0 U
  add mf hf mg hg := KΛ_add μm hR e mf hf mg hg U
  smul f a := KΛ_smul μm e f a U

/-! ## D1 — absorption: draw the block, then the link -/

/-- **D1.** `KΛ e (K (e x) f) U = KΛ e f U` (adapted from the coordination prototype `absorb`). -/
theorem KΛ_K_mem (hR : Regime β χ) {e : ι → ZLink} (he : Function.Injective e) (x : ι)
    {f : Ω G → ℝ} {C : ℝ} (mf : Measurable f) (hf : ∀ V, |f V| ≤ C) (U : Ω G) :
    KΛ μm β χ e (K μm β χ (e x) f) U = KΛ μm β χ e f U := by
  have heq : KΛ μm β χ (one (e x)) f = K μm β χ (e x) f := funext (KΛ_one_eq μm (e x) f)
  rw [← heq]
  exact KΛ_KΛ_of_subset μm hR (one_injective (e x)) he (j := fun _ => x) (fun _ => rfl) mf hf U

/-- The block functional is fixed by the Wilson replacement of every link of the block. -/
theorem fixed_KΛ (hR : Regime β χ) {e : ι → ZLink} (he : Function.Injective e) (U : Ω G) :
    Fixed μm β χ (fun f : Ω G → ℝ => KΛ μm β χ e f U) (Set.range e) where
  lin := lin_KΛ μm hR e U
  fixed i hi _ _ _ hf _ := by
    obtain ⟨x, rfl⟩ := hi
    exact KΛ_K_mem μm hR he x hf.measurable hf.bound U

/-- The same, through the measure `ker e U` (order: the block is drawn first). -/
theorem fixed_ker (hR : Regime β χ) {e : ι → ZLink} (he : Function.Injective e) (U : Ω G) :
    Fixed μm β χ (fun f : Ω G → ℝ => ∫ V, f V ∂(ker μm β χ e U)) (Set.range e) := by
  haveI := ker_isProbabilityMeasure μm hR e U
  refine ⟨Lin.of_measure _, ?_⟩
  intro i hi f s C hf _
  obtain ⟨x, rfl⟩ := hi
  rw [integral_ker μm hR e U (measurable_K μm hR.mχ (e x) hf.measurable),
    integral_ker μm hR e U hf.measurable]
  exact KΛ_K_mem μm hR he x hf.measurable hf.bound U

/-- A measure with the local laws of the 66 is fixed by every single-link replacement. -/
theorem fixed_hasLocalLaw (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ) :
    Fixed μm β χ (fun f : Ω G → ℝ => ∫ U, f U ∂μ) Set.univ := by
  haveI := hμ.isProbabilityMeasure μm hR
  refine ⟨Lin.of_measure _, ?_⟩
  intro i _ f s C hf _
  exact (integral_eq_integral_K μm hR hμ i hf).symm

/-! ## D2 — two blocks, two exteriors -/

/-- **D2.** If `inside r s ⊆ range e ∩ range e'` then for `0 ≤ f ≤ C` local in `s`,
`|KΛ e f U − KΛ e' f V| ≤ C |s| q^r`, for **any** exteriors `U, V`. -/
theorem gap_KΛ_of_nonneg (hR : Regime β χ) {e : ι → ZLink} (he : Function.Injective e)
    {e' : ι' → ZLink} (he' : Function.Injective e') (U V : Ω G) {r : ℕ} {s : Finset ZLink}
    (ok : ∀ i ∈ inside r s, i ∈ Set.range e ∩ Set.range e') {C : ℝ} {f : Ω G → ℝ}
    (hf : IsLocal f s C) (h0 : ∀ U, 0 ≤ f U) (hC : ∀ U, f U ≤ C) :
    |KΛ μm β χ e f U - KΛ μm β χ e' f V| ≤ C * s.card * q β ^ r :=
  gap_le_of_nonneg μm hR
    (Pair.of_fixed μm (A := Set.range e ∩ Set.range e')
      (Fixed.mono μm (fixed_KΛ μm hR he U) (fun _ h => h.1))
      (Fixed.mono μm (fixed_KΛ μm hR he' V) (fun _ h => h.2))) ok hf h0 hC

theorem gap_KΛ_ind (hR : Regime β χ) {e : ι → ZLink} (he : Function.Injective e)
    {e' : ι' → ZLink} (he' : Function.Injective e') (U V : Ω G) {r : ℕ} {s : Finset ZLink}
    (ok : ∀ i ∈ inside r s, i ∈ Set.range e ∩ Set.range e') {B : Set (Ω G)}
    (hB : IsLocalEvent B s) :
    |KΛ μm β χ e (ind B) U - KΛ μm β χ e' (ind B) V| ≤ s.card * q β ^ r :=
  gap_le_ind μm hR
    (Pair.of_fixed μm (A := Set.range e ∩ Set.range e')
      (Fixed.mono μm (fixed_KΛ μm hR he U) (fun _ h => h.1))
      (Fixed.mono μm (fixed_KΛ μm hR he' V) (fun _ h => h.2))) ok hB

theorem gap_KΛ_of_abs (hR : Regime β χ) {e : ι → ZLink} (he : Function.Injective e)
    {e' : ι' → ZLink} (he' : Function.Injective e') (U V : Ω G) {r : ℕ} {s : Finset ZLink}
    (ok : ∀ i ∈ inside r s, i ∈ Set.range e ∩ Set.range e') {C : ℝ} {f : Ω G → ℝ}
    (hf : IsLocal f s C) :
    |KΛ μm β χ e f U - KΛ μm β χ e' f V| ≤ 2 * C * s.card * q β ^ r :=
  gap_le_of_abs μm hR
    (Pair.of_fixed μm (A := Set.range e ∩ Set.range e')
      (Fixed.mono μm (fixed_KΛ μm hR he U) (fun _ h => h.1))
      (Fixed.mono μm (fixed_KΛ μm hR he' V) (fun _ h => h.2))) ok hf

/-- The block given by a finite set of links, through the subtype inclusion. -/
def blockOf (t : Finset ZLink) : t → ZLink := Subtype.val

theorem blockOf_injective (t : Finset ZLink) : Function.Injective (blockOf t) :=
  Subtype.val_injective

theorem range_blockOf (t : Finset ZLink) : Set.range (blockOf t) = ↑t := by
  ext l; simp [blockOf]

theorem mem_range_blockOf {t : Finset ZLink} {l : ZLink} (hl : l ∈ t) : l ∈ Set.range (blockOf t) :=
  ⟨⟨l, hl⟩, rfl⟩

/-- **The block `inside r s` itself.** For any two exteriors `U, V`,
`|KΛ (I_r s) f U − KΛ (I_r s) f V| ≤ C |s| q^r`: a ceiling that falls with `r`
and does not depend on the exterior. -/
theorem gap_block_inside (hR : Regime β χ) (r : ℕ) (s : Finset ZLink) (U V : Ω G) {C : ℝ}
    {f : Ω G → ℝ} (hf : IsLocal f s C) (h0 : ∀ U, 0 ≤ f U) (hC : ∀ U, f U ≤ C) :
    |KΛ μm β χ (blockOf (inside r s)) f U - KΛ μm β χ (blockOf (inside r s)) f V|
      ≤ C * s.card * q β ^ r :=
  gap_KΛ_of_nonneg μm hR (blockOf_injective _) (blockOf_injective _) U V
    (fun _ hi => ⟨mem_range_blockOf hi, mem_range_blockOf hi⟩) hf h0 hC

theorem gap_block_inside_abs (hR : Regime β χ) (r : ℕ) (s : Finset ZLink) (U V : Ω G) {C : ℝ}
    {f : Ω G → ℝ} (hf : IsLocal f s C) :
    |KΛ μm β χ (blockOf (inside r s)) f U - KΛ μm β χ (blockOf (inside r s)) f V|
      ≤ 2 * C * s.card * q β ^ r :=
  gap_KΛ_of_abs μm hR (blockOf_injective _) (blockOf_injective _) U V
    (fun _ hi => ⟨mem_range_blockOf hi, mem_range_blockOf hi⟩) hf

/-- Any block containing `inside r s` works as well. -/
theorem gap_block_of_subset (hR : Regime β χ) {e : ι → ZLink} (he : Function.Injective e)
    (U V : Ω G) {r : ℕ} {s : Finset ZLink} (ok : ∀ i ∈ inside r s, i ∈ Set.range e) {C : ℝ}
    {f : Ω G → ℝ} (hf : IsLocal f s C) (h0 : ∀ U, 0 ≤ f U) (hC : ∀ U, f U ≤ C) :
    |KΛ μm β χ e f U - KΛ μm β χ e f V| ≤ C * s.card * q β ^ r :=
  gap_KΛ_of_nonneg μm hR he he U V (fun i hi => ⟨ok i hi, ok i hi⟩) hf h0 hC

/-! ## D3 — the directed version -/

/-- The directed active region: links of both blocks, and links of neither block on
which the two exteriors agree. -/
def directed (e : ι → ZLink) (e' : ι' → ZLink) (U V : Ω G) : Set ZLink :=
  (Set.range e ∩ Set.range e') ∪ {i | i ∉ Set.range e ∧ i ∉ Set.range e' ∧ U i = V i}

/-- **D3.** The two block functionals follow the same rule on the directed region. -/
theorem pair_directed (hR : Regime β χ) {e : ι → ZLink} (he : Function.Injective e)
    {e' : ι' → ZLink} (he' : Function.Injective e') (U V : Ω G) :
    Pair μm β χ (fun f : Ω G → ℝ => KΛ μm β χ e f U) (fun f : Ω G → ℝ => KΛ μm β χ e' f V)
      (directed e e' U V) where
  Φlin := lin_KΛ μm hR e U
  Ψlin := lin_KΛ μm hR e' V
  step i hi _ _ _ hf _ := by
    rcases hi with ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩ | ⟨hiU, hiV, hUV⟩
    · left
      refine ⟨KΛ_K_mem μm hR he x hf.measurable hf.bound U, ?_⟩
      rw [← hy]; exact KΛ_K_mem μm hR he' y hf.measurable hf.bound V
    · right
      refine ⟨U i, KΛ_frozen μm e hiU _ U, ?_⟩
      rw [hUV]; exact KΛ_frozen μm e' hiV _ V

theorem gap_directed_of_nonneg (hR : Regime β χ) {e : ι → ZLink} (he : Function.Injective e)
    {e' : ι' → ZLink} (he' : Function.Injective e') (U V : Ω G) {r : ℕ} {s : Finset ZLink}
    (ok : ∀ i ∈ inside r s, i ∈ directed e e' U V) {C : ℝ} {f : Ω G → ℝ}
    (hf : IsLocal f s C) (h0 : ∀ U, 0 ≤ f U) (hC : ∀ U, f U ≤ C) :
    |KΛ μm β χ e f U - KΛ μm β χ e' f V| ≤ C * s.card * q β ^ r :=
  gap_le_of_nonneg μm hR (pair_directed μm hR he he' U V) ok hf h0 hC

theorem gap_directed_ind (hR : Regime β χ) {e : ι → ZLink} (he : Function.Injective e)
    {e' : ι' → ZLink} (he' : Function.Injective e') (U V : Ω G) {r : ℕ} {s : Finset ZLink}
    (ok : ∀ i ∈ inside r s, i ∈ directed e e' U V) {B : Set (Ω G)} (hB : IsLocalEvent B s) :
    |KΛ μm β χ e (ind B) U - KΛ μm β χ e' (ind B) V| ≤ s.card * q β ^ r :=
  gap_le_ind μm hR (pair_directed μm hR he he' U V) ok hB

/-- **D3, same block.** Only the links where the exteriors differ have to be avoided:
if every `i ∈ inside r s` is in the block or satisfies `U i = V i`, the ceiling `C |s| q^r` holds. -/
theorem gap_same_block_directed (hR : Regime β χ) {e : ι → ZLink} (he : Function.Injective e)
    (U V : Ω G) {r : ℕ} {s : Finset ZLink}
    (ok : ∀ i ∈ inside r s, i ∉ Set.range e → U i = V i) {C : ℝ} {f : Ω G → ℝ}
    (hf : IsLocal f s C) (h0 : ∀ U, 0 ≤ f U) (hC : ∀ U, f U ≤ C) :
    |KΛ μm β χ e f U - KΛ μm β χ e f V| ≤ C * s.card * q β ^ r := by
  refine gap_directed_of_nonneg μm hR he he U V (fun i hi => ?_) hf h0 hC
  by_cases hie : i ∈ Set.range e
  · exact Or.inl ⟨hie, hie⟩
  · exact Or.inr ⟨hie, hie, ok i hi hie⟩

theorem gap_same_block_directed_ind (hR : Regime β χ) {e : ι → ZLink} (he : Function.Injective e)
    (U V : Ω G) {r : ℕ} {s : Finset ZLink}
    (ok : ∀ i ∈ inside r s, i ∉ Set.range e → U i = V i) {B : Set (Ω G)}
    (hB : IsLocalEvent B s) :
    |KΛ μm β χ e (ind B) U - KΛ μm β χ e (ind B) V| ≤ s.card * q β ^ r := by
  refine gap_directed_ind μm hR he he U V (fun i hi => ?_) hB
  by_cases hie : i ∈ Set.range e
  · exact Or.inl ⟨hie, hie⟩
  · exact Or.inr ⟨hie, hie, ok i hi hie⟩

end LatticeGauge.LocalLimit.Ext.W66.S67

/-! ## Part II — Geometry of the halo in `ℤ⁴`

A neighbour of `i` has its origin displaced by at most one unit in each
coordinate; hence if `s` fits in the box of radius `d` (origins of links) then
`halo n s` fits in the box of radius `d + n`, and a block covering the box of
radius `d + n` pays `n + 1` passes.  This box is a box of `ℤ⁴`, not the
threshold used to transport faces to the torus in the 66.
-/

namespace LatticeGauge.LocalLimit.Ext.W66.S67

open Finset

/-- Each coordinate of `e j` is `0` or `1`. -/
theorem e_coord_bounds (j : Dir) :
    (0 ≤ (e j).1 ∧ (e j).1 ≤ 1) ∧ (0 ≤ (e j).2.1 ∧ (e j).2.1 ≤ 1) ∧
    (0 ≤ (e j).2.2.1 ∧ (e j).2.2.1 ≤ 1) ∧ (0 ≤ (e j).2.2.2 ∧ (e j).2.2.2 ≤ 1) := by
  fin_cases j <;> simp [e]

/-- The origin of a link of a face incident on `i` differs from the origin of `i`
by at most one unit in each coordinate. -/
theorem star_near {i l : ZLink} (hl : l ∈ star i) :
    |l.1.1 - i.1.1| ≤ 1 ∧ |l.1.2.1 - i.1.2.1| ≤ 1 ∧ |l.1.2.2.1 - i.1.2.2.1| ≤ 1 ∧
    |l.1.2.2.2 - i.1.2.2.2| ≤ 1 := by
  unfold star at hl
  obtain ⟨p, hp, hl⟩ := mem_biUnion.mp hl
  unfold incident at hp
  obtain ⟨j, _, hp⟩ := mem_biUnion.mp hp
  unfold pairFaces at hp
  unfold faceLinks at hl
  simp only [mem_insert, mem_singleton] at hp hl
  obtain ⟨z, a⟩ := i
  have ha := e_coord_bounds a
  have hj := e_coord_bounds j
  have hmin := e_coord_bounds (min a j)
  have hmax := e_coord_bounds (max a j)
  -- cancel: if the face is the one at `z - e j`, the links read `z - e j + e (min)` or `+ e (max)`,
  -- and one of `min a j, max a j` is `j`.
  have hcases : (min a j = j ∧ max a j = a) ∨ (min a j = a ∧ max a j = j) := by
    rcases le_total a j with h | h
    · exact Or.inr ⟨min_eq_left h, max_eq_right h⟩
    · exact Or.inl ⟨min_eq_right h, max_eq_left h⟩
  rcases hp with rfl | rfl <;> rcases hl with rfl | rfl | rfl | rfl <;>
    simp only [Prod.fst, Prod.snd, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub] <;>
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2] at * <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- If all links of `s` have origins in the box of radius `d`, those of `grow s`
have origins in the box of radius `d + 1`. -/
theorem inBox_grow {d : ℕ} {s : Finset ZLink} (hs : ∀ l ∈ s, InBoxZ d l) :
    ∀ l ∈ grow s, InBoxZ (d + 1) l := by
  intro l hl
  unfold grow at hl
  rcases mem_union.mp hl with hl | hl
  · obtain ⟨h1, h2, h3, h4⟩ := hs l hl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
  · obtain ⟨i, hi, hli⟩ := mem_biUnion.mp hl
    obtain ⟨h1, h2, h3, h4⟩ := hs i hi
    obtain ⟨n1, n2, n3, n4⟩ := star_near (mem_N_iff.mp hli).2
    have c1 := abs_sub_abs_le_abs_sub l.1.1 i.1.1
    have c2 := abs_sub_abs_le_abs_sub l.1.2.1 i.1.2.1
    have c3 := abs_sub_abs_le_abs_sub l.1.2.2.1 i.1.2.2.1
    have c4 := abs_sub_abs_le_abs_sub l.1.2.2.2 i.1.2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith

/-- **Halo in the box.** `s ⊆ box d` implies `halo n s ⊆ box (d + n)`. -/
theorem inBox_halo (n : ℕ) {d : ℕ} {s : Finset ZLink} (hs : ∀ l ∈ s, InBoxZ d l) :
    ∀ l ∈ halo n s, InBoxZ (d + n) l := by
  induction n generalizing d s with
  | zero => simpa [halo_zero] using hs
  | succ n ih =>
    rw [halo_succ]
    have h := ih (inBox_grow hs)
    rwa [show d + 1 + n = d + (n + 1) by omega] at h

/-- `inside (n+1) s ⊆ box (d + n)`. -/
theorem inBox_inside (n : ℕ) {d : ℕ} {s : Finset ZLink} (hs : ∀ l ∈ s, InBoxZ d l) :
    ∀ l ∈ inside (n + 1) s, InBoxZ (d + n) l := by
  rw [inside_succ_eq_halo]; exact inBox_halo n hs

/-- **A block covering the box of radius `d + n` pays `n + 1` passes.** -/
theorem inside_subset_of_box {ι : Type*} {e : ι → ZLink} (n : ℕ) {d : ℕ} {s : Finset ZLink}
    (hs : ∀ l ∈ s, InBoxZ d l) (hcover : ∀ l, InBoxZ (d + n) l → l ∈ Set.range e) :
    ∀ l ∈ inside (n + 1) s, l ∈ Set.range e :=
  fun l hl => hcover l (inBox_inside n hs l hl)

end LatticeGauge.LocalLimit.Ext.W66.S67

/-! ## Axiom certificates -/

#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.abs_bΛ_mul_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.KΛ_add
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.KΛ_smul
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.KΛ_const
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.KΛ_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.P_congr_fun
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.KΛ_congr_fun
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.KΛ_frozen
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.lin_KΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.KΛ_K_mem
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.fixed_KΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.fixed_ker
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.fixed_hasLocalLaw
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.gap_KΛ_of_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.gap_KΛ_ind
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.gap_KΛ_of_abs
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.blockOf
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.blockOf_injective
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.range_blockOf
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.mem_range_blockOf
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.gap_block_inside
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.gap_block_inside_abs
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.gap_block_of_subset
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.directed
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.pair_directed
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.gap_directed_of_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.gap_directed_ind
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.gap_same_block_directed
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.gap_same_block_directed_ind
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.e_coord_bounds
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.star_near
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.inBox_grow
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.inBox_halo
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.inBox_inside
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.inside_subset_of_box
