/-
# Stone 67 (II) — The memory of the boundary: a layered estimate for two functionals following the same rule

Scientific architecture: GPT Astra / Can (tape 67-A, feasibility; tape 67-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W67_Layers.lean`
(gate 67-A, 2026-12-20). Base: commit d0a907e83905381a95f6d43c9916cc1ea24b8d6d (Version 66).
The double induction `cap_layers` with its `budget` lemma, and the combinatorics `grow`/`inside`, adapt the
coordination prototype `C2_Camadas` (an abstract induction, not compiled by the coordination); the single-link
step `cap_step` is paid here with the real Wilson operators of Stone 67 (I).

## The question

Two evaluations of local tests that agree on the **rule** of replacement over an active region `A`: how far
can they differ on a test local in `s`, in terms of the number of layers of `A` around `s`?

## The statement

* **Layers.** `grow s = s ∪ ⋃_{i∈s} N i`; `inside 0 s = ∅`, `inside (n+1) s = s ∪ inside n (grow s)`;
  `halo 0 s = s`, `halo (n+1) s = halo n (grow s)`. `inside (r+1) s = halo r s` (`inside_succ_eq_halo`), so
  `inside 1 s = s`, `inside 2 s = grow s`, `halo 1 {i} = star i`.
* **Functionals.** `Lin Φ`: normalised (`Φ c = c`), nonnegative on nonnegative bounded measurable tests,
  additive on bounded measurable tests, and `Φ (a f) = a Φ f` for every `f` (each field with its own domain).
  Integration against a probability measure is a `Lin` (`Lin.of_measure`). `Fixed μm β χ Φ A`: a `Lin` with
  `Φ (K i f) = Φ f` for every `i ∈ A` and every **nonnegative** local test `f`. `Pair μm β χ Φ Ψ A`: two `Lin`
  such that for every `i ∈ A` **and every** nonnegative local test `f`, either both are fixed by `K i` on `f`,
  or there is a value `g : G` (which may depend on `i` and on `f`) with both fixed by freezing `i` to `g` on `f`.
  No exchange of quantifiers is claimed in the abstract predicate; in the concrete instance `pair_directed`
  of Stone 67 (III) the value is `U i`, determined by the link and the exteriors.
* **`Cap Φ Ψ t b`**: for every `C` and every `0 ≤ f ≤ C` local in `t`, `|Φ f - Ψ f| ≤ b C`.
  `cap_base`: `Cap t |t|`. `cap_weaken`. **`cap_step`**: for `i ∈ A`, `Cap t u → Cap (t ∪ N i) v →
  Cap (insert i t) (α u + δ v)`; the split is on tests, `K i f = α P i f + R i f`, and `i ∈ t` is allowed.
* **`cap_layers`**: if `inside r s ⊆ A` then `Cap s (q^r |s|)`; inner induction `Cap (a ∪ b)
  (qⁿ (q |a| + |b|))` for `a ⊆ s`, `b ⊆ grow s`, without disjointness, independence, coupling or any
  infinite trajectory.
* **Goal C.** `gap_le_of_nonneg`: `|Φ f - Ψ f| ≤ C |s| q^r` for `0 ≤ f ≤ C`; `gap_le_ind`: factor `1` for
  indicators; `gap_le_of_abs`: `2 C |s| q^r` for `|f| ≤ C`; `gap_le_of_nonneg_q₀` with `q₀^r`;
  `gap_eq_zero_beta_zero`: at `β = 0`, one active layer suffices for equality. `q⁰ = 1` even at `β = 0`.

## What is and is not claimed

The bound is uniform in the pair of functionals and depends on the active region only through `r`. Nothing is
claimed about optimality of the rate `q^r`, nor about anything outside the regime.
-/

import LatticeGauge.WilsonCommonShare

/-! ## Block C: the memory of the boundary, by layers

Two functionals `Φ Ψ` that agree on the **rule** of replacement on an active
region `A` (Wilson resampling of `i`, or the deterministic freezing of `i` to a
common value) are compared on local tests.  `Cap Φ Ψ t b` is the uniform bound
`|Φ f − Ψ f| ≤ b C` for all `0 ≤ f ≤ C` local in `t`.  The single-link step
`Cap t u → Cap (t ∪ N i) v → Cap (insert i t) (α u + δ v)` is paid with Block A,
and a double induction gives `Cap s (q^r |s|)` as soon as `inside r s ⊆ A`.
No independence, no coupling, no infinite trajectories.
-/

namespace LatticeGauge.LocalLimit.Ext.W66.S67

open MeasureTheory Finset

/-! ## Combinatorics of layers -/

/-- `s` together with all neighbours of its links. -/
def grow (s : Finset ZLink) : Finset ZLink := s ∪ s.biUnion N

/-- The active region needed for `r` passes: `I₀ = ∅`, `I_{n+1} s = s ∪ I_n (grow s)`. -/
def inside : ℕ → Finset ZLink → Finset ZLink
  | 0, _ => ∅
  | n + 1, s => s ∪ inside n (grow s)

/-- The halo `H_n s = grow^n s`. -/
def halo : ℕ → Finset ZLink → Finset ZLink
  | 0, s => s
  | n + 1, s => halo n (grow s)

theorem subset_grow (s : Finset ZLink) : s ⊆ grow s := subset_union_left

theorem N_subset_grow {i : ZLink} {s : Finset ZLink} (hi : i ∈ s) : N i ⊆ grow s :=
  fun _k hk => mem_union_right _ (mem_biUnion.mpr ⟨i, hi, hk⟩)

theorem grow_mono {s t : Finset ZLink} (h : s ⊆ t) : grow s ⊆ grow t := by
  unfold grow
  apply union_subset
  · exact fun x hx => mem_union_left _ (h hx)
  · intro k hk
    obtain ⟨i, hi, hik⟩ := mem_biUnion.mp hk
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, h hi, hik⟩)

theorem inside_zero (s : Finset ZLink) : inside 0 s = ∅ := rfl

theorem inside_succ (n : ℕ) (s : Finset ZLink) : inside (n + 1) s = s ∪ inside n (grow s) := rfl

theorem inside_one (s : Finset ZLink) : inside 1 s = s := by
  rw [inside_succ, inside_zero, union_empty]

theorem inside_two (s : Finset ZLink) : inside 2 s = grow s := by
  rw [inside_succ, inside_one]; exact union_eq_right.mpr (subset_grow s)

theorem inside_mono (n : ℕ) {s t : Finset ZLink} (h : s ⊆ t) : inside n s ⊆ inside n t := by
  induction n generalizing s t with
  | zero => simp [inside_zero]
  | succ n ih => rw [inside_succ, inside_succ]; exact union_subset_union h (ih (grow_mono h))

theorem subset_inside_succ (n : ℕ) (s : Finset ZLink) : s ⊆ inside (n + 1) s := by
  rw [inside_succ]; exact subset_union_left

theorem inside_subset_succ (n : ℕ) (s : Finset ZLink) : inside n s ⊆ inside (n + 1) s := by
  induction n generalizing s with
  | zero => simp [inside_zero]
  | succ n ih => rw [inside_succ, inside_succ (n + 1)]; exact union_subset_union (Subset.refl _) (ih _)

theorem halo_zero (s : Finset ZLink) : halo 0 s = s := rfl

theorem halo_succ (n : ℕ) (s : Finset ZLink) : halo (n + 1) s = halo n (grow s) := rfl

theorem subset_halo (n : ℕ) (s : Finset ZLink) : s ⊆ halo n s := by
  induction n generalizing s with
  | zero => exact Subset.refl _
  | succ n ih => rw [halo_succ]; exact subset_trans (subset_grow s) (ih _)

theorem halo_mono (n : ℕ) {s t : Finset ZLink} (h : s ⊆ t) : halo n s ⊆ halo n t := by
  induction n generalizing s t with
  | zero => exact h
  | succ n ih => rw [halo_succ, halo_succ]; exact ih (grow_mono h)

/-- `I_{r+1} s = H_r s`: `r + 1` passes need the halo of radius `r`. -/
theorem inside_succ_eq_halo (r : ℕ) (s : Finset ZLink) : inside (r + 1) s = halo r s := by
  induction r generalizing s with
  | zero => rw [inside_one]; rfl
  | succ n ih =>
    rw [inside_succ, ih (grow s), halo_succ]
    exact union_eq_right.mpr (subset_trans (subset_grow s) (subset_halo n _))

/-- `H_1 {i} = {i} ∪ N i = star i`. -/
theorem halo_one_singleton (i : ZLink) : halo 1 {i} = star i := by
  rw [halo_succ, halo_zero]
  unfold grow
  rw [singleton_biUnion]
  ext l; simp only [mem_union, mem_singleton, N, mem_erase]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · exact self_mem_star l
    · exact h
  · intro h; by_cases hl : l = i
    · exact Or.inl hl
    · exact Or.inr ⟨hl, h⟩

/-! ## Functionals -/

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-- A normalised positive linear functional on bounded measurable observables. -/
structure Lin (Φ : (Ω G → ℝ) → ℝ) : Prop where
  const : ∀ c : ℝ, Φ (fun _ => c) = c
  nonneg : ∀ {f : Ω G → ℝ} {C : ℝ}, Measurable f → (∀ U, |f U| ≤ C) → (∀ U, 0 ≤ f U) → 0 ≤ Φ f
  add : ∀ {f g : Ω G → ℝ} {C D : ℝ}, Measurable f → (∀ U, |f U| ≤ C) → Measurable g →
    (∀ U, |g U| ≤ D) → Φ (fun U => f U + g U) = Φ f + Φ g
  smul : ∀ (f : Ω G → ℝ) (a : ℝ), Φ (fun U => a * f U) = a * Φ f

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem Lin.add_const {Φ : (Ω G → ℝ) → ℝ} (hΦ : Lin Φ) {f : Ω G → ℝ} {C : ℝ} (mf : Measurable f)
    (hf : ∀ U, |f U| ≤ C) (c : ℝ) : Φ (fun U => f U + c) = Φ f + c := by
  rw [hΦ.add mf hf measurable_const (D := |c|) (fun _ => le_rfl), hΦ.const]

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem Lin.le {Φ : (Ω G → ℝ) → ℝ} (hΦ : Lin Φ) {f : Ω G → ℝ} {C : ℝ} (mf : Measurable f)
    (h0 : ∀ U, 0 ≤ f U) (hC : ∀ U, f U ≤ C) : Φ f ≤ C := by
  have habs : ∀ U, |f U| ≤ C := fun U => by rw [abs_of_nonneg (h0 U)]; exact hC U
  have hC0 : 0 ≤ C := le_trans (h0 (fun _ => 1)) (hC _)
  have h := hΦ.nonneg (f := fun U => (-1) * f U + C) (C := C)
    ((mf.const_mul _).add_const _)
    (fun U => by dsimp only; rw [abs_of_nonneg (by linarith [hC U])]; linarith [h0 U])
    (fun U => by dsimp only; linarith [hC U])
  rw [hΦ.add_const (mf.const_mul _) (C := C)
    (fun U => by rw [abs_mul, abs_neg, abs_one, one_mul]; exact habs U), hΦ.smul] at h
  linarith

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- Integration against a probability measure is such a functional. -/
theorem Lin.of_measure (μ : Measure (Ω G)) [IsProbabilityMeasure μ] :
    Lin (fun f : Ω G → ℝ => ∫ U, f U ∂μ) where
  const c := by simp
  nonneg _ _ h0 := integral_nonneg h0
  add mf hf mg hg := integral_add (integrable_of_bound mf hf) (integrable_of_bound mg hg)
  smul f a := integral_mul_left a f

/-- A functional fixed by the Wilson replacement of every link of `A`. -/
structure Fixed (β : ℝ) (χ : G → ℝ) (Φ : (Ω G → ℝ) → ℝ) (A : Set ZLink) : Prop where
  lin : Lin Φ
  fixed : ∀ i ∈ A, ∀ {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}, IsLocal f s C → (∀ U, 0 ≤ f U) →
    Φ (K μm β χ i f) = Φ f

/-- For each `i ∈ A` and each nonnegative local test, both functionals preserve its value under
Wilson replacement or both do so by freezing `i` to a common value. Both the choice and the value may depend on the test. -/
structure Pair (β : ℝ) (χ : G → ℝ) (Φ Ψ : (Ω G → ℝ) → ℝ) (A : Set ZLink) : Prop where
  Φlin : Lin Φ
  Ψlin : Lin Ψ
  step : ∀ i ∈ A, ∀ {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}, IsLocal f s C → (∀ U, 0 ≤ f U) →
    (Φ (K μm β χ i f) = Φ f ∧ Ψ (K μm β χ i f) = Ψ f) ∨
    ∃ g : G, Φ (fun W => f (Function.update W i g)) = Φ f ∧
      Ψ (fun W => f (Function.update W i g)) = Ψ f

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem Pair.of_fixed {Φ Ψ : (Ω G → ℝ) → ℝ} {A : Set ZLink} (hΦ : Fixed μm β χ Φ A)
    (hΨ : Fixed μm β χ Ψ A) : Pair μm β χ Φ Ψ A where
  Φlin := hΦ.lin
  Ψlin := hΨ.lin
  step i hi _ _ _ hf h0 := Or.inl ⟨hΦ.fixed i hi hf h0, hΨ.fixed i hi hf h0⟩

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem Pair.mono {Φ Ψ : (Ω G → ℝ) → ℝ} {A A' : Set ZLink} (hP : Pair μm β χ Φ Ψ A)
    (h : A' ⊆ A) : Pair μm β χ Φ Ψ A' where
  Φlin := hP.Φlin
  Ψlin := hP.Ψlin
  step i hi _ _ _ hf h0 := hP.step i (h hi) hf h0

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem Fixed.mono {Φ : (Ω G → ℝ) → ℝ} {A A' : Set ZLink} (hΦ : Fixed μm β χ Φ A)
    (h : A' ⊆ A) : Fixed μm β χ Φ A' where
  lin := hΦ.lin
  fixed i hi _ _ _ hf h0 := hΦ.fixed i (h hi) hf h0

/-! ## The uniform bound `Cap` -/

/-- `Cap Φ Ψ t b`: for every `0 ≤ f ≤ C` local in `t`, `|Φ f − Ψ f| ≤ b C`. -/
def Cap (Φ Ψ : (Ω G → ℝ) → ℝ) (t : Finset ZLink) (b : ℝ) : Prop :=
  ∀ (C : ℝ) (f : Ω G → ℝ), IsLocal f t C → (∀ U, 0 ≤ f U) → (∀ U, f U ≤ C) → |Φ f - Ψ f| ≤ b * C

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- `base`: `Cap t |t|`. Empty support: both sides are the same constant. -/
theorem cap_base {Φ Ψ : (Ω G → ℝ) → ℝ} (hΦ : Lin Φ) (hΨ : Lin Ψ) (t : Finset ZLink) :
    Cap Φ Ψ t (t.card : ℝ) := by
  intro C f hf h0 hC
  by_cases ht : t = ∅
  · subst ht
    have hconst : f = fun _ => f (fun _ => 1) :=
      funext fun U => hf.depends U _ (fun l hl => absurd hl (not_mem_empty l))
    rw [hconst, hΦ.const, hΨ.const, sub_self, abs_zero, card_empty, Nat.cast_zero, zero_mul]
  · have h1 : (1 : ℝ) ≤ t.card := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
    have hC0 : 0 ≤ C := hf.nonneg
    have a1 := hΦ.nonneg hf.measurable hf.bound h0
    have a2 := hΦ.le hf.measurable h0 hC
    have b1 := hΨ.nonneg hf.measurable hf.bound h0
    have b2 := hΨ.le hf.measurable h0 hC
    rw [abs_le]; constructor <;> nlinarith

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- `weaken`: smaller support, larger budget. -/
theorem cap_weaken {Φ Ψ : (Ω G → ℝ) → ℝ} {s t : Finset ZLink} {u v : ℝ} (hst : s ⊆ t)
    (huv : u ≤ v) (h : Cap Φ Ψ t u) : Cap Φ Ψ s v := by
  intro C f hf h0 hC
  exact le_trans (h _ _ (hf.mono hst le_rfl) h0 hC) (mul_le_mul_of_nonneg_right huv hf.nonneg)

/-- **`stepCap` for the real Wilson rule.** If `i` is active, `Cap t u` and `Cap (t ∪ N i) v`
give `Cap (insert i t) (α u + δ v)`.  The split is on **tests**: `K i f = α P i f + R i f`. -/
theorem cap_step (hR : Regime β χ) {Φ Ψ : (Ω G → ℝ) → ℝ} {A : Set ZLink}
    (hP : Pair μm β χ Φ Ψ A) {i : ZLink} (hi : i ∈ A) {t : Finset ZLink} {u v : ℝ}
    (hu : Cap Φ Ψ t u) (hv : Cap Φ Ψ (t ∪ N i) v) :
    Cap Φ Ψ (insert i t) (α β * u + δ β * v) := by
  intro C f hf h0 hC
  have hC0 : 0 ≤ C := hf.nonneg
  rcases hP.step i hi hf h0 with ⟨eΦ, eΨ⟩ | ⟨g, eΦ, eΨ⟩
  · -- Wilson resampling of `i`
    rw [← eΦ, ← eΨ]
    have hK : K μm β χ i f = fun U => α β * P μm (one i) f U + R μm β χ i f U :=
      funext (K_eq_αP_add_R μm i f)
    have hPl : IsLocal (P μm (one i) f) t C := isLocal_P_of_subset_insert μm i hf (Subset.refl _)
    have hRl : IsLocal (R μm β χ i f) (t ∪ N i) (δ β * C) :=
      isLocal_R_of_subset_insert μm hR i hf (Subset.refl _)
    have hP0 : ∀ U, 0 ≤ P μm (one i) f U := P_nonneg μm (one i) h0
    have hPC : ∀ U, P μm (one i) f U ≤ C := fun U => (abs_le.mp (hPl.bound U)).2
    have hR0 : ∀ U, 0 ≤ R μm β χ i f U := R_nonneg μm hR i hf.measurable h0 hC
    have hRC : ∀ U, R μm β χ i f U ≤ δ β * C := R_le μm hR i hf.measurable h0 hC
    have hαP := hPl.smul (α β)
    have e1 : Φ (K μm β χ i f) = α β * Φ (P μm (one i) f) + Φ (R μm β χ i f) := by
      rw [hK, hP.Φlin.add hαP.measurable hαP.bound hRl.measurable hRl.bound, hP.Φlin.smul]
    have e2 : Ψ (K μm β χ i f) = α β * Ψ (P μm (one i) f) + Ψ (R μm β χ i f) := by
      rw [hK, hP.Ψlin.add hαP.measurable hαP.bound hRl.measurable hRl.bound, hP.Ψlin.smul]
    rw [e1, e2]
    have d1 := hu _ _ hPl hP0 hPC
    have d2 := hv _ _ hRl hR0 hRC
    calc |α β * Φ (P μm (one i) f) + Φ (R μm β χ i f)
          - (α β * Ψ (P μm (one i) f) + Ψ (R μm β χ i f))|
        = |α β * (Φ (P μm (one i) f) - Ψ (P μm (one i) f))
            + (Φ (R μm β χ i f) - Ψ (R μm β χ i f))| := by congr 1; ring
      _ ≤ |α β * (Φ (P μm (one i) f) - Ψ (P μm (one i) f))|
            + |Φ (R μm β χ i f) - Ψ (R μm β χ i f)| := abs_add _ _
      _ = α β * |Φ (P μm (one i) f) - Ψ (P μm (one i) f)|
            + |Φ (R μm β χ i f) - Ψ (R μm β χ i f)| := by rw [abs_mul, abs_of_pos (α_pos β)]
      _ ≤ α β * (u * C) + v * (δ β * C) :=
          add_le_add (mul_le_mul_of_nonneg_left d1 (α_pos β).le) d2
      _ = (α β * u + δ β * v) * C := by ring
  · -- `i` frozen to the common value `g`
    set g' : Ω G → ℝ := fun W => f (Function.update W i g) with hg'
    rw [← eΦ, ← eΨ]
    have hgl : IsLocal g' t C := by
      refine ⟨hf.measurable.comp measurable_update_left, hC0, fun W => hf.bound _, ?_⟩
      intro W W' h
      apply hf.depends
      intro l hl
      by_cases hli : l = i
      · rw [hli, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hli, Function.update_of_ne hli]
        exact h l ((mem_insert.mp hl).resolve_left hli)
    have hg0 : ∀ W, 0 ≤ g' W := fun W => h0 _
    have hgC : ∀ W, g' W ≤ C := fun W => hC _
    have d1 := hu _ _ hgl hg0 hgC
    have d2 := hv _ _ (hgl.mono subset_union_left le_rfl) hg0 hgC
    have hsum : |Φ g' - Ψ g'| = α β * |Φ g' - Ψ g'| + δ β * |Φ g' - Ψ g'| := by
      rw [← add_mul, α_add_δ, one_mul]
    rw [hsum]
    calc α β * |Φ g' - Ψ g'| + δ β * |Φ g' - Ψ g'|
        ≤ α β * (u * C) + δ β * (v * C) :=
          add_le_add (mul_le_mul_of_nonneg_left d1 (α_pos β).le)
            (mul_le_mul_of_nonneg_left d2 (δ_nonneg hR.hβ))
      _ = (α β * u + δ β * v) * C := by ring

/-- The same step written with `1 − δ`. -/
theorem cap_step' (hR : Regime β χ) {Φ Ψ : (Ω G → ℝ) → ℝ} {A : Set ZLink}
    (hP : Pair μm β χ Φ Ψ A) {i : ZLink} (hi : i ∈ A) (t : Finset ZLink) (u v : ℝ)
    (hu : Cap Φ Ψ t u) (hv : Cap Φ Ψ (t ∪ N i) v) :
    Cap Φ Ψ (insert i t) ((1 - δ β) * u + δ β * v) := by
  have h := cap_step μm hR hP hi hu hv
  have : α β = 1 - δ β := by unfold δ; ring
  rwa [this] at h

/-! ## The double induction (adapted from the coordination prototype `C2_Camadas`) -/

theorem budget (a b q δ z : ℝ) (hq : 18 * δ ≤ q) (hz : 0 ≤ z) :
    (1 - δ) * (z * (q * a + b)) + δ * (z * (q * a + (b + 18))) ≤ z * (q * (a + 1) + b) := by
  calc
    _ = z * (q * a + b) + z * (18 * δ) := by ring
    _ ≤ z * (q * a + b) + z * q := add_le_add le_rfl (mul_le_mul_of_nonneg_left hq hz)
    _ = _ := by ring

/-- **The layered estimate.** If `inside r s ⊆ A` then `Cap Φ Ψ s (q^r |s|)`.
Inner induction: `Cap (a ∪ b) (qⁿ (q |a| + |b|))` for `a ⊆ s`, `b ⊆ grow s`; no disjointness. -/
theorem cap_layers (hR : Regime β χ) {Φ Ψ : (Ω G → ℝ) → ℝ} {A : Set ZLink}
    (hP : Pair μm β χ Φ Ψ A) (r : ℕ) (s : Finset ZLink) (ok : ∀ i ∈ inside r s, i ∈ A) :
    Cap Φ Ψ s (q β ^ r * (s.card : ℝ)) := by
  have hδ : 0 ≤ δ β := δ_nonneg hR.hβ
  have hq : 18 * δ β ≤ q β := le_of_eq rfl
  have hq0 : 0 ≤ q β := q_nonneg hR.hβ
  induction r generalizing s with
  | zero =>
    have h := cap_base hP.Φlin hP.Ψlin s
    rwa [pow_zero, one_mul]
  | succ n ih =>
    have hs : ∀ i ∈ s, i ∈ A := fun i hi =>
      ok i (by rw [inside_succ]; exact mem_union_left _ hi)
    have hg : ∀ i ∈ inside n (grow s), i ∈ A := fun i hi =>
      ok i (by rw [inside_succ]; exact mem_union_right _ hi)
    have hz : 0 ≤ q β ^ n := pow_nonneg hq0 n
    have sweep : ∀ a : Finset ZLink, a ⊆ s → ∀ b : Finset ZLink, b ⊆ grow s →
        Cap Φ Ψ (a ∪ b) (q β ^ n * (q β * (a.card : ℝ) + b.card)) := by
      intro a
      induction a using Finset.induction_on with
      | empty =>
        intro _ b hb
        have sub : inside n b ⊆ inside n (grow s) := inside_mono n hb
        have h := ih b (fun i hi => hg i (sub hi))
        rwa [empty_union, card_empty, Nat.cast_zero, mul_zero, zero_add]
      | @insert i a hi recA =>
        intro hia b hb
        have his := hia (mem_insert_self i a)
        have ha : a ⊆ s := fun x hx => hia (mem_insert_of_mem hx)
        have hbig : b ∪ N i ⊆ grow s := union_subset hb (N_subset_grow his)
        have hcard : ((b ∪ N i).card : ℝ) ≤ (b.card : ℝ) + 18 := by
          exact_mod_cast le_trans (card_union_le b (N i)) (Nat.add_le_add_left (card_N_le i) b.card)
        have second : Cap Φ Ψ ((a ∪ b) ∪ N i)
            (q β ^ n * (q β * (a.card : ℝ) + (b.card + 18 : ℝ))) := by
          rw [union_assoc]
          exact cap_weaken (Subset.refl _)
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcard) hz) (recA ha _ hbig)
        have step := cap_step' μm hR hP (hs i his) (a ∪ b) _ _ (recA ha b hb) second
        have he : insert i a ∪ b = insert i (a ∪ b) := by
          ext k; simp only [mem_union, mem_insert, or_assoc]
        rw [he, card_insert_of_not_mem hi, Nat.cast_add, Nat.cast_one]
        exact cap_weaken (Subset.refl _) (budget _ _ _ _ _ hq hz) step
    have finished := sweep s (Subset.refl _) ∅ (empty_subset _)
    rw [union_empty, card_empty, Nat.cast_zero, add_zero] at finished
    have e : q β ^ n * (q β * (s.card : ℝ)) = q β ^ (n + 1) * (s.card : ℝ) := by ring
    rwa [e] at finished

/-! ## Goal C, in its three forms -/

/-- **Goal C (nonnegative tests).** `inside r s ⊆ A`, `0 ≤ f ≤ C` local in `s`:
`|Φ f − Ψ f| ≤ C |s| q^r`. -/
theorem gap_le_of_nonneg (hR : Regime β χ) {Φ Ψ : (Ω G → ℝ) → ℝ} {A : Set ZLink}
    (hP : Pair μm β χ Φ Ψ A) {r : ℕ} {s : Finset ZLink} (ok : ∀ i ∈ inside r s, i ∈ A)
    {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) (h0 : ∀ U, 0 ≤ f U) (hC : ∀ U, f U ≤ C) :
    |Φ f - Ψ f| ≤ C * s.card * q β ^ r := by
  have h := cap_layers μm hR hP r s ok _ _ hf h0 hC
  calc |Φ f - Ψ f| ≤ q β ^ r * (s.card : ℝ) * C := h
    _ = C * s.card * q β ^ r := by ring

/-- **Goal C (events).** Factor `1`: `|Φ 1_B − Ψ 1_B| ≤ |s| q^r`. -/
theorem gap_le_ind (hR : Regime β χ) {Φ Ψ : (Ω G → ℝ) → ℝ} {A : Set ZLink}
    (hP : Pair μm β χ Φ Ψ A) {r : ℕ} {s : Finset ZLink} (ok : ∀ i ∈ inside r s, i ∈ A)
    {B : Set (Ω G)} (hB : IsLocalEvent B s) :
    |Φ (ind B) - Ψ (ind B)| ≤ s.card * q β ^ r := by
  have h := gap_le_of_nonneg μm hR hP ok (isLocal_ind hB) (ind_nonneg B)
    (fun U => (abs_le.mp (abs_ind_le_one B U)).2)
  rwa [one_mul] at h

/-- **Goal C (signed tests).** `|f| ≤ C`: `|Φ f − Ψ f| ≤ 2 C |s| q^r`, by shifting to `f + C`. -/
theorem gap_le_of_abs (hR : Regime β χ) {Φ Ψ : (Ω G → ℝ) → ℝ} {A : Set ZLink}
    (hP : Pair μm β χ Φ Ψ A) {r : ℕ} {s : Finset ZLink} (ok : ∀ i ∈ inside r s, i ∈ A)
    {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    |Φ f - Ψ f| ≤ 2 * C * s.card * q β ^ r := by
  have hC0 : 0 ≤ C := hf.nonneg
  have hsh : IsLocal (fun U => f U + C) s (2 * C) := by
    have h := hf.add (IsLocal.const C)
    rw [union_empty, abs_of_nonneg hC0] at h
    exact h.mono (Subset.refl _) (by linarith)
  have h := gap_le_of_nonneg μm hR hP ok hsh
    (fun U => by linarith [(abs_le.mp (hf.bound U)).1])
    (fun U => by linarith [(abs_le.mp (hf.bound U)).2])
  rw [hP.Φlin.add_const hf.measurable hf.bound, hP.Ψlin.add_const hf.measurable hf.bound] at h
  calc |Φ f - Ψ f| = |Φ f + C - (Ψ f + C)| := by ring_nf
    _ ≤ 2 * C * s.card * q β ^ r := h

/-- The rational ceiling: `q^r ≤ q₀^r` in the regime. -/
theorem pow_q_le_pow_q₀ {β : ℝ} (hβ : 0 ≤ β) (hs : β ≤ 1 / 40000) (r : ℕ) : q β ^ r ≤ q₀ ^ r :=
  pow_le_pow_left₀ (q_nonneg hβ) (q_le_q₀ hs) r

theorem gap_le_of_nonneg_q₀ (hR : Regime β χ) {Φ Ψ : (Ω G → ℝ) → ℝ} {A : Set ZLink}
    (hP : Pair μm β χ Φ Ψ A) {r : ℕ} {s : Finset ZLink} (ok : ∀ i ∈ inside r s, i ∈ A)
    {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) (h0 : ∀ U, 0 ≤ f U) (hC : ∀ U, f U ≤ C) :
    |Φ f - Ψ f| ≤ C * s.card * q₀ ^ r :=
  le_trans (gap_le_of_nonneg μm hR hP ok hf h0 hC)
    (mul_le_mul_of_nonneg_left (pow_q_le_pow_q₀ hR.hβ hR.hsmall r)
      (mul_nonneg hf.nonneg (Nat.cast_nonneg _)))

/-- At `β = 0` one pass already gives equality (`q 0 = 0`), with no exception for `r = 0`. -/
theorem gap_eq_zero_beta_zero (hR : Regime 0 χ) {Φ Ψ : (Ω G → ℝ) → ℝ} {A : Set ZLink}
    (hP : Pair μm 0 χ Φ Ψ A) {r : ℕ} (hr : 1 ≤ r) {s : Finset ZLink}
    (ok : ∀ i ∈ inside r s, i ∈ A) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) : Φ f = Ψ f := by
  have h := gap_le_of_abs μm hR hP ok hf
  rw [q_zero, zero_pow (by omega), mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

end LatticeGauge.LocalLimit.Ext.W66.S67

/-! ## Axiom certificates -/

#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.grow
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.inside
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.halo
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.subset_grow
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.N_subset_grow
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.grow_mono
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.inside_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.inside_succ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.inside_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.inside_two
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.inside_mono
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.subset_inside_succ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.inside_subset_succ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.halo_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.halo_succ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.subset_halo
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.halo_mono
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.inside_succ_eq_halo
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.halo_one_singleton
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Lin
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Lin.add_const
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Lin.le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Lin.of_measure
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Fixed
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Pair
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Pair.of_fixed
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Pair.mono
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Fixed.mono
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.Cap
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.cap_base
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.cap_weaken
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.cap_step
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.cap_step'
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.budget
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.cap_layers
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.gap_le_of_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.gap_le_ind
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.gap_le_of_abs
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.pow_q_le_pow_q₀
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.gap_le_of_nonneg_q₀
#print axioms LatticeGauge.LocalLimit.Ext.W66.S67.gap_eq_zero_beta_zero
