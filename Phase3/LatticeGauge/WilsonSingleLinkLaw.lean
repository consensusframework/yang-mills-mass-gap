/-
# Stone 66 (III) — The Wilson weights of one link: the finite-volume identity and the single-link law

Scientific architecture: GPT Astra / Can (tape 66-A, feasibility; tape 66-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W66_Core.lean`
(gate 66-A, 2026-12-18). Base: commit eb0a3d86b65997e0971ceb4255003e9e7c29ba49 (Version 65).

## The question

For a measure with the Version 65 local laws, does redrawing one link with the Wilson weight leave every
bounded measurable local observable with the same expectation?

## The statement

For a link `ℓ` of `ℤ⁴` (the family `one ℓ : Unit → ZLink`), `aW = exp (β · Hloc)`, `bW = exp (−β · Hloc)`,
`Z μm β χ ℓ U = P μm (one ℓ) bW U ∈ [exp (−12β), 1]` and
**`K μm β χ ℓ f U = P μm (one ℓ) (bW · f) U / Z μm β χ ℓ U`**.

* `converge` (`Aseq μm β χ f → ∫ f dμ` for local `f`, from `tendsto_Aseq` and `integral_eq_ω` of Stone 65)
  and `transfer` (eventually equal torus averages give equal integrals).
* **`A_aW_mul_eq`** (finite volume): under `Regime β χ`, `2 ≤ L` (for the action increment) and
  `2d + 1 ≤ L` (for the window coincidence), with `ℓ` and the support `s` of `f` in `[−d, d]⁴`,
  `A_L (aW · f) = A_L (aW · P f)`.
* **`integral_aW_mul_eq`**: for every `μ` with `HasLocalLaw μm β χ μ` and every `IsLocal f s C`,
  `∫ aW · f dμ = ∫ aW · P f dμ`.
* **`integral_eq_integral_K`**: `∫ f dμ = ∫ K ℓ f dμ`; `integral_mul_eq_integral_mul_K` with an exterior
  factor `r` not reading `ℓ`; `measure_inter_eq_integral_K` for local events.
* `integral_muInf_eq_integral_K` (`[StandardBorelSpace G]`, the measure `muInf` of Stone 65) and
  `integral_lam_eq_integral_K` (the measure `lam` under an explicit `Code G`).

## What is and is not claimed

The hypotheses are `Regime β χ` (`0 ≤ β ≤ 1/40000`, `χ` measurable, `|χ| ≤ 1`), the group and measurability
instances, a σ-finite probability base `μm`, and `HasLocalLaw`. `K` is the replacement of one link; no
sweep of single-link replacements is used for blocks (Stone 66 (V) replaces a block jointly). No
uniqueness, no gauge statement, no spectral gap, no continuum limit.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import LatticeGauge.WilsonIncidentGeometry
import LatticeGauge.WilsonProductResampling

open MeasureTheory Finset Filter Topology

namespace LatticeGauge.LocalLimit.Ext.W66

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-! ## One link as a family indexed by `Unit` -/

/-- The one-element family `Unit → ZLink` at `ℓ`. -/
def one (ℓ : ZLink) : Unit → ZLink := fun _ => ℓ

theorem one_injective (ℓ : ZLink) : Function.Injective (one ℓ) := fun _ _ _ => Subsingleton.elim _ _

theorem one_def (ℓ : ZLink) : one ℓ = fun _ : Unit => ℓ := rfl

theorem range_one (ℓ : ZLink) : Set.range (one ℓ) = {ℓ} := by
  ext l; simp [one, Set.mem_range, eq_comm]

omit [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- `updF` of a one-element family is `Function.update`. -/
theorem updF_one {X : Type*} [DecidableEq X] (u : X) (V : X → G) (g : Unit → G) :
    updF (fun _ : Unit => u) V g = Function.update V u (g ()) := by
  funext x
  by_cases hx : x = u
  · subst hx
    rw [Function.update_self]
    exact updF_apply_of_injective (fun _ _ _ => Subsingleton.elim _ _) V g ()
  · rw [Function.update_of_ne hx]
    exact updF_apply_of_not_mem V g (by rintro ⟨_, h⟩; exact hx h.symm)

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
omit [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- Integrals against the one-coordinate product law are integrals against `μm`. -/
theorem integral_piLaw_unit (φ : G → ℝ) :
    ∫ g : Unit → G, φ (g ()) ∂(piLaw μm Unit) = ∫ u, φ u ∂μm := by
  unfold piLaw
  have := (measurePreserving_funUnique μm Unit).integral_comp' φ
  have hfu : ∀ g : Unit → G, (MeasurableEquiv.funUnique Unit G) g = g () := fun g => rfl
  simp only [hfu] at this
  exact this

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
omit [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- The base replacement of one link, written against `μm`. -/
theorem P_one (ℓ : ZLink) (f : Ω G → ℝ) (U : Ω G) :
    P μm (one ℓ) f U = ∫ u, f (Function.update U ℓ u) ∂μm := by
  unfold P
  have : ∀ g : Unit → G, f (updF (one ℓ) U g) = f (Function.update U ℓ (g ())) := fun g => by
    rw [one_def, updF_one]
  simp only [this]
  exact integral_piLaw_unit μm fun u => f (Function.update U ℓ u)

/-! ## The Wilson weights of one link -/

/-- `aW = exp (β · Hloc)`. -/
noncomputable def aW (β : ℝ) (χ : G → ℝ) (ℓ : ZLink) (U : Ω G) : ℝ := Real.exp (β * Hloc χ ℓ U)
/-- `bW = exp (−β · Hloc)`. -/
noncomputable def bW (β : ℝ) (χ : G → ℝ) (ℓ : ZLink) (U : Ω G) : ℝ := Real.exp (-β * Hloc χ ℓ U)

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem aW_mul_bW (ℓ : ZLink) (U : Ω G) : aW β χ ℓ U * bW β χ ℓ U = 1 := by
  unfold aW bW; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem aW_pos (ℓ : ZLink) (U : Ω G) : 0 < aW β χ ℓ U := Real.exp_pos _
omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem bW_pos (ℓ : ZLink) (U : Ω G) : 0 < bW β χ ℓ U := Real.exp_pos _

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem aW_le (hR : Regime β χ) (ℓ : ZLink) (U : Ω G) : aW β χ ℓ U ≤ Real.exp (12 * β) := by
  unfold aW; apply Real.exp_le_exp.mpr
  have := Hloc_le_twelve hR.hχabs ℓ U; nlinarith [hR.hβ]

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem bW_le_one (hR : Regime β χ) (ℓ : ZLink) (U : Ω G) : bW β χ ℓ U ≤ 1 := by
  unfold bW; rw [Real.exp_le_one_iff]
  have := Hloc_nonneg hR.hχabs ℓ U; nlinarith [hR.hβ]

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem exp_neg_le_bW (hR : Regime β χ) (ℓ : ZLink) (U : Ω G) : Real.exp (-(12 * β)) ≤ bW β χ ℓ U := by
  unfold bW; apply Real.exp_le_exp.mpr
  have := Hloc_le_twelve hR.hχabs ℓ U; nlinarith [hR.hβ]

theorem measurable_aW (mχ : Measurable χ) (ℓ : ZLink) : Measurable (aW β χ ℓ) :=
  Real.measurable_exp.comp ((measurable_Hloc mχ ℓ).const_mul β)

theorem measurable_bW (mχ : Measurable χ) (ℓ : ZLink) : Measurable (bW β χ ℓ) :=
  Real.measurable_exp.comp ((measurable_Hloc mχ ℓ).const_mul (-β))

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem aW_depends (ℓ : ZLink) {U V : Ω G} (h : ∀ l ∈ star ℓ, U l = V l) : aW β χ ℓ U = aW β χ ℓ V := by
  unfold aW; rw [Hloc_depends χ ℓ h]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem bW_depends (ℓ : ZLink) {U V : Ω G} (h : ∀ l ∈ star ℓ, U l = V l) : bW β χ ℓ U = bW β χ ℓ V := by
  unfold bW; rw [Hloc_depends χ ℓ h]

theorem isLocal_aW (hR : Regime β χ) (ℓ : ZLink) : IsLocal (aW β χ ℓ) (star ℓ) (Real.exp (12 * β)) where
  measurable := measurable_aW hR.mχ ℓ
  nonneg := (Real.exp_pos _).le
  bound U := by rw [abs_of_pos (aW_pos ℓ U)]; exact aW_le hR ℓ U
  depends U V h := aW_depends ℓ h

theorem isLocal_bW (hR : Regime β χ) (ℓ : ZLink) : IsLocal (bW β χ ℓ) (star ℓ) 1 where
  measurable := measurable_bW hR.mχ ℓ
  nonneg := zero_le_one
  bound U := by rw [abs_of_pos (bW_pos ℓ U)]; exact bW_le_one hR ℓ U
  depends U V h := bW_depends ℓ h

/-- The local normalization `Z ℓ = P bW`. -/
noncomputable def Z (β : ℝ) (χ : G → ℝ) (ℓ : ZLink) : Ω G → ℝ := P μm (one ℓ) (bW β χ ℓ)

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem Z_def (ℓ : ZLink) (U : Ω G) : Z μm β χ ℓ U = P μm (one ℓ) (bW β χ ℓ) U := rfl

theorem Z_le_one (hR : Regime β χ) (ℓ : ZLink) (U : Ω G) : Z μm β χ ℓ U ≤ 1 := by
  rw [Z_def]
  have h := P_mono μm (one ℓ) (measurable_bW hR.mχ ℓ) (isLocal_bW hR ℓ).bound measurable_const
    (fun _ => by simp : ∀ _ : Ω G, |(1 : ℝ)| ≤ 1) (fun U => bW_le_one hR ℓ U) U
  rwa [P_const] at h

theorem exp_neg_le_Z (hR : Regime β χ) (ℓ : ZLink) (U : Ω G) : Real.exp (-(12 * β)) ≤ Z μm β χ ℓ U := by
  rw [Z_def]
  have h := P_mono μm (one ℓ) measurable_const
    (fun _ => le_refl _ : ∀ _ : Ω G, |Real.exp (-(12 * β))| ≤ |Real.exp (-(12 * β))|)
    (measurable_bW hR.mχ ℓ) (isLocal_bW hR ℓ).bound (fun U => exp_neg_le_bW hR ℓ U) U
  rwa [P_const] at h

theorem Z_pos (hR : Regime β χ) (ℓ : ZLink) (U : Ω G) : 0 < Z μm β χ ℓ U :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_neg_le_Z μm hR ℓ U)

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem Z_congr_off (ℓ : ZLink) {U V : Ω G} (h : ∀ l, l ≠ ℓ → U l = V l) : Z μm β χ ℓ U = Z μm β χ ℓ V := by
  rw [Z_def, Z_def]
  exact P_congr_off μm (one ℓ) _ fun l hl => h l (by rw [range_one] at hl; simpa using hl)

/-- **The weighted replacement of one link.** `K ℓ f = P (bW · f) / Z ℓ`. -/
noncomputable def K (β : ℝ) (χ : G → ℝ) (ℓ : ZLink) (f : Ω G → ℝ) (U : Ω G) : ℝ :=
  P μm (one ℓ) (fun V => bW β χ ℓ V * f V) U / Z μm β χ ℓ U

theorem measurable_K (mχ : Measurable χ) (ℓ : ZLink) {f : Ω G → ℝ} (mf : Measurable f) :
    Measurable (K μm β χ ℓ f) := by
  unfold K
  simp only [Z_def]
  exact (measurable_P μm (one ℓ) ((measurable_bW mχ ℓ).mul mf)).div (measurable_P μm (one ℓ) (measurable_bW mχ ℓ))

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem K_congr_off (ℓ : ZLink) (f : Ω G → ℝ) {U V : Ω G} (h : ∀ l, l ≠ ℓ → U l = V l) :
    K μm β χ ℓ f U = K μm β χ ℓ f V := by
  unfold K
  rw [Z_congr_off μm ℓ h, P_congr_off μm (one ℓ) _ fun l hl => h l (by rw [range_one] at hl; simpa using hl)]

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- `K ℓ f` does not read `ℓ` (any update of `ℓ` is invisible). -/
theorem K_update (ℓ : ZLink) (f : Ω G → ℝ) (U : Ω G) (u : G) :
    K μm β χ ℓ f (Function.update U ℓ u) = K μm β χ ℓ f U :=
  K_congr_off μm ℓ f fun _l hl => Function.update_of_ne hl u U

/-- `|K ℓ f| ≤ C` when `|f| ≤ C` (the numerator is dominated by `C · Z`). -/
theorem abs_K_le (hR : Regime β χ) (ℓ : ZLink) {f : Ω G → ℝ} {C : ℝ} (mf : Measurable f)
    (hf : ∀ U, |f U| ≤ C) (U : Ω G) : |K μm β χ ℓ f U| ≤ C := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hf U)
  have hZ := Z_pos μm hR ℓ U
  unfold K
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have hb : ∀ V, |bW β χ ℓ V * f V| ≤ C := fun V => by
    rw [abs_mul, abs_of_pos (bW_pos ℓ V)]
    calc bW β χ ℓ V * |f V| ≤ 1 * C := by
          exact mul_le_mul (bW_le_one hR ℓ V) (hf V) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have hmul : Measurable fun V => bW β χ ℓ V * f V := (measurable_bW hR.mχ ℓ).mul mf
  rw [abs_le]
  constructor
  · -- -C * Z ≤ P (bW f): from -(C bW) ≤ bW f and P linear
    have h := P_mono μm (one ℓ) (measurable_const.mul (measurable_bW hR.mχ ℓ))
      (fun V => by
        rw [abs_mul, abs_neg, abs_of_nonneg hC, abs_of_pos (bW_pos ℓ V)]
        calc C * bW β χ ℓ V ≤ C * 1 := mul_le_mul_of_nonneg_left (bW_le_one hR ℓ V) hC
          _ = C := mul_one C : ∀ V : Ω G, |-C * bW β χ ℓ V| ≤ C)
      hmul hb (fun V => by
        have := (abs_le.mp (hf V)).1
        nlinarith [bW_pos (β := β) (χ := χ) ℓ V]) U
    rw [P_smul] at h
    rw [Z_def] at hZ ⊢; linarith
  · have h := P_mono μm (one ℓ) hmul hb (measurable_const.mul (measurable_bW hR.mχ ℓ))
      (fun V => by
        rw [abs_mul, abs_of_nonneg hC, abs_of_pos (bW_pos ℓ V)]
        calc C * bW β χ ℓ V ≤ C * 1 := mul_le_mul_of_nonneg_left (bW_le_one hR ℓ V) hC
          _ = C := mul_one C : ∀ V : Ω G, |C * bW β χ ℓ V| ≤ C)
      (fun V => by
        have := (abs_le.mp (hf V)).2
        nlinarith [bW_pos (β := β) (χ := χ) ℓ V]) U
    rw [P_smul] at h
    rw [Z_def] at hZ ⊢; linarith

theorem isLocal_K (hR : Regime β χ) (ℓ : ZLink) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) :
    IsLocal (K μm β χ ℓ f) ((s ∪ star ℓ).erase ℓ) C where
  measurable := measurable_K μm hR.mχ ℓ hf.measurable
  nonneg := hf.nonneg
  bound := abs_K_le μm hR ℓ hf.measurable hf.bound
  depends U V h := by
    unfold K
    simp only [Z_def]
    have hdep : DependsOnlyOnZ (fun V => bW β χ ℓ V * f V) (s ∪ star ℓ) := by
      intro U V hUV
      simp only
      rw [bW_depends ℓ fun l hl => hUV l (mem_union_right _ hl), hf.depends U V fun l hl => hUV l (mem_union_left _ hl)]
    have h1 := P_depends μm (one ℓ) hdep U V (fun l hl => by
      rw [mem_filter, range_one] at hl
      exact h l (mem_erase.mpr ⟨by simpa using hl.2, hl.1⟩))
    have h2 := P_depends μm (one ℓ) (isLocal_bW hR ℓ).depends U V (fun l hl => by
      rw [mem_filter, range_one] at hl
      exact h l (mem_erase.mpr ⟨by simpa using hl.2, mem_union_right _ hl.1⟩))
    rw [h1, h2]

theorem K_one (hR : Regime β χ) (ℓ : ZLink) (U : Ω G) : K μm β χ ℓ (fun _ => 1) U = 1 := by
  unfold K
  simp only [mul_one]
  exact div_self (Z_pos μm hR ℓ U).ne'

theorem K_nonneg (hR : Regime β χ) (ℓ : ZLink) {f : Ω G → ℝ} (hf : ∀ U, 0 ≤ f U) (U : Ω G) :
    0 ≤ K μm β χ ℓ f U := by
  unfold K
  exact div_nonneg (P_nonneg μm (one ℓ) (fun V => mul_nonneg (bW_pos ℓ V).le (hf V)) U) (Z_pos μm hR ℓ U).le

omit [MeasurableMul₂ G] [MeasurableInv G] in
omit [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- Exterior factors pull out of `K`. -/
theorem K_mul_left (ℓ : ZLink) {r : Ω G → ℝ} (hr : ∀ U u, r (Function.update U ℓ u) = r U) (f : Ω G → ℝ)
    (U : Ω G) : K μm β χ ℓ (fun V => r V * f V) U = r U * K μm β χ ℓ f U := by
  unfold K
  rw [← mul_div_assoc]
  congr 1
  have hr' : ∀ U (g : Unit → G), r (updF (one ℓ) U g) = r U := fun U g => by
    rw [one_def, updF_one]; exact hr U (g ())
  have := P_mul_left μm (one ℓ) hr' (fun V => bW β χ ℓ V * f V) U
  rw [← this]
  congr 1; funext V; ring

/-! ## C at finite volume -/

section FiniteVolume
variable {L : ℕ} [NeZero L]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- The Gibbs weight after a single-link update, times the incident factor, is unchanged:
`aW (per V') · w(V') = aW (per V) · w(V)`, `V' = V[qℓ ← u]`, for `L ≥ 2` (Target A of Stone 66 (I)). -/
theorem aW_gibbsWeight_update (hL : 2 ≤ L) (ℓ : ZLink) (V : Config L G) (u : G) :
    aW β χ ℓ (per L (Function.update V (qLink L ℓ) u)) * gibbsWeight β χ (Function.update V (qLink L ℓ) u)
      = aW β χ ℓ (per L V) * gibbsWeight β χ V := by
  unfold aW gibbsWeight
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have := wilsonAction_update_sub hL χ ℓ V u
  linear_combination (-β) * this

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- The inner integrand after resampling the torus link: the weights are unchanged and the test
    reads the lattice update (window coincidence). -/
theorem inner_update (hL2 : 2 ≤ L) {d : ℕ} (hL : 2 * d + 1 ≤ L) (ℓ : ZLink) (hℓ : InBoxZ d ℓ)
    {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) (hs : ∀ l ∈ s, InBoxZ d l)
    (V : Config L G) (g : Unit → G) :
    pull L (fun U => aW β χ ℓ U * f U) (updF (fun _ : Unit => qLink L ℓ) V g)
        * gibbsWeight β χ (updF (fun _ : Unit => qLink L ℓ) V g)
      = aW β χ ℓ (per L V) * gibbsWeight β χ V * f (updF (one ℓ) (per L V) g) := by
  rw [updF_one]
  unfold pull
  have h1 := aW_gibbsWeight_update (β := β) (χ := χ) hL2 ℓ V (g ())
  have h2 : f (per L (Function.update V (qLink L ℓ) (g ()))) = f (updF (one ℓ) (per L V) g) := by
    rw [one_def, updF_one]
    apply hf.depends
    intro l hl
    have := per_updF_eq (G := G) hL (one_injective ℓ) (fun _ => hℓ) V g (hs l hl)
    have hc : (qLink L ∘ one ℓ) = fun _ : Unit => qLink L ℓ := rfl
    rw [hc, one_def, updF_one, updF_one] at this
    exact this
  rw [← h2, ← h1]
  ring

/-- **Target C at finite volume.** For `L ≥ 2` and `L ≥ 2d + 1` with `s ∪ {ℓ}` in the box
    `[−d, d]⁴`: `A_L (aW · f) = A_L (aW · P f)`. -/
theorem A_aW_mul_eq (hR : Regime β χ) (hL2 : 2 ≤ L) {d : ℕ} (hL : 2 * d + 1 ≤ L) (ℓ : ZLink)
    (hℓ : InBoxZ d ℓ) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C)
    (hs : ∀ l ∈ s, InBoxZ d l) :
    A μm L β χ (fun U => aW β χ ℓ U * f U) = A μm L β χ (fun U => aW β χ ℓ U * P μm (one ℓ) f U) := by
  unfold A gibbsExpectation
  congr 1
  have he_inj : Function.Injective (fun _ : Unit => qLink L ℓ) := fun _ _ _ => Subsingleton.elim _ _
  have hmΦ : Measurable fun V : Config L G => pull L (fun U => aW β χ ℓ U * f U) V * gibbsWeight β χ V :=
    (measurable_pull ((measurable_aW hR.mχ ℓ).mul hf.measurable)).mul (measurable_gibbsWeight hR.mχ β)
  have hbΦ : ∀ V : Config L G, |pull L (fun U => aW β χ ℓ U * f U) V * gibbsWeight β χ V|
      ≤ Real.exp (12 * β) * C := fun V => by
    unfold pull
    rw [abs_mul, abs_mul, abs_of_pos (gibbsWeight_pos _ _ _), abs_of_pos (aW_pos (β := β) (χ := χ) ℓ _)]
    calc aW β χ ℓ (per L V) * |f (per L V)| * gibbsWeight β χ V
        ≤ Real.exp (12 * β) * C * 1 := by
          apply mul_le_mul _ (gibbsWeight_le_one hR.hβ (chi_le_one hR.hχabs) V) (gibbsWeight_pos _ _ _).le
            (mul_nonneg (Real.exp_pos _).le hf.nonneg)
          exact mul_le_mul (aW_le hR ℓ _) (hf.bound _) (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (12 * β) * C := mul_one _
  unfold configMeasure
  rw [integral_updF (X := Link L) μm he_inj hmΦ hbΦ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only [inner_update hL2 hL ℓ hℓ hf hs V]
  rw [integral_mul_left]
  unfold pull
  rw [show (∫ g : Unit → G, f (updF (one ℓ) (per L V) g) ∂(piLaw μm Unit)) = P μm (one ℓ) f (per L V) from rfl]
  ring

end FiniteVolume

/-! ## Passage to the limit (the coordination's bridges `converge`, `transfer`) -/

/-- Convergence of the means to the integral against any solution of the local laws. -/
theorem converge (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) :
    Tendsto (Aseq μm β χ f) atTop (𝓝 (∫ U, f U ∂μ)) := by
  obtain ⟨d, hd⟩ := exists_box s
  rw [integral_eq_ω μm hR hμ hf]
  exact tendsto_Aseq μm hR.hβ hR.mχ hR.hχabs hR.hsmall hf hd

/-- Eventually equal means have equal integrals. -/
theorem transfer (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {f g : Ω G → ℝ} {s t : Finset ZLink} {C D : ℝ} (hf : IsLocal f s C) (hg : IsLocal g t D)
    (h : Aseq μm β χ f =ᶠ[atTop] Aseq μm β χ g) :
    (∫ U, f U ∂μ) = ∫ U, g U ∂μ :=
  tendsto_nhds_unique ((converge μm hR hμ hf).congr' h) (converge μm hR hμ hg)

/-- **Target C.** `∫ aW · f dμ = ∫ aW · P f dμ` for every solution `μ` of the local laws. -/
theorem integral_aW_mul_eq (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ) (ℓ : ZLink)
    {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) :
    ∫ U, aW β χ ℓ U * f U ∂μ = ∫ U, aW β χ ℓ U * P μm (one ℓ) f U ∂μ := by
  obtain ⟨d, hd⟩ := exists_box (insert ℓ s)
  have hℓ : InBoxZ d ℓ := hd ℓ (mem_insert_self _ _)
  have hs : ∀ l ∈ s, InBoxZ d l := fun l hl => hd l (mem_insert_of_mem hl)
  have hfa : IsLocal (fun U => aW β χ ℓ U * f U) (star ℓ ∪ s) (Real.exp (12 * β) * C) :=
    (isLocal_aW hR ℓ).mul hf
  have hga : IsLocal (fun U => aW β χ ℓ U * P μm (one ℓ) f U)
      (star ℓ ∪ s.filter fun l => l ∉ Set.range (one ℓ)) (Real.exp (12 * β) * C) :=
    (isLocal_aW hR ℓ).mul (isLocal_P μm (one ℓ) hf)
  refine transfer μm hR hμ hfa hga ?_
  rw [EventuallyEq, eventually_atTop]
  refine ⟨2 * d + 1, fun n hn => ?_⟩
  unfold Aseq
  have hL2 : 2 ≤ n + 1 := by omega
  have hL : 2 * d + 1 ≤ n + 1 := by omega
  exact A_aW_mul_eq μm hR hL2 hL ℓ hℓ hf hs

/-- **Target D.** `∫ f dμ = ∫ K ℓ f dμ`. -/
theorem integral_eq_integral_K (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ) (ℓ : ZLink)
    {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) :
    ∫ U, f U ∂μ = ∫ U, K μm β χ ℓ f U ∂μ := by
  -- C applied to bW · f
  have hbf : IsLocal (fun U => bW β χ ℓ U * f U) (star ℓ ∪ s) (1 * C) := (isLocal_bW hR ℓ).mul hf
  have h1 := integral_aW_mul_eq μm hR hμ ℓ hbf
  -- C applied to bW · K f
  have hK : IsLocal (K μm β χ ℓ f) ((s ∪ star ℓ).erase ℓ) C := isLocal_K μm hR ℓ hf
  have hbK : IsLocal (fun U => bW β χ ℓ U * K μm β χ ℓ f U) (star ℓ ∪ (s ∪ star ℓ).erase ℓ) (1 * C) :=
    (isLocal_bW hR ℓ).mul hK
  have h2 := integral_aW_mul_eq μm hR hμ ℓ hbK
  -- simplify both left-hand sides with aW · bW = 1
  have e1 : (fun U => aW β χ ℓ U * (bW β χ ℓ U * f U)) = f := by
    funext U; rw [← mul_assoc, aW_mul_bW, one_mul]
  have e2 : (fun U => aW β χ ℓ U * (bW β χ ℓ U * K μm β χ ℓ f U)) = K μm β χ ℓ f := by
    funext U; rw [← mul_assoc, aW_mul_bW, one_mul]
  -- the right-hand sides agree: P (bW · K f) = Z · K f = P (bW · f)
  have e3 : ∀ U, P μm (one ℓ) (fun V => bW β χ ℓ V * K μm β χ ℓ f V) U = P μm (one ℓ) (fun V => bW β χ ℓ V * f V) U := by
    intro U
    have hr : ∀ U (g : Unit → G), K μm β χ ℓ f (updF (one ℓ) U g) = K μm β χ ℓ f U := fun U g => by
      rw [one_def, updF_one]; exact K_update μm ℓ f U (g ())
    have := P_mul_left μm (one ℓ) (r := K μm β χ ℓ f) hr (bW β χ ℓ) U
    have hmul : (fun V => bW β χ ℓ V * K μm β χ ℓ f V) = fun V => K μm β χ ℓ f V * bW β χ ℓ V := by
      funext V; ring
    rw [hmul, this]
    unfold K
    rw [← Z_def]
    exact div_mul_cancel₀ _ (Z_pos μm hR ℓ U).ne'
  simp only [e1] at h1
  simp only [e2] at h2
  rw [h1, h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [e3]

/-- **D with an exterior factor.** For `r` local and not reading `ℓ`: `∫ r · f dμ = ∫ r · K ℓ f dμ`. -/
theorem integral_mul_eq_integral_mul_K (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (ℓ : ZLink) {r : Ω G → ℝ} {t : Finset ZLink} {D : ℝ} (hr : IsLocal r t D) (hℓt : ℓ ∉ t)
    {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) :
    ∫ U, r U * f U ∂μ = ∫ U, r U * K μm β χ ℓ f U ∂μ := by
  have hr' : ∀ U u, r (Function.update U ℓ u) = r U := fun U u =>
    hr.depends _ _ fun l hl => Function.update_of_ne (fun h : l = ℓ => hℓt (h ▸ hl)) u U
  have := integral_eq_integral_K μm hR hμ ℓ (hr.mul hf)
  rw [this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  exact K_mul_left μm ℓ hr' f U

/-- **Events.** For local events `A` and an exterior local event `B` (not reading `ℓ`):
`(μ (A ∩ B)).toReal = ∫ U, ind B U * K μm β χ ℓ (ind A) U ∂μ`. -/
theorem measure_inter_eq_integral_K (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (ℓ : ZLink) {A B : Set (Ω G)} {s t : Finset ZLink} (hA : IsLocalEvent A s) (hB : IsLocalEvent B t)
    (hℓt : ℓ ∉ t) :
    (μ (A ∩ B)).toReal = ∫ U, ind B U * K μm β χ ℓ (ind A) U ∂μ := by
  haveI : IsProbabilityMeasure μ := hμ.isProbabilityMeasure μm hR
  rw [← integral_ind (hA.measurable.inter hB.measurable)]
  have h := integral_mul_eq_integral_mul_K μm hR hμ ℓ (isLocal_ind hB) hℓt (isLocal_ind hA)
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show ind (A ∩ B) U = ind B U * ind A U
  unfold ind
  by_cases hUA : U ∈ A <;> by_cases hUB : U ∈ B <;> simp [Set.indicator, hUA, hUB]

/-! ## Specializations -/

/-- D for the Version 65 measure `muInf` (standard Borel group). -/
theorem integral_muInf_eq_integral_K [StandardBorelSpace G] (hR : Regime β χ) (ℓ : ZLink)
    {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) :
    ∫ U, f U ∂(muInf μm hR) = ∫ U, K μm β χ ℓ f U ∂(muInf μm hR) :=
  integral_eq_integral_K μm hR (hasLocalLaw_muInf μm hR) ℓ hf

/-- D for the Carathéodory measure `lam` under an explicit code. -/
theorem integral_lam_eq_integral_K (hR : Regime β χ) (c : Code G) (ℓ : ZLink)
    {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) :
    ∫ U, f U ∂(lam μm hR) = ∫ U, K μm β χ ℓ f U ∂(lam μm hR) :=
  integral_eq_integral_K μm hR (hasLocalLaw_lam_of_code μm hR c) ℓ hf

end LatticeGauge.LocalLimit.Ext.W66

#print axioms LatticeGauge.LocalLimit.Ext.W66.one
#print axioms LatticeGauge.LocalLimit.Ext.W66.one_injective
#print axioms LatticeGauge.LocalLimit.Ext.W66.one_def
#print axioms LatticeGauge.LocalLimit.Ext.W66.range_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.updF_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.integral_piLaw_unit
#print axioms LatticeGauge.LocalLimit.Ext.W66.P_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.aW
#print axioms LatticeGauge.LocalLimit.Ext.W66.bW
#print axioms LatticeGauge.LocalLimit.Ext.W66.aW_mul_bW
#print axioms LatticeGauge.LocalLimit.Ext.W66.aW_pos
#print axioms LatticeGauge.LocalLimit.Ext.W66.bW_pos
#print axioms LatticeGauge.LocalLimit.Ext.W66.aW_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.bW_le_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.exp_neg_le_bW
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_aW
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_bW
#print axioms LatticeGauge.LocalLimit.Ext.W66.aW_depends
#print axioms LatticeGauge.LocalLimit.Ext.W66.bW_depends
#print axioms LatticeGauge.LocalLimit.Ext.W66.isLocal_aW
#print axioms LatticeGauge.LocalLimit.Ext.W66.isLocal_bW
#print axioms LatticeGauge.LocalLimit.Ext.W66.Z
#print axioms LatticeGauge.LocalLimit.Ext.W66.Z_def
#print axioms LatticeGauge.LocalLimit.Ext.W66.Z_le_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.exp_neg_le_Z
#print axioms LatticeGauge.LocalLimit.Ext.W66.Z_pos
#print axioms LatticeGauge.LocalLimit.Ext.W66.Z_congr_off
#print axioms LatticeGauge.LocalLimit.Ext.W66.K
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_K
#print axioms LatticeGauge.LocalLimit.Ext.W66.K_congr_off
#print axioms LatticeGauge.LocalLimit.Ext.W66.K_update
#print axioms LatticeGauge.LocalLimit.Ext.W66.abs_K_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.isLocal_K
#print axioms LatticeGauge.LocalLimit.Ext.W66.K_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.K_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.K_mul_left
#print axioms LatticeGauge.LocalLimit.Ext.W66.aW_gibbsWeight_update
#print axioms LatticeGauge.LocalLimit.Ext.W66.inner_update
#print axioms LatticeGauge.LocalLimit.Ext.W66.A_aW_mul_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.converge
#print axioms LatticeGauge.LocalLimit.Ext.W66.transfer
#print axioms LatticeGauge.LocalLimit.Ext.W66.integral_aW_mul_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.integral_eq_integral_K
#print axioms LatticeGauge.LocalLimit.Ext.W66.integral_mul_eq_integral_mul_K
#print axioms LatticeGauge.LocalLimit.Ext.W66.measure_inter_eq_integral_K
#print axioms LatticeGauge.LocalLimit.Ext.W66.integral_muInf_eq_integral_K
#print axioms LatticeGauge.LocalLimit.Ext.W66.integral_lam_eq_integral_K
