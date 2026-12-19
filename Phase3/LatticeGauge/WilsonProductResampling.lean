/-
# Stone 66 (II) — Replacing a finite family of links by independent draws from the base law

Scientific architecture: GPT Astra / Can (tape 66-A, feasibility; tape 66-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W66_Resample.lean`
(gate 66-A, 2026-12-18). Base: commit eb0a3d86b65997e0971ceb4255003e9e7c29ba49 (Version 65).

## The question

If the links in the range of an injective family `e : ι → X` (`X` finite) are redrawn from the base law
`μm`, is the product measure preserved, and what is the corresponding operator on the infinite lattice?

## The statement

* `updF e U g`: the configuration with the coordinates in the range of `e` replaced by `g : ι → G`
  (coordinates outside the range kept); measurable in each argument and jointly.
* `piLaw μm ι := Measure.pi (fun _ : ι => μm)`, a probability measure.
* **`measurePreserving_updF`**, **`integral_updF`**: for injective `e`, `(V, g) ↦ updF e V g` carries
  `Measure.pi (fun _ : X => μm) ⊗ piLaw μm ι` to `Measure.pi (fun _ : X => μm)`; hence
  `∫ Φ dρ = ∫ V, ∫ g, Φ (updF e V g) dπ dρ` for bounded measurable `Φ`.
* `P μm e f U := ∫ g, f (updF e U g) ∂piLaw μm ι` on `Ω G`: measurable, `|P f| ≤ C` when `|f| ≤ C`, linear,
  monotone, preserves constants, pulls out factors not reading the replaced links (`P_mul_left`), and is
  local on `s.filter (· ∉ range e)` when `f` is local on `s` (`isLocal_P`; a sufficient support, not minimal).
* **`per_updF_eq`** (window coincidence): for `2d + 1 ≤ L`, injective `e` with values in the box
  `[−d, d]⁴`, and `l` in the box, `per L (updF (qLink L ∘ e) V g) l = updF e (per L V) g l`.

## What is and is not claimed

`P` is the replacement by the base law only; no Wilson weight enters here. The window coincidence is
inside the box and needs `2d + 1 ≤ L`; outside the box the periodization is not injective
(`per L` of a torus update differs from the lattice update at translated copies).

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import LatticeGauge.LocalIntegralRepresentation
import LatticeGauge.LocalGeometry

open MeasureTheory Finset
open scoped Classical

namespace LatticeGauge.LocalLimit.Ext.W66

section Upd
variable {X : Type*} {G : Type*} {ι : Type*}

/-- Replace the coordinates in the range of `e` by `g`; keep the others. -/
noncomputable def updF (e : ι → X) (U : X → G) (g : ι → G) : X → G :=
  fun x => if h : ∃ i, e i = x then g (Classical.choose h) else U x

theorem updF_apply_of_injective {e : ι → X} (he : Function.Injective e) (U : X → G) (g : ι → G)
    (i : ι) : updF e U g (e i) = g i := by
  unfold updF
  have h : ∃ i', e i' = e i := ⟨i, rfl⟩
  rw [dif_pos h]
  exact congrArg g (he (Classical.choose_spec h))

theorem updF_apply_of_not_mem {e : ι → X} (U : X → G) (g : ι → G) {x : X}
    (hx : x ∉ Set.range e) : updF e U g x = U x := by
  unfold updF
  rw [dif_neg]
  rintro ⟨i, hi⟩
  exact hx ⟨i, hi⟩

/-- The replaced configuration agrees with `U` off the range. -/
theorem updF_eq_of_not_mem {e : ι → X} (U : X → G) (g : ι → G) {x : X}
    (hx : ∀ i, e i ≠ x) : updF e U g x = U x :=
  updF_apply_of_not_mem U g (fun ⟨i, hi⟩ => hx i hi)

/-- `updF` does not read the old values on the range. -/
theorem updF_congr_off {e : ι → X} {U V : X → G} (g : ι → G)
    (h : ∀ x, x ∉ Set.range e → U x = V x) : updF e U g = updF e V g := by
  funext x
  by_cases hx : x ∈ Set.range e
  · unfold updF
    have h' : ∃ i, e i = x := hx
    rw [dif_pos h', dif_pos h']
  · rw [updF_apply_of_not_mem U g hx, updF_apply_of_not_mem V g hx, h x hx]

variable [MeasurableSpace G]

/-- Joint measurability of `(U, g) ↦ updF e U g`. -/
theorem measurable_updF (e : ι → X) :
    Measurable fun q : (X → G) × (ι → G) => updF e q.1 q.2 := by
  refine measurable_pi_lambda _ fun x => ?_
  unfold updF
  by_cases h : ∃ i, e i = x
  · simp only [dif_pos h]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [dif_neg h]
    exact (measurable_pi_apply x).comp measurable_fst

theorem measurable_updF_left (e : ι → X) (g : ι → G) :
    Measurable fun U : X → G => updF e U g :=
  (measurable_updF e).comp
    ((measurable_id : Measurable fun U : X → G => U).prod_mk
      (measurable_const : Measurable fun _ : X → G => g))

theorem measurable_updF_right (e : ι → X) (U : X → G) :
    Measurable fun g : ι → G => updF e U g :=
  (measurable_updF e).comp
    ((measurable_const : Measurable fun _ : ι → G => U).prod_mk
      (measurable_id : Measurable fun g : ι → G => g))

end Upd

/-! ## Product resampling on a finite product -/

section ProductResample
variable {X : Type*} [Fintype X] {G : Type*} [MeasurableSpace G]
variable {ι : Type*} [Fintype ι]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

/-- The product law of the replacing coordinates. -/
noncomputable def piLaw (ι : Type*) [Fintype ι] : Measure (ι → G) := Measure.pi fun _ : ι => μm

instance instIsProbabilityMeasurePiLaw : IsProbabilityMeasure (piLaw (G := G) μm ι) := by
  unfold piLaw; infer_instance

omit [Fintype X] [MeasurableSpace G] in
theorem updF_preimage_pi {e : ι → X} (he : Function.Injective e) (s : X → Set G) :
    (fun q : (X → G) × (ι → G) => updF e q.1 q.2) ⁻¹' (Set.pi Set.univ s)
      = (Set.pi Set.univ fun x => if x ∈ Set.range e then Set.univ else s x) ×ˢ
          (Set.pi Set.univ fun i => s (e i)) := by
  ext ⟨V, g⟩
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
  constructor
  · intro hq
    refine ⟨fun x => ?_, fun i => ?_⟩
    · by_cases hx : x ∈ Set.range e
      · simp [hx]
      · simp only [hx, if_false]
        have := hq x
        rwa [updF_apply_of_not_mem V g hx] at this
    · have := hq (e i)
      rwa [updF_apply_of_injective he V g i] at this
  · rintro ⟨hV, hg⟩ x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hx
      rw [updF_apply_of_injective he V g i]
      exact hg i
    · rw [updF_apply_of_not_mem V g hx]
      have := hV x
      simpa [hx] using this

/-- **Product resampling.** Replacing the coordinates of an injective family by independent
    draws from the base law preserves the product measure. -/
theorem measurePreserving_updF {e : ι → X} (he : Function.Injective e) :
    MeasurePreserving (fun q : (X → G) × (ι → G) => updF e q.1 q.2)
      ((Measure.pi fun _ : X => μm).prod (piLaw μm ι)) (Measure.pi fun _ : X => μm) := by
  classical
  refine ⟨measurable_updF e, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_updF e) (MeasurableSet.univ_pi hs), updF_preimage_pi he,
    Measure.prod_prod]
  unfold piLaw
  rw [Measure.pi_pi, Measure.pi_pi]
  -- ∏_x μm(s' x) * ∏_i μm (s (e i)) = ∏_x μm (s x)
  have h1 : (∏ x : X, μm (if x ∈ Set.range e then Set.univ else s x))
      = ∏ x ∈ Finset.univ.filter (fun x => x ∉ Set.range e), μm (s x) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Set.range e <;> simp [hx]
  have h2 : (∏ i : ι, μm (s (e i)))
      = ∏ x ∈ Finset.univ.filter (fun x => x ∈ Set.range e), μm (s x) := by
    have himg : Finset.univ.filter (fun x => x ∈ Set.range e) = Finset.univ.image e := by
      ext x; simp [Set.mem_range]
    rw [himg, Finset.prod_image (fun i _ j _ hij => he hij)]
  rw [h1, h2, mul_comm, Finset.prod_filter_mul_prod_filter_not]

/-- Integrals against the product measure may be computed after an independent replacement. -/
theorem integral_updF {e : ι → X} (he : Function.Injective e) {Φ : (X → G) → ℝ} {C : ℝ}
    (mΦ : Measurable Φ) (hΦ : ∀ V, |Φ V| ≤ C) :
    ∫ V, Φ V ∂(Measure.pi fun _ : X => μm)
      = ∫ V, (∫ g, Φ (updF e V g) ∂(piLaw μm ι)) ∂(Measure.pi fun _ : X => μm) := by
  have hmp := measurePreserving_updF (X := X) μm he
  have hint : Integrable (fun q : (X → G) × (ι → G) => Φ (updF e q.1 q.2))
      ((Measure.pi fun _ : X => μm).prod (piLaw μm ι)) := by
    refine (Memℒp.of_bound (mΦ.comp (measurable_updF e)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q => ?_)).integrable le_top
    rw [Real.norm_eq_abs]; exact hΦ _
  calc ∫ V, Φ V ∂(Measure.pi fun _ : X => μm)
      = ∫ V, Φ V ∂(Measure.map (fun q : (X → G) × (ι → G) => updF e q.1 q.2)
          ((Measure.pi fun _ : X => μm).prod (piLaw μm ι))) := by rw [hmp.map_eq]
    _ = ∫ q : (X → G) × (ι → G), Φ (updF e q.1 q.2) ∂((Measure.pi fun _ : X => μm).prod (piLaw μm ι)) :=
        integral_map (measurable_updF e).aemeasurable
          (by rw [hmp.map_eq]; exact mΦ.aestronglyMeasurable)
    _ = ∫ V, (∫ g, Φ (updF e V g) ∂(piLaw μm ι)) ∂(Measure.pi fun _ : X => μm) :=
        integral_prod _ hint

end ProductResample

/-! ## The base replacement on the infinite lattice -/

section Base
variable {G : Type*} [Group G] [MeasurableSpace G]
variable {ι : Type*} [Fintype ι]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

/-- `P e f U = ∫ f (U[e ← g]) dπ(g)`: replacement of the links of `e` by the base law. -/
noncomputable def P (e : ι → ZLink) (f : Ω G → ℝ) (U : Ω G) : ℝ :=
  ∫ g, f (updF e U g) ∂(piLaw μm ι)

omit [Group G] in
theorem measurable_P (e : ι → ZLink) {f : Ω G → ℝ} (mf : Measurable f) : Measurable (P μm e f) := by
  unfold P
  have : StronglyMeasurable fun q : Ω G × (ι → G) => f (updF e q.1 q.2) :=
    (mf.comp (measurable_updF e)).stronglyMeasurable
  exact this.integral_prod_right'.measurable

omit [Group G] in
theorem abs_P_le (e : ι → ZLink) {f : Ω G → ℝ} {C : ℝ} (hf : ∀ U, |f U| ≤ C) (U : Ω G) :
    |P μm e f U| ≤ C := by
  unfold P
  have h := norm_integral_le_of_norm_le_const (μ := piLaw μm ι) (f := fun g => f (updF e U g)) (C := C)
    (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact hf _)
  rw [Real.norm_eq_abs, measure_univ, ENNReal.one_toReal, mul_one] at h
  exact h

omit [Group G] in
theorem P_integrable (e : ι → ZLink) {f : Ω G → ℝ} {C : ℝ} (mf : Measurable f) (hf : ∀ U, |f U| ≤ C)
    (U : Ω G) : Integrable (fun g => f (updF e U g)) (piLaw μm ι) := by
  refine (Memℒp.of_bound (mf.comp (measurable_updF_right e U)).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun g => ?_)).integrable le_top
  rw [Real.norm_eq_abs]; exact hf _

omit [Group G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- `P e f` does not read the replaced links. -/
theorem P_congr_off (e : ι → ZLink) (f : Ω G → ℝ) {U V : Ω G}
    (h : ∀ l, l ∉ Set.range e → U l = V l) : P μm e f U = P μm e f V := by
  unfold P
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show f (updF e U g) = f (updF e V g)
  rw [updF_congr_off g h]

omit [Group G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- Locality: if `f` reads only `s`, then `P e f` reads only `s` minus the range of `e`. -/
theorem P_depends (e : ι → ZLink) {f : Ω G → ℝ} {s : Finset ZLink} (hf : DependsOnlyOnZ f s) :
    DependsOnlyOnZ (P μm e f) (s.filter fun l => l ∉ Set.range e) := by
  intro U V hUV
  unfold P
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show f (updF e U g) = f (updF e V g)
  apply hf
  intro l hl
  by_cases hr : l ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hr
    unfold updF
    have h' : ∃ i', e i' = e i := ⟨i, rfl⟩
    rw [dif_pos h', dif_pos h']
  · rw [updF_apply_of_not_mem U g hr, updF_apply_of_not_mem V g hr]
    exact hUV l (by rw [mem_filter]; exact ⟨hl, hr⟩)

omit [Group G] in
theorem isLocal_P (e : ι → ZLink) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) :
    IsLocal (P μm e f) (s.filter fun l => l ∉ Set.range e) C where
  measurable := measurable_P μm e hf.measurable
  nonneg := hf.nonneg
  bound := abs_P_le μm e hf.bound
  depends := P_depends μm e hf.depends

omit [Group G] in
theorem P_const (e : ι → ZLink) (c : ℝ) (U : Ω G) : P μm e (fun _ => c) U = c := by
  unfold P; simp

omit [Group G] in
theorem P_add (e : ι → ZLink) {f g : Ω G → ℝ} {C D : ℝ} (mf : Measurable f) (hf : ∀ U, |f U| ≤ C)
    (mg : Measurable g) (hg : ∀ U, |g U| ≤ D) (U : Ω G) :
    P μm e (fun V => f V + g V) U = P μm e f U + P μm e g U := by
  unfold P
  exact integral_add (P_integrable μm e mf hf U) (P_integrable μm e mg hg U)

omit [Group G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem P_smul (e : ι → ZLink) (f : Ω G → ℝ) (a : ℝ) (U : Ω G) :
    P μm e (fun V => a * f V) U = a * P μm e f U := by
  unfold P; exact integral_mul_left a _

omit [Group G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem P_nonneg (e : ι → ZLink) {f : Ω G → ℝ} (hf : ∀ U, 0 ≤ f U) (U : Ω G) : 0 ≤ P μm e f U := by
  unfold P; exact integral_nonneg fun g => hf _

omit [Group G] in
theorem P_mono (e : ι → ZLink) {f g : Ω G → ℝ} {C D : ℝ} (mf : Measurable f) (hf : ∀ U, |f U| ≤ C)
    (mg : Measurable g) (hg : ∀ U, |g U| ≤ D) (hfg : ∀ U, f U ≤ g U) (U : Ω G) :
    P μm e f U ≤ P μm e g U := by
  unfold P
  exact integral_mono (P_integrable μm e mf hf U) (P_integrable μm e mg hg U) fun g => hfg _

omit [Group G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- **Extraction of an exterior factor**: if `r` does not read the replaced links,
    `P e (r · f) = r · P e f`. -/
theorem P_mul_left (e : ι → ZLink) {r : Ω G → ℝ} (hr : ∀ U g, r (updF e U g) = r U) (f : Ω G → ℝ)
    (U : Ω G) : P μm e (fun V => r V * f V) U = r U * P μm e f U := by
  unfold P
  rw [← integral_mul_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show r (updF e U g) * f (updF e U g) = r U * f (updF e U g)
  rw [hr U g]

omit [Group G] [MeasurableSpace G] [Fintype ι] in
/-- A function that reads only links outside the range is unchanged by the replacement. -/
theorem depends_updF {e : ι → ZLink} {r : Ω G → ℝ} {t : Finset ZLink} (hr : DependsOnlyOnZ r t)
    (ht : ∀ l ∈ t, l ∉ Set.range e) (U : Ω G) (g : ι → G) : r (updF e U g) = r U := by
  apply hr
  intro l hl
  exact updF_apply_of_not_mem U g (ht l hl)

end Base

/-! ## Window coincidence between the torus update and the lattice update -/

section Window
variable {G : Type*} {L : ℕ} [NeZero L]

/-- Two integers in `[−d, d]` with the same residue mod `L > 2d` are equal. -/
theorem modFin_injOn {d : ℕ} (hL : 2 * d + 1 ≤ L) {z z' : ℤ} (hz : |z| ≤ d) (hz' : |z'| ≤ d)
    (h : modFin L z = modFin L z') : z = z' := by
  have h1 : z % (L : ℤ) = z' % (L : ℤ) := by
    have := congrArg (fun w : Fin L => (w.val : ℤ)) h
    simpa [modFin_val] using this
  have hdvd : (L : ℤ) ∣ z - z' := Int.ModEq.dvd h1.symm
  have habs : |z - z'| < (L : ℤ) := by
    have := abs_sub (a := z) (b := z')
    have hd : (2 * d + 1 : ℤ) ≤ L := by exact_mod_cast hL
    linarith [abs_sub_le z 0 z', abs_sub z z']
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  linarith

/-- The projection is injective on the box `[−d, d]⁴` when `L ≥ 2d + 1`. -/
theorem qSite_injOn_box {d : ℕ} (hL : 2 * d + 1 ≤ L) {z z' : ZSite}
    (hz : InBoxZ d (z, (0 : Dir))) (hz' : InBoxZ d (z', (0 : Dir))) (h : qSite L z = qSite L z') :
    z = z' := by
  obtain ⟨z1, z2, z3, z4⟩ := z
  obtain ⟨w1, w2, w3, w4⟩ := z'
  obtain ⟨a1, a2, a3, a4⟩ := hz
  obtain ⟨b1, b2, b3, b4⟩ := hz'
  unfold qSite at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at a1 a2 a3 a4 b1 b2 b3 b4
  rw [modFin_injOn hL a1 b1 h1, modFin_injOn hL a2 b2 h2, modFin_injOn hL a3 b3 h3,
    modFin_injOn hL a4 b4 h4]

theorem qLink_injOn_box {d : ℕ} (hL : 2 * d + 1 ≤ L) {l l' : ZLink} (hl : InBoxZ d l)
    (hl' : InBoxZ d l') (h : qLink L l = qLink L l') : l = l' := by
  unfold qLink at h
  obtain ⟨hs, hd⟩ := Prod.mk.inj h
  exact Prod.ext (qSite_injOn_box hL hl hl' hs) hd

variable {ι : Type*}

/-- Inside the box, the periodization of the torus update is the lattice update of the
    periodization: `per L (V[q∘e ← g]) l = ((per L V)[e ← g]) l` for `l` in the box, provided the
    family is injective, the replaced links are in the box and `L ≥ 2d + 1`. -/
theorem per_updF_eq {d : ℕ} (hL : 2 * d + 1 ≤ L) {e : ι → ZLink} (he_inj : Function.Injective e)
    (he : ∀ i, InBoxZ d (e i)) (V : Config L G) (g : ι → G) {l : ZLink} (hl : InBoxZ d l) :
    per L (updF (qLink L ∘ e) V g) l = updF e (per L V) g l := by
  have hq_inj : Function.Injective (qLink L ∘ e) := by
    intro i j hij
    exact he_inj (qLink_injOn_box hL (he i) (he j) hij)
  by_cases hr : l ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hr
    rw [updF_apply_of_injective he_inj (per L V) g i]
    show updF (qLink L ∘ e) V g (qLink L (e i)) = g i
    exact updF_apply_of_injective hq_inj V g i
  · rw [updF_apply_of_not_mem (per L V) g hr]
    show updF (qLink L ∘ e) V g (qLink L l) = V (qLink L l)
    refine updF_apply_of_not_mem V g ?_
    rintro ⟨i, hi⟩
    exact hr ⟨i, qLink_injOn_box hL (he i) hl hi⟩

end Window

end LatticeGauge.LocalLimit.Ext.W66

#print axioms LatticeGauge.LocalLimit.Ext.W66.updF
#print axioms LatticeGauge.LocalLimit.Ext.W66.updF_apply_of_injective
#print axioms LatticeGauge.LocalLimit.Ext.W66.updF_apply_of_not_mem
#print axioms LatticeGauge.LocalLimit.Ext.W66.updF_eq_of_not_mem
#print axioms LatticeGauge.LocalLimit.Ext.W66.updF_congr_off
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_updF
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_updF_left
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_updF_right
#print axioms LatticeGauge.LocalLimit.Ext.W66.piLaw
#print axioms LatticeGauge.LocalLimit.Ext.W66.instIsProbabilityMeasurePiLaw
#print axioms LatticeGauge.LocalLimit.Ext.W66.updF_preimage_pi
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurePreserving_updF
#print axioms LatticeGauge.LocalLimit.Ext.W66.integral_updF
#print axioms LatticeGauge.LocalLimit.Ext.W66.P
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_P
#print axioms LatticeGauge.LocalLimit.Ext.W66.abs_P_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.P_integrable
#print axioms LatticeGauge.LocalLimit.Ext.W66.P_congr_off
#print axioms LatticeGauge.LocalLimit.Ext.W66.P_depends
#print axioms LatticeGauge.LocalLimit.Ext.W66.isLocal_P
#print axioms LatticeGauge.LocalLimit.Ext.W66.P_const
#print axioms LatticeGauge.LocalLimit.Ext.W66.P_add
#print axioms LatticeGauge.LocalLimit.Ext.W66.P_smul
#print axioms LatticeGauge.LocalLimit.Ext.W66.P_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.P_mono
#print axioms LatticeGauge.LocalLimit.Ext.W66.P_mul_left
#print axioms LatticeGauge.LocalLimit.Ext.W66.depends_updF
#print axioms LatticeGauge.LocalLimit.Ext.W66.modFin_injOn
#print axioms LatticeGauge.LocalLimit.Ext.W66.qSite_injOn_box
#print axioms LatticeGauge.LocalLimit.Ext.W66.qLink_injOn_box
#print axioms LatticeGauge.LocalLimit.Ext.W66.per_updF_eq
