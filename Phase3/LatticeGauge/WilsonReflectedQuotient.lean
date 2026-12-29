/-
# Stone 69 (E) — The effective quotient: the domain `V`, the null space of the reflected form, the quotient
with its definite form, and the descent of the mean and of the time step

Scientific architecture: GPT Astra / Can (tape 69-A, feasibility). Construction: Claude Code (constructor
instance), promoted from 69-A (2026-12-28). Human coordination: Jucelha Carvalho.
Base: commit 6b0fe0d833393aba69009f98ba1442b71952d77c (Version 68).

## The statement

* **E1.** `V G` is the `ℝ`-submodule of `Ω G → ℝ` of the observables local on some finite set of links of the
  closed positive half (`IsLocal f s C` with `Pos s`); the witnesses are not part of the equality. The reflected
  form of Stone 68 is a bilinear map `Bv : V →ₗ V →ₗ ℝ` (`B_add_left`, `B_add_right`, `B_smul_left`,
  `B_smul_right` on the witnesses).
* **E2.** Under the local laws in the regime and the three symmetries, `Nul = {f ∈ V | B f f = 0}` is a
  submodule (`B_eq_zero_of_diag`: a zero diagonal annihilates the row), and it is the radical of `Bv`.
* **E3.** The quotient `Hq = V ⧸ Nul` carries the induced bilinear form `Bq` (`Submodule.liftQ` twice), with
  `Bq (mk f) (mk g) = B f g`, symmetric, nonnegative on the diagonal and **definite**: `Bq x x = 0 → x = 0`.
* **E4.** The mean `f ↦ ∫ f dμ` descends to `mq : Hq →ₗ ℝ` (an element of `Nul` has zero mean, since
  `∫ f = B f 1`). The time step `Tn n` preserves `V` and `Nul` (block D: `Q (Tn n f) ≤ Q f`) and descends to
  `TnQ n : Hq →ₗ Hq` with `TnQ 0 = id`, `TnQ m ∘ TnQ n = TnQ (m + n)`, `mq (TnQ n x) = mq x`,
  `Bq (TnQ n x) y = Bq x (TnQ n y)` (symmetry across the step), `Bq (TnQ n x) (TnQ n x) ≤ Bq x x`
  (contraction) and, for `mq x = 0`, `Bq (TnQ n x) (TnQ n x) ≤ ((q β)²)^n Bq x x`.

## What is and is not claimed

`Hq` is a real vector space with a positive definite bilinear form and a contractive semigroup of linear maps
descended from the translations; no completion, no Hilbert-space instance and no operator norm is constructed.
Every statement is proved on representatives and transported by the universal property of the quotient.
-/
import LatticeGauge.WilsonReflectedContraction

open MeasureTheory Finset

namespace LatticeGauge.LocalLimit.Ext.W66.S69

open S67 S68

/-! ## E1 — the domain `V` -/

/-- The domain: real observables local on a finite set of links of the closed positive half. -/
def V (G : Type*) [MeasurableSpace G] : Submodule ℝ (Ω G → ℝ) where
  carrier := {f | ∃ (s : Finset ZLink) (C : ℝ), Pos s ∧ IsLocal f s C}
  add_mem' := by
    rintro f g ⟨s, C, hs, hf⟩ ⟨t, D, ht, hg⟩
    exact ⟨s ∪ t, C + D, hs.union ht, hf.add hg⟩
  zero_mem' := ⟨∅, |0|, pos_empty, IsLocal.const 0⟩
  smul_mem' := by
    rintro a f ⟨s, C, hs, hf⟩
    exact ⟨s, |a| * C, hs, hf.smul a⟩

theorem mem_V {G : Type*} [MeasurableSpace G] {f : Ω G → ℝ} :
    f ∈ V G ↔ ∃ (s : Finset ZLink) (C : ℝ), Pos s ∧ IsLocal f s C := Iff.rfl

/-- The constant `1` belongs to `V`. -/
def oneV {G : Type*} [MeasurableSpace G] : V G := ⟨fun _ => 1, ∅, |1|, pos_empty, IsLocal.const 1⟩

theorem oneV_val {G : Type*} [MeasurableSpace G] : (oneV : V G).1 = fun _ => 1 := rfl

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}

/-- The reflected form on `V` as a bilinear map. -/
noncomputable def Bv (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ) :
    V G →ₗ[ℝ] V G →ₗ[ℝ] ℝ :=
  haveI := hμ.isProbabilityMeasure μm hR
  LinearMap.mk₂ ℝ (fun f g => B μ f.1 g.1)
    (fun f f' g => by
      obtain ⟨s, C, -, hf⟩ := f.2; obtain ⟨s', C', -, hf'⟩ := f'.2; obtain ⟨t, D, -, hg⟩ := g.2
      exact B_add_left hf hf' hg)
    (fun a f g => B_smul_left μ f.1 g.1 a)
    (fun f g g' => by
      obtain ⟨s, C, -, hf⟩ := f.2; obtain ⟨t, D, -, hg⟩ := g.2; obtain ⟨t', D', -, hg'⟩ := g'.2
      exact B_add_right hf hg hg')
    (fun a f g => B_smul_right μ f.1 g.1 a)

theorem Bv_apply (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ) (f g : V G) :
    Bv μm hR hμ f g = B μ f.1 g.1 := rfl

/-! ## E2 — the null space -/

/-- The null space `{f ∈ V | B f f = 0}` of the reflected form. -/
def Nul [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) : Submodule ℝ (V G) where
  carrier := {f | B μ f.1 f.1 = 0}
  zero_mem' := by
    show B μ (0 : V G).1 (0 : V G).1 = 0
    simp [B, Θ]
  add_mem' := by
    intro f g hf0 hg0
    have hf0' : B μ f.1 f.1 = 0 := hf0
    have hg0' : B μ g.1 g.1 = 0 := hg0
    obtain ⟨s, C, hs, hf⟩ := f.2; obtain ⟨t, D, ht, hg⟩ := g.2
    have h1 : B μ f.1 g.1 = 0 := B_eq_zero_of_diag μm hR hμ hc hi hs hf hf0' ht hg
    have h2 : B μ g.1 f.1 = 0 := B_eq_zero_of_diag μm hR hμ hc hi ht hg hg0' hs hf
    show B μ (f + g).1 (f + g).1 = 0
    have : Bv μm hR hμ (f + g) (f + g) = 0 := by
      simp only [_root_.map_add, LinearMap.add_apply, Bv_apply, h1, h2, hf0', hg0', add_zero]
    exact this
  smul_mem' := by
    intro a f hf0
    have hf0' : B μ f.1 f.1 = 0 := hf0
    show B μ (a • f).1 (a • f).1 = 0
    have : Bv μm hR hμ (a • f) (a • f) = 0 := by
      simp only [_root_.map_smul, LinearMap.smul_apply, Bv_apply, hf0', smul_zero]
    exact this

theorem mem_Nul [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) {f : V G} :
    f ∈ Nul μm hR hμ hc hi ↔ B μ f.1 f.1 = 0 := Iff.rfl

theorem Bv_nul_right [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (f : V G) {n : V G} (hn : n ∈ Nul μm hR hμ hc hi) :
    Bv μm hR hμ f n = 0 := by
  obtain ⟨s, C, hs, hf⟩ := f.2; obtain ⟨t, D, ht, hnl⟩ := n.2
  rw [Bv_apply, B_symm μm hR hμ hc hi hs hf ht hnl]
  exact B_eq_zero_of_diag μm hR hμ hc hi ht hnl hn hs hf

theorem Bv_nul_left [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) {n : V G} (hn : n ∈ Nul μm hR hμ hc hi) (g : V G) :
    Bv μm hR hμ n g = 0 := by
  obtain ⟨s, C, hs, hnl⟩ := n.2; obtain ⟨t, D, ht, hg⟩ := g.2
  rw [Bv_apply]
  exact B_eq_zero_of_diag μm hR hμ hc hi hs hnl hn ht hg

/-- **E2 (radical).** `Nul` is exactly the radical of the form. -/
theorem mem_Nul_iff_forall [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)}
    (hμ : HasLocalLaw μm β χ μ) (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) {f : V G} :
    f ∈ Nul μm hR hμ hc hi ↔ ∀ g : V G, Bv μm hR hμ f g = 0 :=
  ⟨fun hf g => Bv_nul_left μm hR hμ hc hi hf g, fun h => h f⟩

/-! ## E3 — the quotient and its definite form -/

/-- The effective quotient `Hq = V ⧸ Nul`. -/
abbrev Hq [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) : Type _ :=
  V G ⧸ Nul μm hR hμ hc hi

/-- The class of `f ∈ V` in the quotient. -/
noncomputable def cls [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (f : V G) : Hq μm hR hμ hc hi :=
  Submodule.Quotient.mk f

theorem cls_def [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (f : V G) :
    cls μm hR hμ hc hi f = Submodule.Quotient.mk f := rfl

theorem cls_surjective [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) :
    Function.Surjective (cls μm hR hμ hc hi) := Submodule.Quotient.mk_surjective _

/-- The induced bilinear form on the quotient. -/
noncomputable def Bq [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) :
    Hq μm hR hμ hc hi →ₗ[ℝ] Hq μm hR hμ hc hi →ₗ[ℝ] ℝ :=
  (Nul μm hR hμ hc hi).liftQ
    (((Nul μm hR hμ hc hi).liftQ (Bv μm hR hμ).flip (fun n hn => by
        rw [LinearMap.mem_ker]
        ext f
        exact Bv_nul_right μm hR hμ hc hi f hn)).flip)
    (fun n hn => by
      rw [LinearMap.mem_ker]
      ext g
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.flip_apply, Submodule.liftQ_apply,
        LinearMap.zero_apply]
      exact Bv_nul_left μm hR hμ hc hi hn g)

theorem Bq_cls [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (f g : V G) :
    Bq μm hR hμ hc hi (cls μm hR hμ hc hi f) (cls μm hR hμ hc hi g) = B μ f.1 g.1 := by
  simp only [Bq, cls, Submodule.liftQ_apply, LinearMap.flip_apply, Bv_apply]

theorem Bq_symm [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (x y : Hq μm hR hμ hc hi) :
    Bq μm hR hμ hc hi x y = Bq μm hR hμ hc hi y x := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
  induction y using Submodule.Quotient.induction_on with
  | H g =>
    obtain ⟨s, C, hs, hf⟩ := f.2; obtain ⟨t, D, ht, hg⟩ := g.2
    show Bq μm hR hμ hc hi (cls μm hR hμ hc hi f) (cls μm hR hμ hc hi g) =
      Bq μm hR hμ hc hi (cls μm hR hμ hc hi g) (cls μm hR hμ hc hi f)
    rw [Bq_cls, Bq_cls]
    exact B_symm μm hR hμ hc hi hs hf ht hg

theorem Bq_self_nonneg [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (x : Hq μm hR hμ hc hi) :
    0 ≤ Bq μm hR hμ hc hi x x := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    obtain ⟨s, C, hs, hf⟩ := f.2
    show 0 ≤ Bq μm hR hμ hc hi (cls μm hR hμ hc hi f) (cls μm hR hμ hc hi f)
    rw [Bq_cls]
    exact B_self_nonneg μm hR hμ hc hi hs hf

/-- **E3 (definiteness).** The induced form is positive definite on the quotient. -/
theorem Bq_self_eq_zero_iff [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)}
    (hμ : HasLocalLaw μm β χ μ) (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (x : Hq μm hR hμ hc hi) :
    Bq μm hR hμ hc hi x x = 0 ↔ x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    show Bq μm hR hμ hc hi (cls μm hR hμ hc hi f) (cls μm hR hμ hc hi f) = 0 ↔ cls μm hR hμ hc hi f = 0
    rw [Bq_cls, cls, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl

/-! ## E4 — descent of the mean and of the time step -/

/-- The mean on `V`, as a linear functional. -/
noncomputable def mV (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ) : V G →ₗ[ℝ] ℝ where
  toFun f := ∫ U, f.1 U ∂μ
  map_add' f g := by
    haveI := hμ.isProbabilityMeasure μm hR
    obtain ⟨s, C, -, hf⟩ := f.2; obtain ⟨t, D, -, hg⟩ := g.2
    exact integral_add (integrable_of_isLocal hf) (integrable_of_isLocal hg)
  map_smul' a f := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact integral_mul_left a _

theorem mV_apply (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ) (f : V G) :
    mV μm hR hμ f = ∫ U, f.1 U ∂μ := rfl

theorem mV_nul [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) {n : V G} (hn : n ∈ Nul μm hR hμ hc hi) :
    mV μm hR hμ n = 0 := by
  obtain ⟨s, C, hs, hnl⟩ := n.2
  rw [mV_apply, ← B_one_right]
  exact B_eq_zero_of_diag μm hR hμ hc hi hs hnl hn pos_empty (IsLocal.const 1)

/-- The mean on the quotient. -/
noncomputable def mq [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) : Hq μm hR hμ hc hi →ₗ[ℝ] ℝ :=
  (Nul μm hR hμ hc hi).liftQ (mV μm hR hμ) fun n hn => by
    rw [LinearMap.mem_ker]; exact mV_nul μm hR hμ hc hi hn

theorem mq_cls [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (f : V G) :
    mq μm hR hμ hc hi (cls μm hR hμ hc hi f) = ∫ U, f.1 U ∂μ := by
  simp only [mq, cls, Submodule.liftQ_apply, mV_apply]

/-- `B (x, 1) = m x` on the quotient. -/
theorem Bq_cls_oneV [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (x : Hq μm hR hμ hc hi) :
    Bq μm hR hμ hc hi x (cls μm hR hμ hc hi oneV) = mq μm hR hμ hc hi x := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    show Bq μm hR hμ hc hi (cls μm hR hμ hc hi f) (cls μm hR hμ hc hi oneV) = mq μm hR hμ hc hi (cls μm hR hμ hc hi f)
    rw [Bq_cls, mq_cls, oneV_val, B_one_right]

/-- The time step on `V`. -/
def TnV (n : ℕ) : V G →ₗ[ℝ] V G where
  toFun f := ⟨Tn n f.1, by
    obtain ⟨s, C, hs, hf⟩ := f.2
    exact ⟨shift n s, C, pos_shift hs n, isLocal_Tn hf n⟩⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem TnV_val (n : ℕ) (f : V G) : (TnV n f : V G).1 = Tn n f.1 := rfl

theorem TnV_nul [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (n : ℕ) :
    Nul μm hR hμ hc hi ≤ (Nul μm hR hμ hc hi).comap (TnV n) := by
  intro f hf0
  have hf0' : B μ f.1 f.1 = 0 := hf0
  obtain ⟨s, C, hs, hf⟩ := f.2
  rw [Submodule.mem_comap, mem_Nul, TnV_val]
  apply le_antisymm
  · exact (Q_Tn_le_Q μm hR hμ hc hi hs hf n).trans (le_of_eq hf0')
  · exact B_self_nonneg μm hR hμ hc hi (pos_shift hs n) (isLocal_Tn hf n)

/-- The time step on the quotient. -/
noncomputable def TnQ [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (n : ℕ) :
    Hq μm hR hμ hc hi →ₗ[ℝ] Hq μm hR hμ hc hi :=
  (Nul μm hR hμ hc hi).mapQ (Nul μm hR hμ hc hi) (TnV n) (TnV_nul μm hR hμ hc hi n)

theorem TnQ_cls [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (n : ℕ) (f : V G) :
    TnQ μm hR hμ hc hi n (cls μm hR hμ hc hi f) = cls μm hR hμ hc hi (TnV n f) := by
  simp only [TnQ, cls, Submodule.mapQ_apply]

theorem TnQ_zero [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) :
    TnQ μm hR hμ hc hi 0 = LinearMap.id := by
  apply Submodule.linearMap_qext
  ext f
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply]
  rw [show Submodule.Quotient.mk f = cls μm hR hμ hc hi f from rfl, TnQ_cls]
  congr 1
  exact Subtype.ext (Tn_zero f.1)

theorem TnQ_TnQ [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (m n : ℕ) (x : Hq μm hR hμ hc hi) :
    TnQ μm hR hμ hc hi m (TnQ μm hR hμ hc hi n x) = TnQ μm hR hμ hc hi (m + n) x := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    show TnQ μm hR hμ hc hi m (TnQ μm hR hμ hc hi n (cls μm hR hμ hc hi f)) =
      TnQ μm hR hμ hc hi (m + n) (cls μm hR hμ hc hi f)
    rw [TnQ_cls, TnQ_cls, TnQ_cls]
    congr 1
    exact Subtype.ext (Tn_Tn m n f.1)

theorem TnQ_comp [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (m n : ℕ) :
    (TnQ μm hR hμ hc hi m).comp (TnQ μm hR hμ hc hi n) = TnQ μm hR hμ hc hi (m + n) :=
  LinearMap.ext fun x => TnQ_TnQ μm hR hμ hc hi m n x

theorem mq_TnQ [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (n : ℕ) (x : Hq μm hR hμ hc hi) :
    mq μm hR hμ hc hi (TnQ μm hR hμ hc hi n x) = mq μm hR hμ hc hi x := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    obtain ⟨s, C, -, hf⟩ := f.2
    show mq μm hR hμ hc hi (TnQ μm hR hμ hc hi n (cls μm hR hμ hc hi f)) = mq μm hR hμ hc hi (cls μm hR hμ hc hi f)
    rw [TnQ_cls, mq_cls, mq_cls, TnV_val]
    exact integral_Tn μm hR hμ hf.measurable n

/-- **E4 (symmetry across the step).** `B (Tn x, y) = B (x, Tn y)` on the quotient. -/
theorem Bq_TnQ_left [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (n : ℕ) (x y : Hq μm hR hμ hc hi) :
    Bq μm hR hμ hc hi (TnQ μm hR hμ hc hi n x) y = Bq μm hR hμ hc hi x (TnQ μm hR hμ hc hi n y) := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
  induction y using Submodule.Quotient.induction_on with
  | H g =>
    obtain ⟨s, C, -, hf⟩ := f.2; obtain ⟨t, D, -, hg⟩ := g.2
    show Bq μm hR hμ hc hi (TnQ μm hR hμ hc hi n (cls μm hR hμ hc hi f)) (cls μm hR hμ hc hi g) =
      Bq μm hR hμ hc hi (cls μm hR hμ hc hi f) (TnQ μm hR hμ hc hi n (cls μm hR hμ hc hi g))
    rw [TnQ_cls, TnQ_cls, Bq_cls, Bq_cls, TnV_val, TnV_val]
    exact B_Tn_left μm hR hμ hf.measurable hg.measurable n

/-- **E4 (contraction).** -/
theorem Bq_TnQ_le [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (n : ℕ) (x : Hq μm hR hμ hc hi) :
    Bq μm hR hμ hc hi (TnQ μm hR hμ hc hi n x) (TnQ μm hR hμ hc hi n x) ≤ Bq μm hR hμ hc hi x x := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    obtain ⟨s, C, hs, hf⟩ := f.2
    show Bq μm hR hμ hc hi (TnQ μm hR hμ hc hi n (cls μm hR hμ hc hi f)) (TnQ μm hR hμ hc hi n (cls μm hR hμ hc hi f)) ≤
      Bq μm hR hμ hc hi (cls μm hR hμ hc hi f) (cls μm hR hμ hc hi f)
    rw [TnQ_cls, Bq_cls, Bq_cls, TnV_val]
    exact Q_Tn_le_Q μm hR hμ hc hi hs hf n

/-- **E4 (centred contraction).** For `m x = 0`, `Bq (TnQ n x, TnQ n x) ≤ ((q β)²)^n Bq (x, x)`. -/
theorem Bq_TnQ_le_pow [μm.IsInvInvariant] (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (n : ℕ) {x : Hq μm hR hμ hc hi}
    (hx : mq μm hR hμ hc hi x = 0) :
    Bq μm hR hμ hc hi (TnQ μm hR hμ hc hi n x) (TnQ μm hR hμ hc hi n x) ≤
      (S67.q β ^ 2) ^ n * Bq μm hR hμ hc hi x x := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    obtain ⟨s, C, hs, hf⟩ := f.2
    rw [show Submodule.Quotient.mk f = cls μm hR hμ hc hi f from rfl] at hx ⊢
    rw [mq_cls] at hx
    rw [TnQ_cls, Bq_cls, Bq_cls, TnV_val]
    exact Q_Tn_le_pow μm hR hμ hc hi hs hf hx n

end LatticeGauge.LocalLimit.Ext.W66.S69

#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.V
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.mem_V
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.oneV
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.oneV_val
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bv
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bv_apply
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Nul
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.mem_Nul
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bv_nul_right
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bv_nul_left
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.mem_Nul_iff_forall
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Hq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.cls
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.cls_def
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.cls_surjective
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_cls
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_symm
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_self_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_self_eq_zero_iff
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.mV
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.mV_apply
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.mV_nul
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.mq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.mq_cls
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_cls_oneV
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.TnV
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.TnV_val
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.TnV_nul
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.TnQ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.TnQ_cls
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.TnQ_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.TnQ_TnQ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.TnQ_comp
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.mq_TnQ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_TnQ_left
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_TnQ_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S69.Bq_TnQ_le_pow
