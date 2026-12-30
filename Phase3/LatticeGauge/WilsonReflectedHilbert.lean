/-
# Stone 70 (A–D) — Real Hilbert completion and convergence in operator norm

Scientific architecture: GPT Astra / Can. Construction: Fable (promoted from 70-A).
Human coordination: Jucelha Carvalho.
Base: commit 121378ea4a976be432efdc514d3e304ac1da7203 (Version 69).

## The construction

Under the hypotheses of Stone 69 (the local law, small-parameter regime, inversion
invariance of the reference probability and both character symmetries), we transport
the definite reflected form to a fresh carrier E and complete it. The map from Hq
is linear and injective with dense range. Its distance formula uses Bq on differences;
no comparison with any pre-existing quotient topology is assumed or proved.

The one-step translation extends uniquely to a self-adjoint contraction T. The unit
vector ω is fixed. PH is the orthogonal projection onto its line, and T PH = PH T = PH.
For n ≥ 0, ‖Tⁿ − PH‖ ≤ qⁿ in operator norm, where q = S67.q β. Thus Tⁿ tends to PH.
The near-fixed estimate holds even at k = 0; the fixed-vector criterion requires k ≥ 1.
The diagonal of T² is nonnegative. No positivity of T, spectral calculation, physical
mass gap or continuum limit is asserted.
-/
import LatticeGauge.WilsonReflectedProjection
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory
open scoped InnerProductSpace
open UniformSpace

namespace LatticeGauge.LocalLimit.Ext.W66.S70
open S69

noncomputable section

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm] [μm.IsInvInvariant]
variable {β : ℝ} {χ : G → ℝ} (hR : Regime β χ) {μ : Measure (Ω G)}
variable (hμ : HasLocalLaw μm β χ μ) (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)

/-! ## A1 — a fresh carrier for the quotient, with the reflected form as inner product -/

/-- The fresh carrier: the Stone 69 quotient relabelled (a `def`, not an `abbrev`), so that the
inner-product structure below never becomes an instance on `Hq` itself. -/
def E : Type _ := Hq μm hR hμ hc hi

noncomputable instance instAddCommGroupE : AddCommGroup (E μm hR hμ hc hi) :=
  inferInstanceAs (AddCommGroup (Hq μm hR hμ hc hi))

noncomputable instance instModuleE : Module ℝ (E μm hR hμ hc hi) :=
  inferInstanceAs (Module ℝ (Hq μm hR hμ hc hi))

/-- The linear equivalence between the quotient and its relabelling. -/
def j : Hq μm hR hμ hc hi ≃ₗ[ℝ] E μm hR hμ hc hi := LinearEquiv.refl ℝ _

theorem j_symm_apply (x : Hq μm hR hμ hc hi) : (j μm hR hμ hc hi).symm (j μm hR hμ hc hi x) = x := rfl
theorem j_apply_symm (y : E μm hR hμ hc hi) : j μm hR hμ hc hi ((j μm hR hμ hc hi).symm y) = y := rfl

/-- The inner-product core: the reflected form `Bq`, transported along `j`. -/
noncomputable def core : InnerProductSpace.Core ℝ (E μm hR hμ hc hi) where
  inner x y := Bq μm hR hμ hc hi ((j μm hR hμ hc hi).symm x) ((j μm hR hμ hc hi).symm y)
  conj_symm x y := by
    change Bq μm hR hμ hc hi _ _ = Bq μm hR hμ hc hi _ _
    exact Bq_symm μm hR hμ hc hi _ _
  nonneg_re x := Bq_self_nonneg μm hR hμ hc hi _
  add_left x y z := by
    change Bq μm hR hμ hc hi ((j μm hR hμ hc hi).symm (x + y)) ((j μm hR hμ hc hi).symm z) =
      Bq μm hR hμ hc hi ((j μm hR hμ hc hi).symm x) ((j μm hR hμ hc hi).symm z) +
      Bq μm hR hμ hc hi ((j μm hR hμ hc hi).symm y) ((j μm hR hμ hc hi).symm z)
    rw [_root_.map_add, _root_.map_add, LinearMap.add_apply]
  smul_left x y a := by
    change Bq μm hR hμ hc hi ((j μm hR hμ hc hi).symm (a • x)) _ = a * Bq μm hR hμ hc hi _ _
    rw [_root_.map_smul, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
  definite x hx := by
    have h := (Bq_self_eq_zero_iff μm hR hμ hc hi _).mp hx
    exact (j μm hR hμ hc hi).symm.injective (by rw [h, map_zero])

noncomputable instance instNormedAddCommGroupE : NormedAddCommGroup (E μm hR hμ hc hi) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ (core μm hR hμ hc hi)

noncomputable instance instInnerProductSpaceE : InnerProductSpace ℝ (E μm hR hμ hc hi) :=
  InnerProductSpace.ofCore (core μm hR hμ hc hi)

theorem inner_j (x y : Hq μm hR hμ hc hi) :
    ⟪j μm hR hμ hc hi x, j μm hR hμ hc hi y⟫_ℝ = Bq μm hR hμ hc hi x y := rfl

theorem norm_j_sq (x : Hq μm hR hμ hc hi) :
    ‖j μm hR hμ hc hi x‖ ^ 2 = Bq μm hR hμ hc hi x x := by
  rw [← real_inner_self_eq_norm_sq, inner_j]

/-! ## A2 — the completion `H` and the reflected distance formula for `ι` -/

/-- The Hilbert space: the completion of the fresh carrier. -/
abbrev H : Type _ := Completion (E μm hR hμ hc hi)

/-- The embedding of the quotient into the Hilbert space: the completion map after `j`. -/
noncomputable def ι : Hq μm hR hμ hc hi →ₗ[ℝ] H μm hR hμ hc hi :=
  (Completion.toComplₗᵢ : E μm hR hμ hc hi →ₗᵢ[ℝ] Completion (E μm hR hμ hc hi)).toLinearMap.comp
    (j μm hR hμ hc hi).toLinearMap

theorem ι_apply (x : Hq μm hR hμ hc hi) :
    ι μm hR hμ hc hi x = ((j μm hR hμ hc hi x : E μm hR hμ hc hi) : H μm hR hμ hc hi) := rfl

theorem inner_ι (x y : Hq μm hR hμ hc hi) :
    ⟪ι μm hR hμ hc hi x, ι μm hR hμ hc hi y⟫_ℝ = Bq μm hR hμ hc hi x y := by
  rw [ι_apply, ι_apply, Completion.inner_coe, inner_j]

theorem norm_ι_sq (x : Hq μm hR hμ hc hi) :
    ‖ι μm hR hμ hc hi x‖ ^ 2 = Bq μm hR hμ hc hi x x := by
  rw [← real_inner_self_eq_norm_sq, inner_ι]

theorem norm_ι (x : Hq μm hR hμ hc hi) :
    ‖ι μm hR hμ hc hi x‖ = Real.sqrt (Bq μm hR hμ hc hi x x) := by
  rw [← norm_ι_sq, Real.sqrt_sq (norm_nonneg _)]

theorem dist_ι_sq (x y : Hq μm hR hμ hc hi) :
    dist (ι μm hR hμ hc hi x) (ι μm hR hμ hc hi y) ^ 2 = Bq μm hR hμ hc hi (x - y) (x - y) := by
  rw [dist_eq_norm, ← _root_.map_sub, norm_ι_sq]

theorem ι_injective : Function.Injective (ι μm hR hμ hc hi) := by
  intro x y h
  have := dist_ι_sq μm hR hμ hc hi x y
  rw [h, dist_self] at this
  have h0 : Bq μm hR hμ hc hi (x - y) (x - y) = 0 := by simpa using this.symm
  exact sub_eq_zero.mp ((Bq_self_eq_zero_iff μm hR hμ hc hi _).mp h0)

theorem denseRange_ι : DenseRange (ι μm hR hμ hc hi) := by
  have hj : Function.Surjective (j μm hR hμ hc hi) := (j μm hR hμ hc hi).surjective
  have : Set.range (ι μm hR hμ hc hi) =
      Set.range ((↑) : E μm hR hμ hc hi → Completion (E μm hR hμ hc hi)) := by
    ext z; constructor
    · rintro ⟨x, rfl⟩; exact ⟨j μm hR hμ hc hi x, rfl⟩
    · rintro ⟨e, rfl⟩; obtain ⟨x, rfl⟩ := hj e; exact ⟨x, rfl⟩
  unfold DenseRange; rw [this]; exact Completion.denseRange_coe

/-- Induction over the completion along the dense range of `ι`. -/
theorem induction_ι {p : H μm hR hμ hc hi → Prop} (u : H μm hR hμ hc hi) (hp : _root_.IsClosed {u | p u})
    (ih : ∀ x : Hq μm hR hμ hc hi, p (ι μm hR hμ hc hi x)) : p u := by
  refine Completion.induction_on u hp fun e => ?_
  obtain ⟨x, rfl⟩ := (j μm hR hμ hc hi).surjective e
  exact ih x

theorem induction_ι₂ {p : H μm hR hμ hc hi → H μm hR hμ hc hi → Prop} (u v : H μm hR hμ hc hi)
    (hp : _root_.IsClosed {w : H μm hR hμ hc hi × H μm hR hμ hc hi | p w.1 w.2})
    (ih : ∀ x y : Hq μm hR hμ hc hi, p (ι μm hR hμ hc hi x) (ι μm hR hμ hc hi y)) : p u v := by
  refine Completion.induction_on₂ u v hp fun e f => ?_
  obtain ⟨x, rfl⟩ := (j μm hR hμ hc hi).surjective e
  obtain ⟨y, rfl⟩ := (j μm hR hμ hc hi).surjective f
  exact ih x y

/-! ## B1 — the one-step operator on `E`, then on all of `H` -/

/-- The one-step translation transported to the fresh carrier. -/
noncomputable def UE : E μm hR hμ hc hi →ₗ[ℝ] E μm hR hμ hc hi :=
  ((j μm hR hμ hc hi).toLinearMap.comp (TnQ μm hR hμ hc hi 1)).comp (j μm hR hμ hc hi).symm.toLinearMap

theorem UE_apply (x : Hq μm hR hμ hc hi) :
    UE μm hR hμ hc hi (j μm hR hμ hc hi x) = j μm hR hμ hc hi (TnQ μm hR hμ hc hi 1 x) := rfl

theorem norm_UE_le (y : E μm hR hμ hc hi) : ‖UE μm hR hμ hc hi y‖ ≤ ‖y‖ := by
  obtain ⟨x, rfl⟩ := (j μm hR hμ hc hi).surjective y
  rw [UE_apply]
  have h := Bq_TnQ_le μm hR hμ hc hi 1 x
  rw [← norm_j_sq, ← norm_j_sq] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The one-step operator on the fresh carrier, as a continuous linear map of norm at most one. -/
noncomputable def UEL : E μm hR hμ hc hi →L[ℝ] E μm hR hμ hc hi :=
  (UE μm hR hμ hc hi).mkContinuous 1 fun y => by rw [one_mul]; exact norm_UE_le μm hR hμ hc hi y

theorem UEL_apply (y : E μm hR hμ hc hi) : UEL μm hR hμ hc hi y = UE μm hR hμ hc hi y := rfl

/-- **B1.** The one-step operator on the whole completion, by continuous extension. -/
noncomputable def T : H μm hR hμ hc hi →L[ℝ] H μm hR hμ hc hi :=
  ((Completion.toComplL : E μm hR hμ hc hi →L[ℝ] H μm hR hμ hc hi).comp (UEL μm hR hμ hc hi)).extend
    (Completion.toComplL : E μm hR hμ hc hi →L[ℝ] H μm hR hμ hc hi)
    Completion.denseRange_coe (Completion.isUniformInducing_coe _)

theorem T_coe (y : E μm hR hμ hc hi) :
    T μm hR hμ hc hi (y : H μm hR hμ hc hi) = ((UE μm hR hμ hc hi y : E μm hR hμ hc hi) : H μm hR hμ hc hi) :=
  ContinuousLinearMap.extend_eq _ _ _ _ y

/-- `T` intertwines the embedding with the one-step translation of Stone 69. -/
theorem T_ι (x : Hq μm hR hμ hc hi) :
    T μm hR hμ hc hi (ι μm hR hμ hc hi x) = ι μm hR hμ hc hi (TnQ μm hR hμ hc hi 1 x) := by
  rw [ι_apply, T_coe, UE_apply, ι_apply]

/-- Uniqueness: any continuous linear map agreeing with `T` on the range of `ι` is `T`. -/
theorem T_unique (S : H μm hR hμ hc hi →L[ℝ] H μm hR hμ hc hi)
    (hS : ∀ x, S (ι μm hR hμ hc hi x) = ι μm hR hμ hc hi (TnQ μm hR hμ hc hi 1 x)) :
    S = T μm hR hμ hc hi := by
  refine ContinuousLinearMap.ext fun u => ?_
  have h : dist (S u) (T μm hR hμ hc hi u) = 0 := by
    refine induction_ι μm hR hμ hc hi (p := fun u => dist (S u) (T μm hR hμ hc hi u) = 0) u
      (isClosed_eq (S.continuous.dist (T μm hR hμ hc hi).continuous) continuous_const) fun x => ?_
    show dist (S (ι μm hR hμ hc hi x)) (T μm hR hμ hc hi (ι μm hR hμ hc hi x)) = 0
    rw [hS x, T_ι, dist_self]
  exact dist_eq_zero.mp h

/-- Powers of `T` intertwine the `n`-step translations, including `n = 0`. -/
theorem pow_T_ι (n : ℕ) (x : Hq μm hR hμ hc hi) :
    (T μm hR hμ hc hi ^ n) (ι μm hR hμ hc hi x) = ι μm hR hμ hc hi (TnQ μm hR hμ hc hi n x) := by
  induction n with
  | zero => rw [pow_zero, ContinuousLinearMap.one_apply, TnQ_zero, LinearMap.id_apply]
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, T_ι, TnQ_TnQ, add_comm]

theorem norm_T_apply_le (u : H μm hR hμ hc hi) : ‖T μm hR hμ hc hi u‖ ≤ ‖u‖ := by
  refine induction_ι μm hR hμ hc hi (p := fun u => ‖T μm hR hμ hc hi u‖ ≤ ‖u‖) u
    (isClosed_le (T μm hR hμ hc hi).continuous.norm continuous_norm) fun x => ?_
  show ‖T μm hR hμ hc hi (ι μm hR hμ hc hi x)‖ ≤ ‖ι μm hR hμ hc hi x‖
  rw [T_ι, ι_apply, ι_apply, Completion.norm_coe, Completion.norm_coe]
  exact norm_UE_le μm hR hμ hc hi _

/-- `‖T‖ ≤ 1`. -/
theorem opNorm_T_le : ‖T μm hR hμ hc hi‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by rw [one_mul]; exact norm_T_apply_le μm hR hμ hc hi u

/-! ## B2 — symmetry -/

theorem inner_T (u v : H μm hR hμ hc hi) : ⟪T μm hR hμ hc hi u, v⟫_ℝ = ⟪u, T μm hR hμ hc hi v⟫_ℝ := by
  refine induction_ι₂ μm hR hμ hc hi (p := fun u v => ⟪T μm hR hμ hc hi u, v⟫_ℝ = ⟪u, T μm hR hμ hc hi v⟫_ℝ) u v ?_ fun x y => ?_
  · exact isClosed_eq (((T μm hR hμ hc hi).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((T μm hR hμ hc hi).continuous.comp continuous_snd))
  · show ⟪T μm hR hμ hc hi (ι μm hR hμ hc hi x), ι μm hR hμ hc hi y⟫_ℝ =
      ⟪ι μm hR hμ hc hi x, T μm hR hμ hc hi (ι μm hR hμ hc hi y)⟫_ℝ
    rw [T_ι, T_ι, inner_ι, inner_ι]
    exact Bq_TnQ_left μm hR hμ hc hi 1 x y

theorem isSymmetric_T : (T μm hR hμ hc hi : H μm hR hμ hc hi →ₗ[ℝ] H μm hR hμ hc hi).IsSymmetric :=
  fun u v => inner_T μm hR hμ hc hi u v

/-- `T` is self-adjoint on the Hilbert space `H`. -/
theorem isSelfAdjoint_T : IsSelfAdjoint (T μm hR hμ hc hi) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_T μm hR hμ hc hi)

/-- The two-step diagonal is the square of the one-step norm; this says nothing about `⟪Tu, u⟫`. -/
theorem inner_T_sq_self (u : H μm hR hμ hc hi) :
    ⟪(T μm hR hμ hc hi ^ 2) u, u⟫_ℝ = ‖T μm hR hμ hc hi u‖ ^ 2 := by
  rw [pow_two, ContinuousLinearMap.mul_apply, inner_T, real_inner_self_eq_norm_sq]

theorem inner_T_sq_self_nonneg (u : H μm hR hμ hc hi) : 0 ≤ ⟪(T μm hR hμ hc hi ^ 2) u, u⟫_ℝ := by
  rw [inner_T_sq_self]; positivity

/-! ## C — the vacuum vector and the projection onto constants -/

/-- The class of the constant `1`, embedded in `H`. -/
noncomputable def ω : H μm hR hμ hc hi := ι μm hR hμ hc hi (Ω₀ μm hR hμ hc hi)

theorem inner_ω_ι (x : Hq μm hR hμ hc hi) : ⟪ω μm hR hμ hc hi, ι μm hR hμ hc hi x⟫_ℝ = mq μm hR hμ hc hi x := by
  rw [ω, inner_ι, Bq_Ω₀_left]

theorem norm_ω : ‖ω μm hR hμ hc hi‖ = 1 := by
  have h0 : ⟪ω μm hR hμ hc hi, ω μm hR hμ hc hi⟫_ℝ = 1 := by
    rw [ω, inner_ι, Bq_Ω₀_left, mq_Ω₀]
  have h : ‖ω μm hR hμ hc hi‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h0]
  have h1 : (‖ω μm hR hμ hc hi‖ - 1) * (‖ω μm hR hμ hc hi‖ + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linarith
  · linarith [norm_nonneg (ω μm hR hμ hc hi)]

theorem T_ω : T μm hR hμ hc hi (ω μm hR hμ hc hi) = ω μm hR hμ hc hi := by
  rw [ω, T_ι, TnQ_Ω₀]

theorem pow_T_ω (n : ℕ) : (T μm hR hμ hc hi ^ n) (ω μm hR hμ hc hi) = ω μm hR hμ hc hi := by
  rw [ω, pow_T_ι, TnQ_Ω₀]

/-- The mean functional on `H`: `u ↦ ⟪ω, u⟫`. -/
noncomputable def M : H μm hR hμ hc hi →L[ℝ] ℝ := innerSL ℝ (ω μm hR hμ hc hi)

theorem M_apply (u : H μm hR hμ hc hi) : M μm hR hμ hc hi u = ⟪ω μm hR hμ hc hi, u⟫_ℝ := rfl

theorem M_ι (x : Hq μm hR hμ hc hi) : M μm hR hμ hc hi (ι μm hR hμ hc hi x) = mq μm hR hμ hc hi x :=
  inner_ω_ι μm hR hμ hc hi x

theorem M_ω : M μm hR hμ hc hi (ω μm hR hμ hc hi) = 1 := by
  rw [M_apply, real_inner_self_eq_norm_sq, norm_ω, one_pow]

/-- The projection onto the constants: `u ↦ ⟪ω, u⟫ • ω`. -/
noncomputable def PH : H μm hR hμ hc hi →L[ℝ] H μm hR hμ hc hi :=
  (M μm hR hμ hc hi).smulRight (ω μm hR hμ hc hi)

theorem PH_apply (u : H μm hR hμ hc hi) : PH μm hR hμ hc hi u = ⟪ω μm hR hμ hc hi, u⟫_ℝ • ω μm hR hμ hc hi := rfl

theorem PH_ι (x : Hq μm hR hμ hc hi) : PH μm hR hμ hc hi (ι μm hR hμ hc hi x) = ι μm hR hμ hc hi (S69.P μm hR hμ hc hi x) := by
  rw [PH_apply, inner_ω_ι, S69.P_apply, _root_.map_smul, ω]

theorem PH_ω : PH μm hR hμ hc hi (ω μm hR hμ hc hi) = ω μm hR hμ hc hi := by
  rw [PH_apply, ← M_apply, M_ω, one_smul]

theorem PH_smul_ω (a : ℝ) : PH μm hR hμ hc hi (a • ω μm hR hμ hc hi) = a • ω μm hR hμ hc hi := by
  rw [_root_.map_smul, PH_ω]

theorem PH_PH (u : H μm hR hμ hc hi) : PH μm hR hμ hc hi (PH μm hR hμ hc hi u) = PH μm hR hμ hc hi u := by
  rw [PH_apply μm hR hμ hc hi u, PH_smul_ω]

theorem inner_PH_left (u v : H μm hR hμ hc hi) :
    ⟪PH μm hR hμ hc hi u, v⟫_ℝ = ⟪ω μm hR hμ hc hi, u⟫_ℝ * ⟪ω μm hR hμ hc hi, v⟫_ℝ := by
  rw [PH_apply, inner_smul_left, RCLike.conj_to_real]

theorem inner_PH (u v : H μm hR hμ hc hi) :
    ⟪PH μm hR hμ hc hi u, v⟫_ℝ = ⟪u, PH μm hR hμ hc hi v⟫_ℝ := by
  rw [inner_PH_left, real_inner_comm (PH μm hR hμ hc hi v) u, inner_PH_left, mul_comm]

theorem isSelfAdjoint_PH : IsSelfAdjoint (PH μm hR hμ hc hi) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v => inner_PH μm hR hμ hc hi u v

theorem T_PH (u : H μm hR hμ hc hi) : T μm hR hμ hc hi (PH μm hR hμ hc hi u) = PH μm hR hμ hc hi u := by
  rw [PH_apply, _root_.map_smul, T_ω]

theorem PH_T (u : H μm hR hμ hc hi) : PH μm hR hμ hc hi (T μm hR hμ hc hi u) = PH μm hR hμ hc hi u := by
  rw [PH_apply, PH_apply, ← inner_T, T_ω]

theorem pow_T_PH (n : ℕ) (u : H μm hR hμ hc hi) :
    (T μm hR hμ hc hi ^ n) (PH μm hR hμ hc hi u) = PH μm hR hμ hc hi u := by
  rw [PH_apply, _root_.map_smul, pow_T_ω]

theorem PH_pow_T (n : ℕ) (u : H μm hR hμ hc hi) :
    PH μm hR hμ hc hi ((T μm hR hμ hc hi ^ n) u) = PH μm hR hμ hc hi u := by
  induction n with
  | zero => rw [pow_zero, ContinuousLinearMap.one_apply]
  | succ n ih => rw [pow_succ', ContinuousLinearMap.mul_apply, PH_T, ih]

/-- Every output is a multiple of `ω`. The converse follows from `PH_smul_ω`. -/
theorem PH_mem_range (u : H μm hR hμ hc hi) : ∃ a : ℝ, PH μm hR hμ hc hi u = a • ω μm hR hμ hc hi :=
  ⟨_, PH_apply μm hR hμ hc hi u⟩

theorem ω_ne_zero : ω μm hR hμ hc hi ≠ 0 := by
  intro h; have := norm_ω μm hR hμ hc hi; rw [h, norm_zero] at this; exact zero_ne_one this

theorem PH_eq_zero_iff (u : H μm hR hμ hc hi) : PH μm hR hμ hc hi u = 0 ↔ ⟪ω μm hR hμ hc hi, u⟫_ℝ = 0 := by
  rw [PH_apply, smul_eq_zero]; exact or_iff_left (ω_ne_zero μm hR hμ hc hi)

theorem inner_sub_PH_PH (u v : H μm hR hμ hc hi) :
    ⟪u - PH μm hR hμ hc hi u, PH μm hR hμ hc hi v⟫_ℝ = 0 := by
  rw [inner_sub_left, inner_PH, PH_PH, sub_self]

/-- Pythagoras for the projection onto constants. -/
theorem norm_sq_eq_PH (u : H μm hR hμ hc hi) :
    ‖u‖ ^ 2 = ‖PH μm hR hμ hc hi u‖ ^ 2 + ‖u - PH μm hR hμ hc hi u‖ ^ 2 := by
  have h := norm_add_sq_real (PH μm hR hμ hc hi u) (u - PH μm hR hμ hc hi u)
  rw [add_sub_cancel, real_inner_comm, inner_sub_PH_PH, mul_zero, add_zero] at h
  exact h

theorem norm_sub_PH_le (u : H μm hR hμ hc hi) : ‖u - PH μm hR hμ hc hi u‖ ≤ ‖u‖ := by
  have h := norm_sq_eq_PH μm hR hμ hc hi u
  have : ‖u - PH μm hR hμ hc hi u‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖PH μm hR hμ hc hi u‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

theorem norm_PH_le (u : H μm hR hμ hc hi) : ‖PH μm hR hμ hc hi u‖ ≤ ‖u‖ := by
  have h := norm_sq_eq_PH μm hR hμ hc hi u
  have : ‖PH μm hR hμ hc hi u‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u - PH μm hR hμ hc hi u‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

/-! ## D — the quantitative bounds on all of `H` -/

/-- **D1 on the dense range.** -/
theorem norm_pow_T_sub_PH_ι (n : ℕ) (y : Hq μm hR hμ hc hi) :
    ‖(T μm hR hμ hc hi ^ n) (ι μm hR hμ hc hi y) - PH μm hR hμ hc hi (ι μm hR hμ hc hi y)‖ ≤
      S67.q β ^ n * ‖ι μm hR hμ hc hi y - PH μm hR hμ hc hi (ι μm hR hμ hc hi y)‖ := by
  rw [pow_T_ι, PH_ι, ← _root_.map_sub, ← _root_.map_sub, TnQ_sub_P]
  have hb := Bq_TnQ_le_pow μm hR hμ hc hi n (mq_sub_P μm hR hμ hc hi y)
  rw [← norm_ι_sq, ← norm_ι_sq, ← pow_mul, mul_comm 2 n, pow_mul, ← mul_pow] at hb
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (pow_nonneg (S67.q_nonneg hR.hβ) n) (norm_nonneg _)) two_ne_zero).mp hb

/-- **D1.** For every `u : H` and every `n`, `‖Tⁿu − Pu‖ ≤ qⁿ ‖u − Pu‖`. -/
theorem norm_pow_T_sub_PH_le (n : ℕ) (u : H μm hR hμ hc hi) :
    ‖(T μm hR hμ hc hi ^ n) u - PH μm hR hμ hc hi u‖ ≤
      S67.q β ^ n * ‖u - PH μm hR hμ hc hi u‖ := by
  refine induction_ι μm hR hμ hc hi (p := fun u => ‖(T μm hR hμ hc hi ^ n) u - PH μm hR hμ hc hi u‖ ≤
      S67.q β ^ n * ‖u - PH μm hR hμ hc hi u‖) u ?_ (norm_pow_T_sub_PH_ι μm hR hμ hc hi n)
  exact isClosed_le (((T μm hR hμ hc hi ^ n).continuous.sub (PH μm hR hμ hc hi).continuous).norm)
    (continuous_const.mul ((continuous_id.sub (PH μm hR hμ hc hi).continuous).norm))

/-- **D2.** In operator norm, `‖Tⁿ − P‖ ≤ qⁿ`. -/
theorem opNorm_pow_T_sub_PH_le (n : ℕ) :
    ‖T μm hR hμ hc hi ^ n - PH μm hR hμ hc hi‖ ≤ S67.q β ^ n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (S67.q_nonneg hR.hβ) n) fun u => ?_
  rw [ContinuousLinearMap.sub_apply]
  exact (norm_pow_T_sub_PH_le μm hR hμ hc hi n u).trans
    (mul_le_mul_of_nonneg_left (norm_sub_PH_le μm hR hμ hc hi u) (pow_nonneg (S67.q_nonneg hR.hβ) n))

/-- **D2.** `Tⁿ → P` in operator norm. -/
theorem tendsto_pow_T :
    Filter.Tendsto (fun n : ℕ => T μm hR hμ hc hi ^ n) Filter.atTop (nhds (PH μm hR hμ hc hi)) := by
  refine (Metric.tendsto_atTop (α := H μm hR hμ hc hi →L[ℝ] H μm hR hμ hc hi) (β := ℕ)
    (u := fun n : ℕ => T μm hR hμ hc hi ^ n) (a := PH μm hR hμ hc hi)).mpr fun ε hε => ?_
  have hq := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (S67.q_nonneg hR.hβ) (S67.q_lt_one hR.hsmall)) ε hε
  obtain ⟨N, hN⟩ := hq
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (S67.q_nonneg hR.hβ) n)] at h1
  exact (dist_eq_norm (T μm hR hμ hc hi ^ n) (PH μm hR hμ hc hi)).trans_lt
    (lt_of_le_of_lt (opNorm_pow_T_sub_PH_le μm hR hμ hc hi n) h1)

/-- When the rate vanishes, the step is the projection. -/
theorem T_eq_PH_of_q_zero (hq : S67.q β = 0) : T μm hR hμ hc hi = PH μm hR hμ hc hi := by
  have h := opNorm_pow_T_sub_PH_le μm hR hμ hc hi 1
  rw [pow_one, pow_one, hq] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg (T μm hR hμ hc hi - PH μm hR hμ hc hi))))

/-- **D3.** Stability of the fixed-point equation: `(1 − qᵏ) ‖u − Pu‖ ≤ ‖Tᵏu − u‖`. -/
theorem norm_sub_PH_le_norm_pow_T_sub (k : ℕ) (u : H μm hR hμ hc hi) :
    (1 - S67.q β ^ k) * ‖u - PH μm hR hμ hc hi u‖ ≤ ‖(T μm hR hμ hc hi ^ k) u - u‖ := by
  have h1 : u - PH μm hR hμ hc hi u =
      (u - (T μm hR hμ hc hi ^ k) u) + ((T μm hR hμ hc hi ^ k) u - PH μm hR hμ hc hi u) := by abel
  have h2 := norm_add_le (u - (T μm hR hμ hc hi ^ k) u) ((T μm hR hμ hc hi ^ k) u - PH μm hR hμ hc hi u)
  rw [← h1, norm_sub_rev u ((T μm hR hμ hc hi ^ k) u)] at h2
  have h3 := norm_pow_T_sub_PH_le μm hR hμ hc hi k u
  nlinarith

/-- **D3.** A point fixed by a positive power of `T` is its projection, and conversely. -/
theorem pow_T_eq_self_iff {k : ℕ} (hk : 1 ≤ k) (u : H μm hR hμ hc hi) :
    (T μm hR hμ hc hi ^ k) u = u ↔ u = PH μm hR hμ hc hi u := by
  constructor
  · intro h
    have hb := norm_sub_PH_le_norm_pow_T_sub μm hR hμ hc hi k u
    rw [h, sub_self, norm_zero] at hb
    have hq : S67.q β ^ k < 1 :=
      pow_lt_one₀ (S67.q_nonneg hR.hβ) (S67.q_lt_one hR.hsmall) (by omega)
    have h0 : ‖u - PH μm hR hμ hc hi u‖ = 0 := by
      have := mul_nonneg (sub_nonneg.mpr hq.le) (norm_nonneg (u - PH μm hR hμ hc hi u))
      nlinarith [norm_nonneg (u - PH μm hR hμ hc hi u)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0))
  · intro h; rw [h, pow_T_PH]

end

end LatticeGauge.LocalLimit.Ext.W66.S70

#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.E
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.instAddCommGroupE
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.instModuleE
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.j
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.j_symm_apply
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.j_apply_symm
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.core
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.instNormedAddCommGroupE
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.instInnerProductSpaceE
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.inner_j
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_j_sq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.H
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.ι
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.ι_apply
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.inner_ι
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_ι_sq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_ι
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.dist_ι_sq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.ι_injective
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.denseRange_ι
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.induction_ι
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.induction_ι₂
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.UE
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.UE_apply
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_UE_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.UEL
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.UEL_apply
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.T
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.T_coe
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.T_ι
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.T_unique
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.pow_T_ι
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_T_apply_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.opNorm_T_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.inner_T
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.isSymmetric_T
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.isSelfAdjoint_T
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.inner_T_sq_self
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.inner_T_sq_self_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.ω
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.inner_ω_ι
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_ω
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.T_ω
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.pow_T_ω
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.M
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.M_apply
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.M_ι
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.M_ω
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.PH
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.PH_apply
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.PH_ι
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.PH_ω
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.PH_smul_ω
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.PH_PH
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.inner_PH_left
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.inner_PH
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.isSelfAdjoint_PH
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.T_PH
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.PH_T
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.pow_T_PH
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.PH_pow_T
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.PH_mem_range
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.ω_ne_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.PH_eq_zero_iff
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.inner_sub_PH_PH
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_sq_eq_PH
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_sub_PH_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_PH_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_pow_T_sub_PH_ι
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_pow_T_sub_PH_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.opNorm_pow_T_sub_PH_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.tendsto_pow_T
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.T_eq_PH_of_q_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_sub_PH_le_norm_pow_T_sub
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.pow_T_eq_self_iff
