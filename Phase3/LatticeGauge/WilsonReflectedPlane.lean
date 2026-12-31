/-
# Stone 70 (E–F) — Plane density, the diagonal test and equality after one step

Scientific architecture: GPT Astra / Can. Construction: Fable (promoted from 70-A).
Human coordination: Jucelha Carvalho.
Base: commit 121378ea4a976be432efdc514d3e304ac1da7203 (Version 69).

In the real Hilbert space of A–D, the predictors of Stone 68 approximate Jf with
error at most 2 C |s| qʳ. The images of bounded local plane observables are
dense in H. For plane g, the squared norm of Jg equals the integral of g².
This formula does not identify H with the full configuration L² space.

The step equals PH exactly when every local plane diagonal equals the square of its
mean. The argument uses density, continuity and symmetry. For k ≥ 1, equality after
k steps is equivalent to equality after one. Equal projections suffice for an upper
bound on the distance; this alone does not give a pair surviving the first step.
-/
import LatticeGauge.WilsonReflectedHilbert

open MeasureTheory
open scoped InnerProductSpace
open UniformSpace

namespace LatticeGauge.LocalLimit.Ext.W66.S70
open S69 S68

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm] [μm.IsInvInvariant]
variable {β : ℝ} {χ : G → ℝ} (hR : Regime β χ) {μ : Measure (Ω G)}
variable (hμ : HasLocalLaw μm β χ μ) (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)

/-! ## E1 — the plane predictors approximate every vector of the dense range -/

/-- The map from observables to H factors through the quotient via J f = ι (cls f). -/
noncomputable def J (f : V G) : H μm hR hμ hc hi := ι μm hR hμ hc hi (cls μm hR hμ hc hi f)

theorem J_sub (f g : V G) : J μm hR hμ hc hi f - J μm hR hμ hc hi g = J μm hR hμ hc hi (f - g) := by
  unfold J; rw [← map_sub, cls_def, cls_def, cls_def, ← Submodule.Quotient.mk_sub]

theorem norm_J_sq (f : V G) : ‖J μm hR hμ hc hi f‖ ^ 2 = B μ f.1 f.1 := by
  rw [J, norm_ι_sq, Bq_cls]

theorem inner_J (f g : V G) : ⟪J μm hR hμ hc hi f, J μm hR hμ hc hi g⟫_ℝ = B μ f.1 g.1 := by
  rw [J, J, inner_ι, Bq_cls]

/-- The plane predictor of Stone 68 at depth `r`, as an element of `V G`. -/
noncomputable def hrV (r : ℕ) {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ}
    (hf : IsLocal f s C) : V G :=
  ⟨hr μm β χ r s f, planeSupp r s, C, (plane_planeSupp r s).pos, isLocal_hr μm hR r hs hf⟩

omit [μm.IsInvInvariant] in
theorem hrV_plane (r : ℕ) {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    ∃ t D, Plane t ∧ IsLocal (hrV μm hR r hs hf).1 t D :=
  ⟨planeSupp r s, C, plane_planeSupp r s, isLocal_hr μm hR r hs hf⟩

/-- **E1.** `‖Jf − Jgᵣ‖ ≤ ε β C s r = 2 C |s| qʳ`. -/
theorem norm_J_sub_hrV_le (r : ℕ) {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ}
    (hf : IsLocal f s C) :
    ‖J μm hR hμ hc hi ⟨f, s, C, hs, hf⟩ - J μm hR hμ hc hi (hrV μm hR r hs hf)‖ ≤ ε β C s r := by
  rw [J_sub]
  have hb := risk_hr_sub_L_le μm hR hμ hc hi r hs hf
  rw [risk_sub_L μm hR hμ hc hi hs hf (isLocal_hr μm hR r hs hf) (plane_planeSupp r s)] at hb
  have hsq : ‖J μm hR hμ hc hi (⟨f, s, C, hs, hf⟩ - hrV μm hR r hs hf)‖ ^ 2 ≤ ε β C s r ^ 2 := by
    rw [norm_J_sq]; exact hb
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (ε_nonneg hR.hβ hf.nonneg s r) two_ne_zero).mp hsq

/-- The predictors converge to `Jf` in `H`. -/
theorem tendsto_J_hrV {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    Filter.Tendsto (fun r : ℕ => J μm hR hμ hc hi (hrV μm hR r hs hf)) Filter.atTop
      (nhds (J μm hR hμ hc hi ⟨f, s, C, hs, hf⟩)) := by
  have hε : Filter.Tendsto (fun r : ℕ => ε β C s r) Filter.atTop (nhds 0) := by
    have : (fun r : ℕ => ε β C s r) = fun r => (2 * C * (s.card : ℝ)) * S67.q β ^ r := by
      funext r; unfold ε; ring
    rw [this]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (S67.q_nonneg hR.hβ) (S67.q_lt_one hR.hsmall)).const_mul (2 * C * (s.card : ℝ))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun r => norm_nonneg _)
    (fun r => (norm_sub_rev _ _).trans_le (norm_J_sub_hrV_le μm hR hμ hc hi r hs hf)) hε

/-! ## E2 — the plane observables are dense in `H` -/

/-- The image under J of the local plane observables. -/
def planeSet : Set (H μm hR hμ hc hi) :=
  {u | ∃ g : V G, (∃ t D, Plane t ∧ IsLocal g.1 t D) ∧ u = J μm hR hμ hc hi g}

theorem J_mem_closure_planeSet (f : V G) : J μm hR hμ hc hi f ∈ closure (planeSet μm hR hμ hc hi) := by
  obtain ⟨s, C, hs, hf⟩ := f.2
  have hf' : (⟨f.1, s, C, hs, hf⟩ : V G) = f := Subtype.ext rfl
  rw [← hf']
  refine mem_closure_of_tendsto (tendsto_J_hrV μm hR hμ hc hi hs hf) (Filter.Eventually.of_forall fun r => ?_)
  exact ⟨hrV μm hR r hs hf, hrV_plane μm hR r hs hf, rfl⟩

/-- **E2.** The images of local plane observables are dense in `H`. -/
theorem dense_planeSet : Dense (planeSet μm hR hμ hc hi) := by
  intro u
  have hι : ∀ x : Hq μm hR hμ hc hi, ι μm hR hμ hc hi x ∈ closure (planeSet μm hR hμ hc hi) := by
    intro x; obtain ⟨f, rfl⟩ := cls_surjective μm hR hμ hc hi x
    exact J_mem_closure_planeSet μm hR hμ hc hi f
  exact induction_ι μm hR hμ hc hi u isClosed_closure hι

/-- For a plane observable the reflected form is the plain `L²` pairing. -/
theorem norm_J_sq_plane {g : V G} {t : Finset ZLink} {D : ℝ} (hg : IsLocal g.1 t D) (ht : Plane t) :
    ‖J μm hR hμ hc hi g‖ ^ 2 = ∫ U, g.1 U ^ 2 ∂μ := by
  rw [norm_J_sq, B_plane_right μ g.1 hg ht]
  congr 1; funext U; ring

/-- A vector orthogonal to every plane image is zero. -/
theorem eq_zero_of_inner_planeSet (u : H μm hR hμ hc hi)
    (h : ∀ g : V G, (∃ t D, Plane t ∧ IsLocal g.1 t D) → ⟪u, J μm hR hμ hc hi g⟫_ℝ = 0) : u = 0 := by
  have hall : ∀ v : H μm hR hμ hc hi, ⟪u, v⟫_ℝ = 0 := by
    intro v
    have hcl : _root_.IsClosed {v : H μm hR hμ hc hi | ⟪u, v⟫_ℝ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    refine closure_minimal ?_ hcl (dense_planeSet μm hR hμ hc hi v)
    rintro w ⟨g, hg, rfl⟩; exact h g hg
  exact inner_self_eq_zero.mp (hall u)

/-! ## F1 — the detector: `T = PH` iff every plane observable has zero connected reflected diagonal -/

/-- The reading of the detector in the model: `⟪T(Jg), Jg⟫ = ∫ (Tn 1 g) · g dμ` for plane `g`. -/
theorem inner_T_J_plane {g : V G} {t : Finset ZLink} {D : ℝ} (hg : IsLocal g.1 t D) (ht : Plane t) :
    ⟪T μm hR hμ hc hi (J μm hR hμ hc hi g), J μm hR hμ hc hi g⟫_ℝ = ∫ U, Tn 1 g.1 U * g.1 U ∂μ := by
  rw [J, T_ι, TnQ_cls, inner_ι, Bq_cls, TnV_val, B_plane_right μ _ hg ht]

theorem inner_T_J (g : V G) :
    ⟪T μm hR hμ hc hi (J μm hR hμ hc hi g), J μm hR hμ hc hi g⟫_ℝ = B μ (Tn 1 g.1) g.1 := by
  rw [J, T_ι, TnQ_cls, inner_ι, Bq_cls, TnV_val]

theorem inner_PH_J (g : V G) :
    ⟪PH μm hR hμ hc hi (J μm hR hμ hc hi g), J μm hR hμ hc hi g⟫_ℝ = (∫ U, g.1 U ∂μ) ^ 2 := by
  rw [inner_PH_left, J, inner_ω_ι, mq_cls, sq]

/-- A symmetric continuous linear map vanishes if its diagonal vanishes on a dense set. -/
theorem sub_eq_zero_of_diag (D₀ : H μm hR hμ hc hi →L[ℝ] H μm hR hμ hc hi)
    (symm : ∀ x y, ⟪D₀ x, y⟫_ℝ = ⟪x, D₀ y⟫_ℝ) (s : Set (H μm hR hμ hc hi)) (hd : Dense s)
    (hz : ∀ x ∈ s, ⟪D₀ x, x⟫_ℝ = 0) : D₀ = 0 := by
  have h : ∀ x, ⟪D₀ x, x⟫_ℝ = 0 := by
    have closed : _root_.IsClosed {x : H μm hR hμ hc hi | ⟪D₀ x, x⟫_ℝ = 0} :=
      isClosed_eq (D₀.continuous.inner continuous_id) continuous_const
    intro x
    exact closure_minimal (fun x hx => hz x hx) closed (hd x)
  refine ContinuousLinearMap.ext fun x => ?_
  have a := h (x + D₀ x)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h x, h (D₀ x), symm (D₀ x) x] at a
  have b : ⟪D₀ x, D₀ x⟫_ℝ = 0 := by linarith
  simpa only [inner_self_eq_zero] using b

/-- **F1.** `T = PH` iff every local plane observable g satisfies `⟪T(Jg), Jg⟫ = (∫ g)²`. -/
theorem T_eq_PH_iff :
    T μm hR hμ hc hi = PH μm hR hμ hc hi ↔
      ∀ g : V G, (∃ t D, Plane t ∧ IsLocal g.1 t D) →
        ⟪T μm hR hμ hc hi (J μm hR hμ hc hi g), J μm hR hμ hc hi g⟫_ℝ = (∫ U, g.1 U ∂μ) ^ 2 := by
  constructor
  · intro h g _; rw [h, inner_PH_J]
  · intro h
    have hz : ∀ x ∈ planeSet μm hR hμ hc hi, ⟪(T μm hR hμ hc hi - PH μm hR hμ hc hi) x, x⟫_ℝ = 0 := by
      rintro x ⟨g, hg, rfl⟩
      rw [ContinuousLinearMap.sub_apply, inner_sub_left, h g hg, inner_PH_J, sub_self]
    have hsymm : ∀ x y, ⟪(T μm hR hμ hc hi - PH μm hR hμ hc hi) x, y⟫_ℝ =
        ⟪x, (T μm hR hμ hc hi - PH μm hR hμ hc hi) y⟫_ℝ := by
      intro x y
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, inner_sub_left, inner_sub_right,
        inner_T, inner_PH]
    exact sub_eq_zero.mp (sub_eq_zero_of_diag μm hR hμ hc hi _ hsymm _ (dense_planeSet μm hR hμ hc hi) hz)

/-- **F1, contrapositive.** `T ≠ PH` iff one plane observable has a nonzero connected diagonal. -/
theorem T_ne_PH_iff :
    T μm hR hμ hc hi ≠ PH μm hR hμ hc hi ↔
      ∃ g : V G, (∃ t D, Plane t ∧ IsLocal g.1 t D) ∧
        ⟪T μm hR hμ hc hi (J μm hR hμ hc hi g), J μm hR hμ hc hi g⟫_ℝ ≠ (∫ U, g.1 U ∂μ) ^ 2 := by
  rw [Ne, T_eq_PH_iff]; push_neg; rfl

/-! ## F2 — no delayed collisions -/

/-- If `T² z = 0` then `T z = 0` (symmetry alone). -/
theorem T_eq_zero_of_T_T_eq_zero (z : H μm hR hμ hc hi)
    (h : T μm hR hμ hc hi (T μm hR hμ hc hi z) = 0) : T μm hR hμ hc hi z = 0 := by
  have hz : ⟪T μm hR hμ hc hi z, T μm hR hμ hc hi z⟫_ℝ = 0 := by rw [inner_T, h, inner_zero_right]
  exact inner_self_eq_zero.mp hz

/-- **F2.** For `k ≥ 1`, `Tᵏx = Tᵏy ↔ Tx = Ty`: collisions cannot be delayed. -/
theorem pow_T_eq_iff (n : ℕ) (x y : H μm hR hμ hc hi) :
    (T μm hR hμ hc hi ^ (n + 1)) x = (T μm hR hμ hc hi ^ (n + 1)) y ↔
      T μm hR hμ hc hi x = T μm hR hμ hc hi y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    refine ⟨fun eq => ih.mp ?_, fun eq => congrArg (T μm hR hμ hc hi) (ih.mpr eq)⟩
    rw [← sub_eq_zero, ← _root_.map_sub, pow_succ', ContinuousLinearMap.mul_apply]
    apply T_eq_zero_of_T_T_eq_zero
    have h1 : T μm hR hμ hc hi (T μm hR hμ hc hi ((T μm hR hμ hc hi ^ n) (x - y))) =
        T μm hR hμ hc hi ((T μm hR hμ hc hi ^ (n + 1)) x) - T μm hR hμ hc hi ((T μm hR hμ hc hi ^ (n + 1)) y) := by
      simp only [pow_succ', ContinuousLinearMap.mul_apply, _root_.map_sub]
    rw [h1, eq, sub_self]

theorem pow_T_eq_iff' {k : ℕ} (hk : 1 ≤ k) (x y : H μm hR hμ hc hi) :
    (T μm hR hμ hc hi ^ k) x = (T μm hR hμ hc hi ^ k) y ↔ T μm hR hμ hc hi x = T μm hR hμ hc hi y := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact pow_T_eq_iff μm hR hμ hc hi n x y

/-- Equal projections imply geometric decay of the distance, even if it is already zero. -/
theorem norm_pow_T_sub_le_of_PH_eq (n : ℕ) (x y : H μm hR hμ hc hi)
    (h : PH μm hR hμ hc hi x = PH μm hR hμ hc hi y) :
    ‖(T μm hR hμ hc hi ^ n) x - (T μm hR hμ hc hi ^ n) y‖ ≤ S67.q β ^ n * ‖x - y‖ := by
  have hz : PH μm hR hμ hc hi (x - y) = 0 := by rw [map_sub, h, sub_self]
  have := norm_pow_T_sub_PH_le μm hR hμ hc hi n (x - y)
  rwa [hz, sub_zero, sub_zero, map_sub] at this

end LatticeGauge.LocalLimit.Ext.W66.S70

#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.J
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.J_sub
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_J_sq
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.inner_J
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.hrV
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.hrV_plane
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_J_sub_hrV_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.tendsto_J_hrV
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.planeSet
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.J_mem_closure_planeSet
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.dense_planeSet
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_J_sq_plane
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.eq_zero_of_inner_planeSet
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.inner_T_J_plane
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.inner_T_J
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.inner_PH_J
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.sub_eq_zero_of_diag
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.T_eq_PH_iff
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.T_ne_PH_iff
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.T_eq_zero_of_T_T_eq_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.pow_T_eq_iff
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.pow_T_eq_iff'
#print axioms LatticeGauge.LocalLimit.Ext.W66.S70.norm_pow_T_sub_le_of_PH_eq
