/-
# Stone 68 (III) — A finite photograph of the positive half with a uniform error

Scientific architecture: GPT Astra / Can (tape 68-A, feasibility; tape 68-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W68_Photo.lean`
(gate 68-A, 2026-12-22). Human coordination: Jucelha Carvalho. Base: commit cd862831c98d5bbab8413d2bd6f0c389a2825700
(Version 67).

## The question

How well does a finite plane observable predict the joint Wilson replacement of the strictly positive links around
a positive observable, uniformly in the exterior configuration?

## The statement

* **C1.** `A r s` is the set of strictly positive links of the `r`-layer region `inside r s` of Stone 67 (II);
  `Kp = KΛ (blockOf (A r s))` and `Km = KΛ (ρ ∘ blockOf (A r s))` are the positive and the reflected (negative)
  kernels; `planeOnly U` keeps the plane and sets every other link to `1`; `splice U` keeps the closed negative
  half and sets the strictly positive links to `1`; `hr r s f U = Kp f (planeOnly U)` is the plane predictor;
  `ε β C s r = 2 C |s| q(β)^r` with `q` of Stone 67 (I). `planeOnly (θ U) = planeOnly U`.
* **C2 (signed estimate).** For every finite `s` (positivity not needed here), `IsLocal f s C` and every `U`:
  `|Kp f U − Kp f (splice U)| ≤ ε` (`Kp_sub_splice_le`), by `pair_directed` and `gap_le_of_abs` of Stone 67:
  every link of `inside r s` is either in the positive block or a link where `U` and `splice U` agree. For a
  positive support `Pos s`, the kernel reads only nonnegative links outside the block, where `splice U` and
  `planeOnly U` coincide (`Kp_splice_eq_planeOnly`, by the nonnegative star of Stone 68 (I)); hence
  **`|Kp f U − hr f U| ≤ ε`** (`Kp_sub_hr_le`). The predictor is local on the plane with the bound of `f`
  (`isLocal_hr`, support `planeSupp r s`), fixed by `Θ` (`Θ_hr`); a plane observable is fixed by both kernels
  (`Kp_of_plane`, `Km_of_plane`).
* **C3 (second estimate).** Under the hypotheses of Stone 68 (II), `Km (Θ f) U = Kp f (θ U)` (`Km_Θ`) and
  **`|Km (Θ f) U − hr f U| ≤ ε`** (`Km_Θ_sub_hr_le`).

## What is and is not claimed

Both estimates hold for every exterior `U`, with the constant `2 C |s| q^r` of Stone 67 (II) and the regime
`0 ≤ β ≤ 1/40000`; `ε = 0` when `s = ∅`, `C = 0`, or `β = 0` with `r ≥ 1` (`ε_zero_card`, `ε_beta_zero`).
`Kp f` itself is not claimed to depend on the plane only: the predictor is its evaluation at `planeOnly U`.
Comparing `U` directly with `planeOnly U` through the same-block estimate of Stone 67 is not available, since a
negative link of `inside r s` may lie outside the block where the two exteriors disagree; the splice avoids
this. The route adapts the prototype `C2_Costura.spliceEstimate` of the feasibility tape (abstract prototype,
not compiled by the coordination).
-/
import LatticeGauge.WilsonReflectionTransport

open MeasureTheory Finset

namespace LatticeGauge.LocalLimit.Ext.W66.S68

open S67

/-! ## C1 — the positive block and its kernels -/

/-- The strictly positive links of the `r`-layer region of `s`. -/
def A (r : ℕ) (s : Finset ZLink) : Finset ZLink := (inside r s).filter fun i => 0 < z i

theorem mem_A {r : ℕ} {s : Finset ZLink} {i : ZLink} : i ∈ A r s ↔ i ∈ inside r s ∧ 0 < z i := mem_filter

theorem pos_of_mem_range_A {r : ℕ} {s : Finset ZLink} {i : ZLink}
    (h : i ∈ Set.range (blockOf (A r s))) : 0 < z i := by
  rw [range_blockOf] at h; exact (mem_A.mp h).2

theorem not_mem_range_A_of_nonpos {r : ℕ} {s : Finset ZLink} {i : ZLink} (h : z i ≤ 0) :
    i ∉ Set.range (blockOf (A r s)) := fun hi => absurd (pos_of_mem_range_A hi) (not_lt.mpr h)

theorem mem_range_A_of_pos {r : ℕ} {s : Finset ZLink} {i : ZLink} (hi : i ∈ inside r s) (h : 0 < z i) :
    i ∈ Set.range (blockOf (A r s)) := mem_range_blockOf (mem_A.mpr ⟨hi, h⟩)

theorem neg_of_mem_range_ρA {r : ℕ} {s : Finset ZLink} {i : ZLink}
    (h : i ∈ Set.range (ρ ∘ blockOf (A r s))) : z i < 0 := by
  obtain ⟨j, rfl⟩ := h
  show z (ρ (blockOf (A r s) j)) < 0
  rw [z_ρ]; have := pos_of_mem_range_A ⟨j, rfl⟩; linarith

theorem not_mem_range_ρA_of_nonneg {r : ℕ} {s : Finset ZLink} {i : ZLink} (h : 0 ≤ z i) :
    i ∉ Set.range (ρ ∘ blockOf (A r s)) := fun hi => absurd (neg_of_mem_range_ρA hi) (not_lt.mpr h)

theorem injective_ρA (r : ℕ) (s : Finset ZLink) : Function.Injective (ρ ∘ blockOf (A r s)) :=
  ρ_injective.comp (blockOf_injective _)

/-- Every link read by the energy of the positive block is nonnegative. -/
theorem starΛ_A_nonneg (r : ℕ) (s : Finset ZLink) : ∀ l ∈ starΛ (blockOf (A r s)), 0 ≤ z l :=
  starΛ_nonneg fun i => pos_of_mem_range_A ⟨i, rfl⟩

section Kernels
variable {G : Type*} [Group G] [MeasurableSpace G] (μm : Measure G)

/-- The positive kernel: the joint Wilson replacement of `A r s`. -/
noncomputable def Kp (β : ℝ) (χ : G → ℝ) (r : ℕ) (s : Finset ZLink) (f : Ω G → ℝ) : Ω G → ℝ :=
  KΛ μm β χ (blockOf (A r s)) f

/-- The negative kernel: the joint Wilson replacement of the reflected block `ρ ∘ blockOf (A r s)`. -/
noncomputable def Km (β : ℝ) (χ : G → ℝ) (r : ℕ) (s : Finset ZLink) (g : Ω G → ℝ) : Ω G → ℝ :=
  KΛ μm β χ (ρ ∘ blockOf (A r s)) g

end Kernels

section Plane
variable {G : Type*} [Group G]

/-- Keep the plane, set every other link to `1`. -/
def planeOnly (U : Ω G) : Ω G := fun i => if z i = 0 then U i else 1

/-- Keep the closed negative half, set the strictly positive links to `1`. -/
def splice (U : Ω G) : Ω G := fun i => if z i ≤ 0 then U i else 1

end Plane

section Predictor
variable {G : Type*} [Group G] [MeasurableSpace G] (μm : Measure G)

/-- The plane predictor of `f` at resolution `r`. -/
noncomputable def hr (β : ℝ) (χ : G → ℝ) (r : ℕ) (s : Finset ZLink) (f : Ω G → ℝ) : Ω G → ℝ :=
  fun U => Kp μm β χ r s f (planeOnly U)

end Predictor

/-- The uniform error `ε = 2 C |s| q(β)^r`. -/
noncomputable def ε (β C : ℝ) (s : Finset ZLink) (r : ℕ) : ℝ := 2 * C * (s.card : ℝ) * S67.q β ^ r

theorem ε_nonneg {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C) (s : Finset ZLink) (r : ℕ) : 0 ≤ ε β C s r := by
  unfold ε
  have := S67.q_nonneg hβ
  positivity

theorem ε_zero_card {β C : ℝ} (r : ℕ) : ε β C ∅ r = 0 := by simp [ε]

theorem ε_beta_zero {C : ℝ} (s : Finset ZLink) {r : ℕ} (hr : 1 ≤ r) : ε 0 C s r = 0 := by
  unfold ε
  have : S67.q 0 = 0 := by simp [S67.q, S67.δ, S67.α]
  rw [this, zero_pow (by omega), mul_zero]

section Plane
variable {G : Type*} [Group G]

/-- `planeOnly` and `splice` agree on every nonnegative link. -/
theorem splice_eq_planeOnly_of_nonneg (U : Ω G) {l : ZLink} (h : 0 ≤ z l) : splice U l = planeOnly U l := by
  simp only [splice, planeOnly]
  by_cases h0 : z l = 0
  · simp [h0]
  · have : ¬ z l ≤ 0 := by omega
    simp [this, h0]

theorem splice_eq_of_nonpos (U : Ω G) {l : ZLink} (h : z l ≤ 0) : splice U l = U l := by simp [splice, h]

theorem planeOnly_eq_of_zero (U : Ω G) {l : ZLink} (h : z l = 0) : planeOnly U l = U l := by simp [planeOnly, h]

/-- The plane projection does not see the reflection. -/
theorem planeOnly_θ (U : Ω G) : planeOnly (θ U) = planeOnly U := by
  funext l
  simp only [planeOnly]
  split_ifs with h
  · exact θ_apply_of_z_zero U h
  · rfl

variable [MeasurableSpace G]

theorem measurable_planeOnly : Measurable (planeOnly (G := G)) := by
  refine measurable_pi_lambda _ fun l => ?_
  by_cases h : z l = 0
  · simp only [planeOnly, if_pos h]; exact measurable_pi_apply l
  · simp only [planeOnly, if_neg h]; exact measurable_const

theorem measurable_splice : Measurable (splice (G := G)) := by
  refine measurable_pi_lambda _ fun l => ?_
  by_cases h : z l ≤ 0
  · simp only [splice, if_pos h]; exact measurable_pi_apply l
  · simp only [splice, if_neg h]; exact measurable_const

end Plane

/-! ## C2 — the signed estimate against the splice -/

section Estimates
variable {G : Type*} [Group G] [MeasurableSpace G] (μm : Measure G) {β : ℝ} {χ : G → ℝ}

/-- The predictor does not see the reflection. -/
theorem hr_θ (r : ℕ) (s : Finset ZLink) (f : Ω G → ℝ) (U : Ω G) :
    hr μm β χ r s f (θ U) = hr μm β χ r s f U := by
  unfold hr; rw [planeOnly_θ]

theorem Θ_hr (r : ℕ) (s : Finset ZLink) (f : Ω G → ℝ) : Θ (hr μm β χ r s f) = hr μm β χ r s f := by
  funext U; exact hr_θ μm r s f U

/-- The plane support of the predictor. -/
def planeSupp (r : ℕ) (s : Finset ZLink) : Finset ZLink :=
  (s ∪ starΛ (blockOf (A r s))).filter fun l => z l = 0

theorem plane_planeSupp (r : ℕ) (s : Finset ZLink) : Plane (planeSupp r s) := fun _ hl =>
  (mem_filter.mp hl).2

/-- The support of `K₊ f`, all of it nonnegative. -/
theorem Kp_supp_nonneg (r : ℕ) {s : Finset ZLink} (hs : Pos s) :
    ∀ l ∈ (s ∪ starΛ (blockOf (A r s))).filter (fun l => l ∉ Set.range (blockOf (A r s))), 0 ≤ z l :=
  fun l hl => by
    rw [mem_filter] at hl
    rcases mem_union.mp hl.1 with h | h
    · exact hs l h
    · exact starΛ_A_nonneg r s l h


/-! ## C3 — the transport of the negative kernel -/

/-- **B applied to the positive block:** `K₋ (Θ f) U = K₊ f (θ U)`. -/
theorem Km_Θ [MeasurableInv G] [SigmaFinite μm] [μm.IsInvInvariant] (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    (r : ℕ) (s : Finset ZLink) (f : Ω G → ℝ) (U : Ω G) : Km μm β χ r s (Θ f) U = Kp μm β χ r s f (θ U) :=
  KΛ_reflect μm hc hi (blockOf_injective _) f U

variable [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm]



/-- **The signed comparison with the spliced exterior**, valid for every `s`: every link of `inside r s`
is either in the positive block or a link where `U` and `splice U` agree. -/
theorem Kp_sub_splice_le (hR : Regime β χ) (r : ℕ) {s : Finset ZLink} {C : ℝ} {f : Ω G → ℝ}
    (hf : IsLocal f s C) (U : Ω G) :
    |Kp μm β χ r s f U - Kp μm β χ r s f (splice U)| ≤ ε β C s r := by
  unfold Kp ε
  refine gap_le_of_abs μm hR
    (pair_directed μm hR (blockOf_injective (A r s)) (blockOf_injective (A r s)) U (splice U))
    (fun i hi => ?_) hf
  by_cases hz : 0 < z i
  · exact Or.inl ⟨mem_range_A_of_pos hi hz, mem_range_A_of_pos hi hz⟩
  · push_neg at hz
    exact Or.inr ⟨not_mem_range_A_of_nonpos hz, not_mem_range_A_of_nonpos hz,
      (splice_eq_of_nonpos U hz).symm⟩

/-- On a positive support the kernel reads only nonnegative links outside the block, where the splice and
the plane projection coincide. -/
theorem Kp_splice_eq_planeOnly (hR : Regime β χ) (r : ℕ) {s : Finset ZLink} (hs : Pos s) {C : ℝ}
    {f : Ω G → ℝ} (hf : IsLocal f s C) (U : Ω G) :
    Kp μm β χ r s f (splice U) = Kp μm β χ r s f (planeOnly U) := by
  unfold Kp
  apply (isLocal_KΛ μm hR (blockOf (A r s)) hf).depends
  intro l hl
  rw [mem_filter] at hl
  have hz : 0 ≤ z l := by
    rcases mem_union.mp hl.1 with h | h
    · exact hs l h
    · exact starΛ_A_nonneg r s l h
  exact splice_eq_planeOnly_of_nonneg U hz

/-- **C (first estimate).** `|K₊ f U − hᵣ(f) U| ≤ εᵣ(f)` for every `U`. -/
theorem Kp_sub_hr_le (hR : Regime β χ) (r : ℕ) {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ}
    (hf : IsLocal f s C) (U : Ω G) :
    |Kp μm β χ r s f U - hr μm β χ r s f U| ≤ ε β C s r := by
  unfold hr
  rw [← Kp_splice_eq_planeOnly μm hR r hs hf U]
  exact Kp_sub_splice_le μm hR r hf U

/-- **C (locality of the predictor).** `hᵣ(f)` is local on the plane, with the bound of `f`. -/
theorem isLocal_hr (hR : Regime β χ) (r : ℕ) {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ}
    (hf : IsLocal f s C) : IsLocal (hr μm β χ r s f) (planeSupp r s) C where
  measurable := (measurable_KΛ μm hR.mχ _ hf.measurable).comp measurable_planeOnly
  nonneg := hf.nonneg
  bound U := abs_KΛ_le μm hR _ hf.measurable hf.bound _
  depends U V h := by
    unfold hr Kp
    apply (isLocal_KΛ μm hR (blockOf (A r s)) hf).depends
    intro l hl
    rw [mem_filter] at hl
    have hz : 0 ≤ z l := by
      rcases mem_union.mp hl.1 with h' | h'
      · exact hs l h'
      · exact starΛ_A_nonneg r s l h'
    by_cases h0 : z l = 0
    · rw [planeOnly_eq_of_zero U h0, planeOnly_eq_of_zero V h0]
      exact h l (mem_filter.mpr ⟨hl.1, h0⟩)
    · simp [planeOnly, h0]

theorem isPlaneLocal_hr (hR : Regime β χ) (r : ℕ) {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ}
    (hf : IsLocal f s C) : ∃ t D, IsLocal (hr μm β χ r s f) t D ∧ Plane t :=
  ⟨_, _, isLocal_hr μm hR r hs hf, plane_planeSupp r s⟩

theorem isLocal_Kp (hR : Regime β χ) (r : ℕ) {s : Finset ZLink} {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) :
    IsLocal (Kp μm β χ r s f) ((s ∪ starΛ (blockOf (A r s))).filter fun l => l ∉ Set.range (blockOf (A r s))) C :=
  isLocal_KΛ μm hR _ hf

theorem abs_Kp_le (hR : Regime β χ) (r : ℕ) (s : Finset ZLink) {C : ℝ} {f : Ω G → ℝ} (mf : Measurable f)
    (hf : ∀ U, |f U| ≤ C) (U : Ω G) : |Kp μm β χ r s f U| ≤ C := abs_KΛ_le μm hR _ mf hf U

theorem abs_Km_le (hR : Regime β χ) (r : ℕ) (s : Finset ZLink) {C : ℝ} {g : Ω G → ℝ} (mg : Measurable g)
    (hg : ∀ U, |g U| ≤ C) (U : Ω G) : |Km μm β χ r s g U| ≤ C := abs_KΛ_le μm hR _ mg hg U

theorem abs_hr_le (hR : Regime β χ) (r : ℕ) (s : Finset ZLink) {C : ℝ} {f : Ω G → ℝ} (mf : Measurable f)
    (hf : ∀ U, |f U| ≤ C) (U : Ω G) : |hr μm β χ r s f U| ≤ C := abs_KΛ_le μm hR _ mf hf _

/-- A kernel does not change a function that does not read its block (exterior factor with `f = 1`). -/
theorem KΛ_of_not_reads (hR : Regime β χ) {ι : Type*} [Fintype ι] (e : ι → ZLink) {h : Ω G → ℝ}
    {t : Finset ZLink} {D : ℝ} (hh : IsLocal h t D) (ht : ∀ l ∈ t, l ∉ Set.range e) (U : Ω G) :
    KΛ μm β χ e h U = h U := by
  have h1 : KΛ μm β χ e h U = KΛ μm β χ e (fun V => h V * (fun _ : Ω G => (1 : ℝ)) V) U := by
    congr 1; funext V; simp
  rw [h1, KΛ_mul_left μm e (fun U g => depends_updF hh.depends ht U g), KΛ_one μm hR e U, mul_one]

/-- `K₊ h = h` for a plane function. -/
theorem Kp_of_plane (hR : Regime β χ) (r : ℕ) (s : Finset ZLink) {h : Ω G → ℝ} {t : Finset ZLink} {D : ℝ}
    (hh : IsLocal h t D) (ht : Plane t) (U : Ω G) : Kp μm β χ r s h U = h U :=
  KΛ_of_not_reads μm hR _ hh (fun l hl => not_mem_range_A_of_nonpos (ht l hl).le) U

/-- `K₋ h = h` for a plane function. -/
theorem Km_of_plane (hR : Regime β χ) (r : ℕ) (s : Finset ZLink) {h : Ω G → ℝ} {t : Finset ZLink} {D : ℝ}
    (hh : IsLocal h t D) (ht : Plane t) (U : Ω G) : Km μm β χ r s h U = h U :=
  KΛ_of_not_reads μm hR _ hh (fun l hl => not_mem_range_ρA_of_nonneg (ht l hl).ge) U

/-- **C (second estimate).** `|K₋ (Θ f) U − hᵣ(f) U| ≤ εᵣ(f)` for every `U`. -/
theorem Km_Θ_sub_hr_le [μm.IsInvInvariant] (hR : Regime β χ) (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g)
    (r : ℕ) {s : Finset ZLink} (hs : Pos s) {C : ℝ} {f : Ω G → ℝ} (hf : IsLocal f s C) (U : Ω G) :
    |Km μm β χ r s (Θ f) U - hr μm β χ r s f U| ≤ ε β C s r := by
  rw [Km_Θ μm hc hi, ← hr_θ μm r s f U]
  exact Kp_sub_hr_le μm hR r hs hf (θ U)

end Estimates

end LatticeGauge.LocalLimit.Ext.W66.S68

/-! ## Certificates -/

#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.A
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.mem_A
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.pos_of_mem_range_A
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.not_mem_range_A_of_nonpos
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.mem_range_A_of_pos
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.neg_of_mem_range_ρA
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.not_mem_range_ρA_of_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.injective_ρA
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.starΛ_A_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Kp
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Km
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.planeOnly
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.splice
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.hr
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ε
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ε_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ε_zero_card
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ε_beta_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.splice_eq_planeOnly_of_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.splice_eq_of_nonpos
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.planeOnly_eq_of_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.planeOnly_θ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.measurable_planeOnly
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.measurable_splice
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.hr_θ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Θ_hr
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.planeSupp
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.plane_planeSupp
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Kp_supp_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Km_Θ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Kp_sub_splice_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Kp_splice_eq_planeOnly
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Kp_sub_hr_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.isLocal_hr
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.isPlaneLocal_hr
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.isLocal_Kp
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.abs_Kp_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.abs_Km_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.abs_hr_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.KΛ_of_not_reads
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Kp_of_plane
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Km_of_plane
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Km_Θ_sub_hr_le
