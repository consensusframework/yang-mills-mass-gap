/-
# Stone 66 (V) — Replacing a finite block of links jointly with the Wilson weight

Scientific architecture: GPT Astra / Can (tape 66-A, feasibility; tape 66-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W66_Block.lean`
(gate 66-A, 2026-12-18). Base: commit eb0a3d86b65997e0971ceb4255003e9e7c29ba49 (Version 65).

## The question

Do the finite-volume identity and the single-link law of Stone 66 (III) hold when a whole finite block of
links is redrawn at once, with the block energy counted without duplication?

## The statement

For an injective `e : ι → ZLink` (`ι` finite): `FΛ e` is the finset of admissible faces incident on some
link of the block, **as a set of faces** (a face shared by two links counted once); `HΛ = ∑_{p ∈ FΛ} h p ≤ 12·|ι|`;
`aΛ = exp (β HΛ)`, `bΛ = exp (−β HΛ)`, `ZΛ = P e bΛ`, **`KΛ e f = P e (bΛ · f) / ZΛ`**.

* **`wilsonAction_updF_sub`**: for `2(d + 1) + 1 ≤ L` and the block in `[−d, d]⁴`,
  `wilsonAction χ (updF (qLink L ∘ e) V g) − wilsonAction χ V = HΛ (per …) − HΛ (per V)`; the torus faces
  using some link of the block are exactly the image of `FΛ`, injectively (`toTorus_injOn_FΛ`,
  `image_toTorus_FΛ`). The threshold is `2d + 3`, not `2d + 1`, because `FΛ` reaches the bases `x − e_j`.
* **`A_aΛ_mul_eq`** (finite volume, `2(d+1)+1 ≤ L`, block and support in the box, injective `e`),
  **`integral_aΛ_mul_eq`** and **`integral_eq_integral_KΛ`**: for every `μ` with `HasLocalLaw μm β χ μ` and
  every `IsLocal f s C`, `∫ f dμ = ∫ KΛ e f dμ`; `integral_mul_eq_integral_mul_KΛ` with an exterior factor.
* Compatibility with Stone 66 (III): `FΛ (one ℓ) = incident ℓ`, `HΛ (one ℓ) = Hloc ℓ`, `KΛ (one ℓ) = K ℓ`.
* Two links `two = ![((0,0,0,0),0), ((0,0,0,0),1)]`: `sharedFace`, **`card_FΛ_two`** (`= 11`, not `12`) and
  **`Hloc_add_Hloc_two`** (`Hloc (two 0) + Hloc (two 1) = HΛ two + h sharedFace`): the explicit term that a
  naive sum of incident energies would count twice.

## What is and is not claimed

The block is replaced jointly; no sweep of normalized single-link kernels is used or claimed as a joint
replacement. Hypotheses as in Stone 66 (III) plus injectivity of the block. No uniqueness, gap or continuum.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import LatticeGauge.WilsonSingleLinkLaw

open MeasureTheory Finset Filter Topology

namespace LatticeGauge.LocalLimit.Ext.W66

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {β : ℝ} {χ : G → ℝ}
variable {ι : Type*} [Fintype ι]

/-! ## The faces and the energy of a block -/

/-- The admissible faces incident on some link of the block (a set of faces, no multiplicity). -/
def FΛ (e : ι → ZLink) : Finset ZPlaq := Finset.univ.biUnion fun i => incident (e i)

theorem mem_FΛ {e : ι → ZLink} {p : ZPlaq} : p ∈ FΛ e ↔ ∃ i, p ∈ incident (e i) := by
  unfold FΛ; simp [mem_biUnion]

theorem card_FΛ_le (e : ι → ZLink) : (FΛ e).card ≤ 6 * Fintype.card ι := by
  unfold FΛ
  calc (Finset.univ.biUnion fun i => incident (e i)).card
      ≤ ∑ i : ι, (incident (e i)).card := card_biUnion_le
    _ = ∑ _i : ι, 6 := Finset.sum_congr rfl fun i _ => card_incident (e i)
    _ = 6 * Fintype.card ι := by rw [Finset.sum_const, card_univ, smul_eq_mul, mul_comm]

/-- The block energy. -/
def HΛ (χ : G → ℝ) (e : ι → ZLink) (U : Ω G) : ℝ := ∑ p ∈ FΛ e, h χ p U

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem HΛ_nonneg {χ : G → ℝ} (hχ : ∀ g, |χ g| ≤ 1) (e : ι → ZLink) (U : Ω G) : 0 ≤ HΛ χ e U :=
  Finset.sum_nonneg fun p _ => h_nonneg hχ p U

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem HΛ_le {χ : G → ℝ} (hχ : ∀ g, |χ g| ≤ 1) (e : ι → ZLink) (U : Ω G) :
    HΛ χ e U ≤ 12 * Fintype.card ι := by
  unfold HΛ
  calc ∑ p ∈ FΛ e, h χ p U ≤ ∑ _p ∈ FΛ e, (2 : ℝ) := Finset.sum_le_sum fun p _ => h_le_two hχ p U
    _ = 2 * (FΛ e).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 2 * (6 * Fintype.card ι) := by
        have := card_FΛ_le e
        have h' : ((FΛ e).card : ℝ) ≤ (6 * Fintype.card ι : ℕ) := by exact_mod_cast this
        push_cast at h'
        linarith
    _ = 12 * Fintype.card ι := by ring

theorem measurable_HΛ {χ : G → ℝ} (mχ : Measurable χ) (e : ι → ZLink) : Measurable (HΛ χ e) :=
  Finset.measurable_sum _ fun p _ => measurable_h mχ p

/-- The links read by the block energy. -/
def starΛ (e : ι → ZLink) : Finset ZLink := (FΛ e).biUnion faceLinks

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem HΛ_depends (χ : G → ℝ) (e : ι → ZLink) {U V : Ω G} (hUV : ∀ l ∈ starΛ e, U l = V l) :
    HΛ χ e U = HΛ χ e V := by
  unfold HΛ
  refine Finset.sum_congr rfl fun p hp => h_depends χ p fun l hl => hUV l ?_
  unfold starΛ; rw [mem_biUnion]; exact ⟨p, hp, hl⟩

/-- Compatibility with the single-link case. -/
theorem FΛ_one (ℓ : ZLink) : FΛ (one ℓ) = incident ℓ := by
  ext p; simp [mem_FΛ, one]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem HΛ_one (ℓ : ZLink) (U : Ω G) : HΛ χ (one ℓ) U = Hloc χ ℓ U := by
  unfold HΛ Hloc; rw [FΛ_one]

/-! ## A for blocks: the torus energy increment -/

section Torus
variable {L : ℕ} [NeZero L]

theorem inBoxZ_sub_e {d : ℕ} {z : ZSite} {i : Dir} (h : InBoxZ d (z, i)) (j i' : Dir) :
    InBoxZ (d + 1) (z - e j, i') := by
  obtain ⟨z1, z2, z3, z4⟩ := z
  obtain ⟨a1, a2, a3, a4⟩ := h
  simp only at a1 a2 a3 a4
  rw [abs_le] at a1 a2 a3 a4
  unfold InBoxZ
  push_cast
  fin_cases j <;> simp only [e, Prod.mk_sub_mk, sub_zero] <;>
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Bases of incident faces of a link in the box `[−d, d]⁴` lie in `[−(d+1), d+1]⁴`. -/
theorem incident_base_inBox {d : ℕ} {ℓ : ZLink} (hℓ : InBoxZ d ℓ) {p : ZPlaq} (hp : p ∈ incident ℓ) :
    InBoxZ (d + 1) (p.1, (0 : Dir)) := by
  obtain ⟨z, i⟩ := ℓ
  unfold incident at hp
  rw [mem_biUnion] at hp
  obtain ⟨j, _, hp⟩ := hp
  unfold pairFaces at hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact InBoxZ.mono (Nat.le_succ d) hℓ
  · exact inBoxZ_sub_e hℓ j 0

theorem toTorus_injOn_FΛ {d : ℕ} (hL : 2 * (d + 1) + 1 ≤ L) {e : ι → ZLink} (he : ∀ i, InBoxZ d (e i)) :
    Set.InjOn (toTorus L) (FΛ e) := by
  intro p hp q hq hpq
  rw [mem_coe, mem_FΛ] at hp hq
  obtain ⟨i, hp⟩ := hp
  obtain ⟨j, hq⟩ := hq
  unfold toTorus at hpq
  have hdir : (p.2.1, p.2.2) = (q.2.1, q.2.2) := congrArg (fun r : Site L × Dir × Dir => r.2) hpq
  have hsite : qSite L p.1 = qSite L q.1 := congrArg Prod.fst hpq
  have hb := qSite_injOn_box hL (incident_base_inBox (he i) hp) (incident_base_inBox (he j) hq) hsite
  obtain ⟨x, a, b⟩ := p; obtain ⟨y, a', b'⟩ := q
  simp only at hb hdir
  obtain ⟨h1, h2⟩ := Prod.mk.inj hdir
  rw [hb, h1, h2]

/-- The torus faces using some link of the block are the image of `FΛ`. -/
theorem image_toTorus_FΛ (e : ι → ZLink) :
    (FΛ e).image (toTorus L)
      = (admissiblePlaquettes L).filter fun P => ∃ i, qLink L (e i) ∈ plaqLinkSet P := by
  ext P
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_FΛ] at hp
    obtain ⟨i, hp⟩ := hp
    obtain ⟨ha, hl⟩ := incident_adm_mem hp
    exact ⟨toTorus_adm ha, i, qLink_mem_plaqLinkSet hl⟩
  · rintro ⟨hadm, i, hi⟩
    obtain ⟨p, hp, rfl⟩ := toTorus_surj (L := L) (ℓ := e i) (by rw [mem_plaquettesUsingLink]; exact ⟨hadm, hi⟩)
    exact ⟨p, mem_FΛ.mpr ⟨i, hp⟩, rfl⟩

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [Fintype ι] in
theorem localPlaquetteAction_updF_of_not_mem (χ : G → ℝ) (V : Config L G) (e' : ι → Link L) (g : ι → G)
    {P : Site L × Dir × Dir} (hP : ∀ i, e' i ∉ plaqLinkSet P) :
    localPlaquetteAction χ (updF e' V g) P = localPlaquetteAction χ V P := by
  unfold localPlaquetteAction plaquette
  have key : ∀ u ∈ plaqLinkSet P, updF e' V g u = V u := fun u hu =>
    updF_apply_of_not_mem V g (by rintro ⟨i, rfl⟩; exact hP i hu)
  unfold plaqLinkSet at key
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at key
  obtain ⟨k1, k2, k3, k4⟩ := key
  rw [k1, k2, k3, k4]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- **A for blocks.** For `L ≥ 2d + 3` and the block in `[−d, d]⁴`:
`S_L (V[q∘e ← g]) − S_L (V) = HΛ (per V') − HΛ (per V)`. -/
theorem wilsonAction_updF_sub {d : ℕ} (hL : 2 * (d + 1) + 1 ≤ L) (χ : G → ℝ) {e : ι → ZLink}
    (he : ∀ i, InBoxZ d (e i)) (V : Config L G) (g : ι → G) :
    wilsonAction χ (updF (qLink L ∘ e) V g) - wilsonAction χ V
      = HΛ χ e (per L (updF (qLink L ∘ e) V g)) - HΛ χ e (per L V) := by
  classical
  rw [wilsonAction_eq_sum_localPlaquetteAction, wilsonAction_eq_sum_localPlaquetteAction]
  have hsplit : ∀ W : Config L G,
      ∑ P ∈ admissiblePlaquettes L, localPlaquetteAction χ W P
        = ∑ P ∈ (admissiblePlaquettes L).filter (fun P => ∃ i, qLink L (e i) ∈ plaqLinkSet P),
            localPlaquetteAction χ W P
          + ∑ P ∈ (admissiblePlaquettes L).filter (fun P => ¬ ∃ i, qLink L (e i) ∈ plaqLinkSet P),
              localPlaquetteAction χ W P := by
    intro W; rw [Finset.sum_filter_add_sum_filter_not]
  rw [hsplit (updF (qLink L ∘ e) V g), hsplit V]
  have hrest : ∑ P ∈ (admissiblePlaquettes L).filter (fun P => ¬ ∃ i, qLink L (e i) ∈ plaqLinkSet P),
      localPlaquetteAction χ (updF (qLink L ∘ e) V g) P
      = ∑ P ∈ (admissiblePlaquettes L).filter (fun P => ¬ ∃ i, qLink L (e i) ∈ plaqLinkSet P),
          localPlaquetteAction χ V P := by
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [mem_filter] at hP
    exact localPlaquetteAction_updF_of_not_mem χ V (qLink L ∘ e) g fun i hi => hP.2 ⟨i, hi⟩
  have hinc : ∀ W : Config L G,
      ∑ P ∈ (admissiblePlaquettes L).filter (fun P => ∃ i, qLink L (e i) ∈ plaqLinkSet P),
          localPlaquetteAction χ W P = HΛ χ e (per L W) := by
    intro W
    rw [← image_toTorus_FΛ e, Finset.sum_image (toTorus_injOn_FΛ hL he)]
    unfold HΛ
    exact Finset.sum_congr rfl fun p _ => (h_per χ p W).symm
  rw [hrest, hinc, hinc]
  ring

end Torus

/-! ## The block weights and `KΛ` -/

noncomputable def aΛ (β : ℝ) (χ : G → ℝ) (e : ι → ZLink) (U : Ω G) : ℝ := Real.exp (β * HΛ χ e U)
noncomputable def bΛ (β : ℝ) (χ : G → ℝ) (e : ι → ZLink) (U : Ω G) : ℝ := Real.exp (-β * HΛ χ e U)

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem aΛ_mul_bΛ (e : ι → ZLink) (U : Ω G) : aΛ β χ e U * bΛ β χ e U = 1 := by
  unfold aΛ bΛ; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem aΛ_pos (e : ι → ZLink) (U : Ω G) : 0 < aΛ β χ e U := Real.exp_pos _
omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem bΛ_pos (e : ι → ZLink) (U : Ω G) : 0 < bΛ β χ e U := Real.exp_pos _

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem aΛ_le (hR : Regime β χ) (e : ι → ZLink) (U : Ω G) :
    aΛ β χ e U ≤ Real.exp (12 * Fintype.card ι * β) := by
  unfold aΛ; apply Real.exp_le_exp.mpr
  have := HΛ_le hR.hχabs e U; nlinarith [hR.hβ]

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem bΛ_le_one (hR : Regime β χ) (e : ι → ZLink) (U : Ω G) : bΛ β χ e U ≤ 1 := by
  unfold bΛ; rw [Real.exp_le_one_iff]
  have := HΛ_nonneg hR.hχabs e U; nlinarith [hR.hβ]

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem exp_neg_le_bΛ (hR : Regime β χ) (e : ι → ZLink) (U : Ω G) :
    Real.exp (-(12 * Fintype.card ι * β)) ≤ bΛ β χ e U := by
  unfold bΛ; apply Real.exp_le_exp.mpr
  have := HΛ_le hR.hχabs e U; nlinarith [hR.hβ]

theorem measurable_aΛ (mχ : Measurable χ) (e : ι → ZLink) : Measurable (aΛ β χ e) :=
  Real.measurable_exp.comp ((measurable_HΛ mχ e).const_mul β)

theorem measurable_bΛ (mχ : Measurable χ) (e : ι → ZLink) : Measurable (bΛ β χ e) :=
  Real.measurable_exp.comp ((measurable_HΛ mχ e).const_mul (-β))

theorem isLocal_aΛ (hR : Regime β χ) (e : ι → ZLink) :
    IsLocal (aΛ β χ e) (starΛ e) (Real.exp (12 * Fintype.card ι * β)) where
  measurable := measurable_aΛ hR.mχ e
  nonneg := (Real.exp_pos _).le
  bound U := by rw [abs_of_pos (aΛ_pos e U)]; exact aΛ_le hR e U
  depends U V h := by unfold aΛ; rw [HΛ_depends χ e h]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem bΛ_depends (e : ι → ZLink) {U V : Ω G} (h : ∀ l ∈ starΛ e, U l = V l) : bΛ β χ e U = bΛ β χ e V := by
  unfold bΛ; rw [HΛ_depends χ e h]

theorem isLocal_bΛ (hR : Regime β χ) (e : ι → ZLink) : IsLocal (bΛ β χ e) (starΛ e) 1 where
  measurable := measurable_bΛ hR.mχ e
  nonneg := zero_le_one
  bound U := by rw [abs_of_pos (bΛ_pos e U)]; exact bΛ_le_one hR e U
  depends U V h := by unfold bΛ; rw [HΛ_depends χ e h]

/-- The block normalization `ZΛ = P e bΛ`. -/
noncomputable def ZΛ (β : ℝ) (χ : G → ℝ) (e : ι → ZLink) : Ω G → ℝ := P μm e (bΛ β χ e)

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem ZΛ_def (e : ι → ZLink) (U : Ω G) : ZΛ μm β χ e U = P μm e (bΛ β χ e) U := rfl

theorem ZΛ_le_one (hR : Regime β χ) (e : ι → ZLink) (U : Ω G) : ZΛ μm β χ e U ≤ 1 := by
  rw [ZΛ_def]
  have h := P_mono μm e (measurable_bΛ hR.mχ e) (isLocal_bΛ hR e).bound measurable_const
    (fun _ => by simp : ∀ _ : Ω G, |(1 : ℝ)| ≤ 1) (fun U => bΛ_le_one hR e U) U
  rwa [P_const] at h

theorem exp_neg_le_ZΛ (hR : Regime β χ) (e : ι → ZLink) (U : Ω G) :
    Real.exp (-(12 * Fintype.card ι * β)) ≤ ZΛ μm β χ e U := by
  rw [ZΛ_def]
  have h := P_mono μm e measurable_const
    (fun _ => le_refl _ : ∀ _ : Ω G, |Real.exp (-(12 * Fintype.card ι * β))| ≤ |Real.exp (-(12 * Fintype.card ι * β))|)
    (measurable_bΛ hR.mχ e) (isLocal_bΛ hR e).bound (fun U => exp_neg_le_bΛ hR e U) U
  rwa [P_const] at h

theorem ZΛ_pos (hR : Regime β χ) (e : ι → ZLink) (U : Ω G) : 0 < ZΛ μm β χ e U :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_neg_le_ZΛ μm hR e U)

/-- **The joint replacement of the block with the Wilson weight.** -/
noncomputable def KΛ (β : ℝ) (χ : G → ℝ) (e : ι → ZLink) (f : Ω G → ℝ) (U : Ω G) : ℝ :=
  P μm e (fun V => bΛ β χ e V * f V) U / ZΛ μm β χ e U

omit [SigmaFinite μm] [IsProbabilityMeasure μm] in
omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem KΛ_one_eq (ℓ : ZLink) (f : Ω G → ℝ) (U : Ω G) : KΛ μm β χ (one ℓ) f U = K μm β χ ℓ f U := by
  unfold KΛ K ZΛ Z bΛ bW
  simp only [HΛ_one]

theorem measurable_KΛ (mχ : Measurable χ) (e : ι → ZLink) {f : Ω G → ℝ} (mf : Measurable f) :
    Measurable (KΛ μm β χ e f) := by
  unfold KΛ
  simp only [ZΛ_def]
  exact (measurable_P μm e ((measurable_bΛ mχ e).mul mf)).div (measurable_P μm e (measurable_bΛ mχ e))

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem KΛ_congr_off (e : ι → ZLink) (f : Ω G → ℝ) {U V : Ω G} (h : ∀ l, l ∉ Set.range e → U l = V l) :
    KΛ μm β χ e f U = KΛ μm β χ e f V := by
  unfold KΛ
  rw [ZΛ_def, ZΛ_def, P_congr_off μm e _ h, P_congr_off μm e (bΛ β χ e) h]

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem KΛ_updF (e : ι → ZLink) (f : Ω G → ℝ) (U : Ω G) (g : ι → G) :
    KΛ μm β χ e f (updF e U g) = KΛ μm β χ e f U :=
  KΛ_congr_off μm e f fun _l hl => updF_apply_of_not_mem U g hl

theorem abs_KΛ_le (hR : Regime β χ) (e : ι → ZLink) {f : Ω G → ℝ} {C : ℝ} (mf : Measurable f)
    (hf : ∀ U, |f U| ≤ C) (U : Ω G) : |KΛ μm β χ e f U| ≤ C := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hf U)
  have hZ := ZΛ_pos μm hR e U
  unfold KΛ
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have hb : ∀ V, |bΛ β χ e V * f V| ≤ C := fun V => by
    rw [abs_mul, abs_of_pos (bΛ_pos e V)]
    calc bΛ β χ e V * |f V| ≤ 1 * C := mul_le_mul (bΛ_le_one hR e V) (hf V) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have hmul : Measurable fun V => bΛ β χ e V * f V := (measurable_bΛ hR.mχ e).mul mf
  have hCb : ∀ V : Ω G, |C * bΛ β χ e V| ≤ C := fun V => by
    rw [abs_mul, abs_of_nonneg hC, abs_of_pos (bΛ_pos e V)]
    calc C * bΛ β χ e V ≤ C * 1 := mul_le_mul_of_nonneg_left (bΛ_le_one hR e V) hC
      _ = C := mul_one C
  have hCb' : ∀ V : Ω G, |-C * bΛ β χ e V| ≤ C := fun V => by rw [neg_mul, abs_neg]; exact hCb V
  rw [abs_le]
  constructor
  · have h := P_mono μm e (measurable_const.mul (measurable_bΛ hR.mχ e)) hCb' hmul hb
      (fun V => by have := (abs_le.mp (hf V)).1; nlinarith [bΛ_pos (β := β) (χ := χ) e V]) U
    rw [P_smul] at h
    rw [ZΛ_def] at hZ ⊢; linarith
  · have h := P_mono μm e hmul hb (measurable_const.mul (measurable_bΛ hR.mχ e)) hCb
      (fun V => by have := (abs_le.mp (hf V)).2; nlinarith [bΛ_pos (β := β) (χ := χ) e V]) U
    rw [P_smul] at h
    rw [ZΛ_def] at hZ ⊢; linarith

theorem isLocal_KΛ (hR : Regime β χ) (e : ι → ZLink) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) :
    IsLocal (KΛ μm β χ e f) ((s ∪ starΛ e).filter fun l => l ∉ Set.range e) C where
  measurable := measurable_KΛ μm hR.mχ e hf.measurable
  nonneg := hf.nonneg
  bound := abs_KΛ_le μm hR e hf.measurable hf.bound
  depends U V h := by
    unfold KΛ
    simp only [ZΛ_def]
    have hdep : DependsOnlyOnZ (fun V => bΛ β χ e V * f V) (s ∪ starΛ e) := by
      intro U V hUV
      simp only
      rw [bΛ_depends e fun l hl => hUV l (mem_union_right _ hl), hf.depends U V fun l hl => hUV l (mem_union_left _ hl)]
    have h1 := P_depends μm e hdep U V h
    have h2 := P_depends μm e (isLocal_bΛ hR e).depends U V (fun l hl => by
      rw [mem_filter] at hl
      exact h l (by rw [mem_filter]; exact ⟨mem_union_right _ hl.1, hl.2⟩))
    rw [h1, h2]

theorem KΛ_one (hR : Regime β χ) (e : ι → ZLink) (U : Ω G) : KΛ μm β χ e (fun _ => 1) U = 1 := by
  unfold KΛ
  simp only [mul_one]
  rw [← ZΛ_def]
  exact div_self (ZΛ_pos μm hR e U).ne'

omit [MeasurableMul₂ G] [MeasurableInv G] in
omit [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem KΛ_mul_left (e : ι → ZLink) {r : Ω G → ℝ} (hr : ∀ U g, r (updF e U g) = r U) (f : Ω G → ℝ)
    (U : Ω G) : KΛ μm β χ e (fun V => r V * f V) U = r U * KΛ μm β χ e f U := by
  unfold KΛ
  rw [← mul_div_assoc]
  congr 1
  have := P_mul_left μm e hr (fun V => bΛ β χ e V * f V) U
  rw [← this]
  congr 1; funext V; ring

/-! ## C and D for blocks -/

section FiniteVolume
variable {L : ℕ} [NeZero L]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem aΛ_gibbsWeight_updF {d : ℕ} (hL : 2 * (d + 1) + 1 ≤ L) {e : ι → ZLink} (he : ∀ i, InBoxZ d (e i))
    (V : Config L G) (g : ι → G) :
    aΛ β χ e (per L (updF (qLink L ∘ e) V g)) * gibbsWeight β χ (updF (qLink L ∘ e) V g)
      = aΛ β χ e (per L V) * gibbsWeight β χ V := by
  unfold aΛ gibbsWeight
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have := wilsonAction_updF_sub hL χ he V g
  linear_combination (-β) * this

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem inner_updF {d : ℕ} (hL : 2 * (d + 1) + 1 ≤ L) {e : ι → ZLink} (he_inj : Function.Injective e)
    (he : ∀ i, InBoxZ d (e i)) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C)
    (hs : ∀ l ∈ s, InBoxZ d l) (V : Config L G) (g : ι → G) :
    pull L (fun U => aΛ β χ e U * f U) (updF (qLink L ∘ e) V g) * gibbsWeight β χ (updF (qLink L ∘ e) V g)
      = aΛ β χ e (per L V) * gibbsWeight β χ V * f (updF e (per L V) g) := by
  unfold pull
  have h1 := aΛ_gibbsWeight_updF (β := β) (χ := χ) hL he V g
  have hL' : 2 * d + 1 ≤ L := by omega
  have h2 : f (per L (updF (qLink L ∘ e) V g)) = f (updF e (per L V) g) :=
    hf.depends _ _ fun l hl => per_updF_eq hL' he_inj he V g (hs l hl)
  rw [← h2, ← h1]
  ring

/-- **C for blocks at finite volume.** -/
theorem A_aΛ_mul_eq (hR : Regime β χ) {d : ℕ} (hL : 2 * (d + 1) + 1 ≤ L) {e : ι → ZLink}
    (he_inj : Function.Injective e) (he : ∀ i, InBoxZ d (e i)) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) (hs : ∀ l ∈ s, InBoxZ d l) :
    A μm L β χ (fun U => aΛ β χ e U * f U) = A μm L β χ (fun U => aΛ β χ e U * P μm e f U) := by
  unfold A gibbsExpectation
  congr 1
  have hL' : 2 * d + 1 ≤ L := by omega
  have he'_inj : Function.Injective (qLink L ∘ e) := fun i j hij =>
    he_inj (qLink_injOn_box hL' (he i) (he j) hij)
  have hmΦ : Measurable fun V : Config L G => pull L (fun U => aΛ β χ e U * f U) V * gibbsWeight β χ V :=
    (measurable_pull ((measurable_aΛ hR.mχ e).mul hf.measurable)).mul (measurable_gibbsWeight hR.mχ β)
  have hbΦ : ∀ V : Config L G, |pull L (fun U => aΛ β χ e U * f U) V * gibbsWeight β χ V|
      ≤ Real.exp (12 * Fintype.card ι * β) * C := fun V => by
    unfold pull
    rw [abs_mul, abs_mul, abs_of_pos (gibbsWeight_pos _ _ _), abs_of_pos (aΛ_pos (β := β) (χ := χ) e _)]
    calc aΛ β χ e (per L V) * |f (per L V)| * gibbsWeight β χ V
        ≤ Real.exp (12 * Fintype.card ι * β) * C * 1 := by
          apply mul_le_mul _ (gibbsWeight_le_one hR.hβ (chi_le_one hR.hχabs) V) (gibbsWeight_pos _ _ _).le
            (mul_nonneg (Real.exp_pos _).le hf.nonneg)
          exact mul_le_mul (aΛ_le hR e _) (hf.bound _) (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (12 * Fintype.card ι * β) * C := mul_one _
  unfold configMeasure
  rw [integral_updF (X := Link L) μm he'_inj hmΦ hbΦ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only [inner_updF hL he_inj he hf hs V]
  rw [integral_mul_left]
  unfold pull
  rw [show (∫ g : ι → G, f (updF e (per L V) g) ∂(piLaw μm ι)) = P μm e f (per L V) from rfl]
  ring

end FiniteVolume

/-- **C for blocks.** `∫ aΛ · f dμ = ∫ aΛ · P e f dμ`. -/
theorem integral_aΛ_mul_eq (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {e : ι → ZLink} (he_inj : Function.Injective e) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) :
    ∫ U, aΛ β χ e U * f U ∂μ = ∫ U, aΛ β χ e U * P μm e f U ∂μ := by
  classical
  obtain ⟨d, hd⟩ := exists_box (s ∪ Finset.univ.image e)
  have he : ∀ i, InBoxZ d (e i) := fun i => hd _ (mem_union_right _ (mem_image_of_mem e (mem_univ i)))
  have hs : ∀ l ∈ s, InBoxZ d l := fun l hl => hd l (mem_union_left _ hl)
  have hfa : IsLocal (fun U => aΛ β χ e U * f U) (starΛ e ∪ s) (Real.exp (12 * Fintype.card ι * β) * C) :=
    (isLocal_aΛ hR e).mul hf
  have hga : IsLocal (fun U => aΛ β χ e U * P μm e f U)
      (starΛ e ∪ s.filter fun l => l ∉ Set.range e) (Real.exp (12 * Fintype.card ι * β) * C) :=
    (isLocal_aΛ hR e).mul (isLocal_P μm e hf)
  refine transfer μm hR hμ hfa hga ?_
  rw [EventuallyEq, eventually_atTop]
  refine ⟨2 * (d + 1) + 1, fun n hn => ?_⟩
  unfold Aseq
  have hL : 2 * (d + 1) + 1 ≤ n + 1 := by omega
  exact A_aΛ_mul_eq μm hR hL he_inj he hf hs

/-- **D for blocks.** `∫ f dμ = ∫ KΛ e f dμ`. -/
theorem integral_eq_integral_KΛ (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {e : ι → ZLink} (he_inj : Function.Injective e) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) :
    ∫ U, f U ∂μ = ∫ U, KΛ μm β χ e f U ∂μ := by
  classical
  have hbf : IsLocal (fun U => bΛ β χ e U * f U) (starΛ e ∪ s) (1 * C) := (isLocal_bΛ hR e).mul hf
  have h1 := integral_aΛ_mul_eq μm hR hμ he_inj hbf
  have hK := isLocal_KΛ μm hR e hf
  have hbK : IsLocal (fun U => bΛ β χ e U * KΛ μm β χ e f U)
      (starΛ e ∪ (s ∪ starΛ e).filter fun l => l ∉ Set.range e) (1 * C) := (isLocal_bΛ hR e).mul hK
  have h2 := integral_aΛ_mul_eq μm hR hμ he_inj hbK
  have e1 : (fun U => aΛ β χ e U * (bΛ β χ e U * f U)) = f := by
    funext U; rw [← mul_assoc, aΛ_mul_bΛ, one_mul]
  have e2 : (fun U => aΛ β χ e U * (bΛ β χ e U * KΛ μm β χ e f U)) = KΛ μm β χ e f := by
    funext U; rw [← mul_assoc, aΛ_mul_bΛ, one_mul]
  have e3 : ∀ U, P μm e (fun V => bΛ β χ e V * KΛ μm β χ e f V) U = P μm e (fun V => bΛ β χ e V * f V) U := by
    intro U
    have hr : ∀ U (g : ι → G), KΛ μm β χ e f (updF e U g) = KΛ μm β χ e f U := fun U g => KΛ_updF μm e f U g
    have := P_mul_left μm e (r := KΛ μm β χ e f) hr (bΛ β χ e) U
    have hmul : (fun V => bΛ β χ e V * KΛ μm β χ e f V) = fun V => KΛ μm β χ e f V * bΛ β χ e V := by
      funext V; ring
    rw [hmul, this]
    unfold KΛ
    rw [← ZΛ_def]
    exact div_mul_cancel₀ _ (ZΛ_pos μm hR e U).ne'
  simp only [e1] at h1
  simp only [e2] at h2
  rw [h1, h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [e3]

/-- **D for blocks with an exterior factor.** -/
theorem integral_mul_eq_integral_mul_KΛ (hR : Regime β χ) {μ : Measure (Ω G)} (hμ : HasLocalLaw μm β χ μ)
    {e : ι → ZLink} (he_inj : Function.Injective e) {r : Ω G → ℝ} {t : Finset ZLink} {D : ℝ}
    (hr : IsLocal r t D) (ht : ∀ l ∈ t, l ∉ Set.range e) {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ}
    (hf : IsLocal f s C) :
    ∫ U, r U * f U ∂μ = ∫ U, r U * KΛ μm β χ e f U ∂μ := by
  have hr' : ∀ U g, r (updF e U g) = r U := fun U g => depends_updF hr.depends ht U g
  rw [integral_eq_integral_KΛ μm hR hμ he_inj (hr.mul hf)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  exact KΛ_mul_left μm e hr' f U

/-! ## Tests of the block energy: two perpendicular links at the origin share one face -/

section TwoLinks

/-- The two links `(0, 0)` and `(0, 1)` at the origin. -/
def two : Fin 2 → ZLink := ![((0 : ZSite), (0 : Dir)), ((0 : ZSite), (1 : Dir))]

theorem two_injective : Function.Injective two := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

/-- The shared face: base `0`, plane `(0, 1)`. -/
def sharedFace : ZPlaq := ((0 : ZSite), (0 : Dir), (1 : Dir))

theorem sharedFace_mem_both : sharedFace ∈ incident (two 0) ∧ sharedFace ∈ incident (two 1) := by
  constructor
  · exact mem_incident_of (by decide) (by unfold sharedFace faceLinks two; simp)
  · exact mem_incident_of (by decide) (by unfold sharedFace faceLinks two; simp)

/-- The two incident sets meet exactly in the shared face (decided on the explicit finsets). -/
theorem incident_two_inter : incident (two 0) ∩ incident (two 1) = {sharedFace} := by
  decide

/-- **T9: the block of two perpendicular links has 11 faces, not 12.** -/
theorem card_FΛ_two : (FΛ two).card = 11 := by
  have hU : FΛ two = incident (two 0) ∪ incident (two 1) := by
    ext p; rw [mem_FΛ, mem_union]
    constructor
    · rintro ⟨i, hi⟩; fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  have h := card_union_add_card_inter (incident (two 0)) (incident (two 1))
  rw [incident_two_inter, card_singleton, card_incident, card_incident] at h
  rw [hU]; omega

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- The naive sum of the two single-link energies counts the shared face twice. -/
theorem Hloc_add_Hloc_two (U : Ω G) :
    Hloc χ (two 0) U + Hloc χ (two 1) U = HΛ χ two U + h χ sharedFace U := by
  unfold Hloc HΛ
  have hU : FΛ two = incident (two 0) ∪ incident (two 1) := by
    ext p; rw [mem_FΛ, mem_union]
    constructor
    · rintro ⟨i, hi⟩; fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  rw [hU, ← Finset.sum_union_inter, incident_two_inter, Finset.sum_singleton]

end TwoLinks

end LatticeGauge.LocalLimit.Ext.W66

#print axioms LatticeGauge.LocalLimit.Ext.W66.FΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.mem_FΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.card_FΛ_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.HΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.HΛ_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.HΛ_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_HΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.starΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.HΛ_depends
#print axioms LatticeGauge.LocalLimit.Ext.W66.FΛ_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.HΛ_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.inBoxZ_sub_e
#print axioms LatticeGauge.LocalLimit.Ext.W66.incident_base_inBox
#print axioms LatticeGauge.LocalLimit.Ext.W66.toTorus_injOn_FΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.image_toTorus_FΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.localPlaquetteAction_updF_of_not_mem
#print axioms LatticeGauge.LocalLimit.Ext.W66.wilsonAction_updF_sub
#print axioms LatticeGauge.LocalLimit.Ext.W66.aΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.bΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.aΛ_mul_bΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.aΛ_pos
#print axioms LatticeGauge.LocalLimit.Ext.W66.bΛ_pos
#print axioms LatticeGauge.LocalLimit.Ext.W66.aΛ_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.bΛ_le_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.exp_neg_le_bΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_aΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_bΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.isLocal_aΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.bΛ_depends
#print axioms LatticeGauge.LocalLimit.Ext.W66.isLocal_bΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.ZΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.ZΛ_def
#print axioms LatticeGauge.LocalLimit.Ext.W66.ZΛ_le_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.exp_neg_le_ZΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.ZΛ_pos
#print axioms LatticeGauge.LocalLimit.Ext.W66.KΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.KΛ_one_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_KΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.KΛ_congr_off
#print axioms LatticeGauge.LocalLimit.Ext.W66.KΛ_updF
#print axioms LatticeGauge.LocalLimit.Ext.W66.abs_KΛ_le
#print axioms LatticeGauge.LocalLimit.Ext.W66.isLocal_KΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.KΛ_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.KΛ_mul_left
#print axioms LatticeGauge.LocalLimit.Ext.W66.aΛ_gibbsWeight_updF
#print axioms LatticeGauge.LocalLimit.Ext.W66.inner_updF
#print axioms LatticeGauge.LocalLimit.Ext.W66.A_aΛ_mul_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.integral_aΛ_mul_eq
#print axioms LatticeGauge.LocalLimit.Ext.W66.integral_eq_integral_KΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.integral_mul_eq_integral_mul_KΛ
#print axioms LatticeGauge.LocalLimit.Ext.W66.two
#print axioms LatticeGauge.LocalLimit.Ext.W66.two_injective
#print axioms LatticeGauge.LocalLimit.Ext.W66.sharedFace
#print axioms LatticeGauge.LocalLimit.Ext.W66.sharedFace_mem_both
#print axioms LatticeGauge.LocalLimit.Ext.W66.incident_two_inter
#print axioms LatticeGauge.LocalLimit.Ext.W66.card_FΛ_two
#print axioms LatticeGauge.LocalLimit.Ext.W66.Hloc_add_Hloc_two
