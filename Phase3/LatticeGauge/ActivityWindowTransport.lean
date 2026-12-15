/-
# Stone 63 (I) — Transport of the activity-restricted expectation through a window of
# links between two tori of extents M ≤ N

Scientific architecture: GPT Astra / Can (tape of the "common window" and "growing window"
essays, 2026-12-10 to 2026-12-14; tape 63-A, feasibility, and tape 63-L, construction, 2026-12-15).
Construction: Claude Fable 5.1 (Claude Code), promoted from the disposable essay file
`T_J2_ALL.lean` (growing-window essay on Version 61, 2026-12-14; re-verified on Version 62 as the
control C0 of gate 63-A, 2026-12-15). Base: commit 57893cf2d46ef7b8c58b569c0cdc87171638f3fa
(Version 62).

## The question

Given two periodic lattices of extents `M ≤ N` and a window `W` of links of the smaller one
whose link origins stay away from its seam, does the normalized polymer functional restricted
to the exterior of `W` (the `activityRestrictedExpectation` of Version 51, with polymers
touching links outside `W` suppressed) take the same value in the two volumes, for observables
that agree on the window?

## The statement

* Casts `castSite`, `castLink`, `castPlaq` by `Fin.castLE` on the four coordinates; `NoWrap`
  (no coordinate at the seam); `castSite_shift` only away from the seam.
* The interior faces `faces W` of a window are the admissible plaquettes whose links lie in
  `W`; the faces of the transported window `WN h W` are the image of the faces of `W`
  (`faces_WN_eq_image`), with no enumeration of the lattice.
* Polymers, compatible families, incidence with a support and the polymer weights transport
  (`liftPoly`, `lowerPoly`, `liftFam_mem`, `lowerFam_mem`, `polymerWeight_image`,
  `markedRawFamilyWeight_lift`); the integral over the whole configuration space equals the
  integral over the window coordinates (`integral_eq_integral_window`,
  `integral_eq_of_window_agree`).
* `activityRestrictedExpectation_transport`: for a good window `W` and two measurable
  observables that agree on configurations agreeing on `W`, the restricted expectations in
  the two tori coincide — numerator and denominator alike.

## What is and is not claimed

Finite volume; exact identities for the restricted functional of Version 51. No inclusion of
one torus into the other is assumed: only the window is identified. Nothing about the full
Gibbs expectation, about infinite volume, or about a mass gap.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`.
-/
import Mathlib
import LatticeGauge.ActivityRestrictedObservableGas
import LatticeGauge.ActivityRestrictionStability
import LatticeGauge.WilsonExpectation
import LatticeGauge.WalkSeparation

open MeasureTheory

namespace LatticeGauge
namespace ActivityWindow

/-! ## A.0 Integral transport through a window of coordinates (as in the fixed-window ensaio) -/

section Transport
open scoped Classical
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]
variable {L : Type*} [Fintype L]

noncomputable def extend {K : ℕ} (ι : L → Link K) (g : L → G) : Config K G :=
  fun ℓ => if h : ∃ l, ι l = ℓ then g (Classical.choose h) else 1

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem extend_apply {K : ℕ} {ι : L → Link K} (hι : Function.Injective ι) (g : L → G) (l : L) :
    extend ι g (ι l) = g l := by
  unfold extend
  have h : ∃ l', ι l' = ι l := ⟨l, rfl⟩
  rw [dif_pos h]
  exact congrArg g (hι (Classical.choose_spec h))

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem measurable_extend {K : ℕ} (ι : L → Link K) : Measurable (extend (G := G) ι) := by
  refine measurable_pi_lambda _ fun ℓ => ?_
  unfold extend
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem integral_eq_integral_window {K : ℕ} [NeZero K]
    {ι : L → Link K} (hι : Function.Injective ι)
    {f : Config K G → ℝ}
    (hf : ∀ U V : Config K G, (∀ l, U (ι l) = V (ι l)) → f U = f V) :
    ∫ U, f U ∂(configMeasure μm K)
      = ∫ g : L → G, f (extend ι g) ∂(Measure.pi fun _ : L => μm) := by
  set p : Link K → Prop := fun ℓ => ∃ l, ι l = ℓ with hp
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link K => G) p with he
  have hmp := measurePreserving_piEquivPiSubtypeProd (μ := fun _ : Link K => μm) p
  set F : (∀ _ : {ℓ : Link K // p ℓ}, G) → ℝ :=
    fun y => f (fun ℓ => if h : p ℓ then y ⟨ℓ, h⟩ else 1) with hF
  have hfF : ∀ U : Config K G, f U = F ((e U).1) := by
    intro U
    apply hf
    intro l
    have hl : p (ι l) := ⟨l, rfl⟩
    simp [he, hF, MeasurableEquiv.piEquivPiSubtypeProd, hl]
  have hemb := e.measurableEmbedding
  have key : ∀ (φ : (∀ _ : {ℓ : Link K // p ℓ}, G) → ℝ)
      (ψ : (∀ _ : {ℓ : Link K // ¬ p ℓ}, G) → ℝ),
      ∫ U : Config K G, φ ((e U).1) * ψ ((e U).2) ∂(configMeasure μm K)
        = (∫ y, φ y ∂(Measure.pi fun _ => μm))
          * ∫ z, ψ z ∂(Measure.pi fun _ => μm) := by
    intro φ ψ
    have key0 := hmp.integral_comp hemb (fun w => φ w.1 * ψ w.2)
    rw [integral_prod_mul] at key0
    rw [← he] at key0
    unfold configMeasure
    exact key0
  have h1 : ∫ U, f U ∂(configMeasure μm K)
      = ∫ y, F y ∂(Measure.pi fun _ : {ℓ : Link K // p ℓ} => μm) := by
    have h2 := key F (fun _ => 1)
    have hone : ∫ _z : (∀ _ : {ℓ : Link K // ¬ p ℓ}, G), (1 : ℝ) ∂(Measure.pi fun _ => μm) = 1 := by
      simp
    rw [hone, mul_one] at h2
    rw [← h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    show f U = F ((e U).1) * 1
    rw [mul_one]; exact hfF U
  set eL : L ≃ {ℓ : Link K // p ℓ} := Equiv.ofInjective ι hι with heL
  have hmp2 := measurePreserving_piCongrLeft (fun _ : {ℓ : Link K // p ℓ} => μm) eL
  have h2 : ∫ y, F y ∂(Measure.pi fun _ : {ℓ : Link K // p ℓ} => μm)
      = ∫ g : L → G, F (MeasurableEquiv.piCongrLeft (fun _ => G) eL g) ∂(Measure.pi fun _ : L => μm) :=
    (hmp2.integral_comp (MeasurableEquiv.piCongrLeft (fun _ => G) eL).measurableEmbedding F).symm
  rw [h1, h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show F (MeasurableEquiv.piCongrLeft (fun _ => G) eL g) = f (extend ι g)
  apply hf
  intro l
  have hl : p (ι l) := ⟨l, rfl⟩
  simp only [hF, dif_pos hl]
  rw [extend_apply hι]
  have : (⟨ι l, hl⟩ : {ℓ : Link K // p ℓ}) = eL l := rfl
  rw [this, MeasurableEquiv.piCongrLeft_apply_apply]

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem integral_eq_of_window_agree
    {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {ι₁ : L → Link M₁} (h₁ : Function.Injective ι₁)
    {ι₂ : L → Link M₂} (h₂ : Function.Injective ι₂)
    {f₁ : Config M₁ G → ℝ}
    {f₂ : Config M₂ G → ℝ}
    (hagree : ∀ (U₁ : Config M₁ G) (U₂ : Config M₂ G),
      (∀ l, U₁ (ι₁ l) = U₂ (ι₂ l)) → f₁ U₁ = f₂ U₂) :
    ∫ U, f₁ U ∂(configMeasure μm M₁) = ∫ U, f₂ U ∂(configMeasure μm M₂) := by
  have hf₁ : ∀ U V : Config M₁ G, (∀ l, U (ι₁ l) = V (ι₁ l)) → f₁ U = f₁ V := by
    intro U V hUV
    rw [hagree U (extend ι₂ (fun l => U (ι₁ l))) (fun l => (extend_apply h₂ (fun l => U (ι₁ l)) l).symm),
      hagree V (extend ι₂ (fun l => U (ι₁ l))) (fun l => by rw [extend_apply h₂, hUV])]
  have hf₂ : ∀ U V : Config M₂ G, (∀ l, U (ι₂ l) = V (ι₂ l)) → f₂ U = f₂ V := by
    intro U V hUV
    rw [← hagree (extend ι₁ (fun l => U (ι₂ l))) U (fun l => extend_apply h₁ (fun l => U (ι₂ l)) l),
      hagree (extend ι₁ (fun l => U (ι₂ l))) V (fun l => by rw [extend_apply h₁, hUV])]
  rw [integral_eq_integral_window μm h₁ hf₁, integral_eq_integral_window μm h₂ hf₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  exact hagree _ _ (fun l => by rw [extend_apply h₁, extend_apply h₂])

end Transport

/-! ## A.1 Casts between tori of abstract extents M ≤ N -/

section Cast
variable {M N : ℕ}

def castSite (h : M ≤ N) (x : Site M) : Site N :=
  (Fin.castLE h x.1, Fin.castLE h x.2.1, Fin.castLE h x.2.2.1, Fin.castLE h x.2.2.2)
def castLink (h : M ≤ N) (ℓ : Link M) : Link N := (castSite h ℓ.1, ℓ.2)
def castPlaq (h : M ≤ N) (q : Site M × Dir × Dir) : Site N × Dir × Dir :=
  (castSite h q.1, q.2.1, q.2.2)

theorem castSite_injective (h : M ≤ N) : Function.Injective (castSite h) := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ hx
  simp only [castSite, Prod.mk.injEq, Fin.castLE_inj] at hx
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
  rfl

theorem castLink_injective (h : M ≤ N) : Function.Injective (castLink h) := by
  rintro ⟨x, μ⟩ ⟨y, ν⟩ hl
  simp only [castLink, Prod.mk.injEq] at hl
  rw [castSite_injective h hl.1, hl.2]

theorem castPlaq_injective (h : M ≤ N) : Function.Injective (castPlaq h) := by
  rintro ⟨x, μ, ν⟩ ⟨y, μ', ν'⟩ hq
  simp only [castPlaq, Prod.mk.injEq] at hq
  rw [castSite_injective h hq.1, hq.2.1, hq.2.2]

/-- A site none of whose coordinates is at the seam of the torus M. -/
abbrev NoWrap (M : ℕ) (x : Site M) : Prop :=
  x.1.val + 1 < M ∧ x.2.1.val + 1 < M ∧ x.2.2.1.val + 1 < M ∧ x.2.2.2.val + 1 < M

variable [NeZero M] [NeZero N]

theorem castLE_add_one (h : M ≤ N) (a : Fin M) (ha : a.val + 1 < M) :
    Fin.castLE h (a + 1) = Fin.castLE h a + 1 := by
  apply Fin.ext
  simp only [Fin.coe_castLE, Fin.val_add, Fin.val_one']
  have h1 : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : 1 % M = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, Nat.mod_eq_of_lt (by omega : a.val + 1 < N)]
  exact Nat.mod_eq_of_lt (by omega)

/-- `castLE` commutes with `shift` at sites away from the seam — and only there; this is
    NOT a statement about every shift of the torus. -/
theorem castSite_shift (h : M ≤ N) {x : Site M} (hx : NoWrap M x) (μ : Dir) :
    castSite h (shift x μ) = shift (castSite h x) μ := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  fin_cases μ <;>
    simp [castSite, shift, castLE_add_one h _ h0, castLE_add_one h _ h1,
      castLE_add_one h _ h2, castLE_add_one h _ h3]

theorem plaqLinkSet_castPlaq (h : M ≤ N) {q : Site M × Dir × Dir} (hq : NoWrap M q.1) :
    plaqLinkSet (N := N) (castPlaq h q) = (plaqLinkSet q).image (castLink h) := by
  obtain ⟨x, μ, ν⟩ := q
  simp only [plaqLinkSet, castPlaq, castLink, Finset.image_insert, Finset.image_singleton]
  rw [castSite_shift h hq μ, castSite_shift h hq ν]

theorem castPlaq_mem_admissible (h : M ≤ N) {q : Site M × Dir × Dir}
    (hq : q ∈ admissiblePlaquettes M) : castPlaq h q ∈ admissiblePlaquettes N := by
  unfold admissiblePlaquettes at hq ⊢
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩

end Cast

/-! ## A.2 Windows, forbidden regions and interior faces (generic in the extent) -/

section Window
variable {K : ℕ} [NeZero K]

/-- The forbidden region: the complement of the window. -/
def r (W : Finset (Link K)) : Set (Link K) := (↑W : Set (Link K))ᶜ

/-- The interior faces of a window: admissible plaquettes whose four links lie in it. -/
noncomputable def faces (W : Finset (Link K)) : Finset (Site K × Dir × Dir) :=
  (admissiblePlaquettes K).filter (fun q => plaqLinkSet q ⊆ W)

theorem mem_faces {W : Finset (Link K)} {q : Site K × Dir × Dir} :
    q ∈ faces W ↔ q ∈ admissiblePlaquettes K ∧ plaqLinkSet q ⊆ W := by
  unfold faces; exact Finset.mem_filter

theorem blockLinkSupport_eq (A : Finset (Site K × Dir × Dir)) :
    blockLinkSupport (N := K) A = {ℓ | ∃ p ∈ A, ℓ ∈ plaqLinkSet p} := rfl

/-- An admissible block avoids the forbidden region iff it is a set of faces. -/
theorem subset_faces_iff_support {W : Finset (Link K)} {C : Finset (Site K × Dir × Dir)}
    (hC : C ⊆ admissiblePlaquettes K) :
    C ⊆ faces W ↔ Disjoint (blockLinkSupport (N := K) C) (r W) := by
  constructor
  · intro hsub
    rw [Set.disjoint_left]
    rintro ℓ ⟨p, hp, hℓ⟩ hr
    exact hr (Finset.mem_coe.mpr ((mem_faces.mp (hsub hp)).2 hℓ))
  · intro hdis p hp
    refine mem_faces.mpr ⟨hC hp, fun ℓ hℓ => ?_⟩
    by_contra hnot
    exact Set.disjoint_left.mp hdis ⟨p, hp, hℓ⟩ (fun hW => hnot (Finset.mem_coe.mp hW))

end Window

section WindowCast
variable {M N : ℕ} [NeZero M] [NeZero N]

/-- The transported window. -/
def WN (h : M ≤ N) (W : Finset (Link M)) : Finset (Link N) := W.image (castLink h)

/-- A window whose link origins are away from the seam. -/
def Good (W : Finset (Link M)) : Prop := ∀ ℓ ∈ W, NoWrap M ℓ.1

theorem noWrap_of_mem_faces {W : Finset (Link M)} (hW : Good W) {q : Site M × Dir × Dir}
    (hq : q ∈ faces W) : NoWrap M q.1 :=
  hW (q.1, q.2.1) ((mem_faces.mp hq).2 (by simp [plaqLinkSet]))

theorem plaqLinkSet_faces_subset_WN (h : M ≤ N) {W : Finset (Link M)} (hW : Good W)
    {p : Site M × Dir × Dir} (hp : p ∈ faces W) :
    plaqLinkSet (N := N) (castPlaq h p) ⊆ WN h W := by
  rw [plaqLinkSet_castPlaq h (noWrap_of_mem_faces hW hp)]
  exact Finset.image_subset_image (mem_faces.mp hp).2

/-- **The faces of the N side are exactly the image of the faces of the M side.**
    Backwards: the first link `(y, μ)` of the plaquette gives the preimage `x`; the shifts
    at `x` are transported (away from the seam) and the other three links are pulled back
    by injectivity. No enumeration of faces. -/
theorem faces_WN_eq_image (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) :
    faces (WN h W) = (faces W).image (castPlaq h) := by
  ext q
  constructor
  · intro hq
    obtain ⟨hadm, hsub⟩ := mem_faces.mp hq
    obtain ⟨y, μ, ν⟩ := q
    have hμν : μ.val < ν.val := (Finset.mem_filter.mp hadm).2
    have m1 : ((y, μ) : Link N) ∈ WN h W := hsub (by simp [plaqLinkSet])
    have m2 : ((shift y μ, ν) : Link N) ∈ WN h W := hsub (by simp [plaqLinkSet])
    have m3 : ((shift y ν, μ) : Link N) ∈ WN h W := hsub (by simp [plaqLinkSet])
    have m4 : ((y, ν) : Link N) ∈ WN h W := hsub (by simp [plaqLinkSet])
    obtain ⟨ℓ₁, hℓ₁, he₁⟩ := Finset.mem_image.mp m1
    obtain ⟨x, μ'⟩ := ℓ₁
    have hy : castSite h x = y := congrArg Prod.fst he₁
    have hμ : μ' = μ := congrArg Prod.snd he₁
    rw [hμ] at hℓ₁
    have hnw : NoWrap M x := hW _ hℓ₁
    obtain ⟨ℓ₄, hℓ₄, he₄⟩ := Finset.mem_image.mp m4
    obtain ⟨x', ν'⟩ := ℓ₄
    have hy' : castSite h x' = y := congrArg Prod.fst he₄
    have hν : ν' = ν := congrArg Prod.snd he₄
    have hxx' : x' = x := castSite_injective h (hy'.trans hy.symm)
    rw [hν, hxx'] at hℓ₄
    obtain ⟨ℓ₂, hℓ₂, he₂⟩ := Finset.mem_image.mp m2
    obtain ⟨x₂, ν₂⟩ := ℓ₂
    have hy₂ : castSite h x₂ = shift y μ := congrArg Prod.fst he₂
    have hν₂ : ν₂ = ν := congrArg Prod.snd he₂
    rw [← hy, ← castSite_shift h hnw] at hy₂
    have hxx₂ : x₂ = shift x μ := castSite_injective h hy₂
    rw [hν₂, hxx₂] at hℓ₂
    obtain ⟨ℓ₃, hℓ₃, he₃⟩ := Finset.mem_image.mp m3
    obtain ⟨x₃, μ₃⟩ := ℓ₃
    have hy₃ : castSite h x₃ = shift y ν := congrArg Prod.fst he₃
    have hμ₃ : μ₃ = μ := congrArg Prod.snd he₃
    rw [← hy, ← castSite_shift h hnw] at hy₃
    have hxx₃ : x₃ = shift x ν := castSite_injective h hy₃
    rw [hμ₃, hxx₃] at hℓ₃
    have hface : ((x, μ, ν) : Site M × Dir × Dir) ∈ faces W := by
      refine mem_faces.mpr ⟨?_, ?_⟩
      · unfold admissiblePlaquettes
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμν⟩
      · intro ℓ hℓ
        simp only [plaqLinkSet, Finset.mem_insert, Finset.mem_singleton] at hℓ
        rcases hℓ with rfl | rfl | rfl | rfl
        · exact hℓ₁
        · exact hℓ₂
        · exact hℓ₃
        · exact hℓ₄
    refine Finset.mem_image.mpr ⟨(x, μ, ν), hface, ?_⟩
    simp [castPlaq, hy]
  · intro hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact mem_faces.mpr ⟨castPlaq_mem_admissible h (mem_faces.mp hp).1,
      plaqLinkSet_faces_subset_WN h hW hp⟩

theorem blockLinkSupport_image (h : M ≤ N) {W : Finset (Link M)} (hW : Good W)
    {C : Finset (Site M × Dir × Dir)} (hC : C ⊆ faces W) :
    blockLinkSupport (N := N) (C.image (castPlaq h)) = castLink h '' blockLinkSupport C := by
  ext ℓ
  simp only [blockLinkSupport_eq, Set.mem_setOf_eq, Set.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, hℓ⟩
    rw [plaqLinkSet_castPlaq h (noWrap_of_mem_faces hW (hC hp))] at hℓ
    obtain ⟨ℓ', hℓ', rfl⟩ := Finset.mem_image.mp hℓ
    exact ⟨ℓ', ⟨p, hp, hℓ'⟩, rfl⟩
  · rintro ⟨ℓ', ⟨p, hp, hℓ'⟩, rfl⟩
    refine ⟨castPlaq h p, ⟨p, hp, rfl⟩, ?_⟩
    rw [plaqLinkSet_castPlaq h (noWrap_of_mem_faces hW (hC hp))]
    exact Finset.mem_image_of_mem _ hℓ'

end WindowCast

/-! ## A.3 Polymers and families -/

section Polymers
open scoped Classical
variable {M N : ℕ} [NeZero M] [NeZero N]

theorem plaquetteGraph_adj_cast (h : M ≤ N) {p q : Site M × Dir × Dir}
    (hp : NoWrap M p.1) (hq : NoWrap M q.1) :
    (plaquetteGraph N).Adj (castPlaq h p) (castPlaq h q) ↔ (plaquetteGraph M).Adj p q := by
  simp only [plaquetteGraph, plaquetteShareLink, ne_eq]
  rw [plaqLinkSet_castPlaq h hp, plaqLinkSet_castPlaq h hq,
    ← Finset.image_inter _ _ (castLink_injective h), Finset.image_nonempty,
    (castPlaq_injective h).eq_iff]

theorem connectedWithin_image (h : M ≤ N) {W : Finset (Link M)} (hW : Good W)
    {C : Finset (Site M × Dir × Dir)} (hC : C ⊆ faces W) {p q : Site M × Dir × Dir}
    (hpq : connectedWithin C p q) :
    connectedWithin (C.image (castPlaq h)) (castPlaq h p) (castPlaq h q) := by
  obtain ⟨hp, hq, hr⟩ := hpq
  refine ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq, ?_⟩
  let φ : (plaquetteGraph M).induce (↑C : Set (Site M × Dir × Dir)) →g
      (plaquetteGraph N).induce (↑(C.image (castPlaq h)) : Set (Site N × Dir × Dir)) :=
    { toFun := fun a => ⟨castPlaq h a.1, Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_coe.mp a.2))⟩
      map_rel' := by
        intro a b hab
        simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype] at hab ⊢
        exact (plaquetteGraph_adj_cast h (noWrap_of_mem_faces hW (hC (Finset.mem_coe.mp a.2)))
          (noWrap_of_mem_faces hW (hC (Finset.mem_coe.mp b.2)))).mpr hab }
  exact hr.map φ

theorem connectedWithin_of_image (h : M ≤ N) {W : Finset (Link M)} (hW : Good W)
    {C : Finset (Site M × Dir × Dir)} (hC : C ⊆ faces W) {p q : Site M × Dir × Dir}
    (hp : p ∈ C) (hq : q ∈ C)
    (hpq : connectedWithin (C.image (castPlaq h)) (castPlaq h p) (castPlaq h q)) :
    connectedWithin C p q := by
  obtain ⟨_, _, hr⟩ := hpq
  refine ⟨hp, hq, ?_⟩
  have hinv : ∀ a : ↑(↑(C.image (castPlaq h)) : Set (Site N × Dir × Dir)),
      ∃ b : Site M × Dir × Dir, b ∈ C ∧ castPlaq h b = a.1 := fun a => by
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp (Finset.mem_coe.mp a.2); exact ⟨b, hb, hba⟩
  let ψ : (plaquetteGraph N).induce (↑(C.image (castPlaq h)) : Set (Site N × Dir × Dir)) →g
      (plaquetteGraph M).induce (↑C : Set (Site M × Dir × Dir)) :=
    { toFun := fun a => ⟨Classical.choose (hinv a), Finset.mem_coe.mpr (Classical.choose_spec (hinv a)).1⟩
      map_rel' := by
        intro a b hab
        simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype] at hab ⊢
        have ha := (Classical.choose_spec (hinv a)); have hb := (Classical.choose_spec (hinv b))
        rw [← ha.2, ← hb.2] at hab
        exact (plaquetteGraph_adj_cast h (noWrap_of_mem_faces hW (hC ha.1))
          (noWrap_of_mem_faces hW (hC hb.1))).mp hab }
  have hp' : castPlaq h p ∈ (↑(C.image (castPlaq h)) : Set (Site N × Dir × Dir)) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp)
  have hq' : castPlaq h q ∈ (↑(C.image (castPlaq h)) : Set (Site N × Dir × Dir)) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq)
  have hm : ((plaquetteGraph M).induce (↑C : Set (Site M × Dir × Dir))).Reachable
      (ψ ⟨castPlaq h p, hp'⟩) (ψ ⟨castPlaq h q, hq'⟩) := hr.map ψ
  have e1 : ψ ⟨castPlaq h p, hp'⟩ = ⟨p, Finset.mem_coe.mpr hp⟩ := by
    apply Subtype.ext
    exact castPlaq_injective h (Classical.choose_spec (hinv ⟨castPlaq h p, hp'⟩)).2
  have e2 : ψ ⟨castPlaq h q, hq'⟩ = ⟨q, Finset.mem_coe.mpr hq⟩ := by
    apply Subtype.ext
    exact castPlaq_injective h (Classical.choose_spec (hinv ⟨castPlaq h q, hq'⟩)).2
  rw [e1, e2] at hm
  exact hm

theorem isPolymer_image_iff (h : M ≤ N) {W : Finset (Link M)} (hW : Good W)
    {C : Finset (Site M × Dir × Dir)} (hC : C ⊆ faces W) :
    IsPlaquettePolymer (N := N) (C.image (castPlaq h)) ↔ IsPlaquettePolymer C := by
  unfold IsPlaquettePolymer IntrinsicallyConnected
  constructor
  · rintro ⟨hne, _, hconn⟩
    refine ⟨Finset.image_nonempty.mp hne, fun p hp => (mem_faces.mp (hC hp)).1, ?_⟩
    intro p hp q hq
    exact connectedWithin_of_image h hW hC hp hq
      (hconn _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq))
  · rintro ⟨hne, _, hconn⟩
    refine ⟨Finset.image_nonempty.mpr hne, ?_, ?_⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact castPlaq_mem_admissible h (mem_faces.mp (hC hp)).1
    · intro q hq q' hq'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hq'
      exact connectedWithin_image h hW hC (hconn p hp p' hp')

/-- Allowed polymers are exactly the sets of faces (generic in the extent). -/
theorem val_subset_faces_of_allowed {K : ℕ} [NeZero K] (W : Finset (Link K)) (η : Polymer K)
    (hη : regionAllowed (N := K) (r W) η) : η.val ⊆ faces W := by
  have hpol := isPolymer_of_mem_all η.property
  rw [subset_faces_iff_support hpol.2.1]
  unfold regionAllowed typedTouchesSupport blockTouchesSupport at hη
  exact not_not.mp hη

theorem allowed_of_val_subset_faces {K : ℕ} [NeZero K] (W : Finset (Link K)) (η : Polymer K)
    (hη : η.val ⊆ faces W) : regionAllowed (N := K) (r W) η := by
  have hpol := isPolymer_of_mem_all η.property
  unfold regionAllowed typedTouchesSupport blockTouchesSupport
  exact not_not.mpr ((subset_faces_iff_support hpol.2.1).mp hη)

theorem isPolymer_singleton {K : ℕ} [NeZero K] (q : Site K × Dir × Dir)
    (hq : q ∈ admissiblePlaquettes K) :
    IsPlaquettePolymer ({q} : Finset (Site K × Dir × Dir)) := by
  refine ⟨Finset.singleton_nonempty q, by simpa using hq, ?_⟩
  intro p hp p' hp'
  rw [Finset.mem_singleton] at hp hp'
  subst hp; subst hp'
  exact connectedWithin_refl (Finset.mem_singleton_self _)

theorem default_admissible {K : ℕ} [NeZero K] :
    (((0, 0, 0, 0), (0 : Dir), (1 : Dir)) : Site K × Dir × Dir) ∈ admissiblePlaquettes K := by
  unfold admissiblePlaquettes
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one⟩

noncomputable def defaultPolymer (K : ℕ) [NeZero K] : Polymer K :=
  ⟨{((0, 0, 0, 0), (0 : Dir), (1 : Dir))}, mem_all_of_isPolymer (isPolymer_singleton _ default_admissible)⟩

noncomputable def liftPoly (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) (η : Polymer M) : Polymer N :=
  if hη : η.val ⊆ faces W then
    ⟨η.val.image (castPlaq h),
      mem_all_of_isPolymer ((isPolymer_image_iff h hW hη).mpr (isPolymer_of_mem_all η.property))⟩
  else defaultPolymer N

noncomputable def lowerPoly (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) (η : Polymer N) : Polymer M :=
  if hη : η.val ⊆ faces (WN h W) then
    ⟨(faces W).filter (fun p => castPlaq h p ∈ η.val),
      mem_all_of_isPolymer (by
        have hsub : (faces W).filter (fun p => castPlaq h p ∈ η.val) ⊆ faces W :=
          Finset.filter_subset _ _
        have himg : ((faces W).filter (fun p => castPlaq h p ∈ η.val)).image (castPlaq h) = η.val := by
          ext q; constructor
          · intro hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact (Finset.mem_filter.mp hp).2
          · intro hq
            have hq' : q ∈ (faces W).image (castPlaq h) := by
              rw [← faces_WN_eq_image h hW]; exact hη hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq'
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hq⟩)
        rw [← isPolymer_image_iff h hW hsub, himg]
        exact isPolymer_of_mem_all η.property)⟩
  else defaultPolymer M

theorem liftPoly_val (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) {η : Polymer M}
    (hη : η.val ⊆ faces W) : (liftPoly h hW η).val = η.val.image (castPlaq h) := by
  unfold liftPoly; rw [dif_pos hη]

theorem lowerPoly_val (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) {η : Polymer N}
    (hη : η.val ⊆ faces (WN h W)) :
    (lowerPoly h hW η).val = (faces W).filter (fun p => castPlaq h p ∈ η.val) := by
  unfold lowerPoly; rw [dif_pos hη]

theorem lowerPoly_liftPoly (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) {η : Polymer M}
    (hη : η.val ⊆ faces W) : lowerPoly h hW (liftPoly h hW η) = η := by
  apply Subtype.ext
  have hsub : (liftPoly h hW η).val ⊆ faces (WN h W) := by
    rw [liftPoly_val h hW hη, faces_WN_eq_image h hW]; exact Finset.image_subset_image hη
  rw [lowerPoly_val h hW hsub, liftPoly_val h hW hη]
  ext p; constructor
  · intro hp
    obtain ⟨_, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨p', hp', hpp'⟩ := Finset.mem_image.mp hp2
    rw [castPlaq_injective h hpp'] at hp'; exact hp'
  · intro hp
    exact Finset.mem_filter.mpr ⟨hη hp, Finset.mem_image_of_mem _ hp⟩

theorem liftPoly_lowerPoly (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) {η : Polymer N}
    (hη : η.val ⊆ faces (WN h W)) : liftPoly h hW (lowerPoly h hW η) = η := by
  apply Subtype.ext
  have hsub : (lowerPoly h hW η).val ⊆ faces W := by
    rw [lowerPoly_val h hW hη]; exact Finset.filter_subset _ _
  rw [liftPoly_val h hW hsub, lowerPoly_val h hW hη]
  ext q; constructor
  · intro hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hp).2
  · intro hq
    have hq' : q ∈ (faces W).image (castPlaq h) := by
      rw [← faces_WN_eq_image h hW]; exact hη hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq'
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hq⟩)

theorem plaquetteCompatible_lift (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) {η θ : Polymer M}
    (hη : η.val ⊆ faces W) (hθ : θ.val ⊆ faces W) :
    PlaquetteCompatible (liftPoly h hW η).val (liftPoly h hW θ).val ↔ PlaquetteCompatible η.val θ.val := by
  unfold PlaquetteCompatible
  rw [liftPoly_val h hW hη, liftPoly_val h hW hθ, blockLinkSupport_image h hW hη,
    blockLinkSupport_image h hW hθ]
  exact Set.disjoint_image_iff (castLink_injective h)

theorem liftFam_mem (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) {Γ : Finset (Polymer M)}
    (hΓ : Γ ∈ regionAllowedFamilies (N := M) (r W)) :
    Γ.image (liftPoly h hW) ∈ regionAllowedFamilies (N := N) (r (WN h W)) := by
  rw [mem_regionAllowedFamilies] at hΓ
  obtain ⟨hcomp, hall⟩ := hΓ
  refine mem_regionAllowedFamilies.mpr ⟨?_, ?_⟩
  · intro η' hη' θ' hθ' hne
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hη'
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hθ'
    have hηc := val_subset_faces_of_allowed W η (hall η hη)
    have hθc := val_subset_faces_of_allowed W θ (hall θ hθ)
    rw [plaquetteCompatible_lift h hW hηc hθc]
    exact hcomp η hη θ hθ (fun e => hne (congrArg _ e))
  · intro η' hη'
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hη'
    refine allowed_of_val_subset_faces _ _ ?_
    rw [liftPoly_val h hW (val_subset_faces_of_allowed W η (hall η hη)), faces_WN_eq_image h hW]
    exact Finset.image_subset_image (val_subset_faces_of_allowed W η (hall η hη))

theorem lowerFam_mem (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) {Γ : Finset (Polymer N)}
    (hΓ : Γ ∈ regionAllowedFamilies (N := N) (r (WN h W))) :
    Γ.image (lowerPoly h hW) ∈ regionAllowedFamilies (N := M) (r W) := by
  rw [mem_regionAllowedFamilies] at hΓ
  obtain ⟨hcomp, hall⟩ := hΓ
  refine mem_regionAllowedFamilies.mpr ⟨?_, ?_⟩
  · intro η' hη' θ' hθ' hne
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hη'
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hθ'
    have hηf := val_subset_faces_of_allowed _ η (hall η hη)
    have hθf := val_subset_faces_of_allowed _ θ (hall θ hθ)
    have hηc : (lowerPoly h hW η).val ⊆ faces W := by
      rw [lowerPoly_val h hW hηf]; exact Finset.filter_subset _ _
    have hθc : (lowerPoly h hW θ).val ⊆ faces W := by
      rw [lowerPoly_val h hW hθf]; exact Finset.filter_subset _ _
    rw [← plaquetteCompatible_lift h hW hηc hθc, liftPoly_lowerPoly h hW hηf, liftPoly_lowerPoly h hW hθf]
    exact hcomp η hη θ hθ (fun e => hne (congrArg _ e))
  · intro η' hη'
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hη'
    refine allowed_of_val_subset_faces _ _ ?_
    rw [lowerPoly_val h hW (val_subset_faces_of_allowed _ η (hall η hη))]
    exact Finset.filter_subset _ _

theorem lowerFam_liftFam (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) {Γ : Finset (Polymer M)}
    (hΓ : Γ ∈ regionAllowedFamilies (N := M) (r W)) :
    (Γ.image (liftPoly h hW)).image (lowerPoly h hW) = Γ := by
  rw [mem_regionAllowedFamilies] at hΓ
  obtain ⟨_, hall⟩ := hΓ
  rw [Finset.image_image]
  refine (Finset.image_congr (fun η hη => ?_)).trans Finset.image_id'
  exact lowerPoly_liftPoly h hW (val_subset_faces_of_allowed W η (hall η hη))

theorem liftFam_lowerFam (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) {Γ : Finset (Polymer N)}
    (hΓ : Γ ∈ regionAllowedFamilies (N := N) (r (WN h W))) :
    (Γ.image (lowerPoly h hW)).image (liftPoly h hW) = Γ := by
  rw [mem_regionAllowedFamilies] at hΓ
  obtain ⟨_, hall⟩ := hΓ
  rw [Finset.image_image]
  refine (Finset.image_congr (fun η hη => ?_)).trans Finset.image_id'
  exact liftPoly_lowerPoly h hW (val_subset_faces_of_allowed _ η (hall η hη))

end Polymers

/-! ## A.4 Weights, sums and the quotient -/

section Weights
open scoped Classical
variable {M N : ℕ} [NeZero M] [NeZero N]
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

/-- The window index type. -/
abbrev Lw (W : Finset (Link M)) : Type := {ℓ : Link M // ℓ ∈ W}
def ιM (W : Finset (Link M)) : Lw W → Link M := Subtype.val
def ιN (h : M ≤ N) (W : Finset (Link M)) : Lw W → Link N := fun l => castLink h l.1
omit [NeZero M] in
theorem ιM_injective (W : Finset (Link M)) : Function.Injective (ιM W) := Subtype.val_injective
omit [NeZero M] [NeZero N] in
theorem ιN_injective (h : M ≤ N) (W : Finset (Link M)) : Function.Injective (ιN h W) :=
  fun _ _ hab => Subtype.val_injective (castLink_injective h hab)

/-- Configurations agreeing on the window. -/
def AgreeOnWindow (h : M ≤ N) (W : Finset (Link M)) (U₁ : Config M G) (U₂ : Config N G) : Prop :=
  ∀ ℓ ∈ W, U₁ ℓ = U₂ (castLink h ℓ)

omit [NeZero M] [NeZero N] [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem agree_iff (h : M ≤ N) (W : Finset (Link M)) (U₁ : Config M G) (U₂ : Config N G) :
    (∀ l : Lw W, U₁ (ιM W l) = U₂ (ιN h W l)) ↔ AgreeOnWindow h W U₁ U₂ := by
  constructor
  · intro H ℓ hℓ; exact H ⟨ℓ, hℓ⟩
  · intro H l; exact H l.1 l.2

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem plaquetteActivity_agree (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) (β : ℝ) (χ : G → ℝ)
    {q : Site M × Dir × Dir} (hq : q ∈ faces W) {U₁ : Config M G} {U₂ : Config N G}
    (hU : AgreeOnWindow h W U₁ U₂) :
    plaquetteActivity β χ U₂ (castPlaq h q) = plaquetteActivity β χ U₁ q := by
  have hnw := noWrap_of_mem_faces hW hq
  have hl := (mem_faces.mp hq).2
  obtain ⟨x, μ, ν⟩ := q
  have e1 : U₁ (x, μ) = U₂ (castSite h x, μ) := hU (x, μ) (hl (by simp [plaqLinkSet]))
  have e2 : U₁ (shift x μ, ν) = U₂ (castSite h (shift x μ), ν) :=
    hU (shift x μ, ν) (hl (by simp [plaqLinkSet]))
  have e3 : U₁ (shift x ν, μ) = U₂ (castSite h (shift x ν), μ) :=
    hU (shift x ν, μ) (hl (by simp [plaqLinkSet]))
  have e4 : U₁ (x, ν) = U₂ (castSite h x, ν) := hU (x, ν) (hl (by simp [plaqLinkSet]))
  unfold plaquetteActivity localPlaquetteAction plaquette castPlaq
  dsimp only
  rw [← castSite_shift h hnw μ, ← castSite_shift h hnw ν, ← e1, ← e2, ← e3, ← e4]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem blockActivity_agree (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) (β : ℝ) (χ : G → ℝ)
    {C : Finset (Site M × Dir × Dir)} (hC : C ⊆ faces W) {U₁ : Config M G} {U₂ : Config N G}
    (hU : AgreeOnWindow h W U₁ U₂) :
    blockActivity β χ (C.image (castPlaq h)) U₂ = blockActivity β χ C U₁ := by
  unfold blockActivity
  rw [Finset.prod_image (fun a _ b _ hab => castPlaq_injective h hab)]
  exact Finset.prod_congr rfl (fun q hq => plaquetteActivity_agree h hW β χ (hC hq) hU)

theorem measurable_blockActivity {K : ℕ} [NeZero K] (β : ℝ) {χ : G → ℝ} (mχ : Measurable χ)
    (C : Finset (Site K × Dir × Dir)) :
    Measurable (fun U : Config K G => blockActivity β χ C U) := by
  unfold blockActivity
  exact Finset.measurable_prod _ (fun p _ => measurable_plaquetteActivity β mχ p)

theorem polymerWeight_image (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) (β : ℝ) (χ : G → ℝ)
    {C : Finset (Site M × Dir × Dir)} (hC : C ⊆ faces W) :
    polymerWeight (N := N) μm β χ (C.image (castPlaq h)) = polymerWeight (N := M) μm β χ C := by
  rw [polymerWeight_eq_integral, polymerWeight_eq_integral]
  exact integral_eq_of_window_agree μm (ιN_injective h W) (ιM_injective W)
    (fun U₂ U₁ hU => blockActivity_agree h hW β χ hC ((agree_iff h W U₁ U₂).mp (fun l => (hU l).symm)))

theorem rawFamily_liftFam (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) {Γ : Finset (Polymer M)}
    (hΓ : Γ ∈ regionAllowedFamilies (N := M) (r W)) :
    rawFamily (Γ.image (liftPoly h hW)) = (rawFamily Γ).image (fun C => C.image (castPlaq h)) := by
  rw [mem_regionAllowedFamilies] at hΓ
  obtain ⟨_, hall⟩ := hΓ
  unfold rawFamily
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr (fun η hη => liftPoly_val h hW (val_subset_faces_of_allowed W η (hall η hη)))

theorem blockTouchesSupport_image (h : M ≤ N) {W : Finset (Link M)} (hW : Good W)
    {C : Finset (Site M × Dir × Dir)} (hC : C ⊆ faces W) (s : Set (Link M)) :
    blockTouchesSupport (N := N) (C.image (castPlaq h)) (castLink h '' s)
      ↔ blockTouchesSupport (N := M) C s := by
  unfold blockTouchesSupport
  rw [blockLinkSupport_image h hW hC, Set.disjoint_image_iff (castLink_injective h)]

theorem markedRawFamilyWeight_lift (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) (β : ℝ)
    (χ : G → ℝ)
    {fM : Config M G → ℝ} {fN : Config N G → ℝ}
    (hagree : ∀ (U₁ : Config M G) (U₂ : Config N G), AgreeOnWindow h W U₁ U₂ → fM U₁ = fN U₂)
    (s : Set (Link M)) {Γ : Finset (Polymer M)} (hΓ : Γ ∈ regionAllowedFamilies (N := M) (r W)) :
    markedRawFamilyWeight μm β χ fN (castLink h '' s) (rawFamily (Γ.image (liftPoly h hW)))
      = markedRawFamilyWeight μm β χ fM s (rawFamily Γ) := by
  have hΓ' := hΓ
  rw [mem_regionAllowedFamilies] at hΓ'
  obtain ⟨_, hall⟩ := hΓ'
  have hraw : ∀ C ∈ rawFamily Γ, C ⊆ faces W := by
    intro C hC
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hC
    exact val_subset_faces_of_allowed W η (hall η hη)
  have hinj : ∀ a ∈ rawFamily Γ, ∀ b ∈ rawFamily Γ,
      a.image (castPlaq h) = b.image (castPlaq h) → a = b :=
    fun a _ b _ hab => Finset.image_injective (castPlaq_injective h) hab
  rw [rawFamily_liftFam h hW hΓ]
  unfold markedRawFamilyWeight touchingFamily remoteFamily
  rw [Finset.filter_image, Finset.filter_image]
  have htouch : (rawFamily Γ).filter (fun C => blockTouchesSupport (N := N) (C.image (castPlaq h)) (castLink h '' s))
      = (rawFamily Γ).filter (fun C => blockTouchesSupport (N := M) C s) :=
    Finset.filter_congr (fun C hC => blockTouchesSupport_image h hW (hraw C hC) s)
  have hrem : (rawFamily Γ).filter (fun C => ¬ blockTouchesSupport (N := N) (C.image (castPlaq h)) (castLink h '' s))
      = (rawFamily Γ).filter (fun C => ¬ blockTouchesSupport (N := M) C s) :=
    Finset.filter_congr (fun C hC => not_congr (blockTouchesSupport_image h hW (hraw C hC) s))
  rw [htouch, hrem]
  rw [Finset.prod_image (s := (rawFamily Γ).filter (fun C => ¬ blockTouchesSupport (N := M) C s))
    (g := fun C => C.image (castPlaq h))
    (fun a ha b hb hab => hinj a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb) hab)]
  have hinjT : ∀ a ∈ (rawFamily Γ).filter (fun C => blockTouchesSupport (N := M) C s),
      ∀ b ∈ (rawFamily Γ).filter (fun C => blockTouchesSupport (N := M) C s),
      (fun C => C.image (castPlaq h)) a = (fun C => C.image (castPlaq h)) b → a = b :=
    fun a ha b hb hab => hinj a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb) hab
  congr 1
  · refine integral_eq_of_window_agree μm (ιN_injective h W) (ιM_injective W) ?_
    intro U₂ U₁ hU
    have hA : AgreeOnWindow h W U₁ U₂ := (agree_iff h W U₁ U₂).mp (fun l => (hU l).symm)
    rw [Finset.prod_image hinjT, hagree U₁ U₂ hA]
    congr 1
    exact Finset.prod_congr rfl (fun C hC => blockActivity_agree h hW β χ
      (hraw C (Finset.mem_of_mem_filter C hC)) hA)
  · exact Finset.prod_congr rfl (fun C hC => polymerWeight_image μm h hW β χ
      (hraw C (Finset.mem_of_mem_filter C hC)))

theorem activityRestrictedMarkedGas_transport (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) (β : ℝ)
    (χ : G → ℝ)
    {fM : Config M G → ℝ} {fN : Config N G → ℝ}
    (hagree : ∀ (U₁ : Config M G) (U₂ : Config N G), AgreeOnWindow h W U₁ U₂ → fM U₁ = fN U₂)
    (s : Set (Link M)) :
    activityRestrictedMarkedGas μm β χ fN (castLink h '' s) (r (WN h W))
      = activityRestrictedMarkedGas μm β χ fM s (r W) := by
  unfold activityRestrictedMarkedGas
  symm
  refine Finset.sum_nbij' (fun Γ => Γ.image (liftPoly h hW)) (fun Γ => Γ.image (lowerPoly h hW))
    (fun Γ hΓ => liftFam_mem h hW hΓ) (fun Γ hΓ => lowerFam_mem h hW hΓ)
    (fun Γ hΓ => lowerFam_liftFam h hW hΓ) (fun Γ hΓ => liftFam_lowerFam h hW hΓ) ?_
  intro Γ hΓ
  exact (markedRawFamilyWeight_lift μm h hW β χ hagree s hΓ).symm

theorem activityRestrictedPolymerGas_transport (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) (β : ℝ)
    (χ : G → ℝ) :
    activityRestrictedPolymerGas μm β χ (r (WN h W)) = activityRestrictedPolymerGas (N := M) μm β χ (r W) := by
  rw [← activityRestrictedMarkedGas_one_empty, ← activityRestrictedMarkedGas_one_empty]
  have := activityRestrictedMarkedGas_transport μm h hW β χ (fM := fun _ => (1:ℝ)) (fN := fun _ => (1:ℝ))
    (fun _ _ _ => rfl) (∅ : Set (Link M))
  rwa [Set.image_empty] at this

/-- **MAIN (A):** the restricted functionals of a transported window coincide, for marks
    that agree on configurations agreeing on the window, with transported support. -/
theorem activityRestrictedExpectation_transport (h : M ≤ N) {W : Finset (Link M)} (hW : Good W) (β : ℝ)
    (χ : G → ℝ)
    {fM : Config M G → ℝ} {fN : Config N G → ℝ}
    (hagree : ∀ (U₁ : Config M G) (U₂ : Config N G), AgreeOnWindow h W U₁ U₂ → fM U₁ = fN U₂)
    (s : Set (Link M)) :
    activityRestrictedExpectation μm β χ fN (castLink h '' s) (r (WN h W))
      = activityRestrictedExpectation μm β χ fM s (r W) := by
  unfold activityRestrictedExpectation
  rw [activityRestrictedMarkedGas_transport μm h hW β χ hagree s,
    activityRestrictedPolymerGas_transport μm h hW β χ]

end Weights

end ActivityWindow
end LatticeGauge

/-! ## Kernel certificates -/
#print axioms LatticeGauge.ActivityWindow.extend
#print axioms LatticeGauge.ActivityWindow.extend_apply
#print axioms LatticeGauge.ActivityWindow.measurable_extend
#print axioms LatticeGauge.ActivityWindow.integral_eq_integral_window
#print axioms LatticeGauge.ActivityWindow.integral_eq_of_window_agree
#print axioms LatticeGauge.ActivityWindow.castSite
#print axioms LatticeGauge.ActivityWindow.castLink
#print axioms LatticeGauge.ActivityWindow.castPlaq
#print axioms LatticeGauge.ActivityWindow.castSite_injective
#print axioms LatticeGauge.ActivityWindow.castLink_injective
#print axioms LatticeGauge.ActivityWindow.castPlaq_injective
#print axioms LatticeGauge.ActivityWindow.NoWrap
#print axioms LatticeGauge.ActivityWindow.castLE_add_one
#print axioms LatticeGauge.ActivityWindow.castSite_shift
#print axioms LatticeGauge.ActivityWindow.plaqLinkSet_castPlaq
#print axioms LatticeGauge.ActivityWindow.castPlaq_mem_admissible
#print axioms LatticeGauge.ActivityWindow.r
#print axioms LatticeGauge.ActivityWindow.faces
#print axioms LatticeGauge.ActivityWindow.mem_faces
#print axioms LatticeGauge.ActivityWindow.blockLinkSupport_eq
#print axioms LatticeGauge.ActivityWindow.subset_faces_iff_support
#print axioms LatticeGauge.ActivityWindow.WN
#print axioms LatticeGauge.ActivityWindow.Good
#print axioms LatticeGauge.ActivityWindow.noWrap_of_mem_faces
#print axioms LatticeGauge.ActivityWindow.plaqLinkSet_faces_subset_WN
#print axioms LatticeGauge.ActivityWindow.faces_WN_eq_image
#print axioms LatticeGauge.ActivityWindow.blockLinkSupport_image
#print axioms LatticeGauge.ActivityWindow.plaquetteGraph_adj_cast
#print axioms LatticeGauge.ActivityWindow.connectedWithin_image
#print axioms LatticeGauge.ActivityWindow.connectedWithin_of_image
#print axioms LatticeGauge.ActivityWindow.isPolymer_image_iff
#print axioms LatticeGauge.ActivityWindow.val_subset_faces_of_allowed
#print axioms LatticeGauge.ActivityWindow.allowed_of_val_subset_faces
#print axioms LatticeGauge.ActivityWindow.isPolymer_singleton
#print axioms LatticeGauge.ActivityWindow.default_admissible
#print axioms LatticeGauge.ActivityWindow.defaultPolymer
#print axioms LatticeGauge.ActivityWindow.liftPoly
#print axioms LatticeGauge.ActivityWindow.lowerPoly
#print axioms LatticeGauge.ActivityWindow.liftPoly_val
#print axioms LatticeGauge.ActivityWindow.lowerPoly_val
#print axioms LatticeGauge.ActivityWindow.lowerPoly_liftPoly
#print axioms LatticeGauge.ActivityWindow.liftPoly_lowerPoly
#print axioms LatticeGauge.ActivityWindow.plaquetteCompatible_lift
#print axioms LatticeGauge.ActivityWindow.liftFam_mem
#print axioms LatticeGauge.ActivityWindow.lowerFam_mem
#print axioms LatticeGauge.ActivityWindow.lowerFam_liftFam
#print axioms LatticeGauge.ActivityWindow.liftFam_lowerFam
#print axioms LatticeGauge.ActivityWindow.Lw
#print axioms LatticeGauge.ActivityWindow.ιM
#print axioms LatticeGauge.ActivityWindow.ιN
#print axioms LatticeGauge.ActivityWindow.ιM_injective
#print axioms LatticeGauge.ActivityWindow.ιN_injective
#print axioms LatticeGauge.ActivityWindow.AgreeOnWindow
#print axioms LatticeGauge.ActivityWindow.agree_iff
#print axioms LatticeGauge.ActivityWindow.plaquetteActivity_agree
#print axioms LatticeGauge.ActivityWindow.blockActivity_agree
#print axioms LatticeGauge.ActivityWindow.measurable_blockActivity
#print axioms LatticeGauge.ActivityWindow.polymerWeight_image
#print axioms LatticeGauge.ActivityWindow.rawFamily_liftFam
#print axioms LatticeGauge.ActivityWindow.blockTouchesSupport_image
#print axioms LatticeGauge.ActivityWindow.markedRawFamilyWeight_lift
#print axioms LatticeGauge.ActivityWindow.activityRestrictedMarkedGas_transport
#print axioms LatticeGauge.ActivityWindow.activityRestrictedPolymerGas_transport
#print axioms LatticeGauge.ActivityWindow.activityRestrictedExpectation_transport
