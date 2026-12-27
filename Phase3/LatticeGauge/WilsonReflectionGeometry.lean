/-
# Stone 68 (I) — Time reflection of the lattice: sites, links, configurations, faces and energies

Scientific architecture: GPT Astra / Can (tape 68-A, feasibility; tape 68-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W68_Reflect.lean`
(gate 68-A, 2026-12-22). Human coordination: Jucelha Carvalho. Base: commit cd862831c98d5bbab8413d2bd6f0c389a2825700
(Version 67).

## The question

How is the lattice `ℤ⁴` reflected in the plane of sites `t = 0`, and how do the Wilson plaquette energies of
Stone 66 transport under that reflection?

## The statement

* **A1.** `σ x = (−t, x₁, x₂, x₃)` on sites; the height `z ℓ = 2t + [d = 0]` of a link; the reflected link
  `ρ ℓ = (σ x − e 0, d)` when `d = 0` and `(σ x, d)` otherwise; the reflected configuration
  `θ U ℓ = (U (ρ ℓ))⁻¹` when `d = 0` and `U (ρ ℓ)` otherwise; `Θ f = f ∘ θ`. All are involutions
  (`σ_σ`, `ρ_ρ`, `θ_θ`, `Θ_Θ`), `z (ρ ℓ) = −z ℓ`, `θ` is measurable, and `IsLocal (Θ f) (s.image ρ) C`
  (`isLocal_Θ`). `Pos s`: every link of `s` has height `≥ 0` (the closed positive half); `Plane s`: height `0`
  (spatial links based at `t = 0`); these links are fixed by `ρ` and `θ` (`ρ_of_z_zero`, `θ_apply_of_z_zero`),
  so a plane observable is fixed by `Θ` (`Θ_of_plane`). The temporal link based at `t = 0` has height `1`, its
  reflection height `−1`: no temporal link lies in the plane.
* **A2.** The reflected face `ρP (x, a, b)` has the same directions and base `σ x − e 0` if `a = 0`, `σ x`
  otherwise; it is an involution preserving `Adm`, and `faceLinks (ρP p) = (faceLinks p).image ρ` on admissible
  faces (`faceLinks_ρP`). The heights of the links of an admissible face lie in `[2t, 2t + 2]`
  (`z_faceLinks_bounds`): a face with one strictly positive link has all links nonnegative, and dually. Hence
  the energy support of a strictly positive block is nonnegative (`starΛ_nonneg`), and `FΛ (ρ ∘ b)` consists of
  the reflected faces of `FΛ b` (`mem_FΛ_ρ`).
* **A3.** On the reflected temporal face the word reads `A⁻¹ D C B⁻¹ = A⁻¹ W⁻¹ A` with `W = A B C⁻¹ D⁻¹`
  (`reflected_word_group`, any group). For a class function invariant under inversion,
  `h χ p (θ U) = h χ (ρP p) U` on admissible faces (`h_θ`); spatial faces transport without conjugation
  (`word_θ_space`). The block energy and the Wilson weight transport: `HΛ χ b (θ U) = HΛ χ (ρ ∘ b) U`,
  `bΛ β χ b (θ U) = bΛ β χ (ρ ∘ b) U`.

## What is and is not claimed

Geometry and algebra only; no measure on `Ω G` enters. The two hypotheses on `χ` (`IsClassFunction χ` and
`∀ g, χ g⁻¹ = χ g`) are stated where used (A3) and are not deduced from the regime. The reflection is in a plane
of sites, not between two time slices; the axis `0` is called time by geometric convention only. The group
identity of A3 adapts the prototype `C1_Reflexao.reflectedWord` of the feasibility tape (an abstract prototype
adapted by the constructor, not compiled by the coordination).
-/
import LatticeGauge.WilsonSpatialCovariance
import LatticeGauge.GaugeInvariance

open MeasureTheory Finset

namespace LatticeGauge.LocalLimit.Ext.W66.S68

/-! ## A1 — sites, links, heights -/

/-- Time reflection of a site: `(t, x₁, x₂, x₃) ↦ (−t, x₁, x₂, x₃)`. -/
def σ (x : ZSite) : ZSite := (-x.1, x.2.1, x.2.2.1, x.2.2.2)

theorem σ_σ (x : ZSite) : σ (σ x) = x := by
  obtain ⟨t, a, b, c⟩ := x; simp [σ]

theorem σ_injective : Function.Injective σ := fun x y h => by rw [← σ_σ x, h, σ_σ]

/-- The reflection of a site in the plane `t = 0` is the site itself. -/
theorem σ_of_zero {x : ZSite} (h : x.1 = 0) : σ x = x := by
  obtain ⟨t, a, b, c⟩ := x; simp only at h; subst h; simp [σ]

theorem σ_add_e0 (x : ZSite) : σ (x + e 0) = σ x - e 0 := by
  obtain ⟨t, a, b, c⟩ := x; simp [σ, e, Prod.ext_iff]; ring

theorem σ_sub_e0 (x : ZSite) : σ (x - e 0) = σ x + e 0 := by
  obtain ⟨t, a, b, c⟩ := x; simp [σ, e, Prod.ext_iff]; ring

theorem σ_add_e_of_ne {x : ZSite} {j : Dir} (hj : j ≠ 0) : σ (x + e j) = σ x + e j := by
  obtain ⟨t, a, b, c⟩ := x
  fin_cases j
  · exact absurd rfl hj
  all_goals simp [σ, e, Prod.ext_iff]

/-- The height of a link: `2t` for a spatial link, `2t + 1` for a temporal one. -/
def z (ℓ : ZLink) : ℤ := 2 * ℓ.1.1 + if ℓ.2 = 0 then 1 else 0

/-- The reflected link: a temporal link with base `t` goes to base `−t − 1`, a spatial one to `−t`. -/
def ρ (ℓ : ZLink) : ZLink := if ℓ.2 = 0 then (σ ℓ.1 - e 0, ℓ.2) else (σ ℓ.1, ℓ.2)

theorem ρ_dir (ℓ : ZLink) : (ρ ℓ).2 = ℓ.2 := by
  unfold ρ; split_ifs <;> rfl

theorem ρ_time {x : ZSite} : ρ (x, 0) = (σ x - e 0, 0) := by simp [ρ]

theorem ρ_space {x : ZSite} {d : Dir} (hd : d ≠ 0) : ρ (x, d) = (σ x, d) := by simp [ρ, hd]

theorem ρ_ρ (ℓ : ZLink) : ρ (ρ ℓ) = ℓ := by
  obtain ⟨x, d⟩ := ℓ
  by_cases hd : d = 0
  · subst hd; rw [ρ_time, ρ_time, σ_sub_e0, σ_σ, add_sub_cancel_right]
  · rw [ρ_space hd, ρ_space hd, σ_σ]

theorem ρ_injective : Function.Injective ρ := fun a b h => by rw [← ρ_ρ a, h, ρ_ρ]

theorem ρ_mem_image_iff {s : Finset ZLink} {ℓ : ZLink} : ρ ℓ ∈ s.image ρ ↔ ℓ ∈ s := by
  rw [mem_image]
  constructor
  · rintro ⟨l, hl, h⟩; rwa [ρ_injective h] at hl
  · intro h; exact ⟨ℓ, h, rfl⟩

theorem mem_image_ρ_iff {s : Finset ZLink} {ℓ : ZLink} : ℓ ∈ s.image ρ ↔ ρ ℓ ∈ s := by
  conv_lhs => rw [← ρ_ρ ℓ]
  exact ρ_mem_image_iff

theorem z_ρ (ℓ : ZLink) : z (ρ ℓ) = -z ℓ := by
  obtain ⟨⟨t, a, b, c⟩, d⟩ := ℓ
  by_cases hd : d = 0
  · subst hd; simp [z, ρ, σ, e]; ring
  · simp [z, ρ, σ, hd]

/-- `Pos s`: every link of `s` has height `≥ 0` (the closed positive half). -/
def Pos (s : Finset ZLink) : Prop := ∀ ℓ ∈ s, 0 ≤ z ℓ

/-- `Plane s`: every link of `s` has height `0` (spatial links at `t = 0`). -/
def Plane (s : Finset ZLink) : Prop := ∀ ℓ ∈ s, z ℓ = 0

theorem Plane.pos {s : Finset ZLink} (h : Plane s) : Pos s := fun ℓ hl => (h ℓ hl).ge

theorem pos_empty : Pos (∅ : Finset ZLink) := fun _ h => absurd h (not_mem_empty _)
theorem plane_empty : Plane (∅ : Finset ZLink) := fun _ h => absurd h (not_mem_empty _)

theorem Pos.union {s t : Finset ZLink} (hs : Pos s) (ht : Pos t) : Pos (s ∪ t) := fun ℓ hl => by
  rcases mem_union.mp hl with h | h
  · exact hs ℓ h
  · exact ht ℓ h

theorem Plane.union {s t : Finset ZLink} (hs : Plane s) (ht : Plane t) : Plane (s ∪ t) := fun ℓ hl => by
  rcases mem_union.mp hl with h | h
  · exact hs ℓ h
  · exact ht ℓ h

theorem Pos.mono {s t : Finset ZLink} (ht : Pos t) (h : s ⊆ t) : Pos s := fun ℓ hl => ht ℓ (h hl)
theorem Plane.mono {s t : Finset ZLink} (ht : Plane t) (h : s ⊆ t) : Plane s := fun ℓ hl => ht ℓ (h hl)

/-- A link of height `0` is spatial and based in the plane `t = 0`. -/
theorem z_eq_zero_iff {ℓ : ZLink} : z ℓ = 0 ↔ ℓ.2 ≠ 0 ∧ ℓ.1.1 = 0 := by
  unfold z
  split_ifs with h
  · simp only [h, ne_eq, not_true_eq_false, false_and, iff_false]; omega
  · simp only [h, ne_eq, not_false_eq_true, true_and]; omega

/-- Links of the plane are fixed by the reflection. -/
theorem ρ_of_z_zero {ℓ : ZLink} (h : z ℓ = 0) : ρ ℓ = ℓ := by
  obtain ⟨hd, ht⟩ := z_eq_zero_iff.mp h
  obtain ⟨x, d⟩ := ℓ
  rw [ρ_space hd, σ_of_zero ht]

/-- A temporal link based at `t = 0` is strictly positive; based at `t = −1` strictly negative. -/
theorem z_time_zero (y : ℤ × ℤ × ℤ) : z (((0 : ℤ), y), (0 : Dir)) = 1 := by simp [z]
theorem z_time_neg_one (y : ℤ × ℤ × ℤ) : z (((-1 : ℤ), y), (0 : Dir)) = -1 := by simp [z]

theorem e_fst (a : Dir) : (e a).1 = if a = 0 then 1 else 0 := by
  fin_cases a <;> rfl

theorem z_mk (x : ZSite) (d : Dir) : z (x, d) = 2 * x.1 + if d = 0 then 1 else 0 := rfl

/-- The height of a shifted link: a shift along the time axis adds `2`, a spatial shift adds nothing. -/
theorem z_add_e (x : ZSite) (a d : Dir) : z (x + e a, d) = z (x, d) + if a = 0 then 2 else 0 := by
  simp only [z_mk, Prod.fst_add, e_fst]
  split_ifs <;> ring

theorem image_ρ_nonpos {s : Finset ZLink} (hs : Pos s) : ∀ ℓ ∈ s.image ρ, z ℓ ≤ 0 := fun ℓ hl => by
  rw [mem_image_ρ_iff] at hl
  have := hs _ hl
  rw [z_ρ] at this; linarith

theorem image_ρ_neg {s : Finset ZLink} (hs : ∀ ℓ ∈ s, 0 < z ℓ) : ∀ ℓ ∈ s.image ρ, z ℓ < 0 := fun ℓ hl => by
  rw [mem_image_ρ_iff] at hl
  have := hs _ hl
  rw [z_ρ] at this; linarith

theorem Plane.image_ρ {s : Finset ZLink} (hs : Plane s) : s.image ρ = s := by
  ext ℓ; rw [mem_image_ρ_iff]
  constructor
  · intro h; have := ρ_of_z_zero (hs _ h); rwa [← ρ_ρ ℓ, this]
  · intro h; rwa [ρ_of_z_zero (hs _ h)]

/-! ## A1 — configurations and functions -/

variable {G : Type*} [Group G]

/-- The reflected configuration: temporal links are read backwards (inverted) at the reflected link. -/
def θ (U : Ω G) : Ω G := fun ℓ => if ℓ.2 = 0 then (U (ρ ℓ))⁻¹ else U (ρ ℓ)

/-- The reflected function `Θ f = f ∘ θ`. -/
def Θ (f : Ω G → ℝ) : Ω G → ℝ := fun U => f (θ U)

theorem θ_apply_time (U : Ω G) {ℓ : ZLink} (h : ℓ.2 = 0) : θ U ℓ = (U (ρ ℓ))⁻¹ := by simp [θ, h]
theorem θ_apply_space (U : Ω G) {ℓ : ZLink} (h : ℓ.2 ≠ 0) : θ U ℓ = U (ρ ℓ) := by simp [θ, h]

theorem θ_mk_time (U : Ω G) (x : ZSite) : θ U (x, 0) = (U (σ x - e 0, 0))⁻¹ := by simp [θ, ρ]
theorem θ_mk_space (U : Ω G) (x : ZSite) {d : Dir} (hd : d ≠ 0) : θ U (x, d) = U (σ x, d) := by
  simp [θ, ρ, hd]

theorem θ_θ (U : Ω G) : θ (θ U) = U := by
  funext ℓ
  by_cases h : ℓ.2 = 0
  · have h' : (ρ ℓ).2 = 0 := by rw [ρ_dir]; exact h
    rw [θ_apply_time _ h, θ_apply_time _ h', ρ_ρ, inv_inv]
  · have h' : (ρ ℓ).2 ≠ 0 := by rw [ρ_dir]; exact h
    rw [θ_apply_space _ h, θ_apply_space _ h', ρ_ρ]

theorem Θ_Θ (f : Ω G → ℝ) : Θ (Θ f) = f := by funext U; simp [Θ, θ_θ]

theorem θ_injective : Function.Injective (θ (G := G)) := fun U V h => by rw [← θ_θ U, h, θ_θ]

/-- `θ` reads only `ρ ℓ` at `ℓ`: agreement on `s.image ρ` gives agreement of the reflections on `s`. -/
theorem θ_congr {U V : Ω G} {s : Finset ZLink} (h : ∀ l ∈ s.image ρ, U l = V l) :
    ∀ ℓ ∈ s, θ U ℓ = θ V ℓ := fun ℓ hl => by
  have hρ : U (ρ ℓ) = V (ρ ℓ) := h _ (ρ_mem_image_iff.mpr hl)
  by_cases hd : ℓ.2 = 0
  · rw [θ_apply_time _ hd, θ_apply_time _ hd, hρ]
  · rw [θ_apply_space _ hd, θ_apply_space _ hd, hρ]

/-- On the plane the reflection is the identity. -/
theorem θ_apply_of_z_zero (U : Ω G) {ℓ : ZLink} (h : z ℓ = 0) : θ U ℓ = U ℓ := by
  rw [θ_apply_space _ (z_eq_zero_iff.mp h).1, ρ_of_z_zero h]

theorem Θ_linear (f g : Ω G → ℝ) (a : ℝ) :
    Θ (fun U => a * f U + g U) = fun U => a * Θ f U + Θ g U := rfl
theorem Θ_mul (f g : Ω G → ℝ) : Θ (fun U => f U * g U) = fun U => Θ f U * Θ g U := rfl
theorem Θ_sub (f g : Ω G → ℝ) : Θ (fun U => f U - g U) = fun U => Θ f U - Θ g U := rfl
theorem Θ_const (c : ℝ) : Θ (fun _ : Ω G => c) = fun _ => c := rfl

section Measurable
variable [MeasurableSpace G] [MeasurableInv G]

theorem measurable_θ : Measurable (θ (G := G)) := by
  refine measurable_pi_lambda _ fun ℓ => ?_
  by_cases h : ℓ.2 = 0
  · simp only [θ, if_pos h]; exact (measurable_pi_apply (ρ ℓ)).inv
  · simp only [θ, if_neg h]; exact measurable_pi_apply (ρ ℓ)

/-- `Θ f` is local on the reflected support, with the same bound. -/
theorem isLocal_Θ {f : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hf : IsLocal f s C) :
    IsLocal (Θ f) (s.image ρ) C where
  measurable := hf.measurable.comp measurable_θ
  nonneg := hf.nonneg
  bound U := hf.bound (θ U)
  depends _ _ h := hf.depends _ _ (θ_congr h)

omit [MeasurableInv G] in
/-- A function supported in the plane is fixed by the reflection. -/
theorem Θ_of_plane {h : Ω G → ℝ} {s : Finset ZLink} {C : ℝ} (hh : IsLocal h s C) (hs : Plane s) :
    Θ h = h := by
  funext U
  exact hh.depends _ _ fun ℓ hl => θ_apply_of_z_zero U (hs ℓ hl)

end Measurable

/-! ## A2 — faces -/

/-- The reflected face: base `σ x − e 0` for a temporal face (`a = 0`), `σ x` otherwise. -/
def ρP (p : ZPlaq) : ZPlaq :=
  if p.2.1 = 0 then (σ p.1 - e 0, p.2.1, p.2.2) else (σ p.1, p.2.1, p.2.2)

theorem ρP_dirs (p : ZPlaq) : (ρP p).2 = p.2 := by unfold ρP; split_ifs <;> rfl

theorem adm_ρP {p : ZPlaq} : Adm (ρP p) ↔ Adm p := by
  unfold Adm; rw [ρP_dirs]

theorem ρP_ρP (p : ZPlaq) : ρP (ρP p) = p := by
  obtain ⟨x, a, b⟩ := p
  by_cases ha : a = 0
  · subst ha; simp only [ρP, if_true, σ_sub_e0, σ_σ, add_sub_cancel_right]
  · simp only [ρP, if_neg ha, σ_σ]

theorem ρP_injective : Function.Injective ρP := fun p q h => by rw [← ρP_ρP p, h, ρP_ρP]

/-- An admissible face has `b ≠ 0`. -/
theorem adm_snd_ne_zero {p : ZPlaq} (hp : Adm p) : p.2.2 ≠ 0 := by
  intro h; unfold Adm at hp; rw [h] at hp; exact absurd hp (by simp)

/-- The links of the reflected face are the reflected links of the face (admissible faces). -/
theorem faceLinks_ρP {p : ZPlaq} (hp : Adm p) : faceLinks (ρP p) = (faceLinks p).image ρ := by
  obtain ⟨x, a, b⟩ := p
  have hb : b ≠ 0 := adm_snd_ne_zero hp
  by_cases ha : a = 0
  · subst ha
    simp only [ρP, if_true, faceLinks, image_insert, image_singleton, ρ_time, ρ_space hb, σ_add_e0,
      σ_add_e_of_ne hb]
    rw [show σ x + e b - e 0 = σ x - e 0 + e b from add_sub_right_comm _ _ _,
      show σ x = σ x - e 0 + e 0 from (sub_add_cancel _ _).symm]
    simp only [sub_add_cancel]
    ext l; simp only [mem_insert, mem_singleton]; tauto
  · simp only [ρP, if_neg ha, faceLinks, image_insert, image_singleton, ρ_space ha, ρ_space hb,
      σ_add_e_of_ne ha, σ_add_e_of_ne hb]

/-- Heights of the links of an admissible face lie in `[2t, 2t + 2]`. -/
theorem z_faceLinks_bounds {p : ZPlaq} (hp : Adm p) {l : ZLink} (hl : l ∈ faceLinks p) :
    2 * p.1.1 ≤ z l ∧ z l ≤ 2 * p.1.1 + 2 := by
  obtain ⟨x, a, b⟩ := p
  have hb : b ≠ 0 := adm_snd_ne_zero hp
  unfold faceLinks at hl
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · simp only [z_mk, Prod.fst_add, e_fst, hb, if_false]; split_ifs <;> omega
  · simp only [z_mk, Prod.fst_add, e_fst, hb, if_false]; split_ifs <;> omega
  · simp only [z_mk, Prod.fst_add, e_fst, hb, if_false]; split_ifs <;> omega
  · simp only [z_mk, Prod.fst_add, e_fst, hb, if_false]; omega

/-- A face does not cross the plane: if one of its links is strictly positive, all are nonnegative. -/
theorem faceLinks_nonneg_of_pos {p : ZPlaq} (hp : Adm p) {l₀ : ZLink} (hl₀ : l₀ ∈ faceLinks p)
    (hz : 0 < z l₀) : ∀ l ∈ faceLinks p, 0 ≤ z l := fun l hl => by
  have h0 := z_faceLinks_bounds hp hl₀
  have h1 := z_faceLinks_bounds hp hl
  omega

/-- Dual: if one link is strictly negative, all are nonpositive. -/
theorem faceLinks_nonpos_of_neg {p : ZPlaq} (hp : Adm p) {l₀ : ZLink} (hl₀ : l₀ ∈ faceLinks p)
    (hz : z l₀ < 0) : ∀ l ∈ faceLinks p, z l ≤ 0 := fun l hl => by
  have h0 := z_faceLinks_bounds hp hl₀
  have h1 := z_faceLinks_bounds hp hl
  omega

/-- The faces incident on the reflected link are the reflected incident faces. -/
theorem mem_incident_ρ {ℓ : ZLink} {p : ZPlaq} : p ∈ incident (ρ ℓ) ↔ ρP p ∈ incident ℓ := by
  rw [mem_incident, mem_incident, adm_ρP]
  constructor
  · rintro ⟨ha, hl⟩
    refine ⟨ha, ?_⟩
    rw [faceLinks_ρP ha, mem_image_ρ_iff]; exact hl
  · rintro ⟨ha, hl⟩
    refine ⟨ha, ?_⟩
    rw [faceLinks_ρP ha, mem_image_ρ_iff] at hl; exact hl

/-- The strictly positive block: all links of its energy support are nonnegative. -/
theorem starΛ_nonneg {ι : Type*} [Fintype ι] {b : ι → ZLink} (hb : ∀ i, 0 < z (b i)) :
    ∀ l ∈ starΛ b, 0 ≤ z l := fun l hl => by
  unfold starΛ at hl
  rw [mem_biUnion] at hl
  obtain ⟨p, hp, hl⟩ := hl
  rw [mem_FΛ] at hp
  obtain ⟨i, hi⟩ := hp
  obtain ⟨ha, hbi⟩ := incident_adm_mem hi
  exact faceLinks_nonneg_of_pos ha hbi (hb i) l hl

theorem mem_FΛ_ρ {ι : Type*} [Fintype ι] {b : ι → ZLink} {p : ZPlaq} :
    p ∈ FΛ (ρ ∘ b) ↔ ρP p ∈ FΛ b := by
  rw [mem_FΛ, mem_FΛ]
  exact exists_congr fun i => mem_incident_ρ

/-! ## A3 — words and energies -/

/-- The reflected word of a temporal face is a conjugate of the inverse word (adapts `C1.reflectedWord`). -/
theorem reflected_word_group (a b c d : G) :
    a⁻¹ * d * c * b⁻¹ = a⁻¹ * (a * b * c⁻¹ * d⁻¹)⁻¹ * (a⁻¹)⁻¹ := by group

theorem reflected_char {χ : G → ℝ} (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) (a b c d : G) :
    χ (a⁻¹ * d * c * b⁻¹) = χ (a * b * c⁻¹ * d⁻¹) := by
  rw [reflected_word_group, hc a⁻¹ (a * b * c⁻¹ * d⁻¹)⁻¹, hi]

/-- Spatial face: the word transports without conjugation. -/
theorem word_θ_space {x : ZSite} {a b : Dir} (ha : a ≠ 0) (hb : b ≠ 0) (U : Ω G) :
    word (x, a, b) (θ U) = word (ρP (x, a, b)) U := by
  simp only [word, ρP, if_neg ha, θ_mk_space U _ ha, θ_mk_space U _ hb, σ_add_e_of_ne ha, σ_add_e_of_ne hb]

/-- Temporal face: the reflected word is `A⁻¹ D C B⁻¹` where `A B C⁻¹ D⁻¹` is the word of the reflected face. -/
theorem word_θ_time {x : ZSite} {b : Dir} (hb : b ≠ 0) (U : Ω G) :
    word (x, 0, b) (θ U) =
      (U (σ x - e 0, 0))⁻¹ * U (σ x - e 0, b) * U (σ x - e 0 + e b, 0) * (U (σ x, b))⁻¹ := by
  have h0 : (0 : Dir) ≠ 0 → False := fun h => h rfl
  simp only [word, θ, if_true, if_neg hb, ρ_time, ρ_space hb, σ_add_e0, σ_add_e_of_ne hb, inv_inv]
  rw [show σ x + e b - e 0 = σ x - e 0 + e b from add_sub_right_comm _ _ _]

theorem word_ρP_time {x : ZSite} {b : Dir} (U : Ω G) :
    word (ρP (x, 0, b)) U =
      U (σ x - e 0, 0) * U (σ x, b) * (U (σ x - e 0 + e b, 0))⁻¹ * (U (σ x - e 0, b))⁻¹ := by
  simp only [ρP, if_true, word, sub_add_cancel]

/-- **A3.** For a class function invariant under inversion, the plaquette energy transports:
`h χ p (θ U) = h χ (ρP p) U` on admissible faces. -/
theorem h_θ {χ : G → ℝ} (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) {p : ZPlaq} (hp : Adm p)
    (U : Ω G) : h χ p (θ U) = h χ (ρP p) U := by
  obtain ⟨x, a, b⟩ := p
  have hb : b ≠ 0 := adm_snd_ne_zero hp
  unfold h
  by_cases ha : a = 0
  · subst ha
    rw [word_θ_time hb, word_ρP_time, reflected_char hc hi]
  · rw [word_θ_space ha hb]

/-- The block energy transports to the reflected block. -/
theorem HΛ_θ {χ : G → ℝ} (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) {ι : Type*} [Fintype ι]
    (b : ι → ZLink) (U : Ω G) : HΛ χ b (θ U) = HΛ χ (ρ ∘ b) U := by
  unfold HΛ
  refine Finset.sum_nbij' ρP ρP (fun p hp => ?_) (fun p hp => ?_) (fun p _ => ρP_ρP p)
    (fun p _ => ρP_ρP p) (fun p hp => ?_)
  · rw [mem_FΛ_ρ, ρP_ρP]; exact hp
  · rw [mem_FΛ_ρ] at hp; exact hp
  · have ha : Adm p := by
      rw [mem_FΛ] at hp; obtain ⟨i, hi⟩ := hp; exact (incident_adm_mem hi).1
    exact h_θ hc hi ha U

theorem bΛ_θ {β : ℝ} {χ : G → ℝ} (hc : IsClassFunction χ) (hi : ∀ g, χ g⁻¹ = χ g) {ι : Type*} [Fintype ι]
    (b : ι → ZLink) (U : Ω G) : bΛ β χ b (θ U) = bΛ β χ (ρ ∘ b) U := by
  unfold bΛ; rw [HΛ_θ hc hi]

end LatticeGauge.LocalLimit.Ext.W66.S68

/-! ## Certificates -/

#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.σ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.σ_σ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.σ_injective
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.σ_of_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.σ_add_e0
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.σ_sub_e0
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.σ_add_e_of_ne
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.z
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ρ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ρ_dir
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ρ_time
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ρ_space
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ρ_ρ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ρ_injective
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ρ_mem_image_iff
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.mem_image_ρ_iff
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.z_ρ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Pos
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Plane
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Plane.pos
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.pos_empty
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.plane_empty
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Pos.union
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Plane.union
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Pos.mono
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Plane.mono
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.z_eq_zero_iff
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ρ_of_z_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.z_time_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.z_time_neg_one
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.e_fst
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.z_mk
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.z_add_e
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.image_ρ_nonpos
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.image_ρ_neg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Plane.image_ρ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.θ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Θ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.θ_apply_time
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.θ_apply_space
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.θ_mk_time
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.θ_mk_space
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.θ_θ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Θ_Θ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.θ_injective
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.θ_congr
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.θ_apply_of_z_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Θ_linear
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Θ_mul
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Θ_sub
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Θ_const
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.measurable_θ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.isLocal_Θ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.Θ_of_plane
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ρP
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ρP_dirs
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.adm_ρP
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ρP_ρP
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.ρP_injective
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.adm_snd_ne_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.faceLinks_ρP
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.z_faceLinks_bounds
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.faceLinks_nonneg_of_pos
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.faceLinks_nonpos_of_neg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.mem_incident_ρ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.starΛ_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.mem_FΛ_ρ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.reflected_word_group
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.reflected_char
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.word_θ_space
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.word_θ_time
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.word_ρP_time
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.h_θ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.HΛ_θ
#print axioms LatticeGauge.LocalLimit.Ext.W66.S68.bΛ_θ
