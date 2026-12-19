/-
# Stone 66 (I) — The incident faces of a link on `ℤ⁴` and the exact energy increment on the torus

Scientific architecture: GPT Astra / Can (tape 66-A, feasibility; tape 66-L, construction).
Construction: Claude Code (constructor instance), promoted from the feasibility file `W66_Geometry.lean`
(gate 66-A, 2026-12-18). Base: commit eb0a3d86b65997e0971ceb4255003e9e7c29ba49 (Version 65).

## The question

Changing one link of a torus configuration changes the Wilson action by how much, and where does the
change live?

## The statement

* `ZPlaq := ZSite × Dir × Dir`; `Adm p` (`p.2.1 < p.2.2`); `faceLinks p` the four links of the face;
  `word p U = U(x,a) · U(x+eₐ,b) · U(x+e_b,a)⁻¹ · U(x,b)⁻¹` (the order of `Basic.plaquette`, non-commutative
  factors kept); `h χ p U = 1 − χ (word p U)`, with `0 ≤ h ≤ 2` when `|χ| ≤ 1`.
* `incident ℓ`: the explicit six-element finset of admissible faces whose four links contain `ℓ`;
  `mem_incident` (characterization), **`card_incident`** (`= 6`), `star ℓ` (the links of those faces).
* `Hloc χ ℓ U = ∑_{p ∈ incident ℓ} h χ p U`, `0 ≤ Hloc ≤ 12`, measurable, depends only on `star ℓ`.
* Torus bridge: `word_per` (the periodized word is the torus plaquette, exactly, for every `L`),
  `toTorus_injOn` and `image_toTorus` (for `L ≥ 2` the projection is injective on `incident ℓ` and onto
  `plaquettesUsingLink (qLink L ℓ)`).
* **`wilsonAction_update_sub`**: for `2 ≤ L`, every `χ`, every configuration `V` and value `g`,
  `wilsonAction χ (V[qLink L ℓ ← g]) − wilsonAction χ V = Hloc χ ℓ (per L V[…]) − Hloc χ ℓ (per L V)`.

## What is and is not claimed

The identity is about the increment of the action, which is local; the action itself is global. No bound
on `β`, no measure, no probability is involved in this module. Nothing is claimed about faces not
incident on `ℓ` beyond their cancellation in the difference.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import LatticeGauge.LocalIntegralRepresentation
import LatticeGauge.LocalGeometry
import LatticeGauge.PlaquetteActivity

open MeasureTheory Finset

namespace LatticeGauge.LocalLimit.Ext.W66

/-! ## Faces on `ℤ⁴` -/

/-- A face index on the infinite lattice: base site and two directions. -/
abbrev ZPlaq := ZSite × Dir × Dir

/-- The four links read by a face, in the order of the word. -/
def faceLinks (p : ZPlaq) : Finset ZLink :=
  {(p.1, p.2.1), (p.1 + e p.2.1, p.2.2), (p.1 + e p.2.2, p.2.1), (p.1, p.2.2)}

/-- Admissible faces: `a.val < b.val`, as in `admissiblePlaquettes`. -/
def Adm (p : ZPlaq) : Prop := p.2.1.val < p.2.2.val

instance instDecidablePredAdm : DecidablePred Adm := fun p => inferInstanceAs (Decidable (p.2.1.val < p.2.2.val))

variable {G : Type*} [Group G]

/-- The holonomy word of a face on the infinite lattice (the order of `Basic.plaquette`). -/
def word (p : ZPlaq) (U : Ω G) : G :=
  U (p.1, p.2.1) * U (p.1 + e p.2.1, p.2.2) * (U (p.1 + e p.2.2, p.2.1))⁻¹ * (U (p.1, p.2.2))⁻¹

theorem word_depends (p : ZPlaq) {U V : Ω G} (h : ∀ l ∈ faceLinks p, U l = V l) :
    word p U = word p V := by
  unfold word faceLinks at *
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [h1, h2, h3, h4]

section Measurable
variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem measurable_word (p : ZPlaq) : Measurable (word (G := G) p) := by
  unfold word
  have h : ∀ l : ZLink, Measurable fun U : Ω G => U l := fun l => measurable_pi_apply l
  exact (((h _).mul (h _)).mul (h _).inv).mul (h _).inv

end Measurable

/-- The local face action `1 − χ(word)`. -/
def h (χ : G → ℝ) (p : ZPlaq) (U : Ω G) : ℝ := 1 - χ (word p U)

theorem h_nonneg {χ : G → ℝ} (hχ : ∀ g, |χ g| ≤ 1) (p : ZPlaq) (U : Ω G) : 0 ≤ h χ p U := by
  unfold h; linarith [(abs_le.mp (hχ (word p U))).2]

theorem h_le_two {χ : G → ℝ} (hχ : ∀ g, |χ g| ≤ 1) (p : ZPlaq) (U : Ω G) : h χ p U ≤ 2 := by
  unfold h; linarith [(abs_le.mp (hχ (word p U))).1]

theorem h_depends (χ : G → ℝ) (p : ZPlaq) {U V : Ω G} (hUV : ∀ l ∈ faceLinks p, U l = V l) :
    h χ p U = h χ p V := by
  unfold h; rw [word_depends p hUV]

theorem measurable_h [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {χ : G → ℝ}
    (mχ : Measurable χ) (p : ZPlaq) : Measurable (h χ p) :=
  measurable_const.sub (mχ.comp (measurable_word p))

/-! ## The six incident faces -/

/-- For `j ≠ i`, the two faces of the `(i,j)`-plane containing the link `(z, i)`:
    base `z` and base `z − e j`, with the ordered pair `(min i j, max i j)`. -/
def pairFaces (ℓ : ZLink) (j : Dir) : Finset ZPlaq :=
  {(ℓ.1, min ℓ.2 j, max ℓ.2 j), (ℓ.1 - e j, min ℓ.2 j, max ℓ.2 j)}

/-- The six admissible faces whose links contain `ℓ`. -/
def incident (ℓ : ZLink) : Finset ZPlaq :=
  (Finset.univ.filter fun j : Dir => j ≠ ℓ.2).biUnion (pairFaces ℓ)

/-- The links of the faces incident on `ℓ` (19 links: `ℓ` and its 18 neighbours). -/
def star (ℓ : ZLink) : Finset ZLink := (incident ℓ).biUnion faceLinks

theorem e_ne_zero (i : Dir) : e i ≠ 0 := by
  fin_cases i <;> simp [e]

theorem e_injective : Function.Injective e := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [e]

/-- Every face of `incident ℓ` is admissible and reads `ℓ`. -/
theorem incident_adm_mem {ℓ : ZLink} {p : ZPlaq} (hp : p ∈ incident ℓ) :
    Adm p ∧ ℓ ∈ faceLinks p := by
  obtain ⟨z, i⟩ := ℓ
  unfold incident at hp
  rw [mem_biUnion] at hp
  obtain ⟨j, hj, hp⟩ := hp
  rw [mem_filter] at hj
  have hji : j ≠ i := hj.2
  unfold pairFaces at hp
  rw [mem_insert, mem_singleton] at hp
  have hlt : (min i j).val < (max i j).val := by
    rcases lt_or_gt_of_ne hji with h | h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
  rcases hp with rfl | rfl
  · refine ⟨hlt, ?_⟩
    unfold faceLinks
    simp only [mem_insert, mem_singleton]
    rcases le_total i j with h | h
    · left; rw [min_eq_left h]
    · right; right; right; rw [max_eq_left h]
  · refine ⟨hlt, ?_⟩
    unfold faceLinks
    simp only [mem_insert, mem_singleton]
    rcases le_total i j with h | h
    · -- the link is the third one: (z − e j + e j, i) with (min,max) = (i, j)
      right; right; left
      rw [min_eq_left h, max_eq_right h]
      simp
    · -- the link is the second one: (z − e j + e j, i) with (min,max) = (j, i)
      right; left
      rw [min_eq_right h, max_eq_left h]
      simp

/-- Exhaustion: an admissible face reading `ℓ` belongs to `incident ℓ`. -/
theorem mem_incident_of {ℓ : ZLink} {p : ZPlaq} (ha : Adm p) (hl : ℓ ∈ faceLinks p) :
    p ∈ incident ℓ := by
  obtain ⟨z, i⟩ := ℓ
  obtain ⟨x, a, b⟩ := p
  have hab : a.val < b.val := ha
  have hab' : a < b := hab
  have hne : a ≠ b := ne_of_lt hab'
  have hmin : min a b = a := min_eq_left hab'.le
  have hmax : max a b = b := max_eq_right hab'.le
  unfold faceLinks at hl
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hl
  unfold incident
  rw [mem_biUnion]
  rcases hl with ⟨hx, hi⟩ | ⟨hx, hi⟩ | ⟨hx, hi⟩ | ⟨hx, hi⟩
  · -- (x, a) = (z, i): j = b, base z
    subst hx; subst hi
    refine ⟨b, by simp [hne.symm], ?_⟩
    unfold pairFaces
    simp [hmin, hmax]
  · -- (x + e a, b) = (z, i): j = a, base z − e a
    subst hi
    refine ⟨a, by simp [hne], ?_⟩
    unfold pairFaces
    have : x = z - e a := by rw [hx]; abel
    subst this
    simp [hmin, hmax, hab'.le]
  · -- (x + e b, a) = (z, i): j = b, base z − e b
    subst hi
    refine ⟨b, by simp [hne.symm], ?_⟩
    unfold pairFaces
    have : x = z - e b := by rw [hx]; abel
    subst this
    simp [hmin, hmax, hab'.le]
  · -- (x, b) = (z, i): j = a, base z
    subst hx; subst hi
    refine ⟨a, by simp [hne], ?_⟩
    unfold pairFaces
    simp [hmin, hmax, hab'.le]

/-- **Characterization of the incident faces.** -/
theorem mem_incident {ℓ : ZLink} {p : ZPlaq} : p ∈ incident ℓ ↔ Adm p ∧ ℓ ∈ faceLinks p :=
  ⟨incident_adm_mem, fun h => mem_incident_of h.1 h.2⟩

/-- The two faces of a pair are distinct (the base `z − e j ≠ z`). -/
theorem pairFaces_card (ℓ : ZLink) (j : Dir) : (pairFaces ℓ j).card = 2 := by
  unfold pairFaces
  rw [card_pair]
  intro h
  have := congrArg Prod.fst h
  simp only at this
  have h0 : e j = 0 := by
    have := sub_eq_self.mp this.symm
    exact this
  exact e_ne_zero j h0

/-- Faces of different pairs are different (their direction pairs differ). -/
theorem pairFaces_disjoint (ℓ : ZLink) {j j' : Dir} (hj : j ≠ ℓ.2) (hj' : j' ≠ ℓ.2) (hjj : j ≠ j') :
    Disjoint (pairFaces ℓ j) (pairFaces ℓ j') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  unfold pairFaces at hp hp'
  simp only [mem_insert, mem_singleton] at hp hp'
  have key : ∀ q ∈ ({(ℓ.1, min ℓ.2 j, max ℓ.2 j), (ℓ.1 - e j, min ℓ.2 j, max ℓ.2 j)} : Finset ZPlaq),
      ∀ q' ∈ ({(ℓ.1, min ℓ.2 j', max ℓ.2 j'), (ℓ.1 - e j', min ℓ.2 j', max ℓ.2 j')} : Finset ZPlaq),
      q = q' → j = j' := by
    intro q hq q' hq' hqq
    simp only [mem_insert, mem_singleton] at hq hq'
    have hdir : (min ℓ.2 j, max ℓ.2 j) = (min ℓ.2 j', max ℓ.2 j') := by
      rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl <;>
        simpa [Prod.ext_iff] using (congrArg Prod.snd hqq)
    -- min/max pair with the common element ℓ.2 determines the other element
    obtain ⟨hmin, hmax⟩ := Prod.mk.inj hdir
    rcases le_total ℓ.2 j with h1 | h1 <;> rcases le_total ℓ.2 j' with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2] at hmax; exact hmax
    · rw [max_eq_right h1, max_eq_left h2] at hmax
      exact absurd hmax hj
    · rw [max_eq_left h1, max_eq_right h2] at hmax
      exact absurd hmax.symm hj'
    · rw [min_eq_right h1, min_eq_right h2] at hmin; exact hmin
  exact hjj (key p (by simpa using hp) p (by simpa using hp') rfl)

/-- **The census: six incident faces.** -/
theorem card_incident (ℓ : ZLink) : (incident ℓ).card = 6 := by
  unfold incident
  rw [card_biUnion]
  · have : (Finset.univ.filter fun j : Dir => j ≠ ℓ.2).card = 3 := by
      rw [Finset.filter_ne' Finset.univ ℓ.2, card_erase_of_mem (mem_univ _)]
      simp
    rw [Finset.sum_congr rfl fun j _ => pairFaces_card ℓ j]
    simp [this]
  · intro j hj j' hj' hjj
    rw [mem_filter] at hj hj'
    exact pairFaces_disjoint ℓ hj.2 hj'.2 hjj

/-- The incident energy `Hloc ℓ = ∑_{p ∈ incident ℓ} h p`. -/
def Hloc (χ : G → ℝ) (ℓ : ZLink) (U : Ω G) : ℝ := ∑ p ∈ incident ℓ, h χ p U

theorem Hloc_nonneg {χ : G → ℝ} (hχ : ∀ g, |χ g| ≤ 1) (ℓ : ZLink) (U : Ω G) : 0 ≤ Hloc χ ℓ U :=
  Finset.sum_nonneg fun p _ => h_nonneg hχ p U

theorem Hloc_le_twelve {χ : G → ℝ} (hχ : ∀ g, |χ g| ≤ 1) (ℓ : ZLink) (U : Ω G) :
    Hloc χ ℓ U ≤ 12 := by
  unfold Hloc
  calc ∑ p ∈ incident ℓ, h χ p U ≤ ∑ _p ∈ incident ℓ, (2 : ℝ) :=
        Finset.sum_le_sum fun p _ => h_le_two hχ p U
    _ = 12 := by rw [Finset.sum_const, card_incident]; norm_num

theorem measurable_Hloc [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {χ : G → ℝ}
    (mχ : Measurable χ) (ℓ : ZLink) : Measurable (Hloc χ ℓ) :=
  Finset.measurable_sum _ fun p _ => measurable_h mχ p

theorem mem_star_of {ℓ : ZLink} {p : ZPlaq} (hp : p ∈ incident ℓ) {l : ZLink} (hl : l ∈ faceLinks p) :
    l ∈ star ℓ := by
  unfold star; rw [mem_biUnion]; exact ⟨p, hp, hl⟩

theorem self_mem_star (ℓ : ZLink) : ℓ ∈ star ℓ := by
  -- take j = any direction ≠ ℓ.2; the face (ℓ.1, min, max) reads ℓ
  have : ∃ j : Dir, j ≠ ℓ.2 := by
    by_cases h : ℓ.2 = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; decide⟩
    · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
  obtain ⟨j, hj⟩ := this
  have hp : (ℓ.1, min ℓ.2 j, max ℓ.2 j) ∈ incident ℓ := by
    unfold incident; rw [mem_biUnion]
    exact ⟨j, by simp [hj], by unfold pairFaces; simp⟩
  exact mem_star_of hp (incident_adm_mem hp).2

theorem Hloc_depends (χ : G → ℝ) (ℓ : ZLink) {U V : Ω G} (hUV : ∀ l ∈ star ℓ, U l = V l) :
    Hloc χ ℓ U = Hloc χ ℓ V := by
  unfold Hloc
  refine Finset.sum_congr rfl fun p hp => h_depends χ p fun l hl => hUV l (mem_star_of hp hl)

/-! ## The torus bridge -/

section Torus
variable {L : ℕ} [NeZero L]

/-- Projection of a face to the torus. -/
def toTorus (L : ℕ) [NeZero L] (p : ZPlaq) : Site L × Dir × Dir := (qSite L p.1, p.2.1, p.2.2)

/-- **The projected word is the torus plaquette, for every `L`** (no injectivity needed). -/
theorem word_per (p : ZPlaq) (V : Config L G) :
    word p (per L V) = plaquette V (qSite L p.1) p.2.1 p.2.2 := by
  unfold word per plaquette qLink
  rw [qSite_add_e, qSite_add_e]

theorem h_per (χ : G → ℝ) (p : ZPlaq) (V : Config L G) :
    h χ p (per L V) = localPlaquetteAction χ V (toTorus L p) := by
  unfold h localPlaquetteAction toTorus; rw [word_per]

theorem toTorus_adm {p : ZPlaq} (hp : Adm p) : toTorus L p ∈ admissiblePlaquettes L := by
  unfold admissiblePlaquettes toTorus; rw [mem_filter]; exact ⟨mem_univ _, hp⟩

/-- The projected face reads the projected link. -/
theorem qLink_mem_plaqLinkSet {p : ZPlaq} {ℓ : ZLink} (hl : ℓ ∈ faceLinks p) :
    qLink L ℓ ∈ plaqLinkSet (toTorus L p) := by
  unfold faceLinks at hl
  unfold plaqLinkSet toTorus qLink
  simp only [mem_insert, mem_singleton] at hl ⊢
  rcases hl with rfl | rfl | rfl | rfl
  · left; rfl
  · right; left; rw [qSite_add_e]
  · right; right; left; rw [qSite_add_e]
  · right; right; right; rfl

/-- `shift x j = x` forces `L = 1`. -/
theorem shift_ne_self (hL : 2 ≤ L) (x : Site L) (j : Dir) : shift x j ≠ x := by
  intro h
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have h1 : (1 : Fin (n + 1)) ≠ 0 := by
    intro h0
    rw [Fin.one_eq_zero_iff] at h0
    omega
  fin_cases j
  · simp only [shift] at h
    exact h1 (add_left_cancel ((congrArg Prod.fst h).trans (add_zero _).symm))
  · simp only [shift] at h
    exact h1 (add_left_cancel ((congrArg (fun z : Site (n + 1) => z.2.1) h).trans (add_zero _).symm))
  · simp only [shift] at h
    exact h1 (add_left_cancel ((congrArg (fun z : Site (n + 1) => z.2.2.1) h).trans (add_zero _).symm))
  · simp only [shift] at h
    exact h1 (add_left_cancel ((congrArg (fun z : Site (n + 1) => z.2.2.2) h).trans (add_zero _).symm))

theorem qSite_sub_e (z : ZSite) (j : Dir) : shift (qSite L (z - e j)) j = qSite L z := by
  rw [← qSite_add_e]; congr 1; abel

/-- **Injectivity of the projection on the incident faces, for `L ≥ 2`.** -/
theorem toTorus_injOn (hL : 2 ≤ L) (ℓ : ZLink) : Set.InjOn (toTorus L) (incident ℓ) := by
  intro p hp q hq hpq
  obtain ⟨z, i⟩ := ℓ
  unfold incident at hp hq
  rw [mem_coe, mem_biUnion] at hp hq
  obtain ⟨j, hj, hp⟩ := hp
  obtain ⟨j', hj', hq⟩ := hq
  rw [mem_filter] at hj hj'
  unfold toTorus at hpq
  have hdir : (p.2.1, p.2.2) = (q.2.1, q.2.2) := by
    have := congrArg (fun r : Site L × Dir × Dir => r.2) hpq; exact this
  have hsite : qSite L p.1 = qSite L q.1 := congrArg Prod.fst hpq
  -- the direction pairs force j = j'
  have hjj : j = j' := by
    unfold pairFaces at hp hq
    simp only [mem_insert, mem_singleton] at hp hq
    have hd : (min i j, max i j) = (min i j', max i j') := by
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simpa using hdir
    obtain ⟨hmin, hmax⟩ := Prod.mk.inj hd
    rcases le_total i j with h1 | h1 <;> rcases le_total i j' with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2] at hmax; exact hmax
    · rw [max_eq_right h1, max_eq_left h2] at hmax
      exact absurd hmax hj.2
    · rw [max_eq_left h1, max_eq_right h2] at hmax
      exact absurd hmax.symm hj'.2
    · rw [min_eq_right h1, min_eq_right h2] at hmin; exact hmin
  subst hjj
  unfold pairFaces at hp hq
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · rfl
  · exfalso
    simp only at hsite
    exact shift_ne_self hL _ j (by rw [qSite_sub_e, hsite])
  · exfalso
    simp only at hsite
    exact shift_ne_self hL _ j (by rw [qSite_sub_e, ← hsite])
  · rfl

/-- **Surjectivity onto the torus faces using the projected link.** -/
theorem toTorus_surj {ℓ : ZLink} {P : Site L × Dir × Dir} (hP : P ∈ plaquettesUsingLink (qLink L ℓ)) :
    ∃ p ∈ incident ℓ, toTorus L p = P := by
  obtain ⟨z, i⟩ := ℓ
  obtain ⟨x, a, b⟩ := P
  rw [mem_plaquettesUsingLink] at hP
  obtain ⟨hadm, hmem⟩ := hP
  have hab : a.val < b.val := by
    unfold admissiblePlaquettes at hadm; rw [mem_filter] at hadm; exact hadm.2
  have hne : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
  rcases mem_plaqLinkSet_cases hmem with ⟨hx, hi⟩ | ⟨hx, hi⟩ | ⟨hx, hi⟩ | ⟨hx, hi⟩
  · -- x = q z, a = i: face (z, a, b), j = b
    simp only [qLink] at hx hi
    subst hi
    refine ⟨(z, a, b), ?_, ?_⟩
    · exact mem_incident_of hab (by unfold faceLinks; simp)
    · unfold toTorus; simp [hx]
  · -- shift x a = q z, b = i: face (z − e a, a, b), j = a
    simp only [qLink] at hx hi
    subst hi
    refine ⟨(z - e a, a, b), ?_, ?_⟩
    · exact mem_incident_of hab (by unfold faceLinks; simp)
    · unfold toTorus
      have : qSite L (z - e a) = x := shift_injective (by rw [qSite_sub_e, hx])
      simp [this]
  · -- shift x b = q z, a = i: face (z − e b, a, b), j = b
    simp only [qLink] at hx hi
    subst hi
    refine ⟨(z - e b, a, b), ?_, ?_⟩
    · exact mem_incident_of hab (by unfold faceLinks; simp)
    · unfold toTorus
      have : qSite L (z - e b) = x := shift_injective (by rw [qSite_sub_e, hx])
      simp [this]
  · -- x = q z, b = i: face (z, a, b), j = a
    simp only [qLink] at hx hi
    subst hi
    refine ⟨(z, a, b), ?_, ?_⟩
    · exact mem_incident_of hab (by unfold faceLinks; simp)
    · unfold toTorus; simp [hx]

/-- **The image identity** (surjectivity needs no size condition; injectivity does, see
`toTorus_injOn`). -/
theorem image_toTorus (ℓ : ZLink) :
    (incident ℓ).image (toTorus L) = plaquettesUsingLink (qLink L ℓ) := by
  ext P
  rw [mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_plaquettesUsingLink]
    obtain ⟨ha, hl⟩ := incident_adm_mem hp
    exact ⟨toTorus_adm ha, qLink_mem_plaqLinkSet hl⟩
  · intro hP; exact toTorus_surj hP

/-- Terms whose face does not read the link are unchanged by an update of that link. -/
theorem localPlaquetteAction_update_of_not_mem (χ : G → ℝ) (V : Config L G) (u : Link L) (g : G)
    {P : Site L × Dir × Dir} (hP : u ∉ plaqLinkSet P) :
    localPlaquetteAction χ (Function.update V u g) P = localPlaquetteAction χ V P := by
  unfold localPlaquetteAction plaquette
  unfold plaqLinkSet at hP
  simp only [mem_insert, mem_singleton, not_or] at hP
  obtain ⟨h1, h2, h3, h4⟩ := hP
  rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
    Function.update_of_ne (Ne.symm h3), Function.update_of_ne (Ne.symm h4)]

/-- **Target A — the single-link energy increment on the torus, `L ≥ 2`.**
`S_L(V[qℓ←g]) − S_L(V) = Hloc(per V[qℓ←g]) − Hloc(per V)`. -/
theorem wilsonAction_update_sub (hL : 2 ≤ L) (χ : G → ℝ) (ℓ : ZLink) (V : Config L G) (g : G) :
    wilsonAction χ (Function.update V (qLink L ℓ) g) - wilsonAction χ V
      = Hloc χ ℓ (per L (Function.update V (qLink L ℓ) g)) - Hloc χ ℓ (per L V) := by
  classical
  set V' := Function.update V (qLink L ℓ) g with hV'
  rw [wilsonAction_eq_sum_localPlaquetteAction, wilsonAction_eq_sum_localPlaquetteAction]
  -- split the admissible plaquettes into those using the link and the rest
  have hsplit : ∀ W : Config L G,
      ∑ P ∈ admissiblePlaquettes L, localPlaquetteAction χ W P
        = ∑ P ∈ plaquettesUsingLink (qLink L ℓ), localPlaquetteAction χ W P
          + ∑ P ∈ (admissiblePlaquettes L).filter (fun P => qLink L ℓ ∉ plaqLinkSet P),
              localPlaquetteAction χ W P := by
    intro W
    unfold plaquettesUsingLink
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hsplit V', hsplit V]
  have hrest : ∑ P ∈ (admissiblePlaquettes L).filter (fun P => qLink L ℓ ∉ plaqLinkSet P),
      localPlaquetteAction χ V' P
      = ∑ P ∈ (admissiblePlaquettes L).filter (fun P => qLink L ℓ ∉ plaqLinkSet P),
          localPlaquetteAction χ V P := by
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [mem_filter] at hP
    exact localPlaquetteAction_update_of_not_mem χ V _ g hP.2
  have hinc : ∀ W : Config L G, ∑ P ∈ plaquettesUsingLink (qLink L ℓ), localPlaquetteAction χ W P
      = Hloc χ ℓ (per L W) := by
    intro W
    rw [← image_toTorus ℓ, Finset.sum_image (toTorus_injOn hL ℓ)]
    unfold Hloc
    exact Finset.sum_congr rfl fun p _ => (h_per χ p W).symm
  rw [hrest, hinc, hinc]
  ring

end Torus

end LatticeGauge.LocalLimit.Ext.W66

#print axioms LatticeGauge.LocalLimit.Ext.W66.ZPlaq
#print axioms LatticeGauge.LocalLimit.Ext.W66.faceLinks
#print axioms LatticeGauge.LocalLimit.Ext.W66.Adm
#print axioms LatticeGauge.LocalLimit.Ext.W66.instDecidablePredAdm
#print axioms LatticeGauge.LocalLimit.Ext.W66.word
#print axioms LatticeGauge.LocalLimit.Ext.W66.word_depends
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_word
#print axioms LatticeGauge.LocalLimit.Ext.W66.h
#print axioms LatticeGauge.LocalLimit.Ext.W66.h_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.h_le_two
#print axioms LatticeGauge.LocalLimit.Ext.W66.h_depends
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_h
#print axioms LatticeGauge.LocalLimit.Ext.W66.pairFaces
#print axioms LatticeGauge.LocalLimit.Ext.W66.incident
#print axioms LatticeGauge.LocalLimit.Ext.W66.star
#print axioms LatticeGauge.LocalLimit.Ext.W66.e_ne_zero
#print axioms LatticeGauge.LocalLimit.Ext.W66.e_injective
#print axioms LatticeGauge.LocalLimit.Ext.W66.incident_adm_mem
#print axioms LatticeGauge.LocalLimit.Ext.W66.mem_incident_of
#print axioms LatticeGauge.LocalLimit.Ext.W66.mem_incident
#print axioms LatticeGauge.LocalLimit.Ext.W66.pairFaces_card
#print axioms LatticeGauge.LocalLimit.Ext.W66.pairFaces_disjoint
#print axioms LatticeGauge.LocalLimit.Ext.W66.card_incident
#print axioms LatticeGauge.LocalLimit.Ext.W66.Hloc
#print axioms LatticeGauge.LocalLimit.Ext.W66.Hloc_nonneg
#print axioms LatticeGauge.LocalLimit.Ext.W66.Hloc_le_twelve
#print axioms LatticeGauge.LocalLimit.Ext.W66.measurable_Hloc
#print axioms LatticeGauge.LocalLimit.Ext.W66.mem_star_of
#print axioms LatticeGauge.LocalLimit.Ext.W66.self_mem_star
#print axioms LatticeGauge.LocalLimit.Ext.W66.Hloc_depends
#print axioms LatticeGauge.LocalLimit.Ext.W66.toTorus
#print axioms LatticeGauge.LocalLimit.Ext.W66.word_per
#print axioms LatticeGauge.LocalLimit.Ext.W66.h_per
#print axioms LatticeGauge.LocalLimit.Ext.W66.toTorus_adm
#print axioms LatticeGauge.LocalLimit.Ext.W66.qLink_mem_plaqLinkSet
#print axioms LatticeGauge.LocalLimit.Ext.W66.shift_ne_self
#print axioms LatticeGauge.LocalLimit.Ext.W66.qSite_sub_e
#print axioms LatticeGauge.LocalLimit.Ext.W66.toTorus_injOn
#print axioms LatticeGauge.LocalLimit.Ext.W66.toTorus_surj
#print axioms LatticeGauge.LocalLimit.Ext.W66.image_toTorus
#print axioms LatticeGauge.LocalLimit.Ext.W66.localPlaquetteAction_update_of_not_mem
#print axioms LatticeGauge.LocalLimit.Ext.W66.wilsonAction_update_sub
