/-
# Stone 62 (II) — The elementary square and its copy shifted before the half-turn:
# supports, disjointness, walk separation, and the v50 covariance bound

Scientific architecture: GPT Astra / Can (tape 62-A, feasibility; tape 62-L,
construction). Construction: Claude Fable 5.1 (Claude Code), promoted from the
feasibility files `T62A_G.lean` and the integration section of `T62A_All.lean`
(gate 62-A, 2026-12-09). Base: commit ecc2e892f86ee37575785ac92c654ff510534381
(Version 61).

## The question

Take one elementary square in the (0,1) plane at a site `x` of the periodic
lattice, and its copy shifted `k` steps in direction 2. Before the half-turn
(`2k ≤ N`), how far apart are the two link supports in the walk metric of the
plaquette graph, and what does the Version 50 covariance theorem give for the
connected correlation of the two Wilson loops?

## The statement

* `sq y := (y, 0, 1)` and `sqSupport y := ↑(plaqLinkSet (sq y))` (four links);
  `sqShift x k := (shift · 2)^[k] x`; `sqLoop := [(0,+),(1,+),(0,−),(1,−)]`.
* **G1 (translation of supports):** `plaqLinkSet_shift`, `sqSupport_shift_iterate`:
  the support of the shifted square is the image of the original support under
  the k-fold link translation; `wilsonLoop_sqLoop_translate_iterate`: the loop
  read on `(translate d)^[k] U` at `x` is the loop read on `U` at the shifted
  site — the second observable of `HasLatticeMassGap` under the real translation.
* **G2 (disjointness and separation):** `sqSupport_disjoint` for `0 < k < N`;
  `walkBarrierSeparated_sq`: for `2k ≤ N`, every walk of `plaquetteGraph` from a
  plaquette touching the first support to one touching the second has
  `k − 1 ≤ length + 1`, i.e. `WalkBarrierSeparated (sqSupport x)
  (sqSupport (sqShift x k)) (k − 1)`. Neither disjointness nor any separation is
  a hypothesis. The half-turn `2k = N` is included (`walkBarrierSeparated_sq_half`).
  Method: the coordinate-2 potential `c3` of a plaquette's site changes by at
  most one unit per edge; cyclic distance in `Fin N`. The loss of one unit
  (`n = k − 1`) is what this potential certifies; it is NOT claimed optimal.
* **G4 (hypotheses for the v50 theorem):** `dependsOnlyOn_sqLoop`,
  `dependsOnlyOn_sqLoop_translate`, `abs_wilsonLoop_le_one`; and the application
  `abs_truncatedCorrelation_sqLoop_le`: for `1 ≤ k`, `2k ≤ N`, `0 ≤ β ≤ 1/40000`,
  `χ` measurable with `|χ| ≤ 1`, the connected correlation of the two loops is
  bounded by `3·exp(6·(|s|+|s'|)/113)·exp(−(k−1)/2)`.
* **Extension:** `card_supportLinkFinset_sq_le`: each square support has at most
  four links; hence `abs_truncatedCorrelation_sqLoop_le_uniform`:
  `|corr| ≤ 3·exp(48/113)·exp(−(k−1)/2)`, constants independent of `N`, `x`, `k`.

## What is and is not claimed

Finite volume; one pair of squares; the analytic part in the stated small-β
regime. No uniformity in the loop, no arbitrary loops, no U(1), no infinite
volume or continuum, no spectral gap, no change of the Stone 62 predicate.

Hygiene: no `sorry`, no project axioms, no `native_decide`.
-/
import Mathlib
import LatticeGauge.TorusPeriodicity
import LatticeGauge.WalkSeparation
import LatticeGauge.CovarianceDecay
import LatticeGauge.WilsonExpectation

open MeasureTheory
open scoped Classical

namespace LatticeGauge
namespace ShiftedSquareSeparation

open TorusPeriodicity

variable {N : ℕ} [NeZero N]

/-! ## The square, its support and its shift -/

abbrev dir0 : Dir := ⟨0, by omega⟩
abbrev dir1 : Dir := ⟨1, by omega⟩
abbrev dir2 : Dir := ⟨2, by omega⟩

/-- Coordinate 2 of a site (the direction of the shift). -/
def c3 (y : Site N) : Fin N := y.2.2.1

/-- The elementary square at `y` in the (0,1) plane, as a plaquette index. -/
abbrev sq (y : Site N) : Site N × Dir × Dir := (y, dir0, dir1)

/-- The link support of the square at `y` (four links). -/
abbrev sqSupport (y : Site N) : Set (Link N) := ↑(plaqLinkSet (N := N) (sq y))

/-- The square shifted `k` steps in direction 2. -/
abbrev sqShift (x : Site N) (k : ℕ) : Site N := (fun y : Site N => shift y dir2)^[k] x

/-- The elementary square loop: +0, +1, −0, −1. -/
def sqLoop : List Step := [(dir0, true), (dir1, true), (dir0, false), (dir1, false)]

theorem c3_shift (y : Site N) (μ : Dir) :
    c3 (shift y μ) = c3 y ∨ c3 (shift y μ) = c3 y + 1 := by
  fin_cases μ <;> simp [c3, shift]

theorem c3_shift_dir0 (y : Site N) : c3 (shift y dir0) = c3 y := by simp [c3, shift]
theorem c3_shift_dir1 (y : Site N) : c3 (shift y dir1) = c3 y := by simp [c3, shift]
theorem c3_shift_dir2 (y : Site N) : c3 (shift y dir2) = c3 y + 1 := by simp [c3, shift]

theorem c3_shift_iterate_dir2 (x : Site N) (k : ℕ) :
    c3 ((fun y : Site N => shift y dir2)^[k] x) = c3 x + (k : Fin N) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', c3_shift_dir2, ih]
    simp [Nat.cast_succ, add_assoc]

theorem pathEnd_sqLoop (x : Site N) : pathEnd x sqLoop = x := by
  simp only [sqLoop, pathEnd]
  rw [shift_comm x, shiftBack_shift, shiftBack_shift]

/-! ## G1 — translation of the supports and of the observable -/

/-- The link set of a translated plaquette is the translated link set. -/
theorem plaqLinkSet_shift (y : Site N) (μ ν : Dir) (d : Dir) :
    plaqLinkSet (N := N) (shift y d, μ, ν)
      = (plaqLinkSet (N := N) (y, μ, ν)).image (fun ℓ => (shift ℓ.1 d, ℓ.2)) := by
  simp only [plaqLinkSet, Finset.image_insert, Finset.image_singleton]
  rw [shift_comm y μ d, shift_comm y ν d]

/-- **G1:** the support of the shifted square is the k-fold link translate of the
    support of the original square. -/
theorem sqSupport_shift_iterate (x : Site N) (k : ℕ) :
    plaqLinkSet (N := N) (sq ((fun y : Site N => shift y dir2)^[k] x))
      = (plaqLinkSet (N := N) (sq x)).image
          (fun ℓ => ((fun y : Site N => shift y dir2)^[k] ℓ.1, ℓ.2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', plaqLinkSet_shift, ih, Finset.image_image]
    congr 1
    funext ℓ
    simp [Function.comp, Function.iterate_succ_apply']

section Observable
variable {G : Type*} [Group G]

theorem shift_iterate_comm (d μ : Dir) (k : ℕ) (x : Site N) :
    (fun y : Site N => shift y d)^[k] (shift x μ)
      = shift ((fun y : Site N => shift y d)^[k] x) μ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', shift_comm]

/-- The holonomy of the square loop is the plaquette, read on its four links. -/
theorem holonomy_sqLoop (U : Config N G) (x : Site N) :
    holonomy U x sqLoop
      = U (x, dir0) * U (shift x dir0, dir1) * (U (shift x dir1, dir0))⁻¹ * (U (x, dir1))⁻¹ := by
  simp only [sqLoop, holonomy, shift_comm x dir0 dir1, shiftBack_shift, mul_one]
  group

/-- **G1 (observable form):** the second observable of the predicate under the real
    translation is the square loop read at the shifted site. -/
theorem wilsonLoop_sqLoop_translate_iterate (χ : G → ℝ) (d : Dir) (k : ℕ)
    (U : Config N G) (x : Site N) :
    wilsonLoop χ ((translate d)^[k] U) x sqLoop
      = wilsonLoop χ U ((fun y : Site N => shift y d)^[k] x) sqLoop := by
  unfold wilsonLoop
  rw [holonomy_sqLoop, holonomy_sqLoop]
  simp only [translate_iterate_apply, shift_iterate_comm]

/-- The square-loop observable depends only on the four links of its square. -/
theorem dependsOnlyOn_sqLoop (χ : G → ℝ) (x : Site N) :
    DependsOnlyOn (fun U : Config N G => wilsonLoop χ U x sqLoop) (sqSupport x) := by
  intro U V h
  show χ (holonomy U x sqLoop) = χ (holonomy V x sqLoop)
  rw [holonomy_sqLoop, holonomy_sqLoop]
  have m1 : ((x, dir0) : Link N) ∈ sqSupport x := by simp [sqSupport, plaqLinkSet]
  have m2 : ((shift x dir0, dir1) : Link N) ∈ sqSupport x := by simp [sqSupport, plaqLinkSet]
  have m3 : ((shift x dir1, dir0) : Link N) ∈ sqSupport x := by simp [sqSupport, plaqLinkSet]
  have m4 : ((x, dir1) : Link N) ∈ sqSupport x := by simp [sqSupport, plaqLinkSet]
  rw [h _ m1, h _ m2, h _ m3, h _ m4]

/-- The translated observable depends only on the links of the shifted square. -/
theorem dependsOnlyOn_sqLoop_translate (χ : G → ℝ) (x : Site N) (k : ℕ) :
    DependsOnlyOn (fun U : Config N G => wilsonLoop χ ((translate dir2)^[k] U) x sqLoop)
      (sqSupport (sqShift x k)) := by
  intro U V h
  simp only [wilsonLoop_sqLoop_translate_iterate]
  exact dependsOnlyOn_sqLoop χ (sqShift x k) U V h

theorem abs_wilsonLoop_le_one {χ : G → ℝ} (hχabs : ∀ g : G, |χ g| ≤ 1)
    (U : Config N G) (x : Site N) (p : List Step) : |wilsonLoop χ U x p| ≤ 1 :=
  hχabs _

end Observable

/-! ## The coordinate-2 potential -/

/-- Every link of a plaquette has a site whose coordinate 2 is that of the
    plaquette's site or one more. -/
theorem c3_of_mem_plaqLinkSet {r : Site N × Dir × Dir} {ℓ : Link N}
    (h : ℓ ∈ plaqLinkSet (N := N) r) :
    c3 ℓ.1 = c3 r.1 ∨ c3 ℓ.1 = c3 r.1 + 1 := by
  simp only [plaqLinkSet, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact c3_shift _ _
  · exact c3_shift _ _
  · exact Or.inl rfl

/-- Every link of the square at `y` has coordinate 2 equal to `c3 y`. -/
theorem c3_of_mem_sq {y : Site N} {ℓ : Link N}
    (h : ℓ ∈ plaqLinkSet (N := N) (sq y)) : c3 ℓ.1 = c3 y := by
  simp only [sq, plaqLinkSet, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · exact c3_shift_dir0 y
  · exact c3_shift_dir1 y
  · rfl

section CyclicDistance
omit [NeZero N]

/-- Cyclic distance of a residue from `0`, read on the value. -/
def cd (u : Fin N) : ℕ := min u.val (N - u.val)

theorem val_add_cases (u v : Fin N) :
    (u + v).val = u.val + v.val ∨ (u + v).val + N = u.val + v.val := by
  rw [Fin.val_add]
  rcases lt_or_le (u.val + v.val) N with h | h
  · left; exact Nat.mod_eq_of_lt h
  · right
    have h1 : u.val + v.val - N < N := by have := u.isLt; have := v.isLt; omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt h1]; omega

theorem cd_add_le (u v : Fin N) : cd (u + v) ≤ cd u + cd v := by
  unfold cd
  have hu := u.isLt; have hv := v.isLt; have hw := (u + v).isLt
  rcases val_add_cases u v with h | h <;> omega

end CyclicDistance

theorem cd_one_le : cd (1 : Fin N) ≤ 1 := by
  unfold cd
  have : (1 : Fin N).val ≤ 1 := by
    rw [Fin.val_one']; exact Nat.mod_le _ _
  omega

theorem cd_neg_one_le : cd (-1 : Fin N) ≤ 1 := by
  unfold cd
  have h : (-1 : Fin N) + 1 = 0 := by ring
  have := val_add_cases (-1 : Fin N) 1
  rw [h] at this
  have h1 : (1 : Fin N).val ≤ 1 := by rw [Fin.val_one']; exact Nat.mod_le _ _
  simp only [Fin.val_zero] at this
  have := (-1 : Fin N).isLt
  omega

/-- Two plaquettes sharing a link have coordinate-2 values equal or adjacent. -/
theorem c3_step_of_shareLink {r r' : Site N × Dir × Dir}
    (h : plaquetteShareLink (N := N) r r') :
    c3 r'.1 = c3 r.1 ∨ c3 r'.1 = c3 r.1 + 1 ∨ c3 r'.1 = c3 r.1 + -1 := by
  obtain ⟨ℓ, hℓ⟩ := h
  rw [Finset.mem_inter] at hℓ
  have h1 := c3_of_mem_plaqLinkSet hℓ.1
  have h2 := c3_of_mem_plaqLinkSet hℓ.2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · left; rw [← h2, h1]
  · right; right
    have : c3 r'.1 + 1 = c3 r.1 := by rw [← h2, h1]
    rw [← this]; ring
  · right; left; rw [← h1, h2]
  · left; exact add_right_cancel (h2.symm.trans h1)

theorem cd_sub_le_step {x₃ : Fin N} {a b : Fin N}
    (h : b = a ∨ b = a + 1 ∨ b = a + -1) :
    cd (b - x₃) ≤ cd (a - x₃) + 1 := by
  rcases h with rfl | rfl | rfl
  · omega
  · have : a + 1 - x₃ = (a - x₃) + 1 := by ring
    rw [this]; exact le_trans (cd_add_le _ _) (by have := cd_one_le (N := N); omega)
  · have : a + -1 - x₃ = (a - x₃) + -1 := by ring
    rw [this]; exact le_trans (cd_add_le _ _) (by have := cd_neg_one_le (N := N); omega)

/-- **Along any walk of the plaquette graph**, the cyclic distance of the
    coordinate-2 potential from a fixed origin grows at most by the length. -/
theorem cd_le_of_walk (x₃ : Fin N) {p q : Site N × Dir × Dir}
    (w : (plaquetteGraph N).Walk p q) :
    cd (c3 q.1 - x₃) ≤ cd (c3 p.1 - x₃) + w.length := by
  induction w with
  | nil => simp
  | cons hadj w ih =>
    rename_i u v z
    have hstep := c3_step_of_shareLink hadj.2
    have h1 : cd (c3 v.1 - x₃) ≤ cd (c3 u.1 - x₃) + 1 := cd_sub_le_step hstep
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- A plaquette touching the square at `y` has potential within one unit of `c3 y`. -/
theorem cd_le_one_of_touches {y : Site N} {r : Site N × Dir × Dir}
    (h : plaquetteTouchesRegion (N := N) r (sqSupport y)) :
    cd (c3 r.1 - c3 y) ≤ 1 := by
  unfold plaquetteTouchesRegion at h
  rw [Set.not_disjoint_iff] at h
  obtain ⟨ℓ, hr, hy⟩ := h
  have hy' : ℓ ∈ plaqLinkSet (N := N) (sq y) := Finset.mem_coe.mp hy
  have hr' : ℓ ∈ plaqLinkSet (N := N) r := Finset.mem_coe.mp hr
  have h1 := c3_of_mem_sq hy'
  have h2 := c3_of_mem_plaqLinkSet hr'
  rcases h2 with h2 | h2
  · rw [← h2, h1, sub_self]; simp [cd]
  · have : c3 r.1 - c3 y = -1 := by
      have : c3 r.1 + 1 = c3 y := by rw [← h2, h1]
      rw [← this]; ring
    rw [this]; exact cd_neg_one_le

theorem cd_natCast_of_two_mul_le {k : ℕ} (hk : 2 * k ≤ N) : cd ((k : Fin N)) = k := by
  have hkN : k < N := by have := Nat.pos_of_ne_zero (NeZero.ne N); omega
  unfold cd; rw [Fin.val_cast_of_lt hkN]; omega

/-! ## G2 — disjointness and separation -/

/-- **G2 (disjointness):** for `0 < k < N` the two supports are disjoint. -/
theorem sqSupport_disjoint (x : Site N) {k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    Disjoint (sqSupport x) (sqSupport (sqShift x k)) := by
  rw [Set.disjoint_left]
  intro ℓ h1 h2
  have e1 := c3_of_mem_sq (Finset.mem_coe.mp h1)
  have e2 := c3_of_mem_sq (Finset.mem_coe.mp h2)
  rw [c3_shift_iterate_dir2] at e2
  have : (k : Fin N) = 0 := by
    have := e1.symm.trans e2
    simpa using this
  have hv := congrArg Fin.val this
  rw [Fin.val_cast_of_lt hkN] at hv
  simp at hv; omega

/-- **G2 (separation):** for `2k ≤ N`, every walk of the plaquette graph from a
    plaquette touching the square at `x` to a plaquette touching its copy shifted
    `k` steps in direction 2 has `k − 1 ≤ length + 1`:
    `WalkBarrierSeparated (sqSupport x) (sqSupport (sqShift x k)) (k − 1)`.
    Neither disjointness nor any separation is assumed. -/
theorem walkBarrierSeparated_sq (x : Site N) {k : ℕ} (hk : 2 * k ≤ N) :
    WalkBarrierSeparated (N := N) (sqSupport x) (sqSupport (sqShift x k)) (k - 1) := by
  intro p q hp hq w
  have hp1 := cd_le_one_of_touches hp
  have hq1 := cd_le_one_of_touches hq
  have hw := cd_le_of_walk (c3 x) w
  have hfar : k - 1 ≤ cd (c3 q.1 - c3 x) := by
    have hsplit : c3 q.1 - c3 x = (c3 q.1 - c3 (sqShift x k)) + (k : Fin N) := by
      simp only [sqShift]; rw [c3_shift_iterate_dir2]; ring
    have htri : cd ((k : Fin N))
        ≤ cd (c3 q.1 - c3 x) + cd (-(c3 q.1 - c3 (sqShift x k))) := by
      have : (k : Fin N) = (c3 q.1 - c3 x) + -(c3 q.1 - c3 (sqShift x k)) := by
        rw [hsplit]; ring
      rw [this]; exact cd_add_le _ _
    have hneg : cd (-(c3 q.1 - c3 (sqShift x k))) ≤ 1 := by
      have hu := (c3 q.1 - c3 (sqShift x k)).isLt
      have hv := (-(c3 q.1 - c3 (sqShift x k))).isLt
      have := val_add_cases (c3 q.1 - c3 (sqShift x k)) (-(c3 q.1 - c3 (sqShift x k)))
      rw [add_neg_cancel, Fin.val_zero] at this
      unfold cd at hq1 ⊢; omega
    rw [cd_natCast_of_two_mul_le hk] at htri
    omega
  omega

/-- **The half-turn `2k = N` is included**: the bound needs only `2k ≤ N`. -/
theorem walkBarrierSeparated_sq_half (x : Site N) {k : ℕ} (hk : 2 * k = N) :
    WalkBarrierSeparated (N := N) (sqSupport x) (sqSupport (sqShift x k)) (k - 1) :=
  walkBarrierSeparated_sq x hk.le

/-! ## Extension — each square support has at most four links -/

theorem supportLinkFinset_sq [Fintype (Site N)] (y : Site N) :
    supportLinkFinset (N := N) (sqSupport y) = plaqLinkSet (N := N) (sq y) := by
  ext ℓ
  rw [mem_supportLinkFinset]
  exact Finset.mem_coe

/-- **Extension:** the link support of a square has at most four links. -/
theorem card_supportLinkFinset_sq_le [Fintype (Site N)] (y : Site N) :
    (supportLinkFinset (N := N) (sqSupport y)).card ≤ 4 := by
  rw [supportLinkFinset_sq]
  simp only [sq, plaqLinkSet]
  exact Finset.card_le_four

/-! ## G4 — the v50 covariance bound for the two squares -/

section Apply
variable {G : Type*} [Group G]
variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

/-- **G4 (application of the v50 theorem):** for the square at `x` and its copy
    shifted `k` steps in direction 2, with `1 ≤ k` and `2k ≤ N`, the connected
    correlation of the predicate's observable pair satisfies
    `|corr| ≤ 3·exp(6·(|s|+|s'|)/113)·exp(−(k−1)/2)`. Finite volume, one pair of
    squares; no uniformity in the loop, no limit, no gap. -/
theorem abs_truncatedCorrelation_sqLoop_le [Fintype (Site N)]
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (hsmall : β ≤ (1 : ℝ) / 40000)
    (x : Site N) {k : ℕ} (hk0 : 1 ≤ k) (hk : 2 * k ≤ N) :
    |truncatedCorrelation (N := N) μm β χ
        (fun U => wilsonLoop χ U x sqLoop)
        (fun U => wilsonLoop χ ((translate dir2)^[k] U) x sqLoop)|
      ≤ 3 * (1 * 1)
        * Real.exp (6 * (((supportLinkFinset (N := N) (sqSupport x)).card : ℝ)
            + ((supportLinkFinset (N := N) (sqSupport (sqShift x k))).card : ℝ)) / 113)
        * Real.exp (-((k - 1 : ℕ) : ℝ) / 2) := by
  have hkN : k < N := by have := Nat.pos_of_ne_zero (NeZero.ne N); omega
  rw [← gibbsCovariance_eq_truncatedCorrelation]
  refine abs_gibbsCovariance_le_local_exp_decay μm hβ mχ hχabs hsmall
    (sqSupport_disjoint x hk0 hkN)
    (dependsOnlyOn_sqLoop χ x) (measurable_wilsonLoop mχ x sqLoop)
    (dependsOnlyOn_sqLoop_translate χ x k) ?_
    zero_le_one zero_le_one (fun U => abs_wilsonLoop_le_one hχabs U x sqLoop)
    (fun U => abs_wilsonLoop_le_one hχabs _ x sqLoop)
    (walkBarrierSeparated_sq x hk)
  simp only [wilsonLoop_sqLoop_translate_iterate]
  exact measurable_wilsonLoop mχ _ sqLoop

/-- **Extension (uniform constants):** `|corr| ≤ 3·exp(48/113)·exp(−(k−1)/2)` for the
    family of shifted squares, with constants independent of `N`, `x` and `k`. -/
theorem abs_truncatedCorrelation_sqLoop_le_uniform [Fintype (Site N)]
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (hsmall : β ≤ (1 : ℝ) / 40000)
    (x : Site N) {k : ℕ} (hk0 : 1 ≤ k) (hk : 2 * k ≤ N) :
    |truncatedCorrelation (N := N) μm β χ
        (fun U => wilsonLoop χ U x sqLoop)
        (fun U => wilsonLoop χ ((translate dir2)^[k] U) x sqLoop)|
      ≤ 3 * Real.exp (48 / 113) * Real.exp (-((k - 1 : ℕ) : ℝ) / 2) := by
  refine le_trans (abs_truncatedCorrelation_sqLoop_le μm hβ mχ hχabs hsmall x hk0 hk) ?_
  have h1 : ((supportLinkFinset (N := N) (sqSupport x)).card : ℝ) ≤ 4 := by
    exact_mod_cast card_supportLinkFinset_sq_le x
  have h2 : ((supportLinkFinset (N := N) (sqSupport (sqShift x k))).card : ℝ) ≤ 4 := by
    exact_mod_cast card_supportLinkFinset_sq_le (sqShift x k)
  have hexp : Real.exp (6 * (((supportLinkFinset (N := N) (sqSupport x)).card : ℝ)
      + ((supportLinkFinset (N := N) (sqSupport (sqShift x k))).card : ℝ)) / 113)
      ≤ Real.exp (48 / 113) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hpos : 0 ≤ Real.exp (-((k - 1 : ℕ) : ℝ) / 2) := (Real.exp_pos _).le
  calc 3 * (1 * 1) * Real.exp (6 * (((supportLinkFinset (N := N) (sqSupport x)).card : ℝ)
          + ((supportLinkFinset (N := N) (sqSupport (sqShift x k))).card : ℝ)) / 113)
        * Real.exp (-((k - 1 : ℕ) : ℝ) / 2)
      ≤ 3 * (1 * 1) * Real.exp (48 / 113) * Real.exp (-((k - 1 : ℕ) : ℝ) / 2) := by
        gcongr
    _ = 3 * Real.exp (48 / 113) * Real.exp (-((k - 1 : ℕ) : ℝ) / 2) := by ring

end Apply
end ShiftedSquareSeparation
end LatticeGauge

/-! ## Kernel certificates -/
#print axioms LatticeGauge.ShiftedSquareSeparation.c3
#print axioms LatticeGauge.ShiftedSquareSeparation.sqLoop
#print axioms LatticeGauge.ShiftedSquareSeparation.c3_shift
#print axioms LatticeGauge.ShiftedSquareSeparation.c3_shift_dir0
#print axioms LatticeGauge.ShiftedSquareSeparation.c3_shift_dir1
#print axioms LatticeGauge.ShiftedSquareSeparation.c3_shift_dir2
#print axioms LatticeGauge.ShiftedSquareSeparation.c3_shift_iterate_dir2
#print axioms LatticeGauge.ShiftedSquareSeparation.pathEnd_sqLoop
#print axioms LatticeGauge.ShiftedSquareSeparation.plaqLinkSet_shift
#print axioms LatticeGauge.ShiftedSquareSeparation.sqSupport_shift_iterate
#print axioms LatticeGauge.ShiftedSquareSeparation.shift_iterate_comm
#print axioms LatticeGauge.ShiftedSquareSeparation.holonomy_sqLoop
#print axioms LatticeGauge.ShiftedSquareSeparation.wilsonLoop_sqLoop_translate_iterate
#print axioms LatticeGauge.ShiftedSquareSeparation.dependsOnlyOn_sqLoop
#print axioms LatticeGauge.ShiftedSquareSeparation.dependsOnlyOn_sqLoop_translate
#print axioms LatticeGauge.ShiftedSquareSeparation.abs_wilsonLoop_le_one
#print axioms LatticeGauge.ShiftedSquareSeparation.c3_of_mem_plaqLinkSet
#print axioms LatticeGauge.ShiftedSquareSeparation.c3_of_mem_sq
#print axioms LatticeGauge.ShiftedSquareSeparation.cd
#print axioms LatticeGauge.ShiftedSquareSeparation.val_add_cases
#print axioms LatticeGauge.ShiftedSquareSeparation.cd_add_le
#print axioms LatticeGauge.ShiftedSquareSeparation.cd_one_le
#print axioms LatticeGauge.ShiftedSquareSeparation.cd_neg_one_le
#print axioms LatticeGauge.ShiftedSquareSeparation.c3_step_of_shareLink
#print axioms LatticeGauge.ShiftedSquareSeparation.cd_sub_le_step
#print axioms LatticeGauge.ShiftedSquareSeparation.cd_le_of_walk
#print axioms LatticeGauge.ShiftedSquareSeparation.cd_le_one_of_touches
#print axioms LatticeGauge.ShiftedSquareSeparation.cd_natCast_of_two_mul_le
#print axioms LatticeGauge.ShiftedSquareSeparation.sqSupport_disjoint
#print axioms LatticeGauge.ShiftedSquareSeparation.walkBarrierSeparated_sq
#print axioms LatticeGauge.ShiftedSquareSeparation.walkBarrierSeparated_sq_half
#print axioms LatticeGauge.ShiftedSquareSeparation.supportLinkFinset_sq
#print axioms LatticeGauge.ShiftedSquareSeparation.card_supportLinkFinset_sq_le
#print axioms LatticeGauge.ShiftedSquareSeparation.abs_truncatedCorrelation_sqLoop_le
#print axioms LatticeGauge.ShiftedSquareSeparation.abs_truncatedCorrelation_sqLoop_le_uniform
