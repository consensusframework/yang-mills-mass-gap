/-
# Stone 63 (II) — The box window in four directions, its depth potential and the
# separation of two marked squares from the exterior

Scientific architecture: GPT Astra / Can (tape of the "common window" and "growing window"
essays, 2026-12-10 to 2026-12-14; tape 63-A, feasibility, and tape 63-L, construction, 2026-12-15).
Construction: Claude Fable 5.1 (Claude Code), promoted from the disposable essay file
`T_J2_ALL.lean` (growing-window essay on Version 61, 2026-12-14; re-verified on Version 62 as the
control C0 of gate 63-A, 2026-12-15). Base: commit 57893cf2d46ef7b8c58b569c0cdc87171638f3fa
(Version 62).

## The question

For the elementary square at `(R,R,R,R)` and its copy shifted `k` steps in direction 2, is
there a window of links, growing with `R`, such that every walk of the plaquette graph from a
plaquette touching one of the two squares to a plaquette touching the exterior of the window
has length at least `R`, on the periodic lattice and with its seam treated?

## The statement

* `boxW B`: all links, in the four directions, whose origin has every coordinate in `[0, B]`;
  `ext B` its exterior.
* The depth potential `d B t = min (t+1) (B+1−t)` and `depth B x` (the minimum over the four
  coordinates): zero outside the box, changing by at most one unit per cyclic step
  (`d_succ`, including the step across the seam when `B + 2 ≤ L`), by at most one unit
  between any two links of a plaquette (`depth_le_of_mem_plaq`), and by at most one unit per
  edge along a walk (`depth_le_of_walk`).
* `boxSeparated`: for `B = 2R + max 1 k` and `B + 2 ≤ L`,
  `WalkBarrierSeparated (S R k) (ext B) (R + 1)`, where `S R k` is the union of the link
  supports of the two squares; `squareA_separated` for the first square alone.

## What is and is not claimed

A geometric statement about the plaquette graph of the torus of extent `L`; the parameter
`R + 1` measures separation from the exterior of the window, not the separation `k − 1` between
the two squares of Version 62. The loss of one unit relative to `R + 2` is not claimed optimal.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`.
-/
import Mathlib
import LatticeGauge.WalkSeparation
import LatticeGauge.Translation

open scoped Classical

namespace LatticeGauge
namespace SquareWindow

/-! ## B1 — the box window -/

section Box
variable {L : ℕ} [NeZero L]

/-- Every coordinate of the site is in `[0, B]`. -/
abbrev InBox (B : ℕ) (x : Site L) : Prop :=
  x.1.val ≤ B ∧ x.2.1.val ≤ B ∧ x.2.2.1.val ≤ B ∧ x.2.2.2.val ≤ B

/-- The box window: all links, in the four directions, whose ORIGIN is in the box. -/
def boxW (B : ℕ) : Finset (Link L) := Finset.univ.filter (fun ℓ => InBox B ℓ.1)

/-- The exterior: the complement of the box window. -/
def ext (B : ℕ) : Set (Link L) := (↑(boxW (L := L) B) : Set (Link L))ᶜ

omit [NeZero L] in
theorem mem_boxW {B : ℕ} {ℓ : Link L} : ℓ ∈ boxW B ↔ InBox B ℓ.1 := by
  unfold boxW; simp

omit [NeZero L] in
theorem mem_ext {B : ℕ} {ℓ : Link L} : ℓ ∈ ext B ↔ ¬ InBox B ℓ.1 := by
  unfold ext; rw [Set.mem_compl_iff, Finset.mem_coe, mem_boxW]

/-! ## B2 — the depth potential -/

/-- Depth of a coordinate value: distance to the nearest side of `[0,B]`, plus one. -/
def d (B t : ℕ) : ℕ := min (t + 1) (B + 1 - t)

/-- Depth of a site: the minimum over its four coordinates. -/
def depth (B : ℕ) (x : Site L) : ℕ :=
  min (min (d B x.1.val) (d B x.2.1.val)) (min (d B x.2.2.1.val) (d B x.2.2.2.val))

theorem d_eq_zero_of_gt {B t : ℕ} (h : B < t) : d B t = 0 := by
  unfold d; omega

omit [NeZero L] in
theorem depth_eq_zero_of_not_inBox {B : ℕ} {x : Site L} (hx : ¬ InBox B x) : depth B x = 0 := by
  unfold depth
  unfold InBox at hx
  push_neg at hx
  by_cases h1 : x.1.val ≤ B
  · by_cases h2 : x.2.1.val ≤ B
    · by_cases h3 : x.2.2.1.val ≤ B
      · have h4 := hx h1 h2 h3
        rw [d_eq_zero_of_gt h4]; omega
      · rw [d_eq_zero_of_gt (by omega : B < x.2.2.1.val)]; omega
    · rw [d_eq_zero_of_gt (by omega : B < x.2.1.val)]; omega
  · rw [d_eq_zero_of_gt (by omega : B < x.1.val)]; omega

/-- One cyclic step of a coordinate changes its depth by at most one unit — including the
    return from `L − 1` to `0`, where the depth goes from `0` to at most `1`. -/
theorem d_succ {B : ℕ} (hL : B + 2 ≤ L) (t : Fin L) :
    d B (t + 1).val ≤ d B t.val + 1 ∧ d B t.val ≤ d B (t + 1).val + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [Fin.val_add_one]
  split_ifs with hlast
  · subst hlast
    simp only [Fin.val_last]
    unfold d
    omega
  · unfold d
    omega

theorem d_le_of_pair {B : ℕ} (hL : B + 2 ≤ L) (t u v : Fin L)
    (hu : u = t ∨ u = t + 1) (hv : v = t ∨ v = t + 1) : d B u.val ≤ d B v.val + 1 := by
  have := d_succ hL t
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega

/-- The coordinates of `z` are those of `y` or their cyclic successors. -/
def Coords (y z : Site L) : Prop :=
  (z.1 = y.1 ∨ z.1 = y.1 + 1) ∧ (z.2.1 = y.2.1 ∨ z.2.1 = y.2.1 + 1) ∧
  (z.2.2.1 = y.2.2.1 ∨ z.2.2.1 = y.2.2.1 + 1) ∧ (z.2.2.2 = y.2.2.2 ∨ z.2.2.2 = y.2.2.2 + 1)

theorem coords_refl (y : Site L) : Coords y y := by
  unfold Coords; exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩

theorem coords_shift (y : Site L) (μ : Dir) : Coords y (shift y μ) := by
  unfold Coords
  fin_cases μ <;> simp [shift]

theorem depth_le_of_coords {B : ℕ} (hL : B + 2 ≤ L) {y a b : Site L}
    (ha : Coords y a) (hb : Coords y b) : depth B a ≤ depth B b + 1 := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have c1 := d_le_of_pair hL y.1 a.1 b.1 a1 b1
  have c2 := d_le_of_pair hL y.2.1 a.2.1 b.2.1 a2 b2
  have c3 := d_le_of_pair hL y.2.2.1 a.2.2.1 b.2.2.1 a3 b3
  have c4 := d_le_of_pair hL y.2.2.2 a.2.2.2 b.2.2.2 a4 b4
  unfold depth
  omega

theorem coords_of_mem_plaq {p : Site L × Dir × Dir} {a : Link L} (ha : a ∈ plaqLinkSet p) :
    Coords p.1 a.1 := by
  simp only [plaqLinkSet, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact coords_refl _
  · exact coords_shift _ _
  · exact coords_shift _ _
  · exact coords_refl _

/-- Within one plaquette the depth varies by at most one unit between any two links, even
    when the origins are shifted along distinct axes. -/
theorem depth_le_of_mem_plaq {B : ℕ} (hL : B + 2 ≤ L) {p : Site L × Dir × Dir} {a b : Link L}
    (ha : a ∈ plaqLinkSet p) (hb : b ∈ plaqLinkSet p) : depth B a.1 ≤ depth B b.1 + 1 :=
  depth_le_of_coords hL (coords_of_mem_plaq ha) (coords_of_mem_plaq hb)

/-- **Along any walk of the ambient plaquette graph**, D(a) ≤ D(b) + length + 1. -/
theorem depth_le_of_walk {B : ℕ} (hL : B + 2 ≤ L) {p q : Site L × Dir × Dir}
    (w : (plaquetteGraph L).Walk p q) :
    ∀ a ∈ plaqLinkSet p, ∀ b ∈ plaqLinkSet q, depth B a.1 ≤ depth B b.1 + w.length + 1 := by
  induction w with
  | nil =>
    intro a ha b hb
    have := depth_le_of_mem_plaq hL ha hb
    simp only [SimpleGraph.Walk.length_nil]; omega
  | cons hadj w ih =>
    rename_i u v z
    intro a ha b hb
    obtain ⟨ℓ, hℓ⟩ := hadj.2
    rw [Finset.mem_inter] at hℓ
    have h1 := depth_le_of_mem_plaq hL ha hℓ.1
    have h2 := ih ℓ hℓ.2 b hb
    rw [SimpleGraph.Walk.length_cons]
    omega

/-! ## The marked squares and the separation -/

abbrev d0 : Dir := ⟨0, by omega⟩
abbrev d1 : Dir := ⟨1, by omega⟩

/-- Base sites of the two marked squares: `(R,R,R,R)` and `(R,R,R+k,R)`. -/
def baseA (R : ℕ) : Site L := ((R : Fin L), (R : Fin L), (R : Fin L), (R : Fin L))
def baseB (R k : ℕ) : Site L := ((R : Fin L), (R : Fin L), ((R + k : ℕ) : Fin L), (R : Fin L))

/-- The marked support: the links of the two oriented squares in the (0,1) plane. -/
def S (R k : ℕ) : Set (Link L) :=
  (↑(plaqLinkSet (N := L) (baseA R, d0, d1)) : Set (Link L))
    ∪ ↑(plaqLinkSet (N := L) (baseB R k, d0, d1))

/-- The origins of the links of the square `(b, 0, 1)` are `b`, `b + e₀`, `b + e₁`. -/
theorem origin_of_mem_sq {b : Site L} {a : Link L} (ha : a ∈ plaqLinkSet (N := L) (b, d0, d1)) :
    a.1 = b ∨ a.1 = shift b d0 ∨ a.1 = shift b d1 := by
  simp only [plaqLinkSet, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl

/-- The depth of the three origins of the square at `baseA R` is at least `R+1`. -/
theorem depth_baseA_ge {B R k : ℕ} (hB : B = 2 * R + max 1 k) (hL : B + 2 ≤ L) {a : Link L}
    (ha : a ∈ plaqLinkSet (N := L) (baseA R, d0, d1)) : R + 1 ≤ depth B a.1 := by
  obtain ⟨m, hm1, hmk, hBm⟩ : ∃ m, 1 ≤ m ∧ k ≤ m ∧ B = 2 * R + m :=
    ⟨max 1 k, le_max_left _ _, le_max_right _ _, hB⟩
  clear hB
  have hRL : R < L := by omega
  have hR1 : R + 1 < L := by omega
  have hv : ((R : Fin L)).val = R := Fin.val_cast_of_lt hRL
  have hv1 : ((R : Fin L) + 1).val = R + 1 := by
    rw [Fin.val_add, hv, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hR1]
  rcases origin_of_mem_sq ha with h | h | h <;> rw [h] <;> unfold depth <;> simp only [shift, baseA] <;>
    simp only [hv1, hv] <;> unfold d <;> omega

/-- The depth of the three origins of the square at `baseB R k` is at least `R+1`: the
    coordinate 2 stays at `R + k ≤ B − R` (only the directions 0 and 1 are shifted). -/
theorem depth_baseB_ge {B R k : ℕ} (hB : B = 2 * R + max 1 k) (hL : B + 2 ≤ L) {a : Link L}
    (ha : a ∈ plaqLinkSet (N := L) (baseB R k, d0, d1)) : R + 1 ≤ depth B a.1 := by
  obtain ⟨m, hm1, hmk, hBm⟩ : ∃ m, 1 ≤ m ∧ k ≤ m ∧ B = 2 * R + m :=
    ⟨max 1 k, le_max_left _ _, le_max_right _ _, hB⟩
  clear hB
  have hRL : R < L := by omega
  have hR1 : R + 1 < L := by omega
  have hRk : R + k < L := by omega
  have hv : ((R : Fin L)).val = R := Fin.val_cast_of_lt hRL
  have hv1 : ((R : Fin L) + 1).val = R + 1 := by
    rw [Fin.val_add, hv, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hR1]
  have hw : (((R + k : ℕ) : Fin L)).val = R + k := Fin.val_cast_of_lt hRk
  rcases origin_of_mem_sq ha with h | h | h <;> rw [h] <;> unfold depth <;> simp only [shift, baseB] <;>
    simp only [hv1, hv, hw] <;> unfold d <;> omega

theorem depth_S_ge {B R k : ℕ} (hB : B = 2 * R + max 1 k) (hL : B + 2 ≤ L) {a : Link L}
    (ha : a ∈ S R k) : R + 1 ≤ depth B a.1 := by
  unfold S at ha
  rcases ha with ha | ha
  · exact depth_baseA_ge hB hL (Finset.mem_coe.mp ha)
  · exact depth_baseB_ge hB hL (Finset.mem_coe.mp ha)

/-- **B2 — the separation grows with R:** every walk of the ambient plaquette graph from a
    plaquette touching the marked squares to a plaquette touching the exterior of the box
    has `R + 1 ≤ length + 1`. No separation is assumed; all direction pairs are allowed. -/
theorem boxSeparated {B R k : ℕ} (hB : B = 2 * R + max 1 k) (hL : B + 2 ≤ L) :
    WalkBarrierSeparated (N := L) (S R k) (ext B) (R + 1) := by
  intro p q hp hq w
  unfold plaquetteTouchesRegion at hp hq
  rw [Set.not_disjoint_iff] at hp hq
  obtain ⟨a, ha, haS⟩ := hp
  obtain ⟨b, hb, hbE⟩ := hq
  have h1 := depth_S_ge hB hL haS
  have h2 : depth B b.1 = 0 := depth_eq_zero_of_not_inBox (mem_ext.mp hbE)
  have h3 := depth_le_of_walk hL w a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb)
  omega

/-- Wait: the oriented square of a plaquette has exactly the links of `plaqLinkSet`, so the
    separation also holds for each square's own support by inclusion. -/
theorem walkBarrierSeparated_mono {K : ℕ} [NeZero K] {s s' r : Set (Link K)} {n : ℕ}
    (hss : s ⊆ s') (h : WalkBarrierSeparated (N := K) s' r n) :
    WalkBarrierSeparated (N := K) s r n := by
  intro p q hp hq w
  refine h p q ?_ hq w
  unfold plaquetteTouchesRegion at hp ⊢
  rw [Set.not_disjoint_iff] at hp ⊢
  obtain ⟨a, ha, has⟩ := hp
  exact ⟨a, ha, hss has⟩

theorem squareA_separated {B R k : ℕ} (hB : B = 2 * R + max 1 k) (hL : B + 2 ≤ L) :
    WalkBarrierSeparated (N := L)
      (↑(plaqLinkSet (N := L) (baseA R, d0, d1)) : Set (Link L)) (ext B) (R + 1) :=
  walkBarrierSeparated_mono (Set.subset_union_left) (boxSeparated hB hL)

end Box
end SquareWindow
end LatticeGauge

/-! ## Kernel certificates -/
#print axioms LatticeGauge.SquareWindow.InBox
#print axioms LatticeGauge.SquareWindow.boxW
#print axioms LatticeGauge.SquareWindow.ext
#print axioms LatticeGauge.SquareWindow.mem_boxW
#print axioms LatticeGauge.SquareWindow.mem_ext
#print axioms LatticeGauge.SquareWindow.d
#print axioms LatticeGauge.SquareWindow.depth
#print axioms LatticeGauge.SquareWindow.d_eq_zero_of_gt
#print axioms LatticeGauge.SquareWindow.depth_eq_zero_of_not_inBox
#print axioms LatticeGauge.SquareWindow.d_succ
#print axioms LatticeGauge.SquareWindow.d_le_of_pair
#print axioms LatticeGauge.SquareWindow.Coords
#print axioms LatticeGauge.SquareWindow.coords_refl
#print axioms LatticeGauge.SquareWindow.coords_shift
#print axioms LatticeGauge.SquareWindow.depth_le_of_coords
#print axioms LatticeGauge.SquareWindow.coords_of_mem_plaq
#print axioms LatticeGauge.SquareWindow.depth_le_of_mem_plaq
#print axioms LatticeGauge.SquareWindow.depth_le_of_walk
#print axioms LatticeGauge.SquareWindow.d0
#print axioms LatticeGauge.SquareWindow.d1
#print axioms LatticeGauge.SquareWindow.baseA
#print axioms LatticeGauge.SquareWindow.baseB
#print axioms LatticeGauge.SquareWindow.S
#print axioms LatticeGauge.SquareWindow.origin_of_mem_sq
#print axioms LatticeGauge.SquareWindow.depth_baseA_ge
#print axioms LatticeGauge.SquareWindow.depth_baseB_ge
#print axioms LatticeGauge.SquareWindow.depth_S_ge
#print axioms LatticeGauge.SquareWindow.boxSeparated
#print axioms LatticeGauge.SquareWindow.walkBarrierSeparated_mono
#print axioms LatticeGauge.SquareWindow.squareA_separated
