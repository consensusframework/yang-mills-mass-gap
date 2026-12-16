/-
# Stone 64 (I) — Local observables on `ℤ⁴`, their canonical periodization and the finite-volume means

Scientific architecture: GPT Astra / Can (tape 64-A, feasibility; tape 64-L, construction).
Construction: Claude Fable 5.1 (Claude Code), promoted from the feasibility file `S64A_Domain.lean`
(gate 64-A, 2026-12-16). Base: commit 509d79a3b75317bcdf9a197994815d8401d08571 (Version 63).

## The question

Which observables of the infinite lattice can be compared across different periodic volumes, and how is
an observable of `ℤ⁴` read on a torus of side `L` without any injectivity hypothesis?

## The statement

* `ZSite := ℤ × ℤ × ℤ × ℤ`, `ZLink := ZSite × Dir`, `Ω G := ZLink → G` (the configurations of the whole
  lattice, with the product measurable structure of `MeasurableSpace.pi`).
* `IsLocal f s C`: `f : Ω G → ℝ` is measurable, `0 ≤ C`, `|f| ≤ C`, and `f` depends only on the links of the
  finite set `s` (`DependsOnlyOnZ`). `InBoxZ d l`: every coordinate of the origin of `l` has absolute value
  `≤ d`; `exists_box`: every finite `s` fits in some box.
* `modFin L z = z mod L` as an element of `Fin L` (`modFin_val`, `modFin_add_nat`, `modFin_add_one`,
  `modFin_val_of_lt`); `qSite L`, `qLink L`: the canonical projection `ℤ⁴ → (ℤ/L)⁴` coordinate by coordinate;
  `qSite_add_e`: the projection intertwines the unit step `e i` with `shift`.
* `per L U := U ∘ qLink L`: the canonical periodization of a torus configuration to the whole lattice
  (`measurable_per`); `pull L f := f ∘ per L` (`measurable_pull`, `abs_pull_le`).
* `A μm L β χ f := gibbsExpectation μm β χ (pull L f)`: the finite-volume mean; `Aseq μm β χ f n := A μm (n+1) β χ f`.

## What is and is not claimed

Definitions and elementary identities only; no comparison, limit or bound is proved here. Nothing is assumed
about `β` or `χ`. The periodization is a projection: distinct links of `ℤ⁴` may read the same torus link,
and no injectivity is claimed or needed.

Hygiene: no `sorry`, no project axioms, no `native_decide`, no `set_option`, no linter silenced.
-/
import Mathlib
import LatticeGauge.SquareCorrelationLimit
import LatticeGauge.LogPartitionResponse
import LatticeGauge.WilsonExpectation

open MeasureTheory

namespace LatticeGauge
namespace LocalLimit

/-! ## A1 — the infinite lattice and its configurations -/

/-- A site of the infinite lattice `ℤ⁴`. -/
abbrev ZSite := ℤ × ℤ × ℤ × ℤ
/-- A link of the infinite lattice: a site and a positive direction. -/
abbrev ZLink := ZSite × Dir
/-- Configurations of the infinite lattice (product measurable structure). -/
abbrev Ω (G : Type*) := ZLink → G

/-- `f` depends only on the links of `s`. -/
def DependsOnlyOnZ {G : Type*} (f : Ω G → ℝ) (s : Finset ZLink) : Prop :=
  ∀ U V : Ω G, (∀ l ∈ s, U l = V l) → f U = f V

/-- A local observable: measurable, bounded by `C ≥ 0`, depending only on the finite set `s`. -/
structure IsLocal {G : Type*} [MeasurableSpace G] (f : Ω G → ℝ) (s : Finset ZLink) (C : ℝ) : Prop where
  measurable : Measurable f
  nonneg : 0 ≤ C
  bound : ∀ U, |f U| ≤ C
  depends : DependsOnlyOnZ f s

/-- Every coordinate of the origin of `l` has absolute value at most `d`. -/
def InBoxZ (d : ℕ) (l : ZLink) : Prop :=
  |l.1.1| ≤ d ∧ |l.1.2.1| ≤ d ∧ |l.1.2.2.1| ≤ d ∧ |l.1.2.2.2| ≤ d

/-- **A2 — every finite set of links fits in some box `[−d, d]⁴`** (induction on the finset). -/
theorem exists_box (s : Finset ZLink) : ∃ d : ℕ, ∀ l ∈ s, InBoxZ d l := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun l hl => absurd hl (Finset.not_mem_empty l)⟩
  | insert hnot ih =>
    rename_i l₀ s
    obtain ⟨d, hd⟩ := ih
    refine ⟨max d (max (max (Int.natAbs l₀.1.1) (Int.natAbs l₀.1.2.1))
      (max (Int.natAbs l₀.1.2.2.1) (Int.natAbs l₀.1.2.2.2))), fun l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl | hl
    · unfold InBoxZ
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Int.abs_eq_natAbs] <;> exact_mod_cast (by omega : _ ≤ _)
    · obtain ⟨h1, h2, h3, h4⟩ := hd l hl
      unfold InBoxZ
      have hdd : (d : ℤ) ≤ (max d (max (max (Int.natAbs l₀.1.1) (Int.natAbs l₀.1.2.1))
        (max (Int.natAbs l₀.1.2.2.1) (Int.natAbs l₀.1.2.2.2))) : ℕ) := by exact_mod_cast le_max_left _ _
      exact ⟨le_trans h1 hdd, le_trans h2 hdd, le_trans h3 hdd, le_trans h4 hdd⟩

/-! ## A3 — the canonical projection onto the torus of extent `L` -/

section Projection
variable {L : ℕ} [NeZero L]

/-- `z mod L`, as an element of `Fin L` (via the non-negative remainder). -/
def modFin (L : ℕ) [NeZero L] (z : ℤ) : Fin L :=
  ⟨(z % (L : ℤ)).toNat, by
    have hL : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    have h1 := Int.emod_nonneg z hL.ne'
    have h2 := Int.emod_lt_of_pos z hL
    omega⟩

theorem modFin_val (z : ℤ) : ((modFin L z).val : ℤ) = z % (L : ℤ) := by
  unfold modFin
  have hL : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  simp only
  exact Int.toNat_of_nonneg (Int.emod_nonneg z hL.ne')

/-- `modFin (z + a) = modFin z + a` for a natural `a` (cast into `Fin L`). -/
theorem modFin_add_nat (z : ℤ) (a : ℕ) : modFin L (z + a) = modFin L z + (a : Fin L) := by
  apply Fin.ext
  have h1 : (((modFin L (z + a)).val : ℕ) : ℤ) = (z + a) % (L : ℤ) := modFin_val _
  have h2 : (((modFin L z + (a : Fin L)).val : ℕ) : ℤ) = (z + a) % (L : ℤ) := by
    rw [Fin.val_add, Fin.val_natCast]
    push_cast
    rw [modFin_val]
    exact (Int.add_emod z a L).symm
  exact Nat.cast_injective (h1.trans h2.symm)

/-- `modFin (z + 1) = modFin z + 1`. -/
theorem modFin_add_one (z : ℤ) : modFin L (z + 1) = modFin L z + 1 := by
  have := modFin_add_nat (L := L) z 1
  simpa using this

/-- In `[0, L)` the projection reads the coordinate itself. -/
theorem modFin_val_of_lt {z : ℤ} (h0 : 0 ≤ z) (hL : z < L) : ((modFin L z).val : ℤ) = z := by
  rw [modFin_val]; exact Int.emod_eq_of_lt h0 hL

/-- The projected site. -/
def qSite (L : ℕ) [NeZero L] (z : ZSite) : Site L :=
  (modFin L z.1, modFin L z.2.1, modFin L z.2.2.1, modFin L z.2.2.2)

/-- The projected link (the direction is kept). -/
def qLink (L : ℕ) [NeZero L] (l : ZLink) : Link L := (qSite L l.1, l.2)

/-- **The canonical periodization** of a torus configuration to the whole lattice. -/
def per (L : ℕ) [NeZero L] {G : Type*} (U : Config L G) : Ω G := fun l => U (qLink L l)

/-- `f_L = f ∘ per_L`. -/
def pull (L : ℕ) [NeZero L] {G : Type*} (f : Ω G → ℝ) (U : Config L G) : ℝ := f (per L U)

theorem measurable_per {G : Type*} [MeasurableSpace G] : Measurable (per L (G := G)) :=
  measurable_pi_lambda _ (fun l => measurable_pi_apply (qLink L l))

theorem measurable_pull {G : Type*} [MeasurableSpace G] {f : Ω G → ℝ} (mf : Measurable f) :
    Measurable (pull L f) := mf.comp measurable_per

theorem abs_pull_le {G : Type*} {f : Ω G → ℝ} {C : ℝ} (hf : ∀ U, |f U| ≤ C) (U : Config L G) :
    |pull L f U| ≤ C := hf _

/-- The unit vectors of `ℤ⁴`, indexed by the direction. -/
def e (i : Dir) : ZSite :=
  match i with
  | ⟨0, _⟩ => (1, 0, 0, 0)
  | ⟨1, _⟩ => (0, 1, 0, 0)
  | ⟨2, _⟩ => (0, 0, 1, 0)
  | ⟨3, _⟩ => (0, 0, 0, 1)

/-- Projection and the unit shift commute: `q (z + e_i) = shift (q z) i`. -/
theorem qSite_add_e (z : ZSite) (i : Dir) : qSite L (z + e i) = shift (qSite L z) i := by
  fin_cases i <;> simp [qSite, e, shift, modFin_add_one]

end Projection

/-! ## A4 — the canonical mean `A_L(f)` -/

section Mean
variable {G : Type*} [Group G] [MeasurableSpace G]
variable (μm : Measure G) [SigmaFinite μm]

/-- `A_L(f) = ⟨f ∘ per_L⟩_L`. -/
noncomputable def A (L : ℕ) [NeZero L] (β : ℝ) (χ : G → ℝ) (f : Ω G → ℝ) : ℝ :=
  gibbsExpectation (N := L) μm β χ (pull L f)

/-- The sequence of all positive extents. -/
noncomputable def Aseq (β : ℝ) (χ : G → ℝ) (f : Ω G → ℝ) (n : ℕ) : ℝ := A μm (n + 1) β χ f

end Mean

end LocalLimit
end LatticeGauge

/-! One `#print axioms` per explicit declaration of this module (certification in the build log). -/
#print axioms LatticeGauge.LocalLimit.ZSite
#print axioms LatticeGauge.LocalLimit.ZLink
#print axioms LatticeGauge.LocalLimit.Ω
#print axioms LatticeGauge.LocalLimit.DependsOnlyOnZ
#print axioms LatticeGauge.LocalLimit.IsLocal
#print axioms LatticeGauge.LocalLimit.InBoxZ
#print axioms LatticeGauge.LocalLimit.exists_box
#print axioms LatticeGauge.LocalLimit.modFin
#print axioms LatticeGauge.LocalLimit.modFin_val
#print axioms LatticeGauge.LocalLimit.modFin_add_nat
#print axioms LatticeGauge.LocalLimit.modFin_add_one
#print axioms LatticeGauge.LocalLimit.modFin_val_of_lt
#print axioms LatticeGauge.LocalLimit.qSite
#print axioms LatticeGauge.LocalLimit.qLink
#print axioms LatticeGauge.LocalLimit.per
#print axioms LatticeGauge.LocalLimit.pull
#print axioms LatticeGauge.LocalLimit.measurable_per
#print axioms LatticeGauge.LocalLimit.measurable_pull
#print axioms LatticeGauge.LocalLimit.abs_pull_le
#print axioms LatticeGauge.LocalLimit.e
#print axioms LatticeGauge.LocalLimit.qSite_add_e
#print axioms LatticeGauge.LocalLimit.A
#print axioms LatticeGauge.LocalLimit.Aseq
