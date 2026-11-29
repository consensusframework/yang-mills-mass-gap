/-
# Stone 61 — The metric quotient of a reach component by the optimal cost, and the
# descent of the profile functional to it

Scientific architecture: GPT Astra / Can (tape 61-A, feasibility; tape 61-L,
construction). Construction: Claude Fable 5.1 (Claude Code), promoted from the
feasibility file `T61A_quotient_tests.lean` (gate 61-A), whose chain Q1–Q5
elaborated unchanged. Base: commit 3c91be1c44033638c9fd002ba6684ca5c736f10e
(Version 60). The route was proposed by the coordination on paper and was
compiled in Lean by the constructing instance only.

## The question

Stone 60 makes the Stone 59 optimal cost a PSEUDOmetric on each component
`ProfileComponent R r n aref` of profiles that reach one another: two members
are at distance zero exactly when their effective factors coincide on every
polymer, although their raw profiles may differ off `R`. Does the quotient by
zero distance carry the metric induced by the optimal cost, and does the
functional `x ↦ F_R(x)` descend to that quotient with the same two Lipschitz
constants?

## The statement

Objects of Stones 55–60 are kept; `R`, `r`, `n` and the reference `aref` are
fixed.

1. `ProfileClass R r n aref := SeparationQuotient (ProfileComponent R r n aref)`
   (Mathlib's quotient of a pseudometric space by inseparability), with
   `toClass : ProfileComponent R r n aref → ProfileClass R r n aref` the class map,
   surjective. Two classes coincide exactly when the EFFECTIVE factors of the
   representatives coincide on every polymer (`toClass_eq_iff`); raw profiles
   are not compared, and no cover of all polymers is assumed.
2. `instMetricSpace : MetricSpace (ProfileClass R r n aref)` is Mathlib's
   instance; it is a metric (zero distance IS equality), not only a
   pseudometric. The distance of two classes is EXACTLY the optimal cost of any
   representatives, `dist (toClass x) (toClass y) = optimalDist x y`, that is the
   Stone 59 `minCost` (`dist_toClass`, `dist_toClass_eq_minCost`); classes are
   distinct exactly when that cost is positive (`toClass_ne_iff`). Nothing is
   defined for pairs outside one component.
3. `classFunctional μm β χ f s : ProfileClass R r n aref → ℝ` is the descent of
   the Stone 60 `functional` to the quotient, well defined by the ALGEBRAIC
   identity of Stone 60 (`functional_eq_of_dist_eq_zero`, the Stone 56 identity
   for equal effective factors): no small-β regime, no separation, no
   measurability or majorant hypothesis enters the definition; only the type of
   `profileExpectation` is needed. It evaluates on representatives
   (`classFunctional_toClass`). A single value of the functional is NOT claimed
   to determine the class.
4. Under EXACTLY the analytic hypotheses of Stones 59–60 (`0 ≤ β ≤ 1/40000`, `χ`
   measurable with `|χ| ≤ 1`, `f` measurable with `|f| ≤ Cf`,
   `WalkBarrierSeparated s (r i) (n i)`; `0 ≤ Cf` derived), `classFunctional` is
   `LipschitzWith` on the quotient for the two Stone 59/60 constants,

     K₂ = Cf · [e^{6 D_s/113} + e^{4 D_s/113}],     K = (2 Cf) · e^{6 D_s/113},

   given as the `twoTermConst` and `compactConst` of Stone 60 (coercions exact);
   hence `UniformContinuous` and `Continuous` for that metric.
5. Both Stone 60 estimates on representatives are RECOVERED by applying the
   quotient bounds to the classes of the representatives
   (`recover_abs_functional_sub_functional_le(_two_terms)`), with the types of
   the Stone 60 theorems: compatibility checks that depend on Stone 60, not
   independent derivations and not numerical improvements.

## The route

Mathlib supplies the quotient (`SeparationQuotient`), the characterization of
equal classes by inseparability (`SeparationQuotient.mk_eq_mk`), the
equivalence of inseparability with zero distance in a pseudometric space
(`Metric.inseparable_iff`), the metric on the quotient
(`SeparationQuotient.instMetricSpace`, `SeparationQuotient.dist_mk`), the
descent of a function constant on inseparable pairs (`SeparationQuotient.lift`,
`lift_mk`) and the surjectivity of the class map. What is proved here for the
profiles: the characterization of the classes by the effective factors
(through the Stone 60 `optimalDist_eq_zero_iff`), the well-definedness of the
descent by the Stone 60 algebraic identity, the two bounds on the quotient (by
surjectivity, evaluation and `dist_toClass`, from the two Stone 60 bounds) and
the recoveries.

## Interfaces and boundaries

The geometric part (items 1–2) involves no measure, no `β`, no `χ`, no `f` and
no separation. The descent (item 3) uses only the type of `profileExpectation`
(the instances `MeasurableMul₂ G`, `MeasurableInv G`, `SigmaFinite μm` and
`IsProbabilityMeasure μm` are omitted there). The analytic hypotheses appear
only in items 4–5 and are those of Stones 59–60; none is added. Not required
anywhere: `m > 0`, a cover of all polymers, disjoint regions, `r i ⊆ R`, a
separation of `s` from `R`, a unit background, `DependsOnlyOn f s`, `δ i ≤ 1`
on the budgets compared, a unique minimizer, `Cf > 0`, a non-empty component,
a bound on the reference.

## Limits

A metric on the quotient of ONE component for a FIXED family and FIXED scales,
not a metric on raw profiles and not a comparison across components or of
pairs without reach. No completeness, compactness, equivalence with a product
topology or a uniform norm, infinite volume, linear-programming duality,
algorithm, differentiability, injectivity of the functional on classes,
monotonicity, new Gibbs measure, thermodynamic or continuum limit, mass gap or
bibliographic priority is claimed. The constants are those of Stones 59–60;
nothing is improved numerically.
-/

import Mathlib
import LatticeGauge.ActivityProfileDampingOptimalGeometry

open MeasureTheory
open scoped Classical BigOperators NNReal

namespace LatticeGauge
namespace ActivityProfileOptimalQuotient

open ActivityProfileOptimalCover ActivityProfileOptimalGeometry

variable {N : ℕ} [NeZero N] [Fintype (Site N)]
variable {R : Set (Link N)} {m : ℕ} {r : Fin m → Set (Link N)} {n : Fin m → ℕ} {aref : Polymer N → ℝ}

/-! ## Q1 — the quotient and its points -/

/-- The metric quotient of a reach component: members at optimal cost `0` are identified.
    (Mathlib's `SeparationQuotient` of the Stone 60 pseudometric space.) -/
abbrev ProfileClass (R : Set (Link N)) {m : ℕ} (r : Fin m → Set (Link N)) (n : Fin m → ℕ)
    (aref : Polymer N → ℝ) : Type _ :=
  SeparationQuotient (ProfileComponent R r n aref)

/-- The class of a member. -/
def toClass (x : ProfileComponent R r n aref) : ProfileClass R r n aref :=
  SeparationQuotient.mk x

theorem toClass_surjective :
    Function.Surjective (toClass : ProfileComponent R r n aref → ProfileClass R r n aref) :=
  SeparationQuotient.surjective_mk

/-- **Equal classes ⟺ equal effective factors on every polymer.** Raw profiles are not
    compared: two members differing off `R` have the same class. -/
theorem toClass_eq_iff (x y : ProfileComponent R r n aref) :
    toClass x = toClass y ↔ ∀ η, touchFactor R x.prof η = touchFactor R y.prof η := by
  unfold toClass
  rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, dist_eq_optimalDist,
    optimalDist_eq_zero_iff]

theorem toClass_eq_iff_dist_eq_zero (x y : ProfileComponent R r n aref) :
    toClass x = toClass y ↔ dist x y = 0 := by
  unfold toClass
  rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff]

theorem toClass_eq_of_touchFactor_eq {x y : ProfileComponent R r n aref}
    (h : ∀ η, touchFactor R x.prof η = touchFactor R y.prof η) : toClass x = toClass y :=
  (toClass_eq_iff x y).mpr h

/-! ## Q2 — the metric: `dist` of the classes is exactly `optimalDist` -/

/-- The Mathlib metric on the quotient (a genuine `MetricSpace`, not only a pseudometric). -/
noncomputable instance instMetricSpace : MetricSpace (ProfileClass R r n aref) :=
  SeparationQuotient.instMetricSpace

/-- **The distance of two classes is the optimal cost of any representatives.** -/
theorem dist_toClass (x y : ProfileComponent R r n aref) :
    dist (toClass x) (toClass y) = optimalDist x y :=
  SeparationQuotient.dist_mk x y

theorem dist_toClass_eq_minCost (x y : ProfileComponent R r n aref) :
    dist (toClass x) (toClass y)
      = minCost R r n x.nonneg x.le_one y.nonneg y.le_one (x.reaches y) :=
  dist_toClass x y

/-- On the quotient, zero distance IS equality (the metric axiom supplied by Mathlib). -/
theorem dist_eq_zero_iff_class (p q : ProfileClass R r n aref) : dist p q = 0 ↔ p = q :=
  dist_eq_zero

/-- Classes are distinct exactly when the optimal cost of the representatives is positive. -/
theorem toClass_ne_iff (x y : ProfileComponent R r n aref) :
    toClass x ≠ toClass y ↔ 0 < optimalDist x y := by
  rw [← dist_toClass, dist_pos]

/-! ## Q3 — descent of the functional (algebraic route; no regime, no separation) -/

variable {G : Type*} [Group G]
variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μm : Measure G) [SigmaFinite μm] [IsProbabilityMeasure μm]

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- The functional on the quotient, well defined because zero distance gives equal values
    (Stone 60 `functional_eq_of_dist_eq_zero`, the Stone 56 identity: no small-β hypothesis). -/
noncomputable def classFunctional (β : ℝ) (χ : G → ℝ) (f : Config N G → ℝ) (s : Set (Link N)) :
    ProfileClass R r n aref → ℝ :=
  SeparationQuotient.lift (functional μm β χ f s) fun x y h =>
    functional_eq_of_dist_eq_zero μm β χ f s x y (Metric.inseparable_iff.mp h)

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- **Evaluation on representatives.** -/
theorem classFunctional_toClass (β : ℝ) (χ : G → ℝ) (f : Config N G → ℝ) (s : Set (Link N))
    (x : ProfileComponent R r n aref) :
    classFunctional μm β χ f s (toClass x) = functional μm β χ f s x :=
  SeparationQuotient.lift_mk _ x

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
theorem classFunctional_toClass_eq_profileExpectation (β : ℝ) (χ : G → ℝ) (f : Config N G → ℝ)
    (s : Set (Link N)) (x : ProfileComponent R r n aref) :
    classFunctional μm β χ f s (toClass x) = profileExpectation μm β χ f s R x.prof :=
  classFunctional_toClass μm β χ f s x

omit [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μm] [IsProbabilityMeasure μm] in
/-- Independence of the representative, stated on the raw functional: members with equal effective
    factors have equal values (restated through the class). -/
theorem functional_eq_of_toClass_eq (β : ℝ) (χ : G → ℝ) (f : Config N G → ℝ) (s : Set (Link N))
    {x y : ProfileComponent R r n aref} (h : toClass x = toClass y) :
    functional μm β χ f s x = functional μm β χ f s y := by
  rw [← classFunctional_toClass μm β χ f s x, ← classFunctional_toClass μm β χ f s y, h]

/-! ## Q4 — the two Lipschitz constants on the quotient -/

/-- Two-term bound on classes. -/
theorem abs_classFunctional_sub_le_two_terms
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (hsmall : β ≤ (1 : ℝ) / 40000)
    {s : Set (Link N)} {f : Config N G → ℝ} (mf : Measurable f) {Cf : ℝ} (hCf : ∀ U, |f U| ≤ Cf)
    (hsep : ∀ i, WalkBarrierSeparated (N := N) s (r i) (n i))
    (p q : ProfileClass R r n aref) :
    |classFunctional μm β χ f s p - classFunctional μm β χ f s q|
      ≤ (twoTermConst hCf s : ℝ) * dist p q := by
  obtain ⟨x, rfl⟩ := toClass_surjective p
  obtain ⟨y, rfl⟩ := toClass_surjective q
  rw [classFunctional_toClass, classFunctional_toClass, dist_toClass, coe_twoTermConst]
  exact abs_functional_sub_functional_le_two_terms μm hβ mχ hχabs hsmall mf hCf hsep x y

/-- Compact bound on classes. -/
theorem abs_classFunctional_sub_le
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (hsmall : β ≤ (1 : ℝ) / 40000)
    {s : Set (Link N)} {f : Config N G → ℝ} (mf : Measurable f) {Cf : ℝ} (hCf : ∀ U, |f U| ≤ Cf)
    (hsep : ∀ i, WalkBarrierSeparated (N := N) s (r i) (n i))
    (p q : ProfileClass R r n aref) :
    |classFunctional μm β χ f s p - classFunctional μm β χ f s q|
      ≤ (compactConst hCf s : ℝ) * dist p q := by
  obtain ⟨x, rfl⟩ := toClass_surjective p
  obtain ⟨y, rfl⟩ := toClass_surjective q
  rw [classFunctional_toClass, classFunctional_toClass, dist_toClass, coe_compactConst]
  exact abs_functional_sub_functional_le μm hβ mχ hχabs hsmall mf hCf hsep x y

/-- **`LipschitzWith` on the quotient, two-term constant (the Stone 59/60 constant, unchanged).** -/
theorem lipschitzWith_classFunctional_two_terms
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (hsmall : β ≤ (1 : ℝ) / 40000)
    {s : Set (Link N)} {f : Config N G → ℝ} (mf : Measurable f) {Cf : ℝ} (hCf : ∀ U, |f U| ≤ Cf)
    (hsep : ∀ i, WalkBarrierSeparated (N := N) s (r i) (n i)) :
    LipschitzWith (twoTermConst hCf s)
      (classFunctional μm β χ f s : ProfileClass R r n aref → ℝ) := by
  refine LipschitzWith.of_dist_le_mul (fun p q => ?_)
  rw [Real.dist_eq]
  exact abs_classFunctional_sub_le_two_terms μm hβ mχ hχabs hsmall mf hCf hsep p q

/-- **`LipschitzWith` on the quotient, compact constant.** -/
theorem lipschitzWith_classFunctional
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (hsmall : β ≤ (1 : ℝ) / 40000)
    {s : Set (Link N)} {f : Config N G → ℝ} (mf : Measurable f) {Cf : ℝ} (hCf : ∀ U, |f U| ≤ Cf)
    (hsep : ∀ i, WalkBarrierSeparated (N := N) s (r i) (n i)) :
    LipschitzWith (compactConst hCf s)
      (classFunctional μm β χ f s : ProfileClass R r n aref → ℝ) := by
  refine LipschitzWith.of_dist_le_mul (fun p q => ?_)
  rw [Real.dist_eq]
  exact abs_classFunctional_sub_le μm hβ mχ hχabs hsmall mf hCf hsep p q

theorem uniformContinuous_classFunctional
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (hsmall : β ≤ (1 : ℝ) / 40000)
    {s : Set (Link N)} {f : Config N G → ℝ} (mf : Measurable f) {Cf : ℝ} (hCf : ∀ U, |f U| ≤ Cf)
    (hsep : ∀ i, WalkBarrierSeparated (N := N) s (r i) (n i)) :
    UniformContinuous (classFunctional μm β χ f s : ProfileClass R r n aref → ℝ) :=
  (lipschitzWith_classFunctional μm hβ mχ hχabs hsmall mf hCf hsep).uniformContinuous

theorem continuous_classFunctional
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (hsmall : β ≤ (1 : ℝ) / 40000)
    {s : Set (Link N)} {f : Config N G → ℝ} (mf : Measurable f) {Cf : ℝ} (hCf : ∀ U, |f U| ≤ Cf)
    (hsep : ∀ i, WalkBarrierSeparated (N := N) s (r i) (n i)) :
    Continuous (classFunctional μm β χ f s : ProfileClass R r n aref → ℝ) :=
  (lipschitzWith_classFunctional μm hβ mχ hχabs hsmall mf hCf hsep).continuous

/-! ## Q5 — recovery of the Stone 60 estimates on representatives -/

/-- The Stone 60 compact bound recovered from the class bound (compatibility; Stone 60 is the
    input, this is not an independent derivation). -/
theorem recover_abs_functional_sub_functional_le
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (hsmall : β ≤ (1 : ℝ) / 40000)
    {s : Set (Link N)} {f : Config N G → ℝ} (mf : Measurable f) {Cf : ℝ} (hCf : ∀ U, |f U| ≤ Cf)
    (hsep : ∀ i, WalkBarrierSeparated (N := N) s (r i) (n i))
    (x y : ProfileComponent R r n aref) :
    |functional μm β χ f s x - functional μm β χ f s y|
      ≤ (2 * Cf) * Real.exp (6 * ((supportLinkFinset (N := N) s).card : ℝ) / 113) * dist x y := by
  have h := abs_classFunctional_sub_le μm hβ mχ hχabs hsmall mf hCf hsep (toClass x) (toClass y)
  rwa [classFunctional_toClass, classFunctional_toClass, dist_toClass, coe_compactConst,
    ← dist_eq_optimalDist] at h

theorem recover_abs_functional_sub_functional_le_two_terms
    {β : ℝ} (hβ : 0 ≤ β) {χ : G → ℝ} (mχ : Measurable χ)
    (hχabs : ∀ g : G, |χ g| ≤ 1) (hsmall : β ≤ (1 : ℝ) / 40000)
    {s : Set (Link N)} {f : Config N G → ℝ} (mf : Measurable f) {Cf : ℝ} (hCf : ∀ U, |f U| ≤ Cf)
    (hsep : ∀ i, WalkBarrierSeparated (N := N) s (r i) (n i))
    (x y : ProfileComponent R r n aref) :
    |functional μm β χ f s x - functional μm β χ f s y|
      ≤ Cf * (Real.exp (6 * ((supportLinkFinset (N := N) s).card : ℝ) / 113)
          + Real.exp (4 * ((supportLinkFinset (N := N) s).card : ℝ) / 113)) * dist x y := by
  have h := abs_classFunctional_sub_le_two_terms μm hβ mχ hχabs hsmall mf hCf hsep (toClass x)
    (toClass y)
  rwa [classFunctional_toClass, classFunctional_toClass, dist_toClass, coe_twoTermConst,
    ← dist_eq_optimalDist] at h

end ActivityProfileOptimalQuotient

/-! ## 61-L.6 — certificates (one per declaration of this module; `ProfileClass` is an `abbrev` without a command of its own) -/
#print axioms ActivityProfileOptimalQuotient.toClass
#print axioms ActivityProfileOptimalQuotient.toClass_surjective
#print axioms ActivityProfileOptimalQuotient.toClass_eq_iff
#print axioms ActivityProfileOptimalQuotient.toClass_eq_iff_dist_eq_zero
#print axioms ActivityProfileOptimalQuotient.toClass_eq_of_touchFactor_eq
#print axioms ActivityProfileOptimalQuotient.instMetricSpace
#print axioms ActivityProfileOptimalQuotient.dist_toClass
#print axioms ActivityProfileOptimalQuotient.dist_toClass_eq_minCost
#print axioms ActivityProfileOptimalQuotient.dist_eq_zero_iff_class
#print axioms ActivityProfileOptimalQuotient.toClass_ne_iff
#print axioms ActivityProfileOptimalQuotient.classFunctional
#print axioms ActivityProfileOptimalQuotient.classFunctional_toClass
#print axioms ActivityProfileOptimalQuotient.classFunctional_toClass_eq_profileExpectation
#print axioms ActivityProfileOptimalQuotient.functional_eq_of_toClass_eq
#print axioms ActivityProfileOptimalQuotient.abs_classFunctional_sub_le_two_terms
#print axioms ActivityProfileOptimalQuotient.abs_classFunctional_sub_le
#print axioms ActivityProfileOptimalQuotient.lipschitzWith_classFunctional_two_terms
#print axioms ActivityProfileOptimalQuotient.lipschitzWith_classFunctional
#print axioms ActivityProfileOptimalQuotient.uniformContinuous_classFunctional
#print axioms ActivityProfileOptimalQuotient.continuous_classFunctional
#print axioms ActivityProfileOptimalQuotient.recover_abs_functional_sub_functional_le
#print axioms ActivityProfileOptimalQuotient.recover_abs_functional_sub_functional_le_two_terms

end LatticeGauge
