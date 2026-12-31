# Stone 70 · Time evolution on the reflected Hilbert space

## What can two observations determine?

Take a vector u and apply the same self-adjoint operator twice. Pair the final vector with the initial one. The answer is exactly the squared length of the intermediate vector. This is result 101 below. The argument needs symmetry and the inner product. It does not reconstruct the full intermediate state.

## Construction and scope

[Stone 69](../stone69/RESULTS.md) supplied the quotient Hq and the reflected form Bq. Stone 70 endows a separate carrier with the metric from that form and completes it. The map ι embeds the quotient. The map J sends an observable to the image of its class, so two different observables can have the same image.

For results 99–112, use the measurable group with measurable multiplication and inversion, the inversion-invariant reference probability, the small-parameter regime, the local law for μ, and both character conditions (class function and invariance under inversion) in the linked declarations. Here q = 18(1 − exp(−12β)), with 0 ≤ q ≤ 27/5000. The projection PH fixes the line spanned by the unit vector ω. Both T PH and PH T equal PH. The last two statements specialize to the indicated sign law. Short names below are relative to `LatticeGauge.LocalLimit.Ext.W66.S70`.

The following sixteen entries select existing theorems from the 112 declarations added in [PR #79](https://github.com/consensusframework/yang-mills-mass-gap/pull/79). See the [audit record](../audits/stone70/README.md) for the independent tests and their scope.

### 99. Completion of the quotient

The image of ι from Hq is dense in the real Hilbert space H. Its injectivity and reflected distance formula are separate lemmas. No comparison with a pre-existing quotient topology is required.

[`denseRange_ι`](../../Phase3/LatticeGauge/WilsonReflectedHilbert.lean#L130)

### 100. Self-adjoint time step

The continuous linear extension T of one time step is self-adjoint on H. Its contractivity and uniqueness follow from separate theorems. Self-adjointness alone does not assert positivity.

[`isSelfAdjoint_T`](../../Phase3/LatticeGauge/WilsonReflectedHilbert.lean#L237)

### 101. The intermediate norm

For every u in H, ⟪T²u,u⟫ = ‖Tu‖². This determines the length after one step from the two-step pairing. It does not reconstruct the intermediate vector.

[`inner_T_sq_self`](../../Phase3/LatticeGauge/WilsonReflectedHilbert.lean#L241)

### 102. Projection onto the constants

PH is self-adjoint. Its formula PH u = ⟪ω,u⟫ω and the unit norm of ω identify the orthogonal projection onto the line of constants.

[`isSelfAdjoint_PH`](../../Phase3/LatticeGauge/WilsonReflectedHilbert.lean#L308)

### 103. Decay away from the constants

For n ≥ 0 and u in H, ‖Tⁿu − PH u‖ ≤ qⁿ ‖u − PH u‖.

[`norm_pow_T_sub_PH_le`](../../Phase3/LatticeGauge/WilsonReflectedHilbert.lean#L370)

### 104. Operator norm bound

For n ≥ 0, ‖Tⁿ − PH‖ ≤ qⁿ. The rate q is an upper bound. No optimality is claimed.

[`opNorm_pow_T_sub_PH_le`](../../Phase3/LatticeGauge/WilsonReflectedHilbert.lean#L379)

### 105. Operator norm convergence

The powers of T converge to PH in operator norm since 0 ≤ q < 1 in the stated regime.

[`tendsto_pow_T`](../../Phase3/LatticeGauge/WilsonReflectedHilbert.lean#L387)

### 106. Approximate fixed points

For every natural k, (1 − qᵏ) ‖u − PH u‖ ≤ ‖Tᵏu − u‖. At k = 0 the left side is zero.

[`norm_sub_PH_le_norm_pow_T_sub`](../../Phase3/LatticeGauge/WilsonReflectedHilbert.lean#L407)

### 107. Fixed points of positive powers

For k ≥ 1, Tᵏu = u if and only if u = PH u.

[`pow_T_eq_self_iff`](../../Phase3/LatticeGauge/WilsonReflectedHilbert.lean#L417)

### 108. Plane prediction error

For f local on a finite positive-half support s with bound C and natural depth r, the distance from Jf to the image of its plane predictor is at most 2 C |s| qʳ.

[`norm_J_sub_hrV_le`](../../Phase3/LatticeGauge/WilsonReflectedPlane.lean#L57)

### 109. Density of plane images

The set of images Jg of bounded local plane observables is dense in H. Density holds for the set itself.

[`dense_planeSet`](../../Phase3/LatticeGauge/WilsonReflectedPlane.lean#L94)

### 110. Plane norm formula

For g local on a plane support, ‖Jg‖² = ∫ g² dμ. This identity does not extend to all local observables in general.

[`norm_J_sq_plane`](../../Phase3/LatticeGauge/WilsonReflectedPlane.lean#L102)

### 111. Diagonal test

T = PH if and only if every local plane observable g satisfies ⟪T(Jg),Jg⟫ = (∫ g dμ)².

[`T_eq_PH_iff`](../../Phase3/LatticeGauge/WilsonReflectedPlane.lean#L149)

### 112. No delayed collision

For k ≥ 1 and x,y in H, Tᵏx = Tᵏy if and only if Tx = Ty. The reverse implication at exponent zero would require injectivity of T.

[`pow_T_eq_iff'`](../../Phase3/LatticeGauge/WilsonReflectedPlane.lean#L197)

### 113. Adjacent sign observables

In the sign model with the stated local law and 0 ≤ β ≤ 1/40000, ⟪(T − PH)JX,JX⟫ equals E[XY] − E[X]E[Y] for the specified consecutive plaquettes.

[`Frontier.detector_X`](../../Phase3/LatticeGauge/WilsonSignCovarianceBridge.lean#L63)

### 114. Conditional survival

For the same sign law and parameter range, if this covariance is nonzero for the given measure, Tᵏ(JX) differs from PH(JX) for every k ≥ 1. Existence of such a measure at positive β is open here.

[`Frontier.pow_T_J_X_ne_PH_of_cov_ne_zero`](../../Phase3/LatticeGauge/WilsonSignCovarianceBridge.lean#L97)

## Two different failures of injectivity

In the sign model at β = 0, Stone 68 gives ∫ F² dμ₀ = 2 but B μ₀ F F = 0. The observable F is nonzero while JF = 0. This explains why only ι is called an embedding here.

For the time step, take x = JX. Then ‖x‖ = 1 and PH x = 0. At β = 0 we have q = 0 and T = PH, so Tx = T0 although x ≠ 0. This refutes the extension of result 112 to exponent zero. It gives no corresponding claim at positive β.

## Limits

The candidate proves zero covariance at β = 0. The positive-β witness in result 114 is a hypothesis. No one-step positivity, exact optimal rate, spectral calculation, physical mass gap or continuum limit is claimed. External review arguments are recorded separately.
