# Stone 69 — Time translations and contraction of the reflected form

## 0. For the non-specialist

Stone 68 pairs a reading of one half of the lattice with the reflection of another. This pairing can assign zero squared length to a reading that is sometimes nonzero. Can two readings that it treats as equivalent become distinguishable after shifting both one time layer away from the reflecting plane?

No. Apply the contraction bound to their difference. If the initial squared length is zero, the shifted difference still has squared length zero. This lets us work with equivalence classes. The constant part of a reading survives every shift; the part left after subtracting the mean shrinks at a uniform geometric rate. Here a step translates a function on configurations. It does not simulate a random update.

## 1. Setting

In the notation of LatticeGauge.LocalLimit.Ext.W66.S69, let Q(f)=B(f,f), where B(f,g)=Eμ[f · Θg] is the reflected form of Stone 68. T_n denotes Tn n on readings and, when applied to a class, TnQ n. Write Qq(x)=Bq(x,x) for the induced diagonal. The indices m,n are natural numbers; the letter m also denotes the mean when explicitly indicated.

The measure-theoretic setting uses a group with a measurable space, measurable multiplication and inversion, a σ-finite probability reference measure μm, Regime β χ and HasLocalLaw μm β χ μ. In particular 0 ≤ β ≤ 1/40000. The reflected estimates and quotient results additionally require inversion invariance of μm, a class function χ and χ(g⁻¹)=χ(g). The regime alone does not supply these three symmetries. The transport identity below does not require them. For the local estimates take Pos s and IsLocal f s C: a bounded, measurable, real reading depending only on a finite set s in the closed positive half, with C ≥ 0. Pos refers to the support. V collects such readings, allowing the support and bound to vary. The separation and scalar lemmas have separate hypotheses.

Put q = 18(1−exp(−12β)). The upper bounds q ≤ 27/5000 and q² ≤ 729/25000000 are uniform, with no assertion of optimality. The factor on the diagonal is (q²)ⁿ, and taking square roots gives qⁿ on the corresponding length.

## 2. Sixteen selected results

The links refer to source files. The full names follow the common namespace above. The selection is a guide to existing declarations; the integrated commit still contains 109 new inspections.

83. **Transport of translations across the reflected form.** [`B_Tn_Tn`](../../Phase3/LatticeGauge/WilsonReflectedTranslate.lean) — B(T_m f,T_n g)=B(f,T_{m+n} g) for measurable f,g. This transport uses the local laws and regime; no positivity or integrability assumption on the two factors is added to this identity for totalized integrals.

84. **Separation from the time reflection.** [`sep_shift`](../../Phase3/LatticeGauge/WilsonReflectedLayers.lean) — For a finite positive-half support s, the reflection of shift n s misses inside (2n) (shift n s). Pure geometry; inside 0 is empty. No claim of a minimal support.

85. **The layer bound before removing the prefactor.** [`Q_Tn_le`](../../Phase3/LatticeGauge/WilsonReflectedLayers.lean) — For a centred positive-half local reading with bound C on s, 0 ≤ Q(T_n f) ≤ 2 C² card(s) (q²)ⁿ. Here and below q = S67.q β.

86. **A scalar lemma for nonnegative log-convex sequences.** [`geom_all`](../../Phase3/LatticeGauge/WilsonReflectedScalar.lean) — If a is nonnegative, a(n+1)² ≤ a(n)a(n+2), d ≥ 0 and a(n) ≤ M dⁿ for all n, then a(n) ≤ dⁿ a(0) for all n. No separate hypothesis M ≥ 0. This lemma is independent of the lattice.

87. **Log-convexity of the reflected diagonal.** [`Q_logconvex`](../../Phase3/LatticeGauge/WilsonReflectedContraction.lean) — For positive-half local f, a(n)=Q(T_n f) satisfies a(n+1)² ≤ a(n)a(n+2), without centring.

88. **Centred contraction without a support prefactor.** [`Q_Tn_le_pow`](../../Phase3/LatticeGauge/WilsonReflectedContraction.lean) — For centred positive-half local f, Q(T_n f) ≤ (q²)ⁿ Q(f). Q_Tn_one_le gives the one-step version.

89. **Contraction about the mean.** [`Q_Tn_le_general`](../../Phase3/LatticeGauge/WilsonReflectedContraction.lean) — For positive-half local f with mean m, Q(T_n f) ≤ m² + (q²)ⁿ (Q(f)−m²). Q_Tn_le_Q gives the further bound Q(f).

90. **The null space is the radical.** [`mem_Nul_iff_forall`](../../Phase3/LatticeGauge/WilsonReflectedQuotient.lean) — For f in V, f belongs to Nul iff Bv(f,g)=0 for every g in V. This is not pointwise equality or almost-sure equality.

91. **Definiteness on the algebraic quotient.** [`Bq_self_eq_zero_iff`](../../Phase3/LatticeGauge/WilsonReflectedQuotient.lean) — For x in Hq=V/Nul, Bq(x,x)=0 iff x=0. Cite Bq_self_nonneg and Bq_symm separately for nonnegativity and symmetry.

92. **Composition of the induced linear maps.** [`TnQ_comp`](../../Phase3/LatticeGauge/WilsonReflectedQuotient.lean) — T_m composed with T_n equals T_{m+n} on Hq. TnQ_zero supplies the identity at zero.

93. **Symmetry of the translations.** [`Bq_TnQ_left`](../../Phase3/LatticeGauge/WilsonReflectedQuotient.lean) — Bq(T_n x,y)=Bq(x,T_n y) on Hq. Algebraic symmetry only.

94. **Orthogonality of the projection onto constants.** [`Bq_sub_P_P`](../../Phase3/LatticeGauge/WilsonReflectedProjection.lean) — Bq(x−Px,Py)=0 with Px=mq(x)Ω₀. P_P, P_TnQ and TnQ_P give idempotence and commutation. Bq_self_eq_sq_add gives the diagonal decomposition.

95. **Decay of the centred class.** [`Bq_TnQ_sub_P_le`](../../Phase3/LatticeGauge/WilsonReflectedProjection.lean) — Qq(T_n x−Px) ≤ (q²)ⁿ Qq(x−Px), where Qq(x)=Bq(x,x). This concerns the squared length.

96. **Fixed classes of any positive power.** [`eq_P_of_fixed`](../../Phase3/LatticeGauge/WilsonReflectedProjection.lean) — For k ≥ 1, T_k x=x implies x=Px. The converse follows separately from TnQ_P.

97. **Exclusion of the eigenvalue minus one.** [`eq_zero_of_TnQ_eq_neg`](../../Phase3/LatticeGauge/WilsonReflectedProjection.lean) — T_1 x=−x implies x=0. This does not exclude every negative eigenvalue.

98. **Nonnegative two-step diagonal.** [`Bq_TnQ_two_self_nonneg`](../../Phase3/LatticeGauge/WilsonReflectedProjection.lean) — 0 ≤ Bq(T_2 x,x). By symmetry and composition the diagonal equals Bq(T_1 x,T_1 x). No assertion of one-step positivity.

## 3. Why the support factor disappears

Moving each side n layers away from the plane yields a separation estimate at depth 2n. Transport across the pairing gives Q(T_n f)=B(f,T_{2n} f). For a centred reading, the bound from Stone 67 and the reflected estimate from Stone 68 therefore give a geometric envelope with prefactor 2 C² card(s). At n=0 the separation statement uses inside 0 = ∅.

For a(n)=Q(T_n f), the mixed pairing of T_n f and T_{n+2} f is a(n+1). Reflected Cauchy–Schwarz gives log-convexity. A nonnegative log-convex sequence under a global geometric envelope cannot start with a growth ratio above that envelope's rate: positive ratios would remain at least as large and eventually violate the bound. The scalar proof also handles zeros. This replaces the prefactor by a(0). Subtracting the mean then gives the general result.

## 4. Quotient and scope

The radical is stable under translation, so the linear maps on Hq do not depend on the representative. The induced form is symmetric and positive definite. The mean descends and the class Ω₀ of 1 spans the range of P. The centred estimate implies that the only classes fixed by a positive power are constant classes. For β=0 the estimate forces every positive step to equal P. These assertions concern classes, not pointwise equalities of representatives.

Nothing here identifies the topology inferred for the quotient with a topology from Bq. The algebraic construction does not supply a Hilbert completion, a positive single step, a transfer matrix, a spectral theorem, a mass gap or a continuum limit. HasLatticeMassGap retains its previous status. Neither the external recurrence exercise nor the abstract saturation examples extend the project theorems.

## 5. Source and checks

The six additions WilsonReflectedTranslate, Layers, Scalar, Contraction, Quotient and Projection (common prefix WilsonReflected) contribute 34, 5, 3, 7, 38 and 22 in-file inspections respectively. The scalar lemma is independent of the lattice hypotheses.

See [the audit record](../audits/stone69/README.md) and [the scientific integration](../audits/stone69/publication/INTEGRATION.md). At the integration of PR #76 on 29 December 2026, the base was Version 68 and the new results were on main at commit 802d9aede8f9fc949361a7425a2c1113b864c637. The integration did not issue a Version 69 release or deposit.

## 6. Consolidation, release and continuity

The documentary consolidation of Stone 69 was merged by [PR #77](https://github.com/consensusframework/yang-mills-mass-gap/pull/77) at commit 2ccd59611181f53f1a27ad293cd64b6acaf8ed0e (CI runs 582 on the provisional merge and 583 on main), and the editorial correction of the release preparation by [PR #78](https://github.com/consensusframework/yang-mills-mass-gap/pull/78) at commit 121378ea4a976be432efdc514d3e304ac1da7203 (runs 584 and 585). The tag `zenodo-v69` points to that commit. The GitHub Release [Version 69 — Time Translations and Contraction of the Reflected Form](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v69) was published by the coordinator on 29 December 2026 at 22:39:18 UTC with four assets: the source snapshot, the release notes, the file manifest and the SHA-256 checksums. The Release body and the release notes cite the Zenodo DOI 10.5281/zenodo.25765196, which was reserved at packaging; this page does not assert its publication on Zenodo, which the documenting sessions did not consult. Stone 69 is part of Version 69.

Stone 70 continues this construction from that commit. [PR #79](https://github.com/consensusframework/yang-mills-mass-gap/pull/79) integrated the Hilbert completion of Hq, the self-adjoint step and the plane diagonal test at commit 00dd98073b271558cb459e657e1e30e74ee32d2e (runs 586 and 587), and [PR #80](https://github.com/consensusframework/yang-mills-mass-gap/pull/80) clarified eight comment lines of WilsonReflectedPlane.lean at commit 74b4ae426747623fbc5ca524262b4e6f90d35b57 (runs 588 and 589), with no change to any declaration. See [Stone 70](../stone70/RESULTS.md).
