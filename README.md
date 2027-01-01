# Finite-Volume Lattice Gauge Theory in Lean 4 — A Formalization Program Around the Yang–Mills Mass Gap

We are building and publishing, step by step, a formal, verifiable research
program directed at the Yang–Mills existence and mass-gap problem. Our
results concern finite-volume lattice gauge theory. The analytic decay
bounds use the small-β regime (strong coupling in the Wilson convention).
Stones 53 to 58 establish Lipschitz stability, in the damping parameter, of the
normalized polymer functional under continuous remote polymer-activity
damping, with the constant refined in Stone 54, the scalar damping parameter
replaced in Stone 55 by a profile of factors, one per polymer, with the same
constant, in Stone 56 the separation localized on the region where the
profile changes, with a common damping background preserved elsewhere, and,
in Stone 57, that localized estimate composed over a finite family of change
regions, each with its own separation and intensity, the single cost
replaced by the sum of the individual costs, in Stone 58, the cover
hypothesis of that composition widened so that the regions a polymer touches
may share the cost of its change, with the same constant, rate and regime,
and, in Stone 59, the cost of that additive cover minimized over the
admissible budgets of a fixed family of regions, the minimum shown to be
attained and the estimate stated with that optimal cost, and, in Stone 60,
that optimal cost read as a pseudometric on each component of profiles that
reach one another, the functional being Lipschitz for it with the two
Stone 59 constants, and, in Stone 61, that pseudometric quotiented to
Mathlib's metric on the classes of one component, the distance of two
classes being the optimal cost of any representatives and the functional
descending to the classes with the same two constants.

Stone 62 examines the published lattice mass-gap predicate. On the torus,
translation returns to the starting point after one period. The predicate
holds exactly when `m > 0` and every correlation it quantifies over vanishes.
In a two-sign model at `β = 0` with `N ≥ 2`, one of the observables has
variance one. This rules out the predicate in that model for every `m`;
the physical mass-gap problem remains open.

Separately, for an elementary square and its copy shifted by `k` steps,
Stone 62 bounds the absolute connected correlation by
`3 · exp(48/113) · exp(−(k − 1)/2)` under the hypotheses of Result 16,
including `0 ≤ β ≤ 1/40000`, `1 ≤ k` and `2k ≤ N`. The prefactor is
independent of the lattice size, and the bound includes the half-turn.

Stone 63 asks what happens to this correlation as the torus grows.
Under the analytic assumptions of Result 17, compare two side lengths
`M ≤ N`. For `k ≥ 1` and `2R + k + 2 ≤ M`, the correlations differ by at
most `K · exp(−(R + 1)/2)`, with `K = 4·exp(64/113) + 8·exp(32/113)`.
Once `4R + 3 ≤ M`, the estimate holds for every `1 ≤ k ≤ ⌊M/2⌋` at once.
For each fixed `k ≥ 1` the correlations converge along **all** positive
side lengths to a real number `c∞(k)`. The same estimate controls the
finite-volume error on that half-turn range. The limit inherits the
Stone 62 decay bound.

Stone 64 makes the observable general. Take any bounded measurable
function of the link configurations of `ℤ⁴` that reads a finite set `s` of
links, with bound `C`, the links in a box of radius `d`, and evaluate it on
the periodic extension of each torus configuration. Under the analytic
assumptions of Result 22, for `2(R + d) + 2 ≤ M ≤ N` the two finite-volume
means differ by at most `4·C·exp(8|s|/113)·exp(−(R + 1)/2)`. The whole
sequence of means converges to a real number `ω(f)` with the same error at
finite volume, and one threshold serves every observable once the model,
the accuracy, the box radius, a bound on `|s|` and a bound on `C` are fixed.
On that domain `ω` is linear, positive, normalized and invariant under every
translation of `ℤ⁴`; the covariance of two squares recovers the Stone 63
limit `c∞(k)` for `k ≥ 1`; for measurable local events, the limit of the
indicator means is finitely additive and countably additive for disjoint
sequences on one common finite support.

Stone 65 turns those limit values into one probability measure on the
configurations of the whole lattice. Each finite set of links receives, from
the Stone 64 limits, a joint law for the events it can decide; these laws are
compatible under restriction; and, in the same regime, for a standard Borel
group (or for any group with an explicit measurable code by binary sequences)
there is exactly one probability measure on the product σ-algebra of
`Ω G = ZLink → G` that gives every local event its Stone 64 value. That
measure is invariant under every translation of `ℤ⁴`, countably additive on
disjoint local events whose windows vary, and integrates every bounded
measurable local observable to `ω(f)`; the covariance of the two squares
under it is the Stone 63 limit `c∞(k)`. Uniqueness is uniqueness of the
extension of all the finite-window laws, not uniqueness among Gibbs states.

Stone 66 asks what those laws say when a finite set of links is redrawn with
everything else fixed. Two perpendicular links starting at the same site each
touch six plaquettes, but the block of the two has **eleven** faces: one is
shared and is counted once. Redrawing a finite block means drawing it jointly
from the base law weighted by the normalized Wilson weight of its faces. Stone
66 proves, on a torus, that the increment of the action under such an update
is the increment of the block energy, passes the identity to the infinite
lattice through the Stone 65 laws, and obtains: every measure with those
laws is invariant under the joint replacement of any finite injective block;
the replacement kernel satisfies the integral Dobrushin–Lanford–Ruelle (DLR)
identity for the exterior σ-algebra of the block; nested blocks are
consistent; and in the two-sign model at positive coupling the law of one
link depends on its eighteen neighbours taken together, an omitted incident
face being detected by the measure itself, while at `β = 0` nothing is
detected. The lattice spacing is fixed; Stone 66 itself claims nothing about
uniqueness among Gibbs measures.

Stone 67 asks how far a change of the exterior can be felt when a finite
block is redrawn. Three links `i`, `j`, `k` with `i ~ j ~ k` through shared
plaquettes and `k` outside the star of `i`: redrawing `i` alone, a change at
`k` is invisible; redrawing `i` and `j` together, it is detected at `i` — in
the two-sign model strictly, for every positive `β` in the regime, and with a
gap bounded by `q²`, `q = 18 (1 − e^{−12β}) ≤ 27/5000`. In general, the
single-link law splits as a boundary-blind share `e^{−12β}` of the base
replacement plus a remainder of size at most `1 − e^{−12β}`; two functionals
that follow the same replacement rule on a region containing `r` layers of
links around the support of a local test differ on it by at most `C |s| q^r`;
applied to the block kernels of two finite blocks under two arbitrary
exteriors this gives the same bound with no agreement of the exteriors and
no volume factor. Letting `r` grow, any two probabilities that satisfy the
DLR identities of the Wilson specification coincide — without assuming the
local laws of either — so for `0 ≤ β ≤ 1/40000` there is at most one DLR
probability, and exactly one for a standard Borel group or an explicit code
(the Stone 65 measure). For that measure the covariance of two local
observables with supports separated by `r` layers is at most `2 C D |s|
q^r`. The lattice spacing is fixed; nothing is claimed about two different
specifications, about `β` outside the regime, about limits of finite-volume
measures with boundary conditions (none is defined), or about a spectral
gap.

Stone 68 puts a mirror on the lattice along the plane of sites `t = 0`:
spatial links are read at the reflected place and temporal links are read
backwards. For bounded local observables `f`, `g` of the closed positive half
(height `≥ 0`, the plane included), the reflected form `B(f, g) = E[f · Θg]`
is, under the Version 65 local laws in the regime `0 ≤ β ≤ 1/40000` and three
explicit symmetries (the single-link law invariant under inversion, the
character a class function invariant under inversion), symmetric and positive
semidefinite; the kernel of a finite block transports across the mirror
exactly; the infimum of quadratic risk over bounded local plane predictors of `f` is
`E[f²] − B(f, f)`, so the gain over predicting the mean is the reflected
covariance `B(f, f) − E[f]²`, and the constructed plane predictors approach the infimum
with excess at most `(2 C |s| q^r)²`; `B(f, f) = 0` exactly when `f` is
orthogonal to every plane observable, and `0 ≤ Cov(f, Θf) ≤ 2 C² |s| q^r`
under layer separation. In the two-sign model at `β = 0` the observable
`F = (1 + X) Y` has `E[F²] = 2` and `B(F, F) = 0`, while its shifted modulus
`H = |F| − 1 = X` is a plane variable with `B(H, H) = 1`: the reflected second moment of `F` alone
misses dependence revealed by its modulus. The reflection is a geometric operation on
sites and links; it is not an evolution in time, and nothing here is a
transfer matrix, a spectral gap or a continuum limit.

Stone 69 lets the mirror of Stone 68 act on observables translated by whole
time layers. For a bounded local observable `f` of the closed positive half,
`T_n f` reads the configuration `n` layers further from the plane and `Q(f) =
B(f, f)` is the reflected diagonal. In the regime `0 ≤ β ≤ 1/40000`, under the
Version 65 local laws and the three symmetries of Stone 68, the translations
transport across the form, `B(T_m f, T_n g) = B(f, T_{m+n} g)`; the sequence
`Q(T_n f)` is log-convex; and for a centred `f` it contracts with no support
or size prefactor, `Q(T_n f) ≤ (q²)ⁿ Q(f)` with `q = 18 (1 − e^{−12β})`, and
about the mean `Q(T_n f) ≤ E[f]² + (q²)ⁿ (Q(f) − E[f]²)`. The null space of
`Q` on those observables is the radical of the form; on the algebraic quotient
by it the induced form is positive definite, the translations descend to a
symmetric semigroup of linear maps, the projection onto the constant classes
commutes with them, the centred part of a class decays on the diagonal at the
rate `(q²)ⁿ`, the only classes fixed by a positive power of the step are the
constant classes, `−1` is not an eigenvalue of the step, and the two-step
diagonal `Bq(T_2 x, x)` is nonnegative. The contraction bounds the diagonal of
the form, the square of the induced length, which itself contracts by `qⁿ`; `q
≤ 27/5000` is a uniform majorant, not an optimal rate. Nothing here is a
Hilbert completion, a positivity of the single step, a transfer matrix, a
spectral gap or a continuum limit.

Stone 70 completes the algebraic quotient of Stone 69. A fresh carrier `E`
receives the inner product `Bq`, and `H` is its completion: a real Hilbert
space into which `Hq` embeds linearly and injectively with dense range, by a
map `ι` whose distance is the reflected distance; the map `J f = ι (cls f)`
from observables factors through the quotient and need not be injective on `V`.
Under the same hypotheses the one-step translation extends to a unique
self-adjoint contraction `T` with `T (ι x) = ι (TnQ 1 x)`; the unit vector
`ω = ι Ω₀` is fixed, `PH u = ⟪ω, u⟫ ω` is the orthogonal projection onto
its line, `T PH = PH T = PH`, and for every `n`, `‖Tⁿ − PH‖ ≤ qⁿ` in operator
norm, so `Tⁿ → PH` in operator norm and `q = 0` forces `T = PH`; `(1 − qᵏ)
‖u − PH u‖ ≤ ‖Tᵏu − u‖` and, for `k ≥ 1`, `Tᵏu = u` iff `u = PH u`. The images
of the bounded local plane observables are dense in `H`, the Stone 68
predictors approximate `J f` with error at most `2 C |s| qʳ`, `‖J g‖² = ∫ g²`
for plane `g`, and `T = PH` iff every such `g` has `⟪T (J g), J g⟫ =
(∫ g)²`; for `k ≥ 1`, `Tᵏ x = Tᵏ y` iff `T x = T y`. In the sign model of Stone
68, `Tn 1 X = Y` and the reading `⟪(T − PH) (J X), J X⟫` is the covariance
`E[XY] − E[X]E[Y]` under any sign-model local law with `0 ≤ β ≤ 1/40000`; it
vanishes at `β = 0`, and a nonzero value would separate `T` from `PH` and imply
`Tᵏ (J X) ≠ PH (J X)` for every finite `k ≥ 1`, even as the distance tends
to zero. The rate `q` is an upper
bound; nothing here is a positivity of the single step, a nonvanishing of
that covariance at any `β > 0`, a transfer matrix, a spectral gap or a
continuum limit.

> **Scope.** The limits concern real numbers computed on finite lattices at
> fixed lattice spacing: one family of scalar correlations (Stone 63) and the
> means of bounded local observables (Stone 64). Stone 65 constructs, from
> those limits and under the hypotheses stated in Results 30–38, the unique
> probability measure on the configuration space with the Stone 64
> finite-window laws; Stone 66 proves, under the hypotheses stated in
> Results 39–50, that every measure with those laws satisfies the integral
> DLR identities of the Wilson specification of a finite block of links on
> `ℤ⁴`; Stone 67 proves, under the hypotheses stated in Results 51–66, that
> in the regime `0 ≤ β ≤ 1/40000` any two probabilities satisfying those DLR
> identities coincide, and that exactly one exists for a standard Borel
> group or an explicit code — a uniqueness for one specification at fixed
> lattice spacing and small coupling, not a statement about boundary
> conditions in a finite-volume sense, which are not defined here; Stone 68
> proves, under the hypotheses stated in Results 67–82, that the reflected
> form in the plane of sites `t = 0` is symmetric and positive semidefinite
> on the closed positive half and that the gain of the plane prediction over
> the mean is the reflected covariance — reflection positivity for one
> specification at fixed lattice spacing and small coupling, not a transfer
> matrix, a spectral gap or a continuum limit; Stone 69 proves, under the
> hypotheses stated in Results 83–98, that the reflected diagonal of a
> centred observable of the closed positive half contracts geometrically
> under the time translations with no support prefactor, and that the
> translations descend to a symmetric contraction semigroup on the algebraic
> quotient by the null space of the form — again for one specification at
> fixed lattice spacing and small coupling, not a Hilbert space, a transfer
> matrix, a spectral gap or a continuum limit; Stone 70 proves, under the
> hypotheses stated in Results 99–114, that the quotient completes to a real
> Hilbert space on which the time step is a self-adjoint contraction whose
> powers converge in operator norm to the projection onto the constants with
> error at most `qⁿ`, with dense plane images and a diagonal test for
> `T = PH` — a Hilbert completion for one specification at fixed lattice
> spacing and small coupling, not a positivity of the single step, a transfer
> matrix, a spectral gap or a continuum limit. The repository
> is **not a proof, partial proof or claimed solution** of the Yang–Mills
> Existence and Mass Gap Millennium Problem; see "What this is not".

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25505697.svg)](https://doi.org/10.5281/zenodo.25505697)
[![Lean CI (Phase 3)](https://github.com/consensusframework/yang-mills-mass-gap/actions/workflows/lean-ci.yml/badge.svg?branch=main)](https://github.com/consensusframework/yang-mills-mass-gap/actions/workflows/lean-ci.yml)

## What this is

A Lean 4 / Mathlib library, `LatticeGauge` (`Phase3/`), for finite-volume
lattice gauge theory: Wilson action, Gibbs measure and expectation, gauge and
translation invariance, Haar probability on `U(n)`, the β = 0 product state,
and a polymer / cluster expansion of Kotecký–Preiss type with explicit
constants. Everything is machine-checked by the Lean 4 kernel; principal
declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

## What this is not

Stones 63 and 64 take limits of numbers computed on finite lattices; by
themselves they construct no measure on the configuration space: the Stone
64 limit functional is defined on bounded local observables and its
countable additivity on events is proved there only for sequences with one
common finite support. Stone 65 constructs, on the product σ-algebra that
`Ω G` already carries, the unique probability measure whose finite-window
laws are the Stone 64 limits, under its stated hypotheses (the small-β
regime and a standard Borel group or an explicit measurable code). That is
the extension of prescribed local laws. Stone 66 proves that every measure
with those laws is invariant under the joint Wilson replacement of any finite
injective block of links and satisfies the integral DLR identity for the
exterior σ-algebra of the block, with consistency for nested blocks: the
conditional structure of that measure, at fixed lattice spacing. No
uniqueness among Gibbs states, no independence of boundary conditions, no
mixing and no spectral statement are proved. Stone 68 proves reflection
positivity of the Wilson specification in the plane of sites `t = 0`, under
three explicit symmetries, and the optimal plane prediction: a property of
the measure at fixed lattice spacing, not a transfer matrix, not an
Osterwalder–Schrader reconstruction and not a spectral statement. Stone 69
proves that the reflected diagonal of a centred observable contracts under
the time translations and that the translations act on the algebraic
quotient by the null space of the form: an algebraic and quantitative
structure on classes of observables at fixed lattice spacing, not a Hilbert
completion, not a positivity of the single step and not a spectral
statement. Stone 70 completes that quotient to a real Hilbert space and
extends the step to a self-adjoint contraction. Its powers converge in
operator norm to the projection onto the constants. The estimate at fixed
lattice spacing gives an upper bound. Positivity of the step, spectral
claims and a transfer matrix remain outside the scope of Stone 70. The project does
not establish general spatial mixing, take a continuum limit, construct
continuum Yang–Mills theory or prove a mass gap.

Stone 62 characterizes the lattice target `HasLatticeMassGap` in
`Translation.lean`: on the periodic lattice it holds exactly when `m > 0`
and every correlation it quantifies over vanishes. In the two-sign example
the target fails for every `m`. This is a result about that predicate, not
the physical mass gap. Stones 63 to 69 leave the predicate unchanged.
Nothing here should be cited as a solution or partial solution of the Clay
problem.

## Verified state

| | |
|---|---|
| Library | `Phase3/LatticeGauge`, 169 modules, 57,313 Lean source lines; 3,514 top-level declaration lines by a textual count (`grep -cE` of lines beginning with `theorem`, `lemma`, `def`, `abbrev`, `structure`, `noncomputable def`, `instance`, `inductive` or `class` followed by a space, at the Stone 70 merge `00dd980…` and at its comment correction `74b4ae4…`; 3,406 at the Stone 69 merge `802d9ae…`, at the Stone 69 documentary consolidation `2ccd596…` and at the Version 69 commit `121378e…`; 3,297 at the Stone 68 merge `690adf6…`, at the comment correction `9412a74…` and at the Version 68 commit `6b0fe0d…`; 3,025 at the Stone 67 merge `10ae205…`, at the comment correction `a050089…` and at the Version 67 commit `cd86283…`; 2,805 at the Stone 66 merge `04dd3f2…`, at the docstring correction `2366e4d…` and at the Version 66 commit `d0a907e…`; 2,534 at the Stone 65 merge `d947cf4…`, at the comment correction `e971784…` and at the Version 65 commit `eb0a3d8…`; 2,370 at the Stone 64 merge `57fb426…`, at the docstring correction `0bc42ed…` and at the Version 64 commit `465911c…`, 2,195 at the Stone 63 merge `4595134…` and at the Version 63 commit `509d79a…`, 2,026 at the Stone 62 merge `43fc31f…` and at the Version 62 commit `57893cf…`, 1,949 at the Stone 61 merge `fea349b…` and at the Version 61 commit `ecc2e89…`, 1,927 at the Stone 60 merge `58eb3d1…` and at the Version 60 commit `3c91be1…`, 1,878 at the Stone 59 merge `1dab07a…` and at the Version 59 commit `2ef6500…`, 1,834 at the Version 58 commit `52cc091…` and at `69706b9…`, 1,802 at the Version 57 commit `18c6ff0…` and at `b66c255…`, 1,780 at the Version 56 commit `95091fd…` and at `ead4814…`, 1,756 at the Version 55 commit `445cc76…` and at `d6ce3d7…`, 1,678 at the Version 54 commit `9358faa…`, 1,665 at the Version 53 commit `571b83a…`, 1,636 at the Version 52 commit `f4015c5…`), not an exhaustive inventory of the declarations elaborated by Lean and not a count of theorems — the Stone 60 module has 50 declarations of which this count matches 49, the Stone 61 module 23 declarations of which it matches 22, their `noncomputable instance` lines not being matched by the regex, and the three Stone 62 modules 82 declarations of which it matches 77, their five `scoped instance` lines not being matched, while the five Stone 63 modules have 169 declarations, the five Stone 64 modules 175 and the five Stone 65 modules 164, all matched, and the six Stone 66 modules 272 declarations of which it matches 271, their `scoped instance` line not being matched, and the six Stone 67 modules 220 declarations, all matched, and the eight Stone 68 modules 275 declarations of which it matches 272, their three `scoped instance` lines not being matched, and the six Stone 69 modules 109 declarations, all matched, and the three Stone 70 modules 112 declarations of which it matches 108, their four `noncomputable instance` lines not being matched; 2,005 in-file `#print axioms` commands (1,893 at Version 69, 1,784 at Version 68, 1,509 at Version 67, 1,289 at Version 66, 1,017 at Version 65, 853 at Version 64, 678 at Version 63, 509 at Version 62, 433 at Version 61, 411 at Version 60, 361 at Version 59, 317 at Version 58, 291 at Version 57, 269 at Version 56, 247 at Version 55, 179 at Version 54, 166 at Version 53), which certify the declarations they name, not every declaration of the library |
| `sorry` | 0 |
| Project-specific scientific axioms | 0 (kernel axioms only: `propext`, `Classical.choice`, `Quot.sound`) |
| Toolchain | Lean 4.15.0, Mathlib `v4.15.0` (pinned in `Phase3/lakefile.toml`); dependency manifest `Phase3/lake-manifest.json` (SHA-256 `c376bbe9…1227`, Mathlib at `9837ca9d…`, the commit of the tag `v4.15.0`) committed by the maintenance after the Version 54 snapshot — see [Reproduce](#reproduce) |
| CI | single job `build-phase3`: clean build of `Phase3/` + a dedicated `#print axioms` check of the three capstones of Versions 49–51, green on `main` at the Stone 70 comment correction `74b4ae4…` (run 589; previously at the Stone 70 merge `00dd980…`, run 587, at the Version 69 commit `121378e…`, run 585, at the Stone 69 documentary consolidation `2ccd596…`, run 583, at the Stone 69 merge `802d9ae…`, run 581, at the Version 68 commit `6b0fe0d…`, run 579, at the Stone 68 documentary consolidation `69fb63f…`, run 577, at the Stone 68 comment correction `9412a74…`, run 575, at the Stone 68 merge `690adf6…`, run 573, at the Version 67 commit `cd86283…`, run 571, at the Stone 67 comment correction `a050089…`, run 567, at the Stone 67 merge `10ae205…`, run 565, at the Version 66 commit `d0a907e…`, run 563, at the Stone 66 docstring correction `2366e4d…`, run 559, at the Stone 66 merge `04dd3f2…`, run 557, at the Version 65 commit `eb0a3d8…`, run 555, at the Stone 65 comment correction `e971784…`, run 550, at the Stone 65 merge `d947cf4…`, run 548, at the Version 64 commit `465911c…`, run 546, at the Stone 64 docstring correction `0bc42ed…`, run 542, at the Stone 64 merge `57fb426…`, run 540, at the Version 63 commit `509d79a…`, run 538, at the Stone 63 merge `4595134…`, run 534, at the Version 62 commit `57893cf…`, run 532, at the Stone 62 documentary consolidation `d3689b3…`, run 530, at the Stone 62 merge `43fc31f…`, run 528, at the Version 61 commit `ecc2e89…`, run 526, at the Stone 61 merge `fea349b…`, run 524, at the Version 60 commit `3c91be1…`, run 522, at the Stone 60 merge `58eb3d1…`, run 520, at the Stone 59 merge `1dab07a…`, run 516, at the Version 58 commit `52cc091…`, run 514, at the Stone 58 merge `69706b9…`, run 512, at the Version 57 commit `18c6ff0…`, run 510, at the Stone 57 merge `b66c255…`, run 506, at the Version 56 commit `95091fd…`, run 504, at the Stone 56 merge `ead4814…`, run 502, and at the Version 55 commit `445cc76…`, run 500); from the maintenance commit after `9358faa…`, the job resolves dependencies from the committed manifest instead of running `lake update`, and checks the manifest byte-identical before and after the build; the seven certificates of the Stone 52 capstone module, the 29 certificates of the two Stone 53 modules, the 13 certificates of the Stone 54 module, the 68 certificates of the two Stone 55 modules, the 22 certificates of the Stone 56 module, the 22 certificates of the Stone 57 module (19 theorems and 3 definitions) the 26 certificates of the Stone 58 module (22 of its 28 theorems and its 4 definitions) the 44 certificates of the Stone 59 module (its 36 theorems and 8 definitions), the 50 certificates of the Stone 60 module (its 42 theorems, 6 definitions, structure and instance) the 22 certificates of the Stone 61 module (its 19 theorems, 2 definitions and instance; its `abbrev` has no command) the 76 certificates of the three Stone 62 modules (its 63 theorems, 7 definitions, instance and 5 scoped instances; its six `abbrev`s have none) the 169 certificates of the five Stone 63 modules (its 126 theorems, 36 definitions and 7 `abbrev`s, one command per declaration) the 175 certificates of the five Stone 64 modules (its 145 theorems, 25 definitions, 3 `abbrev`s and 2 structures, one command per declaration) the 164 certificates of the five Stone 65 modules (its 135 theorems, 20 definitions, 4 `abbrev`s, 3 instances and 2 structures, one command per declaration) the 272 certificates of the six Stone 66 modules (its 228 theorems, 40 definitions, `abbrev`, 2 instances and scoped instance, one command per declaration) the 220 certificates of the six Stone 67 modules (its 196 theorems, 12 definitions, 9 noncomputable definitions and 3 structures, one command per declaration) and the 275 certificates of the eight Stone 68 modules (its 236 theorems, 20 definitions, 16 noncomputable definitions and 3 scoped instances, one command per declaration) and the 109 certificates of the six Stone 69 modules (its 92 theorems, 8 definitions, 8 noncomputable definitions and `abbrev`, one command per declaration) and the 112 certificates of the three Stone 70 modules (its 91 theorems, 6 definitions, 10 noncomputable definitions, 4 noncomputable instances and `abbrev`, one command per declaration) are emitted during the build and visible in the CI log (2,008 axiom outputs per run = 2,005 in-file commands + the 3 of the workflow step, for 2,006 distinct names; every list a subset of the three standard axioms, 29 lists empty, no `sorryAx`) |
| Released on GitHub; Zenodo DOI cited in the Release and in the release notes, recorded as reserved | Version 69: tag `zenodo-v69` (→ commit `121378ea4a976be432efdc514d3e304ac1da7203`, the editorial correction after the consolidation of Stone 69; Stone 69 itself integrated at `802d9aed…`, PR #76, consolidated at `2ccd5961…`, PR #77, and corrected at `121378ea…`, PR #78), GitHub Release "Version 69 — Time Translations and Contraction of the Reflected Form" published by the coordinator on 2026-12-29 with four assets (`yang-mills-mass-gap-zenodo-v69.zip`, 7,086,722 bytes, digest `sha256:48c6b597…55c7`; `RELEASE_NOTES_PEDRA69.md`, 9,586 bytes, `d27af0d4…cfc2`; `MANIFEST_v69.txt`, 72,859 bytes, `6c0df17c…7302`; `SHA256SUMS.txt`, 275 bytes, `a6b24563…06c5`; read through the GitHub API by the Stone 70 integrating and consolidating sessions: `draft = false`, `prerelease = false`, `published_at` 2026-12-29T22:39:18Z, Release id 503124353; sizes and digests as reported by the API and equal to those of the packaging delivery 69-RELEASE-PREP), and Zenodo version DOI [10.5281/zenodo.25765196](https://doi.org/10.5281/zenodo.25765196) cited in the Release body and in the release notes asset and recorded as **reserved** (as informed by the coordinator at packaging; its publication on Zenodo was not confirmed by the consolidating session, which did not consult Zenodo) — the most recent GitHub Release; Version 67 remains the most recent Zenodo record recorded as published; it contains Stones 52–69 and not Stone 70 — see [`docs/stone69/RESULTS.md`](docs/stone69/RESULTS.md) |
| Released on GitHub; Zenodo DOI cited in the Release and in the release notes, recorded as reserved (superseded on GitHub by Version 69) | Version 68: tag `zenodo-v68` (→ commit `6b0fe0d833393aba69009f98ba1442b71952d77c`, the editorial correction after the consolidation of Stone 68; Stone 68 itself integrated at `690adf64…`, PR #72, corrected in two comment lines at `9412a741…`, PR #73, consolidated at `69fb63f0…`, PR #74, and corrected at `6b0fe0d8…`, PR #75), GitHub Release "Version 68 — Reflection Positivity and Optimal Plane Prediction on the Wilson Lattice" published by the coordinator on 2026-12-28 with four assets (`yang-mills-mass-gap-zenodo-v68.zip`, 6,978,456 bytes, digest `sha256:c3f203de…e969`; `RELEASE_NOTES_PEDRA68.md`, 32,308 bytes, `93d834a4…fc2c`; `MANIFEST_v68.txt`, 71,692 bytes, `652a1f5e…5def`; `SHA256SUMS.txt`, 275 bytes, `c9da66dd…a784`; read through the GitHub API by the Stone 69 integrating and consolidating sessions: `draft = false`, `prerelease = false`, `published_at` 2026-12-28T22:48:21Z; sizes and digests as reported by the API; the snapshot and the manifest equal to those of the packaging delivery 68-RELEASE-PREP, the release notes in the final editorial revision by the coordinator and the checksum file updated with them), and Zenodo version DOI [10.5281/zenodo.25692856](https://doi.org/10.5281/zenodo.25692856) cited in the Release body and in the release notes asset and recorded as **reserved** (as informed by the coordinator on 2026-12-27 and stated in the notes; its publication on Zenodo was not confirmed by the consolidating session, which did not consult Zenodo); Version 67 remains the most recent Zenodo record recorded as published; it contains Stones 52–68 and not Stone 69 — see [`docs/stone68/RESULTS.md`](docs/stone68/RESULTS.md) |
| Released on GitHub and on Zenodo (superseded on GitHub by Version 68) | Version 67: tag `zenodo-v67` (→ commit `cd862831c98d5bbab8413d2bd6f0c389a2825700`, the editorial correction after the consolidation of Stone 67; Stone 67 itself integrated at `10ae205c…`, PR #68, corrected in 45 comment lines at `a0500892…`, PR #69, consolidated at `aceb207e…`, PR #70, and corrected at `cd862831…`, PR #71), GitHub Release published by the coordinator on 2026-12-22 with four assets (`yang-mills-mass-gap-zenodo-v67.zip`, 6,192,068 bytes, digest `sha256:a7161b1a…18bf`; `RELEASE_NOTES_PEDRA67.md`, 39,428 bytes, `f2f581ee…0ef63`; `MANIFEST_v67.txt`, 67,231 bytes, `eee2475b…0501`; `SHA256SUMS.txt`, 275 bytes, `5ff95963…58eb`; read through the GitHub API by the Stone 68 construction, publishing, correcting and consolidating sessions: `draft = false`, `published_at` 2026-12-22T10:28:49Z; sizes and digests as reported by the API; the snapshot and the manifest equal to those of the packaging delivery 67-RELEASE-PREP, the release notes in the final editorial revision by the coordinator and the checksum file updated with them), and Zenodo version DOI [10.5281/zenodo.25505697](https://doi.org/10.5281/zenodo.25505697) recorded as **published**, as informed by the coordination, which checked both channels before the Stone 68 consolidation (the consolidating session did not consult Zenodo) — the most recent Zenodo record recorded as published, superseded on GitHub by Version 68; it contains Stones 52–67 and not Stones 68–69 — see [`docs/stone67/RESULTS.md`](docs/stone67/RESULTS.md) |
| Released on GitHub and on Zenodo (superseded by Version 67) | Version 66: tag `zenodo-v66` (→ commit `d0a907e83905381a95f6d43c9916cc1ea24b8d6d`, the editorial correction after the consolidation of Stone 66; Stone 66 itself integrated at `04dd3f2b…`, PR #64, corrected in one docstring line at `2366e4dd…`, PR #65, consolidated at `6e3ae992…`, PR #66, and corrected at `d0a907e8…`, PR #67), GitHub Release published by the coordinator on 2026-12-20 with four assets (`yang-mills-mass-gap-zenodo-v66.zip`, 5,372,702 bytes, digest `sha256:b650600e…939d`; `RELEASE_NOTES_PEDRA66.md`, 33,489 bytes, `bf463180…bb9d`; `MANIFEST_v66.txt`, 63,179 bytes, `c015cbc4…5065`; `SHA256SUMS.txt`, 275 bytes, `8b98dd78…f2ea`; read through the GitHub API by the Stone 67 construction, publishing, correcting and consolidating sessions: `draft = false`, `published_at` 2026-12-20T18:57:49Z; sizes and digests as reported by the API; the snapshot and the manifest equal to those of the packaging delivery 66-RELEASE-PREP, the release notes in the final editorial revision by the coordinator and the checksum file updated with them), and Zenodo version DOI [10.5281/zenodo.25428698](https://doi.org/10.5281/zenodo.25428698) **published** (record [zenodo.org/records/25428698](https://zenodo.org/records/25428698), date displayed 2026-12-19, as informed by the coordination, which checked the public record before the Stone 67 consolidation; the release notes asset, written at packaging, calls the DOI reserved; the consolidating session did not consult Zenodo); it contains Stones 52–66 and not Stones 67–69 — see [`docs/stone66/RESULTS.md`](docs/stone66/RESULTS.md) |
| Released on GitHub; Zenodo DOI cited in the release notes, recorded as reserved (superseded on GitHub by Version 66) | Version 65: tag `zenodo-v65` (→ commit `eb0a3d86b65997e0971ceb4255003e9e7c29ba49`, the editorial correction after the consolidation of Stone 65; Stone 65 itself integrated at `d947cf40…`, PR #60, corrected in three comment lines at `e971784b…`, PR #61, consolidated at `5f488d0b…`, PR #62, and corrected at `eb0a3d86…`, PR #63), GitHub Release published by the coordinator on 2026-12-18 with four assets (`yang-mills-mass-gap-zenodo-v65.zip`, 4,600,806 bytes, digest `sha256:0ae2cd1b…997d`; `RELEASE_NOTES_PEDRA65.md`, 31,102 bytes, `f52cb845…2c27`, in the final editorial revision by the coordinator; the reserved DOI was already present in the preliminary notes; `MANIFEST_v65.txt`, 59,432 bytes, `9a0f0796…e9a4`; `SHA256SUMS.txt`, 275 bytes, `11359b9c…5c9d`, updated with the notes; read through the GitHub API by the Stone 66 construction, publishing and consolidating sessions: `draft = false`, `published_at` 2026-12-18T20:26:43Z; sizes and digests as reported by the API), and Zenodo version DOI [10.5281/zenodo.25392041](https://doi.org/10.5281/zenodo.25392041) cited in the release notes asset and recorded as **reserved** (as informed by the coordinator on 2026-12-18 and stated in the notes; its publication on Zenodo was not confirmed by the consolidating session, which did not consult Zenodo); it contains Stones 52–65 and not Stone 66 — see [`docs/stone65/RESULTS.md`](docs/stone65/RESULTS.md) |
| Released on GitHub; Zenodo DOI reserved (superseded on GitHub by Version 65) | Version 64: tag `zenodo-v64` (→ commit `465911cca8bee600cb3a301a08a70068d2f22e0a`, the editorial correction after the consolidation of Stone 64; Stone 64 itself integrated at `57fb4260…`, PR #56, corrected in one docstring at `0bc42ed7…`, PR #57, consolidated at `6d8d3e74…`, PR #58, and corrected at `465911cc…`, PR #59), GitHub Release published by the coordinator on 2026-12-17 with four assets (`yang-mills-mass-gap-zenodo-v64.zip`, 4,038,246 bytes, digest `sha256:18047fc7…36e4`; `RELEASE_NOTES_PEDRA64.md`, 29,542 bytes, `1b067e87…fe63`; `MANIFEST_v64.txt`, 55,776 bytes, `35838b74…04a4`; `SHA256SUMS.txt`, 275 bytes, `710a2e8e…0de9`; read through the GitHub API by the Stone 65 construction, publishing and consolidating sessions: `draft = false`, `published_at` 2026-12-17T11:48:24Z; sizes and digests as reported by the API, equal to those of the packaging delivery 64-RELEASE-PREP), and Zenodo version DOI [10.5281/zenodo.25322874](https://doi.org/10.5281/zenodo.25322874) cited in the Release and recorded as **reserved** (as informed by the coordinator and stated in the Release body; its publication on Zenodo was not confirmed by the consolidating session, which did not consult Zenodo); it contains Stones 52–64 and not Stone 65 — see [`docs/stone64/RESULTS.md`](docs/stone64/RESULTS.md) |
| Released on GitHub; Zenodo DOI reserved (superseded on GitHub by Version 64) | Version 63: tag `zenodo-v63` (→ commit `509d79a3b75317bcdf9a197994815d8401d08571`, the documentary correction after the consolidation of Stone 63; Stone 63 itself integrated at `45951349…`, PR #53, consolidated at `3f2e08f7…`, PR #54, and corrected at `509d79a3…`, PR #55), GitHub Release published by the coordinator on 2026-12-16 with four assets (`yang-mills-mass-gap-zenodo-v63.zip`, 3,522,695 bytes; `RELEASE_NOTES_PEDRA63.md`, 24,463 bytes, as revised by the coordinator with the DOI; `MANIFEST_v63.txt`, 51,401 bytes; `SHA256SUMS.txt`, 275 bytes; read through the GitHub API by the Stone 64 publishing and consolidating sessions: `draft = false`, 2026-12-16T20:17:27Z; the snapshot equal in size to the packaging delivery 63-RELEASE-PREP, not a new comparison of downloaded bytes), and Zenodo version DOI [10.5281/zenodo.25293498](https://doi.org/10.5281/zenodo.25293498) cited in the Release and recorded as **reserved** (as informed by the coordinator; its publication on Zenodo was not confirmed by the consolidating session, which did not consult Zenodo); it contains Stones 52–63 and not Stones 64–65 — see [`docs/stone63/RESULTS.md`](docs/stone63/RESULTS.md) |
| Released on GitHub; Zenodo DOI reserved (superseded on GitHub by Version 63) | Version 62: tag `zenodo-v62` (→ commit `57893cf2d46ef7b8c58b569c0cdc87171638f3fa`, the documentary correction after the consolidation of Stone 62; Stone 62 itself integrated at `43fc31fc…`, PR #50, consolidated at `d3689b36…`, PR #51, and corrected at `57893cf2…`, PR #52), GitHub Release published by the coordinator on 2026-12-15 with four assets (`yang-mills-mass-gap-zenodo-v62.zip`, `RELEASE_NOTES_PEDRA62.md` as uploaded by the coordinator, `MANIFEST_v62.txt` and `SHA256SUMS.txt`; read through the GitHub API by the Stone 63 consolidating session: `draft = false`, 2026-12-15T12:59:04Z, the snapshot and the manifest with the sizes and digests of the packaging delivery 62-RELEASE-PREP), and Zenodo version DOI [10.5281/zenodo.25234588](https://doi.org/10.5281/zenodo.25234588) **reserved** (as informed by the coordinator and stated in the Release body; its publication on Zenodo was not confirmed by the consolidating session, which did not consult Zenodo); it contains Stones 52–62 and not Stones 63–65 — see [`docs/stone62/RESULTS.md`](docs/stone62/RESULTS.md) |
| Deposited | Version 61: tag `zenodo-v61` (→ commit `ecc2e892f86ee37575785ac92c654ff510534381`, the documentary consolidation of Stone 61; Stone 61 itself integrated at `fea349be…`, PR #48, and consolidated at `ecc2e892…`, PR #49), GitHub Release published by the coordinator on 2026-12-01 with four assets (`yang-mills-mass-gap-zenodo-v61.zip`, `RELEASE_NOTES_PEDRA61.md` as updated by the coordinator with the DOI after the original packaging, `MANIFEST_v61.txt` and `SHA256SUMS.txt`, the checksum file updated with the notes; read through the GitHub API by the consolidating session: `draft = false`, 2026-12-01T12:16:08Z, the snapshot and the manifest with the sizes and digests of the packaging delivery 61-RELEASE-L), and Zenodo record DOI [10.5281/zenodo.24659882](https://doi.org/10.5281/zenodo.24659882) published (as informed by the coordinator and stated in the Release body; the exact Zenodo publication date was not established by the consolidating session, which did not consult Zenodo; superseded on Zenodo by Version 66); it contains Stones 52–61 and not Stones 62–65 — see [`docs/stone61/RESULTS.md`](docs/stone61/RESULTS.md) |
| Deposited | Version 60: tag `Zenodo-v60` (written with a capital Z, as created; preserved exactly, not renamed; → commit `3c91be1c44033638c9fd002ba6684ca5c736f10e`, the documentary consolidation of Stone 60; Stone 60 itself integrated at `58eb3d1b…`, PR #46, and consolidated at `3c91be1c…`, PR #47), GitHub Release published by the coordinator on 2026-11-23 with four assets (`yang-mills-mass-gap-zenodo-v60.zip`, `RELEASE_NOTES_PEDRA60.md`, `MANIFEST_v60.txt` and `SHA256SUMS.txt`; read through the GitHub API by the consolidating session: `draft = false`, 2026-11-23T13:57:16Z, sizes and digests equal to those of the packaging delivery 60-RELEASE-L), and Zenodo record DOI [10.5281/zenodo.24466952](https://doi.org/10.5281/zenodo.24466952) published (confirmed by the coordinator and stated in the Release body; the exact Zenodo publication date was not established by the consolidating session, which did not consult Zenodo); superseded by Version 61; it contains Stones 52–60 and not Stones 61–65 — see [`docs/stone60/RESULTS.md`](docs/stone60/RESULTS.md) |
| Deposited | Version 59: tag `zenodo-v59` (→ commit `2ef6500deeb5dd7ddd70c5f208f690e9e0470353`, the documentary consolidation of Stone 59; Stone 59 itself integrated at `1dab07ab…`, PR #44, and consolidated at `2ef6500d…`, PR #45), GitHub Release published by the coordinator on 2026-10-31 with one asset (`V59_QUATRO_ARQUIVOS_PARA_UPLOAD.zip`, 2,201,008 bytes, a container of the four packaging files `yang-mills-mass-gap-zenodo-v59.zip`, `RELEASE_NOTES_PEDRA59.md`, `MANIFEST_v59.txt` and `SHA256SUMS.txt`; read through the GitHub API by the consolidating session: `draft = false`, 2026-10-31T19:04:26Z; the bytes not compared again), and Zenodo record DOI [10.5281/zenodo.23697327](https://doi.org/10.5281/zenodo.23697327) published (confirmed by the coordinator and stated in the Release body; the exact Zenodo publication date was not established by the consolidating session, which did not consult Zenodo); it contains Stones 52–59 and not Stones 60–65 — see [`docs/stone59/RESULTS.md`](docs/stone59/RESULTS.md) |
| Deposited | Version 58: tag `zenodo-v58` (→ commit `52cc0915547a13c0b738b0b506d572d00b011a12`, the documentary consolidation of Stone 58; Stone 58 itself integrated at `69706b9a…`, PR #42, and consolidated at `52cc0915…`, PR #43), GitHub Release with four assets published by the coordinator on 2026-10-18 (`yang-mills-mass-gap-zenodo-v58.zip`, `RELEASE_NOTES_PEDRA58.md`, `MANIFEST_v58.txt` and `SHA256SUMS.txt`; read through the GitHub API by the consolidating session: `draft = false`, 2026-10-18T12:00:16Z, sizes and digests equal to those of the packaging), and Zenodo record DOI [10.5281/zenodo.23439473](https://doi.org/10.5281/zenodo.23439473) published (confirmed by the coordinator; the exact Zenodo publication date was not established by the consolidating session, which did not consult Zenodo); it contains Stones 52–58 and not Stones 59–65 — see [`docs/stone58/RESULTS.md`](docs/stone58/RESULTS.md) |
| Deposited | Version 57: tag `zenodo-v57` (→ commit `18c6ff084020e52c8932ecfd20e4b19f47efdf02`, the final documentary preparation of Stone 57; Stone 57 itself integrated at `b66c255c…`, PR #39, and consolidated at `c09fa063…`, PR #40), GitHub Release with four assets published by the coordinator on 2026-10-11 (`yang-mills-mass-gap-zenodo-v57.zip`, `RELEASE_NOTES_PEDRA57.md` as updated by the coordinator with the DOI after the original packaging, `MANIFEST_v57.txt` and `SHA256SUMS.txt`, the checksum file updated with the notes), and Zenodo record DOI [10.5281/zenodo.23305142](https://doi.org/10.5281/zenodo.23305142) published (confirmed by the coordinator; the exact Zenodo publication date was not established by the consolidating session, which could not reach Zenodo); it contains Stones 52–57 and not Stones 58–65 — see [`docs/stone57/RESULTS.md`](docs/stone57/RESULTS.md) |
| Deposited | Version 56: tag `zenodo-v56` (→ commit `95091fdd07398a7b42901829ad61e4e2c26d5aaa`, the documentary consolidation of Stone 56 with the Stone 56 module; Stone 56 itself integrated at `ead48145…`, PR #37), GitHub Release with four assets published by the coordinator on 2026-10-01 (`yang-mills-mass-gap-zenodo-v56.zip`, `RELEASE_NOTES_PEDRA56.md` as revised by the coordinator before the upload, `MANIFEST_v56.txt` and the checksum file, named `SHA256SUMS.8.txt` on the Release), and Zenodo record DOI [10.5281/zenodo.22949184](https://doi.org/10.5281/zenodo.22949184) published (confirmed by the coordinator; the exact Zenodo publication date was not established by the consolidating session, which did not consult Zenodo); it contains Stones 52–56 and not Stones 57–65 — see [`docs/stone56/RESULTS.md`](docs/stone56/RESULTS.md) |
| Deposited | Version 55: tag `zenodo-v55` (→ commit `445cc76b02550291e6524bb1bf631aac4cc86c61`, the Stone 55 snapshot with its documentation and the committed dependency manifest; Stone 55 itself integrated at `d6ce3d72…`, PR #33), GitHub Release with four assets published by the coordinator on 2026-09-20 (the checksum asset is named `SHA256SUMS.6.txt` on the Release), and Zenodo record DOI [10.5281/zenodo.22850085](https://doi.org/10.5281/zenodo.22850085) published on Zenodo on 2026-09-19 (confirmed by the coordinator and by a capture of the record page; the consolidating session could not reach Zenodo itself); it contains Stones 52–55 and not Stones 56–65 — see [`docs/stone55/RESULTS.md`](docs/stone55/RESULTS.md) |
| Deposited | Version 54: tag `zenodo-v54` (→ commit `9358faa27b44ce24b3b9fe035cba94a68448e034`, the Stone 54 snapshot with its documentation; Stone 54 itself integrated at `9c0f6fde…`, PR #30), GitHub Release with four assets published by the coordinator on 2026-09-15, and Zenodo record DOI [10.5281/zenodo.22767474](https://doi.org/10.5281/zenodo.22767474) published on Zenodo on 2026-09-15 (confirmed by the coordinator and by a capture of the record page); it contains Stones 52–54 and not `Phase3/lake-manifest.json`, added afterwards by the maintenance commit, nor Stones 55–62 — see [`docs/stone54/RESULTS.md`](docs/stone54/RESULTS.md) |
| Deposited | Version 52: tag `zenodo-v52` (→ commit `f4015c5c8e7376a924c3ec3ab3dc7c00097e6085`), DOI [10.5281/zenodo.22738731](https://doi.org/10.5281/zenodo.22738731), Zenodo record dated 2026-09-13 (the date displayed by Zenodo, per the captures received by the coordinator; earlier repository records gave 2026-09-14 as the date on which the deposit was confirmed here); it contains Stone 52 and not Stones 53–65 |
| Deposited | Version 53: tag `zenodo-v53` (→ commit `571b83aadb53838eb8257c015b7c02d3e57d30ad`, the Stone 53 snapshot with its documentation), GitHub Release published by the coordinator; Zenodo record DOI [10.5281/zenodo.22750453](https://doi.org/10.5281/zenodo.22750453) published on 2026-09-14 (confirmed by the coordinator and by a capture of the record page; earlier repository records listed this DOI as reserved because its publication could not be verified from those sessions); it contains Stones 52–53 and not Stones 54–65 |
| Integrated; no release | Stone 70: integrated on `main` at `00dd98073b271558cb459e657e1e30e74ee32d2e` (PR #79, 2026-12-31; candidate `c22c8c49…`, same tree), audited (QA1 reproduction with its addendum A1 and matrices; Kimi review by reading with its errata C1 and C2) and CI-verified (runs 586 and 587); eight comment lines of `WilsonReflectedPlane.lean` clarified at `74b4ae426747623fbc5ca524262b4e6f90d35b57` (PR #80, runs 588 and 589; no proof, type, command or line number changed). At consolidation (2026-12-31), there was no v70 tag or GitHub Release; Version 69 is the most recent GitHub Release and Stone 69 is part of it. Cite Stone 70 by its commits — see [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md) |
| Integrated; part of Version 68 (record as written at its consolidation, 2026-12-27, with the release added) | Stone 68: integrated on `main` at `690adf64a0d13fe1e3c4dbe99e1f7dabcac5d82f` (PR #72, 2026-12-27; candidate `29824ba7…`), audited (QA1 reproduction with its addendum A1; Kimi review by reading with its errata C1) and CI-verified (runs 572 and 573); two comment lines of `WilsonUnitaryReflection.lean` corrected at `9412a7411485297b043cc01b72d8ce208efda1c9` (PR #73, runs 574 and 575; no proof, type, command or line number changed). At consolidation (2026-12-27), there was no v68 tag or GitHub Release; Version 67 was then the most recent release. Consolidated at `69fb63f0…` (PR #74, runs 576 and 577) and corrected at `6b0fe0d8…` (PR #75, runs 578 and 579), the Version 68 snapshot released on GitHub on 2026-12-28 (Zenodo DOI 10.5281/zenodo.25692856 reserved) — see [`docs/stone68/RESULTS.md`](docs/stone68/RESULTS.md) |
| Integrated; part of Version 67 (record as written at its consolidation, 2026-12-21, with the release added) | Stone 67: integrated on `main` at `10ae205c63a4fb478fbaeebe6bf9104fabd2b5b3` (PR #68, 2026-12-21; candidate `b30f4bce…`), audited (QA1 reproduction with its addendum A1; Kimi review by reading with its errata C1 and C2) and CI-verified (runs 564 and 565); 45 comment lines of the six new modules corrected at `a0500892039a633e315d1518ed8868e3dfb5452e` (PR #69, runs 566 and 567; no proof, type, command or line number changed); consolidated at `aceb207e…` (PR #70) and corrected at `cd862831…` (PR #71), the Version 67 snapshot released on 2026-12-22 — see [`docs/stone67/RESULTS.md`](docs/stone67/RESULTS.md) |

Detailed records: [`VERIFICATION_STATUS.md`](VERIFICATION_STATUS.md),
[`RELEASE_NOTES_PEDRA51.md`](RELEASE_NOTES_PEDRA51.md),
[`docs/stone52/RESULTS.md`](docs/stone52/RESULTS.md) (Stone 52 and its
provenance), [`docs/audits/stone52/`](docs/audits/stone52/README.md) (the
seven Stone 52 stage audits and the Kimi 3 review),
[`docs/stone53/RESULTS.md`](docs/stone53/RESULTS.md) (Stone 53),
[`docs/audits/stone53/`](docs/audits/stone53/README.md) (the Stone 53 QA1
reproduction, the Kimi 3 review and the publication record),
[`docs/stone54/RESULTS.md`](docs/stone54/RESULTS.md) (Stone 54),
[`docs/audits/stone54/`](docs/audits/stone54/README.md) (the Stone 54 QA1
reproduction, the Kimi 3 review and the publication record),
[`docs/stone55/RESULTS.md`](docs/stone55/RESULTS.md) (Stone 55),
[`docs/audits/stone55/`](docs/audits/stone55/README.md) (the Stone 55 QA1
reproduction, the Kimi 3 review with its errata and the publication record),
[`docs/stone56/RESULTS.md`](docs/stone56/RESULTS.md) (Stone 56),
[`docs/audits/stone56/`](docs/audits/stone56/README.md) (the Stone 56 QA1
reproduction with its errata, the Kimi 3 review and the publication record),
[`docs/stone57/RESULTS.md`](docs/stone57/RESULTS.md) (Stone 57),
[`docs/audits/stone57/`](docs/audits/stone57/README.md) (the Stone 57 QA1
reproduction, the Kimi K3 review, the Manus complementary execution and the
publication record),
[`docs/stone58/RESULTS.md`](docs/stone58/RESULTS.md) (Stone 58),
[`docs/audits/stone58/`](docs/audits/stone58/README.md) (the Stone 58 QA1
reproduction, the Kimi review with its errata and the publication record),
[`docs/stone59/RESULTS.md`](docs/stone59/RESULTS.md) (Stone 59),
[`docs/audits/stone59/`](docs/audits/stone59/README.md) (the Stone 59 QA1
reproduction, the Gemini and Kimi reviews with their errata, the publication
record with its CI logs and the coordination's log-reading script),
[`docs/stone60/RESULTS.md`](docs/stone60/RESULTS.md) (Stone 60),
[`docs/audits/stone60/`](docs/audits/stone60/README.md) (the Stone 60 QA1
reproduction with its addendum, the Kimi review with its two errata and the
publication record with its CI logs),
[`docs/stone61/RESULTS.md`](docs/stone61/RESULTS.md) (Stone 61),
[`docs/audits/stone61/`](docs/audits/stone61/README.md) (the Stone 61 QA1
reproduction, the Kimi review with its errata, the construction report with
its errata and the publication record with its CI logs),
[`docs/stone62/RESULTS.md`](docs/stone62/RESULTS.md) (Stone 62),
[`docs/audits/stone62/`](docs/audits/stone62/README.md) (the Stone 62 QA1
reproduction with its addendum, the Kimi review with its errata, the
construction report with its recovery addendum and two errata, and the
publication record with its CI logs),
[`docs/stone63/RESULTS.md`](docs/stone63/RESULTS.md) (Stone 63),
[`docs/audits/stone63/`](docs/audits/stone63/README.md) (the Stone 63 QA1
reproduction, the Kimi review with its errata, the construction report with
its feasibility addendum and errata, and the publication record with its CI
logs and errata),
[`docs/stone64/RESULTS.md`](docs/stone64/RESULTS.md) (Stone 64),
[`docs/audits/stone64/`](docs/audits/stone64/README.md) (the Stone 64 QA1
reproduction with its addendum A1, the Kimi review with its errata, the
construction report with its feasibility addendum and two errata, and the
publication record with its CI logs),
[`docs/stone65/RESULTS.md`](docs/stone65/RESULTS.md) (Stone 65),
[`docs/audits/stone65/`](docs/audits/stone65/README.md) (the Stone 65 QA1
reproduction with its addendum A1, the Kimi review with its errata, the
construction report with its feasibility addendum and errata, and the
publication record with its CI logs),
[`docs/stone66/RESULTS.md`](docs/stone66/RESULTS.md) (Stone 66),
[`docs/audits/stone66/`](docs/audits/stone66/README.md) (the Stone 66 QA1
reproduction with its addendum A1, the Kimi review with its errata, the
construction report with its feasibility addendum and errata, and the
publication record with its CI logs),
[`docs/stone67/RESULTS.md`](docs/stone67/RESULTS.md) (Stone 67),
[`docs/audits/stone67/`](docs/audits/stone67/README.md) (the Stone 67 QA1
reproduction with its addendum A1, the Kimi review with its two errata, the
construction report with its feasibility addendum and errata, and the
publication record with its CI logs),
[`docs/stone68/RESULTS.md`](docs/stone68/RESULTS.md) (Stone 68),
[`docs/audits/stone68/`](docs/audits/stone68/README.md) (the Stone 68 QA1
reproduction with its addendum A1, the Kimi review with its errata, the
construction report with its feasibility addendum and errata, and the
publication record with its CI logs),
[`docs/stone69/RESULTS.md`](docs/stone69/RESULTS.md) (Stone 69),
[`docs/audits/stone69/`](docs/audits/stone69/README.md) (the Stone 69 audit
record: the QA1 report with its addendum A1 and its two matrices, the Kimi
review with its errata, the construction report with its feasibility
addendum and errata, the integration summary, the provenance table and a
selection of the auditor's test sources),
[`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md) (Stone 70),
[`docs/audits/stone70/`](docs/audits/stone70/README.md) (the Stone 70 audit
record: the QA1 report with its addendum A1 and its two matrices, the Kimi
review with its two errata, the construction report with its feasibility
addendum and errata, the integration summary, the provenance table and a
selection of 24 external test sources),
[`formalization.yaml`](formalization.yaml) (mathlib-initiative schema v0.4).
The release notes of Version 52 are an asset of the GitHub Release
[`zenodo-v52`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v52),
external to the tree.

## Principal results

Results 1–13 hold in finite volume for `0 ≤ β ≤ 1/40000` (Wilson
convention: small β is strong coupling) on a finite periodic
four-dimensional lattice, for a probability base measure and a bounded
measurable function `χ` with `|χ| ≤ 1`. Results 14–16 (Stone 62) carry their
own hypotheses: 14 imposes no restriction on `β`, 15 fixes `β = 0`, and
16 uses the same regime as 1–13. Results 17–21 (Stone 63) use the regime of
1–13 for their analytic bounds; the transport identity behind them holds for
every `β` and `χ`. Results 22–29 (Stone 64) use the same regime for the
comparison, general limit, error and countable additivity. The transport
identity holds for every `β` and `χ` under its support and window hypotheses.
The translation identities hold for every `β`, `χ` and observable with the
structural instances of Result 26. Results 30–38 (Stone 65) use the same
regime for the window laws, the covering criterion, existence, uniqueness,
translation invariance and the integral representation; the countable
additivity with variable windows (Result 35) holds for any measure with the
local law, with no regime and no Borel instance; the standard Borel route
(Results 34, 36 and 38) needs `[StandardBorelSpace G]`, the code route
(Results 32–33) an explicit measurable code. Stones 65, 66 and 67 distinguish
the base probability on the group from a measure on lattice configurations.
Results 39 and 44 are algebraic identities under side-length thresholds.
Result 40 concerns resampling from a base probability on a measurable space.
Results 41, 45, 47 and 49 use the prescribed local laws in the stated regime;
42 and 43 specialize to signs and positive coupling. Results 46 and 50
require the regime but no lattice measure. Result 48 needs measurability
of χ in addition to its structural hypotheses. Results 51–66 (Stone 67) use
the regime of 1–13 except where stated: Result 52 needs only `0 ≤ β`; Result
58 fixes `β = 0` in the sign model and Result 59 takes `0 < β ≤ 1/40000`;
Results 62 and 63 add `[StandardBorelSpace G]` or an explicit code; Results
64–66 assume the Stone 65 local laws of the measure, while Results 60–61
assume them of neither probability. Results 67–82 (Stone 68) use the regime
of 1–13 and the Stone 65 local laws of the measure, except where stated:
Result 67 needs no regime and no lattice measure, only inversion invariance
of the single-link law and a class function invariant under inversion;
Result 68 needs the regime and the local laws but none of the three
symmetries; Results 69–79 need all of them; Results 80–81 fix the two-sign
model at `β = 0` on the Version 65 measure; Result 82 fixes `U(n)` with the
Haar probability and the normalised real trace. Results 83–98 (Stone 69)
use the regime of 1–13, the Stone 65 local laws of the measure and the
three symmetries of Stone 68, except where stated: Result 83 needs the
regime and the local laws but none of the three symmetries; Result 84 is
pure geometry of supports, with no measure and no regime; Result 86 is a
lemma on real sequences with no lattice hypothesis; Results 85 and 87–98
need all of them. Results 99–114 (Stone 70) use the regime of 1–13, the
Stone 65 local laws of the measure and the three symmetries of Stone 68,
except where stated: Results 113 and 114 fix the two-sign model under any
sign-model local law with `0 ≤ β ≤ 1/40000`. The observables of Stones 68, 69 and 70
are real, measurable, bounded and local on finite sets of links of the
closed positive half (height `≥ 0`, the plane of sites `t = 0` included), a
geometric condition on supports, not a sign condition on values. "Distance"
is walk separation in the plaquette graph, not Euclidean distance; in
Stones 67 and 68 it is counted in layers of links connected through a common
plaquette.

1. **Version 49 — cluster-expansion identity for the log partition function.**
   `LatticeGauge.logPartition_eq_tsum_unrooted`
   (`Phase3/LatticeGauge/KPLogPartition.lean`):
   `log Z_β = Σ'ₙ Bₙ(w_β)`, with the signed unrooted Ursell series absolutely
   convergent and `Z_β > 0` obtained as a corollary of the expansion.

2. **Version 50 — exponential covariance decay of two local observables.**
   `LatticeGauge.abs_gibbsCovariance_le_local_exp_decay`
   (`Phase3/LatticeGauge/CovarianceDecay.lean`): for bounded observables
   `f, g` with disjoint finite link supports, walk-barrier-separated at scale
   `n`, `|Cov_β(f, g)| ≤ 3·Cf·Cg·exp(6·D/113)·exp(−n/2)`, where `D` is the sum
   of the support-link cardinalities. The prefactor depends only on the local
   supports, not on the ambient volume.

3. **Version 51 — exponential stability under remote polymer-activity
   restriction.**
   `LatticeGauge.abs_gibbsExpectation_sub_activityRestrictedExpectation_le_local_exp_decay`
   (`Phase3/LatticeGauge/ActivityRestrictionStability.lean`): for a bounded
   measurable observable `f` depending only on the links of `s` with
   `|f| ≤ Cf`, and a remote region `r` with `WalkBarrierSeparated s r n`,

   ```
   |gibbsExpectation f − activityRestrictedExpectation f s r|
       ≤ 2 · Cf · exp(8 · D_s / 113) · exp(−n / 2),      D_s = card(supportLinkFinset s).
   ```

   `activityRestrictedExpectation` is the normalized polymer functional
   obtained by suppressing the activities of every polymer touching `r`; it
   is not a second Gibbs measure, a boundary condition or a spatial-mixing
   statement. The right-hand side has no separate dependence on the ambient
   volume or on the size of `r`; the remote region affects the estimate through
   the walk-separation scale `n`.

4. **Version 52 — exponential stability under continuous remote
   polymer-activity damping.**
   `LatticeGauge.abs_gibbsExpectation_sub_activityDampedExpectation_le_local_exp_decay`
   (`Phase3/LatticeGauge/ActivityDampingStability.lean`): under the hypotheses
   of Version 51 and a damping parameter `0 ≤ θ ≤ 1`,

   ```
   |gibbsExpectation f − activityDampedExpectation f s r θ|
       ≤ (1 − θ) · (2 · Cf) · exp(8 · D_s / 113) · exp(−n / 2),
   ```

   through the sharper two-term form
   `(1 − θ) · Cf · exp(−n/2) · [exp(8·D_s/113) + exp(4·D_s/113)]`.
   `activityDampedExpectation` is the normalized polymer functional in which
   the activity of every polymer touching `r` is multiplied by `θ` (activities
   outside `r` unchanged); it is not a second Gibbs measure, a modified action
   or a boundary condition. `θ = 0` recovers the Version 51 estimate with the
   same constant and rate; `θ = 1` and `r = ∅` are exact identities with the
   Gibbs expectation. `0 ≤ Cf` is derived, not assumed. The theorem bounds the
   deviation for one `θ`; it does not assert monotonicity in `θ` or any
   infinite-volume statement. Details, endpoints, the six gates and the
   CI/merge record: [`docs/stone52/RESULTS.md`](docs/stone52/RESULTS.md).

5. **Stone 53 (Version 53, GitHub Release `zenodo-v53`, Zenodo DOI 10.5281/zenodo.22750453) — Lipschitz stability of
   the damped functional in the damping parameter.**
   `LatticeGauge.abs_activityDampedExpectation_sub_activityDampedExpectation_le_local_exp_decay`
   (`Phase3/LatticeGauge/ActivityDampingLipschitz.lean`): for
   `F(θ) = activityDampedExpectation f s r θ` and two damping parameters
   `θ, θ′ ∈ [0, 1]`,

   ```
   |F(θ) − F(θ′)|
       ≤ |θ − θ′| · Cf · exp(−n/2) · [exp(8·D_s/113) + exp(4·D_s/113)]
       ≤ |θ − θ′| · (2 · Cf) · exp(8 · D_s / 113) · exp(−n / 2),
   ```

   the same constant as Version 52, now as a Lipschitz constant uniform in
   `θ`, `θ′` and `r`. Hypotheses: the small-β regime, `χ` bounded and
   measurable, `f` measurable with `|f| ≤ Cf` (`0 ≤ Cf` derived), and
   `WalkBarrierSeparated s r n`; **no `DependsOnlyOn f s`** is needed between
   the two functionals (without it, `s` is a parameter of the functional, not
   asserted to be a support of `f`); the exact ledger behind the estimate needs
   neither measurability, nor a majorant, nor separation; `DependsOnlyOn f s`
   enters only when `F(1)` is identified with the Gibbs expectation (endpoint
   `θ′ = 1`, which recovers the Version 52 estimate). Endpoints: `θ = θ′`
   (difference 0), `θ′ = 0` (distance to the Version 51 functional with the
   factor `θ`), `r = ∅` (exact identity for all real `θ, θ′`). Not asserted:
   monotonicity in `θ`, a derivative in `θ`, a second Gibbs measure, or any
   infinite-volume statement. Details, the two modules and the CI/merge record:
   [`docs/stone53/RESULTS.md`](docs/stone53/RESULTS.md).

6. **Stone 54 (Version 54, GitHub Release `zenodo-v54`, Zenodo DOI 10.5281/zenodo.22767474) — the same Lipschitz
   stability with the connector column at κ = 2.**
   `LatticeGauge.abs_activityDampedExpectation_sub_activityDampedExpectation_le_local_exp_decay_refined`
   (`Phase3/LatticeGauge/ActivityDampingLipschitzRefined.lean`): under exactly
   the hypotheses, interval and rate of Stone 53,

   ```
   |F(θ) − F(θ′)|
       ≤ |θ − θ′| · Cf · exp(−n/2) · [exp(6·D_s/113) + exp(4·D_s/113)]
       ≤ |θ − θ′| · (2 · Cf) · exp(6 · D_s / 113) · exp(−n / 2),
   ```

   the prefactor of the first exponential going from `exp(8·D_s/113)` to
   `exp(6·D_s/113)`: the scalar bound `|e^x − e^y| ≤ e^q·|x − y|` for
   `x, y ≤ q` (from Mathlib's `Real.add_one_le_exp`) closes the connector
   column through the budget (1/2, 2), admissible since 1/2 + 16/113 ≤ 1,
   while the ledger and the bridge column of Stone 53 are reused intact. The
   Stone 53 estimate is recovered from the refined one as a corollary. No
   optimality or priority is claimed for the constant; the comparison of the
   constants is a comparison of bounds, not of the actual deviation
   (equality of the complete constants when `Cf = 0` or `D_s = 0`). Details,
   the module, the review records and the CI/merge record:
   [`docs/stone54/RESULTS.md`](docs/stone54/RESULTS.md).

7. **Stone 55 (Version 55, GitHub Release `zenodo-v55`, Zenodo DOI 10.5281/zenodo.22850085) — the same
   stability under a profile of activity factors, one per polymer.**
   `LatticeGauge.abs_profileExpectation_sub_profileExpectation_le_local_exp_decay`
   (`Phase3/LatticeGauge/ActivityProfileDampingStability.lean`): the scalar
   `θ` of Stones 52–54 is replaced by a profile `a : Polymer N → ℝ`, the
   activity of a polymer touching `r` being multiplied by `a η` and the
   others left unchanged (values of `a` outside `r` are never read). For two
   profiles `a, a′` with values in `[0, 1]` and a majorant `δ ≥ 0` of
   `|a η − a′ η|` on the polymers touching `r`, under the hypotheses, rate and
   regime of Stone 54,

   ```
   |F(a) − F(a′)|
       ≤ δ · Cf · exp(−n/2) · [exp(6·D_s/113) + exp(4·D_s/113)]
       ≤ δ · (2 · Cf) · exp(6 · D_s / 113) · exp(−n / 2),
   ```

   with `δ` in the place of `|θ − θ′|`, no `δ ≤ 1`, no `DependsOnlyOn f s` in
   the comparison of two profiles, `0 ≤ Cf` derived, and nothing divided by
   `δ`. The route is that of Stone 54: the product weights of the profile in
   place of the powers of `θ` (a telescoping lemma in `[0, 1]` gives the count
   bounds, tuple repetitions counted by position), the exact two-profile
   ledger with the plus sign on the bridges, the barrier bound of the exponent,
   the κ = 2 control on the connector column (budget (1/2, 2)) and the κ = 1
   bridge column (budget (7/8, 1)), erosion by the natural truncated
   subtraction. Constant profiles give back the Stone 54 estimate as an
   application, without circularity; the zero profile is the Stone 51
   restricted functional with no hypothesis, the unit profile is the Gibbs
   expectation under `DependsOnlyOn f s`, and `r = ∅` gives `F(a) = F(a′)` for
   arbitrary real profiles. Not asserted: a new Gibbs measure, a boundary
   condition, a per-link profile, monotonicity or differentiability in the
   profile, optimality or priority, or any infinite-volume statement.
   Details, the two modules, the audit records and the CI/merge record:
   [`docs/stone55/RESULTS.md`](docs/stone55/RESULTS.md).

8. **Stone 56 (Version 56, GitHub Release `zenodo-v56`, Zenodo DOI 10.5281/zenodo.22949184) — the same
   stability with the separation localized on the region where the profile
   changes, a common damping background preserved elsewhere.**
   `LatticeGauge.abs_profileExpectation_sub_profileExpectation_le_local_exp_decay_localized`
   (`Phase3/LatticeGauge/ActivityProfileDampingLocality.lean`): the damping
   region `R` stays in the functional, the weights and the exponents
   (`F_R(a) = profileExpectation μm β χ f s R a`, effective factors
   `b = touchFactor R a`, `b′ = touchFactor R a′`), while the separation refers
   to a region `r` that localizes the change: for profiles `a, a′` with values
   in `[0, 1]`, `b = b′` outside `r`, `|b − b′| ≤ δ` on `r` (`δ ≥ 0`) and
   `WalkBarrierSeparated s r n`, under the regime, measurability and majorant
   hypotheses of Stone 55,

   ```
   |F_R(a) − F_R(a′)|
       ≤ δ · Cf · exp(−n/2) · [exp(6·D_s/113) + exp(4·D_s/113)]
       ≤ δ · (2 · Cf) · exp(6 · D_s / 113) · exp(−n / 2),
   ```

   the Stone 54/55 constant, rate and regime. Not required: any separation of
   `s` from `R`, `r ⊆ R`, a unit background outside `r`, `δ ≤ 1`,
   `DependsOnlyOn f s`; nothing is divided by `δ`; `0 ≤ Cf` is derived. A
   common damping background outside `r`, near `s` included, is preserved in
   the products, the coefficients and the functional; the cancellation
   localizes the difference and the bound is uniform in that background. The
   route is that of Stone 55 with the localization inserted at the level of
   the effective factors: families and tuples avoiding `r` have equal (not
   unit) weights; a localized difference coefficient with the direct identity
   from the expansion (orientation `A′ − A`) and its domination; the series
   identity with the KP hypothesis transported with `R`; the eroded bound
   from the separation of `s` and `r` only; the κ = 2 control of Stone 54;
   the localized ledger with the plus sign on the bridge correction; the
   connector column at budget (1/2, 2) and the bridge column at κ = 1, budget
   (7/8, 1), through a two-region interface of the profile bridge first
   moment. Equal effective factors give `F_R(a) = F_R(a′)` exactly for
   arbitrary real profiles; `r = ∅` under the same hypothesis is that case;
   with `R := r` the Stone 55 statement is recovered as an application (the
   published Stone 55 capstone is not used). Not asserted: a new Gibbs measure,
   a boundary condition, a per-link profile, a Gibbs identification under a
   non-unit background, monotonicity or differentiability in the profile, a
   minimal change region, optimality or priority, or any infinite-volume
   statement. Details, the module, the audit records and the CI/merge record:
   [`docs/stone56/RESULTS.md`](docs/stone56/RESULTS.md).

9. **Stone 57 (Version 57, GitHub Release `zenodo-v57`, Zenodo DOI 10.5281/zenodo.23305142) — the
   localized estimate of Stone 56 composed over a finite family of change
   regions, each with its own separation and intensity majorant.**
   `LatticeGauge.abs_profileExpectation_sub_profileExpectation_le_multiregion`
   (`Phase3/LatticeGauge/ActivityProfileDampingMultiRegion.lean`): with the
   damping region `R` kept in the functional, for a finite family
   `r : Fin m → Set (Link N)`, `n : Fin m → ℕ`, `δ : Fin m → ℝ` (`m = 0`
   included, regions allowed to overlap), profiles `a, a′` with values in
   `[0, 1]`, `δ i ≥ 0`, `WalkBarrierSeparated s (r i) (n i)` for each `i`, and
   the cover hypothesis `hcover` — every polymer whose effective factors
   `b = touchFactor R a`, `b′ = touchFactor R a′` differ touches some `r i`
   with `|b − b′| ≤ δ i` for that same `i` — under the regime, measurability
   and majorant hypotheses of Stone 56, with `B = ∑ i, δ i · exp(−(n i)/2)`,

   ```
   |F_R(a) − F_R(a′)|
       ≤ Cf · [exp(6·D_s/113) + exp(4·D_s/113)] · B
       ≤ (2 · Cf) · exp(6 · D_s / 113) · B,
   ```

   the Stone 54–56 constant and regime, the single cost `δ·exp(−n/2)` of
   Stone 56 replaced by the finite sum of the individual costs. Not required:
   an `owner` in the signature, `m > 0`, disjointness of the regions,
   `r i ⊆ R`, a separation of `s` from `R`, a unit background, `δ i ≤ 1`,
   `DependsOnlyOn f s`; nothing is divided by any amplitude or factor;
   `0 ≤ Cf` is derived; no factor of `m` or of the volume enters outside the
   sum. The route is a composition derived from Stone 56: an owner built from
   `hcover` by classical choice (at most one index per polymer), intermediate
   profiles by coordinate substitution (a coordinate switches only at the
   step of its owner, even when it touches other regions), the Stone 56
   hypotheses verified at each step, equality of the effective factors at the
   last profile (not of the raw profiles), finite telescoping and the
   published Stone 56 two-term estimate at each step. One region recovers the
   Stone 56 statement by application (a compatibility check, not an
   independent proof of Stone 56, which the chain consumes); an empty family
   under the cover gives exact equality with no analytic hypothesis. Not
   asserted: a universal improvement over a single region, an optimal owner
   or sum, a new decay exponent, optimality or priority, or any
   infinite-volume statement. Details, the module, the audit, review and
   execution records and the CI/merge record:
   [`docs/stone57/RESULTS.md`](docs/stone57/RESULTS.md).

10. **Stone 58 (Version 58, GitHub Release `zenodo-v58`, Zenodo DOI 10.5281/zenodo.23439473) — the
    composition of Stone 57 under an additive cover of the effective changes:
    the regions a polymer touches share the cost of its change.**
    `LatticeGauge.abs_profileExpectation_sub_profileExpectation_le_additive_cover`
    (`Phase3/LatticeGauge/ActivityProfileDampingAdditiveCover.lean`): with the
    same objects, family, profiles in `[0, 1]`, `δ i ≥ 0`,
    `WalkBarrierSeparated s (r i) (n i)` and analytic hypotheses as Stone 57,
    the cover `hcover` is replaced by the **additive cover**

    ```
    ∀ η, |touchFactor R a η − touchFactor R a′ η|
        ≤ ∑ i : Fin m, if typedTouchesSupport η (r i) then δ i else 0,
    ```

    under which, with `B = ∑ i, δ i · exp(−(n i)/2)`,

    ```
    |F_R(a) − F_R(a′)|
        ≤ Cf · [exp(6·D_s/113) + exp(4·D_s/113)] · B
        ≤ (2 · Cf) · exp(6 · D_s / 113) · B,
    ```

    exactly the constant, rate and regime of Stone 57. The change of each
    polymer no longer has to be paid by a single region: the Stone 57 cover
    implies the additive one (so both Stone 57 estimates are recovered by
    specialization), and the converse fails on a parametric witness (budgets
    `1/4, 1/4`, a change `1/2` on a polymer touching both regions). Not
    required: an owner or an amplitude decomposition supplied by the user,
    `m > 0`, disjointness, `r i ⊆ R`, a separation of `s` from `R`, a unit
    background, `δ i ≤ 1`, `DependsOnlyOn f s`; nothing is divided by any
    budget, accumulated capacity or difference of profiles (only by the fixed
    constants 2, 113 and 40000 of the exponents and the regime); `0 ≤ Cf` is
    derived; no factor of `m` or of the volume enters outside the sum. The
    route: a truncated scalar move towards the target profile with the prefix
    capacities of the regions as intermediate profiles (a polymer may move at
    several steps), the published Stone 56 two-term estimate at every step,
    the finite telescoping of Stone 57, saturation at the last profile
    (equality of effective factors, not of raw profiles) and the Stone 57
    reduction to the compact form; the Stone 57 capstone is not used. One
    region recovers the Stone 56 bound; the empty family and zero budgets
    give exact equality with no analytic hypothesis. The gain is on the
    hypothesis, with the same right-hand side `B`: no universal numerical
    improvement, optimal sum or order of the steps, new exponent, optimality
    or priority, monotonicity of the functional, or any infinite-volume
    statement is asserted. Details, the module, the audit and review records
    and the CI/merge record: [`docs/stone58/RESULTS.md`](docs/stone58/RESULTS.md).

11. **Stone 59 (integrated on `main` at `1dab07ab…`; Version 59, tag `zenodo-v59`, GitHub Release of 2026-10-31, Zenodo DOI 10.5281/zenodo.23697327) — the
    Stone 58 estimate with the cost of the additive cover minimized over the
    admissible budgets of a fixed family of regions, the minimum attained.**
    `LatticeGauge.abs_profileExpectation_sub_profileExpectation_le_optimal_cover`
    (`Phase3/LatticeGauge/ActivityProfileDampingOptimalCover.lean`): with the
    same objects, a fixed family `r : Fin m → Set (Link N)` with scales
    `n : Fin m → ℕ`, profiles in `[0, 1]`, `WalkBarrierSeparated s (r i) (n i)`
    and the analytic hypotheses of Stone 58, call a budget `δ : Fin m → ℝ`
    **admissible** when `δ i ≥ 0` and it is an additive cover of the effective
    changes (the Stone 58 hypothesis), and let

    ```
    B(δ) = ∑ i, δ i · exp(−(n i)/2),      B* = min { B(δ) : δ admissible }.
    ```

    Under `Reaches R r a a′` (every polymer whose effective factor changes
    touches some `r i`; equivalent, under the profile bounds, to the existence
    of an admissible budget, with the unit budget as witness),

    ```
    |F_R(a) − F_R(a′)|
        ≤ Cf · [exp(6·D_s/113) + exp(4·D_s/113)] · B*
        ≤ (2 · Cf) · exp(6 · D_s / 113) · B*,
    ```

    exactly the constant, rate and regime of Stones 54–58. The minimum is
    **attained**: clipping a budget at `1` keeps it admissible and does not
    increase its cost, so the feasible set `[0, 1]^m ∩ {additive cover}`,
    compact (an intersection of the box with closed constraints) and non-empty
    under `Reaches`, carries a minimizer of the continuous cost that is a
    minimizer among **all** admissible budgets, coordinates greater than `1`
    included; `optimalBudget` is that minimizer by classical choice and
    `minCost` (`B*`) its cost, both carrying the profile bounds and `Reaches`
    in their types. The minimum **value** is unique and independent of the
    minimizer; the minimizing **vector** is not (two distinct minimizers with
    equal scales are exhibited); `B* ≥ 0`, and `B* = 0` exactly when all
    effective factors coincide (raw values ignored off `R` play no role).
    The optimal bound is at most the Stone 58 bound of every admissible
    budget (`optimal_two_terms_le_additive_two_terms`,
    `optimal_compact_le_additive_compact`, with `0 ≤ Cf` derived), and both
    Stone 58 statements are recovered from the optimal ones (`…_of_optimal`:
    a compatibility check, not an independent proof of Stone 58, whose two
    estimates are the input); `m = 0` under `Reaches` and `B* = 0` give exact
    equality through the Stone 56 identity, `R = ∅` gives `Reaches` for
    arbitrary real profiles. Not required: a minimizer, a budget or a
    decomposition supplied by the user, `m > 0`, disjointness, `r i ⊆ R`, a
    separation of `s` from `R`, a unit background, `δ i ≤ 1` on the budgets
    compared, `DependsOnlyOn f s`; nothing is divided by any budget, cost or
    difference of profiles. The optimization is of the **cost of the budgets**
    for a fixed family and fixed scales — not of the geometry of the regions,
    the scales, the actual deviation of the functional or a universal
    constant; classical choice gives existence, not a numerical algorithm,
    and no linear-programming duality is formalized; strict improvements of
    the cost are exhibited on particular witnesses (`B* = (1/2)·e^{−2} <
    1/4 + (1/4)·e^{−2}` against the budget `(1/4, 1/4)` on a change `1/2`
    with scales `(0, 4)`), and no universal strict improvement, optimal
    constant, monotonicity of the functional, uniqueness of the minimizer,
    bibliographic priority or infinite-volume statement is asserted. Details,
    the module, the audit and review records and the CI/merge record:
    [`docs/stone59/RESULTS.md`](docs/stone59/RESULTS.md).

12. **Stone 60 (integrated on `main` at `58eb3d1b…`; Version 60, tag `Zenodo-v60`, GitHub Release of 2026-11-23, Zenodo DOI 10.5281/zenodo.24466952) — the
    Stone 59 optimal cost as a pseudometric on each component of profiles
    that reach one another, and the functional as a Lipschitz map for it.**
    `LatticeGauge.ActivityProfileOptimalGeometry.instPseudoMetricSpace`,
    `…optimalDist_eq_zero_iff`, `…minCost_triangle`,
    `…lipschitzWith_functional`, `…functional_eq_of_dist_eq_zero`
    (`Phase3/LatticeGauge/ActivityProfileDampingOptimalGeometry.lean`): with
    `R`, the family `r : Fin m → Set (Link N)` and the scales `n : Fin m → ℕ`
    fixed, `Reaches R r` is an equivalence relation (equality of the
    effective factors on the polymers that touch no region); admissible
    budgets transport along symmetry and add along a path, with additive
    cost; hence the optimal cost `B*` is symmetric, zero on the diagonal and
    satisfies `B*(a, c) ≤ B*(a, b) + B*(b, c)` — the sum of the two optimal
    budgets is **admissible** for the endpoints even where a coordinate
    exceeds `1` (`Admissible` has no upper bound and `minCost_le_budget`
    compares with every admissible budget), and it is **not** claimed
    optimal. For an arbitrary reference `aref`, `ProfileComponent R r n aref`
    (profiles in `[0, 1]` reached from `aref`) carries a `PseudoMetricSpace`
    instance with `dist = B*` definitionally; **`dist x y = 0` iff the
    effective factors of `x` and `y` coincide on every polymer** — distinct
    raw profiles can be at distance `0`, which is why it is a pseudometric
    and not a metric; the distance does not depend on the reference. Under
    exactly the analytic hypotheses of Stone 59, `x ↦ F_R(x)` is
    `LipschitzWith K₂` and `LipschitzWith K` for

    ```
    K₂ = Cf · [exp(6·D_s/113) + exp(4·D_s/113)],      K = (2 · Cf) · exp(6·D_s/113),
    ```

    the two Stone 59 constants exactly (coercions by `rfl`, `0 ≤ Cf`
    derived), hence uniformly continuous and continuous for this
    pseudometric, with the polygonal and chain bounds; **zero distance gives
    exact equality of the functional by the algebraic route** (the Stone 56
    identity, no regime, no separation), whereas the Lipschitz bounds use
    the small-β regime; the two Stone 59 estimates are recovered through the
    new interface (a compatibility check, Stone 59 being the input). No
    numerical improvement, metric on raw profiles, quotient, completeness,
    product or uniform topology, extension to pairs without reach, duality,
    algorithm, monotonicity or infinite-volume statement is claimed.
    Details, the module, the audit and review records and the CI/merge
    record: [`docs/stone60/RESULTS.md`](docs/stone60/RESULTS.md).

13. **Version 61 (tag `zenodo-v61`, DOI `10.5281/zenodo.24659882`) — the
    metric quotient of a reach component by the Stone 59 optimal cost, and
    the descent of the functional to it.**
    `LatticeGauge.ActivityProfileOptimalQuotient.toClass_eq_iff`,
    `…dist_toClass`, `…classFunctional_toClass`, `…lipschitzWith_classFunctional`
    (`Phase3/LatticeGauge/ActivityProfileDampingOptimalQuotient.lean`): on one
    fixed component `ProfileComponent R r n aref` of Stone 60, `ProfileClass`
    is Mathlib's `SeparationQuotient` by zero distance. **Two representatives
    are in the same class if and only if their effective factors coincide on
    every polymer**; raw profiles differing off `R` represent the same class.
    The quotient carries Mathlib's `MetricSpace` — a metric, zero distance
    being equality — and **the distance of two classes is exactly the optimal
    cost of any representatives**, the Stone 59 `minCost`; classes are
    distinct exactly when that cost is positive. The functional descends to
    the classes by the Stone 60 algebraic identity, with no small-β regime,
    separation, majorant or measurability of `f` and `χ` in the definition
    (only the lattice, group and measurable-space data needed to formulate
    it), and evaluates on representatives. Under the Stone 60 hypotheses
    (finite volume, `0 ≤ β ≤ 1/40000`, measurability and majorants,
    separation of `s` from each region at its scale) the descended
    functional is `LipschitzWith` for

    ```
    K₂ = Cf · [exp(6·D_s/113) + exp(4·D_s/113)],      K = (2 · Cf) · exp(6·D_s/113),
    ```

    the two Stone 59/60 constants exactly, hence uniformly continuous and
    continuous for the quotient metric; both Stone 60 estimates on
    representatives are recovered (a compatibility of types, Stone 60 being
    the input). The generic metric is Mathlib's; the contribution is the
    concrete identification of the classes, the evaluation on
    representatives and the transport of the two estimates. Equality of the
    value of one observable does not identify the classes in general. No
    numerical improvement, completeness, comparison across components,
    extension to pairs without reach, infinite-volume statement or mass gap
    is claimed. Details, the module, the audit and review records and the
    CI/merge record: [`docs/stone61/RESULTS.md`](docs/stone61/RESULTS.md).

14. **Stone 62 (integrated on `main` at `43fc31fc…`, not deposited) —
    periodic return and the characterization of the lattice mass-gap
    predicate.** `LatticeGauge.TorusPeriodicity.hasLatticeMassGap_iff`
    (`Phase3/LatticeGauge/TorusPeriodicity.lean`): the published predicate
    `HasLatticeMassGap` of `Translation.lean` is **not** redefined. On the
    torus of extent `N > 0`, `(translate d)^[N] U = U`, so the connected
    correlation `c(k)` of each observable pair quantified in the predicate
    satisfies `c(k + jN) = c(k)` for all natural `k`, `j`; the predicate's
    prefactor `Cc` may depend on the site, the path and the direction but
    not on `k`, and `p` ranges over all lists of steps, closed or not. Hence
    **`HasLatticeMassGap μm β χ m ↔ 0 < m ∧` every quantified correlation
    vanishes**: for `m > 0` the bound shrinks along each progression and
    forces `c(k) = 0` for every residue; conversely `Cc = 0` serves. A
    strictly positive variance of one quantified Wilson observable refutes
    the predicate in that instance for every `m`
    (`not_hasLatticeMassGap_of_variance_pos`), by the periodic return, not
    by the value at `k = 0` alone. No small-β hypothesis; only the Gibbs
    expectation's data `[Group G] [MeasurableSpace G]`, `μm`.

15. **Stone 62 — the two-sign witness.**
    `LatticeGauge.SignWitness.not_hasLatticeMassGap_signs`
    (`Phase3/LatticeGauge/SignWitness.lean`): for the uniform law on
    `ℤˣ = {−1, 1}`, `β = 0`, the sign character `signChar`, `N ≥ 2` and the
    elementary square loop at any site, the predicate fails for every `m`
    (and `not_hasLatticeMassGap_signs_four` for `N = 4` at the origin).
    Negating the sign on one link preserves the product measure and flips
    the sign of the square (multiplicative inversion, by contrast, fixes
    `±1`); mean `0`, second moment `1`, variance `1`, `c(jN) = 1` at every
    full turn (`c(0) = c(4) = 1` for `N = 4`). `N ≥ 2` is used for the mean,
    not for the pointwise identity of the squared value. Not generalized to
    other groups, observables or `β`; an obstruction to that predicate in
    that instance, not a counter-example to a physical mass gap.

16. **Stone 62 — uniform bound for the shifted square up to and including
    the half-turn.**
    `LatticeGauge.ShiftedSquareSeparation.abs_truncatedCorrelation_sqLoop_le_uniform`
    (`Phase3/LatticeGauge/ShiftedSquareSeparation.lean`): for the elementary
    square in the (0,1) plane at a site `x` and its copy shifted `k` steps in
    direction 2, the supports are disjoint for `0 < k < N`, and for `2k ≤ N`
    the geometric lemma gives `WalkBarrierSeparated` with the natural
    parameter `k − 1`, neither disjointness nor separation being a
    hypothesis. Under `1 ≤ k`, `2k ≤ N` (half-turn included), `N` non-zero,
    `0 ≤ β ≤ 1/40000`, `χ` real measurable with `|χ| ≤ 1` and the measure,
    group and instance hypotheses exactly as in the type, each support
    having at most four links (`D ≤ 8`), the Version 50 bound gives

    ```
    |c(k)| ≤ 3 · exp(48/113) · exp(−(k − 1)/2),
    ```

    the prefactor independent of `N`, `x` and `k` in that domain. Not a
    monotonicity statement in `k`; not extended to all `k`, to arbitrary
    loops, to convergence in `N` for fixed `k`, to a thermodynamic or
    continuum limit or to the Clay problem; the exponent is `−(k − 1)/2`,
    not `−k/2`, and optimality of `k − 1` is not claimed. Nothing of the
    later "common window" essays is part of Stone 62. Details, the modules,
    the audit and review records and the CI/merge record:
    [`docs/stone62/RESULTS.md`](docs/stone62/RESULTS.md).

17. **Stone 63 (integrated on `main` at `45951349…`, not deposited) —
    finite comparison of the connected correlation between two volumes.**
    `LatticeGauge.SquareCorrelation.abs_c_sub_c_le`
    (`Phase3/LatticeGauge/SquareCorrelationComparison.lean`): with `c_L(k)`
    the Stone 62 connected correlation of the elementary 0–1 square at the
    origin and its translate by `k` steps in direction 2 (both faces on the
    same configuration; `c = p − u²` by translation invariance), for
    `M ≤ N`, `1 ≤ k` and `2R + k + 2 ≤ M`, under `0 ≤ β ≤ 1/40000`, `χ`
    measurable with `|χ| ≤ 1` and the instances of the Version 50–51
    theorems,

    ```
    |c_M(k) − c_N(k)| ≤ K · exp(−(R + 1)/2),      K = 4·exp(64/113) + 8·exp(32/113).
    ```

    The proof compares observables that agree on a common window of links.
    Set the activities of polymers touching its exterior to zero. The
    Version 51 restricted functional then has **the same value** on both
    tori (`ActivityWindow.activityRestrictedExpectation_transport`, for
    arbitrary `β` and `χ`, with window origins off the seam). This does not
    embed one torus in the other. The box window `[0, B]^4` with
    `B = 2R + max 1 k` and `B + 2 ≤ L` separates the two squares from its
    exterior with walk parameter `R + 1` (`SquareWindow.boxSeparated`, the
    step across the seam included); the Version 51 stability bound in each
    volume controls one square (`4·exp(32/113)`) and the product of the
    two repositioned loops on the same configuration (`4·exp(64/113)`,
    with at most eight links in the union of their supports). The
    right-hand side does not depend on `k`, `M` or `N`; the window condition
    is not the half-turn condition.

18. **Stone 63 — the uniform range.**
    `LatticeGauge.SquareCorrelation.abs_c_sub_c_le_uniform`: for `M ≤ N`
    and `4R + 3 ≤ M`, the same bound holds simultaneously for every `k`
    with `1 ≤ k` and `2k ≤ M`. Results 17 and 18 do not have the same
    hypotheses. In the two-sign example at `β = 0`, for `M ≥ 2` the shift
    `k = M` gives `c_M(M) = 1` and `c_{2M}(M) = 0` (a check on paper).
    The difference stays at one as `M` grows. This rules out a Cauchy
    estimate tending to zero uniformly over **all** shifts in general.
    It does not establish that the half-turn cutoff is necessary or optimal.

19. **Stone 63 — convergence of correlations along all positive side lengths.**
    `LatticeGauge.SquareCorrelation.tendsto_cseq`, with `cauchySeq_cseq`,
    `cinf` and `cinf_unique` (`Phase3/LatticeGauge/SquareCorrelationLimit.lean`):
    for each fixed `k ≥ 1`, the sequence `c_{n+1}(k)` over **all** positive
    extents is Cauchy in `ℝ` — the margin `R` is chosen from the tolerance
    before the two extents, through `exp(−(R+1)/2) ≤ 2/(R+3)` and Result 18
    — and converges to a real number `c∞(k)`, the unique limit of that
    sequence. The definition of `c∞` requires `1 ≤ k`; the finite-volume
    correlation `c_L(0)` is still defined.

20. **Stone 63 — the finite-volume error.**
    `LatticeGauge.SquareCorrelation.abs_c_sub_cinf_le`: for `4R + 3 ≤ M`,
    `1 ≤ k` and `2k ≤ M`,

    ```
    |c_M(k) − c∞(k)| ≤ K · exp(−(R + 1)/2),
    ```

    by letting `N → ∞` in Result 18 with `M` and `k` fixed; the same margin
    controls the whole half-turn range of `M`. External tests (not theorems
    of the tree) instantiate it: for every `ε > 0` the threshold
    `M₀ = 4R + 3` is independent of `k` once `K·exp(−(R+1)/2) < ε`.
    The constructor checked absolute error below `1/100` for `M = 59` and
    `1 ≤ k ≤ 29`. QA1 extended the check to all `M ≥ 59` and `1 ≤ k ≤ ⌊M/2⌋`.

21. **Stone 63 — the Stone 62 bound in the limit.**
    `LatticeGauge.SquareCorrelation.abs_cinf_le`: for `k ≥ 1`,

    ```
    |c∞(k)| ≤ 3 · exp(48/113) · exp(−(k − 1)/2),
    ```

    the bound of Result 16 passed to the limit along the tail `L ≥ 2k`; the
    unit in the exponent is kept and no optimality is claimed. Not
    asserted: an infinite-volume Gibbs state or measure, uniqueness of a
    state, convergence uniform over all shifts or for arbitrary loops, a
    continuum limit, a spectral gap, any statement about
    `HasLatticeMassGap`. Details, the modules, the audit and review records
    and the CI/merge record:
    [`docs/stone63/RESULTS.md`](docs/stone63/RESULTS.md).

22. **Stone 64 (integrated on `main` at `57fb4260…`, docstring corrected at
    `0bc42ed…`, not deposited) — finite comparison of the means of a bounded
    local observable between two volumes.**
    `LatticeGauge.LocalLimit.abs_A_sub_A_le`
    (`Phase3/LatticeGauge/LocalWindowComparison.lean`): let `Ω G = ZLink → G`
    be the configurations of the infinite lattice (`ZLink = ℤ⁴ × Dir`, with
    its product σ-algebra), `f : Ω G → ℝ` measurable with `|f| ≤ C`
    (`0 ≤ C`), depending only on a finite set `s` of links whose origins lie
    in the box `[−d, d]⁴` (`IsLocal f s C`, `InBoxZ d`), and `A_L f` its
    Gibbs mean on the torus of extent `L` evaluated on the periodic
    extension of the configuration (`A μm L β χ f = gibbsExpectation (f ∘
    per L)`, `per L U = U ∘ qLink L`). The link map `qLink L` can identify
    distinct links. In contrast, the extension `per L` retains the whole
    torus configuration: restrict it to one period to recover `U`. For
    `M ≤ N` and `2(R + d) + 2 ≤ M`, under `0 ≤ β ≤ 1/40000`, `χ` measurable
    with `|χ| ≤ 1` and the instances of the Version 50–51 theorems,

    ```
    |A_M f − A_N f| ≤ 4 · C · exp(8 |s| / 113) · exp(−(R + 1)/2).
    ```

    The constant counts the links read, not the window: recentring by
    `R + d` places the projected support in the Stone 63 box window at depth
    `≥ R + 1` (`sL_separated`), where the cast between the two tori is exact
    (`castLink_jLink`; it is **false** through the seam before recentring,
    an external control), the Stone 63 transport gives the equality of the
    two restricted functionals for every `β`, `χ` (`restricted_g_eq`), and
    the Version 51 bound is applied once in each volume. The Stone 63
    constant `4·exp(64/113) + 8·exp(32/113)` is the case of two squares
    treated by two comparisons.

23. **Stone 64 — convergence of the whole sequence of means.**
    `LatticeGauge.LocalLimit.tendsto_Aseq`, with `cauchySeq_Aseq`, `ω` and
    `ω_unique` (`Phase3/LatticeGauge/LocalExpectationLimit.lean`): under the
    hypotheses of Result 22 on `f`, `s`, `d`, `β`, `χ`, the sequence
    `A_{n+1} f` over **all** positive extents is Cauchy in `ℝ` — `R` chosen
    from the tolerance before the two extents, through
    `exp(−(R+1)/2) ≤ 2/(R+3)` and Result 22 — and converges to
    `ω μm β χ f`, the unique limit of that sequence. `ω` is defined for
    **every** `f` by `limUnder` (a total definition); the convergence is a
    theorem under these hypotheses. The definition alone does not imply
    convergence. Some identities, including Result 26, hold more generally.

24. **Stone 64 — the finite-volume error.**
    `LatticeGauge.LocalLimit.abs_A_sub_ω_le`: for `2(R + d) + 2 ≤ M`, under
    the hypotheses of Result 22,

    ```
    |A_M f − ω f| ≤ 4 · C · exp(8 |s| / 113) · exp(−(R + 1)/2),
    ```

    by letting `N → ∞` in Result 22 with `M` fixed; the constant does not
    double. External tests (not theorems of the tree) instantiate it: for
    `C ≤ 1`, `|s| ≤ 8`, `R = 14` and `M ≥ 2(d + 14) + 2` the absolute error
    is below `1/100` (the constructor, by exact rational arithmetic; for the
    square at the origin from `M ≥ 32`); for `|s| ≤ 4`, `C ≤ 1`, radius `1`,
    `M ≥ 32` it is below `3/1000` (QA1).

25. **Stone 64 — one threshold for a class of observables.**
    `LatticeGauge.LocalLimit.exists_M0`: fix the model, the box radius `d`, a
    bound `n` on `|s|`, a bound `C₀ ≥ 0` on `C` and `ε > 0`; then there is
    `M₀` such that for **every** `f`, `s`, `C` with `IsLocal f s C`,
    `|s| ≤ n`, `C ≤ C₀`, `s` in the box of radius `d`, and every `M ≥ M₀`,
    `|A_M f − ω f| < ε`. The threshold (`2(R + d) + 2`) is uniform over the
    observable but depends on the geometry of the class: without a bound on
    the diameter no threshold works for `|s| ≤ 8`, `C ≤ 1` (an obstruction
    by two squares in the QA1's tests and by two links in Kimi's reading, both
    external); no optimality of the threshold or of its form is claimed. The
    quantifier order is `(d, n, C₀, ε) → M₀ → (f, s, C) → M`.

26. **Stone 64 — translation invariance of the means and of the limit, for
    every vector of `ℤ⁴`.** `LatticeGauge.LocalLimit.A_Tf` and
    `LatticeGauge.LocalLimit.ω_Tf`: with `(Tf v f) U = f (fun (z, i) => U (z + v, i))` the
    observable translated by `v ∈ ℤ⁴`, `A μm L β χ (Tf v f) = A μm L β χ f`
    and `ω μm β χ (Tf v f) = ω μm β χ f` for **every** `v`, `β`, `χ` and `f`,
    with only the structural instances of the statements (`Group`,
    `MeasurableSpace`, `μm` with `SigmaFinite`) and no analytic hypothesis:
    the periodic extension intertwines the torus translation with the step
    `e i` of `ℤ⁴`, the Gibbs expectation is translation invariant, an
    induction over `ℤ` and the decomposition of `v` on the four unit vectors
    do the rest; the two sequences coincide term by term. On local
    observables in boxes, in the regime, `ω` is also additive, homogeneous,
    positive, normalized (`ω 1 = 1`, which needs no small-β bound), bounded
    (`|ω f| ≤ C`) and monotone (`ω_add`, `ω_smul`, `ω_const`, `ω_one`,
    `ω_nonneg`, `abs_ω_le`, `ω_mono`); these are identities about `ω`, not
    the invariance of a measure, none being constructed.

27. **Stone 64 — the Stone 63 covariance recovered.**
    `LatticeGauge.LocalLimit.ω_fZ_corr`, with `A_fZ_corr`
    (`Phase3/LatticeGauge/LocalSquareCorrelation.lean`): with `fZ χ x` the
    elementary square at `x ∈ ℤ⁴` read through `χ`, its pull-back is the
    Version 62 square loop at the projected site. Locality with bound `1`
    uses measurable group operations and measurable `χ` with `|χ| ≤ 1`.
    The finite identity holds for every positive `L` and every `β`, `χ`, `k`:
    `A_L (fZ 0 · fZ (k e₂)) − A_L (fZ 0) · A_L (fZ (k e₂)) = c_L(k)`, the
    Stone 63 connected correlation (the product on the **same**
    configuration; at `k = 0` the finite-volume variance in the regime), and in the regime,
    for `k ≥ 1`, `ω (fZ 0 · fZ (k e₂)) − ω (fZ 0) · ω (fZ (k e₂)) = c∞(k)`,
    the Stone 63 limit `cinf`. The definition of `cinf` takes `1 ≤ k` and is
    not extended to `k = 0`. In the two-sign example at `β = 0`, `ω (fZ) = 0`
    and `ω (fZ · fZ) = 1`: the limit variance of the single square is `1`,
    and `ω` is not multiplicative (`ω_sign_zero`, `ω_sign_sq`, `ω_sign_var`).

28. **Stone 64 — the Version 62 bound inherited by the limit covariance.**
    `LatticeGauge.LocalLimit.abs_ω_fZ_corr_le`: for `k ≥ 1`, in the regime,

    ```
    |ω (fZ 0 · fZ (k e₂)) − ω (fZ 0) · ω (fZ (k e₂))| ≤ 3 · exp(48/113) · exp(−(k − 1)/2),
    ```

    from Result 27 and the Stone 63 theorem `abs_cinf_le`; the exponent keeps
    the `k − 1` of Version 62 and no optimality is claimed.

29. **Stone 64 — countable additivity of the limit probability on a common
    finite support.** `LatticeGauge.LocalLimit.hasSum_P_iUnion`, with
    `P_union_disjoint`, `P_compl` and `tendsto_P_antitone_empty`
    (`Phase3/LatticeGauge/LocalEventProbability.lean`): for a measurable set
    `A ⊆ Ω G` whose membership depends only on the links of a finite `s`
    (`IsLocalEvent A s`), `P A := ω (1_A)`. In the regime, for local events in
    boxes: `P ∅ = 0`, `P univ = 1`, `0 ≤ P A ≤ 1`, `P Aᶜ = 1 − P A`,
    `P (A ∪ B) = P A + P B` for disjoint `A`, `B` (their supports may differ),
    `P (B_n) → 0` for `B_n ↓ ∅` all local on one `s` (a volume fixed first,
    then dominated convergence), and for pairwise disjoint `B_n` all local on
    **one** finite `s`,

    ```
    HasSum (fun n => P (B_n)) (P (⋃ n, B_n)).
    ```

    "For each `n` there is some `s_n`" does not supply the hypothesis: a
    family of one-link cylinder events testing the same measurable set
    that separates two values has no common finite support when the link
    sequence is injective (an external QA1 test proposed by the coordination), and nothing is asserted about additivity for such a
    family. Not asserted: a `MeasureTheory.Measure` on `Ω G`, an identification
    of σ-algebras, an infinite-volume Gibbs state or its uniqueness, a
    continuum limit, a spectral gap, any statement about `HasLatticeMassGap`.
    Details, the modules, the audit and review records, the CI/merge record
    and the docstring correction:
    [`docs/stone64/RESULTS.md`](docs/stone64/RESULTS.md).

30. **Stone 65 (integrated on `main` at `d947cf40…`, three comment lines
    corrected at `e971784…`, not deposited) — the window laws are a
    projective family.**
    `LatticeGauge.LocalLimit.Ext.isProjectiveMeasureFamily_ν`
    (`Phase3/LatticeGauge/LocalWindowMarginals.lean`): with the group and
    measure hypotheses of Result 22 and the `β`, `χ` hypotheses packed as
    `Regime β χ`
    (`0 ≤ β ≤ 1/40000`, `χ` measurable, `|χ| ≤ 1`), for every finite set `s`
    of links the window `Win G s = (i : s) → G` carries the probability
    measure `ν s`. For measurable `S`, `ν s S = ENNReal.ofReal (P (cyl s S))`,
    the Stone 64
    value of the cylinder event (`Measure.ofMeasurable`; countable additivity
    on one window is `hasSum_P_iUnion` passed to `ℝ≥0∞`), and for `J ⊆ I`,
    `ν J = (ν I).map (restrict₂)`: `IsProjectiveMeasureFamily (ν μm hR)`. Each
    `ν s` is the joint law of the window. No independence of the links is
    assumed or ruled out. Local events are exactly the measurable cylinders, which generate the
    product σ-algebra, and the weight of an event does not depend on the
    window through which it is read (`ν_base`).

31. **Stone 65 — the covering criterion.**
    `LatticeGauge.LocalLimit.Ext.cover_iff_exists_projectiveLimit`
    (`Phase3/LatticeGauge/LocalMeasureExtension.lean`): in the regime, with no
    Borel hypothesis and no code, `Cover μm β χ ↔ ∃ μ, IsProjectiveLimit μ
    (ν μm hR)`, where `Cover` says that every countable cover of `Ω G` by
    local events has total Stone 64 weight at least `1`. The direction `→`
    is Carathéodory's construction from the cost `q A = w A` on local events
    and `⊤` elsewhere: the outer measure `mstar = OuterMeasure.ofFunction q`
    makes the product σ-algebra measurable (`pi_le_caratheodory`), and
    `lam = mstar.toMeasure` is a measure on `Ω G` for every `G` with
    `lam A ≤ w A` on local events; `Cover` gives `lam univ = 1` and then
    `lam A = w A` on every local event. The construction of `lam` does not
    assume `Cover`; five lemmas of the module take it as an explicit
    hypothesis. The direction `←` is countable subadditivity of any
    projective limit.

32. **Stone 65 — paying for an infinite cover with a binary code.**
    `LatticeGauge.LocalLimit.Ext.cover_of_code`
    (`Phase3/LatticeGauge/LocalCoverCompactness.lean`): in the regime, a
    measurable code `Code G` (measurable `b : G → ℕ → Bool`, total measurable
    `r` with `r ∘ b = id`; `b ∘ r = id` not required) implies `Cover μm β χ`.
    Given a countable cover by local events of total weight `W < 1`, each
    window law is pushed to the compact code space of the window, each
    decoded base is enlarged to an open set of mass less than the event's
    weight plus a positive slack with total less than `1 − W` (outer
    regularity of a finite measure on a metrizable space), the open cylinders
    cover the whole compact product `ZLink → (ℕ → Bool)` because the decoder
    is total, a finite subcover is pulled back through `b` to a finite cover
    of `Ω G` by local events, and finite subadditivity of the Stone 64 weight
    (`one_le_sum_w_of_finite_cover`) gives `1 ≤ W + ∑ δ < 1`. The subcover is
    of the enlarged open cylinders in the code space, not of the original
    events (a cover by original local events need not admit a finite
    subcover, the reviewer's external challenge); neither `G` nor the image
    of `b` is assumed compact, weights may be zero, and no independence
    between links is used.

33. **Stone 65 — existence and uniqueness with an explicit code.**
    `LatticeGauge.LocalLimit.Ext.existsUnique_of_code`
    (`Phase3/LatticeGauge/LocalInfiniteMeasure.lean`): in the regime, with
    `Code G`,

    ```
    ∃! μ : Measure (Ω G), IsProbabilityMeasure μ ∧
        ∀ A s, IsLocalEvent A s → μ A = ENNReal.ofReal (P μm β χ A).
    ```

    Existence is `lam` through Results 31–32; uniqueness is Mathlib's
    uniqueness of projective limits through the bridge
    `hasLocalLaw_iff_isProjectiveLimit`. No standard Borel instance enters
    this route (the auditor's complete dependency closure of the theorem
    contains none).

34. **Stone 65 — existence and uniqueness for a standard Borel group.**
    `LatticeGauge.LocalLimit.Ext.existsUnique_measure`
    (`Phase3/LatticeGauge/LocalInfiniteMeasure.lean`): the same conclusion in
    the regime with `[StandardBorelSpace G]`: `exists_code (1 : G)` produces a
    code from Mathlib's measurable injection of a countably separated space
    into `ℕ → Bool`, the identity element making the decoder total (a
    nonempty standard Borel space has a code; a group is nonempty). The
    solution is `muInf μm hR := lam μm hR`, a definition for every `G` with no
    Borel instance in its type; its normalization and local law on this
    route (`muInf_isProbabilityMeasure`, `hasLocalLaw_muInf`) carry the
    instance, and any measure with the local law equals `muInf`
    (`eq_muInf_of_hasLocalLaw`). Seventeen production declarations carry
    `StandardBorelSpace` in their type, all as a binder; `muInf` is not among
    them. In the two-sign instance `ℤˣ` the instance is supplied and the
    measure is `μsign` of the external controls.

35. **Stone 65 — countable additivity with variable windows.**
    `LatticeGauge.LocalLimit.Ext.HasLocalLaw.measure_iUnion_local`
    (`Phase3/LatticeGauge/LocalInfiniteMeasure.lean`): with `[Group G]
    [MeasurableSpace G]` and `μm` only — no regime, no Borel instance, no
    σ-finiteness binder — for any measure `μ` on `Ω G` with
    `HasLocalLaw μm β χ μ` (`μ A = ENNReal.ofReal (P A)` on every local event)
    and any pairwise disjoint local events `As n` on windows `s n` that may
    vary, `μ (⋃ n, As n) = ∑' n, ENNReal.ofReal (P μm β χ (As n))`. The
    left-hand side is the measure of the union, local or not; `P` of the
    union is not written. Companions: when the union is itself local its
    weight is the sum (`HasLocalLaw.w_iUnion`) and, in the regime, `HasSum
    (fun n => P (As n)) (P (⋃ As n))` (`HasLocalLaw.hasSum_P`); for decreasing
    local events with variable windows and empty intersection, `P (As n) → 0`
    (`HasLocalLaw.tendsto_P_antitone`, in the regime). Result 29, with one
    common window, is the special case; "the first negative sign along a row"
    (disjoint events with growing windows, a union that is not local) is an
    external control of both the constructor and the auditor.

36. **Stone 65 — translation invariance of the measure.**
    `LatticeGauge.LocalLimit.Ext.muInf_map_T`
    (`Phase3/LatticeGauge/LocalInfiniteMeasure.lean`): in the regime with
    `[StandardBorelSpace G]`, for every `v : ℤ⁴`, `(muInf μm hR).map (T v) =
    muInf μm hR`, with `T v U l = U (l.1 + v, l.2)` the translation of Result
    26. The preimage of a local event on `s` is local on the translated
    window `s.image (l ↦ (l.1 + v, l.2))` (a sufficient window), its Stone 64
    value is unchanged by `ω_Tf`, so the push-forward of any measure with the
    local law has the local law (`HasLocalLaw.map_T`, with `[SigmaFinite μm]`
    and no regime), and the equality of measures is the separate step of
    uniqueness. No invariance of the base measure `μm` is assumed; nothing is
    said about gauge transformations.

37. **Stone 65 — the integral is `ω`.**
    `LatticeGauge.LocalLimit.Ext.integral_eq_ω`
    (`Phase3/LatticeGauge/LocalIntegralRepresentation.lean`): in the regime,
    for any `μ` with `HasLocalLaw μm β χ μ` and any `IsLocal f s C`, `f` is
    integrable and `∫ U, f U ∂μ = ω μm β χ f`. Route by step functions
    `ε·⌊f/ε⌋`, finite combinations of indicators of level sets that are local
    events on the same window, on which the integral and `ω` agree by the
    local law and linearity; the uniform error `ε` on each side closes. No
    code and no Borel instance enter; `integral_muInf` is the specialization
    to `muInf` under `[StandardBorelSpace G]`.

38. **Stone 65 — the covariance of the two squares under the measure.**
    `LatticeGauge.LocalLimit.Ext.integral_muInf_fZ_corr`
    (`Phase3/LatticeGauge/LocalIntegralRepresentation.lean`): in the regime
    with `[StandardBorelSpace G]` and `k ≥ 1`,

    ```
    ∫ fZ 0 · fZ (k e₂) ∂μ∞ − (∫ fZ 0 ∂μ∞) · (∫ fZ (k e₂) ∂μ∞) = c∞(k),
    ```

    the Stone 63 limit; the bound `3·exp(48/113)·exp(−(k − 1)/2)` of Result
    28 transfers by this equality, nothing is improved, `k = 0` is not
    covered and no spectral statement is made. Not asserted by Stone 65: DLR
    equations, uniqueness among Gibbs states, independence of boundary
    conditions, a spectral mass gap, a continuum limit, any statement about
    `HasLatticeMassGap` (unchanged, `not-formalized`). Details, the modules,
    the audit and review records, the CI/merge record and the comment
    correction: [`docs/stone65/RESULTS.md`](docs/stone65/RESULTS.md).

39. **Stone 66 (integrated on `main` at `04dd3f2b…`, one docstring line
    corrected at `2366e4dd…`, release pending) — the exact increment of the torus
    action under the update of one link.**
    `LatticeGauge.LocalLimit.Ext.W66.wilsonAction_update_sub`
    (`Phase3/LatticeGauge/WilsonIncidentGeometry.lean`): for every group
    `G`, every `χ : G → ℝ` (no measurability, no bound, no `β`), every torus
    side `L ≥ 2`, every link `ℓ` of `ℤ⁴`, every torus configuration `V` and
    value `g`,

    ```
    wilsonAction χ (V[qLink L ℓ ← g]) − wilsonAction χ V
      = Hloc χ ℓ (per L V[qLink L ℓ ← g]) − Hloc χ ℓ (per L V),
    ```

    where `incident ℓ` is the explicit six-element finset of admissible
    faces whose four links contain `ℓ` (`card_incident`), `h χ p U = 1 −
    χ (word p U)` with `word` the holonomy in the order of
    `Basic.plaquette`, and `Hloc χ ℓ U = ∑_{p ∈ incident ℓ} h χ p U`
    (`0 ≤ Hloc ≤ 12` when `|χ| ≤ 1`). The torus faces using `qLink L ℓ` are
    exactly the image of `incident ℓ`, injectively for `L ≥ 2`
    (`toTorus_injOn`, `image_toTorus`); the periodized word is the torus
    plaquette for every `L` (`word_per`); the other faces cancel in the
    difference. The action is global; only its increment is local. Nothing
    about measures or probabilities enters this module.

40. **Stone 66 — redrawing a finite injective family of coordinates from
    the base law preserves the product measure.**
    `LatticeGauge.LocalLimit.Ext.W66.measurePreserving_updF`
    (`Phase3/LatticeGauge/WilsonProductResampling.lean`): for a finite type
    `X`, a finite index type `ι`, an injective `e : ι → X` and a σ-finite
    probability measure `μm` on a measurable space `G`, the map `(V, g) ↦ updF e V g`
    (replace the coordinates in the range of `e` by `g`, keep the others)
    carries `(Measure.pi fun _ : X => μm).prod (piLaw μm ι)` to
    `Measure.pi fun _ : X => μm`, with `piLaw μm ι = Measure.pi fun _ : ι =>
    μm`; hence `∫ Φ dρ = ∫ V, ∫ g, Φ (updF e V g) dπ dρ` for bounded
    measurable `Φ` (`integral_updF`). On the infinite lattice, `P μm e f U =
    ∫ g, f (updF e U g) dπ` is the base-law average. On bounded measurable functions it preserves
    measurability and the bound, is linear and monotone, and is local on
    `s.filter (· ∉ range e)` when `f` is local on `s` (`isLocal_P`). It pulls out factors that do not
    read the replaced links (`P_mul_left`). The window coincidence
    `per_updF_eq` holds inside the box `[−d, d]⁴` for `2d + 1 ≤ L`. This is
    base-law resampling only, not yet the invariance of a law with
    interaction.

41. **Stone 66 — the single-link law.**
    `LatticeGauge.LocalLimit.Ext.W66.integral_eq_integral_K`
    (`Phase3/LatticeGauge/WilsonSingleLinkLaw.lean`): with the group and
    measure hypotheses of Result 22, `Regime β χ` (`0 ≤ β ≤ 1/40000`, `χ`
    measurable, `|χ| ≤ 1`), any measure `μ` on `Ω G` with
    `HasLocalLaw μm β χ μ` (Stone 65), any link `ℓ` and any `IsLocal f s C`,

    ```
    ∫ U, f U ∂μ = ∫ U, K μm β χ ℓ f U ∂μ,
    K μm β χ ℓ f U = P μm (one ℓ) (bW · f) U / Z μm β χ ℓ U,
    ```

    with `bW = exp (−β · Hloc)`, `Z = P (one ℓ) bW ∈ [exp (−12β), 1]`: the
    link is redrawn from the base law weighted by the Wilson weight of its
    six faces, evaluated after the substitution, and normalized. Route: at
    finite volume, for `L ≥ 2` and `L ≥ 2d + 1` with `ℓ` and `s` in the
    box, `A_L (aW · f) = A_L (aW · P f)` with `aW = exp (β · Hloc)`
    (`A_aW_mul_eq`: the product resampling of the torus link, the increment
    of Result 39 and the window coincidence of Result 40); in the limit,
    `∫ aW · f dμ = ∫ aW · P f dμ` for every solution of the local laws
    (`integral_aW_mul_eq`, through `converge` and `transfer`, which rest on
    `tendsto_Aseq` and `integral_eq_ω` of Stone 65); then the weight is
    reinstated. Companions: the version with an exterior factor not
    reading `ℓ` (`integral_mul_eq_integral_mul_K`); for a local event `A`
    and an exterior local event `B`, `(μ (A ∩ B)).toReal = ∫ U, ind B U *
    K μm β χ ℓ (ind A) U ∂μ` (`measure_inter_eq_integral_K`; its docstring
    was aligned with this statement by the comment correction, the
    statement and proof unchanged); the specializations to `muInf`
    (`[StandardBorelSpace G]`) and to `lam` (an explicit `Code G`).
    `Regime` and `HasLocalLaw` suffice for the identities; the Borel instance
    or the code only provide the existence of the Stone 65 measure.

42. **Stone 66 — the two-sign model: a positive link is more likely in the
    all-positive environment than in the all-negative one, for every
    positive coupling of the regime.**
    `LatticeGauge.LocalLimit.Ext.W66.Pato.not_independent_of_neighbours`
    (`Phase3/LatticeGauge/WilsonSignResponse.lean`): in the sign model (`G =
    ℤˣ`, `μm = signLaw`, `χ = signChar`), for `0 < β ≤ 1/40000`, any `μ` with
    `HasLocalLaw signLaw β signChar μ` and any link `ℓ`,

    ```
    μ(A ∩ B₋) / μ(B₋) < μ(A ∩ B₊) / μ(B₊),
    ```

    with `A = {U ℓ = 1}` and `B₊`, `B₋` the exterior cylinders on which the
    18 neighbouring links (`nbr ℓ = (star ℓ).erase ℓ`) all read `+1`,
    respectively `−1`; both cylinders have strictly positive measure
    (`measure_Bev_pos`: a finite prescription of signs on `t` has mass at
    least `(exp (−12β)/2)^|t|`). Route: the pointwise law
    `K ℓ 1_A U = pK β (d ℓ U)`, `pK β d = 1/(1 + exp (−β d))`, `d ℓ U =
    Hloc (U[ℓ ← −1]) − Hloc (U[ℓ ← 1]) = 2 ∑_p t_p U` with `t_p = ±1`
    (`K_ind_eq_pK`); `d = 12` on `B₊` and `−12` on `B₋`; the joint identities
    `μ (A ∩ B₊) = pK β 12 · μ (B₊)`, `μ (A ∩ B₋) = pK β (−12) · μ (B₋)`
    (`measure_A_inter_Bplus`, `measure_A_inter_Bminus`), and `pK β 12 > 1/2
    > pK β (−12)` for `β > 0`. At `β = 0` both frequencies are `1/2`
    (`beta_zero_blind`). The comparison is between two whole environments,
    not eighteen individual influences nor pairwise correlations; nothing
    is claimed beyond `1/40000`, for other groups or about the vertex
    symmetry.

43. **Stone 66 — an omitted incident face is detected in the measure.**
    `LatticeGauge.LocalLimit.Ext.W66.Pato.detect_in_measure`
    (`Phase3/LatticeGauge/WilsonSignResponse.lean`): in the sign model, for
    `0 < β ≤ 1/40000`, any `μ` with the local law, any link `ℓ` and any real
    `d' ≠ 12`, `pK β d' · μ (B₊) ≠ μ (A ∩ B₊)`. A rule that omits one of the
    six incident faces predicts the field `10` on `B₊` (each face
    contributes `2` to `d = 12`) and is refuted by the measure itself
    (`pK β` is injective in `d` for `β > 0`); pointwise, `pK β d ≠ pK β (d −
    2t)` for `t ≠ 0` (`detect_pointwise`). At `β = 0` the omission is
    invisible to this probability comparison (`pK 0 d = 1/2`). `duck_at_regime_edge` states the strict ordering
    of Result 42 at `β = 1/40000` exactly for the Stone 65 measure `muInf
    signLaw` (the `StandardBorelSpace ℤˣ` instance scoped to the module).
    The numbers `12`, `−12`, `10` are local fields, not probabilities.

44. **Stone 66 — the exact increment of the torus action under the joint
    update of a finite block, faces counted as a set.**
    `LatticeGauge.LocalLimit.Ext.W66.wilsonAction_updF_sub`
    (`Phase3/LatticeGauge/WilsonBlockLaw.lean`): for every group `G`, every
    `χ`, a finite family `e : ι → ZLink` with origins in the box `[−d, d]⁴`
    and `2(d + 1) + 1 ≤ L`, every `V` and `g : ι → G`,

    ```
    wilsonAction χ (updF (qLink L ∘ e) V g) − wilsonAction χ V
      = HΛ χ e (per L (updF (qLink L ∘ e) V g)) − HΛ χ e (per L V),
    ```

    with `FΛ e` the finset of admissible faces incident on some link of the
    block — **as a set of faces**, a face shared by two links counted once —
    and `HΛ = ∑_{p ∈ FΛ} h`. The separate bound `0 ≤ HΛ ≤ 12 · |ι|`
    assumes `|χ| ≤ 1` (`HΛ_nonneg`, `HΛ_le`). The torus faces using some link of
    the block are exactly the image of `FΛ e`, injectively under `2d + 3 ≤ L`
    because `FΛ` reaches the bases `x − e_j` (`toTorus_injOn_FΛ`,
    `image_toTorus_FΛ`). Injectivity of `e` is not required by this lemma.
    The threshold is sufficient; no optimality is claimed (an external
    argument of the coordination, checked by Kimi, gives `2d + 2` for distinct bases, not
    formalized). The two perpendicular links at the origin, `two`, touch
    six faces each and `FΛ two` has **eleven** faces (`card_FΛ_two`), with
    `Hloc (two 0) + Hloc (two 1) = HΛ two + h sharedFace`
    (`Hloc_add_Hloc_two`): the term a naive sum would count twice.

45. **Stone 66 — the block law.**
    `LatticeGauge.LocalLimit.Ext.W66.integral_eq_integral_KΛ`
    (`Phase3/LatticeGauge/WilsonBlockLaw.lean`): with the hypotheses of
    Result 41, a finite type `ι`, an injective `e : ι → ZLink` and any
    `IsLocal f s C`, `∫ U, f U ∂μ = ∫ U, KΛ μm β χ e f U ∂μ`, with `KΛ e f U
    = P e (bΛ · f) U / ZΛ U`, `bΛ = exp (−β · HΛ)`, `ZΛ = P e bΛ > 0`: the
    block is redrawn jointly from the product of copies of the base law
    weighted by the Wilson weight of its faces (Result 44), after the
    substitution, and normalized. Route as in Result 41 with the block
    identity at finite volume (`A_aΛ_mul_eq`, `2(d + 1) + 1 ≤ L`, block and
    support in the box) and its limit (`integral_aΛ_mul_eq`). No sweep of
    single-link replacements is used or claimed as a joint replacement.
    For `ι = Unit`, `FΛ (one ℓ) = incident ℓ`, `HΛ = Hloc` and `KΛ (one ℓ) =
    K ℓ` (`KΛ_one_eq`); the exterior-factor version is
    `integral_mul_eq_integral_mul_KΛ`.

46. **Stone 66 — the replacement kernel is a probability measure.**
    `LatticeGauge.LocalLimit.Ext.W66.ker_isProbabilityMeasure`
    (`Phase3/LatticeGauge/WilsonDLRSpec.lean`): under `Regime β χ`, for any
    finite `ι`, any `e : ι → ZLink` (no injectivity needed) and any `U : Ω
    G`, `ker μm β χ e U` — the law of `updF e U g` for `g` drawn from
    `piLaw μm ι` with density `bΛ (updF e U g) / ZΛ U` — is a probability
    measure on `Ω G`; stated as a theorem, since `hR` is an explicit datum,
    and used locally by `haveI`. The kernel is measurable in `U`
    (`measurable_ker`), integrates every measurable `f` to `KΛ e f U`
    (`integral_ker`, an identity of Bochner integrals with no integrability
    claim) and gives `ker e U B = ofReal (KΛ e 1_B U)` on measurable events
    (`ker_apply_eq`). No `HasLocalLaw` enters.

47. **Stone 66 — invariance of every measure with the local laws under the
    replacement kernel.**
    `LatticeGauge.LocalLimit.Ext.W66.bind_ker_eq`
    (`Phase3/LatticeGauge/WilsonDLRSpec.lean`): with the structural instances,
    `Regime`, `HasLocalLaw` and an injective finite block, `μ.bind (ker μm β χ e) = μ` as measures on the product
    σ-algebra. Route: `μ.bind (ker e)` gives every local event the value
    `ofReal (∫ KΛ e 1_A dμ) = ofReal (∫ 1_A dμ) = μ A` by Result 45, so it has
    all the finite-window laws of `μ` (`hasLocalLaw_bind_ker`), and the
    uniqueness of Stone 65 (`HasLocalLaw.unique`) makes the two measures
    equal; the existence route of Stone 65 is not an additional hypothesis
    on a measure already given with the local law. Companion:
    `measure_eq_lintegral_ker`, `μ B = ∫⁻ U, ker e U B ∂μ` for every
    measurable `B`, local or not. This is invariance under the replacement,
    not a uniqueness statement among measures satisfying it.

48. **Stone 66 — the replacement probability of an event is measurable for
    the exterior σ-algebra.**
    `LatticeGauge.LocalLimit.Ext.W66.measurable_ext_ker`
    (`Phase3/LatticeGauge/WilsonDLRSpec.lean`): with the group and measure
    instances, `β : ℝ`, `χ` measurable (not the full `Regime`), any finite
    `e : ι → ZLink` and any measurable `B`, the map `U ↦ ker μm β χ e U B`
    is measurable for `extσ e`, the σ-algebra on `Ω G` induced by the
    restriction to the links outside the range of `e` (`extσ e ≤` the
    product σ-algebra, `extσ_le`): the kernel depends on `U` only through
    its exterior. The printed type hides the σ-algebra in the `Measurable`
    notation; the source has `Measurable[extσ e]`. Companion:
    `ker_inter_ext`, `ker e U (E ∩ B) = 1_E U · ker e U B` for `E` exterior
    and `B` measurable.

49. **Stone 66 — the DLR identity.**
    `LatticeGauge.LocalLimit.Ext.W66.measure_inter_eq_lintegral_ker`
    (`Phase3/LatticeGauge/WilsonDLRSpec.lean`): with the structural instances,
    `Regime`, `HasLocalLaw` and an injective finite block, for every `E` measurable for `extσ e` and every measurable `B`
    (for the product σ-algebra, local or not),

    ```
    μ (E ∩ B) = ∫⁻ U in E, ker μm β χ e U B ∂μ.
    ```

    Route: Result 47 applied to `E ∩ B`, then `ker_inter_ext`. This is the
    integral form of the Dobrushin–Lanford–Ruelle identity for the Wilson
    specification of a finite block on `ℤ⁴` at fixed lattice spacing: the
    Stone 65 measure (`muInf` for a standard Borel group, `lam` for an
    explicit code) satisfies it because it has the local law, for every
    finite set of links (P1, P2 of the construction record). `E` and `B` are
    not interchangeable: global measurability of `E` alone does
    not suffice in general (the reviewer's challenge in the sign
    model); `B` is not restricted to local cylinders; no probability of an
    individual exterior configuration is divided by; no identification
    with Mathlib's `condExp` is made. Not claimed: uniqueness among
    measures satisfying the DLR identities (a second DLR solution does not
    come with `HasLocalLaw`), independence of boundary conditions, mixing,
    a spectral gap, a continuum limit, any statement about
    `HasLatticeMassGap` (unchanged, `not-formalized`).

50. **Stone 66 — consistency of the replacement for nested blocks.**
    `LatticeGauge.LocalLimit.Ext.W66.KΛ_KΛ_of_subset`
    (`Phase3/LatticeGauge/WilsonDLRSpec.lean`): under `Regime β χ`, for
    injective `e : ι → ZLink` and `e' : ι' → ZLink` with `e' ∘ j = e` (the
    range of `e` inside the range of `e'`), any measurable `f` with `|f| ≤
    C` and any `U`, `KΛ e' (KΛ e f) U = KΛ e' f U` pointwise: replacing the
    sub-block and then the block is replacing the block. Route: the
    absorption `P e' (P e f) = P e' f` (`P_P_of_subset`, by Fubini on the
    product of base laws, where the measurability and the bound are used),
    the factorization `bΛ e' = bΛ e · ratio` with `ratio` invariant under
    `updF e` (`bΛ_eq_bΛ_mul_ratio`, `ratio_updF`) and the normalization. No
    `HasLocalLaw` and no measure on the lattice enter; the order matters.
    P3 of the construction record derives the version for finsets `s ⊆ t`.
    Details, the modules, the audit and review records, the CI/merge
    record and the comment correction:
    [`docs/stone66/RESULTS.md`](docs/stone66/RESULTS.md).

51. **Stone 67 (integrated on `main` at `10ae205c…`, 45 comment lines
    corrected at `a0500892…`, no release of its own) — the influence of one
    link on the redrawn value of another.**
    `LatticeGauge.LocalLimit.Ext.W66.S67.abs_π_sub_le_c`
    (`Phase3/LatticeGauge/WilsonCommonShare.lean`): under `Regime β χ`, for
    a measurable `D ⊆ G`, a link `i` and exteriors `U`, `V` that agree off
    `j`, `|π i D U − π i D V| ≤ c β i j`, where `π i D U = K i 1_{W i ∈ D} U`
    is the probability that the redrawn value at `i` falls in `D` and `c β i
    j = δ β` if `j ∈ N i` (the links sharing a plaquette with `i`, at most 18)
    and `0` otherwise, `δ β = 1 − e^{−12β}`. Route: `K i f = α · P i f + R i
    f` with `α = e^{−12β}` and `0 ≤ R i f ≤ δ C` for `0 ≤ f ≤ C`
    (`K_eq_αP_add_R`, `R_nonneg`, `R_le`); `R i f` is local on `s.erase i ∪
    N i`; the common share cancels and each remainder lies in `[0, δ]`. Not a
    distance between the laws of the whole configuration: the copied
    exterior distinguishes two exteriors with gap `1`
    (`ker_whole_config_gap`, under measurability of the singleton). No
    optimality is claimed for the coefficients.

52. **Stone 67 — the row sums of the influence coefficients.**
    `LatticeGauge.LocalLimit.Ext.W66.S67.sum_c_le`
    (`Phase3/LatticeGauge/WilsonCommonShare.lean`): for `0 ≤ β` and every
    finite set `T` of links, `∑ j ∈ T, c β i j ≤ q β`, `q β = 18 · δ β ≤ 216
    β` (`≤ 27/5000` in the regime). Only `0 ≤ β` is used. The proof uses
    `(N i).card ≤ 18`. Two external tests attain 18; the library does
    not assert equality in general.

53. **Stone 67 — the layered estimate for two functionals following the
    same rule.** `LatticeGauge.LocalLimit.Ext.W66.S67.gap_le_of_nonneg`
    (`Phase3/LatticeGauge/WilsonLayerEstimate.lean`): under `Regime β χ`,
    for `Pair μm β χ Φ Ψ A` (two normalized positive additive functionals
    such that, for every `i ∈ A` and every nonnegative local test, either
    both are fixed by the Wilson replacement `K i` or both are fixed by
    freezing `i` to a common value, which may depend on the test), a finite
    `s` with `inside r s ⊆ A` (`inside 0 s = ∅`, `inside (n+1) s = s ∪ inside
    n (grow s)`, `grow s` adding the plaquette neighbours) and `f` local in
    `s` with `0 ≤ f ≤ C`: `|Φ f − Ψ f| ≤ C · |s| · q β ^ r`. Route: the
    single-link step `Cap t u → Cap (t ∪ N i) v → Cap (insert i t) (α u + δ
    v)` (`cap_step`, with `i ∈ t` allowed) and a double induction
    (`cap_layers`) whose budget `18 δ ≤ q` pays a repeated neighbour twice and
    never asks for disjointness, independence or a coupling. Companions: `|s|
    q^r` for indicators (`gap_le_ind`), `2 C |s| q^r` for `|f| ≤ C`
    (`gap_le_of_abs`), equality at `β = 0` with one active layer. `q⁰ = 1`,
    so `r = 0` is the trivial bound.

54. **Stone 67 — absorption of a link into its block.**
    `LatticeGauge.LocalLimit.Ext.W66.S67.KΛ_K_mem`
    (`Phase3/LatticeGauge/WilsonBlockComparison.lean`): under `Regime β χ`,
    for a finite injective `e : ι → ZLink`, every `x : ι`, every measurable
    `f` with `|f| ≤ C` and every `U`, `KΛ e (K (e x) f) U = KΛ e f U`: the
    block is drawn first and the link redrawn afterwards (as operators, `K (e
    x) f` is formed first). Route: the Stone 66 consistency
    `KΛ_KΛ_of_subset` with the unit block reindexed into `e`. Hence `f ↦ KΛ e
    f U` is fixed by the replacement of every link of the block
    (`fixed_KΛ`), as is integration against a measure with the Stone 65 local
    laws, on every link (`fixed_hasLocalLaw`, the only use of `HasLocalLaw`
    in the module). The order is part of the statement.

55. **Stone 67 — two blocks, two exteriors, nonnegative tests.**
    `LatticeGauge.LocalLimit.Ext.W66.S67.gap_KΛ_of_nonneg`
    (`Phase3/LatticeGauge/WilsonBlockComparison.lean`): under `Regime β χ`,
    for finite injective blocks `e`, `e'` with `inside r s ⊆ range e ∩ range
    e'`, **any** exteriors `U`, `V` and `0 ≤ f ≤ C` local in `s`, `|KΛ e f U −
    KΛ e' f V| ≤ C · |s| · q β ^ r`. No agreement between `U` and `V`, no
    average over the boundary, no volume factor; the bound is pointwise in
    the exteriors. Route: the two block functionals form a `Pair` on `range e
    ∩ range e'` (the frozen value `U i = V i` is not needed there) and
    Result 53 applies. Geometry: if the origins of `s` lie in the box `[−d,
    d]⁴`, a block covering the box of radius `d + n` contains `inside (n+1)
    s` (`inside_subset_of_box`, through `star_near` and `inBox_halo`) —
    sufficient, not an optimal threshold.

56. **Stone 67 — two blocks, two exteriors, signed tests.**
    `LatticeGauge.LocalLimit.Ext.W66.S67.gap_KΛ_of_abs`
    (`Phase3/LatticeGauge/WilsonBlockComparison.lean`): same geometry, `f`
    local in `s` with `|f| ≤ C`: `|KΛ e f U − KΛ e' f V| ≤ 2 C · |s| · q β ^
    r`, by the shift `f + C`.

57. **Stone 67 — the directed version for local events.**
    `LatticeGauge.LocalLimit.Ext.W66.S67.gap_directed_ind`
    (`Phase3/LatticeGauge/WilsonBlockComparison.lean`): under `Regime β χ`,
    for injective `e`, `e'`, exteriors `U`, `V` and a local event `B` on `s`
    with `inside r s ⊆ directed e e' U V = (range e ∩ range e') ∪ {i ∉ range
    e, i ∉ range e', U i = V i}`: `|KΛ e 1_B U − KΛ e' 1_B V| ≤ |s| · q β ^
    r`. A link outside **both** blocks on which the exteriors agree counts as
    active (frozen at its common value, `KΛ_frozen`); a link of only one
    block does not, even where the exteriors agree — the naive extension
    fails (the reviewer's completed counterexample). Route: `pair_directed`
    and Result 53 for indicators.

58. **Stone 67 — the pinball at `β = 0`.**
    `LatticeGauge.LocalLimit.Ext.W66.S67.Flip.second_hit_zero`
    (`Phase3/LatticeGauge/WilsonPinball.lean`): in the two-sign model (`G =
    ℤˣ`, `signLaw`, `signChar`) with `i = two 0`, `j = two 1`, `k₀ = (e 2, 1)`
    (`i ~ j ~ k₀`, `k₀ ∉ star i`), the all-`+` background `Up`, the exterior
    `Vm` differing from `Up` only at `k₀`, and the event `{W i = +1}`: at `β =
    0`, `KΛ two 1_{W i = +1} Vm = KΛ two 1_{W i = +1} Up` — the two block
    probabilities of the joint draw of `{i, j}` coincide. The common value
    `1/2` is not part of this statement (it is a separate external
    calculation from `pK_beta_zero`).

59. **Stone 67 — the pinball in the regime: the second hit is strict and
    bounded by `q²`.** `LatticeGauge.LocalLimit.Ext.W66.S67.Flip.second_hit_window`
    (`Phase3/LatticeGauge/WilsonPinball.lean`): for `0 < β ≤ 1/40000`, with
    `p = KΛ two 1_{W i = +1} Up` and `p' = KΛ two 1_{W i = +1} Vm`: `0 < p − p'
    ≤ q β ^ 2 ≤ (27/5000)^2`. Route: inside the joint draw the local field
    of `i` reads `12` or `8` according to the drawn `j`, that of `j` reads
    `12`/`8` on `Up` and `8`/`4` on `Vm`; with `a = pK β 12`, `b = pK β 8`,
    `c = pK β 4` the four marginal identities `p = b + (a − b) v`, `v = b + (a
    − b) p`, `p' = b + (a − b) v'`, `v' = c + (b − c) p'` are read off the
    real block law by absorption (Result 54), `K_ind_eq_pK` and
    `KΛ_affine`, and `marginals_lt` gives `p' < p`; the ceiling is Result 57
    with `r = 2`, since `Up` and `Vm` differ only at `k₀ ∉ star i = inside 2
    {i}` (`gap_le_q_sq`); the two-exterior version alone gives only `r = 1`
    (`star_i_not_subset_two`). For contrast, one hit: `K i 1_{W i = +1} Vm = K
    i 1_{W i = +1} Up` (`K_i_Vm_eq_Up`, stated for `0 ≤ β ≤ 1/40000`, a
    sufficient hypothesis), while flipping `j` lowers the field of `i` from
    `12` to `8` and `K i 1_{W i = +1} Uj < K i 1_{W i = +1} Up` for every `β >
    0` (`first_hit_strict`, no upper bound on `β`), equal at `β = 0`. The
    comparison is spatial and conditional on the exteriors: not a time, a
    trajectory, a spontaneous correlation between `i` and `k₀`, or a
    statement about the mass of an infinite configuration.

60. **Stone 67 — uniqueness among probabilities fixed by every single-link
    replacement.** `LatticeGauge.LocalLimit.Ext.W66.S67.FixedOne.unique`
    (`Phase3/LatticeGauge/WilsonDLRUniqueness.lean`): under `Regime β χ`, if
    `μ` and `ν` are probabilities with `∫ K i f dμ = ∫ f dμ` and `∫ K i f dν
    = ∫ f dν` for every link `i` and every nonnegative local test `f`
    (`FixedOne`), then `μ = ν`. Route: the two integrals form a `Pair` on
    the universal region at every depth `r`; Result 53 gives `|∫ f dμ − ∫ f
    dν| ≤ 2 C |s| q^r` for every `r`, and `q < 1` (`q_lt_one`, the only
    place where the upper bound on `β` is used in this argument) gives
    equality of the integrals, hence of the local events, hence of the
    measures through the π-system of local events generating the product
    σ-algebra (`generateFrom_loc`, `Loc.inter` of Stone 65). The probability
    condition is used (the zero measure also satisfies the equations).
    **Neither probability enters with `HasLocalLaw`, a witness measure, a
    `Code` or `StandardBorelSpace`.**

61. **Stone 67 — uniqueness among DLR probabilities.**
    `LatticeGauge.LocalLimit.Ext.W66.S67.DLR.unique`
    (`Phase3/LatticeGauge/WilsonDLRUniqueness.lean`): under `Regime β χ`, two
    probabilities satisfying the Stone 66 identity `μ (E ∩ B) = ∫⁻ U in E,
    ker e U B ∂μ` for every finite injective block `e` (indexed by a type in
    the small universe), every `E` measurable for the exterior σ-algebra of
    the block and every measurable `B` (`DLR`) coincide. Route: `E = univ`
    gives `μ.bind (ker e) = μ` (`DLR.bind_eq`), hence `∫ KΛ e f dμ = ∫ f dμ`
    for nonnegative bounded measurable `f` (`DLR.integral_KΛ`, through
    `lintegral_bind` and `integral_ker`), hence `FixedOne` through the unit
    block (`DLR.fixedOne`), then Result 60. Again without `HasLocalLaw`, a
    witness, a `Code` or Borel; the dependency closure of Results 60–61 over
    the whole project reaches none of them (the auditor's trace). Uniqueness
    for **this** specification in the regime; nothing for two different
    specifications or for general `β`.

62. **Stone 67 — existence and uniqueness of the DLR probability, Borel
    route.** `LatticeGauge.LocalLimit.Ext.W66.S67.existsUnique_DLR_of_standardBorel`
    (`Phase3/LatticeGauge/WilsonDLRUniqueness.lean`): with
    `[StandardBorelSpace G]` and `Regime β χ`, `∃! μ : Measure (Ω G), DLR μm β
    χ μ`; the witness is `muInf` of Stone 65, whose DLR identities are the
    Stone 66 theorem (`DLR.of_hasLocalLaw`). Corollaries: every DLR
    probability and every fixed probability has the Stone 65 local laws
    (`DLR.hasLocalLaw`, `FixedOne.hasLocalLaw`).

63. **Stone 67 — existence and uniqueness of the DLR probability, code
    route.** `LatticeGauge.LocalLimit.Ext.W66.S67.existsUnique_DLR_of_code`
    (`Phase3/LatticeGauge/WilsonDLRUniqueness.lean`): with an explicit `code
    : Code G` and `Regime β χ`, `∃! μ, DLR μm β χ μ`, the witness being `lam`.
    The two routes are sufficient conditions for existence, not a proved
    necessity and not two independent constructions of the uniqueness;
    existence enters only here, after the uniqueness.

64. **Stone 67 — the block kernel against the infinite-volume law.**
    `LatticeGauge.LocalLimit.Ext.W66.S67.KΛ_sub_integral_le_of_abs`
    (`Phase3/LatticeGauge/WilsonSpatialCovariance.lean`): under `Regime β χ`,
    for `μ` with `HasLocalLaw μm β χ μ`, a finite injective block `e`
    covering `inside r s`, **any** exterior `U` and `f` local in `s` with
    `|f| ≤ C`: `|KΛ e f U − ∫ f dμ| ≤ 2 C · |s| · q β ^ r` (factor `C` for `0
    ≤ f ≤ C`, `KΛ_sub_integral_le_of_nonneg`). Route: `fixed_KΛ` and
    `fixed_hasLocalLaw` make the two functionals a `Pair` on the block, and
    Result 53 applies; the local law supplies the probability property and
    the single-link invariance of `μ`.

65. **Stone 67 — the spatial covariance bound.**
    `LatticeGauge.LocalLimit.Ext.W66.S67.cov_le_of_abs`
    (`Phase3/LatticeGauge/WilsonSpatialCovariance.lean`): under `Regime β χ`,
    for `μ` with `HasLocalLaw μm β χ μ`, `|f| ≤ C` local in `s`, `|g| ≤ D`
    local in a finite `t` disjoint from `inside r s`: `|∫ f g dμ − (∫ f dμ)(∫
    g dμ)| ≤ 2 C D · |s| · q β ^ r`; with factor `C D |s| q^r` when `0 ≤ f ≤
    C` (`cov_le_of_nonneg`). No factor `|t|`: the exterior support may be of
    any finite size. Route (`cov_core`): with `e = blockOf (inside r s)`, the
    Stone 66 identity `integral_mul_eq_integral_mul_KΛ` pulls `g` out of the
    block draw (the third use of the local law), and Result 64 bounds `KΛ e f
    U − ∫ f dμ` pointwise. No independence or factorization is claimed; the
    separation is not decorative (with `t = s = {i}` and `β = 0` the
    conclusion fails, the auditor's negative).

66. **Stone 67 — the covariance bound for local events.**
    `LatticeGauge.LocalLimit.Ext.W66.S67.cov_ind_le`
    (`Phase3/LatticeGauge/WilsonSpatialCovariance.lean`): same hypotheses, for
    local events `A` on `s` and `B` on `t`: `|(μ (A ∩ B)).toReal − (μ A).toReal
    · (μ B).toReal| ≤ |s| · q β ^ r`. The probability property of `μ` is used
    again. By Result 62, under `[StandardBorelSpace G]` every DLR probability
    has the local laws, so Results 64–66 apply to it; `HasLocalLaw` remains
    the stated hypothesis. Not claimed: a mixing rate in a dynamical sense,
    optimality of the rate `q^r` or of the constants, a spectral gap, a
    continuum limit, any statement about `HasLatticeMassGap` (unchanged,
    `not-formalized`). Details, the modules, the audit and review records,
    the CI/merge record and the comment correction:
    [`docs/stone67/RESULTS.md`](docs/stone67/RESULTS.md).

67. **Stone 68 — transport of the block kernel across the mirror.**
    `LatticeGauge.LocalLimit.Ext.W66.S68.KΛ_reflect`
    (`Phase3/LatticeGauge/WilsonReflectionTransport.lean`): for an injective
    finite block `b : ι → ZLink`, a single-link law `μm` with
    `[μm.IsInvInvariant]`, a character `χ` with `IsClassFunction χ` and `∀ g,
    χ g⁻¹ = χ g`, every `f` and every exterior `U`: `KΛ μm β χ (ρ ∘ b) (Θ f)
    U = KΛ μm β χ b f (θ U)`. The reflected block, read on the reflected
    observable, is the block read at the reflected configuration. No regime,
    no measure on configurations: the identity is one of two Bochner
    integrals and two normalisers (`J b` inverts the drawn values on the
    temporal links of the block and preserves the product law). The three
    symmetries are explicit hypotheses, sufficient for the transport; they
    are not deduced from the regime and their individual necessity for the
    kernel is not claimed.

68. **Stone 68 — the exact seam.**
    `LatticeGauge.LocalLimit.Ext.W66.S68.B_eq_KK`
    (`Phase3/LatticeGauge/WilsonReflectionSeam.lean`): under `Regime β χ`,
    for `μ` with `HasLocalLaw μm β χ μ`, `f` local on `s` with `Pos s` and
    `|f| ≤ C`, `g` local on `t` with `Pos t` and `|g| ≤ D`, and **every** `r`:
    `B μ f g = ∫ Kp r s f U · Km r t (Θ g) U dμ`, where `Kp` is the block
    kernel of the strictly positive links of `inside r s` and `Km` that of
    the reflected block of `inside r t`. Two applications of the Stone 66
    exterior-factor identity; none of the three symmetries.

69. **Stone 68 — the seam approximated by two plane predictors.**
    `LatticeGauge.LocalLimit.Ext.W66.S68.B_sub_hh_le`
    (`Phase3/LatticeGauge/WilsonReflectionSeam.lean`): with the three
    symmetries added: `|B μ f g − ∫ hr r s f · hr r t g dμ| ≤ D ε(β, C, s, r)
    + C ε(β, D, t, r)`, with `ε(β, C, s, r) = 2 C |s| q(β)^r` and `hr r s f U
    = Kp r s f (planeOnly U)` the plane predictor of `f`. Route: `|Kp f U −
    hr f U| ≤ ε` for every `U` by the signed estimate of Stone 67 against the
    spliced exterior and the nonnegative star of a strictly positive block,
    and `|Km (Θ f) U − hr f U| ≤ ε` by Result 67 at `θ U`.

70. **Stone 68 — symmetry of the reflected form.**
    `LatticeGauge.LocalLimit.Ext.W66.S68.B_symm`
    (`Phase3/LatticeGauge/WilsonReflectionSeam.lean`): same hypotheses:
    `B μ f g = B μ g f`, by Result 69 and `q^r → 0`.

71. **Stone 68 — semidefinite positivity on the diagonal.**
    `LatticeGauge.LocalLimit.Ext.W66.S68.B_self_nonneg`
    (`Phase3/LatticeGauge/WilsonReflectionSeam.lean`): same hypotheses on
    `f`: `0 ≤ B μ f f`. Positivity is semidefinite and on the diagonal, for
    observables of the closed positive half; cross entries may be negative,
    and outside the closed positive half the diagonal may be negative.

72. **Stone 68 — invariance of the mean under the reflection.**
    `LatticeGauge.LocalLimit.Ext.W66.S68.integral_Θ_eq`
    (`Phase3/LatticeGauge/WilsonReflectionSeam.lean`): same hypotheses on
    `f`: `∫ Θ f dμ = ∫ f dμ` (the case `g = 1` of Result 70). No reflection
    symmetry of `μ` on events is assumed or claimed.

73. **Stone 68 — the excess risk of the constructed plane predictor.**
    `LatticeGauge.LocalLimit.Ext.W66.S68.risk_hr_sub_L_le`
    (`Phase3/LatticeGauge/WilsonReflectionGain.lean`): same hypotheses on
    `f`, every `r`: `Risk μ f (hr r s f) − L μ f ≤ ε(β, C, s, r)²`, with
    `Risk μ f h = E[(f − h)²]` and `L μ f = E[f²] − B μ f f`; the left side is
    nonnegative (`risk_hr_sub_L_nonneg`). The seam of the residual uses the
    original blocks of `f` (`B_residual_eq`); the bound is an upper bound on
    the excess, not an equality of errors.

74. **Stone 68 — the infimum of the plane risks.**
    `LatticeGauge.LocalLimit.Ext.W66.S68.sInf_riskSet`
    (`Phase3/LatticeGauge/WilsonReflectionGain.lean`): same hypotheses on
    `f`: `sInf {Risk μ f h : IsPlane h} = L μ f`, the infimum over all
    bounded observables local on some finite set of links of height `0`,
    each with its own support and bound. `L` is the greatest lower bound
    (`Risk μ f h − L μ f = B μ (f − h) (f − h) ≥ 0` for plane `h`), reached
    in the limit by the predictors of Result 73; no minimiser with a fixed
    finite support is claimed.

75. **Stone 68 — the gain over the mean.**
    `LatticeGauge.LocalLimit.Ext.W66.S68.gain_eq`
    (`Phase3/LatticeGauge/WilsonReflectionGain.lean`): same hypotheses:
    `E[(f − E[f])²] − sInf {Risk μ f h : IsPlane h} = B μ f f − E[f]²`. The
    mean is the best constant predictor (`risk_mean_le`); the gain over the
    zero predictor is `B μ f f` itself (`gain_zero_eq`).

76. **Stone 68 — the gain is the reflected covariance.**
    `LatticeGauge.LocalLimit.Ext.W66.S68.gain_eq_cov`
    (`Phase3/LatticeGauge/WilsonReflectionGain.lean`): same hypotheses:
    `B μ f f − E[f]² = E[f Θf] − E[f] E[Θf]`, by Result 72.

77. **Stone 68 — Cauchy–Schwarz for the reflected form.**
    `LatticeGauge.LocalLimit.Ext.W66.S68.B_sq_le`
    (`Phase3/LatticeGauge/WilsonReflectionZero.lean`): same hypotheses on
    `f` and on `g` (local on `t` with `Pos t`, `|g| ≤ D`): `B μ f g ² ≤ B μ f
    f · B μ g g`, by the discriminant of `a ↦ B μ (f + a g) (f + a g) ≥ 0`,
    without dividing by a diagonal. Hence a zero diagonal kills the row
    (`B_eq_zero_of_diag`).

78. **Stone 68 — the zero diagonal is orthogonality to the plane.**
    `LatticeGauge.LocalLimit.Ext.W66.S68.diag_eq_zero_iff_plane`
    (`Phase3/LatticeGauge/WilsonReflectionZero.lean`): same hypotheses on
    `f`: `B μ f f = 0 ↔ ∀ h, IsPlane h → ∫ f h dμ = 0`, in the class of plane
    observables formalized (bounded, local on a finite set of links of height
    `0`). Forward by Result 77; converse by the risk expansion and Result
    73.

79. **Stone 68 — the two-sided covariance bound.**
    `LatticeGauge.LocalLimit.Ext.W66.S68.cov_two_sided`
    (`Phase3/LatticeGauge/WilsonReflectionZero.lean`): same hypotheses on `f`
    and the layer separation `∀ l ∈ s.image ρ, l ∉ inside r s`: `0 ≤ Cov μ f
    ∧ Cov μ f ≤ 2 C² |s| q(β)^r`, with `Cov μ f = E[f Θf] − E[f] E[Θf]`. The
    lower bound is Result 71 for the centred observable; the upper bound is
    Result 65 of Stone 67 applied to `f` and `Θ f` and needs neither `Pos s`
    nor the symmetries (`cov_le`). The separation is in layers of plaquette
    incidence; a nonempty plane support fails it at every positive depth but satisfies it at depth zero; the rate `q^r`
    of the covariance is distinct from the `q^{2r}` of Result 73; no
    optimality is claimed.

80. **Stone 68 — the sign photograph: a vanishing reflected form of a
    nonzero observable.** `LatticeGauge.LocalLimit.Ext.W66.S68.Foto.μ0_B_F_F`
    (`Phase3/LatticeGauge/WilsonSignPhotograph.lean`): in the two-sign model
    `G = ℤˣ`, `μm = signLaw`, `χ = signChar`, `β = 0`, on the Version 65
    measure `μ0 = Pato.μsign`, with `X, Y, Z` the readings of the faces
    `((j, 0, 0, 0), 1, 2)` for `j = 0, 1, −1` and `F = (1 + X) Y`, `Θ F = (1 +
    X) Z`: `B μ0 F F = 0`, while `E[F²] = 2` (`μ0_integral_F_sq`) and `F = 2`
    on the configuration `1`. Every moment is computed by the one-link
    cancellation under the local law (`integral_mul_R_eq_zero`), not by
    enumeration. By Result 77, `B μ0 F g = 0` for every bounded local `g` of
    the closed positive half (`B_F_eq_zero`); by Result 75 the plane gains
    nothing over the mean in predicting `F` (`gain_F`). Not independence:
    `E[(F² − 2)((Θ F)² − 2)] = 4` (`integral_fourth`), and the events `{F =
    0}` and `{Θ F = 0}` coincide with the plane event `{X = −1}` of
    probability `1/2` (the auditor's control, outside the tree); the two
    closed halves share the plane, and nothing is inferred about the strict
    halves, about `β > 0` or about a loss of memory along the time axis.

81. **Stone 68 — the modulus recovers the plane.**
    `LatticeGauge.LocalLimit.Ext.W66.S68.Foto.μ0_B_H_H`
    (`Phase3/LatticeGauge/WilsonSignPhotograph.lean`): with `H = |F| − 1`,
    `H = X` pointwise (`H_eq_X`), `E[H] = 0` and `B μ0 H H = 1`; by Result 75
    the plane predicts `H` with zero risk (`gain_H`). The observable `H` is
    not the merge commit `H` of the publication record.

82. **Stone 68 — the `U(n)` instance of the two-sided covariance bound.**
    `LatticeGauge.LocalLimit.Ext.W66.S68.Unitary.unitary_cov_two_sided`
    (`Phase3/LatticeGauge/WilsonUnitaryReflection.lean`): for `n` with
    `[NeZero n]`, `0 ≤ β ≤ 1/40000`, the Version 65 law `μU n = muInf (haarU
    n) (regime_uChar n …)` of the unitary group `U(n)` with the Haar
    probability and the normalised real trace, `f` local on `s` with `Pos s`
    and `|f| ≤ C`, and the layer separation: `0 ≤ Cov (μU n) f ∧ Cov (μU n) f
    ≤ 2 C² |s| q(β)^r`. The module also instantiates Results 70–72, 74, 76
    and 77 for `U(n)` and proves `uChar n g⁻¹ = uChar n g` and the Polish
    structure of `U(n)` (two scoped instances) that gives the standard Borel
    route of Version 65; inversion invariance of `haarU n` and the
    class-function property of `uChar n` are instances and theorems of the
    base. `[NeZero n]` is used for the Haar law and the character lemmas of
    the base, not by `uChar` itself nor by `uChar_inv` (the comment
    correction of PR #73). `U(n)` is not `SU(n)`. Not claimed: transfer
    dynamics, a transfer matrix, Osterwalder–Schrader reconstruction, a
    spectral gap, a continuum limit, any statement about `HasLatticeMassGap`
    (unchanged, `not-formalized`). Details, the modules, the audit and review
    records, the CI/merge record and the comment correction:
    [`docs/stone68/RESULTS.md`](docs/stone68/RESULTS.md).

83. **Stone 69 — transport of translations across the reflected form.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.B_Tn_Tn`
    (`Phase3/LatticeGauge/WilsonReflectedTranslate.lean`): under `Regime β χ`
    and `HasLocalLaw μm β χ μ`, for measurable `f g : Ω G → ℝ` and `m n : ℕ`:
    `B μ (Tn m f) (Tn n g) = B μ f (Tn (m + n) g)`, where `Tn n f = Tf (n • e
    0) f` reads the configuration translated by `n` time layers (the
    translation `Tf` of Stone 64) and `B μ f g = ∫ f · Θ g dμ` is the
    reflected form of Stone 68. The transport uses the local laws and the
    regime (the invariance of `μ` under the translations) and none of the
    three symmetries, no positivity and no hypothesis on supports; no
    integrability assumption on the two factors is added to this identity
    between totalised Bochner integrals.

84. **Stone 69 — separation from the time reflection.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.sep_shift`
    (`Phase3/LatticeGauge/WilsonReflectedLayers.lean`): for a finite `s :
    Finset ZLink` with `Pos s` and every `n`: every link of `(shift n s).image
    S68.ρ` lies outside `inside (2 * n) (shift n s)` — the reflection of the
    support shifted by `n` time layers misses the first `2n` layers of
    plaquette incidence around the shifted support (`shift n s = s.image (sh
    n)` the translated support, `inside` the layers of Stone 67, `ρ` the
    reflected link of Stone 68). Pure geometry of links: no measure, no
    regime; `inside 0 = ∅` makes the case `n = 0` trivial. No minimality of
    the depth `2n` for general supports is claimed.

85. **Stone 69 — the layer bound before removing the prefactor.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.Q_Tn_le`
    (`Phase3/LatticeGauge/WilsonReflectedLayers.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `f` local on `s` with `Pos
    s` and bound `C` (`IsLocal f s C`), centred (`∫ f dμ = 0`), and every `n`:
    `0 ≤ B μ (Tn n f) (Tn n f) ∧ B μ (Tn n f) (Tn n f) ≤ 2 C² |s| ((q β)²)ⁿ`,
    written `(S67.q β ^ 2) ^ n` with `q β = 18 (1 − e^{−12β})` of Stone 67 (`q
    β ≤ 27/5000` in the regime). Route: `isLocal_Tn` and `pos_shift` preserve locality and
    the positive half. Result 84 gives separation at depth `2n`. Apply
    `cov_two_sided` (Result 79) to the translated reading, whose mean
    remains zero by `integral_Tn`; `cov_eq_B_centred` identifies its
    reflected covariance with the diagonal. The prefactor `2 C² |s|` is removed in Result 88.

86. **Stone 69 — a scalar lemma for nonnegative log-convex sequences.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.geom_all`
    (`Phase3/LatticeGauge/WilsonReflectedScalar.lean`): for `a : ℕ → ℝ` with
    `0 ≤ a n`, `a (n + 1)² ≤ a n · a (n + 2)` for all `n`, `0 ≤ d` and `a n ≤
    M dⁿ` for all `n` (any real `M`; no sign hypothesis on it): `a n ≤ dⁿ a 0`
    for all `n`. A lemma on real sequences with no lattice, measure or regime
    hypothesis; `geom_step` and `geom_succ` are its one-step and successor
    forms. Route: by log-convexity the ratios of consecutive positive terms
    are non-decreasing, so a ratio above `d` would eventually violate the
    envelope `M dⁿ`; zeros are treated separately. The rate `d` is the one
    supplied by the envelope, with no optimality claim.

87. **Stone 69 — log-convexity of the reflected diagonal.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.Q_logconvex`
    (`Phase3/LatticeGauge/WilsonReflectedContraction.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `f` local on `s` with `Pos
    s` and bound `C` (no centring) and every `n`: `B μ (Tn (n + 1) f) (Tn (n +
    1) f)² ≤ B μ (Tn n f) (Tn n f) · B μ (Tn (n + 2) f) (Tn (n + 2) f)` — the
    sequence of reflected diagonals is log-convex. Route: Result 83 writes the
    middle term as `B μ (Tn n f) (Tn (n + 2) f)`, and the Cauchy–Schwarz
    inequality of Stone 68 (Result 77) applies to the two translated
    observables, which remain bounded and local on the closed positive half.

88. **Stone 69 — centred contraction without a support prefactor.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.Q_Tn_le_pow`
    (`Phase3/LatticeGauge/WilsonReflectedContraction.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `f` local on `s` with `Pos
    s` and bound `C`, centred, and every `n`: `B μ (Tn n f) (Tn n f) ≤ ((q β)²)ⁿ
    · B μ f f`. The support and size prefactor of Result 85 is gone: Result 86
    applied to `a n = B μ (Tn n f) (Tn n f)`, `d = (q β)²` and `M = 2 C² |s|`,
    with Results 85 and 87. `Q_Tn_one_le` is the case `n = 1`. The bound is on
    the diagonal of the form, the square of the induced length; the induced
    length contracts by `(q β)ⁿ`. `q β ≤ 27/5000` and `(q β)² ≤ 729/25 000 000`
    are uniform bounds in the regime; no attainment or optimality is
    claimed. The expression `(q β)²` is not `q (β²)`.

89. **Stone 69 — contraction about the mean.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.Q_Tn_le_general`
    (`Phase3/LatticeGauge/WilsonReflectedContraction.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `f` local on `s` with `Pos
    s` and bound `C` (not necessarily centred) and every `n`, with `m = ∫ f
    dμ`: `B μ (Tn n f) (Tn n f) ≤ m² + ((q β)²)ⁿ (B μ f f − m²)`. Route: Result
    88 for the centred observable `f − m` (local on the same support), the
    invariance of the mean under the translations and the bilinearity of `B`;
    `B μ f f − m²` is the reflected covariance of Stone 68 (Result 76),
    nonnegative by Stone 68. `Q_Tn_le_Q` gives the further bound `B μ (Tn n f)
    (Tn n f) ≤ B μ f f`.

90. **Stone 69 — the null space is the radical.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.mem_Nul_iff_forall`
    (`Phase3/LatticeGauge/WilsonReflectedQuotient.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `f : V G`: `f ∈ Nul μm hR
    hμ hc hi ↔ ∀ g : V G, Bv μm hR hμ f g = 0`, where `V G` is the submodule
    of `Ω G → ℝ` of the bounded measurable observables local on some finite
    set of links of the closed positive half (support and bound allowed to
    vary), `Bv` the reflected form restricted to it as a bilinear map, and
    `Nul` the submodule of the `f` with `B μ f f = 0` (a submodule by the
    zero-row property `diag_eq_zero_iff_row` of Stone 68). The null space of the
    diagonal is the radical of the form. Membership is a condition on the
    form: not pointwise vanishing, not almost-sure vanishing of `f`.

91. **Stone 69 — definiteness on the algebraic quotient.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.Bq_self_eq_zero_iff`
    (`Phase3/LatticeGauge/WilsonReflectedQuotient.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `x : Hq μm hR hμ hc hi`,
    the algebraic quotient `V G ⧸ Nul`: `Bq x x = 0 ↔ x = 0`, where `Bq` is
    the bilinear form induced on the quotient (`Submodule.liftQ` of `Bv` in
    each argument). The induced form is positive definite; its nonnegativity
    and symmetry are the separate statements `Bq_self_nonneg` and `Bq_symm`,
    inherited from Stone 68. No completion, inner-product space or Hilbert
    structure is constructed, and no identification with the topology Lean
    infers on the quotient is made.

92. **Stone 69 — composition of the induced linear maps.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.TnQ_comp`
    (`Phase3/LatticeGauge/WilsonReflectedQuotient.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `m n : ℕ`: `(TnQ m).comp
    (TnQ n) = TnQ (m + n)` as linear maps of `Hq`, where `TnQ n` is the map
    induced on the quotient (`Submodule.mapQ`) by the translation `TnV n : V G
    →ₗ[ℝ] V G`, `f ↦ Tn n f`, which preserves `V G` (shifted support, same
    bound) and `Nul` (`TnV_nul`, by the contraction `Q_Tn_le_Q`: a zero
    diagonal stays zero). The translations form a semigroup of linear maps on
    the quotient; `TnQ_zero` supplies the identity at `0`. A semigroup of maps
    on observable classes, not a dynamics on configurations.

93. **Stone 69 — symmetry of the translations.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.Bq_TnQ_left`
    (`Phase3/LatticeGauge/WilsonReflectedQuotient.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `n` and `x y : Hq`: `Bq
    (TnQ n x) y = Bq x (TnQ n y)` — the induced translations are symmetric for
    the induced form (algebraic symmetry; no adjoint in a Hilbert space is
    constructed). Route: Result 83 on representatives with `m = n` and `0`,
    i.e. `B μ (Tn n f) g = B μ f (Tn n g)`.

94. **Stone 69 — orthogonality of the projection onto constants.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.Bq_sub_P_P`
    (`Phase3/LatticeGauge/WilsonReflectedProjection.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `x y : Hq`: `Bq (x − P x)
    (P y) = 0`, where `P = mq.smulRight Ω₀`, i.e. `P x = mq x • Ω₀` with `mq`
    the mean induced on the quotient (`liftQ` of `f ↦ ∫ f dμ`, which vanishes
    on `Nul`) and `Ω₀ = cls 1` the class of the constant `1`. The projection
    onto the constant classes is orthogonal for `Bq`; `P_P`, `P_TnQ` and
    `TnQ_P` give `P ∘ P = P` and the commutation `P ∘ TnQ n = TnQ n ∘ P = P`,
    and `Bq_self_eq_sq_add` the decomposition `Bq x x = (mq x)² + Bq (x − P x)
    (x − P x)`.

95. **Stone 69 — decay of the centred class.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.Bq_TnQ_sub_P_le`
    (`Phase3/LatticeGauge/WilsonReflectedProjection.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `n` and `x : Hq`: `Bq (TnQ
    n x − P x) (TnQ n x − P x) ≤ ((q β)²)ⁿ · Bq (x − P x) (x − P x)` — the
    centred part of a class decays geometrically on the diagonal. Route: `TnQ
    n x − P x = TnQ n (x − P x)` by the commutation of Result 94, and Result
    88 on a centred representative. This concerns the squared length `Bq(·,·)`
    of the centred class; the induced length contracts by `(q β)ⁿ`.

96. **Stone 69 — fixed classes of any positive power.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.eq_P_of_fixed`
    (`Phase3/LatticeGauge/WilsonReflectedProjection.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `k ≥ 1` and `x : Hq` with
    `TnQ k x = x`: `x = P x` — the only classes fixed by a positive power of
    the step are the constant classes. Route: let `y = x − P x`.
    By `TnQ_mul_fixed`, `TnQ (k * n) y = y` for every `n`. The centred
    estimate `Bq_TnQ_le_pow` bounds `Bq y y` by
    `(((q β)²)ᵏ)ⁿ · Bq y y`. Since `0 ≤ q β < 1` and `k ≥ 1`, the bound
    tends to zero. Nonnegativity and Result 91 give `y = 0`.
    The converse `TnQ k (P x) = P x` is
    the separate statement `TnQ_P`. The hypothesis `k ≥ 1` is used: at `k = 0`
    every class is fixed.

97. **Stone 69 — exclusion of the eigenvalue minus one.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.eq_zero_of_TnQ_eq_neg`
    (`Phase3/LatticeGauge/WilsonReflectedProjection.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `x : Hq` with `TnQ 1 x =
    −x`: `x = 0` — the eigenvalue `−1` is excluded for the single step. Route:
    applying the step twice gives `TnQ 2 x = x` by linearity and
    composition. Result 96 with `k = 2` gives `x = P x`. Since `TnQ_P`
    fixes the projected class, `x = −x`, hence `x = 0`.
    This excludes `−1` only; it does not exclude every negative
    eigenvalue and does not assert positivity of the single step.

98. **Stone 69 — nonnegative two-step diagonal.**
    `LatticeGauge.LocalLimit.Ext.W66.S69.Bq_TnQ_two_self_nonneg`
    (`Phase3/LatticeGauge/WilsonReflectedProjection.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `x : Hq`: `0 ≤ Bq (TnQ 2
    x) x` — the two-step diagonal is nonnegative. Route: by the symmetry of
    Result 93 and the composition of Result 92, `Bq (TnQ 2 x) x = Bq (TnQ 1 x)
    (TnQ 1 x) ≥ 0` (`Bq_self_nonneg`). Nothing is asserted about the
    single step `Bq (TnQ 1 x) x`: no positivity of one step, no transfer
    matrix, no spectral statement. Details, the modules, the audit and review records and the integration
    record: [`docs/stone69/RESULTS.md`](docs/stone69/RESULTS.md).

99. **Stone 70 — completion of the quotient.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.denseRange_ι`
    (`Phase3/LatticeGauge/WilsonReflectedHilbert.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, with `E` the fresh carrier of `Hq` with the inner product `Bq`, `H =
    Completion E` and `ι : Hq →ₗ[ℝ] H` the linear map through the completion:
    `DenseRange ι`. Route: `Completion.denseRange_coe` through the identity
    equivalence `j : Hq ≃ₗ[ℝ] E`. Separately, `ι_injective`, `norm_ι_sq`
    (`‖ι x‖ ^ 2 = Bq x x`) and `dist_ι_sq` (`dist (ι x) (ι y) ^ 2 = Bq (x −
    y) (x − y)`): the embedding is injective and its distance is the reflected
    distance. No comparison with the topology Lean infers on `Hq` is made or
    needed; `H` is a Hilbert space by the Mathlib instances on completions. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

100. **Stone 70 — self-adjoint time step.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.isSelfAdjoint_T`
    (`Phase3/LatticeGauge/WilsonReflectedHilbert.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, with `T : H →L[ℝ] H` the continuous linear extension of `TnQ 1` through the
    dense range of `ι` (`T_ι : T (ι x) = ι (TnQ 1 x)`; `T_unique`):
    `IsSelfAdjoint T`. Route: `Bq (TnQ 1 x) y = Bq x (TnQ 1 y)` (Result 93)
    on the dense pairs, closed under limits (`induction_ι₂`, `isClosed_eq`),
    then `isSelfAdjoint_iff_isSymmetric`. `opNorm_T_le` gives `‖T‖ ≤ 1`
    separately (from `Bq_TnQ_le`); the equality `‖T‖ = 1` is an external test
    result, not a declaration of the tree. Self-adjointness asserts nothing
    about the sign of `⟪T u, u⟫`. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

101. **Stone 70 — the intermediate norm.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.inner_T_sq_self`
    (`Phase3/LatticeGauge/WilsonReflectedHilbert.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `u : H`: `⟪(T ^ 2) u, u⟫_ℝ = ‖T u‖ ^ 2`. The proof rewrites with
    `pow_two`, `ContinuousLinearMap.mul_apply`, `inner_T` and
    `real_inner_self_eq_norm_sq`. The symmetry lemma `inner_T` also
    underlies Result 100. The two-step pairing determines the
    length after one step, not the intermediate vector;
    `inner_T_sq_self_nonneg` records `0 ≤ ⟪T² u, u⟫`. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

102. **Stone 70 — projection onto the constants.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.isSelfAdjoint_PH`
    (`Phase3/LatticeGauge/WilsonReflectedHilbert.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, with `ω = ι Ω₀` (`norm_ω : ‖ω‖ = 1`, `T_ω : T ω = ω`) and `PH =
    (innerSL ℝ ω).smulRight ω`, so `PH u = ⟪ω, u⟫ • ω` (`PH_apply`):
    `IsSelfAdjoint PH`. Route: `inner_PH_left` and `inner_PH`. Separately
    `PH_PH` (idempotence), `T_PH` and `PH_T` (`T PH = PH T = PH`), `PH_ι`
    (`PH (ι x) = ι (P x)`, the Stone 69 projection) and `norm_sq_eq_PH`
    (`‖u‖ ^ 2 = ‖u − PH u‖ ^ 2 + ‖PH u‖ ^ 2`) identify `PH` as the orthogonal
    projection onto the line of `ω`. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

103. **Stone 70 — decay away from the constants.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.norm_pow_T_sub_PH_le`
    (`Phase3/LatticeGauge/WilsonReflectedHilbert.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `n : ℕ` and `u : H`: `‖(T ^ n) u − PH u‖ ≤ S67.q β ^ n * ‖u − PH u‖`.
    Route: on `ι y` by `Bq_TnQ_le_pow` (Result 95's estimate on the centred
    class `y − P y`, `TnQ_sub_P`) and the square root with nonnegative
    sides; then to all of `H` by `induction_ι` with `isClosed_le`. At `n = 0`
    the two sides are equal. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

104. **Stone 70 — operator norm bound.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.opNorm_pow_T_sub_PH_le`
    (`Phase3/LatticeGauge/WilsonReflectedHilbert.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `n : ℕ`: `‖T ^ n − PH‖ ≤ S67.q β ^ n` in the operator norm of `H →L[ℝ]
    H`. Route: `ContinuousLinearMap.opNorm_le_bound` with Result 103 and
    `norm_sub_PH_le` (`‖u − PH u‖ ≤ ‖u‖`, from Pythagoras). The rate `q β =
    18 (1 − exp (−12β)) ≤ 27/5000` is an upper bound; no optimality is
    claimed. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

105. **Stone 70 — operator norm convergence.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.tendsto_pow_T`
    (`Phase3/LatticeGauge/WilsonReflectedHilbert.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, `Filter.Tendsto (fun n => T ^ n) Filter.atTop (nhds PH)` in the operator
    norm. Route: `Metric.tendsto_atTop` with Result 104 and
    `tendsto_pow_atTop_nhds_zero_of_lt_one` for `0 ≤ q β < 1` in the regime
    (`S67.q_nonneg`, `S67.q_lt_one`). `T_eq_PH_of_q_zero` gives `T = PH` when
    `q β = 0`, in particular at `β = 0`. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

106. **Stone 70 — approximate fixed points.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.norm_sub_PH_le_norm_pow_T_sub`
    (`Phase3/LatticeGauge/WilsonReflectedHilbert.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `k : ℕ` and `u : H`: `(1 − S67.q β ^ k) * ‖u − PH u‖ ≤ ‖(T ^ k) u −
    u‖`. Route: `u − PH u = (u − Tᵏ u) + (Tᵏ u − PH u)`, the triangle
    inequality and Result 103. At `k = 0` the left side is zero. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

107. **Stone 70 — fixed points of positive powers.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.pow_T_eq_self_iff`
    (`Phase3/LatticeGauge/WilsonReflectedHilbert.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `k ≥ 1` and `u : H`: `(T ^ k) u = u ↔ u = PH u`. Route: forward by
    Result 106 with `0 < 1 − (q β)ᵏ` (`pow_lt_one₀`, `q β < 1` in the
    regime); backward by `pow_T_PH`. At `k = 0` the forward direction fails
    in general: every vector is fixed by `T ^ 0`. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

108. **Stone 70 — plane prediction error.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.norm_J_sub_hrV_le`
    (`Phase3/LatticeGauge/WilsonReflectedPlane.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, with `J f = ι (cls f)` and, for `f` local on `s` with `Pos s` and bound `C`
    and `r : ℕ`, `hrV r` the Stone 68 plane predictor `hr μm β χ r s f` as an
    element of `V G` (support `planeSupp r s`, local by `isLocal_hr`): `‖J
    ⟨f, s, C, hs, hf⟩ − J (hrV r hs hf)‖ ≤ ε β C s r`, where `ε β C s r = 2 *
    C * s.card * S67.q β ^ r`. Route: `J_sub`, `norm_J_sq` (`‖J f‖ ^ 2 = B μ
    f f`) and the Stone 68 estimates `risk_hr_sub_L_le` and `risk_sub_L`.
    `tendsto_J_hrV` gives `J (hrV r) → J f` as `r → ∞`. The map `J` factors
    through the quotient and need not be injective on `V`. In the two-sign
    model at `β = 0`, Result 80 and `norm_J_sq` give `‖J F‖² = B μ0 F F = 0`,
    hence `J F = 0` although `∫ F² = 2`. Result 110 applies only to plane
    observables. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

109. **Stone 70 — density of plane images.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.dense_planeSet`
    (`Phase3/LatticeGauge/WilsonReflectedPlane.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, with `planeSet = {u | ∃ g : V G, (∃ t D, Plane t ∧ IsLocal g.1 t D) ∧ u =
    J g}`: `Dense planeSet`. Route: every `J f` is in the closure by Result
    108 (`J_mem_closure_planeSet`), every `ι x` is some `J f`
    (`cls_surjective`) and the range of `ι` is dense (Result 99). The density
    is of the set itself, not only of its span; `eq_zero_of_inner_planeSet`:
    a vector orthogonal to every `J g` is zero. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

110. **Stone 70 — plane norm formula.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.norm_J_sq_plane`
    (`Phase3/LatticeGauge/WilsonReflectedPlane.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `g : V G` local on `t` with `Plane t`: `‖J g‖ ^ 2 = ∫ U, g.1 U ^ 2 ∂μ`.
    Route: `norm_J_sq` and the Stone 68 identity `B_plane_right` (`B μ f h =
    ∫ f · h` for plane `h`, since `Θ h = h`). The identity holds for plane
    observables; it does not identify `H` with the configuration `L²` space
    and does not extend to all local observables. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

111. **Stone 70 — diagonal test.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.T_eq_PH_iff`
    (`Phase3/LatticeGauge/WilsonReflectedPlane.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, `T = PH ↔ ∀ g : V G, (∃ t D, Plane t ∧ IsLocal g.1 t D) → ⟪T (J g), J
    g⟫_ℝ = (∫ U, g.1 U ∂μ) ^ 2`. Route: forward by `inner_PH_J` (`⟪PH (J g),
    J g⟫ = (∫ g)²`, from `inner_ω_ι` and `mq_cls`); backward by
    `sub_eq_zero_of_diag` — a symmetric continuous linear map vanishes once
    its diagonal vanishes on a dense set (Result 109) — applied to `T − PH`,
    using `inner_PH_J` for the diagonal and `inner_T` and `inner_PH` for
    symmetry. Separately, `inner_T_J_plane` gives
    `⟪T (J g), J g⟫ = ∫ (Tn 1 g) · g` for plane `g`.
    `T_ne_PH_iff` is the contrapositive. The reading of the diagonal is an
    identity; whether it differs from `(∫ g)²` for some `g` is a separate
    question. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

112. **Stone 70 — no delayed collision.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.pow_T_eq_iff'`
    (`Phase3/LatticeGauge/WilsonReflectedPlane.lean`): under
    `[μm.IsInvInvariant]`, `Regime β χ`, `HasLocalLaw μm β χ μ`,
    `IsClassFunction χ` and `∀ g, χ g⁻¹ = χ g`, for `k ≥ 1` and `x y : H`: `(T ^ k) x = (T ^ k) y ↔ T x = T y`. Route:
    `pow_T_eq_iff` by induction on the exponent `n + 1`, with
    `T_eq_zero_of_T_T_eq_zero` (`T (T z) = 0 → T z = 0`: `inner_T` gives
    `⟪T z, T z⟫ = ⟪z, T (T z)⟫`). The equivalence at exponent zero would require
    injectivity of `T`, which fails in the two-sign model at `β = 0`: there `T
    = PH` (Result 105), so `T (J X) = 0` while `‖J X‖ = 1` (external test).
    `norm_pow_T_sub_le_of_PH_eq`: when `PH x = PH y`, `‖(T ^ n) x − (T ^ n)
    y‖ ≤ S67.q β ^ n * ‖x − y‖`. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

113. **Stone 70 — adjacent sign observables.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.detector_X`
    (`Phase3/LatticeGauge/WilsonSignCovarianceBridge.lean`): in the two-sign model (group `ℤˣ`, reference
    probability `signLaw`, character `signChar`), for `μ` with `HasLocalLaw
    signLaw β signChar μ`, `0 ≤ β` and `β ≤ 1/40000`, with the regime `regime_sign hβ hs` and the symmetries
    `signChar_isClassFunction`, `signChar_inv`, `Xv : V ℤˣ` the reading `X`
    of the plaquette `p 0` and `cov = (∫ X · Y ∂μ) − (∫ X ∂μ) * (∫ Y ∂μ)`
    for the reading `Y` of the plaquette `p 1`: `⟪(T − PH) (J Xv), J Xv⟫_ℝ =
    cov`. Route: `Tn 1 X = Y` (`Frontier.Tn_one_X`, from `word_translate`),
    `inner_T_J_plane` with `isLocal_X` and `plane_p0`, `inner_PH_J` and `∫ Y
    = ∫ X` (`integral_Tn`). `Frontier.cov_zero_of_beta_zero`: at `β = 0`,
    `cov = 0`, since `T = PH`; hence `Frontier.integral_X_mul_Y_of_beta_zero`.
    An identity under the stated law; nothing is asserted about the value of
    `cov` at any `β > 0`. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

114. **Stone 70 — conditional survival.**
    `LatticeGauge.LocalLimit.Ext.W66.S70.Frontier.pow_T_J_X_ne_PH_of_cov_ne_zero`
    (`Phase3/LatticeGauge/WilsonSignCovarianceBridge.lean`): in the two-sign model (group `ℤˣ`, reference
    probability `signLaw`, character `signChar`), for `μ` with `HasLocalLaw
    signLaw β signChar μ`, `0 ≤ β` and `β ≤ 1/40000`, `cov ≠ 0 → ∀ k ≥ 1, (T ^ k) (J Xv) ≠ PH (J Xv)`. Route: Result 113 gives
    `T (J Xv) ≠ PH (J Xv)` (`Frontier.T_J_X_ne_PH_of_cov_ne_zero`), and
    Result 112 with `pow_T_PH` and `T_PH` excludes a later collision.
    `Frontier.T_ne_PH_of_cov_ne_zero`: `T ≠ PH`. `Frontier.CovPos` is only
    the proposition `0 < cov` for the given measure, with no quantification
    over `β`, no witness and no proof; `Frontier.witness_of_CovPos` restates
    the conclusion under it. Whether some admissible `β > 0` has `cov ≠ 0` is
    open here; no positivity of the step, no spectral statement and no
    statement about other couplings follows. Details, the modules, the audit and review records and the integration
    record: [`docs/stone70/RESULTS.md`](docs/stone70/RESULTS.md).

Kernel certificates: the three capstones of Versions 49–51 are re-checked by a
dedicated CI step on every run; the seven declarations of the Stone 52 capstone
module, the 29 declarations of the two Stone 53 modules, the 13 declarations
of the Stone 54 module, the 68 theorems of the two Stone 55 modules, the
22 theorems of the Stone 56 module, the 19 theorems and 3 definitions of
the Stone 57 module, 22 of the 28 theorems and the 4 definitions of the
Stone 58 module (26 commands; its six remaining auxiliaries were certified by
the auditor's own test) the 36 theorems and 8 definitions of the Stone
59 module (44 commands), the 42 theorems, 6 definitions, structure and
instance of the Stone 60 module (50 commands), the 19 theorems, 2
definitions and instance of the Stone 61 module (22 commands; its `abbrev`
has none), the 63 theorems, 7 definitions, instance and 5 scoped
instances of the three Stone 62 modules (76 commands; its six `abbrev`s have
none), the 126 theorems, 36 definitions and 7 `abbrev`s of the five
Stone 63 modules (169 commands, one per declaration), the 145 theorems,
25 definitions, 3 `abbrev`s and 2 structures of the five Stone 64 modules
(175 commands, one per declaration) and the 135 theorems, 20 definitions,
4 `abbrev`s, 3 instances and 2 structures of the five Stone 65 modules (164
commands, one per declaration), the 228 theorems, 40 definitions,
`abbrev`, 2 instances and scoped instance of the six Stone 66 modules (272
commands, one per declaration) the 196 theorems, 12 definitions, 9
noncomputable definitions and 3 structures of the six Stone 67 modules (220
commands, one per declaration) and the 236 theorems, 20 definitions, 16
noncomputable definitions and 3 scoped instances of the eight Stone 68
modules (275 commands, one per declaration) and the 92 theorems, 8
definitions, 8 noncomputable definitions and `abbrev` of the six Stone 69
modules (109 commands, one per declaration) and the 91 theorems, 6
definitions, 10 noncomputable definitions, 4 noncomputable instances and
`abbrev` of the three Stone 70 modules (112 commands, one per declaration)
carry in-file `#print axioms` certificates emitted during the build. All of them through
Stone 61 report `[propext, Classical.choice, Quot.sound]`; of the 76 Stone
62 outputs, 55 report that triple, 18 report `[propext, Quot.sound]`, 1
reports `[propext]` and 2 (the definitions `c3` and `cd`) depend on no
axiom; of the 169 Stone 63 outputs, 117 report the triple, 35 report
`[propext, Quot.sound]`, 9 report `[propext]` and 8 (definitions) depend on
no axiom; of the 175 Stone 64 outputs, 156 report the triple, 11 report
`[propext, Quot.sound]`, 1 reports `[propext]` and 7 (definitions) depend on
no axiom; of the 164 Stone 65 outputs, 142 report the triple, 20 report
`[propext, Quot.sound]` and 2 (the `abbrev`s `fib` and `Bits`) depend on no
axiom; of the 272 Stone 66 outputs, 254 report the triple, 10 report
`[propext, Quot.sound]`, 1 reports `[propext]` and 7 (definitions) depend on
no axiom; of the 220 Stone 67 outputs, 211 report the triple, 6 report
`[propext, Quot.sound]`, 1 reports `[propext]` and 2 (the definitions `cylD`
and `directed`) depend on no axiom; of the 275 Stone 68 outputs, 229 report
the triple, 29 report `[propext, Quot.sound]`, 16 report `[propext]` and 1
(the definition `σ`) depends on no axiom; of the 109 Stone 69 outputs, 102
report the triple and 7 report `[propext, Quot.sound]`; of the 112 Stone 70
outputs, 110 report the triple and 2 (the geometric lemmas `word_translate`
and `p_zero_add_e0`) report `[propext, Quot.sound]` — every list a subset of the three,
none with `sorryAx`; the three
principal Stone 62 declarations, the five principal Stone 63 declarations,
the eight principal Stone 64 declarations, the nine principal Stone 65
declarations, the twelve principal Stone 66 declarations, the sixteen
principal Stone 67 declarations, the sixteen principal Stone 68
declarations, the sixteen selected Stone 69 declarations and the sixteen
selected Stone 70 declarations report the triple.

## Reproduce

```sh
git clone https://github.com/consensusframework/yang-mills-mass-gap
cd yang-mills-mass-gap/Phase3
lake env true          # materializes the dependencies at the revisions of lake-manifest.json (no `lake update`)
lake exe cache get     # optional: Mathlib build cache
lake build             # 169 modules; ~10–15 min on 2 vCPU with the cache
sha256sum lake-manifest.json   # c376bbe9…1227 before and after: the manifest is not rewritten
```

**Dependency manifest.** `Phase3/lake-manifest.json` (SHA-256
`c376bbe93b56fd85fde0a790889f721c578e2a710c300de77b9de8a0c8dc1227`) pins
Mathlib at `9837ca9d65d9de6fad1ef4381750ca688774e608` (the commit of the tag
`v4.15.0`, `inputRev` `v4.15.0`) and its eight transitive dependencies
(batteries `e8dc5fc1…`, aesop `2689851f…`, Qq `f0c584bc…`, proofwidgets
`2b000e02…` at `v0.0.48`, importGraph `9a0b533c…`, LeanSearchClient
`003ff459…`, plausible `2c57364e…`, Cli `0c8ea32a…`). It is the manifest
resolved by `lake update` from the pins of `Phase3/lakefile.toml` on the
constructor's bench, and the one whose SHA-256 the independent QA1
reproductions of Stones 52, 53 and 54 recorded before and after their builds
(`docs/audits/stone52/reports/RELATORIO_52-A0-QA1.md`,
`docs/audits/stone53/packages/QA1_53_evidence.zip` and
`docs/audits/stone54/packages/QA1_54_evidence.zip`, files
`manifest_pre_build.sha256` / `manifest_post_build.sha256`). It was committed
after the Version 54 snapshot `9358faa2…` (which does not contain it) by the
maintenance commit that also changed the CI to resolve dependencies from it
instead of running `lake update`; the CI checks that every dependency is
checked out at the recorded revision and that the manifest is byte-identical
before and after the build. Do not run `lake update`: it re-resolves the
dependencies and rewrites the manifest.

The CI step `Kernel certificates` (`.github/workflows/lean-ci.yml`) re-checks
the three `#print axioms` certificates of Versions 49–51 with `lake env lean`;
the Stone 52, 53, 54, 55, 56, 57, 58 and 59 certificates are printed by `lake
build` itself (modules `LatticeGauge.ActivityDampingStability`,
`LatticeGauge.ActivityDampingLipschitzInfrastructure`,
`LatticeGauge.ActivityDampingLipschitz`,
`LatticeGauge.ActivityDampingLipschitzRefined`,
`LatticeGauge.ActivityProfileDamping`,
`LatticeGauge.ActivityProfileDampingStability`,
`LatticeGauge.ActivityProfileDampingLocality`,
`LatticeGauge.ActivityProfileDampingMultiRegion`,
`LatticeGauge.ActivityProfileDampingAdditiveCover` and
`LatticeGauge.ActivityProfileDampingOptimalCover`).

## Repository layout

```
Phase3/LatticeGauge/            the verified library (namespace LatticeGauge)
Phase3/lakefile.toml            Lake project, pinned Mathlib
Phase3/lean-toolchain           Lean toolchain pin
formalization.yaml              mathlib-initiative metadata (v0.4)
VERIFICATION_STATUS.md          verification record
RELEASE_NOTES_PEDRA51.md        release notes of Version 51
docs/stone52/RESULTS.md         Stone 52: statement, endpoints, gates, CI and merge record
docs/audits/stone52/            the seven Stone 52 stage-audit packages, reports and the Kimi 3 review
docs/stone53/RESULTS.md         Stone 53: statement, hypotheses, endpoints, modules, CI and merge record
docs/audits/stone53/            Stone 53: QA1 reproduction package, Kimi 3 review, publication record
docs/stone54/RESULTS.md         Stone 54: refined constant, route, review records, CI and merge record
docs/audits/stone54/            Stone 54: QA1 reproduction package, Kimi 3 review, publication record
docs/stone55/RESULTS.md         Stone 55: profile damping, statement, route, endpoints, audit records, CI and merge record
docs/audits/stone55/            Stone 55: QA1 reproduction package, Kimi 3 review with errata, publication record
docs/stone56/RESULTS.md         Stone 56: localized profile damping, statement, route, interfaces, audit records, CI and merge record
docs/audits/stone56/            Stone 56: QA1 reproduction package with its errata, Kimi 3 review, publication record
docs/stone57/RESULTS.md         Stone 57: multi-region composition, statement, route, interfaces, audit/review/execution records, CI and merge record
docs/audits/stone57/            Stone 57: QA1 reproduction package, Kimi K3 review, Manus complementary execution package and report, publication record
docs/stone58/RESULTS.md         Stone 58: additive multiregion cover, statement, route, interfaces, audit and review records, CI and merge record
docs/audits/stone58/            Stone 58: QA1 reproduction package, Kimi review with its errata, publication record
docs/stone59/RESULTS.md         Stone 59: attained optimal budgets for fixed additive covers, statement, route, interfaces, audit and review records, CI and merge record
docs/audits/stone59/            Stone 59: QA1 reproduction package, Gemini and Kimi reviews with their errata, publication record with its CI logs, coordination's log-reading script
docs/stone60/RESULTS.md         Stone 60: the optimal cost as a pseudometric on reach components and the Lipschitz functional, statement, route, interfaces, audit and review records, CI and merge record
docs/audits/stone60/            Stone 60: QA1 reproduction package with its addendum, Kimi review with its two errata, publication record with its CI logs
docs/stone61/RESULTS.md         Stone 61: the metric quotient of a reach component by the optimal cost and the descent of the functional, statement, route, interfaces, audit and review records, CI and merge record
docs/audits/stone61/            Stone 61: QA1 reproduction package, Kimi review with its errata, construction report with its errata, publication record with its CI logs
docs/stone62/RESULTS.md         Stone 62: torus periodicity and the characterization of the mass-gap predicate, the two-sign witness, uniform decay for translated squares up to and including the half-turn, statement, route, interfaces, audit and review records, CI and merge record
docs/audits/stone62/            Stone 62: QA1 reproduction package with its addendum, Kimi review with its errata, construction report with its recovery addendum and two errata, publication record with its CI logs
docs/stone63/RESULTS.md         Stone 63: the two-volume comparison of the connected correlation of two translated squares through a common window and its scalar limit, statement, route, interfaces, audit and review records, CI and merge record
docs/audits/stone63/            Stone 63: QA1 reproduction package, Kimi review with its errata, construction report with its feasibility addendum and errata, publication record with its CI logs and errata
docs/stone64/RESULTS.md         Stone 64: the two-volume comparison of the means of bounded local observables of Z^4, the limit functional (linear, positive, normalized, translation invariant), the Stone 63 covariance recovered, the probability of local events with countable additivity on a common finite support; statement, route, interfaces, audit and review records, CI, merge and docstring-correction record
docs/audits/stone64/            Stone 64: QA1 reproduction package with its addendum A1 and package, Kimi review with its errata, construction report with its feasibility addendum and two errata, publication record with its CI logs
docs/stone65/RESULTS.md         Stone 65: the Stone 64 finite-window laws as a projective family, the covering criterion and Carathéodory extension, the compactness argument through a binary code, existence and uniqueness of the infinite-lattice probability measure with those local laws (standard Borel group or explicit code), countable additivity with variable windows, translation invariance, the integral representation of the limit functional and the covariance of the squares; statement, route, interfaces, audit and review records, CI, merge and comment-correction record
docs/audits/stone65/            Stone 65: QA1 reproduction package with its addendum A1 and package, Kimi review with its errata, construction report with its feasibility addendum and errata, publication record with its CI logs
docs/stone66/RESULTS.md         Stone 66: the Wilson single-link and block laws (the increment of the torus action, product resampling, the normalized replacement of a link and of a finite block under any measure with the Stone 65 local laws), the replacement kernel, invariance, the exterior σ-algebra and the integral DLR identity, consistency for nested blocks, the two-sign model at positive coupling; statement, route, interfaces, audit and review records, CI, merge and docstring-correction record
docs/audits/stone66/            Stone 66: QA1 reproduction package with its addendum A1 and package, Kimi review with its errata, construction report with its feasibility addendum and errata, publication record with its CI logs
docs/stone67/RESULTS.md         Stone 67: the boundary-blind share of the single-link law and the influence coefficients, the layered estimate for two functionals following the same rule, block comparison under arbitrary exteriors and its directed version, the pinball in the sign model, uniqueness of the DLR probability in the regime (at most one without existence hypotheses; exactly one through the Stone 65–66 routes), the spatial covariance bound; statement, route, interfaces, audit and review records, CI, merge and comment-correction record
docs/audits/stone67/            Stone 67: QA1 reproduction package with its addendum A1 and package, Kimi review with its two errata, construction report with its feasibility addendum and errata, publication record with its CI logs
docs/stone68/RESULTS.md         Stone 68: time reflection of the lattice in the plane of sites t = 0, transport of the block kernel across the mirror, the reflected form B(f, g) = E[f Θg] (exact seam, symmetry, semidefinite positivity, invariance of the mean), the optimal plane prediction (infimum of the quadratic risk = E[f²] − B(f, f), gain over the mean = reflected covariance), Cauchy–Schwarz and the two-sided covariance bound, the sign photograph at β = 0 and the U(n) instance; statement, route, interfaces, audit and review records, CI, merge and comment-correction record
docs/audits/stone68/            Stone 68: QA1 reproduction package with its addendum A1, Kimi review with its errata, construction report with its feasibility addendum and errata, publication record with its CI logs
docs/stone69/RESULTS.md         Stone 69: time translations of observables of the closed positive half across the reflected form, transport B(T_m f, T_n g) = B(f, T_{m+n} g), separation at depth 2n, log-convexity of the reflected diagonal, the centred contraction Q(T_n f) ≤ (q²)ⁿ Q(f) without a support prefactor and the contraction about the mean, the null space as the radical, the positive definite form on the algebraic quotient, the translation semigroup and its symmetry, the projection onto the constant classes, the decay of centred classes, the fixed classes, the exclusion of −1 and the nonnegative two-step diagonal; sixteen selected results, route, scope
docs/audits/stone69/            Stone 69: audit record — QA1 report with its addendum A1 and matrices, Kimi review with its errata, construction report with its feasibility addendum and errata, integration summary, provenance table, selected auditor's test sources
docs/stone70/RESULTS.md         Stone 70: the real Hilbert completion of the Stone 69 quotient, the self-adjoint time step and convergence of its powers to the projection onto the constants with operator-norm error at most qⁿ, the density of the plane images and the diagonal test for T = PH, the no-delayed-collision equivalence for k ≥ 1, and the one-step covariance identity in the sign model; sixteen selected results, scope and the two failures of injectivity
docs/audits/stone70/            Stone 70: audit record — QA1 report with its addendum A1 and matrices, Kimi review with its two errata, construction report with its feasibility addendum and errata, integration summary, provenance table, selection of 24 external test sources
LICENSE, LICENSE-DOCUMENTATION  Apache-2.0 (code) / CC BY 4.0 (documentation)
.github/workflows/lean-ci.yml   CI (job build-phase3)
```

## History and archive

The project went through three stages: exploratory formalization (Phase 1),
conditional formalization with explicit assumptions and axioms (Phase 2), and
the finite-lattice library without project-specific scientific axioms (Phase 3). Phases 1 and 2 are legacy:
they do not establish their assumptions, are not in the Phase 3 dependency
tree, and were removed from the active tree after Version 51.

The complete historical tree is preserved, byte for byte, at the tag
[`zenodo-v51`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v51)
(commit `27dde3ffdfd63b052a63680ad85232512959456b`) and at the branch
[`archive/zenodo-v51-full-tree`](https://github.com/consensusframework/yang-mills-mass-gap/tree/archive/zenodo-v51-full-tree).
Version 53 has the GitHub Release
[`zenodo-v53`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v53)
(a simple tag pointing to commit `571b83aadb53838eb8257c015b7c02d3e57d30ad`,
root tree `98bed2c3…`, `Phase3/` tree `99758dfc…`; four assets) and the
Zenodo record [10.5281/zenodo.22750453](https://doi.org/10.5281/zenodo.22750453),
published on 2026-09-14 (confirmed by the coordinator and by a capture of
the record page). Version 52 is the Zenodo record
[10.5281/zenodo.22738731](https://doi.org/10.5281/zenodo.22738731), dated
2026-09-13 by Zenodo,
tag [`zenodo-v52`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v52)
(a simple tag pointing to commit `f4015c5c8e7376a924c3ec3ab3dc7c00097e6085`,
root tree `9087e69d…`, `Phase3/` tree `bf2fae8c…`; GitHub Release with four
assets: the snapshot ZIP, `RELEASE_NOTES_PEDRA52.md`, `MANIFEST_v52.txt` and
`SHA256SUMS.3.txt`, published by the coordinator). Version 54 has the GitHub
Release [`zenodo-v54`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v54)
(a simple tag pointing to commit `9358faa27b44ce24b3b9fe035cba94a68448e034`,
root tree `e378c15e…`, `Phase3/` tree `7d8373f6…`; four assets — the snapshot
ZIP, `RELEASE_NOTES_PEDRA54.md`, `MANIFEST_v54.txt` and `SHA256SUMS.txt` —
published by the coordinator on 2026-09-15; Zenodo record DOI
[10.5281/zenodo.22767474](https://doi.org/10.5281/zenodo.22767474), published
on 2026-09-15 as confirmed by the coordinator and by a capture of the record
page). Version 55 has the GitHub Release
[`zenodo-v55`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v55)
(a simple tag pointing to commit `445cc76b02550291e6524bb1bf631aac4cc86c61`,
root tree `f43b3370…`, `Phase3/` tree `20ffea86…`; four assets — the snapshot
ZIP, `RELEASE_NOTES_PEDRA55.md`, `MANIFEST_v55.txt` and the checksum file,
named `SHA256SUMS.6.txt` on the Release — published by the coordinator on
2026-09-20; Zenodo record DOI
[10.5281/zenodo.22850085](https://doi.org/10.5281/zenodo.22850085), published
on 2026-09-19 as confirmed by the coordinator and by a capture of the record
page). Version 56 has the GitHub Release
[`zenodo-v56`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v56)
(a simple tag pointing to commit `95091fdd07398a7b42901829ad61e4e2c26d5aaa`,
root tree `8b723878…`, `Phase3/` tree `f387f26d…`; four assets — the snapshot
ZIP, `RELEASE_NOTES_PEDRA56.md` as revised by the coordinator before the
upload, `MANIFEST_v56.txt` and the checksum file, named `SHA256SUMS.8.txt` on
the Release — published by the coordinator on 2026-10-01; Zenodo record DOI
[10.5281/zenodo.22949184](https://doi.org/10.5281/zenodo.22949184), published
as confirmed by the coordinator, the exact Zenodo date not established by the
consolidating session). Version 57 has the GitHub Release
[`zenodo-v57`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v57)
(a simple tag pointing to commit `18c6ff084020e52c8932ecfd20e4b19f47efdf02`,
root tree `0f48b8e6…`, `Phase3/` tree `cc1bfb26…`; four assets — the snapshot
ZIP, `RELEASE_NOTES_PEDRA57.md` as updated by the coordinator with the DOI
after the original packaging, `MANIFEST_v57.txt` and `SHA256SUMS.txt`, the
checksum file updated with the notes — published by the coordinator on
2026-10-11; Zenodo record DOI
[10.5281/zenodo.23305142](https://doi.org/10.5281/zenodo.23305142), published
as confirmed by the coordinator, the exact Zenodo date not established by the
consolidating session, which could not reach Zenodo). Version 58 has the
GitHub Release
[`zenodo-v58`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v58)
(a simple tag pointing to commit `52cc0915547a13c0b738b0b506d572d00b011a12`,
root tree `2160cbbd…`, `Phase3/` tree `58a60e8b…`; four assets — the snapshot
ZIP, `RELEASE_NOTES_PEDRA58.md`, `MANIFEST_v58.txt` and `SHA256SUMS.txt` —
published by the coordinator on 2026-10-18; Zenodo record DOI
[10.5281/zenodo.23439473](https://doi.org/10.5281/zenodo.23439473), published
as confirmed by the coordinator, the exact Zenodo date not established by the
consolidating session, which did not consult Zenodo). Version 59 has the
GitHub Release
[`zenodo-v59`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v59)
(a simple tag pointing to commit `2ef6500deeb5dd7ddd70c5f208f690e9e0470353`,
root tree `8113f9b7…`, `Phase3/` tree `c3157cb9…`; one asset,
`V59_QUATRO_ARQUIVOS_PARA_UPLOAD.zip`, a container of the four packaging
files — published by the coordinator on 2026-10-31, read through the GitHub
API; Zenodo record DOI
[10.5281/zenodo.23697327](https://doi.org/10.5281/zenodo.23697327), published
as confirmed by the coordinator and stated in the Release body, the exact
Zenodo date not established by the consolidating session, which did not
consult Zenodo). Version 60 has the GitHub Release
[`Zenodo-v60`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/Zenodo-v60)
(a simple tag, written with a capital Z as created and preserved exactly,
pointing to commit `3c91be1c44033638c9fd002ba6684ca5c736f10e`, root tree
`013189b8…`, `Phase3/` tree `ffabe443…`; four assets — the snapshot ZIP,
`RELEASE_NOTES_PEDRA60.md`, `MANIFEST_v60.txt` and `SHA256SUMS.txt` —
published by the coordinator on 2026-11-23, read through the GitHub API;
Zenodo record DOI
[10.5281/zenodo.24466952](https://doi.org/10.5281/zenodo.24466952), published
as confirmed by the coordinator and stated in the Release body, the exact
Zenodo date not established by the consolidating session, which did not
consult Zenodo). Version 61 has the GitHub Release
[`zenodo-v61`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v61)
(a simple tag pointing to commit `ecc2e892f86ee37575785ac92c654ff510534381`,
root tree `e24d1d43…`, `Phase3/` tree `f7e04518…`; four assets — the
snapshot ZIP, `RELEASE_NOTES_PEDRA61.md`, `MANIFEST_v61.txt` and
`SHA256SUMS.txt` — published by the coordinator on 2026-12-01, read through
the GitHub API; Zenodo record DOI
[10.5281/zenodo.24659882](https://doi.org/10.5281/zenodo.24659882), published
as informed by the coordinator and stated in the Release body, the exact
Zenodo date not established by the consolidating session, which did not
consult Zenodo). Version 62 has the GitHub Release
[`zenodo-v62`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v62)
(a simple tag pointing to commit `57893cf2d46ef7b8c58b569c0cdc87171638f3fa`,
root tree `4ab5fa93…`, `Phase3/` tree `0c19bd13…`; four assets — the
snapshot ZIP, `RELEASE_NOTES_PEDRA62.md`, `MANIFEST_v62.txt` and
`SHA256SUMS.txt` — published by the coordinator on 2026-12-15, read through
the GitHub API; Zenodo version DOI
[10.5281/zenodo.25234588](https://doi.org/10.5281/zenodo.25234588)
**reserved**, as informed by the coordinator and stated in the Release body,
not confirmed as published by the consolidating session, which did not
consult Zenodo). Version 63 has the GitHub Release
[`zenodo-v63`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v63)
(a simple tag pointing to commit `509d79a3b75317bcdf9a197994815d8401d08571`,
root tree `0923e85a…`, `Phase3/` tree `f39cd2bf…`; four assets — the
snapshot ZIP, `RELEASE_NOTES_PEDRA63.md`, `MANIFEST_v63.txt` and
`SHA256SUMS.txt` — published by the coordinator on 2026-12-16, read through
the GitHub API; Zenodo version DOI
[10.5281/zenodo.25293498](https://doi.org/10.5281/zenodo.25293498) cited in
the Release and recorded as **reserved**, as informed by the coordinator, not
confirmed as published by the consolidating session, which did not consult
Zenodo). Version 64 has the GitHub Release
[`zenodo-v64`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v64)
(a simple tag pointing to commit `465911cca8bee600cb3a301a08a70068d2f22e0a`,
root tree `f2ff6e0d…`, `Phase3/` tree `84e0553c…`; four assets — the
snapshot ZIP, `RELEASE_NOTES_PEDRA64.md`, `MANIFEST_v64.txt` and
`SHA256SUMS.txt` — published by the coordinator on 2026-12-17, read through
the GitHub API; Zenodo version DOI
[10.5281/zenodo.25322874](https://doi.org/10.5281/zenodo.25322874) cited in
the Release and recorded as **reserved**, as informed by the coordinator, not
confirmed as published by the consolidating session, which did not consult
Zenodo). Version 65 has the GitHub Release
[`zenodo-v65`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v65)
(a simple tag pointing to commit `eb0a3d86b65997e0971ceb4255003e9e7c29ba49`,
root tree `58e1bc94…`, `Phase3/` tree `064c292d…`; four assets — the snapshot
ZIP, `RELEASE_NOTES_PEDRA65.md`, `MANIFEST_v65.txt` and `SHA256SUMS.txt` —
published by the coordinator on 2026-12-18, read through the GitHub API;
Zenodo version DOI
[10.5281/zenodo.25392041](https://doi.org/10.5281/zenodo.25392041) cited in
the release notes asset and recorded as **reserved**, as informed by the
coordinator, not confirmed as published by the consolidating session, which
did not consult Zenodo). Stone 66, integrated later at `04dd3f2b…` and
corrected in one docstring line at `2366e4dd…`, was documented in
[PR #66](https://github.com/consensusframework/yang-mills-mass-gap/pull/66)
(merge `6e3ae992…`) and corrected at `d0a907e8…`
([PR #67](https://github.com/consensusframework/yang-mills-mass-gap/pull/67)).
Version 66 has the GitHub Release
[`zenodo-v66`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v66)
(a simple tag pointing to commit `d0a907e83905381a95f6d43c9916cc1ea24b8d6d`,
root tree `6249764d…`, `Phase3/` tree `b047f9fe…`; four assets — the snapshot
ZIP, `RELEASE_NOTES_PEDRA66.md`, `MANIFEST_v66.txt` and `SHA256SUMS.txt` —
published by the coordinator on 2026-12-20, read through the GitHub API;
Zenodo version DOI
[10.5281/zenodo.25428698](https://doi.org/10.5281/zenodo.25428698),
**published** as informed by the coordination, which checked the public
record (date displayed 2026-12-19); the release notes asset, written at
packaging, calls it reserved; the consolidating session did not consult
Zenodo). Version 67 has the GitHub Release
[`zenodo-v67`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v67)
(a simple tag pointing to commit `cd862831c98d5bbab8413d2bd6f0c389a2825700`,
root tree `ca06d776…`, `Phase3/` tree `60b0748f…`; four assets — the snapshot
ZIP, `RELEASE_NOTES_PEDRA67.md`, `MANIFEST_v67.txt` and `SHA256SUMS.txt` —
published by the coordinator on 2026-12-22, read through the GitHub API) and
the Zenodo version DOI
[10.5281/zenodo.25505697](https://doi.org/10.5281/zenodo.25505697),
recorded as **published** as informed by the coordination, which checked
both channels; the consolidating session did not consult Zenodo — the most
recent Zenodo record recorded as published. Version 68 has the GitHub
Release
[`zenodo-v68`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v68)
(a simple tag pointing to commit `6b0fe0d833393aba69009f98ba1442b71952d77c`,
root tree `6d47e073…`, `Phase3/` tree `8148c2d4…`; four assets — the snapshot
ZIP, `RELEASE_NOTES_PEDRA68.md`, `MANIFEST_v68.txt` and `SHA256SUMS.txt` —
published by the coordinator on 2026-12-28, read through the GitHub API;
the Zenodo version DOI
[10.5281/zenodo.25692856](https://doi.org/10.5281/zenodo.25692856) is cited
in the Release body and in the release notes asset and recorded as
**reserved**, as informed by the coordinator; its publication on Zenodo was
not confirmed by the consolidating session, which did not consult Zenodo) —
the most recent GitHub Release; Stone 68 is part of it (integrated at
`690adf64…`, corrected in two comment lines at `9412a741…`, consolidated at
`69fb63f0…` and corrected at `6b0fe0d8…`). Version 69 has the GitHub Release
[`zenodo-v69`](https://github.com/consensusframework/yang-mills-mass-gap/releases/tag/zenodo-v69)
(a simple tag pointing to commit `121378ea4a976be432efdc514d3e304ac1da7203`,
root tree `1237a177…`, `Phase3/` tree `f607813c…`; four assets — the snapshot
ZIP, `RELEASE_NOTES_PEDRA69.md`, `MANIFEST_v69.txt` and `SHA256SUMS.txt` —
published by the coordinator on 2026-12-29, read through the GitHub API); the
Zenodo version DOI
[10.5281/zenodo.25765196](https://doi.org/10.5281/zenodo.25765196) is cited
in the Release body and in the release notes asset and recorded as
**reserved**, as informed by the coordinator at packaging; its publication on
Zenodo was not confirmed by the consolidating session, which did not consult
Zenodo — the most recent GitHub Release; Stone 69 is part of it (integrated at
`802d9aed…`, consolidated at `2ccd5961…` and corrected at `121378ea…`). Stone
70, integrated later at `00dd9807…` and clarified in eight comment lines at
`74b4ae426747623fbc5ca524262b4e6f90d35b57`, is documented here by commit; it has no version, tag or DOI.
Consult the release materials for the final identifiers.
Previous versions:
Version 51 — [10.5281/zenodo.22305341](https://doi.org/10.5281/zenodo.22305341)
(tag `zenodo-v51`); Version 50 — [10.5281/zenodo.22162464](https://doi.org/10.5281/zenodo.22162464)
(tag `zenodo-v50`); Version 49 — [10.5281/zenodo.22050763](https://doi.org/10.5281/zenodo.22050763)
(tag `zenodo-v49`); concept DOI (all versions) — [10.5281/zenodo.17397622](https://doi.org/10.5281/zenodo.17397622).

## Methodology

The project is coordinated by **Jucelha Carvalho** (Smart Tour Brasil,
[ORCID 0009-0004-6047-2306](https://orcid.org/0009-0004-6047-2306)) under the
**Consensus Framework**, a human-led method for coordinating several AI
models in separate roles (architecture and specification, Lean
implementation, reproduction, adversarial review, custody audit), with the
human coordinator holding credentials, integration and release. For Versions
49–51 every accepted gate went through written specification → Lean
implementation → verifiable git bundle → reproduction on a pinned bench →
GitHub Actions CI → integration by merge commit → post-merge CI on `main`,
with the publication steps executed through the coordinator's machine. For
Stone 52 the same chain was kept, with two changes of process: each gate was
audited, before publication, by a separate Claude Fable 5.1 instance on its
own bench (seven stage audits, preserved in
[`docs/audits/stone52/`](docs/audits/stone52/README.md); after integration,
one final adversarial review by Kimi 3, a different model family, by reading
and without Lean execution, with two corrective addenda), and the publication
steps (push of the audited bundle, pull request, merge after green CI) were
executed by a Claude Fable 5.1 instance in Claude Code under written per-gate
authorization, with repository access granted by the coordinator, who holds
the credentials, the branch ruleset and the release decisions. For Stone 53
(scientific architecture by GPT Astra) the two modules were built and, after
the audit, published by one Claude Fable 5.1 instance in Claude Code with an
executable Lean bench; the candidate was reproduced by execution by a separate
Claude Fable 5.1 instance on its own bench (QA1, same model, not blind) and
reviewed adversarially by reading by Kimi 3, a different model family,
without Lean execution (one review with one errata); both records are
preserved in [`docs/audits/stone53/`](docs/audits/stone53/README.md). Stone 54
(scientific architecture and review by GPT Astra, from a proposal in section
E.3 of an antecedents research report on Stone 53) followed the same chain:
construction and publication by the same Claude Fable 5.1 instance, one QA1
reproduction by execution by a separate instance (same model, not blind), one
adversarial review by reading by Kimi 3 (no Lean execution, not blind), all
preserved in [`docs/audits/stone54/`](docs/audits/stone54/README.md). Stone 55
(scientific architecture and review by GPT Astra: feasibility, construction,
publication and consolidation tapes) followed the same chain: construction
and publication by the same Claude Fable 5.1 instance, one QA1 reproduction by
execution by a separate instance (same model, not blind), one adversarial
review by reading by Kimi 3 (no Lean execution, not blind) with one errata on
the attribution of the tests, all preserved in
[`docs/audits/stone55/`](docs/audits/stone55/README.md). Stone 56
(scientific architecture and review by GPT Astra: feasibility, construction,
publication and consolidation tapes) followed the same chain: a feasibility
study with disposable Lean tests, construction and publication by the same
Claude Fable 5.1 instance, one QA1 reproduction by execution by a separate
instance (same model, not blind) with one errata by that instance to its own
audit record, one adversarial review by reading by Kimi 3 (no Lean
execution, not blind), all preserved in
[`docs/audits/stone56/`](docs/audits/stone56/README.md). Stone 57
(scientific architecture and review by GPT Astra / Can: feasibility,
construction, integration and consolidation tapes) followed the same chain
— a feasibility study with disposable Lean tests, construction and
publication by the same Claude Fable 5.1 instance, one QA1 reproduction by
execution by a separate instance (same model, not blind), one adversarial
review by reading by Kimi K3 (no Lean execution, not blind) — with one
addition: a complementary re-execution of the auditor's tests on a third
bench, the Manus Sandbox platform (the model identifier not exposed; a
re-execution, not an additional audit), all preserved in
[`docs/audits/stone57/`](docs/audits/stone57/README.md). Stone 58
(scientific architecture and review by GPT Astra / Can: a single tape for
feasibility and construction, then integration and consolidation tapes)
followed the chain of Stone 53: a feasibility study with disposable Lean
tests, construction and publication by the same Claude Fable 5.1 instance,
one QA1 reproduction by execution by a separate instance (same model, not
blind), one adversarial review by reading by Kimi (no Lean execution, not
blind) with one errata by the reviewer to its own report, all preserved in
[`docs/audits/stone58/`](docs/audits/stone58/README.md); no third-bench
execution was received for this stone. Stone 59 (scientific architecture
and review by GPT Astra / Can: a single tape for feasibility and
construction, then integration and consolidation tapes) followed the same
chain with one addition: a feasibility study with disposable Lean tests,
construction and publication by the same Claude Fable 5.1 instance, one QA1
reproduction by execution by a separate instance (same model, not blind),
and **two** adversarial reviews by reading, by Gemini (web interface; the
model version not exposed; no Lean execution, no hash recomputation, not
blind) and by Kimi (no Lean execution, not blind), each with one errata by
the reviewer to its own report prompted by the coordination's conference,
all preserved in [`docs/audits/stone59/`](docs/audits/stone59/README.md);
no third-bench execution was received for this stone. Stone 60 (scientific
architecture and review by GPT Astra / Can: feasibility, construction,
integration and consolidation tapes) followed the chain of Stone 58 with
one addendum and two errata: a feasibility study with disposable Lean
tests, construction and publication by the same Claude Fable 5.1 instance,
one QA1 reproduction by execution by a separate Claude instance (session
model id `claude-fable-5-2`, same model family, not blind) with one
addendum A1 closing a custody pendency of its own record, and one
adversarial review by reading by Kimi (no Lean execution, not blind) with
two errata by the reviewer to its own report prompted by the coordination's
conference, all preserved in
[`docs/audits/stone60/`](docs/audits/stone60/README.md); no Gemini review
and no third-bench execution were received for this stone. Stone 61
(scientific architecture and review by GPT Astra / Can: feasibility,
construction, integration and consolidation tapes) followed the same chain:
a feasibility study with disposable Lean tests, construction and
publication by the same Claude Fable 5.1 instance (with one errata by the
constructor to its own construction report, on where the branch existed),
one QA1 reproduction by execution by a separate Claude instance (session
model id `claude-fable-5-2`, same model family, not blind), and one
adversarial review by reading by Kimi (no Lean execution, not blind) with
one errata by the reviewer to its own report prompted by the coordination's
observations, all preserved in
[`docs/audits/stone61/`](docs/audits/stone61/README.md); no Gemini review and
no third-bench execution were received for this stone. Stone 62 (scientific
architecture and review by GPT Astra / Can: feasibility, construction,
integration and consolidation tapes) followed the same chain, with one
incident of custody: a feasibility study with disposable Lean tests,
construction by the same Claude Fable 5.1 instance, whose session container
was replaced by the platform between the construction and the audit (the
candidate, delivered as a bundle, was restored as the same Git object and
the lost originals recovered from the coordination's copies, recorded in a
recovery addendum; two errata by the constructor to its own report followed
the audit), one QA1 reproduction by execution by a separate Claude instance
(session model id `claude-fable-5-2`, same model family, not blind) with one
addendum A1 closing a pendency of its own record and correcting two of its
own sentences, one adversarial review by reading by Kimi (no Lean
execution, not blind) with one errata by the reviewer to its own report
prompted by the coordination's observations, and publication by the
constructing instance from a fresh clone, all preserved in
[`docs/audits/stone62/`](docs/audits/stone62/README.md); no Gemini review
and no third-bench execution were received for this stone. Stone 63
(scientific architecture and review by GPT Astra / Can: two exploratory
essays on a common and a growing window between two volumes, then the
feasibility, construction, integration and consolidation tapes) followed
the same chain: a feasibility study with disposable Lean tests and an
addendum by the constructor to its feasibility report, construction by the
same Claude Fable 5.1 instance with one errata to its construction report
after the audit, one QA1 reproduction by execution by a separate Claude
instance (session model id `claude-fable-5-2`, same model family, not blind)
with four documentary findings on the constructor's materials and no
addendum, one adversarial review by reading by Kimi (no Lean execution, not
blind) with one errata by the reviewer to its own report prompted by the
coordination's tape, publication by the constructing instance from a fresh
clone with one errata to its publication report, all preserved in
[`docs/audits/stone63/`](docs/audits/stone63/README.md); no Gemini review
and no third-bench execution were received for this stone. Stone 64
(scientific architecture and review by GPT Astra / Can: the feasibility,
construction, integration, docstring-correction and consolidation tapes,
with Lean controls on projections and events proposed to the constructor and
to the auditor) followed the same chain: a feasibility study with disposable
Lean tests on the Version 63 base and an addendum by the constructor to its
feasibility report, construction by the same Claude Fable 5.1 instance with
two errata (one after the audit, one before the publication), one QA1
reproduction by execution by a separate Claude instance (session model id
`claude-fable-5-2`, same model family, not blind) with an addendum A1 of its
own, one adversarial review by reading by Kimi (no Lean execution, not
blind) with one errata by the reviewer to its own report prompted by the
coordination's tape, publication by the constructing instance from a fresh
clone, then the correction of one docstring in a separate pull request by
the same instance, all preserved in
[`docs/audits/stone64/`](docs/audits/stone64/README.md); no Gemini review
and no third-bench execution were received for this stone. Stone 65
(scientific architecture and review by GPT Astra / Can: the feasibility,
construction, integration, comment-correction and consolidation tapes, with
the prototype of the coding route, six Lean bridges proposed to the
constructor and two controls proposed to the auditor) followed the same
chain: a feasibility study with disposable Lean tests on the Version 64 base
and an addendum by the constructor to its feasibility report, construction
by the same Claude Fable 5.1 instance with one errata to its construction
record after the audit, one QA1 reproduction by execution by a separate
Claude instance (session model id `claude-fable-5-2`, same model family, not
blind) with an addendum A1 of its own, one adversarial review by reading by
Kimi (no Lean execution, not blind) with one errata by the reviewer to its
own report prompted by the coordination's tape, publication by the
constructing instance from a fresh clone, then the correction of three
comment lines in a separate pull request by the same instance, all preserved
in [`docs/audits/stone65/`](docs/audits/stone65/README.md); no Gemini review
and no third-bench execution were received for this stone. Stones 66, 67
and 68 followed the same chain, as recorded in their audit directories.
Stone 69 (scientific architecture and review by GPT Astra / Can: the
feasibility, construction, integration and consolidation tapes, with a probe
of the base, three Lean bridges proposed to the constructor and an algebraic
probe proposed to the auditor) followed the same chain: a feasibility study
with disposable Lean tests on the Version 68 base and an addendum by the
constructor to its feasibility report, construction by the same Claude Code
constructing instance with one errata to its construction record after the
audit, one QA1 reproduction by execution by a separate Claude instance
(session model id `claude-fable-5-2`, same model family, not blind) with an
addendum A1 of its own, one adversarial review by reading by Kimi (no Lean
execution, not blind) with one errata by the reviewer to its own report
prompted by the coordination's tape, and publication by the constructing
instance from a fresh clone, with no comment correction. Selected records are in
[`docs/audits/stone69/`](docs/audits/stone69/README.md); no Gemini review
and no third-bench execution were received for this stone. Stone 70
(scientific architecture and review by GPT Astra / Can: the feasibility,
construction, correction, integration, precision and consolidation tapes,
with six Lean probes and Python controls of the base, six Lean bridges
proposed to the constructor and the eight-line comment patch) followed the
same chain: a feasibility study with disposable Lean tests on the Version 69
base and an addendum by the constructor to its feasibility report,
construction by the same Claude Code constructing instance with one errata
to its construction record after the audit, one QA1 reproduction by execution
by a separate Claude instance (session model id `claude-fable-5-2`, same model
family, not blind) with an addendum A1 and corrected matrices of its own, one
adversarial review by reading by Kimi (no Lean execution, not blind) with two
errata by the reviewer to its own report prompted by the coordination's
tapes, publication by the constructing instance from a fresh clone, then the
clarification of eight comment lines in a separate pull request by the same
instance. Selected records are in
[`docs/audits/stone70/`](docs/audits/stone70/README.md); no Gemini review
and no third-bench execution were received for this stone.
The Consensus Framework was the winner of the UN Tourism Global Artificial
Intelligence Challenge 2025; that recognition concerns the methodology and is
not a review or endorsement of the mathematics here, which rests solely on
the Lean 4 kernel and CI.

AI cross-validation is not a substitute for mathematical peer review. A
machine-checked proof shows that a formal conclusion follows from its formal
definitions and hypotheses, not that the formalization captures every aspect
of the physical Yang–Mills problem.

## Authors

Authorship is collective, human–AI: every AI model that contributed
materially is a coauthor, identified as an AI model; developer companies are
not authors, participants or affiliations. Jucelha Carvalho is the human
author, coordinator, release custodian and responsible party, not the sole
author. Roles are not rankings; the repository exists because they were
cumulative.

- **Jucelha Carvalho (Smart Tour Brasil)** — coordination, scope and epistemological decisions, provenance, custody, integration supervision, release authorization.
- **GPT-5.6 "Sol" (AI model)** — theorem and stone architecture, formal specifications, scope control, mathematical review, audit methodology (including the scientific architecture of Stone 52).
- **GPT Astra (AI model)** — review of the Stone 52 integration, custody checks on GitHub, architecture and review of the Stone 52 documentary consolidation; scientific architecture of Stones 53 to 70 (feasibility, construction, publication and consolidation tapes; for Stones 57 to 70 under the name Can; for Stone 70 also the six Lean probes and the Python controls of the feasibility tape, the six Lean bridges proposed to the constructor, the eight-line patch of the comment clarification and the readers and validation scripts of the certificate maps; for Stone 63 also the two exploratory essays on a common and a growing window between two volumes; for Stone 64 also the Lean controls on projections and events proposed to the constructor and to the auditor, and the one-line patch of the docstring correction; for Stone 65 also the prototype of the coding route, the six Lean bridges proposed to the constructor, the two controls proposed to the auditor and the three-line patch of the comment correction; for Stone 66 also the Lean controls C0–C2 and the Python control of the sign model of the feasibility tape, the eight Lean bridges proposed to the constructor, the probe proposed to the auditor and the one-line patch of the docstring correction; for Stone 67 also the API control and the abstract Lean prototypes of the feasibility tape, the Python control of the pinball geometry, the nine Lean bridges proposed to the constructor, the probe proposed to the auditor and the 45-line patch of the comment correction) and review of their sources, Git objects, evidence, packages and logs, without a Lean build of its own; review of the Version 52 to 62 release packages; for Stone 62, also the rescue package after the constructor's container replacement and the control scripts of the certificate maps used by the publication; for Stones 63 to 68, the comparator, reference files and validation scripts of the certificate maps used by the publications, the corrections and the consolidations; for Stone 68, also the four Lean prototypes of the feasibility tape, the Python controls of the mirror geometry and the sign photograph, the ten Lean bridges proposed to the constructor, the two-line comment patch and the readers of the publication, the correction and the consolidation; for Stone 69, also the probe of the feasibility tape, the three Lean bridges proposed to the constructor, the algebraic probe proposed to the auditor, the readers and validation scripts of the certificate maps used by the publication and the consolidation, the integration summary and the provenance records of `docs/audits/stone69/`; for Stone 59, also the documentary conference of the CI logs and the portable log-reading script preserved in `docs/audits/stone59/tools/`.
- **Claude Fable 5 (AI model)** — Lean 4 implementation and debugging of the Phase 3 stones through 50, CI integration, initial Stone 51 iterations.
- **Claude Fable 5.1 (AI model)** — Lean implementation of Stones 51, 52 and 53, publication and integration operations, hygiene audits, post-51 reorganization; for Stone 52, also the seven stage audits (a separate instance from the implementer, same model) and the publication operations in Claude Code; for Stones 53 to 65, construction and publication in one Claude Code instance with an executable Lean bench (for Stone 61 with one errata by the constructor to its own construction report; for Stone 62 with a recovery addendum after the replacement of the session's container and two errata to its own report; for Stone 63 with the two exploratory essays, an addendum to its feasibility report, one errata to its construction report and that addendum, and one errata to its publication report; for Stone 64 with a feasibility essay of seven private files, an addendum to its feasibility report, two errata to its construction record, and the correction of one docstring in a separate pull request after the publication; for Stone 65 with a feasibility essay of seven private files, an addendum to its feasibility report, one errata to its construction record, and the correction of three comment lines in a separate pull request after the publication), the QA1 reproductions by a separate instance (same model, not blind; for Stone 56 with an errata by that instance to its own record; for Stones 60 to 70 the auditing instance declares the session model id `claude-fable-5-2`, and for Stones 60, 62, 64, 65, 66, 67, 68 and 69 issued an addendum A1 to its own record), the documentary consolidations, the maintenance after the Version 54 snapshot, and the packaging of the Version 52 to 65 release assets.
- **Claude Code constructing instance (AI model; the Stone 66 module headers credit "Claude Code (constructor instance)" without a model identifier, as accepted by the coordination; same model family as the QA1 auditing instance, as that instance declares)** — for Stone 66, the feasibility essay (six private production files and a test file, an integrator of 324 names), an addendum to its feasibility report, the construction and publication in one Claude Code instance with an executable Lean bench, one errata to its construction record, the correction of one docstring line in a separate pull request after the publication, the documentary consolidation, the editorial correction and the packaging of the Version 66 release assets; for Stone 67, the feasibility essay (eight private production files and a test file, an integrator of 299 names), an addendum to its feasibility report, the construction and publication in the same Claude Code instance with an executable Lean bench, one errata to its construction record, the correction of 45 comment lines in a separate pull request after the publication, and the documentary consolidation; for Stone 68, the feasibility essay (eight private production files, a test file and an optional `U(n)` file, an integrator of 351 names), an addendum to its feasibility report, the construction and publication in the same Claude Code instance with an executable Lean bench, one errata to its construction record, the correction of two comment lines in a separate pull request after the publication, the documentary consolidation and the packaging of the Version 68 release assets; for Stone 69, the feasibility essay (six private production files, a test file and an integrator of 169 names), an addendum to its feasibility report, the construction and publication in the same Claude Code instance with an executable Lean bench, one errata to its construction record, and the documentary consolidation (no comment correction). For Stone 70, the feasibility essay (four private production files with 182 declarations and an integrator, the frontier G limited to the bridge lemmas), an addendum to its feasibility report, the construction and publication in the same Claude Code instance with an executable Lean bench, one errata to its construction record, the clarification of eight comment lines in a separate pull request after the publication, and the documentary consolidation.
- **Kimi 3 (AI model)** — external adversarial mathematical review of Stones 47–51 (audits, not build reproductions); for Stone 52, the final adversarial mathematical and code review of the integrated state `00600e0…` with two corrective addenda (reading only, no Lean execution), preserved in `docs/audits/stone52/kimi/`; for Stone 53, the final adversarial review of the candidate `abad166…` with one errata (reading only, no Lean execution, not blind), preserved in `docs/audits/stone53/kimi/`; for Stone 54, the adversarial review of the scientific merge `9c0f6fd…` (reading and mathematical analysis, no Lean execution, not blind), preserved in `docs/audits/stone54/kimi/`; for Stone 55, the adversarial review of the candidate `0c50b6d…` and the scientific merge `d6ce3d7…` with one errata on the attribution of the tests (reading and mathematical analysis, no Lean execution, not blind), preserved in `docs/audits/stone55/kimi/`; for Stone 56, the adversarial review of the candidate `a2fcf8e…` and the scientific merge `ead4814…` (reading and mathematical analysis, no Lean execution, not blind), preserved in `docs/audits/stone56/kimi/`; for Stone 57, the adversarial review of the candidate `c936d46…` and the scientific merge `b66c255…` (reading and mathematical analysis with own custody checks, no Lean execution, not blind), preserved in `docs/audits/stone57/kimi/`, where the review identifies itself as "Kimi K3"; for Stone 58, the adversarial review of the integrated merge `69706b9…` and the candidate `d942edd…` with one errata C1 by the reviewer to its own report (reading and mathematical analysis with own custody checks, no Lean execution, not blind), preserved in `docs/audits/stone58/kimi/`, where the documents identify the reviewer as "Kimi (Moonshot AI)"; for Stone 59, the adversarial review of the candidate `dcd6e6b…` against the public base `52cc091…` with one errata C1 by the reviewer to its own report (reading and mathematical analysis with own custody checks on the packaged files and the public Git objects, no Lean execution, not blind; the commit object not yet published at the time), preserved in `docs/audits/stone59/kimi/`, again as "Kimi (Moonshot AI)"; for Stone 60, the adversarial review of the candidate `778e2c7…` against the public base `2ef6500…` with two errata C1 and C2 by the reviewer to its own report (reading and mathematical analysis with own custody checks, no Lean execution, not blind), preserved in `docs/audits/stone60/kimi/`, where the documents identify the reviewer as "Kimi (K-ADV)"; for Stone 61, the adversarial review of the candidate `bbff850…` against the public base `3c91be1…` with one errata C1 by the reviewer to its own report prompted by the coordination's observations (reading and mathematical analysis with own custody checks cross-checked against Git, no Lean execution, not blind), preserved in `docs/audits/stone61/kimi/`, again as "Kimi (K-ADV)"; for Stone 62, the adversarial review of the candidate `c262bfc…` against the public base `ecc2e89…` with one errata C1 by the reviewer to its own report prompted by the coordination's observations (reading and mathematical analysis with own custody checks cross-checked against Git, no Lean execution, not blind), preserved in `docs/audits/stone62/kimi/`, again as "Kimi (K-ADV)"; for Stone 63, the adversarial review of the candidate `50dec45…` against the public base `57893cf…` on six axes, the passage to the limit as the special target, with one errata C1 by the reviewer to its own report prompted by the coordination's tape (reading and mathematical analysis with own custody checks cross-checked against Git, no Lean execution, not blind), preserved in `docs/audits/stone63/kimi/`, again as "Kimi (K-ADV)"; for Stone 64, the adversarial review of the candidate `5c3ac0a…` against the public base `509d79a…` on six axes, with one errata C1 by the reviewer to its own report prompted by the coordination's tape (reading and mathematical analysis with own custody checks cross-checked against Git, no Lean execution, not blind), preserved in `docs/audits/stone64/kimi/`, again as "Kimi (K-ADV)"; for Stone 65, the adversarial review of the candidate `7beefe0…` against the public base `465911c…` on seven axes, the binary code as the central attack, with an optional challenge and one errata C1 by the reviewer to its own report prompted by the coordination's tape (reading and mathematical analysis with own custody checks cross-checked against Git, no Lean execution, not blind), preserved in `docs/audits/stone65/kimi/`, again as "Kimi (K-ADV)", the errata naming the model "Kimi K3 (Moonshot AI)"; for Stone 66, the adversarial review of the candidate `74a4ed7…` against the public base `eb0a3d8…` on eight axes, with a matrix of the dangerous alternatives tried, an optional challenge (an event measurable globally but not for the exterior σ-algebra) and one errata C1 by the reviewer to its own report prompted by the coordination's tape (reading and mathematical analysis with own custody checks, no Lean execution, not blind), preserved in `docs/audits/stone66/kimi/`, as "Kimi (Moonshot AI)", the exact model version not exposed by its environment; for Stone 67, the adversarial review of the candidate `b30f4bc…` against the public base `d0a907e…` on eight axes, with a table of 19 attempts, an optional challenge (a third layer: refuted in both arms) and two errata C1 and C2 by the reviewer to its own report prompted by the coordination's tapes (reading and mathematical analysis with own custody checks, no Lean execution, not blind; the C1 pass used local Git on the supplied objects although its tape said no Git, as C2 declares), preserved in `docs/audits/stone67/kimi/`, again as "Kimi (Moonshot AI)"; for Stone 68, the adversarial review of the candidate `29824ba7…` against the public base `cd862831…` on eight axes, with eight attempted refutations, an optional challenge (proved for plane factors, refuted outside the plane) and one errata C1 by the reviewer to its own report prompted by the coordination's tape (reading and mathematical analysis with own custody checks and exact recomputations, no Lean execution, not blind), preserved in `docs/audits/stone68/kimi/`, again as "Kimi (Moonshot AI)"; for Stone 69, the adversarial review of the candidate `92e6896f…` against the public base `6b0fe0d8…` on eight axes, with eight attempted refutations, an optional challenge on saturation (decided in both arms: the first holds, the second fails) and one errata C1 by the reviewer to its own report prompted by the coordination's tape (reading, mathematical analysis and finite controls with own custody checks, no Lean execution, not blind), preserved in `docs/audits/stone69/kimi/`, the public copy carrying the attribution adopted by its errata, "Kimi, revisor adversarial independente". For Stone 70, the adversarial review of the candidate `c22c8c49…` against the public base `121378ea…` by reading and mathematical analysis on eight axes with own custody checks (no Lean execution, not blind), with two errata C1 and C2 to its own report, C2 superseding point 2(a) of C1, verdict unchanged, preserved in `docs/audits/stone70/kimi/`.
- **Gemini (AI model; web interface, model version not exposed)** — for Stone 59, an adversarial review of the candidate `dcd6e6b…` by reading and mathematical analysis (no Lean execution, no hash recomputation, not blind) with one errata C1 to its own report, preserved in `docs/audits/stone59/gemini/` (the first part as received; the continuation and the errata as transcriptions by the coordination). The review identifies itself only as an instance of Gemini in the web interface; it is recorded under that identity and not attributed to the "Gemini 3 Pro" of the early phases or to any other version. Gemini did not take part in the Stone 60, 61, 62, 63, 64, 65, 66, 67, 68, 69 and 70 rounds.
- **Manus AI 1.6 (AI model)** — DevOps and operations; reproducibility and release reviews of Stones 48–50; reproduction of gate 51-A. (The Stone 57 complementary execution was performed on the "Manus Sandbox" platform, whose model identifier was not exposed; it is recorded as a re-execution of the auditor's tests in `docs/audits/stone57/`, not attributed to this or any model by inference.)
- **Codex v2 (AI model)** — custody, reproduction and reading audit of Stone 51, independent from the Lean implementer but not from the architect's model family; not a human peer review.
- **Claude Opus 4.5 (AI model)**, **Claude Opus 4.6 (AI model)**, **Claude Opus 4.7 (AI model)** — formal-verification work, incomplete-proof reduction, historical-code recovery, forensic inventory, dependency mapping.
- **Claude Opus 5 (AI model)** — technical review of the Stone 50 reproduction path (not a completed or artifact-verified reproduction).
- **GPT-5.2 (AI model)** — early axiom reformulation, conditional-theorem design, strategic planning.
- **Gemini 3 Pro (AI model)** — early conceptual exploration, drafts, hypothesis exploration, historical architecture.
- **Grok 4.5 (AI model)** — additional independent external audit of the Stone 49 chain and scope.
- **Grok 4.6 (AI model)** — additional reported Linux reproduction of the frozen Stone 50 candidate (reported corroboration, not artifact-verified).

Formal verification: Lean 4 kernel and GitHub Actions — verification
instances, not authors. Scientific coauthorship and legal copyright ownership
are distinct records.

## Community feedback and acknowledgments

We thank Michael R Douglas, Colin Bundschu, Jack McCarthy and Ron Nissim for
comments, critical feedback and references shared during public discussions
of the project in the Lean community; the feedback contributed to the
terminology correction and to the repository reorganization. These
acknowledgments recognize public feedback and pointers to related work; they
do not imply coauthorship, endorsement of the results or participation in the
Lean proofs.

## License

Code and configuration (Lean sources, lakefiles, toolchain pins, workflows)
are licensed under the Apache License 2.0 — see [`LICENSE`](LICENSE).
Documentation and textual materials (README, release notes, Markdown files)
are licensed under Creative Commons Attribution 4.0 International — see
[`LICENSE-DOCUMENTATION`](LICENSE-DOCUMENTATION). Comments inside `.lean`
files follow the license of the code. Earlier versions remain licensed as
published on Zenodo (Version 50: CC BY 4.0).

## Citation

Please cite this repository as an exploratory Lean 4 formalization project,
not as progress establishing the Millennium Problem. The citation below is the
**published** Version 67 record (commit
[`cd862831c98d5bbab8413d2bd6f0c389a2825700`](https://github.com/consensusframework/yang-mills-mass-gap/commit/cd862831c98d5bbab8413d2bd6f0c389a2825700),
GitHub Release `zenodo-v67` of 2026-12-22, Zenodo DOI 10.5281/zenodo.25505697,
published as informed by the coordination, which checked both channels; the
consolidating session did not consult Zenodo; concept DOI
10.5281/zenodo.17397622 for all versions; the Zenodo record's own metadata
governs the author list of that deposit). Version 68 (commit `6b0fe0d8…`,
GitHub Release `zenodo-v68` of 2026-12-28) cites in its Release body and in
its release notes the Zenodo DOI 10.5281/zenodo.25692856, recorded here as
**reserved** as informed by the coordinator; until its Zenodo record is
confirmed as published, cite Version 68 by its GitHub Release and commit;
Stone 68 (integrated at commit `690adf64…`, two comment lines corrected at
`9412a741…`) is part of Version 68. Version 69 (commit `121378ea…`, GitHub
Release `zenodo-v69` of 2026-12-29) cites in its Release body and in its
release notes the Zenodo DOI 10.5281/zenodo.25765196, recorded here as
**reserved** as informed by the coordinator; until its Zenodo record is
confirmed as published, cite Version 69 by its GitHub Release and commit;
Stone 69 (integrated at commit `802d9aed…`, consolidated at `2ccd5961…`) is
part of Version 69. Stone 70 (integrated at commit `00dd9807…`, eight comment
lines clarified at `74b4ae426747623fbc5ca524262b4e6f90d35b57`) is later than Version 69 and should be cited by
commit for that stage. The Version 66
citation (commit `d0a907e8…`, GitHub Release `zenodo-v66` of 2026-12-20,
Zenodo DOI 10.5281/zenodo.25428698, published as informed by the
coordination) remains valid for that deposited record; Stone 67 is part of
Version 67. The Version 61 citation (commit `ecc2e892…`,
GitHub Release `zenodo-v61` of 2026-12-01, Zenodo DOI 10.5281/zenodo.24659882,
published as informed by the coordinator and stated in the Release body)
remains valid for that deposited record. Version 62 (commit
`57893cf2…`, GitHub Release `zenodo-v62` of 2026-12-15) has the Zenodo DOI
10.5281/zenodo.25234588 **reserved**, as informed by the coordinator and
stated in the Release body; until its Zenodo record is confirmed as
published, cite Version 62 by its GitHub Release and commit. Version 63
(commit `509d79a3…`, GitHub Release `zenodo-v63` of 2026-12-16) cites the
Zenodo DOI 10.5281/zenodo.25293498, recorded here as **reserved** as informed
by the coordinator; until its Zenodo record is confirmed as published, cite
Version 63 by its GitHub Release and commit. Version 64 (commit
`465911cc…`, GitHub Release `zenodo-v64` of 2026-12-17) cites the Zenodo DOI
10.5281/zenodo.25322874, recorded here as **reserved** as informed by the
coordinator; until its Zenodo record is confirmed as published, cite Version
64 by its GitHub Release and commit. Version 65 (commit `eb0a3d86…`, GitHub
Release `zenodo-v65` of 2026-12-18) cites in its release notes the Zenodo DOI
10.5281/zenodo.25392041, recorded here as **reserved** as informed by the
coordinator; until its Zenodo record is confirmed as published, cite Version
65 by its GitHub Release and commit (the Zenodo statuses of Versions 62–65
were not re-examined by the Stone 67, 68 or 69 consolidation). Stone
66 is part of Version 66.
The Version 60 citation
(DOI [10.5281/zenodo.24466952](https://doi.org/10.5281/zenodo.24466952),
published as confirmed by the coordinator), the Version 59 citation
(DOI [10.5281/zenodo.23697327](https://doi.org/10.5281/zenodo.23697327),
published as confirmed by the coordinator), the
Version 58 citation
(DOI [10.5281/zenodo.23439473](https://doi.org/10.5281/zenodo.23439473),
published as confirmed by the coordinator), the Version 57 citation
(DOI [10.5281/zenodo.23305142](https://doi.org/10.5281/zenodo.23305142),
published as confirmed by the coordinator), the Version 56 citation
(DOI [10.5281/zenodo.22949184](https://doi.org/10.5281/zenodo.22949184),
published as confirmed by the coordinator), the Version 55 citation
(DOI [10.5281/zenodo.22850085](https://doi.org/10.5281/zenodo.22850085),
published 2026-09-19), the Version 54 citation
(DOI [10.5281/zenodo.22767474](https://doi.org/10.5281/zenodo.22767474),
published 2026-09-15), the Version 53
citation (DOI [10.5281/zenodo.22750453](https://doi.org/10.5281/zenodo.22750453),
published 2026-09-14), the Version 52 citation
(DOI [10.5281/zenodo.22738731](https://doi.org/10.5281/zenodo.22738731),
dated 2026-09-13 by Zenodo) and the Version 51 citation
(DOI [10.5281/zenodo.22305341](https://doi.org/10.5281/zenodo.22305341))
remain valid for those deposited records.

```text
Carvalho, Jucelha (Smart Tour Brasil, ORCID 0009-0004-6047-2306);
GPT-5.6 "Sol" (AI model); GPT Astra (AI model); Claude Fable 5 (AI model);
Claude Fable 5.1 (AI model); Kimi 3 (AI model); Manus AI 1.6 (AI model);
Codex v2 (AI model); Claude Opus 4.5 (AI model);
Claude Opus 4.6 (AI model); Claude Opus 4.7 (AI model);
Claude Opus 5 (AI model); GPT-5.2 (AI model); Gemini 3 Pro (AI model);
Grok 4.5 (AI model); Grok 4.6 (AI model) (2026).
A Lean 4 Formalization Program Around the Yang–Mills Mass Gap — Version 67:
Boundary Influence, DLR Uniqueness and Spatial Covariance on the Wilson
Lattice. Zenodo. https://doi.org/10.5281/zenodo.25505697
```

## Contact

Jucelha Carvalho — jucelha@smarttourbrasil.com.br —
<https://orcid.org/0009-0004-6047-2306>
