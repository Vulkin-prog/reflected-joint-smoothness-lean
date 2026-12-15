# Research log and proof boundaries

The version under study is [Zenodo 24578924](https://doi.org/10.5281/zenodo.24578924), 27 November 2026. The [concordance](concordance.md) gives the exact page and source span for every statement. Definitions used by the comparison project are collected in [BasisData](../JointSmoothness/BasisData.lean). The mathematical claims below concern the proof library and [Solution](../Solution.lean). The published paper is unchanged.

The [research note](thinned-colours.pdf) and [LaTeX source](thinned-colours.tex) give the conditional argument for the smaller exponent and a separate critical-power estimate for the full palette. The assembly uses written estimates beyond the formal comparison.

## Changes to the mathematics

**The factorisation after Lemma 3.2.** A common random colouring can be restricted to any two disjoint sets of objects, leaving the other coordinates arbitrary. The reflected pair need only avoid a common *observed* prime. If a block excludes the primes dividing the total, every pair already has this property, even 6 and 10 at total 16. Global coprimality is still used in the analytic estimate. Squarefreeness enters when changing distinct counts to multiplicity counts available to the readers. See [Objects](../JointSmoothness/Objects.lean), [Blocks](../JointSmoothness/Blocks.lean) and [Averaging](../JointSmoothness/Averaging.lean).

**Inactive colours.** Only a chosen subset of the colours needs to carry marks. For k distinct objects, m active colours among s and damping θ, the expected product is

$$
\frac{(k)_m}{s^m}\left(1-(1-\theta)m/s\right)^{k-m}
$$

for k at least m, and zero otherwise. The payload of an inactive colour remains in the exterior integer seen by the appropriate reader. At m equal to the ceiling of half the nominal harmonic mass, take s equal to 4m minus 8. The [two-site bound](../JointSmoothness/Four.lean) has limiting exponent

$$
\kappa=\frac4{25}\left(1+\log\frac{512}{769}\right).
$$

This is a conditional improvement to the required exponent. Proposition 2.2 literally concerns full partitions. Its uniformity there alone does not justify using this different family. The corresponding marked comparison must hold for the thinned groups. The numerical comparison and the original optimum 51/160 use natural logarithms. The [finite falling-factorial inequality](../JointSmoothness/Entropy.lean) removes the need for a logarithmic Stirling remainder. At the old stationary choice, the loss on a fixed square-root band is bounded independently of the block size by [stationary](../JointSmoothness/Tangent.lean).

**Avoiding a sieve truncation.** For P a finite prime set, let D be the observed primes dividing a uniform integer from 1 through N. Let D′ include them independently with probabilities 1/p. For every function on subsets of modulus at most one with real values and every 0 ≤ t ≤ 1, [cube_bound](../JointSmoothness/Cube.lean) gives

$$
|\mathbb EF(D)-\mathbb EF(D')|
\le N^{-t}\exp\left(2\sum_{p\in P}p^{-1+t}\right).
$$

Expand the test in subset indicators. Its coefficient on a set A has modulus at most two to the power |A|. For the product d of the primes in A, the error for that indicator is at most the minimum of 1/N and 1/d. Interpolate these bounds before summation. This handles negative as well as positive exponential tilts, by using the tail event itself as the test. [Typical](../JointSmoothness/Typical.lean) checks both numerical exponents under explicit mass and size bounds. For the two blocks take t equal to the reciprocal of the largest allowed log prime. The exponential remainder is smaller than every fixed negative power of log N. This elementary comparison loses strength for larger primes. It makes no assertion about the law conditioned on coprimality.

**Squarefree pairs and perturbations.** [Squarefree](../JointSmoothness/Squarefree.lean) removes the smoothness and support restrictions for Lemma 8.2. For an integral cutoff z at least two, M the product of the prime squares up to z, and Lipschitz constant K, its normalized discrepancy is at most

$$
\frac{(|f(0)|+2K)(M+2)+K}{N}+\frac{4(|f(0)|+2K)}z .
$$

Take N large first. [Density](../JointSmoothness/Density.lean) proves convergence of the prime products and a lower bound of 7/54 for every total. For Lemma 8.4, [Budget](../JointSmoothness/Budget.lean) proves the printed inequality and a stronger one using the integer part of B. Only deviations at primes in (B,N] require any budget. Arbitrary integer values at prime powers are allowed. This statement concerns equality outside a small set. A bound on the functions is still necessary to discard that set in signed sums.

**Intervals and finite states.** For a fixed grid of mesh 1/K there are at most (K+1)² smooth interior minorants. [Intervals](../JointSmoothness/Intervals.lean) gives eventual absolute discrepancy at most (1+10C)/K for every interval with these arrays, including singleton sets. The target constants may move. The normed-space proof includes complex arrays. [Masks](../JointSmoothness/Masks.lean) gives error at most 15E/4 when the twelve forward tests and the three reflected marginal tests each have error at most E. The masks, normalization and any fixed test may already be included in the finite weights. The two sites can have different target smoothness masses.

**Sharpness in Section 9.** [Ternary](../JointSmoothness/Ternary.lean) proves that the inclusive partial sum of the completely multiplicative example counts the ones in the ternary expansion. At N equal to 3 to the power k the reflected convolution is 1 minus N. Its linear Cesàro sum is exactly

$$
\sum_{m<N}(N-m)C_f(m)=\frac{N k(k+2)}9 .
$$

Indeed [Cesaro](../JointSmoothness/Cesaro.lean) turns the left side into the sum of A(j)A(N−1−j) from j equal to zero through N−1. Digit complementation interchanges zero and two and fixes one. The sum is the second moment of a binomial count of k digits with success probability one third, multiplied by N. [Digital](../JointSmoothness/Digital.lean) proves this by finite recursion, including k equal to zero. This proves that the upper order in the example is attained.

## Statement coverage

| Location | What has been verified | Remaining work |
|---|---|---|
| Theorems 1.1 and 1.2 | Four-symbol identity, reflected layers, sixteen-state error, uniform interval transfer | Construct the required moments from the marked estimate for the specified sources. Neither full implication is claimed. |
| Proposition 2.2 | Definitions and occupancy consequences for arbitrary assignments | Common-scale marked estimate is a candidate analytic assertion. |
| Lemmas 3.1 to 3.3 | Lemma 3.2 including its lower bound and both sites. Numerical tail bounds and square exceptions for 3.3 | Uniform character concentration, actual block masses and assembly of the typical count as an asymptotic. |
| Propositions 3.4 and 3.5 | Finite deweighting inequality, original optimum, rounding bounds and alternative palette cost | Reader lifts and asymptotic choice of cutoffs are written arguments. |
| Lemma 4.1 and Proposition 4.2 | Exact gcd reindexing, dilation of the small part, all three standard sign layers | Quantitative harmonic divisor estimates, centre replacements and analytic uniformity. |
| Lemma 4.3 | Complete for arbitrary real normed spaces | No new rate for a moving sharp interval follows without quantitative smooth estimates. |
| Lemmas 5.1, 5.2 and Propositions 5.3, 5.4 | The finite tests of Section 8 isolate the required errors | Estimates on rough numbers, the Dickman centres and their variation, the principal-character bound and one-site limits. |
| Propositions 6.1, 7.1 and Lemma 7.2 | The source archive’s finite experiments were rerun | The physical and ideal operators, the memory argument, root estimates, reciprocal source and analytic comparison are outside the Lean scope. |
| Lemma 8.1 | Exact quantitative reconstruction including varying parameters from the displayed moments | Relate the source and terminal functions to the arithmetic graph. |
| Lemmas 8.2 and 8.4 | Complete with stronger conclusions | None for these two standalone lemmas. |
| Propositions 8.3, 8.5 and Corollaries 8.6, 8.7 | Local densities, finite masked-law error, perturbation budget, affine identities and interval uniformity | Combine the analytic moment estimates with the site masks, then check moving coefficients and uniform two-threshold bracketing. |
| Section 9 | Completely multiplicative example, all integer totals in the convolution identity, exact subsequence and upper bound | The paper also writes a continuous integral identity for real cutoffs. The comparison statements concern integer cutoffs. |

## External work and the main obstacle

KenRui Lin’s [Quantitative Reflected Chowla](https://doi.org/10.5281/zenodo.24868587), Theorems 1 and 3, states later pointwise bounds with any logarithmic exponent below one for the plain convolutions and the four sign patterns. Page 28 explicitly distinguishes the marked route of the present paper. The accompanying [Lean file](https://github.com/longinuslkr-collab/farey-goldbach-grh/blob/0331e69dceaa03339bd292e57a77f804aa63a2f5/lean/FareyGoldbach/QuantitativeReflectedChowla.lean) makes analytical hypotheses explicit in `Paper29Inputs`. Its finite identities are adapted in [Layers](../JointSmoothness/Layers.lean), under Apache-2.0. The [Zenodo source](https://doi.org/10.5281/zenodo.24868160) and the pinned GitHub file have identical SHA-256 digests. See [NOTICE](../NOTICE). Reuse of the periodic-count argument from the small-roots project is documented [separately](reuse.json).

Howe, Huffman, Kohlmeyer and Kruer have a [formal development for two smooth summands](https://github.com/Ghuffy1/erdos-334/tree/0f66e1d94275854de3a6bee7d109c4d2b5cecb35). Its final theorem concerns existence. It supplies no direct comparison theorem with the reflected signed source, primitive mask and count-dependent terminal function used here. Its original material is [rights-reserved](https://github.com/Ghuffy1/erdos-334/blob/0f66e1d94275854de3a6bee7d109c4d2b5cecb35/RIGHTS.md). No code from that work is redistributed here.

The most expensive missing step is the operator transfer in Sections 6 and 7. Even an existing endpoint bound for the unweighted signs would leave the smoothness and masked tests open. A realistic formalization has to separate the finite transition kernel, its root-fibre moments and the quantitative prime estimates, then prove that the same constants work after choosing the readers. The available comparison proof for existence and the conditional assembly above do not close this gap. A complete port and extension is unlikely to fit a few days. The manuscript remains unchanged.

## Checks and authorship

The 25 TeX environments match the pinned statement hashes. All four functions in `reflected-liouville/verify_finite.py` passed on the source ZIP (script SHA-256 `d30082750f324d3fd00d04928b2faec22f2c437f95ee45fc50041847d321680c`). [Additional checks](../scripts/check_extensions.py) count 447,774 assignments in 420 parameter combinations, 480 periodic cases and twelve powers of three. They verify the Cesàro sum directly up to 2187, and use the partial sums through 177147. These computations complement the proofs. They do not validate the graph transfer.

OpenAI Codex prepared the Lean extension, calculations and this analysis at Brice Pouly’s request. No independent human review, priority determination or registry decision is implied.
