# Reflected Liouville correlations and joint smoothness laws

Lean 4 project for Brice Pouly’s [Zenodo article](https://doi.org/10.5281/zenodo.24578924). It targets one Palomar record. The development is partial. The marked estimate, the proof by graph comparison and both main implications still require work. There has been no submission.

The [eight-page research note](docs/thinned-colours.pdf) ([TeX](docs/thinned-colours.tex)) gives the conditional argument, a borderline result for full palettes and the exact value of the smoothing example. Its references to the Lean sources point to [the proof commit](https://github.com/Vulkin-prog/reflected-joint-smoothness-lean/tree/c3d66e480d52c82fdaf9fcf7abdd65f95b8ea861).

## What the proofs establish

* [Occupancy and costs](JointSmoothness/Four.lean) include the full and partially active colour laws for both sites. The thinned scheme has a limiting cost strictly between 0.094917384 and 0.094917385. Using this cost requires a marked estimate for the modified prime families.
* [Comparison on the full set of prime indicators](JointSmoothness/Cube.lean) gives both [exponential tails](JointSmoothness/Typical.lean) by the same argument, without truncating inclusion and exclusion.
* [Uniform interval transfer](JointSmoothness/Intervals.lean) treats arbitrary real normed vector spaces. The [sixteen-state result](JointSmoothness/Masks.lean) gives an explicit error from fifteen tested moments. The two smoothness probabilities may differ.
* [Möbius second moments](JointSmoothness/Squarefree.lean) have the claimed weighted asymptotic unconditionally, for every Lipschitz test. [Prime perturbations](JointSmoothness/Budget.lean) need a budget only on the finite set of relevant primes.
* [The example in Section 9](JointSmoothness/Digital.lean) attains the upper order for the linearly weighted convolution. Its exact value at a power of three is proved.

The [research log](docs/findings.md) gives the correspondence with [all 25 numbered statements](docs/concordance.md), mathematical changes, attribution and remaining obstacles.

## Reproduction

Use [Lean 4.37.0-rc2](lean-toolchain) and the committed Lake manifest. From the project root run

```sh
lake exe cache get
lake build
python3 scripts/axioms.py
python3 scripts/check_extensions.py
python3 scripts/check_sources.py
```

The last check can also read the Zenodo files from a local directory passed as its argument. It verifies file hashes and every indexed source span. The additional finite tests use exact arithmetic and have [recorded outputs](docs/finite.json).

[Challenge](Challenge.lean) states 100 goals independently of the proof library. Its designated statement holes are intentional. [Solution](Solution.lean) proves them via the library. See [the declarations and their axioms](docs/axioms.json) and [the local Verso check](docs/rendering.json). All six local kernel reports succeeded in a fresh comparison. See [the report](docs/comparator-report.json) and [pinned source hashes](docs/validation.json). Palomar’s server checks are separate.

Software is [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for the sources of adapted code. The article and its headings remain under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). OpenAI Codex (GPT-6) developed these additions for Brice Pouly.
