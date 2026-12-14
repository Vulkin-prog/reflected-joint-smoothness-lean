# Source concordance

Brice Pouly, [Reflected Liouville correlations and joint smoothness laws](https://doi.org/10.5281/zenodo.24578924). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 25 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `Reflected_Liouville_Correlations_v1_4_2026-11-27.pdf`


### `reflected-liouville/introduction.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 2 | 33–49 | `Reflected signs from a marked estimate` |
| Theorem 1.2 | 3 | 60–72 | `The joint sign and smoothness law` |

### `reflected-liouville/framework.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 2.2 | 8 | 115–126 | `Marked transfer at a common outer scale, candidate` |

### `reflected-liouville/deweighting.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 3.1 | 8 | 8–16 | `Simultaneous regularity` |
| Lemma 3.2 | 9 | 62–81 | `Averaging the colours of distinct primes` |
| Lemma 3.3 | 10 | 104–112 | `Typical counts` |
| Proposition 3.4 | 11 | 190–200 | `Removal of the weights on primitive pairs` |
| Proposition 3.5 | 12 | 243–251 | `A sufficient exponent for colour averaging` |

### `reflected-liouville/ordinary.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 4.1 | 13 | 6–15 | `Common-divisor tails` |
| Proposition 4.2 | 14 | 34–47 | `Local estimates at the original total` |
| Lemma 4.3 | 15 | 77–96 | `Uniform absolute errors over intervals` |

### `reflected-liouville/centres.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 5.1 | 16 | 16–36 | `lem:rough-basics` |
| Lemma 5.2 | 17 | 99–109 | `Size and variation of the centres` |
| Proposition 5.3 | 18 | 149–165 | `The principal-character input` |
| Proposition 5.4 | 20 | 210–219 | `One-site signs with a local weight` |

### `reflected-liouville/graph_contract.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 6.1 | 22 | 109–162 | `Transfer for finite prime families, candidate graph argument` |

### `reflected-liouville/marked_assembly.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 7.1 | 36 | 82–114 | `Marked comparison with covariant sources, candidate graph argument` |
| Lemma 7.2 | 38 | 202–226 | `The covariant source after selecting one low prime` |

### `reflected-liouville/extensions.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 8.1 | 49 | 42–57 | `Local masks and state probabilities` |
| Lemma 8.2 | 50 | 102–118 | `Two squarefree summands` |
| Proposition 8.3 | 51 | 142–156 | `Prescribed M\"obius signs` |
| Lemma 8.4 | 52 | 193–212 | `Reduction to Liouville with a local factor` |
| Proposition 8.5 | 52 | 228–239 | `Uniform signs under prime perturbations` |
| Corollary 8.6 | 53 | 273–282 | `Positive linear equations` |
| Corollary 8.7 | 54 | 299–311 | `Two smoothness thresholds` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
