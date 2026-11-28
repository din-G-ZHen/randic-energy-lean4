# A Sharp Asymptotic Upper Bound for the Randić Energy of Connected Graphs and Partial Resolution of the Gutman–Furtula–Bozkurt Conjecture

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.19.0-blue.svg)](https://lean-lang.org/)
[![Mathlib4](https://img.shields.io/badge/Mathlib4-v4.19.0-purple.svg)](https://github.com/leanprover-community/mathlib4)
[![Sorry Count](https://img.shields.io/badge/sorry-0-brightgreen.svg)](#axiom-audit)
[![Axioms](https://img.shields.io/badge/axioms-standard%20only-brightgreen.svg)](#axiom-audit)
[![License](https://img.shields.io/badge/License-Apache%202.0-green.svg)](./LICENSE)

[中文说明 (Chinese README)](./README_zh.md) · [English Manuscript (LaTeX)](./randic_energy_paper.tex) · [中文论文全文 (Markdown)](./randic_energy_paper_zh.md) · [Interval Verification Script](./verify_paper_theorems.py)

---

## Overview

For a simple connected graph $G = (V, E)$ on $n \ge 2$ vertices with vertex degrees $d_1, \dots, d_n$, the **Randić matrix** is the symmetric normalized adjacency matrix $R(G) = D(G)^{-1/2} A(G) D(G)^{-1/2}$, and its **Randić energy** (identically equal to the normalized Laplacian energy) is the nuclear norm

$$
\mathrm{RE}(G) = \lVert R(G) \rVert_* = \sum_{i=1}^n \lvert \rho_i \rvert.
$$

In 2014, **Gutman, Furtula, and Bozkurt** conjectured that among all connected simple graphs of order $n \ge 4$, $\mathrm{RE}(G)$ is uniquely maximized by the sun graph $S_{(n-1)/2}$ when $n$ is odd and by the balanced double sun $DS_{\lfloor(n-2)/4\rfloor,\lceil(n-2)/4\rceil}$ when $n$ is even.

This repository provides:
1. **A 16,028-line, zero-`sorry` Lean 4 / Mathlib4 formalization** (`RandicEnergy/`) machine-verifying Sections 1–4 and Appendix A of the manuscript—using **only the three standard Lean 4 axioms** (`propext`, `Classical.choice`, `Quot.sound`).
2. **An outward-rounded IEEE-754 interval arithmetic verification script** (`verify_paper_theorems.py`) implementing the polar / Hoffman–Wielandt nuclear-norm enclosure (Lemma A.1) for all continuous bounds and finite residual graphs across Sections 1–5.
3. **Complete manuscripts** in English LaTeX ([`randic_energy_paper.tex`](./randic_energy_paper.tex)) and Chinese Markdown ([`randic_energy_paper_zh.md`](./randic_energy_paper_zh.md)).

---

## Main Results & Verification Status

| Paper Result | Statement Summary | Lean 4 Formalization (0 `sorry`) | Interval-Certified Python |
| :--- | :--- | :--- | :---: |
| **Lemma 2.1** | Hansen–Pedersen block trace inequality, Ky Fan nuclear-norm triangle inequality, Weyl monotonicity | [`SpectralTools.lean`](./RandicEnergy/SpectralTools.lean): `trace_psdSqrt_le_sum_blocks`, `nuclearNorm_add_le`, `trace_psdSqrt_mono` | ✓ |
| **Lemma 2.2** | Exact spectra & sharp asymptotic bounds for all cycles $C_m$ ($m \ge 3$) and paths $P_n$ ($n \ge 3$) | [`PathsCycles.lean`](./RandicEnergy/PathsCycles.lean): `randicEnergy_cycleGraph_closed`, `randicEnergy_pathGraph` | ✓ |
| **Theorem 2.3(a)** | Exact radical closed-form for $\mathrm{RE}(DS_{p,q})$, unique optimality of balanced double suns | [`DoubleSunsExact.lean`](./RandicEnergy/DoubleSunsExact.lean): `randicEnergy_doubleSunGraph`, `randicEnergy_doubleSunGraph_le_gfbRef`, `randicEnergy_doubleSunGraph_lt_gfbRef_of_unbalanced` | ✓ |
| **Theorem 2.3(b)** | Exact radical closed-form for $\mathrm{RE}(DS_{p,q}^{(1)})$ and strict GFB bound | [`DoubleSunsExact.lean`](./RandicEnergy/DoubleSunsExact.lean): `randicEnergy_subdividedDoubleSun_one`, `gfbStrict_subdividedDoubleSun_one` | ✓ |
| **Lemmas 3.1 & 3.2** | Canonical block partition, exact hub-block formula $\Delta(B_w)$, and chain-block bounds | [`BlockDecomp.lean`](./RandicEnergy/BlockDecomp.lean), [`HubAndPathBlocks.lean`](./RandicEnergy/HubAndPathBlocks.lean) | ✓ |
| **Theorem 3.3(a)** | **Universal sharp upper bound**: $\mathrm{RE}(G) < n/\sqrt{2}$ for all connected $G$ ($n = 3$ or $n \ge 5$); $K_2$ and $P_4$ are the sole exceptions | [`UniversalBound.lean`](./RandicEnergy/UniversalBound.lean): `randicEnergy_lt_div_sqrt2`, `randicEnergy_lt_div_sqrt2_iff_not_K2_P4` | ✓ |
| **Theorem 3.3(b)** | **Multi-hub bound**: $\mathrm{RE}(G) \le n/\sqrt{2} - 0.014132 \thinspace \lvert V_{\ge 3}(G) \rvert$ for $\lvert V_{\ge 3}(G) \rvert \ge 2$ | [`UniversalBound.lean`](./RandicEnergy/UniversalBound.lean): `randicEnergy_multihub_le` | ✓ |
| **Corollary 3.4(a)** | Strict GFB conjecture for all connected graphs with $\lvert V_{\ge 3}(G) \rvert \ge 9$ (odd $n$) or $\ge 18$ (even $n$) | [`UniversalBound.lean`](./RandicEnergy/UniversalBound.lean): `gfbStrict_of_hubCount_odd`, `gfbStrict_of_hubCount_even` | ✓ |
| **Corollary 3.4(b)** | Strict GFB conjecture for all connected **chemical graphs** ($\Delta(G) \le 4$) of order $n \ge 130$ | [`ChemicalGraphs.lean`](./RandicEnergy/ChemicalGraphs.lean): `gfbStrict_of_chemicalGraph` | ✓ |
| **Theorem 4.1** | Strict GFB conjecture for all connected graphs ($n \ge 4$) with **no $(1,2)$-edges** (including all $\delta(G) \ge 2$); proved purely analytically in Lean 4 including all lollipops $L_{m,1}$ | [`No12Edges.lean`](./RandicEnergy/No12Edges.lean): `gfbStrict_of_hasNo12Edge`, `gfbStrict_of_minDegree_ge_two` | ✓ |
| **Lemma A.1** | Contraction bound $\lVert R(G) \rVert_2 \le 1$ and polar / Hoffman–Wielandt nuclear-norm certificate | [`Certify.lean`](./RandicEnergy/Certify.lean): `randicMatrix_isContraction`, `randicEnergy_polar_certificate` | ✓ |
| **Theorem 5.1** | Complete GFB conjecture for all **one-hub graphs** ($\lvert V_{\ge 3}(G) \rvert = 1$) via rank-2 Ky Fan star-cuts & interval branch-and-bound | Paper + interval certificate (124 residual graphs + $T(2,2,3)$) | ✓ |
| **Theorem 5.2** | Complete GFB conjecture for all $L$-**subdivided double suns** $DS_{p,q}^{(L)}$ ($p, q \ge 1, L \ge 0$) | $L = 0, 1$ formalized in [`DoubleSunsExact.lean`](./RandicEnergy/DoubleSunsExact.lean); $L \ge 2$ proved in paper + interval certificate (80 residual triples) | ✓ |

---

## Repository Structure

| Path | Lines | Description |
| :--- | :---: | :--- |
| [`RandicEnergy.lean`](./RandicEnergy.lean) | 15 | Root library module importing all 13 formalization modules |
| [`RandicEnergy/AnalyticBounds.lean`](./RandicEnergy/AnalyticBounds.lean) | 667 | Analytic radical enclosures, concavity tangents, cubic & trig bounds |
| [`RandicEnergy/Defs.lean`](./RandicEnergy/Defs.lean) | 306 | Randić matrix, nuclear norm, graph families, GFB conjecture definitions |
| [`RandicEnergy/SpectralTools.lean`](./RandicEnergy/SpectralTools.lean) | 907 | Hansen–Pedersen block inequality, Ky Fan triangle inequality, Weyl monotonicity |
| [`RandicEnergy/Certify.lean`](./RandicEnergy/Certify.lean) | 400 | Contraction bound $\lVert R(G) \rVert_2 \le 1$ and Hoffman–Wielandt / polar certificate |
| [`RandicEnergy/PathsCycles.lean`](./RandicEnergy/PathsCycles.lean) | 995 | Exact closed-form spectra and asymptotic bounds for $C_m$ and $P_n$ |
| [`RandicEnergy/DoubleSuns.lean`](./RandicEnergy/DoubleSuns.lean) | 399 | Bipartite nuclear norm and antisymmetric $P_2$-branch projector |
| [`RandicEnergy/P2Peel.lean`](./RandicEnergy/P2Peel.lean) | 1,225 | Isomorphism invariance, $P_2$-peeling infrastructure, exact $\mathrm{RE}(S_p)$ |
| [`RandicEnergy/DoubleSunsExact.lean`](./RandicEnergy/DoubleSunsExact.lean) | 1,868 | Exact radical formulas for $DS_{p,q}$ & $DS_{p,q}^{(1)}$ and balanced optimality |
| [`RandicEnergy/BlockDecomp.lean`](./RandicEnergy/BlockDecomp.lean) | 1,925 | $\Delta(G) \le 2$ classification and canonical hub/chain block partition |
| [`RandicEnergy/HubAndPathBlocks.lean`](./RandicEnergy/HubAndPathBlocks.lean) | 3,272 | Exact hub-block formula $\Delta(B_w)$ and sharp hub / path / cycle-ear bounds |
| [`RandicEnergy/UniversalBound.lean`](./RandicEnergy/UniversalBound.lean) | 1,300 | Discharging proof of Theorems 3.3(a)–(b) and Corollary 3.4(a) |
| [`RandicEnergy/ChemicalGraphs.lean`](./RandicEnergy/ChemicalGraphs.lean) | 743 | Vertex-budget proof of Corollary 3.4(b) for chemical graphs ($\Delta \le 4, n \ge 130$) |
| [`RandicEnergy/No12Edges.lean`](./RandicEnergy/No12Edges.lean) | 2,006 | Purely analytical proof of Theorem 4.1 (no $(1,2)$-edges & $\delta(G) \ge 2$) |
| [`CheckAxioms.lean`](./CheckAxioms.lean) | 30 | Reproducible `#print axioms` audit for all 16 headline theorems |
| [`verify_paper_theorems.py`](./verify_paper_theorems.py) | 925 | Outward-rounded IEEE-754 interval arithmetic verification script (Sections 1–5) |
| [`randic_energy_paper.tex`](./randic_energy_paper.tex) | 581 | Full English manuscript (LaTeX source) |
| [`randic_energy_paper_zh.md`](./randic_energy_paper_zh.md) | 188 | Full Chinese manuscript (Markdown) |

**Total Lean 4 library size:** **16,028 lines** across 13 modules (plus `RandicEnergy.lean`).

---

## Reproducing the Verification

### 1. Lean 4 Formalization

Install [elan](https://github.com/leanprover/elan) (the Lean version manager), then run:

```bash
git clone https://github.com/din-G-ZHen/randic-energy-lean4.git
cd randic-energy-lean4

# Download precompiled Mathlib4 v4.19.0 oleans (fast)
lake exe cache get

# Compile and kernel-check the entire formalization
lake build
```

#### Axiom Audit

To verify that every headline theorem uses **only** Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`)—with no `sorryAx`, no custom axioms, and no `Lean.trustCompiler`:

```bash
lake env lean CheckAxioms.lean
```

Expected output:

```text
'RandicEnergy.randicEnergy_cycleGraph_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandicEnergy.randicEnergy_pathGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandicEnergy.randicEnergy_sunGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandicEnergy.randicEnergy_doubleSunGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandicEnergy.randicEnergy_doubleSunGraph_le_gfbRef' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandicEnergy.randicEnergy_doubleSunGraph_lt_gfbRef_of_unbalanced' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandicEnergy.gfbStrict_subdividedDoubleSun_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandicEnergy.randicEnergy_lt_div_sqrt2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandicEnergy.randicEnergy_lt_div_sqrt2_iff_not_K2_P4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandicEnergy.randicEnergy_multihub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandicEnergy.gfbStrict_of_hubCount_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandicEnergy.gfbStrict_of_hubCount_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandicEnergy.gfbStrict_of_chemicalGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandicEnergy.gfbStrict_of_hasNo12Edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandicEnergy.gfbStrict_of_minDegree_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RandicEnergy.randicEnergy_polar_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2. Python Outward-Rounded Interval Verification

Requires Python 3.9+ and `numpy`:

```bash
pip install numpy
python verify_paper_theorems.py
```

### 3. Compiling the English Manuscript

```bash
pdflatex randic_energy_paper.tex
pdflatex randic_energy_paper.tex
```

---

## Author & License

- **Author**: 北落师门 (Beiluoshimen) — `2149317743@qq.com`
- **License**: [Apache License 2.0](./LICENSE)
- **Citation**: See [`CITATION.cff`](./CITATION.cff) or use GitHub's *Cite this repository* button.
