# 连通图兰迪奇能量的渐近精确普适上界及 Gutman–Furtula–Bozkurt 猜想的部分解决

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.19.0-blue.svg)](https://lean-lang.org/)
[![Mathlib4](https://img.shields.io/badge/Mathlib4-v4.19.0-purple.svg)](https://github.com/leanprover-community/mathlib4)
[![Sorry Count](https://img.shields.io/badge/sorry-0-brightgreen.svg)](#公理审计)
[![Axioms](https://img.shields.io/badge/axioms-standard%20only-brightgreen.svg)](#公理审计)
[![License](https://img.shields.io/badge/License-Apache%202.0-green.svg)](./LICENSE)

[English README](./README.md) · [英文投稿级 LaTeX 论文](./randic_energy_paper.tex) · [中文论文全文](./randic_energy_paper_zh.md) · [Python 区间算术验证脚本](./verify_paper_theorems.py)

---

## 项目简介

设 $G = (V, E)$ 为 $n \ge 2$ 阶连通简单图，顶点度序列为 $d_1, \dots, d_n$。 $G$ 的**兰迪奇矩阵（Randić matrix）**为对称归一化邻接矩阵 $R(G) = D(G)^{-1/2} A(G) D(G)^{-1/2}$，其**兰迪奇能量（Randić energy）**（恒等于归一化拉普拉斯能量）定义为核范数：

$$
\mathrm{RE}(G) = \lVert R(G) \rVert_* = \sum_{i=1}^n \lvert \rho_i \rvert.
$$

2014 年，**Gutman、Furtula 与 Bozkurt** 提出著名猜想：在一切 $n \ge 4$ 阶连通简单图中，奇数阶时 $\mathrm{RE}(G)$ 由太阳图 $S_{(n-1)/2}$ 唯一取极大值，偶数阶时由平衡双太阳图 $DS_{\lfloor(n-2)/4\rfloor,\lceil(n-2)/4\rceil}$ 唯一取极大值。

本开源仓库包含：
1. **16,028 行、零 `sorry` 的 Lean 4 / Mathlib4 形式化证明**（`RandicEnergy/`），完整机器验证了论文第 1–4 节与附录 A 的全部核心定理，仅依赖 Lean 4 的三条标准公理（`propext`、`Classical.choice`、`Quot.sound`）。
2. **IEEE-754 向外舍入区间算术验证脚本**（[`verify_paper_theorems.py`](./verify_paper_theorems.py)），基于极分解 / Hoffman–Wielandt 核范数区间证书（引理 A.1）严格认证论文第 1–5 节中的全部连续界与 235 个有限剩余图。
3. **完整学术论文手稿**：英文 LaTeX 源码（[`randic_energy_paper.tex`](./randic_energy_paper.tex)）与中文完整版（[`randic_energy_paper_zh.md`](./randic_energy_paper_zh.md)）。

---

## 主要定理与验证对照表

| 论文定理 | 结论摘要 | Lean 4 形式化（零 `sorry`） | Python 区间认证 |
| :--- | :--- | :--- | :---: |
| **引理 2.1** | Hansen–Pedersen 分块迹不等式、Ky Fan 核范数三角不等式、Weyl 单调性 | [`SpectralTools.lean`](./RandicEnergy/SpectralTools.lean): `trace_psdSqrt_le_sum_blocks`, `nuclearNorm_add_le`, `trace_psdSqrt_mono` | ✓ |
| **引理 2.2** | 圈 $C_m$（ $m \ge 3$ ）与路 $P_n$（ $n \ge 3$ ）的精确谱公式与渐近界 | [`PathsCycles.lean`](./RandicEnergy/PathsCycles.lean): `randicEnergy_cycleGraph_closed`, `randicEnergy_pathGraph` | ✓ |
| **定理 2.3(a)** | 双太阳图 $\mathrm{RE}(DS_{p,q})$ 的精确根式闭式解与平衡双太阳图唯一极大性 | [`DoubleSunsExact.lean`](./RandicEnergy/DoubleSunsExact.lean): `randicEnergy_doubleSunGraph`, `randicEnergy_doubleSunGraph_le_gfbRef`, `randicEnergy_doubleSunGraph_lt_gfbRef_of_unbalanced` | ✓ |
| **定理 2.3(b)** | $1$-细分双太阳图 $\mathrm{RE}(DS_{p,q}^{(1)})$ 精确闭式解及严格小于 $S_{p+q+1}$ | [`DoubleSunsExact.lean`](./RandicEnergy/DoubleSunsExact.lean): `randicEnergy_subdividedDoubleSun_one`, `gfbStrict_subdividedDoubleSun_one` | ✓ |
| **引理 3.1–3.2** | 连通图典范分块划分、枢纽块超额精确公式 $\Delta(B_w)$ 与链块（内部路/环耳/悬挂链）上界 | [`BlockDecomp.lean`](./RandicEnergy/BlockDecomp.lean), [`HubAndPathBlocks.lean`](./RandicEnergy/HubAndPathBlocks.lean) | ✓ |
| **定理 3.3(a)** | **渐近精确普适上界**：一切 $n = 3$ 或 $n \ge 5$ 阶连通图满足 $\mathrm{RE}(G) < n/\sqrt{2}$；全体连通图中仅 $K_2$ 与 $P_4$ 例外 | [`UniversalBound.lean`](./RandicEnergy/UniversalBound.lean): `randicEnergy_lt_div_sqrt2`, `randicEnergy_lt_div_sqrt2_iff_not_K2_P4` | ✓ |
| **定理 3.3(b)** | **多枢纽定量上界**：当 $\lvert V_{\ge 3}(G) \rvert \ge 2$ 时， $\mathrm{RE}(G) \le n/\sqrt{2} - 0.014132 \thinspace \lvert V_{\ge 3}(G) \rvert$ | [`UniversalBound.lean`](./RandicEnergy/UniversalBound.lean): `randicEnergy_multihub_le` | ✓ |
| **推论 3.4(a)** | 满足 $\lvert V_{\ge 3}(G) \rvert \ge 9$（奇阶）或 $\ge 18$（偶阶）的连通图严格满足 GFB 猜想 | [`UniversalBound.lean`](./RandicEnergy/UniversalBound.lean): `gfbStrict_of_hubCount_odd`, `gfbStrict_of_hubCount_even` | ✓ |
| **推论 3.4(b)** | 一切阶数 $n \ge 130$ 的连通**化学图**（ $\Delta(G) \le 4$ ）严格满足 GFB 猜想 | [`ChemicalGraphs.lean`](./RandicEnergy/ChemicalGraphs.lean): `gfbStrict_of_chemicalGraph` | ✓ |
| **定理 4.1** | 一切 $n \ge 4$ 阶**无 $(1,2)$-边连通图**（含全部 $\delta(G) \ge 2$ 图）严格满足 GFB 猜想；在 Lean 4 中连同全部棒棒糖图 $L_{m,1}$ 实现了纯解析证明 | [`No12Edges.lean`](./RandicEnergy/No12Edges.lean): `gfbStrict_of_hasNo12Edge`, `gfbStrict_of_minDegree_ge_two` | ✓ |
| **引理 A.1** | 压缩界 $\lVert R(G) \rVert_2 \le 1$ 与极分解 / Hoffman–Wielandt 核范数区间证书 | [`Certify.lean`](./RandicEnergy/Certify.lean): `randicMatrix_isContraction`, `randicEnergy_polar_certificate` | ✓ |
| **定理 5.1** | 全体**单枢纽连通图**（ $\lvert V_{\ge 3}(G) \rvert = 1$ ）满足 GFB 猜想（秩 2 Ky Fan 星切割 + 区间分支定界） | 论文证明 + 区间算术认证（124 个剩余图及 $T(2,2,3)$ ） | ✓ |
| **定理 5.2** | 全体 $L$-**细分双太阳图** $DS_{p,q}^{(L)}$（ $p, q \ge 1, L \ge 0$ ）满足 GFB 猜想 | $L = 0, 1$ 已在 [`DoubleSunsExact.lean`](./RandicEnergy/DoubleSunsExact.lean) 形式化； $L \ge 2$ 见论文 + 区间算术认证（80 个剩余三元组） | ✓ |

---

## 仓库目录结构

- [`RandicEnergy.lean`](./RandicEnergy.lean)（15 行）：Lean 4 根模块入口
- `RandicEnergy/`（13 个模块，共 **16,028 行**）：
  - `AnalyticBounds.lean`（667 行）：根式、凹性切线、三次方程与三角函数解析界
  - `Defs.lean`（306 行）：兰迪奇矩阵、核范数、图族与 GFB 猜想核心定义
  - `SpectralTools.lean`（907 行）：Hansen–Pedersen、Ky Fan、Weyl 等矩阵谱工具
  - `Certify.lean`（400 行）： $\lVert R(G) \rVert_2 \le 1$ 与极分解 / Hoffman–Wielandt 认证定理
  - `PathsCycles.lean`（995 行）：路 $P_n$ 与圈 $C_m$ 的精确能量与渐近上界
  - `DoubleSuns.lean`（399 行）：二分图核范数与反对称 $P_2$ 投影工具
  - `P2Peel.lean`（1,225 行）：图同构不变性、 $P_2$ 剥离基础设施与太阳图 $S_p$ 精确能量
  - `DoubleSunsExact.lean`（1,868 行）： $DS_{p,q}$ 与 $DS_{p,q}^{(1)}$ 的精确闭式公式与平衡最优性
  - `BlockDecomp.lean`（1,925 行）： $\Delta(G) \le 2$ 分类与典范枢纽/链分块划分
  - `HubAndPathBlocks.lean`（3,272 行）：枢纽块精确公式 $\Delta(B_w)$ 及链块上界
  - `UniversalBound.lean`（1,300 行）：放电法证明定理 3.3(a)–(b) 与推论 3.4(a)
  - `ChemicalGraphs.lean`（743 行）：推论 3.4(b) 化学图定理（ $\Delta \le 4, n \ge 130$ ）
  - `No12Edges.lean`（2,006 行）：定理 4.1 无 $(1,2)$-边图的纯解析形式化证明
- [`CheckAxioms.lean`](./CheckAxioms.lean)：一键验证全部 16 个核心定理公理依赖的脚本
- [`verify_paper_theorems.py`](./verify_paper_theorems.py)：IEEE-754 向外舍入区间算术验证脚本
- [`randic_energy_paper.tex`](./randic_energy_paper.tex)：英文投稿级 LaTeX 源码
- [`randic_energy_paper_zh.md`](./randic_energy_paper_zh.md)：中文论文完整版

---

## 本地复现与验证

### 1. 编译 Lean 4 形式化证明

安装 [elan](https://github.com/leanprover/elan) 后执行：

```bash
git clone https://github.com/din-G-ZHen/randic-energy-lean4.git
cd randic-energy-lean4
lake exe cache get
lake build
```

### 公理审计

运行以下命令验证所有核心定理仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`：

```bash
lake env lean CheckAxioms.lean
```

### 2. 运行 Python 区间算术验证脚本

```bash
pip install numpy
python verify_paper_theorems.py
```

---

## 作者与开源协议

- **作者**：北落师门（`2149317743@qq.com`）
- **开源协议**：[Apache License 2.0](./LICENSE)
- **学术引用**：参见 [`CITATION.cff`](./CITATION.cff)
