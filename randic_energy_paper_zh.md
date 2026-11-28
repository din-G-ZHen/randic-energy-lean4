# 连通图兰迪奇能量的渐近精确普适上界及 Gutman–Furtula–Bozkurt 猜想的部分解决

> **作者**：北落师门（`2149317743@qq.com`）  
> **论文形态**：规范数学化学 / 谱图论学术论文（严格完善中文版）  
> **配套英文投稿级 LaTeX 源码**：[randic_energy_paper.tex](./randic_energy_paper.tex)  
> **Lean 4 形式化证明入口**：[RandicEnergy.lean](./RandicEnergy.lean)  
> **向外舍入区间算术验证脚本**：[verify_paper_theorems.py](./verify_paper_theorems.py)  
> **目标期刊定位**：*Linear Algebra and its Applications* / *MATCH Communications in Mathematical and in Computer Chemistry* / *Journal of Mathematical Chemistry*  
> **MSC 2020 分类号**：05C50, 05C92, 15A18, 92E10

---

## 摘要

设 $G = (V, E)$ 为 $n \ge 2$ 阶连通简单图，顶点度序列为 $d_1, \dots, d_n$。 $G$ 的**兰迪奇矩阵**（Randić matrix）定义为对称归一化邻接矩阵 $R(G) = D(G)^{-1/2} A(G) D(G)^{-1/2}$，其 $(i,j)$ 元在 $i \sim j$ 时为 $(d_i d_j)^{-1/2}$，否则为 $0$；其**兰迪奇能量**（Randić energy）定义为核范数 $\mathrm{RE}(G) = \sum_{i=1}^n \lvert \rho_i \rvert$（等价于归一化拉普拉斯能量）。2014 年，Gutman、Furtula 与 Bozkurt 提出著名猜想：在所有 $n$ 阶连通简单图中，奇数阶时 $\mathrm{RE}(G)$ 由太阳图 $S_{(n-1)/2}$ 唯一取到极大值，偶数阶时由平衡双太阳图 $DS_{\lfloor(n-2)/4\rfloor,\lceil(n-2)/4\rceil}$ 唯一取到极大值。

本文提出了一套将**算子凹函数 Hansen–Pedersen 分块迹不等式**、**图论放电法（discharging）**、**精确商谱约化**与**秩 2 Ky Fan 星切割**相结合的统一分析框架。文中全部连续极值界均通过凹性与精确根式恒等式给出了**纯手工解析证明**，全部有限剩余图检验均利用基于极分解与 Hoffman–Wielandt 定理的 **IEEE-754 向外舍入区间算术**（附录 A）严格认证。本文建立五项主要结果：

1. **渐近精确普适上界（定理 3.3(a)，无计算机辅助纯解析证明）**：对一切 $n \ge 5$（以及 $n = 3$）阶连通简单图，恒有严格不等式 $\mathrm{RE}(G) < n/\sqrt{2}$；在全体连通简单图中，仅 $K_2$（ $\mathrm{RE} = 2$ ）与 $P_4$（ $\mathrm{RE} = 3$ ）例外。系数 $1/\sqrt{2}$ 为渐近最优常数。
2. **多枢纽定量上界与大化学图定理（定理 3.3(b) 与推论 3.4）**：记 $V_{\ge 3}(G) = \lbrace v \in V(G) : d_v \ge 3 \rbrace$。对任意含 $\lvert V_{\ge 3}(G) \rvert \ge 2$ 的连通图，恒有 $\mathrm{RE}(G) \le n/\sqrt{2} - 0.014132 \thinspace \lvert V_{\ge 3}(G) \rvert$。由此推出：对一切满足 $\lvert V_{\ge 3}(G) \rvert \ge 9$（奇数阶）或 $\lvert V_{\ge 3}(G) \rvert \ge 18$（偶数阶）的任意连通图，以及**一切阶数 $n \ge 130$ 的连通化学图**（ $\Delta(G) \le 4$ ），Gutman–Furtula–Bozkurt 猜想严格成立。
3. **无 $(1,2)$-边连通图（定理 4.1）**：利用 $2R_{-1}(G)$ 的精确度方差恒等式与核维数下界，对一切不含 $(1,2)$-边的 $n \ge 4$ 阶连通图完全证明了该猜想，涵盖全体最小度 $\delta(G) \ge 2$ 的分子骨架（富勒烯、苯型稠环芳烃、正则图等）与无乙基端链的甲基取代多环体系。
4. **全体单枢纽图（定理 5.1）**：对一切 $\lvert V_{\ge 3}(G) \rvert = 1$ 的连通图（涵盖全部奇偶阶星状树与全部单枢纽含环花束图）完全证明了该猜想，严格推广了 Allem–Molina–Pastine（2019）仅限于奇数阶星状树的结果。
5. **双太阳图与细分双太阳图（定理 2.3 与定理 5.2）**：推导了 $DS_{p,q}$、 $DS_{p,q}^{(1)}$ 及合并枢纽-端点块的精确根式闭式公式，严格证明了平衡双太阳图的唯一极大性，并对一切细分双太阳图 $DS_{p,q}^{(L)}$（ $p, q \ge 1, L \ge 0$ ）完全证明了猜想。

**关键词**：兰迪奇能量；归一化拉普拉斯能量；Gutman–Furtula–Bozkurt 猜想；Hansen–Pedersen 不等式；放电法；化学图论

---

## 1. 引言

基于分子图谱的拓扑不变量在数学化学中具有核心地位，连接了 Hückel 分子轨道理论与代数图论 [5, 9]。设 $G = (V, E)$ 为无孤立顶点的 $n$ 阶简单图， $A(G)$ 与 $D(G) = \mathrm{diag}(d_1, \dots, d_n)$ 分别为其邻接矩阵与度矩阵。 $G$ 的**兰迪奇矩阵**定义为

```math
R(G) = D(G)^{-1/2} A(G) D(G)^{-1/2}, \qquad
R(G)_{ij} = \begin{cases}
\dfrac{1}{\sqrt{d_i d_j}}, & ij \in E(G), \\
0, & \text{否则.}
\end{cases}
```

记 $R(G)$ 的特征值为 $\rho_1 \ge \rho_2 \ge \dots \ge \rho_n$，定义**兰迪奇能量**为

```math
\mathrm{RE}(G) = \lVert R(G) \rVert_* = \sum_{i=1}^n \lvert \rho_i \rvert.
```

由于对称归一化拉普拉斯矩阵为 $\mathcal{L}(G) = I - R(G)$，故 $\mathrm{RE}(G)$ 恒等于 Cavers、Fallat 与 Kirkland [3] 研究的归一化拉普拉斯能量 $`\mathcal{E}_{\mathcal{L}}(G) = \sum_{i=1}^n \lvert \lambda_i(\mathcal{L}) - 1 \rvert`$。

对于一般无孤立点图（允许不连通），已知 $\mathrm{RE}(G) \le 2\lfloor n/2 \rfloor$ 且由若干孤立边 $mK_2$ 取到等号 [3]。但一旦要求图**连通**，极大值显著下降。

**定义 1.1** 设 $p \ge 1$，将星图 $K_{1,p}$ 的每条边细分一次得到的 $n = 2p + 1$ 阶星状树称为 $p$-**太阳图** $S_p$。设 $p, q \ge 0$ 且 $p + q \ge 1$，将 $S_p$ 与 $S_q$ 的中心用一条边相连得到的 $n = 2(p + q + 1)$ 阶树称为 $(p,q)$-**双太阳图** $DS_{p,q}$；若 $\lvert p - q \rvert \le 1$ 则称为**平衡双太阳图**。若将该中心连边替换为含 $L \ge 0$ 个 $2$-度内部顶点的路径，则称为 $L$-**细分双太阳图** $DS_{p,q}^{(L)}$（阶数 $n = 2(p + q + 1) + L$）。

易算得 $\mathrm{RE}(S_p) = 2 + \sqrt{2}(p - 1) = 2 + (n - 3)/\sqrt{2}$。2014 年，Gutman、Furtula 与 Bozkurt 提出了以下著名猜想 [6]：

> **猜想 1.2（Gutman–Furtula–Bozkurt, 2014）** 设 $G$ 为 $n \ge 4$ 阶连通简单图。  
> (a) 若 $n$ 为奇数，则 $\mathrm{RE}(G) \le \mathrm{RE}(S_{(n-1)/2}) = 2 + \dfrac{n-3}{\sqrt{2}}$；  
> (b) 若 $n$ 为偶数，则 $\mathrm{RE}(G) \le \mathrm{RE}\big(DS_{\lfloor(n-2)/4\rfloor,\lceil(n-2)/4\rceil}\big)$。

十余年来，猜想 1.2 仅在少数受限树族上得到验证，包括奇数阶星状树（Allem–Molina–Pastine [1]）与奇数阶广义双太阳树（Gao [4]）。就我们所知，此前甚至普适上界 $\mathrm{RE}(G) < n/\sqrt{2}$（ $n \ge 5$ ）也未能对一般连通图建立：传统的广义兰迪奇指数 $R_{-1}(G) = \frac{1}{2}\mathrm{tr}(R^2)$ 结合 Cauchy–Schwarz 不等式对一般连通图仅给出 $\mathrm{RE}(G) \le \sqrt{2nR_{-1}(G)} \le n$，对树仅给出 $\sqrt{15/28} \thinspace n \approx 0.7319 \thinspace n$ [3]，本质障碍在于多枢纽树的 $R_{-1}(T)$ 可严格超过 $(n + 1)/4$。

本文突破了标量迹上界的瓶颈，将算子凹函数的矩阵分块不等式与放电法、星切割法相结合，严格建立了上述五项定理。

---

## 2. 预备引理与双太阳图的精确闭式公式

**引理 2.1（矩阵谱工具 [2, 7, 8]）** 设 $A, B$ 为 $n$ 阶实对称矩阵， $M \succeq 0$ 为半正定矩阵：

1. *（Hansen–Pedersen / Rotfel'd 分块不等式 [7]）* 对顶点集 $\lbrace 1, \dots, n \rbrace$ 的任意不交划分 $V = \bigsqcup_{j=1}^r B_j$，有

   ```math
   \mathrm{tr}(M^{1/2}) \le \sum_{j=1}^r \mathrm{tr}\Big(\big(M_{B_j, B_j}\big)^{1/2}\Big),
   ```

   其中 $M_{B, B}$ 表示指标集 $B$ 对应的主子阵。
2. *（Ky Fan 核范数三角不等式）* $\lVert A + B \rVert_* \le \lVert A \rVert_* + \lVert B \rVert_*$。
3. *（Weyl 单调性）* 若 $0 \preceq M_1 \preceq M_2$，则 $\mathrm{tr}(M_1^{1/2}) \le \mathrm{tr}(M_2^{1/2})$。

*证明*：对 (1)，记 $P_j$ 为向 $\mathbb{R}^{B_j}$ 的正交投影，满足 $\sum_j P_j = I$。因 $f(t) = t^{1/2}$ 在 $[0, \infty)$ 上为算子凹函数且 $f(0) = 0$，由 Hansen–Pedersen 算子 Jensen 不等式 [7, 定理 2.1] 得 $P_j M^{1/2} P_j \preceq (P_j M P_j)^{1/2}$，取迹求和即证。(2)(3) 为标准结论。 $\square$

**引理 2.2（路与圈的精确谱界）** 对任意 $m \ge 3$，记 $r = \lfloor (m - 1)/4 \rfloor$，有

$$
\mathrm{RE}(C_m) = \sum_{k=0}^{m-1} \left\lvert \cos\frac{2\pi k}{m} \right\rvert = \frac{2\sin\big((2r+1)\pi/m\big)}{\sin(\pi/m)} \le \frac{2}{\sin(\pi/m)} < \frac{2m}{\pi} + 1
$$

（其中 $\le$ 取等当且仅当 $m \equiv 2 \pmod 4$）。对任意 $n \ge 3$，

$$
\mathrm{RE}(P_n) = \sum_{k=0}^{n-1} \left\lvert \cos\frac{k\pi}{n-1} \right\rvert = 1 + \frac{1}{2}\mathrm{RE}(C_{2n-2}) \le 1 + \frac{1}{\sin\big(\pi/(2n-2)\big)} < \frac{2n}{\pi} + 1.
$$

特别地，对一切 $n \ge 5$（及 $n = 3$）均有 $\mathrm{RE}(C_n) < n/\sqrt{2}$ 与 $\mathrm{RE}(P_n) < n/\sqrt{2}$；且对一切 $n \ge 18$，二者均严格小于 $4 + (n - 6)/\sqrt{2}$。

*证明*： $R(C_m) = \frac{1}{2} A(C_m)$ 特征值为 $\cos(2\pi k/m)$。由 $\sum_{k=0}^{m-1} \cos(2\pi k/m) = 0$ 知绝对值之和恰为正项之和的 $2$ 倍，即 $2\sum_{k=-r}^r \cos(2\pi k/m) = \frac{2\sin((2r+1)\pi/m)}{\sin(\pi/m)} \le \frac{2}{\sin(\pi/m)}$，取等当且仅当 $(2r+1)/m = 1/2 \iff m \equiv 2 \pmod 4$。对 $x = \pi/m \in (0, \pi/3]$，利用 $\sin x \ge x - x^3/6$ 得 $\frac{1}{\sin x} - \frac{1}{x} \le \frac{x}{6 - x^2} < 0.214 < \frac{1}{2}$，故 $2/\sin(\pi/m) < 2m/\pi + 1$。由 $R(P_n) \sim D^{-1}A(P_n)$ 知 $\mathrm{RE}(P_n) = 1 + \frac{1}{2}\mathrm{RE}(C_{2n-2}) < 1 + \frac{2n-2}{\pi} + \frac{1}{2} < \frac{2n}{\pi} + 1$。对 $n \ge 5$（ $x \le \pi/5$ 时 $\frac{x}{6-x^2} < 0.1122$ ）及 $n = 3$ 核算即知两式 $< n/\sqrt{2}$；而 $(\frac{1}{\sqrt{2}} - \frac{2}{\pi})n > 3\sqrt{2} - 3$ 对一切 $n \ge 18$ 成立。 $\square$

**定理 2.3（ $DS_{p,q}$ 与 $DS_{p,q}^{(1)}$ 的精确闭式解）** 设 $p, q \ge 1$，记 $a = \frac{1}{p+1}, \quad b = \frac{1}{q+1}$。

- (a) 对偶阶 $n = 2(p + q + 1) \ge 6$ 的 $(p,q)$-双太阳图，

  ```math
  \mathrm{RE}(DS_{p,q}) = 2\left(1 + \sqrt{1 + ab - \frac{1}{2}\big(\sqrt{a} - \sqrt{b}\big)^2}\right) + \sqrt{2}(p + q - 2). \tag{2.1}
  ```

  固定偶数 $n \ge 6$ 时， $\mathrm{RE}(DS_{p,q})$ 当且仅当 $\lvert p - q \rvert \le 1$ 时唯一取到极大值；且对一切偶数 $n \ge 4$，

  ```math
  \mathrm{RE}\big(DS_{\lfloor(n-2)/4\rfloor,\lceil(n-2)/4\rceil}\big) > 4 + \frac{n - 6}{\sqrt{2}} = \frac{n}{\sqrt{2}} - (3\sqrt{2} - 4). \tag{2.2}
  ```

- (b) 对奇阶 $n = 2(p + q) + 3$ 的 $1$-细分双太阳图，

  ```math
  \mathrm{RE}\big(DS_{p,q}^{(1)}\big) = 2\left(1 + \sqrt{1 + \sqrt{a + b - ab}}\right) + \sqrt{2}(p + q - 2) < \mathrm{RE}(S_{p+q+1}). \tag{2.3}
  ```

*证明*：(a) 剥离两枢纽上的 $(p - 1) + (q - 1)$ 个反对称 $P_2$ 模（共贡献 $\sqrt{2}(p + q - 2)$），余下 $6$ 维对称商子空间对应边权依次为 $\frac{1}{\sqrt{2}}, \sqrt{\frac{p}{2(p+1)}}, \frac{1}{\sqrt{(p+1)(q+1)}}, \sqrt{\frac{q}{2(q+1)}}, \frac{1}{\sqrt{2}}$ 的加权路 $P_6$。特征多项式 $x^6 - S_1 x^4 + S_2 x^2 - S_3 = 0$ 约去 $(x^2 - 1)$ 后得 $x_2^2 + x_3^2 = S_1 - 1 = 1 - \frac{a+b}{2} + ab$ 与 $x_2 x_3 = \sqrt{S_3} = \frac{\sqrt{ab}}{2}$，从而 $(x_2 + x_3)^2 = 1 + ab - \frac{1}{2}(\sqrt{a} - \sqrt{b})^2$，证得 (2.1)。令 $x = p + 1, y = q + 1, S = x + y = \frac{n}{2} + 1 \ge 4, t = (xy)^{-1/2}$，根号内增量为 $t - \frac{S-2}{2}t^2$，峰值在 $t^* = \frac{1}{S-2}$；由 AM–GM 知 $t \ge \frac{2}{S} \ge \frac{1}{S-2}$（ $S \ge 4$ ），故严格关于 $t$ 递减，在 $\lvert p - q \rvert \le 1$ 处唯一取极大值，且增量恒严格为正（连同 $n = 4$ 时 $\mathrm{RE}(P_4) = 3 > 4 - \sqrt{2}$ ），证得 (2.2)。

(b) 同理得到 $7 \times 7$ 加权路 $P_7$，其边权平方和恒为 $S_1 = 2$，四个 $3$-边匹配权平方和为 $S_3 = \frac{a + b - ab}{4}$，约去 $0$ 与 $\pm 1$ 得 $(x_2 + x_3)^2 = 1 + \sqrt{a + b - ab}$。因 $1 - (a + b - ab) = (1 - a)(1 - b) > 0$，立得 $\mathrm{RE}(DS_{p,q}^{(1)}) < 2 + \sqrt{2}(p + q) = \mathrm{RE}(S_{p+q+1})$。 $\square$

---

## 3. 基于分块放电法的渐近精确普适上界（纯解析证明）

对任意顶点块 $B \subseteq V(G)$，定义其 **Hansen–Pedersen 块泛函**与**超额**为

$$
\Phi(B) := \mathrm{tr}\Big(\big((R(G)^2)_{B,B}\big)^{1/2}\Big), \qquad \Delta(B) := \Phi(B) - \frac{\lvert B \rvert}{\sqrt{2}}.
$$

由引理 2.1(1)，对任意不交分块 $V = \bigsqcup_j B_j$ 均有 $\mathrm{RE}(G) - \frac{n}{\sqrt{2}} \le \sum_j \Delta(B_j)$。

设 $\Delta(G) \ge 3$， $V_{\ge 3} = \lbrace w \in V : d_w \ge 3 \rbrace$。将每个枢纽 $w \in V_{\ge 3}$ 的邻边分为 $p_w$ 条悬挂 $P_2$、 $s_w$ 片直挂叶与 $k_w = d_w - p_w - s_w$ 条核心边（其中 $r_w$ 条连向 $2$-度点， $k_w - r_w$ 条连向 $V_{\ge 3}$ ），构造**枢纽块** $B_w = \lbrace w \rbrace \cup \lbrace p_w \text{ 条 } P_2 \rbrace \cup \lbrace s_w \text{ 片直挂叶} \rbrace$。其余顶点分解为**内部路径** $P_L^{\mathrm{int}}$（ $L \ge 1$ ）、**环耳** $P_M^{\mathrm{cyc}}$（ $M \ge 2$ ）与**悬挂长链** $P_L^{\mathrm{pend}}$（ $L \ge 3$ ）。

**引理 3.1（枢纽块精确公式与纯解析凹性上界）** 记 $\alpha = p_w/d_w, \quad \beta = s_w/d_w, \quad c_w = \frac{1}{d_w}\sum_{u \in N_{\mathrm{core}}(w)}\frac{1}{d_u}$。子阵 $(R^2)_{B_w, B_w}$ 与 $B_w$ 外部边无关，且

```math
\Delta(B_w) = \begin{cases}
\sqrt{\dfrac{1+\alpha}{2} + \beta + c_w + \sqrt{2(\beta + c_w)}} + \sqrt{\dfrac{1+\alpha}{2} + \beta + \sqrt{2\beta}} - \dfrac{3 + s_w}{\sqrt{2}}, & p_w \ge 1, \\
\sqrt{\beta + c_w} + \sqrt{\beta} - \dfrac{1 + s_w}{\sqrt{2}}, & p_w = 0.
\end{cases} \tag{3.1}
```

进一步，当 $k_w \ge 1$ 时：

1. 若 $s_w \ge 1$： $r_w = 0$ 时 $\Delta(B_w) < -0.047502$； $r_w \ge 1$ 时 $\Delta(B_w) < -0.008692$；
2. 若 $s_w = 0, p_w = 0$： $\Delta(B_w) = \sqrt{c_w} - 1/\sqrt{2} \le 0$（ $r_w = 0$ 时 $\le 1/\sqrt{3} - 1/\sqrt{2} < -0.129756$ ）；
3. 若 $s_w = 0, p_w \ge 1, r_w = 0$： $c_w \le (1 - \alpha)/3$，且 $\Delta(B_w) < -0.016826$；
4. 若 $s_w = 0, p_w \ge 1, r_w \ge 1$： $c_w \le (1 - \alpha)/2$，且 $\Delta(B_w) < +0.051864$（精确上确界 $< +0.051643$）；当 $d_w = 3$ 时三种构型 $(p_w, k_w, r_w) \in \lbrace (1,2,1), (1,2,2), (2,1,1) \rbrace$ 分别满足 $\Delta(B_w) < -0.004900$、 $< +0.042951$ 与 $< +0.047477$。

*证明*：剥离 $p_w - 1$ 个反对称 $P_2$ 模与（ $s_w \ge 1$ 时） $s_w - 1$ 个零特征值叶模后，对称子空间裂解为两个 $2 \times 2$ 块 $A_1, A_2$（ $s_w = 0$ 时 $A_2$ 退化为 $1 \times 1$ 元 $(1 + \alpha)/2$ ），其行列式满足 $\det A_1 = \frac{\beta + c_w}{2}, \quad \det A_2 = \frac{\beta}{2}$，由 $\mathrm{tr}(A^{1/2}) = \sqrt{\mathrm{tr} A + 2\sqrt{\det A}}$ 得 (3.1)。

- 对 (1) 中 $p_w \ge 1, s_w = 1$：点 $(\alpha, \beta)$ 位于凸三角形 $\Omega = \lbrace 0 \le \beta \le \frac{1}{3}, \quad \beta \le \alpha \le 1 - 2\beta \rbrace$， $c_w \le \gamma(1 - \alpha - \beta)$（ $\gamma \in \lbrace \frac{1}{3}, \frac{1}{2} \rbrace$ ）。因两个根号内的被开方函数 $h_1, h_2$ 均为“仿射函数 + 非负仿射函数的平方根”，故在 $\Omega$ 上非负且凹，从而 $\sqrt{h_1} + \sqrt{h_2}$ 在 $\Omega$ 上**联合凹**。在顶点 $(\frac{1}{3}, \frac{1}{3})$ 处，沿两条内向边方向 $v_1 = (-1, -1)$ 与 $v_2 = (2, -1)$ 求导， $h_1, h_2$ 的方向导数均严格为负，由凹性知全局最大值精确在 $(\alpha, \beta) = (\frac{1}{3}, \frac{1}{3})$（即 $d_w = 3, p_w = s_w = k_w = 1$）处取到，分别等于 $\sqrt{\frac{10}{9} + \frac{2\sqrt{2}}{3}} + \sqrt{1 + \sqrt{\frac{2}{3}}} - 2\sqrt{2} < -0.047502$（ $r_w = 0$ ）与 $\sqrt{\frac{13}{6}} + \sqrt{1 + \sqrt{\frac{2}{3}}} - 2\sqrt{2} < -0.008692$（ $r_w \ge 1$ ）。其余子情形（ $p_w = 0$ 或 $s_w \ge 2$ ）更低。
- 对 (3)(4)：对任意 $\gamma > 0$，单变量函数 $`F_\gamma(\alpha) := \sqrt{\frac{1+\alpha}{2}} + \sqrt{\frac{1+\alpha}{2} + \gamma(1 - \alpha) + \sqrt{2\gamma(1 - \alpha)}} - \frac{3}{\sqrt{2}}`$ 在 $[0, 1]$ 上**严格凹**，故对任意 $\alpha_0 \in (0, 1)$ 恒有切线不等式 $`F_\gamma(\alpha) \le F_\gamma(\alpha_0) + F'_\gamma(\alpha_0)(\alpha - \alpha_0)`$。取有理点 $\alpha_0 = \frac{14}{19}$（ $\gamma = \frac{1}{3}$ ）与 $\alpha_0 = \frac{13}{24}$（ $\gamma = \frac{1}{2}$ ）直接核算即证 $`F_{1/3}(\alpha) < -0.016826`$ 与 $`F_{1/2}(\alpha) < +0.051864`$。 $\square$

**引理 3.2（ $2$-度路径、环耳与尾块节省界）** 记 $e_1(d) := \sqrt{\frac{1}{4} + \frac{1}{2d}} - \frac{1}{\sqrt{2}}$（ $e_1(3) < -0.061609$， $d \ge 4$ 时 $e_1(d) \le e_1(4) < -0.094734$ ）及 $Q := 2\sqrt{2} - 1 - \sqrt{3} > 0.096376$。

1. 任意连续 4 个内部 $2$-度点 $(v_1, v_2, v_3, v_4)$（邻点全为 $2$ 度且不位于长 $\le 6$ 的圈上）拆为 $\lbrace v_1, v_3 \rbrace$ 与 $\lbrace v_2, v_4 \rbrace$，合计超额为 $-Q < -0.096376$；
2. 内部路径 $P_L^{\mathrm{int}}$ 存在子分块使 $L = 1$ 时 $\Delta \le \frac{1}{\sqrt{3}} - \frac{1}{\sqrt{2}} < -0.129756$， $L \ge 2$ 时 $\Delta \le e_1(d_1) + e_1(d_2) - Q\lfloor(L - 2)/4\rfloor < -0.123218$；环耳 $P_M^{\mathrm{cyc}}$（ $M \ge 2$ ）满足 $\Delta \le 2e_1(d_w) - Q\lfloor(M - 2)/4\rfloor < -0.123218$；
3. 悬挂长链 $P_L^{\mathrm{pend}}$（ $L \ge 3$ ）存在子分块使 $d_w = 3$ 时 $\Delta < -0.032995$（ $L = 4$ 时 $< -0.049904$， $L = 5$ 时 $< -0.144543$ ）， $d_w \ge 4$ 时 $\Delta < -0.082690$（ $L = 4$ 时 $< -0.086449$， $L = 5$ 时 $< -0.190961$ ）；对一切 $L \ge 6$，有 $\Delta \le e_1(d_w) + \Delta(T_5) - Q\lfloor(L - 6)/4\rfloor$，其中 $\Delta(T_5) = \frac{\sqrt{5 + 2\sqrt{5}}}{2} + \frac{1 + \sqrt{3} - 5}{\sqrt{2}} < -0.064840$（故 $d_w = 3$ 时 $< -0.126450$， $d_w \ge 4$ 时 $< -0.159574$ ）。

*证明*：(1)(2) 直接由距离-2 块及两端单点块给出。对 (3)，由 Weyl 单调性只需算 $d_w \in \lbrace 3, 4 \rbrace$： $L = 3, 4$ 由二分块拆解为二次根式闭式； $L = 5$ 的 $3 \times 3$ 块 $O_3(a_d)$ 满足严格凸多项式判据 $\mathrm{tr}(O_3^{1/2}) < s_0 \iff (s_0^2 - T)^2 - 8\sqrt{D} \thinspace s_0 - 4S_2 > 0$（ $s_0 > \sqrt{T}$ ），代入有理数 $s_0 = 1.852149$（ $d_w = 3$ ）与 $1.8057311$（ $d_w = 4$ ）直接验证即得； $L \ge 6$ 切出 $\lbrace u_1 \rbrace$、内部四点块与独立于 $L, d_w$ 的 $5 \times 5$ 尾块 $T_5$ 即证。 $\square$

**定理 3.3（渐近精确普适上界与多枢纽定量定理）** 设 $G$ 为 $n \ge 2$ 阶连通简单图：

- (a) 对一切 $n \ge 5$（及 $n = 3$）恒有 $\mathrm{RE}(G) < \dfrac{n}{\sqrt{2}}$；在全体连通简单图中，仅 $K_2$ 与 $P_4$ 满足 $\mathrm{RE}(G) \ge n/\sqrt{2}$。
- (b) 若 $\lvert V_{\ge 3}(G) \rvert \ge 2$，则

  ```math
  \mathrm{RE}(G) \le \frac{n}{\sqrt{2}} - 0.014132 \thinspace \lvert V_{\ge 3}(G) \rvert. \tag{3.2}
  ```

*证明*：小阶 $n \le 4$ 与 $\Delta \le 2$ 由直接检验与引理 2.2 完成。对 $n \ge 5, \lvert V_{\ge 3} \rvert \ge 1$ 施加**放电规则**：内部路径向两端各送 $0.061609$；环耳向其枢纽送 $0.123218$；悬挂长链在 $d_w \ge 4$ 时送 $0.082690$，在 $d_w = 3$ 时送 $0.032995$。所有路径放电后剩余超额 $\le 0$。

- **单枢纽 $\lvert V_{\ge 3} \rvert = 1$**： $k_w = 0$ 由 (3.1) 精确值知总超额 $< -0.01193 < 0$； $k_w \ge 1$ 时除 $T(2,2,3) \cong DS_{1,2}$（由定理 2.3(a) 精确公式知 $\mathrm{RE} < 5.5667 < 8/\sqrt{2}$ ）外均有 $\Delta^*(w) < 0$。
- **多枢纽 $\lvert V_{\ge 3} \rvert \ge 2$**：任意 $k_w = r_w = 1$ 的枢纽其唯一核心边必位于内部路径上（接收 $0.061609$）。逐项核验引理 3.1：对 $d_w \ge 4, r_w = k_w = 1$（ $\alpha \ge 3/4$ ），由 $`F'_{1/2}(3/4) = \frac{1}{\sqrt{14}} - \frac{1}{\sqrt{6}} < 0`$ 及凹性知 $`\Delta(B_w) \le F_{1/2}(3/4) < 0.038840`$，故 $\Delta^* < -0.022769$；对 $d_w \ge 4, r_w = 1, k_w \ge 2$，有 $c_w \le \frac{5}{12}(1 - \alpha)$，在有理点 $\alpha_0 = \frac{9}{14}$ 处取切线得 $\Delta(B_w) < 0.016497$，故 $\Delta^* < -0.045112$；全局最紧情形为 $d_w = 3, (p, k, r) = (2, 1, 1)$ 处 $0.047477 - 0.061609 = -0.014132$。求和即证 (3.2)。 $\square$

**推论 3.4（多枢纽图与大化学图上的猜想解决）** 猜想 1.2 对以下两类图严格成立：

- (a) 满足 $\lvert V_{\ge 3}(G) \rvert \ge 9$（奇数阶）或 $\lvert V_{\ge 3}(G) \rvert \ge 18$（偶数阶）的任意连通简单图；
- (b) **一切阶数 $n \ge 130$ 的连通化学图**（ $\Delta(G) \le 4$ ）。

*证明*：(a) 由 $9 \times 0.014132 > 3/\sqrt{2} - 2$ 与 $18 \times 0.014132 > 3\sqrt{2} - 4$ 立得。(b) 设 $\Delta(G) \le 4, n \ge 130$： $\lvert V_{\ge 3} \rvert = 0$ 由引理 2.2（ $n \ge 18$ ）证毕； $\lvert V_{\ge 3} \rvert = 1$ 由定理 5.1（亦可直接由保留各悬挂链 $\lbrace u_1 \rbrace \cup T_5$ 后余下至少 $21$ 个距离-2 四点块）证毕。对 $\lvert V_{\ge 3} \rvert \ge 2$，令 $d_w = 4$ 的每条 $2$-度核心边输送 $0.061609$，给每个枢纽分配顶点预算 $v(w) = 1 + 2p_w + s_w + \frac{5}{2}$（当 $k_w = r_w = 1$）或 $1 + 2p_w + s_w + 4r_w$（其余情形）。该预算已覆盖所有枢纽块、内部路径前 $5$ 个点、环耳前 $8$ 个点及悬挂链前 $4$ 个点；超出部分在长内部路径（ $L \ge 6$ ）、长环耳（ $M \ge 9$ ）及长悬挂链（ $L \ge 5$ ）上携带的额外亏格使“顶点数/亏格”比值均 $< 77.12$，而全部 46 种化学枢纽构型的最大比值经区间算术认证为 $\le 530.70$（在 $(3,2,0,1,1)$ 处取到），故 $n \ge \lfloor 0.242641 \times 530.70 \rfloor + 1 = 129$（特别地 $n \ge 130$）时总亏格必严格超过 $3\sqrt{2} - 4$。 $\square$

---

## 4. 不含 $(1,2)$-边的连通图（含全部 $\delta(G) \ge 2$ 分子骨架）

**定理 4.1** 设 $G$ 为任意 $n \ge 4$ 阶连通简单图，且不含连接 $1$-度点与 $2$-度点的边。则猜想 1.2 对 $G$ 严格成立。特别地，该猜想对一切最小度 $\delta(G) \ge 2$ 的连通图严格成立。

*证明*：排除 $K_{1,n-1}$ 与 $C_n$ 后，由恒等式 $2R_{-1}(G) = \sum_{v \in V}\frac{1}{d_v} - \sum_{uv \in E}(\frac{1}{d_u} - \frac{1}{d_v})^2$ 得 $2R_{-1}(G) = \frac{n}{2} - D$，结合零特征值重数下界 $\eta = \sum_{v \in V_{\ge 3}} \max(0, s_v - 1)$ 与 Cauchy–Schwarz 不等式得 $\mathrm{RE}(G) \le \frac{n}{\sqrt{2}} + 1 - \frac{3 + \eta + 2D}{2\sqrt{2}}$。当 $\eta + 2D \ge 9 - 6\sqrt{2} \approx 0.514719$ 时即严格优于目标极值；由握手引理逐一排除低亏格组合，唯一例外为棒棒糖图 $L_{n-1,1}$。利用秩 $2$ 扰动核范数界得 $n \ge 26$ 时严格成立； $4 \le n \le 25$ 共 22 个图由附录 A 的区间 Hoffman–Wielandt 定理严格认证（Lean 4 形式化版本 [`No12Edges.lean`](./RandicEnergy/No12Edges.lean) 已进一步给出全部 $L_{m,1}$ 的纯解析证明）。 $\square$

---

## 5. 全体单枢纽图与细分双太阳图的完整解决

**定理 5.1（全体单枢纽图完整定理）** 设 $G$ 为任意 $n \ge 4$ 阶连通简单图且 $\lvert V_{\ge 3}(G) \rvert = 1$。则猜想 1.2 对 $G$ 成立，且等号当且仅当 $G \cong S_{(n-1)/2}$（奇 $n$）或 $G \cong T(2,2,3) \cong DS_{1,2}$（ $n = 8$ ）时成立。

*证明要点*：

- **第 1 步（ $n = 4$ 与广义星图 $q = c = 0$ ）**： $n = 4$ 仅有 $K_{1,3}$ 与 $\mathrm{Paw}$； $q = c = 0, p \ge 1, s = 1$ 在 $p \ge 6$ 时由单调性严格小于目标极值， $2 \le p \le 5$ 共 4 个图由区间算术认证（最紧差值在 $S_2 + K_1$ 处为 $-0.005358$）。
- **第 2 步（秩 2 Ky Fan 星切割与解析截断）**：对 $q + c \ge 1, p \ge 1$，切断 $w$ 至非 $P_2$ 附件 $F$ 的差阵精确核范数为 $`\lVert \Delta \rVert_* = 2\sqrt{1 - \sqrt{p/d_w} + s/(2d_w)}`$。直接代入验证被切悬挂链特征向量 $v_r^{(j)} = \sin(r\theta_j)$、 $v_L^{(j)} = \frac{1}{\sqrt{2}}\sin(L\theta_j)$（ $\theta_j = \frac{(2j-1)\pi}{2L}$ ），得 $`\mathrm{RE}_{\mathrm{cut}}(P_L) = \cot\frac{\pi}{2L}`$（奇 $L$）或 $\frac{1}{\sin(\pi/(2L))}$（偶 $L$）。利用恒等式 $\frac{1}{\sqrt{2}} = \frac{\sqrt{2}-1}{2} + \frac{1}{2}$ 得 $\mathrm{SAVING}(F) \ge \frac{\sqrt{2}-1}{2}k + \frac{1}{2}s$，而 $`\lVert \Delta \rVert_* < 2 + \frac{1}{2}s`$，两项中的 $\frac{1}{2}s$ **精确抵消**，从而对一切 $k \ge \frac{3\sqrt{2}}{\sqrt{2}-1} = 6 + 3\sqrt{2} \approx 10.2426$（即 $k \ge 11$，无论奇偶阶）一步解析证毕！对 $p = 0$，当 $k \ge 8$ 时或有 $s \ge 3$，或有 $q + c \ge 3$（每支节省 $> 0.082690$），同样一步解析证毕。
- **第 3 步（ $1 \le k \le 10$ 的完备区间分支定界）**：对余下 150 个 $(s,q,c)$ 族（ $q + c \ge 1$ ），由 $`\lVert \Delta \rVert_*`$ 关于 $p$ 严格递减得显式有限上界 $p \le 226$，并利用线性尾下界（斜率 $\frac{1}{\sqrt{2}} - \frac{2}{\pi} > 0.0704$）与引理 3.2 的四点块单调上包络严格终止长度搜索。在 [verify_paper_theorems.py](./verify_paper_theorems.py) 中以向外舍入区间算术执行完备分支定界后，除等号图 $T(2,2,3)$ 外仅剩 **124** 个有限图，经引理 A.1 全部严格认证满足 $\mathrm{RE}(G) \le \mathrm{RE}(\text{ref}) - 0.007182$。 $\square$

**定理 5.2（全体细分双太阳图）** 对一切 $p_1, p_2 \ge 1$ 与 $L \ge 0$， $DS_{p_1,p_2}^{(L)}$ 满足猜想 1.2，且当 $L \ge 1$ 或 $\lvert p_1 - p_2 \rvert \ge 2$ 时不等式严格成立。

*证明*： $L = 0, 1$ 见定理 2.3； $L \ge 2$ 且 $\min(p_1, p_2) = 1$ 归于定理 5.1。对 $p_1, p_2 \ge 2, L \ge 2$，构造不交**合并块** $`\widetilde{B}_{w_1} = B_{w_1} \cup \{u_1\}`$ 与 $`\widetilde{B}_{w_2} = B_{w_2} \cup \{u_L\}`$。剥离 $p - 1$ 个反对称模后，对称商空间裂解为两个 $2 \times 2$ 块 $B_A, B_B$，其中 $\mathrm{tr} B_B = \frac{5}{4}$ 为常数且 $\det B_B = \frac{1}{4} + \frac{1}{8(p+1)}$ 中二次项恒等消去，给出**精确根式闭式上界**：

$$
\Delta(\widetilde{B}_w) \le m(p) := \sqrt{1 + \frac{1}{\sqrt{p+1}}} + \sqrt{\frac{5}{4} + \sqrt{1 + \frac{1}{2(p+1)}}} - 2\sqrt{2}.
$$

由表达式直接看出 $m(p)$ 关于 $p$ **严格递减**（ $m(2) < -0.046026, \quad m(6) < -0.142905, \quad m(14) < -0.201232$ ），配合内部四点块一步覆盖所有 $p_1, p_2 \ge 6$、所有 $p_2 \ge 14$ 及所有 $L \ge 10$；余下 **80** 个有限三元组经引理 A.1 区间认证全部满足 $\mathrm{RE}(DS_{p_1,p_2}^{(L)}) < \mathrm{RE}(\text{ref}) - 0.1368$。 $\square$

---

## 6. 总结与附录：区间算术特征值认证

| 连通图类 | 结论 | 对应定理 |
| :--- | :--- | :--- |
| 全体连通简单图（ $n \ge 5$ 及 $n = 3$ ） | $\mathrm{RE}(G) < n/\sqrt{2}$（纯解析证明，渐近最优常数） | 定理 3.3(a) |
| 全体多枢纽连通图（ $\lvert V_{\ge 3} \rvert \ge 2$ ） | $\mathrm{RE}(G) \le n/\sqrt{2} - 0.014132 \thinspace \lvert V_{\ge 3} \rvert$（纯解析证明） | 定理 3.3(b) |
| 多枢纽图： $\lvert V_{\ge 3} \rvert \ge 9$（奇）/ $\ge 18$（偶） | 猜想 1.2 严格成立 | 推论 3.4(a) |
| 全体化学图（ $\Delta \le 4, \quad n \ge 130$ ） | 猜想 1.2 严格成立 | 推论 3.4(b) |
| 全体无 $(1,2)$-边连通图（含所有 $\delta \ge 2$ ） | 猜想 1.2 严格成立 | 定理 4.1 |
| 全体单枢纽连通图（奇偶阶、树与含环花束图） | 猜想 1.2 成立 | 定理 5.1 |
| 全体双太阳图与细分双太阳图 $DS_{p,q}^{(L)}$（ $L \ge 0$ ） | 猜想 1.2 成立 | 定理 2.3、定理 5.2 |

### 附录 A：基于极分解与 Hoffman–Wielandt 定理的核范数区间证书

**引理 A.1** 设 $R$ 为满足 $\lVert R \rVert_2 \le 1$ 的 $n$ 阶实对称矩阵。对任意实矩阵 $\tilde{V} \in \mathbb{R}^{n \times n}$ 与对角阵 $\tilde{\Lambda} = \mathrm{diag}(\tilde{\lambda}_1, \dots, \tilde{\lambda}_n)$，若正交缺陷 $\epsilon_2 := \lVert \tilde{V}^\top \tilde{V} - I \rVert_F < 1$，记残差 $\epsilon_1 := \lVert R\tilde{V} - \tilde{V}\tilde{\Lambda} \rVert_F$，则

$$
\left\lvert \lVert R \rVert_* - \sum_{i=1}^n \lvert \tilde{\lambda}_i \rvert \right\rvert \le \sqrt{n} \thinspace \Big(\epsilon_1 + \big(1 + \max_i \lvert \tilde{\lambda}_i \rvert\big)\epsilon_2\Big).
$$

在 [verify_paper_theorems.py](./verify_paper_theorems.py) 中，全部矩阵乘法与范数上界均通过 IEEE-754 `nextafter` 向外舍入区间算术计算，对文中全部 **235** 个有限剩余非极值图给出的区间宽度均 $\le 2.10 \times 10^{-12}$，最小极值间隙 $+0.005358$（ $S_2 + K_1$ ）超过区间误差宽度逾 $9$ 个数量级。

---

## 参考文献

1. L. E. Allem, G. Molina, A. Pastine, *Short note on Randić energy*, MATCH Commun. Math. Comput. Chem. **82** (2019), 515–528.
2. R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics, vol. 169, Springer-Verlag, New York, 1997.
3. M. Cavers, S. Fallat, S. Kirkland, *On the normalized Laplacian energy and general Randić index* $R_{-1}$ *of graphs*, Linear Algebra Appl. **433** (2010), 172–190.
4. W. Gao, *The Randić energy of generalized double sun*, Czechoslovak Math. J. **72 (147)** (2022), 285–312.
5. I. Gutman, *The energy of a graph*, Ber. Math.-Statist. Sekt. Forschungsz. Graz **103** (1978), 1–22.
6. I. Gutman, B. Furtula, Ş. B. Bozkurt, *On Randić energy*, Linear Algebra Appl. **442** (2014), 50–57.
7. F. Hansen, G. K. Pedersen, *Jensen's inequality for operators and Löwner's theorem*, Math. Ann. **258** (1982), 229–241.
8. R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, Cambridge, 2013.
9. M. Randić, *Characterization of molecular branching*, J. Am. Chem. Soc. **97** (1975), 6609–6615.
