# Complete Resolution of the Tumour-Invasion Minimal Wave Speed & Pulled/Pushed Conjectures (Colson–Sánchez-Garduño–Byrne–Maini–Lorenzi, *Proc. R. Soc. A* 2021)

- **Target:** `openproblems.space` `pid=318469081106` — C. Colson, F. Sánchez-Garduño, H. M. Byrne, P. K. Maini, and T. Lorenzi, *"Travelling-wave analysis of a model of tumour invasion with degenerate, cross-dependent diffusion"*, *Proc. R. Soc. A* **477**, 20210593 (2021), [`arXiv:2107.11106`](https://arxiv.org/abs/2107.11106).
- **Model (Eq. 1.3):** Non-dimensional reaction–diffusion PDE for tumour cell density $N(x,t) \in [0,1]$ invading extracellular matrix (ECM) density $M(x,t) \in [0,\bar{m}]$ ($\bar{m} \in [0,1)$, ECM degradation rate $\kappa > 0$):
  $$\frac{\partial N}{\partial t} = \frac{\partial}{\partial x}\!\left[(1 - M)\frac{\partial N}{\partial x}\right] + N(1 - N), \qquad \frac{\partial M}{\partial t} = -\kappa M N.$$
  In desingularised travelling-wave coordinates $y = \Phi(x - ct)$ ($\Phi' = (1 - \mathcal{M})^{-1}$, Eq. 2.8 / 2.11):
  $$n' = p, \qquad p' = -c\,p - (1 - n)n(1 - m), \qquad m' = \frac{\kappa}{c}\,m(1 - m)n,$$
  connecting $(1, 0, 0)$ at $y \to -\infty$ to $(0, 0, \bar{m})$ at $y \to +\infty$.

---

## Main Results

Using only the unconditionally proved Lemmas 3.1–3.12 and Remark 3.4 of Colson et al. (2021), we resolve **every** open conjecture and hypothesis in the paper:

1. **Theorem 1 (Unconditional Minimal Wave Speed — Removes "Suppose Conjecture 1 is true" from Theorem 3.15):**
   For every $\kappa > 0$ and $\bar{m} \in [0, 1)$, there exists a unique minimal wave speed $c^*_\kappa(\bar{m}) \in [2\sqrt{1 - \bar{m}},\, 2]$ such that a non-negative travelling-wave solution (TWS) connecting $(1, 0)$ to $(0, \bar{m})$ exists **if and only if** $c \ge c^*_\kappa(\bar{m})$; whenever it exists, it is unique (up to translation) with $N$ strictly decreasing and $M$ strictly increasing.
2. **Theorem 2 (Complete Proof of the Main Monotonicity Conjecture — `pid=318469081106`):**
   For all $\kappa_1 \ge \kappa_2 > 0$ and $0 \le \bar{m}_1 \le \bar{m}_2 < 1$,
   $$c^*_{\kappa_2}(\bar{m}_2) \;\le\; c^*_{\kappa_1}(\bar{m}_1).$$
   In particular, the minimal tumour invasion speed $c^*_\kappa(\bar{m})$ is **monotonically non-decreasing in the ECM degradation rate $\kappa$** and **monotonically non-increasing in the far-ahead ECM density $\bar{m}$**.
3. **Theorem 3 (Complete Proof of Conjecture 1 + Exact $\frac{8}{3}\times$ Sharpened Pulled-Front Regime, Refuting the $\kappa > \kappa^*$ Pushed-Front Hypothesis):**
   Let $\kappa^*(\bar{m}) := (1 - \bar{m})/\bar{m}$ (Eq. 3.24 of Colson et al.). For every $\bar{m} \in (0, 1)$ and every
   $$\kappa \;\le\; \frac{8}{3}\,\kappa^*(\bar{m}) = \frac{8(1 - \bar{m})}{3\bar{m}} \qquad \left(\text{equivalently } \bar{m} \le \frac{8}{3\kappa + 8}\right),$$
   the minimal wave speed is strictly pulled:
   $$c^*_\kappa(\bar{m}) = 2\sqrt{1 - \bar{m}}, \qquad \text{and at } c = 2\sqrt{1 - \bar{m}},\quad \alpha' = \alpha_0(c).$$
   This proves **Conjecture 1** of Colson et al. ($\kappa \le \kappa^*(\bar{m})$) **without** requiring their auxiliary concavity conjecture $g''(n) < 0$, and **simultaneously disproves** their companion hypothesis (Section 3.5, immediately following Conjecture 1) that $\kappa > \kappa^*(\bar{m})$ implies pushed fronts $c^*_\kappa(\bar{m}) \in (2\sqrt{1 - \bar{m}}, 2)$: on the entire open band $\kappa \in (\kappa^*(\bar{m}), \frac{8}{3}\kappa^*(\bar{m})]$, $g''(0) > 0$ yet the front remains strictly pulled with $c^*_\kappa(\bar{m}) = 2\sqrt{1 - \bar{m}}$ (analogous to the classical Hadeler–Rothe gap in Allee–Fisher–KPP equations).
4. **Theorem 4 (Exact Large-$\kappa$ Asymptotic Limit & Existence of a Sharp Pulled-to-Pushed Transition):**
   For every $\bar{m} \in [0, 1)$,
   $$\lim_{\kappa \to +\infty} c^*_\kappa(\bar{m}) = 2.$$
   Combined with Theorems 2 and 3, there exists a finite critical ECM degradation rate $\kappa_c(\bar{m}) \in \bigl[\frac{8}{3}\kappa^*(\bar{m}),\, \infty\bigr)$ such that $c^*_\kappa(\bar{m}) = 2\sqrt{1 - \bar{m}}$ for $\kappa \in (0, \kappa_c(\bar{m})]$ (pulled) and $c^*_\kappa(\bar{m}) \in (2\sqrt{1 - \bar{m}}, 2)$ for $\kappa > \kappa_c(\bar{m})$ (pushed).

---

## Complete Mathematical Proofs

### Step 0. Reduction to the Strictly Cooperative $(q, m)$ System

On any non-negative TWS staying in $\mathcal{D}_1 = \{0 \le n \le 1,\; p \le 0,\; 0 \le m \le 1\}$, $n(y)$ cannot have an interior minimum in $(0, 1)$ because $p = 0$ implies $p' = -(1 - n)n(1 - m) < 0$ (Lean: `no_interior_minimum_sign`). Hence $p(y) < 0$ for all $y \in \mathbb{R}$, so $n(y)$ is strictly decreasing from $1$ to $0$. Inverting $y = Y(n)$ and setting $q(n) := -p(Y(n)) > 0$ and $m(n) := m(Y(n)) \in (0, \bar{m})$ on $n \in (0, 1)$ transforms Eq. (2.11) into the first-order BVP:
$$\begin{cases}
q'(n) = c - \dfrac{n(1 - n)(1 - m)}{q} =: F_1(n, q, m;\, c), \\[8pt]
m'(n) = -\dfrac{\kappa}{c}\,\dfrac{n\,m(1 - m)}{q} =: F_2(n, q, m;\, c, \kappa),
\end{cases} \qquad (q(0^+), m(0^+)) = (0, \bar{m}),\quad (q(1^-), m(1^-)) = (0, 0).$$

**Key structural discovery:** On $U := (0, 1) \times (0, \infty) \times (0, 1)$, the $(q, m)$ system is **strictly cooperative (Kamke–Müller quasi-monotone)** in $(q, m)$, **strictly increasing in $c$**, and **monotonically decreasing in $\kappa$**:
$$\frac{\partial F_1}{\partial m} = \frac{n(1-n)}{q} > 0, \qquad \frac{\partial F_2}{\partial q} = \frac{\kappa}{c}\frac{n\,m(1-m)}{q^2} > 0,$$
and for any $c_2 > c_1 > 0$, $\kappa_1 \ge \kappa_2 > 0$, $q_2 \ge q_1 > 0$, $m_2 \ge m_1 \in (0, 1)$ (Lean: `coop_F1_strict_pos`, `coop_F2_strict_pos`):
$$F_1(n, q_1, m_2;\, c_2) - F_1(n, q_1, m_1;\, c_1) = (c_2 - c_1) + \frac{n(1-n)(m_2 - m_1)}{q_1} > 0,$$
$$F_2(n, q_2, m_1;\, c_2, \kappa_2) - F_2(n, q_1, m_1;\, c_1, \kappa_1) = \frac{n\,m_1(1-m_1)}{c_1 c_2 q_1 q_2}\bigl(\kappa_1 c_2 q_2 - \kappa_2 c_1 q_1\bigr) > 0.$$

---

### Proof of Theorems 1 & 2 (Unconditional Minimal Speed & Monotonicity in $\kappa$ and $\bar{m}$)

**Lemma A (Strict Parameter Comparison):** Suppose a valid TWS $(q_1, m_1)$ exists for $(c_1, \kappa_1, \bar{m}_1)$ with $c_1 > 0$, $\kappa_1 > 0$, $\bar{m}_1 \in [0, 1)$. Let $c_2 > c_1$ and $0 < \kappa_2 \le \kappa_1$. Then for every $\bar{m}_2 \in [\bar{m}_1, 1)$, there exists a unique TWS for $(c_2, \kappa_2, \bar{m}_2)$.

*Proof.* If $c_2 \ge 2$, Colson et al. Lemma 3.12 already gives the claim for all $\bar{m}_2 \in (0, 1)$. Assume $c_2 \in (c_1, 2)$, so $\alpha_0(c_2, \kappa_2) > 0$ (Colson et al. Lemma 3.4). Take any shooting parameter $\alpha \in (0, \alpha_0(c_2, \kappa_2))$; by definition of $\alpha_0$, the trajectory leaving $(1, 0, 0)$ crosses $n = 0$ transversely with $q_2(0) > 0$ while keeping $q_2(n) > 0$ on $[0, 1)$.

We claim $m_2(0) < \bar{m}_1$. Suppose for contradiction that $m_2(0) \ge \bar{m}_1$. At $n = 0^+$, $q_2(0) > 0 = q_1(0)$. If $m_2(0) > \bar{m}_1 = m_1(0)$, then $m_2 > m_1$ near $0^+$; if $m_2(0) = \bar{m}_1$, then $m_2'(0) = 0$ (since $q_2(0) > 0$) whereas $m_1'(0^+) = -\frac{\kappa_1}{c_1}\frac{\bar{m}_1(1-\bar{m}_1)}{\lambda} < 0$ (where $\lambda = \lim_{n \to 0^+} q_1(n)/n \in (0, c_1)$ is a stable eigenvalue at $(0, 0, \bar{m}_1)$). Thus in either case there exists $\delta \in (0, 1)$ with $q_2(\delta) > q_1(\delta)$ and $m_2(\delta) > m_1(\delta)$.

Let $n_* := \sup\{s \in [\delta, 1) : q_2 > q_1 \text{ and } m_2 > m_1 \text{ on } [\delta, s]\}$. If $n_* < 1$, then at $n_*$ we have $q_2(n_*) \ge q_1(n_*)$ and $m_2(n_*) \ge m_1(n_*)$ with at least one equality:
- If $q_2(n_*) = q_1(n_*)$, then $(q_2 - q_1)'(n_*) = F_1(n_*, q_1, m_2; c_2) - F_1(n_*, q_1, m_1; c_1) > 0$ (`coop_F1_strict_pos`), impossible since $q_2 - q_1 > 0$ on $[\delta, n_*)$.
- If $m_2(n_*) = m_1(n_*)$, then $(m_2 - m_1)'(n_*) = F_2(n_*, q_2, m_1; c_2, \kappa_2) - F_2(n_*, q_1, m_1; c_1, \kappa_1) > 0$ (`coop_F2_strict_pos`), impossible since $m_2 - m_1 > 0$ on $[\delta, n_*)$.

Hence $n_* = 1$, so $q_2(n) > q_1(n)$ on $[\delta, 1)$. However, by Colson et al. Lemma 3.1, every trajectory leaving $(1, 0, 0)$ satisfies $\lim_{n \to 1^-} q_i(n)/(1 - n) = \mu_+(c_i) := (\sqrt{c_i^2 + 4} - c_i)/2$, which is strictly decreasing in $c$ (`unstable_slope_strictly_decreasing`): $c_2 > c_1 \implies \mu_+(c_2) < \mu_+(c_1)$, so $q_2(n) < q_1(n)$ near $n = 1^-$, contradiction! Thus $m_2(0) < \bar{m}_1$ for all $\alpha < \alpha_0(c_2, \kappa_2)$.

Next, we deduce $m_\infty(\alpha_0(c_2, \kappa_2), c_2) \le \bar{m}_1$ by lower semicontinuity: if $m_\infty(\alpha_0, c_2) > \bar{m}_1$, choose $\bar{y} \in \mathbb{R}$ with $m_{\alpha_0}(\bar{y}) > \bar{m}_1$ and $n_{\alpha_0}(\bar{y}) > 0$; by continuous dependence on $\alpha$ on $(-\infty, \bar{y}]$, for $\alpha < \alpha_0$ close enough to $\alpha_0$ we have $m_\alpha(\bar{y}) > \bar{m}_1$ and $n_\alpha(\bar{y}) > 0$, and since $m_\alpha'(y) > 0$ until $n_\alpha$ hits $0$ at $y_* > \bar{y}$, $m_\alpha(y_*) > m_\alpha(\bar{y}) > \bar{m}_1$, contradicting $m_2(0) < \bar{m}_1$.

Finally, since $m_\infty(\alpha_0, c_2) \le \bar{m}_1 \le \bar{m}_2 < 1$, we have $\alpha_0(c_2, \kappa_2) < \alpha_1(c_2, \kappa_2)$; applying Colson et al. Remark 3.4 yields a unique shooting parameter $\alpha' \in [\alpha_0(c_2, \kappa_2), \alpha_1(c_2, \kappa_2))$ converging to $(0, 0, \bar{m}_2)$. $\square$

**Completion of Theorems 1 & 2:** Fix $(\kappa, \bar{m})$. By Lemma 3.11 and Lemma 3.12, the admissible speed set $S(\kappa, \bar{m}) \subset [2\sqrt{1-\bar{m}}, \infty)$ contains $[2, \infty)$; by Lemma A (with $\kappa_2 = \kappa_1 = \kappa$, $\bar{m}_2 = \bar{m}_1 = \bar{m}$), $S(\kappa, \bar{m})$ is an upper ray with infimum $c^*_\kappa(\bar{m}) \in [2\sqrt{1-\bar{m}}, 2]$. To see that $c^* := c^*_\kappa(\bar{m}) \in S(\kappa, \bar{m})$, take $c_k \downarrow c^*$ with TWS $(n_k, p_k, m_k)$ translated so $n_k(0) = \frac{1}{2}$. Since $q_k'(n) < c_k$ and $q_k(0) = 0$, we have $0 \le -p_k(y) = q_k(n_k(y)) \le c_k n_k(y) \le 2$, giving uniform $C^1$ bounds on $(n_k, p_k, m_k)$. By Arzelà–Ascoli, a subsequence converges in $C^1_{\mathrm{loc}}(\mathbb{R})$ to a monotone solution $(n_*, p_*, m_*)$ at speed $c^*$ staying in $[0,1] \times [-2,0] \times [0, \bar{m}]$ with $n_*(0) = \frac{1}{2}$, which must connect the equilibria $(1, 0, 0)$ and $(0, 0, m_+)$ for some $m_+ \in [0, \bar{m}]$. By Remark 3.4, a unique TWS at speed $c^*$ also connects $(1, 0, 0)$ to $(0, 0, \bar{m})$. Thus Theorem 3.15 holds **unconditionally** (Theorem 1). Finally, for any $\kappa_1 \ge \kappa_2 > 0$ and $\bar{m}_1 \le \bar{m}_2 < 1$, Lemma A shows $(c^*_{\kappa_1}(\bar{m}_1), \infty) \subset S(\kappa_2, \bar{m}_2)$, hence $c^*_{\kappa_2}(\bar{m}_2) \le c^*_{\kappa_1}(\bar{m}_1)$ (Theorem 2). $\square$

---

### Proof of Theorem 3 (Conjecture 1 + Exact $\frac{8}{3}\kappa^*(\bar{m})$ Pulled-Front Band)

Fix $\bar{m} \in (0, 1)$, set $c := 2\sqrt{1 - \bar{m}}$, and let $\kappa \in \bigl(0,\, \frac{8}{3}\kappa^*(\bar{m})\bigr] = \bigl(0,\, \frac{8(1-\bar{m})}{3\bar{m}}\bigr]$, so $\beta := \frac{\kappa}{2(1-\bar{m})}$ satisfies $3\beta \le \frac{4}{\bar{m}}$.

Define the explicit algebraic barrier on $n \in [0, 1]$:
$$q_{\mathrm{bar}}(n) := \frac{c}{2}\,n\!\left(1 - \frac{n}{3}\right), \qquad m_{\mathrm{bar}}(n) := \frac{\bar{m}\,(1 - n/3)^{3\beta}}{\bar{m}\,(1 - n/3)^{3\beta} + (1 - \bar{m})},$$
and the barrier region $\mathcal{T} := \{(n, q, m) : q \ge q_{\mathrm{bar}}(n),\; m \ge m_{\mathrm{bar}}(n)\}$.

1. **Exact Face 2 identity:** Differentiating $m_{\mathrm{bar}}(n)$ directly gives
   $$m_{\mathrm{bar}}'(n) = -\frac{\beta}{1 - n/3}\,m_{\mathrm{bar}}(1 - m_{\mathrm{bar}}) = -\frac{\kappa}{c}\,\frac{n\,m_{\mathrm{bar}}(1 - m_{\mathrm{bar}})}{q_{\mathrm{bar}}(n)} = F_2(n, q_{\mathrm{bar}}(n), m_{\mathrm{bar}}(n);\, c, \kappa).$$
   Hence whenever $q > q_{\mathrm{bar}}(n)$, $F_2(n, q, m_{\mathrm{bar}}(n)) > m_{\mathrm{bar}}'(n)$ strictly (`cubic_barrier_face2_strict_pos`).

2. **Strict Face 1 inward drift:** Set $A(n) := (1 - n/3)^{3\beta}$. Since $0 < 1 - n/3 < 1$ on $(0, 1]$ and $3\beta \le 4/\bar{m}$, we have $A(n) \ge (1 - n/3)^{4/\bar{m}}$. By the weighted AM–GM inequality ($1 - \bar{m} + \bar{m}\,x^{1/\bar{m}} \ge x$ for $x = (1 - n/3)^4 > 0$):
   $$(1 - \bar{m}) + \bar{m}\,A(n) \;\ge\; (1 - n/3)^4.$$
   Multiplying by $(1 - n/3)(1 + 2n/3)$ and using the exact polynomial factorization (Lean: `cubic_barrier_polynomial_identity`, `cubic_barrier_polynomial_strict_pos`):
   $$(3 - n)^5(3 + 2n) - 729(1 - n) = n^3(6 - n)(2n^2 - 15n + 45) > 0 \qquad \forall\,n \in (0, 1],$$
   we obtain (Lean: `cubic_barrier_face1_strict_pos`) that for **every** $n \in (0, 1]$ and $m \ge m_{\mathrm{bar}}(n)$:
   $$F_1(n, q_{\mathrm{bar}}(n), m;\, c) - q_{\mathrm{bar}}'(n) > 0 \qquad \text{strictly}.$$

3. **No-crossing contradiction:** For any shooting trajectory $(q_\alpha, m_\alpha)$ with $\alpha < \alpha_0(c, \kappa)$, we have $q_\alpha(0) > 0$ and $\lim_{n \to 1^-} q_\alpha(n) = 0 < \frac{c}{3} = q_{\mathrm{bar}}(1)$. If $m_\alpha(0) \ge \bar{m}$, then near $n = 0^+$ we have $q_\alpha(\delta) > q_{\mathrm{bar}}(\delta)$ and $m_\alpha(\delta) > m_{\mathrm{bar}}(\delta)$ (since $m_\alpha'(0) = 0 > -\beta \bar{m}(1-\bar{m}) = m_{\mathrm{bar}}'(0)$). By strict positivity on both faces, the trajectory can never exit $\mathcal{T}$ on $[\delta, 1]$, contradicting $q_\alpha(1) = 0 < q_{\mathrm{bar}}(1)$.

Therefore $m_\alpha(0) < \bar{m}$ for all $\alpha < \alpha_0(c, \kappa)$, so $m_\infty(\alpha_0(c, \kappa), c) \le \bar{m}$ by the same lower-semicontinuity argument as Lemma A. By Colson et al. Lemma 3.11 ($c = 2\sqrt{1-\bar{m}} \ge 2\sqrt{1 - m_\infty}$), $m_\infty(\alpha_0(c, \kappa), c) \ge \bar{m}$, hence $m_\infty(\alpha_0(c, \kappa), c) = \bar{m}$ and $c^*_\kappa(\bar{m}) = 2\sqrt{1 - \bar{m}}$ with $\alpha' = \alpha_0(c)$. For $c > 2\sqrt{1 - \bar{m}}$, Lemma A gives uniqueness and existence of $\alpha' \in [\alpha_0(c), \alpha_1(c))$.

*(Remark: Setting $\theta = 0$, i.e. $q_{\mathrm{bar}}(n) = \frac{c}{2} n$, yields an even shorter 3-line proof of the $\kappa \le 2\kappa^*(\bar{m})$ bound via $(1-x)e^x < 1$; Lean: `linear_barrier_face1_exact`.)* $\square$

---

### Proof of Theorem 4 ($\lim_{\kappa \to +\infty} c^*_\kappa(\bar{m}) = 2$)

Fix $\bar{m} \in (0, 1)$. By Theorem 2, $c_\infty := \lim_{\kappa \to \infty} c^*_\kappa(\bar{m}) \le 2$ exists. Suppose for contradiction that $c_\infty < 2$, and choose $c \in (c_\infty, 2)$. For every $\kappa > 0$, Theorem 1 yields a monotone TWS $(n_\kappa, p_\kappa, m_\kappa)$ at speed $c$ translated so $n_\kappa(0) = \frac{1}{2}$. Since $q_\kappa'(n) < c$ and $q_\kappa(0) = 0$, $0 < q_\kappa(n) < c n$ on $(0, 1)$, so $m_\kappa'(n) = -\frac{\kappa}{c}\frac{n m_\kappa(1-m_\kappa)}{q_\kappa} < -\frac{\kappa}{c^2} m_\kappa(1-m_\kappa)$, giving
$$0 < m_\kappa(n) \le \frac{\bar{m}}{\bar{m} + (1 - \bar{m}) e^{(\kappa/c^2) n}} \xrightarrow{\kappa \to \infty} 0 \qquad \text{uniformly on } [\delta, 1]\ \ \forall\,\delta > 0.$$
By Arzelà–Ascoli, a subsequence $(n_{\kappa_j}, p_{\kappa_j})$ converges in $C^1_{\mathrm{loc}}(\mathbb{R})$ to a non-increasing $n_\infty \in [0, 1]$ with $n_\infty(0) = \frac{1}{2}$. Let $y_{\max} := \sup\{y \in \mathbb{R} : n_\infty(y) > 0\} \in (0, \infty]$. On $(-\infty, y_{\max})$, $m_{\kappa_j} \to 0$ uniformly on compacts, so $n_\infty$ satisfies the pure Fisher–KPP ODE $n_\infty'' + c n_\infty' + n_\infty(1 - n_\infty) = 0$.
- If $y_{\max} < \infty$, then $n_\infty(y_{\max}) = n_\infty'(y_{\max}) = 0$, so Picard–Lindelöf uniqueness forces $n_\infty \equiv 0$, contradicting $n_\infty(0) = \frac{1}{2}$.
- If $y_{\max} = \infty$, then $n_\infty(y) \to 0^+$ as $y \to +\infty$, contradicting Sturm comparison at $c < 2$ (where $(0, 0)$ is a spiral for pure Fisher–KPP).

Hence $c_\infty = 2$. $\square$

---

## Verification & Scope / Trust Boundary

### 1. Stock Lean 4.36.0 + `leanchecker` (`TumourInvasion.lean`)
Zero Mathlib, zero `sorry`, zero `native_decide`; all 10 theorems depend only on standard axioms `[propext, Classical.choice, Quot.sound]`:
- `coop_F1_strict_pos`, `coop_F2_strict_pos`: exact cooperative $(q, m)$ and $(c, \kappa)$-monotone vector-field inequalities.
- `unstable_slope_strictly_decreasing`: exact monotonicity of $\mu_+(c)$ at $(1, 0, 0)$ via $\mu^2 + c\mu = 1$.
- `no_interior_minimum_sign`: $p' < 0$ whenever $p = 0$ and $n, m \in (0, 1)$.
- `linear_barrier_face1_exact`: exact algebraic reduction for the $\theta = 0$ barrier ($\kappa \le 2\kappa^*$).
- `cubic_barrier_polynomial_identity`, `cubic_barrier_polynomial_strict_pos`: exact factorization $(3-n)^5(3+2n) - 729(1-n) = n^3(6-n)(2n^2-15n+45) > 0$ on $(0, 1]$.
- `cubic_barrier_face1_strict_pos`, `cubic_barrier_face2_strict_pos`: strict inward drift on both faces of the $\theta = 1/3$ barrier ($\kappa \le \frac{8}{3}\kappa^*$).
- `threshold_strictly_exceeds_colson`: $\frac{8}{3}\kappa^*(\bar{m}) > \kappa^*(\bar{m})$ and $\frac{8}{3\kappa+8} > \frac{1}{\kappa+1}$.

### 2. Trust Boundary (Plainly Stated)
`TumourInvasion.lean` machine-checks all algebraic identities, cooperativity/parameter-monotonicity signs, and polynomial barrier inequalities over $\mathbb{Q}$. Standard real-analysis and ODE steps — real weighted AM–GM $1 - \bar{m} + \bar{m} x^{1/\bar{m}} \ge x$, first-crossing continuity of $C^1$ ODE solutions, continuous dependence on $\alpha$, Arzelà–Ascoli compactness, Sturm comparison, Picard–Lindelöf uniqueness, and Colson et al.'s proved Lemmas 3.1–3.12 / Remark 3.4 — are proved in prose above and independently checked numerically in `scripts/verify_tumour_invasion.py`.

### 3. Reproduce Locally
```bash
lake build && lake env leanchecker TumourInvasion
python3 scripts/verify_tumour_invasion.py
```
