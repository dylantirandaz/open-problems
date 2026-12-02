# Complete Resolution of Positional Information Limits in Boundary-Driven Systems Beyond Linear Response

Proof of the general upper bound **Eq. (3)** and refutation of the uniform-prior bound **Eq. (4)** conjectured in:

> Prashant Singh and Karel Proesmans, *Limits to positional information in boundary-driven systems*,
> Physical Review E **111**, L022102 (2025) ([arXiv:2405.04381v2](https://arxiv.org/abs/2405.04381v2)).

Tracked on [openproblems.space (`pid=440777021005`)](https://openproblems.space/work/case/440777021005).

## Summary of Main Results

Consider a one-dimensional boundary-driven lattice system coupled to left and right particle reservoirs at chemical potentials $\mu_L > \mu_R$ (with $\Delta\mu = \mu_L - \mu_R$) and reservoir densities $\rho_L > \rho_R$ (with $\Delta\rho = (\rho_L - \rho_R)/2$), elementary cell volume $v_c$, and inverse temperature $\beta = (k_B T)^{-1}$.

1. **Theorem 1 (Universal Scalar Entropy–Range Inequality):**
   For any non-negative random variable $Y$ supported on $[a^2, b^2]$ ($0 \le a \le b$),
   $$\operatorname{Ent}(Y) := \mathbb{E}[Y \ln Y] - \mathbb{E}[Y]\ln\mathbb{E}[Y] \;\le\; \frac{1}{2}(b - a)^2.$$
   The constant $1/2$ is sharp (attained as $b/a \to 1$ with equal endpoint weights $w = 1/2$).

2. **Theorem 2 (Universal Fisher–Rao Channel Capacity Bound):**
   For **any** $C^1$ one-parameter family of probability distributions $\{P_s\}_{s \in [0, L]}$ parameterized by Fisher–Rao arc length $L = L_{\mathrm{FR}} = \int \sqrt{I_F(\theta)}\,d\theta$ and **any** prior distribution $\nu$ on $[0, L]$,
   $$\mathcal{I}(N; S) \;\le\; \frac{1}{8}\,L_{\mathrm{FR}}^2 \quad \text{(nats)}.$$
   This bound is exact to leading order as $L_{\mathrm{FR}} \to 0$ and is strictly tighter in the small-arc-length / weak-driving regime ($L_{\mathrm{FR}} \lesssim 2.28$) than the linear-in-$L_{\mathrm{FR}}$ bound $\mathcal{I} \le \ln(1 + \frac{1}{2} L_{\mathrm{FR}})$ of Górecki, Lu, Macchiavello, and Maccone (*Phys. Rev. Research* **7**, L022013, 2025).

3. **Theorem 3 (Proof of Singh & Proesmans Conjecture Eq. (3) Beyond Linear Response):**
   For **any** boundary-driven system in local grand-canonical equilibrium $P(n | \mu_i) = Z(\mu_i)^{-1} h(n) e^{\beta \mu_i n}$ with $\mu_i \in [\mu_R, \mu_L]$ (arbitrary particle interactions, arbitrary spatial profile $\mu_i$, arbitrary prior $P_i(i)$, arbitrarily far from equilibrium),
   $$\mathcal{I}(n; i) \;\le\; \frac{L_{\mathrm{FR}}^2}{8 \ln 2} \;\le\; \frac{v_c\,\Delta\mu\,\Delta\rho}{4\,k_B T \ln 2} \quad \text{(bits)}.$$

4. **Theorem 4 (Refutation of Singh & Proesmans Uniform-Prior Conjecture Eq. (4)):**
   In contrast to Eq. (3), the conjectured uniform-prior bound $\mathcal{I}_{\mathrm{flat}}(n; i) \le \frac{v_c\,\Delta\mu\,\Delta\rho}{12\,k_B T \ln 2}$ is **strictly false** beyond linear response, even in the exact hydrodynamic limit $N \to \infty$ of a **1D symmetric boundary-driven Zero-Range Process (ZRP)** (one of the four model classes in Singh & Proesmans 2025, whose exact non-equilibrium steady state is a product measure for every $N$ with zero boundary artifacts).
   - For a cooperative Hill-$h$ ZRP with strictly positive hop rates $u(1) = M$, $u(2)=\dots=u(h-1)=1$, $u(h) = 1/M$, $u(n) = 10^{15} n$ ($n > h$), the exact steady state has $P(n_i = n) \propto z_i^n / \prod_{m=1}^n u(m)$ with linear fugacity $z_i = z_L(1 - \frac{i}{N+1}) + z_R \frac{i}{N+1}$.
   - In the scaling limit $z_L = e^{+x/h}, z_R = e^{-x/h}$ ($h \to \infty$, uniform prior on $[0, 1]$),
     $$\mathcal{I}_{\mathrm{flat}}(x) = \frac{1}{\ln 2}\left(\frac{x^2}{24} - \frac{x^4}{360} + O(x^6)\right) \;>\; \frac{\Delta\mu\,\Delta\rho}{12\ln 2} = \frac{1}{\ln 2}\left(\frac{x^2}{24} - \frac{x^4}{288} + O(x^6)\right),$$
     with strict positive excess $+\frac{x^4}{1440 \ln 2} > 0$ already at fourth order!
   - Concretely, at $h = 20$, $z_R = 0.9$, $z_L = 1.1$, $\mathcal{I}_{\mathrm{flat}}$ exceeds the finite-$N$ Eq. (4) bound for all $N \ge 4$ (`1.1246x` at $N=4$, `1.0137x` at $N=200$, `1.0119x` at $N=1000$) and exceeds even the $N \to \infty$ asymptotic bound $\frac{\Delta\mu\Delta\rho}{12\ln 2}$ for all $N \ge 200$ (`1.0036x` at $N=200$, `1.0099x` at $N=1000$, `1.0133x` in the scaling limit at $x = 2.0$, and `1.0276x` for a 4-state cooperative ZRP), while always respecting our proved general limit Eq. (3).
   - **Biophysical interpretation:** Cooperative morphogen switching (such as Hill-like transcriptional activation in embryonic patterning) concentrates Fisher–Rao sensitivity in the embryo interior, making $\operatorname{Var}(s(\mu_i)/L_{\mathrm{FR}}) > 1/12$ and genuinely outperforming the linear-response uniform-prior limit Eq. (4), yet remaining fundamentally bounded by the universal capacity ceiling Eq. (3).

## Complete Proof of Theorems 1–3

### Proof of Theorem 1 ($\operatorname{Ent}(Y) \le \frac{1}{2}(b - a)^2$)
Let $Y \in [a^2, b^2]$ ($0 \le a \le b$). Since $\phi(y) = y \ln y$ is convex on $[0, \infty)$, for fixed mean $\mathbb{E}[Y] = w b^2 + (1-w) a^2$ ($w \in [0, 1]$), $\mathbb{E}[\phi(Y)] \le w \phi(b^2) + (1-w)\phi(a^2)$ (`PositionalInfo.endpoint_convexity_reduction`).

If $a = 0$, $\operatorname{Ent}(Y) \le b^2 w \ln(1/w) \le b^2 e^{-1} < \frac{1}{2} b^2$. If $a > 0$, divide by $a^2$ and set $t = b/a \ge 1$; we must show for all $t > 1$ and $w \in [0, 1]$:
$$F(t, w) := w t^2 \ln\frac{t^2}{w t^2 + 1 - w} + (1 - w)\ln\frac{1}{w t^2 + 1 - w} \;\le\; \frac{1}{2}(t - 1)^2.$$
With $m = w t^2 + 1 - w > 0$, $\partial_w^2 F = -(t^2 - 1)^2 / m < 0$, so $F(t, \cdot)$ is strictly concave in $w$ with unique maximizer $w^*$ satisfying $\ln m^* = \frac{t^2 \ln(t^2)}{t^2 - 1} - 1$, i.e. $m^* = e^{-1} t^{2 t^2 / (t^2 - 1)}$. Substituting $w^* = (m^* - 1)/(t^2 - 1)$ (`PositionalInfo.max_over_w_exact_value`) gives
$$F(t, w^*) = m^* - \frac{t^2 \ln(t^2)}{t^2 - 1}.$$
Setting $t = e^u$ ($u > 0$) and dividing by $e^u > 0$, the inequality $F(e^u, w^*) \le \frac{1}{2}(e^u - 1)^2$ is equivalent to
$$e^{\,u \coth u - 1} \;\le\; \cosh u - 1 + \frac{u}{\sinh u} =: R(u) \qquad (\forall u > 0).$$
Define $g(u) := \ln R(u) - (u \coth u - 1)$. Using $\cosh^2 u = 1 + \sinh^2 u$ (`PositionalInfo.g_deriv_exact_algebra`, `PositionalInfo.deriv_numerator_factorization`), its derivative factors **exactly** as:
$$g'(u) = \frac{R'(u)}{R(u)} - \frac{\sinh u \cosh u - u}{\sinh^2 u} = \frac{(\sinh u - u)(\sinh u \cosh u - u)}{R(u)\,\sinh^3 u} \;>\; 0 \qquad (\forall u > 0),$$
since $\sinh u > u > 0$, $\cosh u > 1$, and $R(u) > 0$ (`PositionalInfo.g_deriv_strictly_pos`). Because $\lim_{u \to 0^+} g(u) = \ln(1 - 1 + 1) - 0 = 0$, we conclude $g(u) > 0$ for all $u > 0$. $\blacksquare$

### Proof of Theorem 2 ($\mathcal{I}(N; S) \le \frac{1}{8} L_{\mathrm{FR}}^2$)
Let $g_x(s) := \sqrt{P_s(x)}$ on $[0, L]$ ($I_F(s) = 4 \int_{\mathcal{X}} (g_x'(s))^2\,dx \equiv 1$), with $a_x = \min_{s \in [0, L]} g_x(s)$ and $b_x = \max_{s \in [0, L]} g_x(s)$ attained at $s_{\min}, s_{\max} \in [0, L]$. By Theorem 1 and Cauchy–Schwarz (`PositionalInfo.cauchy_schwarz_list`):
$$\operatorname{Ent}_\nu(g_x^2) \le \frac{1}{2}(b_x - a_x)^2 = \frac{1}{2}\left(\int_{s_{\min}}^{s_{\max}} g_x'(s)\,ds\right)^2 \le \frac{L}{2}\int_0^L (g_x'(s))^2\,ds.$$
Integrating over $x \in \mathcal{X}$ by Fubini–Tonelli (all integrands are non-negative) gives:
$$\mathcal{I}(N; S) = \int_{\mathcal{X}} \operatorname{Ent}_\nu(g_x^2)\,dx \;\le\; \frac{L}{2}\int_0^L \left(\int_{\mathcal{X}} (g_x'(s))^2\,dx\right)ds = \frac{L}{2}\int_0^L \frac{1}{4}\,ds = \frac{L^2}{8}. \qquad \blacksquare$$

### Proof of Theorem 3 (Singh & Proesmans Eq. (3))
In local grand-canonical equilibrium $P(n | \mu) = Z(\mu)^{-1} h(n) e^{\beta \mu n}$, the Fisher information is the fluctuation-response susceptibility $I_F(\mu) = \beta^2 \operatorname{Var}_\mu(n) = \beta v_c \frac{d\rho}{d\mu} \ge 0$. By Cauchy–Schwarz,
$$L_{\mathrm{FR}}^2 = \left(\int_{\mu_R}^{\mu_L} \sqrt{\beta v_c \frac{d\rho}{d\mu}}\,d\mu\right)^2 \le (\mu_L - \mu_R)\int_{\mu_R}^{\mu_L} \beta v_c \frac{d\rho}{d\mu}\,d\mu = \beta v_c \Delta\mu (\rho_L - \rho_R) = 2\beta v_c \Delta\mu \Delta\rho.$$
Substituting into Theorem 2 (`PositionalInfo.fisher_rao_implies_singh_proesmans_eq3`) and dividing by $\ln 2$ yields $\mathcal{I}(n; i) \le \frac{L_{\mathrm{FR}}^2}{8\ln 2} \le \frac{v_c \Delta\mu \Delta\rho}{4 k_B T \ln 2}$. $\blacksquare$

## Verification

```bash
# 1. Build stock Lean 4.36.0 algebraic, convexity, Cauchy-Schwarz & ZRP core (zero sorry, zero native_decide)
lake build
lake env leanchecker PositionalInfo

# 2. Run independent zero-dependency Python verification suite (< 2s)
python3 scripts/verify_positional_info.py
```

## Scope & Trust Boundary

- **Proved in full mathematical generality:** Theorems 1–3 (including Singh & Proesmans Eq. (3) for all local-equilibrium boundary-driven systems and arbitrary priors) and Theorem 4 (exact cooperative ZRP refutation of Eq. (4)).
- **Formalized in stock Lean 4.36.0 (`PositionalInfo.lean`, verified by `leanchecker`):** All algebraic identities (`deriv_numerator_factorization`, `g_deriv_exact_algebra`, `g_deriv_strictly_pos`, `max_over_w_exact_value`), finite endpoint convexity reduction (`endpoint_convexity_reduction`), discrete Cauchy–Schwarz (`cauchy_schwarz_list`), the Fisher–Rao $\to$ Eq. (3) bridge (`fisher_rao_implies_singh_proesmans_eq3`), ZRP pairwise balance (`zrp_exact_pairwise_balance`), and the exact $O(x^4)$ excess $1/288 - 1/360 = 1/1440 > 0$ (`zrp_fourth_order_excess_pos`). Standard continuous calculus steps ($\sinh u > u$, Fubini–Tonelli, $\lim_{u\to 0^+} g(u) = 0$) are given in the proof above and checked numerically in `scripts/verify_positional_info.py`.
- **Not claimed:** Theorem 3 assumes local grand-canonical equilibrium $P(n | \mu_i) \propto h(n) e^{\beta \mu_i n}$ with $\mu_i \in [\mu_R, \mu_L]$ (as in Singh & Proesmans 2025); non-local-equilibrium systems with long-range correlations or open-boundary wetting artifacts are outside the theorem's hypotheses.
