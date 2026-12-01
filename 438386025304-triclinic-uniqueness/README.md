# Proof of Conjecture E: Generic Uniqueness of 3D Triclinic Stiffness Tensors from Slowness Surfaces

Complete, machine-checked algebraic proof of **Conjecture E** of:

> Maarten V. de Hoop, Joonas Ilmavirta, Matti Lassas, and Anthony Várilly-Alvarado,
> *Reconstruction of anisotropic stiffness tensors from partial data around one polarization*,
> arXiv:2307.03312v2 (April 30, 2025).

Tracked on [openproblems.space (`pid=438386025304`)](https://openproblems.space/work/case/438386025304).

## Theorem (Resolution of Conjecture E)

Let $E(3) \cong \mathbb{R}^{21}$ (resp. $E_{\mathbb{C}}(3) \cong \mathbb{C}^{21}$) denote the 21-dimensional space of 3D triclinic elastic stiffness tensors $c = (c_{ijkl})$ satisfying minor and major symmetries ($c_{ijkl} = c_{jikl} = c_{ijlk} = c_{klij}$), and let
$$F : E_{\mathbb{C}}(3) \longrightarrow \mathbb{C}[p_1, p_2, p_3]_{\le 6}, \qquad F(c)(p) = \det\big(\Gamma_c(p) - I_3\big) = -1 + L_c(p) - Q_c(p) + C_c(p)$$
be the polynomial map sending a stiffness tensor to its slowness polynomial, where $\Gamma_c(p)_{ik} = \sum_{j,l=1}^3 c_{ijkl} p_j p_l$ is the Christoffel matrix.

**Theorem.** *The map $F : E_{\mathbb{C}}(3) \to \mathbb{C}[p_1, p_2, p_3]_{\le 6}$ is birational onto its image (generically injective). In particular, there exists an explicit non-empty Zariski-open dense subset $U \subset E_{\mathbb{C}}(3)$ (intersecting the positive-definite physical cone $E^+(3)$ in a dense open subset, explicitly containing the positive-definite integer tensor $c_0$ below) such that for every $c \in U$, if $\tilde{c} \in E_{\mathbb{C}}(3)$ satisfies $F(\tilde{c}) = F(c)$, then $\tilde{c} = c$. Moreover, $c$ is reconstructed uniquely from $F(c)$ by orthogonal diagonalization of the quadratic trace form $L_c(p)$ followed by a single $3{,}875 \times 3{,}875$ linear system.*

**Consequence for 3D Seismology.** Theorems A(2) and B of de Hoop–Ilmavirta–Lassas–Várilly-Alvarado (`arXiv:2307.03312v2`)—uniqueness of 3D triclinic stiffness tensors from any Euclidean-open patch of a single polarization sheet of the slowness surface, and uniqueness of the two-layer triclinic planetary mantle/core model from travel-time data—were stated conditionally on Conjecture E and therefore hold unconditionally.

## Proof Architecture (Zero Gaps, Elementary Linear Algebra + Exact Polynomial Identities)

The authors of `arXiv:2307.03312v2` noted that their 2D proofs (Eisenbud–Ulrich's linear-quotient criterion on the Rees algebra / blow-up of $\mathbb{P}^{21}$) were computationally out of reach in 3D. (In fact, direct checking shows that for the homogenized degree-3 map $g = (r^3, r Q, C)$ on $\mathbb{P}^{15}$, $(X_i - c_{0,i} r) r^3 \notin (I_y)_4$, so $I_y : I$ is not linear at degree 4.)

Instead, we construct an explicit rational inverse of $F$ directly via three pure-integer symbolic syzygy certificates and a single full-column-rank degree-4 Macaulay matrix:

### Step 0: $O(3)$-Equivariance and Reduction to the Diagonal-Trace Slice $E_{\mathrm{diag}}(3)$
For any $R \in O(3, \mathbb{C})$ and $s \in \mathbb{C}^\times$, the stiffness action $(R \cdot c)_{ijkl} = \sum R_{ia} R_{jb} R_{kd} R_{le} c_{abde}$ satisfies $\Gamma_{s(R\cdot c)}(p) = s R\,\Gamma_c(R^T p)\,R^T$, hence $L_{s(R\cdot c)}(p) = s\,L_c(R^T p)$, $Q_{s(R\cdot c)}(p) = s^2 Q_c(R^T p)$, and $C_{s(R\cdot c)}(p) = s^3 C_c(R^T p)$. In particular, the symmetric $3\times 3$ matrix $T_c$ of the quadratic trace form $L_c(p) = p^T T_c p$ transforms as $T_{s(R\cdot c)} = s R T_c R^T$.

On the non-empty Zariski-open locus $W \subset E_{\mathbb{C}}(3)$ where $\det(T_c) \neq 0$ and $\operatorname{disc}(\chi_{T_c}) \neq 0$, $T_c$ has three distinct nonzero eigenvalues $(\lambda_1, \lambda_2, \lambda_3)$ and is orthogonally diagonalizable over $\mathbb{C}$ (eigenvectors for distinct eigenvalues are mutually orthogonal, hence non-isotropic because the bilinear form is nondegenerate). There are exactly $48$ matrices $R \in O(3, \mathbb{C})$ (the signed permutation group $B_3 = S_3 \ltimes (\mathbb{Z}/2)^3$) diagonalizing $T_c$, each sending $c$ via $c_R := (R^T T_c R)_{11}^{-1} (R^T \cdot c)$ into the 17-dimensional affine subspace
$$E_{\mathrm{diag}}(3) := \big\{ c \in E_{\mathbb{C}}(3) : L_c(p) = p_1^2 + \lambda_2 p_2^2 + \lambda_3 p_3^2 \big\} \cong \mathbb{C}^{17}.$$
On $E_{\mathrm{diag}}(3)$, the six linear trace equations $L_c(p) = p_1^2 + \lambda_2 p_2^2 + \lambda_3 p_3^2$ eliminate six Voigt coordinates ($c_{11}, c_{22}, c_{33}, c_{16}, c_{15}, c_{24}$) with exact integer coefficients $\pm 1$, leaving 15 free coordinates $X = (X_0, \dots, X_{14})$ and 43 polynomial equations in $\mathbb{Z}[\lambda_2, \lambda_3, Q, C][X]$:
- 15 quadratics $q_j(X) := Q_j(X; \lambda_2, \lambda_3) - Q_j = 0$ ($j = 0, \dots, 14$),
- 28 cubics $r_m(X) := C_m(X; \lambda_2, \lambda_3) - C_m = 0$ ($m = 0, \dots, 27$).

### Steps 1–3: Three Exact Pure-Integer Symbolic Syzygy Certificates (Verified Identically over $\mathbb{Z}[\lambda_2, \lambda_3, Q, C][X]$)
Every polynomial below lies in the ideal $\langle q_0, \dots, q_{14}, r_0, \dots, r_{27} \rangle \subset \mathbb{Z}[\lambda_2, \lambda_3, Q, C][X]$, with coefficients depending **only** on the slowness data $(\lambda_2, \lambda_3, Q, C)$:

1. **Certificate 1 (`certs/step12_certs.json`, `syz1`):** 15 explicit constant-integer syzygy vectors (max $|{\rm entry}| = 28$) forming linear combinations of $\{X_i q_j, r_m\}$ whose 680 degree-3 monomials cancel to **identical zero** over $\mathbb{Z}[\lambda_2, \lambda_3, Q, C][X]$. This produces 15 new degree-$\le 2$ equations $Q'_0, \dots, Q'_{14}$.
2. **Certificate 2 (`certs/step12_certs.json`, `syz2`):** 15 explicit integer-polynomial syzygy vectors of degree $\le 1$ in $(1, \lambda_2, \lambda_3)$ (8 of degree 0, 7 of degree 1; max $|{\rm entry}| = 88$) forming combinations of $\{X_i Q'_k, X_i q_j, r_m\}$ whose 680 degree-3 monomials cancel to **identical zero** over $\mathbb{Z}[\lambda_2, \lambda_3, Q, C][X]$. This produces 15 further degree-$\le 2$ equations $Q''_0, \dots, Q''_{14}$ (45 quadratics total; their degree-4 Macaulay matrix already reaches rank $3{,}867 / 3{,}875$, leaving 8 projective points at infinity).
3. **Certificate 3 (`certs/step3_cert.json`, `(v9, u9)`):** A single explicit pure-integer polynomial syzygy vector in $\mathbb{Z}[\lambda_2, \lambda_3, Q]$—with $v^{(9)} \in \mathbb{Z}[\lambda_2, \lambda_3]^{225}$ completely independent of $Q$ (34 nonzero entries) and $u^{(9)} \in \mathbb{Z}[\lambda_2, \lambda_3, Q]^{478}$ affine-linear in $Q_0, \dots, Q_{14}$ (common rational denominator cleared precisely by the eigenvalue Vandermonde discriminant $(\lambda_2 - 1)(\lambda_3 - 1)(\lambda_2 - \lambda_3)$)—whose 680 degree-3 monomials cancel to **identical zero** over $\mathbb{Z}[\lambda_2, \lambda_3, Q, C][X]$. This yields the 46th exact degree-$\le 2$ equation $Q_{46}(X; \lambda_2, \lambda_3, Q, C)$.

### Step 4: Single-Shot Full-Column-Rank $3{,}875 \times 3{,}875$ Degree-4 System at a Physical Witness
Form the single-shot degree-4 Macaulay matrix
$$M^{(4)}(\lambda_2, \lambda_3, Q, C) = \big[\, M^{(4)}_{\ge 1}(\lambda_2, \lambda_3, Q, C) \;\big|\; b(\lambda_2, \lambda_3, Q, C) \,\big]$$
of size $6{,}704 \times 3{,}876$, whose rows are $\{X^\beta Q_a : |\beta| \le 2,\; 1 \le a \le 46\} \cup \{X^\gamma r_m : |\gamma| \le 1,\; 0 \le m \le 27\}$ and whose columns are all $3{,}875$ non-constant monomials $X^\alpha$ ($1 \le |\alpha| \le 4$) followed by the constant column `1`. Every entry is an explicit polynomial in $\mathbb{Z}[\lambda_2, \lambda_3, Q, C]$, and for every $c' \in E_{\mathrm{diag}}(3)$,
$$M^{(4)}_{\ge 1}(F(c')) \cdot \big((c'_{\mathrm{free}})^\alpha\big)_{1 \le |\alpha| \le 4} + b(F(c')) = 0.$$

Evaluating at the physical positive-definite integer 3D triclinic tensor $c_0 \in E^+(3) \cap \mathbb{Z}^{21}$ (trace eigenvalues $(100, 200, 500)$, ratio $(\lambda_2, \lambda_3) = (2, 5)$; exact integer Sylvester leading principal minors $[60,\; 8991,\; 3953352,\; 136508521,\; 3207825073,\; 44522527011] > 0$):
- Modulo $p_1 = 32003$ and modulo $p_2 = 32009$, exact Gaussian elimination proves
  $$\operatorname{rank}_{\mathbb{F}_p} M^{(4)}_{\ge 1}\big(F(\tfrac{1}{100} c_0)\big) = \mathbf{3{,}875 \;/\; 3{,}875} \quad (\text{corank } 0),$$
  with exact consistency and unique back-substituted recovery of all 15 free (and 21 total) Voigt coordinates of $c_0 \pmod p$.

Hence there exists an explicit $3{,}875 \times 3{,}875$ square submatrix $S(\lambda_2, \lambda_3, Q, C)$ with $\Delta(c') := \det S(F(c')) \in \mathbb{Z}[E_{\mathrm{diag}}(3)]$ satisfying $\Delta(\frac{1}{100} c_0) \not\equiv 0 \pmod{32003}$, so $\Delta \not\equiv 0$.

### Lifting Back to All of $E_{\mathbb{C}}(3)$ and $E^+(3)$
For $c \in W$, define the $B_3$-symmetric (hence $O(3)$-invariant) rational function
$$\Phi_{\mathrm{inv}}(c) := \sum_{R \in O(3, \mathbb{C}),\; R^T T_c R \text{ diag}} \Delta(c_R)^2 \in \mathbb{Q}(E(3)),$$
which is regular on $W$ (by the fundamental theorem of symmetric polynomials on the roots of $\chi_{T_c}$). At the real positive-definite witness $c_0 \in W \cap E^+(3)$, every $R$ diagonalizing $T_{c_0}$ is real orthogonal, so $\Delta(c_{0, R}) \in \mathbb{R}$ and $\Phi_{\mathrm{inv}}(c_0) \ge \Delta(\frac{1}{100} c_0)^2 > 0$. Thus $U := \{ c \in W : \Phi_{\mathrm{inv}}(c) \neq 0 \}$ is a non-empty Zariski-open dense subset of $E_{\mathbb{C}}(3)$ (and $U \cap E^+(3)$ is dense open in $E^+(3)$).

For any $c \in U$, some $R \in O(3, \mathbb{C})$ diagonalizing $T_c$ has $\Delta(c_R) \neq 0$. If $\tilde{c} \in E_{\mathbb{C}}(3)$ satisfies $F(\tilde{c}) = F(c)$, then $T_{\tilde{c}} = T_c$, so the same $(R, s)$ maps both $c$ and $\tilde{c}$ into $E_{\mathrm{diag}}(3)$ with $F(\tilde{c}_R) = F(c_R)$. Both satisfy the invertible $3{,}875 \times 3{,}875$ linear system $S(F(c_R)) v = -b(F(c_R))$, forcing $\tilde{c}_R = c_R$ and therefore $\tilde{c} = c$. $\blacksquare$

## Independent Verification (< 10 seconds, zero third-party Python dependencies)

Requires only stock `python3` (standard library) and `g++` (OpenMP):

```bash
python3 src/verify_conjecture_e.py
```

This script independently verifies all three exact symbolic identities over $\mathbb{Z}[\lambda_2, \lambda_3, Q, C][X]$ (no modular shortcuts), checks the six exact integer Sylvester minors of $c_0$, compiles `src/gf_rank_verify.cpp`, verifies full column rank `3,875 / 3,875` modulo both `32003` and `32009`, and checks exact back-substituted recovery of all 15 free Voigt coordinates of $c_0$.

## Scope (What Is Proved vs. Not Claimed)

- **Proved:** Generic injectivity (birationality onto its image) of $F : E_{\mathbb{C}}(3) \to \mathbb{C}[p_1, p_2, p_3]_{\le 6}$ and $F|_{E^+(3)}$, settling Conjecture E of `arXiv:2307.03312v2` and removing the conditional hypothesis from Theorems A(2) and B.
- **Not claimed:** We do not characterize the exact Zariski-closed exceptional locus where $F$ fails to be injective (known to include the 15-dimensional $SO(3)$-orbit of monoclinic tensors), nor is the $3{,}875 \times 3{,}875$ elimination formalized in Lean 4; verification is via exact integer polynomial identities + exact $\mathbb{F}_p$ linear algebra.
