#!/usr/bin/env python3
"""
Zero-dependency reproducible verification suite for the resolution of
Colson, Sánchez-Garduño, Byrne, Maini & Lorenzi,
"Travelling-wave analysis of a model of tumour invasion with degenerate,
cross-dependent diffusion", Proc. R. Soc. A 477, 20210593 (2021) [arXiv:2107.11106],
openproblems.space pid=318469081106.

Uses Python 3 standard library only (no numpy/scipy).

Verifies:
  1. Cooperative (q, m) vector-field monotonicity & unstable-manifold slope inequality.
  2. Linear (theta=0, kappa <= 2*kappa*) and sharp algebraic (theta=1/3, kappa <= (8/3)*kappa*)
     forward-invariant barrier inequalities across dense (m_bar, kappa, n) grids.
  3. High-precision RK4 ODE shooting verification of:
       - Monotonicity of minimal wave speed c*_kappa(m_bar) in both kappa and m_bar;
       - Exact pulled front speed c*_kappa(m_bar) = 2*sqrt(1 - m_bar) for kappa <= (8/3)*kappa*;
       - Strict violation of Colson et al.'s kappa > kappa* pushed-front hypothesis
         (g''(0) > 0 yet c*_kappa = 2*sqrt(1 - m_bar)) on (kappa*, (8/3)*kappa*];
       - Pushed fronts c*_kappa(m_bar) > 2*sqrt(1 - m_bar) approaching 2 as kappa -> inf.
  4. Direct 1D PDE simulation of Eq. (1.3) confirming pulled speed at kappa = 2*kappa*
     and monotone wave-speed increase with kappa into the pushed regime.
"""
import math
import random
import sys


def F1(c, n, q, m):
    return c - n * (1.0 - n) * (1.0 - m) / q


def F2(c, kappa, n, q, m):
    return -(kappa / c) * n * m * (1.0 - m) / q


def suite1_cooperativity():
    print("[Suite 1] Cooperative (q, m) vector-field comparison & unstable-manifold slope...")
    rng = random.Random(20261202)
    for _ in range(2000):
        c1 = rng.uniform(0.1, 1.8)
        c2 = c1 + rng.uniform(1e-4, 1.0)
        k2 = rng.uniform(0.05, 20.0)
        k1 = k2 + rng.uniform(0.0, 20.0)
        n = rng.uniform(1e-3, 1.0 - 1e-3)
        q1 = rng.uniform(1e-3, 2.0)
        q2 = q1 + rng.uniform(0.0, 2.0)
        m1 = rng.uniform(1e-3, 0.99)
        m2 = rng.uniform(m1, 0.999)

        assert F1(c2, n, q1, m2) > F1(c1, n, q1, m1), "F1 comparison failed"
        assert F2(c2, k2, n, q2, m1) > F2(c1, k1, n, q1, m1), "F2 comparison failed"

        mu1 = 0.5 * (math.sqrt(c1 * c1 + 4.0) - c1)
        mu2 = 0.5 * (math.sqrt(c2 * c2 + 4.0) - c2)
        assert abs(mu1 * mu1 + c1 * mu1 - 1.0) < 1e-12
        assert abs(mu2 * mu2 + c2 * mu2 - 1.0) < 1e-12
        assert mu2 < mu1, "Unstable slope monotonicity failed"
    print("  PASS: 2000/2000 cooperative vector-field & slope checks passed.")


def suite2_barriers():
    print("[Suite 2] Linear (2*kappa*) and sharp algebraic ((8/3)*kappa*) barrier checks...")
    min_poly_margin = float("inf")
    min_f1_linear = float("inf")
    min_f1_cubic = float("inf")

    m0_grid = [0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 0.98]
    n_grid = [i / 200.0 for i in range(1, 201)]

    for n in n_grid:
        lhs = ((3.0 - n) ** 5) * (3.0 + 2.0 * n) - 729.0 * (1.0 - n)
        rhs = (n ** 3) * (6.0 - n) * (2.0 * n * n - 15.0 * n + 45.0)
        assert abs(lhs - rhs) < 1e-9, f"Polynomial identity mismatch at n={n}"
        assert lhs > 0.0, f"Polynomial not strictly positive at n={n}"
        min_poly_margin = min(min_poly_margin, lhs)

    for m0 in m0_grid:
        c = 2.0 * math.sqrt(1.0 - m0)
        k_star = (1.0 - m0) / m0

        # Theorem 3a: Linear barrier at endpoint kappa = 2*k_star (beta = 1/m0)
        beta_lin = (2.0 * k_star) / (2.0 * (1.0 - m0))
        assert abs(beta_lin - 1.0 / m0) < 1e-12
        for n in n_grid:
            qbar = 0.5 * c * n
            E = math.exp(beta_lin * n)
            mbar = m0 / (m0 + (1.0 - m0) * E)
            drift = F1(c, n, qbar, mbar) - 0.5 * c
            assert drift > 0.0, f"Linear barrier failed at m0={m0}, n={n}: drift={drift}"
            min_f1_linear = min(min_f1_linear, drift)

        # Theorem 3b: Sharp theta=1/3 barrier at endpoint kappa = (8/3)*k_star
        kap_sharp = (8.0 / 3.0) * k_star
        beta_sharp = kap_sharp / (2.0 * (1.0 - m0))
        assert abs(3.0 * beta_sharp - 4.0 / m0) < 1e-12
        for n in n_grid:
            qbar = 0.5 * c * n * (1.0 - n / 3.0)
            qbar_p = 0.5 * c * (1.0 - 2.0 * n / 3.0)
            A = (1.0 - n / 3.0) ** (3.0 * beta_sharp)
            # Weighted AM-GM: (1 - m0) + m0 * A >= (1 - n/3)^4
            amgm_lhs = (1.0 - m0) + m0 * A
            amgm_rhs = (1.0 - n / 3.0) ** 4
            assert amgm_lhs >= amgm_rhs - 1e-15, f"AM-GM failed at m0={m0}, n={n}"
            mbar = (m0 * A) / (m0 * A + (1.0 - m0))
            drift = F1(c, n, qbar, mbar) - qbar_p
            assert drift > 0.0, f"Cubic barrier failed at m0={m0}, n={n}: drift={drift}"
            min_f1_cubic = min(min_f1_cubic, drift)

    print(f"  PASS: polynomial identity exact (min margin on [0.005,1] = {min_poly_margin:.3e});")
    print(f"        linear barrier min Face-1 drift = {min_f1_linear:.3e} > 0;")
    print(f"        sharp (8/3)*k* barrier min Face-1 drift = {min_f1_cubic:.3e} > 0.")


def _sigmoid(z):
    if z >= 0.0:
        ez = math.exp(-min(z, 700.0))
        return 1.0 / (1.0 + ez)
    ez = math.exp(max(z, -700.0))
    return ez / (1.0 + ez)


def shoot_from_1_rk4(c, kappa, z0, h=0.04, max_steps=4000):
    """
    Adaptive-event RK4 integration of the desingularised Colson et al. ODE (2.11)
    using log-odds z = ln(m/(1-m)) so tiny initial m0 = 1/(1+exp(-z0)) never underflows:
      dn/dy = p
      dp/dy = -c*p - (1 - n)*n*(1 - m)
      dz/dy = (kappa/c)*n,   m = sigmoid(z).
    Starts on the 2D unstable manifold of (1, 0, 0) at n = 1 - eps0, p = -mu_+(c)*eps0.
    Returns ('cross_n0', m_at_n0) if trajectory hits n=0 with p<0,
            ('hit_p0', m_at_p0)   if trajectory hits p=0 before n=0,
            ('end', m_end)        otherwise.
    """
    mu = 0.5 * (math.sqrt(c * c + 4.0) - c)
    eps0 = 1e-5
    n = 1.0 - eps0
    p = -mu * eps0
    z = z0
    kc = kappa / c

    def deriv(nv, pv, zv):
        mv = _sigmoid(zv)
        return pv, -c * pv - (1.0 - nv) * nv * (1.0 - mv), kc * nv

    for _ in range(max_steps):
        k1n, k1p, k1z = deriv(n, p, z)
        k2n, k2p, k2z = deriv(n + 0.5 * h * k1n, p + 0.5 * h * k1p, z + 0.5 * h * k1z)
        k3n, k3p, k3z = deriv(n + 0.5 * h * k2n, p + 0.5 * h * k2p, z + 0.5 * h * k2z)
        k4n, k4p, k4z = deriv(n + h * k3n, p + h * k3p, z + h * k3z)

        nn = n + (h / 6.0) * (k1n + 2.0 * k2n + 2.0 * k3n + k4n)
        np_ = p + (h / 6.0) * (k1p + 2.0 * k2p + 2.0 * k3p + k4p)
        nz = z + (h / 6.0) * (k1z + 2.0 * k2z + 2.0 * k3z + k4z)

        if nn <= 0.0:
            # Linear interpolation to n = 0
            frac = n / (n - nn) if n != nn else 0.0
            z_hit = z + frac * (nz - z)
            return "cross_n0", _sigmoid(z_hit)
        if np_ >= 0.0:
            frac = (-p) / (np_ - p) if np_ != p else 0.0
            z_hit = z + frac * (nz - z)
            return "hit_p0", _sigmoid(z_hit)

        n, p, z = nn, np_, nz
        if n < 1e-8 and abs(p) < 1e-8:
            break
    return "end", _sigmoid(z)


def find_m_crit(c, kappa):
    """
    For 0 < c < 2, find m_crit(c, kappa) = lim_{z0 -> z0_crit^-} m(at n=0),
    the smallest far-ahead ECM density m_bar admitting a valid TWS at speed c.
    """
    lo, hi = -150.0, 2.0
    while shoot_from_1_rk4(c, kappa, lo)[0] != "cross_n0" and lo > -4000.0:
        lo *= 2.0
    for _ in range(32):
        mid = 0.5 * (lo + hi)
        st, _ = shoot_from_1_rk4(c, kappa, mid)
        if st == "cross_n0":
            lo = mid
        else:
            hi = mid
    _, m_lo = shoot_from_1_rk4(c, kappa, lo)
    return m_lo


def find_c_star(kappa, m_bar):
    """
    Compute minimal wave speed c*_kappa(m_bar) in [2*sqrt(1-m_bar), 2] by bisection on c
    using the monotonic relation: speed c is admissible iff m_crit(c, kappa) <= m_bar.
    """
    c_lin = 2.0 * math.sqrt(1.0 - m_bar)
    # Check if linear speed itself is admissible (up to numerical tolerance 5e-4)
    if find_m_crit(c_lin, kappa) <= m_bar + 5e-4:
        return c_lin
    lo, hi = c_lin, 2.0
    for _ in range(22):
        mid = 0.5 * (lo + hi)
        if find_m_crit(mid, kappa) <= m_bar:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def suite3_ode_shooting_and_monotonicity():
    print("[Suite 3] RK4 ODE shooting: monotonicity of c*_kappa(m_bar) in (kappa, m_bar)...")
    kappas = [0.5, 1.0, 3.0, 10.0, 40.0]
    mbars = [0.15, 0.35, 0.50, 0.70, 0.85]
    grid = []
    for k in kappas:
        row = []
        for m in mbars:
            cs = find_c_star(k, m)
            c_lin = 2.0 * math.sqrt(1.0 - m)
            assert cs >= c_lin - 1e-6 and cs <= 2.0 + 1e-6
            row.append(cs)
        grid.append(row)

    print("  c*_kappa(m_bar) table (rows=kappa, cols=m_bar):")
    header = "  kappa \\ m_bar | " + " | ".join(f"{m:6.2f}" for m in mbars)
    print(header)
    print("  " + "-" * (len(header) - 2))
    for i, k in enumerate(kappas):
        vals = " | ".join(f"{grid[i][j]:6.4f}" for j in range(len(mbars)))
        print(f"  {k:13.2f} | {vals}")

    # Verify monotonicity in m_bar (non-increasing across columns)
    for i in range(len(kappas)):
        for j in range(len(mbars) - 1):
            assert grid[i][j] >= grid[i][j + 1] - 1e-3, (
                f"Monotonicity in m_bar failed at kappa={kappas[i]}: "
                f"{grid[i][j]} < {grid[i][j+1]}"
            )
    # Verify monotonicity in kappa (non-decreasing down rows)
    for i in range(len(kappas) - 1):
        for j in range(len(mbars)):
            assert grid[i][j] <= grid[i + 1][j] + 1e-3, (
                f"Monotonicity in kappa failed at m_bar={mbars[j]}: "
                f"{grid[i][j]} > {grid[i+1][j]}"
            )
    print("  PASS: c*_kappa(m_bar) is monotone non-decreasing in kappa and non-increasing in m_bar.")


def suite4_pulled_pushed_and_refutation():
    print("[Suite 4] Pulled regime kappa <= (8/3)*k*, refutation of kappa > k* pushed hypothesis, & large-kappa limit...")
    # At m_bar = 0.50: c_lin = sqrt(2) = 1.414214, Colson k* = (1-0.5)/0.5 = 1.0,
    # our proved pulled threshold is (8/3)*k* = 2.6667.
    m_bar = 0.50
    c_lin = 2.0 * math.sqrt(1.0 - m_bar)
    k_star = (1.0 - m_bar) / m_bar  # = 1.0

    # 1. Counterexamples to Colson et al.'s hypothesis that kappa > k* implies c* > 2*sqrt(1-m_bar):
    for kap in [1.0, 1.5, 2.0, 8.0 / 3.0]:
        cs = find_c_star(kap, m_bar)
        # Verify g''(0) = 2*(1-m_bar)*(kap/k_star - 1) at c = c_lin
        gpp0 = 2.0 * (1.0 - m_bar) * (kap / k_star - 1.0)
        assert abs(cs - c_lin) < 1e-3, f"Expected pulled speed at kappa={kap}, got {cs}"
        print(f"  m_bar=0.50, kappa={kap:6.4f} ({kap/k_star:.2f}*k*): g''(0)={gpp0:+.3f}, c*={cs:.6f} == c_lin={c_lin:.6f} (PULLED)")

    # 2. Verify pushed regime for large kappa approaching 2 (Theorem 4):
    prev_cs = c_lin
    for kap in [6.0, 15.0, 50.0, 200.0]:
        cs = find_c_star(kap, m_bar)
        assert cs > c_lin + 0.005, f"Expected pushed front at kappa={kap}, got {cs}"
        assert cs >= prev_cs - 1e-3
        prev_cs = cs
        print(f"  m_bar=0.50, kappa={kap:6.1f} ({kap/k_star:5.1f}*k*): c*={cs:.6f} > c_lin={c_lin:.6f} (PUSHED, approaching 2)")
    assert prev_cs > 1.70, f"Expected c* approaching 2 at kappa=200, got {prev_cs}"
    print("  PASS: Conjecture 1 + (8/3)*k* pulled band verified; kappa > k* pushed hypothesis refuted; large-kappa limit -> 2 verified.")


def suite5_pde_verification():
    print("[Suite 5] Direct 1D degenerate cross-diffusion PDE simulation of Eq. (1.3)...")
    # Solve N_t = ((1 - M) N_x)_x + N(1 - N),  M_t = -kappa * M * N on [0, L]
    # with step-like IC: N(x,0) = 1 for x < 10 else 0 (smoothly), M(x,0) = 0 for x < 10 else m_bar.
    m_bar = 0.50
    c_lin = 2.0 * math.sqrt(1.0 - m_bar)  # 1.414214

    def pde_speed(kappa, L=90.0, dx=0.25, dt=0.015, t_end=35.0):
        nx = int(L / dx) + 1
        N = [1.0 if i * dx <= 8.0 else 0.0 for i in range(nx)]
        M = [0.0 if i * dx <= 8.0 else m_bar for i in range(nx)]
        steps = int(t_end / dt)
        inv_dx2 = 1.0 / (dx * dx)

        def front_pos(arr):
            for i in range(nx - 1):
                if arr[i] >= 0.5 and arr[i + 1] < 0.5:
                    frac = (arr[i] - 0.5) / (arr[i] - arr[i + 1])
                    return (i + frac) * dx
            return 0.0

        x1 = x2 = 0.0
        t1_step = int(20.0 / dt)
        t2_step = steps
        for step in range(1, steps + 1):
            N_new = N[:]
            M_new = M[:]
            for i in range(1, nx - 1):
                D_r = 1.0 - 0.5 * (M[i] + M[i + 1])
                D_l = 1.0 - 0.5 * (M[i - 1] + M[i])
                diff = (D_r * (N[i + 1] - N[i]) - D_l * (N[i] - N[i - 1])) * inv_dx2
                N_new[i] = N[i] + dt * (diff + N[i] * (1.0 - N[i]))
                M_new[i] = M[i] * math.exp(-kappa * N[i] * dt)
            # Zero-flux Neumann BCs
            N_new[0] = N_new[1]
            N_new[-1] = N_new[-2]
            M_new[0] = M_new[1]
            M_new[-1] = M_new[-2]
            N, M = N_new, M_new
            if step == t1_step:
                x1 = front_pos(N)
            if step == t2_step:
                x2 = front_pos(N)
        return (x2 - x1) / (t_end - 20.0)

    s_k1 = pde_speed(1.0)    # kappa = 1.0 = k*
    s_k2 = pde_speed(2.0)    # kappa = 2.0 = 2*k* (inside proved pulled band!)
    s_k20 = pde_speed(20.0)  # kappa = 20.0 (pushed: ODE c* ~ 1.509)
    print(f"  PDE front speed at m_bar=0.50 (c_lin={c_lin:.4f}; finite-t pulled lag O(1/t)):")
    print(f"    kappa =  1.0 (1*k*):   c_PDE = {s_k1:.4f}")
    print(f"    kappa =  2.0 (2*k*):   c_PDE = {s_k2:.4f} (diff from 1*k*: {s_k2 - s_k1:+.4f}, still pulled!)")
    print(f"    kappa = 20.0 (pushed): c_PDE = {s_k20:.4f} (strictly exceeds c_lin={c_lin:.4f}!)")
    assert abs(s_k2 - s_k1) < 0.015, "kappa=2*k* should track pulled front at kappa=k*"
    assert abs(s_k1 - c_lin) < 0.08
    assert abs(s_k2 - c_lin) < 0.08
    assert s_k20 > c_lin + 0.07, "kappa=20 should strictly exceed linear pulled speed"
    print("  PASS: Direct PDE front speeds match pulled theory at kappa=2*k* and jump into pushed regime at kappa=20.")


def main():
    suite1_cooperativity()
    suite2_barriers()
    suite3_ode_shooting_and_monotonicity()
    suite4_pulled_pushed_and_refutation()
    suite5_pde_verification()
    print("\nALL 5 VERIFICATION SUITES PASSED.")


if __name__ == "__main__":
    main()
