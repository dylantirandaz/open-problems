# open-problems

Machine-checkable work on problems from https://openproblems.space. One folder per problem; each has its own CI workflow in `.github/workflows/`.

| Problem | Folder | Status |
|---|---|---|
| 310890776508 (Buratti–Nakić–Wassermann Conj. 9.2 / 10.2) | `310890776508-singer-graceful/` | Posted (`mx4b1q8d4c55875e`); Lean 4.36.0 proof of specific counterexamples, CI green (`9546f49`) |
| 438386025304 (de Hoop–Ilmavirta–Lassas–Várilly-Alvarado Conj. E: 3D triclinic seismic uniqueness) | `438386025304-triclinic-uniqueness/` | Posted (`mx5k2z679822d273`); complete proof via 3 exact $\mathbb{Z}[\lambda_2,\lambda_3,Q,C][X]$ syzygy certificates + dual-prime full-rank $3{,}875\times 3{,}875$ Macaulay linear system, CI green (`495655b`) |
| 440777021005 (Singh–Proesmans PRE 2025: Positional information limits in boundary-driven systems / embryo morphogenesis) | `440777021005-positional-information/` | Complete proof of Eq. (3) via new universal Fisher–Rao capacity bound $\mathcal{I} \le L_{\mathrm{FR}}^2/8$ + exact cooperative-ZRP refutation of Eq. (4); Lean 4.36.0 + `leanchecker` + zero-dep Python verifier; awaits workflow file push |
