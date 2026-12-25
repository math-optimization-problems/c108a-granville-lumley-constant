# A Lower Bound for the Granville–Lumley Constant (`C_108a`)

We prove in Lean 4 that the Granville–Lumley primorial sieving constant $C_{108a} = c_+ = \sigma^+(2)$ ([`teorth/optimizationproblems` entry `108a`](https://teorth.github.io/optimizationproblems/constants/108a.html)) satisfies

$$C_{108a} \ge \frac{10819963}{10000000} = 1.0819963.$$

## Background and Prior Bounds

For a prime $p$, let $N = p\# = \prod_{\ell \le p} \ell$, $M_N(y) = \max_{x \in \mathbb{Z}} \#\{n \in [x, x+y] : \gcd(n, N) = 1\}$, and $\mu_N(y) = (y+1)\,\varphi(N)/N$. The constant is $C_{108a} = c_+ = \sigma^+(2) = \limsup_{p \to \infty} M_{p\#}(p^2) / \mu_{p\#}(p^2)$.

Prior lower bounds on $C_{108a}$ (snapshot as of 2026-12-25; on `teorth/optimizationproblems`, an asterisk `*` indicates limited independent verification under the tracker's conventions, and this formalization is likewise unreviewed):

- **H. Maier (1985)** ([doi:10.1307/mmj/1029003189](https://doi.org/10.1307/mmj/1029003189)), **A. Y. Cheer & D. A. Goldston (1990)** ([doi:10.1090/s0025-5718-1990-1023043-8](https://doi.org/10.1090/s0025-5718-1990-1023043-8)), and **A. Granville & A. Lumley (2023)** ([doi:10.1080/10586458.2021.1927256](https://doi.org/10.1080/10586458.2021.1927256)): $C_{108a} \ge e^\gamma \max_{v \ge 2} \omega(v) = e^\gamma W(1) = 1.0101232\ldots$
- **T. Hojka (2026)** ([doi:10.5281/zenodo.25523519](https://doi.org/10.5281/zenodo.25523519), Corollary 1.2(c)): single-band CRT averaging over multiples of the primes in $(p^\theta, p]$ yields $G(2, 0.402) = 1.0819722\ldots$ (listed as $1.08197^*$ on `constants/108a.md`; the single-band supremum over $\theta$ is $1.081972276\ldots$).

## Method: Independent Two-Shift Disjoint-Band CRT Averaging

We split $p\# = Q_1 Q_2 Q_3$ into three pairwise coprime moduli corresponding to the bands $(p^{\theta_1}, p]$, $(p^{\theta_2}, p^{\theta_1}]$, and $[2, p^{\theta_2}]$ with $\theta_1 = 161/400$ and $\theta_2 / \theta_1 = 137/400$. Rather than anchoring both bands at the same endpoint $X \equiv 0 \pmod{Q_1 Q_2}$, we average the coprime count in $[X, X + L]$ ($L = p^2$) over pairs of shifts $X \equiv -s_1 \pmod{Q_1}$ and $X \equiv -s_2 \pmod{Q_2}$ where $s_1 \in \{0, \ldots, L\}$ and $s_2 \in \{0, \ldots, L\}$ are chosen independently. By the Chinese Remainder Theorem, the average over all $(s_1, s_2)$ and $X \bmod Q_3$ equals

$$\frac{\varphi(Q_3)}{Q_3 (L + 1)} \sum_{\substack{1 \le t \le L \\ \gcd(t, Q_1) = 1}} \bigl(A_{Q_2}(t) + A_{Q_2}(L - t)\bigr),$$

where $A_Q(x) = \#\{1 \le n \le x : \gcd(n, Q) = 1\}$. Dropping the thin boundary strips $t < \delta L$ and $t > (1 - \delta) L$, both $t$ and $L - t$ lie uniformly in $[p^{2 - \eta}, p^2]$, so each factor decouples cleanly into a band-coprime density bound:

$$\liminf_{p \to \infty} \frac{M_{p\#}(p^2)}{\mu_{p\#}(p^2)} \ge G(2, \theta_1) \cdot G(2/\theta_1, \theta_2/\theta_1).$$

Here $G(u, \theta) = \theta^{-1}\bigl(\rho(u/\theta) + \int_1^u \rho((u-v)/\theta)\,\omega(v)\,dv\bigr)$ is bounded below by piecewise degree-10 rational polynomials $R \le \rho$ on $[0, 9]$ (18 half-integer pieces) and $W \le \omega$ on $[1, 5]$ (8 half-integer pieces) satisfying the Dickman and Buchstab delay inequalities pointwise via exact integer Bernstein positivity checks. Evaluating the exact rational integrals gives $G_R(2, 161/400) \cdot G_R(800/161, 137/400) \approx 1.081996348427 > 10819963 / 10000000$.

## Proof Architecture

The package contains 13 `.lean` files; the proof uses 11 modules (excluding `Challenge.lean` and `AxiomAudit.lean`). `Solution.lean` proves `GranvilleLumley.c108a_lower_bound` without importing `Challenge.lean`:

- `GranvilleLumley/CertInterface.lean`: `SmoothCert` and `RoughCert` delay-inequality certificate structures and `certBandG`.
- `GranvilleLumley/FiniteCRT.lean`: finite CRT averaging identity (`exists_center_ge_twoShift_mean`) and `totient_bandProd_div`.
- `GranvilleLumley/PrimeSums.lean`: Mertens band sums/products and short-interval prime counting from `Mathlib.NumberTheory.LSeries.WeakPNT` and `AbelSummation`.
- `GranvilleLumley/PolyCertData.lean`: integer-scaled degree-10 polynomial tables for $R$ and $W$ with exact Bernstein positivity, continuity, and rational product checkers verified by `decide +kernel`.
- `GranvilleLumley/PolyCert.lean`: constructs `certSmooth : SmoothCert` and `certRough : RoughCert` and proves `certBandG_prod_gt_target`.
- `GranvilleLumley/SmoothRoughBase.lean`: basic smooth/rough counting identities (`psiSmooth`, `phiRough`, `bandProd`, Buchstab and band-coprime factorizations).
- `GranvilleLumley/SmoothRoughAsymp.lean`: uniform Dickman lower bound `smooth_uniform_lower` on $[s_0, 9]$.
- `GranvilleLumley/RoughAsymp.lean`: uniform Buchstab lower bound `rough_uniform_lower` on $[1 + \delta_0, 5]$, Abel-summation reciprocal sum `sum_inv_rough_ge`, and uniform band-coprime lower bound `band_coprime_uniform_lower`.
- `GranvilleLumley/TwoShiftMain.lean`: combines CRT averaging, Mertens band limits, and the two band-coprime bounds (`twoShift_eventually_ge`).
- `GranvilleLumley.lean`: library root re-exporting all 9 submodules.
- `Solution.lean`: proves `GranvilleLumley.c108a_lower_bound` (both the `EReal` `limsup` inequality and the explicit eventual bound for primes $p \ge P_0$).
- `AxiomAudit.lean`: prints the axioms of `GranvilleLumley.c108a_lower_bound`.

Finite polynomial checks use `decide +kernel`; no `native_decide` is used.

## Scope & Limitations

- `Solution.lean` and its transitively imported proof modules contain no `sorry` or `native_decide`. The theorem `GranvilleLumley.c108a_lower_bound` depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- `Challenge.lean` contains the intentional Comparator `sorry` placeholder.
- The parameter choice $(\theta_1, \theta_2) = (161/400, (161 \cdot 137)/160000)$ and the degree-10 polynomial coefficients were computed outside Lean (search scripts are not included); Lean verifies the delay inequalities, rational integrals, and asymptotic sieving argument.
- Transfer to primes in short intervals via Maier's matrix method is not formalized here.

## Building & Verification

Toolchain: Lean 4.36.0 with Mathlib v4.36.0.

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
lake build AxiomAudit
```

`SHA256SUMS.txt` covers all 18 files in `lower-bound-lean/` other than itself. Comparator configuration is provided in `comparator.json`.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
