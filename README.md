# Machine-Checked Explicit All-$N$ & All-$k$ Upper Bounds for $r_4(N)$ (`M03`) and $r_k(N)$ (`k >= 5`, `M04`)

Standalone, zero-dependency, **Zero-Mathlib Lean 4.36.0** formalization (`0 sorry`, `0 admit`, `0 native_decide`, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]` across all 22 exported theorems) establishing unconditional, explicit, all-$N$ and all-$k$ upper bounds on $k$-AP-free subset densities $r_k(N)$ for $k = 4$ (`M03`) and $k \ge 5$ (`M04`).

## Honest Verification Boundary

* **Asymptotic upper bounds:** Green–Tao (2017, $r_4(N) \ll N / (\log N)^c$) and Leng–Sah–Sawhney (2024, $r_k(N) \ll N / \exp((\log\log N)^{c_k})$ for $k \ge 5$) remain the state-of-the-art **asymptotic** upper bounds in the literature. This repository does **not** claim to improve their asymptotic decay rates.
* **What this repository proves (100% machine-checked in Lean 4.36.0 with standard axioms only):** Neither Green–Tao (2017) nor Leng–Sah–Sawhney (2024) has a Lean 4 formalization, and their bounds are non-explicit at finite scales. Here we formalize the first standalone, Zero-Mathlib Lean 4.36.0 suite of **unconditional all-$k$ and all-$N$ explicit upper bounds** strictly breaking the trivial $(k-1)/k$ barrier for **every $k \ge 3$ simultaneously**, together with a **proved-sound pure-kernel branch-and-bound certificate checker (`verifyCert_sound`)** certifying sharp exact finite bases and all-$N$ linear density bounds for $k = 4, 5, 6, 7, 8$.

## Main Formalized Theorems (`lean/KFreeUpperBounds.lean` & `lean/CertsM03M04.lean`)

1. **Universal All-$k \ge 3$ Anti-Diagonal Theorem (`universal_antidiagonal_upper`, `universal_all_k_all_N_upper`):**
   $$\forall k \ge 3,\quad r_k(k^2) \le k^2 - k - 1 \implies \forall N,\quad k^2 \cdot r_k(N) \le (k^2 - k - 1) N + k^4.$$
   Strictly breaks the trivial $(k-1)/k$ density for **every $k \ge 3$ simultaneously** (e.g. for $k = 7$: $r_7(49) \le 41$, density $41/49 \approx 0.8367 < 6/7 \approx 0.8571$, with zero search!).
2. **Universal All-Even-$k \ge 4$ Step-2 Parity Theorem (`universal_even_k_upper`, `universal_even_k_all_N_upper`):**
   $$\forall m \ge 2\;(k = 2m),\quad r_k(3k - 1) \le 3k - 4 \implies \forall N,\quad (3k - 1) r_k(N) \le (3k - 4) N + (3k - 1)^2.$$
3. **Universal All-$k \ge 3$ Block-Covering & Product Orbit-Transfer (`block_cover`, `linear_density_of_base`, `product_orbit_transfer_blocks`, `isKFree_stride`).**
4. **Pure-Kernel Sound Branch-and-Bound Engine (`upper_of_verifyCert`) Certifying Sharp Exact Bases & All-$N$ Density Bounds:**

| Frontier | Theorem | Exact Base Value | All-$N$ Explicit Linear Density Bound | Trivial $(k-1)/k$ | Lean 4 Axioms |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **`M03` ($k=4$)** | `r4_29_all_N_upper` | $r_4(29) = 17$ | $29\,r_4(N) \le 17 N + 841$ ($0.5862\,N$) | $0.7500\,N$ | Standard only |
| **`M03` ($k=4$)** | `r4_20_all_N_upper` | $r_4(20) = 12$ | $20\,r_4(N) \le 12 N + 400$ ($0.6000\,N$) | $0.7500\,N$ | Standard only |
| **`M03` ($k=4$)** | `r4_15_all_N_upper` | $r_4(15) = 10$ | $15\,r_4(N) \le 10 N + 225$ ($0.6667\,N$) | $0.7500\,N$ | Standard only |
| **`M04` ($k=5$)** | `r5_25_all_N_upper` | $r_5(25) = 18$ | $25\,r_5(N) \le 18 N + 625$ ($0.7200\,N$) | $0.8000\,N$ | Standard only |
| **`M04` ($k=6$)** | `r6_21_all_N_upper` | $r_6(21) = 17$ | $21\,r_6(N) \le 17 N + 441$ ($0.8095\,N$) | $0.8333\,N$ | Standard only |
| **`M04` ($k=7$)** | `r7_all_N_upper` | $r_7(49) \le 41$ | $49\,r_7(N) \le 41 N + 2401$ ($0.8367\,N$) | $0.8571\,N$ | Standard only |
| **`M04` ($k=8$)** | `r8_23_all_N_upper` | $r_8(23) = 20$ | $23\,r_8(N) \le 20 N + 529$ ($0.8696\,N$) | $0.8750\,N$ | Standard only |

## Independent Reproduction

```bash
sha256sum -c CHECKSUMS.sha256
python3 verify_m03_m04.py
cd lean && lake build && lake env lean VerifyAxioms.lean
```

## Author & AI-Assistance Disclosure

- **Author:** Alexander Stephen Donahue (`0thernes`, ORCID `0009-0006-8168-9648`, 0thernes LLC, Spokane, WA, USA).
- **AI-assistance disclosure:** Prepared with AI assistance (Google DeepMind Antigravity) for proof engineering, branch-and-bound certificate generation, and Lean 4 formalization under the author's verification and responsibility. All theorems are independently machine-checked by the Lean 4.36.0 kernel using strictly standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`).
