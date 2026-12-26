# Explicit bounds, higher-order Gowers uniformity, and finite-field 4-AP proofs (M03 and M04)

[Mathematical note](paper/TwoScale.pdf) · [LaTeX source](paper/TwoScale.tex) · [Theorem statements](lean/Statements.lean) · [Gowers engine](lean/GowersHigherOrder.lean) · [Finite-field F₅ⁿ](lean/FiniteFieldF5.lean) · [Two-scale proof](lean/Remainder.lean) · [Checksums](CHECKSUMS.sha256)

For $k\ge3$, let $r_k(N)$ be the maximum size of a subset of $\{0,\ldots,N-1\}$ without a $k$-term arithmetic progression of positive difference. This project formalizes three self-contained Zero-Mathlib Lean 4.36.0 pillars covering `M03` ($k=4$) and `M04` ($k\ge5$):

1. **Explicit all-$N$ & all-$k$ interval upper bounds** (`KFreeUpperBounds`, `CertsM03M04`, `Remainder`),
2. **Higher-order Gowers uniformity & Generalized von Neumann engine** (`GowersHigherOrder` — $U^3$ for 4-APs and $U^{k-1}$ for all $k\ge 2$, plus the quantitative 4-AP-free large-$U^3$ obstruction and exponential $U^2$-vs-$U^3$ quadratic phase separation), and
3. **Finite-field 4-AP model over $\mathbb{F}_5^n$** (`FiniteFieldF5` — exact base $r_4(\mathbb{F}_5^2) = 11$, universal fiber bound $r_4(\mathbb{F}_5^n) \le 11\cdot 5^{n-2}$, and affine-subspace density-increment preservation).

**Honest scope boundary:** [Erdős problem 142](https://www.erdosproblems.com/142) asks for asymptotics. Green–Tao (2017, $r_4(N) \ll N / (\log N)^c$) and Leng–Sah–Sawhney (2024, $r_k(N) \ll N / \exp((\log\log N)^{c_k})$) remain the asymptotic upper-bound leaders in prose literature (with no Lean 4 formalization). The machine-checked results here do **not** beat those asymptotic decay rates; they establish a zero-Mathlib, zero-`sorry`, zero-`native_decide` Lean 4.36.0 formal foundation for explicit finite-interval bounds, all-order Gowers Generalized von Neumann control, and the $\mathbb{F}_5^n$ 4-AP model.

## Pillar 1: Interval bounds & exact finite certificates

[The two-scale proof](lean/Remainder.lean) counts omissions in complete blocks of length $k^2$ and in the remaining complete blocks of length $k$. For every $N\ge0$ and $k\ge3$ it yields

$$
r_k(N)+\lfloor N/k\rfloor+\lfloor N/k^2\rfloor\le N,
$$

implying $k\,r_k(N) < (k-1)N$ for every $N\ge k^2$, and $k^2 r_k(N)\le (k^2-k-1)N + (2k^2-k-1)$ for all $N$. The underlying [square-block and parity proofs](lean/KFreeUpperBounds.lean) establish $r_k(k^2)\le k^2-k-1$ for $k\ge3$ and $r_k(3k-1)\le3k-4$ for even $k\ge4$.

| $k$ | Block length $M$ | Lean lower | Lean upper $B$ | Further check |
|---:|---:|---:|---:|---|
| 4 | 15 | 10 | 10 | 65 certificate nodes |
| 4 | 20 | 12 | 12 | 561 certificate nodes |
| 4 | 29 | 17 | 17 | 3,567 certificate nodes |
| 5 | 25 | 18 | 18 | 664 certificate nodes |
| 6 | 21 | 17 | 17 | 45 certificate nodes |
| 7 | 49 | 38 | 41 | Python exhaustive search gives 38 |
| 8 | 23 | 20 | 20 | 21 certificate nodes |

For each row the [compiled theorem inputs](lean/CertsM03M04.lean) give the affine bound $M r_k(N)\le B N+M^2$ for every $N$. At $(k,M)=(7,49)$ the Lean lower witness has 38 elements, the universal bound gives 41, and the [separate enumeration](check_seven.py) checks 868,472 search nodes to confirm 38 without a Lean certificate.

## Pillar 2: Higher-order Gowers uniformity & Generalized von Neumann (`v2.0.0`)

[GowersHigherOrder.lean](lean/GowersHigherOrder.lean) (`68` named theorems, zero Mathlib) formalizes exact integer cyclic Gowers uniformity energies $E_s(f) = N^{s+1}\|f\|_{U^s}^{2^s}$ on $\mathbb{Z}/N\mathbb{Z}$ and proves:

* **Exact Lagrange Cauchy–Schwarz & iterated power-of-2 Jensen** (`cauchy_schwarz_int`, `sumRange_pow_two_pow_le`) plus self-contained Bézout coprime dilation invariance (`sumMod_mul_unit`).
* **All-order Gowers monotonicity** (`gowersEnergy_nonneg`, `gowersEnergy_mono_all_s`): $(E_s(f))^2 \le N^s E_{s+1}(f)$ (equivalently $\|f\|_{U^s} \le \|f\|_{U^{s+1}}$) for every $s\ge 1$.
* **All-$k$ Generalized von Neumann Theorem (`M04`, `generalized_von_neumann_all_k`)**: for every $k\ge 2$, every $N\ge 1$ coprime to $2,\dots,k-1$, and every $k$-tuple bounded by $(f_i(x))^2 \le M^2$,
  $$
  \bigl(\Lambda_k(f_0,\dots,f_{k-1})\bigr)^{2^{k-1}} \le N^{2^k - k}\,M^{(k-1)2^{k-1}}\,E_{k-1}(f_{k-1}),
  $$
  with explicit 4-AP specialization `generalized_von_neumann_4AP` ($N^{12} M^{24} E_3(f_3)$, `M03`).
* **Quantitative 4-AP-free large-$U^3$ obstruction (`fourAP_free_large_U3`, `interval_4AP_free_large_U3`)**: for every cyclic 4-AP-free $A \subseteq \mathbb{Z}/N\mathbb{Z}$ with $\gcd(6,N)=1$,
  $$
  \bigl(|A|^4 - N^2|A|\bigr)^8 \le 256\,N^{20}\,E_3(N\mathbf{1}_A - |A|)
  $$
  (i.e. $\|\mathbf{1}_A - \alpha\|_{U^3} \ge \frac{1}{2}(\alpha^4 - \alpha/N)$), bridged directly to every interval 4-AP-free subset of $\{0,\dots,n-1\}$ via $\mathbb{Z}/(6n+1)\mathbb{Z}$.
* **Exact $k=3\to k=4$ quadratic phase separation**: vanishing of the 3rd discrete derivative on all quadratics (`quadratic_third_deriv_zero`), concrete $\mathbb{Z}/4\mathbb{Z}$ witness (`quad_phase_Z4_separation`: $E_1=0$, $E_2=32=\frac{1}{2}\cdot 4^3$, $E_3=256=4^4$), and **all-dimension exponential $U^2$-vs-$U^3$ separation** on $\mathbb{F}_2^{2m}$ (`bent_gowers_U2`, `bent_gowers_U3`): for every $m\ge 0$, $f_m(x,y)=(-1)^{\langle x,y\rangle}$ satisfies $E_2(f_m)=(2^{2m})^2$ ($\|f_m\|_{U^2}^4 = 2^{-2m} \to 0$) while $E_3(f_m)=(2^{2m})^4$ ($\|f_m\|_{U^3}=1$).

## Pillar 3: Finite-field 4-AP model over $\mathbb{F}_5^n$ (`v2.0.0`)

[FiniteFieldF5.lean](lean/FiniteFieldF5.lean) (`73` named theorems, zero Mathlib) formalizes 4-AP-free subsets of $\mathbb{F}_5^n$ and proves:

* **Exact 1D base**: $r_4(\mathbb{F}_5^1) = 3$ (`r4_F5_1_upper`, `r4_F5_1_witness_free`, `r4_F5_1_witness_card`).
* **Proved $\mathrm{AGL}(2,5)$ 3-noncollinear-point symmetry** (`exists_agl25_normalized`) + **proved-sound pure-kernel 5-point line-packing BnB verifier** (`verifyF5Cert_sound`) certifying the exact 2D base:
  $$
  r_4(\mathbb{F}_5^2) = 11 \quad \text{(density } 11/25 = 0.4400 < 3/5 = 0.6000\text{)}
  $$
  via a 2,787-node refutation certificate (`cert_F5_sq_verify`, mirrored in [f5_sq_cert.json](f5_sq_cert.json)) and sharp 11-point witness `[0, 1, 2, 5, 6, 7, 10, 11, 13, 17, 18]`.
* **Universal all-dimension bound (`r4_F5_pow_upper`)**: for every $n\ge 2$ and every 4-AP-free $A\subseteq \mathbb{F}_5^n$, $|A| \le 11\cdot 5^{n-2}$ ($0.44\cdot 5^n$).
* **Affine-subspace density-increment preservation (`is4APFreeF5_restrict_affine`)**: restricting any 4-AP-free subset of $\mathbb{F}_5^n$ to any injective affine subspace preserves 4-AP-freeness.

## Reproduce from a clean checkout

Use Python 3.10 or later, Git and elan with the [pinned Lean toolchain](lean/lean-toolchain). Python uses only its standard library. Run at the repository root.

~~~sh
sha256sum --check --strict CHECKSUMS.sha256
python3 verify_m03_m04.py
python3 check_seven.py
python3 -m unittest -v test_replay
python3 audit_lean.py
~~~

The [audit](audit_lean.py) builds all five libraries, checks **32** full-type [statement examples](lean/Statements.lean), and requires **222 ordered theorem axiom reports** ([VerifyAxioms.lean](lean/VerifyAxioms.lean)) strictly within `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`, zero `Lean.ofReduceBool`). The reports record logical dependencies; they do not establish novelty or independent peer review.

The [regression tests](test_replay.py) reject missing records, mismatched proof data, malformed nodes, invalid $\mathbb{F}_5^2$ bounds/witnesses, and incomplete or unexpected dependency reports. `verify_m03_m04.py` additionally rejects 8/8 planted-error negative controls (5 interval + 3 $\mathbb{F}_5^2$) and runs exact-integer Gowers sample checks.

## Citation and provenance

Alexander Stephen Donahue · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [Citation metadata](CITATION.cff) · [Apache-2.0](LICENSE).

Cite the commit or release tag you used (`v1.0.0` for initial explicit interval bounds; `v2.0.0` for two-scale remainder, higher-order Gowers $U^3/U^{k-1}$ engine, and $\mathbb{F}_5^n$ 4-AP formalization). AI assistance: Google DeepMind Antigravity assisted with the original `v1.0.0` and `v2.0.0` Gowers/$\mathbb{F}_5^n$ formalizations and verification under author verification and responsibility; Codex assisted with the two-scale remainder, seven-term enumeration, and statement audit harness. This research has no claimed peer review or priority determination.
