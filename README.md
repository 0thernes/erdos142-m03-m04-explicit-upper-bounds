# Explicit bounds for progression-free subsets of an interval

[Mathematical note](paper/TwoScale.pdf) · [LaTeX source](paper/TwoScale.tex) · [Theorem statements](lean/Statements.lean) · [Proofs](lean/Remainder.lean) · [Checksums](CHECKSUMS.sha256)

For $k\ge3$, let $r_k(N)$ be the maximum size of a subset of $\{0,\ldots,N-1\}$ without a $k$-term arithmetic progression of positive difference. This project covers finite interval bounds for $k=4$ (M03) and $k\ge5$ (M04) and includes results valid from $k=3$ onward. [Erdős problem 142](https://www.erdosproblems.com/142) asks for asymptotics. The results here do not supply an asymptotic equivalent.

## What the proofs establish

[The two-scale proof](lean/Remainder.lean) counts omissions in complete blocks of length $k^2$ and in the remaining complete blocks of length $k$. For every $N\ge0$ it yields

$$
r_k(N)+\lfloor N/k\rfloor+\lfloor N/k^2\rfloor\le N.
$$

Two consequences are checked in Lean 4.36.0 with no Mathlib dependency.

* For $N\ge k^2$, **$k r_k(N)<(k-1)N$**. This size hypothesis matters. At $N=1$ the density is one.
* For every $N$, $k^2 r_k(N)\le (k^2-k-1)N+2k^2-k-1$. This reduces the additive allowance in the [original affine bound](https://github.com/0thernes/erdos142-m03-m04-explicit-upper-bounds/tree/657667884bb48c924db6e81d41972fb333bad642) from $k^4$. The slope is unchanged.

The underlying [square-block and parity proofs](lean/KFreeUpperBounds.lean) show $r_k(k^2)\le k^2-k-1$ for $k\ge3$ and $r_k(3k-1)\le3k-4$ for even $k\ge4$. Every Lean statement quantifies over a Boolean membership function, restricted to the indicated interval.

## Finite claims and their evidence

| $k$ | Block length $M$ | Lean lower | Lean upper $B$ | Further check |
|---:|---:|---:|---:|---|
| 4 | 15 | 10 | 10 | 65 certificate nodes |
| 4 | 20 | 12 | 12 | 561 certificate nodes |
| 4 | 29 | 17 | 17 | 3,567 certificate nodes |
| 5 | 25 | 18 | 18 | 664 certificate nodes |
| 6 | 21 | 17 | 17 | 45 certificate nodes |
| 7 | 49 | 38 | 41 | Python exhaustive search gives 38 |
| 8 | 23 | 20 | 20 | 21 certificate nodes |

For each row the [compiled theorem inputs](lean/CertsM03M04.lean) give the affine bound $M r_k(N)\le B N+M^2$ for every $N$. A smaller allowance follows by using the integer bound $r_k(N)\le B\lfloor N/M\rfloor+(N\bmod M)$ from `block_cover`. The ratio $B/M$ describes the affine slope. It does not bound the density at every length.

The six equalities in the Lean columns combine a lower witness with a refutation tree checked by `verifyCert_sound` and `upper_of_verifyCert`. The independent [Python replay](verify_m03_m04.py) requires all six named records and matches the [JSON](m03_m04_certs.json) trees and witnesses against their Lean transcription. The node counts now include forced exclusions. The previous totals omitted those steps.

**The seventh case has a different proof boundary.** At $(k,M)=(7,49)$ the Lean lower witness has 38 elements and the universal argument gives 41 as an upper bound. The [separate enumeration](check_seven.py) excludes every set with ten deletions by checking all possible gaps between them. It visits 868,472 search nodes and checks the 176 progressions. Its upper bound 38 has no Lean certificate here.

## Reproduce from a clean checkout

Use Python 3.10 or later, Git and elan with the [pinned Lean toolchain](lean/lean-toolchain). Python uses only its standard library. Run at the repository root.

~~~sh
sha256sum --check --strict CHECKSUMS.sha256
python3 verify_m03_m04.py
python3 check_seven.py
python3 -m unittest -v test_replay
python3 audit_lean.py
~~~

The [audit](audit_lean.py) builds all three libraries, checks 18 [statement examples](lean/Statements.lean), and requires [81 ordered theorem reports](lean/VerifyAxioms.lean). Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The count refers to named theorems under this project's declaration convention. The reports record logical dependencies. They do not establish novelty or independent review.

The [regression tests](test_replay.py) reject missing records, mismatched proof data, malformed nodes and incomplete or unexpected dependency reports. They also compare the gap search with direct enumeration for lengths 1 through 10 and $3\le k\le7$. The certificate replay has five additional negative controls. Failure of any command requires investigation.

Rebuild the paper with `tectonic --untrusted paper/TwoScale.tex`. Recompilation can change PDF metadata. Check the distributed hashes before rebuilding. A hash validates bytes relative to the manifest. Authenticate the manifest separately using a trusted revision.

## Citation and provenance

Alexander Stephen Donahue · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [Citation metadata](CITATION.cff) · [Apache-2.0](LICENSE).

Cite the commit you used. The [v1.0.0 release](https://github.com/0thernes/erdos142-m03-m04-explicit-upper-bounds/releases/tag/v1.0.0) predates the two-scale argument, seven-term enumeration and expanded audit. The original project credits Google DeepMind Antigravity. Codex assisted with the new proofs, code, verification and writing. This research has no claimed peer review or priority determination.
