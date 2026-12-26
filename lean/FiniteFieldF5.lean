/-
Zero-Mathlib Lean 4.36.0 Finite-Field 4-AP Model over F_5^n (Wedge Point #2 for M03).

Main machine-checked theorems (zero `sorry`, zero `native_decide`, zero Mathlib):
  1. Exact 1D base: `r_4(F_5^1) = 3` (`r4_F5_1_upper`, `r4_F5_1_witness_free`, `r4_F5_1_witness_card`).
  2. Proved `AGL(2, 5)` 3-noncollinear-point affine symmetry reduction (`exists_agl25_normalized`):
     every 4-AP-free subset of `F_5^2` of size >= 12 maps via an invertible affine bijection to one
     containing `(0, 0)`, `(0, 1)`, and `(1, 0)`.
  3. Proved-sound pure-kernel 5-point line-packing branch-and-bound engine (`verifyF5Cert_sound`)
     certifying the exact 2D base `r_4(F_5^2) = 11` (density `11/25 = 0.4400` vs trivial `3/5 = 0.6000`):
       - Upper bound `r4_F5_2_upper` via a 2,787-node refutation certificate (`cert_F5_sq_verify`).
       - Sharp 11-point lower witness `r4_F5_2_witness_free`, `r4_F5_2_witness_card`.
  4. Universal all-dimension bound (`r4_F5_pow_upper`):
     for EVERY `n >= 2` and EVERY 4-AP-free `A` in `F_5^n`, `|A| <= 11 * 5^(n - 2)` (`0.44 * 5^n`).
  5. Affine-subspace density-increment preservation (`is4APFreeF5_restrict_affine`):
     restricting a 4-AP-free subset of `F_5^n` to any injective affine subspace preserves 4-AP-freeness.

Honest Scope Boundary:
  - Asymptotic upper bounds r_4(N) << N / (log N)^c (Green-Tao 2017) and polynomial-method/quadratic
    Fourier bounds in F_5^n remain external literature benchmarks.
  - This module establishes an exact, self-contained Zero-Mathlib Lean 4.36.0 foundation for 4-AP-free
    subsets in F_5^n with exact base r_4(F_5^2) = 11 and universal fiber bound 11 * 5^(n - 2).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
License: Apache-2.0
-/

namespace FiniteFieldF5

/-- Prepend a coordinate in `F_5` to a vector in `F_5^n`. -/
def cons5 {n : Nat} (c : Fin 5) (v : Fin n → Fin 5) : Fin (n + 1) → Fin 5
  | ⟨0, _⟩ => c
  | ⟨i + 1, h⟩ => v ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- A subset `A` of `F_5^n` is 4-AP-free if every nontrivial 4-term arithmetic progression
    `(x, x + d, x + 2d, x + 3d)` (`d != 0`) misses `A`. -/
def Is4APFreeF5 (n : Nat) (A : (Fin n → Fin 5) → Bool) : Prop :=
  ∀ (x d : Fin n → Fin 5), (∃ i : Fin n, d i ≠ 0) →
    ∃ j : Fin 4, A (fun i => x i + ⟨j.val, by omega⟩ * d i) = false

/-- Empty 0-tuple in `F_5^0`. -/
def nil5 : Fin 0 → Fin 5 := fun i => Fin.elim0 i

/-- Exact cardinality of a subset `A` of `F_5^n`. -/
def cardF5 : (n : Nat) → ((Fin n → Fin 5) → Bool) → Nat
  | 0, A => if A nil5 then 1 else 0
  | n + 1, A =>
      cardF5 n (fun v => A (cons5 0 v)) +
      cardF5 n (fun v => A (cons5 1 v)) +
      cardF5 n (fun v => A (cons5 2 v)) +
      cardF5 n (fun v => A (cons5 3 v)) +
      cardF5 n (fun v => A (cons5 4 v))

/-- Pair-indexed 4-AP-freeness on `F_5^2 = Fin 5 x Fin 5`. -/
def Is4APFreePair (A : Fin 5 × Fin 5 → Bool) : Prop :=
  ∀ (x d : Fin 5 × Fin 5), (d.1 ≠ 0 ∨ d.2 ≠ 0) →
    ∃ j : Fin 4, A (x.1 + ⟨j.val, by omega⟩ * d.1, x.2 + ⟨j.val, by omega⟩ * d.2) = false

/-- Convert `p in {0, ..., 24}` to `(p / 5, p % 5)` in `Fin 5 x Fin 5`. -/
def pairOfIdx (p : Nat) : Fin 5 × Fin 5 :=
  (⟨(p / 5) % 5, Nat.mod_lt _ (by omega)⟩, ⟨p % 5, Nat.mod_lt _ (by omega)⟩)

/-- Convert `(x, y)` in `Fin 5 x Fin 5` to `5 * x + y` in `{0, ..., 24}`. -/
def idxOfPair (q : Fin 5 × Fin 5) : Nat :=
  5 * q.1.val + q.2.val

/-- Convert a 2-coordinate vector in `Fin 2 -> Fin 5` to `Fin 5 x Fin 5`. -/
def pairOfVec2 (v : Fin 2 → Fin 5) : Fin 5 × Fin 5 := (v 0, v 1)

/-- Convert `Fin 5 x Fin 5` to `Fin 2 -> Fin 5`. -/
def vec2OfPair (q : Fin 5 × Fin 5) : Fin 2 → Fin 5 :=
  cons5 q.1 (cons5 q.2 nil5)

/-- Sum of `f 0 + ... + f (n - 1)` in `Nat`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

/-- Cardinality of a `Nat -> Bool` predicate on `{0, ..., 24}`. -/
def countIn25 (A : Nat → Bool) : Nat :=
  sumNat 25 (fun p => if A p then 1 else 0)

/-- Number of excluded (`false`) positions of `A` in `{0, ..., 24}`. -/
def countOut25 (A : Nat → Bool) : Nat :=
  sumNat 25 (fun p => if A p then 0 else 1)

/-- Cardinality of a pair-indexed subset of `F_5^2`. -/
def cardPair (A : Fin 5 × Fin 5 → Bool) : Nat :=
  countIn25 (fun p => A (pairOfIdx p))

/-- Multiplicative inverse in `F_5`. -/
def inv5 (a : Fin 5) : Fin 5 :=
  match a.val with
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4
  | _ => 0

/-- 2x2 determinant in `F_5`. -/
def det5 (u0 u1 v0 v1 : Fin 5) : Fin 5 :=
  u0 * v1 - u1 * v0

/-- Invertible affine map `(s, t) |-> p0 + s * u + t * v` on `F_5^2`. -/
def aglMap (p0 u v q : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  (p0.1 + q.1 * u.1 + q.2 * v.1, p0.2 + q.1 * u.2 + q.2 * v.2)

/-- Explicit inverse of `aglMap p0 u v` when `det5 u.1 u.2 v.1 v.2 != 0`. -/
def aglInv (p0 u v r : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  let d := inv5 (det5 u.1 u.2 v.1 v.2)
  let dx := r.1 - p0.1
  let dy := r.2 - p0.2
  (d * (v.2 * dx - v.1 * dy), d * (u.1 * dy - u.2 * dx))

/-- Test bit `i` of a natural bitmask. -/
def hasBit (mask i : Nat) : Bool :=
  ((mask >>> i) &&& 1) == 1

/-- Set bit `i` of a natural bitmask. -/
def setBit (mask i : Nat) : Nat :=
  mask ||| (1 <<< i)

/-- Popcount of bits `0..24` in `mask`. -/
def popcount25 (mask : Nat) : Nat :=
  sumNat 25 (fun p => if hasBit mask p then 1 else 0)

/-- Number of positions `p < 25` with bit `p` set in `mask` and `A p = false`. -/
def countOutMask25 (mask : Nat) (A : Nat → Bool) : Nat :=
  sumNat 25 (fun p => if hasBit mask p && !A p then 1 else 0)

/-- Number of positions `p < 25` with bit `p` set in `mask` and `A p = true`. -/
def countInMask25 (mask : Nat) (A : Nat → Bool) : Nat :=
  sumNat 25 (fun p => if hasBit mask p && A p then 1 else 0)

/-- Base point of affine line `l` (`0 <= l < 30`) in `F_5^2`. -/
def lineBase (l : Nat) : Fin 5 × Fin 5 :=
  if l < 5 then
    (⟨l % 5, Nat.mod_lt _ (by omega)⟩, 0)
  else
    (0, ⟨(l - 5) % 5, Nat.mod_lt _ (by omega)⟩)

/-- Direction vector of affine line `l` (`0 <= l < 30`) in `F_5^2`. -/
def lineDir (l : Nat) : Fin 5 × Fin 5 :=
  if l < 5 then
    (0, 1)
  else
    (1, ⟨((l - 5) / 5) % 5, Nat.mod_lt _ (by omega)⟩)

/-- `t`-th point (`t in Fin 5`) along affine line `l` in `{0, ..., 24}`. -/
def linePt (l : Nat) (t : Fin 5) : Nat :=
  idxOfPair ((lineBase l).1 + t * (lineDir l).1, (lineBase l).2 + t * (lineDir l).2)

/-- Literal 5-point table for the 30 affine lines in `F_5^2` (for fast pure-kernel checking). -/
def line5Pts : Nat → Nat × Nat × Nat × Nat × Nat
  | 0 => (0, 1, 2, 3, 4)
  | 1 => (5, 6, 7, 8, 9)
  | 2 => (10, 11, 12, 13, 14)
  | 3 => (15, 16, 17, 18, 19)
  | 4 => (20, 21, 22, 23, 24)
  | 5 => (0, 5, 10, 15, 20)
  | 6 => (1, 6, 11, 16, 21)
  | 7 => (2, 7, 12, 17, 22)
  | 8 => (3, 8, 13, 18, 23)
  | 9 => (4, 9, 14, 19, 24)
  | 10 => (0, 6, 12, 18, 24)
  | 11 => (1, 7, 13, 19, 20)
  | 12 => (2, 8, 14, 15, 21)
  | 13 => (3, 9, 10, 16, 22)
  | 14 => (4, 5, 11, 17, 23)
  | 15 => (0, 7, 14, 16, 23)
  | 16 => (1, 8, 10, 17, 24)
  | 17 => (2, 9, 11, 18, 20)
  | 18 => (3, 5, 12, 19, 21)
  | 19 => (4, 6, 13, 15, 22)
  | 20 => (0, 8, 11, 19, 22)
  | 21 => (1, 9, 12, 15, 23)
  | 22 => (2, 5, 13, 16, 24)
  | 23 => (3, 6, 14, 17, 20)
  | 24 => (4, 7, 10, 18, 21)
  | 25 => (0, 9, 13, 17, 21)
  | 26 => (1, 5, 14, 18, 22)
  | 27 => (2, 6, 10, 19, 23)
  | 28 => (3, 7, 11, 15, 24)
  | 29 => (4, 8, 12, 16, 20)
  | _ => (0, 0, 0, 0, 0)

/-- Literal 25-bit mask table for the 30 affine lines in `F_5^2`. -/
def lineMask : Nat → Nat
  | 0 => 31
  | 1 => 992
  | 2 => 31744
  | 3 => 1015808
  | 4 => 32505856
  | 5 => 1082401
  | 6 => 2164802
  | 7 => 4329604
  | 8 => 8659208
  | 9 => 17318416
  | 10 => 17043521
  | 11 => 1581186
  | 12 => 2146564
  | 13 => 4261384
  | 14 => 8521776
  | 15 => 8470657
  | 16 => 16909570
  | 17 => 1313284
  | 18 => 2625576
  | 19 => 4235344
  | 20 => 4720897
  | 21 => 8425986
  | 22 => 16850980
  | 23 => 1196104
  | 24 => 2360464
  | 25 => 2236929
  | 26 => 4472866
  | 27 => 8913988
  | 28 => 16812168
  | 29 => 1118480
  | _ => 0

/-- Fast 5-point bit count of `mask` along affine line `l`. -/
def lineBitCount (l mask : Nat) : Nat :=
  let (p0, p1, p2, p3, p4) := line5Pts l
  (if hasBit mask p0 then 1 else 0) +
  (if hasBit mask p1 then 1 else 0) +
  (if hasBit mask p2 then 1 else 0) +
  (if hasBit mask p3 then 1 else 0) +
  (if hasBit mask p4 then 1 else 0)

/-- 25-bit all-ones mask `(1 << 25) - 1`. -/
def all25 : Nat := 33554431

/-- Refutation proof-tree grammar for `r_4(F_5^2) <= 11` (exclusion budget `k_max = 13`). -/
inductive F5Cert where
  | tooManyOut : F5Cert
  | contra (l : Nat) : F5Cert
  | pack (ls : List Nat) : F5Cert
  | unit (x l : Nat) (nxt : F5Cert) : F5Cert
  | branch (x : Nat) (tIn tOut : F5Cert) : F5Cert

/-- Verify a disjoint line-packing lower bound on additional excluded points. -/
def checkF5Pack (outM used acc : Nat) : List Nat → Bool
  | [] => acc > 13
  | l :: rest =>
      if l < 30 then
        let oc := lineBitCount l outM
        if oc < 2 then
          let rem := lineMask l &&& (all25 ^^^ outM)
          if (rem &&& used) == 0 then
            checkF5Pack outM (used ||| rem) (acc + (2 - oc)) rest
          else false
        else false
      else false

/-- Pure-kernel verifier for `F5Cert` refuting `|A| >= 12` (`|out| <= 13`). -/
def verifyF5Cert : F5Cert → Nat → Nat → Nat → Bool
  | .tooManyOut, _, _, outCnt => outCnt > 13
  | .contra l, inM, _, _ => l < 30 && lineBitCount l inM ≥ 4
  | .pack ls, _, outM, outCnt => checkF5Pack outM 0 outCnt ls
  | .unit x l nxt, inM, outM, outCnt =>
      x < 25 && !hasBit inM x && !hasBit outM x &&
      l < 30 && hasBit (lineMask l) x && lineBitCount l inM ≥ 3 &&
      verifyF5Cert nxt inM (setBit outM x) (outCnt + 1)
  | .branch x tIn tOut, inM, outM, outCnt =>
      x < 25 && !hasBit inM x && !hasBit outM x &&
      verifyF5Cert tIn (setBit inM x) outM outCnt &&
      verifyF5Cert tOut inM (setBit outM x) (outCnt + 1)

/-- Exact 11-point 4-AP-free witness in `F_5^2` (`{0, ..., 24}` via `5*x + y`). -/
def witness_F5_sq : List Nat := [0, 1, 2, 5, 6, 7, 10, 11, 13, 17, 18]

/-- Boolean indicator of `witness_F5_sq` as a subset of `Fin 2 -> Fin 5`. -/
def witnessFn_F5_sq (v : Fin 2 → Fin 5) : Bool :=
  witness_F5_sq.contains (idxOfPair (pairOfVec2 v))

/-- Exact 3-point 4-AP-free witness in `F_5^1`: `{0, 1, 2}`. -/
def witnessFn_F5_1 (v : Fin 1 → Fin 5) : Bool :=
  (v 0).val < 3

/-- Proved 2,787-node refutation certificate for `r_4(F_5^2) <= 11` with `AGL(2, 5)` init `{0, 1, 5}`. -/
def cert_F5_sq : F5Cert :=
  (.branch 2 (.unit 3 0 (.unit 4 0 (.branch 10 (.unit 15 5 (.unit 20 5 (.branch 24 (.unit 8 16 (.unit 17 16 (.unit 13 22 (.unit 16 22 (.branch 6 (.unit 12 10 (.unit 18 10 (.unit 19 27 (.unit 23 27 (.branch 7 (.unit 9 1 (.pack [6])) (.pack [6])))))) (.branch 18 (.unit 12 10 (.unit 14 26 (.unit 22 26 (.branch 7 (.unit 21 24 (.pack [17])) (.pack [17]))))) (.branch 14 (.unit 22 26 (.branch 19 (.unit 9 9 (.unit 23 27 (.pack [2]))) (.branch 12 (.unit 11 2 (.pack [15])) (.pack [15])))) (.branch 19 (.unit 23 27 (.branch 12 (.unit 21 18 (.pack [7])) (.pack [20]))) (.branch 12 (.branch 22 (.unit 7 7 (.pack [4])) (.pack [21])) (.pack [4])))))))))) (.branch 6 (.unit 19 27 (.unit 23 27 (.branch 8 (.unit 7 1 (.unit 9 1 (.unit 17 16 (.branch 11 (.unit 16 6 (.unit 21 6 (.unit 22 20 (.pack [2])))) (.branch 14 (.unit 21 12 (.unit 18 26 (.unit 22 26 .tooManyOut))) (.branch 16 (.unit 21 6 (.unit 13 22 .tooManyOut)) (.pack [10]))))))) (.branch 16 (.unit 11 6 (.unit 21 6 (.unit 13 22 (.branch 14 (.unit 7 15 (.unit 18 26 (.unit 22 26 .tooManyOut))) (.pack [7]))))) (.branch 18 (.unit 12 10 (.unit 14 26 (.unit 22 26 (.pack [25])))) (.branch 7 (.unit 9 1 (.pack [6, 7])) (.pack [25, 26]))))))) (.branch 14 (.unit 18 26 (.unit 22 26 (.branch 13 (.unit 11 2 (.unit 12 2 (.unit 16 22 (.pack [25, 27])))) (.branch 23 (.unit 7 15 (.unit 16 15 (.unit 19 27 (.pack [12, 14])))) (.branch 8 (.unit 21 12 (.unit 17 16 (.pack [1, 2]))) (.branch 16 (.unit 7 15 (.pack [2, 25])) (.pack [2, 25]))))))) (.branch 8 (.unit 17 16 (.branch 19 (.unit 11 20 (.unit 22 20 (.unit 23 27 (.branch 7 (.unit 9 1 (.unit 13 11 (.pack [18]))) (.branch 13 (.unit 16 22 (.pack [18])) (.pack [18])))))) (.branch 22 (.unit 11 20 (.unit 18 26 (.branch 7 (.unit 9 1 (.unit 12 7 (.pack [15]))) (.pack [21, 22])))) (.branch 7 (.unit 9 1 (.branch 16 (.unit 23 15 (.unit 13 22 (.pack [6]))) (.branch 18 (.unit 21 24 (.pack [2])) (.pack [2])))) (.branch 13 (.unit 16 22 (.branch 9 (.unit 21 25 (.pack [2])) (.pack [2]))) (.branch 9 (.branch 11 (.unit 18 17 (.pack [6])) (.pack [21])) (.pack [6]))))))) (.branch 13 (.unit 16 22 (.branch 17 (.unit 9 25 (.unit 21 25 (.branch 7 (.unit 12 7 (.unit 22 7 (.unit 19 11 .tooManyOut))) (.pack [26, 27])))) (.branch 19 (.unit 7 11 (.unit 23 27 (.pack [17, 18]))) (.branch 9 (.unit 21 25 (.pack [2, 26])) (.pack [2, 26]))))) (.branch 18 (.unit 22 26 (.branch 7 (.unit 21 24 (.branch 23 (.unit 16 15 (.unit 19 27 (.pack [7]))) (.branch 9 (.unit 11 17 (.pack [3])) (.pack [3])))) (.branch 9 (.unit 11 17 (.pack [25, 27])) (.branch 19 (.unit 23 27 (.pack [3])) (.pack [6]))))) (.branch 19 (.unit 23 27 (.pack [6, 7])) (.pack [6, 7])))))))))) (.branch 13 (.unit 16 22 (.unit 24 22 (.branch 20 (.unit 15 5 (.unit 7 11 (.unit 19 11 (.branch 9 (.unit 11 17 (.unit 18 17 (.unit 17 25 (.unit 21 25 (.branch 6 (.unit 8 1 (.pack [21])) (.pack [21])))))) (.branch 18 (.unit 11 17 (.unit 14 26 (.unit 22 26 (.branch 6 (.unit 12 10 (.pack [8])) (.pack [8]))))) (.branch 14 (.unit 22 26 (.branch 17 (.unit 6 23 (.unit 21 25 (.pack [2]))) (.branch 11 (.unit 12 2 (.pack [6])) (.pack [12])))) (.branch 17 (.unit 21 25 (.branch 11 (.unit 23 14 (.pack [7])) (.pack [7]))) (.branch 11 (.branch 21 (.unit 6 6 (.pack [4])) (.pack [20])) (.pack [4]))))))))) (.branch 9 (.unit 17 25 (.unit 21 25 (.branch 7 (.unit 6 1 (.unit 8 1 (.unit 19 11 (.branch 12 (.unit 22 7 (.unit 15 21 (.unit 23 21 .tooManyOut))) (.pack [15, 17]))))) (.branch 18 (.unit 11 17 (.unit 14 26 (.unit 22 26 (.pack [21])))) (.pack [20, 21]))))) (.branch 14 (.unit 18 26 (.unit 22 26 (.branch 21 (.unit 8 12 (.unit 15 12 (.unit 17 25 (.pack [15, 18])))) (.branch 7 (.unit 19 11 (.unit 23 15 (.pack [1, 2]))) (.branch 15 (.unit 8 12 (.pack [2, 27])) (.pack [2, 27])))))) (.branch 7 (.unit 19 11 (.branch 17 (.unit 12 7 (.unit 22 7 (.unit 21 25 (.branch 8 (.unit 6 1 (.pack [8])) (.pack [14]))))) (.branch 22 (.unit 12 7 (.unit 18 26 (.branch 6 (.unit 8 1 (.unit 15 19 .tooManyOut)) (.pack [12])))) (.branch 6 (.unit 8 1 (.branch 12 (.unit 18 10 (.pack [6])) (.pack [6]))) (.branch 8 (.branch 15 (.unit 21 12 (.pack [8])) (.pack [8])) (.pack [21])))))) (.branch 17 (.unit 21 25 (.branch 22 (.unit 12 7 (.unit 18 26 (.pack [20]))) (.branch 11 (.unit 23 14 (.branch 8 (.unit 19 20 (.pack [10])) (.pack [3]))) (.branch 8 (.branch 18 (.unit 23 8 (.pack [3])) (.pack [21])) (.pack [3]))))) (.branch 18 (.unit 22 26 (.branch 6 (.unit 12 10 (.pack [6, 8])) (.pack [20, 21]))) (.pack [20, 21]))))))))) (.branch 14 (.unit 18 26 (.unit 22 26 (.branch 15 (.unit 20 5 (.unit 8 12 (.unit 21 12 (.branch 23 (.unit 7 15 (.unit 16 15 (.unit 9 21 (.unit 12 21 (.pack [14]))))) (.branch 16 (.unit 7 15 (.unit 24 22 (.branch 6 (.unit 11 6 (.pack [3])) (.pack [3])))) (.branch 9 (.unit 12 21 (.branch 7 (.unit 6 1 (.pack [9])) (.pack [9]))) (.branch 7 (.branch 12 (.unit 17 7 (.pack [10])) (.pack [28])) (.pack [10])))))))) (.branch 16 (.unit 7 15 (.unit 23 15 (.unit 24 22 (.branch 21 (.unit 6 6 (.unit 11 6 (.unit 8 12 (.pack [18])))) (.branch 6 (.unit 11 6 (.branch 8 (.unit 9 1 (.pack [23])) (.pack [23]))) (.branch 8 (.branch 11 (.unit 19 20 (.pack [17])) (.pack [29])) (.pack [17]))))))) (.branch 7 (.unit 23 15 (.branch 8 (.unit 6 1 (.unit 9 1 (.unit 21 12 (.pack [7, 20])))) (.branch 20 (.unit 19 11 (.branch 6 (.unit 9 1 (.unit 17 23 (.pack [6]))) (.branch 9 (.unit 11 17 (.pack [7])) (.pack [7])))) (.pack [6, 7, 9])))) (.branch 8 (.unit 21 12 (.branch 24 (.unit 17 16 (.branch 6 (.unit 9 1 (.unit 12 10 (.pack [20]))) (.pack [20, 21]))) (.pack [20, 21, 23]))) (.branch 20 (.branch 6 (.unit 17 23 (.branch 11 (.unit 21 6 (.unit 9 17 (.pack [10]))) (.branch 19 (.unit 23 27 (.pack [9])) (.pack [4])))) (.branch 9 (.unit 11 17 (.branch 17 (.unit 21 25 (.pack [9])) (.pack [4]))) (.branch 11 (.branch 17 (.unit 23 14 (.pack [18])) (.pack [4])) (.pack [4])))) (.branch 21 (.branch 6 (.unit 11 6 (.pack [25, 27])) (.pack [9, 14])) (.pack [10, 14]))))))))) (.branch 15 (.unit 20 5 (.branch 9 (.unit 12 21 (.unit 23 21 (.branch 8 (.unit 6 1 (.unit 7 1 (.unit 21 12 (.pack [20, 22])))) (.branch 18 (.unit 11 17 (.unit 22 26 (.pack [1, 3]))) (.branch 21 (.unit 17 25 (.branch 6 (.unit 7 1 (.unit 11 6 (.unit 16 6 .tooManyOut))) (.pack [20, 22]))) (.branch 6 (.unit 7 1 (.pack [20, 22])) (.pack [20, 22]))))))) (.branch 8 (.unit 21 12 (.branch 22 (.unit 11 20 (.unit 19 20 (.unit 18 26 (.branch 7 (.unit 6 1 (.unit 12 7 (.unit 17 7 .tooManyOut))) (.pack [21, 22]))))) (.branch 24 (.unit 17 16 (.unit 16 22 (.branch 6 (.unit 7 1 (.unit 12 10 (.unit 18 10 .tooManyOut))) (.pack [20, 21])))) (.branch 6 (.unit 7 1 (.branch 11 (.unit 16 6 (.unit 19 20 (.pack [10, 14]))) (.pack [3]))) (.branch 11 (.unit 19 20 (.branch 23 (.unit 17 14 (.unit 12 21 .tooManyOut)) (.pack [3]))) (.pack [3])))))) (.branch 12 (.unit 23 21 (.branch 18 (.unit 6 10 (.unit 24 10 (.unit 22 26 (.pack [3])))) (.pack [6, 7]))) (.branch 16 (.unit 24 22 (.branch 18 (.unit 17 3 (.unit 19 3 (.unit 22 26 (.pack [6])))) (.pack [6, 7]))) (.branch 18 (.unit 22 26 (.branch 24 (.unit 6 10 (.branch 11 (.unit 7 28 (.pack [3])) (.pack [3]))) (.pack [3, 6]))) (.branch 21 (.branch 6 (.unit 11 6 (.branch 19 (.unit 23 27 (.pack [7])) (.pack [4]))) (.branch 11 (.branch 17 (.unit 23 14 (.pack [7])) (.pack [4])) (.pack [4]))) (.pack [27, 28])))))))) (.branch 16 (.unit 24 22 (.branch 6 (.unit 11 6 (.unit 21 6 (.branch 7 (.unit 8 1 (.unit 9 1 (.unit 23 15 (.pack [7])))) (.branch 18 (.unit 12 10 (.unit 22 26 (.pack [1, 3]))) (.branch 23 (.unit 19 27 (.pack [1, 7])) (.pack [1, 7])))))) (.branch 7 (.unit 23 15 (.branch 22 (.unit 12 7 (.unit 17 7 (.unit 18 26 (.pack [20])))) (.branch 20 (.unit 19 11 (.branch 9 (.unit 8 1 (.unit 11 17 (.unit 18 17 .tooManyOut))) (.pack [6, 7]))) (.branch 8 (.unit 9 1 (.pack [6, 7])) (.pack [6, 7]))))) (.branch 11 (.unit 21 6 (.branch 18 (.unit 9 17 (.unit 20 17 (.unit 22 26 (.pack [3])))) (.pack [20, 21]))) (.branch 18 (.unit 22 26 (.branch 20 (.unit 9 17 (.branch 12 (.unit 8 29 (.pack [3])) (.pack [3]))) (.pack [3, 21]))) (.branch 20 (.branch 8 (.unit 12 29 (.branch 19 (.unit 22 20 (.pack [25])) (.pack [4]))) (.branch 9 (.branch 12 (.unit 23 21 (.pack [7])) (.pack [4])) (.pack [4]))) (.pack [20, 21]))))))) (.branch 18 (.unit 22 26 (.branch 20 (.unit 9 17 (.unit 11 17 (.branch 24 (.unit 6 10 (.unit 12 10 (.branch 7 (.unit 19 11 (.pack [4])) (.pack [4])))) (.branch 6 (.unit 12 10 (.branch 7 (.unit 8 1 (.unit 19 11 .tooManyOut)) (.pack [27]))) (.branch 7 (.unit 19 11 (.pack [7])) (.pack [18])))))) (.branch 24 (.unit 6 10 (.unit 12 10 (.branch 8 (.unit 17 16 (.branch 9 (.unit 7 1 (.unit 11 17 .tooManyOut)) (.pack [20]))) (.branch 9 (.unit 11 17 (.pack [25])) (.pack [14]))))) (.branch 6 (.unit 12 10 (.branch 9 (.unit 7 1 (.unit 8 1 (.unit 11 17 .tooManyOut))) (.branch 11 (.unit 21 6 (.pack [1])) (.pack [1])))) (.branch 9 (.unit 11 17 (.branch 12 (.unit 23 21 (.pack [1])) (.pack [1]))) (.pack [7, 20])))))) (.branch 20 (.branch 7 (.unit 19 11 (.branch 9 (.unit 6 1 (.unit 8 1 (.unit 11 17 (.pack [4])))) (.branch 22 (.unit 12 7 (.unit 17 7 (.pack [1, 4]))) (.branch 6 (.unit 8 1 (.pack [6, 7])) (.pack [4, 7]))))) (.branch 9 (.unit 11 17 (.branch 6 (.unit 8 1 (.branch 12 (.unit 24 10 (.unit 23 21 (.pack [7]))) (.pack [4]))) (.branch 12 (.unit 23 21 (.pack [16, 18])) (.pack [4])))) (.branch 11 (.branch 19 (.unit 8 20 (.unit 22 20 (.pack [10, 14]))) (.branch 22 (.unit 8 20 (.pack [4])) (.pack [10, 14]))) (.branch 19 (.branch 22 (.unit 8 20 (.pack [4])) (.pack [16, 18])) (.pack [4]))))) (.branch 22 (.branch 7 (.unit 12 7 (.unit 17 7 (.pack [1, 4]))) (.branch 8 (.unit 11 20 (.unit 19 20 (.pack [1, 4]))) (.branch 11 (.unit 19 20 (.pack [6, 7])) (.pack [25, 27])))) (.branch 24 (.branch 6 (.unit 12 10 (.branch 8 (.unit 7 1 (.unit 9 1 (.unit 17 16 .tooManyOut))) (.pack [25, 27]))) (.branch 8 (.unit 17 16 (.pack [20, 21])) (.branch 12 (.branch 17 (.unit 7 7 (.pack [14])) (.pack [18])) (.pack [14])))) (.branch 6 (.branch 7 (.unit 8 1 (.unit 9 1 (.pack [6, 7]))) (.pack [20, 21])) (.pack [20, 21]))))))))))))) (.branch 10 (.unit 15 5 (.unit 20 5 (.branch 8 (.unit 17 16 (.unit 24 16 (.branch 22 (.unit 11 20 (.unit 19 20 (.unit 14 26 (.unit 18 26 (.branch 9 (.unit 6 1 (.unit 7 1 (.unit 3 13 (.unit 16 13 (.pack [21]))))) (.branch 3 (.unit 4 0 (.unit 16 13 (.branch 6 (.unit 7 1 (.pack [8])) (.pack [8])))) (.branch 6 (.unit 7 1 (.branch 4 (.unit 13 19 (.pack [6])) (.pack [6]))) (.branch 4 (.branch 7 (.unit 21 24 (.pack [15])) (.pack [29])) (.pack [15]))))))))) (.branch 6 (.unit 7 1 (.unit 9 1 (.branch 11 (.unit 16 6 (.unit 21 6 (.unit 19 20 (.pack [0, 2])))) (.branch 18 (.unit 12 10 (.unit 14 26 (.pack [6, 8]))) (.branch 19 (.unit 23 27 (.branch 3 (.unit 4 0 (.unit 12 18 (.unit 21 18 .tooManyOut))) (.pack [2, 6]))) (.branch 3 (.unit 4 0 (.pack [6, 8])) (.pack [2, 6]))))))) (.branch 3 (.unit 4 0 (.branch 18 (.unit 13 8 (.unit 23 8 (.unit 14 26 (.branch 19 (.unit 12 18 (.unit 21 18 (.unit 11 20 .tooManyOut))) (.pack [1, 6]))))) (.branch 19 (.unit 12 18 (.unit 21 18 (.unit 11 20 (.pack [11, 13])))) (.branch 9 (.unit 7 1 (.unit 16 13 (.pack [2]))) (.pack [15, 18]))))) (.branch 7 (.unit 9 1 (.branch 14 (.unit 16 15 (.unit 23 15 (.unit 18 26 (.pack [2])))) (.branch 4 (.unit 18 24 (.unit 21 24 (.pack [11, 14]))) (.branch 19 (.unit 13 11 (.unit 11 20 (.pack [15, 18]))) (.pack [6, 8]))))) (.branch 11 (.unit 19 20 (.branch 14 (.unit 12 2 (.unit 13 2 (.unit 18 26 (.pack [6])))) (.branch 4 (.unit 23 14 (.pack [25, 29])) (.pack [6, 8])))) (.branch 14 (.unit 18 26 (.branch 12 (.unit 13 2 (.pack [15, 18])) (.branch 16 (.unit 23 15 (.pack [9])) (.pack [9])))) (.branch 4 (.branch 18 (.unit 21 24 (.branch 12 (.unit 16 29 (.pack [8])) (.pack [8]))) (.pack [25, 29])) (.pack [8, 18])))))))))) (.branch 14 (.unit 18 26 (.unit 22 26 (.branch 7 (.unit 16 15 (.unit 23 15 (.branch 13 (.unit 11 2 (.unit 12 2 (.unit 19 11 (.branch 9 (.unit 6 1 (.unit 17 25 (.unit 21 25 .tooManyOut))) (.pack [23, 24]))))) (.branch 4 (.unit 3 0 (.unit 21 24 (.branch 9 (.unit 6 1 (.unit 19 9 (.unit 24 9 .tooManyOut))) (.pack [10, 14])))) (.branch 6 (.unit 9 1 (.pack [16, 18])) (.pack [16, 18])))))) (.branch 11 (.unit 12 2 (.unit 13 2 (.branch 4 (.unit 3 0 (.unit 17 14 (.unit 23 14 (.pack [6, 9])))) (.branch 16 (.unit 6 6 (.unit 21 6 (.unit 23 15 (.pack [9])))) (.branch 17 (.unit 23 14 (.unit 24 16 (.pack [6]))) (.pack [6, 9])))))) (.branch 3 (.unit 4 0 (.branch 12 (.unit 13 2 (.unit 19 18 (.unit 21 18 (.pack [10, 13])))) (.branch 16 (.unit 9 13 (.unit 23 15 (.pack [16, 18]))) (.pack [25, 27])))) (.branch 12 (.unit 13 2 (.branch 23 (.unit 16 15 (.unit 9 21 (.pack [10, 14]))) (.pack [6, 9]))) (.branch 16 (.unit 23 15 (.pack [6, 9])) (.pack [25, 27])))))))) (.branch 3 (.unit 4 0 (.branch 22 (.unit 9 13 (.unit 16 13 (.unit 18 26 (.branch 19 (.unit 12 18 (.unit 21 18 (.unit 11 20 (.branch 6 (.unit 23 27 (.pack [11])) (.pack [11]))))) (.branch 12 (.unit 21 18 (.branch 17 (.unit 7 7 (.unit 24 16 (.pack [2]))) (.branch 11 (.unit 13 2 (.pack [10])) (.pack [10])))) (.branch 17 (.unit 24 16 (.branch 11 (.unit 23 14 (.pack [6])) (.pack [25]))) (.branch 11 (.branch 21 (.unit 6 6 (.pack [4])) (.pack [28])) (.pack [4])))))))) (.branch 12 (.unit 19 18 (.unit 21 18 (.branch 24 (.unit 6 10 (.unit 18 10 (.unit 17 16 (.pack [21, 22])))) (.branch 9 (.unit 16 13 (.unit 23 21 (.pack [1, 2]))) (.branch 18 (.unit 6 10 (.pack [2, 15])) (.pack [2, 15])))))) (.branch 9 (.unit 16 13 (.branch 17 (.unit 24 16 (.unit 13 25 (.unit 21 25 (.branch 6 (.unit 7 1 (.pack [14])) (.pack [14]))))) (.branch 21 (.unit 19 18 (.unit 13 25 (.branch 6 (.unit 7 1 (.unit 11 6 .tooManyOut)) (.pack [24])))) (.branch 6 (.unit 7 1 (.branch 18 (.unit 24 10 (.pack [8])) (.pack [27]))) (.branch 7 (.branch 13 (.unit 19 11 (.pack [8])) (.pack [28])) (.pack [8])))))) (.branch 17 (.unit 24 16 (.branch 21 (.unit 19 18 (.unit 13 25 (.pack [6]))) (.branch 11 (.unit 23 14 (.branch 6 (.unit 16 6 (.pack [11])) (.pack [3]))) (.branch 6 (.branch 19 (.unit 23 27 (.pack [3])) (.pack [8])) (.pack [3]))))) (.branch 19 (.unit 21 18 (.branch 6 (.unit 23 27 (.pack [10, 11])) (.branch 7 (.unit 13 11 (.pack [15])) (.pack [8])))) (.pack [6, 8]))))))) (.branch 17 (.unit 24 16 (.branch 4 (.unit 11 14 (.unit 23 14 (.branch 21 (.unit 7 24 (.unit 18 24 (.unit 9 25 (.unit 13 25 (.pack [6]))))) (.branch 18 (.unit 7 24 (.unit 22 26 (.branch 6 (.unit 12 10 (.pack [3])) (.pack [3])))) (.branch 9 (.unit 13 25 (.branch 7 (.unit 6 1 (.pack [7])) (.pack [13]))) (.branch 7 (.branch 13 (.unit 19 11 (.pack [7])) (.pack [7])) (.pack [19]))))))) (.branch 9 (.unit 13 25 (.unit 21 25 (.branch 22 (.unit 16 13 (.unit 18 26 (.pack [20, 21]))) (.branch 23 (.unit 11 14 (.unit 12 21 (.pack [1, 3]))) (.pack [1, 3]))))) (.branch 11 (.unit 23 14 (.branch 21 (.unit 6 6 (.unit 16 6 (.unit 13 25 (.pack [7])))) (.branch 22 (.unit 19 20 (.unit 18 26 (.pack [2]))) (.pack [2, 3])))) (.branch 13 (.unit 21 25 (.branch 7 (.unit 19 11 (.branch 22 (.unit 12 7 (.unit 18 26 .tooManyOut)) (.pack [10]))) (.pack [26, 27]))) (.branch 18 (.unit 22 26 (.pack [15, 18])) (.pack [6, 7]))))))) (.branch 18 (.unit 22 26 (.branch 4 (.unit 7 24 (.unit 21 24 (.branch 24 (.unit 6 10 (.unit 12 10 (.branch 9 (.unit 19 9 (.pack [14])) (.pack [14])))) (.branch 6 (.unit 12 10 (.branch 11 (.unit 16 6 (.unit 23 14 .tooManyOut)) (.pack [27]))) (.branch 11 (.unit 23 14 (.pack [2])) (.pack [21])))))) (.branch 24 (.unit 6 10 (.unit 12 10 (.branch 7 (.unit 21 24 (.branch 13 (.unit 19 11 (.unit 16 22 .tooManyOut)) (.pack [15]))) (.branch 13 (.unit 16 22 (.pack [25])) (.pack [6]))))) (.branch 6 (.unit 12 10 (.branch 21 (.unit 11 6 (.unit 16 6 (.unit 7 24 .tooManyOut))) (.branch 7 (.unit 9 1 (.pack [6])) (.pack [6])))) (.branch 7 (.unit 21 24 (.pack [2, 15])) (.branch 12 (.branch 21 (.unit 19 18 (.pack [2])) (.pack [2])) (.pack [6]))))))) (.branch 4 (.branch 7 (.unit 21 24 (.branch 23 (.unit 11 14 (.unit 16 15 (.branch 6 (.unit 9 1 (.unit 19 27 (.pack [10]))) (.branch 9 (.unit 12 21 (.pack [9])) (.pack [11]))))) (.branch 6 (.unit 9 1 (.branch 13 (.unit 19 11 (.unit 22 19 (.pack [2]))) (.branch 11 (.unit 16 6 (.pack [10])) (.pack [10])))) (.branch 13 (.unit 19 11 (.branch 11 (.unit 12 2 (.pack [13])) (.pack [13]))) (.branch 9 (.branch 16 (.unit 22 13 (.pack [9])) (.pack [9])) (.pack [20])))))) (.branch 11 (.unit 23 14 (.branch 21 (.unit 6 6 (.unit 16 6 (.pack [2, 9]))) (.branch 22 (.unit 19 20 (.pack [10, 13])) (.pack [6, 9])))) (.branch 21 (.branch 6 (.unit 16 6 (.branch 12 (.unit 24 10 (.unit 19 18 (.pack [19]))) (.pack [25, 27]))) (.branch 9 (.unit 13 25 (.branch 12 (.unit 19 18 (.unit 23 21 .tooManyOut)) (.pack [4]))) (.branch 12 (.unit 19 18 (.pack [4])) (.pack [4])))) (.branch 22 (.branch 6 (.unit 13 19 (.pack [10, 13])) (.pack [21, 22])) (.pack [21, 22]))))) (.branch 22 (.branch 9 (.unit 16 13 (.branch 6 (.unit 7 1 (.branch 11 (.unit 21 6 (.unit 19 20 (.pack [2]))) (.pack [25, 27]))) (.branch 11 (.unit 19 20 (.pack [2, 4])) (.pack [4, 11])))) (.branch 11 (.unit 19 20 (.branch 16 (.unit 6 6 (.unit 21 6 (.pack [2]))) (.pack [2, 4]))) (.branch 16 (.branch 24 (.unit 13 22 (.pack [15, 18])) (.pack [15, 18])) (.pack [10, 11])))) (.branch 24 (.branch 6 (.unit 12 10 (.branch 16 (.unit 11 6 (.unit 21 6 (.unit 13 22 .tooManyOut))) (.pack [25, 27]))) (.branch 13 (.unit 16 22 (.branch 12 (.unit 11 2 (.pack [11])) (.pack [11]))) (.pack [15, 18]))) (.branch 6 (.branch 11 (.unit 16 6 (.unit 21 6 (.pack [1, 2]))) (.pack [15, 18])) (.pack [15, 18])))))))))))) (.branch 14 (.unit 18 26 (.unit 22 26 (.branch 7 (.unit 16 15 (.unit 23 15 (.branch 20 (.unit 15 5 (.unit 13 11 (.unit 19 11 (.branch 6 (.unit 8 1 (.unit 9 1 (.unit 3 23 (.unit 17 23 (.pack [6]))))) (.branch 3 (.unit 4 0 (.unit 17 23 (.branch 8 (.unit 9 1 (.pack [18])) (.pack [18])))) (.branch 8 (.unit 9 1 (.branch 4 (.unit 12 29 (.pack [14])) (.pack [16]))) (.branch 4 (.branch 9 (.unit 24 9 (.pack [14])) (.pack [14])) (.pack [25])))))))) (.branch 6 (.unit 8 1 (.unit 9 1 (.branch 3 (.unit 4 0 (.unit 17 23 (.branch 11 (.unit 21 6 (.unit 15 28 (.unit 24 28 .tooManyOut))) (.pack [10, 11])))) (.branch 11 (.unit 21 6 (.pack [10, 11, 14])) (.branch 12 (.unit 24 10 (.pack [18, 19])) (.pack [9, 25])))))) (.branch 3 (.unit 4 0 (.branch 19 (.unit 13 11 (.unit 12 18 (.unit 21 18 (.pack [28])))) (.pack [25, 28]))) (.branch 8 (.unit 9 1 (.branch 19 (.unit 13 11 (.unit 11 20 (.pack [16, 18]))) (.branch 15 (.unit 21 12 (.pack [2, 16])) (.pack [2, 16])))) (.branch 13 (.unit 19 11 (.pack [25, 28])) (.branch 4 (.branch 9 (.unit 19 9 (.unit 24 9 (.pack [14]))) (.branch 19 (.unit 24 9 (.pack [14])) (.pack [14]))) (.pack [25, 28]))))))))) (.branch 3 (.unit 4 0 (.branch 20 (.unit 15 5 (.unit 6 23 (.unit 17 23 (.branch 19 (.unit 13 11 (.unit 12 18 (.unit 21 18 (.branch 8 (.unit 11 20 (.pack [9])) (.pack [9]))))) (.branch 12 (.unit 21 18 (.branch 16 (.unit 23 15 (.unit 8 29 (.pack [2]))) (.branch 13 (.unit 11 2 (.pack [8])) (.pack [21])))) (.branch 16 (.unit 23 15 (.branch 13 (.unit 24 22 (.pack [6])) (.pack [6]))) (.branch 13 (.branch 21 (.unit 9 25 (.pack [4])) (.pack [8])) (.pack [4])))))))) (.branch 12 (.unit 19 18 (.unit 21 18 (.branch 23 (.unit 16 15 (.unit 9 21 (.unit 15 21 (.pack [10, 14])))) (.branch 6 (.unit 24 10 (.unit 17 23 (.pack [1, 2]))) (.branch 15 (.unit 9 21 (.pack [2, 16])) (.pack [2, 16])))))) (.branch 6 (.unit 17 23 (.branch 16 (.unit 11 6 (.unit 21 6 (.unit 23 15 (.branch 9 (.unit 8 1 (.pack [9])) (.pack [22]))))) (.branch 21 (.unit 11 6 (.unit 19 18 (.branch 8 (.unit 9 1 (.unit 15 12 .tooManyOut)) (.pack [21])))) (.branch 8 (.unit 9 1 (.branch 11 (.unit 19 20 (.pack [8])) (.pack [8]))) (.branch 9 (.branch 15 (.unit 23 21 (.pack [9])) (.pack [9])) (.pack [28])))))) (.branch 16 (.unit 23 15 (.branch 21 (.unit 11 6 (.unit 19 18 (.pack [25]))) (.branch 13 (.unit 24 22 (.branch 9 (.unit 17 25 (.pack [20])) (.pack [3]))) (.branch 9 (.branch 19 (.unit 24 9 (.pack [3])) (.pack [16])) (.pack [3]))))) (.branch 19 (.unit 21 18 (.branch 8 (.unit 11 20 (.pack [8, 9])) (.pack [25, 28]))) (.pack [25, 28]))))))) (.branch 15 (.unit 20 5 (.branch 23 (.unit 16 15 (.unit 9 21 (.unit 12 21 (.branch 4 (.unit 11 14 (.unit 17 14 (.branch 6 (.unit 13 19 (.pack [9])) (.pack [9])))) (.branch 8 (.unit 21 12 (.branch 11 (.unit 17 14 (.unit 19 20 .tooManyOut)) (.pack [16]))) (.branch 11 (.unit 17 14 (.pack [6])) (.pack [25]))))))) (.branch 8 (.unit 21 12 (.branch 9 (.unit 6 1 (.unit 12 21 (.branch 19 (.unit 4 9 (.unit 24 9 (.unit 11 20 .tooManyOut))) (.branch 17 (.unit 24 16 (.unit 13 25 .tooManyOut)) (.pack [9]))))) (.branch 11 (.unit 19 20 (.branch 17 (.unit 4 14 (.unit 24 16 (.pack [2]))) (.branch 6 (.unit 16 6 (.pack [2])) (.pack [2])))) (.branch 17 (.unit 24 16 (.branch 16 (.unit 19 3 (.pack [19])) (.pack [19]))) (.branch 4 (.branch 6 (.unit 13 19 (.pack [9])) (.pack [9])) (.pack [10])))))) (.branch 9 (.unit 12 21 (.pack [6, 9])) (.branch 4 (.branch 6 (.unit 13 19 (.pack [6, 9])) (.branch 11 (.unit 17 14 (.pack [6, 9])) (.branch 19 (.unit 24 9 (.pack [3])) (.pack [22])))) (.branch 12 (.branch 21 (.unit 19 18 (.pack [6])) (.pack [2, 3])) (.pack [6]))))))) (.branch 16 (.unit 23 15 (.branch 6 (.unit 11 6 (.unit 21 6 (.branch 24 (.unit 12 10 (.unit 13 22 (.pack [9]))) (.pack [25, 29])))) (.branch 11 (.unit 21 6 (.branch 13 (.unit 12 2 (.unit 24 22 (.pack [11, 14]))) (.branch 4 (.unit 17 14 (.pack [9])) (.pack [9, 29])))) (.pack [25, 29])))) (.branch 4 (.branch 23 (.unit 11 14 (.unit 17 14 (.branch 9 (.unit 19 9 (.unit 24 9 (.unit 12 21 (.pack [1])))) (.branch 19 (.unit 24 9 (.branch 12 (.unit 21 18 (.pack [11])) (.pack [11]))) (.branch 12 (.branch 20 (.unit 8 29 (.pack [4])) (.pack [10])) (.pack [4])))))) (.branch 9 (.unit 19 9 (.unit 24 9 (.pack [25, 29]))) (.branch 11 (.unit 17 14 (.branch 19 (.unit 24 9 (.unit 8 20 (.pack [2]))) (.branch 6 (.unit 21 6 (.pack [2])) (.pack [2])))) (.branch 19 (.unit 24 9 (.pack [25, 29])) (.pack [25, 29]))))) (.branch 20 (.branch 6 (.unit 17 23 (.branch 8 (.unit 9 1 (.branch 11 (.unit 21 6 (.unit 19 20 (.pack [2]))) (.pack [10, 11]))) (.branch 11 (.unit 21 6 (.pack [10, 11])) (.pack [10, 11])))) (.branch 13 (.unit 19 11 (.branch 17 (.unit 9 25 (.unit 21 25 (.pack [2]))) (.pack [2, 4]))) (.branch 17 (.branch 23 (.unit 11 14 (.pack [16, 18])) (.pack [16, 18])) (.pack [20, 21])))) (.branch 23 (.branch 9 (.unit 12 21 (.branch 17 (.unit 11 14 (.unit 13 25 (.unit 21 25 .tooManyOut))) (.pack [6, 9]))) (.branch 11 (.unit 17 14 (.branch 12 (.unit 13 2 (.pack [6])) (.pack [6]))) (.pack [16, 18]))) (.branch 6 (.branch 8 (.unit 9 1 (.pack [16, 18])) (.pack [6, 9])) (.pack [16, 18]))))))))))) (.branch 3 (.unit 4 0 (.branch 12 (.unit 19 18 (.unit 21 18 (.branch 15 (.unit 20 5 (.unit 9 21 (.unit 23 21 (.branch 24 (.unit 6 10 (.unit 18 10 (.unit 7 28 (.unit 11 28 (.pack [16]))))) (.branch 18 (.unit 6 10 (.unit 22 26 (.branch 7 (.unit 11 28 (.pack [3])) (.pack [3])))) (.branch 7 (.unit 11 28 (.branch 6 (.unit 8 1 (.pack [7])) (.pack [7]))) (.branch 6 (.branch 11 (.unit 16 6 (.pack [19])) (.pack [19])) (.pack [20])))))))) (.branch 18 (.unit 6 10 (.unit 24 10 (.unit 22 26 (.branch 23 (.unit 8 8 (.unit 13 8 (.unit 9 21 (.pack [14])))) (.branch 8 (.unit 13 8 (.branch 9 (.unit 7 1 (.pack [17])) (.pack [29]))) (.branch 9 (.branch 13 (.unit 17 25 (.pack [11])) (.pack [17])) (.pack [11]))))))) (.branch 6 (.unit 24 10 (.branch 9 (.unit 7 1 (.unit 8 1 (.unit 23 21 (.pack [6, 25])))) (.branch 20 (.unit 17 23 (.branch 7 (.unit 8 1 (.unit 13 11 (.pack [6]))) (.pack [6, 8]))) (.pack [6, 7, 8])))) (.branch 9 (.unit 23 21 (.branch 22 (.unit 16 13 (.branch 7 (.unit 8 1 (.unit 17 7 (.pack [11]))) (.branch 8 (.unit 11 20 (.pack [16])) (.pack [25])))) (.pack [25, 28, 29]))) (.branch 20 (.branch 7 (.unit 13 11 (.branch 16 (.unit 23 15 (.unit 8 29 (.pack [7]))) (.branch 17 (.unit 22 7 (.pack [14])) (.pack [4])))) (.branch 8 (.unit 16 29 (.branch 13 (.unit 23 8 (.pack [16])) (.pack [4]))) (.branch 13 (.branch 16 (.unit 24 22 (.pack [14])) (.pack [4])) (.pack [4])))) (.branch 22 (.branch 7 (.unit 17 7 (.pack [20, 22])) (.pack [20, 22])) (.pack [15, 16]))))))))) (.branch 15 (.unit 20 5 (.branch 7 (.unit 11 28 (.unit 24 28 (.branch 9 (.unit 6 1 (.unit 8 1 (.unit 23 21 (.pack [25, 26])))) (.branch 19 (.unit 13 11 (.unit 21 18 (.pack [1, 3]))) (.branch 23 (.unit 16 15 (.branch 8 (.unit 6 1 (.unit 13 8 (.unit 18 8 .tooManyOut))) (.pack [25, 26]))) (.branch 6 (.unit 8 1 (.pack [25, 26])) (.pack [25, 26]))))))) (.branch 9 (.unit 23 21 (.branch 21 (.unit 19 18 (.unit 13 25 (.unit 17 25 (.branch 6 (.unit 8 1 (.unit 11 6 (.unit 16 6 .tooManyOut))) (.pack [26, 28]))))) (.branch 22 (.unit 16 13 (.unit 18 26 (.branch 8 (.unit 6 1 (.unit 11 20 (.unit 19 20 .tooManyOut))) (.pack [25, 28])))) (.branch 6 (.unit 8 1 (.branch 11 (.unit 16 6 (.unit 24 28 (.pack [3]))) (.pack [3]))) (.branch 11 (.unit 24 28 (.pack [3])) (.pack [3])))))) (.branch 11 (.unit 24 28 (.branch 19 (.unit 21 18 (.unit 8 20 (.unit 22 20 (.pack [3])))) (.pack [6, 8]))) (.branch 18 (.unit 22 26 (.branch 19 (.unit 16 3 (.unit 17 3 (.unit 21 18 (.pack [8])))) (.pack [6, 8]))) (.branch 19 (.unit 21 18 (.branch 22 (.unit 8 20 (.branch 13 (.unit 6 19 (.pack [3])) (.pack [3]))) (.pack [3, 8]))) (.branch 21 (.branch 6 (.unit 16 6 (.pack [16, 19])) (.branch 13 (.unit 17 25 (.pack [4])) (.pack [4]))) (.pack [16, 19])))))))) (.branch 18 (.unit 22 26 (.branch 8 (.unit 13 8 (.unit 23 8 (.branch 6 (.unit 7 1 (.unit 9 1 (.unit 24 10 (.pack [6])))) (.branch 19 (.unit 21 18 (.unit 11 20 (.pack [1, 3]))) (.branch 24 (.unit 17 16 (.pack [1, 6])) (.pack [1, 6])))))) (.branch 6 (.unit 24 10 (.branch 21 (.unit 11 6 (.unit 16 6 (.unit 19 18 (.pack [25])))) (.branch 20 (.unit 17 23 (.branch 7 (.unit 9 1 (.unit 13 11 (.unit 19 11 .tooManyOut))) (.pack [6, 8]))) (.branch 7 (.unit 9 1 (.pack [6, 8])) (.pack [6, 8]))))) (.branch 13 (.unit 23 8 (.branch 19 (.unit 7 11 (.unit 20 11 (.unit 21 18 (.pack [3])))) (.pack [25, 28]))) (.branch 19 (.unit 21 18 (.branch 20 (.unit 7 11 (.branch 11 (.unit 9 17 (.pack [3])) (.pack [3]))) (.pack [3, 28]))) (.branch 20 (.branch 9 (.unit 11 17 (.branch 17 (.unit 21 25 (.pack [15])) (.pack [4]))) (.branch 7 (.branch 11 (.unit 24 28 (.pack [6])) (.pack [4])) (.pack [4]))) (.pack [25, 28]))))))) (.branch 19 (.unit 21 18 (.branch 20 (.unit 7 11 (.unit 13 11 (.branch 22 (.unit 8 20 (.unit 11 20 (.branch 6 (.unit 17 23 (.pack [4])) (.pack [4])))) (.branch 6 (.unit 17 23 (.branch 8 (.unit 9 1 (.unit 11 20 .tooManyOut)) (.pack [6]))) (.branch 8 (.unit 11 20 (.pack [16])) (.pack [14])))))) (.branch 22 (.unit 8 20 (.unit 11 20 (.branch 7 (.unit 13 11 (.branch 9 (.unit 6 1 (.unit 16 13 .tooManyOut)) (.pack [15]))) (.branch 9 (.unit 16 13 (.pack [25])) (.pack [22]))))) (.branch 7 (.unit 13 11 (.branch 8 (.unit 6 1 (.unit 9 1 (.unit 11 20 .tooManyOut))) (.branch 11 (.unit 24 28 (.pack [1])) (.pack [1])))) (.branch 8 (.unit 11 20 (.branch 13 (.unit 23 8 (.pack [1])) (.pack [1]))) (.pack [6, 25])))))) (.branch 20 (.branch 6 (.unit 17 23 (.branch 7 (.unit 8 1 (.unit 9 1 (.unit 13 11 (.pack [4])))) (.branch 21 (.unit 11 6 (.unit 16 6 (.pack [1, 4]))) (.branch 8 (.unit 9 1 (.pack [6, 8])) (.pack [4, 6]))))) (.branch 7 (.unit 13 11 (.branch 8 (.unit 9 1 (.branch 11 (.unit 22 20 (.unit 24 28 (.pack [6]))) (.pack [4]))) (.branch 11 (.unit 24 28 (.pack [13, 14])) (.pack [4])))) (.branch 13 (.branch 17 (.unit 9 25 (.unit 21 25 (.pack [20, 22]))) (.branch 21 (.unit 9 25 (.pack [4])) (.pack [20, 22]))) (.branch 17 (.branch 21 (.unit 9 25 (.pack [4])) (.pack [13, 14])) (.pack [4]))))) (.branch 21 (.branch 6 (.unit 11 6 (.unit 16 6 (.pack [1, 4]))) (.branch 9 (.unit 13 25 (.unit 17 25 (.pack [1, 4]))) (.branch 11 (.unit 16 6 (.pack [25, 28])) (.pack [15, 16])))) (.branch 22 (.branch 8 (.unit 11 20 (.branch 9 (.unit 6 1 (.unit 7 1 (.unit 16 13 .tooManyOut))) (.pack [15, 16]))) (.branch 9 (.unit 16 13 (.pack [25, 28])) (.branch 11 (.branch 16 (.unit 6 6 (.pack [14])) (.pack [14])) (.pack [15])))) (.branch 6 (.branch 7 (.unit 8 1 (.unit 9 1 (.pack [6]))) (.pack [6, 8])) (.pack [15, 16])))))))))) (.branch 15 (.unit 20 5 (.branch 9 (.unit 12 21 (.unit 23 21 (.branch 6 (.unit 7 1 (.unit 8 1 (.branch 13 (.unit 4 19 (.unit 22 19 (.unit 17 25 (.unit 21 25 (.pack [3]))))) (.branch 21 (.unit 11 6 (.unit 16 6 (.unit 17 25 (.pack [9])))) (.branch 18 (.unit 24 10 (.unit 22 26 (.pack [3]))) (.pack [6, 9])))))) (.branch 13 (.unit 17 25 (.unit 21 25 (.branch 7 (.unit 8 1 (.unit 19 11 (.pack [26, 28]))) (.pack [20, 22])))) (.branch 7 (.unit 8 1 (.branch 11 (.unit 24 28 (.branch 17 (.unit 4 14 (.unit 21 25 (.pack [3]))) (.pack [20, 24]))) (.branch 17 (.unit 21 25 (.pack [3])) (.branch 18 (.unit 22 26 (.pack [3])) (.pack [9]))))) (.branch 17 (.unit 21 25 (.branch 18 (.unit 16 3 (.unit 19 3 (.unit 22 26 .tooManyOut))) (.pack [20]))) (.branch 18 (.unit 22 26 (.pack [6, 9])) (.pack [6, 9])))))))) (.branch 12 (.unit 23 21 (.branch 18 (.unit 6 10 (.unit 24 10 (.unit 22 26 (.branch 19 (.unit 16 3 (.unit 17 3 (.unit 21 18 (.pack [11])))) (.branch 16 (.unit 17 3 (.branch 4 (.unit 8 29 (.pack [6])) (.pack [6]))) (.branch 4 (.branch 17 (.unit 11 14 (.pack [24])) (.pack [24])) (.pack [25]))))))) (.branch 6 (.unit 24 10 (.branch 21 (.unit 11 6 (.unit 16 6 (.unit 19 18 (.pack [19])))) (.branch 4 (.unit 13 19 (.unit 22 19 (.pack [1, 3]))) (.branch 22 (.unit 13 19 (.pack [1, 3])) (.pack [1, 3]))))) (.branch 19 (.unit 21 18 (.branch 22 (.unit 8 20 (.unit 11 20 (.branch 7 (.unit 17 7 (.unit 13 11 .tooManyOut)) (.pack [3])))) (.branch 7 (.unit 13 11 (.pack [28, 29])) (.pack [20, 22])))) (.branch 4 (.branch 22 (.unit 13 19 (.branch 8 (.unit 11 20 (.unit 16 29 (.pack [7]))) (.pack [6, 7]))) (.pack [25, 28, 29])) (.branch 21 (.branch 11 (.unit 16 6 (.pack [25, 28])) (.pack [7, 22])) (.pack [20, 22]))))))) (.branch 18 (.unit 22 26 (.branch 16 (.unit 17 3 (.unit 19 3 (.branch 6 (.unit 11 6 (.unit 21 6 (.unit 24 10 (.pack [1])))) (.branch 23 (.unit 7 15 (.pack [6, 8])) (.pack [22, 24]))))) (.branch 6 (.unit 24 10 (.branch 4 (.unit 13 19 (.branch 11 (.unit 21 6 (.unit 17 14 (.unit 23 14 .tooManyOut))) (.pack [1, 3]))) (.branch 7 (.unit 8 1 (.pack [11, 14])) (.pack [6, 8])))) (.branch 17 (.unit 19 3 (.branch 4 (.unit 11 14 (.unit 23 14 (.pack [16]))) (.pack [25, 28]))) (.branch 4 (.branch 23 (.unit 11 14 (.branch 7 (.unit 21 24 (.pack [8])) (.pack [8]))) (.pack [20, 24])) (.pack [8, 28])))))) (.branch 4 (.branch 22 (.unit 6 19 (.unit 13 19 (.branch 11 (.unit 17 14 (.unit 23 14 (.unit 8 20 (.unit 19 20 .tooManyOut)))) (.branch 23 (.unit 17 14 (.branch 7 (.unit 16 15 (.pack [4])) (.pack [4]))) (.branch 8 (.unit 19 20 (.pack [16])) (.pack [3])))))) (.branch 23 (.unit 11 14 (.unit 17 14 (.branch 6 (.unit 13 19 (.branch 7 (.unit 8 1 (.unit 16 15 .tooManyOut)) (.pack [6]))) (.branch 7 (.unit 16 15 (.pack [11])) (.pack [22]))))) (.branch 6 (.unit 13 19 (.branch 11 (.unit 16 6 (.unit 21 6 (.unit 17 14 .tooManyOut))) (.pack [1, 3]))) (.branch 11 (.unit 17 14 (.pack [20, 22])) (.branch 13 (.branch 17 (.unit 21 25 (.pack [3])) (.pack [11])) (.pack [3])))))) (.branch 22 (.branch 8 (.unit 11 20 (.unit 19 20 (.pack [15, 16, 19]))) (.branch 6 (.unit 13 19 (.branch 11 (.unit 16 6 (.unit 21 6 (.unit 19 20 .tooManyOut))) (.pack [3, 4]))) (.branch 11 (.unit 19 20 (.pack [25, 28])) (.pack [3, 4])))) (.branch 23 (.branch 7 (.unit 16 15 (.branch 11 (.unit 17 14 (.unit 24 28 (.pack [1]))) (.pack [1, 25]))) (.branch 11 (.unit 17 14 (.pack [6])) (.branch 16 (.branch 17 (.unit 19 3 (.pack [6])) (.pack [6])) (.pack [16])))) (.branch 6 (.branch 11 (.unit 16 6 (.unit 21 6 (.pack [1]))) (.pack [1, 3])) (.pack [20, 22]))))))))) (.branch 18 (.unit 22 26 (.branch 6 (.unit 12 10 (.unit 24 10 (.branch 7 (.unit 8 1 (.unit 9 1 (.pack [11, 14]))) (.branch 11 (.unit 16 6 (.unit 21 6 (.pack [11, 14]))) (.branch 8 (.unit 9 1 (.branch 13 (.unit 23 8 (.pack [25, 29])) (.branch 16 (.unit 21 6 (.pack [3])) (.pack [14])))) (.branch 16 (.unit 21 6 (.pack [11, 14])) (.pack [11, 14]))))))) (.branch 12 (.unit 24 10 (.branch 9 (.unit 23 21 (.branch 21 (.unit 19 18 (.unit 13 25 (.unit 17 25 (.pack [29])))) (.branch 20 (.unit 11 17 (.pack [25, 29])) (.branch 7 (.unit 8 1 (.pack [11, 14])) (.pack [25, 29]))))) (.branch 19 (.unit 21 18 (.pack [11, 14])) (.branch 4 (.branch 20 (.unit 8 29 (.unit 16 29 (.pack [11, 14]))) (.branch 23 (.unit 11 14 (.unit 17 14 (.pack [8]))) (.pack [25, 29]))) (.branch 20 (.branch 7 (.unit 13 11 (.branch 16 (.unit 23 15 (.unit 8 29 .tooManyOut)) (.pack [14]))) (.pack [6, 8])) (.pack [6, 8])))))) (.branch 4 (.branch 11 (.unit 17 14 (.unit 23 14 (.branch 21 (.unit 16 6 (.unit 7 24 (.branch 9 (.unit 20 17 (.unit 13 25 .tooManyOut)) (.pack [11])))) (.branch 20 (.unit 9 17 (.pack [11])) (.pack [20, 22]))))) (.branch 7 (.unit 21 24 (.branch 20 (.unit 13 11 (.unit 19 11 (.pack [15, 16]))) (.branch 23 (.unit 17 14 (.unit 16 15 (.pack [1]))) (.pack [1, 3])))) (.branch 17 (.unit 23 14 (.pack [25, 29])) (.branch 20 (.branch 8 (.unit 16 29 (.pack [8, 9])) (.branch 13 (.unit 19 11 (.pack [4])) (.pack [4]))) (.pack [8, 9]))))) (.branch 20 (.branch 7 (.unit 13 11 (.unit 19 11 (.pack [15, 16, 17]))) (.branch 9 (.unit 11 17 (.branch 13 (.unit 19 11 (.unit 17 25 (.unit 21 25 .tooManyOut))) (.pack [3, 4]))) (.branch 13 (.unit 19 11 (.pack [6, 8])) (.pack [3, 4])))) (.branch 24 (.branch 8 (.unit 17 16 (.branch 13 (.unit 23 8 (.unit 16 22 (.pack [1]))) (.pack [1, 6]))) (.branch 13 (.unit 16 22 (.pack [11, 14])) (.branch 16 (.branch 17 (.unit 19 3 (.pack [6])) (.pack [6])) (.pack [14])))) (.branch 7 (.branch 8 (.unit 9 1 (.pack [6, 8])) (.pack [11, 14])) (.pack [6, 8])))))))) (.branch 4 (.branch 11 (.unit 17 14 (.unit 23 14 (.branch 22 (.unit 8 20 (.unit 19 20 (.branch 6 (.unit 16 6 (.unit 21 6 (.unit 13 19 (.pack [1])))) (.branch 16 (.unit 21 6 (.branch 13 (.unit 24 22 (.pack [11])) (.pack [29]))) (.branch 13 (.branch 20 (.unit 7 11 (.pack [4])) (.pack [25])) (.pack [4])))))) (.branch 6 (.unit 16 6 (.unit 21 6 (.pack [10, 11]))) (.branch 8 (.unit 19 20 (.pack [25, 29])) (.branch 16 (.unit 21 6 (.pack [11])) (.pack [11]))))))) (.branch 17 (.unit 23 14 (.branch 9 (.unit 13 25 (.unit 21 25 (.branch 8 (.unit 6 1 (.unit 7 1 (.unit 24 16 (.pack [20])))) (.branch 24 (.unit 19 9 (.pack [1, 29])) (.pack [1, 29]))))) (.branch 8 (.unit 24 16 (.branch 20 (.unit 12 29 (.unit 16 29 (.pack [11]))) (.branch 22 (.unit 19 20 (.pack [6, 7])) (.pack [25, 29])))) (.branch 13 (.unit 21 25 (.pack [10, 11])) (.branch 20 (.branch 7 (.unit 19 11 (.pack [6, 7])) (.branch 12 (.unit 16 29 (.pack [4])) (.pack [4]))) (.pack [6, 7])))))) (.branch 20 (.branch 7 (.unit 13 11 (.unit 19 11 (.pack [1, 4]))) (.branch 8 (.unit 12 29 (.unit 16 29 (.pack [1, 4]))) (.branch 12 (.unit 16 29 (.branch 19 (.unit 13 11 (.unit 21 18 (.pack [4]))) (.pack [4]))) (.branch 13 (.unit 19 11 (.pack [4])) (.pack [4]))))) (.branch 22 (.branch 6 (.unit 13 19 (.branch 8 (.unit 7 1 (.unit 9 1 (.unit 19 20 (.pack [4])))) (.branch 7 (.unit 9 1 (.pack [15, 18])) (.pack [6, 9])))) (.branch 8 (.unit 19 20 (.branch 7 (.unit 9 1 (.pack [4, 29])) (.pack [21, 22]))) (.branch 13 (.branch 19 (.unit 7 11 (.pack [21, 22])) (.pack [21, 22])) (.pack [15, 18])))) (.branch 23 (.branch 7 (.unit 16 15 (.branch 9 (.unit 6 1 (.unit 8 1 (.unit 12 21 .tooManyOut))) (.pack [10, 11]))) (.branch 9 (.unit 12 21 (.pack [6, 9])) (.branch 12 (.branch 16 (.unit 8 29 (.pack [6])) (.pack [10])) (.pack [6])))) (.branch 6 (.branch 7 (.unit 8 1 (.unit 9 1 (.pack [6]))) (.pack [6, 9])) (.pack [25, 29]))))))) (.branch 20 (.branch 7 (.unit 13 11 (.unit 19 11 (.branch 6 (.unit 8 1 (.unit 9 1 (.pack [6, 7]))) (.branch 8 (.unit 9 1 (.branch 16 (.unit 23 15 (.unit 12 29 (.pack [4]))) (.pack [4]))) (.branch 16 (.unit 23 15 (.pack [6, 7])) (.pack [4])))))) (.branch 13 (.unit 19 11 (.branch 9 (.unit 17 25 (.unit 21 25 (.pack [20, 21, 22]))) (.branch 16 (.unit 24 22 (.branch 21 (.unit 6 6 (.unit 11 6 (.unit 17 25 .tooManyOut))) (.branch 6 (.unit 11 6 (.pack [29])) (.pack [14])))) (.branch 17 (.unit 21 25 (.pack [10, 14])) (.pack [4]))))) (.branch 19 (.branch 22 (.unit 8 20 (.unit 11 20 (.branch 21 (.unit 23 4 (.unit 24 4 (.unit 12 18 .tooManyOut))) (.branch 23 (.unit 24 4 (.pack [21])) (.pack [10]))))) (.branch 8 (.unit 11 20 (.branch 12 (.unit 21 18 (.unit 16 29 (.pack [1]))) (.pack [1, 4]))) (.branch 12 (.unit 21 18 (.pack [10, 14])) (.pack [6])))) (.branch 22 (.branch 21 (.unit 23 4 (.unit 24 4 (.pack [6]))) (.branch 8 (.unit 11 20 (.pack [1, 4])) (.pack [10, 14]))) (.branch 6 (.branch 11 (.unit 16 6 (.unit 21 6 (.pack [1]))) (.pack [1, 4])) (.pack [25, 29])))))) (.branch 22 (.branch 8 (.unit 11 20 (.unit 19 20 (.branch 6 (.unit 7 1 (.unit 9 1 (.branch 24 (.unit 12 10 (.unit 17 16 .tooManyOut)) (.pack [6])))) (.branch 7 (.unit 9 1 (.pack [15, 16])) (.pack [21, 22]))))) (.branch 11 (.unit 19 20 (.branch 6 (.unit 16 6 (.unit 21 6 (.pack [10, 14]))) (.branch 16 (.unit 21 6 (.pack [21, 22])) (.pack [25])))) (.branch 19 (.branch 7 (.unit 13 11 (.branch 12 (.unit 17 7 (.unit 21 18 (.pack [1]))) (.pack [1, 4]))) (.branch 12 (.unit 21 18 (.pack [21, 22])) (.pack [25]))) (.branch 6 (.branch 7 (.unit 9 1 (.pack [6, 7])) (.pack [21, 22])) (.pack [21, 22]))))) (.branch 6 (.branch 7 (.unit 8 1 (.unit 9 1 (.pack [10, 11, 14]))) (.branch 11 (.unit 16 6 (.unit 21 6 (.pack [10, 14]))) (.branch 8 (.unit 9 1 (.pack [16, 18])) (.pack [21, 22])))) (.branch 7 (.branch 8 (.unit 9 1 (.pack [15, 16, 18])) (.branch 13 (.unit 19 11 (.pack [21, 22])) (.pack [15, 18]))) (.pack [20, 21, 22]))))))))))))

/-! ### Part 1: Exact 1D Base `r_4(F_5^1) = 3` and Affine-Line Exclusion Law -/

theorem five_bool_at_least_two_false (b0 b1 b2 b3 b4 : Bool)
    (c0 : ¬ (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true))
    (c1 : ¬ (b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true))
    (c2 : ¬ (b2 = true ∧ b3 = true ∧ b4 = true ∧ b0 = true))
    (c3 : ¬ (b3 = true ∧ b4 = true ∧ b0 = true ∧ b1 = true))
    (c4 : ¬ (b4 = true ∧ b0 = true ∧ b1 = true ∧ b2 = true)) :
    (if b0 then 0 else 1) + (if b1 then 0 else 1) + (if b2 then 0 else 1) +
    (if b3 then 0 else 1) + (if b4 then 0 else 1) ≥ 2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp_all

theorem five_bool_at_most_three_true (b0 b1 b2 b3 b4 : Bool)
    (c0 : ¬ (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true))
    (c1 : ¬ (b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true))
    (c2 : ¬ (b2 = true ∧ b3 = true ∧ b4 = true ∧ b0 = true))
    (c3 : ¬ (b3 = true ∧ b4 = true ∧ b0 = true ∧ b1 = true))
    (c4 : ¬ (b4 = true ∧ b0 = true ∧ b1 = true ∧ b2 = true)) :
    (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
    (if b3 then 1 else 0) + (if b4 then 1 else 0) ≤ 3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp_all

theorem affine_line_at_least_two_false {A : Fin 5 × Fin 5 → Bool} (hA : Is4APFreePair A)
    (x0 d : Fin 5 × Fin 5) (hd : d.1 ≠ 0 ∨ d.2 ≠ 0) :
    (if A (x0.1 + 0 * d.1, x0.2 + 0 * d.2) then 0 else 1) +
    (if A (x0.1 + 1 * d.1, x0.2 + 1 * d.2) then 0 else 1) +
    (if A (x0.1 + 2 * d.1, x0.2 + 2 * d.2) then 0 else 1) +
    (if A (x0.1 + 3 * d.1, x0.2 + 3 * d.2) then 0 else 1) +
    (if A (x0.1 + 4 * d.1, x0.2 + 4 * d.2) then 0 else 1) ≥ 2 := by
  have hshift : ∀ (c : Fin 5),
      ∃ j : Fin 4, A (x0.1 + (c + ⟨j.val, by omega⟩) * d.1,
                      x0.2 + (c + ⟨j.val, by omega⟩) * d.2) = false := by
    intro c
    obtain ⟨j, hj⟩ := hA (x0.1 + c * d.1, x0.2 + c * d.2) d hd
    refine ⟨j, ?_⟩
    have h1 : ∀ a b k t : Fin 5, a + k * b + t * b = a + (k + t) * b := by decide
    rw [h1, h1] at hj
    exact hj
  have hnot : ∀ c : Fin 5,
      ¬ (A (x0.1 + (c + 0) * d.1, x0.2 + (c + 0) * d.2) = true ∧
         A (x0.1 + (c + 1) * d.1, x0.2 + (c + 1) * d.2) = true ∧
         A (x0.1 + (c + 2) * d.1, x0.2 + (c + 2) * d.2) = true ∧
         A (x0.1 + (c + 3) * d.1, x0.2 + (c + 3) * d.2) = true) := by
    intro c ⟨h0, h1, h2, h3⟩
    obtain ⟨j, hj⟩ := hshift c
    match j with
    | ⟨0, _⟩ => change A (x0.1 + (c + 0) * d.1, x0.2 + (c + 0) * d.2) = false at hj; rw [h0] at hj; exact Bool.noConfusion hj
    | ⟨1, _⟩ => change A (x0.1 + (c + 1) * d.1, x0.2 + (c + 1) * d.2) = false at hj; rw [h1] at hj; exact Bool.noConfusion hj
    | ⟨2, _⟩ => change A (x0.1 + (c + 2) * d.1, x0.2 + (c + 2) * d.2) = false at hj; rw [h2] at hj; exact Bool.noConfusion hj
    | ⟨3, _⟩ => change A (x0.1 + (c + 3) * d.1, x0.2 + (c + 3) * d.2) = false at hj; rw [h3] at hj; exact Bool.noConfusion hj
  have c0 := hnot 0; have c1 := hnot 1; have c2 := hnot 2; have c3 := hnot 3; have c4 := hnot 4
  have z0 : (0 : Fin 5) + 0 = 0 ∧ (0 : Fin 5) + 1 = 1 ∧ (0 : Fin 5) + 2 = 2 ∧ (0 : Fin 5) + 3 = 3 := by decide
  have z1 : (1 : Fin 5) + 0 = 1 ∧ (1 : Fin 5) + 1 = 2 ∧ (1 : Fin 5) + 2 = 3 ∧ (1 : Fin 5) + 3 = 4 := by decide
  have z2 : (2 : Fin 5) + 0 = 2 ∧ (2 : Fin 5) + 1 = 3 ∧ (2 : Fin 5) + 2 = 4 ∧ (2 : Fin 5) + 3 = 0 := by decide
  have z3 : (3 : Fin 5) + 0 = 3 ∧ (3 : Fin 5) + 1 = 4 ∧ (3 : Fin 5) + 2 = 0 ∧ (3 : Fin 5) + 3 = 1 := by decide
  have z4 : (4 : Fin 5) + 0 = 4 ∧ (4 : Fin 5) + 1 = 0 ∧ (4 : Fin 5) + 2 = 1 ∧ (4 : Fin 5) + 3 = 2 := by decide
  rw [z0.1, z0.2.1, z0.2.2.1, z0.2.2.2] at c0
  rw [z1.1, z1.2.1, z1.2.2.1, z1.2.2.2] at c1
  rw [z2.1, z2.2.1, z2.2.2.1, z2.2.2.2] at c2
  rw [z3.1, z3.2.1, z3.2.2.1, z3.2.2.2] at c3
  rw [z4.1, z4.2.1, z4.2.2.1, z4.2.2.2] at c4
  exact five_bool_at_least_two_false _ _ _ _ _ c0 c1 c2 c3 c4

/-- Exact 1D upper bound: `r_4(F_5^1) <= 3`. -/
theorem r4_F5_1_upper (A : (Fin 1 → Fin 5) → Bool) (hA : Is4APFreeF5 1 A) :
    cardF5 1 A ≤ 3 := by
  have hnot : ∀ c : Fin 5,
      ¬ (A (cons5 (c + 0) nil5) = true ∧
         A (cons5 (c + 1) nil5) = true ∧
         A (cons5 (c + 2) nil5) = true ∧
         A (cons5 (c + 3) nil5) = true) := by
    intro c ⟨h0, h1, h2, h3⟩
    obtain ⟨j, hj⟩ := hA (cons5 c nil5) (cons5 1 nil5) ⟨0, by decide⟩
    have hvec : (fun i : Fin 1 => cons5 c nil5 i +
        ⟨j.val, by omega⟩ * cons5 1 nil5 i) =
        cons5 (c + ⟨j.val, by omega⟩) nil5 := by
      funext i
      match i with
      | ⟨0, _⟩ =>
        have hmul1 : ∀ t : Fin 5, t * 1 = t := by decide
        simp [cons5, hmul1]
    rw [hvec] at hj
    rcases j with ⟨jv, hjlt⟩
    have hjc : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 := by omega
    rcases hjc with rfl | rfl | rfl | rfl
    · change A (cons5 (c + 0) nil5) = false at hj; rw [h0] at hj; exact Bool.noConfusion hj
    · change A (cons5 (c + 1) nil5) = false at hj; rw [h1] at hj; exact Bool.noConfusion hj
    · change A (cons5 (c + 2) nil5) = false at hj; rw [h2] at hj; exact Bool.noConfusion hj
    · change A (cons5 (c + 3) nil5) = false at hj; rw [h3] at hj; exact Bool.noConfusion hj
  have c0 := hnot 0; have c1 := hnot 1; have c2 := hnot 2; have c3 := hnot 3; have c4 := hnot 4
  have z0 : (0 : Fin 5) + 0 = 0 ∧ (0 : Fin 5) + 1 = 1 ∧ (0 : Fin 5) + 2 = 2 ∧ (0 : Fin 5) + 3 = 3 := by decide
  have z1 : (1 : Fin 5) + 0 = 1 ∧ (1 : Fin 5) + 1 = 2 ∧ (1 : Fin 5) + 2 = 3 ∧ (1 : Fin 5) + 3 = 4 := by decide
  have z2 : (2 : Fin 5) + 0 = 2 ∧ (2 : Fin 5) + 1 = 3 ∧ (2 : Fin 5) + 2 = 4 ∧ (2 : Fin 5) + 3 = 0 := by decide
  have z3 : (3 : Fin 5) + 0 = 3 ∧ (3 : Fin 5) + 1 = 4 ∧ (3 : Fin 5) + 2 = 0 ∧ (3 : Fin 5) + 3 = 1 := by decide
  have z4 : (4 : Fin 5) + 0 = 4 ∧ (4 : Fin 5) + 1 = 0 ∧ (4 : Fin 5) + 2 = 1 ∧ (4 : Fin 5) + 3 = 2 := by decide
  rw [z0.1, z0.2.1, z0.2.2.1, z0.2.2.2] at c0
  rw [z1.1, z1.2.1, z1.2.2.1, z1.2.2.2] at c1
  rw [z2.1, z2.2.1, z2.2.2.1, z2.2.2.2] at c2
  rw [z3.1, z3.2.1, z3.2.2.1, z3.2.2.2] at c3
  rw [z4.1, z4.2.1, z4.2.2.1, z4.2.2.2] at c4
  simp only [cardF5]
  exact five_bool_at_most_three_true _ _ _ _ _ c0 c1 c2 c3 c4

/-- Exact 1D witness `{0, 1, 2}` is 4-AP-free in `F_5^1`. -/
theorem r4_F5_1_witness_free : Is4APFreeF5 1 witnessFn_F5_1 := by
  intro x d ⟨i, hi⟩
  have hi0 : i = 0 := by match i with | ⟨0, _⟩ => rfl
  subst hi0
  have hdec : ∀ a b : Fin 5, b ≠ 0 →
      ∃ j : Fin 4, ((a + ⟨j.val, by omega⟩ * b).val < 3) = false := by
    decide
  obtain ⟨j, hj⟩ := hdec (x 0) (d 0) hi
  refine ⟨j, ?_⟩
  unfold witnessFn_F5_1
  simpa using hj

/-- Exact 1D witness `{0, 1, 2}` has cardinality 3. -/
theorem r4_F5_1_witness_card : cardF5 1 witnessFn_F5_1 = 3 := by
  decide

/-! ### Part 2: Finite `Nat` Summation & Fast `AGL(2, 5)` Symmetry Reduction -/

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumNat, ih]; omega

theorem sumNat_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem sumNat_zero (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumNat, ih]

theorem sumNat_swap (m n : Nat) (F : Nat → Nat → Nat) :
    sumNat m (fun i => sumNat n (fun j => F i j)) =
    sumNat n (fun j => sumNat m (fun i => F i j)) := by
  induction m with
  | zero => simp only [sumNat]; exact (sumNat_zero n).symm
  | succ m ih => simp only [sumNat, ih, ← sumNat_add]

theorem sumNat_indicator {N target : Nat} (ht : target < N) (f : Nat → Nat) :
    sumNat N (fun j => if j = target then f j else 0) = f target := by
  induction N with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    by_cases htm : m = target
    · subst htm
      have hz : sumNat m (fun j => if j = m then f j else 0) = 0 := by
        calc sumNat m (fun j => if j = m then f j else 0)
            = sumNat m (fun _ => 0) := by
              apply sumNat_congr; intro j hj
              have hne : j ≠ m := Nat.ne_of_lt hj
              simp [hne]
          _ = 0 := sumNat_zero m
      simp [hz]
    · simp [ih (by omega), htm]

theorem sumNat_bij {N : Nat} (π ρ : Nat → Nat) (f : Nat → Nat)
    (hπ : ∀ i, i < N → π i < N ∧ ρ (π i) = i)
    (hρ : ∀ j, j < N → ρ j < N ∧ π (ρ j) = j) :
    sumNat N (fun i => f (π i)) = sumNat N f := by
  have h1 : sumNat N (fun i => f (π i)) =
      sumNat N (fun i => sumNat N (fun j => if j = π i then f j else 0)) := by
    apply sumNat_congr; intro i hi; exact (sumNat_indicator (hπ i hi).1 f).symm
  rw [h1, sumNat_swap]
  apply sumNat_congr
  intro j hj
  have h2 : sumNat N (fun i => if j = π i then f j else 0) =
      sumNat N (fun i => if i = ρ j then f j else 0) := by
    apply sumNat_congr
    intro i hi
    by_cases hij : j = π i
    · have hri : i = ρ j := by rw [hij, (hπ i hi).2]
      rw [ite_eq_left_iff.mpr (fun h => absurd hij h), ite_eq_left_iff.mpr (fun h => absurd hri h)]
    · have hri : i ≠ ρ j := by intro heq; apply hij; rw [heq, (hρ j hj).2]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hij), ite_eq_right_iff.mpr (fun h => absurd h hri)]
  rw [h2]
  exact sumNat_indicator (hρ j hj).1 (fun _ => f j)

theorem countIn25_add_countOut25 (A : Nat → Bool) :
    countIn25 A + countOut25 A = 25 := by
  unfold countIn25 countOut25
  rw [← sumNat_add]
  have h1 : sumNat 25 (fun p => (if A p then 1 else 0) + (if A p then 0 else 1)) =
      sumNat 25 (fun _ => 1) := by
    apply sumNat_congr; intro p _; cases A p <;> rfl
  rw [h1]
  decide

theorem idxOfPair_lt (q : Fin 5 × Fin 5) : idxOfPair q < 25 := by
  unfold idxOfPair; omega

theorem pairOfIdx_idxOfPair (q : Fin 5 × Fin 5) : pairOfIdx (idxOfPair q) = q := by
  rcases q with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  unfold pairOfIdx idxOfPair
  have h1 : (5 * x + y) / 5 % 5 = x := by omega
  have h2 : (5 * x + y) % 5 = y := by omega
  simp [h1, h2]

theorem idxOfPair_pairOfIdx {p : Nat} (hp : p < 25) : idxOfPair (pairOfIdx p) = p := by
  unfold idxOfPair pairOfIdx
  dsimp only
  omega

theorem cardF5_two_eq_cardPair (A : (Fin 2 → Fin 5) → Bool) :
    cardF5 2 A = cardPair (fun q => A (vec2OfPair q)) := by
  unfold cardPair countIn25
  have hfun : ∀ x y : Fin 5,
      cons5 x (cons5 y nil5) = vec2OfPair (x, y) := fun _ _ => rfl
  simp only [cardF5, sumNat, pairOfIdx, hfun, Nat.zero_add, Nat.add_assoc]
  rfl

theorem is4APFreePair_of_vec2 (A : (Fin 2 → Fin 5) → Bool) (hA : Is4APFreeF5 2 A) :
    Is4APFreePair (fun q => A (vec2OfPair q)) := by
  intro x d hd
  have hd_ex : ∃ i : Fin 2, vec2OfPair d i ≠ 0 := by
    rcases hd with h1 | h2
    · exact ⟨0, h1⟩
    · exact ⟨1, h2⟩
  obtain ⟨j, hj⟩ := hA (vec2OfPair x) (vec2OfPair d) hd_ex
  refine ⟨j, ?_⟩
  have hvec : (fun i : Fin 2 => vec2OfPair x i + ⟨j.val, by omega⟩ * vec2OfPair d i) =
      vec2OfPair (x.1 + ⟨j.val, by omega⟩ * d.1, x.2 + ⟨j.val, by omega⟩ * d.2) := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  rw [hvec] at hj
  exact hj

/-! Fast `Fin 5` field identities (at most 125 cases each, zero 5^6 enumeration). -/

theorem fin5_add_comm : ∀ a b : Fin 5, a + b = b + a := by decide
theorem fin5_add_assoc : ∀ a b c : Fin 5, (a + b) + c = a + (b + c) := by decide
theorem fin5_mul_comm : ∀ a b : Fin 5, a * b = b * a := by decide
theorem fin5_mul_assoc : ∀ a b c : Fin 5, (a * b) * c = a * (b * c) := by decide
theorem fin5_add_mul : ∀ a b c : Fin 5, (a + b) * c = a * c + b * c := by decide
theorem fin5_mul_add : ∀ a b c : Fin 5, a * (b + c) = a * b + a * c := by decide
theorem fin5_mul_sub : ∀ a b c : Fin 5, a * (b - c) = a * b - a * c := by decide
theorem fin5_sub_mul : ∀ a b c : Fin 5, (a - b) * c = a * c - b * c := by decide
theorem fin5_inv_mul : ∀ a : Fin 5, a ≠ 0 → inv5 a * a = 1 := by decide
theorem fin5_mul_one : ∀ a : Fin 5, a * 1 = a := by decide
theorem fin5_one_mul : ∀ a : Fin 5, 1 * a = a := by decide
theorem fin5_add_sub_cancel : ∀ a b c : Fin 5, (a + b) - (c + b) = a - c := by decide
theorem fin5_sub_add_cancel : ∀ a b c : Fin 5, (a - b) + (b + c) = a + c := by decide
theorem fin5_add_sub_cancel_left : ∀ a b c : Fin 5, (a + b) - (a + c) = b - c := by decide

theorem cramer_left_1 (a b c d e f : Fin 5) :
    d * (e * a + f * c) - c * (e * b + f * d) = (a * d - b * c) * e := by
  rw [fin5_mul_add, fin5_mul_add]
  have h1 : d * (f * c) = c * (f * d) := by
    rw [← fin5_mul_assoc, fin5_mul_comm d f, fin5_mul_assoc, fin5_mul_comm d c, ← fin5_mul_assoc, fin5_mul_comm f c, fin5_mul_assoc]
  have h2 : d * (e * a) = a * d * e := by
    rw [← fin5_mul_assoc, fin5_mul_comm d e, fin5_mul_assoc, fin5_mul_comm d a, fin5_mul_comm e (a * d)]
  have h3 : c * (e * b) = b * c * e := by
    rw [fin5_mul_comm e b, ← fin5_mul_assoc, fin5_mul_comm c b]
  rw [h1, fin5_add_sub_cancel, h2, h3, ← fin5_sub_mul]

theorem cramer_left_2 (a b c d e f : Fin 5) :
    a * (e * b + f * d) - b * (e * a + f * c) = (a * d - b * c) * f := by
  rw [fin5_mul_add, fin5_mul_add]
  have h1 : a * (e * b) = b * (e * a) := by
    rw [fin5_mul_comm e b, ← fin5_mul_assoc, fin5_mul_comm a b, fin5_mul_assoc, fin5_mul_comm a e]
  rw [h1, fin5_add_sub_cancel_left]
  have h2 : a * (f * d) = a * d * f := by
    rw [fin5_mul_comm f d, ← fin5_mul_assoc]
  have h3 : b * (f * c) = b * c * f := by
    rw [fin5_mul_comm f c, ← fin5_mul_assoc]
  rw [h2, h3, ← fin5_sub_mul]

theorem cramer_right_1 (a b c d dx dy : Fin 5) :
    (d * dx - c * dy) * a + (a * dy - b * dx) * c = (a * d - b * c) * dx := by
  rw [fin5_sub_mul, fin5_sub_mul]
  have h1 : c * dy * a = a * dy * c := by
    rw [fin5_mul_comm (c * dy) a, ← fin5_mul_assoc, fin5_mul_comm a c, fin5_mul_assoc, fin5_mul_comm c (a * dy)]
  have hcancel : ∀ x y z : Fin 5, (x - y) + (y - z) = x - z := by decide
  rw [h1, hcancel]
  have h2 : d * dx * a = a * d * dx := by
    rw [fin5_mul_comm d dx, fin5_mul_assoc, fin5_mul_comm d a, ← fin5_mul_assoc, fin5_mul_assoc, fin5_mul_comm dx (a * d)]
  have h3 : b * dx * c = b * c * dx := by
    rw [fin5_mul_assoc, fin5_mul_comm dx c, ← fin5_mul_assoc]
  rw [h2, h3, ← fin5_sub_mul]

theorem cramer_right_2 (a b c d dx dy : Fin 5) :
    (d * dx - c * dy) * b + (a * dy - b * dx) * d = (a * d - b * c) * dy := by
  rw [fin5_sub_mul, fin5_sub_mul]
  have h1 : d * dx * b = b * dx * d := by
    rw [fin5_mul_comm (d * dx) b, ← fin5_mul_assoc, fin5_mul_comm b d, fin5_mul_assoc, fin5_mul_comm d (b * dx)]
  have hcancel : ∀ x y z : Fin 5, (y - z) + (x - y) = x - z := by decide
  rw [h1, hcancel]
  have h2 : a * dy * d = a * d * dy := by
    rw [fin5_mul_assoc, fin5_mul_comm dy d, ← fin5_mul_assoc]
  have h3 : c * dy * b = b * c * dy := by
    rw [fin5_mul_comm c dy, fin5_mul_assoc, fin5_mul_comm c b, ← fin5_mul_assoc, fin5_mul_assoc, fin5_mul_comm dy (b * c)]
  rw [h2, h3, ← fin5_sub_mul]

theorem agl_inv_left_fin5 (p0x p0y ux uy vx vy sx sy : Fin 5) (hdet : det5 ux uy vx vy ≠ 0) :
    aglInv (p0x, p0y) (ux, uy) (vx, vy) (aglMap (p0x, p0y) (ux, uy) (vx, vy) (sx, sy)) = (sx, sy) := by
  have hsub : ∀ p x y : Fin 5, p + x + y - p = x + y := by decide
  unfold aglInv aglMap
  simp only [hsub]
  rw [cramer_left_1, cramer_left_2]
  change (inv5 (det5 ux uy vx vy) * (det5 ux uy vx vy * sx),
          inv5 (det5 ux uy vx vy) * (det5 ux uy vx vy * sy)) = (sx, sy)
  rw [← fin5_mul_assoc, ← fin5_mul_assoc, fin5_inv_mul _ hdet, fin5_one_mul, fin5_one_mul]

theorem agl_inv_right_fin5 (p0x p0y ux uy vx vy rx ry : Fin 5) (hdet : det5 ux uy vx vy ≠ 0) :
    aglMap (p0x, p0y) (ux, uy) (vx, vy) (aglInv (p0x, p0y) (ux, uy) (vx, vy) (rx, ry)) = (rx, ry) := by
  have hadd : ∀ p r : Fin 5, p + (r - p) = r := by decide
  unfold aglMap aglInv
  dsimp only
  rw [fin5_add_assoc, fin5_add_assoc, fin5_mul_assoc, fin5_mul_assoc, fin5_mul_assoc, fin5_mul_assoc,
      ← fin5_mul_add, ← fin5_mul_add, cramer_right_1, cramer_right_2]
  change (p0x + inv5 (det5 ux uy vx vy) * (det5 ux uy vx vy * (rx - p0x)),
          p0y + inv5 (det5 ux uy vx vy) * (det5 ux uy vx vy * (ry - p0y))) = (rx, ry)
  rw [← fin5_mul_assoc, ← fin5_mul_assoc, fin5_inv_mul _ hdet, fin5_one_mul, fin5_one_mul, hadd, hadd]

theorem count_collinear_le_5 : ∀ (p0x p0y ux uy : Fin 5),
    (ux ≠ 0 ∨ uy ≠ 0) →
    sumNat 25 (fun p =>
      if det5 ux uy ((pairOfIdx p).1 - p0x) ((pairOfIdx p).2 - p0y) == 0 then 1 else 0) ≤ 5 := by
  decide

theorem exists_true_of_count_pos {A : Nat → Bool} (h : 0 < countIn25 A) :
    ∃ p : Nat, p < 25 ∧ A p = true := by
  have hcontra : (∀ p, p < 25 → A p = false) → countIn25 A = 0 := by
    intro hall
    unfold countIn25
    calc sumNat 25 (fun p => if A p then 1 else 0)
        = sumNat 25 (fun _ => 0) := by
          apply sumNat_congr; intro p hp; simp [hall p hp]
      _ = 0 := sumNat_zero 25
  by_cases hex : ∃ p, p < 25 ∧ A p = true
  · exact hex
  · have hall : ∀ p, p < 25 → A p = false := by
      intro p hp
      cases hAp : A p
      · rfl
      · exact False.elim (hex ⟨p, hp, hAp⟩)
    have hz := hcontra hall
    omega

theorem exists_second_true_of_count_ge_2 {A : Nat → Bool} {p0 : Nat} (hp0 : p0 < 25)
    (h : 2 ≤ countIn25 A) : ∃ p1 : Nat, p1 < 25 ∧ p1 ≠ p0 ∧ A p1 = true := by
  by_cases hex : ∃ p1, p1 < 25 ∧ p1 ≠ p0 ∧ A p1 = true
  · exact hex
  · have hle : countIn25 A ≤ 1 := by
      unfold countIn25
      calc sumNat 25 (fun p => if A p then 1 else 0)
          ≤ sumNat 25 (fun p => if p = p0 then 1 else 0) := by
            apply sumNat_le
            intro p hp
            by_cases heq : p = p0
            · simp only [heq, ↓reduceIte]; cases A p0 <;> simp
            · simp only [heq, ↓reduceIte]
              cases hAp : A p
              · simp
              · exact False.elim (hex ⟨p, hp, heq, hAp⟩)
        _ = 1 := sumNat_indicator hp0 (fun _ => 1)
    omega

theorem fin5_affine_step (p0c uc vc x1 x2 d1 d2 jc : Fin 5) :
    p0c + (x1 + jc * d1) * uc + (x2 + jc * d2) * vc =
    (p0c + x1 * uc + x2 * vc) + jc * (d1 * uc + d2 * vc) := by
  rw [fin5_add_mul x1, fin5_add_mul x2, fin5_mul_add jc, fin5_mul_assoc, fin5_mul_assoc]
  rw [fin5_add_assoc p0c, fin5_add_assoc p0c, fin5_add_assoc p0c]
  congr 1
  rw [fin5_add_assoc (x1 * uc), fin5_add_assoc (x1 * uc)]
  congr 1
  rw [← fin5_add_assoc (jc * (d1 * uc)), fin5_add_comm (jc * (d1 * uc)) (x2 * vc), fin5_add_assoc]

/-- Proved `AGL(2, 5)` 3-noncollinear-point normalization:
    every 4-AP-free subset of `F_5^2` with `|A| >= 12` maps to an equivalent 4-AP-free
    subset `B` with `|B| = |A|` and `B (0, 0) = B (0, 1) = B (1, 0) = true`. -/
theorem exists_agl25_normalized (A : Fin 5 × Fin 5 → Bool) (hA : Is4APFreePair A)
    (hcard : 12 ≤ cardPair A) :
    ∃ B : Fin 5 × Fin 5 → Bool,
      Is4APFreePair B ∧ cardPair B = cardPair A ∧
      B (0, 0) = true ∧ B (0, 1) = true ∧ B (1, 0) = true := by
  let Aidx : Nat → Bool := fun p => A (pairOfIdx p)
  have h12 : 12 ≤ countIn25 Aidx := hcard
  obtain ⟨i0, hi0, hAi0⟩ := exists_true_of_count_pos (by omega : 0 < countIn25 Aidx)
  obtain ⟨i1, hi1, hne1, hAi1⟩ := exists_second_true_of_count_ge_2 hi0 (by omega : 2 ≤ countIn25 Aidx)
  let p0 := pairOfIdx i0
  let p1 := pairOfIdx i1
  let u : Fin 5 × Fin 5 := (p1.1 - p0.1, p1.2 - p0.2)
  have hu_nz : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    have hpne : p1 ≠ p0 := by
      intro heq
      apply hne1
      have := congrArg idxOfPair heq
      rw [idxOfPair_pairOfIdx hi1, idxOfPair_pairOfIdx hi0] at this
      exact this
    have hsub0 : ∀ a b : Fin 5, a - b = 0 → a = b := by decide
    by_cases h1 : u.1 = 0
    · by_cases h2 : u.2 = 0
      · exact False.elim (hpne (Prod.ext (hsub0 _ _ h1) (hsub0 _ _ h2)))
      · exact Or.inr h2
    · exact Or.inl h1
  have hex2 : ∃ i2, i2 < 25 ∧ Aidx i2 = true ∧
      det5 u.1 u.2 ((pairOfIdx i2).1 - p0.1) ((pairOfIdx i2).2 - p0.2) ≠ 0 := by
    by_cases hex : ∃ i2, i2 < 25 ∧ Aidx i2 = true ∧
        det5 u.1 u.2 ((pairOfIdx i2).1 - p0.1) ((pairOfIdx i2).2 - p0.2) ≠ 0
    · exact hex
    · have hle : countIn25 Aidx ≤ 5 := by
        calc countIn25 Aidx
            ≤ sumNat 25 (fun p =>
                if det5 u.1 u.2 ((pairOfIdx p).1 - p0.1) ((pairOfIdx p).2 - p0.2) == 0 then 1 else 0) := by
              unfold countIn25
              apply sumNat_le
              intro p hp
              cases hAp : Aidx p
              · simp
              · have hdet0 : det5 u.1 u.2 ((pairOfIdx p).1 - p0.1) ((pairOfIdx p).2 - p0.2) = 0 := by
                  by_cases hnz : det5 u.1 u.2 ((pairOfIdx p).1 - p0.1) ((pairOfIdx p).2 - p0.2) = 0
                  · exact hnz
                  · exact False.elim (hex ⟨p, hp, hAp, hnz⟩)
                simp [hdet0]
          _ ≤ 5 := count_collinear_le_5 p0.1 p0.2 u.1 u.2 hu_nz
      omega
  obtain ⟨i2, _, hAi2, hdet⟩ := hex2
  let p2 := pairOfIdx i2
  let v : Fin 5 × Fin 5 := (p2.1 - p0.1, p2.2 - p0.2)
  let B : Fin 5 × Fin 5 → Bool := fun q => A (aglMap p0 u v q)
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · intro x d hd
    let x' := aglMap p0 u v x
    let d' : Fin 5 × Fin 5 := (d.1 * u.1 + d.2 * v.1, d.1 * u.2 + d.2 * v.2)
    have hd'_nz : d'.1 ≠ 0 ∨ d'.2 ≠ 0 := by
      by_cases h1 : d'.1 ≠ 0
      · exact Or.inl h1
      · by_cases h2 : d'.2 ≠ 0
        · exact Or.inr h2
        · have hz1 : d.1 * u.1 + d.2 * v.1 = 0 := by
            have := Classical.not_not.mp h1; exact this
          have hz2 : d.1 * u.2 + d.2 * v.2 = 0 := by
            have := Classical.not_not.mp h2; exact this
          have hlin0 : aglMap (0, 0) u v d = (0, 0) := by
            have h0a : ∀ a : Fin 5, 0 + a = a := by decide
            unfold aglMap; dsimp only; rw [h0a, h0a, hz1, hz2]
          have hinv0 : aglInv (0, 0) u v (0, 0) = (0, 0) := by
            have h0s : (0 : Fin 5) - 0 = 0 := by decide
            have h0m : ∀ a : Fin 5, a * 0 = 0 := by decide
            unfold aglInv; dsimp only; rw [h0s, h0m, h0m, h0m, h0m, h0s, h0m]
          have hd0 : d = (0, 0) := by
            have hL := agl_inv_left_fin5 0 0 u.1 u.2 v.1 v.2 d.1 d.2 hdet
            rw [hlin0, hinv0] at hL
            exact hL.symm
          rcases hd with h | h
          · exact False.elim (h (congrArg Prod.fst hd0))
          · exact False.elim (h (congrArg Prod.snd hd0))
    obtain ⟨j, hj⟩ := hA x' d' hd'_nz
    refine ⟨j, ?_⟩
    dsimp only [B, aglMap]
    rw [fin5_affine_step, fin5_affine_step]
    exact hj
  · unfold cardPair countIn25
    let π : Nat → Nat := fun p => idxOfPair (aglMap p0 u v (pairOfIdx p))
    let ρ : Nat → Nat := fun p => idxOfPair (aglInv p0 u v (pairOfIdx p))
    have hB_eq : sumNat 25 (fun p => if B (pairOfIdx p) then 1 else 0) =
        sumNat 25 (fun p => (fun q => if A (pairOfIdx q) then 1 else 0) (π p)) := by
      apply sumNat_congr
      intro p _
      dsimp only [B, π]
      rw [pairOfIdx_idxOfPair]
    rw [hB_eq]
    exact sumNat_bij (N := 25) π ρ (fun q => if A (pairOfIdx q) then 1 else 0)
      (fun i hi => ⟨idxOfPair_lt _, by
        dsimp only [π, ρ]
        rw [pairOfIdx_idxOfPair, agl_inv_left_fin5 p0.1 p0.2 u.1 u.2 v.1 v.2 _ _ hdet,
            idxOfPair_pairOfIdx hi]⟩)
      (fun j hj => ⟨idxOfPair_lt _, by
        dsimp only [π, ρ]
        rw [pairOfIdx_idxOfPair, agl_inv_right_fin5 p0.1 p0.2 u.1 u.2 v.1 v.2 _ _ hdet,
            idxOfPair_pairOfIdx hj]⟩)
  · have h00 : aglMap p0 u v (0, 0) = p0 := by
      have hz : ∀ a b c : Fin 5, a + 0 * b + 0 * c = a := by decide
      unfold aglMap; exact Prod.ext (hz _ _ _) (hz _ _ _)
    dsimp only [B]; rw [h00]; exact hAi0
  · have h01 : aglMap p0 u v (0, 1) = p2 := by
      have h1 : ∀ a b c : Fin 5, a + 0 * b + 1 * (c - a) = c := by decide
      unfold aglMap; exact Prod.ext (h1 _ _ _) (h1 _ _ _)
    dsimp only [B]; rw [h01]; exact hAi2
  · have h10 : aglMap p0 u v (1, 0) = p1 := by
      have h1 : ∀ a b c : Fin 5, a + 1 * (b - a) + 0 * c = b := by decide
      unfold aglMap; exact Prod.ext (h1 _ _ _) (h1 _ _ _)
    dsimp only [B]; rw [h10]; exact hAi1

/-! ### Part 3: Pure-Kernel Line-Packing BnB Soundness & Exact `r_4(F_5^2) = 11` -/

theorem hasBit_eq_testBit (m i : Nat) : hasBit m i = m.testBit i := by
  unfold hasBit Nat.testBit
  have h1 : (m >>> i) &&& 1 = (m >>> i) % 2 := Nat.and_one_is_mod (m >>> i)
  have h2 : ((m >>> i) % 2) = 0 ∨ ((m >>> i) % 2) = 1 := by omega
  rw [h1]
  rcases h2 with h | h <;> simp [h]

theorem hasBit_zero (i : Nat) : hasBit 0 i = false := by
  rw [hasBit_eq_testBit, Nat.zero_testBit]

theorem hasBit_or (a b i : Nat) : hasBit (a ||| b) i = (hasBit a i || hasBit b i) := by
  simp only [hasBit_eq_testBit, Nat.testBit_or]

theorem hasBit_and (a b i : Nat) : hasBit (a &&& b) i = (hasBit a i && hasBit b i) := by
  simp only [hasBit_eq_testBit, Nat.testBit_and]

theorem hasBit_all25_xor (m : Nat) {p : Nat} (hp : p < 25) :
    hasBit (all25 ^^^ m) p = !hasBit m p := by
  have hall : ∀ q : Fin 25, all25.testBit q.val = true := by decide
  simp only [hasBit_eq_testBit, Nat.testBit_xor, hall ⟨p, hp⟩, Bool.true_xor]

theorem hasBit_setBit (mask x p : Nat) :
    hasBit (setBit mask x) p = (hasBit mask p || (p == x)) := by
  unfold setBit
  simp only [hasBit_eq_testBit, Nat.testBit_or]
  congr 1
  rw [Nat.testBit_shiftLeft]
  by_cases hpx : p = x
  · subst hpx; simp
  · by_cases hlt : x ≤ p
    · have hzero : (1 : Nat).testBit (p - x) = false := by
        apply Nat.testBit_lt_two_pow
        have h1 : 1 ≤ p - x := by omega
        have h2 : 2 ^ 1 ≤ 2 ^ (p - x) := Nat.pow_le_pow_right (by omega) h1
        omega
      simp [hlt, hzero, hpx]
    · simp [hlt, hpx]

theorem hasBit_disjoint_of_and_zero {a b : Nat} (h : (a &&& b) = 0) (p : Nat) :
    ¬ (hasBit a p = true ∧ hasBit b p = true) := by
  intro ⟨ha, hb⟩
  have h1 := hasBit_and a b p
  rw [h, hasBit_zero, ha, hb] at h1
  exact Bool.noConfusion h1

theorem line_dir_ne_zero : ∀ l : Fin 30,
    (lineDir l.val).1 ≠ 0 ∨ (lineDir l.val).2 ≠ 0 := by
  decide

theorem line5Pts_eq_linePt : ∀ l : Fin 30,
    line5Pts l.val = (linePt l.val 0, linePt l.val 1, linePt l.val 2, linePt l.val 3, linePt l.val 4) := by
  decide

theorem lineMask_spec : ∀ l : Fin 30, ∀ p : Fin 25,
    hasBit (lineMask l.val) p.val =
    (p.val == linePt l.val 0 || p.val == linePt l.val 1 || p.val == linePt l.val 2 ||
     p.val == linePt l.val 3 || p.val == linePt l.val 4) := by
  decide

theorem linePt_distinct : ∀ l : Fin 30,
    linePt l.val 0 < 25 ∧ linePt l.val 1 < 25 ∧ linePt l.val 2 < 25 ∧
    linePt l.val 3 < 25 ∧ linePt l.val 4 < 25 ∧
    linePt l.val 0 ≠ linePt l.val 1 ∧ linePt l.val 0 ≠ linePt l.val 2 ∧
    linePt l.val 0 ≠ linePt l.val 3 ∧ linePt l.val 0 ≠ linePt l.val 4 ∧
    linePt l.val 1 ≠ linePt l.val 2 ∧ linePt l.val 1 ≠ linePt l.val 3 ∧
    linePt l.val 1 ≠ linePt l.val 4 ∧ linePt l.val 2 ≠ linePt l.val 3 ∧
    linePt l.val 2 ≠ linePt l.val 4 ∧ linePt l.val 3 ≠ linePt l.val 4 := by
  decide

theorem sum25_lineMask_eq {l : Nat} (hl : l < 30) (f : Nat → Nat) :
    sumNat 25 (fun p => if hasBit (lineMask l) p then f p else 0) =
    f (linePt l 0) + f (linePt l 1) + f (linePt l 2) + f (linePt l 3) + f (linePt l 4) := by
  have hspec := lineMask_spec ⟨l, hl⟩
  have hdist := linePt_distinct ⟨l, hl⟩
  have hsplit : sumNat 25 (fun p => if hasBit (lineMask l) p then f p else 0) =
      sumNat 25 (fun p =>
        (if p = linePt l 0 then f p else 0) +
        (if p = linePt l 1 then f p else 0) +
        (if p = linePt l 2 then f p else 0) +
        (if p = linePt l 3 then f p else 0) +
        (if p = linePt l 4 then f p else 0)) := by
    apply sumNat_congr
    intro p hp
    have hs := hspec ⟨p, hp⟩
    rw [hs]
    by_cases h0 : p = linePt l 0
    · subst h0; simp [hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.1]
    · by_cases h1 : p = linePt l 1
      · subst h1; simp [Ne.symm hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.2.1]
      · by_cases h2 : p = linePt l 2
        · subst h2; simp [Ne.symm hdist.2.2.2.2.2.2.1, Ne.symm hdist.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        · by_cases h3 : p = linePt l 3
          · subst h3; simp [Ne.symm hdist.2.2.2.2.2.2.2.1, Ne.symm hdist.2.2.2.2.2.2.2.2.2.2.1, Ne.symm hdist.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
          · by_cases h4 : p = linePt l 4
            · subst h4; simp [Ne.symm hdist.2.2.2.2.2.2.2.2.1, Ne.symm hdist.2.2.2.2.2.2.2.2.2.2.2.1, Ne.symm hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Ne.symm hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
            · simp [h0, h1, h2, h3, h4]
  rw [hsplit, sumNat_add, sumNat_add, sumNat_add, sumNat_add]
  rw [sumNat_indicator hdist.1 f, sumNat_indicator hdist.2.1 f,
      sumNat_indicator hdist.2.2.1 f, sumNat_indicator hdist.2.2.2.1 f,
      sumNat_indicator hdist.2.2.2.2.1 f]

theorem lineBitCount_eq_popcount25 {l : Nat} (hl : l < 30) (mask : Nat) :
    lineBitCount l mask = popcount25 (mask &&& lineMask l) := by
  unfold lineBitCount popcount25
  have h5 := line5Pts_eq_linePt ⟨l, hl⟩
  dsimp only at h5
  rw [h5]
  have hsum : sumNat 25 (fun p => if hasBit (mask &&& lineMask l) p then 1 else 0) =
      sumNat 25 (fun p => if hasBit (lineMask l) p then (if hasBit mask p then 1 else 0) else 0) := by
    apply sumNat_congr
    intro p _
    rw [hasBit_and]
    cases hasBit mask p <;> cases hasBit (lineMask l) p <;> rfl
  rw [hsum, sum25_lineMask_eq hl (fun p => if hasBit mask p then 1 else 0)]

theorem line_has_two_out {B : Fin 5 × Fin 5 → Bool} (hB : Is4APFreePair B)
    {l : Nat} (hl : l < 30) :
    countOutMask25 (lineMask l) (fun p => B (pairOfIdx p)) ≥ 2 := by
  let A : Nat → Bool := fun p => B (pairOfIdx p)
  have hsum : countOutMask25 (lineMask l) A =
      sumNat 25 (fun p => if hasBit (lineMask l) p then (if !A p then 1 else 0) else 0) := by
    unfold countOutMask25
    apply sumNat_congr
    intro p _
    cases hasBit (lineMask l) p <;> cases A p <;> rfl
  rw [hsum, sum25_lineMask_eq hl (fun p => if !A p then 1 else 0)]
  have hline := affine_line_at_least_two_false hB (lineBase l) (lineDir l) (line_dir_ne_zero ⟨l, hl⟩)
  have hpt_eq : ∀ t : Fin 5, A (linePt l t) = B ((lineBase l).1 + t * (lineDir l).1, (lineBase l).2 + t * (lineDir l).2) := by
    intro t
    dsimp only [A, linePt]
    rw [pairOfIdx_idxOfPair]
  rw [hpt_eq 0, hpt_eq 1, hpt_eq 2, hpt_eq 3, hpt_eq 4]
  have hbool : ∀ b : Bool, (if !b then 1 else 0) = (if b then 0 else 1) := by intro b; cases b <;> rfl
  simp only [hbool]
  exact hline

theorem popcount25_lineMask_eq_5 : ∀ l : Fin 30, popcount25 (lineMask l.val) = 5 := by
  decide

theorem countInMask25_add_countOutMask25 (mask : Nat) (A : Nat → Bool) :
    countInMask25 mask A + countOutMask25 mask A = popcount25 mask := by
  unfold countInMask25 countOutMask25 popcount25
  rw [← sumNat_add]
  apply sumNat_congr
  intro p _
  cases hasBit mask p <;> cases A p <;> rfl

theorem countOutMask25_le_popcount25 (mask : Nat) (A : Nat → Bool) :
    countOutMask25 mask A ≤ popcount25 mask := by
  have h := countInMask25_add_countOutMask25 mask A
  omega

theorem countOutMask25_le_countOut25 (mask : Nat) (A : Nat → Bool) :
    countOutMask25 mask A ≤ countOut25 A := by
  unfold countOutMask25 countOut25
  apply sumNat_le
  intro p _
  cases hasBit mask p <;> cases A p <;> simp

theorem countOutMask25_or_disjoint {m1 m2 : Nat} (hdisj : (m1 &&& m2) = 0) (A : Nat → Bool) :
    countOutMask25 (m1 ||| m2) A = countOutMask25 m1 A + countOutMask25 m2 A := by
  unfold countOutMask25
  rw [← sumNat_add]
  apply sumNat_congr
  intro p _
  rw [hasBit_or]
  have hnot := hasBit_disjoint_of_and_zero hdisj p
  cases h1 : hasBit m1 p <;> cases h2 : hasBit m2 p <;> cases A p <;> simp_all

theorem countOutMask25_split_outM (lm outM : Nat) (A : Nat → Bool) :
    countOutMask25 lm A =
    countOutMask25 (lm &&& outM) A + countOutMask25 (lm &&& (all25 ^^^ outM)) A := by
  unfold countOutMask25
  rw [← sumNat_add]
  apply sumNat_congr
  intro p hp
  rw [hasBit_and, hasBit_and, hasBit_all25_xor outM hp]
  cases hasBit lm p <;> cases hasBit outM p <;> cases A p <;> rfl

theorem checkF5Pack_sound {B : Fin 5 × Fin 5 → Bool} (hB : Is4APFreePair B)
    (outM : Nat) (_hOut : ∀ p, p < 25 → hasBit outM p = true → B (pairOfIdx p) = false) :
    ∀ (ls : List Nat) (used acc : Nat),
      (used &&& outM) = 0 →
      acc ≤ countOutMask25 (used ||| outM) (fun p => B (pairOfIdx p)) →
      checkF5Pack outM used acc ls = true →
      countOut25 (fun p => B (pairOfIdx p)) > 13 := by
  intro ls
  induction ls with
  | nil =>
    intro used acc _ hacc hchk
    simp only [checkF5Pack, decide_eq_true_eq] at hchk
    have hle := countOutMask25_le_countOut25 (used ||| outM) (fun p => B (pairOfIdx p))
    omega
  | cons l rest ih =>
    intro used acc hdisjUO hacc hchk
    unfold checkF5Pack at hchk
    by_cases hl : l < 30
    · simp only [hl, ↓reduceIte] at hchk
      by_cases hoc : lineBitCount l outM < 2
      · simp only [hoc, ↓reduceIte] at hchk
        let lm := lineMask l
        let oc := lineBitCount l outM
        let rem := lm &&& (all25 ^^^ outM)
        by_cases hru : (lineMask l &&& (all25 ^^^ outM) &&& used) = 0
        · simp only [hru, beq_self_eq_true, ↓reduceIte] at hchk
          have hrem_out : (rem &&& outM) = 0 := by
            apply Nat.eq_of_testBit_eq
            intro i
            simp only [Nat.testBit_and, Nat.zero_testBit]
            dsimp only [rem, lm]
            by_cases hi : i < 25
            · have hall : ∀ q : Fin 25, all25.testBit q.val = true := by decide
              simp only [Nat.testBit_and, Nat.testBit_xor, hall ⟨i, hi⟩, Bool.true_xor]
              cases (lineMask l).testBit i <;> cases outM.testBit i <;> rfl
            · have hzero : ∀ l' : Fin 30, lineMask l'.val < 2 ^ 25 := by decide
              have hlt := hzero ⟨l, hl⟩
              have htb0 : (lineMask l).testBit i = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
              rw [Nat.testBit_and, htb0]
              rfl
          have hdisj_new : ((used ||| rem) &&& outM) = 0 := by
            rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_comm outM used, Nat.and_comm outM rem,
                hdisjUO, hrem_out]
            rfl
          have hrem_ge : countOutMask25 rem (fun p => B (pairOfIdx p)) ≥ 2 - oc := by
            have h2 := line_has_two_out hB hl
            have hsp := countOutMask25_split_outM (lineMask l) outM (fun p => B (pairOfIdx p))
            have hoc_eq : oc = popcount25 (lineMask l &&& outM) := by
              dsimp only [oc]
              rw [lineBitCount_eq_popcount25 hl outM, Nat.and_comm]
            have hle_oc : countOutMask25 (lineMask l &&& outM) (fun p => B (pairOfIdx p)) ≤ oc := by
              rw [hoc_eq]; exact countOutMask25_le_popcount25 (lineMask l &&& outM) _
            dsimp only [rem, lm]
            omega
          have hdisj_rem_uo : (rem &&& (used ||| outM)) = 0 := by
            rw [Nat.and_or_distrib_left, hru, hrem_out]; rfl
          have hadd_cnt : countOutMask25 ((used ||| rem) ||| outM) (fun p => B (pairOfIdx p)) =
              countOutMask25 (used ||| outM) (fun p => B (pairOfIdx p)) +
              countOutMask25 rem (fun p => B (pairOfIdx p)) := by
            have hrearr : (used ||| rem) ||| outM = (used ||| outM) ||| rem := by
              rw [Nat.or_assoc, Nat.or_comm rem outM, ← Nat.or_assoc]
            rw [hrearr]
            have hdisj_comm : ((used ||| outM) &&& rem) = 0 := by
              rw [Nat.and_comm]; exact hdisj_rem_uo
            exact countOutMask25_or_disjoint hdisj_comm _
          exact ih (used ||| rem) (acc + (2 - oc)) hdisj_new (by omega) hchk
        · simp [hru] at hchk
      · simp [hoc] at hchk
    · simp [hl] at hchk

theorem verifyF5Cert_sound {B : Fin 5 × Fin 5 → Bool} (hB : Is4APFreePair B) :
    ∀ (t : F5Cert) (inM outM outCnt : Nat),
      (∀ p, p < 25 → hasBit inM p = true → B (pairOfIdx p) = true) →
      (∀ p, p < 25 → hasBit outM p = true → B (pairOfIdx p) = false) →
      outCnt ≤ countOutMask25 outM (fun p => B (pairOfIdx p)) →
      verifyF5Cert t inM outM outCnt = true →
      countOut25 (fun p => B (pairOfIdx p)) > 13 := by
  intro t
  induction t with
  | tooManyOut =>
    intro inM outM outCnt _ _ hCnt hV
    simp only [verifyF5Cert, decide_eq_true_eq] at hV
    have hle := countOutMask25_le_countOut25 outM (fun p => B (pairOfIdx p))
    omega
  | contra l =>
    intro inM outM outCnt hIn _ _ hV
    simp only [verifyF5Cert, Bool.and_eq_true, decide_eq_true_eq] at hV
    obtain ⟨hl, hge4⟩ := hV
    rw [lineBitCount_eq_popcount25 hl inM] at hge4
    have hin_ge4 : countInMask25 (lineMask l) (fun p => B (pairOfIdx p)) ≥ 4 := by
      calc 4 ≤ popcount25 (inM &&& lineMask l) := hge4
        _ ≤ countInMask25 (lineMask l) (fun p => B (pairOfIdx p)) := by
            unfold popcount25 countInMask25
            apply sumNat_le
            intro p hp
            rw [hasBit_and]
            cases hi : hasBit inM p
            · simp
            · cases hlbit : hasBit (lineMask l) p
              · simp
              · simp [hIn p hp hi]
    have htot := countInMask25_add_countOutMask25 (lineMask l) (fun p => B (pairOfIdx p))
    have hpop : popcount25 (lineMask l) = 5 := popcount25_lineMask_eq_5 ⟨l, hl⟩
    have h2 := line_has_two_out hB hl
    omega
  | pack ls =>
    intro inM outM outCnt _ hOut hCnt hV
    simp only [verifyF5Cert] at hV
    have hdisj : (0 &&& outM) = 0 := Nat.zero_and outM
    have hor : (0 ||| outM) = outM := Nat.zero_or outM
    exact checkF5Pack_sound hB outM hOut ls 0 outCnt hdisj (by rw [hor]; exact hCnt) hV
  | unit x l nxt ih =>
    intro inM outM outCnt hIn hOut hCnt hV
    simp only [verifyF5Cert, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hV
    obtain ⟨⟨⟨⟨⟨⟨hx, hnotIn⟩, hnotOut⟩, hl⟩, hxl⟩, hge3⟩, hNxt⟩ := hV
    rw [lineBitCount_eq_popcount25 hl inM] at hge3
    have hBx : B (pairOfIdx x) = false := by
      cases hval : B (pairOfIdx x)
      · rfl
      · have hin_ge4 : countInMask25 (lineMask l) (fun p => B (pairOfIdx p)) ≥ 4 := by
          have hadd1 : popcount25 (inM &&& lineMask l) + 1 ≤
              countInMask25 (lineMask l) (fun p => B (pairOfIdx p)) := by
            unfold popcount25 countInMask25
            have h1 : sumNat 25 (fun p => if hasBit (inM &&& lineMask l) p then 1 else 0) + 1 =
                sumNat 25 (fun p => (if hasBit (inM &&& lineMask l) p then 1 else 0) +
                  (if p = x then 1 else 0)) := by
              rw [sumNat_add, sumNat_indicator hx (fun _ => 1)]
            rw [h1]
            apply sumNat_le
            intro p hp
            rw [hasBit_and]
            by_cases hpx : p = x
            · subst hpx; simp [hnotIn, hxl, hval]
            · simp only [hpx, ↓reduceIte, Nat.add_zero]
              cases hi : hasBit inM p
              · simp
              · cases hlb : hasBit (lineMask l) p
                · simp
                · simp [hIn p hp hi]
          omega
        have htot := countInMask25_add_countOutMask25 (lineMask l) (fun p => B (pairOfIdx p))
        have hpop : popcount25 (lineMask l) = 5 := popcount25_lineMask_eq_5 ⟨l, hl⟩
        have h2 := line_has_two_out hB hl
        omega
    have hOut' : ∀ p, p < 25 → hasBit (setBit outM x) p = true → B (pairOfIdx p) = false := by
      intro p hp hb
      rw [hasBit_setBit, Bool.or_eq_true, beq_iff_eq] at hb
      rcases hb with h1 | rfl
      · exact hOut p hp h1
      · exact hBx
    have hCnt' : outCnt + 1 ≤ countOutMask25 (setBit outM x) (fun p => B (pairOfIdx p)) := by
      have hinc : countOutMask25 (setBit outM x) (fun p => B (pairOfIdx p)) =
          countOutMask25 outM (fun p => B (pairOfIdx p)) + 1 := by
        calc countOutMask25 (setBit outM x) (fun p => B (pairOfIdx p))
            = sumNat 25 (fun p => (if hasBit outM p && !B (pairOfIdx p) then 1 else 0) +
                (if p = x then 1 else 0)) := by
              unfold countOutMask25
              apply sumNat_congr
              intro p _
              rw [hasBit_setBit]
              by_cases hpx : p = x
              · subst hpx; simp [hnotOut, hBx]
              · simp [hpx]
          _ = countOutMask25 outM (fun p => B (pairOfIdx p)) +
                sumNat 25 (fun p => if p = x then 1 else 0) := sumNat_add 25 _ _
          _ = countOutMask25 outM (fun p => B (pairOfIdx p)) + 1 := by
              rw [sumNat_indicator hx (fun _ => 1)]
      omega
    exact ih inM (setBit outM x) (outCnt + 1) hIn hOut' hCnt' hNxt
  | branch x tIn tOut ihIn ihOut =>
    intro inM outM outCnt hIn hOut hCnt hV
    simp only [verifyF5Cert, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hV
    obtain ⟨⟨⟨⟨hx, _⟩, hnotOut⟩, hVIn⟩, hVOut⟩ := hV
    cases hBx : B (pairOfIdx x)
    · have hOut' : ∀ p, p < 25 → hasBit (setBit outM x) p = true → B (pairOfIdx p) = false := by
        intro p hp hb
        rw [hasBit_setBit, Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb with h1 | rfl
        · exact hOut p hp h1
        · exact hBx
      have hCnt' : outCnt + 1 ≤ countOutMask25 (setBit outM x) (fun p => B (pairOfIdx p)) := by
        have hinc : countOutMask25 (setBit outM x) (fun p => B (pairOfIdx p)) =
            countOutMask25 outM (fun p => B (pairOfIdx p)) + 1 := by
          calc countOutMask25 (setBit outM x) (fun p => B (pairOfIdx p))
              = sumNat 25 (fun p => (if hasBit outM p && !B (pairOfIdx p) then 1 else 0) +
                  (if p = x then 1 else 0)) := by
                unfold countOutMask25
                apply sumNat_congr
                intro p _
                rw [hasBit_setBit]
                by_cases hpx : p = x
                · subst hpx; simp [hnotOut, hBx]
                · simp [hpx]
            _ = countOutMask25 outM (fun p => B (pairOfIdx p)) +
                  sumNat 25 (fun p => if p = x then 1 else 0) := sumNat_add 25 _ _
            _ = countOutMask25 outM (fun p => B (pairOfIdx p)) + 1 := by
                rw [sumNat_indicator hx (fun _ => 1)]
        omega
      exact ihOut inM (setBit outM x) (outCnt + 1) hIn hOut' hCnt' hVOut
    · have hIn' : ∀ p, p < 25 → hasBit (setBit inM x) p = true → B (pairOfIdx p) = true := by
        intro p hp hb
        rw [hasBit_setBit, Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb with h1 | rfl
        · exact hIn p hp h1
        · exact hBx
      exact ihIn (setBit inM x) outM outCnt hIn' hOut hCnt hVIn

/-- Pure-kernel evaluation of the 2,787-node refutation certificate (`initIn = 35 = {0, 1, 5}`). -/
theorem cert_F5_sq_verify : verifyF5Cert cert_F5_sq 35 0 0 = true := by
  decide

/-- Exact 2D upper bound: `r_4(F_5^2) <= 11` (`0.4400 * 25` vs trivial `0.6000 * 25`). -/
theorem r4_F5_2_upper (A : (Fin 2 → Fin 5) → Bool) (hA : Is4APFreeF5 2 A) :
    cardF5 2 A ≤ 11 := by
  rw [cardF5_two_eq_cardPair]
  by_cases hle : cardPair (fun q => A (vec2OfPair q)) ≤ 11
  · exact hle
  · have hge12 : 12 ≤ cardPair (fun q => A (vec2OfPair q)) := by omega
    obtain ⟨B, hB, hcardB, h00, h01, h10⟩ :=
      exists_agl25_normalized (fun q => A (vec2OfPair q)) (is4APFreePair_of_vec2 A hA) hge12
    have hIn : ∀ p, p < 25 → hasBit 35 p = true → B (pairOfIdx p) = true := by
      intro p hp hb
      have hcases : p = 0 ∨ p = 1 ∨ p = 5 := by
        have hdec : ∀ q : Fin 25, hasBit 35 q.val = true → q.val = 0 ∨ q.val = 1 ∨ q.val = 5 := by decide
        exact hdec ⟨p, hp⟩ hb
      rcases hcases with rfl | rfl | rfl
      · exact h00
      · exact h01
      · exact h10
    have hOut : ∀ p, p < 25 → hasBit 0 p = true → B (pairOfIdx p) = false := by
      intro p _ hb; rw [hasBit_zero] at hb; exact Bool.noConfusion hb
    have hgt13 := verifyF5Cert_sound hB cert_F5_sq 35 0 0 hIn hOut (Nat.zero_le _) cert_F5_sq_verify
    have hsum := countIn25_add_countOut25 (fun p => B (pairOfIdx p))
    have hB12 : 12 ≤ countIn25 (fun p => B (pairOfIdx p)) := by
      unfold cardPair at hcardB hge12; omega
    omega

/-- Exact 11-point witness `witnessFn_F5_sq` is 4-AP-free in `F_5^2`. -/
theorem r4_F5_2_witness_free : Is4APFreeF5 2 witnessFn_F5_sq := by
  intro x d ⟨i, hi⟩
  have hdec : ∀ (x0 x1 d0 d1 : Fin 5), (d0 ≠ 0 ∨ d1 ≠ 0) →
      ∃ j : Fin 4, witness_F5_sq.contains
        (idxOfPair (x0 + ⟨j.val, by omega⟩ * d0, x1 + ⟨j.val, by omega⟩ * d1)) = false := by
    decide
  have hnz : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    match i with
    | ⟨0, _⟩ => exact Or.inl hi
    | ⟨1, _⟩ => exact Or.inr hi
  obtain ⟨j, hj⟩ := hdec (x 0) (x 1) (d 0) (d 1) hnz
  refine ⟨j, ?_⟩
  exact hj

/-- Exact 11-point witness `witnessFn_F5_sq` has cardinality 11. -/
theorem r4_F5_2_witness_card : cardF5 2 witnessFn_F5_sq = 11 := by
  decide

/-! ### Part 4: Universal All-`n >= 2` Bound & Affine-Subspace Density-Increment Preservation -/

theorem is4APFreeF5_slice {n : Nat} {A : (Fin (n + 1) → Fin 5) → Bool}
    (hA : Is4APFreeF5 (n + 1) A) (c : Fin 5) :
    Is4APFreeF5 n (fun v => A (cons5 c v)) := by
  intro x d ⟨i, hi⟩
  obtain ⟨j, hj⟩ := hA (cons5 c x) (cons5 0 d) ⟨⟨i.val + 1, by omega⟩, by simpa [cons5] using hi⟩
  refine ⟨j, ?_⟩
  have hvec : (fun k : Fin (n + 1) => cons5 c x k + ⟨j.val, by omega⟩ * cons5 0 d k) =
      cons5 c (fun k => x k + ⟨j.val, by omega⟩ * d k) := by
    funext k
    match k with
    | ⟨0, _⟩ =>
      have hz : ∀ a t : Fin 5, a + t * 0 = a := by decide
      simp [cons5, hz]
    | ⟨r + 1, _⟩ => rfl
  rw [hvec] at hj
  exact hj

/-- Universal all-dimension `F_5^n` upper bound (`M03` finite-field model):
    for EVERY `n >= 2` and EVERY 4-AP-free subset `A` of `F_5^n`,
      `|A| <= 11 * 5^(n - 2)` (`0.44 * 5^n` vs trivial `0.60 * 5^n`). -/
theorem r4_F5_pow_upper (n : Nat) (hn : 2 ≤ n) (A : (Fin n → Fin 5) → Bool)
    (hA : Is4APFreeF5 n A) :
    cardF5 n A ≤ 11 * 5 ^ (n - 2) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        simpa using r4_F5_2_upper A hA
      | succ k =>
        have hge : 2 ≤ k + 1 + 1 := by omega
        change cardF5 (k + 1 + 1) (fun v => A (cons5 0 v)) +
               cardF5 (k + 1 + 1) (fun v => A (cons5 1 v)) +
               cardF5 (k + 1 + 1) (fun v => A (cons5 2 v)) +
               cardF5 (k + 1 + 1) (fun v => A (cons5 3 v)) +
               cardF5 (k + 1 + 1) (fun v => A (cons5 4 v)) ≤ 11 * 5 ^ (k + 3 - 2)
        have h0 := ih hge (fun v => A (cons5 0 v)) (is4APFreeF5_slice hA 0)
        have h1 := ih hge (fun v => A (cons5 1 v)) (is4APFreeF5_slice hA 1)
        have h2 := ih hge (fun v => A (cons5 2 v)) (is4APFreeF5_slice hA 2)
        have h3 := ih hge (fun v => A (cons5 3 v)) (is4APFreeF5_slice hA 3)
        have h4 := ih hge (fun v => A (cons5 4 v)) (is4APFreeF5_slice hA 4)
        have hpow : 11 * 5 ^ (k + 1) = 5 * (11 * 5 ^ k) := by
          rw [Nat.pow_succ]
          calc 11 * (5 ^ k * 5)
              = (11 * 5 ^ k) * 5 := (Nat.mul_assoc 11 (5 ^ k) 5).symm
            _ = 5 * (11 * 5 ^ k) := Nat.mul_comm _ 5
        have hsub1 : k + 1 + 1 - 2 = k := by omega
        have hsub2 : k + 3 - 2 = k + 1 := by omega
        rw [hsub1] at h0 h1 h2 h3 h4
        rw [hsub2, hpow]
        omega

/-- Affine-subspace density-increment preservation in `F_5^n`:
    restricting any 4-AP-free subset `A` of `F_5^n` to any injective affine subspace
    `x |-> v0 + L(x)` preserves 4-AP-freeness identically. -/
theorem is4APFreeF5_restrict_affine {m n : Nat}
    (v0 : Fin n → Fin 5) (L : (Fin m → Fin 5) → (Fin n → Fin 5))
    (hAdd : ∀ x y i, L (fun r => x r + y r) i = L x i + L y i)
    (hScale : ∀ (c : Fin 5) x i, L (fun r => c * x r) i = c * L x i)
    (hInj : ∀ d, (∃ r : Fin m, d r ≠ 0) → ∃ i : Fin n, L d i ≠ 0)
    (A : (Fin n → Fin 5) → Bool) (hA : Is4APFreeF5 n A) :
    Is4APFreeF5 m (fun x => A (fun i => v0 i + L x i)) := by
  intro x d hd
  obtain ⟨j, hj⟩ := hA (fun i => v0 i + L x i) (L d) (hInj d hd)
  refine ⟨j, ?_⟩
  dsimp only
  have hvec : (fun i => v0 i + L (fun r => x r + ⟨j.val, by omega⟩ * d r) i) =
      (fun i => (v0 i + L x i) + ⟨j.val, by omega⟩ * L d i) := by
    funext i
    rw [hAdd, hScale]
    have hassoc : ∀ a b c : Fin 5, a + (b + c) = a + b + c := by decide
    exact hassoc _ _ _
  rw [hvec]
  exact hj

end FiniteFieldF5
