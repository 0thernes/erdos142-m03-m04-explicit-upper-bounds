import KFreeUpperBounds

/-
Zero-Mathlib Lean 4.36.0 Higher-Order Gowers Uniformity & Generalized von Neumann Engine
for M03 (4-APs / U^3) and M04 (all k-APs / U^{k-1}).

Main machine-checked theorems (zero `sorry`, zero `native_decide`, zero Mathlib):
  1. Exact integer Lagrange Cauchy-Schwarz (`cauchy_schwarz_int`) and iterated power-of-2
     Jensen/Holder inequality (`sumRange_pow_two_pow_le`).
  2. Bijective modular summation invariance (`sumRange_bij`, `sumMod_translate`,
     `sumMod_neg`, `sumMod_mul_unit`) via self-contained Bezout modular inverses.
  3. Inductive cyclic Gowers uniformity energy `gowersEnergy N s f` for all orders s >= 0:
       - Non-negativity for all s >= 1 (`gowersEnergy_nonneg`).
       - Monotonicity ||f||_{U^s} <= ||f||_{U^{s+1}} for all s >= 1 (`gowersEnergy_mono_all_s`).
  4. All-k Generalized von Neumann Theorem (`generalized_von_neumann_all_k`, M04) and its
     explicit 4-AP specialization (`generalized_von_neumann_4AP`, M03):
       (Lambda_k(f_0, ..., f_{k-1}))^{2^{k-1}} <= N^{2^k - k} * M^{(k-1) * 2^{k-1}} * E_{k-1}(f_{k-1}).
  5. Quantitative 4-AP-Free Large-U^3 Obstruction Theorem (`fourAP_free_large_U3`, M03)
     and its direct interval embedding (`interval_4AP_free_large_U3`):
       (|A|^4 - N^2 |A|)^8 <= 256 * N^20 * E_3(N * 1_A - |A|)
     (explicit constant 1/2: ||1_A - alpha||_{U^3} >= (alpha^4 - alpha / N) / 2).
  6. Exact k=3 -> k=4 Quadratic Phase Obstruction:
       - Vanishing of 3rd discrete derivative on all quadratics (`quadratic_third_deriv_zero`).
       - Concrete cyclic Z/4Z quadratic phase separation (`quad_phase_Z4_separation`):
         E_1 = 0, E_2 = 32 = (1/2) * 4^3, E_3 = 256 = 4^4.
       - All-dimension exponential U^2-vs-U^3 separation on F_2^{2m} (`bent_gowers_U2`,
         `bent_gowers_U3`): for EVERY m >= 0, the quadratic bent function f(x, y) = (-1)^{<x, y>}
         has E_2(f) = (2^{2m})^2 (normalized U^2^4 = 2^{-2m} -> 0) while E_3(f) = (2^{2m})^4
         (normalized U^3 = 1).

Honest Scope Boundary:
  - Asymptotic upper bounds r_4(N) << N / (log N)^c (Green-Tao 2017) and
    r_k(N) << N / exp((loglog N)^{c_k}) (Leng-Sah-Sawhney 2024) remain external prose leaders.
  - This module formalizes the exact higher-order Gowers uniformity / Generalized von Neumann
    engine and quantitative U^3 obstruction separating k=3 from k>=4 in pure Lean 4.36.0.

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
License: Apache-2.0
-/

namespace GowersHigherOrder

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` in exact integer arithmetic. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Cyclic sum over `Z/NZ`: `sum_{x=0}^{N-1} f (x % N)`. -/
def sumMod (N : Nat) (f : Nat → Int) : Int :=
  sumRange N (fun x => f (x % N))

/-- Discrete multiplicative derivative on `Z/NZ`: `(Delta_h f)(x) = f(x) * f(x + h)`. -/
def mulShift (N h : Nat) (f : Nat → Int) (x : Nat) : Int :=
  f (x % N) * f ((x + h) % N)

/-- Exact integer cyclic Gowers uniformity energy `E_s(f) = N^{s+1} * ||f||_{U^s}^{2^s}` on `Z/NZ`. -/
def gowersEnergy (N : Nat) : Nat → (Nat → Int) → Int
  | 0, f => sumMod N f
  | s + 1, f => sumMod N (fun h => gowersEnergy N s (mulShift N h f))

/-- Pointwise product of `k` functions along the cyclic arithmetic progression `(x, x+d, ..., x+(k-1)d)`. -/
def prodAP (N : Nat) : Nat → (Nat → Nat → Int) → Nat → Nat → Int
  | 0, _, _, _ => 1
  | m + 1, f, x, d => prodAP N m f x d * f m ((x + m * d) % N)

/-- Multilinear cyclic `k`-AP counting form `Lambda_k(f_0, ..., f_{k-1})` over `Z/NZ`. -/
def lambdaAP (N k : Nat) (f : Nat → Nat → Int) : Int :=
  sumMod N (fun x => sumMod N (fun d => prodAP N k f x d))

/-- A subset `A` of `Z/NZ` is cyclic 4-AP-free if every 4-AP with `d % N != 0` misses `A`. -/
def Is4APFreeMod (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d : Nat, d % N ≠ 0 → ∃ j : Nat, j < 4 ∧ A ((x + j * d) % N) = false

/-- Indicator `1_A(x % N)` in `Int`. -/
def indMod (N : Nat) (A : Nat → Bool) (x : Nat) : Int :=
  if A (x % N) then 1 else 0

/-- Cardinality of `A` on `{0, ..., N - 1}` in `Int`. -/
def cardMod (N : Nat) (A : Nat → Bool) : Int :=
  sumMod N (indMod N A)

/-- Balanced integer function `f_A(x) = N * 1_A(x) - |A|` on `Z/NZ`. -/
def balancedFn (N : Nat) (A : Nat → Bool) (x : Nat) : Int :=
  (N : Int) * indMod N A x - cardMod N A

/-- Zero-padding of an interval subset of `{0, ..., n - 1}` into `Z/MZ`. -/
def padInterval (n : Nat) (A : Nat → Bool) (x : Nat) : Bool :=
  if x < n then A x else false

/-- Concrete cyclic `Z/4Z` quadratic phase `(-1)^{x(x-1)/2} = [1, 1, -1, -1]`. -/
def quadZ4 (x : Nat) : Int :=
  if x % 4 < 2 then 1 else -1

/-- Binary inner-product parity `<x, y> mod 2` on `m`-bit vectors. -/
def innerParity : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | m + 1, x, y => xor ((x % 2 == 1) && (y % 2 == 1)) (innerParity m (x / 2) (y / 2))

/-- Quadratic bent function `(-1)^{<x, y>}` on `F_2^m x F_2^m`. -/
def bentFn (m x y : Nat) : Int :=
  if innerParity m x y then -1 else 1

/-- Multiplicative derivative on `F_2^m x F_2^m` (coordinatewise XOR). -/
def mulShiftF2 (h k : Nat) (f : Nat → Nat → Int) (x y : Nat) : Int :=
  f x y * f (x ^^^ h) (y ^^^ k)

/-- Exact integer Gowers uniformity energy on `F_2^m x F_2^m` (`|G| = 2^{2m}`). -/
def gowersEnergyF2 (m : Nat) : Nat → (Nat → Nat → Int) → Int
  | 0, f => sumRange (2 ^ m) (fun x => sumRange (2 ^ m) (fun y => f x y))
  | s + 1, f => sumRange (2 ^ m) (fun h => sumRange (2 ^ m) (fun k =>
      gowersEnergyF2 m s (mulShiftF2 h k f)))

/-! ### Part 1: Basic Exact Summation Algebra -/

theorem int_sq (a : Int) : a ^ 2 = a * a := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]

theorem int_pow_three (a : Int) : a ^ 3 = a * a * a := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]

theorem int_pow_four (a : Int) : a ^ 4 = a * a * a * a := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]

theorem nat_le_two_pow (m : Nat) : m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ t ih =>
    have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
    omega

theorem sumRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih, Int.mul_add]

theorem sumRange_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih, Int.add_mul]

theorem sumRange_const (n : Nat) (c : Int) :
    sumRange n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  rw [sumRange_const, Int.mul_zero]

theorem sumRange_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem sumRange_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem sumRange_swap (m n : Nat) (F : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => F i j)) =
    sumRange n (fun j => sumRange m (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    exact (sumRange_zero n).symm
  | succ m ih =>
    simp only [sumRange, ih]
    rw [← sumRange_add]

theorem sumRange_mul_sumRange (m n : Nat) (f g : Nat → Int) :
    sumRange m f * sumRange n g = sumRange m (fun i => sumRange n (fun j => f i * g j)) := by
  rw [← sumRange_mul_right]
  apply sumRange_congr
  intro i _
  rw [← sumRange_mul_left]

theorem sq_nonneg_int (a : Int) : 0 ≤ a ^ 2 := by
  rw [int_sq]
  by_cases ha : 0 ≤ a
  · exact Int.mul_nonneg ha ha
  · have hna : 0 ≤ -a := by omega
    have h := Int.mul_nonneg hna hna
    rw [Int.neg_mul_neg] at h
    exact h

theorem sq_le_sq_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  rw [int_sq, int_sq]
  have hb : 0 ≤ b := Int.le_trans ha hab
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha) (Int.mul_le_mul_of_nonneg_right hab hb)

theorem pow_nonneg_int {a : Int} (ha : 0 ≤ a) (e : Nat) : 0 ≤ a ^ e := by
  induction e with
  | zero => simp
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih ha

theorem pow_two_pow_nonneg (a : Int) (r : Nat) (hr : 1 ≤ r) : 0 ≤ a ^ (2 ^ r) := by
  cases r with
  | zero => omega
  | succ r' =>
    have heq : 2 ^ (r' + 1) = 2 ^ r' * 2 := Nat.pow_succ 2 r'
    rw [heq, Int.pow_mul]
    exact sq_nonneg_int _

theorem pow_le_pow_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (e : Nat) :
    a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have hb : 0 ≤ b := Int.le_trans ha hab
    exact Int.le_trans
      (Int.mul_le_mul_of_nonneg_right ih ha)
      (Int.mul_le_mul_of_nonneg_left hab (pow_nonneg_int hb e))

theorem add_sq_le_two_sq (a b : Int) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h : 0 ≤ (a - b) ^ 2 := sq_nonneg_int (a - b)
  rw [int_sq] at h
  rw [int_sq, int_sq, int_sq]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcomm : b * a = a * b := Int.mul_comm b a
  rw [hcomm] at h ⊢
  omega

theorem add_pow_eight_le (a b : Int) : (a + b) ^ 8 ≤ 128 * (a ^ 8 + b ^ 8) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := add_sq_le_two_sq a b
  have h2 : ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 :=
    sq_le_sq_of_nonneg (sq_nonneg_int _) h1
  have h3 : (2 * (a ^ 2 + b ^ 2)) ^ 2 ≤ 4 * (2 * ((a ^ 2) ^ 2 + (b ^ 2) ^ 2)) := by
    rw [Int.mul_pow]
    have hc : (2 : Int) ^ 2 = 4 := by decide
    rw [hc]
    exact Int.mul_le_mul_of_nonneg_left (add_sq_le_two_sq (a ^ 2) (b ^ 2)) (by omega)
  have h4 : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
    have ht := Int.le_trans h2 h3
    rw [← Int.pow_mul, ← Int.pow_mul, ← Int.pow_mul] at ht
    change (a + b) ^ 4 ≤ 4 * (2 * (a ^ 4 + b ^ 4)) at ht
    omega
  have h5 : ((a + b) ^ 4) ^ 2 ≤ (8 * (a ^ 4 + b ^ 4)) ^ 2 := by
    have hnonneg : 0 ≤ (a + b) ^ 4 := by
      change 0 ≤ (a + b) ^ (2 * 2)
      rw [Int.pow_mul]; exact sq_nonneg_int _
    exact sq_le_sq_of_nonneg hnonneg h4
  have h6 : (8 * (a ^ 4 + b ^ 4)) ^ 2 ≤ 64 * (2 * ((a ^ 4) ^ 2 + (b ^ 4) ^ 2)) := by
    rw [Int.mul_pow]
    have hc : (8 : Int) ^ 2 = 64 := by decide
    rw [hc]
    exact Int.mul_le_mul_of_nonneg_left (add_sq_le_two_sq (a ^ 4) (b ^ 4)) (by omega)
  have ht := Int.le_trans h5 h6
  rw [← Int.pow_mul, ← Int.pow_mul, ← Int.pow_mul] at ht
  change (a + b) ^ 8 ≤ 64 * (2 * (a ^ 8 + b ^ 8)) at ht
  omega

/-- Exact integer Lagrange Cauchy-Schwarz inequality. -/
theorem cauchy_schwarz_int (n : Nat) (f g : Nat → Int) :
    (sumRange n (fun i => f i * g i)) ^ 2 ≤
    sumRange n (fun i => (f i) ^ 2) * sumRange n (fun i => (g i) ^ 2) := by
  have hnonneg : 0 ≤ sumRange n (fun i => sumRange n (fun j => (f i * g j - f j * g i) ^ 2)) := by
    apply sumRange_nonneg
    intro i _
    apply sumRange_nonneg
    intro j _
    exact sq_nonneg_int _
  have hexpand : ∀ i j : Nat,
      (f i * g j - f j * g i) ^ 2 =
      (f i) ^ 2 * (g j) ^ 2 + (f j) ^ 2 * (g i) ^ 2 - 2 * ((f i * g i) * (f j * g j)) := by
    intro i j
    rw [int_sq, int_sq, int_sq, int_sq, int_sq]
    have h1 : (f i * g j - f j * g i) * (f i * g j - f j * g i) =
        f i * g j * (f i * g j) - f i * g j * (f j * g i) -
        f j * g i * (f i * g j) + f j * g i * (f j * g i) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h2 : f i * g j * (f i * g j) = f i * f i * (g j * g j) := by
      calc f i * g j * (f i * g j)
          = f i * (g j * (f i * g j)) := Int.mul_assoc _ _ _
        _ = f i * (f i * (g j * g j)) := by
            rw [← Int.mul_assoc (g j), Int.mul_comm (g j) (f i), Int.mul_assoc]
        _ = f i * f i * (g j * g j) := (Int.mul_assoc _ _ _).symm
    have h3 : f j * g i * (f j * g i) = f j * f j * (g i * g i) := by
      calc f j * g i * (f j * g i)
          = f j * (g i * (f j * g i)) := Int.mul_assoc _ _ _
        _ = f j * (f j * (g i * g i)) := by
            rw [← Int.mul_assoc (g i), Int.mul_comm (g i) (f j), Int.mul_assoc]
        _ = f j * f j * (g i * g i) := (Int.mul_assoc _ _ _).symm
    have h4 : f i * g j * (f j * g i) = f i * g i * (f j * g j) := by
      calc f i * g j * (f j * g i)
          = f i * (g j * (f j * g i)) := Int.mul_assoc _ _ _
        _ = f i * (g i * (f j * g j)) := by
            rw [Int.mul_comm (f j) (g i), ← Int.mul_assoc (g j), Int.mul_comm (g j) (g i),
                Int.mul_assoc, Int.mul_comm (g j) (f j)]
        _ = f i * g i * (f j * g j) := (Int.mul_assoc _ _ _).symm
    have h5 : f j * g i * (f i * g j) = f i * g i * (f j * g j) := by
      rw [Int.mul_comm (f j * g i) (f i * g j), h4]
    rw [h1, h2, h3, h4, h5]
    omega
  have hident : sumRange n (fun i => sumRange n (fun j => (f i * g j - f j * g i) ^ 2)) =
      2 * (sumRange n (fun i => (f i) ^ 2) * sumRange n (fun i => (g i) ^ 2) -
           (sumRange n (fun i => f i * g i)) ^ 2) := by
    have hs1 : sumRange n (fun i => sumRange n (fun j => (f i * g j - f j * g i) ^ 2)) =
        sumRange n (fun i => sumRange n (fun j =>
          (f i) ^ 2 * (g j) ^ 2 + (f j) ^ 2 * (g i) ^ 2 - 2 * ((f i * g i) * (f j * g j)))) := by
      apply sumRange_congr; intro i _; apply sumRange_congr; intro j _; exact hexpand i j
    rw [hs1]
    have hsplit : sumRange n (fun i => sumRange n (fun j =>
          (f i) ^ 2 * (g j) ^ 2 + (f j) ^ 2 * (g i) ^ 2 - 2 * ((f i * g i) * (f j * g j)))) =
        sumRange n (fun i => sumRange n (fun j => (f i) ^ 2 * (g j) ^ 2)) +
        sumRange n (fun i => sumRange n (fun j => (f j) ^ 2 * (g i) ^ 2)) -
        sumRange n (fun i => sumRange n (fun j => 2 * ((f i * g i) * (f j * g j)))) := by
      simp only [sumRange_sub, sumRange_add]
    rw [hsplit]
    have hA : sumRange n (fun i => sumRange n (fun j => (f i) ^ 2 * (g j) ^ 2)) =
        sumRange n (fun i => (f i) ^ 2) * sumRange n (fun j => (g j) ^ 2) :=
      (sumRange_mul_sumRange n n (fun i => (f i) ^ 2) (fun j => (g j) ^ 2)).symm
    have hB : sumRange n (fun i => sumRange n (fun j => (f j) ^ 2 * (g i) ^ 2)) =
        sumRange n (fun i => (f i) ^ 2) * sumRange n (fun j => (g j) ^ 2) := by
      rw [sumRange_swap]
      exact (sumRange_mul_sumRange n n (fun j => (f j) ^ 2) (fun i => (g i) ^ 2)).symm
    have hC : sumRange n (fun i => sumRange n (fun j => 2 * ((f i * g i) * (f j * g j)))) =
        2 * (sumRange n (fun i => f i * g i)) ^ 2 := by
      have hpull : sumRange n (fun i => sumRange n (fun j => 2 * ((f i * g i) * (f j * g j)))) =
          2 * sumRange n (fun i => sumRange n (fun j => (f i * g i) * (f j * g j))) := by
        rw [← sumRange_mul_left]
        apply sumRange_congr; intro i _; rw [sumRange_mul_left]
      rw [hpull, ← sumRange_mul_sumRange, int_sq]
    rw [hA, hB, hC]
    omega
  rw [hident] at hnonneg
  omega

/-- Cauchy-Schwarz against the all-ones vector. -/
theorem cauchy_schwarz_ones (n : Nat) (f : Nat → Int) :
    (sumRange n f) ^ 2 ≤ (n : Int) * sumRange n (fun i => (f i) ^ 2) := by
  have h := cauchy_schwarz_int n f (fun _ => 1)
  have hf : sumRange n (fun i => f i * 1) = sumRange n f := by
    apply sumRange_congr; intro i _; exact Int.mul_one _
  have hg : sumRange n (fun _ => (1 : Int) ^ 2) = (n : Int) := by
    have : (1 : Int) ^ 2 = 1 := by decide
    simp only [this, sumRange_const, Int.mul_one]
  rw [hf, hg, Int.mul_comm] at h
  exact h

/-- Iterated power-of-2 Cauchy-Schwarz / Jensen inequality for all `r >= 1`. -/
theorem sumRange_pow_two_pow_le (N : Nat) (a : Nat → Int) (r : Nat) (hr : 1 ≤ r) :
    (sumRange N a) ^ (2 ^ r) ≤ (N : Int) ^ (2 ^ r - 1) * sumRange N (fun i => (a i) ^ (2 ^ r)) := by
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero =>
      simp only [Nat.zero_add, Nat.pow_one]
      have h1 : 2 - 1 = 1 := rfl
      rw [h1, Int.pow_one]
      exact cauchy_schwarz_ones N a
    | succ k =>
      have hr' : 1 ≤ k + 1 := by omega
      have hih := ih hr'
      have hnonneg : 0 ≤ (sumRange N a) ^ (2 ^ (k + 1)) := pow_two_pow_nonneg _ (k + 1) hr'
      have hsq := sq_le_sq_of_nonneg hnonneg hih
      have hlhs : ((sumRange N a) ^ (2 ^ (k + 1))) ^ 2 = (sumRange N a) ^ (2 ^ (k + 2)) := by
        rw [← Int.pow_mul, ← Nat.pow_succ]
      rw [hlhs] at hsq
      have hcs := cauchy_schwarz_ones N (fun i => (a i) ^ (2 ^ (k + 1)))
      have hrhs_sq :
          ((N : Int) ^ (2 ^ (k + 1) - 1) * sumRange N (fun i => (a i) ^ (2 ^ (k + 1)))) ^ 2 =
          (N : Int) ^ (2 * (2 ^ (k + 1) - 1)) * (sumRange N (fun i => (a i) ^ (2 ^ (k + 1)))) ^ 2 := by
        rw [Int.mul_pow, ← Int.pow_mul, Nat.mul_comm _ 2]
      rw [hrhs_sq] at hsq
      have hNpow : 0 ≤ (N : Int) ^ (2 * (2 ^ (k + 1) - 1)) :=
        pow_nonneg_int (Int.natCast_nonneg N) _
      have hstep :
          (N : Int) ^ (2 * (2 ^ (k + 1) - 1)) * (sumRange N (fun i => (a i) ^ (2 ^ (k + 1)))) ^ 2 ≤
          (N : Int) ^ (2 * (2 ^ (k + 1) - 1)) *
            ((N : Int) * sumRange N (fun i => ((a i) ^ (2 ^ (k + 1))) ^ 2)) :=
        Int.mul_le_mul_of_nonneg_left hcs hNpow
      have hcomb := Int.le_trans hsq hstep
      have hexp : (2 * (2 ^ (k + 1) - 1)).succ = 2 ^ (k + 2) - 1 := by
        have hge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
        have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hNcomb :
          (N : Int) ^ (2 * (2 ^ (k + 1) - 1)) *
            ((N : Int) * sumRange N (fun i => ((a i) ^ (2 ^ (k + 1))) ^ 2)) =
          (N : Int) ^ (2 ^ (k + 2) - 1) * sumRange N (fun i => (a i) ^ (2 ^ (k + 2))) := by
        rw [← Int.mul_assoc, ← Int.pow_succ, hexp]
        congr 1
        apply sumRange_congr
        intro i _
        rw [← Int.pow_mul, ← Nat.pow_succ]
      rw [hNcomb] at hcomb
      exact hcomb

/-! ### Part 2: Finite Bijection & Modular Summation Invariance -/

theorem sumIndicator_eq {N target : Nat} (ht : target < N) (f : Nat → Int) :
    sumRange N (fun j => if j = target then f j else 0) = f target := by
  induction N with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    by_cases htm : m = target
    · subst htm
      have hz : sumRange m (fun j => if j = m then f j else 0) = 0 := by
        calc sumRange m (fun j => if j = m then f j else 0)
            = sumRange m (fun _ => 0) := by
              apply sumRange_congr; intro j hj
              have hne : j ≠ m := Nat.ne_of_lt hj
              simp [hne]
          _ = 0 := sumRange_zero m
      simp [hz]
    · have hlt : target < m := by omega
      simp [ih hlt, htm]

/-- Bijection invariance for finite integer sums on `{0, ..., N - 1}`. -/
theorem sumRange_bij {N : Nat} (π ρ : Nat → Nat) (f : Nat → Int)
    (hπ : ∀ i, i < N → π i < N ∧ ρ (π i) = i)
    (hρ : ∀ j, j < N → ρ j < N ∧ π (ρ j) = j) :
    sumRange N (fun i => f (π i)) = sumRange N f := by
  have h1 : sumRange N (fun i => f (π i)) =
      sumRange N (fun i => sumRange N (fun j => if j = π i then f j else 0)) := by
    apply sumRange_congr
    intro i hi
    exact (sumIndicator_eq (hπ i hi).1 f).symm
  rw [h1, sumRange_swap]
  apply sumRange_congr
  intro j hj
  have h2 : sumRange N (fun i => if j = π i then f j else 0) =
      sumRange N (fun i => if i = ρ j then f j else 0) := by
    apply sumRange_congr
    intro i hi
    by_cases hij : j = π i
    · have hri : i = ρ j := by rw [hij, (hπ i hi).2]
      rw [ite_eq_left_iff.mpr (fun h => absurd hij h), ite_eq_left_iff.mpr (fun h => absurd hri h)]
    · have hri : i ≠ ρ j := by
        intro heq
        apply hij
        rw [heq, (hρ j hj).2]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hij), ite_eq_right_iff.mpr (fun h => absurd h hri)]
  rw [h2]
  exact sumIndicator_eq (hρ j hj).1 (fun _ => f j)

theorem sumMod_congr {N : Nat} {f g : Nat → Int} (h : ∀ x, x < N → f x = g x) :
    sumMod N f = sumMod N g := by
  unfold sumMod
  apply sumRange_congr
  intro x hx
  rw [Nat.mod_eq_of_lt hx]
  exact h x hx

theorem sumMod_add (N : Nat) (f g : Nat → Int) :
    sumMod N (fun x => f x + g x) = sumMod N f + sumMod N g :=
  sumRange_add N (fun x => f (x % N)) (fun x => g (x % N))

theorem sumMod_sub (N : Nat) (f g : Nat → Int) :
    sumMod N (fun x => f x - g x) = sumMod N f - sumMod N g :=
  sumRange_sub N (fun x => f (x % N)) (fun x => g (x % N))

theorem sumMod_mul_left (N : Nat) (c : Int) (f : Nat → Int) :
    sumMod N (fun x => c * f x) = c * sumMod N f :=
  sumRange_mul_left N c (fun x => f (x % N))

theorem sumMod_const (N : Nat) (c : Int) :
    sumMod N (fun _ => c) = (N : Int) * c :=
  sumRange_const N c

/-- Translation invariance on `Z/NZ`: `sum_x f((x + c) % N) = sum_x f(x % N)`. -/
theorem sumMod_translate {N : Nat} (hN : 0 < N) (c : Nat) (f : Nat → Int) :
    sumMod N (fun x => f ((x + c) % N)) = sumMod N f := by
  unfold sumMod
  let c' := c % N
  have hc' : c' < N := Nat.mod_lt c hN
  let π : Nat → Nat := fun i => (i + c') % N
  let ρ : Nat → Nat := fun j => (j + (N - c')) % N
  have hmod : sumRange N (fun x => f ((x % N + c) % N)) = sumRange N (fun x => f (π x)) := by
    apply sumRange_congr
    intro x hx
    rw [Nat.mod_eq_of_lt hx]
    congr 1
    dsimp only [π, c']
    rw [Nat.add_mod, Nat.mod_eq_of_lt hx]
  rw [hmod]
  have hbij := sumRange_bij (N := N) π ρ (fun z => f z)
    (by
      intro i hi
      refine ⟨Nat.mod_lt _ hN, ?_⟩
      dsimp only [π, ρ]
      rw [Nat.mod_add_mod]
      have heq : i + c' + (N - c') = i + N := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi])
    (by
      intro j hj
      refine ⟨Nat.mod_lt _ hN, ?_⟩
      dsimp only [π, ρ]
      rw [Nat.mod_add_mod]
      have heq : j + (N - c') + c' = j + N := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj])
  rw [hbij]
  apply sumRange_congr
  intro x hx
  rw [Nat.mod_eq_of_lt hx]

/-- Negation invariance on `Z/NZ`: `sum_x f((N - x % N) % N) = sum_x f(x % N)`. -/
theorem sumMod_neg {N : Nat} (hN : 0 < N) (f : Nat → Int) :
    sumMod N (fun x => f ((N - x % N) % N)) = sumMod N f := by
  unfold sumMod
  let π : Nat → Nat := fun i => (N - i) % N
  have hmod : sumRange N (fun x => f ((N - x % N % N) % N)) = sumRange N (fun x => f (π x)) := by
    apply sumRange_congr
    intro x hx
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx]
  rw [hmod]
  have hinv : ∀ i, i < N → π i < N ∧ π (π i) = i := by
    intro i hi
    refine ⟨Nat.mod_lt _ hN, ?_⟩
    dsimp only [π]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hlt : N - i < N := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsub : N - (N - i) = i := by omega
      rw [hsub, Nat.mod_eq_of_lt hi]
  rw [sumRange_bij π π f hinv hinv]
  apply sumRange_congr
  intro x hx
  rw [Nat.mod_eq_of_lt hx]

/-- Self-contained Bezout identity for `Nat.gcd` in exact `Int` arithmetic. -/
theorem exists_bezout (a b : Nat) :
    ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int) := by
  revert b
  refine Nat.strongRecOn a (fun a ih b => ?_)
  by_cases ha : a = 0
  · subst ha
    exact ⟨0, 1, by simp⟩
  · have hpos : 0 < a := Nat.pos_of_ne_zero ha
    have hlt : b % a < a := Nat.mod_lt b hpos
    obtain ⟨x, y, hxy⟩ := ih (b % a) hlt a
    have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
    have hdiv : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
    have hmod_int : ((b % a : Nat) : Int) = (b : Int) - (a : Int) * ((b / a : Nat) : Int) := by
      have hcast : (b : Int) = (a : Int) * ((b / a : Nat) : Int) + ((b % a : Nat) : Int) := by
        exact_mod_cast hdiv
      omega
    refine ⟨y - ((b / a : Nat) : Int) * x, x, ?_⟩
    rw [hgcd, ← hxy, hmod_int]
    rw [Int.mul_sub, Int.sub_mul]
    have hassoc : (a : Int) * (((b / a : Nat) : Int) * x) = (a : Int) * ((b / a : Nat) : Int) * x :=
      (Int.mul_assoc _ _ _).symm
    rw [hassoc]
    omega

/-- Existence of a modular inverse in `{0, ..., N - 1}` whenever `Nat.Coprime c N`. -/
theorem exists_mod_inv {c N : Nat} (hN : 0 < N) (hcop : Nat.Coprime c N) :
    ∃ d : Nat, d < N ∧ (c * d) % N = 1 % N := by
  obtain ⟨x, y, hxy⟩ := exists_bezout c N
  rw [hcop.gcd_eq_one] at hxy
  have hN_int : (0 : Int) < (N : Int) := by omega
  let r : Int := x % (N : Int)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg x (by omega)
  have hr_lt : r < (N : Int) := Int.emod_lt_of_pos x hN_int
  let d : Nat := r.toNat
  have hd_cast : (d : Int) = r := Int.toNat_of_nonneg hr_nonneg
  have hd_lt : d < N := by omega
  refine ⟨d, hd_lt, ?_⟩
  have hcong : ((c * d : Nat) : Int) % (N : Int) = ((1 : Nat) : Int) % (N : Int) := by
    have hcd : ((c * d : Nat) : Int) = (c : Int) * r := by
      rw [Int.natCast_mul, hd_cast]
    rw [hcd]
    have h1 : ((c : Int) * r) % (N : Int) = ((c : Int) * x) % (N : Int) := by
      dsimp only [r]
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have hcx : (c : Int) * x = (1 : Int) + (N : Int) * (-y) := by
      have : (N : Int) * (-y) = -((N : Int) * y) := Int.mul_neg _ _
      omega
    rw [hcx, Int.add_mul_emod_self_left]
    rfl
  have hcastL : ((c * d % N : Nat) : Int) = ((c * d : Nat) : Int) % (N : Int) := Int.natCast_emod _ _
  have hcastR : ((1 % N : Nat) : Int) = ((1 : Nat) : Int) % (N : Int) := Int.natCast_emod _ _
  omega

/-- Coprime dilation invariance on `Z/NZ`: `sum_x f((c * x) % N) = sum_x f(x % N)`. -/
theorem sumMod_mul_unit {N c : Nat} (hN : 0 < N) (hcop : Nat.Coprime c N) (f : Nat → Int) :
    sumMod N (fun x => f ((c * x) % N)) = sumMod N f := by
  obtain ⟨d, _, hcd⟩ := exists_mod_inv hN hcop
  unfold sumMod
  let π : Nat → Nat := fun i => (c * i) % N
  let ρ : Nat → Nat := fun j => (d * j) % N
  have hmod : sumRange N (fun x => f ((c * (x % N)) % N)) = sumRange N (fun x => f (π x)) := by
    apply sumRange_congr
    intro x hx
    rw [Nat.mod_eq_of_lt hx]
  rw [hmod]
  have hmul_id : ∀ z, z < N → (d * (c * z % N)) % N = z := by
    intro z hz
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm d c]
    rw [Nat.mul_mod, hcd, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hz]
  have hmul_id2 : ∀ z, z < N → (c * (d * z % N)) % N = z := by
    intro z hz
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
    rw [Nat.mul_mod, hcd, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hz]
  have hbij := sumRange_bij (N := N) π ρ f
    (fun i hi => ⟨Nat.mod_lt _ hN, hmul_id i hi⟩)
    (fun j hj => ⟨Nat.mod_lt _ hN, hmul_id2 j hj⟩)
  rw [hbij]
  apply sumRange_congr
  intro x hx
  rw [Nat.mod_eq_of_lt hx]

/-! ### Part 3: Gowers Uniformity Energy Properties (All Orders `s >= 1`) -/

/-- Base identity: `E_1(f) = (sum_x f(x))^2`. -/
theorem gowersEnergy_one {N : Nat} (hN : 0 < N) (f : Nat → Int) :
    gowersEnergy N 1 f = (sumMod N f) ^ 2 := by
  simp only [gowersEnergy]
  have h1 : sumMod N (fun h => sumMod N (mulShift N h f)) =
      sumRange N (fun h => sumRange N (fun x => f (x % N) * f ((x + h) % N))) := by
    unfold sumMod
    apply sumRange_congr
    intro h hh
    dsimp only
    rw [Nat.mod_eq_of_lt hh]
    apply sumRange_congr
    intro x hx
    unfold mulShift
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx]
  rw [h1, sumRange_swap]
  have h2 : sumRange N (fun x => sumRange N (fun h => f (x % N) * f ((x + h) % N))) =
      sumRange N (fun x => f (x % N) * sumMod N f) := by
    apply sumRange_congr
    intro x _
    rw [sumRange_mul_left]
    congr 1
    have htr := sumMod_translate hN x f
    have hcomm : sumRange N (fun h => f ((x + h) % N)) =
        sumMod N (fun h => f ((h + x) % N)) := by
      unfold sumMod
      apply sumRange_congr
      intro h hh
      dsimp only
      rw [Nat.mod_eq_of_lt hh, Nat.add_comm]
    rw [hcomm, htr]
  rw [h2, sumRange_mul_right, int_sq]
  rfl

/-- Non-negativity of `E_s(f)` for every order `s >= 1`. -/
theorem gowersEnergy_nonneg {N : Nat} (hN : 0 < N) (s : Nat) (hs : 1 ≤ s) (f : Nat → Int) :
    0 ≤ gowersEnergy N s f := by
  induction s generalizing f with
  | zero => omega
  | succ s' ih =>
    cases s' with
    | zero =>
      rw [gowersEnergy_one hN]
      exact sq_nonneg_int _
    | succ k =>
      simp only [gowersEnergy]
      unfold sumMod
      apply sumRange_nonneg
      intro h _
      exact ih (by omega) _

/-- Monotonicity of Gowers uniformity norms for ALL orders `s >= 1`:
    `(E_s(f))^2 <= N^s * E_{s+1}(f)` (equivalently `||f||_{U^s} <= ||f||_{U^{s+1}}`). -/
theorem gowersEnergy_mono_all_s {N : Nat} (hN : 0 < N) (s : Nat) (hs : 1 ≤ s) (f : Nat → Int) :
    (gowersEnergy N s f) ^ 2 ≤ (N : Int) ^ s * gowersEnergy N (s + 1) f := by
  induction s generalizing f with
  | zero => omega
  | succ s' ih =>
    cases s' with
    | zero =>
      have hcs := cauchy_schwarz_ones N (fun h => gowersEnergy N 0 (mulShift N (h % N) f))
      have hlhs : sumRange N (fun h => gowersEnergy N 0 (mulShift N (h % N) f)) =
          gowersEnergy N 1 f := rfl
      have hrhs : sumRange N (fun h => (gowersEnergy N 0 (mulShift N (h % N) f)) ^ 2) =
          gowersEnergy N 2 f := by
        change sumRange N (fun h => (sumMod N (mulShift N (h % N) f)) ^ 2) =
          sumRange N (fun h => gowersEnergy N 1 (mulShift N (h % N) f))
        apply sumRange_congr
        intro h _
        exact (gowersEnergy_one hN (mulShift N (h % N) f)).symm
      rw [hlhs, hrhs] at hcs
      simpa [Int.pow_one] using hcs
    | succ k =>
      have hcs := cauchy_schwarz_ones N (fun h => gowersEnergy N (k + 1) (mulShift N (h % N) f))
      have hlhs : sumRange N (fun h => gowersEnergy N (k + 1) (mulShift N (h % N) f)) =
          gowersEnergy N (k + 2) f := rfl
      rw [hlhs] at hcs
      have hbound : sumRange N (fun h => (gowersEnergy N (k + 1) (mulShift N (h % N) f)) ^ 2) ≤
          sumRange N (fun h => (N : Int) ^ (k + 1) * gowersEnergy N (k + 2) (mulShift N (h % N) f)) := by
        apply sumRange_le
        intro h _
        exact ih (by omega) _
      have hN0 : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
      have hmul := Int.mul_le_mul_of_nonneg_left hbound hN0
      have hcomb := Int.le_trans hcs hmul
      rw [sumRange_mul_left, ← Int.mul_assoc, Int.mul_comm (N : Int), ← Int.pow_succ] at hcomb
      exact hcomb

/-! ### Part 4: All-k Generalized von Neumann Theorem (`M04` and `M03`) -/

theorem prodAP_shift_factor (N k : Nat) (f : Nat → Nat → Int) (x d : Nat) :
    prodAP N (k + 1) f x d =
    f 0 (x % N) * prodAP N k (fun i => f (i + 1)) (x + d) d := by
  induction k with
  | zero =>
    simp [prodAP]
  | succ m ih =>
    change prodAP N (m + 1) f x d * f (m + 1) ((x + (m + 1) * d) % N) =
      f 0 (x % N) * (prodAP N m (fun i => f (i + 1)) (x + d) d *
        f (m + 1) ((x + d + m * d) % N))
    rw [ih]
    have hmul : (x + (m + 1) * d) % N = (x + d + m * d) % N := by
      congr 1
      rw [Nat.succ_mul]
      omega
    rw [hmul, Int.mul_assoc]

theorem prodAP_mul_prodAP (N k : Nat) (f : Nat → Nat → Int) (x d h : Nat) :
    prodAP N k f x d * prodAP N k f (x + h) (d + h) =
    prodAP N k (fun i y => f i (y % N) * f i ((y + (i + 1) * h) % N)) x d := by
  induction k with
  | zero => simp [prodAP]
  | succ m ih =>
    simp only [prodAP]
    have harg : (x + h + m * (d + h)) % N = ((x + m * d) % N + (m + 1) * h) % N := by
      rw [Nat.mod_add_mod]
      congr 1
      rw [Nat.mul_add, Nat.succ_mul]
      omega
    have harg2 : (x + m * d) % N % N = (x + m * d) % N := Nat.mod_mod _ _
    rw [harg, harg2]
    have hrearr : ∀ a b c e : Int, a * b * (c * e) = a * c * (b * e) := by
      intro a b c e
      calc a * b * (c * e)
          = a * (b * (c * e)) := Int.mul_assoc _ _ _
        _ = a * (c * (b * e)) := by
            rw [← Int.mul_assoc b c e, Int.mul_comm b c, Int.mul_assoc]
        _ = a * c * (b * e) := (Int.mul_assoc _ _ _).symm
    rw [hrearr, ih]

/-- One Cauchy-Schwarz / van der Corput differencing step reducing `Lambda_{k+1}` to `Lambda_k`. -/
theorem lambdaAP_step_sq_le {N k : Nat} (hN : 0 < N) (M : Int) (f : Nat → Nat → Int)
    (hf0 : ∀ x, (f 0 (x % N)) ^ 2 ≤ M ^ 2) :
    (lambdaAP N (k + 1) f) ^ 2 ≤
    (N : Int) * M ^ 2 *
      sumMod N (fun h => lambdaAP N k (fun i => mulShift N ((i + 1) * h) (f (i + 1)))) := by
  let S : Nat → Int := fun x => sumMod N (fun d => prodAP N k (fun i => f (i + 1)) (x + d) d)
  have hlam : lambdaAP N (k + 1) f = sumRange N (fun x => f 0 (x % N) * S x) := by
    unfold lambdaAP sumMod
    apply sumRange_congr
    intro x hx
    dsimp only
    rw [Nat.mod_eq_of_lt hx]
    have hinner : sumRange N (fun d => prodAP N (k + 1) f x (d % N)) =
        sumRange N (fun d => f 0 (x % N) * prodAP N k (fun i => f (i + 1)) (x + d % N) (d % N)) := by
      apply sumRange_congr
      intro d _
      exact prodAP_shift_factor N k f x (d % N)
    rw [hinner, sumRange_mul_left, Nat.mod_eq_of_lt hx]
    rfl
  rw [hlam]
  have hcs := cauchy_schwarz_int N (fun x => f 0 (x % N)) S
  have hbound0 : sumRange N (fun x => (f 0 (x % N)) ^ 2) ≤ (N : Int) * M ^ 2 := by
    calc sumRange N (fun x => (f 0 (x % N)) ^ 2)
        ≤ sumRange N (fun _ => M ^ 2) := sumRange_le (fun x _ => hf0 x)
      _ = (N : Int) * M ^ 2 := sumRange_const N (M ^ 2)
  have hS_nonneg : 0 ≤ sumRange N (fun x => (S x) ^ 2) :=
    sumRange_nonneg (fun x _ => sq_nonneg_int _)
  have hcs2 := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hbound0 hS_nonneg)
  have hident : sumRange N (fun x => (S x) ^ 2) =
      sumMod N (fun h => lambdaAP N k (fun i => mulShift N ((i + 1) * h) (f (i + 1)))) := by
    have hexp1 : sumRange N (fun x => (S x) ^ 2) =
        sumRange N (fun x => sumRange N (fun d => sumRange N (fun d' =>
          prodAP N k (fun i => f (i + 1)) (x + d) d *
          prodAP N k (fun i => f (i + 1)) (x + d') d'))) := by
      apply sumRange_congr
      intro x _
      dsimp only [S]
      rw [int_sq]
      unfold sumMod
      rw [sumRange_mul_sumRange]
      apply sumRange_congr
      intro d hd
      apply sumRange_congr
      intro d' hd'
      dsimp only
      rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd']
    rw [hexp1]
    have htr1 : sumRange N (fun x => sumRange N (fun d => sumRange N (fun d' =>
          prodAP N k (fun i => f (i + 1)) (x + d) d *
          prodAP N k (fun i => f (i + 1)) (x + d') d'))) =
        sumRange N (fun x => sumRange N (fun d => sumRange N (fun h =>
          prodAP N k (fun i => f (i + 1)) (x + d) d *
          prodAP N k (fun i => f (i + 1)) (x + d + h) (d + h)))) := by
      apply sumRange_congr
      intro x _
      apply sumRange_congr
      intro d _
      have hfn := sumMod_translate hN d (fun z =>
        prodAP N k (fun i => f (i + 1)) (x + d) d *
        prodAP N k (fun i => f (i + 1)) (x + z) z)
      have hR : sumRange N (fun d' =>
          prodAP N k (fun i => f (i + 1)) (x + d) d *
          prodAP N k (fun i => f (i + 1)) (x + d') d') =
          sumMod N (fun z =>
          prodAP N k (fun i => f (i + 1)) (x + d) d *
          prodAP N k (fun i => f (i + 1)) (x + z) z) := by
        unfold sumMod
        apply sumRange_congr
        intro d' hd'
        dsimp only
        rw [Nat.mod_eq_of_lt hd']
      rw [hR, ← hfn]
      unfold sumMod
      apply sumRange_congr
      intro h hh
      dsimp only
      rw [Nat.mod_eq_of_lt hh]
      congr 1
      have hmodAP : ∀ m,
          prodAP N m (fun i => f (i + 1)) (x + (h + d) % N) ((h + d) % N) =
          prodAP N m (fun i => f (i + 1)) (x + d + h) (d + h) := by
        intro m
        induction m with
        | zero => rfl
        | succ m' ihm =>
          simp only [prodAP, ihm]
          congr 2
          have h1 : (x + (h + d) % N + m' * ((h + d) % N)) % N =
              (x + (h + d) + m' * (h + d)) % N := by
            rw [Nat.add_mod, Nat.add_mod x ((h + d) % N), Nat.mod_mod, ← Nat.add_mod x (h + d)]
            rw [Nat.mul_mod m' ((h + d) % N), Nat.mod_mod, ← Nat.mul_mod m' (h + d), ← Nat.add_mod]
          rw [h1]
          congr 1
          have hcomm : h + d = d + h := Nat.add_comm h d
          rw [hcomm]
          omega
      exact hmodAP k
    rw [htr1]
    have hcomb : sumRange N (fun x => sumRange N (fun d => sumRange N (fun h =>
          prodAP N k (fun i => f (i + 1)) (x + d) d *
          prodAP N k (fun i => f (i + 1)) (x + d + h) (d + h)))) =
        sumRange N (fun x => sumRange N (fun d => sumRange N (fun h =>
          prodAP N k (fun i => mulShift N ((i + 1) * h) (f (i + 1))) (x + d) d))) := by
      apply sumRange_congr; intro x _; apply sumRange_congr; intro d _; apply sumRange_congr; intro h _
      exact prodAP_mul_prodAP N k (fun i => f (i + 1)) (x + d) d h
    rw [hcomb]
    have hswap1 : sumRange N (fun x => sumRange N (fun d => sumRange N (fun h =>
          prodAP N k (fun i => mulShift N ((i + 1) * h) (f (i + 1))) (x + d) d))) =
        sumRange N (fun d => sumRange N (fun x => sumRange N (fun h =>
          prodAP N k (fun i => mulShift N ((i + 1) * h) (f (i + 1))) (x + d) d))) :=
      sumRange_swap N N _
    rw [hswap1]
    have hswap2 : sumRange N (fun d => sumRange N (fun x => sumRange N (fun h =>
          prodAP N k (fun i => mulShift N ((i + 1) * h) (f (i + 1))) (x + d) d))) =
        sumRange N (fun d => sumRange N (fun h => sumRange N (fun x =>
          prodAP N k (fun i => mulShift N ((i + 1) * h) (f (i + 1))) (x + d) d))) := by
      apply sumRange_congr; intro d _
      exact sumRange_swap N N _
    rw [hswap2, sumRange_swap]
    unfold sumMod
    apply sumRange_congr
    intro h hh
    dsimp only
    rw [Nat.mod_eq_of_lt hh]
    unfold lambdaAP sumMod
    rw [sumRange_swap (F := fun d x => prodAP N k (fun i => mulShift N ((i + 1) * h) (f (i + 1))) (x + d) d)]
    have hRHS_swap :
        sumRange N (fun x => sumRange N (fun d => prodAP N k (fun i => mulShift N ((i + 1) * h) (f (i + 1))) (x % N) (d % N))) =
        sumRange N (fun d => sumRange N (fun x => prodAP N k (fun i => mulShift N ((i + 1) * h) (f (i + 1))) (x % N) (d % N))) :=
      sumRange_swap N N _
    -- Actually LHS already has outer d, inner x! Just swap RHS!
    rw [← sumRange_swap (F := fun d x => prodAP N k (fun i => mulShift N ((i + 1) * h) (f (i + 1))) (x + d) d)]
    rw [hRHS_swap]
    apply sumRange_congr
    intro d hd
    let g := fun i => mulShift N ((i + 1) * h) (f (i + 1))
    have htr_x := sumMod_translate hN d (fun y => prodAP N k g y d)
    have hLHS : sumRange N (fun x => prodAP N k g (x + d) d) =
        sumMod N (fun x => prodAP N k g ((x + d) % N) d) := by
      unfold sumMod
      apply sumRange_congr
      intro x hx
      dsimp only
      rw [Nat.mod_eq_of_lt hx]
      have hmod_x : ∀ m, prodAP N m g (x + d) d = prodAP N m g ((x + d) % N) d := by
        intro m
        induction m with
        | zero => rfl
        | succ m' ihm =>
          simp only [prodAP, ihm]
          congr 2
          rw [Nat.mod_add_mod]
      exact hmod_x k
    have hgoal : sumRange N (fun x => prodAP N k g (x + d) d) =
        sumRange N (fun x => prodAP N k g (x % N) d) := by
      rw [hLHS, htr_x]
      rfl
    have hRHS_eq : sumRange N (fun x => prodAP N k g (x % N) d) =
        sumRange N (fun x => prodAP N k g (x % N) (d % N)) := by
      apply sumRange_congr; intro x _; rw [Nat.mod_eq_of_lt hd]
    exact hgoal.trans hRHS_eq
  rw [← hident]
  exact hcs2

/-- Helper: `Lambda_2(f_0, f_1) = (sum_x f_0(x)) * (sum_y f_1(y))`. -/
theorem lambdaAP_two {N : Nat} (hN : 0 < N) (f : Nat → Nat → Int) :
    lambdaAP N 2 f = sumMod N (f 0) * sumMod N (f 1) := by
  unfold lambdaAP
  have h1 : sumMod N (fun x => sumMod N (fun d => prodAP N 2 f x d)) =
      sumRange N (fun x => f 0 (x % N) * sumMod N (f 1)) := by
    unfold sumMod
    apply sumRange_congr
    intro x hx
    dsimp only
    rw [Nat.mod_eq_of_lt hx]
    have hinner : sumRange N (fun d => prodAP N 2 f x (d % N)) =
        sumRange N (fun d => f 0 (x % N) * f 1 ((x + d % N) % N)) := by
      apply sumRange_congr
      intro d _
      simp [prodAP]
    rw [hinner, sumRange_mul_left, Nat.mod_eq_of_lt hx]
    congr 1
    have htr := sumMod_translate hN x (f 1)
    have heq : sumRange N (fun d => f 1 ((x + d % N) % N)) =
        sumMod N (fun d => f 1 ((d + x) % N)) := by
      unfold sumMod
      apply sumRange_congr
      intro d hd
      dsimp only
      rw [Nat.mod_eq_of_lt hd, Nat.add_comm]
    rw [heq, htr]
    rfl
  rw [h1, sumRange_mul_right]
  rfl

/-- ALL-k Generalized von Neumann Theorem (`M04`):
    For EVERY `k >= 2`, every `N >= 1` coprime to `2, ..., k - 1`, and every `k`-tuple of
    functions `f_0, ..., f_{k-1} : Z/NZ -> Z` bounded by `(f_i(x))^2 <= M^2`:
      `(Lambda_k(f_0, ..., f_{k-1}))^{2^{k-1}} <= N^{2^k - k} * M^{(k-1) * 2^{k-1}} * E_{k-1}(f_{k-1})`. -/
theorem generalized_von_neumann_all_k {N : Nat} (hN : 0 < N) (k : Nat) (hk : 2 ≤ k)
    (hcop : ∀ j, 2 ≤ j → j < k → Nat.Coprime j N)
    (M : Int) (f : Nat → Nat → Int)
    (hf : ∀ i, i < k → ∀ x, (f i (x % N)) ^ 2 ≤ M ^ 2) :
    (lambdaAP N k f) ^ (2 ^ (k - 1)) ≤
    (N : Int) ^ (2 ^ k - k) * M ^ ((k - 1) * 2 ^ (k - 1)) * gowersEnergy N (k - 1) (f (k - 1)) := by
  induction k generalizing M f with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        have hlam := lambdaAP_two hN f
        rw [hlam]
        have he1 : 2 - 1 = 1 := rfl
        have he2 : 2 ^ 1 = 2 := rfl
        have he3 : 2 ^ 2 - 2 = 2 := rfl
        have he4 : 1 * 2 = 2 := rfl
        rw [he1, he2, he3, he4, Int.mul_pow, gowersEnergy_one hN]
        have hcs := cauchy_schwarz_ones N (fun x => f 0 (x % N))
        have hsum0 : sumRange N (fun x => (f 0 (x % N)) ^ 2) ≤ (N : Int) * M ^ 2 := by
          calc sumRange N (fun x => (f 0 (x % N)) ^ 2)
              ≤ sumRange N (fun _ => M ^ 2) := sumRange_le (fun x _ => hf 0 (by omega) x)
            _ = (N : Int) * M ^ 2 := sumRange_const N (M ^ 2)
        have hN0 : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
        have hf0_sq : (sumMod N (f 0)) ^ 2 ≤ (N : Int) ^ 2 * M ^ 2 := by
          have h1 := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_left hsum0 hN0)
          rw [← Int.mul_assoc, ← int_sq] at h1
          exact h1
        exact Int.mul_le_mul_of_nonneg_right hf0_sq (sq_nonneg_int _)
      | succ r =>
        let m := r + 2
        have hm : 2 ≤ m := by omega
        have hstep := lambdaAP_step_sq_le (k := m) hN M f (hf 0 (by omega))
        have hpow := pow_le_pow_of_nonneg (sq_nonneg_int _) hstep (2 ^ (m - 1))
        have hlhs : ((lambdaAP N (m + 1) f) ^ 2) ^ (2 ^ (m - 1)) =
            (lambdaAP N (m + 1) f) ^ (2 ^ m) := by
          rw [← Int.pow_mul, Nat.mul_comm 2, ← Nat.pow_succ]
          have hms : (m - 1).succ = m := by omega
          rw [hms]
        rw [hlhs, Int.mul_pow] at hpow
        let g : Nat → Nat → Nat → Int :=
          fun h i => mulShift N ((i + 1) * (h % N)) (f (i + 1))
        have hsum_eq : sumMod N (fun h => lambdaAP N m (fun i => mulShift N ((i + 1) * h) (f (i + 1)))) =
            sumRange N (fun h => lambdaAP N m (g h)) := rfl
        rw [hsum_eq] at hpow
        have hjensen := sumRange_pow_two_pow_le N (fun h => lambdaAP N m (g h)) (m - 1) (by omega)
        have hNM_nonneg : 0 ≤ ((N : Int) * M ^ 2) ^ (2 ^ (m - 1)) :=
          pow_nonneg_int (Int.mul_nonneg (Int.natCast_nonneg N) (sq_nonneg_int M)) _
        have h1 := Int.le_trans hpow (Int.mul_le_mul_of_nonneg_left hjensen hNM_nonneg)
        have hih_sum : sumRange N (fun h => (lambdaAP N m (g h)) ^ (2 ^ (m - 1))) ≤
            sumRange N (fun h =>
              (N : Int) ^ (2 ^ m - m) * (M ^ 2) ^ ((m - 1) * 2 ^ (m - 1)) *
                gowersEnergy N (m - 1) (g h (m - 1))) := by
          apply sumRange_le
          intro h _
          apply ih hm (fun j hj1 hj2 => hcop j hj1 (by omega)) (M ^ 2) (g h)
          intro i hi x
          dsimp only [g, mulShift]
          rw [Int.mul_pow]
          have hb1 := hf (i + 1) (by omega) (x % N)
          have hb2 := hf (i + 1) (by omega) (x % N + (i + 1) * (h % N))
          rw [int_sq (M ^ 2)]
          exact Int.le_trans
            (Int.mul_le_mul_of_nonneg_right hb1 (sq_nonneg_int _))
            (Int.mul_le_mul_of_nonneg_left hb2 (sq_nonneg_int M))
        have hpref_nonneg : 0 ≤ ((N : Int) * M ^ 2) ^ (2 ^ (m - 1)) * (N : Int) ^ (2 ^ (m - 1) - 1) :=
          Int.mul_nonneg hNM_nonneg (pow_nonneg_int (Int.natCast_nonneg N) _)
        have h2 := Int.le_trans h1 (by
          rw [← Int.mul_assoc]
          exact Int.mul_le_mul_of_nonneg_left hih_sum hpref_nonneg)
        rw [sumRange_mul_left] at h2
        have hcop_m : Nat.Coprime m N := hcop m hm (by omega)
        have hdil : sumRange N (fun h => gowersEnergy N (m - 1) (g h (m - 1))) =
            gowersEnergy N m (f m) := by
          have hm1 : m - 1 + 1 = m := by omega
          have hLHS : sumRange N (fun h => gowersEnergy N (m - 1) (g h (m - 1))) =
              sumMod N (fun h => gowersEnergy N (m - 1) (mulShift N ((m * h) % N) (f m))) := by
            unfold sumMod
            apply sumRange_congr
            intro h hh
            dsimp only [g]
            rw [Nat.mod_eq_of_lt hh, hm1]
            have hshift_eq : mulShift N (m * h) (f m) = mulShift N ((m * h) % N) (f m) := by
              funext x
              unfold mulShift
              rw [Nat.add_mod_mod]
            rw [hshift_eq]
          rw [hLHS]
          have htr := sumMod_mul_unit hN hcop_m (fun h => gowersEnergy N (m - 1) (mulShift N h (f m)))
          rw [htr]
          have hsucc : gowersEnergy N m (f m) =
              sumMod N (fun h => gowersEnergy N (m - 1) (mulShift N h (f m))) := by
            conv => lhs; rw [← hm1]
            rfl
          exact hsucc.symm
        rw [hdil] at h2
        have hcoef :
            ((N : Int) * M ^ 2) ^ (2 ^ (m - 1)) * (N : Int) ^ (2 ^ (m - 1) - 1) *
              ((N : Int) ^ (2 ^ m - m) * (M ^ 2) ^ ((m - 1) * 2 ^ (m - 1))) =
            (N : Int) ^ (2 ^ (m + 1) - (m + 1)) * M ^ (m * 2 ^ m) := by
          rw [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul]
          have hN_exp : 2 ^ (m - 1) + (2 ^ (m - 1) - 1) + (2 ^ m - m) = 2 ^ (m + 1) - (m + 1) := by
            have hp1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
              have : m = (m - 1) + 1 := by omega
              conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
            have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
            have hge1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
            have hgem : m ≤ 2 ^ m := nat_le_two_pow m
            omega
          have hM_exp : 2 * 2 ^ (m - 1) + 2 * ((m - 1) * 2 ^ (m - 1)) = m * 2 ^ m := by
            have hp1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
              have : m = (m - 1) + 1 := by omega
              conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
            rw [hp1]
            have h1 : 2 * ((m - 1) * 2 ^ (m - 1)) = (m - 1) * (2 * 2 ^ (m - 1)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 2 (m - 1), Nat.mul_assoc]
            rw [h1]
            have h2 : 1 * (2 * 2 ^ (m - 1)) + (m - 1) * (2 * 2 ^ (m - 1)) =
                (1 + (m - 1)) * (2 * 2 ^ (m - 1)) := (Nat.add_mul 1 (m - 1) _).symm
            rw [Nat.one_mul] at h2
            rw [h2]
            have : 1 + (m - 1) = m := by omega
            rw [this]
          calc (N : Int) ^ (2 ^ (m - 1)) * M ^ (2 * 2 ^ (m - 1)) *
                (N : Int) ^ (2 ^ (m - 1) - 1) *
                ((N : Int) ^ (2 ^ m - m) * M ^ (2 * ((m - 1) * 2 ^ (m - 1))))
              = ((N : Int) ^ (2 ^ (m - 1)) * (N : Int) ^ (2 ^ (m - 1) - 1) * (N : Int) ^ (2 ^ m - m)) *
                (M ^ (2 * 2 ^ (m - 1)) * M ^ (2 * ((m - 1) * 2 ^ (m - 1)))) := by
                simp only [Int.mul_assoc]
                congr 1
                rw [Int.mul_comm (M ^ (2 * 2 ^ (m - 1))), Int.mul_assoc]
                congr 1
                rw [Int.mul_comm (M ^ (2 * 2 ^ (m - 1))), Int.mul_assoc]
            _ = (N : Int) ^ (2 ^ (m - 1) + (2 ^ (m - 1) - 1) + (2 ^ m - m)) *
                M ^ (2 * 2 ^ (m - 1) + 2 * ((m - 1) * 2 ^ (m - 1))) := by
                rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
            _ = (N : Int) ^ (2 ^ (m + 1) - (m + 1)) * M ^ (m * 2 ^ m) := by
                rw [hN_exp, hM_exp]
        rw [← Int.mul_assoc, hcoef] at h2
        exact h2

/-- Explicit 4-AP Generalized von Neumann Theorem (`M03`, `U^3` control):
    For `gcd(6, N) = 1` and `(f_i(x))^2 <= M^2`,
      `(Lambda_4(f_0, f_1, f_2, f_3))^8 <= N^12 * M^24 * E_3(f_3)`. -/
theorem generalized_von_neumann_4AP {N : Nat} (hN : 0 < N) (hcop6 : Nat.Coprime 6 N)
    (M : Int) (f0 f1 f2 f3 : Nat → Int)
    (h0 : ∀ x, (f0 (x % N)) ^ 2 ≤ M ^ 2)
    (h1 : ∀ x, (f1 (x % N)) ^ 2 ≤ M ^ 2)
    (h2 : ∀ x, (f2 (x % N)) ^ 2 ≤ M ^ 2)
    (h3 : ∀ x, (f3 (x % N)) ^ 2 ≤ M ^ 2) :
    (lambdaAP N 4 (fun i => match i with | 0 => f0 | 1 => f1 | 2 => f2 | _ => f3)) ^ 8 ≤
    (N : Int) ^ 12 * M ^ 24 * gowersEnergy N 3 f3 := by
  have hcop2 : Nat.Coprime 2 N := Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) hcop6
  have hcop3 : Nat.Coprime 3 N := Nat.Coprime.coprime_dvd_left (by decide : 3 ∣ 6) hcop6
  exact generalized_von_neumann_all_k hN 4 (by omega)
    (fun j hj1 hj2 => by
      have : j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl
      · exact hcop2
      · exact hcop3)
    M (fun i => match i with | 0 => f0 | 1 => f1 | 2 => f2 | _ => f3)
    (fun i hi x => by
      match i with
      | 0 => exact h0 x
      | 1 => exact h1 x
      | 2 => exact h2 x
      | 3 => exact h3 x
      | n + 4 => omega)

/-! ### Part 5: Quantitative 4-AP-Free Large-`U^3` Obstruction (`M03`) -/

/-- Reversal symmetry of the 3-AP multilinear form `Lambda_3`. -/
theorem lambdaAP_rev_3 {N : Nat} (hN : 0 < N) (f0 f1 f2 : Nat → Int) :
    lambdaAP N 3 (fun i => match i with | 0 => f0 | 1 => f1 | _ => f2) =
    lambdaAP N 3 (fun i => match i with | 0 => f2 | 1 => f1 | _ => f0) := by
  unfold lambdaAP
  have hL : sumMod N (fun x => sumMod N (fun d =>
        prodAP N 3 (fun i => match i with | 0 => f0 | 1 => f1 | _ => f2) x d)) =
      sumRange N (fun d => sumMod N (fun x =>
        f0 (x % N) * f1 ((x + d) % N) * f2 ((x + 2 * d) % N))) := by
    unfold sumMod
    rw [sumRange_swap]
    apply sumRange_congr
    intro d hd
    dsimp only
    rw [Nat.mod_eq_of_lt hd]
    apply sumRange_congr
    intro x hx
    rw [Nat.mod_eq_of_lt hx]
    simp [prodAP]
  have hR : sumMod N (fun x => sumMod N (fun d =>
        prodAP N 3 (fun i => match i with | 0 => f2 | 1 => f1 | _ => f0) x d)) =
      sumRange N (fun d => sumMod N (fun x =>
        f2 (x % N) * f1 ((x + d) % N) * f0 ((x + 2 * d) % N))) := by
    unfold sumMod
    rw [sumRange_swap]
    apply sumRange_congr
    intro d hd
    dsimp only
    rw [Nat.mod_eq_of_lt hd]
    apply sumRange_congr
    intro x hx
    rw [Nat.mod_eq_of_lt hx]
    simp [prodAP]
  rw [hL, hR]
  have hneg := sumMod_neg hN (fun d => sumMod N (fun x =>
    f2 (x % N) * f1 ((x + d) % N) * f0 ((x + 2 * d) % N)))
  have hR_eq : sumRange N (fun d => sumMod N (fun x =>
      f2 (x % N) * f1 ((x + d) % N) * f0 ((x + 2 * d) % N))) =
      sumMod N (fun d => sumMod N (fun x =>
        f2 (x % N) * f1 ((x + d) % N) * f0 ((x + 2 * d) % N))) := by
    unfold sumMod
    apply sumRange_congr
    intro d hd
    rw [Nat.mod_eq_of_lt hd]
  rw [hR_eq, ← hneg]
  unfold sumMod
  apply sumRange_congr
  intro d hd
  dsimp only
  rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd]
  have htr := sumMod_translate hN (2 * d) (fun x =>
    f2 (x % N) * f1 ((x + (N - d) % N) % N) * f0 ((x + 2 * ((N - d) % N)) % N))
  change sumMod N (fun x => f0 (x % N) * f1 ((x + d) % N) * f2 ((x + 2 * d) % N)) =
    sumMod N (fun x => f2 (x % N) * f1 ((x + (N - d) % N) % N) * f0 ((x + 2 * ((N - d) % N)) % N))
  rw [← htr]
  unfold sumMod
  apply sumRange_congr
  intro x hx
  rw [Nat.mod_eq_of_lt hx]
  dsimp only
  have ha0 : ((x + 2 * d) % N) % N = (x + 2 * d) % N := Nat.mod_mod _ _
  have ha1 : ((x + 2 * d) % N + (N - d) % N) % N = (x + d) % N := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
    have heq : x + 2 * d + (N - d) = (x + d) + N := by omega
    rw [heq, Nat.add_mod_right]
  have ha2 : ((x + 2 * d) % N + 2 * ((N - d) % N)) % N = x % N := by
    rw [Nat.mod_add_mod]
    have hmul : (x + 2 * d + 2 * ((N - d) % N)) % N = (x + 2 * d + 2 * (N - d)) % N := by
      rw [Nat.add_mod, Nat.mul_mod 2 ((N - d) % N), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hmul]
    have heq : x + 2 * d + 2 * (N - d) = x + 2 * N := by omega
    rw [heq, Nat.mul_comm 2 N, Nat.add_mul_mod_self_left]
  rw [ha0, ha1, ha2]
  have hcomm : ∀ a b c : Int, a * b * c = c * b * a := by
    intro a b c
    calc a * b * c = c * (a * b) := Int.mul_comm _ _
      _ = c * (b * a) := by rw [Int.mul_comm a b]
      _ = c * b * a := (Int.mul_assoc _ _ _).symm
  exact hcomm _ _ _

/-- Reversal symmetry of the 4-AP multilinear form `Lambda_4`. -/
theorem lambdaAP_rev_4 {N : Nat} (hN : 0 < N) (f0 f1 f2 f3 : Nat → Int) :
    lambdaAP N 4 (fun i => match i with | 0 => f0 | 1 => f1 | 2 => f2 | _ => f3) =
    lambdaAP N 4 (fun i => match i with | 0 => f3 | 1 => f2 | 2 => f1 | _ => f0) := by
  unfold lambdaAP
  have hL : sumMod N (fun x => sumMod N (fun d =>
        prodAP N 4 (fun i => match i with | 0 => f0 | 1 => f1 | 2 => f2 | _ => f3) x d)) =
      sumRange N (fun d => sumMod N (fun x =>
        f0 (x % N) * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N))) := by
    unfold sumMod
    rw [sumRange_swap]
    apply sumRange_congr
    intro d hd
    dsimp only
    rw [Nat.mod_eq_of_lt hd]
    apply sumRange_congr
    intro x hx
    rw [Nat.mod_eq_of_lt hx]
    simp [prodAP]
  have hR : sumMod N (fun x => sumMod N (fun d =>
        prodAP N 4 (fun i => match i with | 0 => f3 | 1 => f2 | 2 => f1 | _ => f0) x d)) =
      sumRange N (fun d => sumMod N (fun x =>
        f3 (x % N) * f2 ((x + d) % N) * f1 ((x + 2 * d) % N) * f0 ((x + 3 * d) % N))) := by
    unfold sumMod
    rw [sumRange_swap]
    apply sumRange_congr
    intro d hd
    dsimp only
    rw [Nat.mod_eq_of_lt hd]
    apply sumRange_congr
    intro x hx
    rw [Nat.mod_eq_of_lt hx]
    simp [prodAP]
  rw [hL, hR]
  have hneg := sumMod_neg hN (fun d => sumMod N (fun x =>
    f3 (x % N) * f2 ((x + d) % N) * f1 ((x + 2 * d) % N) * f0 ((x + 3 * d) % N)))
  have hR_eq : sumRange N (fun d => sumMod N (fun x =>
      f3 (x % N) * f2 ((x + d) % N) * f1 ((x + 2 * d) % N) * f0 ((x + 3 * d) % N))) =
      sumMod N (fun d => sumMod N (fun x =>
        f3 (x % N) * f2 ((x + d) % N) * f1 ((x + 2 * d) % N) * f0 ((x + 3 * d) % N))) := by
    unfold sumMod
    apply sumRange_congr
    intro d hd
    rw [Nat.mod_eq_of_lt hd]
  rw [hR_eq, ← hneg]
  unfold sumMod
  apply sumRange_congr
  intro d hd
  dsimp only
  rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd]
  have htr := sumMod_translate hN (3 * d) (fun x =>
    f3 (x % N) * f2 ((x + (N - d) % N) % N) * f1 ((x + 2 * ((N - d) % N)) % N) *
    f0 ((x + 3 * ((N - d) % N)) % N))
  change sumMod N (fun x => f0 (x % N) * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)) =
    sumMod N (fun x => f3 (x % N) * f2 ((x + (N - d) % N) % N) * f1 ((x + 2 * ((N - d) % N)) % N) *
      f0 ((x + 3 * ((N - d) % N)) % N))
  rw [← htr]
  unfold sumMod
  apply sumRange_congr
  intro x hx
  rw [Nat.mod_eq_of_lt hx]
  dsimp only
  have ha0 : ((x + 3 * d) % N) % N = (x + 3 * d) % N := Nat.mod_mod _ _
  have ha1 : ((x + 3 * d) % N + (N - d) % N) % N = (x + 2 * d) % N := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
    have heq : x + 3 * d + (N - d) = (x + 2 * d) + N := by omega
    rw [heq, Nat.add_mod_right]
  have ha2 : ((x + 3 * d) % N + 2 * ((N - d) % N)) % N = (x + d) % N := by
    rw [Nat.mod_add_mod]
    have hmul : (x + 3 * d + 2 * ((N - d) % N)) % N = (x + 3 * d + 2 * (N - d)) % N := by
      rw [Nat.add_mod, Nat.mul_mod 2 ((N - d) % N), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hmul]
    have heq : x + 3 * d + 2 * (N - d) = (x + d) + 2 * N := by omega
    rw [heq, Nat.mul_comm 2 N, Nat.add_mul_mod_self_left]
  have ha3 : ((x + 3 * d) % N + 3 * ((N - d) % N)) % N = x % N := by
    rw [Nat.mod_add_mod]
    have hmul : (x + 3 * d + 3 * ((N - d) % N)) % N = (x + 3 * d + 3 * (N - d)) % N := by
      rw [Nat.add_mod, Nat.mul_mod 3 ((N - d) % N), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hmul]
    have heq : x + 3 * d + 3 * (N - d) = x + 3 * N := by omega
    rw [heq, Nat.mul_comm 3 N, Nat.add_mul_mod_self_left]
  rw [ha0, ha1, ha2, ha3]
  have hcomm : ∀ a b c e : Int, a * b * c * e = e * c * b * a := by
    intro a b c e
    calc a * b * c * e = e * (a * b * c) := Int.mul_comm _ _
      _ = e * (c * (a * b)) := by rw [Int.mul_comm (a * b) c]
      _ = e * c * (a * b) := (Int.mul_assoc _ _ _).symm
      _ = e * c * (b * a) := by rw [Int.mul_comm a b]
      _ = e * c * b * a := (Int.mul_assoc _ _ _).symm
  exact hcomm _ _ _ _

theorem cardMod_bounds (N : Nat) (A : Nat → Bool) :
    0 ≤ cardMod N A ∧ cardMod N A ≤ (N : Int) := by
  unfold cardMod sumMod indMod
  constructor
  · apply sumRange_nonneg
    intro i _
    cases A (i % N % N) <;> simp
  · calc sumRange N (fun x => if A (x % N % N) then (1 : Int) else 0)
        ≤ sumRange N (fun _ => (1 : Int)) := by
          apply sumRange_le; intro i _; cases A (i % N % N) <;> simp
      _ = (N : Int) := by rw [sumRange_const, Int.mul_one]

theorem balancedFn_sum_zero (N : Nat) (A : Nat → Bool) :
    sumMod N (balancedFn N A) = 0 := by
  unfold balancedFn
  rw [sumMod_sub, sumMod_mul_left, sumMod_const]
  unfold cardMod
  omega

theorem balancedFn_sq_le (N : Nat) (A : Nat → Bool) (x : Nat) :
    (balancedFn N A (x % N)) ^ 2 ≤ (N : Int) ^ 2 := by
  unfold balancedFn indMod
  have ⟨h0, hle⟩ := cardMod_bounds N A
  have habs : -(N : Int) ≤ (N : Int) * (if A (x % N % N) then (1 : Int) else 0) - cardMod N A ∧
      (N : Int) * (if A (x % N % N) then (1 : Int) else 0) - cardMod N A ≤ (N : Int) := by
    cases A (x % N % N) <;> simp <;> omega
  have hsq : ∀ v : Int, -(N : Int) ≤ v → v ≤ (N : Int) → v ^ 2 ≤ (N : Int) ^ 2 := by
    intro v hlo hhi
    by_cases hv : 0 ≤ v
    · exact sq_le_sq_of_nonneg hv hhi
    · have hnv : 0 ≤ -v := by omega
      have h1 := sq_le_sq_of_nonneg hnv (by omega : -v ≤ (N : Int))
      have hneg_sq : (-v) ^ 2 = v ^ 2 := by
        rw [int_sq, int_sq, Int.neg_mul_neg]
      rw [hneg_sq] at h1
      exact h1
  exact hsq _ habs.1 habs.2

/-- Quantitative 4-AP-Free Large-`U^3` Obstruction Theorem (`M03`):
    For EVERY cyclic 4-AP-free subset `A` of `Z/NZ` with `gcd(6, N) = 1` and `N >= 1`,
      `(|A|^4 - N^2 |A|)^8 <= 256 * N^20 * E_3(N * 1_A - |A|)`.
    Equivalently, `||1_A - alpha||_{U^3} >= (alpha^4 - alpha / N) / 2`. -/
theorem fourAP_free_large_U3 {N : Nat} (hN : 0 < N) (hcop6 : Nat.Coprime 6 N)
    (A : Nat → Bool) (hA : Is4APFreeMod N A) :
    (cardMod N A ^ 4 - (N : Int) ^ 2 * cardMod N A) ^ 8 ≤
    256 * (N : Int) ^ 20 * gowersEnergy N 3 (balancedFn N A) := by
  let g : Nat → Int := fun x => (N : Int) * indMod N A x
  let c : Nat → Int := fun _ => cardMod N A
  let f : Nat → Int := balancedFn N A
  have hg_eq : ∀ x, g x = c x + f x := by
    intro x; dsimp only [g, c, f, balancedFn]; omega
  -- 1. Evaluate Lambda_4(g, g, g, g) = N^4 * |A|
  have hlam_g : lambdaAP N 4 (fun _ => g) = (N : Int) ^ 4 * cardMod N A := by
    unfold lambdaAP
    have hinner : ∀ x, x < N →
        sumMod N (fun d => prodAP N 4 (fun _ => g) x d) = (N : Int) ^ 4 * indMod N A x := by
      intro x _
      unfold sumMod
      have hterm : ∀ d, d < N →
          prodAP N 4 (fun _ => g) x (d % N) =
          if d = 0 then (N : Int) ^ 4 * indMod N A x else 0 := by
        intro d hd
        rw [Nat.mod_eq_of_lt hd]
        by_cases hd0 : d = 0
        · subst hd0
          simp only [prodAP, g, indMod, Nat.mul_zero, Nat.add_zero, Nat.mod_mod, ↓reduceIte]
          cases A (x % N) <;> simp [int_pow_four]
        · simp only [hd0, ↓reduceIte]
          have hdmod : d % N ≠ 0 := by rw [Nat.mod_eq_of_lt hd]; exact hd0
          obtain ⟨j, hj, hfalse⟩ := hA x d hdmod
          simp only [prodAP, g, indMod, Nat.mod_mod]
          have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl
          · simp only [Nat.zero_mul, Nat.add_zero] at hfalse; simp [hfalse]
          · simp only [Nat.one_mul] at hfalse; simp [hfalse]
          · simp [hfalse]
          · simp [hfalse]
      have hsum : sumRange N (fun d => prodAP N 4 (fun _ => g) x (d % N)) =
          sumRange N (fun d => if d = 0 then (N : Int) ^ 4 * indMod N A x else 0) := by
        apply sumRange_congr; intro d hd; exact hterm d hd
      rw [hsum]
      exact sumIndicator_eq hN (fun _ => (N : Int) ^ 4 * indMod N A x)
    have houter : sumMod N (fun x => sumMod N (fun d => prodAP N 4 (fun _ => g) x d)) =
        sumMod N (fun x => (N : Int) ^ 4 * indMod N A x) := by
      apply sumMod_congr; intro x hx; exact hinner x hx
    rw [houter, sumMod_mul_left]
    rfl
  -- 2. Evaluate Lambda_4(c, c, c, c) = N^2 * |A|^4
  have hlam_c : lambdaAP N 4 (fun _ => c) = (N : Int) ^ 2 * cardMod N A ^ 4 := by
    unfold lambdaAP
    have hprod : ∀ x d, prodAP N 4 (fun _ => c) x d = cardMod N A ^ 4 := by
      intro x d
      simp only [prodAP, c, Int.one_mul, int_pow_four]
    simp only [hprod, sumMod_const]
    rw [← Int.mul_assoc, ← int_sq]
  -- 3. Telescoping difference Lambda_4(g,g,g,g) - Lambda_4(c,c,c,c) = T0 + T1 + T2 + T3
  let T0 : Int := lambdaAP N 4 (fun i => match i with | 0 => f | 1 => g | 2 => g | _ => g)
  let T1 : Int := lambdaAP N 4 (fun i => match i with | 0 => c | 1 => f | 2 => g | _ => g)
  let T2 : Int := lambdaAP N 4 (fun i => match i with | 0 => c | 1 => c | 2 => f | _ => g)
  let T3 : Int := lambdaAP N 4 (fun i => match i with | 0 => c | 1 => c | 2 => c | _ => f)
  have htele : lambdaAP N 4 (fun _ => g) - lambdaAP N 4 (fun _ => c) = T0 + T1 + T2 + T3 := by
    dsimp only [T0, T1, T2, T3]
    unfold lambdaAP
    rw [← sumMod_sub, ← sumMod_add, ← sumMod_add, ← sumMod_add]
    apply sumMod_congr; intro x _
    rw [← sumMod_sub, ← sumMod_add, ← sumMod_add, ← sumMod_add]
    apply sumMod_congr; intro d _
    simp only [prodAP, Int.one_mul]
    have h0 := hg_eq ((x + 0 * d) % N)
    have h1 := hg_eq ((x + 1 * d) % N)
    have h2 := hg_eq ((x + 2 * d) % N)
    have h3 := hg_eq ((x + 3 * d) % N)
    have hpt : ∀ g0 g1 g2 g3 c0 c1 c2 c3 f0 f1 f2 f3 : Int,
        g0 = c0 + f0 → g1 = c1 + f1 → g2 = c2 + f2 → g3 = c3 + f3 →
        g0 * g1 * g2 * g3 - c0 * c1 * c2 * c3 =
        f0 * g1 * g2 * g3 + c0 * f1 * g2 * g3 + c0 * c1 * f2 * g3 + c0 * c1 * c2 * f3 := by
      intro g0 g1 g2 g3 c0 c1 c2 c3 f0 f1 f2 f3 e0 e1 e2 e3
      rw [e0]; rw [Int.add_mul, Int.add_mul, Int.add_mul]
      have s1 : c0 * g1 * g2 * g3 = c0 * c1 * g2 * g3 + c0 * f1 * g2 * g3 := by
        rw [e1, Int.mul_add, Int.add_mul, Int.add_mul]
      have s2 : c0 * c1 * g2 * g3 = c0 * c1 * c2 * g3 + c0 * c1 * f2 * g3 := by
        rw [e2, Int.mul_add, Int.add_mul]
      have s3 : c0 * c1 * c2 * g3 = c0 * c1 * c2 * c3 + c0 * c1 * c2 * f3 := by
        rw [e3, Int.mul_add]
      rw [s1, s2, s3]
      omega
    exact hpt _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3
  -- 4. Show T3 = 0
  have hT3 : T3 = 0 := by
    dsimp only [T3]
    unfold lambdaAP
    have h1 : sumMod N (fun x => sumMod N (fun d =>
          prodAP N 4 (fun i => match i with | 0 => c | 1 => c | 2 => c | _ => f) x d)) =
        sumRange N (fun d => cardMod N A ^ 3 * sumMod N (fun x => f ((x + 3 * d) % N))) := by
      unfold sumMod
      rw [sumRange_swap]
      apply sumRange_congr
      intro d hd
      dsimp only
      rw [Nat.mod_eq_of_lt hd]
      have hfac : sumRange N (fun x =>
          prodAP N 4 (fun i => match i with | 0 => c | 1 => c | 2 => c | _ => f) (x % N) d) =
          sumRange N (fun x => cardMod N A ^ 3 * f ((x % N + 3 * d) % N)) := by
        apply sumRange_congr
        intro x _
        simp only [prodAP, c, Int.one_mul, int_pow_three]
      rw [hfac, sumRange_mul_left]
    rw [h1]
    have hzero : sumRange N (fun d => cardMod N A ^ 3 * sumMod N (fun x => f ((x + 3 * d) % N))) =
        sumRange N (fun _ => 0) := by
      apply sumRange_congr
      intro d _
      rw [sumMod_translate hN (3 * d) f, balancedFn_sum_zero, Int.mul_zero]
    rw [hzero, sumRange_zero]
  -- 5. Show T2 = 0
  have hT2 : T2 = 0 := by
    dsimp only [T2]
    unfold lambdaAP
    have h1 : sumMod N (fun x => sumMod N (fun d =>
          prodAP N 4 (fun i => match i with | 0 => c | 1 => c | 2 => f | _ => g) x d)) =
        sumRange N (fun d => cardMod N A ^ 2 *
          sumMod N (fun x => f ((x + 2 * d) % N) * g ((x + 3 * d) % N))) := by
      unfold sumMod
      rw [sumRange_swap]
      apply sumRange_congr
      intro d hd
      dsimp only
      rw [Nat.mod_eq_of_lt hd]
      have hfac : sumRange N (fun x =>
          prodAP N 4 (fun i => match i with | 0 => c | 1 => c | 2 => f | _ => g) (x % N) d) =
          sumRange N (fun x => cardMod N A ^ 2 * (f ((x % N + 2 * d) % N) * g ((x % N + 3 * d) % N))) := by
        apply sumRange_congr
        intro x _
        simp only [prodAP, c, Int.one_mul, int_sq, Int.mul_assoc]
      rw [hfac, sumRange_mul_left]
    rw [h1, sumRange_mul_left]
    have htr_inner : sumRange N (fun d => sumMod N (fun x => f ((x + 2 * d) % N) * g ((x + 3 * d) % N))) =
        sumRange N (fun d => sumMod N (fun y => f (y % N) * g ((y + d) % N))) := by
      apply sumRange_congr
      intro d _
      have htr := sumMod_translate hN (2 * d) (fun y => f (y % N) * g ((y + d) % N))
      rw [← htr]
      apply sumMod_congr
      intro x _
      have hmod1 : (x + 2 * d) % N % N = (x + 2 * d) % N := Nat.mod_mod _ _
      have hmod2 : ((x + 2 * d) % N + d) % N = (x + 3 * d) % N := by
        rw [Nat.mod_add_mod]
        congr 1
        omega
      rw [hmod1, hmod2]
    rw [htr_inner]
    unfold sumMod
    rw [sumRange_swap]
    have hfactor : sumRange N (fun y => sumRange N (fun d => f (y % N % N) * g ((y % N + d) % N))) =
        sumRange N (fun y => f (y % N) * sumMod N g) := by
      apply sumRange_congr
      intro y hy
      rw [Nat.mod_eq_of_lt hy, sumRange_mul_left, Nat.mod_eq_of_lt hy]
      congr 1
      have htr := sumMod_translate hN y g
      have heq : sumRange N (fun d => g ((y + d) % N)) = sumMod N (fun d => g ((d + y) % N)) := by
        unfold sumMod
        apply sumRange_congr
        intro d hd
        dsimp only
        rw [Nat.mod_eq_of_lt hd, Nat.add_comm]
      rw [heq, htr]
    rw [hfactor, sumRange_mul_right]
    have hf0 : sumRange N (fun y => f (y % N)) = 0 := balancedFn_sum_zero N A
    rw [hf0, Int.zero_mul, Int.mul_zero]
  -- 6. Bound T0^8 <= N^36 * E_3(f)
  have hg_sq : ∀ x, (g (x % N)) ^ 2 ≤ (N : Int) ^ 2 := by
    intro x
    dsimp only [g, indMod]
    cases A (x % N % N) <;> simp
    exact sq_nonneg_int _
  have hf_sq : ∀ x, (f (x % N)) ^ 2 ≤ (N : Int) ^ 2 := balancedFn_sq_le N A
  have hT0_bound : T0 ^ 8 ≤ (N : Int) ^ 36 * gowersEnergy N 3 f := by
    dsimp only [T0]
    rw [lambdaAP_rev_4 hN f g g g]
    have hvn := generalized_von_neumann_4AP hN hcop6 (N : Int) g g g f hg_sq hg_sq hg_sq hf_sq
    rw [← Int.pow_add] at hvn
    exact hvn
  -- 7. Express T1 = |A| * Lambda_3(g, g, f) and bound T1^8 <= N^36 * E_3(f)
  have hT1_eq : T1 = cardMod N A * lambdaAP N 3 (fun i => match i with | 0 => g | 1 => g | _ => f) := by
    dsimp only [T1]
    rw [← lambdaAP_rev_3 hN f g g]
    unfold lambdaAP
    have h1 : sumMod N (fun x => sumMod N (fun d =>
          prodAP N 4 (fun i => match i with | 0 => c | 1 => f | 2 => g | _ => g) x d)) =
        cardMod N A * sumRange N (fun d =>
          sumMod N (fun x => f ((x + d) % N) * g ((x + 2 * d) % N) * g ((x + 3 * d) % N))) := by
      unfold sumMod
      rw [sumRange_swap, ← sumRange_mul_left]
      apply sumRange_congr
      intro d hd
      dsimp only
      rw [Nat.mod_eq_of_lt hd, ← sumRange_mul_left]
      apply sumRange_congr
      intro x hx
      rw [Nat.mod_eq_of_lt hx]
      simp only [prodAP, c, Int.one_mul, Nat.one_mul, Int.mul_assoc]
    rw [h1]
    congr 1
    have htr_all : sumRange N (fun d =>
          sumMod N (fun x => f ((x + d) % N) * g ((x + 2 * d) % N) * g ((x + 3 * d) % N))) =
        sumRange N (fun d =>
          sumMod N (fun y => f (y % N) * g ((y + d) % N) * g ((y + 2 * d) % N))) := by
      apply sumRange_congr
      intro d _
      have htr := sumMod_translate hN d (fun y => f (y % N) * g ((y + d) % N) * g ((y + 2 * d) % N))
      rw [← htr]
      apply sumMod_congr
      intro x _
      have hm0 : (x + d) % N % N = (x + d) % N := Nat.mod_mod _ _
      have hm1 : ((x + d) % N + d) % N = (x + 2 * d) % N := by
        rw [Nat.mod_add_mod]; congr 1; omega
      have hm2 : ((x + d) % N + 2 * d) % N = (x + 3 * d) % N := by
        rw [Nat.mod_add_mod]; congr 1; omega
      rw [hm0, hm1, hm2]
    rw [htr_all]
    unfold sumMod
    rw [sumRange_swap]
    apply sumRange_congr
    intro y hy
    dsimp only
    rw [Nat.mod_eq_of_lt hy]
    apply sumRange_congr
    intro d hd
    rw [Nat.mod_eq_of_lt hd]
    simp only [prodAP, Int.one_mul, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
  have hT1_bound : T1 ^ 8 ≤ (N : Int) ^ 36 * gowersEnergy N 3 f := by
    have hcop2 : Nat.Coprime 2 N := Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) hcop6
    have hvn3 := generalized_von_neumann_all_k hN 3 (by omega)
      (fun j hj1 hj2 => by
        have hj : j = 2 := by omega
        rw [hj]
        exact hcop2)
      (N : Int) (fun i => match i with | 0 => g | 1 => g | _ => f)
      (fun i hi x => by
        match i with
        | 0 => exact hg_sq x
        | 1 => exact hg_sq x
        | 2 => exact hf_sq x
        | n + 3 => omega)
    have hvn3' : (lambdaAP N 3 (fun i => match i with | 0 => g | 1 => g | _ => f)) ^ 4 ≤
        (N : Int) ^ 13 * gowersEnergy N 2 f := by
      have he : (N : Int) ^ (2 ^ 3 - 3) * (N : Int) ^ ((3 - 1) * 2 ^ (3 - 1)) = (N : Int) ^ 13 := by
        rw [← Int.pow_add]
      rw [he] at hvn3
      exact hvn3
    have ⟨hA0, hAle⟩ := cardMod_bounds N A
    have hA4 : cardMod N A ^ 4 ≤ (N : Int) ^ 4 := pow_le_pow_of_nonneg hA0 hAle 4
    have hT1_4 : T1 ^ 4 ≤ (N : Int) ^ 17 * gowersEnergy N 2 f := by
      rw [hT1_eq, Int.mul_pow]
      have hE2_nn : 0 ≤ (N : Int) ^ 13 * gowersEnergy N 2 f :=
        Int.mul_nonneg (pow_nonneg_int (Int.natCast_nonneg N) 13) (gowersEnergy_nonneg hN 2 (by omega) f)
      have h1 := Int.le_trans
        (Int.mul_le_mul_of_nonneg_left hvn3' (pow_nonneg_int hA0 4))
        (Int.mul_le_mul_of_nonneg_right hA4 hE2_nn)
      rw [← Int.mul_assoc, ← Int.pow_add] at h1
      exact h1
    have hT1_4_nn : 0 ≤ T1 ^ 4 := pow_two_pow_nonneg T1 2 (by omega)
    have hsq := sq_le_sq_of_nonneg hT1_4_nn hT1_4
    have hmono := gowersEnergy_mono_all_s hN 2 (by omega) f
    have hlhs8 : (T1 ^ 4) ^ 2 = T1 ^ 8 := by rw [← Int.pow_mul]
    rw [hlhs8, Int.mul_pow, ← Int.pow_mul] at hsq
    have hN34_nn : 0 ≤ (N : Int) ^ 34 := pow_nonneg_int (Int.natCast_nonneg N) 34
    have h2 := Int.le_trans hsq (Int.mul_le_mul_of_nonneg_left hmono hN34_nn)
    rw [← Int.mul_assoc, ← Int.pow_add] at h2
    exact h2
  -- 8. Combine bounds and cancel N^16 > 0
  have hdiff_eq : (N : Int) ^ 2 * (cardMod N A ^ 4 - (N : Int) ^ 2 * cardMod N A) = -(T0 + T1) := by
    rw [hlam_g, hlam_c, hT2, hT3] at htele
    rw [Int.mul_sub, ← Int.mul_assoc, ← Int.pow_add]
    change (N : Int) ^ 2 * cardMod N A ^ 4 - (N : Int) ^ 4 * cardMod N A = -(T0 + T1)
    omega
  have hpow8 : ((N : Int) ^ 2 * (cardMod N A ^ 4 - (N : Int) ^ 2 * cardMod N A)) ^ 8 = (T0 + T1) ^ 8 := by
    rw [hdiff_eq]
    have hneg8 : ∀ u : Int, (-u) ^ 8 = u ^ 8 := by
      intro u
      have : (-u) ^ 8 = ((-u) ^ 2) ^ 4 := by rw [← Int.pow_mul]
      have h2 : (-u) ^ 2 = u ^ 2 := by rw [int_sq, int_sq, Int.neg_mul_neg]
      rw [this, h2, ← Int.pow_mul]
    exact hneg8 _
  have hcomb : (N : Int) ^ 16 * (cardMod N A ^ 4 - (N : Int) ^ 2 * cardMod N A) ^ 8 ≤
      (N : Int) ^ 16 * (256 * (N : Int) ^ 20 * gowersEnergy N 3 f) := by
    have h1 := add_pow_eight_le T0 T1
    have h2 : 128 * (T0 ^ 8 + T1 ^ 8) ≤ 256 * (N : Int) ^ 36 * gowersEnergy N 3 f := by
      have hsum := Int.add_le_add hT0_bound hT1_bound
      have hm := Int.mul_le_mul_of_nonneg_left hsum (by omega : (0 : Int) ≤ 128)
      have h256 : 128 * ((N : Int) ^ 36 * gowersEnergy N 3 f + (N : Int) ^ 36 * gowersEnergy N 3 f) =
          256 * (N : Int) ^ 36 * gowersEnergy N 3 f := by
        rw [Int.mul_assoc 256]
        omega
      rw [h256] at hm
      exact hm
    have h3 := Int.le_trans h1 h2
    rw [← hpow8, Int.mul_pow, ← Int.pow_mul] at h3
    change (N : Int) ^ 16 * (cardMod N A ^ 4 - (N : Int) ^ 2 * cardMod N A) ^ 8 ≤
      256 * (N : Int) ^ 36 * gowersEnergy N 3 f at h3
    have hsplit : 256 * (N : Int) ^ 36 * gowersEnergy N 3 f =
        (N : Int) ^ 16 * (256 * (N : Int) ^ 20 * gowersEnergy N 3 f) := by
      have hpow : (N : Int) ^ 36 = (N : Int) ^ 16 * (N : Int) ^ 20 := by rw [← Int.pow_add]
      rw [hpow]
      calc 256 * ((N : Int) ^ 16 * (N : Int) ^ 20) * gowersEnergy N 3 f
          = (256 * (N : Int) ^ 16) * (N : Int) ^ 20 * gowersEnergy N 3 f := by
            rw [← Int.mul_assoc 256]
        _ = ((N : Int) ^ 16 * 256) * (N : Int) ^ 20 * gowersEnergy N 3 f := by
            rw [Int.mul_comm 256 ((N : Int) ^ 16)]
        _ = (N : Int) ^ 16 * (256 * (N : Int) ^ 20 * gowersEnergy N 3 f) := by
            simp only [Int.mul_assoc]
    rw [hsplit] at h3
    exact h3
  have hN16_pos : (0 : Int) < (N : Int) ^ 16 := by
    have hNpos : (0 : Int) < (N : Int) := by omega
    have hpos_pow : ∀ e : Nat, (0 : Int) < (N : Int) ^ e := by
      intro e
      induction e with
      | zero => simp
      | succ k ih => rw [Int.pow_succ]; exact Int.mul_pos ih hNpos
    exact hpos_pow 16
  exact Int.le_of_mul_le_mul_left hcomb hN16_pos

/-- `gcd(6, 6 * n + 1) = 1` for every natural number `n`. -/
theorem coprime_six_six_mul_add_one (n : Nat) : Nat.Coprime 6 (6 * n + 1) := by
  unfold Nat.Coprime
  rw [Nat.gcd_rec]
  have hmod : (6 * n + 1) % 6 = 1 := by omega
  rw [hmod]
  decide

/-- Embedding a 4-AP-free interval subset of `{0, ..., n - 1}` into `Z/(6n + 1)Z`
    preserves 4-AP-freeness cyclically. -/
theorem is4APFreeMod_of_interval {n : Nat} {A : Nat → Bool}
    (hA : KFreeUpperBounds.IsKFree 4 n A) :
    Is4APFreeMod (6 * n + 1) (padInterval n A) := by
  let M := 6 * n + 1
  intro x d hd
  let x0 := x % M
  let d0 := d % M
  have hx0 : x0 < M := Nat.mod_lt x (by omega)
  have hd0_pos : 0 < d0 := Nat.pos_of_ne_zero hd
  have hd0_lt : d0 < M := Nat.mod_lt d (by omega)
  have hstep_mod : ∀ j, (x + j * d) % M = (x0 + j * d0) % M := by
    intro j
    dsimp only [x0, d0]
    calc (x + j * d) % M
        = (x % M + (j * d) % M) % M := Nat.add_mod x (j * d) M
      _ = (x % M + (j * (d % M)) % M) % M := by rw [Nat.mul_mod j d, Nat.mul_mod j (d % M), Nat.mod_mod]
      _ = (x % M + j * (d % M)) % M := Nat.add_mod_mod _ _ _
  by_cases hxn : x0 < n
  · by_cases hd_small : d0 < n
    · by_cases hfit : x0 + 3 * d0 < n
      · obtain ⟨j, hj, hfalse⟩ := hA x0 d0 hd0_pos hfit
        refine ⟨j, hj, ?_⟩
        rw [hstep_mod j]
        have hltM : x0 + j * d0 < M := by
          have : j * d0 ≤ 3 * d0 := Nat.mul_le_mul_right d0 (by omega)
          omega
        rw [Nat.mod_eq_of_lt hltM]
        have hlt_n : x0 + j * d0 < n := by
          have : j * d0 ≤ 3 * d0 := Nat.mul_le_mul_right d0 (by omega)
          omega
        simp [padInterval, hlt_n, hfalse]
      · have hltM : x0 + 3 * d0 < M := by omega
        refine ⟨3, by omega, ?_⟩
        rw [hstep_mod 3, Nat.mod_eq_of_lt hltM]
        simp [padInterval, hfit]
    · by_cases hd_mid : d0 ≤ M - n
      · refine ⟨1, by omega, ?_⟩
        rw [hstep_mod 1, Nat.one_mul]
        have hge : n ≤ x0 + d0 := by omega
        have hltM : x0 + d0 < M := by omega
        rw [Nat.mod_eq_of_lt hltM]
        have hnot : ¬ (x0 + d0 < n) := by omega
        simp [padInterval, hnot]
      · let d' := M - d0
        have hd'_pos : 0 < d' := by omega
        have hd'_lt : d' < n := by omega
        by_cases hfit : 3 * d' ≤ x0
        · let a := x0 - 3 * d'
          have hafit : a + 3 * d' < n := by omega
          obtain ⟨j, hj, hfalse⟩ := hA a d' hd'_pos hafit
          refine ⟨3 - j, by omega, ?_⟩
          rw [hstep_mod (3 - j)]
          have hcong : (x0 + (3 - j) * d0) % M = a + j * d' := by
            have hsum : x0 + (3 - j) * d0 = (a + j * d') + (3 - j) * M := by
              have hmul : (3 - j) * d0 + (3 - j) * d' = (3 - j) * M := by
                rw [← Nat.mul_add]
                have : d0 + d' = M := by omega
                rw [this]
              have h3 : (3 - j) * d' + j * d' = 3 * d' := by
                rw [← Nat.add_mul]
                have : 3 - j + j = 3 := by omega
                rw [this]
              omega
            rw [hsum, Nat.mul_comm (3 - j) M, Nat.add_mul_mod_self_left]
            have hltM : a + j * d' < M := by
              have : j * d' ≤ 3 * d' := Nat.mul_le_mul_right d' (by omega)
              omega
            exact Nat.mod_eq_of_lt hltM
          rw [hcong]
          have hlt_n : a + j * d' < n := by
            have : j * d' ≤ 3 * d' := Nat.mul_le_mul_right d' (by omega)
            omega
          simp [padInterval, hlt_n, hfalse]
        · by_cases h1 : d' ≤ x0
          · by_cases h2 : 2 * d' ≤ x0
            · refine ⟨3, by omega, ?_⟩
              rw [hstep_mod 3]
              have hval : (x0 + 3 * d0) % M = M + x0 - 3 * d' := by
                have hsum : x0 + 3 * d0 = (M + x0 - 3 * d') + 2 * M := by omega
                rw [hsum, Nat.mul_comm 2 M, Nat.add_mul_mod_self_left]
                exact Nat.mod_eq_of_lt (by omega)
              rw [hval]
              have hnot : ¬ (M + x0 - 3 * d' < n) := by omega
              simp [padInterval, hnot]
            · refine ⟨2, by omega, ?_⟩
              rw [hstep_mod 2]
              have hval : (x0 + 2 * d0) % M = M + x0 - 2 * d' := by
                have hsum : x0 + 2 * d0 = (M + x0 - 2 * d') + 1 * M := by omega
                rw [hsum, Nat.one_mul, Nat.add_mod_right]
                exact Nat.mod_eq_of_lt (by omega)
              rw [hval]
              have hnot : ¬ (M + x0 - 2 * d' < n) := by omega
              simp [padInterval, hnot]
          · refine ⟨1, by omega, ?_⟩
            rw [hstep_mod 1, Nat.one_mul]
            have hval : (x0 + d0) % M = M + x0 - d' := by
              have heq : x0 + d0 = M + x0 - d' := by omega
              rw [heq]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hval]
            have hnot : ¬ (M + x0 - d' < n) := by omega
            simp [padInterval, hnot]
  · refine ⟨0, by omega, ?_⟩
    rw [hstep_mod 0, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hx0]
    simp [padInterval, hxn]

theorem cardMod_padInterval (n : Nat) (A : Nat → Bool) :
    cardMod (6 * n + 1) (padInterval n A) = (KFreeUpperBounds.countIn n A : Int) := by
  let M := 6 * n + 1
  unfold cardMod sumMod indMod
  have hsplit : ∀ m, m ≤ M →
      sumRange m (fun x => if padInterval n A (x % M % M) then (1 : Int) else 0) =
      if m ≤ n then (KFreeUpperBounds.countIn m A : Int) else (KFreeUpperBounds.countIn n A : Int) := by
    intro m
    induction m with
    | zero => intro _; simp [sumRange, KFreeUpperBounds.countIn]
    | succ k ih =>
      intro hk
      simp only [sumRange, ih (by omega)]
      have hkm : k < M := by omega
      rw [Nat.mod_eq_of_lt hkm, Nat.mod_eq_of_lt hkm]
      by_cases hkn : k < n
      · have hle1 : k ≤ n := by omega
        have hle2 : k + 1 ≤ n := by omega
        simp only [hle1, hle2, ↓reduceIte, padInterval, hkn, KFreeUpperBounds.countIn]
        cases A k <;> simp
      · have hle2 : ¬ (k + 1 ≤ n) := by omega
        by_cases heq : k = n
        · subst heq
          simp [hle2, padInterval, hkn]
        · have hle1 : ¬ (k ≤ n) := by omega
          simp [hle1, hle2, padInterval, hkn]
  have hM := hsplit M (Nat.le_refl M)
  have hnot : ¬ (M ≤ n) := by omega
  simp only [hnot, ↓reduceIte] at hM
  exact hM

/-- Direct interval bridge (`M03`): every interval 4-AP-free subset `A` of `{0, ..., n - 1}`
    embeds into `Z/(6n + 1)Z` with forced large `U^3` uniformity energy. -/
theorem interval_4AP_free_large_U3 (n : Nat) (A : Nat → Bool)
    (hA : KFreeUpperBounds.IsKFree 4 n A) :
    ((KFreeUpperBounds.countIn n A : Int) ^ 4 -
      ((6 * n + 1 : Nat) : Int) ^ 2 * (KFreeUpperBounds.countIn n A : Int)) ^ 8 ≤
    256 * ((6 * n + 1 : Nat) : Int) ^ 20 *
      gowersEnergy (6 * n + 1) 3 (balancedFn (6 * n + 1) (padInterval n A)) := by
  have h := fourAP_free_large_U3 (by omega) (coprime_six_six_mul_add_one n)
    (padInterval n A) (is4APFreeMod_of_interval hA)
  rw [cardMod_padInterval] at h
  exact h

/-! ### Part 6: Exact `k = 3 -> k = 4` Quadratic Phase Separation -/

/-- Exact algebraic wall between `k = 3` (`U^2`, linear phases) and `k = 4` (`U^3`, quadratic phases):
    the 3rd discrete derivative of every quadratic polynomial `a x^2 + b x + c` vanishes identically. -/
theorem quadratic_third_deriv_zero (a b c x h1 h2 h3 : Int) :
    let q : Int → Int := fun t => a * t ^ 2 + b * t + c
    q (x + h1 + h2 + h3) - q (x + h1 + h2) - q (x + h1 + h3) - q (x + h2 + h3) +
      q (x + h1) + q (x + h2) + q (x + h3) - q x = 0 := by
  intro q
  dsimp only [q]
  have hsq : ∀ u v : Int, (u + v) ^ 2 = u ^ 2 + 2 * (u * v) + v ^ 2 := by
    intro u v
    rw [int_sq, int_sq, int_sq, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]
    omega
  have e1 : (x + h1 + h2 + h3) ^ 2 =
      (x + h1 + h2) ^ 2 + 2 * ((x + h1 + h2) * h3) + h3 ^ 2 := hsq (x + h1 + h2) h3
  have e2 : (x + h1 + h3) ^ 2 = (x + h1) ^ 2 + 2 * ((x + h1) * h3) + h3 ^ 2 := hsq (x + h1) h3
  have e3 : (x + h2 + h3) ^ 2 = (x + h2) ^ 2 + 2 * ((x + h2) * h3) + h3 ^ 2 := hsq (x + h2) h3
  have e4 : (x + h3) ^ 2 = x ^ 2 + 2 * (x * h3) + h3 ^ 2 := hsq x h3
  have hlin : (x + h1 + h2) * h3 - (x + h1) * h3 - (x + h2) * h3 + x * h3 = 0 := by
    rw [Int.add_mul (x + h1) h2 h3, Int.add_mul x h1 h3, Int.add_mul x h2 h3]
    omega
  have hqdiff :
      (x + h1 + h2 + h3) ^ 2 - (x + h1 + h2) ^ 2 - (x + h1 + h3) ^ 2 - (x + h2 + h3) ^ 2 +
        (x + h1) ^ 2 + (x + h2) ^ 2 + (x + h3) ^ 2 - x ^ 2 = 0 := by
    rw [e1, e2, e3, e4]
    omega
  have ha0 : a * ((x + h1 + h2 + h3) ^ 2 - (x + h1 + h2) ^ 2 - (x + h1 + h3) ^ 2 -
      (x + h2 + h3) ^ 2 + (x + h1) ^ 2 + (x + h2) ^ 2 + (x + h3) ^ 2 - x ^ 2) = 0 := by
    rw [hqdiff, Int.mul_zero]
  simp only [Int.mul_sub, Int.mul_add] at ha0 ⊢
  omega

/-- Concrete cyclic `Z/4Z` quadratic phase witness separating `U^1`, `U^2`, and `U^3`:
    `E_1 = 0` (`U^1 = 0`), `E_2 = 32 = (1/2) * 4^3` (`U^2 < 1`), while `E_3 = 256 = 4^4` (`U^3 = 1`). -/
theorem quad_phase_Z4_separation :
    gowersEnergy 4 1 quadZ4 = 0 ∧
    gowersEnergy 4 2 quadZ4 = 32 ∧
    gowersEnergy 4 3 quadZ4 = 256 := by
  decide

theorem innerParity_xor_left (m x h y : Nat) :
    innerParity m (x ^^^ h) y = xor (innerParity m x y) (innerParity m h y) := by
  induction m generalizing x h y with
  | zero => rfl
  | succ m ih =>
    simp only [innerParity]
    have hbit0 : ((x ^^^ h) % 2 == 1) = xor (x % 2 == 1) (h % 2 == 1) := by
      have htb := Nat.testBit_xor x h 0
      simp only [Nat.testBit_zero] at htb
      have h1 : ∀ a : Nat, decide (a % 2 = 1) = (a % 2 == 1) := by
        intro a; have : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases this with ha | ha <;> simp [ha]
      rw [← h1 (x ^^^ h), ← h1 x, ← h1 h]
      exact htb
    have hdiv : (x ^^^ h) / 2 = (x / 2) ^^^ (h / 2) := by
      have hsr : (x ^^^ h) >>> 1 = (x >>> 1) ^^^ (h >>> 1) := Nat.shiftRight_xor_distrib
      simpa [Nat.shiftRight_eq_div_pow] using hsr
    rw [hbit0, hdiv, ih]
    cases (x % 2 == 1) <;> cases (h % 2 == 1) <;> cases (y % 2 == 1) <;>
      cases innerParity m (x / 2) (y / 2) <;> cases innerParity m (h / 2) (y / 2) <;> rfl

theorem innerParity_symm (m x y : Nat) : innerParity m x y = innerParity m y x := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    simp only [innerParity, ih, Bool.and_comm]

theorem innerParity_xor_right (m x y k : Nat) :
    innerParity m x (y ^^^ k) = xor (innerParity m x y) (innerParity m x k) := by
  rw [innerParity_symm, innerParity_xor_left, innerParity_symm m y x, innerParity_symm m k x]

theorem bentFn_xor_left (m x h y : Nat) :
    bentFn m (x ^^^ h) y = bentFn m x y * bentFn m h y := by
  unfold bentFn
  rw [innerParity_xor_left]
  cases innerParity m x y <;> cases innerParity m h y <;> rfl

theorem bentFn_xor_right (m x y k : Nat) :
    bentFn m x (y ^^^ k) = bentFn m x y * bentFn m x k := by
  unfold bentFn
  rw [innerParity_xor_right]
  cases innerParity m x y <;> cases innerParity m x k <;> rfl

theorem sumRange_two_pow_split (m : Nat) (f : Nat → Int) :
    sumRange (2 ^ (m + 1)) f =
    sumRange (2 ^ m) (fun x => f (2 * x) + f (2 * x + 1)) := by
  have hgen : ∀ n, sumRange (2 * n) f = sumRange n (fun x => f (2 * x) + f (2 * x + 1)) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2]
      simp only [sumRange, ih]
      omega
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hp]
  exact hgen (2 ^ m)

/-- Exact Walsh-Hadamard orthogonality on `F_2^m`:
    `sum_{x < 2^m} (-1)^{<x, k>} = 2^m` if `k % 2^m = 0`, else `0`. -/
theorem bentFn_ortho (m k : Nat) :
    sumRange (2 ^ m) (fun x => bentFn m x k) =
    if k % (2 ^ m) = 0 then ((2 ^ m : Nat) : Int) else 0 := by
  induction m generalizing k with
  | zero =>
    simp [sumRange, bentFn, innerParity, Nat.mod_one]
  | succ m ih =>
    rw [sumRange_two_pow_split]
    have hpair : ∀ x, bentFn (m + 1) (2 * x) k + bentFn (m + 1) (2 * x + 1) k =
        (if k % 2 = 0 then 2 else 0) * bentFn m x (k / 2) := by
      intro x
      unfold bentFn
      have h0 : innerParity (m + 1) (2 * x) k = innerParity m x (k / 2) := by
        simp only [innerParity]
        have hm0 : (2 * x) % 2 = 0 := by omega
        have hd0 : (2 * x) / 2 = x := by omega
        simp [hm0, hd0]
      have h1 : innerParity (m + 1) (2 * x + 1) k =
          xor (k % 2 == 1) (innerParity m x (k / 2)) := by
        simp only [innerParity]
        have hm1 : (2 * x + 1) % 2 = 1 := by omega
        have hd1 : (2 * x + 1) / 2 = x := by omega
        simp [hm1, hd1]
      rw [h0, h1]
      have hk2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hk2 with hk0 | hk1
      · simp only [hk0]
        cases innerParity m x (k / 2) <;> decide
      · simp only [hk1]
        cases innerParity m x (k / 2) <;> decide
    have hsum : sumRange (2 ^ m) (fun x => bentFn (m + 1) (2 * x) k + bentFn (m + 1) (2 * x + 1) k) =
        (if k % 2 = 0 then 2 else 0) * sumRange (2 ^ m) (fun x => bentFn m x (k / 2)) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro x _
      exact hpair x
    rw [hsum, ih (k / 2)]
    have hmod_split : k % (2 ^ (m + 1)) = 0 ↔ k % 2 = 0 ∧ (k / 2) % (2 ^ m) = 0 := by
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp]
      have hdiv2 : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      constructor
      · intro h
        have hdvd : (2 * 2 ^ m) ∣ k := Nat.dvd_of_mod_eq_zero h
        obtain ⟨q, hq⟩ := hdvd
        have hk2 : k = 2 * (2 ^ m * q) := by rw [hq, Nat.mul_assoc]
        have h1 : k % 2 = 0 := by rw [hk2, Nat.mul_mod_right]
        have hdiv_eq : k / 2 = 2 ^ m * q := by rw [hk2, Nat.mul_div_cancel_left _ (by omega)]
        rw [hdiv_eq, Nat.mul_mod_right]
        exact ⟨h1, rfl⟩
      · intro ⟨h1, h2⟩
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h2
        have hk_eq : k = (2 * 2 ^ m) * q := by
          rw [Nat.mul_assoc]
          omega
        rw [hk_eq, Nat.mul_mod_right]
    by_cases hfull : k % (2 ^ (m + 1)) = 0
    · have ⟨h1, h2⟩ := hmod_split.mp hfull
      simp only [hfull, h1, h2, ↓reduceIte]
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp, Int.natCast_mul]
      rfl
    · simp only [hfull, ↓reduceIte]
      by_cases h1 : k % 2 = 0
      · have h2 : (k / 2) % (2 ^ m) ≠ 0 := by
          intro hc; exact hfull (hmod_split.mpr ⟨h1, hc⟩)
        simp [h1, h2]
      · simp [h1]

theorem bentFn_second_deriv (m h1 k1 h2 k2 x y : Nat) :
    mulShiftF2 h2 k2 (mulShiftF2 h1 k1 (bentFn m)) x y =
    bentFn m h2 k1 * bentFn m h1 k2 := by
  have h1_eq : ∀ u v, mulShiftF2 h1 k1 (bentFn m) u v =
      bentFn m u k1 * bentFn m h1 v * bentFn m h1 k1 := by
    intro u v
    unfold mulShiftF2
    rw [bentFn_xor_left, bentFn_xor_right, bentFn_xor_right]
    unfold bentFn
    cases innerParity m u v <;> cases innerParity m u k1 <;>
      cases innerParity m h1 v <;> cases innerParity m h1 k1 <;> decide
  change mulShiftF2 h1 k1 (bentFn m) x y * mulShiftF2 h1 k1 (bentFn m) (x ^^^ h2) (y ^^^ k2) = _
  rw [h1_eq x y, h1_eq (x ^^^ h2) (y ^^^ k2), bentFn_xor_left, bentFn_xor_right]
  unfold bentFn
  cases innerParity m x k1 <;> cases innerParity m h1 y <;> cases innerParity m h1 k1 <;>
    cases innerParity m h2 k1 <;> cases innerParity m h1 k2 <;> decide

/-- All-dimension exponential `U^2` decay of the quadratic bent function on `F_2^{2m}`:
    `E_2(bent_m) = (2^{2m})^2 = |G|^2`, i.e., `||bent_m||_{U^2}^4 = 1 / |G| = 2^{-2m} -> 0`. -/
theorem bent_gowers_U2 (m : Nat) :
    gowersEnergyF2 m 2 (bentFn m) = ((2 ^ (2 * m) : Nat) : Int) ^ 2 := by
  have h2m : ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) = ((2 ^ (2 * m) : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Nat.pow_add]
    congr 1; congr 1; omega
  have hE0 : ∀ h1 k1 h2 k2,
      gowersEnergyF2 m 0 (mulShiftF2 h2 k2 (mulShiftF2 h1 k1 (bentFn m))) =
      ((2 ^ (2 * m) : Nat) : Int) * (bentFn m h2 k1 * bentFn m h1 k2) := by
    intro h1 k1 h2 k2
    simp only [gowersEnergyF2, bentFn_second_deriv, sumRange_const]
    rw [← Int.mul_assoc, h2m]
  have hE1 : ∀ h1 k1, h1 < 2 ^ m → k1 < 2 ^ m →
      gowersEnergyF2 m 1 (mulShiftF2 h1 k1 (bentFn m)) =
      if h1 = 0 ∧ k1 = 0 then ((2 ^ (2 * m) : Nat) : Int) ^ 2 else 0 := by
    intro h1 k1 hh1 hk1
    change sumRange (2 ^ m) (fun h2 => sumRange (2 ^ m) (fun k2 =>
        gowersEnergyF2 m 0 (mulShiftF2 h2 k2 (mulShiftF2 h1 k1 (bentFn m))))) = _
    have hrew : sumRange (2 ^ m) (fun h2 => sumRange (2 ^ m) (fun k2 =>
          gowersEnergyF2 m 0 (mulShiftF2 h2 k2 (mulShiftF2 h1 k1 (bentFn m))))) =
        sumRange (2 ^ m) (fun h2 => sumRange (2 ^ m) (fun k2 =>
          ((2 ^ (2 * m) : Nat) : Int) * (bentFn m h2 k1 * bentFn m h1 k2))) := by
      apply sumRange_congr; intro h2 _; apply sumRange_congr; intro k2 _; exact hE0 h1 k1 h2 k2
    rw [hrew]
    have hinner : sumRange (2 ^ m) (fun h2 => sumRange (2 ^ m) (fun k2 =>
          ((2 ^ (2 * m) : Nat) : Int) * (bentFn m h2 k1 * bentFn m h1 k2))) =
        ((2 ^ (2 * m) : Nat) : Int) *
          (sumRange (2 ^ m) (fun h2 => bentFn m h2 k1) *
           sumRange (2 ^ m) (fun k2 => bentFn m h1 k2)) := by
      have hpull : sumRange (2 ^ m) (fun h2 => sumRange (2 ^ m) (fun k2 =>
            ((2 ^ (2 * m) : Nat) : Int) * (bentFn m h2 k1 * bentFn m h1 k2))) =
          ((2 ^ (2 * m) : Nat) : Int) * sumRange (2 ^ m) (fun h2 =>
            sumRange (2 ^ m) (fun k2 => bentFn m h2 k1 * bentFn m h1 k2)) := by
        rw [← sumRange_mul_left]
        apply sumRange_congr; intro h2 _; rw [sumRange_mul_left]
      rw [hpull, ← sumRange_mul_sumRange]
    have hsum_k : sumRange (2 ^ m) (fun k2 => bentFn m h1 k2) =
        sumRange (2 ^ m) (fun k2 => bentFn m k2 h1) := by
      apply sumRange_congr; intro k2 _; unfold bentFn; rw [innerParity_symm]
    have hor1 := bentFn_ortho m k1
    have hor2 := bentFn_ortho m h1
    rw [Nat.mod_eq_of_lt hk1] at hor1
    rw [Nat.mod_eq_of_lt hh1] at hor2
    rw [hinner, hsum_k, hor1, hor2]
    by_cases h0 : h1 = 0
    · by_cases k0 : k1 = 0
      · simp only [h0, k0, and_self, ↓reduceIte, h2m, int_sq]
      · simp [h0, k0]
    · simp [h0]
  have h2 : gowersEnergyF2 m 2 (bentFn m) =
      sumRange (2 ^ m) (fun h1 => sumRange (2 ^ m) (fun k1 =>
        if h1 = 0 ∧ k1 = 0 then ((2 ^ (2 * m) : Nat) : Int) ^ 2 else 0)) := by
    change sumRange (2 ^ m) (fun h1 => sumRange (2 ^ m) (fun k1 =>
        gowersEnergyF2 m 1 (mulShiftF2 h1 k1 (bentFn m)))) = _
    apply sumRange_congr; intro h1 hh1
    apply sumRange_congr; intro k1 hk1
    exact hE1 h1 k1 hh1 hk1
  rw [h2]
  have hpos : 0 < 2 ^ m := Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow m 2 (by omega)))
  have hinner0 : ∀ h1, h1 < 2 ^ m →
      sumRange (2 ^ m) (fun k1 => if h1 = 0 ∧ k1 = 0 then ((2 ^ (2 * m) : Nat) : Int) ^ 2 else 0) =
      if h1 = 0 then ((2 ^ (2 * m) : Nat) : Int) ^ 2 else 0 := by
    intro h1 _
    by_cases hh : h1 = 0
    · subst hh
      have : sumRange (2 ^ m) (fun k1 => if 0 = 0 ∧ k1 = 0 then ((2 ^ (2 * m) : Nat) : Int) ^ 2 else 0) =
          sumRange (2 ^ m) (fun k1 => if k1 = 0 then ((2 ^ (2 * m) : Nat) : Int) ^ 2 else 0) := by
        apply sumRange_congr; intro k1 _; simp
      rw [this, sumIndicator_eq hpos]
      simp
    · have : sumRange (2 ^ m) (fun k1 => if h1 = 0 ∧ k1 = 0 then ((2 ^ (2 * m) : Nat) : Int) ^ 2 else 0) =
          sumRange (2 ^ m) (fun _ => 0) := by
        apply sumRange_congr; intro k1 _; simp [hh]
      rw [this, sumRange_zero]
      simp [hh]
  have houter : sumRange (2 ^ m) (fun h1 => sumRange (2 ^ m) (fun k1 =>
        if h1 = 0 ∧ k1 = 0 then ((2 ^ (2 * m) : Nat) : Int) ^ 2 else 0)) =
      sumRange (2 ^ m) (fun h1 => if h1 = 0 then ((2 ^ (2 * m) : Nat) : Int) ^ 2 else 0) := by
    apply sumRange_congr; intro h1 hh1; exact hinner0 h1 hh1
  rw [houter, sumIndicator_eq hpos]

/-- All-dimension maximal `U^3` uniformity of the quadratic bent function on `F_2^{2m}`:
    `E_3(bent_m) = (2^{2m})^4 = |G|^4`, i.e., `||bent_m||_{U^3} = 1` for EVERY `m`. -/
theorem bent_gowers_U3 (m : Nat) :
    gowersEnergyF2 m 3 (bentFn m) = ((2 ^ (2 * m) : Nat) : Int) ^ 4 := by
  have h3 : ∀ h1 k1 h2 k2 h3 k3 x y,
      mulShiftF2 h3 k3 (mulShiftF2 h2 k2 (mulShiftF2 h1 k1 (bentFn m))) x y = 1 := by
    intro h1 k1 h2 k2 h3 k3 x y
    change mulShiftF2 h2 k2 (mulShiftF2 h1 k1 (bentFn m)) x y *
      mulShiftF2 h2 k2 (mulShiftF2 h1 k1 (bentFn m)) (x ^^^ h3) (y ^^^ k3) = 1
    rw [bentFn_second_deriv, bentFn_second_deriv]
    unfold bentFn
    cases innerParity m h2 k1 <;> cases innerParity m h1 k2 <;> decide
  have h2m : ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) = ((2 ^ (2 * m) : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Nat.pow_add]
    congr 1; congr 1; omega
  simp only [gowersEnergyF2, h3, sumRange_const, Int.mul_one]
  rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc,
      ← Int.mul_assoc, ← Int.mul_assoc]
  have h8 : ∀ a : Int,
      a * a * a * a * a * a * a * a = (a * a) ^ 4 := by
    intro a
    rw [int_pow_four]
    simp only [Int.mul_assoc]
  rw [h8, h2m]

end GowersHigherOrder
