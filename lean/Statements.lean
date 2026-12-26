import KFreeUpperBounds
import CertsM03M04
import Remainder
import GowersHigherOrder
import FiniteFieldF5

/- The public claims are checked at their full types. If a theorem gains
   an extra hypothesis, this file must still elaborate without that input. -/

open KFreeUpperBounds CertsM03M04 GowersHigherOrder FiniteFieldF5

example (k : Nat) (hk : 3 ≤ k) (N : Nat) (A : Nat → Bool) (hA : IsKFree k N A) :
    countIn N A + N / k + N / (k*k) ≤ N :=
  two_scale_cover k hk N A hA

example (k : Nat) (hk : 3 ≤ k) (N : Nat) (hN : k*k ≤ N)
    (A : Nat → Bool) (hA : IsKFree k N A) :
    k * countIn N A < (k-1)*N :=
  strict_density_from_square k hk N hN A hA

example (k : Nat) (hk : 3 ≤ k) (N : Nat) (A : Nat → Bool) (hA : IsKFree k N A) :
    k*k * countIn N A ≤ (k*k-k-1)*N + (2*(k*k)-k-1) :=
  square_density_remainder k hk N A hA

example (m : Nat) (hm : 2 ≤ m) (N : Nat) (A : Nat → Bool) (hA : IsKFree (2*m) N A) :
    (6*m-1) * countIn N A ≤ (6*m-4)*N + (6*m-1)*(6*m-1) :=
  universal_even_k_all_N_upper m hm N A hA

example : (∀ A, IsKFree 4 15 A → countIn 15 A ≤ 10) ∧
    (∃ A, IsKFree 4 15 A ∧ countIn 15 A = 10) :=
  ⟨r4_15_upper, _, r4_15_witness_free, r4_15_witness_card⟩

example (N : Nat) (A : Nat → Bool) (hA : IsKFree 4 N A) :
    15 * countIn N A ≤ 10 * N + 225 :=
  r4_15_all_N_upper N A hA

example : (∀ A, IsKFree 4 20 A → countIn 20 A ≤ 12) ∧
    (∃ A, IsKFree 4 20 A ∧ countIn 20 A = 12) :=
  ⟨r4_20_upper, _, r4_20_witness_free, r4_20_witness_card⟩

example (N : Nat) (A : Nat → Bool) (hA : IsKFree 4 N A) :
    20 * countIn N A ≤ 12 * N + 400 :=
  r4_20_all_N_upper N A hA

example : (∀ A, IsKFree 4 29 A → countIn 29 A ≤ 17) ∧
    (∃ A, IsKFree 4 29 A ∧ countIn 29 A = 17) :=
  ⟨r4_29_upper, _, r4_29_witness_free, r4_29_witness_card⟩

example (N : Nat) (A : Nat → Bool) (hA : IsKFree 4 N A) :
    29 * countIn N A ≤ 17 * N + 841 :=
  r4_29_all_N_upper N A hA

example : (∀ A, IsKFree 5 25 A → countIn 25 A ≤ 18) ∧
    (∃ A, IsKFree 5 25 A ∧ countIn 25 A = 18) :=
  ⟨r5_25_upper, _, r5_25_witness_free, r5_25_witness_card⟩

example (N : Nat) (A : Nat → Bool) (hA : IsKFree 5 N A) :
    25 * countIn N A ≤ 18 * N + 625 :=
  r5_25_all_N_upper N A hA

example : (∀ A, IsKFree 6 21 A → countIn 21 A ≤ 17) ∧
    (∃ A, IsKFree 6 21 A ∧ countIn 21 A = 17) :=
  ⟨r6_21_upper, _, r6_21_witness_free, r6_21_witness_card⟩

example (N : Nat) (A : Nat → Bool) (hA : IsKFree 6 N A) :
    21 * countIn N A ≤ 17 * N + 441 :=
  r6_21_all_N_upper N A hA

example : (∀ A, IsKFree 7 49 A → countIn 49 A ≤ 41) ∧
    (∃ A, IsKFree 7 49 A ∧ countIn 49 A = 38) :=
  ⟨r7_49_upper, _, r7_49_witness_free, r7_49_witness_card⟩

example (N : Nat) (A : Nat → Bool) (hA : IsKFree 7 N A) :
    49 * countIn N A ≤ 41 * N + 2401 :=
  r7_all_N_upper N A hA

example : (∀ A, IsKFree 8 23 A → countIn 23 A ≤ 20) ∧
    (∃ A, IsKFree 8 23 A ∧ countIn 23 A = 20) :=
  ⟨r8_23_upper, _, r8_23_witness_free, r8_23_witness_card⟩

example (N : Nat) (A : Nat → Bool) (hA : IsKFree 8 N A) :
    23 * countIn N A ≤ 20 * N + 529 :=
  r8_23_all_N_upper N A hA

/-! ### v2.0.0 Higher-Order Gowers Uniformity (Wedge Point #1) -/

example (n : Nat) (f g : Nat → Int) :
    (sumRange n (fun i => f i * g i)) ^ 2 ≤
    sumRange n (fun i => (f i) ^ 2) * sumRange n (fun i => (g i) ^ 2) :=
  cauchy_schwarz_int n f g

example {N : Nat} (hN : 0 < N) (s : Nat) (hs : 1 ≤ s) (f : Nat → Int) :
    0 ≤ gowersEnergy N s f :=
  gowersEnergy_nonneg hN s hs f

example {N : Nat} (hN : 0 < N) (s : Nat) (hs : 1 ≤ s) (f : Nat → Int) :
    (gowersEnergy N s f) ^ 2 ≤ (N : Int) ^ s * gowersEnergy N (s + 1) f :=
  gowersEnergy_mono_all_s hN s hs f

example {N : Nat} (hN : 0 < N) (k : Nat) (hk : 2 ≤ k)
    (hcop : ∀ j, 2 ≤ j → j < k → Nat.Coprime j N)
    (M : Int) (f : Nat → Nat → Int)
    (hf : ∀ i, i < k → ∀ x, (f i (x % N)) ^ 2 ≤ M ^ 2) :
    (lambdaAP N k f) ^ (2 ^ (k - 1)) ≤
    (N : Int) ^ (2 ^ k - k) * M ^ ((k - 1) * 2 ^ (k - 1)) * gowersEnergy N (k - 1) (f (k - 1)) :=
  generalized_von_neumann_all_k hN k hk hcop M f hf

example {N : Nat} (hN : 0 < N) (hcop6 : Nat.Coprime 6 N)
    (M : Int) (f0 f1 f2 f3 : Nat → Int)
    (h0 : ∀ x, (f0 (x % N)) ^ 2 ≤ M ^ 2)
    (h1 : ∀ x, (f1 (x % N)) ^ 2 ≤ M ^ 2)
    (h2 : ∀ x, (f2 (x % N)) ^ 2 ≤ M ^ 2)
    (h3 : ∀ x, (f3 (x % N)) ^ 2 ≤ M ^ 2) :
    (lambdaAP N 4 (fun i => match i with | 0 => f0 | 1 => f1 | 2 => f2 | _ => f3)) ^ 8 ≤
    (N : Int) ^ 12 * M ^ 24 * gowersEnergy N 3 f3 :=
  generalized_von_neumann_4AP hN hcop6 M f0 f1 f2 f3 h0 h1 h2 h3

example {N : Nat} (hN : 0 < N) (hcop6 : Nat.Coprime 6 N)
    (A : Nat → Bool) (hA : Is4APFreeMod N A) :
    (cardMod N A ^ 4 - (N : Int) ^ 2 * cardMod N A) ^ 8 ≤
    256 * (N : Int) ^ 20 * gowersEnergy N 3 (balancedFn N A) :=
  fourAP_free_large_U3 hN hcop6 A hA

example (n : Nat) (A : Nat → Bool) (hA : IsKFree 4 n A) :
    ((countIn n A : Int) ^ 4 -
      ((6 * n + 1 : Nat) : Int) ^ 2 * (countIn n A : Int)) ^ 8 ≤
    256 * ((6 * n + 1 : Nat) : Int) ^ 20 *
      gowersEnergy (6 * n + 1) 3 (balancedFn (6 * n + 1) (padInterval n A)) :=
  interval_4AP_free_large_U3 n A hA

example (a b c x h1 h2 h3 : Int) :
    let q : Int → Int := fun t => a * t ^ 2 + b * t + c
    q (x + h1 + h2 + h3) - q (x + h1 + h2) - q (x + h1 + h3) - q (x + h2 + h3) +
      q (x + h1) + q (x + h2) + q (x + h3) - q x = 0 :=
  quadratic_third_deriv_zero a b c x h1 h2 h3

example : gowersEnergy 4 1 quadZ4 = 0 ∧
    gowersEnergy 4 2 quadZ4 = 32 ∧
    gowersEnergy 4 3 quadZ4 = 256 :=
  quad_phase_Z4_separation

example (m : Nat) :
    gowersEnergyF2 m 2 (bentFn m) = ((2 ^ (2 * m) : Nat) : Int) ^ 2 ∧
    gowersEnergyF2 m 3 (bentFn m) = ((2 ^ (2 * m) : Nat) : Int) ^ 4 :=
  ⟨bent_gowers_U2 m, bent_gowers_U3 m⟩

/-! ### v2.0.0 Finite-Field 4-AP Model over F_5^n (Wedge Point #2) -/

example : (∀ A, Is4APFreeF5 1 A → cardF5 1 A ≤ 3) ∧
    (∃ A, Is4APFreeF5 1 A ∧ cardF5 1 A = 3) :=
  ⟨r4_F5_1_upper, witnessFn_F5_1, r4_F5_1_witness_free, r4_F5_1_witness_card⟩

example : (∀ A, Is4APFreeF5 2 A → cardF5 2 A ≤ 11) ∧
    (∃ A, Is4APFreeF5 2 A ∧ cardF5 2 A = 11) :=
  ⟨r4_F5_2_upper, witnessFn_F5_sq, r4_F5_2_witness_free, r4_F5_2_witness_card⟩

example (n : Nat) (hn : 2 ≤ n) (A : (Fin n → Fin 5) → Bool) (hA : Is4APFreeF5 n A) :
    cardF5 n A ≤ 11 * 5 ^ (n - 2) :=
  r4_F5_pow_upper n hn A hA

example {m n : Nat} (v0 : Fin n → Fin 5) (L : (Fin m → Fin 5) → (Fin n → Fin 5))
    (hAdd : ∀ x y i, L (fun r => x r + y r) i = L x i + L y i)
    (hScale : ∀ (c : Fin 5) x i, L (fun r => c * x r) i = c * L x i)
    (hInj : ∀ d, (∃ r : Fin m, d r ≠ 0) → ∃ i : Fin n, L d i ≠ 0)
    (A : (Fin n → Fin 5) → Bool) (hA : Is4APFreeF5 n A) :
    Is4APFreeF5 m (fun x => A (fun i => v0 i + L x i)) :=
  is4APFreeF5_restrict_affine v0 L hAdd hScale hInj A hA
