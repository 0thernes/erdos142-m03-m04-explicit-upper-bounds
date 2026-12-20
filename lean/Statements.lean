import KFreeUpperBounds
import CertsM03M04
import Remainder

/- The public claims are checked at their full types. If a theorem gains
   an extra hypothesis, this file must still elaborate without that input. -/

open KFreeUpperBounds CertsM03M04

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
