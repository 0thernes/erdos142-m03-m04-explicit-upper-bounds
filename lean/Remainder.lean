import KFreeUpperBounds

/-!
Combine disjoint blocks of length k² with length-k blocks in the remaining
suffix. All counts refer to the half-open interval [0, N). The integer
divisions retain both boundary terms. There are no additional hypotheses
on the ambient Boolean function outside the interval.
-/

namespace KFreeUpperBounds

theorem two_scale_cover (k : Nat) (hk : 3 ≤ k) (N : Nat)
    (A : Nat → Bool) (hA : IsKFree k N A) :
    countIn N A + N / k + N / (k*k) ≤ N := by
  let q := N / (k*k)
  let b := (N / k) % k
  let r := N % k
  have hq : q * k + b = N / k := by
    unfold q b
    rw [← Nat.div_div_eq_div_mul, Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have hN : q * (k*k) + b*k + r = N := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, hq, Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have hs : k + 1 ≤ k*k := by
    have h := Nat.mul_le_mul_right k hk
    omega
  have h0 : countIn (q * (k*k)) A ≤ q * (k*k-k-1) := by
    have ht := block_cover_aux (universal_antidiagonal_upper k hk) q 0 A
      (isKFree_mono hA (by omega))
    simpa using ht
  have hm : q * (k*k-k-1) + q*k + q = q * (k*k) := by
    rw [← Nat.mul_add, ← Nat.mul_succ]
    congr 1
    omega
  have h1 := countIn_add_countOut (q * (k*k)) A
  have ht : IsKFree k (b*k+r) (fun i => A (q*(k*k)+i)) :=
    isKFree_shift hA (by omega)
  have h2 := countOut_mul_ge (by omega) ht b (by omega)
  have hc := countIn_add_countOut N A
  have h3 := countOut_add (q*(k*k)) (b*k+r) A
  rw [← Nat.add_assoc, hN] at h3
  have h4 := countOut_add (b*k) r (fun i => A (q*(k*k)+i))
  change countIn N A + N / k + q ≤ N
  omega

theorem strict_density_from_square (k : Nat) (hk : 3 ≤ k) (N : Nat)
    (hN : k*k ≤ N) (A : Nat → Bool) (hA : IsKFree k N A) :
    k * countIn N A < (k-1)*N := by
  have h := Nat.mul_le_mul_left k (two_scale_cover k hk N A hA)
  rw [Nat.mul_add, Nat.mul_add] at h
  have hm := Nat.mul_le_mul_left k (Nat.div_pos hN (Nat.mul_pos (by omega) (by omega)))
  have hd := Nat.div_add_mod N k
  have hr := Nat.mod_lt N (show 0 < k by omega)
  rw [Nat.sub_mul, Nat.one_mul]
  omega

theorem square_density_remainder (k : Nat) (hk : 3 ≤ k) (N : Nat)
    (A : Nat → Bool) (hA : IsKFree k N A) :
    k*k * countIn N A ≤ (k*k-k-1)*N + (2*(k*k)-k-1) := by
  have h := Nat.mul_le_mul_left (k*k) (two_scale_cover k hk N A hA)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc k k (N/k)] at h
  have hd := congrArg (fun n => k*n) (Nat.div_add_mod N k)
  rw [Nat.mul_add] at hd
  have hr := Nat.mul_le_mul_left k (Nat.le_sub_one_of_lt (Nat.mod_lt N (show 0 < k by omega)))
  rw [Nat.mul_sub, Nat.mul_one] at hr
  have hd2 := Nat.div_add_mod N (k*k)
  have hr2 := Nat.mod_lt N (show 0 < k*k by exact Nat.mul_pos (by omega) (by omega))
  have hkk := Nat.mul_le_mul_right k hk
  rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul]
  omega

end KFreeUpperBounds
