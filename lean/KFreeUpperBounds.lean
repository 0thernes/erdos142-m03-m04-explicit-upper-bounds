/-
Zero-Mathlib Lean 4.36.0 Machine-Checked Explicit Upper Bounds on r_4(N) (M03) and r_k(N) (k >= 5, M04)

Formally proves in the pure Lean 4.36.0 kernel (0 sorry, 0 admit, 0 native_decide, ZERO axioms []):
  1. Universal all-k >= 3 Subadditivity, Block-Covering, and Product Orbit-Transfer theorems.
  2. Universal All-k >= 3 Anti-Diagonal Theorem:
       For EVERY k >= 3, every k-AP-free subset of {0, ..., k^2 - 1} has size <= k^2 - k - 1,
       giving k^2 * countIn N A <= (k^2 - k - 1) * N + k^2 * k^2 for ALL k >= 3 and ALL N.
  3. Universal All-Even-k >= 4 Step-2 Parity Theorem:
       For EVERY even k = 2m >= 4, every k-AP-free subset of {0, ..., 3k - 2} has size <= 3k - 4,
       giving (3k - 1) * countIn N A <= (3k - 4) * N + (3k - 1)^2 for ALL even k >= 4 and ALL N.
  4. Verified pure-kernel Branch-and-Bound Proof-Tree Soundness (`Cert.sound`), certifying sharp
     finite-base exact values & all-N bounds in `CertsM03M04.lean` with ZERO axioms!

Honest Scope Boundary:
  - Asymptotic upper bounds r_4(N) << N / (log N)^c (Green-Tao 2017) and
    r_k(N) << N / exp((loglog N)^{c_k}) (Leng-Sah-Sawhney 2024) remain external literature benchmarks.
  - This development formalizes unconditional, explicit, all-N and all-k machine-checked upper bounds
    and sharp finite-base certificates in pure Zero-Mathlib Lean 4.36.0.

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
License: Apache-2.0
-/

namespace KFreeUpperBounds

def IsKFree (k N : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, d > 0 → a + (k - 1) * d < N → ∃ j, j < k ∧ A (a + j * d) = false

def countIn : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, A => countIn n A + if A n then 1 else 0

def countOut : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, A => countOut n A + if A n then 0 else 1

theorem countIn_add_countOut (n : Nat) (A : Nat → Bool) :
    countIn n A + countOut n A = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [countIn, countOut]
    cases A m <;> simp <;> omega

theorem countIn_le (n : Nat) (A : Nat → Bool) : countIn n A ≤ n := by
  have h := countIn_add_countOut n A
  omega

theorem countIn_add (a b : Nat) (A : Nat → Bool) :
    countIn (a + b) A = countIn a A + countIn b (fun i => A (a + i)) := by
  induction b with
  | zero => simp [countIn]
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [countIn, ih]
    omega

theorem isKFree_shift {k N off M : Nat} {A : Nat → Bool}
    (hA : IsKFree k N A) (hBound : off + M ≤ N) :
    IsKFree k M (fun i => A (off + i)) := by
  intro a d hd hlt
  have hltN : (off + a) + (k - 1) * d < N := by omega
  obtain ⟨j, hj, hfalse⟩ := hA (off + a) d hd hltN
  refine ⟨j, hj, ?_⟩
  dsimp only
  have heq : off + (a + j * d) = (off + a) + j * d := by omega
  rw [heq]
  exact hfalse

theorem isKFree_mono {k N M : Nat} {A : Nat → Bool} (hA : IsKFree k N A) (hMN : M ≤ N) :
    IsKFree k M A := by
  intro a d hd hlt
  exact hA a d hd (Nat.lt_of_lt_of_le hlt hMN)

theorem block_cover_aux {k M B : Nat}
    (hBase : ∀ (A : Nat → Bool), IsKFree k M A → countIn M A ≤ B) :
    ∀ (q r : Nat) (A : Nat → Bool), IsKFree k (q * M + r) A →
      countIn (q * M + r) A ≤ q * B + r := by
  intro q
  induction q with
  | zero =>
    intro r A _
    simp only [Nat.zero_mul, Nat.zero_add]
    exact countIn_le r A
  | succ q' ih =>
    intro r A hA
    have heq : (q' + 1) * M + r = (q' * M + r) + M := by
      rw [Nat.succ_mul]; omega
    rw [heq] at hA ⊢
    rw [countIn_add]
    have h1 : countIn (q' * M + r) A ≤ q' * B + r :=
      ih r A (isKFree_mono hA (by omega))
    have h2 : countIn M (fun i => A ((q' * M + r) + i)) ≤ B :=
      hBase _ (isKFree_shift hA (by omega))
    rw [Nat.succ_mul]
    omega

theorem block_cover {k M B : Nat} (_hM : M > 0)
    (hBase : ∀ (A : Nat → Bool), IsKFree k M A → countIn M A ≤ B)
    (N : Nat) (A : Nat → Bool) (hA : IsKFree k N A) :
    countIn N A ≤ (N / M) * B + (N % M) := by
  have hdiv : (N / M) * M + N % M = N := by
    have := Nat.div_add_mod N M
    rw [Nat.mul_comm] at this
    exact this
  have h := block_cover_aux hBase (N / M) (N % M) A (by rw [hdiv]; exact hA)
  rwa [hdiv] at h

theorem linear_density_of_base {k M B : Nat} (hM : M > 0)
    (hBase : ∀ (A : Nat → Bool), IsKFree k M A → countIn M A ≤ B)
    (N : Nat) (A : Nat → Bool) (hA : IsKFree k N A) :
    M * countIn N A ≤ B * N + M * M := by
  have hc := block_cover hM hBase N A hA
  have hdiv : (N / M) * M + N % M = N := by
    have := Nat.div_add_mod N M
    rw [Nat.mul_comm] at this
    exact this
  have hmod : N % M < M := Nat.mod_lt N hM
  have h1 : M * countIn N A ≤ M * ((N / M) * B + N % M) := Nat.mul_le_mul_left M hc
  have h2 : M * ((N / M) * B + N % M) = B * ((N / M) * M) + M * (N % M) := by
    rw [Nat.mul_add]
    have hm : M * ((N / M) * B) = B * ((N / M) * M) := by
      calc M * ((N / M) * B)
          = (M * (N / M)) * B := (Nat.mul_assoc M (N / M) B).symm
        _ = ((N / M) * M) * B := by rw [Nat.mul_comm M (N / M)]
        _ = B * ((N / M) * M) := Nat.mul_comm _ B
    omega
  have h3 : B * ((N / M) * M) ≤ B * N := Nat.mul_le_mul_left B (by omega)
  have h4 : M * (N % M) ≤ M * M := Nat.mul_le_mul_left M (Nat.le_of_lt hmod)
  omega

theorem product_orbit_transfer_blocks {k a b B : Nat}
    (hBase : ∀ (A : Nat → Bool), IsKFree k b A → countIn b A ≤ B)
    (A : Nat → Bool) (hA : IsKFree k (a * b) A) :
    countIn (a * b) A ≤ a * B := by
  have h := block_cover_aux hBase a 0 A (by simpa using hA)
  simpa using h

theorem isKFree_stride {k N r s b : Nat} {A : Nat → Bool}
    (hA : IsKFree k N A) (hs : s > 0) (hBound : r + s * b ≤ N) :
    IsKFree k b (fun i => A (r + s * i)) := by
  intro a d hd hlt
  have hsd : s * d > 0 := Nat.mul_pos hs hd
  have hltN : (r + s * a) + (k - 1) * (s * d) < N := by
    have h1 : (k - 1) * (s * d) = s * ((k - 1) * d) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (k - 1) s, Nat.mul_assoc]
    have h2 : s * a + s * ((k - 1) * d) = s * (a + (k - 1) * d) := (Nat.mul_add s a _).symm
    have h3 : s * (a + (k - 1) * d) + s ≤ s * b := by
      have hlt1 : a + (k - 1) * d + 1 ≤ b := hlt
      calc s * (a + (k - 1) * d) + s
          = s * (a + (k - 1) * d) + s * 1 := by simp
        _ = s * (a + (k - 1) * d + 1) := (Nat.mul_add s _ 1).symm
        _ ≤ s * b := Nat.mul_le_mul_left s hlt1
    omega
  obtain ⟨j, hj, hfalse⟩ := hA (r + s * a) (s * d) hsd hltN
  refine ⟨j, hj, ?_⟩
  dsimp only
  have heq : r + s * (a + j * d) = (r + s * a) + j * (s * d) := by
    rw [Nat.mul_add]
    have : s * (j * d) = j * (s * d) := by
      rw [← Nat.mul_assoc, Nat.mul_comm s j, Nat.mul_assoc]
    omega
  rw [heq]
  exact hfalse

theorem countOut_add (a b : Nat) (A : Nat → Bool) :
    countOut (a + b) A = countOut a A + countOut b (fun i => A (a + i)) := by
  induction b with
  | zero => simp [countOut]
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [countOut, ih]
    omega

theorem countOut_pos_of_false {n x : Nat} {A : Nat → Bool} (hx : x < n) (hA : A x = false) :
    countOut n A ≥ 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [countOut]
    by_cases hxm : x = m
    · subst hxm; simp [hA]
    · have : countOut m A ≥ 1 := ih (by omega)
      omega

theorem block_has_false {k N off : Nat} {A : Nat → Bool}
    (hk : k ≥ 1) (hA : IsKFree k N A) (hBound : off + k ≤ N) :
    ∃ j, j < k ∧ A (off + j) = false := by
  have hlt : off + (k - 1) * 1 < N := by omega
  obtain ⟨j, hj, hf⟩ := hA off 1 (by omega) hlt
  exact ⟨j, hj, by simpa using hf⟩

theorem countOut_block_ge_one {k N off : Nat} {A : Nat → Bool}
    (hk : k ≥ 1) (hA : IsKFree k N A) (hBound : off + k ≤ N) :
    countOut k (fun i => A (off + i)) ≥ 1 := by
  obtain ⟨j, hj, hf⟩ := block_has_false hk hA hBound
  exact countOut_pos_of_false hj hf

theorem unique_false_of_countOut_eq_one {n x y : Nat} {A : Nat → Bool}
    (h1 : countOut n A = 1) (hx : x < n) (hy : y < n)
    (hAx : A x = false) (hAy : A y = false) : x = y := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [countOut] at h1
    by_cases hxm : x = m
    · by_cases hym : y = m
      · omega
      · subst hxm
        have hpos : countOut x A ≥ 1 := countOut_pos_of_false (by omega) hAy
        simp [hAx] at h1
        omega
    · by_cases hym : y = m
      · subst hym
        have hpos : countOut y A ≥ 1 := countOut_pos_of_false (by omega) hAx
        simp [hAy] at h1
        omega
      · cases hAm : A m with
        | false =>
          have hpos : countOut m A ≥ 1 := countOut_pos_of_false (by omega) hAx
          simp [hAm] at h1
          omega
        | true =>
          simp [hAm] at h1
          exact ih h1 (by omega) (by omega)

theorem countOut_mul_ge {k N : Nat} {A : Nat → Bool} (hk : k ≥ 1) (hA : IsKFree k N A) :
    ∀ q, q * k ≤ N → countOut (q * k) A ≥ q := by
  intro q
  induction q with
  | zero => intro _; simp [countOut]
  | succ q' ih =>
    intro hle
    have heq : (q' + 1) * k = q' * k + k := by rw [Nat.succ_mul]
    rw [heq] at hle ⊢
    rw [countOut_add]
    have h1 := ih (by omega)
    have h2 := countOut_block_ge_one hk hA hle
    omega

theorem each_block_eq_one {k N : Nat} {A : Nat → Bool} (hk : k ≥ 1) (hA : IsKFree k N A) :
    ∀ q, q * k ≤ N → countOut (q * k) A = q →
      ∀ i, i < q → countOut k (fun j => A (i * k + j)) = 1 := by
  intro q
  induction q with
  | zero => intro _ _ i hi; omega
  | succ q' ih =>
    intro hle heq_tot i hi
    have hsplit : (q' + 1) * k = q' * k + k := by rw [Nat.succ_mul]
    rw [hsplit] at hle heq_tot
    rw [countOut_add] at heq_tot
    have h1 := countOut_mul_ge hk hA q' (by omega)
    have h2 := countOut_block_ge_one hk hA hle
    have hprev : countOut (q' * k) A = q' := by omega
    have hlast : countOut k (fun j => A (q' * k + j)) = 1 := by omega
    by_cases him : i = q'
    · subst him; exact hlast
    · exact ih (by omega) hprev i (by omega)

def sumResidueOut (k q : Nat) (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | r + 1 => sumResidueOut k q A r + countOut q (fun i => A (i * k + r))

theorem sumResidueOut_block_step (k q : Nat) (A : Nat → Bool) :
    ∀ r, sumResidueOut k (q + 1) A r =
      sumResidueOut k q A r + countOut r (fun j => A (q * k + j)) := by
  intro r
  induction r with
  | zero => simp [sumResidueOut, countOut]
  | succ r' ih =>
    simp only [sumResidueOut, countOut, ih]
    omega

theorem sumResidueOut_eq_countOut (k q : Nat) (A : Nat → Bool) :
    sumResidueOut k q A k = countOut (q * k) A := by
  induction q with
  | zero =>
    have h0 : ∀ r, sumResidueOut k 0 A r = 0 := by
      intro r; induction r with
      | zero => rfl
      | succ r' ih => simp [sumResidueOut, countOut, ih]
    simpa [countOut] using h0 k
  | succ q' ih =>
    rw [sumResidueOut_block_step, ih, Nat.succ_mul, countOut_add]

theorem residue_countOut_ge_one {k : Nat} {A : Nat → Bool}
    (hk : k ≥ 1) (hA : IsKFree k (k * k) A) {r : Nat} (hr : r < k) :
    countOut k (fun i => A (i * k + r)) ≥ 1 := by
  have hlt : r + (k - 1) * k < k * k := by
    have : (k - 1) * k + k = k * k := by
      calc (k - 1) * k + k = (k - 1) * k + 1 * k := by simp
        _ = (k - 1 + 1) * k := (Nat.add_mul (k - 1) 1 k).symm
        _ = k * k := by congr 1; omega
    omega
  obtain ⟨j, hj, hf⟩ := hA r k (by omega) hlt
  have hrew : A (j * k + r) = false := by
    have heq : j * k + r = r + j * k := by omega
    rw [heq]; exact hf
  exact countOut_pos_of_false hj hrew

theorem sumResidueOut_ge {k : Nat} {A : Nat → Bool}
    (hk : k ≥ 1) (hA : IsKFree k (k * k) A) :
    ∀ r, r ≤ k → sumResidueOut k k A r ≥ r := by
  intro r
  induction r with
  | zero => intro _; simp [sumResidueOut]
  | succ r' ih =>
    intro hle
    simp only [sumResidueOut]
    have h1 := ih (by omega)
    have h2 := residue_countOut_ge_one hk hA (r := r') (by omega)
    omega

theorem each_residue_eq_one {k : Nat} {A : Nat → Bool}
    (hk : k ≥ 1) (hA : IsKFree k (k * k) A) (htot : countOut (k * k) A = k) :
    ∀ r, r < k → countOut k (fun i => A (i * k + r)) = 1 := by
  have hsum : sumResidueOut k k A k = k := by rw [sumResidueOut_eq_countOut]; exact htot
  have haux : ∀ m, m ≤ k → sumResidueOut k k A m = m →
      ∀ r, r < m → countOut k (fun i => A (i * k + r)) = 1 := by
    intro m
    induction m with
    | zero => intro _ _ r hr; omega
    | succ m' ih =>
      intro hle heq r hr
      simp only [sumResidueOut] at heq
      have h1 := sumResidueOut_ge hk hA m' (by omega)
      have h2 := residue_countOut_ge_one hk hA (r := m') (by omega)
      have hprev : sumResidueOut k k A m' = m' := by omega
      have hlast : countOut k (fun i => A (i * k + m')) = 1 := by omega
      by_cases hrm : r = m'
      · subst hrm; exact hlast
      · exact ih (by omega) hprev r (by omega)
  exact haux k (Nat.le_refl k) hsum

def findFalse : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, A => if A n = false then n else findFalse n A

theorem findFalse_spec {n : Nat} {A : Nat → Bool} (h : ∃ j, j < n ∧ A j = false) :
    findFalse n A < n ∧ A (findFalse n A) = false := by
  induction n with
  | zero => obtain ⟨j, hj, _⟩ := h; omega
  | succ m ih =>
    simp only [findFalse]
    cases hAm : A m with
    | false => simp [hAm]
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      have h' : ∃ j, j < m ∧ A j = false := by
        obtain ⟨j, hj, hf⟩ := h
        by_cases hjm : j = m
        · subst hjm; rw [hAm] at hf; cases hf
        · exact ⟨j, by omega, hf⟩
      obtain ⟨hlt, hf⟩ := ih h'
      exact ⟨by omega, hf⟩

/-! ## THEOREM 1: UNIVERSAL ALL-k >= 3 ANTI-DIAGONAL THEOREM (`r_k(k^2) <= k^2 - k - 1`) -/

theorem universal_antidiagonal_upper (k : Nat) (hk : k ≥ 3)
    (A : Nat → Bool) (hA : IsKFree k (k * k) A) :
    countIn (k * k) A ≤ k * k - k - 1 := by
  have hge : countOut (k * k) A ≥ k := countOut_mul_ge (by omega) hA k (Nat.le_refl _)
  have hsum := countIn_add_countOut (k * k) A
  by_cases hgt : countOut (k * k) A ≥ k + 1
  · omega
  · exfalso
    have hEq : countOut (k * k) A = k := by omega
    have hBlk : ∀ i, i < k → countOut k (fun j => A (i * k + j)) = 1 :=
      each_block_eq_one (by omega) hA k (Nat.le_refl _) hEq
    have hRes : ∀ r, r < k → countOut k (fun i => A (i * k + r)) = 1 :=
      each_residue_eq_one (by omega) hA hEq
    let pi : Nat → Nat := fun i => findFalse k (fun j => A (i * k + j))
    have hpi_spec : ∀ i, i < k → pi i < k ∧ A (i * k + pi i) = false := by
      intro i hi
      have hbound : i * k + k ≤ k * k := by
        calc i * k + k = (i + 1) * k := by rw [Nat.succ_mul]
          _ ≤ k * k := Nat.mul_le_mul_right k hi
      exact findFalse_spec (block_has_false (by omega) hA hbound)
    have hpi_inj : ∀ i1 i2, i1 < k → i2 < k → pi i1 = pi i2 → i1 = i2 := by
      intro i1 i2 hi1 hi2 heq
      obtain ⟨hp1, hf1⟩ := hpi_spec i1 hi1
      obtain ⟨_, hf2⟩ := hpi_spec i2 hi2
      rw [← heq] at hf2
      exact unique_false_of_countOut_eq_one (hRes (pi i1) hp1) hi1 hi2 hf1 hf2
    have hpi_dec : ∀ i, i + 1 < k → pi (i + 1) ≤ pi i := by
      intro i hi1
      by_cases hle : pi (i + 1) ≤ pi i
      · exact hle
      · exfalso
        obtain ⟨hpi_lt, hf_i⟩ := hpi_spec i (by omega)
        obtain ⟨hpi1_lt, hf_i1⟩ := hpi_spec (i + 1) hi1
        have hoff_bound : (i * k + pi i + 1) + k ≤ k * k := by
          have h1 : (i + 1) * k + k ≤ k * k := by
            have hstep : (i + 1) * k + k = (i + 2) * k := (Nat.succ_mul (i + 1) k).symm
            rw [hstep]
            exact Nat.mul_le_mul_right k (by omega)
          have h2 : (i + 1) * k = i * k + k := Nat.succ_mul i k
          omega
        obtain ⟨j, hj, hf_j⟩ := block_has_false (by omega) hA hoff_bound
        by_cases hcase : pi i + 1 + j < k
        · have heq_idx : i * k + pi i + 1 + j = i * k + (pi i + 1 + j) := by omega
          rw [heq_idx] at hf_j
          have huniq := unique_false_of_countOut_eq_one (hBlk i (by omega)) hpi_lt hcase hf_i hf_j
          omega
        · have hoff2 : pi i + 1 + j - k < k := by omega
          have heq_idx : i * k + pi i + 1 + j = (i + 1) * k + (pi i + 1 + j - k) := by
            rw [Nat.succ_mul]; omega
          rw [heq_idx] at hf_j
          have huniq := unique_false_of_countOut_eq_one (hBlk (i + 1) hi1) hpi1_lt hoff2 hf_i1 hf_j
          omega
    have hpi_strict : ∀ i, i + 1 < k → pi (i + 1) + 1 ≤ pi i := by
      intro i hi1
      have h1 := hpi_dec i hi1
      have hne : pi i ≠ pi (i + 1) := fun h => by
        have := hpi_inj i (i + 1) (by omega) hi1 h
        omega
      omega
    have hpi_upper : ∀ i, i < k → pi i ≤ k - 1 - i := by
      intro i
      induction i with
      | zero =>
        intro h0
        have := (hpi_spec 0 h0).1
        omega
      | succ m ih =>
        intro hm1
        have h1 := ih (by omega)
        have h2 := hpi_strict m hm1
        omega
    have hpi_lower : ∀ d, ∀ i, i + d < k → pi (i + d) + d ≤ pi i := by
      intro d
      induction d with
      | zero => intro i _; simp
      | succ d' ih =>
        intro i hlt
        have h1 := ih i (by omega)
        have h2 := hpi_strict (i + d') (by omega)
        have hrew : i + (d' + 1) = (i + d') + 1 := by omega
        rw [hrew]
        omega
    have hpi_eq : ∀ i, i < k → pi i = k - 1 - i := by
      intro i hi
      have hup := hpi_upper i hi
      have hlo := hpi_lower (k - 1 - i) i (by omega)
      have hrew : i + (k - 1 - i) = k - 1 := by omega
      rw [hrew] at hlo
      omega
    have hP_bound : 1 + (k - 1) * (k - 1) < k * k := by
      have h1 : (k - 1) * (k - 1) ≤ (k - 1) * k := Nat.mul_le_mul_left (k - 1) (by omega)
      have h2 : (k - 1) * k + k = k * k := by
        calc (k - 1) * k + k = (k - 1) * k + 1 * k := by simp
          _ = (k - 1 + 1) * k := (Nat.add_mul (k - 1) 1 k).symm
          _ = k * k := by congr 1; omega
      omega
    obtain ⟨j, hj, hf_P⟩ := hA 1 (k - 1) (by omega) hP_bound
    let x := 1 + j * (k - 1)
    have hx_lt : x < k * k := by
      have hjk : j * (k - 1) ≤ (k - 1) * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
      omega
    let q := x / k
    let r := x % k
    have hq_lt : q < k := Nat.div_lt_of_lt_mul hx_lt
    have hr_lt : r < k := Nat.mod_lt x (by omega)
    have hx_eq : q * k + r = x := by
      have := Nat.div_add_mod x k
      rw [Nat.mul_comm] at this
      exact this
    have hf_qr : A (q * k + r) = false := by rw [hx_eq]; exact hf_P
    obtain ⟨hpiq_lt, hf_piq⟩ := hpi_spec q hq_lt
    have hr_eq_piq : r = pi q :=
      unique_false_of_countOut_eq_one (hBlk q hq_lt) hr_lt hpiq_lt hf_qr hf_piq
    have hpiq_val : pi q = k - 1 - q := hpi_eq q hq_lt
    have hx_mult : x = (q + 1) * (k - 1) := by
      have h1 : (q + 1) * (k - 1) = q * (k - 1) + (k - 1) := Nat.succ_mul q (k - 1)
      have h2 : q * (k - 1) + q = q * k := by
        calc q * (k - 1) + q = q * (k - 1) + q * 1 := by simp
          _ = q * (k - 1 + 1) := (Nat.mul_add q (k - 1) 1).symm
          _ = q * k := by congr 1; omega
      omega
    have hmod1 : (1 + j * (k - 1)) % (k - 1) = 1 % (k - 1) := Nat.add_mul_mod_self_right 1 j (k - 1)
    have hmod2 : ((q + 1) * (k - 1)) % (k - 1) = 0 := Nat.mul_mod_left (q + 1) (k - 1)
    have h1lt : 1 % (k - 1) = 1 := Nat.mod_eq_of_lt (by omega)
    have hcontra : (1 + j * (k - 1)) % (k - 1) = ((q + 1) * (k - 1)) % (k - 1) :=
      congrArg (· % (k - 1)) hx_mult
    omega

theorem universal_all_k_all_N_upper (k : Nat) (hk : k ≥ 3) (N : Nat)
    (A : Nat → Bool) (hA : IsKFree k N A) :
    (k * k) * countIn N A ≤ (k * k - k - 1) * N + (k * k) * (k * k) :=
  linear_density_of_base (Nat.mul_pos (by omega) (by omega))
    (universal_antidiagonal_upper k hk) N A hA

/-! ## THEOREM 2: UNIVERSAL ALL-EVEN-k >= 4 STEP-2 PARITY THEOREM (`r_k(3k - 1) <= 3k - 4`) -/

theorem universal_even_k_upper (m : Nat) (hm : m ≥ 2)
    (A : Nat → Bool) (hA : IsKFree (2 * m) (6 * m - 1) A) :
    countIn (6 * m - 1) A ≤ 6 * m - 4 := by
  have hsum := countIn_add_countOut (6 * m - 1) A
  by_cases hge3 : countOut (6 * m - 1) A ≥ 3
  · omega
  · exfalso
    have hsplit1 : 6 * m - 1 = (2 * m + 2 * m) + (2 * m - 1) := by omega
    have hge2 : countOut (2 * m + 2 * m) A ≥ 2 := by
      have h := countOut_mul_ge (k := 2 * m) (N := 6 * m - 1) (by omega) hA 2 (by omega)
      simpa [Nat.two_mul] using h
    have hle_tot : countOut (6 * m - 1) A ≤ 2 := by omega
    have h_eq_2 : countOut (2 * m + 2 * m) A = 2 := by
      rw [hsplit1, countOut_add] at hle_tot
      omega
    have h_tail_0 : countOut (2 * m - 1) (fun i => A (4 * m + i)) = 0 := by
      rw [hsplit1, countOut_add] at hle_tot
      have hrew : 2 * m + 2 * m = 4 * m := by omega
      rw [hrew] at hle_tot h_eq_2
      omega
    have hB0 : countOut (2 * m) A = 1 := by
      have h := each_block_eq_one (k := 2 * m) (N := 6 * m - 1) (by omega) hA 2 (by omega)
        (by simpa [Nat.two_mul] using h_eq_2) 0 (by omega)
      simpa using h
    have hB1 : countOut (2 * m) (fun j => A (2 * m + j)) = 1 := by
      have h := each_block_eq_one (k := 2 * m) (N := 6 * m - 1) (by omega) hA 2 (by omega)
        (by simpa [Nat.two_mul] using h_eq_2) 1 (by omega)
      simpa [Nat.one_mul] using h
    have hTailTrue : ∀ z, 4 * m ≤ z → z < 6 * m - 1 → A z = true := by
      intro z hz1 hz2
      cases hAz : A z with
      | true => rfl
      | false =>
        have hpos := countOut_pos_of_false (n := 2 * m - 1) (x := z - 4 * m)
          (A := fun i => A (4 * m + i)) (by omega) (by
            have : 4 * m + (z - 4 * m) = z := by omega
            rw [this]; exact hAz)
        omega
    obtain ⟨j1, hj1, hf1⟩ := block_has_false (k := 2 * m) (N := 6 * m - 1) (off := 4 * m - 1)
      (by omega) hA (by omega)
    have h_4m1_false : A (4 * m - 1) = false := by
      by_cases hjz : j1 = 0
      · subst hjz; simpa using hf1
      · have ht := hTailTrue (4 * m - 1 + j1) (by omega) (by omega)
        rw [ht] at hf1; cases hf1
    have hMidTrue : ∀ z, 2 * m ≤ z → z < 4 * m - 1 → A z = true := by
      intro z hz1 hz2
      cases hAz : A z with
      | true => rfl
      | false =>
        have h1 : A (2 * m + (z - 2 * m)) = false := by
          have : 2 * m + (z - 2 * m) = z := by omega
          rw [this]; exact hAz
        have h2 : A (2 * m + (2 * m - 1)) = false := by
          have : 2 * m + (2 * m - 1) = 4 * m - 1 := by omega
          rw [this]; exact h_4m1_false
        have huniq := unique_false_of_countOut_eq_one hB1 (x := z - 2 * m) (y := 2 * m - 1)
          (by omega) (by omega) h1 h2
        omega
    obtain ⟨j0, hj0, hf0⟩ := block_has_false (k := 2 * m) (N := 6 * m - 1) (off := 2 * m - 1)
      (by omega) hA (by omega)
    have h_2m1_false : A (2 * m - 1) = false := by
      by_cases hjz : j0 = 0
      · subst hjz; simpa using hf0
      · have ht := hMidTrue (2 * m - 1 + j0) (by omega) (by omega)
        rw [ht] at hf0; cases hf0
    have hEvenBound : 0 + (2 * m - 1) * 2 < 6 * m - 1 := by omega
    obtain ⟨je, hje, hfe⟩ := hA 0 2 (by omega) hEvenBound
    have hev_val : 0 + je * 2 = 2 * je := by omega
    rw [hev_val] at hfe
    by_cases hlt1 : 2 * je < 2 * m
    · have huniq := unique_false_of_countOut_eq_one hB0 hlt1 (by omega) hfe h_2m1_false
      omega
    · have ht := hMidTrue (2 * je) (by omega) (by omega)
      rw [ht] at hfe; cases hfe

theorem universal_even_k_all_N_upper (m : Nat) (hm : m ≥ 2) (N : Nat)
    (A : Nat → Bool) (hA : IsKFree (2 * m) N A) :
    (6 * m - 1) * countIn N A ≤ (6 * m - 4) * N + (6 * m - 1) * (6 * m - 1) :=
  linear_density_of_base (by omega) (universal_even_k_upper m hm) N A hA

/-! ## SECTION 3: VERIFIED PURE-KERNEL BRANCH-AND-BOUND CERTIFICATE ENGINE (`0` AXIOMS!) -/

def hasBit (mask x : Nat) : Bool := (mask >>> x) &&& 1 == 1
def setBit (mask x : Nat) : Nat := mask ||| (1 <<< x)

def apMaskGo (a d : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc => apMaskGo a d j (acc ||| (1 <<< (a + j * d)))

def apMask (k a d : Nat) : Nat := apMaskGo a d k 0

inductive Cert where
  | contra (a d : Nat)
  | tooManyOut
  | pack (aps : List (Nat × Nat))
  | unit (x a d : Nat) (next : Cert)
  | branch (x : Nat) (tIn tOut : Cert)

def checkAPIn (k N inM a d : Nat) : Bool :=
  d > 0 && a + (k - 1) * d < N &&
  (List.range k).all (fun j => hasBit inM (a + j * d))

def checkUnitAP (k N inM x a d : Nat) : Bool :=
  d > 0 && a + (k - 1) * d < N &&
  (List.range k).any (fun j => a + j * d == x) &&
  (List.range k).all (fun j => a + j * d == x || hasBit inM (a + j * d))

def checkPack (k N outM : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (a, d) :: rest, used =>
    let m := apMask k a d
    d > 0 && a + (k - 1) * d < N &&
    (m &&& outM == 0) &&
    (m &&& used == 0) &&
    checkPack k N outM rest (used ||| m)

def verifyCert (k N kMaxOut : Nat) : Nat → Nat → Nat → Cert → Bool
  | inM, _, _, .contra a d => checkAPIn k N inM a d
  | _, _, outCnt, .tooManyOut => outCnt > kMaxOut
  | _, outM, outCnt, .pack aps =>
    outCnt + aps.length > kMaxOut && checkPack k N outM aps 0
  | inM, outM, outCnt, .unit x a d next =>
    x < N && !hasBit inM x && !hasBit outM x &&
    checkUnitAP k N inM x a d &&
    verifyCert k N kMaxOut inM (setBit outM x) (outCnt + 1) next
  | inM, outM, outCnt, .branch x tIn tOut =>
    x < N && !hasBit inM x && !hasBit outM x &&
    verifyCert k N kMaxOut (setBit inM x) outM outCnt tIn &&
    verifyCert k N kMaxOut inM (setBit outM x) (outCnt + 1) tOut

def MaskValid (N : Nat) (A : Nat → Bool) (inM outM outCnt : Nat) : Prop :=
  (∀ x, hasBit inM x = true → x < N ∧ A x = true) ∧
  (∀ x, hasBit outM x = true → x < N ∧ A x = false) ∧
  (outCnt = countIn N (fun x => hasBit outM x))

theorem hasBit_zero (x : Nat) : hasBit 0 x = false := by simp [hasBit]

theorem hasBit_or (m1 m2 x : Nat) : hasBit (m1 ||| m2) x = (hasBit m1 x || hasBit m2 x) := by
  unfold hasBit
  have h1 : ((m1 ||| m2) >>> x) &&& 1 = ((m1 >>> x) &&& 1) ||| ((m2 >>> x) &&& 1) := by
    rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
  rw [h1]
  have b1 : (m1 >>> x) &&& 1 = 0 ∨ (m1 >>> x) &&& 1 = 1 := by
    have : (m1 >>> x) &&& 1 ≤ 1 := Nat.and_le_right; omega
  have b2 : (m2 >>> x) &&& 1 = 0 ∨ (m2 >>> x) &&& 1 = 1 := by
    have : (m2 >>> x) &&& 1 ≤ 1 := Nat.and_le_right; omega
  rcases b1 with h1a | h1b <;> rcases b2 with h2a | h2b <;> simp_all

theorem hasBit_and (m1 m2 x : Nat) : hasBit (m1 &&& m2) x = (hasBit m1 x && hasBit m2 x) := by
  unfold hasBit
  have h1 : ((m1 &&& m2) >>> x) &&& 1 = ((m1 >>> x) &&& 1) &&& ((m2 >>> x) &&& 1) := by
    rw [Nat.shiftRight_and_distrib]
    have ha : (m1 >>> x) &&& (m2 >>> x) &&& 1 = ((m1 >>> x) &&& 1) &&& ((m2 >>> x) &&& 1) := by
      have : (1 : Nat) &&& 1 = 1 := rfl
      calc (m1 >>> x) &&& (m2 >>> x) &&& 1
          = (m1 >>> x) &&& ((m2 >>> x) &&& (1 &&& 1)) := by rw [this, Nat.and_assoc]
        _ = (m1 >>> x) &&& (1 &&& ((m2 >>> x) &&& 1)) := by
            congr 1; rw [← Nat.and_assoc, Nat.and_comm (m2 >>> x) 1, Nat.and_assoc, Nat.and_comm 1 (m2 >>> x)]
        _ = ((m1 >>> x) &&& 1) &&& ((m2 >>> x) &&& 1) := (Nat.and_assoc _ _ _).symm
    exact ha
  rw [h1]
  have b1 : (m1 >>> x) &&& 1 = 0 ∨ (m1 >>> x) &&& 1 = 1 := by
    have : (m1 >>> x) &&& 1 ≤ 1 := Nat.and_le_right; omega
  have b2 : (m2 >>> x) &&& 1 = 0 ∨ (m2 >>> x) &&& 1 = 1 := by
    have : (m2 >>> x) &&& 1 ≤ 1 := Nat.and_le_right; omega
  rcases b1 with h1a | h1b <;> rcases b2 with h2a | h2b <;> simp_all

theorem hasBit_one_shiftLeft (y x : Nat) : hasBit (1 <<< y) x = (x == y) := by
  unfold hasBit
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  by_cases hxy : x = y
  · subst hxy
    rw [Nat.shiftRight_eq_div_pow, Nat.div_self (Nat.two_pow_pos x)]
    simp
  · have hne : (x == y) = false := by simp [hxy]
    rw [hne]
    rw [Nat.shiftRight_eq_div_pow]
    by_cases hlt : y < x
    · have : 2 ^ y < 2 ^ x := Nat.pow_lt_pow_right (by omega) hlt
      rw [Nat.div_eq_of_lt this]; rfl
    · have hgt : x < y := by omega
      have hdiv : 2 ^ y / 2 ^ x = 2 ^ (y - x) := Nat.pow_div (Nat.le_of_lt hgt) (by omega)
      rw [hdiv]
      have hev : 2 ^ (y - x) = 2 * 2 ^ (y - x - 1) := by
        calc 2 ^ (y - x) = 2 ^ (y - x - 1 + 1) := by congr 1; omega
          _ = 2 ^ (y - x - 1) * 2 := Nat.pow_succ _ _
          _ = 2 * 2 ^ (y - x - 1) := Nat.mul_comm _ _
      rw [hev, Nat.and_one_is_mod, Nat.mul_mod_right]
      rfl

theorem hasBit_setBit (m y x : Nat) : hasBit (setBit m y) x = (hasBit m x || (x == y)) := by
  rw [setBit, hasBit_or, hasBit_one_shiftLeft]

theorem countIn_setBit_of_false {N m y : Nat} (hy : y < N) (h0 : hasBit m y = false) :
    countIn N (fun x => hasBit (setBit m y) x) = countIn N (fun x => hasBit m x) + 1 := by
  induction N with
  | zero => omega
  | succ n ih =>
    simp only [countIn, hasBit_setBit]
    by_cases hyn : y = n
    · subst hyn
      have hsame : ∀ k, k ≤ y → countIn k (fun x => hasBit m x || (x == y)) = countIn k (fun x => hasBit m x) := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k' ihk =>
          intro hle
          simp only [countIn, ihk (by omega)]
          have hne : (k' == y) = false := by simp; omega
          simp [hne]
      rw [hsame y (Nat.le_refl y)]
      simp [h0]
    · have hne : (n == y) = false := by simp; omega
      have hih := ih (by omega)
      simp only [hasBit_setBit] at hih
      simp [hne, hih]
      omega

theorem countIn_le_countOut_of_sub {N : Nat} {P A : Nat → Bool}
    (hSub : ∀ x, x < N → P x = true → A x = false) :
    countIn N P ≤ countOut N A := by
  induction N with
  | zero => simp [countIn, countOut]
  | succ n ih =>
    simp only [countIn, countOut]
    have h1 := ih (fun x hx => hSub x (by omega))
    cases hPn : P n with
    | false =>
      cases A n <;> simp <;> omega
    | true =>
      have hAn := hSub n (by omega) hPn
      simp [hAn]; omega

theorem hasBit_apMaskGo (a d : Nat) : ∀ j acc x,
    hasBit (apMaskGo a d j acc) x = (hasBit acc x || (List.range j).any (fun i => x == a + i * d)) := by
  intro j
  induction j with
  | zero => intro acc x; simp [apMaskGo]
  | succ j' ih =>
    intro acc x
    rw [apMaskGo, ih, hasBit_or, hasBit_one_shiftLeft, List.range_succ, List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    cases hasBit acc x <;> cases (x == a + j' * d) <;> cases ((List.range j').any fun i => x == a + i * d) <;> rfl

theorem hasBit_apMask (k a d x : Nat) :
    hasBit (apMask k a d) x = (List.range k).any (fun j => x == a + j * d) := by
  rw [apMask, hasBit_apMaskGo, hasBit_zero, Bool.false_or]

theorem hasBit_apMask_of_mem {k a d j : Nat} (hj : j < k) :
    hasBit (apMask k a d) (a + j * d) = true := by
  rw [hasBit_apMask, List.any_eq_true]
  exact ⟨j, List.mem_range.mpr hj, by simp⟩

theorem disjoint_bits_of_and_eq_zero {m1 m2 x : Nat} (h : (m1 &&& m2 == 0) = true)
    (h1 : hasBit m1 x = true) : hasBit m2 x = false := by
  have h0 : m1 &&& m2 = 0 := beq_iff_eq.mp h
  have hb := hasBit_and m1 m2 x
  rw [h0, hasBit_zero, h1, Bool.true_and] at hb
  exact hb.symm

theorem and_one_shiftLeft_eq_zero_of_hasBit_false {m y : Nat} (h : hasBit m y = false) :
    m &&& (1 <<< y) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft]
  by_cases hiy : i = y
  · subst hiy
    have htb : m.testBit i = false := by
      unfold hasBit at h
      simp only [beq_eq_false_iff_ne] at h
      have hle : (m >>> i) &&& 1 ≤ 1 := Nat.and_le_right
      have h0 : (m >>> i) &&& 1 = 0 := by omega
      rw [Nat.testBit, Nat.and_comm 1, h0]; rfl
    simp [htb]
  · by_cases hge : i ≥ y
    · have htb : Nat.testBit 1 (i - y) = false := by
        cases hsub : i - y with
        | zero => omega
        | succ t =>
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hgt1 : 1 < 2 ^ (t + 1) := by
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.div_eq_of_lt hgt1]
          rfl
      simp [hge, htb]
    · simp [hge]

theorem checkPack_setBit_of_used {k N outM y : Nat} :
    ∀ aps p, checkPack k N outM aps p = true → hasBit p y = true →
      checkPack k N (setBit outM y) aps p = true := by
  intro aps
  induction aps with
  | nil => intro _ _ _; rfl
  | cons hd tl ih =>
    rcases hd with ⟨a2, d2⟩
    intro p hcp hpy
    simp only [checkPack, Bool.and_eq_true, decide_eq_true_eq] at hcp ⊢
    rcases hcp with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    have h3' : apMask k a2 d2 &&& outM = 0 := beq_iff_eq.mp h3
    have h4' : apMask k a2 d2 &&& p = 0 := beq_iff_eq.mp h4
    have hmy : hasBit (apMask k a2 d2) y = false := by
      have hb := hasBit_and (apMask k a2 d2) p y
      rw [h4', hasBit_zero, hpy, Bool.and_true] at hb
      exact hb.symm
    have hzero : apMask k a2 d2 &&& setBit outM y = 0 := by
      rw [setBit, Nat.and_or_distrib_left, h3', and_one_shiftLeft_eq_zero_of_hasBit_false hmy]
      rfl
    exact ⟨⟨⟨⟨h1, h2⟩, beq_iff_eq.mpr hzero⟩, h4⟩,
      ih (p ||| apMask k a2 d2) h5 (by rw [hasBit_or, hpy]; rfl)⟩

theorem checkPack_sound {k N : Nat} {A : Nat → Bool} (hA : IsKFree k N A) :
    ∀ aps outM used,
      (∀ x, hasBit outM x = true → x < N ∧ A x = false) →
      checkPack k N outM aps used = true →
      ∃ outM',
        (∀ x, hasBit outM' x = true → x < N ∧ A x = false) ∧
        countIn N (fun x => hasBit outM' x) ≥ countIn N (fun x => hasBit outM x) + aps.length := by
  intro aps
  induction aps with
  | nil =>
    intro outM _ hOut _
    exact ⟨outM, hOut, by simp⟩
  | cons hd rest ih =>
    rcases hd with ⟨a, d⟩
    intro outM used hOut hChk
    simp only [checkPack, Bool.and_eq_true, decide_eq_true_eq] at hChk
    rcases hChk with ⟨⟨⟨⟨hd_pos, hbound⟩, hDisjOut⟩, _⟩, hRest⟩
    obtain ⟨j, hj, hAf⟩ := hA a d hd_pos hbound
    let y := a + j * d
    have hy_lt : y < N := by
      have h1 : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hy_in_m : hasBit (apMask k a d) y = true := hasBit_apMask_of_mem hj
    have hy_not_out : hasBit outM y = false := disjoint_bits_of_and_eq_zero hDisjOut hy_in_m
    have hOut2 : ∀ x, hasBit (setBit outM y) x = true → x < N ∧ A x = false := by
      intro x hx
      rw [hasBit_setBit, Bool.or_eq_true, beq_iff_eq] at hx
      rcases hx with h1 | h2
      · exact hOut x h1
      · subst h2; exact ⟨hy_lt, hAf⟩
    have hpy : hasBit (used ||| apMask k a d) y = true := by rw [hasBit_or, hy_in_m, Bool.or_true]
    have hRest2 := checkPack_setBit_of_used rest (used ||| apMask k a d) hRest hpy
    obtain ⟨outM', hOut', hCnt'⟩ := ih (setBit outM y) (used ||| apMask k a d) hOut2 hRest2
    have hStep := countIn_setBit_of_false hy_lt hy_not_out
    exact ⟨outM', hOut', by simp only [List.length_cons]; omega⟩

/-- Main Soundness Theorem for `verifyCert` (pure Lean 4 kernel, ZERO axioms `[]`!):
    If `verifyCert k N kMaxOut inM outM outCnt cert = true`, then NO k-AP-free set `A`
    compatible with `(inM, outM, outCnt)` can have `countOut N A <= kMaxOut`. -/
theorem verifyCert_sound {k N kMaxOut : Nat} {A : Nat → Bool}
    (hA : IsKFree k N A) (hOutBound : countOut N A ≤ kMaxOut) :
    ∀ cert inM outM outCnt,
      MaskValid N A inM outM outCnt →
      verifyCert k N kMaxOut inM outM outCnt cert = true → False := by
  intro cert
  induction cert with
  | contra a d =>
    intro inM outM outCnt hValid hV
    simp only [verifyCert, checkAPIn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hV
    rcases hV with ⟨⟨hd, hlt⟩, hall⟩
    obtain ⟨j, hj, hAf⟩ := hA a d hd hlt
    have hIn : hasBit inM (a + j * d) = true := hall j (List.mem_range.mpr hj)
    have hAt := (hValid.1 (a + j * d) hIn).2
    rw [hAt] at hAf; cases hAf
  | tooManyOut =>
    intro inM outM outCnt hValid hV
    simp only [verifyCert, decide_eq_true_eq] at hV
    have hle : countIn N (fun x => hasBit outM x) ≤ countOut N A :=
      countIn_le_countOut_of_sub (fun x _ hx => (hValid.2.1 x hx).2)
    have heq := hValid.2.2
    omega
  | pack aps =>
    intro inM outM outCnt hValid hV
    simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq] at hV
    rcases hV with ⟨hgt, hpack⟩
    obtain ⟨outM', hOut', hCnt'⟩ := checkPack_sound hA aps outM 0 hValid.2.1 hpack
    have hle : countIn N (fun x => hasBit outM' x) ≤ countOut N A :=
      countIn_le_countOut_of_sub (fun x _ hx => (hOut' x hx).2)
    have heq := hValid.2.2
    omega
  | unit x a d next ih =>
    intro inM outM outCnt hValid hV
    simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hV
    rcases hV with ⟨⟨⟨⟨hx_lt, _⟩, hx_nout⟩, hunit⟩, hnext⟩
    simp only [checkUnitAP, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at hunit
    rcases hunit with ⟨⟨⟨hd, hlt⟩, _⟩, hall⟩
    -- Prove `A x = false`!
    have hAx_false : A x = false := by
      cases hAx : A x with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨j, hj, hAf⟩ := hA a d hd hlt
        have hor := hall j (List.mem_range.mpr hj)
        rw [Bool.or_eq_true, beq_iff_eq] at hor
        rcases hor with heqx | hin
        · rw [heqx, hAx] at hAf; cases hAf
        · have hAt := (hValid.1 (a + j * d) hin).2
          rw [hAt] at hAf; cases hAf
    have hValid2 : MaskValid N A inM (setBit outM x) (outCnt + 1) := by
      refine ⟨hValid.1, ?_, ?_⟩
      · intro z hz
        rw [hasBit_setBit, Bool.or_eq_true, beq_iff_eq] at hz
        rcases hz with h1 | h2
        · exact hValid.2.1 z h1
        · subst h2; exact ⟨hx_lt, hAx_false⟩
      · rw [countIn_setBit_of_false hx_lt hx_nout, hValid.2.2]
    exact ih inM (setBit outM x) (outCnt + 1) hValid2 hnext
  | branch x tIn tOut ihIn ihOut =>
    intro inM outM outCnt hValid hV
    simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hV
    rcases hV with ⟨⟨⟨⟨hx_lt, _⟩, hx_nout⟩, hInV⟩, hOutV⟩
    cases hAx : A x with
    | true =>
      have hValidIn : MaskValid N A (setBit inM x) outM outCnt := by
        refine ⟨?_, hValid.2.1, hValid.2.2⟩
        intro z hz
        rw [hasBit_setBit, Bool.or_eq_true, beq_iff_eq] at hz
        rcases hz with h1 | h2
        · exact hValid.1 z h1
        · subst h2; exact ⟨hx_lt, hAx⟩
      exact ihIn (setBit inM x) outM outCnt hValidIn hInV
    | false =>
      have hValidOut : MaskValid N A inM (setBit outM x) (outCnt + 1) := by
        refine ⟨hValid.1, ?_, ?_⟩
        · intro z hz
          rw [hasBit_setBit, Bool.or_eq_true, beq_iff_eq] at hz
          rcases hz with h1 | h2
          · exact hValid.2.1 z h1
          · subst h2; exact ⟨hx_lt, hAx⟩
        · rw [countIn_setBit_of_false hx_lt hx_nout, hValid.2.2]
      exact ihOut inM (setBit outM x) (outCnt + 1) hValidOut hOutV

/-- Top-level Bridge Theorem: a verified certificate proves `countIn N A <= B` for EVERY k-AP-free `A`! -/
theorem upper_of_verifyCert {k N B : Nat} (cert : Cert)
    (hB : B < N)
    (hV : verifyCert k N (N - B - 1) 0 0 0 cert = true) :
    ∀ A : Nat → Bool, IsKFree k N A → countIn N A ≤ B := by
  intro A hA
  have hsum := countIn_add_countOut N A
  by_cases hle : countIn N A ≤ B
  · exact hle
  · exfalso
    have hOutBound : countOut N A ≤ N - B - 1 := by omega
    have hInit : MaskValid N A 0 0 0 := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx; rw [hasBit_zero] at hx; cases hx
      · intro x hx; rw [hasBit_zero] at hx; cases hx
      · have h0 : ∀ n, countIn n (fun x => hasBit 0 x) = 0 := by
          intro n; induction n with
          | zero => rfl
          | succ m ih =>
            simp only [countIn, ih]
            simp [hasBit_zero]
        exact (h0 N).symm
    exact verifyCert_sound hA hOutBound cert 0 0 0 hInit hV

/-- Explicit finite witness verification for exact lower bounds `countIn N A = B` & `IsKFree k N A`! -/
def listToSet (xs : List Nat) (x : Nat) : Bool := xs.any (fun y => y == x)

def checkKFree (k N : Nat) (A : Nat → Bool) : Bool :=
  (List.range N).all (fun a =>
    (List.range N).all (fun d =>
      if d > 0 && a + (k - 1) * d < N then
        (List.range k).any (fun j => !A (a + j * d))
      else true))

theorem isKFree_of_checkKFree {k N : Nat} {A : Nat → Bool}
    (hk : k ≥ 2) (h : checkKFree k N A = true) : IsKFree k N A := by
  intro a d hd hlt
  have ha : a < N := by omega
  have hdlt : d < N := by
    have : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  unfold checkKFree at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h1
  have h2 := h1 d (List.mem_range.mpr hdlt)
  have hcond : (decide (d > 0) && decide (a + (k - 1) * d < N)) = true := by simp [hd, hlt]
  simp only [hcond, ite_true, List.any_eq_true] at h2
  obtain ⟨j, hj, hnf⟩ := h2
  exact ⟨j, List.mem_range.mp hj, Bool.not_eq_true' _ |>.mp hnf⟩

end KFreeUpperBounds
