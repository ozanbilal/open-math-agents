import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2

/-!
# Erdos 1052: certify the residual z = 157 branch

Extends the previous certificates and removes 157 from the residual set.
Credit: @ozanbilal; builds on @jerryttuyan, @aroth01 and @adammcarter.
-/

set_option maxHeartbeats 4000000

namespace OMA.Z157Scratch

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_pow_mul_pow_of_odd_primes_eq)

/-- Turn a lower bound for prime parents of the form `c * 2^i * z^j - 1`
into the corresponding retained-parent bound.  The numerical hypothesis
`N < c^2` makes every non-core prime factor of the quotient too small to be
the least retained factor. -/
theorem kept_parent_of_parent_form {c z N p : ℕ} (hc : 0 < c) (hNc : N < c * c)
    (hp : p.Prime) (hd : c ∣ p + 1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({z} : Finset ℕ) → r ∣ p + 1 → c ≤ r)
    (hform : ∀ i j : ℕ, (c * (2 ^ i * z ^ j) - 1).Prime →
      N ≤ c * (2 ^ i * z ^ j) - 1) :
    N ≤ p := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hkc : k < c := by
    have hpn : p + 1 ≤ N := by omega
    rw [hk] at hpn
    nlinarith
  have hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = z := by
    intro r hr hr2 hrk
    by_contra hrz
    have hrnot : r ∉ ({z} : Finset ℕ) := by simpa using hrz
    have hle := least r hr hr2 hrnot (by rw [hk]; exact Dvd.dvd.mul_left hrk c)
    have hrle : r ≤ k := Nat.le_of_dvd (Nat.zero_lt_of_ne_zero hk0) hrk
    omega
  obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq hk0 hall
  rw [hij] at hk
  have hpe : p = c * (2 ^ i * z ^ j) - 1 := by omega
  have hN := hform i j (hpe ▸ hp)
  omega

theorem lowLeaves157 {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    (hp : (2 ^ k * 157 - 1).Prime) :
    2 ^ k * 157 - 1 = 313 ∨ 2 ^ k * 157 - 1 = 5023 := by
  interval_cases k <;> first | (norm_num at hp; done) | norm_num

theorem parent313_z157 {i j : ℕ}
    (hp : (313 * (2 ^ i * 157 ^ j) - 1).Prime) :
    2503 ≤ 313 * (2 ^ i * 157 ^ j) - 1 := by
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero, mul_one] at hp ⊢
    have hi3 : 3 ≤ i := by
      by_contra hi
      have hi' : i < 3 := by omega
      interval_cases i <;> norm_num at hp
    have hpow : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi3
    norm_num at hpow ⊢
    omega
  · have hzj : 157 ≤ 157 ^ j := Nat.le_self_pow hj 157
    by_cases hi : i = 0
    · subst i
      simp only [pow_zero, one_mul] at hp ⊢
      have hodd : (313 * 157 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod]
        norm_num
      rcases hp.eq_two_or_odd with h2 | h2 <;> omega
    · have hi1 : 1 ≤ i := by omega
      have h2i : 2 ≤ 2 ^ i :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hi1)
      have hmul : 2 * 157 ≤ 2 ^ i * 157 ^ j := Nat.mul_le_mul h2i hzj
      omega

theorem parent5023_z157 {i j : ℕ}
    (hp : (5023 * (2 ^ i * 157 ^ j) - 1).Prime) :
    1577221 ≤ 5023 * (2 ^ i * 157 ^ j) - 1 := by
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero, mul_one] at hp ⊢
    have hi9 : 9 ≤ i := by
      by_contra hi
      have hi' : i < 9 := by omega
      interval_cases i <;> norm_num at hp
    have hpow : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi9
    norm_num at hpow ⊢
    omega
  · have hzj : 157 ≤ 157 ^ j := Nat.le_self_pow hj 157
    by_cases hi : i = 0
    · subst i
      simp only [pow_zero, one_mul] at hp ⊢
      have hodd : (5023 * 157 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod]
        norm_num
      rcases hp.eq_two_or_odd with h2 | h2 <;> omega
    · have hi1 : 1 ≤ i := by omega
      by_cases hi1eq : i = 1
      · subst i
        by_cases hj1 : j = 1
        · subst j
          norm_num
        · have hzj2 : 157 ^ 2 ≤ 157 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at hzj2 ⊢
          omega
      · have hi2 : 2 ≤ i := by omega
        have h2i : 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hi2
        have hmul : 4 * 157 ≤ 2 ^ i * 157 ^ j := Nat.mul_le_mul h2i hzj
        omega

theorem parent2503_z157 {i j : ℕ}
    (hp : (2503 * (2 ^ i * 157 ^ j) - 1).Prime) :
    20023 ≤ 2503 * (2 ^ i * 157 ^ j) - 1 := by
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero, mul_one] at hp ⊢
    have hi3 : 3 ≤ i := by
      by_contra hi
      have hi' : i < 3 := by omega
      interval_cases i <;> norm_num at hp
    have hpow : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi3
    norm_num at hpow ⊢
    omega
  · have hzj : 157 ≤ 157 ^ j := Nat.le_self_pow hj 157
    by_cases hi : i = 0
    · subst i
      simp only [pow_zero, one_mul] at hp ⊢
      have hodd : (2503 * 157 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod]
        norm_num
      rcases hp.eq_two_or_odd with h2 | h2 <;> omega
    · have hi1 : 1 ≤ i := by omega
      have h2i : 2 ≤ 2 ^ i :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hi1)
      have hmul : 2 * 157 ≤ 2 ^ i * 157 ^ j := Nat.mul_le_mul h2i hzj
      omega

theorem parent20023_z157 {i j : ℕ}
    (hp : (20023 * (2 ^ i * 157 ^ j) - 1).Prime) :
    160183 ≤ 20023 * (2 ^ i * 157 ^ j) - 1 := by
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero, mul_one] at hp ⊢
    have hi3 : 3 ≤ i := by
      by_contra hi
      have hi' : i < 3 := by omega
      interval_cases i <;> norm_num at hp
    have hpow : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi3
    norm_num at hpow ⊢
    omega
  · have hzj : 157 ≤ 157 ^ j := Nat.le_self_pow hj 157
    by_cases hi : i = 0
    · subst i
      simp only [pow_zero, one_mul] at hp ⊢
      have hodd : (20023 * 157 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod]
        norm_num
      rcases hp.eq_two_or_odd with h2 | h2 <;> omega
    · have hi1 : 1 ≤ i := by omega
      have h2i : 2 ≤ 2 ^ i :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hi1)
      have hmul : 2 * 157 ≤ 2 ^ i * 157 ^ j := Nat.mul_le_mul h2i hzj
      omega

theorem parent823_z157 {i j : ℕ}
    (hp : (823 * (2 ^ i * 157 ^ j) - 1).Prime) :
    258421 ≤ 823 * (2 ^ i * 157 ^ j) - 1 := by
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero, mul_one] at hp ⊢
    have hi9 : 9 ≤ i := by
      by_contra hi
      have hi' : i < 9 := by omega
      interval_cases i <;> norm_num at hp
    have hpow : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi9
    norm_num at hpow ⊢
    omega
  · have hzj : 157 ≤ 157 ^ j := Nat.le_self_pow hj 157
    by_cases hi : i = 0
    · subst i
      simp only [pow_zero, one_mul] at hp ⊢
      have hodd : (823 * 157 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod]
        norm_num
      rcases hp.eq_two_or_odd with h2 | h2 <;> omega
    · have hi1 : 1 ≤ i := by omega
      have h2i : 2 ≤ 2 ^ i :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hi1)
      have hmul : 2 * 157 ≤ 2 ^ i * 157 ^ j := Nat.mul_le_mul h2i hzj
      omega

theorem parent16381_z157 {i j : ℕ}
    (hp : (16381 * (2 ^ i * 157 ^ j) - 1).Prime) :
    33548287 ≤ 16381 * (2 ^ i * 157 ^ j) - 1 := by
  by_cases hj0 : j = 0
  · subst j
    simp only [pow_zero, mul_one] at hp ⊢
    have hi11 : 11 ≤ i := by
      by_contra hi
      have hi' : i < 11 := by omega
      interval_cases i <;> norm_num at hp
    have hpow : 2 ^ 11 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi11
    norm_num at hpow ⊢
    omega
  · by_cases hj1 : j = 1
    · subst j
      simp only [pow_one] at hp ⊢
      by_cases hi0 : i = 0
      · subst i
        norm_num at hp
      · have hi4 : 4 ≤ i := by
          by_contra hi
          have hi' : i < 4 := by omega
          interval_cases i <;> norm_num at hp
        have hpow : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi4
        norm_num at hpow ⊢
        omega
    · have hj2 : 2 ≤ j := by omega
      have hzj : 157 ^ 2 ≤ 157 ^ j := Nat.pow_le_pow_right (by norm_num) hj2
      by_cases hi0 : i = 0
      · subst i
        simp only [pow_zero, one_mul] at hp ⊢
        have hodd : (16381 * 157 ^ j) % 2 = 1 := by
          rw [Nat.mul_mod, Nat.pow_mod]
          norm_num
        rcases hp.eq_two_or_odd with h2 | h2 <;> omega
      · have hi1 : 1 ≤ i := by omega
        have h2i : 2 ≤ 2 ^ i :=
          le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hi1)
        have hmul : 2 * 157 ^ 2 ≤ 2 ^ i * 157 ^ j := Nat.mul_le_mul h2i hzj
        norm_num at hmul ⊢
        omega

theorem kept_parent_313_z157 {p : ℕ} (hp : p.Prime) (hd : 313 ∣ p + 1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({157} : Finset ℕ) → r ∣ p + 1 → 313 ≤ r) :
    2503 ≤ p :=
  kept_parent_of_parent_form (by norm_num) (by norm_num) hp hd least
    (fun i j h => parent313_z157 h)

theorem kept_parent_2503_z157 {p : ℕ} (hp : p.Prime) (hd : 2503 ∣ p + 1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({157} : Finset ℕ) → r ∣ p + 1 → 2503 ≤ r) :
    20023 ≤ p :=
  kept_parent_of_parent_form (by norm_num) (by norm_num) hp hd least
    (fun i j h => parent2503_z157 h)

theorem kept_parent_20023_z157 {p : ℕ} (hp : p.Prime) (hd : 20023 ∣ p + 1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({157} : Finset ℕ) → r ∣ p + 1 → 20023 ≤ r) :
    160183 ≤ p :=
  kept_parent_of_parent_form (by norm_num) (by norm_num) hp hd least
    (fun i j h => parent20023_z157 h)

theorem kept_parent_5023_z157 {p : ℕ} (hp : p.Prime) (hd : 5023 ∣ p + 1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({157} : Finset ℕ) → r ∣ p + 1 → 5023 ≤ r) :
    1577221 ≤ p :=
  kept_parent_of_parent_form (by norm_num) (by norm_num) hp hd least
    (fun i j h => parent5023_z157 h)

theorem kept_parent_823_z157 {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({157} : Finset ℕ) → r ∣ p + 1 → 823 ≤ r) :
    258421 ≤ p :=
  kept_parent_of_parent_form (by norm_num) (by norm_num) hp hd least
    (fun i j h => parent823_z157 h)

theorem kept_parent_16381_z157 {p : ℕ} (hp : p.Prime) (hd : 16381 ∣ p + 1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({157} : Finset ℕ) → r ∣ p + 1 → 16381 ≤ r) :
    33548287 ≤ p :=
  kept_parent_of_parent_form (by norm_num) (by norm_num) hp hd least
    (fun i j h => parent16381_z157 h)

theorem kept_parent_8191_z157 {p : ℕ} (hp : p.Prime) (hd : 8191 ∣ p + 1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({157} : Finset ℕ) → r ∣ p + 1 → 8191 ≤ r)
    (hne : p ≠ 16381) : 262111 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hk32 : k < 32 := by omega
  have hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 157 := by
    intro r hr hr2 hrk
    by_contra hr157
    have hrnot : r ∉ ({157} : Finset ℕ) := by simpa using hr157
    have hle := least r hr hr2 hrnot (by rw [hk]; exact Dvd.dvd.mul_left hrk 8191)
    have hrle : r ≤ k := Nat.le_of_dvd (Nat.zero_lt_of_ne_zero hk0) hrk
    omega
  obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq hk0 hall
  have hj0 : j = 0 := by
    by_contra hj
    have hpw : 157 ≤ 157 ^ j := Nat.le_self_pow hj 157
    have hi1 : 1 ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    rw [hij] at hk32
    nlinarith
  subst j
  simp only [pow_zero, mul_one] at hij
  have hi5 : i < 5 := by
    by_contra hi
    have hpw : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain rfl : p = 8191 * 2 ^ i - 1 := by omega
  interval_cases i <;> first | (norm_num at hp; done) | (norm_num at hne)

/-- Apart from the exact child `20023 = 2503 * 2^3 - 1`, every prime
parent of `2503` in the `{2,157}` tree lies beyond the universal square
cutoff `2 * 2503 * 2504 - 1`. -/
theorem parent2503_z157_far {i j : ℕ}
    (hp : (2503 * (2 ^ i * 157 ^ j) - 1).Prime)
    (hne : 2503 * (2 ^ i * 157 ^ j) - 1 ≠ 20023) :
    12535023 ≤ 2503 * (2 ^ i * 157 ^ j) - 1 := by
  by_cases hj0 : j = 0
  · subst j
    simp only [pow_zero, mul_one] at hp hne ⊢
    have hi13 : 13 ≤ i := by
      by_contra hi
      have hi' : i < 13 := by omega
      interval_cases i <;> first | (norm_num at hp; done) | norm_num at hne
    have hpow : 2 ^ 13 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi13
    norm_num at hpow ⊢
    omega
  · by_cases hj1 : j = 1
    · subst j
      simp only [pow_one] at hp ⊢
      have hi5 : 5 ≤ i := by
        by_contra hi
        have hi' : i < 5 := by omega
        interval_cases i <;> norm_num at hp
      have hpow : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi5
      norm_num at hpow ⊢
      omega
    · have hj2 : 2 ≤ j := by omega
      have hzj : 157 ^ 2 ≤ 157 ^ j := Nat.pow_le_pow_right (by norm_num) hj2
      by_cases hi0 : i = 0
      · subst i
        simp only [pow_zero, one_mul] at hp ⊢
        have hodd : (2503 * 157 ^ j) % 2 = 1 := by
          rw [Nat.mul_mod, Nat.pow_mod]
          norm_num
        rcases hp.eq_two_or_odd with h2 | h2 <;> omega
      · have hi1 : 1 ≤ i := by omega
        have h2i : 2 ≤ 2 ^ i :=
          le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hi1)
        have hmul : 2 * 157 ^ 2 ≤ 2 ^ i * 157 ^ j := Nat.mul_le_mul h2i hzj
        norm_num at hmul ⊢
        omega

/-- The `313` branch has the exact child `2503`; the next possible prime
parent is at least `40063 = 313 * 2^7 - 1`. -/
theorem parent313_z157_far {i j : ℕ}
    (hp : (313 * (2 ^ i * 157 ^ j) - 1).Prime)
    (hne : 313 * (2 ^ i * 157 ^ j) - 1 ≠ 2503) :
    40063 ≤ 313 * (2 ^ i * 157 ^ j) - 1 := by
  by_cases hj0 : j = 0
  · subst j
    simp only [pow_zero, mul_one] at hp hne ⊢
    have hi7 : 7 ≤ i := by
      by_contra hi
      have hi' : i < 7 := by omega
      interval_cases i <;> first | (norm_num at hp; done) | norm_num at hne
    have hpow : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi7
    norm_num at hpow ⊢
    omega
  · have hzj : 157 ≤ 157 ^ j := Nat.le_self_pow hj0 157
    by_cases hi0 : i = 0
    · subst i
      simp only [pow_zero, one_mul] at hp ⊢
      have hodd : (313 * 157 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod]
        norm_num
      rcases hp.eq_two_or_odd with h2 | h2 <;> omega
    · have hi1 : 1 ≤ i := by omega
      have h2i : 2 ≤ 2 ^ i :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hi1)
      have hmul : 2 * 157 ≤ 2 ^ i * 157 ^ j := Nat.mul_le_mul h2i hzj
      norm_num at hmul ⊢
      omega

/-- Exact endpoint check for the hard `13,103 ∈ P`, `31,127 ∉ P` case.
All displayed factors are the weights certified by the parent-chain lemmas above. -/
theorem z157_hard_numeric_close :
    (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 157 ^ 3 : ℕ) : ℚ) / ((157 ^ 3 : ℕ) : ℚ)) *
      (8 / 5) * (8 / 7) * (14 / 13) * (104 / 103) *
      (824 / 823) * (258422 / 258420) *
      (314 / 313) * (2504 / 2503) * (20024 / 20023) * (160184 / 160182) *
      (5024 / 5023) * (1577222 / 1577220) *
      (8192 / 8191) * (16382 / 16381) * (33548288 / 33548286) *
      (32768 / 32767) *
      ((157 : ℚ) ^ 2 / ((157 : ℚ) ^ 2 - 3)) *
      (((2 ^ 5 * 157 : ℕ) : ℚ) / (((2 ^ 5 * 157 : ℕ) : ℚ) - 2)) < 2 := by
  norm_num

end OMA.Z157Scratch

namespace OMA.Extra823137

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen mersenne_bound two_pow_of_no_odd_prime one_add_le_B B_nonneg kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound tail_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-- Every prime whose successor is divisible by 823 is at least 3291.
The only smaller candidates are 822, 1645 and 2468, all composite. -/
theorem nx823 {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1) : 3291 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk4 : k < 4 := by omega
  obtain rfl : p = 823 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

/-- For z at least 37, the least-factor condition sharpens the retained-parent
bound above 823 from 3291 to 52671. -/
theorem kept_parent_823 {p z : ℕ} (hz : 37 ≤ z) (hp : p.Prime) (hd : 823 ∣ p + 1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({z} : Finset ℕ) → r ∣ p + 1 → 823 ≤ r) :
    52671 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hk64 : k < 64 := by omega
  obtain rfl : p = 823 * k - 1 := by omega
  interval_cases k <;> first
    | omega
    | (norm_num at hp; done)
    | (have := least 3 (by norm_num) (by decide) (by simp; omega) (by decide); omega)
    | (have := least 5 (by norm_num) (by decide) (by simp; omega) (by decide); omega)
    | (have := least 7 (by norm_num) (by decide) (by simp; omega) (by decide); omega)
    | (have := least 11 (by norm_num) (by decide) (by simp; omega) (by decide); omega)
    | (have := least 13 (by norm_num) (by decide) (by simp; omega) (by decide); omega)
    | (have := least 17 (by norm_num) (by decide) (by simp; omega) (by decide); omega)
    | (have := least 19 (by norm_num) (by decide) (by simp; omega) (by decide); omega)
    | (have := least 23 (by norm_num) (by decide) (by simp; omega) (by decide); omega)
    | (have := least 29 (by norm_num) (by decide) (by simp; omega) (by decide); omega)
    | (have := least 31 (by norm_num) (by decide) (by simp; omega) (by decide); omega)

/-- A kept parent of 103 is either 823 or at least 1647.
Below 1647 the only other prime candidate is 617, but 3 divides 618,
so 103 cannot be its least non-core odd factor when z is at least 17. -/
theorem nx103_extra {z p : ℕ} (hz : 17 ≤ z) (hp : p.Prime)
    (hd : 103 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) →
      c' ∣ p + 1 → 103 ≤ c') :
    p = 823 ∨ 1647 ≤ p := by
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk16 : k < 16 := by omega
  obtain rfl : p = 103 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) h3z (by decide); omega)



theorem table_master_q823 {m e z q0 Nq N823 : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz17 : 17 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hzP : z ∉ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (b7 b13 b31 b61 b103 b127 b823 : ℚ)
    (h7 : 1 ≤ b7 ∧ (7 ∈ P → 8 / 7 ≤ b7 ∧ b7 ≤ 4 / 3 ∧ (b7 = 4 / 3 ∨ (∀ p ∈ P, ¬ 7 ∣ p + 1) ∨
      (13 ∈ P ∧ 8 / 7 * b13 ≤ b7) ∨ (13 ∉ P ∧ 8 / 7 * (182 / 180) ≤ b7))))
    (h13 : 1 ≤ b13 ∧ (13 ∈ P → 14 / 13 ≤ b13 ∧ b13 ≤ 7 / 6 ∧ (b13 = 7 / 6 ∨
      (∀ p ∈ P, ¬ 13 ∣ p + 1) ∨ (103 ∈ P ∧ 14 / 13 * b103 ≤ b13) ∨
      (103 ∉ P ∧ 14 / 13 * (884 / 882) ≤ b13))))
    (h31 : 1 ≤ b31 ∧ (31 ∈ P → 32 / 31 ≤ b31 ∧ b31 ≤ 16 / 15 ∧ (b31 = 16 / 15 ∨
      (∀ p ∈ P, ¬ 31 ∣ p + 1) ∨ (61 ∈ P ∧ 32 / 31 * b61 ≤ b31) ∨
      (61 ∉ P ∧ 32 / 31 * (992 / 990) ≤ b31))))
    (h61 : 1 ≤ b61 ∧ (61 ∈ P → 62 / 61 ≤ b61 ∧ b61 ≤ 31 / 30 ∧ (b61 = 31 / 30 ∨
      (∀ p ∈ P, ¬ 61 ∣ p + 1) ∨ 62 / 61 * (488 / 486) ≤ b61)))
    (h103 : 1 ≤ b103 ∧ (103 ∈ P → 104 / 103 ≤ b103 ∧ b103 ≤ 52 / 51 ∧ (b103 = 52 / 51 ∨
      (∀ p ∈ P, ¬ 103 ∣ p + 1) ∨ 104 / 103 * b823 ≤ b103)))
    (h127 : 1 ≤ b127 ∧ (127 ∈ P → 128 / 127 ≤ b127 ∧ b127 ≤ 64 / 63 ∧ (b127 = 64 / 63 ∨
      (∀ p ∈ P, ¬ 127 ∣ p + 1) ∨ 128 / 127 * (4064 / 4062) ≤ b127)))
    (hb823lo : (824 / 823 : ℚ) ≤ b823)
    (hb823B : b823 ≤ (824 / 822 : ℚ))
    (hN8232 : 2 ≤ N823)
    (hfar823 : ∀ p : ℕ, p.Prime → 823 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 823 ≤ c') →
      N823 ≤ p)
    (hb823step : (824 / 823 : ℚ) * (((N823 : ℚ) + 1) / ((N823 : ℚ) - 1)) ≤ b823)
    (hq823 : q0 ≠ 823)
    (hq0 : 128 ≤ q0) (hq0p : q0.Prime) (bq : ℚ) (hbqlo : 1 + 1 / (q0 : ℚ) ≤ bq)
    (hbqB : bq ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1)) (hNq2 : 2 ≤ Nq)
    (hNq : Nq + 1 ≤ 2 * q0 * (q0 + 1))
    (hfar : ∀ i j : ℕ, (q0 * (2 ^ i * z ^ j) - 1).Prime → Nq ≤ q0 * (2 ^ i * z ^ j) - 1)
    (hbq : (1 + 1 / (q0 : ℚ)) * (((Nq : ℚ) + 1) / ((Nq : ℚ) - 1)) ≤ bq) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ((8 / 5 * b7 * b31 * b127 * (2048 / 2047)) *
          (bq * ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => ¬ x = q0),
            (((x : ℚ) + 1) / ((x : ℚ) - 1)))) := by
  classical
  have hne : ∀ c : ℕ, c < 128 → c ≠ q0 := fun c hc => by omega
  have hbq1 : (1 : ℚ) ≤ bq := le_trans (by
    have : (0 : ℚ) ≤ 1 / (q0 : ℚ) := by positivity
    linarith) hbqlo
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({z} : Finset ℕ) := fun c hc => by
    rw [Finset.mem_singleton]
    rintro rfl
    exact hzP hc
  obtain ⟨β, hβq, hβ3, hβ5, hβ7, hβ13, hβ31, hβ61, hβ103, hβ127, hβ823, hβ⟩ : ∃ β : ℕ → ℚ, β q0 = bq ∧ β 3 = 8 / 5 ∧
      β 5 = 6 / 5 ∧ β 7 = b7 ∧ β 13 = b13 ∧ β 31 = b31 ∧ β 61 = b61 ∧ β 103 = b103 ∧ β 127 = b127 ∧ β 823 = b823 ∧
      ∀ x : ℕ, x ≠ q0 → x ≠ 3 → x ≠ 5 → x ≠ 7 → x ≠ 13 → x ≠ 31 → x ≠ 61 → x ≠ 103 → x ≠ 127 → x ≠ 823 →
        β x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
    ⟨fun x => if x = q0 then bq else if x = 3 then 8 / 5 else if x = 5 then 6 / 5 else if x = 7 then b7
      else if x = 13 then b13 else if x = 31 then b31 else if x = 61 then b61
      else if x = 103 then b103 else if x = 127 then b127 else if x = 823 then b823 else ((x : ℚ) + 1) / ((x : ℚ) - 1),
      by simp, by simp [hne 3 (by norm_num)], by simp [hne 5 (by norm_num)],
      by simp [hne 7 (by norm_num)], by simp [hne 13 (by norm_num)], by simp [hne 31 (by norm_num)],
      by simp [hne 61 (by norm_num)], by simp [hne 103 (by norm_num)], by simp [hne 127 (by norm_num)],
      by simp [Ne.symm hq823],
      fun x h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => by simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]⟩
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases eq0 : p = q0
    · rw [eq0, hβq]
      exact ⟨hbqlo, hbqB⟩
    by_cases e3 : p = 3
    · subst e3
      rw [hβ3]
      norm_num
    by_cases e5 : p = 5
    · subst e5
      rw [hβ5]
      norm_num
    by_cases e7 : p = 7
    · subst e7
      obtain ⟨hlo, hhi, -⟩ := h7.2 hp
      rw [hβ7]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e13 : p = 13
    · subst e13
      obtain ⟨hlo, hhi, -⟩ := h13.2 hp
      rw [hβ13]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e31 : p = 31
    · subst e31
      obtain ⟨hlo, hhi, -⟩ := h31.2 hp
      rw [hβ31]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e61 : p = 61
    · subst e61
      obtain ⟨hlo, hhi, -⟩ := h61.2 hp
      rw [hβ61]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e103 : p = 103
    · subst e103
      obtain ⟨hlo, hhi, -⟩ := h103.2 hp
      rw [hβ103]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e127 : p = 127
    · subst e127
      obtain ⟨hlo, hhi, -⟩ := h127.2 hp
      rw [hβ127]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e823 : p = 823
    · subst e823
      rw [hβ823]
      exact ⟨le_trans (by norm_num) hb823lo, le_trans hb823B (by norm_num)⟩
    rw [hβ p eq0 e3 e5 e7 e13 e31 e61 e103 e127 e823]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hsp : ∀ c : ℕ, β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      c = q0 ∨ c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 ∨ c = 31 ∨ c = 61 ∨ c = 103 ∨ c = 127 ∨ c = 823 := by
    intro c hc
    by_contra hcon
    push Not at hcon
    rcases hcon with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact hc (hβ c h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne'
    have hpp := (hP p hp).1
    have hwp := (hBd p hp).2
    rcases hsp c hne' with hcq | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd' : q0 ∣ p + 1 := hcq ▸ hd
      have hcP' : q0 ∈ P := hcq ▸ hc
      have hodd : p % 2 = 1 := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
      rw [hcq, hβq]
      rcases kept_parent_form (z := z) hq0p (by omega) hd'
        (F6 q0 hq0p (by omega) (hcz q0 hcP') p hp) hodd
        (fun c' h1 h2 h3 h4 => hcq ▸ hl c' h1 h2 h3 h4) with ⟨i, j, hij⟩ | hbig
      · have hpe : p = q0 * (2 ^ i * z ^ j) - 1 := by omega
        have hN : Nq ≤ p := by
          rw [hpe]
          exact hfar i j (hpe ▸ hpp)
        exact far_step (c := q0) (N := Nq) hNq2 hN hwp hbq
      · exact far_step (c := q0) (N := Nq) hNq2 (by omega) hwp hbq
    · have hp5 : p = 5 :=
        F3 3 Nat.prime_three (by norm_num) (hcz 3 hc) p hp 5 h5P hd (by norm_num)
      rw [hp5, hβ5, hβ3]
      norm_num
    · exact absurd hd (h5c p hp)
    · obtain ⟨-, -, hmenu⟩ := h7.2 hc
      rw [hβ7]
      rcases hmenu with heq | hcl | ⟨hnP, hw⟩ | ⟨hnn, hw⟩
      · exact absurd (by rw [hβ7, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · have hpn : p = 13 :=
          F3 7 (by norm_num) (by norm_num) (hcz 7 hc) p hp 13 hnP hd (by norm_num)
        rw [hpn, hβ13]
        refine le_trans (le_of_eq ?_) hw
        norm_num
      · rcases nx7 hz17 hpp hd (F6 7 (by norm_num) (by norm_num) (hcz 7 hc) p hp) hl with rfl | hfar
        · exact absurd hp hnn
        · exact far_step (c := 7) (N := 181) (by norm_num) hfar hwp
            (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h13.2 hc
      rw [hβ13]
      rcases hmenu with heq | hcl | ⟨hnP, hw⟩ | ⟨hnn, hw⟩
      · exact absurd (by rw [hβ13, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · have hpn : p = 103 :=
          F3 13 (by norm_num) (by norm_num) (hcz 13 hc) p hp 103 hnP hd (by norm_num)
        rw [hpn, hβ103]
        refine le_trans (le_of_eq ?_) hw
        norm_num
      · rcases nx13 hz17 hpp hd (F6 13 (by norm_num) (by norm_num) (hcz 13 hc) p hp) hl with rfl | hfar
        · exact absurd hp hnn
        · exact far_step (c := 13) (N := 883) (by norm_num) hfar hwp
            (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h31.2 hc
      rw [hβ31]
      rcases hmenu with heq | hcl | ⟨hnP, hw⟩ | ⟨hnn, hw⟩
      · exact absurd (by rw [hβ31, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · have hpn : p = 61 :=
          F3 31 (by norm_num) (by norm_num) (hcz 31 hc) p hp 61 hnP hd (by norm_num)
        rw [hpn, hβ61]
        refine le_trans (le_of_eq ?_) hw
        norm_num
      · rcases nx31 hz17 hpp hd hl with rfl | hfar
        · exact absurd hp hnn
        · exact far_step (c := 31) (N := 991) (by norm_num) hfar hwp
            (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h61.2 hc
      rw [hβ61]
      rcases hmenu with heq | hcl | hw
      · exact absurd (by rw [hβ61, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · exact far_step (c := 61) (N := 487) (by norm_num) (nx61 hpp hd) hwp
          (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h103.2 hc
      rw [hβ103]
      rcases hmenu with heq | hcl | hw
      · exact absurd (by rw [hβ103, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · rcases nx103_extra hz17 hpp hd hl with hpe | hfar103
        · rw [hpe, hβ823]
          exact le_trans (le_of_eq (by norm_num)) hw
        · apply far_step (c := 103) (N := 1647) (by norm_num) hfar103 hwp
          calc (1 + 1 / (103 : ℚ)) * (((1647 : ℚ) + 1) / ((1647 : ℚ) - 1))
              = (104 / 103) * (824 / 823) := by norm_num
            _ ≤ (104 / 103) * b823 := mul_le_mul_of_nonneg_left hb823lo (by norm_num)
            _ ≤ b103 := hw
    · obtain ⟨-, -, hmenu⟩ := h127.2 hc
      rw [hβ127]
      rcases hmenu with heq | hcl | hw
      · exact absurd (by rw [hβ127, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · exact far_step (c := 127) (N := 4063) (by norm_num) (nx127 hz17 hpp hd hl) hwp
          (le_trans (le_of_eq (by norm_num)) hw)
    · rw [hβ823]
      apply far_step (c := 823) (N := N823) hN8232 (hfar823 p hpp hd hl) hwp
      exact le_trans (le_of_eq (by norm_num)) hb823step
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  refine ⟨L, hLP, hleaf, ?_⟩
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro x hx
      exact (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨hpos x hxL, hBq x hxL⟩
    · rw [hβ3, hβ7, hβ31, hβ127]
      exact ⟨by norm_num, h7.1, h31.1, h127.1⟩
  rw [hβ3, hβ7, hβ31, hβ127] at hM
  have hq0leaf : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x = q0), β x ≤ bq := by
    have hsub : (L.filter (fun x => z ∣ x + 1)).filter (fun x => x = q0) ⊆ ({q0} : Finset ℕ) :=
      fun x hx => by
        rw [Finset.mem_singleton]
        exact (Finset.mem_filter.mp hx).2
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (fun x hx _ => by
        rw [Finset.mem_singleton.mp hx, hβq]
        exact hbq1)
    rwa [Finset.prod_singleton, hβq] at h
  have hrest : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => ¬ x = q0), β x ≤
      ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => ¬ x = q0),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
  have hZ : ∏ x ∈ L.filter (fun x => z ∣ x + 1), β x ≤ bq *
      ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => ¬ x = q0),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => z ∣ x + 1))
      (fun x => x = q0) β]
    exact mul_le_mul hq0leaf hrest (Finset.prod_nonneg fun x hx =>
      (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le) (by linarith)
  have hX : ∏ x ∈ L, β x ≤ (8 / 5 * b7 * b31 * b127 * (2048 / 2047)) *
      (bq * ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => ¬ x = q0),
        (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by
        have := h7.1
        have := h31.1
        have := h127.1
        positivity)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))


set_option maxHeartbeats 4000000 in
theorem table_master_q823_m8191 {m e z q0 Nq N823 N1831 N8191 N16381 : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz17 : 17 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hzP : z ∉ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (b7 b13 b31 b61 b103 b127 b823 b1831 b8191 b16381 : ℚ)
    (h7 : 1 ≤ b7 ∧ (7 ∈ P → 8 / 7 ≤ b7 ∧ b7 ≤ 4 / 3 ∧ (b7 = 4 / 3 ∨ (∀ p ∈ P, ¬ 7 ∣ p + 1) ∨
      (13 ∈ P ∧ 8 / 7 * b13 ≤ b7) ∨ (13 ∉ P ∧ 8 / 7 * (182 / 180) ≤ b7))))
    (h13 : 1 ≤ b13 ∧ (13 ∈ P → 14 / 13 ≤ b13 ∧ b13 ≤ 7 / 6 ∧ (b13 = 7 / 6 ∨
      (∀ p ∈ P, ¬ 13 ∣ p + 1) ∨ (103 ∈ P ∧ 14 / 13 * b103 ≤ b13) ∨
      (103 ∉ P ∧ 14 / 13 * (884 / 882) ≤ b13))))
    (h31 : 1 ≤ b31 ∧ (31 ∈ P → 32 / 31 ≤ b31 ∧ b31 ≤ 16 / 15 ∧ (b31 = 16 / 15 ∨
      (∀ p ∈ P, ¬ 31 ∣ p + 1) ∨ (61 ∈ P ∧ 32 / 31 * b61 ≤ b31) ∨
      (61 ∉ P ∧ 32 / 31 * (992 / 990) ≤ b31))))
    (h61 : 1 ≤ b61 ∧ (61 ∈ P → 62 / 61 ≤ b61 ∧ b61 ≤ 31 / 30 ∧ (b61 = 31 / 30 ∨
      (∀ p ∈ P, ¬ 61 ∣ p + 1) ∨ 62 / 61 * (488 / 486) ≤ b61)))
    (h103 : 1 ≤ b103 ∧ (103 ∈ P → 104 / 103 ≤ b103 ∧ b103 ≤ 52 / 51 ∧ (b103 = 52 / 51 ∨
      (∀ p ∈ P, ¬ 103 ∣ p + 1) ∨ 104 / 103 * b823 ≤ b103)))
    (h127 : 1 ≤ b127 ∧ (127 ∈ P → 128 / 127 ≤ b127 ∧ b127 ≤ 64 / 63 ∧ (b127 = 64 / 63 ∨
      (∀ p ∈ P, ¬ 127 ∣ p + 1) ∨ 128 / 127 * (4064 / 4062) ≤ b127)))
    (hb823lo : (824 / 823 : ℚ) ≤ b823)
    (hb823B : b823 ≤ (824 / 822 : ℚ))
    (hN8232 : 2 ≤ N823)
    (hfar823 : ∀ p : ℕ, p.Prime → 823 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 823 ≤ c') →
      N823 ≤ p)
    (hb823step : (824 / 823 : ℚ) * (((N823 : ℚ) + 1) / ((N823 : ℚ) - 1)) ≤ b823)
    (hb1831lo : (1832 / 1831 : ℚ) ≤ b1831) (hb1831B : b1831 ≤ (1832 / 1830 : ℚ))
    (hN18312 : 2 ≤ N1831)
    (hfar1831 : ∀ p : ℕ, p.Prime → 1831 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 1831 ≤ c') →
      N1831 ≤ p)
    (hb1831step : (1832 / 1831 : ℚ) * (((N1831 : ℚ) + 1) / ((N1831 : ℚ) - 1)) ≤ b1831)
    (hb8191lo : (8192 / 8191 : ℚ) ≤ b8191) (hb8191B : b8191 ≤ (8192 / 8190 : ℚ))
    (hb16381lo : (16382 / 16381 : ℚ) ≤ b16381) (hb16381B : b16381 ≤ (16382 / 16380 : ℚ))
    (hb8191link : (8192 / 8191 : ℚ) * b16381 ≤ b8191)
    (hN81912 : 2 ≤ N8191)
    (hfar8191 : ∀ p : ℕ, p.Prime → 8191 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 8191 ≤ c') →
      p ≠ 16381 → N8191 ≤ p)
    (hb8191far : (8192 / 8191 : ℚ) * (((N8191 : ℚ) + 1) / ((N8191 : ℚ) - 1)) ≤ b8191)
    (hN163812 : 2 ≤ N16381)
    (hfar16381 : ∀ p : ℕ, p.Prime → 16381 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 16381 ≤ c') →
      N16381 ≤ p)
    (hb16381step : (16382 / 16381 : ℚ) * (((N16381 : ℚ) + 1) / ((N16381 : ℚ) - 1)) ≤ b16381)
    (hq823 : q0 ≠ 823) (hq1831 : q0 ≠ 1831) (hq8191 : q0 ≠ 8191) (hq16381 : q0 ≠ 16381)
    (hq0 : 128 ≤ q0) (hq0p : q0.Prime) (bq : ℚ) (hbqlo : 1 + 1 / (q0 : ℚ) ≤ bq)
    (hbqB : bq ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1)) (hNq2 : 2 ≤ Nq)
    (hNq : Nq + 1 ≤ 2 * q0 * (q0 + 1))
    (hfar : ∀ i j : ℕ, (q0 * (2 ^ i * z ^ j) - 1).Prime → Nq ≤ q0 * (2 ^ i * z ^ j) - 1)
    (hbq : (1 + 1 / (q0 : ℚ)) * (((Nq : ℚ) + 1) / ((Nq : ℚ) - 1)) ≤ bq) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ((8 / 5 * b7 * b31 * b127 * (2048 / 2047)) *
          (bq * (b1831 * ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0 ∧ x ≠ 1831),
            (((x : ℚ) + 1) / ((x : ℚ) - 1))))) := by
  classical
  have hne : ∀ c : ℕ, c < 128 → c ≠ q0 := fun c hc => by omega
  have hbq1 : (1 : ℚ) ≤ bq := le_trans (by
    have : (0 : ℚ) ≤ 1 / (q0 : ℚ) := by positivity
    linarith) hbqlo
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({z} : Finset ℕ) := fun c hc => by
    rw [Finset.mem_singleton]
    rintro rfl
    exact hzP hc
  obtain ⟨β, hβq, hβ3, hβ5, hβ7, hβ13, hβ31, hβ61, hβ103, hβ127, hβ823, hβ1831, hβ8191, hβ16381, hβ⟩ : ∃ β : ℕ → ℚ, β q0 = bq ∧ β 3 = 8 / 5 ∧
      β 5 = 6 / 5 ∧ β 7 = b7 ∧ β 13 = b13 ∧ β 31 = b31 ∧ β 61 = b61 ∧ β 103 = b103 ∧ β 127 = b127 ∧ β 823 = b823 ∧
      β 1831 = b1831 ∧ β 8191 = b8191 ∧ β 16381 = b16381 ∧
      ∀ x : ℕ, x ≠ q0 → x ≠ 3 → x ≠ 5 → x ≠ 7 → x ≠ 13 → x ≠ 31 → x ≠ 61 → x ≠ 103 → x ≠ 127 → x ≠ 823 →
        x ≠ 1831 → x ≠ 8191 → x ≠ 16381 →
        β x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
    ⟨fun x => if x = q0 then bq else if x = 3 then 8 / 5 else if x = 5 then 6 / 5 else if x = 7 then b7
      else if x = 13 then b13 else if x = 31 then b31 else if x = 61 then b61
      else if x = 103 then b103 else if x = 127 then b127 else if x = 823 then b823 else if x = 1831 then b1831 else if x = 8191 then b8191 else if x = 16381 then b16381 else ((x : ℚ) + 1) / ((x : ℚ) - 1),
      by simp, by simp [hne 3 (by norm_num)], by simp [hne 5 (by norm_num)],
      by simp [hne 7 (by norm_num)], by simp [hne 13 (by norm_num)], by simp [hne 31 (by norm_num)],
      by simp [hne 61 (by norm_num)], by simp [hne 103 (by norm_num)], by simp [hne 127 (by norm_num)],
      by simp [Ne.symm hq823], by simp [Ne.symm hq1831], by simp [Ne.symm hq8191], by simp [Ne.symm hq16381],
      fun x h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => by
        simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]⟩
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases eq0 : p = q0
    · rw [eq0, hβq]
      exact ⟨hbqlo, hbqB⟩
    by_cases e3 : p = 3
    · subst e3
      rw [hβ3]
      norm_num
    by_cases e5 : p = 5
    · subst e5
      rw [hβ5]
      norm_num
    by_cases e7 : p = 7
    · subst e7
      obtain ⟨hlo, hhi, -⟩ := h7.2 hp
      rw [hβ7]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e13 : p = 13
    · subst e13
      obtain ⟨hlo, hhi, -⟩ := h13.2 hp
      rw [hβ13]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e31 : p = 31
    · subst e31
      obtain ⟨hlo, hhi, -⟩ := h31.2 hp
      rw [hβ31]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e61 : p = 61
    · subst e61
      obtain ⟨hlo, hhi, -⟩ := h61.2 hp
      rw [hβ61]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e103 : p = 103
    · subst e103
      obtain ⟨hlo, hhi, -⟩ := h103.2 hp
      rw [hβ103]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e127 : p = 127
    · subst e127
      obtain ⟨hlo, hhi, -⟩ := h127.2 hp
      rw [hβ127]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e823 : p = 823
    · subst e823
      rw [hβ823]
      exact ⟨le_trans (by norm_num) hb823lo, le_trans hb823B (by norm_num)⟩
    by_cases e1831 : p = 1831
    · subst e1831
      rw [hβ1831]
      exact ⟨le_trans (by norm_num) hb1831lo, le_trans hb1831B (by norm_num)⟩
    by_cases e8191 : p = 8191
    · subst e8191
      rw [hβ8191]
      exact ⟨le_trans (by norm_num) hb8191lo, le_trans hb8191B (by norm_num)⟩
    by_cases e16381 : p = 16381
    · subst e16381
      rw [hβ16381]
      exact ⟨le_trans (by norm_num) hb16381lo, le_trans hb16381B (by norm_num)⟩
    rw [hβ p eq0 e3 e5 e7 e13 e31 e61 e103 e127 e823 e1831 e8191 e16381]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hsp : ∀ c : ℕ, β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      c = q0 ∨ c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 ∨ c = 31 ∨ c = 61 ∨ c = 103 ∨ c = 127 ∨ c = 823 ∨ c = 1831 ∨ c = 8191 ∨ c = 16381 := by
    intro c hc
    by_contra hcon
    push Not at hcon
    rcases hcon with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact hc (hβ c h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne'
    have hpp := (hP p hp).1
    have hwp := (hBd p hp).2
    rcases hsp c hne' with hcq | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd' : q0 ∣ p + 1 := hcq ▸ hd
      have hcP' : q0 ∈ P := hcq ▸ hc
      have hodd : p % 2 = 1 := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
      rw [hcq, hβq]
      rcases kept_parent_form (z := z) hq0p (by omega) hd'
        (F6 q0 hq0p (by omega) (hcz q0 hcP') p hp) hodd
        (fun c' h1 h2 h3 h4 => hcq ▸ hl c' h1 h2 h3 h4) with ⟨i, j, hij⟩ | hbig
      · have hpe : p = q0 * (2 ^ i * z ^ j) - 1 := by omega
        have hN : Nq ≤ p := by
          rw [hpe]
          exact hfar i j (hpe ▸ hpp)
        exact far_step (c := q0) (N := Nq) hNq2 hN hwp hbq
      · exact far_step (c := q0) (N := Nq) hNq2 (by omega) hwp hbq
    · have hp5 : p = 5 :=
        F3 3 Nat.prime_three (by norm_num) (hcz 3 hc) p hp 5 h5P hd (by norm_num)
      rw [hp5, hβ5, hβ3]
      norm_num
    · exact absurd hd (h5c p hp)
    · obtain ⟨-, -, hmenu⟩ := h7.2 hc
      rw [hβ7]
      rcases hmenu with heq | hcl | ⟨hnP, hw⟩ | ⟨hnn, hw⟩
      · exact absurd (by rw [hβ7, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · have hpn : p = 13 :=
          F3 7 (by norm_num) (by norm_num) (hcz 7 hc) p hp 13 hnP hd (by norm_num)
        rw [hpn, hβ13]
        refine le_trans (le_of_eq ?_) hw
        norm_num
      · rcases nx7 hz17 hpp hd (F6 7 (by norm_num) (by norm_num) (hcz 7 hc) p hp) hl with rfl | hfar
        · exact absurd hp hnn
        · exact far_step (c := 7) (N := 181) (by norm_num) hfar hwp
            (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h13.2 hc
      rw [hβ13]
      rcases hmenu with heq | hcl | ⟨hnP, hw⟩ | ⟨hnn, hw⟩
      · exact absurd (by rw [hβ13, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · have hpn : p = 103 :=
          F3 13 (by norm_num) (by norm_num) (hcz 13 hc) p hp 103 hnP hd (by norm_num)
        rw [hpn, hβ103]
        refine le_trans (le_of_eq ?_) hw
        norm_num
      · rcases nx13 hz17 hpp hd (F6 13 (by norm_num) (by norm_num) (hcz 13 hc) p hp) hl with rfl | hfar
        · exact absurd hp hnn
        · exact far_step (c := 13) (N := 883) (by norm_num) hfar hwp
            (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h31.2 hc
      rw [hβ31]
      rcases hmenu with heq | hcl | ⟨hnP, hw⟩ | ⟨hnn, hw⟩
      · exact absurd (by rw [hβ31, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · have hpn : p = 61 :=
          F3 31 (by norm_num) (by norm_num) (hcz 31 hc) p hp 61 hnP hd (by norm_num)
        rw [hpn, hβ61]
        refine le_trans (le_of_eq ?_) hw
        norm_num
      · rcases nx31 hz17 hpp hd hl with rfl | hfar
        · exact absurd hp hnn
        · exact far_step (c := 31) (N := 991) (by norm_num) hfar hwp
            (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h61.2 hc
      rw [hβ61]
      rcases hmenu with heq | hcl | hw
      · exact absurd (by rw [hβ61, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · exact far_step (c := 61) (N := 487) (by norm_num) (nx61 hpp hd) hwp
          (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h103.2 hc
      rw [hβ103]
      rcases hmenu with heq | hcl | hw
      · exact absurd (by rw [hβ103, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · rcases nx103_extra hz17 hpp hd hl with hpe | hfar103
        · rw [hpe, hβ823]
          exact le_trans (le_of_eq (by norm_num)) hw
        · apply far_step (c := 103) (N := 1647) (by norm_num) hfar103 hwp
          calc (1 + 1 / (103 : ℚ)) * (((1647 : ℚ) + 1) / ((1647 : ℚ) - 1))
              = (104 / 103) * (824 / 823) := by norm_num
            _ ≤ (104 / 103) * b823 := mul_le_mul_of_nonneg_left hb823lo (by norm_num)
            _ ≤ b103 := hw
    · obtain ⟨-, -, hmenu⟩ := h127.2 hc
      rw [hβ127]
      rcases hmenu with heq | hcl | hw
      · exact absurd (by rw [hβ127, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · exact far_step (c := 127) (N := 4063) (by norm_num) (nx127 hz17 hpp hd hl) hwp
          (le_trans (le_of_eq (by norm_num)) hw)
    · rw [hβ823]
      apply far_step (c := 823) (N := N823) hN8232 (hfar823 p hpp hd hl) hwp
      exact le_trans (le_of_eq (by norm_num)) hb823step
    · rw [hβ1831]
      apply far_step (c := 1831) (N := N1831) hN18312 (hfar1831 p hpp hd hl) hwp
      exact le_trans (le_of_eq (by norm_num)) hb1831step
    · rw [hβ8191]
      by_cases hp16381 : p = 16381
      · rw [hp16381, hβ16381]
        norm_num at hb8191link ⊢
        exact hb8191link
      · apply far_step (c := 8191) (N := N8191) hN81912 (hfar8191 p hpp hd hl hp16381) hwp
        exact le_trans (le_of_eq (by norm_num)) hb8191far
    · rw [hβ16381]
      apply far_step (c := 16381) (N := N16381) hN163812 (hfar16381 p hpp hd hl) hwp
      exact le_trans (le_of_eq (by norm_num)) hb16381step
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  refine ⟨L, hLP, hleaf, ?_⟩
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro x hx
      exact (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨hpos x hxL, hBq x hxL⟩
    · rw [hβ3, hβ7, hβ31, hβ127]
      exact ⟨by norm_num, h7.1, h31.1, h127.1⟩
  rw [hβ3, hβ7, hβ31, hβ127] at hM
  have hq0leaf : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x = q0), β x ≤ bq := by
    have hsub : (L.filter (fun x => z ∣ x + 1)).filter (fun x => x = q0) ⊆ ({q0} : Finset ℕ) :=
      fun x hx => by
        rw [Finset.mem_singleton]
        exact (Finset.mem_filter.mp hx).2
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (fun x hx _ => by
        rw [Finset.mem_singleton.mp hx, hβq]
        exact hbq1)
    rwa [Finset.prod_singleton, hβq] at h
  let R := (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0)
  have h1831leaf : ∏ x ∈ R.filter (fun x => x = 1831), β x ≤ b1831 := by
    have hsub : R.filter (fun x => x = 1831) ⊆ ({1831} : Finset ℕ) := fun x hx => by
      rw [Finset.mem_singleton]
      exact (Finset.mem_filter.mp hx).2
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
      (fun x hx _ => by
        rw [Finset.mem_singleton.mp hx, hβ1831]
        exact le_trans (by norm_num) hb1831lo)
    rwa [Finset.prod_singleton, hβ1831] at h
  have hrest : ∏ x ∈ R.filter (fun x => x ≠ 1831), β x ≤
      ∏ x ∈ R.filter (fun x => x ≠ 1831), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
  have hR : ∏ x ∈ R, β x ≤ b1831 *
      ∏ x ∈ R.filter (fun x => x ≠ 1831), (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not R (fun x => x = 1831) β]
    exact mul_le_mul h1831leaf hrest (Finset.prod_nonneg fun x hx =>
      (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
      (by have := hb1831lo; positivity)
  have hZ : ∏ x ∈ L.filter (fun x => z ∣ x + 1), β x ≤ bq *
      (b1831 * ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0 ∧ x ≠ 1831),
        (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => z ∣ x + 1))
      (fun x => x = q0) β]
    have hReq : R.filter (fun x => x ≠ 1831) =
        (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0 ∧ x ≠ 1831) := by
      ext x
      simp only [R, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hxL, hxz⟩, hxq⟩, hx1831⟩
        exact ⟨⟨hxL, hxz⟩, hxq, hx1831⟩
      · rintro ⟨⟨hxL, hxz⟩, hxq, hx1831⟩
        exact ⟨⟨⟨hxL, hxz⟩, hxq⟩, hx1831⟩
    rw [← hReq]
    exact mul_le_mul hq0leaf hR (Finset.prod_nonneg fun x hx =>
      (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (le_trans (by norm_num) hbq1)
  have hX : ∏ x ∈ L, β x ≤ (8 / 5 * b7 * b31 * b127 * (2048 / 2047)) *
      (bq * (b1831 * ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0 ∧ x ≠ 1831),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by
        have := h7.1
        have := h31.1
        have := h127.1
        have := hb8191lo
        positivity)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))


theorem parent547_z137 {i j : ℕ}
    (hp : (547 * (2 ^ i * 137 ^ j) - 1).Prime) :
    1093 ≤ 547 * (2 ^ i * 137 ^ j) - 1 := by
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero, mul_one] at hp ⊢
    by_cases hi : i = 0
    · subst i
      norm_num at hp
    · have hi1 : 1 ≤ i := by omega
      have h2i : 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num : 0 < 2) hi1
      omega
  · have hzj : 137 ≤ 137 ^ j := Nat.le_self_pow hj 137
    have hpos : 0 < 2 ^ i := pow_pos (by norm_num) i
    have h2i : 1 ≤ 2 ^ i := by omega
    have hmul : 137 ≤ 2 ^ i * 137 ^ j := Nat.mul_le_mul h2i hzj
    omega

theorem lowLeaves137 {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (hp : (2 ^ k * 137 - 1).Prime) : 2 ^ k * 137 - 1 = 547 := by
  interval_cases k <;> first | (norm_num at hp; done) | norm_num

theorem mersenne_small_131071 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k)
    (hlt : q < 131071) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 := by
  have hk17 : k < 17 := by
    by_contra hcon
    have hp : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at hp
    omega
  have hqeq : q = 2 ^ k - 1 := by omega
  subst q
  interval_cases k <;> first | (norm_num at hq; done) | norm_num

/-- The Mersenne tail after the explicitly weighted prime 8191 starts at
131071, giving the sharp geometric factor 32768/32767. -/
theorem mersenne_bound_8191 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤
      (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 131071) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 131071), β q ≤
      β 3 * β 7 * β 31 * β 127 * β 8191 := by
    have hsub : L.filter (fun q => q < 131071) ⊆
        ({3, 7, 31, 127, 8191} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have hs := mersenne_small_131071 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hs
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · exact h1.1
        · exact h1.2.1
        · exact h1.2.2.1
        · exact h1.2.2.2.1
        · exact h1.2.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191} : Finset ℕ), β q =
        β 3 * β 7 * β 31 * β 127 * β 8191 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤ 32768 / 32767 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 131071), q ∈ L ∧ 131071 ≤ q :=
      fun q hq => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
        exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 131071), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have hp : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hp : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hp
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · rcases h1 with ⟨h3, h7, h31, h127, h8191⟩
    have hp3 : (0 : ℚ) ≤ β 3 := by linarith
    have hp7 : (0 : ℚ) ≤ β 7 := by linarith
    have hp31 : (0 : ℚ) ≤ β 31 := by linarith
    have hp127 : (0 : ℚ) ≤ β 127 := by linarith
    have hp8191 : (0 : ℚ) ≤ β 8191 := by linarith
    positivity

theorem table_master_z157chain {m e z q0 Nq N823 N5023 N2503 N8191 N16381 : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz17 : 17 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hzP : z ∉ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (b7 b13 b31 b61 b103 b127 b823 b5023 b2503 b20023 b8191 b16381 : ℚ)
    (h7 : 1 ≤ b7 ∧ (7 ∈ P → 8 / 7 ≤ b7 ∧ b7 ≤ 4 / 3 ∧ (b7 = 4 / 3 ∨ (∀ p ∈ P, ¬ 7 ∣ p + 1) ∨
      (13 ∈ P ∧ 8 / 7 * b13 ≤ b7) ∨ (13 ∉ P ∧ 8 / 7 * (182 / 180) ≤ b7))))
    (h13 : 1 ≤ b13 ∧ (13 ∈ P → 14 / 13 ≤ b13 ∧ b13 ≤ 7 / 6 ∧ (b13 = 7 / 6 ∨
      (∀ p ∈ P, ¬ 13 ∣ p + 1) ∨ (103 ∈ P ∧ 14 / 13 * b103 ≤ b13) ∨
      (103 ∉ P ∧ 14 / 13 * (884 / 882) ≤ b13))))
    (h31 : 1 ≤ b31 ∧ (31 ∈ P → 32 / 31 ≤ b31 ∧ b31 ≤ 16 / 15 ∧ (b31 = 16 / 15 ∨
      (∀ p ∈ P, ¬ 31 ∣ p + 1) ∨ (61 ∈ P ∧ 32 / 31 * b61 ≤ b31) ∨
      (61 ∉ P ∧ 32 / 31 * (992 / 990) ≤ b31))))
    (h61 : 1 ≤ b61 ∧ (61 ∈ P → 62 / 61 ≤ b61 ∧ b61 ≤ 31 / 30 ∧ (b61 = 31 / 30 ∨
      (∀ p ∈ P, ¬ 61 ∣ p + 1) ∨ 62 / 61 * (488 / 486) ≤ b61)))
    (h103 : 1 ≤ b103 ∧ (103 ∈ P → 104 / 103 ≤ b103 ∧ b103 ≤ 52 / 51 ∧ (b103 = 52 / 51 ∨
      (∀ p ∈ P, ¬ 103 ∣ p + 1) ∨ 104 / 103 * b823 ≤ b103)))
    (h127 : 1 ≤ b127 ∧ (127 ∈ P → 128 / 127 ≤ b127 ∧ b127 ≤ 64 / 63 ∧ (b127 = 64 / 63 ∨
      (∀ p ∈ P, ¬ 127 ∣ p + 1) ∨ 128 / 127 * (4064 / 4062) ≤ b127)))
    (hb823lo : (824 / 823 : ℚ) ≤ b823)
    (hb823B : b823 ≤ (824 / 822 : ℚ))
    (hN8232 : 2 ≤ N823)
    (hfar823 : ∀ p : ℕ, p.Prime → 823 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 823 ≤ c') →
      N823 ≤ p)
    (hb823step : (824 / 823 : ℚ) * (((N823 : ℚ) + 1) / ((N823 : ℚ) - 1)) ≤ b823)
    (hb5023lo : (5024 / 5023 : ℚ) ≤ b5023) (hb5023B : b5023 ≤ (5024 / 5022 : ℚ))
    (hN50232 : 2 ≤ N5023)
    (hfar5023 : ∀ p : ℕ, p.Prime → 5023 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 5023 ≤ c') →
      N5023 ≤ p)
    (hb5023step : (5024 / 5023 : ℚ) * (((N5023 : ℚ) + 1) / ((N5023 : ℚ) - 1)) ≤ b5023)
    (hb2503lo : (2504 / 2503 : ℚ) ≤ b2503) (hb2503B : b2503 ≤ (2504 / 2502 : ℚ))
    (hN25032 : 2 ≤ N2503) (hN2503big : N2503 + 1 ≤ 2 * 2503 * (2503 + 1))
    (hfar2503 : ∀ i j : ℕ, (2503 * (2 ^ i * z ^ j) - 1).Prime →
      2503 * (2 ^ i * z ^ j) - 1 ≠ 20023 → N2503 ≤ 2503 * (2 ^ i * z ^ j) - 1)
    (hb2503far : (2504 / 2503 : ℚ) * (((N2503 : ℚ) + 1) / ((N2503 : ℚ) - 1)) ≤ b2503)
    (hb2503link : (2504 / 2503 : ℚ) * b20023 ≤ b2503)
    (hb20023lo : (20024 / 20023 : ℚ) ≤ b20023) (hb20023B : b20023 ≤ (20024 / 20022 : ℚ))
    (hfar20023 : ∀ p : ℕ, p.Prime → 20023 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 20023 ≤ c') →
      160183 ≤ p)
    (hb20023step : (20024 / 20023 : ℚ) * (160184 / 160182 : ℚ) ≤ b20023)
    (hb8191lo : (8192 / 8191 : ℚ) ≤ b8191) (hb8191B : b8191 ≤ (8192 / 8190 : ℚ))
    (hb16381lo : (16382 / 16381 : ℚ) ≤ b16381) (hb16381B : b16381 ≤ (16382 / 16380 : ℚ))
    (hb8191link : (8192 / 8191 : ℚ) * b16381 ≤ b8191)
    (hN81912 : 2 ≤ N8191)
    (hfar8191 : ∀ p : ℕ, p.Prime → 8191 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 8191 ≤ c') →
      p ≠ 16381 → N8191 ≤ p)
    (hb8191far : (8192 / 8191 : ℚ) * (((N8191 : ℚ) + 1) / ((N8191 : ℚ) - 1)) ≤ b8191)
    (hN163812 : 2 ≤ N16381)
    (hfar16381 : ∀ p : ℕ, p.Prime → 16381 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 16381 ≤ c') →
      N16381 ≤ p)
    (hb16381step : (16382 / 16381 : ℚ) * (((N16381 : ℚ) + 1) / ((N16381 : ℚ) - 1)) ≤ b16381)
    (hq823 : q0 ≠ 823) (hq5023 : q0 ≠ 5023) (hq2503 : q0 ≠ 2503) (hq20023 : q0 ≠ 20023)
    (hq8191 : q0 ≠ 8191) (hq16381 : q0 ≠ 16381) (hq313 : q0 = 313)
    (hq0 : 128 ≤ q0) (hq0p : q0.Prime) (bq : ℚ) (hbqlo : 1 + 1 / (q0 : ℚ) ≤ bq)
    (hbqB : bq ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1)) (hNq2 : 2 ≤ Nq)
    (hNq : Nq + 1 ≤ 2 * q0 * (q0 + 1))
    (hfar : ∀ i j : ℕ, (q0 * (2 ^ i * z ^ j) - 1).Prime →
      q0 * (2 ^ i * z ^ j) - 1 ≠ 2503 → Nq ≤ q0 * (2 ^ i * z ^ j) - 1)
    (hbq : (1 + 1 / (q0 : ℚ)) * (((Nq : ℚ) + 1) / ((Nq : ℚ) - 1)) ≤ bq)
    (hbq2503 : (314 / 313 : ℚ) * b2503 ≤ bq) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ((8 / 5 * b7 * b31 * b127 * b8191 * (32768 / 32767)) *
          (bq * (b5023 * ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0 ∧ x ≠ 5023),
            (((x : ℚ) + 1) / ((x : ℚ) - 1))))) := by
  classical
  have hne : ∀ c : ℕ, c < 128 → c ≠ q0 := fun c hc => by omega
  have hbq1 : (1 : ℚ) ≤ bq := le_trans (by
    have : (0 : ℚ) ≤ 1 / (q0 : ℚ) := by positivity
    linarith) hbqlo
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({z} : Finset ℕ) := fun c hc => by
    rw [Finset.mem_singleton]
    rintro rfl
    exact hzP hc
  obtain ⟨β, hβq, hβ3, hβ5, hβ7, hβ13, hβ31, hβ61, hβ103, hβ127, hβ823, hβ5023, hβ2503, hβ20023, hβ8191, hβ16381, hβ⟩ : ∃ β : ℕ → ℚ, β q0 = bq ∧ β 3 = 8 / 5 ∧
      β 5 = 6 / 5 ∧ β 7 = b7 ∧ β 13 = b13 ∧ β 31 = b31 ∧ β 61 = b61 ∧ β 103 = b103 ∧ β 127 = b127 ∧ β 823 = b823 ∧
      β 5023 = b5023 ∧ β 2503 = b2503 ∧ β 20023 = b20023 ∧ β 8191 = b8191 ∧ β 16381 = b16381 ∧
      ∀ x : ℕ, x ≠ q0 → x ≠ 3 → x ≠ 5 → x ≠ 7 → x ≠ 13 → x ≠ 31 → x ≠ 61 → x ≠ 103 → x ≠ 127 → x ≠ 823 →
        x ≠ 5023 → x ≠ 2503 → x ≠ 20023 → x ≠ 8191 → x ≠ 16381 →
        β x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
    ⟨fun x => if x = q0 then bq else if x = 3 then 8 / 5 else if x = 5 then 6 / 5 else if x = 7 then b7
      else if x = 13 then b13 else if x = 31 then b31 else if x = 61 then b61
      else if x = 103 then b103 else if x = 127 then b127 else if x = 823 then b823 else if x = 5023 then b5023
      else if x = 2503 then b2503 else if x = 20023 then b20023 else if x = 8191 then b8191 else if x = 16381 then b16381 else ((x : ℚ) + 1) / ((x : ℚ) - 1),
      by simp, by simp [hne 3 (by norm_num)], by simp [hne 5 (by norm_num)],
      by simp [hne 7 (by norm_num)], by simp [hne 13 (by norm_num)], by simp [hne 31 (by norm_num)],
      by simp [hne 61 (by norm_num)], by simp [hne 103 (by norm_num)], by simp [hne 127 (by norm_num)],
      by simp [Ne.symm hq823], by simp [Ne.symm hq5023], by simp [Ne.symm hq2503], by simp [Ne.symm hq20023],
      by simp [Ne.symm hq8191], by simp [Ne.symm hq16381],
      fun x h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by
        simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]⟩
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases eq0 : p = q0
    · rw [eq0, hβq]
      exact ⟨hbqlo, hbqB⟩
    by_cases e3 : p = 3
    · subst e3
      rw [hβ3]
      norm_num
    by_cases e5 : p = 5
    · subst e5
      rw [hβ5]
      norm_num
    by_cases e7 : p = 7
    · subst e7
      obtain ⟨hlo, hhi, -⟩ := h7.2 hp
      rw [hβ7]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e13 : p = 13
    · subst e13
      obtain ⟨hlo, hhi, -⟩ := h13.2 hp
      rw [hβ13]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e31 : p = 31
    · subst e31
      obtain ⟨hlo, hhi, -⟩ := h31.2 hp
      rw [hβ31]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e61 : p = 61
    · subst e61
      obtain ⟨hlo, hhi, -⟩ := h61.2 hp
      rw [hβ61]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e103 : p = 103
    · subst e103
      obtain ⟨hlo, hhi, -⟩ := h103.2 hp
      rw [hβ103]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e127 : p = 127
    · subst e127
      obtain ⟨hlo, hhi, -⟩ := h127.2 hp
      rw [hβ127]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e823 : p = 823
    · subst e823
      rw [hβ823]
      exact ⟨le_trans (by norm_num) hb823lo, le_trans hb823B (by norm_num)⟩
    by_cases e5023 : p = 5023
    · subst e5023
      rw [hβ5023]
      exact ⟨le_trans (by norm_num) hb5023lo, le_trans hb5023B (by norm_num)⟩
    by_cases e2503 : p = 2503
    · subst e2503
      rw [hβ2503]
      exact ⟨le_trans (by norm_num) hb2503lo, le_trans hb2503B (by norm_num)⟩
    by_cases e20023 : p = 20023
    · subst e20023
      rw [hβ20023]
      exact ⟨le_trans (by norm_num) hb20023lo, le_trans hb20023B (by norm_num)⟩
    by_cases e8191 : p = 8191
    · subst e8191
      rw [hβ8191]
      exact ⟨le_trans (by norm_num) hb8191lo, le_trans hb8191B (by norm_num)⟩
    by_cases e16381 : p = 16381
    · subst e16381
      rw [hβ16381]
      exact ⟨le_trans (by norm_num) hb16381lo, le_trans hb16381B (by norm_num)⟩
    rw [hβ p eq0 e3 e5 e7 e13 e31 e61 e103 e127 e823 e5023 e2503 e20023 e8191 e16381]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hsp : ∀ c : ℕ, β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      c = q0 ∨ c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 ∨ c = 31 ∨ c = 61 ∨ c = 103 ∨ c = 127 ∨ c = 823 ∨ c = 5023 ∨ c = 2503 ∨ c = 20023 ∨ c = 8191 ∨ c = 16381 := by
    intro c hc
    by_contra hcon
    push Not at hcon
    rcases hcon with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact hc (hβ c h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne'
    have hpp := (hP p hp).1
    have hwp := (hBd p hp).2
    rcases hsp c hne' with hcq | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd' : q0 ∣ p + 1 := hcq ▸ hd
      have hcP' : q0 ∈ P := hcq ▸ hc
      have hodd : p % 2 = 1 := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
      rw [hcq, hβq]
      by_cases hp2503 : p = 2503
      · rw [hq313, hp2503, hβ2503]
        norm_num at hbq2503 ⊢
        exact hbq2503
      · rcases kept_parent_form (z := z) hq0p (by omega) hd'
          (F6 q0 hq0p (by omega) (hcz q0 hcP') p hp) hodd
          (fun c' h1 h2 h3 h4 => hcq ▸ hl c' h1 h2 h3 h4) with ⟨i, j, hij⟩ | hbig
        · have hpe : p = q0 * (2 ^ i * z ^ j) - 1 := by omega
          have hN : Nq ≤ p := by
            rw [hpe]
            exact hfar i j (hpe ▸ hpp) (by simpa [hpe] using hp2503)
          exact far_step (c := q0) (N := Nq) hNq2 hN hwp hbq
        · exact far_step (c := q0) (N := Nq) hNq2 (by omega) hwp hbq
    · have hp5 : p = 5 :=
        F3 3 Nat.prime_three (by norm_num) (hcz 3 hc) p hp 5 h5P hd (by norm_num)
      rw [hp5, hβ5, hβ3]
      norm_num
    · exact absurd hd (h5c p hp)
    · obtain ⟨-, -, hmenu⟩ := h7.2 hc
      rw [hβ7]
      rcases hmenu with heq | hcl | ⟨hnP, hw⟩ | ⟨hnn, hw⟩
      · exact absurd (by rw [hβ7, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · have hpn : p = 13 :=
          F3 7 (by norm_num) (by norm_num) (hcz 7 hc) p hp 13 hnP hd (by norm_num)
        rw [hpn, hβ13]
        refine le_trans (le_of_eq ?_) hw
        norm_num
      · rcases nx7 hz17 hpp hd (F6 7 (by norm_num) (by norm_num) (hcz 7 hc) p hp) hl with rfl | hfar
        · exact absurd hp hnn
        · exact far_step (c := 7) (N := 181) (by norm_num) hfar hwp
            (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h13.2 hc
      rw [hβ13]
      rcases hmenu with heq | hcl | ⟨hnP, hw⟩ | ⟨hnn, hw⟩
      · exact absurd (by rw [hβ13, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · have hpn : p = 103 :=
          F3 13 (by norm_num) (by norm_num) (hcz 13 hc) p hp 103 hnP hd (by norm_num)
        rw [hpn, hβ103]
        refine le_trans (le_of_eq ?_) hw
        norm_num
      · rcases nx13 hz17 hpp hd (F6 13 (by norm_num) (by norm_num) (hcz 13 hc) p hp) hl with rfl | hfar
        · exact absurd hp hnn
        · exact far_step (c := 13) (N := 883) (by norm_num) hfar hwp
            (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h31.2 hc
      rw [hβ31]
      rcases hmenu with heq | hcl | ⟨hnP, hw⟩ | ⟨hnn, hw⟩
      · exact absurd (by rw [hβ31, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · have hpn : p = 61 :=
          F3 31 (by norm_num) (by norm_num) (hcz 31 hc) p hp 61 hnP hd (by norm_num)
        rw [hpn, hβ61]
        refine le_trans (le_of_eq ?_) hw
        norm_num
      · rcases nx31 hz17 hpp hd hl with rfl | hfar
        · exact absurd hp hnn
        · exact far_step (c := 31) (N := 991) (by norm_num) hfar hwp
            (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h61.2 hc
      rw [hβ61]
      rcases hmenu with heq | hcl | hw
      · exact absurd (by rw [hβ61, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · exact far_step (c := 61) (N := 487) (by norm_num) (nx61 hpp hd) hwp
          (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h103.2 hc
      rw [hβ103]
      rcases hmenu with heq | hcl | hw
      · exact absurd (by rw [hβ103, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · rcases nx103_extra hz17 hpp hd hl with hpe | hfar103
        · rw [hpe, hβ823]
          exact le_trans (le_of_eq (by norm_num)) hw
        · apply far_step (c := 103) (N := 1647) (by norm_num) hfar103 hwp
          calc (1 + 1 / (103 : ℚ)) * (((1647 : ℚ) + 1) / ((1647 : ℚ) - 1))
              = (104 / 103) * (824 / 823) := by norm_num
            _ ≤ (104 / 103) * b823 := mul_le_mul_of_nonneg_left hb823lo (by norm_num)
            _ ≤ b103 := hw
    · obtain ⟨-, -, hmenu⟩ := h127.2 hc
      rw [hβ127]
      rcases hmenu with heq | hcl | hw
      · exact absurd (by rw [hβ127, heq]; norm_num) hne'
      · exact absurd hd (hcl p hp)
      · exact far_step (c := 127) (N := 4063) (by norm_num) (nx127 hz17 hpp hd hl) hwp
          (le_trans (le_of_eq (by norm_num)) hw)
    · rw [hβ823]
      apply far_step (c := 823) (N := N823) hN8232 (hfar823 p hpp hd hl) hwp
      exact le_trans (le_of_eq (by norm_num)) hb823step
    · rw [hβ5023]
      apply far_step (c := 5023) (N := N5023) hN50232 (hfar5023 p hpp hd hl) hwp
      exact le_trans (le_of_eq (by norm_num)) hb5023step
    · rw [hβ2503]
      have hodd : p % 2 = 1 := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
      rcases kept_parent_form (z := z) (by norm_num) (by norm_num) hd
        (F6 2503 (by norm_num) (by norm_num) (hcz 2503 hc) p hp) hodd hl with ⟨i, j, hij⟩ | hbig
      · have hpe : p = 2503 * (2 ^ i * z ^ j) - 1 := by omega
        by_cases hp20023 : p = 20023
        · rw [hp20023, hβ20023]
          norm_num at hb2503link ⊢
          exact hb2503link
        · have hN : N2503 ≤ p := by
            rw [hpe]
            exact hfar2503 i j (hpe ▸ hpp) (by simpa [hpe] using hp20023)
          exact far_step (c := 2503) (N := N2503) hN25032 hN hwp
            (le_trans (le_of_eq (by norm_num)) hb2503far)
      · exact far_step (c := 2503) (N := N2503) hN25032 (by omega) hwp
          (le_trans (le_of_eq (by norm_num)) hb2503far)
    · rw [hβ20023]
      apply far_step (c := 20023) (N := 160183) (by norm_num) (hfar20023 p hpp hd hl) hwp
      exact le_trans (le_of_eq (by norm_num)) hb20023step
    · rw [hβ8191]
      by_cases hp16381 : p = 16381
      · rw [hp16381, hβ16381]
        norm_num at hb8191link ⊢
        exact hb8191link
      · apply far_step (c := 8191) (N := N8191) hN81912 (hfar8191 p hpp hd hl hp16381) hwp
        exact le_trans (le_of_eq (by norm_num)) hb8191far
    · rw [hβ16381]
      apply far_step (c := 16381) (N := N16381) hN163812 (hfar16381 p hpp hd hl) hwp
      exact le_trans (le_of_eq (by norm_num)) hb16381step
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  refine ⟨L, hLP, hleaf, ?_⟩
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) := by
    apply mersenne_bound_8191
    · intro x hx
      exact (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨hpos x hxL, hBq x hxL⟩
    · rw [hβ3, hβ7, hβ31, hβ127, hβ8191]
      exact ⟨by norm_num, h7.1, h31.1, h127.1, le_trans (by norm_num) hb8191lo⟩
  rw [hβ3, hβ7, hβ31, hβ127, hβ8191] at hM
  have hq0leaf : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x = q0), β x ≤ bq := by
    have hsub : (L.filter (fun x => z ∣ x + 1)).filter (fun x => x = q0) ⊆ ({q0} : Finset ℕ) :=
      fun x hx => by
        rw [Finset.mem_singleton]
        exact (Finset.mem_filter.mp hx).2
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (fun x hx _ => by
        rw [Finset.mem_singleton.mp hx, hβq]
        exact hbq1)
    rwa [Finset.prod_singleton, hβq] at h
  let R := (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0)
  have h5023leaf : ∏ x ∈ R.filter (fun x => x = 5023), β x ≤ b5023 := by
    have hsub : R.filter (fun x => x = 5023) ⊆ ({5023} : Finset ℕ) := fun x hx => by
      rw [Finset.mem_singleton]
      exact (Finset.mem_filter.mp hx).2
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
      (fun x hx _ => by
        rw [Finset.mem_singleton.mp hx, hβ5023]
        exact le_trans (by norm_num) hb5023lo)
    rwa [Finset.prod_singleton, hβ5023] at h
  have hrest : ∏ x ∈ R.filter (fun x => x ≠ 5023), β x ≤
      ∏ x ∈ R.filter (fun x => x ≠ 5023), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
  have hR : ∏ x ∈ R, β x ≤ b5023 *
      ∏ x ∈ R.filter (fun x => x ≠ 5023), (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not R (fun x => x = 5023) β]
    exact mul_le_mul h5023leaf hrest (Finset.prod_nonneg fun x hx =>
      (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
      (by have := hb5023lo; positivity)
  have hZ : ∏ x ∈ L.filter (fun x => z ∣ x + 1), β x ≤ bq *
      (b5023 * ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0 ∧ x ≠ 5023),
        (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => z ∣ x + 1))
      (fun x => x = q0) β]
    have hReq : R.filter (fun x => x ≠ 5023) =
        (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0 ∧ x ≠ 5023) := by
      ext x
      simp only [R, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hxL, hxz⟩, hxq⟩, hx5023⟩
        exact ⟨⟨hxL, hxz⟩, hxq, hx5023⟩
      · rintro ⟨⟨hxL, hxz⟩, hxq, hx5023⟩
        exact ⟨⟨⟨hxL, hxz⟩, hxq⟩, hx5023⟩
    rw [← hReq]
    exact mul_le_mul hq0leaf hR (Finset.prod_nonneg fun x hx =>
      (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (le_trans (by norm_num) hbq1)
  have hX : ∏ x ∈ L, β x ≤ (8 / 5 * b7 * b31 * b127 * b8191 * (32768 / 32767)) *
      (bq * (b5023 * ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0 ∧ x ≠ 5023),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by
        have := h7.1
        have := h31.1
        have := h127.1
        have := hb8191lo
        positivity)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))




/-- Two-exception version of `zleaves_except`: after removing the only two
small linear leaves, the same Euler-product tail bound applies. -/
theorem zleaves_except_two {z s q1 q2 : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * z - 1).Prime →
      2 ^ k * z - 1 = q1 ∨ 2 ^ k * z - 1 = q2) {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) :
    ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q1 ∧ x ≠ q2),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)) *
        (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2)) := by
  classical
  have hzpow : ∀ k : ℕ, ¬ z ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  have hform : ∀ x ∈ L.filter (fun x => z ∣ x + 1),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := z) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact hzpow k hxz
  have hB0 : ∀ x ∈ L, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x hx).1.one_lt.le
  have hA : ∏ x ∈ ((L.filter (fun x => z ∣ x + 1)).filter
        (fun x => x ≠ q1 ∧ x ≠ q2)).filter (fun x => z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3) :=
    zleaf_bound (z := z) (by omega) 2 (by norm_num) _ (fun x hx => by
      obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, j, hk, hj, hkj⟩ := hform x (Finset.mem_filter.mp hx1).1
      refine ⟨k, j, hk, ?_, hkj⟩
      by_contra hj2
      have hj1 : j = 1 := by omega
      subst hj1
      rw [hkj, pow_one, pow_two] at hzz
      exact hzpow k (Nat.dvd_of_mul_dvd_mul_right hz.pos hzz))
  have hB' : ∏ x ∈ ((L.filter (fun x => z ∣ x + 1)).filter
        (fun x => x ≠ q1 ∧ x ≠ q2)).filter (fun x => ¬ z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2) :=
    fiber_bound (u := 2 ^ s * z)
      (le_trans (by omega : 3 ≤ z) (Nat.le_mul_of_pos_left z (pow_pos (by norm_num) s))) _
      (fun x hx => by
        obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx2, hxq⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx2
        have hj1 : j = 1 := by
          by_contra hne
          apply hzz
          rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
        rw [hj1, pow_one] at hkj
        have hxL : x ∈ L := (Finset.mem_filter.mp hx2).1
        have hks : s < k := by
          by_contra hle
          have hx' : x = 2 ^ k * z - 1 := by omega
          rcases hs k hk (by omega) (hx' ▸ (hLp x hxL).1) with h1 | h2
          · exact hxq.1 (hx'.trans h1)
          · exact hxq.2 (hx'.trans h2)
        refine ⟨k - s, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]
        congr 2
        omega)
  rw [← Finset.prod_filter_mul_prod_filter_not
    ((L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q1 ∧ x ≠ q2))
      (fun x => z ^ 2 ∣ x + 1)]
  refine mul_le_mul hA hB' (Finset.prod_nonneg fun x hx => ?_) ?_
  · exact hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
  · have h5 : (5 : ℚ) ≤ z := by exact_mod_cast hz5
    exact div_nonneg (by positivity) (by nlinarith)

theorem lowLeaves173 {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    (hp : (2 ^ k * 173 - 1).Prime) :
    2 ^ k * 173 - 1 = 691 ∨ 2 ^ k * 173 - 1 = 2767 := by
  interval_cases k <;> first | (norm_num at hp; done) | norm_num

theorem parent2767_z173 {i j : ℕ}
    (hp : (2767 * (2 ^ i * 173 ^ j) - 1).Prime) :
    708351 ≤ 2767 * (2 ^ i * 173 ^ j) - 1 := by
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero, mul_one] at hp ⊢
    have hi8 : 8 ≤ i := by
      by_contra hi
      have hi' : i < 8 := by omega
      interval_cases i <;> norm_num at hp
    have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi8
    norm_num at hpow ⊢
    omega
  · have hzj : 173 ≤ 173 ^ j := Nat.le_self_pow hj 173
    by_cases hi : i = 0
    · subst i
      simp only [pow_zero, one_mul] at hp ⊢
      have hodd : (2767 * 173 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod]
        norm_num
      rcases hp.eq_two_or_odd with h2 | h2 <;> omega
    · have hi1 : 1 ≤ i := by omega
      have h2i : 2 ≤ 2 ^ i :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hi1)
      have hmul : 2 * 173 ≤ 2 ^ i * 173 ^ j := Nat.mul_le_mul h2i hzj
      omega

theorem lowLeaves331 {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (hp : (2 ^ k * 331 - 1).Prime) :
    2 ^ k * 331 - 1 = 661 ∨ 2 ^ k * 331 - 1 = 2647 := by
  interval_cases k <;> first | (norm_num at hp; done) | norm_num

theorem parent2647_z331 {i j : ℕ}
    (hp : (2647 * (2 ^ i * 331 ^ j) - 1).Prime) :
    1355263 ≤ 2647 * (2 ^ i * 331 ^ j) - 1 := by
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero, mul_one] at hp ⊢
    have hi9 : 9 ≤ i := by
      by_contra hi
      have hi' : i < 9 := by omega
      interval_cases i <;> norm_num at hp
    have hpow : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi9
    norm_num at hpow ⊢
    omega
  · have hzj : 331 ≤ 331 ^ j := Nat.le_self_pow hj 331
    by_cases hi : i = 0
    · subst i
      simp only [pow_zero, one_mul] at hp ⊢
      have hodd : (2647 * 331 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod]
        norm_num
      rcases hp.eq_two_or_odd with h2 | h2 <;> omega
    · have hi1 : 1 ≤ i := by omega
      have h2i : 2 ≤ 2 ^ i :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hi1)
      have hmul : 2 * 331 ≤ 2 ^ i * 331 ^ j := Nat.mul_le_mul h2i hzj
      omega

theorem lowLeaves229 {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (hp : (2 ^ k * 229 - 1).Prime) :
    2 ^ k * 229 - 1 = 457 ∨ 2 ^ k * 229 - 1 = 1831 := by
  interval_cases k <;> first | (norm_num at hp; done) | norm_num

theorem parent457_z229 {i j : ℕ}
    (hp : (457 * (2 ^ i * 229 ^ j) - 1).Prime) :
    233983 ≤ 457 * (2 ^ i * 229 ^ j) - 1 := by
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero, mul_one] at hp ⊢
    have hi9 : 9 ≤ i := by
      by_contra hi
      have hi' : i < 9 := by omega
      interval_cases i <;> norm_num at hp
    have hpow : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi9
    norm_num at hpow ⊢
    omega
  · have hzj : 229 ≤ 229 ^ j := Nat.le_self_pow hj 229
    by_cases hi : i = 0
    · subst i
      simp only [pow_zero, one_mul] at hp ⊢
      have hodd : (457 * 229 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod]
        norm_num
      rcases hp.eq_two_or_odd with h2 | h2 <;> omega
    · have hi1 : 1 ≤ i := by omega
      by_cases hi1eq : i = 1
      · subst i
        by_cases hj1 : j = 1
        · subst j
          norm_num at hp
        · have hzj2 : 229 ^ 2 ≤ 229 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at hzj2 ⊢
          omega
      · have hi2 : 2 ≤ i := by omega
        have h2i : 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hi2
        have hmul : 4 * 229 ≤ 2 ^ i * 229 ^ j := Nat.mul_le_mul h2i hzj
        omega

theorem parent1831_z229 {i j : ℕ}
    (hp : (1831 * (2 ^ i * 229 ^ j) - 1).Prime) :
    838597 ≤ 1831 * (2 ^ i * 229 ^ j) - 1 := by
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero, mul_one] at hp ⊢
    have hi9 : 9 ≤ i := by
      by_contra hi
      have hi' : i < 9 := by omega
      interval_cases i <;> norm_num at hp
    have hpow : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi9
    norm_num at hpow ⊢
    omega
  · have hzj : 229 ≤ 229 ^ j := Nat.le_self_pow hj 229
    by_cases hi : i = 0
    · subst i
      simp only [pow_zero, one_mul] at hp ⊢
      have hodd : (1831 * 229 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod]
        norm_num
      rcases hp.eq_two_or_odd with h2 | h2 <;> omega
    · have hi1 : 1 ≤ i := by omega
      have h2i : 2 ≤ 2 ^ i :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hi1)
      have hmul : 2 * 229 ≤ 2 ^ i * 229 ^ j := Nat.mul_le_mul h2i hzj
      omega

theorem kept_parent_1831_z229 {p : ℕ} (hp : p.Prime) (hd : 1831 ∣ p + 1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({229} : Finset ℕ) → r ∣ p + 1 → 1831 ≤ r) :
    838597 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hk458 : k < 458 := by omega
  have hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 229 := by
    intro r hr hr2 hrk
    by_contra hr229
    have hrnot : r ∉ ({229} : Finset ℕ) := by simpa using hr229
    have hle := least r hr hr2 hrnot (by rw [hk]; exact Dvd.dvd.mul_left hrk 1831)
    have hrle : r ≤ k := Nat.le_of_dvd (Nat.zero_lt_of_ne_zero hk0) hrk
    omega
  obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq hk0 hall
  have hpe : p = 1831 * (2 ^ i * 229 ^ j) - 1 := by omega
  have hN := parent1831_z229 (hpe ▸ hp)
  omega

theorem kept_parent_823_z229 {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({229} : Finset ℕ) → r ∣ p + 1 → 823 ≤ r) :
    376933 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hk458 : k < 458 := by omega
  have hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 229 := by
    intro r hr hr2 hrk
    by_contra hr229
    have hrnot : r ∉ ({229} : Finset ℕ) := by simpa using hr229
    have hle := least r hr hr2 hrnot (by rw [hk]; exact Dvd.dvd.mul_left hrk 823)
    have hrle : r ≤ k := Nat.le_of_dvd (Nat.zero_lt_of_ne_zero hk0) hrk
    omega
  obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq hk0 hall
  have hj2 : j < 2 := by
    by_contra hj
    have hpw : 229 ^ 2 ≤ 229 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hi1 : 1 ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    rw [hij] at hk458
    nlinarith
  interval_cases j
  · simp only [pow_zero, mul_one] at hij
    have hi9 : i < 9 := by
      by_contra hi
      have hpw : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain rfl : p = 823 * 2 ^ i - 1 := by omega
    interval_cases i <;> norm_num at hp
  · simp only [pow_one] at hij
    have hi0 : i = 0 := by
      by_contra hi
      have hpw : 2 ≤ 2 ^ i := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ i))
      omega
    subst i
    norm_num at hij
    obtain rfl : p = 823 * 229 - 1 := by omega
    norm_num at hp

theorem kept_parent_16381_z229 {p : ℕ} (hp : p.Prime) (hd : 16381 ∣ p + 1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({229} : Finset ℕ) → r ∣ p + 1 → 16381 ≤ r) :
    7502497 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hk458 : k < 458 := by omega
  have hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 229 := by
    intro r hr hr2 hrk
    by_contra hr229
    have hrnot : r ∉ ({229} : Finset ℕ) := by simpa using hr229
    have hle := least r hr hr2 hrnot (by rw [hk]; exact Dvd.dvd.mul_left hrk 16381)
    have hrle : r ≤ k := Nat.le_of_dvd (Nat.zero_lt_of_ne_zero hk0) hrk
    omega
  obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq hk0 hall
  have hj2 : j < 2 := by
    by_contra hj
    have hpw : 229 ^ 2 ≤ 229 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hi1 : 1 ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    rw [hij] at hk458
    nlinarith
  interval_cases j
  · simp only [pow_zero, mul_one] at hij
    have hi9 : i < 9 := by
      by_contra hi
      have hpw : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain rfl : p = 16381 * 2 ^ i - 1 := by omega
    interval_cases i <;> norm_num at hp
  · simp only [pow_one] at hij
    have hi0 : i = 0 := by
      by_contra hi
      have hpw : 2 ≤ 2 ^ i := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ i))
      omega
    subst i
    norm_num at hij
    obtain rfl : p = 16381 * 229 - 1 := by omega
    norm_num at hp

theorem kept_parent_8191_z229 {p : ℕ} (hp : p.Prime) (hd : 8191 ∣ p + 1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({229} : Finset ℕ) → r ∣ p + 1 → 8191 ≤ r)
    (hne : p ≠ 16381) : 262111 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hk32 : k < 32 := by omega
  have hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 229 := by
    intro r hr hr2 hrk
    by_contra hr229
    have hrnot : r ∉ ({229} : Finset ℕ) := by simpa using hr229
    have hle := least r hr hr2 hrnot (by rw [hk]; exact Dvd.dvd.mul_left hrk 8191)
    have hrle : r ≤ k := Nat.le_of_dvd (Nat.zero_lt_of_ne_zero hk0) hrk
    omega
  obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq hk0 hall
  have hj0 : j = 0 := by
    by_contra hj
    have hpw : 229 ≤ 229 ^ j := Nat.le_self_pow hj 229
    have hi1 : 1 ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    rw [hij] at hk32
    nlinarith
  subst j
  simp only [pow_zero, mul_one] at hij
  have hi5 : i < 5 := by
    by_contra hi
    have hpw : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain rfl : p = 8191 * 2 ^ i - 1 := by omega
  interval_cases i <;> first | (norm_num at hp; done) | (norm_num at hne)

/- The formerly unresolved z = 199 branch closes with this single extra weight.

 -/
set_option maxHeartbeats 2000000 in
theorem amod4_z137 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 137 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 137 ^ e * ∏ p ∈ P, p)
    (hzP : 137 ∉ P) (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  classical
  have hz : Nat.Prime 137 := by norm_num
  obtain ⟨h3P, h5P, h5c, -⟩ := setup5 hP hz (by norm_num) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 137 ^ e → c ∈ ({137} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have hfar547 : ∀ i j : ℕ, (547 * (2 ^ i * 137 ^ j) - 1).Prime →
      1093 ≤ 547 * (2 ^ i * 137 ^ j) - 1 := fun i j hp => parent547_z137 hp
  have hfin : ∀ C : ℚ, 0 ≤ C → C ≤ (536870912 / 269538725 : ℚ) →
      (∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 137) ∧
        (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + 137 ^ e : ℕ) : ℚ) / ((137 ^ e : ℕ) : ℚ)) *
          (C * ((274 / 273) * ∏ x ∈ (L.filter (fun x => 137 ∣ x + 1)).filter (fun x => ¬ x = 547),
            (((x : ℚ) + 1) / ((x : ℚ) - 1))))) → False := by
    rintro C hC0 hC ⟨L, hLP, hleaf, hmain⟩
    have hZ := zleaves_except (s := 8) (q0 := 547) hz (by norm_num)
      (fun k hk1 hk8 hp => lowLeaves137 hk1 hk8 hp)
      (fun x hx => hP x (hLP hx)) hleaf
    apply table_close hm hmain (by positivity) (kk_le (by norm_num) (le_refl 137) he) hC0
      (mul_nonneg (by norm_num : (0 : ℚ) ≤ 274 / 273)
        (Finset.prod_nonneg fun x hx =>
          B_nonneg (hP x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1.one_lt.le))
      (mul_le_mul_of_nonneg_left hZ (by norm_num : (0 : ℚ) ≤ 274 / 273))
    have hn : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 137 ^ 3 : ℕ) : ℚ) / ((137 ^ 3 : ℕ) : ℚ)) *
        ((536870912 / 269538725) * ((274 / 273) *
          (((137 : ℚ) ^ 2 / ((137 : ℚ) ^ 2 - 3)) *
            (((2 ^ 8 * 137 : ℕ) : ℚ) / (((2 ^ 8 * 137 : ℕ) : ℚ) - 2))))) < 2 := by norm_num
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (by norm_num)) (by norm_num)) hn
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
    by_cases h31 : 31 ∈ P
    · exact kill_7_13_31 hP hz E h3P h5P h7 h13 h31
    · by_cases h103 : 103 ∈ P
      · by_cases h127 : 127 ∈ P
        · exact kill_7_13_103_127 hP hz E h3P h5P h7 h13 h103 h127
        · exact hfin _ (by norm_num) (by norm_num)
            (table_master_q823 hP hz (by norm_num) E hzP h5P h5c
              (8 / 7 * (14 / 13 * (104 / 103 * (26368 / 26335))))
              (14 / 13 * (104 / 103 * (26368 / 26335))) 1
              (31 / 30) (104 / 103 * (26368 / 26335)) 1 (26368 / 26335)
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h13, by norm_num⟩))⟩⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h103, by norm_num⟩))⟩⟩
              ⟨le_refl _, fun h => absurd h h31⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (by norm_num))⟩⟩
              ⟨le_refl _, fun h => absurd h h127⟩
              (N823 := 52671) (by norm_num) (by norm_num) (by norm_num)
              (fun p hp hd hl => kept_parent_823 (by norm_num) hp hd hl) (by norm_num) (by norm_num)
              (q0 := 547) (Nq := 1093) (by norm_num) (by norm_num) (274 / 273)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar547 (by norm_num))
      · exact hfin _ (by norm_num) (by norm_num)
          (table_master_q hP hz (by norm_num) E hzP h5P h5c
            (8 / 7 * (14 / 13 * (884 / 882))) (14 / 13 * (884 / 882)) 1
            (31 / 30) (52 / 51) (128 / 127 * (4064 / 4062))
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h13, le_refl _⟩))⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h103, le_refl _⟩))⟩⟩
            ⟨le_refl _, fun h => absurd h h31⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
            (q0 := 547) (Nq := 1093) (by norm_num) (by norm_num) (274 / 273)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar547 (by norm_num))
  · exact hfin _ (by norm_num) (by norm_num)
      (table_master_q hP hz (by norm_num) E hzP h5P h5c
        (8 / 7 * (182 / 180)) 1 (16 / 15)
        (31 / 30) (52 / 51) (128 / 127 * (4064 / 4062))
        ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h13, le_refl _⟩))⟩⟩
        ⟨le_refl _, fun h => absurd h h13⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
        (q0 := 547) (Nq := 1093) (by norm_num) (by norm_num) (274 / 273)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar547 (by norm_num))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem amod4_z173 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 173 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 173 ^ e * ∏ p ∈ P, p)
    (hzP : 173 ∉ P) (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  classical
  have hz : Nat.Prime 173 := by norm_num
  obtain ⟨h3P, h5P, h5c, -⟩ := setup5 hP hz (by norm_num) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 173 ^ e → c ∈ ({173} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have hfar2767 : ∀ i j : ℕ, (2767 * (2 ^ i * 173 ^ j) - 1).Prime →
      708351 ≤ 2767 * (2 ^ i * 173 ^ j) - 1 := fun i j hp => parent2767_z173 hp
  have hfin : ∀ C : ℚ, 0 ≤ C → C ≤ (536870912 / 269538725 : ℚ) →
      (∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 173) ∧
        (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + 173 ^ e : ℕ) : ℚ) / ((173 ^ e : ℕ) : ℚ)) *
          (C * ((354304 / 354175) *
            ∏ x ∈ (L.filter (fun x => 173 ∣ x + 1)).filter (fun x => ¬ x = 2767),
              (((x : ℚ) + 1) / ((x : ℚ) - 1))))) → False := by
    rintro C hC0 hC ⟨L, hLP, hleaf, hmain⟩
    let T := (L.filter (fun x => 173 ∣ x + 1)).filter (fun x => ¬ x = 2767)
    let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have htail := zleaves_except_two (z := 173) (s := 5) (q1 := 691) (q2 := 2767)
      hz (by norm_num) (fun k hk1 hk5 hp => lowLeaves173 hk1 hk5 hp)
      (fun x hx => hP x (hLP hx)) hleaf
    have h691 : ∏ x ∈ T.filter (fun x => x = 691), B x ≤ (346 / 345 : ℚ) := by
      by_cases hmem : 691 ∈ T
      · have heq : T.filter (fun x => x = 691) = ({691} : Finset ℕ) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · exact fun hx => hx.2
          · intro hx
            subst x
            exact ⟨hmem, rfl⟩
        rw [heq, Finset.prod_singleton]
        norm_num [B]
      · have heq : T.filter (fun x => x = 691) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro x hxT hxeq
          exact hmem (hxeq ▸ hxT)
        rw [heq]
        norm_num
    have hrest : ∏ x ∈ T.filter (fun x => ¬ x = 691), B x ≤
        ((173 : ℚ) ^ 2 / ((173 : ℚ) ^ 2 - 3)) *
          (((2 ^ 5 * 173 : ℕ) : ℚ) / (((2 ^ 5 * 173 : ℕ) : ℚ) - 2)) := by
      have heq : T.filter (fun x => ¬ x = 691) =
          (L.filter (fun x => 173 ∣ x + 1)).filter (fun x => x ≠ 691 ∧ x ≠ 2767) := by
        ext x
        simp only [T, Finset.mem_filter]
        tauto
      rw [heq]
      simpa [B] using htail
    have hZ : ∏ x ∈ T, B x ≤ (346 / 345 : ℚ) *
        (((173 : ℚ) ^ 2 / ((173 : ℚ) ^ 2 - 3)) *
          (((2 ^ 5 * 173 : ℕ) : ℚ) / (((2 ^ 5 * 173 : ℕ) : ℚ) - 2))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not T (fun x => x = 691) B]
      exact mul_le_mul h691 hrest
        (Finset.prod_nonneg fun x hx => B_nonneg (hP x (hLP
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)).1.one_lt.le)
        (by norm_num)
    apply table_close hm hmain (by positivity) (kk_le (by norm_num) (le_refl 173) he) hC0
      (mul_nonneg (by norm_num : (0 : ℚ) ≤ 354304 / 354175)
        (Finset.prod_nonneg fun x hx =>
          B_nonneg (hP x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1.one_lt.le))
      (mul_le_mul_of_nonneg_left hZ (by norm_num : (0 : ℚ) ≤ 354304 / 354175))
    have hn : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 173 ^ 3 : ℕ) : ℚ) / ((173 ^ 3 : ℕ) : ℚ)) *
        ((536870912 / 269538725) * ((354304 / 354175) * ((346 / 345) *
          (((173 : ℚ) ^ 2 / ((173 : ℚ) ^ 2 - 3)) *
            (((2 ^ 5 * 173 : ℕ) : ℚ) / (((2 ^ 5 * 173 : ℕ) : ℚ) - 2)))))) < 2 := by norm_num
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (by norm_num)) (by norm_num)) hn
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
    by_cases h31 : 31 ∈ P
    · exact kill_7_13_31 hP hz E h3P h5P h7 h13 h31
    · by_cases h103 : 103 ∈ P
      · by_cases h127 : 127 ∈ P
        · exact kill_7_13_103_127 hP hz E h3P h5P h7 h13 h103 h127
        · exact hfin _ (by norm_num) (by norm_num)
            (table_master_q823 hP hz (by norm_num) E hzP h5P h5c
              (8 / 7 * (14 / 13 * (104 / 103 * (26368 / 26335))))
              (14 / 13 * (104 / 103 * (26368 / 26335))) 1
              (31 / 30) (104 / 103 * (26368 / 26335)) 1 (26368 / 26335)
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h13, by norm_num⟩))⟩⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h103, by norm_num⟩))⟩⟩
              ⟨le_refl _, fun h => absurd h h31⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (by norm_num))⟩⟩
              ⟨le_refl _, fun h => absurd h h127⟩
              (N823 := 52671) (by norm_num) (by norm_num) (by norm_num)
              (fun p hp hd hl => kept_parent_823 (by norm_num) hp hd hl) (by norm_num) (by norm_num)
              (q0 := 2767) (Nq := 708351) (by norm_num) (by norm_num) (354304 / 354175)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar2767 (by norm_num))
      · exact hfin _ (by norm_num) (by norm_num)
          (table_master_q hP hz (by norm_num) E hzP h5P h5c
            (8 / 7 * (14 / 13 * (884 / 882))) (14 / 13 * (884 / 882)) 1
            (31 / 30) (52 / 51) (128 / 127 * (4064 / 4062))
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h13, le_refl _⟩))⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h103, le_refl _⟩))⟩⟩
            ⟨le_refl _, fun h => absurd h h31⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
            (q0 := 2767) (Nq := 708351) (by norm_num) (by norm_num) (354304 / 354175)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar2767 (by norm_num))
  · exact hfin _ (by norm_num) (by norm_num)
      (table_master_q hP hz (by norm_num) E hzP h5P h5c
        (8 / 7 * (182 / 180)) 1 (16 / 15)
        (31 / 30) (52 / 51) (128 / 127 * (4064 / 4062))
        ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h13, le_refl _⟩))⟩⟩
        ⟨le_refl _, fun h => absurd h h13⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
        (q0 := 2767) (Nq := 708351) (by norm_num) (by norm_num) (354304 / 354175)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar2767 (by norm_num))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem amod4_z331 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 331 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 331 ^ e * ∏ p ∈ P, p)
    (hzP : 331 ∉ P) (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  classical
  have hz : Nat.Prime 331 := by norm_num
  obtain ⟨h3P, h5P, h5c, -⟩ := setup5 hP hz (by norm_num) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 331 ^ e → c ∈ ({331} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have hfar2647 : ∀ i j : ℕ, (2647 * (2 ^ i * 331 ^ j) - 1).Prime →
      1355263 ≤ 2647 * (2 ^ i * 331 ^ j) - 1 := fun i j hp => parent2647_z331 hp
  have hfin : ∀ C : ℚ, 0 ≤ C → C ≤ (536870912 / 269538725 : ℚ) →
      (∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 331) ∧
        (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + 331 ^ e : ℕ) : ℚ) / ((331 ^ e : ℕ) : ℚ)) *
          (C * ((677888 / 677631) *
            ∏ x ∈ (L.filter (fun x => 331 ∣ x + 1)).filter (fun x => ¬ x = 2647),
              (((x : ℚ) + 1) / ((x : ℚ) - 1))))) → False := by
    rintro C hC0 hC ⟨L, hLP, hleaf, hmain⟩
    let T := (L.filter (fun x => 331 ∣ x + 1)).filter (fun x => ¬ x = 2647)
    let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have htail := zleaves_except_two (z := 331) (s := 8) (q1 := 661) (q2 := 2647)
      hz (by norm_num) (fun k hk1 hk5 hp => lowLeaves331 hk1 hk5 hp)
      (fun x hx => hP x (hLP hx)) hleaf
    have h661 : ∏ x ∈ T.filter (fun x => x = 661), B x ≤ (331 / 330 : ℚ) := by
      by_cases hmem : 661 ∈ T
      · have heq : T.filter (fun x => x = 661) = ({661} : Finset ℕ) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · exact fun hx => hx.2
          · intro hx
            subst x
            exact ⟨hmem, rfl⟩
        rw [heq, Finset.prod_singleton]
        norm_num [B]
      · have heq : T.filter (fun x => x = 661) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro x hxT hxeq
          exact hmem (hxeq ▸ hxT)
        rw [heq]
        norm_num
    have hrest : ∏ x ∈ T.filter (fun x => ¬ x = 661), B x ≤
        ((331 : ℚ) ^ 2 / ((331 : ℚ) ^ 2 - 3)) *
          (((2 ^ 8 * 331 : ℕ) : ℚ) / (((2 ^ 8 * 331 : ℕ) : ℚ) - 2)) := by
      have heq : T.filter (fun x => ¬ x = 661) =
          (L.filter (fun x => 331 ∣ x + 1)).filter (fun x => x ≠ 661 ∧ x ≠ 2647) := by
        ext x
        simp only [T, Finset.mem_filter]
        tauto
      rw [heq]
      simpa [B] using htail
    have hZ : ∏ x ∈ T, B x ≤ (331 / 330 : ℚ) *
        (((331 : ℚ) ^ 2 / ((331 : ℚ) ^ 2 - 3)) *
          (((2 ^ 8 * 331 : ℕ) : ℚ) / (((2 ^ 8 * 331 : ℕ) : ℚ) - 2))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not T (fun x => x = 661) B]
      exact mul_le_mul h661 hrest
        (Finset.prod_nonneg fun x hx => B_nonneg (hP x (hLP
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)).1.one_lt.le)
        (by norm_num)
    apply table_close hm hmain (by positivity) (kk_le (by norm_num) (le_refl 331) he) hC0
      (mul_nonneg (by norm_num : (0 : ℚ) ≤ 677888 / 677631)
        (Finset.prod_nonneg fun x hx =>
          B_nonneg (hP x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1.one_lt.le))
      (mul_le_mul_of_nonneg_left hZ (by norm_num : (0 : ℚ) ≤ 677888 / 677631))
    have hn : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 331 ^ 3 : ℕ) : ℚ) / ((331 ^ 3 : ℕ) : ℚ)) *
        ((536870912 / 269538725) * ((677888 / 677631) * ((331 / 330) *
          (((331 : ℚ) ^ 2 / ((331 : ℚ) ^ 2 - 3)) *
            (((2 ^ 8 * 331 : ℕ) : ℚ) / (((2 ^ 8 * 331 : ℕ) : ℚ) - 2)))))) < 2 := by norm_num
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (by norm_num)) (by norm_num)) hn
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
    by_cases h31 : 31 ∈ P
    · exact kill_7_13_31 hP hz E h3P h5P h7 h13 h31
    · by_cases h103 : 103 ∈ P
      · by_cases h127 : 127 ∈ P
        · exact kill_7_13_103_127 hP hz E h3P h5P h7 h13 h103 h127
        · exact hfin _ (by norm_num) (by norm_num)
            (table_master_q823 hP hz (by norm_num) E hzP h5P h5c
              (8 / 7 * (14 / 13 * (104 / 103 * (26368 / 26335))))
              (14 / 13 * (104 / 103 * (26368 / 26335))) 1
              (31 / 30) (104 / 103 * (26368 / 26335)) 1 (26368 / 26335)
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h13, by norm_num⟩))⟩⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h103, by norm_num⟩))⟩⟩
              ⟨le_refl _, fun h => absurd h h31⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (by norm_num))⟩⟩
              ⟨le_refl _, fun h => absurd h h127⟩
              (N823 := 52671) (by norm_num) (by norm_num) (by norm_num)
              (fun p hp hd hl => kept_parent_823 (by norm_num) hp hd hl) (by norm_num) (by norm_num)
              (q0 := 2647) (Nq := 1355263) (by norm_num) (by norm_num) (677888 / 677631)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar2647 (by norm_num))
      · exact hfin _ (by norm_num) (by norm_num)
          (table_master_q hP hz (by norm_num) E hzP h5P h5c
            (8 / 7 * (14 / 13 * (884 / 882))) (14 / 13 * (884 / 882)) 1
            (31 / 30) (52 / 51) (128 / 127 * (4064 / 4062))
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h13, le_refl _⟩))⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h103, le_refl _⟩))⟩⟩
            ⟨le_refl _, fun h => absurd h h31⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
            (q0 := 2647) (Nq := 1355263) (by norm_num) (by norm_num) (677888 / 677631)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar2647 (by norm_num))
  · exact hfin _ (by norm_num) (by norm_num)
      (table_master_q hP hz (by norm_num) E hzP h5P h5c
        (8 / 7 * (182 / 180)) 1 (16 / 15)
        (31 / 30) (52 / 51) (128 / 127 * (4064 / 4062))
        ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h13, le_refl _⟩))⟩⟩
        ⟨le_refl _, fun h => absurd h h13⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
        (q0 := 2647) (Nq := 1355263) (by norm_num) (by norm_num) (677888 / 677631)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar2647 (by norm_num))


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
open OMA.Z157Scratch

theorem amod4_z157 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 157 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 157 ^ e * ∏ p ∈ P, p)
    (hzP : 157 ∉ P) (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  classical
  have hz : Nat.Prime 157 := by norm_num
  obtain ⟨h3P, h5P, h5c, -⟩ := setup5 hP hz (by norm_num) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 157 ^ e → c ∈ ({157} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  let b823 : ℚ := (824 / 823) * (258422 / 258420)
  let b5023 : ℚ := (5024 / 5023) * (1577222 / 1577220)
  let b20023 : ℚ := (20024 / 20023) * (160184 / 160182)
  let b2503 : ℚ := (2504 / 2503) * b20023
  let b16381 : ℚ := (16382 / 16381) * (33548288 / 33548286)
  let b8191 : ℚ := (8192 / 8191) * b16381
  let bq : ℚ := (314 / 313) * b2503
  let Cmax : ℚ := (8 / 5) * (8 / 7) * (14 / 13) * (104 / 103) * b823 * b8191 * (32768 / 32767)
  have hfin : ∀ C : ℚ, 0 ≤ C → C ≤ Cmax →
      (∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 157) ∧
        (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + 157 ^ e : ℕ) : ℚ) / ((157 ^ e : ℕ) : ℚ)) *
          (C * (bq * (b5023 *
            ∏ x ∈ (L.filter (fun x => 157 ∣ x + 1)).filter (fun x => x ≠ 313 ∧ x ≠ 5023),
              (((x : ℚ) + 1) / ((x : ℚ) - 1)))))) → False := by
    rintro C hC0 hC ⟨L, hLP, hleaf, hmain⟩
    have htail := zleaves_except_two (z := 157) (s := 5) (q1 := 313) (q2 := 5023)
      hz (by norm_num) (fun k hk1 hk5 hp => lowLeaves157 hk1 hk5 hp)
      (fun x hx => hP x (hLP hx)) hleaf
    have hZ0 : (0 : ℚ) ≤ bq * (b5023 *
        ∏ x ∈ (L.filter (fun x => 157 ∣ x + 1)).filter (fun x => x ≠ 313 ∧ x ≠ 5023),
          (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
      dsimp [bq, b2503, b20023, b5023]
      exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (Finset.prod_nonneg fun x hx => B_nonneg (hP x (hLP
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1.one_lt.le))
    have hZ : bq * (b5023 *
        ∏ x ∈ (L.filter (fun x => 157 ∣ x + 1)).filter (fun x => x ≠ 313 ∧ x ≠ 5023),
          (((x : ℚ) + 1) / ((x : ℚ) - 1))) ≤
        bq * (b5023 * (((157 : ℚ) ^ 2 / ((157 : ℚ) ^ 2 - 3)) *
          (((2 ^ 5 * 157 : ℕ) : ℚ) / (((2 ^ 5 * 157 : ℕ) : ℚ) - 2)))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htail (by dsimp [b5023]; norm_num))
        (by dsimp [bq, b2503, b20023]; norm_num)
    apply table_close hm hmain (by positivity) (kk_le (by norm_num) (le_refl 157) he) hC0 hZ0 hZ
    have hn : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 157 ^ 3 : ℕ) : ℚ) / ((157 ^ 3 : ℕ) : ℚ)) *
        (Cmax * (bq * (b5023 *
          (((157 : ℚ) ^ 2 / ((157 : ℚ) ^ 2 - 3)) *
            (((2 ^ 5 * 157 : ℕ) : ℚ) / (((2 ^ 5 * 157 : ℕ) : ℚ) - 2)))))) < 2 := by
      dsimp [Cmax, bq, b2503, b20023, b5023, b823, b8191, b16381]
      norm_num
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)) hn
  have runTable : ∀ b7 b13 b31 b61 b103 b127 : ℚ,
      (1 ≤ b7 ∧ (7 ∈ P → 8 / 7 ≤ b7 ∧ b7 ≤ 4 / 3 ∧ (b7 = 4 / 3 ∨
        (∀ p ∈ P, ¬ 7 ∣ p + 1) ∨ (13 ∈ P ∧ 8 / 7 * b13 ≤ b7) ∨
        (13 ∉ P ∧ 8 / 7 * (182 / 180) ≤ b7)))) →
      (1 ≤ b13 ∧ (13 ∈ P → 14 / 13 ≤ b13 ∧ b13 ≤ 7 / 6 ∧ (b13 = 7 / 6 ∨
        (∀ p ∈ P, ¬ 13 ∣ p + 1) ∨ (103 ∈ P ∧ 14 / 13 * b103 ≤ b13) ∨
        (103 ∉ P ∧ 14 / 13 * (884 / 882) ≤ b13)))) →
      (1 ≤ b31 ∧ (31 ∈ P → 32 / 31 ≤ b31 ∧ b31 ≤ 16 / 15 ∧ (b31 = 16 / 15 ∨
        (∀ p ∈ P, ¬ 31 ∣ p + 1) ∨ (61 ∈ P ∧ 32 / 31 * b61 ≤ b31) ∨
        (61 ∉ P ∧ 32 / 31 * (992 / 990) ≤ b31)))) →
      (1 ≤ b61 ∧ (61 ∈ P → 62 / 61 ≤ b61 ∧ b61 ≤ 31 / 30 ∧ (b61 = 31 / 30 ∨
        (∀ p ∈ P, ¬ 61 ∣ p + 1) ∨ 62 / 61 * (488 / 486) ≤ b61))) →
      (1 ≤ b103 ∧ (103 ∈ P → 104 / 103 ≤ b103 ∧ b103 ≤ 52 / 51 ∧ (b103 = 52 / 51 ∨
        (∀ p ∈ P, ¬ 103 ∣ p + 1) ∨ 104 / 103 * b823 ≤ b103))) →
      (1 ≤ b127 ∧ (127 ∈ P → 128 / 127 ≤ b127 ∧ b127 ≤ 64 / 63 ∧ (b127 = 64 / 63 ∨
        (∀ p ∈ P, ¬ 127 ∣ p + 1) ∨ 128 / 127 * (4064 / 4062) ≤ b127))) →
      ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 157) ∧
        (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + 157 ^ e : ℕ) : ℚ) / ((157 ^ e : ℕ) : ℚ)) *
          ((8 / 5 * b7 * b31 * b127 * b8191 * (32768 / 32767)) *
            (bq * (b5023 * ∏ x ∈ (L.filter (fun x => 157 ∣ x + 1)).filter
              (fun x => x ≠ 313 ∧ x ≠ 5023), (((x : ℚ) + 1) / ((x : ℚ) - 1))))) := by
    intro b7 b13 b31 b61 b103 b127 h7 h13w h31w h61 h103w h127w
    exact table_master_z157chain hP hz (by norm_num) E hzP h5P h5c
      b7 b13 b31 b61 b103 b127 b823 b5023 b2503 b20023 b8191 b16381
      h7 h13w h31w h61 h103w h127w
      (by dsimp [b823]; norm_num) (by dsimp [b823]; norm_num)
      (N823 := 258421) (by norm_num)
      (fun p hp hd hl => kept_parent_823_z157 hp hd hl) (by dsimp [b823]; norm_num)
      (by dsimp [b5023]; norm_num) (by dsimp [b5023]; norm_num)
      (N5023 := 1577221) (by norm_num)
      (fun p hp hd hl => kept_parent_5023_z157 hp hd hl) (by dsimp [b5023]; norm_num)
      (by dsimp [b2503, b20023]; norm_num) (by dsimp [b2503, b20023]; norm_num)
      (N2503 := 12535023) (by norm_num) (by norm_num)
      (fun i j hp hne => parent2503_z157_far hp hne)
      (by dsimp [b2503, b20023]; norm_num) (by dsimp [b2503]; norm_num)
      (by dsimp [b20023]; norm_num) (by dsimp [b20023]; norm_num)
      (fun p hp hd hl => kept_parent_20023_z157 hp hd hl) (by dsimp [b20023]; norm_num)
      (by dsimp [b8191, b16381]; norm_num) (by dsimp [b8191, b16381]; norm_num)
      (by dsimp [b16381]; norm_num) (by dsimp [b16381]; norm_num)
      (by dsimp [b8191]; norm_num)
      (N8191 := 262111) (by norm_num)
      (fun p hp hd hl hne => kept_parent_8191_z157 hp hd hl hne)
      (by dsimp [b8191, b16381]; norm_num)
      (N16381 := 33548287) (by norm_num)
      (fun p hp hd hl => kept_parent_16381_z157 hp hd hl)
      (by dsimp [b16381]; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) bq
      (by dsimp [bq, b2503, b20023]; norm_num)
      (by dsimp [bq, b2503, b20023]; norm_num)
      (Nq := 40063) (by norm_num) (by norm_num)
      (fun i j hp hne => parent313_z157_far hp hne)
      (by dsimp [bq, b2503, b20023]; norm_num)
      (by dsimp [bq]; norm_num)
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
    by_cases h31 : 31 ∈ P
    · exact kill_7_13_31 hP hz E h3P h5P h7 h13 h31
    · by_cases h103 : 103 ∈ P
      · by_cases h127 : 127 ∈ P
        · exact kill_7_13_103_127 hP hz E h3P h5P h7 h13 h103 h127
        · apply hfin
            (8 / 5 * (8 / 7 * (14 / 13 * (104 / 103 * b823))) * 1 * 1 * b8191 * (32768 / 32767))
            (by dsimp [b823, b8191, b16381]; norm_num)
            (by dsimp [Cmax]; ring_nf; exact le_refl _)
          apply runTable
            (8 / 7 * (14 / 13 * (104 / 103 * b823)))
            (14 / 13 * (104 / 103 * b823)) 1 (31 / 30)
            (104 / 103 * b823) 1
          · exact ⟨by dsimp [b823]; norm_num, fun _ => ⟨by norm_num, by norm_num,
              Or.inr (Or.inr (Or.inl ⟨h13, by norm_num⟩))⟩⟩
          · exact ⟨by dsimp [b823]; norm_num, fun _ => ⟨by norm_num, by norm_num,
              Or.inr (Or.inr (Or.inl ⟨h103, by norm_num⟩))⟩⟩
          · exact ⟨le_refl _, fun h => absurd h h31⟩
          · exact ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
          · exact ⟨by dsimp [b823]; norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (by norm_num))⟩⟩
          · exact ⟨le_refl _, fun h => absurd h h127⟩
      · apply hfin
          (8 / 5 * (8 / 7 * (14 / 13 * (884 / 882))) * 1 *
            (128 / 127 * (4064 / 4062)) * b8191 * (32768 / 32767))
          (by dsimp [b8191, b16381]; norm_num)
          (by dsimp [Cmax, b823, b8191, b16381]; norm_num)
        apply runTable
          (8 / 7 * (14 / 13 * (884 / 882))) (14 / 13 * (884 / 882))
          1 (31 / 30) (52 / 51) (128 / 127 * (4064 / 4062))
        · exact ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num,
            Or.inr (Or.inr (Or.inl ⟨h13, by norm_num⟩))⟩⟩
        · exact ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num,
            Or.inr (Or.inr (Or.inr ⟨h103, by norm_num⟩))⟩⟩
        · exact ⟨le_refl _, fun h => absurd h h31⟩
        · exact ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        · exact ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        · exact ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
  · apply hfin
      (8 / 5 * (8 / 7 * (182 / 180)) * (16 / 15) *
        (128 / 127 * (4064 / 4062)) * b8191 * (32768 / 32767))
      (by dsimp [b8191, b16381]; norm_num)
      (by dsimp [Cmax, b823, b8191, b16381]; norm_num)
    apply runTable
      (8 / 7 * (182 / 180)) 1 (16 / 15) (31 / 30) (52 / 51)
      (128 / 127 * (4064 / 4062))
    · exact ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num,
        Or.inr (Or.inr (Or.inr ⟨h13, le_refl _⟩))⟩⟩
    · exact ⟨le_refl _, fun h => absurd h h13⟩
    · exact ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
    · exact ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
    · exact ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
    · exact ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩


theorem amod4_z229 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 229 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 229 ^ e * ∏ p ∈ P, p)
    (hzP : 229 ∉ P) (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  classical
  have hz : Nat.Prime 229 := by norm_num
  obtain ⟨h3P, h5P, h5c, -⟩ := setup5 hP hz (by norm_num) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 229 ^ e → c ∈ ({229} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have hfar457 : ∀ i j : ℕ, (457 * (2 ^ i * 229 ^ j) - 1).Prime →
      233983 ≤ 457 * (2 ^ i * 229 ^ j) - 1 := fun i j hp => parent457_z229 hp
  have hfin : ∀ C : ℚ, 0 ≤ C → C ≤ (249 / 125 : ℚ) →
      (∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 229) ∧
        (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + 229 ^ e : ℕ) : ℚ) / ((229 ^ e : ℕ) : ℚ)) *
          (C * ((117248 / 116991) * ((209764 / 209649) *
            ∏ x ∈ (L.filter (fun x => 229 ∣ x + 1)).filter (fun x => x ≠ 457 ∧ x ≠ 1831),
              (((x : ℚ) + 1) / ((x : ℚ) - 1)))))) → False := by
    rintro C hC0 hC ⟨L, hLP, hleaf, hmain⟩
    have htail := zleaves_except_two (z := 229) (s := 3) (q1 := 457) (q2 := 1831)
      hz (by norm_num) (fun k hk1 hk3 hp => lowLeaves229 hk1 hk3 hp)
      (fun x hx => hP x (hLP hx)) hleaf
    have hZ0 : (0 : ℚ) ≤ (117248 / 116991) * ((209764 / 209649) *
        ∏ x ∈ (L.filter (fun x => 229 ∣ x + 1)).filter (fun x => x ≠ 457 ∧ x ≠ 1831),
          (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
      exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (Finset.prod_nonneg fun x hx => B_nonneg (hP x (hLP
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1.one_lt.le))
    have hZ : (117248 / 116991 : ℚ) * ((209764 / 209649) *
        ∏ x ∈ (L.filter (fun x => 229 ∣ x + 1)).filter (fun x => x ≠ 457 ∧ x ≠ 1831),
          (((x : ℚ) + 1) / ((x : ℚ) - 1))) ≤
        (117248 / 116991) * ((209764 / 209649) *
          (((229 : ℚ) ^ 2 / ((229 : ℚ) ^ 2 - 3)) *
            (((2 ^ 3 * 229 : ℕ) : ℚ) / (((2 ^ 3 * 229 : ℕ) : ℚ) - 2)))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htail (by norm_num)) (by norm_num)
    apply table_close hm hmain (by positivity) (kk_le (by norm_num) (le_refl 229) he) hC0 hZ0 hZ
    have hn : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 229 ^ 3 : ℕ) : ℚ) / ((229 ^ 3 : ℕ) : ℚ)) *
        ((249 / 125) * ((117248 / 116991) * ((209764 / 209649) *
          (((229 : ℚ) ^ 2 / ((229 : ℚ) ^ 2 - 3)) *
            (((2 ^ 3 * 229 : ℕ) : ℚ) / (((2 ^ 3 * 229 : ℕ) : ℚ) - 2)))))) < 2 := by norm_num
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (by norm_num)) (by norm_num)) hn
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
    by_cases h31 : 31 ∈ P
    · exact kill_7_13_31 hP hz E h3P h5P h7 h13 h31
    · by_cases h103 : 103 ∈ P
      · by_cases h127 : 127 ∈ P
        · exact kill_7_13_103_127 hP hz E h3P h5P h7 h13 h103 h127
        · exact hfin _ (by norm_num) (by norm_num)
            (table_master_q823_m8191 hP hz (by norm_num) E hzP h5P h5c
              (8 / 7 * (14 / 13 * (104 / 103 * (94348 / 94233))))
              (14 / 13 * (104 / 103 * (94348 / 94233))) 1
              (31 / 30) (104 / 103 * (94348 / 94233)) 1
              (94348 / 94233) (209764 / 209649) (234496 / 234453) (1875739 / 1875624)
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h13, by norm_num⟩))⟩⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h103, by norm_num⟩))⟩⟩
              ⟨le_refl _, fun h => absurd h h31⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (by norm_num))⟩⟩
              ⟨le_refl _, fun h => absurd h h127⟩
              (N823 := 376933) (by norm_num) (by norm_num) (by norm_num)
              (fun p hp hd hl => kept_parent_823_z229 hp hd hl) (by norm_num)
              (N1831 := 838597) (by norm_num) (by norm_num) (by norm_num)
              (fun p hp hd hl => kept_parent_1831_z229 hp hd hl) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (N8191 := 262111) (by norm_num)
              (fun p hp hd hl hne => kept_parent_8191_z229 hp hd hl hne) (by norm_num)
              (N16381 := 7502497) (by norm_num)
              (fun p hp hd hl => kept_parent_16381_z229 hp hd hl) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (q0 := 457) (Nq := 233983) (by norm_num) (by norm_num) (117248 / 116991)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar457 (by norm_num))
      · exact hfin _ (by norm_num) (by norm_num)
          (table_master_q823_m8191 hP hz (by norm_num) E hzP h5P h5c
            (8 / 7 * (14 / 13 * (884 / 882))) (14 / 13 * (884 / 882)) 1
            (31 / 30) (52 / 51) (128 / 127 * (4064 / 4062))
            (94348 / 94233) (209764 / 209649) (234496 / 234453) (1875739 / 1875624)
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h13, le_refl _⟩))⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h103, le_refl _⟩))⟩⟩
            ⟨le_refl _, fun h => absurd h h31⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
              (N823 := 376933) (by norm_num) (by norm_num) (by norm_num)
            (fun p hp hd hl => kept_parent_823_z229 hp hd hl) (by norm_num)
              (N1831 := 838597) (by norm_num) (by norm_num) (by norm_num)
            (fun p hp hd hl => kept_parent_1831_z229 hp hd hl) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (N8191 := 262111) (by norm_num)
            (fun p hp hd hl hne => kept_parent_8191_z229 hp hd hl hne) (by norm_num)
            (N16381 := 7502497) (by norm_num)
            (fun p hp hd hl => kept_parent_16381_z229 hp hd hl) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (q0 := 457) (Nq := 233983) (by norm_num) (by norm_num) (117248 / 116991)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar457 (by norm_num))
  · exact hfin _ (by norm_num) (by norm_num)
      (table_master_q823_m8191 hP hz (by norm_num) E hzP h5P h5c
        (8 / 7 * (182 / 180)) 1 (16 / 15)
        (31 / 30) (52 / 51) (128 / 127 * (4064 / 4062))
        (94348 / 94233) (209764 / 209649) (234496 / 234453) (1875739 / 1875624)
        ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h13, le_refl _⟩))⟩⟩
        ⟨le_refl _, fun h => absurd h h13⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
              (N823 := 376933) (by norm_num) (by norm_num) (by norm_num)
        (fun p hp hd hl => kept_parent_823_z229 hp hd hl) (by norm_num)
              (N1831 := 838597) (by norm_num) (by norm_num) (by norm_num)
        (fun p hp hd hl => kept_parent_1831_z229 hp hd hl) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (N8191 := 262111) (by norm_num)
        (fun p hp hd hl hne => kept_parent_8191_z229 hp hd hl hne) (by norm_num)
        (N16381 := 7502497) (by norm_num)
        (fun p hp hd hl => kept_parent_16381_z229 hp hd hl) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (q0 := 457) (Nq := 233983) (by norm_num) (by norm_num) (117248 / 116991)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar457 (by norm_num))

/- The exact unitary-perfect-number special case needed by the held step.
theorem z199_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 199)
    (he : n.factorization 199 % 32 = 0) (hm4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 199 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 199 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 199 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 199).mpr rfl).2.2
  have hzP : 199 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({199} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 199)
  exact amod4_z199 hP E hzP hm4 (by omega) (by omega) -/

theorem z137_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 137)
    (he : n.factorization 137 % 32 = 0) (hm4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 137 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 137 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 137 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 137).mpr rfl).2.2
  have hzP : 137 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({137} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 137)
  exact amod4_z137 hP E hzP hm4 (by omega) (by omega)

theorem z173_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 173)
    (he : n.factorization 173 % 32 = 0) (hm4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 173 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 173 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 173 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 173).mpr rfl).2.2
  have hzP : 173 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({173} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 173)
  exact amod4_z173 hP E hzP hm4 (by omega) (by omega)

theorem z331_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 331)
    (he : n.factorization 331 % 32 = 0) (hm4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 331 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 331 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 331 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 331).mpr rfl).2.2
  have hzP : 331 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({331} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 331)
  exact amod4_z331 hP E hzP hm4 (by omega) (by omega)



theorem z229_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 229)
    (he : n.factorization 229 % 32 = 0) (hm4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 229 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 229 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 229 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 229).mpr rfl).2.2
  have hzP : 229 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({229} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 229)
  exact amod4_z229 hP E hzP hm4 (by omega) (by omega)




theorem z157_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 157)
    (he : n.factorization 157 % 32 = 0) (hm4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 157 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 157 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 157 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 157).mpr rfl).2.2
  have hzP : 157 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({157} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 157)
  exact amod4_z157 hP E hzP hm4 (by omega) (by omega)


end OMA.Extra823137

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({97, 139} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

theorem main : H1 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨A, hA⟩
  refine ⟨max A 21, ?_⟩
  intro n hn z hz hset hS he h20 h28 h4
  by_cases hz137 : z = 137
  · subst z
    exact (OMA.Extra823137.z137_bound hn hS he h4).trans (le_max_right A 21)
  · by_cases hz173 : z = 173
    · subst z
      exact (OMA.Extra823137.z173_bound hn hS he h4).trans (le_max_right A 21)
    · by_cases hz331 : z = 331
      · subst z
        exact (OMA.Extra823137.z331_bound hn hS he h4).trans (le_max_right A 21)
      · by_cases hz229 : z = 229
        · subst z
          exact (OMA.Extra823137.z229_bound hn hS he h4).trans (le_max_right A 21)
        · by_cases hz157 : z = 157
          · subst z
            exact (OMA.Extra823137.z157_bound hn hS he h4).trans (le_max_right A 21)
          · have hrem : z ∈ ({97, 139} : Finset ℕ) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hset ⊢
              omega
            exact (hA n hn z hz hrem hS he h20 h28 h4).trans (le_max_left A 21)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H2_R1
