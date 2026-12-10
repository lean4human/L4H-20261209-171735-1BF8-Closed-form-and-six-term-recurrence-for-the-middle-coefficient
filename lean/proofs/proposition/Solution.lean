import Target

/-!
Closed form and six-term recurrence for the middle coefficient (OEIS A027182).

Write `A k = C(n+2, k+1)` and `B k = C(n, k)`. Pascal's rule gives
`T(n, k) = 2 A k + B k - 4`, and `T(n, n - k) = T(n, k)` for `k ≤ n`, so
`a n = ∑_{k ≤ n} T(n, k) ^ 2`. Three Vandermonde sums
`∑ A k ^ 2 = C(2n+4, n+2) - 2`, `∑ A k B k = C(2n+2, n+1)` and `∑ B k ^ 2 = C(2n, n)`,
together with the row sums `∑ A k = 2 ^ (n+2) - 2` and `∑ B k = 2 ^ n`, give the closed form.

Write `c i = C(2i, i)`. Substituting the closed form into the recurrence leaves an integer
combination of the relations `(i + 1) c (i + 1) = 2 (2i + 1) c i` for `i = m+1, …, m+7`,
where `n = m + 6`.
-/

/-- The coefficient of `x ^ k` in the row polynomial is `T(n, k)` for `k ≤ n`. -/
theorem mc_coeff_rowPoly (n k : ℕ) (hk : k ≤ n) :
    (A027170rowPoly n).coeff k = A027170T n k := by
  unfold A027170rowPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]

/-- `a n` as a convolution of the row with itself. -/
theorem mc_a_eq_sum (n : ℕ) :
    A027182a n = ∑ k ∈ Finset.range (n + 1), A027170T n k * A027170T n (n - k) := by
  unfold A027182a
  rw [pow_two, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  try dsimp only
  rw [mc_coeff_rowPoly n k hk', mc_coeff_rowPoly n (n - k) (Nat.sub_le n k)]

/-- Pascal's rule collapses the four binomials. -/
theorem mc_T_eq (n k : ℕ) :
    A027170T n k = 2 * (Nat.choose (n + 2) (k + 1) : ℤ) + (Nat.choose n k : ℤ) - 4 := by
  have h : Nat.choose (n + 2) (k + 1) = Nat.choose (n + 1) k + Nat.choose (n + 1) (k + 1) :=
    Nat.choose_succ_succ' (n + 1) k
  unfold A027170T
  rw [h]
  push_cast
  ring

/-- By symmetry of the row, `a n` is a sum of squares. -/
theorem mc_a_eq_sq (n : ℕ) :
    A027182a n = ∑ k ∈ Finset.range (n + 1),
      (2 * (Nat.choose (n + 2) (k + 1) : ℤ) + (Nat.choose n k : ℤ) - 4) ^ 2 := by
  rw [mc_a_eq_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : Nat.choose n (n - k) = Nat.choose n k := Nat.choose_symm hk'
  have h2 : Nat.choose (n + 2) (n - k + 1) = Nat.choose (n + 2) (k + 1) := by
    rw [show n - k + 1 = n + 2 - (k + 1) by omega]
    exact Nat.choose_symm (by omega)
  rw [mc_T_eq, mc_T_eq, h1, h2]
  ring

/-- Expanding the square termwise. -/
theorem mc_expand (s : Finset ℕ) (A B : ℕ → ℤ) :
    ∑ k ∈ s, (2 * A k + B k - 4) ^ 2 =
      4 * ∑ k ∈ s, A k ^ 2 + 4 * ∑ k ∈ s, A k * B k + ∑ k ∈ s, B k ^ 2
        - 16 * ∑ k ∈ s, A k - 8 * ∑ k ∈ s, B k + 16 * (s.card : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih]
    push_cast
    ring

/-- Vandermonde: `∑ C(n+2, k+1) C(n, k) = C(2n+2, n+1)`. -/
theorem mc_sum_AB (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose (n + 2) (k + 1) * Nat.choose n k =
      Nat.choose (2 * n + 2) (n + 1) := by
  have h1 : Nat.choose (2 * n + 2) (n + 1) =
      ∑ k ∈ Finset.range (n + 2), Nat.choose (n + 2) k * Nat.choose n (n + 1 - k) := by
    rw [show 2 * n + 2 = n + 2 + n by ring, Nat.add_choose_eq (n + 2) n (n + 1),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    all_goals rfl
  rw [h1, Finset.sum_range_succ' _ (n + 1)]
  have h0 : Nat.choose n (n + 1 - 0) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [h0, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - (k + 1) = n - k by omega, Nat.choose_symm hk']

/-- Vandermonde: `∑ C(n+2, k+1) ^ 2 + 2 = C(2n+4, n+2)`. -/
theorem mc_sum_AA (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose (n + 2) (k + 1) ^ 2 + 2 =
      Nat.choose (2 * n + 4) (n + 2) := by
  have h1 : Nat.choose (2 * n + 4) (n + 2) =
      ∑ k ∈ Finset.range (n + 3), Nat.choose (n + 2) k * Nat.choose (n + 2) (n + 2 - k) := by
    rw [show 2 * n + 4 = n + 2 + (n + 2) by ring, Nat.add_choose_eq (n + 2) (n + 2) (n + 2),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    all_goals rfl
  rw [h1, Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ' _ (n + 1)]
  have e : ∀ k ∈ Finset.range (n + 1),
      Nat.choose (n + 2) (k + 1) * Nat.choose (n + 2) (n + 2 - (k + 1)) =
        Nat.choose (n + 2) (k + 1) ^ 2 := by
    intro k hk
    have hk' : k + 1 ≤ n + 2 := by
      have := Finset.mem_range.mp hk
      omega
    rw [Nat.choose_symm hk', sq]
  rw [Finset.sum_congr rfl e]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, mul_one]

/-- Row sum: `∑ C(n+2, k+1) + 2 = 2 ^ (n+2)`. -/
theorem mc_sum_A (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose (n + 2) (k + 1) + 2 = 2 ^ (n + 2) := by
  have h := Nat.sum_range_choose (n + 2)
  rw [Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ' _ (n + 1)] at h
  simp only [Nat.choose_zero_right, Nat.choose_self] at h
  omega

/-- The closed form (first part of the target). -/
theorem mc_closed (n : ℕ) :
    A027182a n = 4 * (Nat.choose (2 * n + 4) (n + 2) : ℤ)
      + 4 * (Nat.choose (2 * n + 2) (n + 1) : ℤ) + (Nat.choose (2 * n) n : ℤ)
      - 72 * 2 ^ n + 16 * (n : ℤ) + 40 := by
  rw [mc_a_eq_sq, mc_expand, Finset.card_range]
  have hAA : (∑ k ∈ Finset.range (n + 1), ((Nat.choose (n + 2) (k + 1) : ℕ) : ℤ) ^ 2) + 2 =
      (Nat.choose (2 * n + 4) (n + 2) : ℤ) := by
    exact_mod_cast mc_sum_AA n
  have hAB : (∑ k ∈ Finset.range (n + 1),
      ((Nat.choose (n + 2) (k + 1) : ℕ) : ℤ) * ((Nat.choose n k : ℕ) : ℤ)) =
      (Nat.choose (2 * n + 2) (n + 1) : ℤ) := by
    exact_mod_cast mc_sum_AB n
  have hBB : (∑ k ∈ Finset.range (n + 1), ((Nat.choose n k : ℕ) : ℤ) ^ 2) =
      (Nat.choose (2 * n) n : ℤ) := by
    exact_mod_cast Nat.sum_range_choose_sq n
  have hA : (∑ k ∈ Finset.range (n + 1), ((Nat.choose (n + 2) (k + 1) : ℕ) : ℤ)) + 2 =
      (2 : ℤ) ^ (n + 2) := by
    exact_mod_cast mc_sum_A n
  have hB : (∑ k ∈ Finset.range (n + 1), ((Nat.choose n k : ℕ) : ℤ)) = (2 : ℤ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  have hc : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  linear_combination 4 * hAA + 4 * hAB + hBB - 16 * hA - 8 * hB + 16 * hc

/-- The central binomial coefficient `C(2i, i)` as an integer. -/
def mc_cb (i : ℕ) : ℤ := (Nat.choose (2 * i) i : ℤ)

theorem mc_closed' (n : ℕ) :
    A027182a n = 4 * mc_cb (n + 2) + 4 * mc_cb (n + 1) + mc_cb n
      - 72 * 2 ^ n + 16 * (n : ℤ) + 40 := by
  rw [mc_closed]
  unfold mc_cb
  rw [show 2 * (n + 2) = 2 * n + 4 by ring, show 2 * (n + 1) = 2 * n + 2 by ring]

theorem mc_cb_succ (i : ℕ) : ((i : ℤ) + 1) * mc_cb (i + 1) = 2 * (2 * (i : ℤ) + 1) * mc_cb i := by
  unfold mc_cb
  have h := Nat.succ_mul_centralBinom_succ i
  simp only [Nat.centralBinom_eq_two_mul_choose] at h
  exact_mod_cast h

/-- The six-term recurrence (second part of the target). -/
theorem mc_rec (n : ℕ) (hn : 6 ≤ n) :
    0 = 2 * ((n : ℤ) + 2) * A027182a n
      - (17 * (n : ℤ) + 23) * A027182a (n - 1)
      + (47 * (n : ℤ) + 36) * A027182a (n - 2)
      - 2 * (22 * (n : ℤ) + 17) * A027182a (n - 3)
      + 4 * (20 - (n : ℤ)) * A027182a (n - 4)
      + 8 * (2 * (n : ℤ) - 9) * A027182a (n - 5)
      + 24 * (12 * (n : ℤ) - 47) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
    show m + 6 - 5 = m + 1 by omega]
  have a6 : A027182a (m + 6) = 4 * mc_cb (m + 8) + 4 * mc_cb (m + 7) + mc_cb (m + 6)
      - 72 * 2 ^ (m + 6) + 16 * ((m + 6 : ℕ) : ℤ) + 40 := mc_closed' (m + 6)
  have a5 : A027182a (m + 5) = 4 * mc_cb (m + 7) + 4 * mc_cb (m + 6) + mc_cb (m + 5)
      - 72 * 2 ^ (m + 5) + 16 * ((m + 5 : ℕ) : ℤ) + 40 := mc_closed' (m + 5)
  have a4 : A027182a (m + 4) = 4 * mc_cb (m + 6) + 4 * mc_cb (m + 5) + mc_cb (m + 4)
      - 72 * 2 ^ (m + 4) + 16 * ((m + 4 : ℕ) : ℤ) + 40 := mc_closed' (m + 4)
  have a3 : A027182a (m + 3) = 4 * mc_cb (m + 5) + 4 * mc_cb (m + 4) + mc_cb (m + 3)
      - 72 * 2 ^ (m + 3) + 16 * ((m + 3 : ℕ) : ℤ) + 40 := mc_closed' (m + 3)
  have a2 : A027182a (m + 2) = 4 * mc_cb (m + 4) + 4 * mc_cb (m + 3) + mc_cb (m + 2)
      - 72 * 2 ^ (m + 2) + 16 * ((m + 2 : ℕ) : ℤ) + 40 := mc_closed' (m + 2)
  have a1 : A027182a (m + 1) = 4 * mc_cb (m + 3) + 4 * mc_cb (m + 2) + mc_cb (m + 1)
      - 72 * 2 ^ (m + 1) + 16 * ((m + 1 : ℕ) : ℤ) + 40 := mc_closed' (m + 1)
  have r1 : (((m + 1 : ℕ) : ℤ) + 1) * mc_cb (m + 2) =
      2 * (2 * ((m + 1 : ℕ) : ℤ) + 1) * mc_cb (m + 1) := mc_cb_succ (m + 1)
  have r2 : (((m + 2 : ℕ) : ℤ) + 1) * mc_cb (m + 3) =
      2 * (2 * ((m + 2 : ℕ) : ℤ) + 1) * mc_cb (m + 2) := mc_cb_succ (m + 2)
  have r3 : (((m + 3 : ℕ) : ℤ) + 1) * mc_cb (m + 4) =
      2 * (2 * ((m + 3 : ℕ) : ℤ) + 1) * mc_cb (m + 3) := mc_cb_succ (m + 3)
  have r4 : (((m + 4 : ℕ) : ℤ) + 1) * mc_cb (m + 5) =
      2 * (2 * ((m + 4 : ℕ) : ℤ) + 1) * mc_cb (m + 4) := mc_cb_succ (m + 4)
  have r5 : (((m + 5 : ℕ) : ℤ) + 1) * mc_cb (m + 6) =
      2 * (2 * ((m + 5 : ℕ) : ℤ) + 1) * mc_cb (m + 5) := mc_cb_succ (m + 5)
  have r6 : (((m + 6 : ℕ) : ℤ) + 1) * mc_cb (m + 7) =
      2 * (2 * ((m + 6 : ℕ) : ℤ) + 1) * mc_cb (m + 6) := mc_cb_succ (m + 6)
  have r7 : (((m + 7 : ℕ) : ℤ) + 1) * mc_cb (m + 8) =
      2 * (2 * ((m + 7 : ℕ) : ℤ) + 1) * mc_cb (m + 7) := mc_cb_succ (m + 7)
  push_cast at a6 a5 a4 a3 a2 a1 r1 r2 r3 r4 r5 r6 r7 ⊢
  linear_combination (-(2 * ((m : ℤ) + 6 + 2))) * a6 + (17 * ((m : ℤ) + 6) + 23) * a5
    - (47 * ((m : ℤ) + 6) + 36) * a4 + 2 * (22 * ((m : ℤ) + 6) + 17) * a3
    - 4 * (20 - ((m : ℤ) + 6)) * a2 - 8 * (2 * ((m : ℤ) + 6) - 9) * a1
    + 4 * r1 + 16 * r2 + 5 * r3 - 35 * r4 - 10 * r5 + 28 * r6 - 8 * r7

theorem wishpool_solution : wishpool_target_prop := ⟨mc_closed, mc_rec⟩
