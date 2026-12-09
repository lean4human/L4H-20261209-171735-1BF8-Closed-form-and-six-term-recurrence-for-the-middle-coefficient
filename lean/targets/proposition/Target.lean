import Mathlib

-- Source (note.tex): t(n,k) = C(n+2,k+1)+C(n+1,k)+C(n+1,k+1)+C(n,k),
-- T(n,k) = t(n,k) - t(0,0) + 1 = t(n,k) - 4  (A027170), used for 0 ≤ k ≤ n.
def A027170T (n k : ℕ) : ℤ :=
  ((Nat.choose (n + 2) (k + 1) : ℤ) + (Nat.choose (n + 1) k : ℤ)
    + (Nat.choose (n + 1) (k + 1) : ℤ) + (Nat.choose n k : ℤ)) - 4

-- Source: g_n(x) = ∑_{k=0}^n T(n,k) x^k.
noncomputable def A027170rowPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (A027170T n k) * Polynomial.X ^ k

-- Source: a_n = [x^n] g_n(x)^2  (A027182, extended by a_0 = 1).
noncomputable def A027182a (n : ℕ) : ℤ :=
  ((A027170rowPoly n) ^ 2).coeff n

def wishpool_target_prop : Prop :=
  (∀ n : ℕ,
    A027182a n = 4 * (Nat.choose (2 * n + 4) (n + 2) : ℤ)
      + 4 * (Nat.choose (2 * n + 2) (n + 1) : ℤ) + (Nat.choose (2 * n) n : ℤ)
      - 72 * 2 ^ n + 16 * (n : ℤ) + 40) ∧
  (∀ n : ℕ, 6 ≤ n →
    0 = 2 * ((n : ℤ) + 2) * A027182a n
      - (17 * (n : ℤ) + 23) * A027182a (n - 1)
      + (47 * (n : ℤ) + 36) * A027182a (n - 2)
      - 2 * (22 * (n : ℤ) + 17) * A027182a (n - 3)
      + 4 * (20 - (n : ℤ)) * A027182a (n - 4)
      + 8 * (2 * (n : ℤ) - 9) * A027182a (n - 5)
      + 24 * (12 * (n : ℤ) - 47))
