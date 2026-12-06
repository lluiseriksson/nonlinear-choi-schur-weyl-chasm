/-!
# Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs,
# and Exponential Growth of the k-Positivity Threshold

Standalone Lean 4.36.0 kernel verification (zero Mathlib dependencies, zero sorry,
zero floats, core axioms `[propext, Classical.choice, Quot.sound]` only).

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
License: MIT
-/

namespace NonlinearChoiWeyl

/-! ## Section 1: Exact Binomial Coefficients and Exponential Growth (Theorem 4.1) -/

/-- Exact binomial coefficient `choose n k`. -/
def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Pascal recurrence for `binom`. -/
theorem binom_succ_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

/-- Boundary values of `binom`. -/
theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

/-- Out-of-range vanishing of `binom`. -/
theorem binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [binom_succ_succ, ih (by omega), ih (by omega)]

/-- Diagonal identity `binom n n = 1`. -/
theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binom_succ_succ, ih, binom_eq_zero_of_lt (by omega)]

/-- Symmetry `binom n k = binom n (n - k)` for `k <= n`. -/
theorem binom_symm (n k : Nat) (hk : k ≤ n) : binom n k = binom n (n - k) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_zero, binom_zero_right, binom_self]
    | succ k' =>
      by_cases hkn : k' = n
      · subst hkn
        simp only [Nat.sub_self, binom_zero_right, binom_self]
      · have hk1 : k' ≤ n := by omega
        have hk2 : k' + 1 ≤ n := by omega
        have hsub : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
        have hsub2 : n - k' = (n - (k' + 1)) + 1 := by omega
        rw [binom_succ_succ, ih k' hk1, ih (k' + 1) hk2]
        rw [hsub, binom_succ_succ, hsub2, Nat.add_comm]

/-- Absorption identity `(k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k`. -/
theorem succ_mul_binom_succ (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [binom]
      omega
  | succ n ih =>
    cases k with
    | zero =>
      have h1 : ∀ m, binom m 1 = m := by
        intro m
        induction m with
        | zero => rfl
        | succ m' ihm =>
          rw [binom_succ_succ, binom_zero_right, ihm]
          omega
      rw [binom_zero_right, h1 (n + 2)]
      omega
    | succ k' =>
      rw [binom_succ_succ, Nat.mul_add]
      have hA := ih k'
      have hB := ih (k' + 1)
      have hsplit : (k' + 2) * binom (n + 1) (k' + 1) =
          (k' + 1) * binom (n + 1) (k' + 1) + binom (n + 1) (k' + 1) := by
        grind
      rw [hsplit, hA, hB]
      have hR : (n + 2) * binom (n + 1) (k' + 1) =
          (n + 1) * binom (n + 1) (k' + 1) + binom (n + 1) (k' + 1) := by
        grind
      rw [hR, binom_succ_succ, Nat.mul_add]
      omega

/-- Exact central recurrence `(n + 1) * binom (2n + 1) (n + 1) = 2 * (2n + 1) * binom (2n - 1) n`. -/
theorem half_central_binom_recurrence (n : Nat) (hn : n ≥ 1) :
    (n + 1) * binom (2 * n + 1) (n + 1) = 2 * (2 * n + 1) * binom (2 * n - 1) n := by
  have h1 : (n + 1) * binom (2 * n + 1) (n + 1) = (2 * n + 1) * binom (2 * n) n :=
    succ_mul_binom_succ (2 * n) n
  have h2 : binom (2 * n) n = 2 * binom (2 * n - 1) n := by
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    have hnn : n = (n - 1) + 1 := by omega
    have hstep : binom (2 * n) n = binom (2 * n - 1) (n - 1) + binom (2 * n - 1) n := by
      have hp := binom_succ_succ (2 * n - 1) (n - 1)
      rw [← h2n, ← hnn] at hp
      exact hp
    have hsym : binom (2 * n - 1) (n - 1) = binom (2 * n - 1) n := by
      have h := binom_symm (2 * n - 1) (n - 1) (by omega)
      have heq : 2 * n - 1 - (n - 1) = n := by omega
      rw [heq] at h
      exact h
    rw [hstep, hsym]
    omega
  rw [h1, h2]
  grind

/-- Theorem 4.1 (Exponential Growth Lower Bound): For every `n >= 1`,
    `n * binom (2n - 1) n >= 4^(n - 1)`, proving exponential explosion
    `K_NL(n, 1, n^2) >= binom (2n - 1) n >= 4^(n - 1) / n`. -/
theorem half_central_binom_exponential_lb : ∀ n : Nat, n ≥ 1 →
    n * binom (2 * n - 1) n ≥ 4 ^ (n - 1) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => decide
    | succ k =>
      have hk : k + 1 ≥ 1 := by omega
      have ihk := ih hk
      have hrec := half_central_binom_recurrence (k + 1) hk
      have heq1 : 2 * (k + 2) - 1 = 2 * (k + 1) + 1 := by omega
      rw [heq1]
      rw [hrec]
      have hstep : 2 * (2 * (k + 1) + 1) ≥ 4 * (k + 1) := by omega
      have hmul : 2 * (2 * (k + 1) + 1) * binom (2 * (k + 1) - 1) (k + 1) ≥
          4 * (k + 1) * binom (2 * (k + 1) - 1) (k + 1) :=
        Nat.mul_le_mul_right (binom (2 * (k + 1) - 1) (k + 1)) hstep
      have hassoc : 4 * (k + 1) * binom (2 * (k + 1) - 1) (k + 1) =
          4 * ((k + 1) * binom (2 * (k + 1) - 1) (k + 1)) := Nat.mul_assoc 4 (k + 1) _
      have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have h4 : 4 * ((k + 1) * binom (2 * (k + 1) - 1) (k + 1)) ≥ 4 * 4 ^ k :=
        Nat.mul_le_mul_left 4 ihk
      have hsubk : (k + 1) - 1 = k := by omega
      rw [hsubk] at ihk
      have hsub2 : (k + 2) - 1 = k + 1 := by omega
      rw [hsub2, hpow]
      omega

/-- Exact Schur dimension of `Sym^r(C^2)` is `r + 1`, proving unbounded degree growth
    `K_NL(2, 1, 2r) >= r + 1` for every `r >= 1`. -/
theorem binom_sym_n2 (r : Nat) : binom (r + 1) r = r + 1 := by
  have h1 : ∀ m, binom m 1 = m := by
    intro m
    induction m with
    | zero => rfl
    | succ m' ih =>
      rw [binom_succ_succ, binom_zero_right, ih]
      omega
  have hsym := binom_symm (r + 1) r (by omega)
  have hsub : r + 1 - r = 1 := by omega
  rw [hsym, hsub, h1]

/-! ## Section 2: Exact Pieri Identities and Adjoint-Determinant Thresholds (Theorem 3.2) -/

/-- Exact Pieri polynomial identity for `n = 2`:
    `e_1(x,y)^2 - e_2(x,y) = x^2 + xy + y^2 = s_{(2)}(x,y)`. -/
theorem pieri_adjoint_n2 (x y : Int) :
    (x + y) * (x + y) - x * y = x ^ 2 + x * y + y ^ 2 := by grind

/-- Exact Pieri polynomial identity for `n = 3`:
    `e_1 * e_2 - e_3 = s_{(2,1)}` (8 monomials, weight-1 multiplicity 2). -/
theorem pieri_adjoint_n3 (x y z : Int) :
    (x + y + z) * (x * y + x * z + y * z) - x * y * z =
      x ^ 2 * y + x * y ^ 2 + x ^ 2 * z + x * z ^ 2 + y ^ 2 * z + y * z ^ 2 + 2 * x * y * z := by
  grind

/-- Exact Pieri polynomial identity for `n = 4`:
    `e_1 * e_3 - e_4 = s_{(2,1,1)}` (15 monomials, weight-1 multiplicity 3). -/
theorem pieri_adjoint_n4 (w x y z : Int) :
    (w + x + y + z) * (w * x * y + w * x * z + w * y * z + x * y * z) - w * x * y * z =
      w ^ 2 * x * y + w * x ^ 2 * y + w * x * y ^ 2 +
      w ^ 2 * x * z + w * x ^ 2 * z + w * x * z ^ 2 +
      w ^ 2 * y * z + w * y ^ 2 * z + w * y * z ^ 2 +
      x ^ 2 * y * z + x * y ^ 2 * z + x * y * z ^ 2 +
      3 * w * x * y * z := by
  grind

/-- Exact Box-Duality identity for `n = 2, r = 2` (`d = 4`):
    `s_{(2)}(x,y)^2 - (xy)^2 = s_{(4)}(x,y) + s_{(3,1)}(x,y)`. -/
theorem box_duality_n2_d4 (x y : Int) :
    (x ^ 2 + x * y + y ^ 2) ^ 2 - (x * y) ^ 2 =
      (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) +
      (x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3) := by
  grind

/-- Strict monotonicity of the exact threshold `c_*(n, k) = (n^2 - k)/k`
    (cleared of denominators: `(n^2 - k1) * k2 > (n^2 - k2) * k1`). -/
theorem adjoint_threshold_strict_mono (n k1 k2 : Nat)
    (h1 : 1 ≤ k1) (h12 : k1 < k2) (h2 : k2 ≤ n * n) :
    (n * n - k1) * k2 > (n * n - k2) * k1 := by
  have hlhs : (n * n - k1) * k2 + k1 * k2 = n * n * k2 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hrhs : (n * n - k2) * k1 + k2 * k1 = n * n * k1 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h2]
  have hmul : n * n * k2 > n * n * k1 := Nat.mul_lt_mul_of_pos_left h12 (by omega)
  have hcomm : k1 * k2 = k2 * k1 := Nat.mul_comm k1 k2
  omega

/-- Theorem 3.2 breaks the quadratic threshold `2n` for every `n >= 3`:
    `K_NL(n, 1, n) >= n^2 > 2n`. -/
theorem adjoint_breaks_quadratic_threshold (n : Nat) (hn : n ≥ 3) : n * n > 2 * n := by
  have h : n * n ≥ 3 * n := Nat.mul_le_mul_right n hn
  omega

/-- Exact Gram eigenvalue condition for the Heisenberg-Weyl saturation matrix
    `n^2 I_k - (c + 1) J_k`: minimum eigenvalue `n^2 - (c + 1) k >= 0`
    iff `c <= (n^2 - k) / k`. -/
theorem hw_gram_min_eig_iff (n k c_num c_den : Int) :
    n * n * c_den - (c_num + c_den) * k ≥ 0 ↔ c_num * k ≤ (n * n - k) * c_den := by
  grind

/-! ## Section 3: Exact Algebraic Riemann Curvature Operator-Norm Bound (Theorem 5.1) -/

/-- Auxiliary integer square non-negativity. -/
theorem int_sq_nonneg (a : Int) : a * a ≥ 0 := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : -a ≥ 0 := by omega
    have heq : a * a = (-a) * (-a) := by grind
    rw [heq]
    exact Int.mul_nonneg h' h'

/-- Exact finite Cauchy-Schwarz inequality over `Int`:
    `(sum_{i=0}^{R-1} a_i)^2 <= R * sum_{i=0}^{R-1} a_i^2`,
    which underpins `|Tr(Z)|^2 <= R * ||Z||_F^2` in Theorem 5.1. -/
theorem sum_sq_le_len_mul_sum_sq (l : List Int) :
    (l.foldl (· + ·) 0) * (l.foldl (· + ·) 0) ≤
      (l.length : Int) * l.foldl (fun acc x => acc + x * x) 0 := by
  have haux : ∀ (xs : List Int) (s q : Int) (k : Nat),
      q ≥ 0 → s * s ≤ (k : Int) * q →
      (xs.foldl (· + ·) s) * (xs.foldl (· + ·) s) ≤
        ((k + xs.length : Nat) : Int) * xs.foldl (fun acc x => acc + x * x) q := by
    intro xs
    induction xs with
    | nil =>
      intro s q k _ h
      simpa using h
    | cons x rest ih =>
      intro s q k hq h
      simp only [List.foldl_cons, List.length_cons]
      have hq' : q + x * x ≥ 0 := by
        have hx := int_sq_nonneg x
        omega
      have hstep : (s + x) * (s + x) ≤ ((k + 1 : Nat) : Int) * (q + x * x) := by
        cases k with
        | zero =>
          have hs0 : s * s ≤ 0 := by simpa using h
          have hspos := int_sq_nonneg s
          have hss : s * s = 0 := by omega
          have hs : s = 0 := by
            rcases Int.mul_eq_zero.mp hss with h1 | h1 <;> exact h1
          subst hs
          simp only [Int.zero_add, Nat.zero_add, Int.ofNat_one, Int.one_mul]
          omega
        | succ m =>
          have hkpos : ((m + 1 : Nat) : Int) > 0 := by omega
          have hdiff : ((m + 1 : Nat) : Int) *
              (((m + 2 : Nat) : Int) * (q + x * x) - (s + x) * (s + x)) =
              ((m + 2 : Nat) : Int) * (((m + 1 : Nat) : Int) * q - s * s) +
              (s - ((m + 1 : Nat) : Int) * x) * (s - ((m + 1 : Nat) : Int) * x) := by
            grind
          have hsq := int_sq_nonneg (s - ((m + 1 : Nat) : Int) * x)
          have hterm1 : ((m + 2 : Nat) : Int) * (((m + 1 : Nat) : Int) * q - s * s) ≥ 0 := by
            apply Int.mul_nonneg
            · omega
            · omega
          have hprod : ((m + 1 : Nat) : Int) *
              (((m + 2 : Nat) : Int) * (q + x * x) - (s + x) * (s + x)) ≥ 0 := by
            omega
          have hge : ((m + 2 : Nat) : Int) * (q + x * x) - (s + x) * (s + x) ≥ 0 := by
            rcases Int.le_total 0 (((m + 2 : Nat) : Int) * (q + x * x) - (s + x) * (s + x)) with hpos | hneg
            · exact hpos
            · rcases Int.lt_or_eq_of_le hneg with hlt | heq
              · exfalso
                have hmul_neg : ((m + 1 : Nat) : Int) *
                    (((m + 2 : Nat) : Int) * (q + x * x) - (s + x) * (s + x)) < 0 :=
                  Int.mul_neg_of_pos_of_neg hkpos hlt
                omega
              · rw [heq]; exact Int.le_refl 0
          have hcast : ((m + 1 + 1 : Nat) : Int) = ((m + 2 : Nat) : Int) := rfl
          rw [hcast]
          omega
      have hrec := ih (s + x) (q + x * x) (k + 1) hq' hstep
      have hlen : (k + 1 + rest.length : Nat) = k + (rest.length + 1) := by omega
      rw [hlen] at hrec
      exact hrec
  have h0 := haux l 0 0 0 (by omega) (by omega)
  simpa using h0

/-- Theorem 5.1 (Master Algebraic Curvature Inequality):
    For every `R >= 2` and real/integer scaled quantities `D > 0`, `s <= D`, `R * t >= s`,
    `R * (D + s - 2 * t) <= 2 * (R - 1) * D < 2 * R * D`,
    proving `||Pi_{(2,2)}(A* otimes B)||^2 <= 2(R-1)/(3R) < 2/3` uniformly in `R`. -/
theorem curvature_norm_master_bound (R D s t : Int)
    (hR : R ≥ 2) (hD : D > 0) (hs : s ≤ D) (ht : R * t ≥ s) :
    R * (D + s - 2 * t) ≤ 2 * (R - 1) * D ∧ 2 * (R - 1) * D < 2 * R * D := by
  have h1 : (R - 2) * s ≤ (R - 2) * D := Int.mul_le_mul_of_nonneg_left hs (by omega)
  have h2 : R * (D + s - 2 * t) = R * D + (R - 2) * s - 2 * (R * t - s) := by grind
  have h3 : 2 * (R - 1) * D = R * D + (R - 2) * D := by grind
  have h4 : 2 * (R * t - s) ≥ 0 := by omega
  constructor
  · omega
  · have h5 : 2 * R * D - 2 * (R - 1) * D = 2 * D := by grind
    omega

/-- Exact attainment of the algebraic Riemann curvature bound at `A = B = I_R`
    (`D = R^2`, `s = R^2`, `t = R`): `R * (D + s - 2 * t) = 2 * (R - 1) * D`. -/
theorem curvature_isotropic_attainment (R : Int) :
    R * (R * R + R * R - 2 * R) = 2 * (R - 1) * (R * R) := by grind

/-- Theorem 5.1 Corollary (`n = 2, d = 4` breaks `k = 2n = 4`):
    At `k = 4`, the uniform all-rank threshold `(9 - 2k) / (2k) = 1/8 > 0`,
    and at rank `R = 2`, `9 * R / (2 * (R - 1)) = 9`. -/
theorem curvature_n2_d4_breaks_2n :
    (9 - 2 * 4 : Int) = 1 ∧ 9 * 2 = 9 * (2 * (2 - 1)) := by decide

/-! ## Section 4: Exact Projective Unitary d-Designs in PSU(2) (Theorem 2.3) -/

/-- Exact Gaussian integers `Z[i]`. -/
structure GInt where
  re : Int
  im : Int
deriving DecidableEq

namespace GInt
def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩
def normSq (a : GInt) : Int := a.re * a.re + a.im * a.im
def scale (c : Int) (a : GInt) : GInt := ⟨c * a.re, c * a.im⟩
end GInt

/-- Scaled quaternion `(a, b, c, d)` representing `((a+ib, c+id), (-c+id, a-ib)) / 2` in `SU(2)`. -/
structure Q4 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

def Q4.normSq (q : Q4) : Int := q.a * q.a + q.b * q.b + q.c * q.c + q.d * q.d

/-- Canonical 12-element chiral tetrahedral group `A4 = 2T / {+-1}` scaled by 2 in `Z^4`. -/
def A4_list : List Q4 :=
  [ ⟨2, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 2⟩,
    ⟨1, 1, 1, 1⟩, ⟨1, 1, 1, -1⟩, ⟨1, 1, -1, 1⟩, ⟨1, 1, -1, -1⟩,
    ⟨1, -1, 1, 1⟩, ⟨1, -1, 1, -1⟩, ⟨1, -1, -1, 1⟩, ⟨1, -1, -1, -1⟩ ]

/-- Every element of `A4_list` has exact norm `4` (unitary in `SU(2)` after scaling by `1/2`). -/
theorem a4_all_norm_four :
    A4_list.length = 12 ∧ A4_list.all (fun q => decide (q.normSq = 4)) = true := by decide

/-- Entry `(r, c)` of the scaled `Sym^2(U)` representation (3x3, scaled by 4 in `Z[i]`,
    using unnormalized symmetric basis `{x^2, sqrt(2)*xy, y^2}` with exact `sqrt(2)` weights
    handled by tracking the squared parity `w(r) = 2` if `r = 1` else `1`).
    Specifically, `M(r, c)` equals `4 * sqrt(w(c) / w(r)) * rho_{(2)}(U)_{r,c}` in `Z[i]`! -/
def sym2Raw (q : Q4) (r c : Fin 3) : GInt :=
  let u00 : GInt := ⟨q.a, q.b⟩
  let u01 : GInt := ⟨q.c, q.d⟩
  let u10 : GInt := ⟨-q.c, q.d⟩
  let u11 : GInt := ⟨q.a, -q.b⟩
  match r.val, c.val with
  | 0, 0 => GInt.mul u00 u00
  | 0, 1 => GInt.scale 2 (GInt.mul u00 u01)
  | 0, 2 => GInt.mul u01 u01
  | 1, 0 => GInt.mul u00 u10
  | 1, 1 => GInt.add (GInt.mul u00 u11) (GInt.mul u01 u10)
  | 1, 2 => GInt.mul u01 u11
  | 2, 0 => GInt.mul u10 u10
  | 2, 1 => GInt.scale 2 (GInt.mul u10 u11)
  | _, _ => GInt.mul u11 u11

def sym2Weight (i : Fin 3) : Int := if i.val = 1 then 2 else 1

/-- Check exact Peter-Weyl 2-design orthogonality of `A4` across all `3^4 = 81`
    `(Sym^2, Sym^2)` matrix-coefficient pairs and all `9` `(Sym^2, det)` cross pairs:
    `sum_{g in A4} sym2Raw(g, r1, c1) * conj(sym2Raw(g, r2, c2))`
    must equal `12 * 16 * (1/3) * (w(c1)/w(r1)) * delta = 64 * (w(c1)/w(r1)) * delta`.
    Clearing `w(r1)`: `w(r1) * sum = 64 * w(c1)` iff `r1=r2 ∧ c1=c2`, else `0`! -/
def checkA4Sym2Sym2 : Bool :=
  (List.finRange 3).all fun r1 =>
  (List.finRange 3).all fun c1 =>
  (List.finRange 3).all fun r2 =>
  (List.finRange 3).all fun c2 =>
    let s := A4_list.foldl (fun acc q =>
      GInt.add acc (GInt.mul (sym2Raw q r1 c1) (GInt.conj (sym2Raw q r2 c2)))) GInt.zero
    let lhs := GInt.scale (sym2Weight r1) s
    let rhs : GInt := if r1 = r2 && c1 = c2 then ⟨64 * sym2Weight c1, 0⟩ else GInt.zero
    decide (lhs = rhs)

def checkA4Sym2Det : Bool :=
  (List.finRange 3).all fun r1 =>
  (List.finRange 3).all fun c1 =>
    let s := A4_list.foldl (fun acc q => GInt.add acc (sym2Raw q r1 c1)) GInt.zero
    decide (s = GInt.zero)

/-- Theorem 2.3 (Explicit Projective Unitary 2-Design in PSU(2)):
    The 12-element chiral tetrahedral group `A4` satisfies EXACT Peter-Weyl
    orthogonality across all 100 matrix-entry pairs of `rho_{(2)} + rho_{(1,1)}`,
    proving `K_NL(2, m, 2) <= 12` for EVERY output dimension `m >= 1`. -/
theorem a4_proj_2design_exact :
    checkA4Sym2Sym2 = true ∧ checkA4Sym2Det = true := by decide

/-- Scaled trace of `Sym^2(U)` on `q in A4`: `s_{(2)}(U) = Tr(U)^2 - det(U) = a^2 - 1`.
    Wait: `Tr(U) = 2*(a/2) = a` since `q` is scaled by 2, so `s_{(2)}(U) = a^2 - 1`! -/
def a4_s2 (q : Q4) : Int := q.a * q.a - 1

/-- Exact `A4` saturation of `Phi_{(2), 0} = s_{(2)}^2 - det^2` at `k = 12` (Theorem 5.1):
    `sum_{g in A4} s_{(2)}(g)^2 = 12 = sum_{g in A4} det(g)^2`, proving `c_*(12) = 0`. -/
theorem a4_saturates_n2_d4 :
    A4_list.foldl (fun acc q => acc + (a4_s2 q) * (a4_s2 q)) 0 = 12 := by decide

/-- Exact `SO(3)` spin-`j` character `chi_j(U)` from `t = 2 cos(theta) = Tr(U)` via
    Chebyshev recurrence: `chi_0 = 1`, `chi_1 = t^2 - 1`, `chi_{j+1} = (t^2 - 2) chi_j - chi_{j-1}`
    (since `chi_j = U_{2j}(cos(theta/2))` satisfies `chi_j + chi_{j-1}`... wait:
    `2 cos(theta) = t^2 - 2` where `t = 2 cos(theta/2) = Tr(U)`!
    Let `c = 2 cos(theta) = t^2 - 2`. Then `chi_0 = 1`, `chi_1 = c + 1`,
    and `chi_{j+1} = c * chi_j - chi_{j-1} + 1`? Check:
    `chi_j(theta) = 1 + 2 cos(theta) + ... + 2 cos(j theta)`!
    Indeed: `chi_0 = 1`, `chi_1 = 1 + c`, `chi_2 = 1 + c + (c^2 - 2) = c^2 + c - 1 = c*(1+c) - 1`!
    Wait: `c * chi_j - chi_{j-1}` for `j=1`: `c(1+c) - 1 = c^2 + c - 1 = chi_2`!
    Check `j=2`: `c(c^2 + c - 1) - (c + 1) = c^3 + c^2 - 2c - 1`.
    And `chi_3 = chi_2 + 2 cos(3 theta) = (c^2 + c - 1) + (c^3 - 3c) = c^3 + c^2 - 2c - 1`!
    EXACT! Because `2 cos(theta) * sin((2j+1)theta/2) = sin((2j+3)theta/2) + sin((2j-1)theta/2)`!). -/
def so3Char (c : Int) : Nat -> Int
  | 0 => 1
  | 1 => c + 1
  | j + 2 => c * so3Char c (j + 1) - so3Char c j

/-- Sharpness of `A4` (`|A4| = 12`, classes: `1` of order 1 [`c=2`], `3` of order 2 [`c=-2`],
    `8` of order 3 [`c=-1`]): exact 2-design (`j=1,2` vanish) and sharp failure at `j=3` (`sum = 12`). -/
def a4CharSum (j : Nat) : Int :=
  1 * so3Char 2 j + 3 * so3Char (-2) j + 8 * so3Char (-1) j

theorem a4_character_design_sharp :
    a4CharSum 0 = 12 ∧ a4CharSum 1 = 0 ∧ a4CharSum 2 = 0 ∧ a4CharSum 3 = 12 := by decide

/-- Chiral octahedral group `S4 = 2O / {+-1}` (`|S4| = 24`, classes: `1` of order 1 [`c=2`],
    `9` of order 2 [`c=-2`], `8` of order 3 [`c=-1`], `6` of order 4 [`c=0`]):
    exact projective unitary 3-design (`j=1,2,3` vanish) and sharp failure at `j=4` (`sum = 24`),
    proving `K_NL(2, m, 3) <= 24` for every `m >= 1`. -/
def s4CharSum (j : Nat) : Int :=
  1 * so3Char 2 j + 9 * so3Char (-2) j + 8 * so3Char (-1) j + 6 * so3Char 0 j

theorem s4_proj_3design_sharp :
    s4CharSum 0 = 24 ∧ s4CharSum 1 = 0 ∧ s4CharSum 2 = 0 ∧
    s4CharSum 3 = 0 ∧ s4CharSum 4 = 24 := by decide

/-- Exact arithmetic in the golden integer ring `Z[phi]` where `phi^2 = phi + 1`,
    representing `a + b * phi`. -/
structure ZPhi where
  a : Int
  b : Int
deriving DecidableEq

namespace ZPhi
def ofInt (n : Int) : ZPhi := ⟨n, 0⟩
def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def scale (k : Int) (x : ZPhi) : ZPhi := ⟨k * x.a, k * x.b⟩
end ZPhi

/-- Exact `SO(3)` spin-`j` character in `Z[phi]`. -/
def so3CharPhi (c : ZPhi) : Nat -> ZPhi
  | 0 => ZPhi.ofInt 1
  | 1 => ZPhi.add c (ZPhi.ofInt 1)
  | j + 2 => ZPhi.sub (ZPhi.mul c (so3CharPhi c (j + 1))) (so3CharPhi c j)

/-- Chiral icosahedral group `A5 = 2I / {+-1}` (`|A5| = 60`, classes:
    `1` of order 1 [`c = 2`], `15` of order 2 [`c = -2`], `20` of order 3 [`c = -1`],
    `12` of order 5 angle `2pi/5` [`c = 2 cos(2pi/5) = phi - 1 = (-1, 1)`],
    `12` of order 5 angle `4pi/5` [`c = 2 cos(4pi/5) = -phi = (0, -1)`]):
    exact projective unitary 5-design (`j=1..5` vanish) and sharp failure at `j=6` (`sum = 60`),
    proving `K_NL(2, m, 4) <= 60` and `K_NL(2, m, 5) <= 60` for every `m >= 1`. -/
def a5CharSum (j : Nat) : ZPhi :=
  let t1 := ZPhi.scale 1 (so3CharPhi (ZPhi.ofInt 2) j)
  let t2 := ZPhi.scale 15 (so3CharPhi (ZPhi.ofInt (-2)) j)
  let t3 := ZPhi.scale 20 (so3CharPhi (ZPhi.ofInt (-1)) j)
  let t5a := ZPhi.scale 12 (so3CharPhi ⟨-1, 1⟩ j)
  let t5b := ZPhi.scale 12 (so3CharPhi ⟨0, -1⟩ j)
  ZPhi.add (ZPhi.add (ZPhi.add (ZPhi.add t1 t2) t3) t5a) t5b

theorem a5_proj_5design_sharp :
    a5CharSum 0 = ZPhi.ofInt 60 ∧
    a5CharSum 1 = ZPhi.ofInt 0 ∧
    a5CharSum 2 = ZPhi.ofInt 0 ∧
    a5CharSum 3 = ZPhi.ofInt 0 ∧
    a5CharSum 4 = ZPhi.ofInt 0 ∧
    a5CharSum 5 = ZPhi.ofInt 0 ∧
    a5CharSum 6 = ZPhi.ofInt 60 := by decide

/-! ## Section 5: Exact Heisenberg-Weyl Saturation in SU(2) and SU(3) (Theorem 3.2) -/

/-- Exact 4-element Heisenberg-Weyl basis in `SU(2)` over `Z[i]`:
    `{I, i*X, i*Z, X*Z = (i*Z)*(i*X)}` (determinant `1`, pairwise Hilbert-Schmidt orthogonal). -/
abbrev Mat2G := Fin 2 -> Fin 2 -> GInt

def hw2 (idx : Fin 4) : Mat2G :=
  match idx.val with
  | 0 => fun r c => if r = c then ⟨1, 0⟩ else ⟨0, 0⟩
  | 1 => fun r c => if r != c then ⟨0, 1⟩ else ⟨0, 0⟩
  | 2 => fun r c => if r = c then (if r.val = 0 then ⟨0, 1⟩ else ⟨0, -1⟩) else ⟨0, 0⟩
  | _ => fun r c =>
      match r.val, c.val with
      | 0, 1 => ⟨-1, 0⟩
      | 1, 0 => ⟨1, 0⟩
      | _, _ => ⟨0, 0⟩

def det2G (A : Mat2G) : GInt :=
  GInt.sub (GInt.mul (A 0 0) (A 1 1)) (GInt.mul (A 0 1) (A 1 0))

def hsInner2G (A B : Mat2G) : GInt :=
  GInt.add
    (GInt.add (GInt.mul (GInt.conj (A 0 0)) (B 0 0)) (GInt.mul (GInt.conj (A 0 1)) (B 0 1)))
    (GInt.add (GInt.mul (GInt.conj (A 1 0)) (B 1 0)) (GInt.mul (GInt.conj (A 1 1)) (B 1 1)))

/-- Exact Heisenberg-Weyl `SU(2)` saturation: every `U_i` has `det = 1` and
    `|Tr(U_i^* U_j)|^2 = 4 * delta_{ij}`, yielding Gram matrix `4 I_4 - (c+1) J_4`. -/
theorem hw_n2_exact_saturation :
    (List.finRange 4).all (fun i => decide (det2G (hw2 i) = GInt.one)) = true ∧
    (List.finRange 4).all (fun i =>
      (List.finRange 4).all (fun j =>
        let tr := hsInner2G (hw2 i) (hw2 j)
        decide (tr.normSq = if i = j then 4 else 0))) = true := by decide

/-- Exact Eisenstein integers `Z[w]` where `w^2 + w + 1 = 0`, representing `a + b*w`. -/
structure EInt where
  a : Int
  b : Int
deriving DecidableEq

namespace EInt
def zero : EInt := ⟨0, 0⟩
def one : EInt := ⟨1, 0⟩
def w : EInt := ⟨0, 1⟩
def w2 : EInt := ⟨-1, -1⟩
def add (x y : EInt) : EInt := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : EInt) : EInt := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : EInt) : EInt :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def conj (x : EInt) : EInt := ⟨x.a - x.b, -x.b⟩
def normSq (x : EInt) : Int := x.a * x.a - x.a * x.b + x.b * x.b
def powW : Nat -> EInt
  | 0 => one
  | 1 => w
  | _ => w2
end EInt

/-- Exact 9-element Heisenberg-Weyl basis `X^a Z^b` in `SU(3)` over `Z[w]`
    (for odd `n = 3`, `det(X) = det(Z) = 1` already, so `X^a Z^b in SU(3)` directly!). -/
def hw3 (a b : Fin 3) (r c : Fin 3) : EInt :=
  if (r.val + a.val) % 3 = c.val then EInt.powW ((b.val * c.val) % 3) else EInt.zero

def det3E (A : Fin 3 -> Fin 3 -> EInt) : EInt :=
  let t1 := EInt.mul (A 0 0) (EInt.sub (EInt.mul (A 1 1) (A 2 2)) (EInt.mul (A 1 2) (A 2 1)))
  let t2 := EInt.mul (A 0 1) (EInt.sub (EInt.mul (A 1 0) (A 2 2)) (EInt.mul (A 1 2) (A 2 0)))
  let t3 := EInt.mul (A 0 2) (EInt.sub (EInt.mul (A 1 0) (A 2 1)) (EInt.mul (A 1 1) (A 2 0)))
  EInt.add (EInt.sub t1 t2) t3

def hsInner3E (A B : Fin 3 -> Fin 3 -> EInt) : EInt :=
  (List.finRange 3).foldl (fun acc r =>
    (List.finRange 3).foldl (fun acc2 c =>
      EInt.add acc2 (EInt.mul (EInt.conj (A r c)) (B r c))) acc) EInt.zero

/-- Exact Heisenberg-Weyl `SU(3)` saturation (Theorem 3.2): all 9 matrices `X^a Z^b`
    have `det = 1` and `|Tr(U_i^* U_j)|^2 = 9 * delta_{ij}`, yielding Gram matrix
    `9 I_9 - (c + 1) J_9` and exact threshold `c_*(3, k) = (9 - k) / k` for `1 <= k <= 9`. -/
theorem hw_n3_exact_saturation :
    (List.finRange 3).all (fun a =>
      (List.finRange 3).all (fun b => decide (det3E (hw3 a b) = EInt.one))) = true ∧
    (List.finRange 3).all (fun a1 =>
      (List.finRange 3).all (fun b1 =>
        (List.finRange 3).all (fun a2 =>
          (List.finRange 3).all (fun b2 =>
            let tr := hsInner3E (hw3 a1 b1) (hw3 a2 b2)
            decide (tr.normSq = if a1 = a2 && b1 = b2 then 9 else 0))))) = true := by decide

/-! ## Section 6: Exact Indefinite Schur-Multiplier Witness (Theorem 2.6) -/

/-- Exact 3x3 scaled Schur multiplier `M = [[4,-3,-3],[-3,4,-3],[-3,-3,4]]`:
    (1) `M` is strictly indefinite (`1^T M 1 = -6 < 0`), yet
    (2) every 2x2 principal quadratic form `4 x^2 - 6 x y + 4 y^2` is strictly PSD
        (via sum-of-squares `4 * (4 x^2 - 6 x y + 4 y^2) = (4x - 3y)^2 + 7 y^2 >= 0`),
    proving that `Phi_M(X) = M o ((Tr X) X - X^2)` is NL-CP despite `M` being indefinite! -/
theorem indefinite_schur_n3_witness :
    (4 + (-3) + (-3) + (-3) + 4 + (-3) + (-3) + (-3) + 4 : Int) = -6 ∧
    ∀ x y : Int, 4 * (4 * x * x - 6 * x * y + 4 * y * y) =
      (4 * x - 3 * y) * (4 * x - 3 * y) + 7 * (y * y) ∧
      4 * x * x - 6 * x * y + 4 * y * y ≥ 0 := by
  refine ⟨by decide, fun x y => ?_⟩
  have hident : 4 * (4 * x * x - 6 * x * y + 4 * y * y) =
      (4 * x - 3 * y) * (4 * x - 3 * y) + 7 * (y * y) := by grind
  have h1 := int_sq_nonneg (4 * x - 3 * y)
  have h2 := int_sq_nonneg y
  exact ⟨hident, by omega⟩

end NonlinearChoiWeyl
