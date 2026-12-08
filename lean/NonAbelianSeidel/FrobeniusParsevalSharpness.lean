/-!
# Balanced-Coset Frobenius Parseval Identities and All-Prime Sharpness
Standalone Lean 4.36.0 (Init-only, zero Mathlib, zero Classical.choice).
-/

namespace NonAbelianSeidel

/-- Exact Parseval-Frobenius squared-norm identity on AGL(1, p) with balanced cosets |S_b| = 1:
    (p - 1) * T_2 + r^2 = n^2 where n = p(p - 1), r = p - 1, T_2 = (p - 1)(p^2 - 1). -/
theorem agl_parseval_trace_norm (p : Int) :
    (p - 1) * ((p - 1) * (p * p - 1)) + (p - 1) * (p - 1) = (p * (p - 1)) * (p * (p - 1)) := by
  have h1 : (p - 1) * (p * p - 1) + (p - 1) = (p - 1) * (p * p) := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_add_cancel]
  calc
    (p - 1) * ((p - 1) * (p * p - 1)) + (p - 1) * (p - 1)
        = (p - 1) * ((p - 1) * (p * p - 1) + (p - 1)) := by rw [Int.mul_add]
    _ = (p - 1) * ((p - 1) * (p * p)) := by rw [h1]
    _ = (p * (p - 1)) * (p * (p - 1)) := by
          rw [Int.mul_comm p (p - 1)]
          simp only [Int.mul_assoc, Int.mul_left_comm]

/-- Exact Master Galois-CS sharpness ratio on AGL(1, p):
    p * (k + 1) * T_2 = (p + 1) * n^2 where k = p - 1, n = p(p - 1), T_2 = (p - 1)(p^2 - 1). -/
theorem agl_sharpness_ratio_identity (p : Int) :
    p * (p * ((p - 1) * (p * p - 1))) = (p + 1) * ((p * (p - 1)) * (p * (p - 1))) := by
  have hdiff : p * p - 1 = (p + 1) * (p - 1) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  rw [hdiff]
  simp only [Int.mul_left_comm, Int.mul_comm]

/-- Universal all-prime (p >= 5), all-t >= 1 sharpness margin on AGL(1, p):
    (n*t + 1)^2 < p * t^2 * T_2 with n = p(p - 1), T_2 = (p - 1)(p^2 - 1). -/
theorem agl_all_t_sharpness (p t : Int) (hp : 5 ≤ p) (ht : 1 ≤ t) :
    (p * (p - 1) * t + 1) * (p * (p - 1) * t + 1) <
      p * (t * t) * ((p - 1) * (p * p - 1)) := by
  have h_id :
      p * (t * t) * ((p - 1) * (p * p - 1)) - (p * (p - 1) * t + 1) * (p * (p - 1) * t + 1) =
        p * (p - 1) * ((p - 1) * (t * t) - 2 * t) - 1 := by
    have hp2 : p * p - 1 = p * (p - 1) + (p - 1) := by
      rw [Int.mul_sub, Int.mul_one]; omega
    have lhs_exp :
        p * (t * t) * ((p - 1) * (p * p - 1)) =
          p * (p - 1) * (p * (p - 1)) * (t * t) + p * (p - 1) * ((p - 1) * (t * t)) := by
      rw [hp2, Int.mul_add, Int.mul_add]
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have rhs_exp :
        (p * (p - 1) * t + 1) * (p * (p - 1) * t + 1) =
          p * (p - 1) * (p * (p - 1)) * (t * t) + p * (p - 1) * (2 * t) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      have h2t : p * (p - 1) * t + p * (p - 1) * t = p * (p - 1) * (2 * t) := by
        rw [Int.mul_comm 2 t, ← Int.mul_assoc, Int.mul_comm (p * (p - 1) * t) 2]
        omega
      have hsq : p * (p - 1) * t * (p * (p - 1) * t) = p * (p - 1) * (p * (p - 1)) * (t * t) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    have hmul_sub :
        p * (p - 1) * ((p - 1) * (t * t)) - p * (p - 1) * (2 * t) =
          p * (p - 1) * ((p - 1) * (t * t) - 2 * t) := by
      exact (Int.mul_sub (p * (p - 1)) ((p - 1) * (t * t)) (2 * t)).symm
    omega
  have hp1 : 4 ≤ p - 1 := by omega
  have ht2 : t ≤ t * t := by
    have h0 : 0 ≤ t * (t - 1) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub, Int.mul_one] at h0; omega
  have hinner : 2 ≤ (p - 1) * (t * t) - 2 * t := by
    have h1 : 4 * (t * t) ≤ (p - 1) * (t * t) := Int.mul_le_mul_of_nonneg_right hp1 (by omega)
    omega
  have hpp1 : 20 ≤ p * (p - 1) := by
    have h1 : 5 * 4 ≤ p * (p - 1) := Int.mul_le_mul hp hp1 (by omega) (by omega)
    omega
  have hprod : 40 ≤ p * (p - 1) * ((p - 1) * (t * t) - 2 * t) := by
    have h1 : 20 * 2 ≤ p * (p - 1) * ((p - 1) * (t * t) - 2 * t) :=
      Int.mul_le_mul hpp1 hinner (by omega) (by omega)
    omega
  omega

/-- Exact Parseval-Frobenius squared-norm identity on AGL^+(1, p) (p = 2r + 1, odd r >= 3):
    2r * T_2 + r^2 = n^2 where n = (2r + 1)r and T_2 = 2 r^2 (r + 1). -/
theorem agl_plus_parseval_trace_norm (r : Int) :
    (2 * r) * (2 * r * r * (r + 1)) + r * r = ((2 * r + 1) * r) * ((2 * r + 1) * r) := by
  have hsq2 : (2 * r + 1) * (2 * r + 1) = 4 * r * r + 4 * r + 1 := by
    have h22 : (2 * r) * (2 * r) = 4 * r * r := by
      calc (2 * r) * (2 * r) = (2 * 2) * (r * r) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = 4 * (r * r) := rfl
      _ = 4 * r * r := by rw [Int.mul_assoc]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one, h22]
    omega
  have hlhs : (2 * r) * (2 * r * r * (r + 1)) = (4 * r * r + 4 * r) * (r * r) := by
    have h22 : (2 * r) * (2 * (r * r)) = (4 * r) * (r * r) := by
      calc (2 * r) * (2 * (r * r)) = (2 * 2) * (r * (r * r)) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = 4 * (r * (r * r)) := rfl
      _ = (4 * r) * (r * r) := by rw [Int.mul_assoc]
    calc
      (2 * r) * (2 * r * r * (r + 1))
          = ((2 * r) * (2 * (r * r))) * (r + 1) := by simp only [Int.mul_assoc]
      _ = ((4 * r) * (r * r)) * (r + 1) := by rw [h22]
      _ = (4 * r * (r + 1)) * (r * r) := by simp only [Int.mul_assoc, Int.mul_comm (r * r) (r + 1)]
      _ = (4 * r * r + 4 * r) * (r * r) := by rw [Int.mul_add, Int.mul_one]
  calc
    (2 * r) * (2 * r * r * (r + 1)) + r * r
        = (4 * r * r + 4 * r) * (r * r) + 1 * (r * r) := by rw [hlhs, Int.one_mul]
    _ = (4 * r * r + 4 * r + 1) * (r * r) := by rw [← Int.add_mul]
    _ = ((2 * r + 1) * (2 * r + 1)) * (r * r) := by rw [hsq2]
    _ = ((2 * r + 1) * r) * ((2 * r + 1) * r) := by simp only [Int.mul_assoc, Int.mul_left_comm]

/-- Universal all-prime (p = 2r + 1 >= 7, r >= 3), all-t >= 1 sharpness margin on AGL^+(1, p):
    (n*t + 1)^2 < (2r + 1) * t^2 * (2 r^2 (r + 1)). -/
theorem agl_plus_all_t_sharpness (r t : Int) (hr : 3 ≤ r) (ht : 1 ≤ t) :
    ((2 * r + 1) * r * t + 1) * ((2 * r + 1) * r * t + 1) <
      (2 * r + 1) * (t * t) * (2 * r * r * (r + 1)) := by
  have h_id :
      (2 * r + 1) * (t * t) * (2 * r * r * (r + 1)) -
        ((2 * r + 1) * r * t + 1) * ((2 * r + 1) * r * t + 1) =
        (2 * r + 1) * r * (r * (t * t) - 2 * t) - 1 := by
    have h1 : 2 * r * r * (r + 1) = (2 * r + 1) * r * r + r * r := by
      have ha : 2 * r * r * (r + 1) = 2 * r * r * r + 2 * (r * r) := by
        rw [Int.mul_add, Int.mul_one, Int.mul_assoc 2 r r]
      have hb : (2 * r + 1) * r * r = 2 * r * r * r + r * r := by
        rw [Int.add_mul, Int.one_mul, Int.add_mul]
      omega
    have hlhs :
        (2 * r + 1) * (t * t) * (2 * r * r * (r + 1)) =
          (2 * r + 1) * r * ((2 * r + 1) * r) * (t * t) + (2 * r + 1) * r * (r * (t * t)) := by
      rw [h1, Int.mul_add]
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hrhs :
        ((2 * r + 1) * r * t + 1) * ((2 * r + 1) * r * t + 1) =
          (2 * r + 1) * r * ((2 * r + 1) * r) * (t * t) + (2 * r + 1) * r * (2 * t) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      have hsq : ((2 * r + 1) * r * t) * ((2 * r + 1) * r * t) =
          (2 * r + 1) * r * ((2 * r + 1) * r) * (t * t) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have hlin : (2 * r + 1) * r * t + (2 * r + 1) * r * t = (2 * r + 1) * r * (2 * t) := by
        rw [Int.mul_comm 2 t, ← Int.mul_assoc, Int.mul_comm ((2 * r + 1) * r * t) 2]
        omega
      omega
    have hsub :
        (2 * r + 1) * r * (r * (t * t)) - (2 * r + 1) * r * (2 * t) =
          (2 * r + 1) * r * (r * (t * t) - 2 * t) := by
      exact (Int.mul_sub ((2 * r + 1) * r) (r * (t * t)) (2 * t)).symm
    omega
  have ht2 : t ≤ t * t := by
    have h0 : 0 ≤ t * (t - 1) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub, Int.mul_one] at h0; omega
  have hinner : 1 ≤ r * (t * t) - 2 * t := by
    have h1 : 3 * (t * t) ≤ r * (t * t) := Int.mul_le_mul_of_nonneg_right hr (by omega)
    omega
  have hnr : 21 ≤ (2 * r + 1) * r := by
    have h1 : 7 * 3 ≤ (2 * r + 1) * r := Int.mul_le_mul (by omega) hr (by omega) (by omega)
    omega
  have hprod : 21 ≤ (2 * r + 1) * r * (r * (t * t) - 2 * t) := by
    have h1 : 21 * 1 ≤ (2 * r + 1) * r * (r * (t * t) - 2 * t) :=
      Int.mul_le_mul hnr hinner (by omega) (by omega)
    omega
  omega

/-- Upper bound on the Galois-trace border slope on AGL(1, p):
    4 * p * (p - 1) * (p^2 - 1) < (2 * p * (p - 1) + (p - 1))^2,
    proving slope_Gal = sqrt((k + 1) T_2) - n < (p - 1) / 2 uniformly for all p >= 5. -/
theorem agl_galois_slope_lt_half_r (p : Int) (hp : 5 ≤ p) :
    4 * (p * ((p - 1) * (p * p - 1))) < (2 * (p * (p - 1)) + (p - 1)) * (2 * (p * (p - 1)) + (p - 1)) := by
  have hleft : 2 * (p * (p - 1)) + (p - 1) = (2 * p + 1) * (p - 1) := by
    rw [Int.add_mul, Int.one_mul]; simp only [Int.mul_assoc]
  rw [hleft]
  have h2p : (2 * p + 1) * (2 * p + 1) = (4 * p * p + 4 * p) + 1 := by
    have h22 : (2 * p) * (2 * p) = 4 * p * p := by
      calc (2 * p) * (2 * p) = (2 * 2) * (p * p) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = 4 * (p * p) := rfl
      _ = 4 * p * p := by rw [Int.mul_assoc]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one, h22]
    omega
  have hsq : ((2 * p + 1) * (p - 1)) * ((2 * p + 1) * (p - 1)) =
      (4 * p * p + 4 * p) * ((p - 1) * (p - 1)) + (p - 1) * (p - 1) := by
    calc
      ((2 * p + 1) * (p - 1)) * ((2 * p + 1) * (p - 1))
          = ((2 * p + 1) * (2 * p + 1)) * ((p - 1) * (p - 1)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = ((4 * p * p + 4 * p) + 1) * ((p - 1) * (p - 1)) := by rw [h2p]
      _ = (4 * p * p + 4 * p) * ((p - 1) * (p - 1)) + (p - 1) * (p - 1) := by
            rw [Int.add_mul, Int.one_mul]
  have hrt : 4 * (p * ((p - 1) * (p * p - 1))) =
      (4 * p * p + 4 * p) * ((p - 1) * (p - 1)) := by
    have hp2 : p * p - 1 = (p + 1) * (p - 1) := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
    rw [hp2]
    have h4p : 4 * p * (p + 1) = 4 * p * p + 4 * p := by
      rw [Int.mul_add, Int.mul_one]
    calc
      4 * (p * ((p - 1) * ((p + 1) * (p - 1))))
          = (4 * p * (p + 1)) * ((p - 1) * (p - 1)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (4 * p * p + 4 * p) * ((p - 1) * (p - 1)) := by rw [h4p]
  rw [hsq, hrt]
  have hpos : 0 < (p - 1) * (p - 1) := Int.mul_pos (by omega) (by omega)
  omega

end NonAbelianSeidel
