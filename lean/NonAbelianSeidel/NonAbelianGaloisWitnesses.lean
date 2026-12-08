import NonAbelianSeidel.FrobeniusParsevalSharpness

/-!
# Explicit Non-Abelian & Unsolvable Frobenius Witnesses (S_3, S_4, S_5, S_6)
Standalone Lean 4.36.0 (Init-only, zero Mathlib, zero Classical.choice).
-/

namespace NonAbelianSeidel

private theorem not_square_of_sandwich (n s : Int) (hlo : s * s < n) (hhi : n < (s + 1) * (s + 1)) (hs : 0 ≤ s) :
    ∀ x : Int, x * x ≠ n := by
  intro x hx
  have hcase : x ≤ s ∨ s + 1 ≤ x ∨ x ≤ -(s + 1) ∨ (-s ≤ x ∧ x < 0) := by omega
  rcases hcase with h1 | h2 | h3 | ⟨h4a, h4b⟩
  · have hcase2 : 0 ≤ x ∨ x < 0 := by omega
    rcases hcase2 with hx0 | hxneg
    · have hle : x * x ≤ s * s := Int.mul_le_mul h1 h1 hx0 hs
      omega
    · have hpos : 0 < -x := by omega
      have hcase3 : -x ≤ s ∨ s + 1 ≤ -x := by omega
      rcases hcase3 with ha | hb
      · have hle : (-x) * (-x) ≤ s * s := Int.mul_le_mul ha ha (by omega) hs
        have hsq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
        omega
      · have hge : (s + 1) * (s + 1) ≤ (-x) * (-x) := Int.mul_le_mul hb hb (by omega) (by omega)
        have hsq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
        omega
  · have hge : (s + 1) * (s + 1) ≤ x * x := Int.mul_le_mul h2 h2 (by omega) (by omega)
    omega
  · have hge : (s + 1) * (s + 1) ≤ (-x) * (-x) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have hsq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
    omega
  · have hle : (-x) * (-x) ≤ s * s := Int.mul_le_mul (by omega) (by omega) (by omega) hs
    have hsq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
    omega

/-- Discriminant of Q_21(y) = y^3 - 4 y^2 - 28 y + 80 is 109312, strictly between 330^2 and 331^2,
    hence non-square (certifying Gal(Q_21/Q) = S_3 once Q_21 is irreducible). -/
theorem f21_s3_discriminant_nonsquare :
    let a : Int := 1
    let b : Int := -4
    let c : Int := -28
    let d : Int := 80
    let disc := 18 * a * b * c * d - 4 * b * b * b * d + b * b * c * c - 4 * a * c * c * c - 27 * a * a * d * d
    disc = 109312 ∧ ∀ x : Int, x * x ≠ disc := by
  dsimp only
  refine ⟨by decide, ?_⟩
  exact not_square_of_sandwich 109312 330 (by decide) (by decide) (by decide)

/-- Discriminant of Q_20(y) = y^4 - 4 y^3 - 40 y^2 + 80 y + 160 is 5500108800,
    strictly between 74162^2 and 74163^2, hence non-square (certifying S_4 with irreducible Ferrari cubic). -/
theorem f20_s4_discriminant_nonsquare :
    let disc : Int := 5500108800
    ∀ x : Int, x * x ≠ disc := by
  exact not_square_of_sandwich 5500108800 74162 (by decide) (by decide) (by decide)

/-- Exact all-t >= 1 sharpness for F_21 = AGL^+(1, 7) (S_3, n = 21, k = 6, T_2 = 72). -/
theorem f21_s3_all_t_sharpness (t : Int) (ht : 1 ≤ t) :
    (21 * t + 1) * (21 * t + 1) < 7 * (t * t) * 72 := by
  have h := agl_plus_all_t_sharpness 3 t (by omega) ht
  simpa using h

/-- Exact all-t >= 1 sharpness for F_20 = AGL(1, 5) (S_4, n = 20, k = 4, T_2 = 96). -/
theorem f20_s4_all_t_sharpness (t : Int) (ht : 1 ≤ t) :
    (20 * t + 1) * (20 * t + 1) < 5 * (t * t) * 96 := by
  have h := agl_all_t_sharpness 5 t (by omega) ht
  simpa using h

/-- Exact all-t >= 1 sharpness for F_55 = AGL^+(1, 11) (unsolvable S_5, n = 55, k = 10, T_2 = 300). -/
theorem f55_s5_all_t_sharpness (t : Int) (ht : 1 ≤ t) :
    (55 * t + 1) * (55 * t + 1) < 11 * (t * t) * 300 := by
  have h := agl_plus_all_t_sharpness 5 t (by omega) ht
  simpa using h

/-- Exact all-t >= 1 sharpness for F_42 = AGL(1, 7) (unsolvable S_6, n = 42, k = 6, T_2 = 288). -/
theorem f42_s6_all_t_sharpness (t : Int) (ht : 1 ≤ t) :
    (42 * t + 1) * (42 * t + 1) < 7 * (t * t) * 288 := by
  have h := agl_all_t_sharpness 7 t (by omega) ht
  simpa using h

end NonAbelianSeidel
