/-!
# Third-Moment Cubic-Lattice Obstructions Beyond F_mu > 0 and E_mu > 0
Standalone Lean 4.36.0 (Init-only, zero Mathlib, zero Classical.choice).
-/

namespace NonAbelianSeidel

/-- Exact Newton power sums for a monic cubic x^3 - e1 x^2 + e2 x - e3 = (x - a)(x - b)(x - c). -/
theorem cubic_newton_s3 (a b c : Int) :
    let e1 := a + b + c
    let e2 := a * b + b * c + c * a
    let e3 := a * b * c
    a * a * a + b * b * b + c * c * c = e1 * e1 * e1 - 3 * e1 * e2 + 3 * e3 := by
  dsimp only
  have h3 : ∀ x : Int, 3 * x = x + x + x := fun x => by omega
  simp only [Int.add_mul, Int.mul_add, h3]
  have hcomm :
      a * b * a = a * a * b ∧ b * a * a = a * a * b ∧
      a * c * a = a * a * c ∧ c * a * a = a * a * c ∧
      b * a * b = a * b * b ∧ b * b * a = a * b * b ∧
      b * c * b = b * b * c ∧ c * b * b = b * b * c ∧
      c * a * c = a * c * c ∧ c * c * a = a * c * c ∧
      c * b * c = b * c * c ∧ c * c * b = b * c * c ∧
      a * c * b = a * b * c ∧ b * a * c = a * b * c ∧
      b * c * a = a * b * c ∧ c * a * b = a * b * c ∧
      c * b * a = a * b * c := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [Int.mul_left_comm, Int.mul_comm]
  simp only [Int.mul_assoc] at hcomm ⊢
  omega

/-- Cubic discriminant as an exact quadratic in e3:
    Delta(e1, e2, e3) = -27 e3^2 + (18 e1 e2 - 4 e1^3) e3 + (e1^2 e2^2 - 4 e2^3). -/
def cubicDisc (e1 e2 e3 : Int) : Int :=
  -27 * e3 * e3 + (18 * e1 * e2 - 4 * e1 * e1 * e1) * e3 + (e1 * e1 * e2 * e2 - 4 * e2 * e2 * e2)

private theorem neg_sub_sq (k u : Int) : (-k - u) * (-k - u) = k * k + 2 * k * u + u * u := by
  have h1 : -k - u = -(k + u) := by omega
  rw [h1, Int.neg_mul_neg, Int.add_mul, Int.mul_add, Int.mul_add]
  have hc : u * k = k * u := Int.mul_comm u k
  have h2 : k * u + k * u = 2 * k * u := by
    rw [Int.mul_assoc]; omega
  omega

/-- For D_7 at d = 11, N_0 = 15 (ell = 4, m = 3, r = 3, e1 = -1, e2 = -64),
    every integer e3 <= -178 yields strictly negative cubic discriminant Delta < 0. -/
theorem d7_d11_N15_disc_forces_e3_ge_neg177 (e3 : Int) (h : e3 ≤ -178) :
    cubicDisc (-1) (-64) e3 < 0 := by
  unfold cubicDisc
  have h1 : 18 * (-1 : Int) * (-64) - 4 * (-1) * (-1) * (-1) = 1156 := by decide
  have h2 : (-1 : Int) * (-1) * (-64) * (-64) - 4 * (-64) * (-64) * (-64) = 1052672 := by decide
  rw [h1, h2]
  let u : Int := -178 - e3
  have hu : 0 ≤ u := by omega
  have he : e3 = -178 - u := by omega
  rw [he]
  have hsq : (-178 - u) * (-178 - u) = 31684 + 356 * u + u * u := by
    have := neg_sub_sq 178 u
    omega
  have hu2 : 0 ≤ u * u := Int.mul_nonneg hu hu
  have hsub : -27 * (-178 - u) * (-178 - u) = -27 * ((-178 - u) * (-178 - u)) := by
    rw [Int.mul_assoc]
  rw [hsub, hsq, Int.mul_add, Int.mul_add, Int.mul_sub]
  omega

/-- At the unique surviving integer e3 = -177 for D_7 (d = 11, N_0 = 15, ell = 4, T_3 = 88),
    Master Cauchy-Schwarz F_mu = 386 > 0 passes, yet Tr(A^3) = -372 fails Tr(A^3) === 15^3 (mod 12). -/
theorem d7_d11_N15_singleton_fails_mod12 :
    let N0 : Int := 15
    let ell0 : Int := 4
    let S1 : Int := -1
    let S2 : Int := 129
    let e1 : Int := -1
    let e2 : Int := -64
    let e3 : Int := -177
    let tr3 := ell0 * 88 + (e1 * e1 * e1 - 3 * e1 * e2 + 3 * e3)
    3 * S2 - S1 * S1 = 386 ∧
    cubicDisc e1 e2 e3 > 0 ∧
    tr3 = -372 ∧
    ¬ (12 ∣ (tr3 - N0 * N0 * N0)) := by
  dsimp only [cubicDisc]
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨k, hk⟩
  omega

/-- For non-abelian F_21 (S_3) at d = 25, N_0 = 36 (ell = 11, m = 3, r = 3, e1 = -8, e2 = -220),
    every integer e3 <= -819 yields strictly negative cubic discriminant Delta < 0. -/
theorem f21_d25_N36_disc_forces_e3_ge_neg818 (e3 : Int) (h : e3 ≤ -819) :
    cubicDisc (-8) (-220) e3 < 0 := by
  unfold cubicDisc
  have h1 : 18 * (-8 : Int) * (-220) - 4 * (-8) * (-8) * (-8) = 33728 := by decide
  have h2 : (-8 : Int) * (-8) * (-220) * (-220) - 4 * (-220) * (-220) * (-220) = 45689600 := by decide
  rw [h1, h2]
  let u : Int := -819 - e3
  have hu : 0 ≤ u := by omega
  have he : e3 = -819 - u := by omega
  rw [he]
  have hsq : (-819 - u) * (-819 - u) = 670761 + 1638 * u + u * u := by
    have := neg_sub_sq 819 u
    omega
  have hu2 : 0 ≤ u * u := Int.mul_nonneg hu hu
  have hsub : -27 * (-819 - u) * (-819 - u) = -27 * ((-819 - u) * (-819 - u)) := by
    rw [Int.mul_assoc]
  rw [hsub, hsq, Int.mul_add, Int.mul_add, Int.mul_sub]
  omega

/-- Combining e3 >= -818 (from Delta >= 0) with e3 <= -819 (from f(mu_21) < -818) produces
    an empty integer interval on F_21 (d = 25, N_0 = 36) even though Master CS F_mu = 1448 > 0. -/
theorem f21_d25_N36_empty_integer_interval (e3 : Int)
    (hdisc : 0 ≤ cubicDisc (-8) (-220) e3) (hmu : e3 ≤ -819) : False := by
  have hneg := f21_d25_N36_disc_forces_e3_ge_neg818 e3 hmu
  omega

/-- Sharp breakdown at k = 9: for the 5x5 triangle-flip matrix A_k9 (K_3 + 2 isolated, |E| = 3, T = 1),
    Tr(A^9) - 5^9 = -1898076 is divisible by 12 = 4*rad_odd(9) but NOT by 36 = 4*9 (rem 24). -/
theorem k9_breakdown_exact_witness :
    let diff9 : Int := -1898076
    (12 ∣ diff9) ∧ ¬ (36 ∣ diff9) := by
  dsimp only
  refine ⟨⟨-158173, by decide⟩, ?_⟩
  rintro ⟨k, hk⟩
  omega

end NonAbelianSeidel
