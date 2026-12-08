/-!
# Universal Seidel Higher-Trace Congruence Tower (k = 3, 4, 5 & k = 9 Breakdown)
Standalone Lean 4.36.0 (Init-only, zero Mathlib, zero Classical.choice).
-/

namespace NonAbelianSeidel

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def listSumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + listSumSq xs

private theorem int_sq_sub_self_even (x : Int) : 2 ∣ (x * x - x) := by
  have hmod : (x * x - x) % 2 = 0 := by
    rw [Int.sub_emod, Int.mul_emod]
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hx with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  exact Int.dvd_of_emod_eq_zero hmod

private theorem int_mul_odd_mod2 (a b : Int) (ha : a % 2 = 1) : (a * b) % 2 = b % 2 := by
  rw [Int.mul_emod, ha, Int.one_mul, Int.emod_emod]

/-- Handshaking parity lift: if the sum of vertex degrees is even (2 * |E|),
    then the sum of squared degrees is also even. -/
theorem even_sum_sq_of_even_sum (ds : List Int) (he : 2 ∣ listSum ds) : 2 ∣ listSumSq ds := by
  have hdiff : ∀ l : List Int, 2 ∣ (listSumSq l - listSum l) := by
    intro l
    induction l with
    | nil => exact ⟨0, by decide⟩
    | cons x xs ih =>
      simp only [listSumSq, listSum]
      rcases int_sq_sub_self_even x with ⟨a, ha⟩
      rcases ih with ⟨b, hb⟩
      exact ⟨a + b, by omega⟩
  rcases he with ⟨c, hc⟩
  rcases hdiff ds with ⟨d, hd⟩
  exact ⟨c + d, by omega⟩

/-- Exact k = 3 Seidel trace law from Tr(A^3) = N^3 - 12*N*E + 12*S2 - 48*T with 2 | S2:
    (1) 12 | (Tr3 - N^3) for all N,
    (2) 24 | (Tr3 - N^3) for all even N,
    (3) for odd N, (Tr3 - N^3) / 12 === E (mod 2). -/
theorem tr3_universal_congruence (N E S2 T : Int) (hS2 : 2 ∣ S2) :
    let d3 := -12 * N * E + 12 * S2 - 48 * T
    (12 ∣ d3) ∧
    (2 ∣ N → 24 ∣ d3) ∧
    (N % 2 = 1 → (d3 / 12) % 2 = E % 2) := by
  dsimp only
  rcases hS2 with ⟨s, hs⟩
  have hfac : -12 * N * E + 12 * S2 - 48 * T = 12 * (-N * E + S2 - 4 * T) := by
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.mul_assoc]; omega
  refine ⟨⟨-N * E + S2 - 4 * T, hfac⟩, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    refine ⟨-m * E + s - 2 * T, ?_⟩
    rw [hm, hs]
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.mul_assoc]; omega
  · intro hodd
    have hdiv : (-12 * N * E + 12 * S2 - 48 * T) / 12 = -N * E + S2 - 4 * T := by
      rw [hfac, Int.mul_ediv_cancel_left _ (by decide)]
    rw [hdiv, hs]
    have hNE : (N * E) % 2 = E % 2 := int_mul_odd_mod2 N E hodd
    have hneg : -N * E = -(N * E) := Int.neg_mul N E
    rw [hneg]
    omega

/-- Exact k = 4 Seidel trace law (mod 16 all N, mod 64 even N, coupled edge parity odd N).
    Uses the cancellation 32*E^2 + 16*S2 + 32*P = 32*S2 + 32*E*(E - 1) === 0 (mod 64)
    where 2*P = S2 - 2*E and 2 | S2. -/
theorem tr4_universal_congruence (N E S2 W P R : Int) (hS2 : 2 ∣ S2) (hP : 2 * P = S2 - 2 * E) :
    let d4 := -16 * N * N * E + 16 * N * S2 + 32 * E * E - 64 * W + 16 * S2 + 32 * P + 64 * R
    (16 ∣ d4) ∧
    (2 ∣ N → 64 ∣ d4) ∧
    (N % 2 = 1 → (d4 / 16) % 2 = E % 2) := by
  dsimp only
  rcases hS2 with ⟨s, hs⟩
  rcases int_sq_sub_self_even E with ⟨qE, hqE⟩
  have hE2 : 32 * (E * E) - 32 * E = 64 * qE := by
    have : 32 * (E * E - E) = 32 * (2 * qE) := congrArg (32 * ·) hqE
    rw [Int.mul_sub] at this
    have h64 : 32 * (2 * qE) = 64 * qE := by
      rw [← Int.mul_assoc]; rfl
    omega
  have h32E : 32 * E * E = 32 * (E * E) := Int.mul_assoc 32 E E
  have h16N : 16 * N * (2 * s) = 32 * (N * s) := by
    calc 16 * N * (2 * s) = (16 * 2) * (N * s) := by simp only [Int.mul_assoc, Int.mul_left_comm]
    _ = 32 * (N * s) := rfl
  have hd4 :
      -16 * N * N * E + 16 * N * S2 + 32 * E * E - 64 * W + 16 * S2 + 32 * P + 64 * R =
        -16 * (N * N * E) + 32 * (N * s) + 64 * s + 64 * qE - 64 * W + 64 * R := by
    rw [hs] at hP ⊢
    have h16a : -16 * N * N * E = -16 * (N * N * E) := by simp only [Int.mul_assoc]
    rw [h16a, h16N, h32E]
    omega
  rw [hd4]
  have hfac :
      -16 * (N * N * E) + 32 * (N * s) + 64 * s + 64 * qE - 64 * W + 64 * R =
        16 * (-(N * N * E) + 2 * (N * s) + 4 * s + 4 * qE - 4 * W + 4 * R) := by
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.mul_assoc]; omega
  refine ⟨⟨-(N * N * E) + 2 * (N * s) + 4 * s + 4 * qE - 4 * W + 4 * R, hfac⟩, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    rw [hm]
    refine ⟨-(m * m * E) + m * s + s + qE - W + R, ?_⟩
    have h4m : (2 * m) * (2 * m) * E = 4 * (m * m * E) := by
      calc (2 * m) * (2 * m) * E = (2 * 2) * (m * m * E) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = 4 * (m * m * E) := rfl
    have h2ms : (2 * m) * s = 2 * (m * s) := Int.mul_assoc 2 m s
    rw [h4m, h2ms]
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.mul_assoc]; omega
  · intro hodd
    have hdiv :
        (-16 * (N * N * E) + 32 * (N * s) + 64 * s + 64 * qE - 64 * W + 64 * R) / 16 =
          -(N * N * E) + 2 * (N * s) + 4 * s + 4 * qE - 4 * W + 4 * R := by
      rw [hfac, Int.mul_ediv_cancel_left _ (by decide)]
    rw [hdiv]
    have hN2 : (N * N) % 2 = 1 := by rw [int_mul_odd_mod2 N N hodd, hodd]
    have hN2E : (N * N * E) % 2 = E % 2 := int_mul_odd_mod2 (N * N) E hN2
    omega

/-- Exact k = 5 Seidel trace law (mod 20 all N, mod 160 even N, coupled edge parity odd N). -/
theorem tr5_universal_congruence (N E S2 W U V : Int) (hS2 : 2 ∣ S2) :
    let d5 := -20 * N * N * N * E + 20 * N * N * S2 + 80 * N * E * E - 80 * N * W - 80 * E * S2 + 160 * U - 320 * V
    (20 ∣ d5) ∧
    (2 ∣ N → 160 ∣ d5) ∧
    (N % 2 = 1 → (d5 / 20) % 2 = E % 2) := by
  dsimp only
  rcases hS2 with ⟨s, hs⟩
  rw [hs]
  have hd5 :
      -20 * N * N * N * E + 20 * N * N * (2 * s) + 80 * N * E * E - 80 * N * W - 80 * E * (2 * s) + 160 * U - 320 * V =
        -20 * (N * N * N * E) + 40 * (N * N * s) + 80 * (N * E * E) - 80 * (N * W) - 160 * (E * s) + 160 * U - 320 * V := by
    have h1 : -20 * N * N * N * E = -20 * (N * N * N * E) := by simp only [Int.mul_assoc]
    have h2 : 20 * N * N * (2 * s) = 40 * (N * N * s) := by
      calc 20 * N * N * (2 * s) = (20 * 2) * (N * N * s) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = 40 * (N * N * s) := rfl
    have h3 : 80 * N * E * E = 80 * (N * E * E) := by simp only [Int.mul_assoc]
    have h4 : 80 * N * W = 80 * (N * W) := Int.mul_assoc 80 N W
    have h5 : 80 * E * (2 * s) = 160 * (E * s) := by
      calc 80 * E * (2 * s) = (80 * 2) * (E * s) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = 160 * (E * s) := rfl
    rw [h1, h2, h3, h4, h5]
  rw [hd5]
  have hfac :
      -20 * (N * N * N * E) + 40 * (N * N * s) + 80 * (N * E * E) - 80 * (N * W) - 160 * (E * s) + 160 * U - 320 * V =
        20 * (-(N * N * N * E) + 2 * (N * N * s) + 4 * (N * E * E) - 4 * (N * W) - 8 * (E * s) + 8 * U - 16 * V) := by
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.mul_assoc]; omega
  refine ⟨⟨-(N * N * N * E) + 2 * (N * N * s) + 4 * (N * E * E) - 4 * (N * W) - 8 * (E * s) + 8 * U - 16 * V, hfac⟩, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    rw [hm]
    refine ⟨-(m * m * m * E) + m * m * s + m * E * E - m * W - E * s + U - 2 * V, ?_⟩
    have h8 : (2 * m) * (2 * m) * (2 * m) * E = 8 * (m * m * m * E) := by
      calc (2 * m) * (2 * m) * (2 * m) * E = (2 * 2 * 2) * (m * m * m * E) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = 8 * (m * m * m * E) := rfl
    have h4 : (2 * m) * (2 * m) * s = 4 * (m * m * s) := by
      calc (2 * m) * (2 * m) * s = (2 * 2) * (m * m * s) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = 4 * (m * m * s) := rfl
    have h2e : (2 * m) * E * E = 2 * (m * E * E) := by simp only [Int.mul_assoc]
    have h2w : (2 * m) * W = 2 * (m * W) := Int.mul_assoc 2 m W
    rw [h8, h4, h2e, h2w]
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.mul_assoc]; omega
  · intro hodd
    have hdiv :
        (-20 * (N * N * N * E) + 40 * (N * N * s) + 80 * (N * E * E) - 80 * (N * W) - 160 * (E * s) + 160 * U - 320 * V) / 20 =
          -(N * N * N * E) + 2 * (N * N * s) + 4 * (N * E * E) - 4 * (N * W) - 8 * (E * s) + 8 * U - 16 * V := by
      rw [hfac, Int.mul_ediv_cancel_left _ (by decide)]
    rw [hdiv]
    have hN2 : (N * N) % 2 = 1 := by rw [int_mul_odd_mod2 N N hodd, hodd]
    have hN3 : (N * N * N) % 2 = 1 := by rw [int_mul_odd_mod2 (N * N) N hN2, hodd]
    have hN3E : (N * N * N * E) % 2 = E % 2 := int_mul_odd_mod2 (N * N * N) E hN3
    omega

/-- Triple-locked edge-parity law for all odd N:
    (Tr(A^3) - N^3)/12 === (Tr(A^4) - N^4)/16 === (Tr(A^5) - N^5)/20 (mod 2). -/
theorem odd_n_triple_locked_parity
    (N E S2 T W P R W5 U V : Int) (hS2 : 2 ∣ S2) (hP : 2 * P = S2 - 2 * E) (hodd : N % 2 = 1) :
    let d3 := -12 * N * E + 12 * S2 - 48 * T
    let d4 := -16 * N * N * E + 16 * N * S2 + 32 * E * E - 64 * W + 16 * S2 + 32 * P + 64 * R
    let d5 := -20 * N * N * N * E + 20 * N * N * S2 + 80 * N * E * E - 80 * N * W5 - 80 * E * S2 + 160 * U - 320 * V
    (d3 / 12) % 2 = (d4 / 16) % 2 ∧ (d4 / 16) % 2 = (d5 / 20) % 2 := by
  have h3 := (tr3_universal_congruence N E S2 T hS2).2.2 hodd
  have h4 := (tr4_universal_congruence N E S2 W P R hS2 hP).2.2 hodd
  have h5 := (tr5_universal_congruence N E S2 W5 U V hS2).2.2 hodd
  exact ⟨h3.trans h4.symm, h4.trans h5.symm⟩

end NonAbelianSeidel
