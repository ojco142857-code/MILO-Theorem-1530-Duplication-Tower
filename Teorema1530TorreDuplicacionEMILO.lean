import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Teorema #1530 del Índice Maestro de MILO — Extracto puro (`torre_duplicacion_sin_cancelacion_E_MILO_8_150`)

Fuente exacta en el proyecto MILO:
`FORMAL_N3/FamiliaInfinita7de9_ConSigno_y_K3_8_150.lean`, líneas 418–599 (Sección 8.150).

Certifica que la torre de duplicación entera `pasoTorre k` sobre la curva elíptica
`E_{MILO} : Y² = t(t - 16)(t - 17)` a partir de `2P = (169/9, -260/27)` (`(13, 5, 4, 3)`)
conserva indefinidamente las ecuaciones de norma, la coprimalidad sin cancelación
`gcd(r_k, w_k) = 1` y el crecimiento exponencial `3 · 2^k ≤ w_k`.
-/

namespace MILO_Seccion_8_150

private lemma coprime_of_bezout {a b : ℕ} (u v : ℤ) (h : u * (a : ℤ) + v * (b : ℤ) = 1) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd a b
  have hga : (g : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
  have hgb : (g : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
  have hg1 : (g : ℤ) ∣ 1 := by
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_right hga u) (dvd_mul_of_dvd_right hgb v)
  have hg1_nat : g ∣ 1 := by exact_mod_cast hg1
  exact Nat.dvd_one.mp hg1_nat

private lemma mod2_odd_sq {x : ℤ} (hx : x % 2 = 1) : x ^ 2 % 2 = 1 := by
  have : x = 2 * (x / 2) + 1 := by omega
  rw [this]; ring_nf; omega

structure PasoTorre where
  r : ℕ
  s : ℕ
  z : ℕ
  w : ℕ

def pasoTorre : ℕ → PasoTorre
  | 0 => ⟨13, 5, 4, 3⟩
  | k + 1 =>
    let p := pasoTorre k
    let R : ℤ := (p.r : ℤ) ^ 4 - 272 * (p.w : ℤ) ^ 4
    let S : ℤ := (p.r : ℤ) ^ 4 - 32 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 + 272 * (p.w : ℤ) ^ 4
    let Z : ℤ := (p.r : ℤ) ^ 4 - 34 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 + 272 * (p.w : ℤ) ^ 4
    ⟨R.natAbs, S.natAbs, Z.natAbs, 2 * p.r * p.s * p.z * p.w⟩

private lemma natAbs_mod2_odd {x : ℤ} (hx : x % 2 = 1) : x.natAbs % 2 = 1 := by omega
private lemma natAbs_not_dvd17 {x : ℤ} (hx : x % 17 ≠ 0) : x.natAbs % 17 ≠ 0 := by omega

private lemma pow4_not_dvd17 {n : ℕ} (hn : n % 17 ≠ 0) : (n : ℤ) ^ 4 % 17 ≠ 0 := by
  intro h
  have h17 : (17 : ℤ) ∣ (n : ℤ) ^ 4 := Int.dvd_of_emod_eq_zero h
  have h17_nat : 17 ∣ n ^ 4 := by exact_mod_cast h17
  have hp17 : Nat.Prime 17 := by decide
  have h17_n : 17 ∣ n := hp17.dvd_of_dvd_pow h17_nat
  omega

/-- Teorema #1530 del Índice Maestro de MILO (`torre_duplicacion_sin_cancelacion_E_MILO_8_150`). -/
theorem torre_duplicacion_sin_cancelacion_E_MILO_8_150 (k : ℕ) :
    let p := pasoTorre k
    p.s ^ 2 = p.z ^ 2 + p.w ^ 2 ∧
    p.r ^ 2 = p.s ^ 2 + 16 * p.w ^ 2 ∧
    p.r % 2 = 1 ∧
    p.r % 17 ≠ 0 ∧
    0 < p.r ∧ 0 < p.s ∧ 0 < p.z ∧
    3 * 2 ^ k ≤ p.w ∧
    Nat.Coprime p.r p.w := by
  induction k with
  | zero =>
    dsimp [pasoTorre]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num, by norm_num, by norm_num,
            coprime_of_bezout 1 (-4) (by norm_num)⟩
  | succ k ih =>
    rcases ih with ⟨hs_eq, hr_eq, hr_odd, hr_17, hr_pos, hs_pos, hz_pos, hw_ge, hcop_rw⟩
    dsimp [pasoTorre]
    set p := pasoTorre k
    set R : ℤ := (p.r : ℤ) ^ 4 - 272 * (p.w : ℤ) ^ 4
    set S : ℤ := (p.r : ℤ) ^ 4 - 32 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 + 272 * (p.w : ℤ) ^ 4
    set Z : ℤ := (p.r : ℤ) ^ 4 - 34 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 + 272 * (p.w : ℤ) ^ 4
    have hs_eqZ : (p.s : ℤ) ^ 2 = (p.z : ℤ) ^ 2 + (p.w : ℤ) ^ 2 := by exact_mod_cast hs_eq
    have hr_eqZ : (p.r : ℤ) ^ 2 = (p.s : ℤ) ^ 2 + 16 * (p.w : ℤ) ^ 2 := by exact_mod_cast hr_eq
    have hrz_eqZ : (p.r : ℤ) ^ 2 = (p.z : ℤ) ^ 2 + 17 * (p.w : ℤ) ^ 2 := by linarith
    have hs_next : S.natAbs ^ 2 = Z.natAbs ^ 2 + (2 * p.r * p.s * p.z * p.w) ^ 2 := by
      zify
      rw [sq_abs, sq_abs]
      dsimp [S, Z]
      have h1 : (p.r : ℤ) ^ 2 * (p.s : ℤ) ^ 2 * (p.z : ℤ) ^ 2 =
          (p.r : ℤ) ^ 2 * ((p.r : ℤ) ^ 2 - 16 * (p.w : ℤ) ^ 2) *
          ((p.r : ℤ) ^ 2 - 17 * (p.w : ℤ) ^ 2) := by
        have hA : (p.s : ℤ) ^ 2 = (p.r : ℤ) ^ 2 - 16 * (p.w : ℤ) ^ 2 := by linarith
        have hB : (p.z : ℤ) ^ 2 = (p.r : ℤ) ^ 2 - 17 * (p.w : ℤ) ^ 2 := by linarith
        rw [hA, hB]
      linear_combination -4 * (p.w : ℤ) ^ 2 * h1
    have hr_next : R.natAbs ^ 2 = S.natAbs ^ 2 + 16 * (2 * p.r * p.s * p.z * p.w) ^ 2 := by
      zify
      rw [sq_abs, sq_abs]
      dsimp [R, S]
      have h1 : (p.r : ℤ) ^ 2 * (p.s : ℤ) ^ 2 * (p.z : ℤ) ^ 2 =
          (p.r : ℤ) ^ 2 * ((p.r : ℤ) ^ 2 - 16 * (p.w : ℤ) ^ 2) *
          ((p.r : ℤ) ^ 2 - 17 * (p.w : ℤ) ^ 2) := by
        have hA : (p.s : ℤ) ^ 2 = (p.r : ℤ) ^ 2 - 16 * (p.w : ℤ) ^ 2 := by linarith
        have hB : (p.z : ℤ) ^ 2 = (p.r : ℤ) ^ 2 - 17 * (p.w : ℤ) ^ 2 := by linarith
        rw [hA, hB]
      linear_combination -64 * (p.w : ℤ) ^ 2 * h1
    have hr4_odd : ((p.r : ℤ) ^ 4) % 2 = 1 := by
      have h1 : (p.r : ℤ) % 2 = 1 := by omega
      have h2 : ((p.r : ℤ) ^ 2) % 2 = 1 := mod2_odd_sq h1
      have : (p.r : ℤ) ^ 4 = ((p.r : ℤ) ^ 2) ^ 2 := by ring
      rw [this]; exact mod2_odd_sq h2
    have hR_odd : R.natAbs % 2 = 1 := natAbs_mod2_odd (by
      have : R = (p.r : ℤ) ^ 4 - 2 * (136 * (p.w : ℤ) ^ 4) := by dsimp [R]; ring
      rw [this]; omega)
    have hS_odd : S.natAbs % 2 = 1 := natAbs_mod2_odd (by
      have : S = (p.r : ℤ) ^ 4 - 2 * (16 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 - 136 * (p.w : ℤ) ^ 4) := by dsimp [S]; ring
      rw [this]; omega)
    have hZ_odd : Z.natAbs % 2 = 1 := natAbs_mod2_odd (by
      have : Z = (p.r : ℤ) ^ 4 - 2 * (17 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 - 136 * (p.w : ℤ) ^ 4) := by dsimp [Z]; ring
      rw [this]; omega)
    have hR_17 : R.natAbs % 17 ≠ 0 := by
      apply natAbs_not_dvd17
      have h4 := pow4_not_dvd17 hr_17
      dsimp [R]
      have : 272 * (p.w : ℤ) ^ 4 = 17 * (16 * (p.w : ℤ) ^ 4) := by ring
      omega
    have hw_next : 3 * 2 ^ (k + 1) ≤ 2 * p.r * p.s * p.z * p.w := by
      have hprod : 1 ≤ p.r * p.s * p.z := by
        have h1 : 1 ≤ p.r * p.s := Nat.mul_pos hr_pos hs_pos
        exact Nat.mul_pos h1 hz_pos
      calc
        3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by ring
        _ ≤ 2 * p.w := by omega
        _ ≤ 2 * (p.r * p.s * p.z) * p.w := by nlinarith
        _ = 2 * p.r * p.s * p.z * p.w := by ring
    have hcop_next : Nat.Coprime R.natAbs (2 * p.r * p.s * p.z * p.w) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      obtain ⟨q, hq_prime, hq_dvd_gcd⟩ := Nat.exists_prime_and_dvd hne1
      have hqR : q ∣ R.natAbs := dvd_trans hq_dvd_gcd (Nat.gcd_dvd_left _ _)
      have hqW : q ∣ 2 * p.r * p.s * p.z * p.w := dvd_trans hq_dvd_gcd (Nat.gcd_dvd_right _ _)
      have hq_ne2 : q ≠ 2 := by intro h2; rw [h2] at hqR; omega
      have hq_ne17 : q ≠ 17 := by intro h17; rw [h17] at hqR; omega
      have hq_dvd_RZ : (q : ℤ) ∣ R := Int.natCast_dvd.mpr hqR
      have hq_not_w : ¬ (q ∣ p.w) := by
        intro hqw
        have hqwZ : (q : ℤ) ∣ (p.w : ℤ) := Int.natCast_dvd_natCast.mpr hqw
        have hqr4 : (q : ℤ) ∣ (p.r : ℤ) ^ 4 := by
          have : (p.r : ℤ) ^ 4 = R + 272 * (p.w : ℤ) ^ 4 := by dsimp [R]; ring
          rw [this]
          exact dvd_add hq_dvd_RZ (dvd_mul_of_dvd_right (dvd_pow hqwZ (by norm_num)) _)
        have hqr4_nat : q ∣ p.r ^ 4 := by exact_mod_cast hqr4
        have hqr : q ∣ p.r := hq_prime.dvd_of_dvd_pow hqr4_nat
        have hq1 : q ∣ 1 := by rw [← hcop_rw.gcd_eq_one]; exact Nat.dvd_gcd hqr hqw
        exact hq_prime.ne_one (Nat.dvd_one.mp hq1)
      have hq_cases : q ∣ 2 ∨ q ∣ p.r ∨ q ∣ p.s ∨ q ∣ p.z ∨ q ∣ p.w := by
        rcases hq_prime.dvd_mul.mp hqW with h1 | h5
        · rcases hq_prime.dvd_mul.mp h1 with h2 | h4
          · rcases hq_prime.dvd_mul.mp h2 with h3 | h3'
            · rcases hq_prime.dvd_mul.mp h3 with h0 | h0'
              · exact Or.inl h0
              · exact Or.inr (Or.inl h0')
            · exact Or.inr (Or.inr (Or.inl h3'))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
      rcases hq_cases with hq2 | hqr | hqs | hqz | hqw
      · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp hq2)
      · have hqrZ : (q : ℤ) ∣ (p.r : ℤ) := Int.natCast_dvd_natCast.mpr hqr
        have hq272 : (q : ℤ) ∣ 272 * (p.w : ℤ) ^ 4 := by
          have : 272 * (p.w : ℤ) ^ 4 = (p.r : ℤ) ^ 4 - R := by dsimp [R]; ring
          rw [this]; exact dvd_sub (dvd_pow hqrZ (by norm_num)) hq_dvd_RZ
        have hq272_nat : q ∣ 272 * p.w ^ 4 := by exact_mod_cast hq272
        rcases hq_prime.dvd_mul.mp hq272_nat with hq_c | hq_w4
        · have : 272 = 2 ^ 4 * 17 := by norm_num
          rw [this] at hq_c
          rcases hq_prime.dvd_mul.mp hq_c with hq16 | hq17
          · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp
              (hq_prime.dvd_of_dvd_pow hq16))
          · exact hq_ne17 ((Nat.prime_dvd_prime_iff_eq hq_prime (by decide)).mp hq17)
        · exact hq_not_w (hq_prime.dvd_of_dvd_pow hq_w4)
      · have hqsZ : (q : ℤ) ∣ (p.s : ℤ) := Int.natCast_dvd_natCast.mpr hqs
        have hq16w : (q : ℤ) ∣ 16 * (p.w : ℤ) ^ 4 := by
          have hid : 16 * (p.w : ℤ) ^ 4 =
              (p.s : ℤ) ^ 2 * ((p.r : ℤ) ^ 2 + 16 * (p.w : ℤ) ^ 2) - R := by
            dsimp [R]; linear_combination ((p.r : ℤ) ^ 2 + 16 * (p.w : ℤ) ^ 2) * hr_eqZ
          rw [hid]
          exact dvd_sub (dvd_mul_of_dvd_left (dvd_pow hqsZ (by norm_num)) _) hq_dvd_RZ
        have hq16w_nat : q ∣ 2 ^ 4 * p.w ^ 4 := by exact_mod_cast hq16w
        rcases hq_prime.dvd_mul.mp hq16w_nat with hq16 | hqw4
        · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp
            (hq_prime.dvd_of_dvd_pow hq16))
        · exact hq_not_w (hq_prime.dvd_of_dvd_pow hqw4)
      · have hqzZ : (q : ℤ) ∣ (p.z : ℤ) := Int.natCast_dvd_natCast.mpr hqz
        have hq17w : (q : ℤ) ∣ 17 * (p.w : ℤ) ^ 4 := by
          have hid : 17 * (p.w : ℤ) ^ 4 =
              R - (p.z : ℤ) ^ 2 * ((p.r : ℤ) ^ 2 + 17 * (p.w : ℤ) ^ 2) := by
            dsimp [R]; linear_combination -((p.r : ℤ) ^ 2 + 17 * (p.w : ℤ) ^ 2) * hrz_eqZ
          rw [hid]
          exact dvd_sub hq_dvd_RZ (dvd_mul_of_dvd_left (dvd_pow hqzZ (by norm_num)) _)
        have hq17w_nat : q ∣ 17 * p.w ^ 4 := by exact_mod_cast hq17w
        rcases hq_prime.dvd_mul.mp hq17w_nat with hq17 | hqw4
        · exact hq_ne17 ((Nat.prime_dvd_prime_iff_eq hq_prime (by decide)).mp hq17)
        · exact hq_not_w (hq_prime.dvd_of_dvd_pow hqw4)
      · exact hq_not_w hqw
    exact ⟨hs_next, hr_next, hR_odd, hR_17, by omega, by omega, by omega, hw_next, hcop_next⟩

#print axioms torre_duplicacion_sin_cancelacion_E_MILO_8_150

end MILO_Seccion_8_150
