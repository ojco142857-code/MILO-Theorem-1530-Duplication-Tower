import Teorema1530TorreDuplicacionEMILO
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Logro Matemático #12 — Teorema #1530 de MILO (`torre_duplicacion_sin_cancelacion_E_MILO_8_150`) — Módulo Verificado

Contiene el Teorema #1530 puro junto con cuatro motores estructurales y el Teorema Maestro
para la torre de duplicación entera sin cancelación en `E_{MILO} : Y² = t(t - 16)(t - 17)`:

1. Motor 1 (`ecuacion_weierstrass_y_crecimiento_estricto_1530`): ecuación de Weierstrass
   homogeneizada `(r_k s_k z_k)² = r_k² (r_k² - 16 w_k²)(r_k² - 17 w_k²)`, divisibilidad
   y crecimiento estricto `w_k < w_{k+1}` e **inyectividad de las abscisas racionales**
   `t_k = r_k² / w_k²` (infinitos puntos racionales distintos en `E_{MILO}`).
2. Motor 2 (`paridad_y_divisibilidad_2adica_torre_1530`): para todo `k ≥ 1`, `s_k` y `z_k`
   son impares y `2^k ∣ w_k`.
3. Motor 3 (`coprimalidad_pares_y_necesidad_1530`): coprimalidades `gcd(s_k, w_k) = 1` y
   `gcd(z_k, w_k) = 1` para todo `k`, más contraejemplos de cancelación sin `2 ∤ r` ni `17 ∤ r`.
4. Motor 4 (`primeros_pasos_exactos_torre_1530`): evaluación exacta de `pasoTorre 0`,
   `pasoTorre 1` y `pasoTorre 2` (`w_2 = 43.866.626.821.680`).
-/

namespace MILO_Seccion_8_150

/-- Motor 1: Ecuación de Weierstrass homogeneizada en `E_{MILO}`, crecimiento estricto
    `w_k < w_{k+1}` e inyectividad global de las abscisas racionales `t_k = r_k² / w_k²`. -/
theorem ecuacion_weierstrass_y_crecimiento_estricto_1530 :
    (∀ k : ℕ,
      let p := pasoTorre k
      ((p.r : ℤ) * p.s * p.z) ^ 2 =
        (p.r : ℤ) ^ 2 * ((p.r : ℤ) ^ 2 - 16 * (p.w : ℤ) ^ 2) * ((p.r : ℤ) ^ 2 - 17 * (p.w : ℤ) ^ 2)) ∧
    (∀ k : ℕ, (pasoTorre k).w < (pasoTorre (k + 1)).w) ∧
    (∀ j k : ℕ, j < k → (pasoTorre j).w < (pasoTorre k).w) ∧
    (∀ j k : ℕ, j < k → (pasoTorre j).r ^ 2 * (pasoTorre k).w ^ 2 ≠ (pasoTorre k).r ^ 2 * (pasoTorre j).w ^ 2) := by
  have hstep : ∀ k : ℕ, (pasoTorre k).w < (pasoTorre (k + 1)).w := by
    intro k
    have hk := torre_duplicacion_sin_cancelacion_E_MILO_8_150 k
    have hw_pos : 0 < (pasoTorre k).w := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega
    have hprod : 1 ≤ (pasoTorre k).r * (pasoTorre k).s * (pasoTorre k).z :=
      Nat.mul_pos (Nat.mul_pos hk.2.2.2.2.1 hk.2.2.2.2.2.1) hk.2.2.2.2.2.2.1
    dsimp [pasoTorre]
    nlinarith
  have hmono : ∀ j k : ℕ, j < k → (pasoTorre j).w < (pasoTorre k).w := by
    intro j k hjk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hlt | rfl
      · exact Nat.lt_trans (ih hlt) (hstep k)
      · exact hstep j
  refine ⟨?_, hstep, hmono, ?_⟩
  · intro k
    have hk := torre_duplicacion_sin_cancelacion_E_MILO_8_150 k
    have hsZ : ((pasoTorre k).s : ℤ) ^ 2 = ((pasoTorre k).z : ℤ) ^ 2 + ((pasoTorre k).w : ℤ) ^ 2 := by
      exact_mod_cast hk.1
    have hrZ : ((pasoTorre k).r : ℤ) ^ 2 = ((pasoTorre k).s : ℤ) ^ 2 + 16 * ((pasoTorre k).w : ℤ) ^ 2 := by
      exact_mod_cast hk.2.1
    have h1 : ((pasoTorre k).r : ℤ) ^ 2 - 16 * ((pasoTorre k).w : ℤ) ^ 2 = ((pasoTorre k).s : ℤ) ^ 2 := by linarith
    have h2 : ((pasoTorre k).r : ℤ) ^ 2 - 17 * ((pasoTorre k).w : ℤ) ^ 2 = ((pasoTorre k).z : ℤ) ^ 2 := by linarith
    dsimp only; rw [h1, h2]; ring
  · intro j k hjk heq
    have hlt := hmono j k hjk
    have hcop_j := (torre_duplicacion_sin_cancelacion_E_MILO_8_150 j).2.2.2.2.2.2.2.2
    have hcop_k := (torre_duplicacion_sin_cancelacion_E_MILO_8_150 k).2.2.2.2.2.2.2.2
    have hcop_wj2 : Nat.Coprime ((pasoTorre j).w ^ 2) ((pasoTorre j).r ^ 2) :=
      (hcop_j.symm.pow_left 2).pow_right 2
    have hcop_wk2 : Nat.Coprime ((pasoTorre k).w ^ 2) ((pasoTorre k).r ^ 2) :=
      (hcop_k.symm.pow_left 2).pow_right 2
    have hdvd1 : (pasoTorre j).w ^ 2 ∣ (pasoTorre k).w ^ 2 :=
      hcop_wj2.dvd_of_dvd_mul_left ⟨(pasoTorre k).r ^ 2, by linarith⟩
    have hdvd2 : (pasoTorre k).w ^ 2 ∣ (pasoTorre j).w ^ 2 :=
      hcop_wk2.dvd_of_dvd_mul_left ⟨(pasoTorre j).r ^ 2, by linarith⟩
    have hsq_eq : (pasoTorre j).w ^ 2 = (pasoTorre k).w ^ 2 := Nat.dvd_antisymm hdvd1 hdvd2
    have hlt_sq : (pasoTorre j).w ^ 2 < (pasoTorre k).w ^ 2 := by nlinarith
    omega

/-- Motor 2: Divisibilidad 2-ádica `2^k ∣ w_k` e imparidad de `s_{k+1}, z_{k+1}` para todo `k`. -/
theorem paridad_y_divisibilidad_2adica_torre_1530 :
    (∀ k : ℕ, 2 ^ k ∣ (pasoTorre k).w) ∧
    (∀ k : ℕ, (pasoTorre (k + 1)).s % 2 = 1 ∧ (pasoTorre (k + 1)).z % 2 = 1) := by
  constructor
  · intro k
    induction k with
    | zero => exact ⟨(pasoTorre 0).w, by ring⟩
    | succ k ih =>
      rcases ih with ⟨m, hm⟩
      dsimp [pasoTorre]
      refine ⟨(pasoTorre k).r * (pasoTorre k).s * (pasoTorre k).z * m, ?_⟩
      rw [hm]; ring
  · intro k
    have hk := torre_duplicacion_sin_cancelacion_E_MILO_8_150 k
    have hr_odd : ((pasoTorre k).r : ℤ) % 2 = 1 := by omega
    have hr4_odd : ((pasoTorre k).r : ℤ) ^ 4 % 2 = 1 := by
      have h1 : ((pasoTorre k).r : ℤ) = 2 * (((pasoTorre k).r : ℤ) / 2) + 1 := by omega
      rw [h1]; ring_nf; omega
    dsimp [pasoTorre]
    set p := pasoTorre k
    have hS : (((p.r : ℤ) ^ 4 - 32 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 + 272 * (p.w : ℤ) ^ 4)) % 2 = 1 := by
      have : (p.r : ℤ) ^ 4 - 32 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 + 272 * (p.w : ℤ) ^ 4 =
          (p.r : ℤ) ^ 4 - 2 * (16 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 - 136 * (p.w : ℤ) ^ 4) := by ring
      rw [this]; omega
    have hZ : (((p.r : ℤ) ^ 4 - 34 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 + 272 * (p.w : ℤ) ^ 4)) % 2 = 1 := by
      have : (p.r : ℤ) ^ 4 - 34 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 + 272 * (p.w : ℤ) ^ 4 =
          (p.r : ℤ) ^ 4 - 2 * (17 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 - 136 * (p.w : ℤ) ^ 4) := by ring
      rw [this]; omega
    exact ⟨by omega, by omega⟩

/-- Motor 3: Coprimalidad por pares `gcd(s_k, w_k) = 1` y `gcd(z_k, w_k) = 1` para todo `k`,
    y necesidad de `2 ∤ r` y `17 ∤ r` para evitar cancelación en `R = r⁴ - 272 w⁴`. -/
theorem coprimalidad_pares_y_necesidad_1530 :
    (∀ k : ℕ, Nat.Coprime (pasoTorre k).s (pasoTorre k).w ∧ Nat.Coprime (pasoTorre k).z (pasoTorre k).w) ∧
    ((2 : ℤ) ∣ (2 ^ 4 - 272 * 1 ^ 4) ∧ (17 : ℤ) ∣ (17 ^ 4 - 272 * 1 ^ 4)) := by
  refine ⟨?_, by decide⟩
  intro k
  have hk := torre_duplicacion_sin_cancelacion_E_MILO_8_150 k
  have hcop_rw := hk.2.2.2.2.2.2.2.2
  constructor
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hqp, hqg⟩ := Nat.exists_prime_and_dvd hne
    have hqs : q ∣ (pasoTorre k).s := dvd_trans hqg (Nat.gcd_dvd_left _ _)
    have hqw : q ∣ (pasoTorre k).w := dvd_trans hqg (Nat.gcd_dvd_right _ _)
    have hqr2 : q ∣ (pasoTorre k).r ^ 2 := by
      rw [hk.2.1]
      exact dvd_add (dvd_pow hqs (by norm_num)) (dvd_mul_of_dvd_right (dvd_pow hqw (by norm_num)) 16)
    have hqr : q ∣ (pasoTorre k).r := hqp.dvd_of_dvd_pow hqr2
    have hq1 : q ∣ 1 := by rw [← hcop_rw.gcd_eq_one]; exact Nat.dvd_gcd hqr hqw
    exact hqp.ne_one (Nat.dvd_one.mp hq1)
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hqp, hqg⟩ := Nat.exists_prime_and_dvd hne
    have hqz : q ∣ (pasoTorre k).z := dvd_trans hqg (Nat.gcd_dvd_left _ _)
    have hqw : q ∣ (pasoTorre k).w := dvd_trans hqg (Nat.gcd_dvd_right _ _)
    have hqr2 : q ∣ (pasoTorre k).r ^ 2 := by
      have : (pasoTorre k).r ^ 2 = (pasoTorre k).z ^ 2 + 17 * (pasoTorre k).w ^ 2 := by
        linarith [hk.1, hk.2.1]
      rw [this]
      exact dvd_add (dvd_pow hqz (by norm_num)) (dvd_mul_of_dvd_right (dvd_pow hqw (by norm_num)) 17)
    have hqr : q ∣ (pasoTorre k).r := hqp.dvd_of_dvd_pow hqr2
    have hq1 : q ∣ 1 := by rw [← hcop_rw.gcd_eq_one]; exact Nat.dvd_gcd hqr hqw
    exact hqp.ne_one (Nat.dvd_one.mp hq1)

/-- Motor 4: Evaluación exacta de los tres primeros pasos de la torre (`k = 0, 1, 2`). -/
theorem primeros_pasos_exactos_torre_1530 :
    pasoTorre 0 = ⟨13, 5, 4, 3⟩ ∧
    pasoTorre 1 = ⟨6529, 1921, 1121, 1560⟩ ∧
    pasoTorre 2 = ⟨206237591201281, 108376421998081, 99101805717119, 43866626821680⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- Teorema Maestro del Logro #12 (Teorema #1530): unifica la torre sin cancelación,
    la curva de Weierstrass `E_{MILO}`, la coprimalidad por pares y la infinitud de
    abscisas racionales distintas `t_k = r_k² / w_k²`. -/
theorem teorema_1530_maestro_torre_E_MILO :
    (∀ k : ℕ,
      let p := pasoTorre k
      ((p.r : ℤ) * p.s * p.z) ^ 2 =
        (p.r : ℤ) ^ 2 * ((p.r : ℤ) ^ 2 - 16 * (p.w : ℤ) ^ 2) * ((p.r : ℤ) ^ 2 - 17 * (p.w : ℤ) ^ 2) ∧
      Nat.Coprime p.r p.w ∧ Nat.Coprime p.s p.w ∧ Nat.Coprime p.z p.w ∧
      3 * 2 ^ k ≤ p.w ∧ 2 ^ k ∣ p.w) ∧
    (∀ j k : ℕ, j < k →
      (pasoTorre j).r ^ 2 * (pasoTorre k).w ^ 2 ≠ (pasoTorre k).r ^ 2 * (pasoTorre j).w ^ 2) := by
  refine ⟨?_, ecuacion_weierstrass_y_crecimiento_estricto_1530.2.2.2⟩
  intro k
  have hk := torre_duplicacion_sin_cancelacion_E_MILO_8_150 k
  have hw := ecuacion_weierstrass_y_crecimiento_estricto_1530.1 k
  have hp := coprimalidad_pares_y_necesidad_1530.1 k
  have h2 := paridad_y_divisibilidad_2adica_torre_1530.1 k
  exact ⟨hw, hk.2.2.2.2.2.2.2.2, hp.1, hp.2, hk.2.2.2.2.2.2.2.1, h2⟩

#print axioms torre_duplicacion_sin_cancelacion_E_MILO_8_150
#print axioms ecuacion_weierstrass_y_crecimiento_estricto_1530
#print axioms paridad_y_divisibilidad_2adica_torre_1530
#print axioms coprimalidad_pares_y_necesidad_1530
#print axioms primeros_pasos_exactos_torre_1530
#print axioms teorema_1530_maestro_torre_E_MILO

end MILO_Seccion_8_150
