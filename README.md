# Logro Matemático #12 — Teorema #1530 de MILO (`torre_duplicacion_sin_cancelacion_E_MILO_8_150`)

## Español

El **Teorema `#1530`** del Índice Maestro de MILO (`torre_duplicacion_sin_cancelacion_E_MILO_8_150`, Sección 8.150, `FORMAL_N3/FamiliaInfinita7de9_ConSigno_y_K3_8_150.lean`, líneas 451–599) demuestra por inducción completa que la torre de duplicación entera `pasoTorre k` sobre la curva elíptica $E_{\mathrm{MILO}} : Y^2 = t(t - 16)(t - 17)$ (iniciada en $(13, 5, 4, 3)$, punto $2 P = (169/9, -260/27)$) conserva indefinidamente $s_k^2 = z_k^2 + w_k^2$, $r_k^2 = s_k^2 + 16 w_k^2$, $2 \nmid r_k$, $17 \nmid r_k$, la ausencia absoluta de cancelación prima $\gcd(r_k, w_k) = 1$ y el crecimiento exponencial $3 \cdot 2^k \le w_k$.

Este paquete autocontenido desarrolla y verifica en **Lean 4.36.0 + Mathlib** y **SymPy 1.14.0**:
1. **Extracto puro (`Teorema1530TorreDuplicacionEMILO.lean`):** enunciado y prueba inductiva completos del Teorema `#1530`.
2. **Motor 1 (`ecuacion_weierstrass_y_crecimiento_estricto_1530`):** ecuación de Weierstrass homogeneizada $(r_k s_k z_k)^2 = r_k^2 (r_k^2 - 16 w_k^2)(r_k^2 - 17 w_k^2)$, crecimiento estricto $w_j < w_k$ e **inyectividad global de las abscisas racionales** $t_k = r_k^2 / w_k^2$.
3. **Motor 2 (`paridad_y_divisibilidad_2adica_torre_1530`):** divisibilidad $2^k \mid w_k$ e imparidad de $s_{k+1}, z_{k+1}$ para todo $k \in \mathbb{N}$.
4. **Motor 3 (`coprimalidad_pares_y_necesidad_1530`):** coprimalidad por pares $\gcd(s_k, w_k) = \gcd(z_k, w_k) = 1$ y necesidad de $2 \nmid r$ y $17 \nmid r$.
5. **Motor 4 (`primeros_pasos_exactos_torre_1530`) y Teorema Maestro (`teorema_1530_maestro_torre_E_MILO`):** evaluación exacta de los tres primeros pasos ($k = 0, 1, 2$, con $w_2 = 43\,866\,626\,821\,680$).

**Alcance honesto:** Certifica incondicionalmente la torre sin cancelación y la infinitud de puntos racionales en $E_{\mathrm{MILO}}$ (motor de la familia $7/9$ con signo de la Sección 8.150); el dominio estrictamente positivo ($+z^2 > 0$) de MILO, $N_3$ global y el problema general $9/9$ ($\omega(E) \ge 4$) permanecen abiertos.

---

## English

**Theorem `#1530`** of the MILO Master Index (`torre_duplicacion_sin_cancelacion_E_MILO_8_150`, Section 8.150, `FORMAL_N3/FamiliaInfinita7de9_ConSigno_y_K3_8_150.lean`, lines 451–599) proves by induction that the exact integer duplication tower `pasoTorre k` on the elliptic curve $E_{\mathrm{MILO}} : Y^2 = t(t - 16)(t - 17)$ preserves indefinitely the defining quadrics, $2 \nmid r_k$, $17 \nmid r_k$, exact non-cancellation $\gcd(r_k, w_k) = 1$, and exponential growth $3 \cdot 2^k \le w_k$.

This self-contained package formally verifies in **Lean 4.36.0 + Mathlib** and **SymPy 1.14.0**:
1. **Pure extract (`Teorema1530TorreDuplicacionEMILO.lean`):** exact statement and proof of Theorem `#1530`.
2. **Engine 1 (`ecuacion_weierstrass_y_crecimiento_estricto_1530`):** homogenized Weierstrass equation, strict monotonicity $w_j < w_k$, and global injectivity of $t_k = r_k^2 / w_k^2$.
3. **Engine 2 (`paridad_y_divisibilidad_2adica_torre_1530`):** $2^k \mid w_k$ and oddness of $s_{k+1}, z_{k+1}$.
4. **Engine 3 (`coprimalidad_pares_y_necesidad_1530`):** pairwise coprimality $\gcd(s_k, w_k) = \gcd(z_k, w_k) = 1$ and necessity of $2 \nmid r$ and $17 \nmid r$.
5. **Engine 4 (`primeros_pasos_exactos_torre_1530`) & Master Theorem (`teorema_1530_maestro_torre_E_MILO`):** exact first three steps ($k = 0, 1, 2$).

---

## Archivos del paquete (12 archivos exactos / Exact 12-file package)

| Archivo / File | Contenido / Contents |
|---|---|
| `Articulo_Cientifico_Teorema_1530.pdf` y `.tex` | Artículo científico A4 / Research article |
| `Demostracion_Completa_Teorema_1530.pdf` y `.tex` | Demostración completa paso a paso / Full step-by-step proof |
| `README.md` | Documentación bilingüe / Bilingual documentation |
| `Teorema1530TorreDuplicacionEMILO.lean` | Extracto puro del Teorema `#1530` |
| `Teorema1530TorreDuplicacionEMILOVerificado.lean` | 4 motores estructurales + Teorema Maestro (0 `sorry`, axiomas estándar) |
| `VERIFICACION_FINAL_LEAN.txt` | Resumen de verificación Lean 4.36.0 + SymPy + MiKTeX |
| `verificacion_lean_registro.txt` | Salida exacta del compilador y `#print axioms` |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Configuración reproducible Lake / Reproducible Lake configuration |
