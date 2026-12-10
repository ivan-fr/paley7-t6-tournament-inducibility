import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Exact 6-Simplex Inequality for `P₇` Blow-Ups (Degree 6)

Proves the sharp degree-6 symmetric inequality on the 6-simplex:
  `16806 * e₆(w₀, ..., w₆) + ∑ i : Fin 7, wᵢ⁶ ≤ (∑ i : Fin 7, wᵢ)⁶`
for all `w : Fin 7 → ℚ` (and `ℕ`) with `0 ≤ w i`.

The proof is completely elementary (zero `rpow`, zero calculus): it sums a single
6-variable Muirhead square-chain inequality over the 7 six-subsets of `Fin 7`.
-/

namespace Paley7T6Inducibility

/-- The 6th elementary symmetric polynomial `e₆(w₀, ..., w₆)` (sum over all 7 six-subsets). -/
def e6Fun {R : Type*} [CommSemiring R] (w : Fin 7 → R) : R :=
  w 0 * w 1 * w 2 * w 3 * w 4 * w 5 +
  w 0 * w 1 * w 2 * w 3 * w 4 * w 6 +
  w 0 * w 1 * w 2 * w 3 * w 5 * w 6 +
  w 0 * w 1 * w 2 * w 4 * w 5 * w 6 +
  w 0 * w 1 * w 3 * w 4 * w 5 * w 6 +
  w 0 * w 2 * w 3 * w 4 * w 5 * w 6 +
  w 1 * w 2 * w 3 * w 4 * w 5 * w 6

/-! ### Elementary Square Lemmas -/

private lemma sq_51 (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (x ^ 5 * y + x * y ^ 5) - (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) := by
  rw [show (x ^ 5 * y + x * y ^ 5) - (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4) =
      x * y * (x ^ 2 + x * y + y ^ 2) * (x - y) ^ 2 by ring]
  positivity

private lemma sq_42_411 (x y z : ℚ) (hx : 0 ≤ x) :
    0 ≤ x ^ 4 * y ^ 2 + x ^ 4 * z ^ 2 - 2 * (x ^ 4 * y * z) := by
  rw [show x ^ 4 * y ^ 2 + x ^ 4 * z ^ 2 - 2 * (x ^ 4 * y * z) = x ^ 4 * (y - z) ^ 2 by ring]
  positivity

private lemma sq_33_321 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ x ^ 3 * y ^ 3 + x ^ 3 * z ^ 3 - (x ^ 3 * y ^ 2 * z + x ^ 3 * y * z ^ 2) := by
  rw [show x ^ 3 * y ^ 3 + x ^ 3 * z ^ 3 - (x ^ 3 * y ^ 2 * z + x ^ 3 * y * z ^ 2) =
      x ^ 3 * (y + z) * (y - z) ^ 2 by ring]
  positivity

private lemma sq_411_321 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ x ^ 4 * y * z + x * y ^ 4 * z - (x ^ 3 * y ^ 2 * z + x ^ 2 * y ^ 3 * z) := by
  rw [show x ^ 4 * y * z + x * y ^ 4 * z - (x ^ 3 * y ^ 2 * z + x ^ 2 * y ^ 3 * z) =
      x * y * z * (x + y) * (x - y) ^ 2 by ring]
  positivity

private lemma sq_321_3111 (x y z w : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    0 ≤ x ^ 3 * (y ^ 2 * z + z * w ^ 2 + z ^ 2 * w + w * y ^ 2 + w ^ 2 * y + y * z ^ 2) -
        6 * (x ^ 3 * y * z * w) := by
  rw [show x ^ 3 * (y ^ 2 * z + z * w ^ 2 + z ^ 2 * w + w * y ^ 2 + w ^ 2 * y + y * z ^ 2) -
      6 * (x ^ 3 * y * z * w) =
      x ^ 3 * z * (y - w) ^ 2 + x ^ 3 * w * (z - y) ^ 2 + x ^ 3 * y * (w - z) ^ 2 by ring]
  positivity

private lemma sq_222_2211 (x y z w : ℚ) :
    0 ≤ x ^ 2 * y ^ 2 * z ^ 2 + x ^ 2 * y ^ 2 * w ^ 2 - 2 * (x ^ 2 * y ^ 2 * z * w) := by
  rw [show x ^ 2 * y ^ 2 * z ^ 2 + x ^ 2 * y ^ 2 * w ^ 2 - 2 * (x ^ 2 * y ^ 2 * z * w) =
      x ^ 2 * y ^ 2 * (z - w) ^ 2 by ring]
  positivity

private lemma sq_3111_2211 (x y z w : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    0 ≤ x ^ 3 * y * z * w + x * y ^ 3 * z * w - 2 * (x ^ 2 * y ^ 2 * z * w) := by
  rw [show x ^ 3 * y * z * w + x * y ^ 3 * z * w - 2 * (x ^ 2 * y ^ 2 * z * w) =
      x * y * z * w * (x - y) ^ 2 by ring]
  positivity

private lemma sq_2211_21111 (x y z w u : ℚ) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hu : 0 ≤ u) :
    0 ≤ x ^ 2 * ((y ^ 2 + z ^ 2) * w * u + (y ^ 2 + w ^ 2) * z * u + (y ^ 2 + u ^ 2) * z * w +
                 (z ^ 2 + w ^ 2) * y * u + (z ^ 2 + u ^ 2) * y * w + (w ^ 2 + u ^ 2) * y * z) -
        12 * (x ^ 2 * y * z * w * u) := by
  rw [show x ^ 2 * ((y ^ 2 + z ^ 2) * w * u + (y ^ 2 + w ^ 2) * z * u + (y ^ 2 + u ^ 2) * z * w +
               (z ^ 2 + w ^ 2) * y * u + (z ^ 2 + u ^ 2) * y * w + (w ^ 2 + u ^ 2) * y * z) -
      12 * (x ^ 2 * y * z * w * u) =
      x ^ 2 * w * u * (y - z) ^ 2 + x ^ 2 * z * u * (y - w) ^ 2 + x ^ 2 * z * w * (y - u) ^ 2 +
      x ^ 2 * y * u * (z - w) ^ 2 + x ^ 2 * y * w * (z - u) ^ 2 + x ^ 2 * y * z * (w - u) ^ 2 by ring]
  positivity

private lemma sq_21111_111111 (x y z w u v : ℚ) (hz : 0 ≤ z) (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ x ^ 2 * z * w * u * v + y ^ 2 * z * w * u * v - 2 * (x * y * z * w * u * v) := by
  rw [show x ^ 2 * z * w * u * v + y ^ 2 * z * w * u * v - 2 * (x * y * z * w * u * v) =
      z * w * u * v * (x - y) ^ 2 by ring]
  positivity

/-! ### Grouped Helpers (bridged cleanly via `ring`) -/

private lemma grp_42_411 (x p q r s t : ℚ) (hx : 0 ≤ x) :
    0 ≤ 4 * (x ^ 4 * (p^2 + q^2 + r^2 + s^2 + t^2)) -
        2 * (x ^ 4 * (p*q + p*r + p*s + p*t + q*r + q*s + q*t + r*s + r*t + s*t)) := by
  have h0 : 0 ≤
      (x^4*p^2 + x^4*q^2 - 2*(x^4*p*q)) + (x^4*p^2 + x^4*r^2 - 2*(x^4*p*r)) +
      (x^4*p^2 + x^4*s^2 - 2*(x^4*p*s)) + (x^4*p^2 + x^4*t^2 - 2*(x^4*p*t)) +
      (x^4*q^2 + x^4*r^2 - 2*(x^4*q*r)) + (x^4*q^2 + x^4*s^2 - 2*(x^4*q*s)) +
      (x^4*q^2 + x^4*t^2 - 2*(x^4*q*t)) + (x^4*r^2 + x^4*s^2 - 2*(x^4*r*s)) +
      (x^4*r^2 + x^4*t^2 - 2*(x^4*r*t)) + (x^4*s^2 + x^4*t^2 - 2*(x^4*s*t)) := by
    linarith [sq_42_411 x p q hx, sq_42_411 x p r hx, sq_42_411 x p s hx, sq_42_411 x p t hx,
              sq_42_411 x q r hx, sq_42_411 x q s hx, sq_42_411 x q t hx,
              sq_42_411 x r s hx, sq_42_411 x r t hx, sq_42_411 x s t hx]
  have hid : 4 * (x ^ 4 * (p^2 + q^2 + r^2 + s^2 + t^2)) -
      2 * (x ^ 4 * (p*q + p*r + p*s + p*t + q*r + q*s + q*t + r*s + r*t + s*t)) =
      (x^4*p^2 + x^4*q^2 - 2*(x^4*p*q)) + (x^4*p^2 + x^4*r^2 - 2*(x^4*p*r)) +
      (x^4*p^2 + x^4*s^2 - 2*(x^4*p*s)) + (x^4*p^2 + x^4*t^2 - 2*(x^4*p*t)) +
      (x^4*q^2 + x^4*r^2 - 2*(x^4*q*r)) + (x^4*q^2 + x^4*s^2 - 2*(x^4*q*s)) +
      (x^4*q^2 + x^4*t^2 - 2*(x^4*q*t)) + (x^4*r^2 + x^4*s^2 - 2*(x^4*r*s)) +
      (x^4*r^2 + x^4*t^2 - 2*(x^4*r*t)) + (x^4*s^2 + x^4*t^2 - 2*(x^4*s*t)) := by ring
  linarith

private lemma grp_33_321 (x p q r s t : ℚ) (hx : 0 ≤ x) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ 4 * (x ^ 3 * (p^3 + q^3 + r^3 + s^3 + t^3)) -
        x ^ 3 * ((p^2*q + p*q^2) + (p^2*r + p*r^2) + (p^2*s + p*s^2) + (p^2*t + p*t^2) +
                 (q^2*r + q*r^2) + (q^2*s + q*s^2) + (q^2*t + q*t^2) +
                 (r^2*s + r*s^2) + (r^2*t + r*t^2) + (s^2*t + s*t^2)) := by
  have h0 : 0 ≤
      (x^3*p^3 + x^3*q^3 - (x^3*p^2*q + x^3*p*q^2)) + (x^3*p^3 + x^3*r^3 - (x^3*p^2*r + x^3*p*r^2)) +
      (x^3*p^3 + x^3*s^3 - (x^3*p^2*s + x^3*p*s^2)) + (x^3*p^3 + x^3*t^3 - (x^3*p^2*t + x^3*p*t^2)) +
      (x^3*q^3 + x^3*r^3 - (x^3*q^2*r + x^3*q*r^2)) + (x^3*q^3 + x^3*s^3 - (x^3*q^2*s + x^3*q*s^2)) +
      (x^3*q^3 + x^3*t^3 - (x^3*q^2*t + x^3*q*t^2)) + (x^3*r^3 + x^3*s^3 - (x^3*r^2*s + x^3*r*s^2)) +
      (x^3*r^3 + x^3*t^3 - (x^3*r^2*t + x^3*r*t^2)) + (x^3*s^3 + x^3*t^3 - (x^3*s^2*t + x^3*s*t^2)) := by
    linarith [sq_33_321 x p q hx hp hq, sq_33_321 x p r hx hp hr, sq_33_321 x p s hx hp hs, sq_33_321 x p t hx hp ht,
              sq_33_321 x q r hx hq hr, sq_33_321 x q s hx hq hs, sq_33_321 x q t hx hq ht,
              sq_33_321 x r s hx hr hs, sq_33_321 x r t hx hr ht, sq_33_321 x s t hx hs ht]
  have hid : 4 * (x ^ 3 * (p^3 + q^3 + r^3 + s^3 + t^3)) -
      x ^ 3 * ((p^2*q + p*q^2) + (p^2*r + p*r^2) + (p^2*s + p*s^2) + (p^2*t + p*t^2) +
               (q^2*r + q*r^2) + (q^2*s + q*s^2) + (q^2*t + q*t^2) +
               (r^2*s + r*s^2) + (r^2*t + r*t^2) + (s^2*t + s*t^2)) =
      (x^3*p^3 + x^3*q^3 - (x^3*p^2*q + x^3*p*q^2)) + (x^3*p^3 + x^3*r^3 - (x^3*p^2*r + x^3*p*r^2)) +
      (x^3*p^3 + x^3*s^3 - (x^3*p^2*s + x^3*p*s^2)) + (x^3*p^3 + x^3*t^3 - (x^3*p^2*t + x^3*p*t^2)) +
      (x^3*q^3 + x^3*r^3 - (x^3*q^2*r + x^3*q*r^2)) + (x^3*q^3 + x^3*s^3 - (x^3*q^2*s + x^3*q*s^2)) +
      (x^3*q^3 + x^3*t^3 - (x^3*q^2*t + x^3*q*t^2)) + (x^3*r^3 + x^3*s^3 - (x^3*r^2*s + x^3*r*s^2)) +
      (x^3*r^3 + x^3*t^3 - (x^3*r^2*t + x^3*r*t^2)) + (x^3*s^3 + x^3*t^3 - (x^3*s^2*t + x^3*s*t^2)) := by ring
  linarith

private lemma grp_411_321 (z p q r s t : ℚ) (hz : 0 ≤ z) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ z * ((p^4*q + p*q^4) + (p^4*r + p*r^4) + (p^4*s + p*s^4) + (p^4*t + p*t^4) +
             (q^4*r + q*r^4) + (q^4*s + q*s^4) + (q^4*t + q*t^4) +
             (r^4*s + r*s^4) + (r^4*t + r*t^4) + (s^4*t + s*t^4)) -
        z * ((p^3*q^2 + p^2*q^3) + (p^3*r^2 + p^2*r^3) + (p^3*s^2 + p^2*s^3) + (p^3*t^2 + p^2*t^3) +
             (q^3*r^2 + q^2*r^3) + (q^3*s^2 + q^2*s^3) + (q^3*t^2 + q^2*t^3) +
             (r^3*s^2 + r^2*s^3) + (r^3*t^2 + r^2*t^3) + (s^3*t^2 + s^2*t^3)) := by
  have h0 : 0 ≤
      (p^4*q*z + p*q^4*z - (p^3*q^2*z + p^2*q^3*z)) + (p^4*r*z + p*r^4*z - (p^3*r^2*z + p^2*r^3*z)) +
      (p^4*s*z + p*s^4*z - (p^3*s^2*z + p^2*s^3*z)) + (p^4*t*z + p*t^4*z - (p^3*t^2*z + p^2*t^3*z)) +
      (q^4*r*z + q*r^4*z - (q^3*r^2*z + q^2*r^3*z)) + (q^4*s*z + q*s^4*z - (q^3*s^2*z + q^2*s^3*z)) +
      (q^4*t*z + q*t^4*z - (q^3*t^2*z + q^2*t^3*z)) + (r^4*s*z + r*s^4*z - (r^3*s^2*z + r^2*s^3*z)) +
      (r^4*t*z + r*t^4*z - (r^3*t^2*z + r^2*t^3*z)) + (s^4*t*z + s*t^4*z - (s^3*t^2*z + s^2*t^3*z)) := by
    linarith [sq_411_321 p q z hp hq hz, sq_411_321 p r z hp hr hz, sq_411_321 p s z hp hs hz, sq_411_321 p t z hp ht hz,
              sq_411_321 q r z hq hr hz, sq_411_321 q s z hq hs hz, sq_411_321 q t z hq ht hz,
              sq_411_321 r s z hr hs hz, sq_411_321 r t z hr ht hz, sq_411_321 s t z hs ht hz]
  have hid : z * ((p^4*q + p*q^4) + (p^4*r + p*r^4) + (p^4*s + p*s^4) + (p^4*t + p*t^4) +
           (q^4*r + q*r^4) + (q^4*s + q*s^4) + (q^4*t + q*t^4) +
           (r^4*s + r*s^4) + (r^4*t + r*t^4) + (s^4*t + s*t^4)) -
      z * ((p^3*q^2 + p^2*q^3) + (p^3*r^2 + p^2*r^3) + (p^3*s^2 + p^2*s^3) + (p^3*t^2 + p^2*t^3) +
           (q^3*r^2 + q^2*r^3) + (q^3*s^2 + q^2*s^3) + (q^3*t^2 + q^2*t^3) +
           (r^3*s^2 + r^2*s^3) + (r^3*t^2 + r^2*t^3) + (s^3*t^2 + s^2*t^3)) =
      (p^4*q*z + p*q^4*z - (p^3*q^2*z + p^2*q^3*z)) + (p^4*r*z + p*r^4*z - (p^3*r^2*z + p^2*r^3*z)) +
      (p^4*s*z + p*s^4*z - (p^3*s^2*z + p^2*s^3*z)) + (p^4*t*z + p*t^4*z - (p^3*t^2*z + p^2*t^3*z)) +
      (q^4*r*z + q*r^4*z - (q^3*r^2*z + q^2*r^3*z)) + (q^4*s*z + q*s^4*z - (q^3*s^2*z + q^2*s^3*z)) +
      (q^4*t*z + q*t^4*z - (q^3*t^2*z + q^2*t^3*z)) + (r^4*s*z + r*s^4*z - (r^3*s^2*z + r^2*s^3*z)) +
      (r^4*t*z + r*t^4*z - (r^3*t^2*z + r^2*t^3*z)) + (s^4*t*z + s*t^4*z - (s^3*t^2*z + s^2*t^3*z)) := by ring
  linarith

private lemma grp_321_3111 (x p q r s t : ℚ) (hx : 0 ≤ x) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ x ^ 3 * ((p^2*q + p*q^2) + (p^2*r + p*r^2) + (p^2*s + p*s^2) + (p^2*t + p*t^2) +
                 (q^2*r + q*r^2) + (q^2*s + q*s^2) + (q^2*t + q*t^2) +
                 (r^2*s + r*s^2) + (r^2*t + r*t^2) + (s^2*t + s*t^2)) -
        2 * (x ^ 3 * (p*q*r + p*q*s + p*q*t + p*r*s + p*r*t + p*s*t + q*r*s + q*r*t + q*s*t + r*s*t)) := by
  have h0 : 0 ≤
      (x^3*(p^2*q+q*r^2+q^2*r+r*p^2+r^2*p+p*q^2) - 6*(x^3*p*q*r)) +
      (x^3*(p^2*q+q*s^2+q^2*s+s*p^2+s^2*p+p*q^2) - 6*(x^3*p*q*s)) +
      (x^3*(p^2*q+q*t^2+q^2*t+t*p^2+t^2*p+p*q^2) - 6*(x^3*p*q*t)) +
      (x^3*(p^2*r+r*s^2+r^2*s+s*p^2+s^2*p+p*r^2) - 6*(x^3*p*r*s)) +
      (x^3*(p^2*r+r*t^2+r^2*t+t*p^2+t^2*p+p*r^2) - 6*(x^3*p*r*t)) +
      (x^3*(p^2*s+s*t^2+s^2*t+t*p^2+t^2*p+p*s^2) - 6*(x^3*p*s*t)) +
      (x^3*(q^2*r+r*s^2+r^2*s+s*q^2+s^2*q+q*r^2) - 6*(x^3*q*r*s)) +
      (x^3*(q^2*r+r*t^2+r^2*t+t*q^2+t^2*q+q*r^2) - 6*(x^3*q*r*t)) +
      (x^3*(q^2*s+s*t^2+s^2*t+t*q^2+t^2*q+q*s^2) - 6*(x^3*q*s*t)) +
      (x^3*(r^2*s+s*t^2+s^2*t+t*r^2+t^2*r+r*s^2) - 6*(x^3*r*s*t)) := by
    linarith [sq_321_3111 x p q r hx hp hq hr, sq_321_3111 x p q s hx hp hq hs, sq_321_3111 x p q t hx hp hq ht,
              sq_321_3111 x p r s hx hp hr hs, sq_321_3111 x p r t hx hp hr ht, sq_321_3111 x p s t hx hp hs ht,
              sq_321_3111 x q r s hx hq hr hs, sq_321_3111 x q r t hx hq hr ht, sq_321_3111 x q s t hx hq hs ht,
              sq_321_3111 x r s t hx hr hs ht]
  have hid : 3 * (x ^ 3 * ((p^2*q + p*q^2) + (p^2*r + p*r^2) + (p^2*s + p*s^2) + (p^2*t + p*t^2) +
               (q^2*r + q*r^2) + (q^2*s + q*s^2) + (q^2*t + q*t^2) +
               (r^2*s + r*s^2) + (r^2*t + r*t^2) + (s^2*t + s*t^2)) -
      2 * (x ^ 3 * (p*q*r + p*q*s + p*q*t + p*r*s + p*r*t + p*s*t + q*r*s + q*r*t + q*s*t + r*s*t))) =
      (x^3*(p^2*q+q*r^2+q^2*r+r*p^2+r^2*p+p*q^2) - 6*(x^3*p*q*r)) +
      (x^3*(p^2*q+q*s^2+q^2*s+s*p^2+s^2*p+p*q^2) - 6*(x^3*p*q*s)) +
      (x^3*(p^2*q+q*t^2+q^2*t+t*p^2+t^2*p+p*q^2) - 6*(x^3*p*q*t)) +
      (x^3*(p^2*r+r*s^2+r^2*s+s*p^2+s^2*p+p*r^2) - 6*(x^3*p*r*s)) +
      (x^3*(p^2*r+r*t^2+r^2*t+t*p^2+t^2*p+p*r^2) - 6*(x^3*p*r*t)) +
      (x^3*(p^2*s+s*t^2+s^2*t+t*p^2+t^2*p+p*s^2) - 6*(x^3*p*s*t)) +
      (x^3*(q^2*r+r*s^2+r^2*s+s*q^2+s^2*q+q*r^2) - 6*(x^3*q*r*s)) +
      (x^3*(q^2*r+r*t^2+r^2*t+t*q^2+t^2*q+q*r^2) - 6*(x^3*q*r*t)) +
      (x^3*(q^2*s+s*t^2+s^2*t+t*q^2+t^2*q+q*s^2) - 6*(x^3*q*s*t)) +
      (x^3*(r^2*s+s*t^2+s^2*t+t*r^2+t^2*r+r*s^2) - 6*(x^3*r*s*t)) := by ring
  linarith

private lemma grp_222_2211 (x y p q r s : ℚ) :
    0 ≤ 3 * (x ^ 2 * y ^ 2 * (p^2 + q^2 + r^2 + s^2)) -
        2 * (x ^ 2 * y ^ 2 * (p*q + p*r + p*s + q*r + q*s + r*s)) := by
  have h0 : 0 ≤
      (x^2*y^2*p^2 + x^2*y^2*q^2 - 2*(x^2*y^2*p*q)) + (x^2*y^2*p^2 + x^2*y^2*r^2 - 2*(x^2*y^2*p*r)) +
      (x^2*y^2*p^2 + x^2*y^2*s^2 - 2*(x^2*y^2*p*s)) + (x^2*y^2*q^2 + x^2*y^2*r^2 - 2*(x^2*y^2*q*r)) +
      (x^2*y^2*q^2 + x^2*y^2*s^2 - 2*(x^2*y^2*q*s)) + (x^2*y^2*r^2 + x^2*y^2*s^2 - 2*(x^2*y^2*r*s)) := by
    linarith [sq_222_2211 x y p q, sq_222_2211 x y p r, sq_222_2211 x y p s,
              sq_222_2211 x y q r, sq_222_2211 x y q s, sq_222_2211 x y r s]
  have hid : 3 * (x ^ 2 * y ^ 2 * (p^2 + q^2 + r^2 + s^2)) -
      2 * (x ^ 2 * y ^ 2 * (p*q + p*r + p*s + q*r + q*s + r*s)) =
      (x^2*y^2*p^2 + x^2*y^2*q^2 - 2*(x^2*y^2*p*q)) + (x^2*y^2*p^2 + x^2*y^2*r^2 - 2*(x^2*y^2*p*r)) +
      (x^2*y^2*p^2 + x^2*y^2*s^2 - 2*(x^2*y^2*p*s)) + (x^2*y^2*q^2 + x^2*y^2*r^2 - 2*(x^2*y^2*q*r)) +
      (x^2*y^2*q^2 + x^2*y^2*s^2 - 2*(x^2*y^2*q*s)) + (x^2*y^2*r^2 + x^2*y^2*s^2 - 2*(x^2*y^2*r*s)) := by ring
  linarith

private lemma grp_3111_2211 (x y p q r s : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (x ^ 3 * y + x * y ^ 3) * (p*q + p*r + p*s + q*r + q*s + r*s) -
        2 * (x ^ 2 * y ^ 2 * (p*q + p*r + p*s + q*r + q*s + r*s)) := by
  rw [show (x ^ 3 * y + x * y ^ 3) * (p*q + p*r + p*s + q*r + q*s + r*s) -
      2 * (x ^ 2 * y ^ 2 * (p*q + p*r + p*s + q*r + q*s + r*s)) =
      x * y * (p*q + p*r + p*s + q*r + q*s + r*s) * (x - y) ^ 2 by ring]
  positivity

private lemma grp_2211_21111 (x p q r s t : ℚ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ x ^ 2 * (p^2*(q*r + q*s + q*t + r*s + r*t + s*t) +
                 q^2*(p*r + p*s + p*t + r*s + r*t + s*t) +
                 r^2*(p*q + p*s + p*t + q*s + q*t + s*t) +
                 s^2*(p*q + p*r + p*t + q*r + q*t + r*t) +
                 t^2*(p*q + p*r + p*s + q*r + q*s + r*s)) -
        6 * (x ^ 2 * (p*q*r*s + p*q*r*t + p*q*s*t + p*r*s*t + q*r*s*t)) := by
  have h0 : 0 ≤
      (x^2*((p^2+q^2)*r*s+(p^2+r^2)*q*s+(p^2+s^2)*q*r+(q^2+r^2)*p*s+(q^2+s^2)*p*r+(r^2+s^2)*p*q) - 12*(x^2*p*q*r*s)) +
      (x^2*((p^2+q^2)*r*t+(p^2+r^2)*q*t+(p^2+t^2)*q*r+(q^2+r^2)*p*t+(q^2+t^2)*p*r+(r^2+t^2)*p*q) - 12*(x^2*p*q*r*t)) +
      (x^2*((p^2+q^2)*s*t+(p^2+s^2)*q*t+(p^2+t^2)*q*s+(q^2+s^2)*p*t+(q^2+t^2)*p*s+(s^2+t^2)*p*q) - 12*(x^2*p*q*s*t)) +
      (x^2*((p^2+r^2)*s*t+(p^2+s^2)*r*t+(p^2+t^2)*r*s+(r^2+s^2)*p*t+(r^2+t^2)*p*s+(s^2+t^2)*p*r) - 12*(x^2*p*r*s*t)) +
      (x^2*((q^2+r^2)*s*t+(q^2+s^2)*r*t+(q^2+t^2)*r*s+(r^2+s^2)*q*t+(r^2+t^2)*q*s+(s^2+t^2)*q*r) - 12*(x^2*q*r*s*t)) := by
    linarith [sq_2211_21111 x p q r s hp hq hr hs, sq_2211_21111 x p q r t hp hq hr ht,
              sq_2211_21111 x p q s t hp hq hs ht, sq_2211_21111 x p r s t hp hr hs ht,
              sq_2211_21111 x q r s t hq hr hs ht]
  have hid : 2 * (x ^ 2 * (p^2*(q*r + q*s + q*t + r*s + r*t + s*t) +
               q^2*(p*r + p*s + p*t + r*s + r*t + s*t) +
               r^2*(p*q + p*s + p*t + q*s + q*t + s*t) +
               s^2*(p*q + p*r + p*t + q*r + q*t + r*t) +
               t^2*(p*q + p*r + p*s + q*r + q*s + r*s)) -
      6 * (x ^ 2 * (p*q*r*s + p*q*r*t + p*q*s*t + p*r*s*t + q*r*s*t))) =
      (x^2*((p^2+q^2)*r*s+(p^2+r^2)*q*s+(p^2+s^2)*q*r+(q^2+r^2)*p*s+(q^2+s^2)*p*r+(r^2+s^2)*p*q) - 12*(x^2*p*q*r*s)) +
      (x^2*((p^2+q^2)*r*t+(p^2+r^2)*q*t+(p^2+t^2)*q*r+(q^2+r^2)*p*t+(q^2+t^2)*p*r+(r^2+t^2)*p*q) - 12*(x^2*p*q*r*t)) +
      (x^2*((p^2+q^2)*s*t+(p^2+s^2)*q*t+(p^2+t^2)*q*s+(q^2+s^2)*p*t+(q^2+t^2)*p*s+(s^2+t^2)*p*q) - 12*(x^2*p*q*s*t)) +
      (x^2*((p^2+r^2)*s*t+(p^2+s^2)*r*t+(p^2+t^2)*r*s+(r^2+s^2)*p*t+(r^2+t^2)*p*s+(s^2+t^2)*p*r) - 12*(x^2*p*r*s*t)) +
      (x^2*((q^2+r^2)*s*t+(q^2+s^2)*r*t+(q^2+t^2)*r*s+(r^2+s^2)*q*t+(r^2+t^2)*q*s+(s^2+t^2)*q*r) - 12*(x^2*q*r*s*t)) := by ring
  linarith

/-! ### Symmetric Sums on 6 Variables -/

private def s51 (a b c d e f : ℚ) : ℚ :=
  (a^5*b + a*b^5) + (a^5*c + a*c^5) + (a^5*d + a*d^5) + (a^5*e + a*e^5) + (a^5*f + a*f^5) + (b^5*c + b*c^5) + (b^5*d + b*d^5) + (b^5*e + b*e^5) + (b^5*f + b*f^5) + (c^5*d + c*d^5) + (c^5*e + c*e^5) + (c^5*f + c*f^5) + (d^5*e + d*e^5) + (d^5*f + d*f^5) + (e^5*f + e*f^5)

private def s42 (a b c d e f : ℚ) : ℚ :=
  (a^4*b^2 + a^2*b^4) + (a^4*c^2 + a^2*c^4) + (a^4*d^2 + a^2*d^4) + (a^4*e^2 + a^2*e^4) + (a^4*f^2 + a^2*f^4) + (b^4*c^2 + b^2*c^4) + (b^4*d^2 + b^2*d^4) + (b^4*e^2 + b^2*e^4) + (b^4*f^2 + b^2*f^4) + (c^4*d^2 + c^2*d^4) + (c^4*e^2 + c^2*e^4) + (c^4*f^2 + c^2*f^4) + (d^4*e^2 + d^2*e^4) + (d^4*f^2 + d^2*f^4) + (e^4*f^2 + e^2*f^4)

private def s33 (a b c d e f : ℚ) : ℚ :=
  a^3*b^3 + a^3*c^3 + a^3*d^3 + a^3*e^3 + a^3*f^3 + b^3*c^3 + b^3*d^3 + b^3*e^3 + b^3*f^3 + c^3*d^3 + c^3*e^3 + c^3*f^3 + d^3*e^3 + d^3*f^3 + e^3*f^3

private def s411 (a b c d e f : ℚ) : ℚ :=
  a^4*(b*c + b*d + b*e + b*f + c*d + c*e + c*f + d*e + d*f + e*f) +
  b^4*(a*c + a*d + a*e + a*f + c*d + c*e + c*f + d*e + d*f + e*f) +
  c^4*(a*b + a*d + a*e + a*f + b*d + b*e + b*f + d*e + d*f + e*f) +
  d^4*(a*b + a*c + a*e + a*f + b*c + b*e + b*f + c*e + c*f + e*f) +
  e^4*(a*b + a*c + a*d + a*f + b*c + b*d + b*f + c*d + c*f + d*f) +
  f^4*(a*b + a*c + a*d + a*e + b*c + b*d + b*e + c*d + c*e + d*e)

private def s321 (a b c d e f : ℚ) : ℚ :=
  a^3*((b^2*c + b*c^2) + (b^2*d + b*d^2) + (b^2*e + b*e^2) + (b^2*f + b*f^2) + (c^2*d + c*d^2) + (c^2*e + c*e^2) + (c^2*f + c*f^2) + (d^2*e + d*e^2) + (d^2*f + d*f^2) + (e^2*f + e*f^2)) +
  b^3*((a^2*c + a*c^2) + (a^2*d + a*d^2) + (a^2*e + a*e^2) + (a^2*f + a*f^2) + (c^2*d + c*d^2) + (c^2*e + c*e^2) + (c^2*f + c*f^2) + (d^2*e + d*e^2) + (d^2*f + d*f^2) + (e^2*f + e*f^2)) +
  c^3*((a^2*b + a*b^2) + (a^2*d + a*d^2) + (a^2*e + a*e^2) + (a^2*f + a*f^2) + (b^2*d + b*d^2) + (b^2*e + b*e^2) + (b^2*f + b*f^2) + (d^2*e + d*e^2) + (d^2*f + d*f^2) + (e^2*f + e*f^2)) +
  d^3*((a^2*b + a*b^2) + (a^2*c + a*c^2) + (a^2*e + a*e^2) + (a^2*f + a*f^2) + (b^2*c + b*c^2) + (b^2*e + b*e^2) + (b^2*f + b*f^2) + (c^2*e + c*e^2) + (c^2*f + c*f^2) + (e^2*f + e*f^2)) +
  e^3*((a^2*b + a*b^2) + (a^2*c + a*c^2) + (a^2*d + a*d^2) + (a^2*f + a*f^2) + (b^2*c + b*c^2) + (b^2*d + b*d^2) + (b^2*f + b*f^2) + (c^2*d + c*d^2) + (c^2*f + c*f^2) + (d^2*f + d*f^2)) +
  f^3*((a^2*b + a*b^2) + (a^2*c + a*c^2) + (a^2*d + a*d^2) + (a^2*e + a*e^2) + (b^2*c + b*c^2) + (b^2*d + b*d^2) + (b^2*e + b*e^2) + (c^2*d + c*d^2) + (c^2*e + c*e^2) + (d^2*e + d*e^2))

private def s222 (a b c d e f : ℚ) : ℚ :=
  a^2*b^2*c^2 + a^2*b^2*d^2 + a^2*b^2*e^2 + a^2*b^2*f^2 + a^2*c^2*d^2 + a^2*c^2*e^2 + a^2*c^2*f^2 + a^2*d^2*e^2 + a^2*d^2*f^2 + a^2*e^2*f^2 + b^2*c^2*d^2 + b^2*c^2*e^2 + b^2*c^2*f^2 + b^2*d^2*e^2 + b^2*d^2*f^2 + b^2*e^2*f^2 + c^2*d^2*e^2 + c^2*d^2*f^2 + c^2*e^2*f^2 + d^2*e^2*f^2

private def s3111 (a b c d e f : ℚ) : ℚ :=
  a^3*(b*c*d + b*c*e + b*c*f + b*d*e + b*d*f + b*e*f + c*d*e + c*d*f + c*e*f + d*e*f) +
  b^3*(a*c*d + a*c*e + a*c*f + a*d*e + a*d*f + a*e*f + c*d*e + c*d*f + c*e*f + d*e*f) +
  c^3*(a*b*d + a*b*e + a*b*f + a*d*e + a*d*f + a*e*f + b*d*e + b*d*f + b*e*f + d*e*f) +
  d^3*(a*b*c + a*b*e + a*b*f + a*c*e + a*c*f + a*e*f + b*c*e + b*c*f + b*e*f + c*e*f) +
  e^3*(a*b*c + a*b*d + a*b*f + a*c*d + a*c*f + a*d*f + b*c*d + b*c*f + b*d*f + c*d*f) +
  f^3*(a*b*c + a*b*d + a*b*e + a*c*d + a*c*e + a*d*e + b*c*d + b*c*e + b*d*e + c*d*e)

private def s2211 (a b c d e f : ℚ) : ℚ :=
  a^2*b^2*(c*d + c*e + c*f + d*e + d*f + e*f) +
  a^2*c^2*(b*d + b*e + b*f + d*e + d*f + e*f) +
  a^2*d^2*(b*c + b*e + b*f + c*e + c*f + e*f) +
  a^2*e^2*(b*c + b*d + b*f + c*d + c*f + d*f) +
  a^2*f^2*(b*c + b*d + b*e + c*d + c*e + d*e) +
  b^2*c^2*(a*d + a*e + a*f + d*e + d*f + e*f) +
  b^2*d^2*(a*c + a*e + a*f + c*e + c*f + e*f) +
  b^2*e^2*(a*c + a*d + a*f + c*d + c*f + d*f) +
  b^2*f^2*(a*c + a*d + a*e + c*d + c*e + d*e) +
  c^2*d^2*(a*b + a*e + a*f + b*e + b*f + e*f) +
  c^2*e^2*(a*b + a*d + a*f + b*d + b*f + d*f) +
  c^2*f^2*(a*b + a*d + a*e + b*d + b*e + d*e) +
  d^2*e^2*(a*b + a*c + a*f + b*c + b*f + c*f) +
  d^2*f^2*(a*b + a*c + a*e + b*c + b*e + c*e) +
  e^2*f^2*(a*b + a*c + a*d + b*c + b*d + c*d)

private def s21111 (a b c d e f : ℚ) : ℚ :=
  a^2*(b*c*d*e + b*c*d*f + b*c*e*f + b*d*e*f + c*d*e*f) +
  b^2*(a*c*d*e + a*c*d*f + a*c*e*f + a*d*e*f + c*d*e*f) +
  c^2*(a*b*d*e + a*b*d*f + a*b*e*f + a*d*e*f + b*d*e*f) +
  d^2*(a*b*c*e + a*b*c*f + a*b*e*f + a*c*e*f + b*c*e*f) +
  e^2*(a*b*c*d + a*b*c*f + a*b*d*f + a*c*d*f + b*c*d*f) +
  f^2*(a*b*c*d + a*b*c*e + a*b*d*e + a*c*d*e + b*c*d*e)

private def sixVarRHS (a b c d e f : ℚ) : ℚ :=
  12 * s51 a b c d e f + 30 * s42 a b c d e f + 40 * s33 a b c d e f +
  75 * s411 a b c d e f + 150 * s321 a b c d e f + 225 * s222 a b c d e f +
  400 * s3111 a b c d e f + 600 * s2211 a b c d e f + 1800 * s21111 a b c d e f

/-- Exact 6-variable Muirhead inequality:
`sixVarRHS a b c d e f ≥ 160860 * a * b * c * d * e * f` for all `a, b, c, d, e, f ≥ 0`. -/
private lemma six_var_muirhead (a b c d e f : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    160860 * (a * b * c * d * e * f) ≤ sixVarRHS a b c d e f := by
  have h1 : 0 ≤ s51 a b c d e f - s42 a b c d e f := by
    have h0 : 0 ≤
      ((a^5*b + a*b^5) - (a^4*b^2 + a^2*b^4)) +
      ((a^5*c + a*c^5) - (a^4*c^2 + a^2*c^4)) +
      ((a^5*d + a*d^5) - (a^4*d^2 + a^2*d^4)) +
      ((a^5*e + a*e^5) - (a^4*e^2 + a^2*e^4)) +
      ((a^5*f + a*f^5) - (a^4*f^2 + a^2*f^4)) +
      ((b^5*c + b*c^5) - (b^4*c^2 + b^2*c^4)) +
      ((b^5*d + b*d^5) - (b^4*d^2 + b^2*d^4)) +
      ((b^5*e + b*e^5) - (b^4*e^2 + b^2*e^4)) +
      ((b^5*f + b*f^5) - (b^4*f^2 + b^2*f^4)) +
      ((c^5*d + c*d^5) - (c^4*d^2 + c^2*d^4)) +
      ((c^5*e + c*e^5) - (c^4*e^2 + c^2*e^4)) +
      ((c^5*f + c*f^5) - (c^4*f^2 + c^2*f^4)) +
      ((d^5*e + d*e^5) - (d^4*e^2 + d^2*e^4)) +
      ((d^5*f + d*f^5) - (d^4*f^2 + d^2*f^4)) +
      ((e^5*f + e*f^5) - (e^4*f^2 + e^2*f^4)) := by
      linarith [sq_51 a b ha hb, sq_51 a c ha hc, sq_51 a d ha hd, sq_51 a e ha he, sq_51 a f ha hf, sq_51 b c hb hc, sq_51 b d hb hd, sq_51 b e hb he, sq_51 b f hb hf, sq_51 c d hc hd, sq_51 c e hc he, sq_51 c f hc hf, sq_51 d e hd he, sq_51 d f hd hf, sq_51 e f he hf]
    have hid : s51 a b c d e f - s42 a b c d e f =
      ((a^5*b + a*b^5) - (a^4*b^2 + a^2*b^4)) +
      ((a^5*c + a*c^5) - (a^4*c^2 + a^2*c^4)) +
      ((a^5*d + a*d^5) - (a^4*d^2 + a^2*d^4)) +
      ((a^5*e + a*e^5) - (a^4*e^2 + a^2*e^4)) +
      ((a^5*f + a*f^5) - (a^4*f^2 + a^2*f^4)) +
      ((b^5*c + b*c^5) - (b^4*c^2 + b^2*c^4)) +
      ((b^5*d + b*d^5) - (b^4*d^2 + b^2*d^4)) +
      ((b^5*e + b*e^5) - (b^4*e^2 + b^2*e^4)) +
      ((b^5*f + b*f^5) - (b^4*f^2 + b^2*f^4)) +
      ((c^5*d + c*d^5) - (c^4*d^2 + c^2*d^4)) +
      ((c^5*e + c*e^5) - (c^4*e^2 + c^2*e^4)) +
      ((c^5*f + c*f^5) - (c^4*f^2 + c^2*f^4)) +
      ((d^5*e + d*e^5) - (d^4*e^2 + d^2*e^4)) +
      ((d^5*f + d*f^5) - (d^4*f^2 + d^2*f^4)) +
      ((e^5*f + e*f^5) - (e^4*f^2 + e^2*f^4)) := by
      dsimp only [s51, s42, s33, s411, s321, s222, s3111, s2211, s21111]; ring
    linarith
  have h2 : 0 ≤ 2 * s42 a b c d e f - s411 a b c d e f := by
    have h0 : 0 ≤
      (4 * (a^4 * (b^2 + c^2 + d^2 + e^2 + f^2)) - 2 * (a^4 * (b*c + b*d + b*e + b*f + c*d + c*e + c*f + d*e + d*f + e*f))) +
      (4 * (b^4 * (a^2 + c^2 + d^2 + e^2 + f^2)) - 2 * (b^4 * (a*c + a*d + a*e + a*f + c*d + c*e + c*f + d*e + d*f + e*f))) +
      (4 * (c^4 * (a^2 + b^2 + d^2 + e^2 + f^2)) - 2 * (c^4 * (a*b + a*d + a*e + a*f + b*d + b*e + b*f + d*e + d*f + e*f))) +
      (4 * (d^4 * (a^2 + b^2 + c^2 + e^2 + f^2)) - 2 * (d^4 * (a*b + a*c + a*e + a*f + b*c + b*e + b*f + c*e + c*f + e*f))) +
      (4 * (e^4 * (a^2 + b^2 + c^2 + d^2 + f^2)) - 2 * (e^4 * (a*b + a*c + a*d + a*f + b*c + b*d + b*f + c*d + c*f + d*f))) +
      (4 * (f^4 * (a^2 + b^2 + c^2 + d^2 + e^2)) - 2 * (f^4 * (a*b + a*c + a*d + a*e + b*c + b*d + b*e + c*d + c*e + d*e))) := by
      linarith [grp_42_411 a b c d e f ha, grp_42_411 b a c d e f hb, grp_42_411 c a b d e f hc, grp_42_411 d a b c e f hd, grp_42_411 e a b c d f he, grp_42_411 f a b c d e hf]
    have hid : 2 * (2 * s42 a b c d e f - s411 a b c d e f) =
      (4 * (a^4 * (b^2 + c^2 + d^2 + e^2 + f^2)) - 2 * (a^4 * (b*c + b*d + b*e + b*f + c*d + c*e + c*f + d*e + d*f + e*f))) +
      (4 * (b^4 * (a^2 + c^2 + d^2 + e^2 + f^2)) - 2 * (b^4 * (a*c + a*d + a*e + a*f + c*d + c*e + c*f + d*e + d*f + e*f))) +
      (4 * (c^4 * (a^2 + b^2 + d^2 + e^2 + f^2)) - 2 * (c^4 * (a*b + a*d + a*e + a*f + b*d + b*e + b*f + d*e + d*f + e*f))) +
      (4 * (d^4 * (a^2 + b^2 + c^2 + e^2 + f^2)) - 2 * (d^4 * (a*b + a*c + a*e + a*f + b*c + b*e + b*f + c*e + c*f + e*f))) +
      (4 * (e^4 * (a^2 + b^2 + c^2 + d^2 + f^2)) - 2 * (e^4 * (a*b + a*c + a*d + a*f + b*c + b*d + b*f + c*d + c*f + d*f))) +
      (4 * (f^4 * (a^2 + b^2 + c^2 + d^2 + e^2)) - 2 * (f^4 * (a*b + a*c + a*d + a*e + b*c + b*d + b*e + c*d + c*e + d*e))) := by
      dsimp only [s51, s42, s33, s411, s321, s222, s3111, s2211, s21111]; ring
    linarith
  have h3 : 0 ≤ 8 * s33 a b c d e f - s321 a b c d e f := by
    have h0 : 0 ≤
      (4 * (a^3 * (b^3 + c^3 + d^3 + e^3 + f^3)) - a^3 * ((b^2*c + b*c^2) + (b^2*d + b*d^2) + (b^2*e + b*e^2) + (b^2*f + b*f^2) + (c^2*d + c*d^2) + (c^2*e + c*e^2) + (c^2*f + c*f^2) + (d^2*e + d*e^2) + (d^2*f + d*f^2) + (e^2*f + e*f^2))) +
      (4 * (b^3 * (a^3 + c^3 + d^3 + e^3 + f^3)) - b^3 * ((a^2*c + a*c^2) + (a^2*d + a*d^2) + (a^2*e + a*e^2) + (a^2*f + a*f^2) + (c^2*d + c*d^2) + (c^2*e + c*e^2) + (c^2*f + c*f^2) + (d^2*e + d*e^2) + (d^2*f + d*f^2) + (e^2*f + e*f^2))) +
      (4 * (c^3 * (a^3 + b^3 + d^3 + e^3 + f^3)) - c^3 * ((a^2*b + a*b^2) + (a^2*d + a*d^2) + (a^2*e + a*e^2) + (a^2*f + a*f^2) + (b^2*d + b*d^2) + (b^2*e + b*e^2) + (b^2*f + b*f^2) + (d^2*e + d*e^2) + (d^2*f + d*f^2) + (e^2*f + e*f^2))) +
      (4 * (d^3 * (a^3 + b^3 + c^3 + e^3 + f^3)) - d^3 * ((a^2*b + a*b^2) + (a^2*c + a*c^2) + (a^2*e + a*e^2) + (a^2*f + a*f^2) + (b^2*c + b*c^2) + (b^2*e + b*e^2) + (b^2*f + b*f^2) + (c^2*e + c*e^2) + (c^2*f + c*f^2) + (e^2*f + e*f^2))) +
      (4 * (e^3 * (a^3 + b^3 + c^3 + d^3 + f^3)) - e^3 * ((a^2*b + a*b^2) + (a^2*c + a*c^2) + (a^2*d + a*d^2) + (a^2*f + a*f^2) + (b^2*c + b*c^2) + (b^2*d + b*d^2) + (b^2*f + b*f^2) + (c^2*d + c*d^2) + (c^2*f + c*f^2) + (d^2*f + d*f^2))) +
      (4 * (f^3 * (a^3 + b^3 + c^3 + d^3 + e^3)) - f^3 * ((a^2*b + a*b^2) + (a^2*c + a*c^2) + (a^2*d + a*d^2) + (a^2*e + a*e^2) + (b^2*c + b*c^2) + (b^2*d + b*d^2) + (b^2*e + b*e^2) + (c^2*d + c*d^2) + (c^2*e + c*e^2) + (d^2*e + d*e^2))) := by
      linarith [grp_33_321 a b c d e f ha hb hc hd he hf, grp_33_321 b a c d e f hb ha hc hd he hf, grp_33_321 c a b d e f hc ha hb hd he hf, grp_33_321 d a b c e f hd ha hb hc he hf, grp_33_321 e a b c d f he ha hb hc hd hf, grp_33_321 f a b c d e hf ha hb hc hd he]
    have hid : 8 * s33 a b c d e f - s321 a b c d e f =
      (4 * (a^3 * (b^3 + c^3 + d^3 + e^3 + f^3)) - a^3 * ((b^2*c + b*c^2) + (b^2*d + b*d^2) + (b^2*e + b*e^2) + (b^2*f + b*f^2) + (c^2*d + c*d^2) + (c^2*e + c*e^2) + (c^2*f + c*f^2) + (d^2*e + d*e^2) + (d^2*f + d*f^2) + (e^2*f + e*f^2))) +
      (4 * (b^3 * (a^3 + c^3 + d^3 + e^3 + f^3)) - b^3 * ((a^2*c + a*c^2) + (a^2*d + a*d^2) + (a^2*e + a*e^2) + (a^2*f + a*f^2) + (c^2*d + c*d^2) + (c^2*e + c*e^2) + (c^2*f + c*f^2) + (d^2*e + d*e^2) + (d^2*f + d*f^2) + (e^2*f + e*f^2))) +
      (4 * (c^3 * (a^3 + b^3 + d^3 + e^3 + f^3)) - c^3 * ((a^2*b + a*b^2) + (a^2*d + a*d^2) + (a^2*e + a*e^2) + (a^2*f + a*f^2) + (b^2*d + b*d^2) + (b^2*e + b*e^2) + (b^2*f + b*f^2) + (d^2*e + d*e^2) + (d^2*f + d*f^2) + (e^2*f + e*f^2))) +
      (4 * (d^3 * (a^3 + b^3 + c^3 + e^3 + f^3)) - d^3 * ((a^2*b + a*b^2) + (a^2*c + a*c^2) + (a^2*e + a*e^2) + (a^2*f + a*f^2) + (b^2*c + b*c^2) + (b^2*e + b*e^2) + (b^2*f + b*f^2) + (c^2*e + c*e^2) + (c^2*f + c*f^2) + (e^2*f + e*f^2))) +
      (4 * (e^3 * (a^3 + b^3 + c^3 + d^3 + f^3)) - e^3 * ((a^2*b + a*b^2) + (a^2*c + a*c^2) + (a^2*d + a*d^2) + (a^2*f + a*f^2) + (b^2*c + b*c^2) + (b^2*d + b*d^2) + (b^2*f + b*f^2) + (c^2*d + c*d^2) + (c^2*f + c*f^2) + (d^2*f + d*f^2))) +
      (4 * (f^3 * (a^3 + b^3 + c^3 + d^3 + e^3)) - f^3 * ((a^2*b + a*b^2) + (a^2*c + a*c^2) + (a^2*d + a*d^2) + (a^2*e + a*e^2) + (b^2*c + b*c^2) + (b^2*d + b*d^2) + (b^2*e + b*e^2) + (c^2*d + c*d^2) + (c^2*e + c*e^2) + (d^2*e + d*e^2))) := by
      dsimp only [s51, s42, s33, s411, s321, s222, s3111, s2211, s21111]; ring
    linarith
  have h4 : 0 ≤ 2 * s411 a b c d e f - s321 a b c d e f := by
    have h0 : 0 ≤
      (a * ((b^4*c + b*c^4) + (b^4*d + b*d^4) + (b^4*e + b*e^4) + (b^4*f + b*f^4) + (c^4*d + c*d^4) + (c^4*e + c*e^4) + (c^4*f + c*f^4) + (d^4*e + d*e^4) + (d^4*f + d*f^4) + (e^4*f + e*f^4)) - a * ((b^3*c^2 + b^2*c^3) + (b^3*d^2 + b^2*d^3) + (b^3*e^2 + b^2*e^3) + (b^3*f^2 + b^2*f^3) + (c^3*d^2 + c^2*d^3) + (c^3*e^2 + c^2*e^3) + (c^3*f^2 + c^2*f^3) + (d^3*e^2 + d^2*e^3) + (d^3*f^2 + d^2*f^3) + (e^3*f^2 + e^2*f^3))) +
      (b * ((a^4*c + a*c^4) + (a^4*d + a*d^4) + (a^4*e + a*e^4) + (a^4*f + a*f^4) + (c^4*d + c*d^4) + (c^4*e + c*e^4) + (c^4*f + c*f^4) + (d^4*e + d*e^4) + (d^4*f + d*f^4) + (e^4*f + e*f^4)) - b * ((a^3*c^2 + a^2*c^3) + (a^3*d^2 + a^2*d^3) + (a^3*e^2 + a^2*e^3) + (a^3*f^2 + a^2*f^3) + (c^3*d^2 + c^2*d^3) + (c^3*e^2 + c^2*e^3) + (c^3*f^2 + c^2*f^3) + (d^3*e^2 + d^2*e^3) + (d^3*f^2 + d^2*f^3) + (e^3*f^2 + e^2*f^3))) +
      (c * ((a^4*b + a*b^4) + (a^4*d + a*d^4) + (a^4*e + a*e^4) + (a^4*f + a*f^4) + (b^4*d + b*d^4) + (b^4*e + b*e^4) + (b^4*f + b*f^4) + (d^4*e + d*e^4) + (d^4*f + d*f^4) + (e^4*f + e*f^4)) - c * ((a^3*b^2 + a^2*b^3) + (a^3*d^2 + a^2*d^3) + (a^3*e^2 + a^2*e^3) + (a^3*f^2 + a^2*f^3) + (b^3*d^2 + b^2*d^3) + (b^3*e^2 + b^2*e^3) + (b^3*f^2 + b^2*f^3) + (d^3*e^2 + d^2*e^3) + (d^3*f^2 + d^2*f^3) + (e^3*f^2 + e^2*f^3))) +
      (d * ((a^4*b + a*b^4) + (a^4*c + a*c^4) + (a^4*e + a*e^4) + (a^4*f + a*f^4) + (b^4*c + b*c^4) + (b^4*e + b*e^4) + (b^4*f + b*f^4) + (c^4*e + c*e^4) + (c^4*f + c*f^4) + (e^4*f + e*f^4)) - d * ((a^3*b^2 + a^2*b^3) + (a^3*c^2 + a^2*c^3) + (a^3*e^2 + a^2*e^3) + (a^3*f^2 + a^2*f^3) + (b^3*c^2 + b^2*c^3) + (b^3*e^2 + b^2*e^3) + (b^3*f^2 + b^2*f^3) + (c^3*e^2 + c^2*e^3) + (c^3*f^2 + c^2*f^3) + (e^3*f^2 + e^2*f^3))) +
      (e * ((a^4*b + a*b^4) + (a^4*c + a*c^4) + (a^4*d + a*d^4) + (a^4*f + a*f^4) + (b^4*c + b*c^4) + (b^4*d + b*d^4) + (b^4*f + b*f^4) + (c^4*d + c*d^4) + (c^4*f + c*f^4) + (d^4*f + d*f^4)) - e * ((a^3*b^2 + a^2*b^3) + (a^3*c^2 + a^2*c^3) + (a^3*d^2 + a^2*d^3) + (a^3*f^2 + a^2*f^3) + (b^3*c^2 + b^2*c^3) + (b^3*d^2 + b^2*d^3) + (b^3*f^2 + b^2*f^3) + (c^3*d^2 + c^2*d^3) + (c^3*f^2 + c^2*f^3) + (d^3*f^2 + d^2*f^3))) +
      (f * ((a^4*b + a*b^4) + (a^4*c + a*c^4) + (a^4*d + a*d^4) + (a^4*e + a*e^4) + (b^4*c + b*c^4) + (b^4*d + b*d^4) + (b^4*e + b*e^4) + (c^4*d + c*d^4) + (c^4*e + c*e^4) + (d^4*e + d*e^4)) - f * ((a^3*b^2 + a^2*b^3) + (a^3*c^2 + a^2*c^3) + (a^3*d^2 + a^2*d^3) + (a^3*e^2 + a^2*e^3) + (b^3*c^2 + b^2*c^3) + (b^3*d^2 + b^2*d^3) + (b^3*e^2 + b^2*e^3) + (c^3*d^2 + c^2*d^3) + (c^3*e^2 + c^2*e^3) + (d^3*e^2 + d^2*e^3))) := by
      linarith [grp_411_321 a b c d e f ha hb hc hd he hf, grp_411_321 b a c d e f hb ha hc hd he hf, grp_411_321 c a b d e f hc ha hb hd he hf, grp_411_321 d a b c e f hd ha hb hc he hf, grp_411_321 e a b c d f he ha hb hc hd hf, grp_411_321 f a b c d e hf ha hb hc hd he]
    have hid : 2 * s411 a b c d e f - s321 a b c d e f =
      (a * ((b^4*c + b*c^4) + (b^4*d + b*d^4) + (b^4*e + b*e^4) + (b^4*f + b*f^4) + (c^4*d + c*d^4) + (c^4*e + c*e^4) + (c^4*f + c*f^4) + (d^4*e + d*e^4) + (d^4*f + d*f^4) + (e^4*f + e*f^4)) - a * ((b^3*c^2 + b^2*c^3) + (b^3*d^2 + b^2*d^3) + (b^3*e^2 + b^2*e^3) + (b^3*f^2 + b^2*f^3) + (c^3*d^2 + c^2*d^3) + (c^3*e^2 + c^2*e^3) + (c^3*f^2 + c^2*f^3) + (d^3*e^2 + d^2*e^3) + (d^3*f^2 + d^2*f^3) + (e^3*f^2 + e^2*f^3))) +
      (b * ((a^4*c + a*c^4) + (a^4*d + a*d^4) + (a^4*e + a*e^4) + (a^4*f + a*f^4) + (c^4*d + c*d^4) + (c^4*e + c*e^4) + (c^4*f + c*f^4) + (d^4*e + d*e^4) + (d^4*f + d*f^4) + (e^4*f + e*f^4)) - b * ((a^3*c^2 + a^2*c^3) + (a^3*d^2 + a^2*d^3) + (a^3*e^2 + a^2*e^3) + (a^3*f^2 + a^2*f^3) + (c^3*d^2 + c^2*d^3) + (c^3*e^2 + c^2*e^3) + (c^3*f^2 + c^2*f^3) + (d^3*e^2 + d^2*e^3) + (d^3*f^2 + d^2*f^3) + (e^3*f^2 + e^2*f^3))) +
      (c * ((a^4*b + a*b^4) + (a^4*d + a*d^4) + (a^4*e + a*e^4) + (a^4*f + a*f^4) + (b^4*d + b*d^4) + (b^4*e + b*e^4) + (b^4*f + b*f^4) + (d^4*e + d*e^4) + (d^4*f + d*f^4) + (e^4*f + e*f^4)) - c * ((a^3*b^2 + a^2*b^3) + (a^3*d^2 + a^2*d^3) + (a^3*e^2 + a^2*e^3) + (a^3*f^2 + a^2*f^3) + (b^3*d^2 + b^2*d^3) + (b^3*e^2 + b^2*e^3) + (b^3*f^2 + b^2*f^3) + (d^3*e^2 + d^2*e^3) + (d^3*f^2 + d^2*f^3) + (e^3*f^2 + e^2*f^3))) +
      (d * ((a^4*b + a*b^4) + (a^4*c + a*c^4) + (a^4*e + a*e^4) + (a^4*f + a*f^4) + (b^4*c + b*c^4) + (b^4*e + b*e^4) + (b^4*f + b*f^4) + (c^4*e + c*e^4) + (c^4*f + c*f^4) + (e^4*f + e*f^4)) - d * ((a^3*b^2 + a^2*b^3) + (a^3*c^2 + a^2*c^3) + (a^3*e^2 + a^2*e^3) + (a^3*f^2 + a^2*f^3) + (b^3*c^2 + b^2*c^3) + (b^3*e^2 + b^2*e^3) + (b^3*f^2 + b^2*f^3) + (c^3*e^2 + c^2*e^3) + (c^3*f^2 + c^2*f^3) + (e^3*f^2 + e^2*f^3))) +
      (e * ((a^4*b + a*b^4) + (a^4*c + a*c^4) + (a^4*d + a*d^4) + (a^4*f + a*f^4) + (b^4*c + b*c^4) + (b^4*d + b*d^4) + (b^4*f + b*f^4) + (c^4*d + c*d^4) + (c^4*f + c*f^4) + (d^4*f + d*f^4)) - e * ((a^3*b^2 + a^2*b^3) + (a^3*c^2 + a^2*c^3) + (a^3*d^2 + a^2*d^3) + (a^3*f^2 + a^2*f^3) + (b^3*c^2 + b^2*c^3) + (b^3*d^2 + b^2*d^3) + (b^3*f^2 + b^2*f^3) + (c^3*d^2 + c^2*d^3) + (c^3*f^2 + c^2*f^3) + (d^3*f^2 + d^2*f^3))) +
      (f * ((a^4*b + a*b^4) + (a^4*c + a*c^4) + (a^4*d + a*d^4) + (a^4*e + a*e^4) + (b^4*c + b*c^4) + (b^4*d + b*d^4) + (b^4*e + b*e^4) + (c^4*d + c*d^4) + (c^4*e + c*e^4) + (d^4*e + d*e^4)) - f * ((a^3*b^2 + a^2*b^3) + (a^3*c^2 + a^2*c^3) + (a^3*d^2 + a^2*d^3) + (a^3*e^2 + a^2*e^3) + (b^3*c^2 + b^2*c^3) + (b^3*d^2 + b^2*d^3) + (b^3*e^2 + b^2*e^3) + (c^3*d^2 + c^2*d^3) + (c^3*e^2 + c^2*e^3) + (d^3*e^2 + d^2*e^3))) := by
      dsimp only [s51, s42, s33, s411, s321, s222, s3111, s2211, s21111]; ring
    linarith
  have h5 : 0 ≤ s321 a b c d e f - 2 * s3111 a b c d e f := by
    have h0 : 0 ≤
      (a^3 * ((b^2*c + b*c^2) + (b^2*d + b*d^2) + (b^2*e + b*e^2) + (b^2*f + b*f^2) + (c^2*d + c*d^2) + (c^2*e + c*e^2) + (c^2*f + c*f^2) + (d^2*e + d*e^2) + (d^2*f + d*f^2) + (e^2*f + e*f^2)) - 2 * (a^3 * (b*c*d + b*c*e + b*c*f + b*d*e + b*d*f + b*e*f + c*d*e + c*d*f + c*e*f + d*e*f))) +
      (b^3 * ((a^2*c + a*c^2) + (a^2*d + a*d^2) + (a^2*e + a*e^2) + (a^2*f + a*f^2) + (c^2*d + c*d^2) + (c^2*e + c*e^2) + (c^2*f + c*f^2) + (d^2*e + d*e^2) + (d^2*f + d*f^2) + (e^2*f + e*f^2)) - 2 * (b^3 * (a*c*d + a*c*e + a*c*f + a*d*e + a*d*f + a*e*f + c*d*e + c*d*f + c*e*f + d*e*f))) +
      (c^3 * ((a^2*b + a*b^2) + (a^2*d + a*d^2) + (a^2*e + a*e^2) + (a^2*f + a*f^2) + (b^2*d + b*d^2) + (b^2*e + b*e^2) + (b^2*f + b*f^2) + (d^2*e + d*e^2) + (d^2*f + d*f^2) + (e^2*f + e*f^2)) - 2 * (c^3 * (a*b*d + a*b*e + a*b*f + a*d*e + a*d*f + a*e*f + b*d*e + b*d*f + b*e*f + d*e*f))) +
      (d^3 * ((a^2*b + a*b^2) + (a^2*c + a*c^2) + (a^2*e + a*e^2) + (a^2*f + a*f^2) + (b^2*c + b*c^2) + (b^2*e + b*e^2) + (b^2*f + b*f^2) + (c^2*e + c*e^2) + (c^2*f + c*f^2) + (e^2*f + e*f^2)) - 2 * (d^3 * (a*b*c + a*b*e + a*b*f + a*c*e + a*c*f + a*e*f + b*c*e + b*c*f + b*e*f + c*e*f))) +
      (e^3 * ((a^2*b + a*b^2) + (a^2*c + a*c^2) + (a^2*d + a*d^2) + (a^2*f + a*f^2) + (b^2*c + b*c^2) + (b^2*d + b*d^2) + (b^2*f + b*f^2) + (c^2*d + c*d^2) + (c^2*f + c*f^2) + (d^2*f + d*f^2)) - 2 * (e^3 * (a*b*c + a*b*d + a*b*f + a*c*d + a*c*f + a*d*f + b*c*d + b*c*f + b*d*f + c*d*f))) +
      (f^3 * ((a^2*b + a*b^2) + (a^2*c + a*c^2) + (a^2*d + a*d^2) + (a^2*e + a*e^2) + (b^2*c + b*c^2) + (b^2*d + b*d^2) + (b^2*e + b*e^2) + (c^2*d + c*d^2) + (c^2*e + c*e^2) + (d^2*e + d*e^2)) - 2 * (f^3 * (a*b*c + a*b*d + a*b*e + a*c*d + a*c*e + a*d*e + b*c*d + b*c*e + b*d*e + c*d*e))) := by
      linarith [grp_321_3111 a b c d e f ha hb hc hd he hf, grp_321_3111 b a c d e f hb ha hc hd he hf, grp_321_3111 c a b d e f hc ha hb hd he hf, grp_321_3111 d a b c e f hd ha hb hc he hf, grp_321_3111 e a b c d f he ha hb hc hd hf, grp_321_3111 f a b c d e hf ha hb hc hd he]
    have hid : s321 a b c d e f - 2 * s3111 a b c d e f =
      (a^3 * ((b^2*c + b*c^2) + (b^2*d + b*d^2) + (b^2*e + b*e^2) + (b^2*f + b*f^2) + (c^2*d + c*d^2) + (c^2*e + c*e^2) + (c^2*f + c*f^2) + (d^2*e + d*e^2) + (d^2*f + d*f^2) + (e^2*f + e*f^2)) - 2 * (a^3 * (b*c*d + b*c*e + b*c*f + b*d*e + b*d*f + b*e*f + c*d*e + c*d*f + c*e*f + d*e*f))) +
      (b^3 * ((a^2*c + a*c^2) + (a^2*d + a*d^2) + (a^2*e + a*e^2) + (a^2*f + a*f^2) + (c^2*d + c*d^2) + (c^2*e + c*e^2) + (c^2*f + c*f^2) + (d^2*e + d*e^2) + (d^2*f + d*f^2) + (e^2*f + e*f^2)) - 2 * (b^3 * (a*c*d + a*c*e + a*c*f + a*d*e + a*d*f + a*e*f + c*d*e + c*d*f + c*e*f + d*e*f))) +
      (c^3 * ((a^2*b + a*b^2) + (a^2*d + a*d^2) + (a^2*e + a*e^2) + (a^2*f + a*f^2) + (b^2*d + b*d^2) + (b^2*e + b*e^2) + (b^2*f + b*f^2) + (d^2*e + d*e^2) + (d^2*f + d*f^2) + (e^2*f + e*f^2)) - 2 * (c^3 * (a*b*d + a*b*e + a*b*f + a*d*e + a*d*f + a*e*f + b*d*e + b*d*f + b*e*f + d*e*f))) +
      (d^3 * ((a^2*b + a*b^2) + (a^2*c + a*c^2) + (a^2*e + a*e^2) + (a^2*f + a*f^2) + (b^2*c + b*c^2) + (b^2*e + b*e^2) + (b^2*f + b*f^2) + (c^2*e + c*e^2) + (c^2*f + c*f^2) + (e^2*f + e*f^2)) - 2 * (d^3 * (a*b*c + a*b*e + a*b*f + a*c*e + a*c*f + a*e*f + b*c*e + b*c*f + b*e*f + c*e*f))) +
      (e^3 * ((a^2*b + a*b^2) + (a^2*c + a*c^2) + (a^2*d + a*d^2) + (a^2*f + a*f^2) + (b^2*c + b*c^2) + (b^2*d + b*d^2) + (b^2*f + b*f^2) + (c^2*d + c*d^2) + (c^2*f + c*f^2) + (d^2*f + d*f^2)) - 2 * (e^3 * (a*b*c + a*b*d + a*b*f + a*c*d + a*c*f + a*d*f + b*c*d + b*c*f + b*d*f + c*d*f))) +
      (f^3 * ((a^2*b + a*b^2) + (a^2*c + a*c^2) + (a^2*d + a*d^2) + (a^2*e + a*e^2) + (b^2*c + b*c^2) + (b^2*d + b*d^2) + (b^2*e + b*e^2) + (c^2*d + c*d^2) + (c^2*e + c*e^2) + (d^2*e + d*e^2)) - 2 * (f^3 * (a*b*c + a*b*d + a*b*e + a*c*d + a*c*e + a*d*e + b*c*d + b*c*e + b*d*e + c*d*e))) := by
      dsimp only [s51, s42, s33, s411, s321, s222, s3111, s2211, s21111]; ring
    linarith
  have h6 : 0 ≤ 9 * s222 a b c d e f - 2 * s2211 a b c d e f := by
    have h0 : 0 ≤
      (3 * (a^2 * b^2 * (c^2 + d^2 + e^2 + f^2)) - 2 * (a^2 * b^2 * (c*d + c*e + c*f + d*e + d*f + e*f))) +
      (3 * (a^2 * c^2 * (b^2 + d^2 + e^2 + f^2)) - 2 * (a^2 * c^2 * (b*d + b*e + b*f + d*e + d*f + e*f))) +
      (3 * (a^2 * d^2 * (b^2 + c^2 + e^2 + f^2)) - 2 * (a^2 * d^2 * (b*c + b*e + b*f + c*e + c*f + e*f))) +
      (3 * (a^2 * e^2 * (b^2 + c^2 + d^2 + f^2)) - 2 * (a^2 * e^2 * (b*c + b*d + b*f + c*d + c*f + d*f))) +
      (3 * (a^2 * f^2 * (b^2 + c^2 + d^2 + e^2)) - 2 * (a^2 * f^2 * (b*c + b*d + b*e + c*d + c*e + d*e))) +
      (3 * (b^2 * c^2 * (a^2 + d^2 + e^2 + f^2)) - 2 * (b^2 * c^2 * (a*d + a*e + a*f + d*e + d*f + e*f))) +
      (3 * (b^2 * d^2 * (a^2 + c^2 + e^2 + f^2)) - 2 * (b^2 * d^2 * (a*c + a*e + a*f + c*e + c*f + e*f))) +
      (3 * (b^2 * e^2 * (a^2 + c^2 + d^2 + f^2)) - 2 * (b^2 * e^2 * (a*c + a*d + a*f + c*d + c*f + d*f))) +
      (3 * (b^2 * f^2 * (a^2 + c^2 + d^2 + e^2)) - 2 * (b^2 * f^2 * (a*c + a*d + a*e + c*d + c*e + d*e))) +
      (3 * (c^2 * d^2 * (a^2 + b^2 + e^2 + f^2)) - 2 * (c^2 * d^2 * (a*b + a*e + a*f + b*e + b*f + e*f))) +
      (3 * (c^2 * e^2 * (a^2 + b^2 + d^2 + f^2)) - 2 * (c^2 * e^2 * (a*b + a*d + a*f + b*d + b*f + d*f))) +
      (3 * (c^2 * f^2 * (a^2 + b^2 + d^2 + e^2)) - 2 * (c^2 * f^2 * (a*b + a*d + a*e + b*d + b*e + d*e))) +
      (3 * (d^2 * e^2 * (a^2 + b^2 + c^2 + f^2)) - 2 * (d^2 * e^2 * (a*b + a*c + a*f + b*c + b*f + c*f))) +
      (3 * (d^2 * f^2 * (a^2 + b^2 + c^2 + e^2)) - 2 * (d^2 * f^2 * (a*b + a*c + a*e + b*c + b*e + c*e))) +
      (3 * (e^2 * f^2 * (a^2 + b^2 + c^2 + d^2)) - 2 * (e^2 * f^2 * (a*b + a*c + a*d + b*c + b*d + c*d))) := by
      linarith [grp_222_2211 a b c d e f, grp_222_2211 a c b d e f, grp_222_2211 a d b c e f, grp_222_2211 a e b c d f, grp_222_2211 a f b c d e, grp_222_2211 b c a d e f, grp_222_2211 b d a c e f, grp_222_2211 b e a c d f, grp_222_2211 b f a c d e, grp_222_2211 c d a b e f, grp_222_2211 c e a b d f, grp_222_2211 c f a b d e, grp_222_2211 d e a b c f, grp_222_2211 d f a b c e, grp_222_2211 e f a b c d]
    have hid : 9 * s222 a b c d e f - 2 * s2211 a b c d e f =
      (3 * (a^2 * b^2 * (c^2 + d^2 + e^2 + f^2)) - 2 * (a^2 * b^2 * (c*d + c*e + c*f + d*e + d*f + e*f))) +
      (3 * (a^2 * c^2 * (b^2 + d^2 + e^2 + f^2)) - 2 * (a^2 * c^2 * (b*d + b*e + b*f + d*e + d*f + e*f))) +
      (3 * (a^2 * d^2 * (b^2 + c^2 + e^2 + f^2)) - 2 * (a^2 * d^2 * (b*c + b*e + b*f + c*e + c*f + e*f))) +
      (3 * (a^2 * e^2 * (b^2 + c^2 + d^2 + f^2)) - 2 * (a^2 * e^2 * (b*c + b*d + b*f + c*d + c*f + d*f))) +
      (3 * (a^2 * f^2 * (b^2 + c^2 + d^2 + e^2)) - 2 * (a^2 * f^2 * (b*c + b*d + b*e + c*d + c*e + d*e))) +
      (3 * (b^2 * c^2 * (a^2 + d^2 + e^2 + f^2)) - 2 * (b^2 * c^2 * (a*d + a*e + a*f + d*e + d*f + e*f))) +
      (3 * (b^2 * d^2 * (a^2 + c^2 + e^2 + f^2)) - 2 * (b^2 * d^2 * (a*c + a*e + a*f + c*e + c*f + e*f))) +
      (3 * (b^2 * e^2 * (a^2 + c^2 + d^2 + f^2)) - 2 * (b^2 * e^2 * (a*c + a*d + a*f + c*d + c*f + d*f))) +
      (3 * (b^2 * f^2 * (a^2 + c^2 + d^2 + e^2)) - 2 * (b^2 * f^2 * (a*c + a*d + a*e + c*d + c*e + d*e))) +
      (3 * (c^2 * d^2 * (a^2 + b^2 + e^2 + f^2)) - 2 * (c^2 * d^2 * (a*b + a*e + a*f + b*e + b*f + e*f))) +
      (3 * (c^2 * e^2 * (a^2 + b^2 + d^2 + f^2)) - 2 * (c^2 * e^2 * (a*b + a*d + a*f + b*d + b*f + d*f))) +
      (3 * (c^2 * f^2 * (a^2 + b^2 + d^2 + e^2)) - 2 * (c^2 * f^2 * (a*b + a*d + a*e + b*d + b*e + d*e))) +
      (3 * (d^2 * e^2 * (a^2 + b^2 + c^2 + f^2)) - 2 * (d^2 * e^2 * (a*b + a*c + a*f + b*c + b*f + c*f))) +
      (3 * (d^2 * f^2 * (a^2 + b^2 + c^2 + e^2)) - 2 * (d^2 * f^2 * (a*b + a*c + a*e + b*c + b*e + c*e))) +
      (3 * (e^2 * f^2 * (a^2 + b^2 + c^2 + d^2)) - 2 * (e^2 * f^2 * (a*b + a*c + a*d + b*c + b*d + c*d))) := by
      dsimp only [s51, s42, s33, s411, s321, s222, s3111, s2211, s21111]; ring
    linarith
  have h7 : 0 ≤ 3 * s3111 a b c d e f - 2 * s2211 a b c d e f := by
    have h0 : 0 ≤
      ((a^3 * b + a * b^3) * (c*d + c*e + c*f + d*e + d*f + e*f) - 2 * (a^2 * b^2 * (c*d + c*e + c*f + d*e + d*f + e*f))) +
      ((a^3 * c + a * c^3) * (b*d + b*e + b*f + d*e + d*f + e*f) - 2 * (a^2 * c^2 * (b*d + b*e + b*f + d*e + d*f + e*f))) +
      ((a^3 * d + a * d^3) * (b*c + b*e + b*f + c*e + c*f + e*f) - 2 * (a^2 * d^2 * (b*c + b*e + b*f + c*e + c*f + e*f))) +
      ((a^3 * e + a * e^3) * (b*c + b*d + b*f + c*d + c*f + d*f) - 2 * (a^2 * e^2 * (b*c + b*d + b*f + c*d + c*f + d*f))) +
      ((a^3 * f + a * f^3) * (b*c + b*d + b*e + c*d + c*e + d*e) - 2 * (a^2 * f^2 * (b*c + b*d + b*e + c*d + c*e + d*e))) +
      ((b^3 * c + b * c^3) * (a*d + a*e + a*f + d*e + d*f + e*f) - 2 * (b^2 * c^2 * (a*d + a*e + a*f + d*e + d*f + e*f))) +
      ((b^3 * d + b * d^3) * (a*c + a*e + a*f + c*e + c*f + e*f) - 2 * (b^2 * d^2 * (a*c + a*e + a*f + c*e + c*f + e*f))) +
      ((b^3 * e + b * e^3) * (a*c + a*d + a*f + c*d + c*f + d*f) - 2 * (b^2 * e^2 * (a*c + a*d + a*f + c*d + c*f + d*f))) +
      ((b^3 * f + b * f^3) * (a*c + a*d + a*e + c*d + c*e + d*e) - 2 * (b^2 * f^2 * (a*c + a*d + a*e + c*d + c*e + d*e))) +
      ((c^3 * d + c * d^3) * (a*b + a*e + a*f + b*e + b*f + e*f) - 2 * (c^2 * d^2 * (a*b + a*e + a*f + b*e + b*f + e*f))) +
      ((c^3 * e + c * e^3) * (a*b + a*d + a*f + b*d + b*f + d*f) - 2 * (c^2 * e^2 * (a*b + a*d + a*f + b*d + b*f + d*f))) +
      ((c^3 * f + c * f^3) * (a*b + a*d + a*e + b*d + b*e + d*e) - 2 * (c^2 * f^2 * (a*b + a*d + a*e + b*d + b*e + d*e))) +
      ((d^3 * e + d * e^3) * (a*b + a*c + a*f + b*c + b*f + c*f) - 2 * (d^2 * e^2 * (a*b + a*c + a*f + b*c + b*f + c*f))) +
      ((d^3 * f + d * f^3) * (a*b + a*c + a*e + b*c + b*e + c*e) - 2 * (d^2 * f^2 * (a*b + a*c + a*e + b*c + b*e + c*e))) +
      ((e^3 * f + e * f^3) * (a*b + a*c + a*d + b*c + b*d + c*d) - 2 * (e^2 * f^2 * (a*b + a*c + a*d + b*c + b*d + c*d))) := by
      linarith [grp_3111_2211 a b c d e f ha hb hc hd he hf, grp_3111_2211 a c b d e f ha hc hb hd he hf, grp_3111_2211 a d b c e f ha hd hb hc he hf, grp_3111_2211 a e b c d f ha he hb hc hd hf, grp_3111_2211 a f b c d e ha hf hb hc hd he, grp_3111_2211 b c a d e f hb hc ha hd he hf, grp_3111_2211 b d a c e f hb hd ha hc he hf, grp_3111_2211 b e a c d f hb he ha hc hd hf, grp_3111_2211 b f a c d e hb hf ha hc hd he, grp_3111_2211 c d a b e f hc hd ha hb he hf, grp_3111_2211 c e a b d f hc he ha hb hd hf, grp_3111_2211 c f a b d e hc hf ha hb hd he, grp_3111_2211 d e a b c f hd he ha hb hc hf, grp_3111_2211 d f a b c e hd hf ha hb hc he, grp_3111_2211 e f a b c d he hf ha hb hc hd]
    have hid : 3 * s3111 a b c d e f - 2 * s2211 a b c d e f =
      ((a^3 * b + a * b^3) * (c*d + c*e + c*f + d*e + d*f + e*f) - 2 * (a^2 * b^2 * (c*d + c*e + c*f + d*e + d*f + e*f))) +
      ((a^3 * c + a * c^3) * (b*d + b*e + b*f + d*e + d*f + e*f) - 2 * (a^2 * c^2 * (b*d + b*e + b*f + d*e + d*f + e*f))) +
      ((a^3 * d + a * d^3) * (b*c + b*e + b*f + c*e + c*f + e*f) - 2 * (a^2 * d^2 * (b*c + b*e + b*f + c*e + c*f + e*f))) +
      ((a^3 * e + a * e^3) * (b*c + b*d + b*f + c*d + c*f + d*f) - 2 * (a^2 * e^2 * (b*c + b*d + b*f + c*d + c*f + d*f))) +
      ((a^3 * f + a * f^3) * (b*c + b*d + b*e + c*d + c*e + d*e) - 2 * (a^2 * f^2 * (b*c + b*d + b*e + c*d + c*e + d*e))) +
      ((b^3 * c + b * c^3) * (a*d + a*e + a*f + d*e + d*f + e*f) - 2 * (b^2 * c^2 * (a*d + a*e + a*f + d*e + d*f + e*f))) +
      ((b^3 * d + b * d^3) * (a*c + a*e + a*f + c*e + c*f + e*f) - 2 * (b^2 * d^2 * (a*c + a*e + a*f + c*e + c*f + e*f))) +
      ((b^3 * e + b * e^3) * (a*c + a*d + a*f + c*d + c*f + d*f) - 2 * (b^2 * e^2 * (a*c + a*d + a*f + c*d + c*f + d*f))) +
      ((b^3 * f + b * f^3) * (a*c + a*d + a*e + c*d + c*e + d*e) - 2 * (b^2 * f^2 * (a*c + a*d + a*e + c*d + c*e + d*e))) +
      ((c^3 * d + c * d^3) * (a*b + a*e + a*f + b*e + b*f + e*f) - 2 * (c^2 * d^2 * (a*b + a*e + a*f + b*e + b*f + e*f))) +
      ((c^3 * e + c * e^3) * (a*b + a*d + a*f + b*d + b*f + d*f) - 2 * (c^2 * e^2 * (a*b + a*d + a*f + b*d + b*f + d*f))) +
      ((c^3 * f + c * f^3) * (a*b + a*d + a*e + b*d + b*e + d*e) - 2 * (c^2 * f^2 * (a*b + a*d + a*e + b*d + b*e + d*e))) +
      ((d^3 * e + d * e^3) * (a*b + a*c + a*f + b*c + b*f + c*f) - 2 * (d^2 * e^2 * (a*b + a*c + a*f + b*c + b*f + c*f))) +
      ((d^3 * f + d * f^3) * (a*b + a*c + a*e + b*c + b*e + c*e) - 2 * (d^2 * f^2 * (a*b + a*c + a*e + b*c + b*e + c*e))) +
      ((e^3 * f + e * f^3) * (a*b + a*c + a*d + b*c + b*d + c*d) - 2 * (e^2 * f^2 * (a*b + a*c + a*d + b*c + b*d + c*d))) := by
      dsimp only [s51, s42, s33, s411, s321, s222, s3111, s2211, s21111]; ring
    linarith
  have h8 : 0 ≤ s2211 a b c d e f - 3 * s21111 a b c d e f := by
    have h0 : 0 ≤
      (a^2 * (b^2*(c*d+c*e+c*f+d*e+d*f+e*f) + c^2*(b*d+b*e+b*f+d*e+d*f+e*f) + d^2*(b*c+b*e+b*f+c*e+c*f+e*f) + e^2*(b*c+b*d+b*f+c*d+c*f+d*f) + f^2*(b*c+b*d+b*e+c*d+c*e+d*e)) - 6 * (a^2 * (b*c*d*e + b*c*d*f + b*c*e*f + b*d*e*f + c*d*e*f))) +
      (b^2 * (a^2*(c*d+c*e+c*f+d*e+d*f+e*f) + c^2*(a*d+a*e+a*f+d*e+d*f+e*f) + d^2*(a*c+a*e+a*f+c*e+c*f+e*f) + e^2*(a*c+a*d+a*f+c*d+c*f+d*f) + f^2*(a*c+a*d+a*e+c*d+c*e+d*e)) - 6 * (b^2 * (a*c*d*e + a*c*d*f + a*c*e*f + a*d*e*f + c*d*e*f))) +
      (c^2 * (a^2*(b*d+b*e+b*f+d*e+d*f+e*f) + b^2*(a*d+a*e+a*f+d*e+d*f+e*f) + d^2*(a*b+a*e+a*f+b*e+b*f+e*f) + e^2*(a*b+a*d+a*f+b*d+b*f+d*f) + f^2*(a*b+a*d+a*e+b*d+b*e+d*e)) - 6 * (c^2 * (a*b*d*e + a*b*d*f + a*b*e*f + a*d*e*f + b*d*e*f))) +
      (d^2 * (a^2*(b*c+b*e+b*f+c*e+c*f+e*f) + b^2*(a*c+a*e+a*f+c*e+c*f+e*f) + c^2*(a*b+a*e+a*f+b*e+b*f+e*f) + e^2*(a*b+a*c+a*f+b*c+b*f+c*f) + f^2*(a*b+a*c+a*e+b*c+b*e+c*e)) - 6 * (d^2 * (a*b*c*e + a*b*c*f + a*b*e*f + a*c*e*f + b*c*e*f))) +
      (e^2 * (a^2*(b*c+b*d+b*f+c*d+c*f+d*f) + b^2*(a*c+a*d+a*f+c*d+c*f+d*f) + c^2*(a*b+a*d+a*f+b*d+b*f+d*f) + d^2*(a*b+a*c+a*f+b*c+b*f+c*f) + f^2*(a*b+a*c+a*d+b*c+b*d+c*d)) - 6 * (e^2 * (a*b*c*d + a*b*c*f + a*b*d*f + a*c*d*f + b*c*d*f))) +
      (f^2 * (a^2*(b*c+b*d+b*e+c*d+c*e+d*e) + b^2*(a*c+a*d+a*e+c*d+c*e+d*e) + c^2*(a*b+a*d+a*e+b*d+b*e+d*e) + d^2*(a*b+a*c+a*e+b*c+b*e+c*e) + e^2*(a*b+a*c+a*d+b*c+b*d+c*d)) - 6 * (f^2 * (a*b*c*d + a*b*c*e + a*b*d*e + a*c*d*e + b*c*d*e))) := by
      linarith [grp_2211_21111 a b c d e f hb hc hd he hf, grp_2211_21111 b a c d e f ha hc hd he hf, grp_2211_21111 c a b d e f ha hb hd he hf, grp_2211_21111 d a b c e f ha hb hc he hf, grp_2211_21111 e a b c d f ha hb hc hd hf, grp_2211_21111 f a b c d e ha hb hc hd he]
    have hid : 2 * (s2211 a b c d e f - 3 * s21111 a b c d e f) =
      (a^2 * (b^2*(c*d+c*e+c*f+d*e+d*f+e*f) + c^2*(b*d+b*e+b*f+d*e+d*f+e*f) + d^2*(b*c+b*e+b*f+c*e+c*f+e*f) + e^2*(b*c+b*d+b*f+c*d+c*f+d*f) + f^2*(b*c+b*d+b*e+c*d+c*e+d*e)) - 6 * (a^2 * (b*c*d*e + b*c*d*f + b*c*e*f + b*d*e*f + c*d*e*f))) +
      (b^2 * (a^2*(c*d+c*e+c*f+d*e+d*f+e*f) + c^2*(a*d+a*e+a*f+d*e+d*f+e*f) + d^2*(a*c+a*e+a*f+c*e+c*f+e*f) + e^2*(a*c+a*d+a*f+c*d+c*f+d*f) + f^2*(a*c+a*d+a*e+c*d+c*e+d*e)) - 6 * (b^2 * (a*c*d*e + a*c*d*f + a*c*e*f + a*d*e*f + c*d*e*f))) +
      (c^2 * (a^2*(b*d+b*e+b*f+d*e+d*f+e*f) + b^2*(a*d+a*e+a*f+d*e+d*f+e*f) + d^2*(a*b+a*e+a*f+b*e+b*f+e*f) + e^2*(a*b+a*d+a*f+b*d+b*f+d*f) + f^2*(a*b+a*d+a*e+b*d+b*e+d*e)) - 6 * (c^2 * (a*b*d*e + a*b*d*f + a*b*e*f + a*d*e*f + b*d*e*f))) +
      (d^2 * (a^2*(b*c+b*e+b*f+c*e+c*f+e*f) + b^2*(a*c+a*e+a*f+c*e+c*f+e*f) + c^2*(a*b+a*e+a*f+b*e+b*f+e*f) + e^2*(a*b+a*c+a*f+b*c+b*f+c*f) + f^2*(a*b+a*c+a*e+b*c+b*e+c*e)) - 6 * (d^2 * (a*b*c*e + a*b*c*f + a*b*e*f + a*c*e*f + b*c*e*f))) +
      (e^2 * (a^2*(b*c+b*d+b*f+c*d+c*f+d*f) + b^2*(a*c+a*d+a*f+c*d+c*f+d*f) + c^2*(a*b+a*d+a*f+b*d+b*f+d*f) + d^2*(a*b+a*c+a*f+b*c+b*f+c*f) + f^2*(a*b+a*c+a*d+b*c+b*d+c*d)) - 6 * (e^2 * (a*b*c*d + a*b*c*f + a*b*d*f + a*c*d*f + b*c*d*f))) +
      (f^2 * (a^2*(b*c+b*d+b*e+c*d+c*e+d*e) + b^2*(a*c+a*d+a*e+c*d+c*e+d*e) + c^2*(a*b+a*d+a*e+b*d+b*e+d*e) + d^2*(a*b+a*c+a*e+b*c+b*e+c*e) + e^2*(a*b+a*c+a*d+b*c+b*d+c*d)) - 6 * (f^2 * (a*b*c*d + a*b*c*e + a*b*d*e + a*c*d*e + b*c*d*e))) := by
      dsimp only [s51, s42, s33, s411, s321, s222, s3111, s2211, s21111]; ring
    linarith
  have h9 : 0 ≤ s21111 a b c d e f - 30 * (a * b * c * d * e * f) := by
    have h0 : 0 ≤
      (a^2*c*d*e*f + b^2*c*d*e*f - 2*(a*b*c*d*e*f)) +
      (a^2*b*d*e*f + c^2*b*d*e*f - 2*(a*c*b*d*e*f)) +
      (a^2*b*c*e*f + d^2*b*c*e*f - 2*(a*d*b*c*e*f)) +
      (a^2*b*c*d*f + e^2*b*c*d*f - 2*(a*e*b*c*d*f)) +
      (a^2*b*c*d*e + f^2*b*c*d*e - 2*(a*f*b*c*d*e)) +
      (b^2*a*d*e*f + c^2*a*d*e*f - 2*(b*c*a*d*e*f)) +
      (b^2*a*c*e*f + d^2*a*c*e*f - 2*(b*d*a*c*e*f)) +
      (b^2*a*c*d*f + e^2*a*c*d*f - 2*(b*e*a*c*d*f)) +
      (b^2*a*c*d*e + f^2*a*c*d*e - 2*(b*f*a*c*d*e)) +
      (c^2*a*b*e*f + d^2*a*b*e*f - 2*(c*d*a*b*e*f)) +
      (c^2*a*b*d*f + e^2*a*b*d*f - 2*(c*e*a*b*d*f)) +
      (c^2*a*b*d*e + f^2*a*b*d*e - 2*(c*f*a*b*d*e)) +
      (d^2*a*b*c*f + e^2*a*b*c*f - 2*(d*e*a*b*c*f)) +
      (d^2*a*b*c*e + f^2*a*b*c*e - 2*(d*f*a*b*c*e)) +
      (e^2*a*b*c*d + f^2*a*b*c*d - 2*(e*f*a*b*c*d)) := by
      linarith [sq_21111_111111 a b c d e f hc hd he hf, sq_21111_111111 a c b d e f hb hd he hf, sq_21111_111111 a d b c e f hb hc he hf, sq_21111_111111 a e b c d f hb hc hd hf, sq_21111_111111 a f b c d e hb hc hd he, sq_21111_111111 b c a d e f ha hd he hf, sq_21111_111111 b d a c e f ha hc he hf, sq_21111_111111 b e a c d f ha hc hd hf, sq_21111_111111 b f a c d e ha hc hd he, sq_21111_111111 c d a b e f ha hb he hf, sq_21111_111111 c e a b d f ha hb hd hf, sq_21111_111111 c f a b d e ha hb hd he, sq_21111_111111 d e a b c f ha hb hc hf, sq_21111_111111 d f a b c e ha hb hc he, sq_21111_111111 e f a b c d ha hb hc hd]
    have hid : s21111 a b c d e f - 30 * (a * b * c * d * e * f) =
      (a^2*c*d*e*f + b^2*c*d*e*f - 2*(a*b*c*d*e*f)) +
      (a^2*b*d*e*f + c^2*b*d*e*f - 2*(a*c*b*d*e*f)) +
      (a^2*b*c*e*f + d^2*b*c*e*f - 2*(a*d*b*c*e*f)) +
      (a^2*b*c*d*f + e^2*b*c*d*f - 2*(a*e*b*c*d*f)) +
      (a^2*b*c*d*e + f^2*b*c*d*e - 2*(a*f*b*c*d*e)) +
      (b^2*a*d*e*f + c^2*a*d*e*f - 2*(b*c*a*d*e*f)) +
      (b^2*a*c*e*f + d^2*a*c*e*f - 2*(b*d*a*c*e*f)) +
      (b^2*a*c*d*f + e^2*a*c*d*f - 2*(b*e*a*c*d*f)) +
      (b^2*a*c*d*e + f^2*a*c*d*e - 2*(b*f*a*c*d*e)) +
      (c^2*a*b*e*f + d^2*a*b*e*f - 2*(c*d*a*b*e*f)) +
      (c^2*a*b*d*f + e^2*a*b*d*f - 2*(c*e*a*b*d*f)) +
      (c^2*a*b*d*e + f^2*a*b*d*e - 2*(c*f*a*b*d*e)) +
      (d^2*a*b*c*f + e^2*a*b*c*f - 2*(d*e*a*b*c*f)) +
      (d^2*a*b*c*e + f^2*a*b*c*e - 2*(d*f*a*b*c*e)) +
      (e^2*a*b*c*d + f^2*a*b*c*d - 2*(e*f*a*b*c*d)) := by
      dsimp only [s51, s42, s33, s411, s321, s222, s3111, s2211, s21111]; ring
    linarith
  unfold sixVarRHS
  linarith

/-- **Main 6-Simplex Inequality (`ℚ` version)**:
For all non-negative `w₀, ..., w₆ ∈ ℚ`, `16806 * e₆(w) + ∑ i, wᵢ⁶ ≤ (∑ i, wᵢ)⁶`. -/
theorem simplex_ineq_rat (w : Fin 7 → ℚ) (hw : ∀ i, 0 ≤ w i) :
    16806 * e6Fun w + ∑ i : Fin 7, w i ^ 6 ≤ (∑ i : Fin 7, w i) ^ 6 := by
  have hsum :
      160860 * e6Fun w ≤
        sixVarRHS (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) +
        sixVarRHS (w 0) (w 1) (w 2) (w 3) (w 4) (w 6) +
        sixVarRHS (w 0) (w 1) (w 2) (w 3) (w 5) (w 6) +
        sixVarRHS (w 0) (w 1) (w 2) (w 4) (w 5) (w 6) +
        sixVarRHS (w 0) (w 1) (w 3) (w 4) (w 5) (w 6) +
        sixVarRHS (w 0) (w 2) (w 3) (w 4) (w 5) (w 6) +
        sixVarRHS (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) := by
    unfold e6Fun
    linarith [
      six_var_muirhead (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (hw 0) (hw 1) (hw 2) (hw 3) (hw 4) (hw 5),
      six_var_muirhead (w 0) (w 1) (w 2) (w 3) (w 4) (w 6) (hw 0) (hw 1) (hw 2) (hw 3) (hw 4) (hw 6),
      six_var_muirhead (w 0) (w 1) (w 2) (w 3) (w 5) (w 6) (hw 0) (hw 1) (hw 2) (hw 3) (hw 5) (hw 6),
      six_var_muirhead (w 0) (w 1) (w 2) (w 4) (w 5) (w 6) (hw 0) (hw 1) (hw 2) (hw 4) (hw 5) (hw 6),
      six_var_muirhead (w 0) (w 1) (w 3) (w 4) (w 5) (w 6) (hw 0) (hw 1) (hw 3) (hw 4) (hw 5) (hw 6),
      six_var_muirhead (w 0) (w 2) (w 3) (w 4) (w 5) (w 6) (hw 0) (hw 2) (hw 3) (hw 4) (hw 5) (hw 6),
      six_var_muirhead (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (hw 1) (hw 2) (hw 3) (hw 4) (hw 5) (hw 6)]
  have hid :
      10 * ((∑ i : Fin 7, w i) ^ 6 - (∑ i : Fin 7, w i ^ 6) - 720 * e6Fun w) =
        sixVarRHS (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) +
        sixVarRHS (w 0) (w 1) (w 2) (w 3) (w 4) (w 6) +
        sixVarRHS (w 0) (w 1) (w 2) (w 3) (w 5) (w 6) +
        sixVarRHS (w 0) (w 1) (w 2) (w 4) (w 5) (w 6) +
        sixVarRHS (w 0) (w 1) (w 3) (w 4) (w 5) (w 6) +
        sixVarRHS (w 0) (w 2) (w 3) (w 4) (w 5) (w 6) +
        sixVarRHS (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) := by
    simp only [Fin.sum_univ_seven, e6Fun, sixVarRHS, s51, s42, s33, s411, s321, s222, s3111, s2211, s21111]
    ring
  linarith

/-- **Main 6-Simplex Inequality (`ℕ` version)**:
For all `a : Fin 7 → ℕ`, `16806 * e₆(a) + ∑ aᵢ⁶ ≤ (∑ aᵢ)⁶`. -/
theorem simplex_ineq_nat (a : Fin 7 → ℕ) :
    16806 * e6Fun a + ∑ i : Fin 7, a i ^ 6 ≤ (∑ i : Fin 7, a i) ^ 6 := by
  have hq := simplex_ineq_rat (fun i => (a i : ℚ)) (fun i => Nat.cast_nonneg _)
  have hcast :
      ((16806 * e6Fun a + ∑ i : Fin 7, a i ^ 6 : ℕ) : ℚ) ≤ (((∑ i : Fin 7, a i) ^ 6 : ℕ) : ℚ) := by
    push_cast [e6Fun] at hq ⊢
    exact hq
  exact_mod_cast hcast

end Paley7T6Inducibility
