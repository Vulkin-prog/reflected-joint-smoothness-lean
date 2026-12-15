module

public import JointSmoothness.Entropy

/-! # Full-palette optimum and effective damping -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
@[expose] public section

variable {s m k : ℕ} {H D θ : ℝ}

theorem lower_log {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    x-y ≤ x*log (x/y) := by
  have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos hx hy)) hx.le
  rwa [inv_div,mul_sub,mul_one,mul_div_cancel₀ _ hx.ne'] at h

theorem upper_log {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    x*log (x/y) ≤ x-y+(x-y)^2/y := by
  apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hy)) hx.le).trans
  exact le_of_eq (by field_simp; ring)

/-- The optimum in Proposition 3.5 follows from the entropy inequality. -/
theorem optimum (hD : 0<D) {z : ℝ} (hz : z<1) : 1-D ≤ rate D 1 z := by
  simp only [rate,log_one,mul_zero,sub_zero]
  linarith [lower_log (sub_pos.mpr hz) hD]

theorem optimum_at (hD : 0<D) : rate D 1 (1-D)=1-D := by
  simp [rate,div_self hD.ne']

theorem full_exponent : 2*(9/100+7/100)*rate (1/256) 1 (255/256)=51/160 := by
  rw [show (255/256:ℝ)=1-1/256 by norm_num,optimum_at (by norm_num)]
  norm_num

/-- A quadratic stability bound with an explicit linear term. This
controls arbitrary moving bands without a uniform Stirling estimate. -/
theorem stability {x z a : ℝ} (hx : 0<x) (hz : z<x) (ha : 0<a) (hD : 0<D) :
    rate D x z ≤ 1-a+(x-z)*log (a/D)+(x-z-a)^2/a := by
  have hl : log ((x-z)/D)=log ((x-z)/a)+log (a/D) := by
    rw [log_div (sub_pos.mpr hz).ne' hD.ne',log_div (sub_pos.mpr hz).ne' ha.ne',
      log_div ha.ne' hD.ne']
    ring
  unfold rate
  rw [hl]
  have hb := lower_log hx (show 0<(1:ℝ) by norm_num)
  rw [div_one] at hb
  linarith [upper_log (sub_pos.mpr hz) ha]

/-- Finite, quadratic excess at the stationary choice z=1-D.
The reciprocal cost in a square-root band is within a fixed factor. -/
theorem stationary (hH : 0<H) (hD : 0<D) (h : m<k) :
    log (expense H D m k) ≤ (1-D)*H+((k:ℝ)-m-D*H)^2/(D*H) := by
  have hp : 0<(k:ℝ)/H := div_pos (Nat.cast_pos.mpr (by omega)) hH
  have hm : (m:ℝ)/H<k/H := (div_lt_div_iff_of_pos_right hH).mpr (Nat.cast_lt.mpr h)
  have ht := stability hp hm hD hD
  rw [div_self hD.ne',log_one,mul_zero,add_zero] at ht
  exact (log_expense hH hD h).trans ((mul_le_mul_of_nonneg_left ht hH.le).trans
    (le_of_eq (by field_simp)))

end
end JointSmoothness
end
