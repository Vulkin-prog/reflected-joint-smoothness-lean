module

public import JointSmoothness.BasisData
public import JointSmoothness.Threshold

/-! # A finite cost on a band of ordinary counts -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {s m k : ℕ} {H D θ : ℝ}

theorem price_of_ratio {D : ℝ} (hd : 1/2≤D) :
    log ((1/2)/D) ≤ log (512/769)+2*|769/1024-D| := by
  have hp : 0<D := by linarith
  have h : log ((1/2)/D)=log (512/769)+log ((769/1024)/D) := by
    rw [←log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  rw [h]
  apply add_le_add le_rfl
  apply (log_le_sub_one_of_pos (by positivity)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  nlinarith [le_abs_self (769/1024-D),abs_nonneg (769/1024-D)]

theorem small_log : -1≤log (512/769) ∧ log (512/769)≤0 := by
  have h := cost_window
  unfold limitCost at h
  constructor <;> linarith

theorem thin_rate {x z v : ℝ} (hd : 1/2≤D) (hx : 0<x) (hz : z<x)
    (hr : |x-z-1/2|≤v) (hv : v≤1/2) :
    rate D x z ≤ 25/8*limitCost + 2*v + 2*|769/1024-D| := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hr
  have h₃ : (x-z-1/2)^2≤v/2 := by nlinarith
  have h₄ := mul_le_mul_of_nonneg_left (price_of_ratio hd) (sub_pos.mpr hz).le
  have h₅ : (x-z)*log (512/769) ≤ (1/2)*log (512/769)+v := by
    nlinarith [small_log.1,small_log.2]
  have h₆ : x-z≤1 := by linarith
  have h₇ := mul_le_mul_of_nonneg_right h₆ (abs_nonneg (769/1024-D))
  have ht := stability hx hz (show (0:ℝ)<1/2 by norm_num) (by linarith : 0<D)
  unfold limitCost
  linarith

theorem band_control (hb : band H m) :
    0<H ∧ m≤palette m ∧ 1/2≤thinD m ∧ H*|769/1024-thinD m|≤2 := by
  obtain ⟨hm,h₁,h₂⟩ := hb
  have hm' : (8:ℝ)≤m := by exact_mod_cast hm
  have hp : 0<(4*m-8:ℝ) := by linarith
  refine ⟨by linarith,by unfold palette;omega,?_⟩
  rw [thinD,palette,effective hm]
  constructor
  · rw [le_sub_comm,div_le_iff₀ hp]
    linarith
  rw [sub_sub_cancel,abs_of_pos (by positivity),←mul_div_assoc,div_le_iff₀ hp]
  linarith

/-- Exact logarithmic penalty for one block of one summand, including
the rounding of both the active and total palette sizes. -/
theorem thin_cost {v : ℝ} (hb : band H m) (hk : central H m k v) (hv : v≤1/2) :
    log (expense H (thinD m) m k) ≤ H*(25/8*limitCost+2*v)+4 := by
  obtain ⟨hH,_,hd,hD⟩ := band_control hb
  obtain ⟨h,hv'⟩ := hk
  have hp : 0<(k:ℝ)/H := div_pos (Nat.cast_pos.mpr (by omega)) hH
  have hm : (m:ℝ)/H<k/H := (div_lt_div_iff_of_pos_right hH).mpr (Nat.cast_lt.mpr h)
  have ht := thin_rate hd hp hm hv' hv
  apply (log_expense hH (by linarith : 0<thinD m) h).trans
  apply (mul_le_mul_of_nonneg_left ht hH.le).trans
  linarith

end
end JointSmoothness
end
