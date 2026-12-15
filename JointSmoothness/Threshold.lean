module

public import JointSmoothness.BasisData
public import JointSmoothness.Tangent

/-! # A smaller sufficient colour exponent from the admissible prime families -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {s m k : ℕ} {H D θ : ℝ}

theorem new_exponent :
    2*(9/100+7/100)*rate (1-(1-1/256)/4) 1 (1/2)=limitCost := by
  unfold rate limitCost
  rw [log_one,show (1-1/2:ℝ)/(1-(1-1/256)/4)=512/769 by norm_num]
  ring

/-- A rational enclosure obtained from the odd series for the logarithm. -/
theorem cost_window : 0.094917384 < limitCost ∧ limitCost < 0.094917385 := by
  have h₀ : 0 ≤ (257/1281:ℝ) := by norm_num
  have h₁ : (257/1281:ℝ)<1 := by norm_num
  have lo := sum_range_le_log_div h₀ h₁ 7
  have hi := log_div_le_sum_range_add h₀ h₁ 7
  have h : log ((1+257/1281)/(1-257/1281)) = -log (512/769) := by
    rw [←log_inv]
    congr 1
    norm_num
  rw [h] at lo hi
  norm_num [sum_range_succ] at lo hi
  unfold limitCost
  constructor <;> linarith

theorem mass_window (hm : 8≤m) {H : ℝ} (h₁ : 2*m-3 ≤ H) (h₂ : H≤2*m+1) :
    1/2 + 1/(4*m-8:ℝ) ≤ H/(4*m-8:ℝ) ∧ H/(4*m-8:ℝ) ≤ 1 := by
  have hp : 0<(4*m-8:ℝ) := by
    have : (8:ℝ)≤m := by exact_mod_cast hm
    linarith
  constructor
  · rw [le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith
  · rw [div_le_iff₀ hp]
    have : (8:ℝ)≤m := by exact_mod_cast hm
    linarith

theorem effective (hm : 8≤m) :
    damping (1/256) (4*m-8) m = 769/1024-(255/128)/(4*m-8:ℝ) := by
  have h₁ : (8:ℝ)≤m := by exact_mod_cast hm
  have h₂ : 0<(4*m-8:ℝ) := by linarith
  rw [damping,Nat.cast_sub (by omega : 8≤4*m)]
  push_cast
  apply mul_right_cancel₀ h₂.ne'
  rw [sub_mul,div_mul_cancel₀ _ h₂.ne',sub_mul (769/1024:ℝ),div_mul_cancel₀ _ h₂.ne']
  ring

end
end JointSmoothness
end
