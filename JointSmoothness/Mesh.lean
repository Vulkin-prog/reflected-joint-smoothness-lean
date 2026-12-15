module

public import JointSmoothness.BasisData

/-! # Grid integrals of a Lipschitz weight -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}
variable {K : NNReal} {f : ℝ → ℝ} {D : ℝ}

theorem grid_mem (hn : 0<N) (hi : n≤N) : (n:ℝ)/N ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity)⟩

theorem grid_gap (i N : ℕ) : ((↑(i+1:ℕ):ℝ)/N)-i/(N:ℝ) = 1/N := by
  push_cast; ring

theorem grid_integrable (hn : 0<N) (hf : LipschitzOnWith K f (Set.Icc 0 1)) (i : ℕ) (hi : i<N) :
    IntervalIntegrable f MeasureTheory.volume (i/(N:ℝ)) ((↑(i+1:ℕ):ℝ)/N) := by
  apply ContinuousOn.intervalIntegrable
  apply hf.continuousOn.mono
  rw [Set.uIcc_of_le (sub_nonneg.mp ((grid_gap i N).symm ▸ (by positivity : (0:ℝ)≤1/N)))]
  exact Set.Icc_subset_Icc (grid_mem hn hi.le).1 (grid_mem hn hi).2

theorem grid_cell (hn : 0<N) (hf : LipschitzOnWith K f (Set.Icc 0 1)) (i : ℕ) (hi : i<N) :
    |(∫ t in i/(N:ℝ)..(↑(i+1:ℕ):ℝ)/N, f t) - f (i/N)/N| ≤ ((K:ℝ)/N)/N := by
  let a := (i:ℝ)/N
  let b := (↑(i+1:ℕ):ℝ)/N
  have ha : b-a=1/(N:ℝ) := grid_gap i N
  have hl : a≤b := sub_nonneg.mp (ha.symm ▸ (by positivity : (0:ℝ)≤1/N))
  have hb (x : ℝ) (hx : x ∈ Set.uIoc a b) : ‖f x-f a‖ ≤ (K:ℝ)/N := by
    rw [Set.uIoc_of_le hl] at hx
    have hm : x ∈ Set.Icc (0:ℝ) 1 :=
      ⟨(grid_mem hn hi.le).1.trans hx.1.le,hx.2.trans (grid_mem hn hi).2⟩
    rw [← dist_eq_norm]
    apply (hf.dist_le_mul x hm a (grid_mem hn hi.le)).trans
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) K.coe_nonneg)
    rw [ha,← mul_div_assoc,mul_one]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [intervalIntegral.integral_sub (grid_integrable hn hf i hi) intervalIntegrable_const,
    intervalIntegral.integral_const,Real.norm_eq_abs,smul_eq_mul,ha,
    abs_of_nonneg (by positivity : (0:ℝ)≤1/N), ←mul_div_assoc,mul_one,
    div_mul_eq_mul_div,one_mul] at h
  exact h

theorem grid_integral (hn : 0<N) (hf : LipschitzOnWith K f (Set.Icc 0 1)) :
    |(∫ t in (0:ℝ)..1, f t) - (∑ i∈range N, f (i/N))/N| ≤ (K:ℝ)/N := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (a:=fun i => i/(N:ℝ))
    (grid_integrable hn hf)
  rw [Nat.cast_zero,zero_div,div_self (by positivity : (N:ℝ)≠0)] at h
  rw [←h,Finset.sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun i hi => grid_cell hn hf i (mem_range.mp hi))).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact (mul_div_cancel₀ _ (by positivity : (N:ℝ)≠0)).le

end
end JointSmoothness
end
