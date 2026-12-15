module

public import JointSmoothness.Mesh
public import JointSmoothness.Prefix

/-! # From discrepancy to Lipschitz tests -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
@[expose] public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}
variable {K : NNReal} {f : ℝ → ℝ} {D : ℝ}

theorem sum_bound (g : ℕ → ℝ) (C : ℝ) (n : ℕ) (h : ∀ i<n, |g i| ≤ C) :
    |∑ i∈range n,g i| ≤ n*C := by
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun i hi => h i (mem_range.mp hi))).trans (by simp))

theorem weight_bound (hn : 0<N) (hf : LipschitzOnWith K f (Set.Icc 0 1)) (hi : n≤N) :
    |f (n/N)| ≤ |f 0|+K := by
  have h := hf.dist_le_mul _ (grid_mem hn hi) 0 (by simp)
  rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg (grid_mem hn hi).1] at h
  have hc := h.trans (mul_le_of_le_one_right K.coe_nonneg (grid_mem hn hi).2)
  rw [abs_le] at hc ⊢
  constructor <;> linarith [le_abs_self (f 0),neg_le_abs (f 0)]

theorem abel_weight (hn : 0<N) (hf : LipschitzOnWith K f (Set.Icc 0 1)) (g : ℕ → ℝ)
    (h : ∀ x≤N, |∑ i∈range x,g i| ≤ D) :
    |∑ i∈range N, f (i/N)*g i| ≤ (|f 0|+2*K)*D := by
  have hd := (abs_nonneg _).trans (h N le_rfl)
  have ha : |f ((↑(N-1:ℕ):ℝ)/N)*(∑ i∈range N,g i)| ≤ (|f 0|+K)*D := by
    rw [abs_mul]
    exact mul_le_mul (weight_bound hn hf (Nat.sub_le _ _)) (h N le_rfl) (abs_nonneg _)
      (by positivity)
  have hb (i : ℕ) (hi : i<N-1) :
      |(f ((↑(i+1:ℕ):ℝ)/N)-f (i/N))*(∑ j∈range (i+1),g j)| ≤ ((K:ℝ)/N)*D := by
    have hl := hf.dist_le_mul _ (grid_mem hn (show i+1≤N by omega)) _ (grid_mem hn (show i≤N by omega))
    rw [Real.dist_eq,Real.dist_eq,grid_gap,abs_of_nonneg (by positivity : (0:ℝ)≤1/N),
      ←mul_div_assoc,mul_one] at hl
    rw [abs_mul]
    exact mul_le_mul hl (h (i+1) (by omega)) (abs_nonneg _) (by positivity)
  have hu := sum_bound _ _ _ hb
  have ht := mul_le_mul_of_nonneg_right
    (show (↑(N-1:ℕ):ℝ) ≤ N by exact_mod_cast Nat.sub_le N 1)
    (by positivity : 0 ≤ (K:ℝ)/N*D)
  rw [←mul_assoc (N:ℝ),mul_div_cancel₀ _ (by positivity : (N:ℝ)≠0)] at ht
  have he := sum_range_by_parts (fun i => f (i/N)) g N
  simp only [smul_eq_mul] at he
  rw [he]
  apply (abs_sub _ _).trans
  linarith

end
end JointSmoothness
end
