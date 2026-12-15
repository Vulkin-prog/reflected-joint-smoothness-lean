module

public import JointSmoothness.BasisData
public import JointSmoothness.GridCount

/-! # Cost of replacing a moving interval by one smooth minorant -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

open scoped ContDiff
variable {N K : ℕ} {a b c d δ ε C : ℝ} {f : ℝ → ℝ} {I : Set ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type}

theorem sample_gap {h : ℕ → V} {g : ℝ → ℝ} (hh : ∀ n∈Ioo 0 N, ‖h n‖≤C) (hfg : f≤g) :
    dist (sample N h g) (sample N h f) ≤ (discrete N g-discrete N f)*C := by
  rw [dist_eq_norm,sample,sample,←smul_sub,←sum_sub_distrib,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0≤1/(N:ℝ)),discrete,discrete,←sub_div,←sum_sub_distrib]
  have he : ∀ n∈Ioo 0 N, ‖g (n/(N:ℝ)) • h n - f (n/N) • h n‖ ≤
      (g (n/N)-f (n/N))*C := by
    intro n hn
    rw [←sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hfg _))]
    exact mul_le_mul_of_nonneg_left (hh n hn) (sub_nonneg.mpr (hfg _))
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ he) (by positivity))
  rw [←sum_mul]
  exact le_of_eq (by ring)

theorem sample_error {h : ℕ → V} {v : V} (hn : 0<N) (hi : between a b I)
    (hh : ∀ n∈Ioo 0 N, ‖h n‖≤C) (hv : ‖v‖≤C) (hf : f≤I.indicator 1)
    (h₁ : b-a-δ≤area f) (h₂ : area f≤b-a) (h₃ : area f-ε≤discrete N f)
    (h₄ : dist (sample N h f) (area f • v) ≤ ε) :
    dist (sample N h (I.indicator 1)) ((b-a) • v) ≤ ε+(2*δ+ε+1/(N:ℝ))*C := by
  have hc := (norm_nonneg _).trans hv
  have h₅ := (sample_gap hh hf).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub (discrete_upper hn hi) h₃) hc)
  have h₆ : dist (area f • v) ((b-a) • v) ≤ (b-a-area f)*C := by
    rw [dist_comm,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₂)]
    exact mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h₂)
  apply (dist_triangle4 _ (sample N h f) (area f • v) _).trans
  linarith [mul_le_mul_of_nonneg_right h₁ hc]

end
end JointSmoothness
end
