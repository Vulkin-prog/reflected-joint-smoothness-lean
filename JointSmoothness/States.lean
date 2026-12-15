module

public import JointSmoothness.BasisData

/-! # Raw and centred tests on each sign and smoothness pair -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {ι : Type} {U : Finset ι} {x a y b : ι → Bool} {w : ι → ℝ} {r u E : ℝ}

theorem source_decomposition (i σ x a : Bool) (r : ℝ) :
    2*state i σ x a - chance i r = ∑ l,leftCoeff i σ l * source r x a l := by
  cases i <;> cases σ <;> cases x <;> cases a <;>
    norm_num [Fin.sum_univ_succ,state,source,chance,leftCoeff,signOf] <;> ring

theorem target_decomposition (j τ y b : Bool) :
    2*state j τ y b = ∑ l,rightCoeff j τ l * target y b l := by
  cases j <;> cases τ <;> cases y <;> cases b <;>
    norm_num [Fin.sum_univ_succ,state,target,rightCoeff,signOf]

theorem left_control (i σ : Bool) (l : Fin 3) : |leftCoeff i σ l| ≤ 1 := by
  unfold leftCoeff
  split_ifs <;> cases i <;> cases σ <;> norm_num [signOf]

theorem right_control (i σ : Bool) (l : Fin 4) : |rightCoeff i σ l| ≤ 1 := by
  unfold rightCoeff
  split_ifs <;> cases i <;> cases σ <;> norm_num [signOf]

theorem rows {d : ℕ} (F : ι → Fin d → ℝ) (c : Fin d → ℝ)
    (hc : ∀ l,|c l|≤1) (ht : ∀ l,|∑ n∈U,w n*F n l|≤E) :
    |∑ n∈U,w n*(∑ l,c l*F n l)|≤d*E := by
  have he : (∑ n∈U,w n*(∑ l,c l*F n l)) =
      ∑ l,c l*(∑ n∈U,w n*F n l) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun n _ => by ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _l : Fin d,E) _ (by simp)
  apply sum_le_sum
  intro l _
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hc l)).trans (ht l)

theorem one_site (i σ : Bool)
    (h : ∀ l, |∑ n∈U,w n*source r (x n) (a n) l|≤E) :
    |2*(∑ n∈U,w n*state i σ (x n) (a n)) - chance i r*(∑ n∈U,w n)| ≤ 3*E := by
  have he := rows (fun n => source r (x n) (a n)) _ (left_control i σ) h
  simp_rw [←source_decomposition] at he
  push_cast at he
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  convert he using 2
  exact sum_congr rfl fun n _ => by ring

theorem terminal_site (j τ : Bool)
    (h : ∀ l, |∑ n∈U,w n*target (y n) (b n) l|≤E) :
    |2*(∑ n∈U,w n*state j τ (y n) (b n))| ≤ 4*E := by
  have he := rows (fun n => target (y n) (b n)) _ (right_control j τ) h
  simp_rw [←target_decomposition] at he
  push_cast at he
  rw [mul_sum]
  convert he using 2
  exact sum_congr rfl fun n _ => by ring

end
end JointSmoothness
end
