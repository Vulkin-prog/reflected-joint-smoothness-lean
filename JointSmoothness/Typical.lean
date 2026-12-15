module

public import JointSmoothness.Tails

/-! # Explicit tolerances for both block tests in Lemma 3.3 -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
@[expose] public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}
variable {P D : Finset ℕ} {a b t C : ℝ}

theorem tail_rates :
    (0.0012009:ℝ) < 0.18*log (9/8)-0.02 ∧
    (0.00239:ℝ) < 0.07*(1/4-3/4*log (4/3)) := by
  have hl := sum_range_le_log_div (by norm_num : 0 ≤ (1/17:ℝ)) (by norm_num) 4
  have hu := log_div_le_sum_range_add (by norm_num : 0 ≤ (1/7:ℝ)) (by norm_num) 4
  rw [show (1+1/17:ℝ)/(1-1/17)=9/8 by norm_num] at hl
  rw [show (1+1/7:ℝ)/(1-1/7)=4/3 by norm_num] at hu
  norm_num [sum_range_succ] at hl hu
  constructor <;> linarith

theorem upper_count {L : ℝ} (hl : 0≤L) (hn : 0<N) (hp : ∀ p∈P,p.Prime)
    (ht : 0≤t) (ht' : t≤1) (hm : ∀ p∈P,t*log p≤1)
    (hv : reciprocalMass P ≤ 0.16*L+1) :
    frequency N P (fun k => 0.18*L<(k:ℝ)) ≤ exp (1/8-0.0012009*L)+
      exp (2*exp 1*reciprocalMass P-t*log N) := by
  apply le_trans (count_tail (b:=0.18*L*log (9/8)) hn hp ht ht' hm
    (by norm_num : (0:ℝ)<9/8) _ (fun _ hk =>
      mul_le_mul_of_nonneg_right hk.le (Real.log_nonneg (by norm_num))))
  apply add_le_add_left _ _
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right tail_rates.1.le hl]

theorem lower_count {L w : ℝ} (hl : 0≤L) (hw : 0.07≤w) (hn : 0<N)
    (hp : ∀ p∈P,p.Prime) (ht : 0≤t) (ht' : t≤1) (hm : ∀ p∈P,t*log p≤1)
    (hv : w*L-1≤reciprocalMass P) :
    frequency N P (fun k => (k:ℝ)<3/4*w*L) ≤ exp (1/4-0.00239*L)+
      exp (2*exp 1*reciprocalMass P-t*log N) := by
  apply le_trans (count_tail (b:=3/4*w*L*log (3/4)) hn hp ht ht' hm
    (by norm_num : (0:ℝ)<3/4) _ (fun _ hk =>
      mul_le_mul_of_nonpos_right hk.le (Real.log_nonpos (by norm_num) (by norm_num))))
  apply add_le_add_left _ _
  rw [exp_le_exp,show (3/4:ℝ)=(4/3:ℝ)⁻¹ by norm_num,log_inv]
  have h₀ : 0 ≤ 1/4-3/4*log (4/3) := by linarith [tail_rates.2]
  have he := tail_rates.2.le.trans (mul_le_mul_of_nonneg_right hw h₀)
  linarith [mul_le_mul_of_nonneg_right he hl]

end
end JointSmoothness
end
