module

public import JointSmoothness.BasisData
public import JointSmoothness.Cube
public import JointSmoothness.Threshold

/-! # Both occupancy tails without sieve truncation -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}
variable {P D : Finset ℕ} {a b t C : ℝ}

theorem bernoulli_nonneg (hp : ∀ p∈P,p.Prime) (D : Finset ℕ) :
    0≤bernoulli P D := by
  apply mul_nonneg (prod_nonneg fun _ _ => by positivity)
  apply prod_nonneg
  intro p h
  have ht : (1:ℝ) ≤ p := by exact_mod_cast (hp p (mem_sdiff.mp h).1).one_le
  exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one ht |>.trans (by norm_num))

theorem generating (P : Finset ℕ) (a : ℝ) :
    ∑ D∈P.powerset,bernoulli P D * a^#D = ∏ p∈P,(1+(a-1)/(p:ℝ)) := by
  have he (p : ℕ) : (1+(a-1)/(p:ℝ)) = (1/(p:ℝ))*a + (1-1/(p:ℝ)) := by ring
  simp_rw [he]
  rw [prod_add]
  apply sum_congr rfl
  intro D _
  rw [prod_mul_distrib,prod_const,bernoulli];ring

theorem generating_bound (hp : ∀ p∈P,p.Prime) (ha : 0<a) :
    ∑ D∈P.powerset,bernoulli P D * a^#D ≤ exp ((a-1)*reciprocalMass P) := by
  rw [generating,reciprocalMass,mul_sum,exp_sum]
  apply Finset.prod_le_prod₀
  · intro p h
    have ht : (1:ℝ)≤p := by exact_mod_cast (hp p h).one_le
    have hl : (0:ℝ)<p := by linarith
    field_simp; linarith
  intro p _
  rw [←mul_div_assoc,mul_one,add_comm]
  exact add_one_le_exp _

/-- Exponential tail estimate in either direction, based on the entire divisor cube. -/
theorem count_tail (hn : 0<N) (hp : ∀ p∈P,p.Prime) (ht : 0≤t) (ht' : t≤1)
    (hm : ∀ p∈P,t*log p≤1) (ha : 0<a) (E : ℕ → Prop)
    (he : ∀ k : ℕ,E k → b≤k*log a) :
    frequency N P E ≤ exp ((a-1)*reciprocalMass P-b) +
      exp (2*exp 1*reciprocalMass P-t*log N) := by
  let F (D : Finset ℕ) := if E #D then (1:ℝ) else 0
  have hf : ∀ D⊆P,|F D|≤1 := by intro D _; unfold F;split <;> norm_num
  have h := (abs_le.mp (cube_mass hn hp ht ht' hm F hf)).2
  have hf' : (∑ n∈Ioc 0 N,F (supportAt P n))/N=frequency N P E := by
    unfold F frequency
    rw [sum_boole]
  rw [hf'] at h
  suffices h' : ∑ S∈P.powerset,bernoulli P S * F S ≤ exp ((a-1)*reciprocalMass P-b) by linarith
  rw [exp_sub,le_div_iff₀ (exp_pos _),sum_mul]
  apply le_trans _ (generating_bound hp ha)
  refine sum_le_sum fun S _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (bernoulli_nonneg hp S)
  unfold F
  split
  · rename_i hS
    rw [one_mul,←exp_log ha]
    rw [←exp_natCast_mul,exp_le_exp]
    exact he _ hS
  rw [zero_mul]
  positivity

end
end JointSmoothness
end
