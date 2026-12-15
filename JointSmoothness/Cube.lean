module

public import JointSmoothness.BasisData
public import JointSmoothness.Expansion

/-! # Comparison with independent laws for all independent prime indicators -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}
variable {P D : Finset ℕ} {a b t C : ℝ}

theorem bernoulli_moment (hd : D⊆P) :
    ∑ S∈P.powerset,(if D⊆S then bernoulli P S else 0)=1/(modulus D:ℝ) := by
  let u (p : ℕ) := 1/(p:ℝ)
  let v (p : ℕ) := if p∈D then (0:ℝ) else 1-u p
  have he : ∑ S∈P.powerset,(if D⊆S then bernoulli P S else 0)=
      ∏ p∈P,(u p + v p) := by
    rw [prod_add]
    apply sum_congr rfl
    intro S _
    by_cases h : D⊆S
    · rw [ite_eq_left h,bernoulli]
      congr 1
      apply prod_congr rfl
      intro p hp
      exact (ite_eq_right (show p∉D from fun e => (mem_sdiff.mp hp).2 (h e))).symm
    · obtain ⟨p,hp,hp'⟩ := not_subset.mp h
      rw [ite_eq_right h,prod_eq_zero (mem_sdiff.mpr ⟨hd hp,hp'⟩) (show v p=0 by simp [v,hp]),
        mul_zero]
  have hh (p : ℕ) : u p+v p=if p∈D then u p else 1 := by
    by_cases h : p∈D <;> simp [v,h]
  rw [he]
  simp_rw [hh]
  rw [←prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hd]
  simp [modulus,u]

theorem expected_expansion (F : Finset ℕ → ℝ) (P : Finset ℕ) :
    ∑ S∈P.powerset,bernoulli P S * F S =
      ∑ D∈P.powerset,difference F D * (1/(modulus D:ℝ)) := by
  have he (S : Finset ℕ) (hs : S∈P.powerset) : bernoulli P S * F S =
      ∑ D∈P.powerset,difference F D*(if D⊆S then bernoulli P S else 0) := by
    rw [←lift_test F (mem_powerset.mp hs),mul_sum]
    apply sum_congr rfl
    intro D _
    split <;> ring
  rw [sum_congr rfl he,sum_comm]
  exact sum_congr rfl fun D hd => by rw [←mul_sum,bernoulli_moment (mem_powerset.mp hd)]

/-- Any bounded test on all small prime indicators, with one error independent of the test.
The proof interpolates the floor remainder for every divisor, without truncating the sieve. -/
theorem cube_bound (hn : 0<N) (hp : ∀ p∈P,p.Prime) (ht : 0≤t) (ht' : t≤1)
    (F : Finset ℕ → ℝ) (hf : ∀ D⊆P, |F D|≤1) :
    |(∑ n∈Ioc 0 N,F (supportAt P n))/N - (∑ S∈P.powerset,bernoulli P S * F S)| ≤
      exp (2*tilted P t)/(N:ℝ)^t := by
  rw [input_expansion F N hp, expected_expansion,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (rankin_sum hn hp (by norm_num : (0:ℝ) ≤ 2) ht ht')
  apply sum_le_sum
  intro D hd
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (difference_bound hf (mem_powerset.mp hd)) (abs_nonneg _)

/-- Uniform total error with only a harmonic mass and largest-prime constraint. -/
theorem cube_mass (hn : 0<N) (hp : ∀ p∈P,p.Prime) (ht : 0≤t) (ht' : t≤1)
    (hm : ∀ p∈P,t*log p≤1) (F : Finset ℕ → ℝ) (hf : ∀ D⊆P, |F D|≤1) :
    |(∑ n∈Ioc 0 N,F (supportAt P n))/N - (∑ S∈P.powerset,bernoulli P S * F S)| ≤
      exp (2*exp 1*reciprocalMass P - t*log N) := by
  apply (cube_bound hn hp ht ht' F hf).trans
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn),mul_comm (log _),←exp_sub,exp_le_exp]
  linarith [tilted_le hm hp]

end
end JointSmoothness
end
