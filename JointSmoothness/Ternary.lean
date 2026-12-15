module

public import JointSmoothness.BasisData
public import JointSmoothness.Residues

/-! # Unit signs and a digital formula for partial sums -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}

theorem chi_product (n m : ℕ) : chi (n*m)=chi n*chi m := by
  unfold chi
  rw [Nat.mul_mod]
  have hn : n%3<3 := Nat.mod_lt _ (by decide)
  have hm : m%3<3 := Nat.mod_lt _ (by decide)
  interval_cases n%3 <;> interval_cases m%3 <;> norm_num

theorem unit_product (n m : ℕ) : unitSign (n*m)=unitSign n*unitSign m := by
  rw [unitSign,Nat.ordCompl_mul,chi_product];rfl

theorem unit_zero : unitSign 0=0 := by simp [unitSign,chi]

theorem unit_away (h : ¬3∣n) : unitSign n=chi n := by
  rw [unitSign,Nat.factorization_eq_zero_of_not_dvd h,pow_zero,Nat.div_one]

theorem unit_three (n : ℕ) : unitSign (3*n)=unitSign n := by
  rw [unit_product,show unitSign 3=1 by rw [unitSign,Nat.prime_three.factorization_self];rfl,one_mul]

theorem unit_first (n : ℕ) : unitSign (3*n+1)=1 := by
  rw [unit_away (by omega),chi]
  simp [show (3*n+1)%3=1 by omega]

theorem unit_second (n : ℕ) : unitSign (3*n+2)= -1 := by
  rw [unit_away (by omega),chi]
  simp [show (3*n+2)%3=2 by omega]

theorem initialSum_succ (f : ℕ → ℤ) (n : ℕ) : initialSum f (n+1) = initialSum f n+f (n+1) :=
  sum_range_succ f _

theorem ones_zero : ones 0=0 := by simp [ones,initialSum,unit_zero]

theorem ones_three (n : ℕ) : ones (3*n)=ones n := by
  induction n with
  | zero => simp
  | succ n ih =>
    unfold ones at *
    rw [Nat.mul_succ,initialSum_succ,initialSum_succ,initialSum_succ,ih,unit_first,unit_second,
      show 3*n+2+1=3*(n+1) by omega,unit_three,initialSum_succ]
    ring

/-- Adding a trailing ternary digit contributes one exactly when that digit is one. -/
theorem digits (n : ℕ) :
    ones (3*n)=ones n ∧ ones (3*n+1)=ones n+1 ∧ ones (3*n+2)=ones n := by
  have h := ones_three n
  unfold ones at *
  rw [initialSum_succ unitSign (3*n+1),initialSum_succ unitSign (3*n),unit_first,unit_second,h]
  simp

theorem digit_bound (h : n<3^m) : 0≤ones n ∧ ones n≤m := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero] at h
    simp [show n=0 by omega,ones_zero]
  | succ m ih =>
    rw [pow_succ] at h
    have hh := ih (show n/3<3^m by omega)
    obtain ⟨ha,hb,hc⟩ := digits (n/3)
    rcases (show n=3*(n/3) ∨ n=3*(n/3)+1 ∨ n=3*(n/3)+2 by omega) with he|he|he <;>
      rw [he] <;> omega

/-- The unit signs of a pair with sum a power of three are exactly opposite. -/
theorem opposite (hn : 0<n) (h : n<3^m) :
    unitSign n * unitSign (3^m-n)= -1 := by
  induction m generalizing n with
  | zero => rw [pow_zero] at h;omega
  | succ m ih =>
    rw [pow_succ'] at h ⊢
    by_cases hd : 3∣n
    · obtain ⟨j,rfl⟩ := hd
      rw [unit_three,← Nat.mul_sub_left_distrib,unit_three]
      exact ih (by omega) (by omega)
    rw [unit_away hd,unit_away (by omega)]
    unfold chi
    split_ifs <;> omega

end
end JointSmoothness
end
