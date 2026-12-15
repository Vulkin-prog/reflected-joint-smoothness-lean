module

public import JointSmoothness.Cesaro

/-! # Sharpness of the logarithmic square on powers of three -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
@[expose] public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}

theorem ternary_sum (g : ℕ → ℤ) (n : ℕ) :
    ∑ i∈range (3*n),g i = ∑ i∈range n,(g (3*i)+g (3*i+1)+g (3*i+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ _ n]
    ring

theorem complement (h : n<3^m) : ones (3^m-1-n)=ones n := by
  induction m generalizing n with
  | zero => rw [pow_zero] at *;simp [show n=0 by omega]
  | succ m ih =>
    rw [pow_succ] at *
    have hh := ih (show n/3<3^m by omega)
    have hc := digits (3^m-1-n/3)
    have hd := digits (n/3)
    rcases (show n=3*(n/3) ∨ n=3*(n/3)+1 ∨ n=3*(n/3)+2 by omega) with he|he|he
    · rw [show 3^m*3-1-n=3*(3^m-1-n/3)+2 by omega,hc.2.2,hh]
      exact hd.1.symm.trans (congrArg ones he.symm)
    · rw [show 3^m*3-1-n=3*(3^m-1-n/3)+1 by omega,hc.2.1,hh]
      exact hd.2.1.symm.trans (congrArg ones he.symm)
    · rw [show 3^m*3-1-n=3*(3^m-1-n/3) by omega,hc.1,hh]
      exact hd.2.2.symm.trans (congrArg ones he.symm)

theorem first_digit_moment (m : ℕ) :
    3*(∑ n∈range (3^m),ones n) = (3:ℤ)^m*m := by
  induction m with
  | zero => simp [ones_zero]
  | succ m ih =>
    rw [pow_succ',ternary_sum]
    simp_rw [show ∀ i,ones (3*i)+ones (3*i+1)+ones (3*i+2)=3*ones i+1 from
      fun i => by rw [(digits i).1,(digits i).2.1,(digits i).2.2];ring]
    rw [sum_add_distrib,←mul_sum,ih,sum_const,card_range,nsmul_eq_mul]
    push_cast;ring

theorem second_digit_moment (m : ℕ) :
    9*(∑ n∈range (3^m),ones n^2) = (3:ℤ)^m*m*(m+2) := by
  induction m with
  | zero => simp [ones_zero]
  | succ m ih =>
    rw [pow_succ',ternary_sum (fun n => ones n^2)]
    simp_rw [show ∀ i,ones (3*i)^2+ones (3*i+1)^2+ones (3*i+2)^2=3*ones i^2+2*ones i+1 from
      fun i => by rw [(digits i).1,(digits i).2.1,(digits i).2.2];ring]
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_range,nsmul_eq_mul]
    push_cast
    rw [pow_succ]
    linarith [first_digit_moment m]

/-- The upper order in Section 9 is attained. This is the exact integer Cesàro sum. -/
theorem sharp_cesaro (m : ℕ) :
    9*cesaro unitSign (3^m) = (3:ℤ)^m*m*(m+2) := by
  have h : 3^m-1+1=3^m := Nat.sub_add_cancel (Nat.one_le_pow m 3 (by decide))
  have ht := cesaro_identity unitSign (3^m-1)
  rw [h] at ht
  change cesaro unitSign (3^m)=convolution ones ones (3^m-1) at ht
  rw [ht,convolution,h,←second_digit_moment]
  congr 1
  exact sum_congr rfl fun n hn => by rw [complement (mem_range.mp hn),sq]

end
end JointSmoothness
end
