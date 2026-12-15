module

public import JointSmoothness.BasisData
public import JointSmoothness.Ternary

/-! # Two partial sums and a reflected convolution -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}

theorem convolution_comm (f g : ℕ → ℤ) (n : ℕ) : convolution f g n=convolution g f n := by
  unfold convolution
  rw [←sum_range_reflect]
  apply sum_congr rfl
  intro i h
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp h)),mul_comm]

theorem initial_convolution (f g : ℕ → ℤ) (n : ℕ) :
    convolution f (initialSum g) n = initialSum (convolution f g) n := by
  induction n with
  | zero => simp [convolution,initialSum]
  | succ n ih =>
    rw [initialSum_succ,←ih]
    unfold convolution
    rw [sum_range_succ _ (n+1),sum_range_succ (fun i => f i*g (n+1-i)) (n+1),
      ←add_assoc,←sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [Nat.sub_add_comm (Nat.le_of_lt_succ (mem_range.mp hi)),initialSum_succ,mul_add]
    simp [initialSum]

theorem cesaro_step (f : ℕ → ℤ) (x : ℕ) :
    cesaro f (x+1) = cesaro f x + initialSum (convolution f f) x := by
  rw [cesaro,cesaro,initialSum,sum_range_succ,sum_range_succ (convolution f f),←add_assoc,
    ←sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    push_cast;ring
  push_cast;ring

/-- Exact identity for every integer sequence, including nonzero endpoints. -/
theorem cesaro_identity (f : ℕ → ℤ) (x : ℕ) :
    cesaro f (x+1)=convolution (initialSum f) (initialSum f) x := by
  have ht : convolution (initialSum f) (initialSum f) x =
      initialSum (initialSum (convolution f f)) x := by
    rw [initial_convolution]
    congr 1
    ext n
    rw [convolution_comm,initial_convolution]
  rw [ht]
  clear ht
  induction x with
  | zero => simp [cesaro,initialSum]
  | succ x ih => rw [cesaro_step,ih,initialSum_succ (initialSum (convolution f f)) x]

theorem restricted_convolution (f : ℕ → ℤ) (hf : f 0 = 0) (n : ℕ) :
    convolution f f n = ∑ i∈Ioo 0 n,f i*f (n-i) := by
  symm
  apply sum_subset (fun _ h => mem_range.mpr (Nat.lt_succ_of_lt (mem_Ioo.mp h).2))
  intro i hi hh
  have h := mem_range.mp hi
  rw [mem_Ioo] at hh
  rcases (show i=0 ∨ i=n by omega) with he|he <;> simp [he,hf]

theorem power_reflection (m : ℕ) :
    convolution unitSign unitSign (3^m) = 1-(3:ℤ)^m := by
  rw [restricted_convolution _ unit_zero]
  have h : 1≤3^m := Nat.one_le_pow m 3 (by decide)
  rw [sum_congr rfl (g:=fun _ => (-1:ℤ))
    (fun n hn => opposite (mem_Ioo.mp hn).1 (mem_Ioo.mp hn).2),sum_const,Nat.card_Ioo,
    Nat.sub_zero,nsmul_eq_mul,Nat.cast_sub h]
  push_cast;ring

theorem cesaro_bound (h : n<3^m) :
    0≤cesaro unitSign (n+1) ∧ cesaro unitSign (n+1) ≤ (n+1:ℤ)*m^2 := by
  rw [cesaro_identity]
  change 0≤convolution ones ones n ∧ convolution ones ones n ≤ _
  unfold convolution
  have h₁ (i) (hi : i∈range (n+1)) := digit_bound ((Nat.le_of_lt_succ (mem_range.mp hi)).trans_lt h)
  have h₂ (i : ℕ) := digit_bound ((Nat.sub_le n i).trans_lt h)
  constructor
  · exact sum_nonneg fun i hi => mul_nonneg (h₁ i hi).1 (h₂ i).1
  refine le_trans (b:=∑ _i∈range (n+1),(m:ℤ)*(m:ℤ)) ?_ (by simp [sq])
  exact sum_le_sum fun i hi =>
    mul_le_mul (h₁ i hi).2 (h₂ i).2 (h₂ i).1 (Nat.cast_nonneg _)

end
end JointSmoothness
end
