module

public import JointSmoothness.Colours

/-! # Falling factorial formula without dividing by zero -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
@[expose] public section

variable {k s : ℕ} {θ : ℝ}

theorem falling_step (k m : ℕ) :
    (k+1).descFactorial m=k.descFactorial m+m*k.descFactorial (m-1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Nat.succ_sub_one, ←add_mul]
    by_cases h : k<m
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
    congr 1
    omega

/-- Each distinct named colour contributes one falling-factorial index.
No division is needed, including when there are too few objects. -/
theorem colours (k : ℕ) (t : Finset (Fin s)) :
    s^t.card * total k t=s^k * k.descFactorial t.card := by
  induction k generalizing t with
  | zero =>
    by_cases h : t=∅
    · subst t
      simp [total]
    obtain ⟨j,hj⟩ := ne_empty_iff_nonempty.mp h
    have ht : total 0 t=0 := by
      refine sum_eq_zero fun a _ => prod_eq_zero hj ?_
      simp [hits]
    rw [ht,Nat.descFactorial_eq_zero_iff_lt.mpr (card_pos.mpr ⟨j,hj⟩)]
    simp
  | succ k ih =>
    have hs : (∑ b∈t,s^t.card*total k (t.erase b))=
        t.card*(s*(s^k*k.descFactorial (t.card-1))) := by
      rw [←smul_eq_mul (α:=ℕ), ←sum_const]
      apply sum_congr rfl
      intro b hb
      rw [←card_erase_of_mem hb,←ih]
      rw [show t.card=(t.erase b).card+1 by rw [card_erase_of_mem hb];have := card_pos.mpr (show t.Nonempty from ⟨b,hb⟩);omega,
          pow_succ]
      ring
    rw [total_succ,mul_add,mul_sum,hs,mul_left_comm (s^t.card),ih,falling_step,pow_succ]
    ring

end
end JointSmoothness
end
