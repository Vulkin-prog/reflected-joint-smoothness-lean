module

public import JointSmoothness.BasisData
public import JointSmoothness.ThinSum

/-! # The exact law for an inactive part of the palette -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {k s : ℕ} {θ : ℝ}

theorem penalty_full (θ : ℝ) (hs : 0<s) (k : ℕ) : penalty θ s s k=q θ s k := by
  have hd : damping θ s s=θ := by
    unfold damping
    rw [mul_div_cancel_right₀ _ (by positivity)]
    ring
  rw [penalty,hd,q]

theorem thin_mean (θ : ℝ) (hs : 0<s) (t : Finset (Fin s)) (k : ℕ) :
    (∑ a : Fin k → Fin s,thinned θ t a) =
      (s:ℝ)^k*penalty θ s t.card k := by
  rw [thin_sum,penalty]
  by_cases hk : k<t.card
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hk]
  have h : (s:ℝ)-(1-θ)*t.card=s*damping θ s t.card := by
    unfold damping
    field_simp
  rw [h,mul_pow,show (s:ℝ)^k=(s:ℝ)^t.card*(s:ℝ)^(k-t.card) by
    rw [←pow_add,Nat.add_sub_of_le (le_of_not_gt hk)]]
  field_simp

theorem occupancy_lower (hs : 0<s) (hk : s≤k) (hθ : 0≤θ) :
    exp (-(s:ℝ))*θ^(k-s) ≤ q θ s k := by
  rw [q,exp_neg]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm _ (exp ↑s),←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  have h₁ := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos s) : (0:ℝ)<_)).mp
    (pow_div_factorial_le_exp s (Nat.cast_nonneg s) s)
  apply h₁.trans
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  exact_mod_cast (Nat.descFactorial_self s ▸ Nat.descFactorial_le s hk : s.factorial≤k.descFactorial s)

theorem mark_range (hθ : 0≤θ) (hθ' : θ≤1/2) (k : ℕ) :
    0 ≤ mark θ k ∧ mark θ k ≤ 1 := by
  refine ⟨by unfold mark;positivity,?_⟩
  induction k with
  | zero => simp [mark]
  | succ n ih =>
    cases n with
    | zero => simp [mark]
    | succ n =>
      simp only [mark,Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,pow_succ] at *
      rw [←mul_assoc, mul_right_comm]
      exact (mul_le_mul_of_nonneg_right (show ((n:ℝ)+1+1)*θ≤n+1 by
        nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]) (by positivity : (0:ℝ)≤θ^n)).trans ih

theorem thin_range (hθ : 0≤θ) (hθ' : θ≤1/2) (t : Finset (Fin s)) (a : Fin k → Fin s) :
    0 ≤ thinned θ t a ∧ thinned θ t a ≤ 1 :=
  ⟨prod_nonneg fun j _ => (mark_range hθ hθ' (hits a j)).1,
   prod_le_one₀ (fun j _ => (mark_range hθ hθ' (hits a j)).1)
    fun j _ => (mark_range hθ hθ' (hits a j)).2⟩

end
end JointSmoothness
end
