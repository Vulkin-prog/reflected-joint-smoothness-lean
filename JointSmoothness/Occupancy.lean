module

public import JointSmoothness.BasisData
public import JointSmoothness.Moment

/-! # Exact occupancy and multiplication by zero -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {k s : ℕ} {θ : ℝ}

theorem weight_product (θ : ℝ) (a : Fin k → Fin s) :
    weight θ a=((∏ j,hits a j:ℕ):ℝ)*θ^(k-s) := by
  unfold weight
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,Nat.cast_prod]
  by_cases he : ∃ j,hits a j=0
  · obtain ⟨j,hj⟩ := he
    have hz : (∏ j,(hits a j : ℝ))=0 := prod_eq_zero (mem_univ j) (by simp [hj])
    simp [hz]
  have ha : ∑ j,(hits a j-1)+s=k := by
    refine Eq.trans ?_ (total_hits a)
    have h : ∑ _ : Fin s,(1:ℕ)=s := by simp
    conv_lhs => rhs; rw [←h]
    rw [←sum_add_distrib]
    exact sum_congr rfl fun j _ => Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr fun h => he ⟨j,h⟩)
  rw [show ∑ j,(hits a j-1)=k-s by omega]

/-- Lemma 3.2 for arbitrary real damping, including too few objects. -/
theorem occupancy (θ : ℝ) (hs : 0<s) (k : ℕ) :
    (∑ a : Fin k → Fin s,weight θ a)=(s:ℝ)^k*q θ s k := by
  have h := colours k (univ : Finset (Fin s))
  rw [card_univ,Fintype.card_fin] at h
  have hc : (s:ℝ)^s*(total k (univ : Finset (Fin s)):ℝ)=(s:ℝ)^k*k.descFactorial s := by
    exact_mod_cast h
  simp_rw [weight_product]
  rw [←sum_mul,←Nat.cast_sum,←total]
  rw [q,←mul_assoc,←mul_div_assoc,←hc,mul_comm ((s:ℝ)^s),mul_div_cancel_right₀ _ (by positivity)]

end
end JointSmoothness
end
