module

public import JointSmoothness.BasisData
public import JointSmoothness.Partial

/-! # Averaging only the named colours -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {k s : ℕ} {θ : ℝ}

theorem sum_damp (θ : ℝ) (t : Finset (Fin s)) :
    (∑ j : Fin s,if j∈t then θ else (1:ℝ))=s-(1-θ)*t.card := by
  have h : (∑ j : Fin s,if j∈t then 1-θ else (0:ℝ))=t.card*(1-θ) := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  calc
    _ = ∑ j : Fin s,(1 - if j∈t then 1-θ else (0:ℝ)) := by
      apply sum_congr rfl
      intro j _
      split <;> ring
    _ = _ := by rw [sum_sub_distrib,h,mul_comm];simp

theorem aggregate_succ (θ : ℝ) {t u : Finset (Fin s)} (hu : u⊆t) (k : ℕ) :
    aggregate θ t u (k+1)=(s-(1-θ)*t.card)*aggregate θ t u k+
      ∑ b∈u,aggregate θ t (u.erase b) k := by
  let e := Fin.consEquiv (n:=k) fun _ => Fin s
  unfold aggregate
  rw [←e.sum_comp,Fintype.sum_prod_type]
  change (∑ b : Fin s,∑ a : Fin k → Fin s,partialWeight θ t u
    (Fin.cons b a : Fin (k+1) → Fin s)) = _
  simp_rw [prepend_weight θ hu,sum_add_distrib,←ite_sum_zero,←mul_sum]
  rw [←sum_mul,sum_damp]
  simp

theorem falling_recurrence (D : ℝ) (k m : ℕ) :
    falling D (k+1) m=D*falling D k m + m*falling D k (m-1) := by
  unfold falling
  rw [falling_step,Nat.cast_add,Nat.cast_mul,add_mul]
  congr 1
  · by_cases h : k<m
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
    rw [show k+1-m=k-m+1 by omega,pow_succ]
    ring
  cases m with
  | zero => simp
  | succ m => simp [mul_assoc]

theorem subset_average (θ : ℝ) {t u : Finset (Fin s)} (hu : u⊆t) (k : ℕ) :
    aggregate θ t u k=falling (s-(1-θ)*t.card) k u.card := by
  induction k generalizing u with
  | zero =>
    by_cases h : u=∅
    · subst u
      simp [aggregate,falling,partialWeight,value,hits]
    obtain ⟨j,hj⟩ := ne_empty_iff_nonempty.mp h
    have hz : aggregate θ t u 0=0 := by
      refine sum_eq_zero fun a _ => prod_eq_zero (hu hj) ?_
      simp [value,hj,hits,mark]
    simp [hz,falling,Nat.descFactorial_eq_zero_iff_lt.mpr (card_pos.mpr ⟨j,hj⟩)]
  | succ k ih =>
    rw [aggregate_succ θ hu,ih hu,falling_recurrence,←nsmul_eq_mul,←sum_const]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [ih ((erase_subset j u).trans hu),card_erase_of_mem hj]

/-- The active colours may be a proper subset of the palette. No
condition on the damping parameter is needed for this identity. -/
theorem thin_sum (θ : ℝ) (t : Finset (Fin s)) (k : ℕ) :
    (∑ a : Fin k → Fin s,thinned θ t a) =
      (k.descFactorial t.card:ℝ)*(s-(1-θ)*t.card)^(k-t.card) := by
  simpa only [aggregate,partial_all,falling] using subset_average θ (Subset.rfl : t⊆t) k

end
end JointSmoothness
end
