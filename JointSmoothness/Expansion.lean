module

public import JointSmoothness.BasisData
public import JointSmoothness.Rankin

/-! # Interpolation of an arbitrary bounded test on the Boolean cube -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}
variable {P D : Finset ℕ} {a b t C : ℝ}

theorem difference_bound {F : Finset ℕ → ℝ} (h : ∀ E⊆P, |F E|≤1) (hd : D⊆P) :
    |difference F D| ≤ (2:ℝ)^#D := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ _∈D.powerset,(1:ℝ)) ?_ (by simp))
  refine sum_le_sum fun E he => ?_
  simpa [abs_mul,abs_pow] using h E ((mem_powerset.mp he).trans hd)

theorem insert_difference (F : Finset ℕ → ℝ) (hp : p∉D) :
    difference F (insert p D)=difference (fun E => F (insert p E)-F E) D := by
  unfold difference
  rw [sum_powerset_insert hp,←sum_add_distrib]
  apply sum_congr rfl
  intro E he
  have h := mem_powerset.mp he
  have h' : p∉E := fun hh => hp (h hh)
  rw [card_insert_of_notMem hp,card_insert_of_notMem h',
    Nat.add_sub_add_right,Nat.succ_sub (card_le_card h),pow_succ]
  ring

theorem recover_test (F : Finset ℕ → ℝ) (D : Finset ℕ) :
    ∑ E∈D.powerset,difference F E = F D := by
  induction D using Finset.induction_on generalizing F with
  | empty => simp [difference]
  | @insert p D hp ih =>
    rw [sum_powerset_insert hp,ih]
    have he : ∑ E∈D.powerset,difference F (insert p E)=
        ∑ E∈D.powerset,difference (fun U => F (insert p U)-F U) E :=
      sum_congr rfl (fun _ h => insert_difference F (fun he => hp (mem_powerset.mp h he)))
    rw [he,ih];ring

theorem lift_test (F : Finset ℕ → ℝ) (hd : D⊆P) :
    ∑ E∈P.powerset,(if E⊆D then difference F E else 0) = F D := by
  have he : P.powerset.filter (·⊆D) = D.powerset := by
    ext E
    rw [mem_filter,mem_powerset,mem_powerset]
    exact and_iff_right_of_imp fun h => h.trans hd
  rw [←sum_filter,he,recover_test]

/-- The exact empirical mean of any test on the visible set of prime divisors. -/
theorem input_expansion (F : Finset ℕ → ℝ) (N : ℕ) (hp : ∀ p∈P,p.Prime) :
    (∑ n∈Ioc 0 N,F (supportAt P n))/N =
      ∑ D∈P.powerset,difference F D*((↑(N/modulus D:ℕ):ℝ)/N) := by
  have he (n : ℕ) : F (supportAt P n) =
      ∑ D∈P.powerset,(if modulus D∣n then difference F D else 0) := by
    conv_lhs => rw [←lift_test F (show supportAt P n ⊆ P from filter_subset _ _)]
    apply sum_congr rfl
    intro D hd
    have h := mem_powerset.mp hd
    have h' : D⊆supportAt P n ↔ modulus D ∣ n := by
      rw [product_dvd_iff (fun p hh => hp p (h hh))]
      exact ⟨fun he _ hh => (mem_filter.mp (he hh)).2,
        fun he _ hh => mem_filter.mpr ⟨h hh,he _ hh⟩⟩
    simp only [h']
  simp_rw [he]
  rw [sum_comm,Finset.sum_div]
  apply sum_congr rfl
  intro D _
  rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
  ring

end
end JointSmoothness
end
