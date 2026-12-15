module

public import JointSmoothness.BasisData
public import JointSmoothness.SquareTail

/-! # A local correction for ordinarily multiplicative perturbations -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}
variable {u : ℕ → ℤ} {B b C : ℝ}

theorem small_dvd (hn : 0<n) (B : ℝ) : small B n∣n := by
  conv_rhs => rw [← Nat.prod_primeFactorsList hn.ne']
  exact List.filter_sublist.prod_dvd_prod

theorem small_mul (hn : 0<n) (hm : 0<m) (B : ℝ) :
    small B (n*m) = small B n * small B m := by
  unfold small
  rw [((Nat.perm_primeFactorsList_mul hn.ne' hm.ne').filter _).prod_eq,
    List.filter_append,List.prod_append]

theorem small_pow (hp : p.Prime) (k : ℕ) (B : ℝ) :
    small B (p^k) = if (p:ℝ)≤B then p^k else 1 := by
  simp [small,hp.primeFactorsList_pow,List.filter_replicate,apply_ite List.prod]

theorem small_fixed (hn : 0<n) (hB : (n:ℝ) ≤ B) : small B n=n := by
  unfold small
  rw [List.filter_eq_self.mpr, Nat.prod_primeFactorsList hn.ne']
  intro p hp
  exact decide_eq_true ((Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList hp))).trans hB)

theorem liouville_sq (hn : 0<n) : ArithmeticFunction.liouville n ^ 2 = 1 := by
  rw [ArithmeticFunction.liouville_apply hn.ne',←pow_mul,mul_comm,pow_mul]
  norm_num

theorem corrected_mul (hu : ordinary u) (hn : 0<n) (hm : 0<m) (hc : n.Coprime m) (B : ℝ) :
    corrected u B (n*m) = corrected u B n * corrected u B m := by
  have ht := (hc.of_dvd_left (small_dvd hn B)).of_dvd_right (small_dvd hm B)
  unfold corrected
  rw [small_mul hn hm, hu.2 _ _ ht,ArithmeticFunction.liouville_apply_mul,
    ArithmeticFunction.liouville_apply_mul]
  ring

/-- The exceptional set can be specified just by the large primes dividing this integer. -/
theorem local_correction (hu : ordinary u) (hn : 0<n)
    (hg : ∀ p : ℕ,p.Prime → B < (p:ℝ) → p∣n → u p = -1 ∧ ¬p^2∣n) :
    u n = corrected u B n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [corrected,small,ArithmeticFunction.liouville_apply_one]
  | prime_pow p k hp hk =>
    by_cases h : (p:ℝ) ≤ B
    · rw [corrected,small_pow hp,ite_eq_left h]
      linear_combination -(u (p^k))*liouville_sq hn
    obtain ⟨h₁,h₂⟩ := hg p hp (lt_of_not_ge h) (dvd_pow_self _ hk.ne')
    have hk' : k=1 := by
      by_contra e
      exact h₂ (pow_dvd_pow p (by omega))
    rw [corrected,small_pow hp,ite_eq_right h,hk',pow_one,h₁,hu.1,
      ArithmeticFunction.liouville_apply_one,ArithmeticFunction.liouville_apply hp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp]
    norm_num
  | coprime a b ha hb hc ih₁ ih₂ =>
    rw [hu.2 _ _ hc,corrected_mul hu (by omega) (by omega) hc]
    congr 1
    · apply ih₁ (by omega)
      intro p hp h hd
      have h' := hg p hp h (hd.trans (dvd_mul_right _ _))
      exact ⟨h'.1,fun e => h'.2 (e.trans (dvd_mul_right _ _))⟩
    · apply ih₂ (by omega)
      intro p hp h hd
      have h' := hg p hp h (hd.trans (dvd_mul_left _ _))
      exact ⟨h'.1,fun e => h'.2 (e.trans (dvd_mul_left _ _))⟩

end
end JointSmoothness
end
