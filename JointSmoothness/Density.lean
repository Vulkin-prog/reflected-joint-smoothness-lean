module

public import JointSmoothness.BasisData
public import JointSmoothness.Residues

/-! # Local factors and their infinite product -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}

theorem period_fraction (N : ℕ) (h : ∀ p∈S,p.Prime) :
    (resHits (period S) (safe N S):ℝ)/period S = ∏ p∈S,factor N p := by
  induction S using Finset.induction_on with
  | empty => simp [period,resHits,safe]
  | @insert p S hp ih =>
    have h₁ := h p (mem_insert_self p S)
    have h₂ : ∀ q∈S,q.Prime := fun q hq => h q (mem_insert_of_mem hq)
    have hc : (p^2).Coprime (period S) := by
      apply Nat.coprime_prod_right_iff.mpr
      exact fun q hq => (((Nat.coprime_primes h₁ (h₂ q hq)).mpr
        (show p≠q from fun e => hp (e ▸ hq))).pow_right _).pow_left _
    have hl : period (insert p S) = p^2*period S := prod_insert hp
    have ht : safe N (insert p S) = fun n => passes N p n ∧ safe N S n := by
      ext; simp [safe]
    rw [hl,ht,resHits_crt (pow_pos h₁.pos 2) (period_pos h₂) hc
      (passes_period N p) (safe_period N S),Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm,
      factor_count N h₁,ih h₂,prod_insert hp]

theorem factor_range (N : ℕ) (_hp : p.Prime) :
    1-2/(p:ℝ)^2 ≤ factor N p ∧ factor N p ≤ 1 := by
  have h : (forbidden N p:ℝ)≤2 := by unfold forbidden;split <;> norm_num
  exact ⟨sub_le_sub_left (div_le_div_of_nonneg_right h (sq_nonneg _)) _,
    sub_le_self _ (by positivity)⟩

theorem factor_pos (N : ℕ) (hp : p.Prime) : 0 < factor N p := by
  have h : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  refine lt_of_lt_of_le (sub_pos.mpr ((div_lt_iff₀ (by positivity : (0:ℝ)<p^2)).mpr ?_))
    (factor_range N hp).1
  nlinarith

theorem density_pos (N z : ℕ) : 0<density N z :=
  prod_pos fun _ h => factor_pos N (Nat.prime_of_mem_primesLE h)

theorem density_antitone (N : ℕ) : Antitone (density N) := by
  apply antitone_nat_of_succ_le
  intro z
  unfold density
  rw [Nat.primesLE_succ]
  split
  · rename_i h
    rw [prod_insert (Nat.notMem_primesLE z)]
    exact mul_le_of_le_one_left (density_pos N z).le (factor_range N h).2
  · exact le_rfl

theorem density_le (N z : ℕ) : density N z ≤ 1 :=
  (density_antitone N (Nat.zero_le z)).trans (by simp [density])

theorem telescoping_square (hz : 0<z) :
    1/((z:ℝ)+1)^2 ≤ 1/(z:ℝ)-1/(z+1) := by
  field_simp
  linarith

theorem density_step (N z : ℕ) :
    density N z - density N (z+1) ≤ density N z * (2/((z:ℝ)+1)^2) := by
  conv_lhs =>
    rhs
    unfold density
    rw [Nat.primesLE_succ]
  split
  · rename_i hp
    rw [prod_insert (Nat.notMem_primesLE z)]
    have h := (factor_range N hp).1
    push_cast at h
    change density N z - factor N (z+1)*density N z ≤ _
    nlinarith [mul_le_mul_of_nonneg_right h (density_pos N z).le]
  · change density N z - density N z ≤ _
    rw [sub_self]
    exact mul_nonneg (density_pos _ _).le (by positivity)

theorem density_tail (N : ℕ) (hz : 0<z) (hm : z≤m) :
    density N z - density N m ≤ density N z * (2/z-2/(m:ℝ)) := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h := (density_step N m).trans (mul_le_mul_of_nonneg_right (density_antitone N hm)
      (by positivity))
    have ht := mul_le_mul_of_nonneg_left (telescoping_square (hz.trans_le hm)) (density_pos N z).le
    push_cast
    simp only [div_eq_mul_inv] at ht h ih ⊢
    linarith

theorem product_bounds (N : ℕ) (hz : 0<z) :
    density N z * (1-2/(z:ℝ)) ≤ singular N ∧ singular N ≤ density N z := by
  refine ⟨le_ciInf fun m => ?_, ciInf_le ⟨0,by rintro _ ⟨x,rfl⟩;exact (density_pos N x).le⟩ z⟩
  have h₁ : 0≤density N z*(2/z) := mul_nonneg (density_pos _ _).le (by positivity)
  rcases le_total z m with h|h
  · have h₂ : 0≤density N z*(2/m) := mul_nonneg (density_pos _ _).le (by positivity)
    linarith [density_tail N hz h]
  linarith [density_antitone N h]

theorem product_error (N : ℕ) (hz : 0<z) :
    |density N z - singular N| ≤ 2/(z:ℝ) := by
  obtain ⟨ha,hb⟩ := product_bounds N hz
  rw [abs_of_nonneg (sub_nonneg.mpr hb)]
  linarith [mul_le_of_le_one_left (by positivity : (0:ℝ)≤2/(z:ℝ)) (density_le N z)]

/-- A positive absolute lower bound valid even when no small prime square divides N. -/
theorem product_positive (N : ℕ) : 7/54 ≤ singular N ∧ singular N ≤ 1 := by
  obtain ⟨ha,hb⟩ := product_bounds N (by decide : 0<3)
  refine ⟨le_trans ?_ ha,hb.trans (density_le _ _)⟩
  have h₂ := (factor_range N Nat.prime_two).1
  have h₃ := (factor_range N Nat.prime_three).1
  have h : Nat.primesLE 3 = {3,2} := by decide
  unfold density
  rw [h,prod_insert (by decide), prod_singleton]
  norm_num at *
  nlinarith

theorem product_limit (N : ℕ) : Tendsto (density N) atTop (𝓝 (singular N)) :=
  tendsto_atTop_ciInf (density_antitone N)
    ⟨0,by rintro _ ⟨x,rfl⟩;exact (density_pos N x).le⟩

end
end JointSmoothness
end
