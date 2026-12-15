module

public import JointSmoothness.BasisData
public import JointSmoothness.Budget

/-! # A direct Rankin estimate for all floor errors -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}
variable {P D : Finset ℕ} {a b t C : ℝ}

theorem product_dvd_iff (h : ∀ p∈D,p.Prime) (n : ℕ) :
    modulus D ∣ n ↔ ∀ p∈D,p∣n :=
  ⟨fun ha _ hp => (dvd_prod_of_mem (fun p=>p) hp).trans ha,
    prod_primes_dvd _ (fun p hp => (h p hp).prime)⟩

theorem modulus_pos (h : ∀ p∈D,p.Prime) : 0 < modulus D := prod_pos fun p hp => (h p hp).pos

theorem tilted_product (D : Finset ℕ) (a t : ℝ) :
    a^#D * ((modulus D:ℝ)^t/modulus D) = ∏ p∈D,a*((p:ℝ)^t/p) := by
  induction D using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p D hp ih =>
    have h : modulus (insert p D) = p*modulus D := prod_insert hp
    rw [card_insert_of_notMem hp,h,prod_insert hp,←ih,pow_succ,Nat.cast_mul,
      mul_rpow (by positivity) (by positivity)]
    ring

/-- Interpolate the error of a multiple count between one and its entire main term. -/
theorem rankin_floor (hn : 0<N) (hm : 0<m) (ht : 0≤t) (ht' : t≤1) :
    |(↑(N/m:ℕ):ℝ)/N-1/(m:ℝ)| ≤ (m:ℝ)^t/m/(N:ℝ)^t := by
  have h₁ : (↑(N/m:ℕ):ℝ)*m ≤ N := by exact_mod_cast Nat.div_mul_le_self N m
  have h₂ : (N:ℝ) < m*((↑(N/m:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ N hm
  have h : (↑(N/m:ℕ):ℝ)/N ≤ 1/(m:ℝ) := by field_simp;linarith
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  have he : (m:ℝ)^t/m/(N:ℝ)^t = ((m:ℝ)/N)^t/m := by
    rw [div_rpow (by positivity) (by positivity)]
    ring
  rw [he]
  rcases le_total m N with hl|hl
  · have hd : (m:ℝ)/N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity)
    have hh := Real.rpow_le_rpow_of_exponent_ge (by positivity) hd ht'
    rw [Real.rpow_one] at hh
    apply le_trans _ (div_le_div_of_nonneg_right hh (Nat.cast_nonneg m))
    field_simp
    linarith
  have hd : (1:ℝ)≤(m:ℝ)/N := (one_le_div (by positivity)).mpr (by exact_mod_cast hl)
  apply le_trans _ (div_le_div_of_nonneg_right (Real.one_le_rpow hd ht) (Nat.cast_nonneg m))
  linarith [show 0≤(↑(N/m:ℕ):ℝ)/N by positivity]

/-- Simultaneous control of all squarefree divisors, including those larger than the sample. -/
theorem rankin_sum (hn : 0<N) (hp : ∀ p∈P,p.Prime) (ha : 0≤a) (ht : 0≤t) (ht' : t≤1) :
    ∑ D∈P.powerset,a^#D * |(↑(N/modulus D:ℕ):ℝ)/N-1/(modulus D:ℝ)| ≤
      exp (a*tilted P t)/(N:ℝ)^t := by
  have he := Real.prod_one_add_le_exp_sum P (f:=fun p : ℕ => a*((p:ℝ)^t/p)) (fun _ => by positivity)
  rw [prod_one_add,←mul_sum] at he
  apply le_trans _ (div_le_div_of_nonneg_right he (by positivity))
  rw [Finset.sum_div]
  refine sum_le_sum fun D h => ?_
  have hD := modulus_pos (D:=D) (fun p h' => hp p (mem_powerset.mp h h'))
  rw [←tilted_product,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (rankin_floor hn hD ht ht') (by positivity)

theorem tilted_le (hm : ∀ p∈P,t*log p≤C) (hp : ∀ p∈P,p.Prime) :
    tilted P t ≤ exp C * reciprocalMass P := by
  unfold tilted reciprocalMass
  rw [mul_sum]
  refine sum_le_sum fun p h => ?_
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (hp p h).pos),mul_comm (log _),←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (hm p h)) (by positivity)

end
end JointSmoothness
end
