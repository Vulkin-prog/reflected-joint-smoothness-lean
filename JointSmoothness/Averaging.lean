module

public import JointSmoothness.Blocks

/-! # Interchanging original and coloured sums -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
@[expose] public section

variable {Ω ι : Type} [Fintype Ω]

theorem mean_sum (P : Finset ι) (w : Ω → ι → ℝ) :
    uniformMean (fun a => ∑ i∈P,w a i)=∑ i∈P,uniformMean (fun a => w a i) := by
  unfold uniformMean
  rw [sum_comm]
  simp_rw [div_eq_mul_inv,sum_mul]

theorem abs_mean [Nonempty Ω] {f : Ω → ℝ} {C : ℝ} (h : ∀ a,|f a|≤C) :
    |uniformMean f|≤C := by
  rw [uniformMean,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card Ω)),
    div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => h a).trans
    (by simp [mul_comm]))

theorem mean_bound [Nonempty Ω] {f : Ω → ℝ} {E M : ℝ} (hE : 0≤E)
    (bad : Finset Ω) (good : ∀ a, a∉bad → |f a| ≤ E)
    (all : ∀ a,|f a|≤M) :
    |uniformMean f| ≤ E + bad.card / (Fintype.card Ω:ℝ)*M := by
  have h : ∑ a,|f a|≤ (∑ _a : Ω,E)+(∑ _a ∈ bad,M) := by
    have hb : ∑ _a ∈ bad,M=∑ a : Ω,if a∈bad then M else 0 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    rw [hb,←sum_add_distrib]
    apply sum_le_sum
    intro a _
    split
    · exact (all a).trans (le_add_of_nonneg_left hE)
    · rw [add_zero]
      apply good a
      assumption
  rw [uniformMean,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card Ω)),
    div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply h.trans
  rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  have hq : (0:ℝ)<Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  field_simp
  exact le_rfl

/-- Exact deweighting on retained points. Exceptional points are
charged with the actual mean discrepancy. -/
theorem remove_average [Nonempty Ω] (P : Finset ι)
    (f : ι → ℝ) (w : Ω → ι → ℝ) (r : ι → ℝ)
    {E M : ℝ} (hE : 0≤E) (bad : Finset Ω)
    (good : ∀ a, a∉bad → |∑ i∈P,w a i|≤E)
    (all : ∀ a, |∑ i∈P,w a i|≤M)
    (cost : ∀ i∈P,|f i-uniformMean (fun a => w a i)|≤r i) :
    |∑ i∈P,f i| ≤ E+bad.card/(Fintype.card Ω:ℝ)*M+∑ i∈P,r i := by
  have h := mean_bound (f:=fun a => ∑ i∈P,w a i) hE bad good all
  rw [mean_sum] at h
  let Z := ∑ i∈P,uniformMean (fun a => w a i)
  calc
    _ = |Z+((∑ i∈P,f i)-Z)| := by rw [add_sub_cancel]
    _ ≤ |Z|+|(∑ i∈P,f i)-Z| := abs_add_le _ _
    _ ≤ _ := add_le_add h (by
      unfold Z
      rw [←sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum cost))

end
end JointSmoothness
end
