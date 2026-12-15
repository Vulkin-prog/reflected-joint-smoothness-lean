module

public import JointSmoothness.SquareTail

/-! # Uniform discrepancy on every initial segment -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
@[expose] public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}

theorem finite_prefix (N z X : ℕ) :
    |(resHits X (safe N z.primesLE):ℝ)-X*density N z| ≤ (period z.primesLE:ℝ)+2 := by
  cases X with
  | zero => simp [resHits];positivity
  | succ X =>
    have h : ∀ p∈z.primesLE,p.Prime := fun _ hp => Nat.prime_of_mem_primesLE hp
    have he := periodic_error (period_pos h) (safe_period N z.primesLE) X
    rw [period_fraction N h] at he
    change |(resHits (X+1) (safe N z.primesLE):ℝ)-X*density N z| ≤ _ at he
    rw [abs_le] at *
    rw [Nat.cast_succ]
    constructor <;> linarith [density_pos N z,density_le N z]

/-- Discrepancy for the actual squarefree test, uniformly in both endpoints and the total. -/
theorem prefix_error (h : X≤N) (hz : 2≤z) :
    |(resHits X (pairFree N):ℝ)-X*singular N| ≤ (period z.primesLE:ℝ)+2+4*N/(z:ℝ) := by
  have h₁ := finite_prefix N z X
  have h₂ := excess h hz
  have h₃ := mul_le_mul_of_nonneg_left (product_error N (show 0<z by omega)) (Nat.cast_nonneg X)
  have h₄ := mul_le_mul_of_nonneg_right (show (X:ℝ)≤N by exact_mod_cast h)
    (by positivity : (0:ℝ)≤2/(z:ℝ))
  rw [← abs_of_nonneg (Nat.cast_nonneg X (α:=ℝ)), ← abs_mul] at h₃
  rw [abs_of_nonneg (Nat.cast_nonneg X (α:=ℝ))] at h₃
  rw [abs_le] at *
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith

theorem moebius_pair (N n : ℕ) :
    (ArithmeticFunction.moebius n:ℝ)^2*(ArithmeticFunction.moebius (N-n):ℝ)^2 =
      if pairFree N n then 1 else 0 := by
  rw [←Int.cast_pow,←Int.cast_pow,ArithmeticFunction.moebius_sq,ArithmeticFunction.moebius_sq]
  by_cases h : Squarefree n <;> by_cases h' : Squarefree (N-n) <;> simp [pairFree,h,h']

theorem prefix_weight (h : X≤N) (hz : 2≤z) :
    |∑ n∈range X, ((ArithmeticFunction.moebius n:ℝ)^2*
        (ArithmeticFunction.moebius (N-n):ℝ)^2-singular N)| ≤ (period z.primesLE:ℝ)+2+4*N/(z:ℝ) := by
  simp only [sum_sub_distrib, moebius_pair,sum_boole,sum_const,card_range,nsmul_eq_mul]
  exact prefix_error h hz

end
end JointSmoothness
end
