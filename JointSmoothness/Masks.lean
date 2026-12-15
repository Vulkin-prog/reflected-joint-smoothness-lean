module

public import JointSmoothness.BasisData
public import JointSmoothness.States

/-! # An absolute error for all sixteen sign and smoothness states -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {ι : Type} {U : Finset ι} {x a y b : ι → Bool} {w : ι → ℝ} {r u E : ℝ}

/-- A finite version of Lemma 8.1, allowing different smoothness densities at the two sites. -/
theorem sixteen (h : moments U w x a y b r u E) (hr : r∈Set.Icc (0:ℝ) 1)
    (i σ j τ : Bool) :
    |(∑ n∈U,w n * state i σ (x n) (a n) * state j τ (y n) (b n)) -
      chance i r * chance j u / 4 * (∑ n∈U,w n)| ≤ 15/4*E := by
  have ht (l : Fin 3) :
      |∑ n∈U,(w n * state j τ (y n) (b n)) * source r (x n) (a n) l|≤2*E := by
    have he := terminal_site j τ (h.1 l)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    simp_rw [mul_right_comm (w _) (state _ _ _ _) (source _ _ _ _)]
    linarith
  have h₁ := one_site i σ ht
  have h₂ := one_site j τ h.2
  have h₀ : |chance i r|≤1 := by
    have ⟨hl,hu⟩ := hr
    cases i <;> norm_num [chance,abs_le] <;> constructor <;> linarith
  have h₃ := (mul_le_of_le_one_left (abs_nonneg _) h₀).trans h₂
  rw [←abs_mul,abs_le] at h₃
  rw [abs_le] at h₁ ⊢
  simp_rw [mul_right_comm (w _) (state j τ _ _) (state i σ _ _)] at h₁
  constructor <;> linarith

/-- Uniform convergence for the whole finite law, with arbitrary changing real weights
and two moving target parameters. -/
theorem masked_limit {U : ℕ → Finset ι} {w : ℕ → ι → ℝ}
    {x a y b : ℕ → ι → Bool} {r u E : ℕ → ℝ}
    (h : ∀ᶠ N in atTop,moments (U N) (w N) (x N) (a N) (y N) (b N) (r N) (u N) (E N))
    (hr : ∀ᶠ N in atTop, r N∈Set.Icc (0:ℝ) 1) (he : Tendsto E atTop (𝓝 0))
    (i σ j τ : ℕ → Bool) :
    Tendsto (fun N => (∑ n∈U N,w N n * state (i N) (σ N) (x N n) (a N n) *
      state (j N) (τ N) (y N n) (b N n)) - chance (i N) (r N) * chance (j N) (u N) / 4 *
        (∑ n∈U N,w N n)) atTop (𝓝 0) := by
  have ht := he.const_mul (15/4)
  rw [mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [h,hr] with N hl hp
  rw [sub_zero,Real.norm_eq_abs]
  exact sixteen hl hp _ _ _ _

end
end JointSmoothness
end
