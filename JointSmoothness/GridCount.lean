module

public import JointSmoothness.BasisData
public import JointSmoothness.Bumps

/-! # Uniform grid counts with arbitrary endpoint conventions -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

open scoped ContDiff
variable {N K : ℕ} {a b c d δ ε C : ℝ} {f : ℝ → ℝ} {I : Set ℝ}

theorem discrete_upper (hn : 0<N) (hi : between a b I) :
    discrete N (I.indicator 1) ≤ b-a+1/(N:ℝ) := by
  let S := (Ioo 0 N).filter fun n : ℕ => (n:ℝ)/N∈I
  have hs : S ⊆ Icc ⌈a*N⌉₊ ⌊b*N⌋₊ := by
    intro n h
    have h' := hi.2.2.2.2 (mem_filter.mp h).2
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr ((le_div_iff₀ (by positivity : (0:ℝ)<N)).mp h'.1),
      Nat.le_floor ((div_le_iff₀ (by positivity : (0:ℝ)<N)).mp h'.2)⟩
  have hcard : (#S:ℝ) ≤ (b-a)*N+1 := by
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    rw [Nat.card_Icc]
    have ha := hi.1
    have hb := hi.1.trans hi.2.1
    rcases le_total ⌈a*N⌉₊ (⌊b*N⌋₊+1) with h|h
    · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
      linarith [Nat.le_ceil (a*N),Nat.floor_le (show 0≤b*N by positivity)]
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hi.2.1) (by positivity)) zero_le_one
  unfold discrete
  simp only [Set.indicator,Pi.one_apply,sum_boole]
  change (#S:ℝ)/N≤_
  rw [div_le_iff₀ (by positivity : (0:ℝ)<N),add_mul,div_mul_cancel₀ _ (by positivity : (N:ℝ)≠0)]
  exact hcard

theorem discrete_limit (hf : interiorTest f) :
    Tendsto (fun N => discrete N f) atTop (𝓝 (area f)) := by
  have hc : ContDiffOn ℝ 1 f (Set.Icc 0 1) :=
    (hf.1.of_le (by simp : (1:ℕ∞ω)≤∞)).contDiffOn
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hz : f 0=0 := by
    by_contra h
    exact (lt_irrefl _) (hf.2.2 (subset_tsupport f (show (0:ℝ)∈Function.support f from h))).1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_const_nhds.squeeze' (tendsto_natCast_atTop_atTop.const_div_atTop (K:ℝ))
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with N hn
  have he : ∑ n∈Ioo 0 N,f (n/N) = ∑ n∈range N,f (n/N) := by
    apply sum_subset (fun n h => mem_range.mpr (mem_Ioo.mp h).2)
    intro n hn hh
    have h : n=0 := Nat.eq_zero_of_not_pos fun e => hh (mem_Ioo.mpr ⟨e,mem_range.mp hn⟩)
    simp [h,hz]
  rw [Real.norm_eq_abs,abs_sub_comm,discrete,he]
  exact grid_integral hn hK

end
end JointSmoothness
end
