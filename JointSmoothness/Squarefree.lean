module

public import JointSmoothness.BasisData
public import JointSmoothness.Abel

/-! # Squarefree summands along the full sequence of totals -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}
variable {K : NNReal} {f : ℝ → ℝ} {D : ℝ}

/-- A bound uniform in the total, cutoff and Lipschitz test. -/
theorem effective_squarefree (hn : 0<N) (hz : 2≤z) (hf : LipschitzOnWith K f (Set.Icc 0 1)) :
    |weightedError f N| ≤ ((|f 0|+2*K)*((period z.primesLE:ℝ)+2)+K)/N +
      (4*(|f 0|+2*K))/(z:ℝ) := by
  let g (n : ℕ) := (ArithmeticFunction.moebius n:ℝ)^2*(ArithmeticFunction.moebius (N-n):ℝ)^2
  have he : ∑ n∈Ioo 0 N,f (n/N)*g n = ∑ n∈range N,f (n/N)*g n := by
    apply sum_subset (fun n h => mem_range.mpr (mem_Ioo.mp h).2)
    intro n hn hh
    have h : n=0 := Nat.eq_zero_of_not_pos fun e => hh (mem_Ioo.mpr ⟨e,mem_range.mp hn⟩)
    simp [g,h]
  have h₁ := abel_weight hn hf (fun n => g n-singular N) (fun _ h => prefix_weight h hz)
  have h₂ := grid_integral hn hf
  have h₃ : |singular N| ≤ 1 := by
    obtain ⟨ha,hb⟩ := product_positive N
    rw [abs_le]; constructor <;> linarith
  unfold weightedError
  rw [he]
  let I := ∫ t in (0:ℝ)..1,f t
  let R := (∑ i∈range N,f (i/N))/N
  have hs : |singular N * (I - R)| ≤ (K:ℝ)/N := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₃).trans h₂
  have h₄ := div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg N)
  rw [←abs_of_nonneg (Nat.cast_nonneg N (α:=ℝ)), ←abs_div] at h₄
  rw [abs_of_nonneg (Nat.cast_nonneg N (α:=ℝ))] at h₄
  have hid : (∑ n∈range N,f (n/N)*g n)/N - singular N * I =
      (∑ n∈range N,f (n/N)*(g n-singular N))/N - singular N*(I-R) := by
    simp only [R,mul_sub,sum_sub_distrib,←sum_mul]
    ring
  rw [hid]
  apply (abs_sub _ _).trans
  apply (add_le_add h₄ hs).trans
  exact le_of_eq (by
    have : 0<z := by omega
    field_simp
    ring)

/-- Lemma 8.2 with the compact support and differentiability assumptions removed. -/
theorem lipschitz_squarefree (hf : LipschitzOnWith K f (Set.Icc 0 1)) :
    Tendsto (weightedError f) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨z,hz,he⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_natCast_atTop_atTop.const_div_atTop (4*(|f 0|+2*K))).eventually
      (gt_mem_nhds (half_pos hε)))).exists
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.const_div_atTop
      ((|f 0|+2*K)*((period z.primesLE:ℝ)+2)+K)).eventually (gt_mem_nhds (half_pos hε))]
    with N hN hh
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (effective_squarefree hN hz hf)
    ((add_lt_add hh he).trans_eq (add_halves ε))

/-- Weighted squarefree density of two reflected summands, for every C¹ weight. -/
theorem squarefree_total (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    Tendsto (weightedError f) atTop (𝓝 0) := by
  obtain ⟨_,hl⟩ := hf.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact lipschitz_squarefree hl

end
end JointSmoothness
end
