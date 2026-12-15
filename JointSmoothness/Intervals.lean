module

public import JointSmoothness.Samples

/-! # Uniform interval transfer in a real normed vector space -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
@[expose] public section

open scoped ContDiff
variable {N K : ℕ} {a b c d δ ε C : ℝ} {f : ℝ → ℝ} {I : Set ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type}

/-- A fixed collection of at most (K+1)² tests gives an eventual absolute tolerance. -/
theorem interval_mesh {h : ℕ → ι → ℕ → V} {v : ℕ → ι → V}
    (hh : ∀ᶠ N in atTop,∀ j, (∀ n∈Ioo 0 N, ‖h N j n‖ ≤ C) ∧ ‖v N j‖ ≤ C)
    (hs : smoothArrays h v) (hk : 0<K) :
    ∀ᶠ N in atTop,∀ j a b I,between a b I →
      dist (sample N (h N j) (I.indicator 1)) ((b-a) • v N j) ≤ (1+10*C)/K := by
  obtain ⟨g,hg,hi⟩ := finite_tests hk
  have he : (0:ℝ)<1/K := by positivity
  have hu : ∀ᶠ N in atTop, ∀ l,∀ j,dist (sample N (h N j) (g l)) (area (g l) • v N j) ≤ 1/(K:ℝ) :=
    eventually_all.mpr fun l => hs _ (hg l) _ he
  have ha : ∀ᶠ N in atTop, ∀ l,area (g l)-1/(K:ℝ) ≤ discrete N (g l) := by
    apply eventually_all.mpr
    exact fun l => (discrete_limit (hg l)).eventually
      (le_mem_nhds (sub_lt_self _ he))
  filter_upwards [hu,ha,hh,eventually_ge_atTop K] with N h₁ h₂ h₃ h₄
  intro j a b I hI
  obtain ⟨l,_,hl,hb,hb'⟩ := hi _ _ _ hI
  apply (sample_error (hk.trans_le h₄) hI (h₃ j).1 (h₃ j).2 hl hb hb' (h₂ l) (h₁ l j)).trans
  have ht := one_div_le_one_div_of_le (show (0:ℝ)<K by positivity) (Nat.cast_le.mpr h₄)
  have hp := (norm_nonneg _).trans (h₃ j).2
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl ht) hp))
  exact le_of_eq (by ring)

/-- Lemma 4.3 for real normed vector spaces, in particular complex arrays. The bound is
eventual, the parameters are arbitrary, and the error is simultaneous over all intervals. -/
theorem intervals {h : ℕ → ι → ℕ → V} {v : ℕ → ι → V}
    (hh : ∀ᶠ N in atTop,∀ j, (∀ n∈Ioo 0 N, ‖h N j n‖ ≤ C) ∧ ‖v N j‖ ≤ C)
    (hs : smoothArrays h v) : intervalArrays h v := by
  intro ε hε
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_natCast_atTop_atTop.const_div_atTop (1+10*C)).eventually (gt_mem_nhds hε))).exists
  filter_upwards [interval_mesh hh hs hk] with N hn
  exact fun j a b I hi => (hn j a b I hi).trans hk'.le

end
end JointSmoothness
end
