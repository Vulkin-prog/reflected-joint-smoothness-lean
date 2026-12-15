module

public import JointSmoothness.BasisData
public import JointSmoothness.Mesh

/-! # A finite family of interior weights for arbitrary moving intervals -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

open scoped ContDiff
variable {N K : ℕ} {a b c d δ ε C : ℝ} {f : ℝ → ℝ} {I : Set ℝ}

theorem trim (ha : 0≤a) (hb : b≤1) (hd : 0<δ) :
    ∃ f : ℝ → ℝ, interiorTest f ∧ 0≤f ∧ f ≤ (Set.Ioo a b).indicator 1 ∧
      b-a-2*δ ≤ area f ∧ area f ≤ max (b-a) 0 := by
  by_cases h : a+δ≤b-δ
  · obtain ⟨g,hg,hc,hs,h₁,h₂,h₃⟩ := Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo
      (show a<a+δ by linarith) h (show b-δ<b by linarith)
    have ht := hs.trans (Set.Ioo_subset_Ioo ha hb)
    have he : area g = ∫ x,g x := by
      rw [area,intervalIntegral.integral_of_le zero_le_one]
      apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      by_contra hn
      have h' := ht (subset_tsupport g (show x∈Function.support g from hn))
      exact hx ⟨h'.1,h'.2.le⟩
    refine ⟨g,⟨hg,hc,ht⟩,fun x => ?_,h₂,?_,?_⟩
    · exact (Set.indicator_nonneg (fun _ _ => zero_le_one) x).trans (h₁ x)
    · linarith [h₃.1]
    · exact he.le.trans (h₃.2.trans (le_max_left _ _))
  refine ⟨0,⟨contDiff_const,?_,?_⟩,le_rfl,?_,?_,?_⟩
  · simp [HasCompactSupport]
  · simp
  · exact Set.indicator_nonneg fun _ _ => zero_le_one
  · simp [area];linarith
  · simp [area]

theorem grid_unit (hk : 0<K) (j : Fin (K+1)) :
    gridPoint j ∈ Set.Icc (0:ℝ) 1 := grid_mem hk (Nat.le_of_lt_succ j.isLt)

theorem brackets (hk : 0<K) (hi : between a b I) :
    ∃ j l : Fin (K+1), a≤gridPoint j ∧ gridPoint l≤b ∧
      b-a-2/(K:ℝ) ≤ gridPoint l-gridPoint j := by
  obtain ⟨ha,hab,hb,_⟩ := hi
  have h₁ : ⌈a*K⌉₊≤K := Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) (hab.trans hb))
  have h₂ : ⌊b*K⌋₊≤K := Nat.cast_le.mp ((Nat.floor_le (mul_nonneg (ha.trans hab)
    (Nat.cast_nonneg K))).trans (mul_le_of_le_one_left (by positivity) hb))
  refine ⟨⟨_,Nat.lt_succ_of_le h₁⟩,⟨_,Nat.lt_succ_of_le h₂⟩,?_,?_,?_⟩
  · exact (le_div_iff₀ (by positivity : (0:ℝ)<K)).mpr (Nat.le_ceil _)
  · exact (div_le_iff₀ (by positivity : (0:ℝ)<K)).mpr
      (Nat.floor_le (mul_nonneg (ha.trans hab) (by positivity)))
  · dsimp [gridPoint]
    field_simp
    linarith [Nat.ceil_lt_add_one (show 0≤a*K by positivity),Nat.lt_floor_add_one (b*K)]

/-- A finite collection of lower tests with area loss at most four mesh widths. -/
theorem finite_tests (hk : 0<K) :
    ∃ g : (Fin (K+1) × Fin (K+1)) → ℝ → ℝ,
      (∀ j,interiorTest (g j)) ∧
      ∀ a b I,between a b I → ∃ j,0≤g j ∧ g j ≤ I.indicator 1 ∧
        b-a-4/(K:ℝ) ≤ area (g j) ∧ area (g j)≤b-a := by
  have h (j : Fin (K+1) × Fin (K+1)) :=
    trim (grid_unit hk j.1).1 (grid_unit hk j.2).2 (by positivity : (0:ℝ)<1/K)
  choose g hg hl hu h₁ h₂ using h
  refine ⟨g,hg,?_⟩
  intro a b I hi
  obtain ⟨j,l,hj,hl',he⟩ := brackets hk hi
  refine ⟨(j,l),hl _,(hu _).trans (Set.indicator_le_indicator_of_subset
    ((Set.Ioo_subset_Ioo hj hl').trans hi.2.2.2.1) zero_le_one),?_,?_⟩
  · have ha := h₁ (j,l)
    dsimp only at ha
    simp only [div_eq_mul_inv] at ha he ⊢
    linarith
  · apply (h₂ _).trans
    exact max_le (sub_le_sub hl' hj) (sub_nonneg.mpr hi.2.1)

end
end JointSmoothness
end
