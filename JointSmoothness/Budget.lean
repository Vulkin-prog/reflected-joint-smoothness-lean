module

public import JointSmoothness.BasisData
public import JointSmoothness.SmallPart

/-! # Finite exceptional-prime budgets -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}
variable {u : ℕ → ℤ} {B b C : ℝ}

theorem error_cover (hu : ordinary u) (hB : 0≤B) (N : ℕ) :
    errors u B N ⊆ strikes N (badPrimes u B N) id ∪ squareTail N ⌊B⌋₊ := by
  intro n hn
  obtain ⟨h,h'⟩ := mem_filter.mp hn
  obtain ⟨hl,hr⟩ := mem_Ioc.mp h
  by_contra he
  apply h'
  apply local_correction hu hl
  intro p hp hb hd
  constructor
  · by_contra hf
    apply he
    have hk := (Nat.le_of_dvd hl hd).trans hr
    exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hk,hp⟩,hb,hf⟩,mem_filter.mpr ⟨h,hd⟩⟩)
  exact fun hs => he (mem_union_right _ (tail_mem hl hr ((Nat.floor_lt hB).mpr hb) hs))

theorem budget_cost (hB : 0<B) (hb : b≤1) (u : ℕ → ℤ) (N : ℕ) :
    ∑ p∈badPrimes u B N,1/(p:ℝ) ≤
      B^(b-1) * ∑ p∈badPrimes u B N,(p:ℝ)^(-b) := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have h := (mem_filter.mp hp).2.1
  have hl := hB.trans h
  have ht := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hB h.le (sub_nonpos.mpr hb))
    (Real.rpow_nonneg hl.le (-b))
  rw [←Real.rpow_add hl,show b-1 + -b = -1 by ring,Real.rpow_neg_one,←one_div] at ht
  exact ht

/-- Finite-range strengthening of Lemma 8.4. No bound on the prime powers or on the signs is needed. -/
theorem error_budget (hu : ordinary u) (hB : 1≤B) (hb : b≤1)
    (hc : ∑ p∈badPrimes u B N,(p:ℝ)^(-b) ≤ C) :
    (#(errors u B N):ℝ) ≤ N*(C*B^(b-1)+1/(⌊B⌋₊:ℝ)) := by
  have hl : 0<B := by linarith
  have h₁ := (budget_cost hl hb u N).trans
    (mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hl.le _))
  have h₂ := (strikes_bound N (badPrimes u B N) id).trans
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
  have h₃ := square_bound (Nat.floor_pos.mpr hB) N
  apply le_trans (Nat.cast_le.mpr ((card_le_card (error_cover hu hl.le N)).trans
    (card_union_le _ _)))
  rw [Nat.cast_add]
  exact (add_le_add h₂ h₃).trans (by exact le_of_eq (by ring))

/-- The published bound with a real cutoff and the exception count on the open interval. -/
theorem prime_budget (hu : ordinary u) (hB : 1<B) (hb : b<1)
    (hc : ∑ p∈N.primesLE with u p ≠ -1,(p:ℝ)^(-b) ≤ C) :
    (#{n∈Ioo 0 N | u n ≠ corrected u B n}:ℝ) ≤ N*(C*B^(b-1)+1/(B-1)) := by
  have h₁ : ∑ p∈badPrimes u B N,(p:ℝ)^(-b) ≤ C := by
    apply le_trans _ hc
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro p hp
    obtain ⟨h,_,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h,h'⟩
  have ht : {n∈Ioo 0 N | u n ≠ corrected u B n} ⊆ errors u B N := by
    intro n hn
    obtain ⟨h,h'⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨Ioo_subset_Ioc_self h,h'⟩
  apply ((Nat.cast_le.mpr (card_le_card ht)).trans (error_budget hu hB.le hb.le h₁)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add_right
  exact one_div_le_one_div_of_le (sub_pos.mpr hB) (by linarith [Nat.lt_floor_add_one B])

end
end JointSmoothness
end
