module

public import JointSmoothness.BasisData
public import JointSmoothness.Density

/-! # Union costs, with separate control of the two ends of a reflection -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}

theorem strikes_bound (N : ℕ) (S : Finset ℕ) (d : ℕ → ℕ) :
    (#(strikes N S d):ℝ) ≤ N * ∑ p∈S,1/(d p:ℝ) := by
  unfold strikes
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [Nat.Ioc_filter_dvd_card_eq_div,← mul_div_assoc,mul_one]
  exact Nat.cast_div_le

theorem square_sum (hz : 0<z) (N : ℕ) :
    ∑ p∈Ioc z N,1/(p:ℝ)^2 ≤ 1/(z:ℝ) := by
  rcases le_total N z with h|h
  · rw [Ioc_eq_empty_of_le h,sum_empty];positivity
  refine le_trans (b:=1/(z:ℝ)-1/(N:ℝ)) ?_ (sub_le_self _ (by positivity))
  induction N,h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm,Nat.cast_add,Nat.cast_one]
    linarith [telescoping_square (hz.trans_le hm)]

theorem square_bound (hz : 0<z) (N : ℕ) : (#(squareTail N z):ℝ) ≤ N/(z:ℝ) := by
  refine (strikes_bound N (Ioc z N) (fun k => k^2)).trans ?_
  simp only [Nat.cast_pow]
  simpa only [← mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left (square_sum hz N) (Nat.cast_nonneg N)

theorem tail_mem (hn : 0<n) (hn' : n≤N) (hp : z<p) (hd : p^2∣n) :
    n∈squareTail N z := by
  have hd' : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 2≠0)) hd
  exact mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨hp,(Nat.le_of_dvd hn hd').trans hn'⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn,hn'⟩,hd⟩⟩

theorem no_tail (hn : 0<n) (hn' : n≤N) (h : n∉squareTail N z)
    (hs : ∀ p∈z.primesLE, ¬p^2∣n) : Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  rw [←sq] at hd
  exact (le_or_gt p z).elim (fun hl => hs p (Nat.mem_primesLE.mpr ⟨hl,hp⟩) hd)
    (fun hl => h (tail_mem hn hn' hl hd))

theorem safe_superset (h : n≤N) (z : ℕ) (ha : pairFree N n) : safe N z.primesLE n := by
  intro p hp
  have h₁ := Nat.squarefree_iff_prime_squarefree.mp ha.1 p (Nat.prime_of_mem_primesLE hp)
  have h₂ := Nat.squarefree_iff_prime_squarefree.mp ha.2 p (Nat.prime_of_mem_primesLE hp)
  rw [safe_range h,sq]
  exact ⟨h₁,h₂⟩

theorem safe_complete (h : n<N) (hz : 2≤z) (ha : safe N z.primesLE n)
    (hl : n∉squareTail N z) (hr : N-n∉squareTail N z) : pairFree N n := by
  have hf (p : ℕ) (hp : p∈z.primesLE) := (safe_range h.le).mp (ha p hp)
  have hn : 0<n := Nat.pos_of_ne_zero fun he =>
    (hf _ (Nat.mem_primesLE.mpr ⟨hz,Nat.prime_two⟩)).1 (he ▸ dvd_zero _)
  exact ⟨no_tail hn h.le hl (fun p hp => (hf p hp).1),
    no_tail (Nat.sub_pos_of_lt h) (Nat.sub_le N n) hr (fun p hp => (hf p hp).2)⟩

theorem excess (hx : X≤N) (hz : 2≤z) :
    |(resHits X (safe N z.primesLE):ℝ) - resHits X (pairFree N)| ≤ 2*N/(z:ℝ) := by
  let s := {n∈range X | safe N z.primesLE n}
  let t := {n∈range X | pairFree N n}
  let r := squareTail N z
  have ht : t ⊆ s := by
    intro n hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨ha,safe_superset ((mem_range.mp ha).le.trans hx) z hb⟩
  have hc : s \ t ⊆ r ∪ r.image (N-·) := by
    intro n hn
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hn
    obtain ⟨hk,hk'⟩ := mem_filter.mp ha
    have hl := (mem_range.mp hk).trans_le hx
    apply mem_union.mpr
    by_cases hr : n∈r
    · exact Or.inl hr
    refine Or.inr (mem_image.mpr ⟨N-n,?_,Nat.sub_sub_self hl.le⟩)
    exact by_contra fun hr' => hb (mem_filter.mpr ⟨hk,safe_complete hl hz hk' hr hr'⟩)
  have hu : #(s\t) ≤ #r+#r := (card_le_card hc).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  change |(#s:ℝ)-#t|≤_
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card ht))),
    ←Nat.cast_sub (card_le_card ht),←card_sdiff_of_subset ht]
  refine (Nat.cast_le.mpr hu).trans ?_
  have hl : (#r:ℝ) ≤ N/(z:ℝ) := square_bound (by omega) N
  rw [Nat.cast_add,mul_div_assoc]
  linarith

end
end JointSmoothness
end
