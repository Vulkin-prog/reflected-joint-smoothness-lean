module

public import JointSmoothness.BasisData
public import JointSmoothness.Periodic
public import JointSmoothness.Layers

/-! # One forbidden residue or two -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {N z n m p M X : ℕ} {S : Finset ℕ}

theorem safe_range (h : n≤N) : passes N p n ↔ ¬p^2∣n ∧ ¬p^2∣N-n := by
  rw [passes,Nat.modEq_iff_dvd' h]

theorem passes_period (N p : ℕ) : periodic (p^2) (passes N p) := by
  intro n m he
  exact and_congr (not_congr (he.dvd_iff (dvd_refl _)))
    (not_congr ⟨fun h => he.symm.trans h,fun h => he.trans h⟩)

theorem safe_period (N : ℕ) (S : Finset ℕ) : periodic (period S) (safe N S) := by
  intro n m h
  exact forall_congr' fun p => forall_congr' fun hp =>
    passes_period N p n m (Nat.ModEq.of_dvd (dvd_prod_of_mem (fun p : ℕ => p^2) hp) h)

theorem period_pos (h : ∀ p∈S,p.Prime) : 0<period S :=
  prod_pos fun p hp => pow_pos (h p hp).pos _

theorem square_count (N : ℕ) (hp : p.Prime) :
    resHits (p^2) (passes N p)=p^2-forbidden N p := by
  have hn : 0<p^2 := pow_pos hp.pos _
  have he : {n∈range (p^2) | passes N p n} = range (p^2) \ {0,N%(p^2)} := by
    ext n
    by_cases h : n<p^2
    · have h₁ : p^2∣n ↔ n=0 := ⟨fun d => by
        by_contra hd
        exact h.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) d),by rintro rfl;exact dvd_zero _⟩
      rw [mem_filter]
      simp [passes,h,h₁,Nat.ModEq,Nat.mod_eq_of_lt h,not_or]
    simp [h]
  have ht : ({0,N%(p^2)} : Finset ℕ) ⊆ range (p^2) := by
    intro n h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact mem_range.mpr hn
    · exact mem_range.mpr (Nat.mod_lt _ hn)
  unfold resHits
  rw [he,card_sdiff_of_subset ht,card_range]
  by_cases h : p^2∣N
  · simp [forbidden,h,Nat.mod_eq_zero_of_dvd h]
  have hh : 0≠N%(p^2) := Ne.symm (mt Nat.dvd_of_mod_eq_zero h)
  simp [forbidden,h,hh]

theorem factor_count (N : ℕ) (hp : p.Prime) :
    (resHits (p^2) (passes N p):ℝ)/↑(p^2:ℕ)=factor N p := by
  have h : forbidden N p ≤ p^2 := by
    have h₂ := hp.two_le
    unfold forbidden
    split <;> nlinarith
  have := hp.pos
  rw [square_count N hp,Nat.cast_sub h,factor,Nat.cast_pow]
  field_simp

end
end JointSmoothness
end
