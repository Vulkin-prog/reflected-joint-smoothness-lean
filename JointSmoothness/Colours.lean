module

public import JointSmoothness.BasisData

/-! # Occupancy moments of any subfamily of colours -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {k s : ℕ} {θ : ℝ}

theorem total_hits (a : Fin k → Fin s) : ∑ j,hits a j=k := by
  simp [hits, sum_card_fiberwise_eq_card_filter]

theorem prepend (a : Fin k → Fin s) (b j : Fin s) :
    hits (Fin.cons b a : Fin (k+1) → Fin s) j=hits a j+if b=j then 1 else 0 := by
  simpa [hits, Fin.sum_univ_succ, sum_boole,add_comm] using
    (Fin.sum_univ_succ fun i => if (Fin.cons b a : Fin (k+1) → Fin s) i=j then (1:ℕ) else 0)

theorem prepend_row (a : Fin k → Fin s) (b : Fin s) (t : Finset (Fin s)) :
    (∏ j∈t,hits (Fin.cons b a : Fin (k+1) → Fin s) j) =
    (∏ j∈t,hits a j) + if b∈t then ∏ j∈t.erase b,hits a j else 0 := by
  by_cases hb : b∈t
  · rw [←mul_prod_erase _ _ hb,←mul_prod_erase t (hits a) hb,ite_eq_left hb,prepend,ite_eq_left rfl]
    have he : (∏ j∈t.erase b,hits (Fin.cons b a : Fin (k+1) → Fin s) j)=∏ j∈t.erase b,hits a j := by
      refine prod_congr rfl fun j hj => ?_
      rw [prepend,ite_eq_right (mem_erase.mp hj).1.symm,add_zero]
    rw [he,add_mul,one_mul]
  rw [ite_eq_right hb,add_zero]
  refine prod_congr rfl fun j hj => ?_
  rw [prepend,ite_eq_right (show b≠j from fun h => hb (h ▸ hj)),add_zero]

theorem total_succ (k : ℕ) (t : Finset (Fin s)) :
    total (k+1) t = s*total k t+∑ b∈t,total k (t.erase b) := by
  let e := Fin.consEquiv (n:=k) fun _ => Fin s
  unfold total
  rw [←e.sum_comp,Fintype.sum_prod_type]
  change (∑ b : Fin s,∑ a : Fin k → Fin s,∏ j∈t,hits (Fin.cons b a : Fin (k+1) → Fin s) j) = _
  simp_rw [prepend_row,sum_add_distrib,←ite_sum_zero]
  simp

end
end JointSmoothness
end
