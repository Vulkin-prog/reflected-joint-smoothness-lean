module

public import JointSmoothness.BasisData
public import JointSmoothness.Occupancy

/-! # A marking rule with inactive colours -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {k s : ℕ} {θ : ℝ}

theorem thin_full (θ : ℝ) (a : Fin k → Fin s) : thinned θ univ a=weight θ a := by
  rfl

theorem partial_all (θ : ℝ) (t : Finset (Fin s)) (a : Fin k → Fin s) :
    partialWeight θ t t a=thinned θ t a :=
  prod_congr rfl fun j hj => by simp [value,hj]

theorem next_mark (θ : ℝ) (n : ℕ) :
    mark θ (n+1)=θ*mark θ n+θ^n := by
  cases n with
  | zero => simp [mark]
  | succ n =>
    simp only [mark,Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,pow_succ]
    ring

theorem prepend_other (θ : ℝ) (u : Finset (Fin s)) (a : Fin k → Fin s)
    {b j : Fin s} (h : b≠j) :
    value θ u (Fin.cons b a : Fin (k+1) → Fin s) j=value θ u a j := by
  simp [value,prepend,h]

/-- One additional object either multiplies the old value by its
damping, or plays the distinguished role in its colour. -/
theorem prepend_weight (θ : ℝ) {t u : Finset (Fin s)} (hu : u⊆t)
    (a : Fin k → Fin s) (b : Fin s) :
    partialWeight θ t u (Fin.cons b a : Fin (k+1) → Fin s) =
      (if b∈t then θ else 1)*partialWeight θ t u a +
      if b∈u then partialWeight θ t (u.erase b) a else 0 := by
  by_cases hb : b∈t
  · have he : (∏ j∈t.erase b,value θ u (Fin.cons b a : Fin (k+1) → Fin s) j) =
        ∏ j∈t.erase b,value θ u a j :=
      prod_congr rfl fun _ hj => prepend_other _ _ _ (mem_erase.mp hj).1.symm
    have he' : (∏ j∈t.erase b,value θ (u.erase b) a j) =
        ∏ j∈t.erase b,value θ u a j :=
      prod_congr rfl fun _ hj => by simp [value,(mem_erase.mp hj).1]
    unfold partialWeight
    rw [ite_eq_left hb,←mul_prod_erase _ _ hb,←mul_prod_erase t (value θ u a) hb,
      ←mul_prod_erase t (value θ (u.erase b) a) hb,he,he']
    by_cases hb' : b∈u
    · simp only [ite_eq_left hb',value,mem_erase,ne_eq,not_true_eq_false,false_and,
        ite_false,prepend,ite_true,next_mark]
      ring
    simp only [ite_eq_right hb',value,prepend,ite_true,pow_succ]
    ring
  rw [ite_eq_right hb,ite_eq_right (mt (fun h => hu h) hb),one_mul,add_zero]
  exact prod_congr rfl fun j hj => prepend_other _ _ _ fun h => hb (h ▸ hj)

end
end JointSmoothness
end
