module

public import JointSmoothness.BasisData
public import JointSmoothness.Objects

/-! # Two independent blocks and one common colouring per block -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {α β : Type} [Fintype α] [Fintype β] {s z : ℕ}

/-- The two-block identity extends (3.6) to inactive colours and
all reflected pairs, with no squarefree condition on the numbers.
Here the occupancy formula uses distinct objects. -/
theorem blocks {p : α → ℕ} {q' : β → ℕ} {u v : ℕ}
    (hp : ∀ i,¬p i∣u+v) (hq : ∀ j,¬q' j∣u+v)
    (θ : ℝ) (hs : 0<s) (hz : 0<z) (t : Finset (Fin s)) (r : Finset (Fin z)) :
    uniformMean (fun a : (α → Fin s) × (β → Fin z) =>
      doubleWeight θ t p u v a.1 * doubleWeight θ r q' u v a.2) =
    doubleMean θ t p u v * doubleMean θ r q' u v :=
  (mean_prod (doubleWeight θ t p u v) (doubleWeight θ r q' u v)).trans
    (congrArg₂ (· * ·) (reflected_mean hp θ hs t) (reflected_mean hq θ hz r))

theorem block_range {θ : ℝ} (hθ : 0≤θ) (hθ' : θ≤1/2)
    (p : α → ℕ) (u v : ℕ) (t : Finset (Fin s)) (a : α → Fin s) :
    0 ≤ doubleWeight θ t p u v a ∧ doubleWeight θ t p u v a ≤ 1 := by
  have hb (X : Finset α) : 0≤picked θ t X a ∧ picked θ t X a≤1 :=
    thin_range hθ hθ' t _
  exact ⟨mul_nonneg (hb _).1 (hb _).1,(mul_le_of_le_one_left (hb _).1 (hb _).2).trans (hb _).2⟩

end
end JointSmoothness
end
