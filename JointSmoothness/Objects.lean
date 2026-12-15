module

public import JointSmoothness.BasisData
public import JointSmoothness.Disjoint

/-! # Distinct factors at reflected summands -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {α : Type} [Fintype α] {s : ℕ}

/-- A single colouring on the union, with all other labels retained.
There is no independence assumption between two copies of the colouring. -/
theorem two_sets (θ : ℝ) (hs : 0<s) (t : Finset (Fin s))
    {X Y : Finset α} (h : Disjoint X Y) :
    uniformMean (fun a : α → Fin s => picked θ t X a*picked θ t Y a) =
      penalty θ s t.card X.card * penalty θ s t.card Y.card := by
  let C := (↑X ∪ ↑Y : Set α)ᶜ
  let l := (Equiv.sumCongr X.equivFin.symm Y.equivFin.symm).trans
    (Equiv.Set.union (disjoint_coe.mpr h)).symm
  let e : Fin X.card ⊕ Fin Y.card ⊕ C ≃ α := (Equiv.sumAssoc _ _ _).symm.trans
    ((Equiv.sumCongr l (Equiv.refl C)).trans (Equiv.Set.sumCompl (↑X ∪ ↑Y : Set α)))
  exact paired θ hs t e

/-- It suffices to exclude divisors of the total from the two blocks.
The pair itself need not be primitive. -/
theorem reflected_disjoint {p : α → ℕ} {u v : ℕ}
    (hp : ∀ i,¬p i ∣ u+v) : Disjoint (objects p u) (objects p v) := by
  apply disjoint_left.mpr
  exact fun i hi hj => hp i (dvd_add (mem_filter.mp hi).2 (mem_filter.mp hj).2)

theorem objects_scale {p : α → ℕ} (hp : ∀ i,(p i).Prime) {d : ℕ}
    (hd : ∀ i, ¬p i∣d) (n : ℕ) : objects p (d*n)=objects p n := by
  ext i
  simp [objects,(hp i).dvd_mul,hd i]

theorem reflected_mean {p : α → ℕ} {u v : ℕ} (hp : ∀ i,¬p i ∣ u+v)
    (θ : ℝ) (hs : 0<s) (t : Finset (Fin s)) :
    uniformMean (fun a : α → Fin s => picked θ t (objects p u) a*picked θ t (objects p v) a) =
      penalty θ s t.card (objects p u).card * penalty θ s t.card (objects p v).card :=
  two_sets θ hs t (reflected_disjoint hp)

end
end JointSmoothness
end
