module

public import JointSmoothness.BasisData
public import JointSmoothness.Mean

/-! # Two summands in the same random colouring -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] {s k l : ℕ}

theorem mean_equiv (e : α ≃ β) (f : β → ℝ) :
    uniformMean (fun a => f (e a))=uniformMean f := by
  rw [uniformMean,uniformMean,e.sum_comp,Fintype.card_congr e]

theorem mean_prod (f : α → ℝ) (g : β → ℝ) :
    uniformMean (fun x : α × β => f x.1*g x.2) = uniformMean f*uniformMean g := by
  unfold uniformMean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_mul_div_comm,sum_mul]
  simp only [mul_sum]

theorem mean_unit [Nonempty α] : uniformMean (fun _ : α => (1:ℝ))=1 := by
  simp [uniformMean]

/-- Restricting a single random map to disjoint summands gives independent
maps there. The ambient type can contain arbitrary unused objects. -/
theorem separated [DecidableEq α] [DecidableEq β] (e : α ⊕ β ⊕ γ ≃ δ)
    [Fintype δ] (hs : 0<s) (f : (α → Fin s) → ℝ) (g : (β → Fin s) → ℝ) :
    uniformMean (fun a : δ → Fin s => f (fun i => a (e (.inl i))) *
      g (fun i => a (e (.inr (.inl i))))) = uniformMean f*uniformMean g := by
  let e₁ := e.arrowCongr (Equiv.refl (Fin s))
  let e₂ := Equiv.sumArrowEquivProdArrow α (β ⊕ γ) (Fin s)
  let e₃ := Equiv.sumArrowEquivProdArrow β γ (Fin s)
  let : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  rw [←mean_equiv e₁,←mean_equiv e₂.symm]
  simp only [e₁,Equiv.arrowCongr_apply,Equiv.symm_apply_apply,Equiv.refl_apply,
    Function.comp_apply]
  have hh : uniformMean (fun a : β ⊕ γ → Fin s => g (fun i => a (.inl i)))=uniformMean g := by
    rw [←mean_equiv e₃.symm,←mul_one (uniformMean g),←mean_unit (α:=γ → Fin s),←mean_prod]
    simp only [mul_one]
    rfl
  rw [←hh,←mean_prod]
  rfl

theorem expected (θ : ℝ) (hs : 0<s) (t : Finset (Fin s)) (k : ℕ) :
    uniformMean (fun a : Fin k → Fin s => thinned θ t a) = penalty θ s t.card k := by
  rw [uniformMean,thin_mean θ hs,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,mul_comm,mul_div_cancel_right₀ _ (by positivity)]

/-- The two-site law allows different numbers of prime factors on the
two sides, a common inactive palette and an arbitrary unused remainder. -/
theorem paired (θ : ℝ) (hs : 0<s) (t : Finset (Fin s))
    (e : Fin k ⊕ Fin l ⊕ γ ≃ δ) [Fintype δ] :
    uniformMean (fun a : δ → Fin s =>
      thinned θ t (fun i => a (e (.inl i))) *
      thinned θ t (fun j => a (e (.inr (.inl j))))) =
      penalty θ s t.card k * penalty θ s t.card l := by
  rw [separated e hs (thinned θ t) (thinned θ t)]
  exact congrArg₂ (· * ·) (expected θ hs t k) (expected θ hs t l)

end
end JointSmoothness
end
