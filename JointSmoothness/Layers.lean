module

public import JointSmoothness.BasisData
/- Adapted from KenRui Lin, QuantitativeReflectedChowla.lean, Apache-2.0.
   https://doi.org/10.5281/zenodo.24868160
   Commit 0331e69dceaa03339bd292e57a77f804aa63a2f5, lines 23–82 and 92–274.
   Changed imports, notation, namespace and exposure for Lean 4.37.0-rc2. -/


/-! # Gcd strata and exact sign identities -/
open ArithmeticFunction
noncomputable section
namespace JointSmoothness
public section

private theorem gcd_factors {n N : ℕ} (hN : 0 < N) :
    let g := n.gcd N
    g * (n / g) = n ∧ g * (N / g) = N ∧ 0 < g := by
  dsimp
  exact ⟨by rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left n N)],
    by rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right n N)], Nat.gcd_pos_of_pos_right n hN⟩

private theorem layer_forward {n N : ℕ} (hn : n ∈ Finset.Ioo 0 N) :
    let g := n.gcd N
    (⟨N / g, n / g⟩ : Sigma fun _ : ℕ => ℕ) ∈ N.divisors.sigma primitiveResidues := by
  obtain ⟨hn0, hnN⟩ := Finset.mem_Ioo.mp hn
  have hN := hn0.trans hnN
  obtain ⟨ha, hb, hg⟩ := gcd_factors (n := n) hN
  refine Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hN.ne'⟩, ?_⟩
  · exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n N)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hn0 (Nat.gcd_dvd_left n N)) hg
    · exact Nat.lt_of_mul_lt_mul_left (by rw [ha, hb]; exact hnN)
    · exact Nat.coprime_div_gcd_div_gcd hg

private theorem layer_backward {N : ℕ} {x : Sigma fun _ : ℕ => ℕ}
    (hx : x ∈ N.divisors.sigma primitiveResidues) :
    (N / x.1) * x.2 ∈ Finset.Ioo 0 N := by
  obtain ⟨hT, hu⟩ := Finset.mem_sigma.mp hx
  obtain ⟨hdvd, hN⟩ := Nat.mem_divisors.mp hT
  obtain ⟨huI, _⟩ := Finset.mem_filter.mp hu
  obtain ⟨hu0, huT⟩ := Finset.mem_Ioo.mp huI
  have hT0 := hu0.trans huT
  have hg : 0 < N / x.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd) hT0
  refine Finset.mem_Ioo.mpr ⟨Nat.mul_pos hg hu0, ?_⟩
  simpa only [Nat.div_mul_cancel hdvd] using (Nat.mul_lt_mul_left hg).mpr huT

private theorem layer_left_inverse {n N : ℕ} (hn : n ∈ Finset.Ioo 0 N) :
    (N / (N / n.gcd N)) * (n / n.gcd N) = n := by
  have hN := (Finset.mem_Ioo.mp hn).1.trans (Finset.mem_Ioo.mp hn).2
  rw [Nat.div_div_self (Nat.gcd_dvd_right n N) hN.ne']
  exact (gcd_factors (n := n) hN).1

private theorem layer_right_inverse {N : ℕ} {x : Sigma fun _ : ℕ => ℕ}
    (hx : x ∈ N.divisors.sigma primitiveResidues) :
    let n := (N / x.1) * x.2
    (⟨N / n.gcd N, n / n.gcd N⟩ : Sigma fun _ : ℕ => ℕ) = x := by
  obtain ⟨T, u⟩ := x
  obtain ⟨hT, hu⟩ := Finset.mem_sigma.mp hx
  obtain ⟨hdvd, hN⟩ := Nat.mem_divisors.mp hT
  obtain ⟨huI, hcop⟩ := Finset.mem_filter.mp hu
  obtain ⟨hu0, huT⟩ := Finset.mem_Ioo.mp huI
  have hg : 0 < N / T := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd) (hu0.trans huT)
  have hG : ((N / T) * u).gcd N = N / T := by
    calc
      _ = ((N / T) * u).gcd ((N / T) * T) :=
        congrArg (((N / T) * u).gcd) (Nat.div_mul_cancel hdvd).symm
      _ = N / T := by rw [Nat.gcd_mul_left, (show u.gcd T = 1 from hcop), mul_one]
  dsimp
  rw [hG, Nat.div_div_self hdvd hN, Nat.mul_div_cancel_left _ hg]

/-- Exact reindexing by the gcd and the reduced representative. -/
theorem sum_divisor_layers {A : Type*} [AddCommMonoid A] (N : ℕ)
    (W : ℕ → ℕ → ℕ → A) :
    (∑ n ∈ Finset.Ioo 0 N, W (n.gcd N) (N / n.gcd N) (n / n.gcd N)) =
      ∑ T ∈ N.divisors, ∑ u ∈ primitiveResidues T, W (N / T) T u := by
  rw [← Finset.sum_sigma N.divisors primitiveResidues
    (fun x : Sigma fun _ : ℕ => ℕ => W (N / x.1) x.1 x.2)]
  refine Finset.sum_bij' (fun n _ => ⟨N / n.gcd N, n / n.gcd N⟩)
    (fun x _ => (N / x.1) * x.2) (fun _ hn => layer_forward hn)
    (fun _ hx => layer_backward hx) (fun _ hn => layer_left_inverse hn)
    (fun _ hx => layer_right_inverse hx) ?_
  intro n hn
  have hN := (Finset.mem_Ioo.mp hn).1.trans (Finset.mem_Ioo.mp hn).2
  simp only [Nat.div_div_self (Nat.gcd_dvd_right n N) hN.ne']

private theorem liouville_sq {n : ℕ} (hn : n ≠ 0) : ArithmeticFunction.liouville n ^ 2 = 1 := by
  rw [liouville_apply hn, ← pow_mul, mul_comm, pow_mul]
  norm_num

private theorem moebius_mul_mask (g u : ℕ) :
    ArithmeticFunction.moebius (g * u) = if g.Coprime u then ArithmeticFunction.moebius g * ArithmeticFunction.moebius u else 0 := by
  by_cases h : g.Coprime u
  · rw [ite_eq_left h]
    exact isMultiplicative_moebius.map_mul_of_coprime h
  · rw [ite_eq_right h]
    apply moebius_eq_zero_of_not_squarefree
    intro hs
    exact h (Nat.coprime_of_squarefree_mul hs)

private theorem reflection_factors {n N : ℕ} (hN : 0 < N) :
    let g := n.gcd N
    g * (N / g - n / g) = N - n := by
  dsimp
  obtain ⟨ha, hb, _⟩ := gcd_factors (n := n) hN
  rw [Nat.mul_sub, ha, hb]

/-- Exact reduction of arbitrary reflected functions to divisor layers. -/
theorem reflected_sum_layers {A : Type*} [AddCommMonoid A] (N : ℕ) (F : ℕ → ℕ → A) :
    (∑ n ∈ Finset.Ioo 0 N, F n (N - n)) =
      ∑ T ∈ N.divisors, ∑ u ∈ primitiveResidues T,
        F ((N / T) * u) ((N / T) * (T - u)) := by
  rw [← sum_divisor_layers N (fun g T u => F (g * u) (g * (T - u)))]
  apply Finset.sum_congr rfl
  intro n hn
  have hN := (Finset.mem_Ioo.mp hn).1.trans (Finset.mem_Ioo.mp hn).2
  rw [(gcd_factors (n := n) hN).1, reflection_factors hN]

/-- The completely multiplicative reflected Liouville splice. -/
theorem liouville_reflection_layers (N : ℕ) :
    (∑ n ∈ Finset.Ioo 0 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (N - n)) =
      ∑ T ∈ N.divisors, ∑ u ∈ primitiveResidues T, ArithmeticFunction.liouville u * ArithmeticFunction.liouville (T - u) := by
  rw [reflected_sum_layers N (fun n v => ArithmeticFunction.liouville n * ArithmeticFunction.liouville v)]
  refine Finset.sum_congr rfl (fun T hT => Finset.sum_congr rfl (fun u hu => ?_))
  have hTd := Nat.mem_divisors.mp hT
  have hT0 : 0 < T := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).1.trans
    (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2
  have hG := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hTd.2) hTd.1) hT0
  simp only [liouville_apply_mul]
  calc
    _ = ArithmeticFunction.liouville (N / T) ^ 2 * (ArithmeticFunction.liouville u * ArithmeticFunction.liouville (T - u)) := by ring
    _ = _ := by rw [liouville_sq hG.ne', one_mul]

/-- Möbius reflection retains an exact coprimality mask on both factors. -/
theorem moebius_reflection_layers (N : ℕ) :
    (∑ n ∈ Finset.Ioo 0 N, ArithmeticFunction.moebius n * ArithmeticFunction.moebius (N - n)) =
      ∑ T ∈ N.divisors, ∑ u ∈ primitiveResidues T,
        if (N / T).Coprime (u * (T - u)) then
          ArithmeticFunction.moebius (N / T) ^ 2 * (ArithmeticFunction.moebius u * ArithmeticFunction.moebius (T - u)) else 0 := by
  rw [reflected_sum_layers N (fun n v => ArithmeticFunction.moebius n * ArithmeticFunction.moebius v)]
  refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun u _ => ?_))
  simp only [moebius_mul_mask, Nat.coprime_mul_iff_right]
  by_cases hu : (N / T).Coprime u
  · by_cases hv : (N / T).Coprime (T - u)
    · rw [ite_eq_left hu, ite_eq_left hv, ite_eq_left (And.intro hu hv)]
      ring
    · rw [ite_eq_left hu, ite_eq_right hv, ite_eq_right (fun h => hv h.2), mul_zero]
  · rw [ite_eq_right hu, zero_mul, ite_eq_right (fun h => hu h.1)]

/-- The mixed reflection retains the mask on the Möbius argument. -/
theorem mixed_reflection_layers (N : ℕ) :
    (∑ n ∈ Finset.Ioo 0 N, ArithmeticFunction.liouville n * ArithmeticFunction.moebius (N - n)) =
      ∑ T ∈ N.divisors, ∑ u ∈ primitiveResidues T,
        if (N / T).Coprime (T - u) then
          (ArithmeticFunction.liouville (N / T) * ArithmeticFunction.moebius (N / T)) * (ArithmeticFunction.liouville u * ArithmeticFunction.moebius (T - u)) else 0 := by
  rw [reflected_sum_layers N (fun n v => ArithmeticFunction.liouville n * ArithmeticFunction.moebius v)]
  refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun u _ => ?_))
  simp only [liouville_apply_mul, moebius_mul_mask]
  by_cases h : (N / T).Coprime (T - u)
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- The affine sum is the ordinary reflected sum on a divisibility class. -/
theorem affine_reflection_reduce {a : ℕ} (ha : 0 < a) (N : ℕ) :
    (∑ n ∈ (Finset.Ioo 0 N).filter (fun n => a * n < N), ArithmeticFunction.liouville n * ArithmeticFunction.liouville (N - a * n)) =
      ArithmeticFunction.liouville a * ∑ m ∈ (Finset.Ioo 0 N).filter (fun m => a ∣ m), ArithmeticFunction.liouville m * ArithmeticFunction.liouville (N - m) := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun n _ => a * n) (fun m _ => m / a) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnI, hnN⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr
      ⟨Nat.mul_pos ha (Finset.mem_Ioo.mp hnI).1, hnN⟩, dvd_mul_right a n⟩
  · intro m hm
    obtain ⟨hmI, hma⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm0, hmN⟩ := Finset.mem_Ioo.mp hmI
    have heq : a * (m / a) = m := by rw [mul_comm, Nat.div_mul_cancel hma]
    have hdiv := Nat.div_pos (Nat.le_of_dvd hm0 hma) ha
    have hdiv_le : m / a ≤ m := Nat.div_le_self m a
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hdiv, hdiv_le.trans_lt hmN⟩,
      by rw [heq]; exact hmN⟩
  · intro n _
    exact Nat.mul_div_cancel_left n ha
  · intro m hm
    rw [mul_comm, Nat.div_mul_cancel (Finset.mem_filter.mp hm).2]
  · intro n _
    simp only [liouville_apply_mul]
    calc
      _ = 1 * (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (N - a * n)) := by rw [one_mul]
      _ = _ := by rw [← liouville_sq ha.ne']; ring

/-- In the layer with common divisor `g`, the affine mask has modulus `a / gcd a g`. -/
theorem affine_divisor_mask {a : ℕ} (ha : 0 < a) (g u : ℕ) :
    a ∣ g * u ↔ a / a.gcd g ∣ u := by
  let d := a.gcd g
  have hd : 0 < d := by
    dsimp [d]
    rw [Nat.gcd_comm]
    exact Nat.gcd_pos_of_pos_right g ha
  have hA : d * (a / d) = a := by
    rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left a g)]
  have hg : d * (g / d) = g := by
    rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right a g)]
  calc
    _ ↔ d * (a / d) ∣ d * ((g / d) * u) := by rw [← Nat.mul_assoc, hA, hg]
    _ ↔ a / d ∣ (g / d) * u := Nat.mul_dvd_mul_iff_left hd
    _ ↔ _ := (Nat.coprime_div_gcd_div_gcd hd).dvd_mul_left

private theorem liouville_sign {n : ℕ} (hn : n ≠ 0) : ArithmeticFunction.liouville n = -1 ∨ ArithmeticFunction.liouville n = 1 := by
  have h : (ArithmeticFunction.liouville n - 1) * (ArithmeticFunction.liouville n + 1) = 0 := by nlinarith [liouville_sq hn]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

private theorem reflection_first_moment (N : ℕ) :
    (∑ n ∈ Finset.Ioo 0 N, ArithmeticFunction.liouville (N - n)) = ∑ n ∈ Finset.Ioo 0 N, ArithmeticFunction.liouville n := by
  refine Finset.sum_bij' (fun n _ => N - n) (fun n _ => N - n) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    have h := Finset.mem_Ioo.mp hn
    exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  · intro n hn
    have h := Finset.mem_Ioo.mp hn
    exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  · intro n hn
    have h := Finset.mem_Ioo.mp hn
    omega
  · intro n hn
    have h := Finset.mem_Ioo.mp hn
    omega
  · intros
    rfl

/-- The exact algebraic four-symbol identity, before applying any analytic estimates. -/
theorem four_symbol_identity (N : ℕ) (σ τ : ℤ) (hσ : σ = -1 ∨ σ = 1)
    (hτ : τ = -1 ∨ τ = 1) :
    4 * (((Finset.Ioo 0 N).filter (fun n => ArithmeticFunction.liouville n = σ ∧ ArithmeticFunction.liouville (N - n) = τ)).card : ℤ) =
      ((N - 1 : ℕ) : ℤ) + (σ + τ) * (∑ n ∈ Finset.Ioo 0 N, ArithmeticFunction.liouville n) +
        (σ * τ) * ∑ n ∈ Finset.Ioo 0 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (N - n) := by
  have hLocal (n : ℕ) (hn : n ∈ Finset.Ioo 0 N) :
      (if ArithmeticFunction.liouville n = σ ∧ ArithmeticFunction.liouville (N - n) = τ then (4 : ℤ) else 0) =
        1 + σ * ArithmeticFunction.liouville n + τ * ArithmeticFunction.liouville (N - n) + (σ * τ) * (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (N - n)) := by
    obtain ⟨h0, hN⟩ := Finset.mem_Ioo.mp hn
    rcases liouville_sign h0.ne' with h₁ | h₁ <;>
      rcases liouville_sign (show N - n ≠ 0 by omega) with h₂ | h₂ <;>
      rcases hσ with hσ | hσ <;> rcases hτ with hτ | hτ <;> norm_num [h₁, h₂, hσ, hτ]
  calc
    _ = ∑ n ∈ Finset.Ioo 0 N, if ArithmeticFunction.liouville n = σ ∧ ArithmeticFunction.liouville (N - n) = τ then (4 : ℤ) else 0 := by
      rw [← Finset.sum_filter]
      simp [mul_comm]
    _ = _ := by
      simp_rw [Finset.sum_congr rfl hLocal, Finset.sum_add_distrib, ← Finset.mul_sum,
        reflection_first_moment, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioo,
        Nat.sub_zero]
      ring

end
end JointSmoothness
end
