module

public import JointSmoothness.BasisData
public import JointSmoothness.ThinCost

/-! # Explicit joint cost for two blocks and both summands -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {s m k : ℕ} {H D θ : ℝ}

theorem pair_bound {l : ℕ} {v : ℝ} (hb : band H m)
    (hk : central H m k v) (hl : central H m l v) (hv : v≤1/2) :
    pairPrice H m k l ≤ exp (2*H*(25/8*limitCost+2*v)+8) := by
  obtain ⟨hH,_,hd,_⟩ := band_control hb
  have hp : 0<thinD m := by linarith
  have hx := expense_positive hH hp hk.1.le
  have hy := expense_positive hH hp hl.1.le
  rw [pairPrice,←log_le_iff_le_exp (mul_pos hx hy),log_mul hx.ne' hy.ne']
  linarith [thin_cost hb hk hv,thin_cost hb hl hv]

/-- With at most four matched colours per unit of active mass in
the full palette, the two-site normalization pays less than one tenth
of a logarithmic power on sufficiently narrow bands. -/
theorem four_cost {l n p r : ℕ} {G v L : ℝ} (hb : band H m) (hg : band G n)
    (hk : central H m k v) (hl : central H m l v)
    (hp : central G n p v) (hr : central G n r v)
    (ht : H+G≤4/25*L+1) (hv : v≤1/2) :
    pairPrice H m k l * pairPrice G n p r ≤
      exp ((limitCost+16/25*v)*L+20) := by
  have hD : 0<thinD n := lt_of_lt_of_le (by norm_num) (band_control hg).2.2.1
  have hG := (band_control hg).1
  have h : 0≤pairPrice G n p r :=
    (mul_pos (expense_positive hG hD hp.1.le) (expense_positive hG hD hr.1.le)).le
  apply (mul_le_mul (pair_bound hb hk hl hv) (pair_bound hg hp hr hv) h (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  have hx : 0≤v := le_trans (abs_nonneg _) hk.2
  have hlc := cost_window
  have he := mul_le_mul_of_nonneg_right ht (show 0≤25/8*limitCost+2*v by linarith)
  linarith

/-- Meeting the integer group constraints by rounding upwards. -/
theorem admissible_palette {x : ℝ} (hx : 16≤x) (hm : m=⌈x/2⌉₊) :
    (x/2≤(m:ℝ) ∧ (m:ℝ)≤x) ∧ band (x+1/4) m := by
  have hlo : x/2≤m := by rw [hm];exact Nat.le_ceil _
  have hhi : (m:ℝ)<x/2+1 := by rw [hm];exact Nat.ceil_lt_add_one (by linarith)
  exact ⟨⟨hlo,by linarith⟩,by exact_mod_cast (show (8:ℝ)≤m by linarith),by linarith,by linarith⟩

/-- A single deterministic tolerance fits any fixed strict gain. -/
theorem margin {β : ℝ} (h : limitCost<β) :
    ∃ v : ℝ,0<v ∧ v≤1/2 ∧ limitCost+16/25*v<β := by
  refine ⟨min (β-limitCost) (1/2),lt_min (by linarith) (by norm_num),min_le_right _ _,?_⟩
  linarith [min_le_left (β-limitCost) (1/2)]

end
end JointSmoothness
end
