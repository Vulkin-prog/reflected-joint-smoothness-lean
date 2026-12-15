module

public import JointSmoothness.BasisData
/- Adapted from small-roots-fundamental-units-lean, SmallRoots/Periodic.lean, by Brice Pouly.
   Apache-2.0, commit 90e1295fb8a3c30fe48192298347568c6b44dc41. See docs/reuse.json. -/


/-! # Exact and asymptotic counts for periodic tests -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

end
public section
variable {M N : ℕ} {P Q : ℕ → Prop}

theorem resHits_crt (hm : 0<M) (hn : 0<N) (hc : M.Coprime N)
    (hp : periodic M P) (hq : periodic N Q) :
    resHits (M*N) (fun n => P n ∧ Q n)=resHits M P*resHits N Q := by
  unfold resHits
  let : DecidablePred (fun n => P n ∧ Q n) := fun _ => Classical.propDecidable _
  rw [← card_product]
  apply card_bij (fun n _ => (n%M,n%N))
  · intro n h
    obtain ⟨_,h,h'⟩ := mem_filter.mp h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hm),
      (hp n _ (by simp [Nat.ModEq])).mp h⟩,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hn),
      (hq n _ (by simp [Nat.ModEq])).mp h'⟩⟩
  · intro a ha b hb he
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp (Prod.mk.inj he)).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
  rintro ⟨a,b⟩ h
  obtain ⟨ha,hb⟩ := mem_product.mp h
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  have ht := Nat.chineseRemainder_lt_mul hc a b hm.ne' hn.ne'
  let y := Nat.chineseRemainder hc a b
  refine ⟨y.val,mem_filter.mpr ⟨mem_range.mpr ht,(hp _ _ y.property.1).mpr ha',
    (hq _ _ y.property.2).mpr hb'⟩,?_⟩
  exact Prod.ext ((show y.val%M=a%M from y.property.1).trans (Nat.mod_eq_of_lt (mem_range.mp ha)))
    ((show y.val%N=b%N from y.property.2).trans (Nat.mod_eq_of_lt (mem_range.mp hb)))

theorem resHits_iff {a : ℕ} (h : ∀ n, P n ↔ Q n) : resHits a P=resHits a Q := by
  unfold resHits;congr 1;ext;simp [h]

theorem resHits_repeat (hp : periodic M P) (k r : ℕ) :
    resHits (k*M+r) P=k*resHits M P+resHits r P := by
  have hh (n : ℕ) : resHits (M+n) P = resHits M P+resHits n P := by
    have hu := sum_range_add (fun x => if P x then (1:ℕ) else 0) M n
    have he (x : ℕ) : P (M+x) ↔ P x := hp _ _ (by simp [Nat.ModEq])
    simpa only [he,sum_boole,Nat.cast_id,resHits] using hu
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,add_comm (k*M),add_assoc,hh,ih,Nat.succ_mul];omega

theorem resHits_le (N : ℕ) (P : ℕ → Prop) : resHits N P≤N :=
  (card_filter_le _ _).trans (card_range _).le

theorem periodic_error (hm : 0<M) (hp : periodic M P) (X : ℕ) :
    |(resHits (X+1) P:ℝ)-X*((resHits M P:ℝ)/M)|≤M+1 := by
  let k := (X+1)/M
  let r := (X+1)%M
  have he : k*M+r=X+1 := Nat.div_add_mod' _ _
  have hh : resHits (X+1) P=k*resHits M P+resHits r P := he ▸ resHits_repeat hp k r
  have hl : (k:ℝ)*M+r=X+1 := by exact_mod_cast he
  have ht : (r:ℝ)<M := by exact_mod_cast Nat.mod_lt (X+1) hm
  have hu : (resHits r P:ℝ)≤r := by exact_mod_cast resHits_le r P
  have hv : (resHits M P:ℝ)≤M := by exact_mod_cast resHits_le M P
  have hM : (0:ℝ)<M := by positivity
  rw [hh]
  push_cast
  rw [abs_le]
  constructor <;> field_simp <;>
    nlinarith [mul_nonneg (Nat.cast_nonneg (resHits M P) (α:=ℝ)) (Nat.cast_nonneg r),
      mul_nonneg (Nat.cast_nonneg (resHits r P) (α:=ℝ)) hM.le,
      mul_le_mul ht.le hv (Nat.cast_nonneg _) hM.le,
      congrArg (fun t : ℝ => t * resHits M P) hl]

theorem periodic_limit (hm : 0<M) (hp : periodic M P) :
    Tendsto (fun X : ℕ => (resHits (X+1) P:ℝ)/X) atTop (𝓝 ((resHits M P:ℝ)/M)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_const_nhds.squeeze' (tendsto_natCast_atTop_atTop.const_div_atTop ((M:ℝ)+1))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with X hx
  have hh := div_le_div_of_nonneg_right (periodic_error hm hp X) (Nat.cast_nonneg X)
  rw [Real.norm_eq_abs]
  convert hh using 1
  have hX : (X:ℝ) ≠ 0 := by positivity
  have hv (t : ℝ) : |t|/X = |t/X| := by rw [abs_div,abs_of_pos (show (0:ℝ)<X by positivity)]
  rw [hv]
  congr 1
  field_simp

end
end JointSmoothness
end
