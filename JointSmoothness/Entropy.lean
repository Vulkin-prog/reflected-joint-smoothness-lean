module

public import JointSmoothness.BasisData
public import JointSmoothness.Mean

/-! # A finite substitute for Stirling in the colour cost -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace JointSmoothness
public section

variable {s m k : ℕ} {H D θ : ℝ}

/-- One logarithmic increment, valid down to the first factor. -/
theorem log_increment {x : ℝ} (h : 0≤x) :
    (x+1)*log (x+1)-x*log x ≤ log (x+1)+1 := by
  rcases h.eq_or_lt with e|e
  · simp [←e]
  have ht := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0<(x+1)/x by positivity)) e.le
  rw [log_div (by positivity) e.ne',mul_sub,mul_sub,mul_div_cancel₀ _ e.ne'] at ht
  linarith

/-- A one-sided integral bound for a falling factorial, with no
logarithmic remainder even if all the objects are needed. -/
theorem falling_log (h : m≤k) :
    (k:ℝ)*log k-(k-m:ℝ)*log (k-m:ℝ)-m ≤ log (k.descFactorial m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 0<k-m := by omega
    have h₁ := Nat.descFactorial_pos.mpr (show m≤k by omega)
    have h₂ := log_increment (x:=(k:ℝ)-(m+1:ℕ))
      (sub_nonneg.mpr (Nat.cast_le.mpr h))
    have h₃ : (k:ℝ)-(m+1:ℕ)+1=k-m := by push_cast;ring
    rw [h₃] at h₂
    rw [Nat.descFactorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),
        Nat.cast_sub (le_of_lt h)]
    push_cast at *
    linarith [ih (le_of_lt h)]

theorem expense_positive (hH : 0<H) (hD : 0<D) (h : m≤k) :
    0 < expense H D m k := by
  have := Nat.descFactorial_pos.mpr h
  unfold expense
  positivity

/-- The cancellation of all powers of the total palette size. -/
theorem normalized (hs : 0<s) (m k : ℕ) (H θ : ℝ) :
    (H/s)^m/penalty θ s m k=expense H (damping θ s m) m k := by
  unfold penalty expense
  rw [div_pow,div_mul_eq_mul_div,div_div_div_cancel_right₀ (by positivity : (s:ℝ)^m≠0)]

theorem log_expense (hH : 0<H) (hD : 0<D) (h : m<k) :
    log (expense H D m k) ≤ H * rate D (k/H) (m/H) := by
  have hp := Nat.descFactorial_pos.mpr h.le
  have hk : 0<(k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : 0<(k:ℝ)-m := sub_pos.mpr (Nat.cast_lt.mpr h)
  unfold expense rate
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,Nat.cast_sub h.le,←sub_div,
      log_div (by positivity) hD.ne',log_div hm.ne' hH.ne',log_div hk.ne' hH.ne']
  have e : H*((m:ℝ)/H+(k-m:ℝ)/H*(log (k-m:ℝ)-log H-log D)-
      (k:ℝ)/H*(log k-log H)) =
      m+(k-m:ℝ)*log (k-m:ℝ)-(k-m:ℝ)*log D-k*log k+m*log H := by
    field_simp
    ring
  rw [e]
  linarith [falling_log h.le]

end
end JointSmoothness
end
