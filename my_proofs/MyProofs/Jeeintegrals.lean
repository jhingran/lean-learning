import MyProofs.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option linter.style.header false
set_option linter.style.longLine false
open Real MeasureTheory intervalIntegral

/-- On `[0, π]`, `√(1 + sin x) = cos (x/2) + sin (x/2)`. -/
lemma sqrt_one_add_sin_eq {x : ℝ} (hx : x ∈ Set.Icc 0 π) :
    √(1 + sin x) = cos (x / 2) + sin (x / 2) := by
  rw [trig_identity_square x]
  apply Real.sqrt_sq
  have h1 : 0 ≤ sin (x / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, pi_pos])
  have h2 : 0 ≤ cos (x / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
  linarith

theorem integral_sqrt_one_add_sin : ∫ x in (0:ℝ)..π, √(1 + sin x) = 4 := by
  have hcongr : ∫ x in (0:ℝ)..π, √(1 + sin x) = ∫ x in (0:ℝ)..π, (cos (x / 2) + sin (x / 2)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le pi_pos.le] at hx
    exact sqrt_one_add_sin_eq hx
  rw [hcongr]
  -- antiderivative F x = 2 sin (x/2) - 2 cos (x/2)
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) π,
      HasDerivAt (fun x => 2 * sin (x / 2) - 2 * cos (x / 2)) (cos (x / 2) + sin (x / 2)) x := by
    intro x _
    have h : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have hs := (hasDerivAt_sin (x / 2)).comp x h
    have hc := (hasDerivAt_cos (x / 2)).comp x h
    have := (hs.const_mul 2).sub (hc.const_mul 2)
    refine this.congr_deriv ?_
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv]
  · simp
    norm_num
  · apply Continuous.intervalIntegrable
    fun_prop
