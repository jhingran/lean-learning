import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

-- This turns off all the picky style/header/linter warnings in the Infoview
set_option linter.mathlibStandardSet false

open Real

lemma trig_identity_square (x : ℝ) : 1 + sin x = (cos (x / 2) + sin (x / 2)) ^ 2 := by
  have h1 : (cos (x / 2) + sin (x / 2)) ^ 2 =
            (cos (x / 2)) ^ 2 + (sin (x / 2)) ^ 2 + 2 * sin (x / 2) * cos (x / 2) := by
    ring
  have h2 : (cos (x / 2)) ^ 2 + (sin (x / 2)) ^ 2 = 1 := by
    exact cos_sq_add_sin_sq (x / 2)
  have h3 : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    have h_angle := sin_two_mul (x / 2)
    rw [mul_div_cancel₀ _ (by norm_num)] at h_angle
    exact h_angle
  calc 1 + sin x
    _ = 1 + 2 * sin (x / 2) * cos (x / 2) := by rw [h3]
    _ = (cos (x / 2)) ^ 2 + (sin (x / 2)) ^ 2 + 2 * sin (x / 2) * cos (x / 2) := by rw [← h2]
    _ = (cos (x / 2) + sin (x / 2)) ^ 2 := h1.symm
