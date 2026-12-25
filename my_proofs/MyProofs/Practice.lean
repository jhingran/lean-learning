import Mathlib

set_option linter.mathlibStandardSet false
set_option linter.style.header false
set_option linter.style.longLine false

open Real

/-- My own version of the JEE identity, written step by step in my own words. -/
lemma my_version (x : ℝ) : 1 + sin x = (cos (x / 2) + sin (x / 2)) ^ 2 := by
  -- Known identity cos θ ^ 2 + sin θ ^ 2 = 1; substitute θ = x/2.
  have h1 : cos (x / 2) ^ 2 + sin (x / 2) ^ 2 = 1 := by
    exact cos_sq_add_sin_sq (x / 2)
  -- Double angle sin 2θ = 2 sin θ cos θ with θ = x/2; then 2 * (x/2) = x.
  have h2 : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    calc sin x
        = sin (2* (x / 2)) := by
           congr 1
           exact (mul_div_cancel₀ x two_ne_zero).symm
      _ = 2 * sin (x / 2) * cos (x / 2) := sin_two_mul (x / 2)

  -- 1 + sin x = cos² + sin² + 2 sin cos, then A² + B² + 2AB = (A + B)².
  calc 1 + sin x
      = cos (x / 2) ^ 2 + sin (x / 2) ^ 2 + 2 * sin (x / 2) * cos (x / 2) := by
        rw[<-h1, h2]
    _ = (cos (x / 2) + sin (x / 2)) ^ 2 := by
        ring
