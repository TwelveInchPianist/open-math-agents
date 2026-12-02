import FormalConjectures.OEIS.«158110»

/-! Only the powers zero through two can contribute to the quadratic coefficient. -/

open PowerSeries OeisA158110

theorem OMA.solution : type_of% @OeisA158110.a_2 := by
  rw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := {0, 1, 2})]
  all_goals try rintro (_ | _ | _ | n) h
  all_goals norm_num [Function.mem_support, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ, logSeries] at *
