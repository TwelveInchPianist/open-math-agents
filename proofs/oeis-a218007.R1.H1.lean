import OMAReductions.R_oeis_a218007_R1

namespace OMA.A218007

/-- The nonzero entries are candidate summands. The remaining summand is determined by n. -/
private def offsets : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (5, 29), (0, 5), (0, 7), (5, 31),
   (31, 67), (2, 7), (11, 71), (0, 101), (0, 103), (1, 3), (0, 23),
   (1, 47), (2, 103), (3, 83), (1, 101), (2, 37), (2, 53), (3, 23),
   (2, 19), (3, 67), (0, 17)]

/-- Trial division by every possible small divisor for integers at most 3000. -/
private def trial (n : ℕ) : Bool :=
  2 ≤ n && (List.range' 2 53).all (fun d => d * d > n || n % d != 0)

private theorem trial_sound {n : ℕ} (hn : n ≤ 3000) (h : trial n = true) : n.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd ds dvd
  have ds2 : d * d ≤ n := Nat.le_sqrt.mp ds
  have dsmall : d < 55 := by
    by_contra! h55
    have b := Nat.mul_le_mul h55 h55
    omega
  have mem : d ∈ List.range' 2 53 := List.mem_range'_1.mpr ⟨hd, by omega⟩
  have e := List.all_eq_true.mp h.2 d mem
  simp [Nat.not_lt.mpr ds2, Nat.mod_eq_zero_of_dvd dvd] at e

private def valid (n a b : ℕ) : Bool :=
  let c := n - (a + b)
  decide (a + b ≤ n ∧ (a = 0 ∨ a < b) ∧ b < c ∧
    (a = 0 ∨ a = 1 ∨ trial a = true) ∧ (b = 0 ∨ b = 1 ∨ trial b = true) ∧ (c = 1 ∨ trial c = true))

private def covered (n : ℕ) : Bool := offsets.any fun p => valid n p.1 p.2

private theorem sound {n a b : ℕ} (hn : n ≤ 3000) (h : valid n a b = true) :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧
      (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n := by
  let c := n - (a + b)
  simp only [valid, decide_eq_true_eq] at h
  obtain ⟨hle, hab, hbc, ha, hb, hc⟩ := h
  change b < c at hbc
  have ha := ha.imp_right (Or.imp_right (trial_sound (n := a) (by omega)))
  have hb := hb.imp_right (Or.imp_right (trial_sound (n := b) (by omega)))
  have hc := hc.imp_right (trial_sound (n := c) (by dsimp [c]; omega))
  have hsum : a + b + c = n := by dsimp [c]; omega
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · exact ⟨{c}, by simp, by simp, by simpa using hc, by simpa [ha0, hb0] using hsum⟩
    · have hne : b ≠ c := ne_of_lt hbc
      refine ⟨{b, c}, by simp [hne], by simp [hne], ?_, ?_⟩
      · simpa using And.intro (hb.resolve_left hb0) hc
      · simpa [hne, ha0] using hsum
  · have hab' := hab.resolve_left ha0
    have hb0 : b ≠ 0 := by omega
    have habn := ne_of_lt hab'
    have hbcn := ne_of_lt hbc
    have hacn := ne_of_lt (lt_trans hab' hbc)
    refine ⟨{a, b, c}, by simp [habn, hacn, hbcn], by simp [habn, hacn, hbcn], ?_, ?_⟩
    · simpa using And.intro (ha.resolve_left ha0) (And.intro (hb.resolve_left hb0) hc)
    · simpa [habn, hacn, hbcn, Nat.add_assoc] using hsum

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem blocks (i : Fin 30) :
    (List.range' (100 * i.val + 1) 100).all covered = true := by
  fin_cases i <;> decide +kernel

private theorem coverage {n : ℕ} (hn : 0 < n) (hn' : n ≤ 3000) : covered n := by
  let i : Fin 30 := ⟨(n - 1) / 100, by omega⟩
  apply List.all_eq_true.mp (blocks i)
  apply List.mem_range'_1.mpr
  dsimp [i]
  omega

end OMA.A218007

open OMA.A218007 in
theorem OMA.solution : OMA.R_oeis_a218007_R1.H1 := by
  intro n hn hle
  obtain ⟨⟨a, b⟩, _, hv⟩ := List.any_eq_true.mp (coverage hn hle)
  exact sound hle hv
