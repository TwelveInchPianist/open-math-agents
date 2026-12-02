import OMAReductions.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1

/-! Every distinct prime factor of the given Fermat number is one of the seven supplied primes. -/

theorem OMA.solution : OMA.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1.H1 := by
  rintro ⟨n, hn, ps, es, hprime, hprod⟩
  refine ⟨n, hn, ?_⟩
  change (2 ^ (2 ^ n) + 1 : ℕ).primeFactors.card ≤ 7
  rw [hprod]
  have hsub : (∏ i, ps i ^ es i).primeFactors ⊆ Finset.univ.image ps := by
    intro p hp
    obtain ⟨hpp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨i, hi, hpow⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hdvd
    have heq := (Nat.prime_dvd_prime_iff_eq hpp (hprime i).1).mp (hpp.dvd_of_dvd_pow hpow)
    exact Finset.mem_image.mpr ⟨i, hi, heq.symm⟩
  exact (Finset.card_le_card hsub).trans (by simpa using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin 7))) (f := ps)))
