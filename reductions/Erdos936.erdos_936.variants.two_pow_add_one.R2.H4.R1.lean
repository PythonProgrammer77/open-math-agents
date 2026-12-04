import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2

-- Reduction Erdos936.erdos_936.variants.two_pow_add_one.R2.H4.R1
-- Credit: @PythonProgrammer77

/-! Odd-power lifting propagates a simple factor of a Fermat number to every
exponent on the corresponding two-adic layer. For exponents of the form 8m,
the first eight such layers leave a finite union of thin progressions. -/

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R1

open Filter

/-- Every powerful value on this branch belongs to one of the progressions. -/
def H1 : Prop := ∀ m : ℕ, (2^(8*m)+1 : ℕ).Powerful → 
  ∃ d ∈ ({256, 257, 65537, 641, 274177, 59649589127497217, 1238926361552897, 2424833, 45592577} : Finset ℕ), d ∣ m

/-- Exclude powerful values eventually along each surviving progression. -/
def H2 : Prop := ∀ d ∈
    ({256, 257, 65537, 641, 274177, 59649589127497217, 1238926361552897, 2424833, 45592577} : Finset ℕ), ∀ᶠ n : ℕ in atTop,
  8*d ∣ n → ¬ (2^n+1 : ℕ).Powerful

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2.H4 := by
  intro cover exclude
  let moduli : Finset ℕ := {256, 257, 65537, 641, 274177, 59649589127497217, 1238926361552897, 2424833, 45592577}
  filter_upwards [(eventually_all_finset moduli).mpr exclude] with n hn
  rintro ⟨m, rfl⟩ hpow
  obtain ⟨d, hd, hm⟩ := cover m hpow
  exact hn d hd (Nat.mul_dvd_mul_left 8 hm) hpow

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R1
