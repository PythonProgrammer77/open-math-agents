import Local

namespace A397755Transfer
open OMA.S_oeis_a397755

theorem choice_of_certificate {d p : ℕ} {U : List ℕ} (hp : good d p) (fresh : p ∉ U)
    (least : ∀ q < p, good d q → q ∈ U) : sInf (candidates d U) = p := by
  have h := (candidate_iff d p U).mpr ⟨hp, fresh⟩
  have hs := (candidate_iff _ _ _).mp (Nat.sInf_mem ⟨p, h⟩)
  exact le_antisymm (Nat.sInf_le h) (le_of_not_gt (fun hlt => hs.2 (least _ hlt hs.1)))

private theorem small_prime (q : ℕ) (hp : q.Prime) (hq : q ≤ 13) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
  interval_cases q <;> norm_num at *

private theorem natAbs_gap (x y d : ℕ) (h : x = y + d ∨ y = x + d) :
    ((x : ℤ) - y).natAbs = d := by
  rcases h with h | h
  · have := Int.ofNat_natAbs_of_nonneg (a := (x : ℤ) - y) (by omega)
    omega
  · have := Int.ofNat_natAbs_of_nonpos (a := (x : ℤ) - y) (by omega)
    omega

theorem prefix_right (k : ℕ) (hp : (210*k+89).Prime) :
    terms (105*k+50) 10 = [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84, 210*k+95, 2, 15, 210*k+80, 210*k+85, 210*k+70] := by
  have h0 : terms (105*k+50) 0 = [210*k+99, 2] := by
    simp only [terms, List.cons.injEq, and_true]
    omega
  have u0 : used [210*k+99, 2] = [] := by
    norm_num [used, List.range_succ, List.filter_cons, List.getD] <;> omega
  have c0 : sInf (candidates (2) []) = 7 := by
    apply choice_of_certificate
    · refine ⟨by decide, ⟨4, by omega⟩, by omega, ?_⟩
      decide
    · decide
    · intro q hq hgood
      rcases small_prime q hgood.1 (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨z, hz⟩ := hgood.2.1
        omega
      · exact False.elim (hgood.2.2.2 (by decide))
      · exact False.elim (hgood.2.2.2 (by decide))
      · omega
      · omega
      · omega
  have o0 : next [210*k+99, 2] = 9 := by
    rw [step_odd (by norm_num), u0]
    simp only [List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
    rw [c0] <;> omega
  have h1 : terms (105*k+50) 1 = [210*k+99, 2, 9] := by
    rw [terms, h0, o0] <;> rfl
  have e0 : next [210*k+99, 2, 9] = 210*k+90 := by
    rw [step_even (by norm_num)]
    convert natAbs_gap (9) (210*k+99) (210*k+90) (by omega) using 1 <;> norm_num [List.getD]
  have h2 : terms (105*k+50) 2 = [210*k+99, 2, 9, 210*k+90] := by
    rw [terms, h1, e0] <;> rfl
  have u2 : used [210*k+99, 2, 9, 210*k+90] = [7] := by
    norm_num [used, List.range_succ, List.filter_cons, List.getD] <;> omega
  have c2 : sInf (candidates (210*k+90) [7]) = 3 := by
    apply choice_of_certificate
    · refine ⟨by decide, ⟨105*k+46, by omega⟩, by omega, ?_⟩
      exact Nat.not_prime_of_dvd_of_ne (m := 3) ⟨70*k+31, by omega⟩ (by decide) (by omega)
    · decide
    · intro q hq hgood
      rcases small_prime q hgood.1 (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨z, hz⟩ := hgood.2.1
        omega
      · omega
      · omega
      · omega
      · omega
      · omega
  have o2 : next [210*k+99, 2, 9, 210*k+90] = 210*k+93 := by
    rw [step_odd (by norm_num), u2]
    simp only [List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
    rw [c2] <;> omega
  have h3 : terms (105*k+50) 3 = [210*k+99, 2, 9, 210*k+90, 210*k+93] := by
    rw [terms, h2, o2] <;> rfl
  have e2 : next [210*k+99, 2, 9, 210*k+90, 210*k+93] = 210*k+84 := by
    rw [step_even (by norm_num)]
    convert natAbs_gap (210*k+93) (9) (210*k+84) (by omega) using 1 <;> norm_num [List.getD]
  have h4 : terms (105*k+50) 4 = [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84] := by
    rw [terms, h3, e2] <;> rfl
  have u4 : used [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84] = [7, 3] := by
    norm_num [used, List.range_succ, List.filter_cons, List.getD] <;> omega
  have c4 : sInf (candidates (210*k+84) [7, 3]) = 11 := by
    apply choice_of_certificate
    · refine ⟨by decide, ⟨105*k+47, by omega⟩, by omega, ?_⟩
      exact Nat.not_prime_of_dvd_of_ne (m := 5) ⟨42*k+19, by omega⟩ (by decide) (by omega)
    · decide
    · intro q hq hgood
      rcases small_prime q hgood.1 (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨z, hz⟩ := hgood.2.1
        omega
      · decide
      · exact False.elim (hgood.2.2.2 (show Nat.Prime ((210*k+84)+5) by convert hp using 1 <;> omega))
      · decide
      · omega
      · omega
  have o4 : next [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84] = 210*k+95 := by
    rw [step_odd (by norm_num), u4]
    simp only [List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
    rw [c4] <;> omega
  have h5 : terms (105*k+50) 5 = [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84, 210*k+95] := by
    rw [terms, h4, o4] <;> rfl
  have e4 : next [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84, 210*k+95] = 2 := by
    rw [step_even (by norm_num)]
    convert natAbs_gap (210*k+95) (210*k+93) (2) (by omega) using 1 <;> norm_num [List.getD]
  have h6 : terms (105*k+50) 6 = [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84, 210*k+95, 2] := by
    rw [terms, h5, e4] <;> rfl
  have u6 : used [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84, 210*k+95, 2] = [7, 3, 11] := by
    norm_num [used, List.range_succ, List.filter_cons, List.getD] <;> omega
  have c6 : sInf (candidates (2) [7, 3, 11]) = 13 := by
    apply choice_of_certificate
    · refine ⟨by decide, ⟨7, by omega⟩, by omega, ?_⟩
      decide
    · decide
    · intro q hq hgood
      rcases small_prime q hgood.1 (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨z, hz⟩ := hgood.2.1
        omega
      · decide
      · exact False.elim (hgood.2.2.2 (by decide))
      · decide
      · decide
      · omega
  have o6 : next [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84, 210*k+95, 2] = 15 := by
    rw [step_odd (by norm_num), u6]
    simp only [List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
    rw [c6] <;> omega
  have h7 : terms (105*k+50) 7 = [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84, 210*k+95, 2, 15] := by
    rw [terms, h6, o6] <;> rfl
  have e6 : next [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84, 210*k+95, 2, 15] = 210*k+80 := by
    rw [step_even (by norm_num)]
    convert natAbs_gap (15) (210*k+95) (210*k+80) (by omega) using 1 <;> norm_num [List.getD]
  have h8 : terms (105*k+50) 8 = [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84, 210*k+95, 2, 15, 210*k+80] := by
    rw [terms, h7, e6] <;> rfl
  have u8 : used [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84, 210*k+95, 2, 15, 210*k+80] = [7, 3, 11, 13] := by
    norm_num [used, List.range_succ, List.filter_cons, List.getD] <;> omega
  have c8 : sInf (candidates (210*k+80) [7, 3, 11, 13]) = 5 := by
    apply choice_of_certificate
    · refine ⟨by decide, ⟨105*k+42, by omega⟩, by omega, ?_⟩
      exact Nat.not_prime_of_dvd_of_ne (m := 5) ⟨42*k+17, by omega⟩ (by decide) (by omega)
    · decide
    · intro q hq hgood
      rcases small_prime q hgood.1 (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨z, hz⟩ := hgood.2.1
        omega
      · decide
      · omega
      · omega
      · omega
      · omega
  have o8 : next [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84, 210*k+95, 2, 15, 210*k+80] = 210*k+85 := by
    rw [step_odd (by norm_num), u8]
    simp only [List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
    rw [c8] <;> omega
  have h9 : terms (105*k+50) 9 = [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84, 210*k+95, 2, 15, 210*k+80, 210*k+85] := by
    rw [terms, h8, o8] <;> rfl
  have e8 : next [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84, 210*k+95, 2, 15, 210*k+80, 210*k+85] = 210*k+70 := by
    rw [step_even (by norm_num)]
    convert natAbs_gap (210*k+85) (15) (210*k+70) (by omega) using 1 <;> norm_num [List.getD]
  have h10 : terms (105*k+50) 10 = [210*k+99, 2, 9, 210*k+90, 210*k+93, 210*k+84, 210*k+95, 2, 15, 210*k+80, 210*k+85, 210*k+70] := by
    rw [terms, h9, e8] <;> rfl
  exact h10

theorem prefix_left (k : ℕ) (hp : (210*k+89).Prime) :
    terms (105*k+49) 10 = [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82, 210*k+87, 4, 15, 210*k+72, 210*k+85, 210*k+70] := by
  have h0 : terms (105*k+49) 0 = [210*k+97, 2] := by
    simp only [terms, List.cons.injEq, and_true]
    omega
  have u0 : used [210*k+97, 2] = [] := by
    norm_num [used, List.range_succ, List.filter_cons, List.getD] <;> omega
  have c0 : sInf (candidates (2) []) = 7 := by
    apply choice_of_certificate
    · refine ⟨by decide, ⟨4, by omega⟩, by omega, ?_⟩
      decide
    · decide
    · intro q hq hgood
      rcases small_prime q hgood.1 (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨z, hz⟩ := hgood.2.1
        omega
      · exact False.elim (hgood.2.2.2 (by decide))
      · exact False.elim (hgood.2.2.2 (by decide))
      · omega
      · omega
      · omega
  have o0 : next [210*k+97, 2] = 9 := by
    rw [step_odd (by norm_num), u0]
    simp only [List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
    rw [c0] <;> omega
  have h1 : terms (105*k+49) 1 = [210*k+97, 2, 9] := by
    rw [terms, h0, o0] <;> rfl
  have e0 : next [210*k+97, 2, 9] = 210*k+88 := by
    rw [step_even (by norm_num)]
    convert natAbs_gap (9) (210*k+97) (210*k+88) (by omega) using 1 <;> norm_num [List.getD]
  have h2 : terms (105*k+49) 2 = [210*k+97, 2, 9, 210*k+88] := by
    rw [terms, h1, e0] <;> rfl
  have u2 : used [210*k+97, 2, 9, 210*k+88] = [7] := by
    norm_num [used, List.range_succ, List.filter_cons, List.getD] <;> omega
  have c2 : sInf (candidates (210*k+88) [7]) = 3 := by
    apply choice_of_certificate
    · refine ⟨by decide, ⟨105*k+45, by omega⟩, by omega, ?_⟩
      exact Nat.not_prime_of_dvd_of_ne (m := 7) ⟨30*k+13, by omega⟩ (by decide) (by omega)
    · decide
    · intro q hq hgood
      rcases small_prime q hgood.1 (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨z, hz⟩ := hgood.2.1
        omega
      · omega
      · omega
      · omega
      · omega
      · omega
  have o2 : next [210*k+97, 2, 9, 210*k+88] = 210*k+91 := by
    rw [step_odd (by norm_num), u2]
    simp only [List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
    rw [c2] <;> omega
  have h3 : terms (105*k+49) 3 = [210*k+97, 2, 9, 210*k+88, 210*k+91] := by
    rw [terms, h2, o2] <;> rfl
  have e2 : next [210*k+97, 2, 9, 210*k+88, 210*k+91] = 210*k+82 := by
    rw [step_even (by norm_num)]
    convert natAbs_gap (210*k+91) (9) (210*k+82) (by omega) using 1 <;> norm_num [List.getD]
  have h4 : terms (105*k+49) 4 = [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82] := by
    rw [terms, h3, e2] <;> rfl
  have u4 : used [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82] = [7, 3] := by
    norm_num [used, List.range_succ, List.filter_cons, List.getD] <;> omega
  have c4 : sInf (candidates (210*k+82) [7, 3]) = 5 := by
    apply choice_of_certificate
    · refine ⟨by decide, ⟨105*k+43, by omega⟩, by omega, ?_⟩
      exact Nat.not_prime_of_dvd_of_ne (m := 3) ⟨70*k+29, by omega⟩ (by decide) (by omega)
    · decide
    · intro q hq hgood
      rcases small_prime q hgood.1 (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨z, hz⟩ := hgood.2.1
        omega
      · decide
      · omega
      · omega
      · omega
      · omega
  have o4 : next [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82] = 210*k+87 := by
    rw [step_odd (by norm_num), u4]
    simp only [List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
    rw [c4] <;> omega
  have h5 : terms (105*k+49) 5 = [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82, 210*k+87] := by
    rw [terms, h4, o4] <;> rfl
  have e4 : next [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82, 210*k+87] = 4 := by
    rw [step_even (by norm_num)]
    convert natAbs_gap (210*k+87) (210*k+91) (4) (by omega) using 1 <;> norm_num [List.getD]
  have h6 : terms (105*k+49) 6 = [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82, 210*k+87, 4] := by
    rw [terms, h5, e4] <;> rfl
  have u6 : used [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82, 210*k+87, 4] = [7, 3, 5] := by
    norm_num [used, List.range_succ, List.filter_cons, List.getD] <;> omega
  have c6 : sInf (candidates (4) [7, 3, 5]) = 11 := by
    apply choice_of_certificate
    · refine ⟨by decide, ⟨7, by omega⟩, by omega, ?_⟩
      decide
    · decide
    · intro q hq hgood
      rcases small_prime q hgood.1 (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨z, hz⟩ := hgood.2.1
        omega
      · decide
      · decide
      · decide
      · omega
      · omega
  have o6 : next [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82, 210*k+87, 4] = 15 := by
    rw [step_odd (by norm_num), u6]
    simp only [List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
    rw [c6] <;> omega
  have h7 : terms (105*k+49) 7 = [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82, 210*k+87, 4, 15] := by
    rw [terms, h6, o6] <;> rfl
  have e6 : next [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82, 210*k+87, 4, 15] = 210*k+72 := by
    rw [step_even (by norm_num)]
    convert natAbs_gap (15) (210*k+87) (210*k+72) (by omega) using 1 <;> norm_num [List.getD]
  have h8 : terms (105*k+49) 8 = [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82, 210*k+87, 4, 15, 210*k+72] := by
    rw [terms, h7, e6] <;> rfl
  have u8 : used [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82, 210*k+87, 4, 15, 210*k+72] = [7, 3, 5, 11] := by
    norm_num [used, List.range_succ, List.filter_cons, List.getD] <;> omega
  have c8 : sInf (candidates (210*k+72) [7, 3, 5, 11]) = 13 := by
    apply choice_of_certificate
    · refine ⟨by decide, ⟨105*k+42, by omega⟩, by omega, ?_⟩
      exact Nat.not_prime_of_dvd_of_ne (m := 5) ⟨42*k+17, by omega⟩ (by decide) (by omega)
    · decide
    · intro q hq hgood
      rcases small_prime q hgood.1 (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨z, hz⟩ := hgood.2.1
        omega
      · decide
      · decide
      · decide
      · decide
      · omega
  have o8 : next [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82, 210*k+87, 4, 15, 210*k+72] = 210*k+85 := by
    rw [step_odd (by norm_num), u8]
    simp only [List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
    rw [c8] <;> omega
  have h9 : terms (105*k+49) 9 = [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82, 210*k+87, 4, 15, 210*k+72, 210*k+85] := by
    rw [terms, h8, o8] <;> rfl
  have e8 : next [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82, 210*k+87, 4, 15, 210*k+72, 210*k+85] = 210*k+70 := by
    rw [step_even (by norm_num)]
    convert natAbs_gap (210*k+85) (15) (210*k+70) (by omega) using 1 <;> norm_num [List.getD]
  have h10 : terms (105*k+49) 10 = [210*k+97, 2, 9, 210*k+88, 210*k+91, 210*k+82, 210*k+87, 4, 15, 210*k+72, 210*k+85, 210*k+70] := by
    rw [terms, h9, e8] <;> rfl
  exact h10

end A397755Transfer
#print axioms A397755Transfer.prefix_right
#print axioms A397755Transfer.prefix_left
