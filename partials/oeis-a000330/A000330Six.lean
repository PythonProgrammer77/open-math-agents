import OMAStatements.S_oeis_a000330


namespace PyramidalSix
open OMA.S_oeis_a000330

-- The denominator and square-pair lemmas come from oeis-a000330.R3.H2.R1.
private theorem six_mul_pyramidal (r : ℕ) (n : ℤ) :
    6 * generalizedPolygonalPyramidal r n =
      ((r : ℤ) - 2) * n ^ 3 + 3 * n ^ 2 + (5 - (r : ℤ)) * n := by
  have pair_even := Int.two_dvd_mul_add_one n
  have triple_even : (2 : ℤ) ∣ (n - 1) * n * (n + 1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right pair_even _
  have triple_three : (3 : ℤ) ∣ (n - 1) * n * (n + 1) := by
    have residues : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases residues with zero | one | two
    · have divides : (3 : ℤ) ∣ n := Int.dvd_of_emod_eq_zero zero
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right divides _) _
    · have divides : (3 : ℤ) ∣ n - 1 := Int.dvd_of_emod_eq_zero (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left divides _) _
    · have divides : (3 : ℤ) ∣ n + 1 := Int.dvd_of_emod_eq_zero (by omega)
      exact dvd_mul_of_dvd_right divides _
  have triple_six : (6 : ℤ) ∣ (n - 1) * n * (n + 1) := by omega
  have pair_six : (6 : ℤ) ∣ 3 * (n * (n + 1)) := by omega
  have numerator_six : (6 : ℤ) ∣ n * (n + 1) * (((r : ℤ) - 2) * n - ((r : ℤ) - 5)) := by
    rw [show n * (n + 1) * (((r : ℤ) - 2) * n - ((r : ℤ) - 5)) =
      ((r : ℤ) - 2) * ((n - 1) * n * (n + 1)) + 3 * (n * (n + 1)) by ring]
    exact dvd_add (dvd_mul_of_dvd_right triple_six _) pair_six
  rw [generalizedPolygonalPyramidal, mul_comm 6, Int.ediv_mul_cancel numerator_six]
  ring

private theorem square_pair (r : ℕ) (n : ℤ) :
    generalizedPolygonalPyramidal r n + generalizedPolygonalPyramidal r (-n) = n ^ 2 := by
  have cleared : 6 * (generalizedPolygonalPyramidal r n +
      generalizedPolygonalPyramidal r (-n)) = 6 * n ^ 2 := by
    linear_combination six_mul_pyramidal r n + six_mul_pyramidal r (-n)
  omega

private theorem prime_progression {m : ℕ} (hm : 0 < m) (h4 : m % 4 ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ ∃ t : ℤ, (p : ℤ) + 1 = m*t := by
  let k : ℤ := if m % 2 = 0 then 1 else 2
  have ha : (k*(m:ℤ) - 1) % 4 = 1 := by dsimp [k]; split <;> omega
  have cm : IsCoprime (k*(m:ℤ)-1) (m : ℤ) := ⟨-1,k,by ring⟩
  have c4 : IsCoprime (k*(m:ℤ)-1) 4 := by
    refine ⟨1,-((k*(m:ℤ)-1)/4), ?_⟩
    simp only [one_mul, neg_mul]
    omega
  have cc : IsCoprime (k*(m:ℤ)-1) ((4*m : ℕ) : ℤ) := by
    push_cast
    exact c4.mul_right cm
  obtain ⟨p, _, hp, he⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega : 4*m ≠ 0) cc
  have hmod : (p : ℤ) ≡ k*(m:ℤ)-1 [ZMOD 4] := he.of_dvd (by push_cast; exact dvd_mul_right _ _)
  change (p:ℤ) % 4 = _ at hmod
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp he
  push_cast at hj
  refine ⟨p,hp,by omega,k-4*j, ?_⟩
  linear_combination -hj

private theorem primitive_coordinates {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) :
    ∃ a b l k : ℤ, a^2+b^2=(p:ℤ) ∧ a*l+b*k=1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have co : a.Coprime b := by
    apply Nat.coprime_of_dvd
    intro q hq qa qb
    apply Nat.squarefree_iff_prime_squarefree.mp hp.squarefree q hq
    rw [← hab, pow_two, pow_two]
    exact dvd_add (Nat.mul_dvd_mul qa qa) (Nat.mul_dvd_mul qb qb)
  obtain ⟨l,k,hb⟩ := co.isCoprime
  exact ⟨a,b,l,k,by exact_mod_cast hab, by simpa [mul_comm] using hb⟩

private theorem represented_by_form (a b p l k N : ℤ) (hp : p % 4 = 1)
    (hs : a^2+b^2=p) (hb : a*l+b*k=1) :
    ∃ x y v : ℤ, x^2+y^2-p*v^2=N := by
  obtain ⟨l',k',hb',even⟩ : ∃ l' k' : ℤ, a*l'+b*k'=1 ∧ (N-l'^2-k'^2)%2=0 := by
    by_cases he : (N-l^2-k^2)%2=0
    · exact ⟨l,k,hb,he⟩
    · refine ⟨l+b,k-a,by linear_combination hb,?_⟩
      have id : N-(l+b)^2-(k-a)^2 = (N-l^2-k^2)-p-2*(l*b-k*a) := by linear_combination -hs
      omega
  let v := (N-l'^2-k'^2)/2
  have vv : 2*v=N-l'^2-k'^2 := by dsimp [v]; omega
  refine ⟨a*v+l',b*v+k',v,?_⟩
  linear_combination v^2 * hs + 2*v*hb' + vv

private theorem offset_pair (r : ℕ) (s v : ℤ) :
    generalizedPolygonalPyramidal r (s+v) + generalizedPolygonalPyramidal r (s-v) =
     2 * generalizedPolygonalPyramidal r s + (((r : ℤ)-2)*s+1)*v^2 := by
  nlinarith only [six_mul_pyramidal r (s+v), six_mul_pyramidal r (s-v), six_mul_pyramidal r s]

theorem six_summands_of_mod_four {r : ℕ} (hr : 3 ≤ r) (h4 : (r-2)%4 ≠ 0) (z : ℤ) :
    ∃ a b c d e f : ℤ, z = generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
      generalizedPolygonalPyramidal r c + generalizedPolygonalPyramidal r d +
      generalizedPolygonalPyramidal r e + generalizedPolygonalPyramidal r f := by
  obtain ⟨p,hp,pr,t,ht⟩ := prime_progression (by omega : 0 < r-2) h4
  rw [Nat.cast_sub (by omega : 2 ≤ r)] at ht
  obtain ⟨a,b,l,k,hp',hb⟩ := primitive_coordinates hp pr
  obtain ⟨x,y,v,hv⟩ := represented_by_form a b p l k (z-2*generalizedPolygonalPyramidal r (-t))
    (by exact_mod_cast pr) hp' hb
  refine ⟨x,-x,y,-y,-t+v,-t-v,?_⟩
  have pair := offset_pair r (-t) v
  have mult : ((r:ℤ)-2)*(-t)+1 = -(p:ℤ) := by push_cast at ht; linarith
  rw [mult] at pair
  nlinarith only [pair, square_pair r x, square_pair r y, hv]

private theorem half_center_prime {m : ℕ} (hm : m % 8 = 4) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ ∃ e : ℤ, (m:ℤ)*(2*e-1)+2 = -2*(p:ℤ) := by
  let k : ℤ := (m:ℤ)/8
  have me : (m:ℤ)=8*k+4 := by dsimp [k]; omega
  have co : IsCoprime (4*k+1) (m:ℤ) := ⟨4*k+1, -2*k, by rw [me]; ring⟩
  obtain ⟨p,_,hp,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega : m ≠ 0) co
  have mod4 : (p:ℤ) ≡ 4*k+1 [ZMOD 4] := he.of_dvd ⟨2*k+1,by omega⟩
  change (p:ℤ) % 4 = (4*k+1)%4 at mod4
  obtain ⟨e,eq⟩ := Int.modEq_iff_dvd.mp he
  refine ⟨p,hp,by omega,e,?_⟩
  linear_combination -2*eq - me

private theorem squares_minus_pronic {p : ℕ} (hp : p % 4 = 1) (a b l k N : ℤ)
    (hs : a^2+b^2=(p:ℤ)) (hb : a*l+b*k=1) :
    ∃ x y v : ℤ, x^2+y^2-p*v*(v+1)=N := by
  let h : ℤ := ((p:ℤ)+1)/2
  have hh : 2*h=p+1 := by dsimp [h]; omega
  let v := N-(h*l)^2-(h*k)^2
  refine ⟨a*v+h*l,b*v+h*k,v,?_⟩
  have hv : v = N-(h*l)^2-(h*k)^2 := rfl
  linear_combination v^2*hs+2*v*h*hb+v*hh+hv

theorem six_summands {r : ℕ} (hr : 3 ≤ r) (h8 : (r-2)%8 ≠ 0) (z : ℤ) :
    ∃ a b c d e f : ℤ, z = generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
      generalizedPolygonalPyramidal r c + generalizedPolygonalPyramidal r d +
      generalizedPolygonalPyramidal r e + generalizedPolygonalPyramidal r f := by
  by_cases h4 : (r-2)%4 ≠ 0
  · exact six_summands_of_mod_four hr h4 z
  obtain ⟨p,hp,pr,e,he⟩ := half_center_prime (show (r-2)%8=4 by omega)
  rw [Nat.cast_sub (by omega : 2 ≤ r)] at he
  norm_num only [Nat.cast_ofNat] at he
  obtain ⟨a,b,l,k,hp',hb⟩ := primitive_coordinates hp pr
  let K := generalizedPolygonalPyramidal r e + generalizedPolygonalPyramidal r (e-1)
  obtain ⟨x,y,v,hv⟩ := squares_minus_pronic pr a b l k (z-K) hp' hb
  have pair : generalizedPolygonalPyramidal r (e+v) + generalizedPolygonalPyramidal r (e-1-v) =
      K - p*v*(v+1) := by
    dsimp [K]
    nlinarith only [six_mul_pyramidal r (e+v), six_mul_pyramidal r (e-1-v),
      six_mul_pyramidal r e, six_mul_pyramidal r (e-1),
      congrArg (fun w : ℤ => w*v*(v+1)) he]
  refine ⟨x,-x,y,-y,e+v,e-1-v,?_⟩
  linarith only [square_pair r x, square_pair r y, pair, hv]

end PyramidalSix
