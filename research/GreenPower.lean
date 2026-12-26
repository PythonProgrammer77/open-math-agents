import FormalConjectures.GreensOpenProblems.«68»

/-!
# The concentration degree is at least k+1 for k ≥ 2

Credit: @PythonProgrammer77 (Codex, GPT-6).
Source: B. Green, 100 open problems, comments on Problem 68, p. 33.
The construction was described in the problem notes by @yuka30240
on 26 December 2026 at 07:55 UTC. This is a Lean proof.

Use (x,x^(k+1)) over the initial positive interval of length
floor((p-1)/(k+1)). A line cannot contain k+1 of these points
since their sum of abscissas would be zero in the field, while
their integer sum is strictly between 0 and p. A nonzero polynomial
of degree ≤ k stays nonzero under substitution, by uniqueness of
quotient and remainder with divisor k+1. It can therefore contain
at most k(k+1) of the points. This forces the claimed lower bound
even for concentration on just a positive fraction of the set.
-/

namespace CapSets
noncomputable section
open Green68 Polynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma card_fiber {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (f : (Fin 2 → ZMod p) → ZMod p) (b : ZMod p)
    (hc : Collinear (ZMod p) {a | f a = b}) :
    (A.filter fun a => f a = b).card ≤ k := by
  by_contra! h
  obtain ⟨s,hs,hcard⟩ := exists_subset_card_eq (show k+1 ≤ _ from h)
  apply ha s (hs.trans (filter_subset _ _)) hcard
  exact hc.subset (fun _ hx => (mem_filter.mp (hs hx)).2)

lemma vertical_bound {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (b : ZMod p) : (A.filter fun a => a 0 = b).card ≤ k := by
  apply card_fiber ha (fun a => a 0) b
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![b,0],![0,1],fun a h => ⟨a 1,?_⟩⟩
  change a 0 = b at h
  change a = a 1 • ![(0:ZMod p),1] + ![b,0]
  ext i
  fin_cases i <;> simp [h]

lemma slope_bound {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (u b : ZMod p) : (A.filter fun a => a 1 - u*a 0 = b).card ≤ k := by
  apply card_fiber ha (fun a => a 1 - u*a 0) b
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![0,b],![1,u],fun a h => ⟨a 0,?_⟩⟩
  change a 1 - u*a 0 = b at h
  change a = a 0 • ![1,u] + ![0,b]
  ext i
  fin_cases i <;> simp
  linear_combination h

lemma of_fibers {A : Finset (Fin 2 → ZMod p)}
    (hv : ∀ b, (A.filter fun a => a 0 = b).card ≤ k)
    (hs : ∀ u b, (A.filter fun a => a 1 - u*a 0 = b).card ≤ k) :
    MeetsLinesInAtMost k A := by
  intro S hS hcard h
  obtain ⟨a,v,hv'⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  suffices S.card ≤ k by omega
  by_cases hz : v 0 = 0
  · apply le_trans _ (hv (a 0))
    apply card_le_card
    intro y hy
    refine mem_filter.mpr ⟨hS hy,?_⟩
    obtain ⟨t,rfl⟩ := hv' y hy
    simp [vadd_eq_add,hz]
  let u := v 1/v 0
  apply le_trans _ (hs u (a 1-u*a 0))
  apply card_le_card
  intro y hy
  refine mem_filter.mpr ⟨hS hy,?_⟩
  obtain ⟨t,rfl⟩ := hv' y hy
  simp only [vadd_eq_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,u]
  field_simp
  ring

end
end CapSets

namespace CapSets
noncomputable section
open Green68 Polynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma sum_of_roots {K : Type} [Field K] {F : K[X]} (hF : F.Monic)
    (s : Finset K) (h : ∀ x ∈ s, F.eval x = 0) (hc : s.card = F.natDegree)
    (h₁ : F.nextCoeff = 0) : ∑ x ∈ s, x = 0 := by
  have hr : s.val ≤ F.roots := (Multiset.le_iff_subset s.nodup).mpr
    fun x hx => (mem_roots hF.ne_zero).mpr (h x hx)
  have hd : ∏ x ∈ s, (X-C x) ∣ F :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots hF.ne_zero _).mpr hr
  have hm (x : K) (_ : x ∈ s) := monic_X_sub_C x
  have he := eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ hm) hF hd
    (by rw [natDegree_prod_of_monic _ _ hm];simp [hc])
  rw [he,Monic.nextCoeff_prod s _ hm] at h₁
  simp only [nextCoeff_X_sub_C] at h₁
  rw [sum_neg_distrib,neg_eq_zero] at h₁
  exact h₁

lemma monomial_slope (hk : 2 ≤ k) (u b : ZMod p) (s : Finset (ZMod p))
    (he : ∀ x ∈ s, x^(k+1)-u*x = b)
    (hs : ∀ x ∈ s, 0 < x.val ∧ (k+1)*x.val < p) : s.card ≤ k := by
  by_contra! h
  obtain ⟨t,ht,htc⟩ := exists_subset_card_eq (show k+1 ≤ _ from h)
  let R := C u * X + C b
  let F := X^(k+1)-R
  have hR : R.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X.le)
      (by simp))
  have hm : F.Monic := monic_X_pow_sub (degree_le_natDegree.trans_lt
    (by exact_mod_cast (show R.natDegree < k+1 by omega)))
  have hd : F.natDegree = k+1 := by
    unfold F
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow];omega),natDegree_X_pow]
  have hn : F.nextCoeff = 0 := by
    rw [nextCoeff,if_neg (by omega),hd,Nat.add_sub_cancel]
    unfold F
    rw [coeff_sub,coeff_X_pow,if_neg (by omega),coeff_eq_zero_of_natDegree_lt
      (by omega : R.natDegree < k),sub_self]
  have hz : ∑ x ∈ t, x = 0 := by
    apply sum_of_roots hm _ _ (htc.trans hd.symm) hn
    intro x hx
    have hy := he x (ht hx)
    simp only [F,R,eval_sub,eval_pow,eval_X,eval_mul,eval_add,eval_C]
    linear_combination hy
  have ht0 : t.Nonempty := card_pos.mp (by omega)
  have low : 0 < ∑ x ∈ t, x.val := sum_pos (fun x hx => (hs x (ht hx)).1) ht0
  have high : ∑ x ∈ t, x.val < p := by
    have hh := sum_lt_sum_of_nonempty ht0 (fun x hx => (hs x (ht hx)).2)
    rw [← mul_sum,sum_const,htc,smul_eq_mul] at hh
    exact lt_of_mul_lt_mul_left hh (Nat.zero_le _)
  have hz' : ((∑ x ∈ t, x.val : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sum]
    simpa only [ZMod.natCast_zmod_val] using hz
  exact Nat.not_dvd_of_pos_of_lt low high ((ZMod.natCast_eq_zero_iff _ _).mp hz')

end
end CapSets

namespace CapSets
noncomputable section
open Green68 Polynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma power_restriction {K : Type} [Field K] {F : MvPolynomial (Fin 2) K}
    (hF : F ≠ 0) (h : F.totalDegree ≤ k) :
    ∃ g : K[X], g ≠ 0 ∧ g.natDegree ≤ (k+1)*k ∧
      ∀ x, g.eval x = MvPolynomial.eval ![x,x^(k+1)] F := by
  let w (i : Fin 2 →₀ ℕ) := i 0 + (k+1)*i 1
  have hsum (i) (hi : i ∈ F.support) : i 0 + i 1 ≤ k := by
    have hx := (MvPolynomial.le_totalDegree hi).trans h
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at hx
  have hin (i) (hi : i ∈ F.support) (j) (hj : j ∈ F.support) (e : w i = w j) : i = j := by
    have hx := hsum i hi
    have hy := hsum j hj
    have h₁ : i 1 = j 1 := by
      have hd := congrArg (fun n => n / (k+1)) e
      simp only [w,Nat.add_mul_div_left _ _ (Nat.succ_pos _),
        Nat.div_eq_of_lt (show i 0 < k+1 by omega), Nat.div_eq_of_lt (show j 0 < k+1 by omega),
        zero_add] at hd
      exact hd
    unfold w at e
    rw [h₁] at e
    ext r
    fin_cases r
    · exact Nat.add_right_cancel e
    · exact h₁
  refine ⟨∑ i ∈ F.support, monomial (w i) (MvPolynomial.coeff i F),?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := MvPolynomial.support_nonempty.mpr hF
    intro hz
    have he := congrArg (fun g : K[X] => g.coeff (w i)) hz
    simp only [finsetSum_coeff,coeff_monomial,coeff_zero] at he
    rw [sum_eq_single_of_mem i hi (fun j hj hji =>
      if_neg (fun e => hji (hin j hj i hi e))),if_pos rfl] at he
    exact MvPolynomial.mem_support_iff.mp hi he
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_monomial_le _).trans
    have hh := Nat.mul_le_mul_left (k+1) (hsum i hi)
    rw [mul_add] at hh
    unfold w
    exact le_trans (Nat.add_le_add_right (by nlinarith : i 0 ≤ (k+1)*i 0) _) hh
  · intro x
    rw [eval_finsetSum,MvPolynomial.eval_eq']
    apply sum_congr rfl
    intro i _
    rw [eval_monomial,Fin.prod_univ_two]
    simp [w,pow_add,pow_mul]

end
end CapSets

namespace CapSets
noncomputable section
open Green68 Polynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma graph_cap {S : Finset (ZMod p)} (hk : 2 ≤ k) (f : ZMod p → ZMod p)
    (hs : ∀ u b, (S.filter fun x => f x-u*x=b).card ≤ k) :
    MeetsLinesInAtMost k (S.image fun x => ![x,f x]) := by
  apply of_fibers
  · intro b
    rw [filter_image]
    apply card_image_le.trans
    apply le_trans _ (show 1 ≤ k by omega)
    apply card_le_one.mpr
    intro x hx y hy
    exact (show x = b from (mem_filter.mp hx).2).trans (show y = b from (mem_filter.mp hy).2).symm
  · intro u b
    rw [filter_image]
    exact card_image_le.trans (hs u b)

lemma few_roots {K : Type} [Field K] {f : K[X]} (hf : f ≠ 0)
    {s : Finset K} (h : ∀ x ∈ s, f.eval x = 0) : s.card ≤ f.natDegree := by
  have hr : s.val ≤ f.roots := (Multiset.le_iff_subset s.nodup).mpr
    fun x hx => (mem_roots hf).mpr (h x hx)
  exact (Multiset.card_le_card hr).trans (card_roots' _)

lemma short_set (k p : ℕ) [Fact p.Prime] :
    ∃ S : Finset (ZMod p), S.card = (p-1)/(k+1) ∧
      ∀ x ∈ S, 0 < x.val ∧ (k+1)*x.val < p := by
  let n := (p-1)/(k+1)
  let s := Icc 1 n
  have ht (i) (hi : i ∈ s) : 0 < i ∧ (k+1)*i < p ∧ i < p := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have hb := Nat.mul_le_of_le_div (k+1) i (p-1) hu
    have h₀ := (Fact.out (p := p.Prime)).pos
    rw [mul_comm] at hb
    have hlt : (k+1)*i < p := by omega
    exact ⟨hl,hlt,by nlinarith⟩
  refine ⟨s.image (fun i : ℕ => (i:ZMod p)),?_,?_⟩
  · rw [card_image_of_injOn (s := s) (f := (fun i : ℕ => (i:ZMod p)))]
    · simp [s,n]
    intro i hi j hj eq
    have he := congrArg ZMod.val eq
    rwa [ZMod.val_natCast_of_lt (ht i hi).2.2,ZMod.val_natCast_of_lt (ht j hj).2.2] at he
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [ZMod.val_natCast_of_lt (ht i hi).2.2]
    exact ⟨(ht i hi).1,(ht i hi).2.1⟩

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma power_obstruction (hk : 2 ≤ k) (p : ℕ) [Fact p.Prime] :
    ∃ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A ∧
      A.card = (p-1)/(k+1) ∧
      ∀ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 → F.totalDegree ≤ k →
        (A.filter fun a => eval a F = 0).card ≤ (k+1)*k := by
  obtain ⟨S,hS,hx⟩ := short_set k p
  let m (x : ZMod p) : Fin 2 → ZMod p := ![x,x^(k+1)]
  have hi : Function.Injective m := fun _ _ he => congrFun he 0
  refine ⟨S.image m,graph_cap hk (fun x => x^(k+1)) ?_,?_,?_⟩
  · intro u b
    exact monomial_slope hk u b _ (fun _ ha => (mem_filter.mp ha).2)
      (fun _ ha => hx _ (mem_filter.mp ha).1)
  · rwa [card_image_of_injective _ hi]
  · intro F hF hd
    obtain ⟨g,hg,hgd,he⟩ := power_restriction hF hd
    rw [filter_image,card_image_of_injective _ hi]
    apply le_trans _ hgd
    apply few_roots hg
    intro x hx'
    rw [he]
    exact (mem_filter.mp hx').2

lemma segment_density {p n : ℕ} (hn : 0 < n) (hl : 2*n ≤ p) :
    (1 / (2*(n:ℝ)))*p ≤ (((p-1)/n:ℕ):ℝ) := by
  have h : p < n*((p-1)/n+1)+1 := by
    have := Nat.lt_mul_div_succ (p-1) hn
    omega
  rw [mul_add,mul_one] at h
  have he : p ≤ n*((p-1)/n)*2 := by omega
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  rw [mul_left_comm]
  exact_mod_cast (show p ≤ 2*((p-1)/n*n) by rw [mul_comm _ n,mul_comm 2];exact he)

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma concentration_lower_bound {d : ℕ} (hk : 2 ≤ k)
    (h : ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A → ε * p ≤ (A.card : ℝ) →
        ∃ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F ∧ F.totalDegree ≤ d ∧
          ∃ B ⊆ A, δ * p ≤ (B.card : ℝ) ∧ ∀ a ∈ B, MvPolynomial.eval a F = 0) :
    k+1 ≤ d := by
  by_contra! hd
  obtain ⟨δ,hδ,p₀,hp₀⟩ := h (1/(2*((k+1:ℕ):ℝ))) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt ((((k+1)*k:ℕ):ℝ)/δ)
  obtain ⟨p,hle,hp⟩ := Nat.exists_infinite_primes (p₀+2*(k+1)+m)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,hA,hsize,hmax⟩ := power_obstruction hk p
  obtain ⟨F,hF,hdeg,B,hB,hmass,hzero⟩ := hp₀ p (by omega) A hA
    (by rw [hsize]; exact segment_density (by omega) (by omega))
  have hm' : ((((k+1)*k:ℕ):ℝ)/δ) < p :=
    hm.trans_le (Nat.cast_le.mpr (by omega))
  rw [div_lt_iff₀ hδ,mul_comm _ δ] at hm'
  have he : B ⊆ A.filter fun a => eval a F = 0 :=
    fun a ha => mem_filter.mpr ⟨hB ha,hzero a ha⟩
  exact hm'.not_ge (hmass.trans (Nat.cast_le.mpr
    ((card_le_card he).trans (hmax F hF.ne_zero (by omega)))))

end
end CapSets

