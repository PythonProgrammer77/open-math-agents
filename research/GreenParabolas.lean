import FormalConjectures.GreensOpenProblems.«68»

/-!
# Translated parabolas force degree at least 2k-2

Lean proof by @PythonProgrammer77 (Codex, GPT-6).
The construction and argument are from a note by @yuka30240 on the
bounded-intersection variant of Green's Problem 68.

For m=k-1, take m translates of y=x² over the same set of L abscissas,
where L is the integer part of p/(2m). Averaging allows us to choose
these abscissas with all squares in an interval of length L. Translate
the graphs vertically in steps of L. A double secant of slope u and
intercept b determines its graph index from u²+2b. At most one graph
can supply two points and all others supply at most one.

Polynomial division by the m graph equations shows that a nonzero
polynomial of degree below 2m must stay nonzero on at least one
component as a formal univariate polynomial. Hence at least L minus
twice its total degree points are missed. This applies even with
the incomplete-orbit restriction from the second reduction.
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
open Green68 Finset Filter
open scoped Classical
variable {p m L : ℕ} [hp : Fact p.Prime]

lemma interval_selection (hL : L ≤ p) :
    ∃ (j : ZMod p) (S : Finset (ZMod p)), S.card = L ∧
      ∀ x ∈ S, ∃ n : ℕ, n < L ∧ x^2 = j+n := by
  let U := (univ : Finset (ZMod p)) ×ˢ range L
  let f : ZMod p × ℕ → ZMod p := fun z => z.1^2 - z.2
  obtain ⟨j,_,h⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := U) (t := univ) (f := f) (n := L) (fun _ _ => mem_univ _) univ_nonempty (by simp [U])
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq h
  have hb (z) (hz : z ∈ B) : z.2 < L ∧ z.1^2 = j+z.2 := by
    obtain ⟨hz',he⟩ := mem_filter.mp (hB hz)
    exact ⟨mem_range.mp (mem_product.mp hz').2,sub_eq_iff_eq_add.mp he⟩
  refine ⟨j,B.image Prod.fst,?_,?_⟩
  · rw [card_image_of_injOn _ ,hc]
    intro z hz w hw e
    apply Prod.ext e
    have hh : (z.2 : ZMod p) = w.2 :=
      add_left_cancel ((hb z hz).2.symm.trans ((congrArg (·^2) e).trans (hb w hw).2))
    have ht := congrArg ZMod.val hh
    rwa [ZMod.val_natCast_of_lt ((hb z hz).1.trans_le hL),
      ZMod.val_natCast_of_lt ((hb w hw).1.trans_le hL)] at ht
  rintro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact ⟨z.2,hb z hz⟩

lemma double_secant (S : Finset (ZMod p)) (u b c : ZMod p)
    (hh : 1 < (S.filter fun x => x^2+c-u*x = b).card) :
    (S.filter fun x => x^2+c-u*x = b).card ≤ 2 ∧
      ∃ x ∈ S, ∃ y ∈ S, (x^2+c)+(y^2+c) = u^2+2*b := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hh
  obtain ⟨hxs,ex⟩ := mem_filter.mp hx
  obtain ⟨hys,ey⟩ := mem_filter.mp hy
  have key (w z : ZMod p) (hw : w^2+c-u*w = b) (hz : z^2+c-u*z = b) (hn : w ≠ z) :
      w+z = u := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (w-z)*(w+z-u) = 0 by linear_combination hw - hz)).resolve_left
    exact sub_ne_zero.mpr hn
  have es := key x y ex ey hxy
  refine ⟨le_trans (card_le_card ?_) (card_le_two (a := x) (b := y)),x,hxs,y,hys,?_⟩
  · intro w hw
    by_cases h : w = x
    · simp [h]
    have ew := key x w ex (mem_filter.mp hw).2 (Ne.symm h)
    have he : w = y := add_left_cancel (ew.trans es.symm)
    simp [he]
  linear_combination ex + ey + u*es

end
end CapSets

namespace CapSets
noncomputable section
open Green68 Finset Filter
open scoped Classical
variable {p m L : ℕ} [hp : Fact p.Prime]

lemma segment_bound (hm : 2*m*L ≤ p) (j : ZMod p) (S : Finset (ZMod p))
    (hs : ∀ x ∈ S, ∃ n : ℕ, n < L ∧ x^2 = j+n) (u b : ZMod p) (i : ℕ) (hi : i < m) :
    (S.filter fun x => x^2+(↑(i*L):ZMod p)-u*x = b).card ≤
      1 + if i = (u^2+2*b-(j+j)).val/(2*L) then 1 else 0 := by
  by_cases hc : (S.filter fun x => x^2+(↑(i*L):ZMod p)-u*x = b).card ≤ 1
  · exact hc.trans (Nat.le_add_right _ _)
  obtain ⟨h,x,hx,y,hy,he⟩ := double_secant _ _ _ _ (lt_of_not_ge hc)
  obtain ⟨n,hn,en⟩ := hs _ hx
  obtain ⟨r,hr,er⟩ := hs _ hy
  have eq : u^2+2*b-(j+j) = (↑(n+r+i*(2*L)):ZMod p) := by
    rw [← he,en,er]
    push_cast
    ring
  have hl : n+r < 2*L := by omega
  have hlt : n+r+i*(2*L) < p := by
    calc
      _ < 2*L+i*(2*L) := Nat.add_lt_add_right hl _
      _ = (i+1)*(2*L) := by ring
      _ ≤ m*(2*L) := Nat.mul_le_mul_right _ hi
      _ = 2*m*L := by ring
      _ ≤ p := hm
  rw [eq,ZMod.val_natCast_of_lt hlt,Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt hl,zero_add,if_pos rfl]
  exact h

def segments (S : Finset (ZMod p)) (m L : ℕ) : Finset (Fin 2 → ZMod p) :=
  (range m).biUnion fun i => S.image fun x => ![x,x^2+(↑(i*L):ZMod p)]

lemma segments_cap (hm : 2*m*L ≤ p) (j : ZMod p) (S : Finset (ZMod p))
    (hs : ∀ x ∈ S, ∃ n : ℕ, n < L ∧ x^2 = j+n) :
    MeetsLinesInAtMost (m+1) (segments S m L) := by
  apply of_fibers
  · intro b
    rw [segments,filter_biUnion]
    apply card_biUnion_le.trans
    apply le_trans (b := ∑ _i ∈ range m, (1 : ℕ))
    · apply sum_le_sum
      intro i _
      rw [filter_image]
      apply card_image_le.trans
      apply card_le_one.mpr
      intro x hx y hy
      exact (show x = b from (mem_filter.mp hx).2).trans (show y = b from (mem_filter.mp hy).2).symm
    simp
  intro u b
  rw [segments,filter_biUnion]
  apply card_biUnion_le.trans
  apply le_trans (b := ∑ i ∈ range m, (1 + if i = (u^2+2*b-(j+j)).val/(2*L) then 1 else 0 : ℕ))
  · apply sum_le_sum
    intro i hi
    rw [filter_image]
    exact card_image_le.trans (segment_bound hm j S hs u b i (mem_range.mp hi))
  rw [sum_add_distrib,sum_ite_eq']
  simp only [sum_const,card_range,smul_eq_mul,mul_one]
  split <;> omega

end
end CapSets

namespace CapSets
noncomputable section
open Green68 Finset Filter
open scoped Classical
variable {p m L : ℕ} [hp : Fact p.Prime]

open MvPolynomial
variable {K : Type} [Field K]

def graphEquation (c : K) : MvPolynomial (Fin 2) K := X 1 - (X 0 ^ 2 + C c)

def restrictGraph (c : K) : MvPolynomial (Fin 2) K →+* Polynomial K :=
  eval₂Hom Polynomial.C ![Polynomial.X,Polynomial.X ^ 2 + Polynomial.C c]

lemma equation_degree (c : K) : (graphEquation c).totalDegree = 2 := by
  have h : (X (0 : Fin 2)^2 + C c).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (by simp)
  have hu : (graphEquation c).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le (by simp) h)
  have hh : (X 0 ^ 2 : MvPolynomial (Fin 2) K) = X 1 - C c - graphEquation c := by
    rw [graphEquation]
    ring
  have hl := totalDegree_sub (X 1 - C c) (graphEquation c)
  rw [← hh,totalDegree_X_pow] at hl
  have hlo : (X (1 : Fin 2) - C c).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  omega

lemma restrict_dvd (c : K) (F : MvPolynomial (Fin 2) K) (h : restrictGraph c F = 0) :
    graphEquation c ∣ F := by
  let g : Polynomial K →+* MvPolynomial (Fin 2) K := Polynomial.eval₂RingHom C (X 0)
  let f := g.comp (restrictGraph c)
  have eq (i : Fin 2) : graphEquation c ∣ X i - f (X i) := by
    fin_cases i
    · simp [f,g,restrictGraph]
    simp [f,g,restrictGraph,graphEquation]
  have ht : graphEquation c ∣ F - f F := by
    clear h
    induction F using MvPolynomial.induction_on with
    | C a => simp [f,g,restrictGraph]
    | add P Q hP hQ =>
      rw [map_add,add_sub_add_comm]
      exact dvd_add hP hQ
    | mul_X P i hP =>
      rw [map_mul,show P * X i - f P * f (X i) =
        (P-f P)*X i + f P*(X i-f (X i)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hP _) (dvd_mul_of_dvd_right (eq i) _)
  simpa only [f,RingHom.comp_apply,h,map_zero,sub_zero] using ht

lemma count_graphs (S : Finset K) (F : MvPolynomial (Fin 2) K) (hF : F ≠ 0)
    (h : ∀ c ∈ S, restrictGraph c F = 0) : 2*S.card ≤ F.totalDegree := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp
  | @insert c S hc ih =>
    obtain ⟨G,rfl⟩ := restrict_dvd c F (h c (mem_insert_self _ _))
    obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp hF
    rw [totalDegree_mul_of_isDomain hf hg,equation_degree,card_insert_of_notMem hc]
    have hk : 2*S.card ≤ G.totalDegree := by
      apply ih G hg
      intro b hb
      have ht := h b (mem_insert_of_mem hb)
      rw [map_mul] at ht
      apply (mul_eq_zero.mp ht).resolve_left
      have hbc : b ≠ c := fun e => hc (e ▸ hb)
      simp [restrictGraph,graphEquation,sub_eq_zero,hbc]
    omega

end
end CapSets

namespace CapSets
noncomputable section
open Green68 Finset Filter
open scoped Classical
variable {p m L : ℕ} [hp : Fact p.Prime]

open MvPolynomial
variable {K : Type} [Field K]

lemma restrict_evaluation (c x : K) (F : MvPolynomial (Fin 2) K) :
    Polynomial.eval x (restrictGraph c F) = eval ![x,x^2+c] F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [restrictGraph]
  | add P Q hP hQ => rw [map_add,Polynomial.eval_add,hP,hQ,map_add]
  | mul_X P i hP =>
    rw [map_mul,Polynomial.eval_mul,hP,map_mul]
    fin_cases i <;> simp [restrictGraph]

lemma restrict_degree (c : K) (F : MvPolynomial (Fin 2) K) :
    (restrictGraph c F).natDegree ≤ 2*F.totalDegree := by
  let g : Fin 2 → Polynomial K := ![Polynomial.X,Polynomial.X^2 + Polynomial.C c]
  have hg (i : Fin 2) : (g i).natDegree ≤ 2 := by
    fin_cases i
    · simp [g]
    exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  change (eval₂ Polynomial.C g F).natDegree ≤ _
  rw [eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  have hx := MvPolynomial.le_totalDegree hi
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at hx
  rw [Fin.prod_univ_two]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,zero_add]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (hg 0)) (Nat.mul_le_mul_left _ (hg 1))).trans
    (by simpa only [add_mul,mul_comm 2] using Nat.mul_le_mul_right 2 hx)

lemma segment_zeros [DecidableEq K] {c : K} (S : Finset K) {F : MvPolynomial (Fin 2) K}
    (h : restrictGraph c F ≠ 0) :
    (S.filter fun x => eval ![x,x^2+c] F = 0).card ≤ 2*F.totalDegree := by
  apply le_trans _ (restrict_degree c F)
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  apply (Polynomial.mem_roots h).mpr
  rw [Polynomial.IsRoot,restrict_evaluation]
  exact (mem_filter.mp hx).2

end
end CapSets

namespace CapSets
noncomputable section
open Green68 Finset Filter
open scoped Classical
variable {p m L : ℕ} [hp : Fact p.Prime]

lemma segment_subset (S : Finset (ZMod p)) (i : ℕ) (hi : i < m) :
    (S.image fun x => ![x,x^2+(↑(i*L):ZMod p)]) ⊆ segments S m L := by
  intro x hx
  exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,hx⟩

lemma segments_incomplete (S : Finset (ZMod p)) (hs : S.card = L)
    (hL : 0 < L) (hlt : L < p) (hm : 0 < m) :
    ¬ (∀ a ∈ segments S m L, ∀ t : ZMod p, ![a 0 + t, a 1 + 2 * t * a 0 + t ^ 2] ∈
        segments S m L) := by
  obtain ⟨x,hx⟩ := card_pos.mp (hs.symm ▸ hL : 0 < S.card)
  intro h
  have ha := segment_subset (L := L) S 0 hm (mem_image_of_mem _ hx)
  have hu : (univ : Finset (ZMod p)) ⊆ S := by
    intro z _
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (h _ ha (z-x))
    obtain ⟨w,hw,he⟩ := mem_image.mp hi
    have hwz : w = z := by simpa using congrFun he 0
    exact hwz ▸ hw
  have ht := card_le_card hu
  rw [card_univ,ZMod.card,hs] at ht
  exact hlt.not_ge ht

lemma segments_off (S : Finset (ZMod p)) (hs : S.card = L)
    (hL : 0 < L) (hm : 2*m*L ≤ p)
    {F : MvPolynomial (Fin 2) (ZMod p)} (hF : F ≠ 0) (hd : F.totalDegree < 2*m) :
    L ≤ numOffCurve F (segments S m L) + 2*F.totalDegree := by
  let I := (range m).image fun i => (↑(i*L) : ZMod p)
  have hl (i) (hi : i ∈ range m) : i*L < p :=
    (Nat.mul_lt_mul_of_pos_right (show i < 2*m from by have := mem_range.mp hi; omega) hL).trans_le hm
  have hI : I.card = m := by
    unfold I
    rw [card_image_of_injOn _,card_range]
    intro i hi j hj he
    have h := congrArg ZMod.val he
    dsimp only at h
    rw [ZMod.val_natCast_of_lt (hl i hi),ZMod.val_natCast_of_lt (hl j hj)] at h
    exact Nat.eq_of_mul_eq_mul_right hL h
  obtain ⟨i,hi⟩ : ∃ i ∈ I, restrictGraph i F ≠ 0 := by
    by_contra! hc
    have h := count_graphs I F hF hc
    rw [hI] at h
    exact hd.not_ge h
  obtain ⟨hi,hr⟩ := hi
  obtain ⟨r,hr',rfl⟩ := mem_image.mp hi
  let f := fun x : ZMod p => ![x,x^2+(↑(r*L):ZMod p)]
  have hf : Function.Injective f := fun _ _ he => congrFun he 0
  have hn : (S.filter fun x => MvPolynomial.eval (f x) F ≠ 0).card ≤
      numOffCurve F (segments S m L) := by
    rw [← card_image_of_injective _ hf,numOffCurve]
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨segment_subset S r (mem_range.mp hr') (mem_image_of_mem _ hx),he⟩
  apply le_trans (le_of_eq hs.symm)
  rw [← card_filter_add_card_filter_not (s := S) (fun x => MvPolynomial.eval (f x) F = 0),
    add_comm _ (2 * F.totalDegree)]
  exact Nat.add_le_add (segment_zeros S hr) hn

end
end CapSets

namespace CapSets
noncomputable section
open Green68 Finset Filter
open scoped Classical
variable {p m L : ℕ} [hp : Fact p.Prime]

lemma translated_obstruction (hm : 0 < m) (hl : 0 < L) (hd : 2*m*L ≤ p) :
    ∃ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost (m+1) A ∧
      (¬ (∀ a ∈ A, ∀ t : ZMod p, ![a 0 + t, a 1 + 2 * t * a 0 + t ^ 2] ∈ A)) ∧
      ∀ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 → F.totalDegree < 2*m →
        L ≤ numOffCurve F A + 2*F.totalDegree := by
  have ht : L < p := by
    have h := Nat.mul_lt_mul_of_pos_right (show 1 < 2*m by omega) hl
    rw [one_mul] at h
    exact h.trans_le hd
  obtain ⟨j,S,hS,hs⟩ := interval_selection ht.le
  exact ⟨segments S m L,segments_cap hd j S hs,segments_incomplete S hS hl ht hm,
    fun _ => segments_off S hS hl hd⟩

lemma translated_degree {d : ℕ} (hm : 0 < m)
    (h : ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost (m+1) A →
      (¬ (∀ a ∈ A, ∀ t : ZMod p, ![a 0 + t, a 1 + 2 * t * a 0 + t ^ 2] ∈ A)) →
      ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ d ∧
        (numOffCurve F A : ℝ) ≤ ε * p) : 2*m ≤ d := by
  by_contra! hd
  let n := 2*m
  have hn : 0 < n := by unfold n; omega
  obtain ⟨p₀,hp₀⟩ := h (1 / (2*(n:ℝ))) (by positivity)
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (p₀+n+2*(n*(2*d+1)))
  have : Fact p.Prime := ⟨hpr⟩
  let L := p/n
  have hL : 0 < L := Nat.div_pos (by omega) hn
  have hs : n*L ≤ p := Nat.mul_div_le p n
  obtain ⟨A,ha,hb,hc⟩ := translated_obstruction hm hL hs
  obtain ⟨F,hF,hdeg,hoff⟩ := hp₀ p (by omega) A ha hb
  have hf := hc F hF (hdeg.trans_lt hd)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at hoff
  have hle : numOffCurve F A * (2*n) ≤ p := by exact_mod_cast hoff
  have ht : p < n*(L+1) := Nat.lt_mul_div_succ p hn
  have hu := Nat.mul_le_mul_left n (show L+1 ≤ numOffCurve F A + (2*d+1) by omega)
  rw [mul_add n (numOffCurve F A),mul_comm n (numOffCurve F A)] at hu
  rw [mul_left_comm (numOffCurve F A)] at hle
  omega

end
end CapSets

