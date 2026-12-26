import FormalConjectures.GreensOpenProblems.«68»

/-!
# Curves supporting caps near the counting bound

Credit: @PythonProgrammer77 (Codex, GPT-6).
Application to the bounded intersection variant of Ben Green's Problem 68.
The starting point is the idea of counting tangent directions for arcs,
as in Ball and Lavrauw, Planar arcs. We work with an arbitrary line bound.

Suppose lines meet A in at most k+1 points, k positive, and write
t for the deficit from pk+k+1, the bound from counting around a point.
We prove that if 2(t + 4(k+1)(t+1)²) < p, a nonzero polynomial of degree
at most 4(k+1)(t+1) vanishes on every point of A. See near_full. We
also prove a sharper numerical test in curve_test.

1. Give each point x a nonzero polynomial G_x of degree at most t in
the slope s by dividing the complete product of slope factors with
multiplicity k by the product coming from the other points. At every
slope the weights G_x(s) sum to zero on each line of that slope. For
a short line every weight vanishes. For a full line the weights are
proportional to the reciprocal derivatives in Lagrange interpolation.

2. When t < p, expand G_x as a weighted sum of (u-s)^t. The resulting
functional on bivariate polynomials sums coefficients of order t along
rays of slope u through x. It kills powers of linear forms by the
line sums, hence every polynomial of degree below p by interpolation.

3. A polynomial H separating a from all other points yields a test
polynomial L^t H^(t+1), where L is a line through a in a direction with
G_a nonzero. The functional detects this polynomial. This gives the
lower bound p ≤ t + (t+1) deg H.

4. If A determines all polynomials of degree d, peel off disjoint
minimal interpolation sets. Each set costs at most d+1 degrees of a
separator and contains at least (d+1)(d+2)/2 points. The last remainder
has an equation of degree d. The upper and lower bounds give the result.

The final lemma extract also gives simultaneous separators on a subset,
without any geometric conditions, over any field.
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

end
end CapSets

namespace CapSets
noncomputable section
open Green68 Polynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma split_product {ι : Type} (s : Finset ι) (g : ι → ZMod p) :
    (∏ a ∈ s, (X - C (g a))) =
    ∏ b : ZMod p, (X - C b)^((s.filter fun a => g a = b).card) := by
  rw [← prod_fiberwise s g (fun a => X - C (g a))]
  apply prod_congr rfl
  intro b _
  rw [← prod_const]
  exact prod_congr rfl (fun a h => by rw [(mem_filter.mp h).2])

end
end CapSets

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]
local notation "R" => MvPolynomial (Fin 2) K
local notation "V" => (Fin 2 → K)

abbrev W (K : Type) [Field K] (n : ℕ) := restrictTotalDegree (Fin 2) K n

lemma dim (K : Type) [Field K] (n : ℕ) :
    finrank K (W K n) * 2 = (n+1)*(n+2) := by
  let S := {m : Fin 2 →₀ ℕ | m.sum (fun _ e => e) ≤ n}
  have hS (m : Fin 2 →₀ ℕ) : m ∈ S ↔ m 0+m 1 ≤ n := by
    change m.sum (fun _ e => e) ≤ n ↔ _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]
  let I := Σ i : Fin (n+1), Fin (i.val+1)
  let f : I → S := fun ⟨i,j⟩ =>
    ⟨Finsupp.single 0 j.val + Finsupp.single 1 (i.val-j.val),
      (hS _).mpr (by simp;omega)⟩
  have h0 (i : I) : (f i).val 0 = i.2.val := by cases i; simp [f]
  have h1 (i : I) : (f i).val 1 = i.1.val-i.2.val := by cases i; simp [f]
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,j⟩ ⟨k,l⟩ he
      have hx := congrArg (fun v : S => v.val 0) he
      have hy := congrArg (fun v : S => v.val 1) he
      simp only [h0,h1] at hx hy
      have : i = k := Fin.ext (by omega)
      subst k
      rw [show j = l from Fin.ext hx]
    · rintro ⟨m,hm⟩
      have ht := (hS m).mp hm
      let i : I := ⟨⟨m 0+m 1,by omega⟩,⟨m 0,by simp⟩⟩
      refine ⟨i,Subtype.ext ?_⟩
      ext j
      fin_cases j
      · exact h0 i
      · simpa [i] using h1 i
  let b : Basis I K (W K n) := (basisRestrictSupport K S).reindex
    (Equiv.ofBijective f hf).symm
  rw [finrank_eq_card_basis b]
  change Fintype.card (Σ i : Fin (n+1), Fin (i.val+1)) * 2 = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1),sum_add_distrib,sum_const,
    smul_eq_mul,mul_one,card_range,add_mul,sum_range_id_mul_two,Nat.add_sub_cancel]
  ring

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]
local notation "R" => MvPolynomial (Fin 2) K
local notation "V" => (Fin 2 → K)

lemma separator (a b : V) (h : a ≠ b) :
    ∃ F : R, F.totalDegree ≤ 1 ∧ eval a F = 1 ∧ eval b F = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨C (a i-b i)⁻¹ * (X i - C (b i)),?_,?_,?_⟩
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_sub _ _).trans (by simp)
  · simp only [map_mul,eval_C,map_sub,eval_X,inv_mul_cancel₀ (sub_ne_zero.mpr hi)]
  simp

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]
local notation "R" => MvPolynomial (Fin 2) K
local notation "V" => (Fin 2 → K)

def values (A : Finset V) (n : ℕ) : W K n →ₗ[K] (A → K) :=
  LinearMap.pi fun a => (aeval a.val).toLinearMap.comp (W K n).subtype

lemma values_apply (A : Finset V) (n : ℕ) (F : W K n) (a : A) :
    values A n F a = eval a.val F.val := by
  change aeval a.val F.val = _
  rw [aeval_eq_eval]

end
end PlaneSections

namespace CapMoments
noncomputable section
open Green68 Polynomial Finset
open scoped Classical
variable {p k t : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "E" => (Fin 2 → ZMod p)

def proj (s : K) (x : E) := x 1 - s * x 0
def dist (x y : E) := C (y 1-x 1) + C (x 0-y 0)*X
def amp (x y : E) := if y 0 = x 0 then y 1-x 1 else x 0-y 0
def slope (x y : E) := (y 1-x 1)/(y 0-x 0)

lemma amp_ne {x y : E} (hn : y ≠ x) : amp x y ≠ 0 := by
  unfold amp
  split
  · rename_i h
    intro he
    apply hn
    ext i
    fin_cases i
    · exact h
    exact sub_eq_zero.mp he
  exact sub_ne_zero.mpr (Ne.symm ‹_›)

lemma dist_eval (x y : E) (s : K) :
    (dist x y).eval s = proj s y - proj s x := by
  simp only [dist,proj,eval_add,eval_C,eval_mul,eval_X]
  ring

lemma dist_split (x y : E) :
    dist x y = C (amp x y) * (if y 0 = x 0 then 1 else X - C (slope x y)) := by
  by_cases h : y 0 = x 0
  · simp [dist,amp,h]
  have he : (x 0-y 0)*slope x y = -(y 1-x 1) := by
    unfold slope
    rw [← neg_sub (y 0) (x 0),neg_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr h)]
  simp only [dist,amp,if_neg h,mul_sub,← map_mul,he,map_neg,sub_neg_eq_add,add_comm]

lemma slope_iff {x y : E} (hn : y 0 ≠ x 0) (s : K) :
    slope x y = s ↔ proj s y = proj s x := by
  rw [slope,div_eq_iff (sub_ne_zero.mpr hn)]
  unfold proj
  constructor <;> intro e <;> linear_combination e

lemma across (A : Finset E) (x : E) :
    (∏ y ∈ A.erase x, dist x y) =
      C (∏ y ∈ A.erase x, amp x y) *
        ∏ y ∈ (A.erase x).filter (fun y => y 0 ≠ x 0), (X-C (slope x y)) := by
  simp only [dist_split,prod_mul_distrib,map_prod,prod_filter,ite_not]

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 Polynomial Finset
open scoped Classical
variable {p k t : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "E" => (Fin 2 → ZMod p)

def master (p k : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  ∏ b : ZMod p, (X - C b)^k

lemma master_ne (k : ℕ) : master p k ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))

lemma master_degree (k : ℕ) : (master p k).natDegree = p*k := by
  unfold master
  rw [natDegree_prod _ _ (fun b _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp [natDegree_pow,ZMod.card]

lemma weight_poly {A : Finset E} (hA : MeetsLinesInAtMost (k+1) A)
    (hs : p*k+(k+1) ≤ A.card+t) (x : E) (hx : x ∈ A) :
    ∃ G : Polynomial K, G ≠ 0 ∧ G.natDegree ≤ t ∧
      (∏ y ∈ A.erase x, dist x y)*G = master p k := by
  let U := (A.erase x).filter fun y => y 0 ≠ x 0
  let P := ∏ y ∈ U, (X-C (slope x y))
  have hu : A.card ≤ U.card+(k+1) := by
    have he : U = A.filter fun y => ¬y 0 = x 0 := by
      ext y
      simp only [U,mem_filter,mem_erase,ne_eq]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => h.2 (e ▸ rfl),h.1⟩,h.2⟩⟩
    rw [he,add_comm]
    conv_lhs => rw [← card_filter_add_card_filter_not (fun y => y 0 = x 0)]
    exact Nat.add_le_add_right (CapSets.vertical_bound hA (x 0)) _
  have hd : P ∣ master p k := by
    unfold P master
    rw [CapSets.split_product U (slope x)]
    apply prod_dvd_prod_of_dvd
    intro s _
    apply pow_dvd_pow
    let L := A.filter fun y => proj s y = proj s x
    have hl : L.card ≤ k+1 := CapSets.slope_bound hA s (proj s x)
    have hl' := card_erase_add_one (show x ∈ L from mem_filter.mpr ⟨hx,rfl⟩)
    apply le_trans _ (show (L.erase x).card ≤ k by omega)
    apply card_le_card
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨hy,hn⟩ := mem_filter.mp hy
    obtain ⟨hy,ha⟩ := mem_erase.mp hy
    exact mem_erase.mpr ⟨hy,mem_filter.mpr ⟨ha,(slope_iff hn s).mp he⟩⟩
  obtain ⟨Q,hQ⟩ := hd
  let c := ∏ y ∈ A.erase x, amp x y
  have hc : c ≠ 0 := prod_ne_zero_iff.mpr fun y hy => amp_ne (mem_erase.mp hy).1
  let G := C c⁻¹ * Q
  have he : (∏ y ∈ A.erase x, dist x y)*G = master p k := by
    rw [across,hQ]
    change C c * P * (C c⁻¹ * Q) = P * Q
    rw [mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have hn := master_ne (p:=p) k
  rw [← he] at hn
  refine ⟨G,(mul_ne_zero_iff.mp hn).2,?_,he⟩
  have hdg := congrArg natDegree he
  rw [natDegree_mul (mul_ne_zero_iff.mp hn).1 (mul_ne_zero_iff.mp hn).2,
    master_degree,across,natDegree_C_mul hc,
    natDegree_prod _ _ (fun y _ => X_sub_C_ne_zero _)] at hdg
  simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one] at hdg
  unfold U at hu
  omega

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 Polynomial Finset
open scoped Classical
variable {p k t : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "E" => (Fin 2 → ZMod p)

def fiber (A : Finset E) (s b : K) := A.filter fun y => proj s y = b

def denom (L : Finset E) (x : E) := ∏ y ∈ L.erase x, (x 0 - y 0)

lemma fiber_inj (A : Finset E) (s b : K) :
    Set.InjOn (fun y : E => y 0) ↑(fiber A s b) := by
  intro y hy z hz he
  have h := (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
  change y 0 = z 0 at he
  unfold proj at h
  rw [he] at h
  ext i
  fin_cases i
  · exact he
  change y 1 = z 1
  linear_combination h

lemma denom_ne {A : Finset E} {s b : K} {x : E} (hx : x ∈ fiber A s b) :
    denom (fiber A s b) x ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro y hy
  obtain ⟨he,hy⟩ := mem_erase.mp hy
  exact sub_ne_zero.mpr fun e => he (fiber_inj A s b hy hx e.symm)

lemma on_line {s : K} {x y : E} (h : proj s y = proj s x) :
    dist x y = C (x 0-y 0)*(X-C s) := by
  have he : y 1-x 1 = -((x 0-y 0)*s) := by
    unfold proj at h
    linear_combination h
  rw [dist,he,map_neg,map_mul,mul_sub];ring

lemma line_val (A : Finset E) (s b : K) (x : E) (hx : x ∈ fiber A s b)
    (G : Polynomial K) (hG : (∏ y ∈ A.erase x, dist x y)*G = master p k) :
    (X - C s)^((fiber A s b).card-1) *
      (C (denom (fiber A s b) x) * (∏ y ∈ A.filter (fun y => ¬proj s y = b), dist x y) * G)
       = master p k := by
  have h := (mem_filter.mp hx).2
  have e : (A.erase x).filter (fun y => ¬proj s y = b) =
      A.filter (fun y => ¬proj s y = b) := by
    rw [filter_erase,erase_eq_of_notMem (by simp [h])]
  have he : (∏ y ∈ (fiber A s b).erase x, dist x y) =
      C (denom (fiber A s b) x) * (X-C s)^((fiber A s b).card-1) := by
    simp only [denom,map_prod,← card_erase_of_mem hx,← prod_const,← prod_mul_distrib]
    apply prod_congr rfl
    intro y hy
    exact on_line ((mem_filter.mp (mem_erase.mp hy).2).2.trans h.symm)
  rw [← prod_filter_mul_prod_filter_not _ (fun y => proj s y = b),e,filter_erase] at hG
  rw [← hG]
  unfold fiber at he ⊢
  rw [he]
  ring

lemma rest_ne (A : Finset E) (s b : K) :
    (∏ y ∈ A.filter (fun y => ¬proj s y = b), (proj s y-b)) ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ hy => sub_ne_zero.mpr (mem_filter.mp hy).2)

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 Polynomial Finset
open scoped Classical
variable {p k t : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "E" => (Fin 2 → ZMod p)

lemma uniform_val (hk : 0 < k) {A : Finset E} (s b : K) (hA : MeetsLinesInAtMost (k+1) A)
    (G : E → Polynomial K)
    (hG : ∀ x ∈ A, (∏ y ∈ A.erase x, dist x y)*G x = master p k) :
    ∃ c : K, ((fiber A s b).card < k+1 → c = 0) ∧
       ∀ x ∈ fiber A s b, (G x).eval s = c / denom (fiber A s b) x := by
  let L := fiber A s b
  let m := L.card-1
  have hl : L.card ≤ k+1 := CapSets.slope_bound hA s b
  have hm : m ≤ k := by unfold m;omega
  let R := ∏ z ∈ (univ : Finset K).erase s, (X-C z)^k
  let Q := (X-C s)^(k-m)*R
  have hQ : (X-C s)^m*Q = master p k := by
    unfold Q
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hm]
    exact mul_prod_erase _ (fun z => (X-C z)^k) (mem_univ s)
  let z := ∏ y ∈ A.filter (fun y => ¬proj s y = b), (proj s y-b)
  have hz : z ≠ 0 := rest_ne A s b
  refine ⟨Q.eval s / z,?_,?_⟩
  · intro he
    change L.card < k+1 at he
    have hd : k-m ≠ 0 := by unfold m;omega
    simp [Q,zero_pow hd]
  intro x hx
  have he := line_val A s b x hx (G x) (hG x (mem_filter.mp hx).1)
  have hh := mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero s)) (he.trans hQ.symm)
  have hv := congrArg (Polynomial.eval s) hh
  have he' : (∏ y ∈ A.filter (fun y => ¬proj s y = b), (dist x y).eval s) = z := by
    simp only [dist_eval,(mem_filter.mp hx).2,z]
  simp only [eval_mul,eval_prod,eval_C,he'] at hv
  rw [eq_div_iff (denom_ne hx),eq_div_iff hz]
  linear_combination hv

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 Polynomial Finset
open scoped Classical
variable {p k t : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "E" => (Fin 2 → ZMod p)

lemma sum_inv {L : Finset E} (h : 1 < L.card)
    (hi : Set.InjOn (fun y : E => y 0) ↑L) :
    (∑ x ∈ L, 1 / denom L x) = 0 := by
  have hd : (1 : Polynomial K).degree < L.card := by
    rw [degree_one]
    exact_mod_cast (show 0 < L.card by omega)
  have he := Lagrange.coeff_eq_sum hi hd
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_one];omega)] at he
  simpa only [eval_one,denom] using he.symm

lemma moment_zero {A : Finset E} (hk : 0 < k) (hA : MeetsLinesInAtMost (k+1) A)
    (G : E → Polynomial K)
    (hG : ∀ x ∈ A, (∏ y ∈ A.erase x, dist x y)*G x = master p k)
    (s : K) (f : K → K) :
    (∑ x ∈ A, (G x).eval s * f (proj s x)) = 0 := by
  rw [← sum_fiberwise A (proj s)]
  apply sum_eq_zero
  intro b _
  obtain ⟨c,hc,he⟩ := uniform_val hk s b hA G hG
  let L := fiber A s b
  have hv : (∑ x ∈ L, (G x).eval s * f (proj s x)) =
      c * f b * ∑ x ∈ L, 1 / denom L x := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [he x hx,(mem_filter.mp hx).2]
    unfold L
    simp only [div_eq_mul_inv]
    ring
  change (∑ x ∈ L, (G x).eval s * f (proj s x)) = 0
  rw [hv]
  by_cases hl : L.card < k+1
  · rw [hc hl,zero_mul,zero_mul]
  rw [sum_inv (by change 1 < L.card;omega) (fiber_inj A s b),mul_zero]

lemma weights {A : Finset E} (hk : 0 < k) (hA : MeetsLinesInAtMost (k+1) A)
    (hs : p*k+(k+1) ≤ A.card+t) :
    ∃ G : E → Polynomial K, (∀ x ∈ A, G x ≠ 0 ∧ (G x).natDegree ≤ t) ∧
      ∀ (s : K) (f : K → K), (∑ x ∈ A, (G x).eval s * f (proj s x)) = 0 := by
  choose! G hG hd he using weight_poly hA hs
  exact ⟨G,fun x hx => ⟨hG x hx,hd x hx⟩,moment_zero hk hA G he⟩

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 Polynomial Finset
open scoped Classical
variable {p k t : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "E" => (Fin 2 → ZMod p)

lemma choose_ne {i : ℕ} (ht : t < p) (hi : i ≤ t) : (t.choose i : K) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro h
  apply ht.not_ge (hp.out.dvd_factorial.mp _)
  rw [← Nat.choose_mul_factorial_mul_factorial hi]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _

lemma interpolation (F : Polynomial K) (h : F.natDegree < p) (i : ℕ) :
    (∑ u : K, F.eval u * (Lagrange.basis univ id u).coeff i) = F.coeff i := by
  have he := Lagrange.eq_interpolate (s := univ) (v := id) (f := F)
    (Set.injOn_id _) (by rw [card_univ,ZMod.card];exact degree_le_natDegree.trans_lt (by exact_mod_cast h))
  rw [Lagrange.interpolate_apply] at he
  have hh := congrArg (fun G : Polynomial K => G.coeff i) he
  simp only [finsetSum_coeff,coeff_C_mul,id_eq] at hh
  exact hh.symm

lemma dual (ht : t < p) (G : Polynomial K) (hd : G.natDegree ≤ t) :
    ∃ w : K → K, ∀ s : K, (∑ u, w u * (u-s)^t) = G.eval s := by
  let B := fun (i : ℕ) (u : K) => (Lagrange.basis univ id u).coeff (t-i)
  let a := fun i => G.coeff i / ((-1:K)^i * (t.choose (t-i):K))
  refine ⟨fun u => ∑ i ∈ range (t+1), a i * B i u,fun s => ?_⟩
  simp_rw [sum_mul]
  rw [sum_comm,eval_eq_sum_range' (Nat.lt_succ_of_le hd) s]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ t := Nat.le_of_lt_succ (mem_range.mp hi)
  let P := (X+C (-s))^t
  have hp' : P.natDegree < p := by
    rw [show P = _ from rfl,natDegree_pow,natDegree_X_add_C,mul_one]
    exact ht
  have he := interpolation P hp' (t-i)
  simp only [P,eval_pow,eval_add,eval_X,eval_C,coeff_X_add_C_pow,Nat.sub_sub_self h] at he
  simp only [mul_assoc,← mul_sum]
  have hh : (∑ u, B i u * (u-s)^t) = (-s)^i * (t.choose (t-i):K) := by
    simpa only [B,sub_eq_add_neg,mul_comm] using he
  rw [hh,neg_pow]
  have hn := choose_ne ht (Nat.sub_le t i)
  unfold a
  field_simp

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 MvPolynomial Finset
open scoped Classical
variable {p k t : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "E" => (Fin 2 → ZMod p)
local notation "R" => MvPolynomial (Fin 2) (ZMod p)

def lin (s : K) : R := X 1 - C s * X 0

lemma lin_eval (s : K) (x : E) : eval x (lin s) = proj s x := by simp [proj,lin]

lemma lin_deg (s : K) : (lin s).totalDegree ≤ 1 := by
  apply (totalDegree_sub _ _).trans
  exact max_le (by simp) ((totalDegree_mul _ _).trans (by simp))

lemma expand (φ : R →ₗ[K] K) (m : ℕ) (u : K) :
    φ (lin (-u) ^ m) = ∑ j ∈ range (m+1), u^j *
      (↑(m.choose j) * φ (X 0 ^ j * X 1 ^ (m-j))) := by
  have he : lin (-u) = C u * X 0 + X 1 := by simp [lin,add_comm]
  rw [he,add_pow,map_sum]
  apply sum_congr rfl
  intro j _
  have eq : (C u * X 0)^j * (X 1 : R)^(m-j) * (↑(m.choose j) : R) =
      (u^j * (↑(m.choose j) : K)) • ((X 0)^j * X 1^(m-j)) := by
    simp only [Algebra.smul_def,← C_eq_algebraMap,map_mul,map_pow,map_natCast,mul_pow]
    ring
  rw [eq,map_smul,smul_eq_mul,mul_assoc]

lemma probe (φ : R →ₗ[K] K) (h : ∀ (s : K) (m : ℕ), m < p → φ (lin s ^ m) = 0)
    (i j : ℕ) (hij : i+j < p) : φ (X 0 ^ i * X 1 ^ j) = 0 := by
  let m := i+j
  let B := fun (u : K) => (Lagrange.basis univ id u).coeff i
  let a := fun l => (↑(m.choose l) : K) * φ (X 0 ^ l * X 1 ^ (m-l))
  have hh : (∑ u : K, φ (lin (-u)^m) * B u) = 0 :=
    sum_eq_zero (fun u _ => by rw [h _ _ hij,zero_mul])
  simp_rw [expand,sum_mul] at hh
  rw [sum_comm] at hh
  have he (l : ℕ) (hl : l ∈ range (m+1)) :
      (∑ u : K, u^l * a l * B u) = (if i = l then 1 else 0) * a l := by
    have hlt : l < p := (Nat.le_of_lt_succ (mem_range.mp hl)).trans_lt hij
    have hu := interpolation ((Polynomial.X : Polynomial K)^l)
      (by rwa [Polynomial.natDegree_X_pow]) i
    simp only [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.coeff_X_pow] at hu
    rw [← hu,sum_mul]
    exact sum_congr rfl (fun u _ => by unfold B;ring)
  rw [sum_congr rfl he,sum_eq_single_of_mem i (mem_range.mpr (by unfold m;omega))
    (fun l _ hn => by rw [if_neg (Ne.symm hn),zero_mul]),if_pos rfl,one_mul] at hh
  have hne := choose_ne hij (show i ≤ i+j by omega)
  unfold a m at hh
  rw [Nat.add_sub_cancel_left] at hh
  exact (mul_eq_zero.mp hh).resolve_left hne

lemma probe_all (φ : R →ₗ[K] K) (h : ∀ (s : K) (m : ℕ), m < p → φ (lin s ^ m) = 0)
    (F : R) (hd : F.totalDegree < p) : φ F = 0 := by
  rw [F.as_sum,map_sum]
  apply sum_eq_zero
  intro i hi
  have hx := (le_totalDegree hi).trans_lt hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at hx
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_two,
    C_eq_algebraMap,← Algebra.smul_def,map_smul,probe φ h _ _ hx,smul_zero]

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 MvPolynomial Finset
open scoped Classical
variable {p k t : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "E" => (Fin 2 → ZMod p)
local notation "R" => MvPolynomial (Fin 2) (ZMod p)

def ray (x : E) (u : K) : R →+* Polynomial K :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (![1,u] i)*Polynomial.X)

lemma ray_lin (x : E) (u s : K) :
    ray x u (lin s) = Polynomial.C (proj s x) + Polynomial.C (u-s)*Polynomial.X := by
  simp [lin,proj,ray]
  ring

lemma ray_origin (x : E) (u : K) (P : R) :
    (ray x u P).coeff 0 = eval x P := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction P using MvPolynomial.induction_on with
  | C c => simp [ray]
  | add P Q h₁ h₂ => rw [map_add,Polynomial.eval_add,h₁,h₂,map_add]
  | mul_X P i ih =>
    rw [map_mul,Polynomial.eval_mul,ih,map_mul]
    simp [ray]

def moment (A : Finset E) (w : E → K → K) (t : ℕ) : R →ₗ[K] K where
  toFun P := ∑ x ∈ A, ∑ u, w x u * (ray x u P).coeff t
  map_add' F G := by simp only [map_add,Polynomial.coeff_add,mul_add,sum_add_distrib]
  map_smul' c F := by
    have he (x : E) (u : K) : ray x u (c • F) = Polynomial.C c * ray x u F := by
      simp [Algebra.smul_def,ray]
    simp only [he,Polynomial.coeff_C_mul,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma ray_coeff (a b : K) (m t : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X)^m).coeff t =
    b^t * (a^(m-t) * (m.choose t:K)) := by
  rw [add_comm,add_pow,Polynomial.finsetSum_coeff]
  have hv (i : ℕ) :
      ((Polynomial.C b * Polynomial.X)^i * Polynomial.C a^(m-i) *
        (↑(m.choose i) : Polynomial K)).coeff t =
      (if t = i then 1 else 0) * (b^i * (a^(m-i) * (m.choose i:K))) := by
    have he : (Polynomial.C b * Polynomial.X)^i * Polynomial.C a^(m-i) *
        (↑(m.choose i) : Polynomial K) =
        Polynomial.C (b^i * (a^(m-i) * (m.choose i:K))) * Polynomial.X^i := by
      simp only [map_mul,map_pow,map_natCast,mul_pow]
      ring
    rw [he,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,mul_comm]
  simp_rw [hv]
  by_cases ht : t ≤ m
  · rw [sum_eq_single_of_mem t (mem_range.mpr (Nat.lt_succ_of_le ht))
      (fun i _ hi => by rw [if_neg (Ne.symm hi),zero_mul]),if_pos rfl,one_mul]
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ht),Nat.cast_zero,mul_zero,mul_zero]
  exact sum_eq_zero fun i hi => by
    have := mem_range.mp hi
    rw [if_neg (by omega : t ≠ i),zero_mul]

lemma moment_vanish (A : Finset E) (G : E → Polynomial K)
    (h : ∀ (s : K) (f : K → K), (∑ x ∈ A, (G x).eval s * f (proj s x)) = 0)
    (w : E → K → K)
    (hw : ∀ x ∈ A, ∀ s, (∑ u : K, w x u * (u-s)^t) = (G x).eval s)
    (P : R) (hd : P.totalDegree < p) : moment A w t P = 0 := by
  refine probe_all _ ?_ P hd
  intro s m _
  change (∑ x ∈ A, ∑ u, w x u * (ray x u (lin s ^ m)).coeff t) = 0
  refine (sum_congr rfl ?_).trans (h s (fun z => z^(m-t)*(m.choose t:K)))
  intro x hx
  simp only [map_pow,ray_lin,ray_coeff]
  rw [← hw x hx s,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 MvPolynomial Finset
open scoped Classical
variable {p k t : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "E" => (Fin 2 → ZMod p)
local notation "R" => MvPolynomial (Fin 2) (ZMod p)

lemma value_nonzero {G : Polynomial K} (hne : G ≠ 0) (hd : G.natDegree < p) :
    ∃ s : K, G.eval s ≠ 0 := by
  by_contra! h
  have hl : (univ : Finset K).card ≤ G.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro x _
    exact (Polynomial.mem_roots hne).mpr (h x)
  rw [card_univ,ZMod.card] at hl
  omega

lemma separation {A : Finset E} (hk : 0 < k) (hA : MeetsLinesInAtMost (k+1) A)
    (hs : p*k+(k+1) ≤ A.card+t) {a : E} (ha : a ∈ A)
    (H : R) (hH : eval a H ≠ 0) (hz : ∀ x ∈ A, x ≠ a → eval x H = 0) :
    p ≤ t + (t+1)*H.totalDegree := by
  by_contra! hl
  have ht : t < p := by omega
  obtain ⟨G,hG,he⟩ := weights hk hA hs
  choose! w hw using fun x hx => dual ht (G x) (hG x hx).2
  obtain ⟨s,hs'⟩ := value_nonzero (hG a ha).1 ((hG a ha).2.trans_lt ht)
  let L := lin s - C (proj s a)
  let P := L^t * H^(t+1)
  have hd : P.totalDegree < p := by
    apply lt_of_le_of_lt _ hl
    have hd' : L.totalDegree ≤ 1 := (totalDegree_sub _ _).trans
      (max_le (lin_deg s) (by rw [totalDegree_C];decide))
    apply (totalDegree_mul _ _).trans
    apply Nat.add_le_add _ (totalDegree_pow _ _)
    exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hd').trans_eq (mul_one _))
  have hv := moment_vanish A G he w hw P hd
  change (∑ x ∈ A, ∑ u, w x u * (ray x u P).coeff t) = 0 at hv
  have ho (x : E) (hx : x ∈ A) (hn : x ≠ a) :
      (∑ u, w x u * (ray x u P).coeff t) = 0 := by
    apply sum_eq_zero
    intro u _
    have hX : Polynomial.X ∣ ray x u H :=
      Polynomial.X_dvd_iff.mpr ((ray_origin x u H).trans (hz x hx hn))
    have hdv : Polynomial.X^(t+1) ∣ ray x u P := by
      rw [show P = L^t * H^(t+1) from rfl,map_mul,map_pow,map_pow]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hX _) _
    rw [Polynomial.X_pow_dvd_iff.mp hdv t (Nat.lt_succ_self _),mul_zero]
  rw [sum_eq_single_of_mem a ha ho] at hv
  have hc (u : K) : (ray a u P).coeff t = (u-s)^t * (eval a H)^(t+1) := by
    have hr : ray a u L = Polynomial.C (u-s) * Polynomial.X := by
      rw [show L = _ from rfl,map_sub,ray_lin]
      simp [ray]
    unfold P
    rw [map_mul,map_pow,hr,mul_pow,mul_assoc,← map_pow Polynomial.C,Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
      ray_origin,map_pow]
  apply mul_ne_zero hs' (pow_ne_zero (t+1) hH)
  rw [← hw a ha s,sum_mul]
  exact (sum_congr rfl fun u _ => by rw [hc,mul_assoc]).trans hv

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 MvPolynomial Finset PlaneSections
open scoped Classical
variable {d : ℕ} {K : Type} [Field K]
local notation "E" => (Fin 2 → K)
local notation "R" => MvPolynomial (Fin 2) K

def tests (d : ℕ) (U : Finset E) :=
  ∀ P : R, P.totalDegree ≤ d → (∀ x ∈ U, eval x P = 0) → P = 0

lemma size {U : Finset E} (h : tests d U) :
    (d+1)*(d+2) ≤ U.card * 2 := by
  have hi : Function.Injective (values U d) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro P hP
    apply Subtype.ext
    exact h P.val ((mem_restrictTotalDegree _ _ _).mp P.property)
      (fun x hx => by rw [← values_apply U d P ⟨x,hx⟩,hP];rfl)
  have he := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Fintype.card_coe] at he
  rw [← dim K d]
  exact Nat.mul_le_mul_right _ he

lemma minimum {A : Finset E} (hA : tests d A) :
    ∃ U ⊆ A, tests d U ∧ ∀ x : E, ∃ Q : R, Q.totalDegree ≤ d+1 ∧
      eval x Q ≠ 0 ∧ ∀ y ∈ U, y ≠ x → eval y Q = 0 := by
  let S := A.powerset.filter (tests d)
  obtain ⟨U,hU,hmin⟩ := exists_min_image S card
    (show S.Nonempty from ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hA⟩⟩)
  obtain ⟨hu,ht⟩ := mem_filter.mp hU
  have hu := mem_powerset.mp hu
  have h (u : E) (h : u ∈ U) : ¬tests d (U.erase u) := by
    intro hh
    exact (card_lt_card (erase_ssubset h)).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans hu),hh⟩))
  unfold tests at h
  push Not at h
  choose! F hF he hn using h
  have hf (u) (hu : u ∈ U) : eval u (F u) ≠ 0 := by
    intro e
    apply hn u hu
    apply ht _ (hF u hu)
    intro y hy
    by_cases hy' : y = u
    · rwa [hy']
    exact he u hu y (mem_erase.mpr ⟨hy',hy⟩)
  let T := ∑ u ∈ U, (eval u (F u))⁻¹ • F u
  have hd : T.totalDegree ≤ d := totalDegree_finsetSum_le
    (fun u h => (totalDegree_smul_le _ _).trans (hF u h))
  have hT : T = 1 := by
    apply sub_eq_zero.mp
    apply ht _ ((totalDegree_sub _ _).trans (max_le hd (by simp)))
    intro y hy
    simp only [T,map_sub,map_one,map_sum,Algebra.smul_def,algebraMap_eq,map_mul,eval_C]
    rw [sum_eq_single_of_mem y hy,inv_mul_cancel₀ (hf y hy),sub_self]
    intro u hu' hne
    rw [he u hu' y (mem_erase.mpr ⟨Ne.symm hne,hy⟩),mul_zero]
  refine ⟨U,hu,ht,fun x => ?_⟩
  have hex : ∃ u ∈ U, eval x (F u) ≠ 0 := by
    by_contra! h
    have e : eval x T = 0 := by
      unfold T
      rw [map_sum]
      exact sum_eq_zero fun u hu => by
        rw [Algebra.smul_def,map_mul,h u hu,mul_zero]
    rw [hT,map_one] at e
    exact one_ne_zero e
  obtain ⟨u,hu',hx⟩ := hex
  by_cases hxu : x = u
  · subst x
    exact ⟨F u,Nat.le_succ_of_le (hF u hu'),hx,fun y hy hy' =>
      he u hu' y (mem_erase.mpr ⟨hy',hy⟩)⟩
  obtain ⟨L,hL,hxL,huL⟩ := separator x u hxu
  refine ⟨F u * L,(totalDegree_mul _ _).trans (Nat.add_le_add (hF u hu') hL),
    by rw [map_mul,hxL,mul_one]; exact hx,?_⟩
  intro y hy _
  rw [map_mul]
  by_cases hy' : y = u
  · rw [hy',huL,mul_zero]
  rw [he u hu' y (mem_erase.mpr ⟨hy',hy⟩),zero_mul]

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 MvPolynomial Finset PlaneSections
open scoped Classical
variable {d : ℕ} {K : Type} [Field K]
local notation "E" => (Fin 2 → K)
local notation "R" => MvPolynomial (Fin 2) K

lemma small_separator {A : Finset E} (hA : tests d A) :
    ∃ a ∈ A, ∃ H : R, eval a H ≠ 0 ∧ (∀ x ∈ A, x ≠ a → eval x H = 0) ∧
      (d+2)*H.totalDegree ≤ 2*A.card + (d+2)*d := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨U,hu,ht,he⟩ := minimum hA
    have hs := size ht
    have hn : U.Nonempty := card_pos.mp (by nlinarith)
    have hr : ∃ a ∈ A, ∃ P : R, eval a P ≠ 0 ∧
        (∀ x ∈ A \ U, x ≠ a → eval x P = 0) ∧
        (d+2)*P.totalDegree ≤ 2*(A \ U).card + (d+2)*d := by
      by_cases h : tests d (A \ U)
      · obtain ⟨a,ha,hp⟩ := ih _ (sdiff_ssubset hu hn) h
        exact ⟨a,(mem_sdiff.mp ha).1,hp⟩
      unfold tests at h
      push Not at h
      obtain ⟨P,hP,hz,hne⟩ := h
      have hex : ∃ a ∈ A, eval a P ≠ 0 := by
        by_contra! he
        exact hne (hA _ hP he)
      obtain ⟨a,ha,hn⟩ := hex
      exact ⟨a,ha,P,hn,fun x hx _ => hz x hx,(Nat.mul_le_mul_left _ hP).trans
        (Nat.le_add_left _ _)⟩
    obtain ⟨a,ha,P,hP,hz,hp⟩ := hr
    obtain ⟨Q,hq,hQ,hq'⟩ := he a
    refine ⟨a,ha,P * Q,by rw [map_mul];exact mul_ne_zero hP hQ,?_,?_⟩
    · intro x hx hn
      rw [map_mul]
      by_cases h : x ∈ U
      · rw [hq' _ h hn,mul_zero]
      rw [hz _ (mem_sdiff.mpr ⟨hx,h⟩) hn,zero_mul]
    have hh := Nat.mul_le_mul_left (d+2)
      ((totalDegree_mul P Q).trans (Nat.add_le_add_left hq P.totalDegree))
    rw [mul_add] at hh
    nlinarith only [hh,hp,hs,card_sdiff_add_card_eq_card hu]

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 MvPolynomial Finset
open scoped Classical
variable {p k t : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p
local notation "E" => (Fin 2 → ZMod p)
local notation "R" => MvPolynomial (Fin 2) (ZMod p)

lemma cardinal {A : Finset E} (hA : MeetsLinesInAtMost k A) :
    A.card ≤ p*k := by
  calc
    A.card = ∑ b : K, (A.filter fun a => a 0 = b).card := by
      rw [card_eq_sum_card_fiberwise (f := fun a : E => a 0) (t := univ)
        (fun _ _ => mem_univ _)]
    _ ≤ ∑ _ : K, k := sum_le_sum (fun b _ => CapSets.vertical_bound hA b)
    _ = p*k := by simp [ZMod.card]

theorem curve_test {A : Finset E} (hk : 0 < k) (hA : MeetsLinesInAtMost (k+1) A)
    (hs : p*k+(k+1) ≤ A.card+t) (d : ℕ)
    (hh : (d+2)*t+(t+1)*(2*A.card+(d+2)*d) < (d+2)*p) :
    ∃ F : R, F ≠ 0 ∧ F.totalDegree ≤ d ∧ ∀ x ∈ A, eval x F = 0 := by
  by_contra! hn
  have ht : tests d A := by
    intro F hd hz
    by_contra he
    obtain ⟨x,hx,hh⟩ := hn F he hd
    exact hh (hz x hx)
  obtain ⟨a,ha,H,hh',hz,hd⟩ := small_separator ht
  have h := separation hk hA hs ha H hh' hz
  have he := Nat.mul_le_mul_left (d+2) h
  have hf := Nat.mul_le_mul_left (t+1) hd
  exact hh.not_ge (he.trans (by rw [mul_add,mul_left_comm _ (t+1)]
                                exact Nat.add_le_add_left hf _))

theorem near_full {A : Finset E} (hk : 0 < k) (hA : MeetsLinesInAtMost (k+1) A)
    (hs : p*k+(k+1) ≤ A.card+t)
    (hp' : 2*(t+(t+1)*(4*(k+1)*(t+1))) < p) :
    ∃ F : R, F ≠ 0 ∧ F.totalDegree ≤ 4*(k+1)*(t+1) ∧ ∀ x ∈ A, eval x F = 0 := by
  let d := 4*(k+1)*(t+1)
  apply curve_test hk hA hs d
  have hu := Nat.mul_lt_mul_of_pos_left hp' (show 0 < d+2 by omega)
  have hv := Nat.mul_le_mul_left (t+1) (cardinal hA)
  change (d+2)*(2*(t+(t+1)*d)) < (d+2)*p at hu
  have hw : 4*((t+1)*A.card) ≤ (d+2)*p := by
    unfold d
    nlinarith only [hv,show 0 ≤ p by omega]
  nlinarith only [hw,hu]

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 MvPolynomial Finset PlaneSections
open scoped Classical
variable {d : ℕ} {K : Type} [Field K]
local notation "E" => (Fin 2 → K)
local notation "R" => MvPolynomial (Fin 2) K

theorem extract (d : ℕ) (A : Finset E) :
    ∃ B ⊆ A, (∃ F : R, F ≠ 0 ∧ F.totalDegree ≤ d ∧ ∀ x ∈ A, x ∉ B → eval x F = 0) ∧
      ∀ a : E, ∃ H : R, eval a H ≠ 0 ∧ (∀ x ∈ B, x ≠ a → eval x H = 0) ∧
        (d+2)*H.totalDegree ≤ 2*B.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hA : tests d A
    · obtain ⟨U,hu,ht,he⟩ := minimum hA
      have hs := size ht
      have hn : U.Nonempty := card_pos.mp (by nlinarith)
      obtain ⟨B,hB,⟨F,hF,hd,hz⟩,hb⟩ := ih _ (sdiff_ssubset hu hn)
      have dis : Disjoint U B := disjoint_left.mpr fun _ hu hb => (mem_sdiff.mp (hB hb)).2 hu
      have hc := card_union_of_disjoint dis
      refine ⟨U ∪ B,union_subset hu (hB.trans sdiff_subset),⟨F,hF,hd,?_⟩,?_⟩
      · intro x hx h
        exact hz _ (mem_sdiff.mpr ⟨hx,fun e => h (mem_union_left _ e)⟩)
          (fun e => h (mem_union_right _ e))
      intro a
      obtain ⟨P,hp,hP,hp'⟩ := he a
      obtain ⟨Q,hQ,hq,hq'⟩ := hb a
      refine ⟨P*Q,by rw [map_mul];exact mul_ne_zero hP hQ,?_,?_⟩
      · intro x hx hn
        rw [map_mul]
        rcases mem_union.mp hx with hx|hx
        · rw [hp' x hx hn,zero_mul]
        rw [hq x hx hn,mul_zero]
      have hh := Nat.mul_le_mul_left (d+2)
        ((totalDegree_mul P Q).trans (Nat.add_le_add_right hp Q.totalDegree))
      rw [mul_add] at hh
      nlinarith only [hh,hq',hs,hc]
    unfold tests at hA
    push Not at hA
    obtain ⟨F,hd,hz,hF⟩ := hA
    exact ⟨∅,empty_subset _,⟨F,hF,hd,fun x hx _ => hz _ hx⟩,fun a => ⟨1,by simp,by simp,by simp⟩⟩

end
end CapMoments

