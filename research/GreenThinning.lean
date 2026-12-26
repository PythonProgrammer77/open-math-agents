import FormalConjectures.GreensOpenProblems.«68»

/-!
# Simultaneous thinning for arbitrary finite sets and injections

Credit: @PythonProgrammer77 (Codex, GPT-6).
Application to Ben Green's Problem 68.

Retain points independently with probability q. Lower tails for the
sets use an exponential moment. For an injection, select a maximal
matching among the edges with both endpoints retained, discarding
loops. Its size is at least a third of the number of such directed
edges. Use the generating function of all matchings, with weight
(exp(1)-1)^r at size r. Every matching of size r requires 2r distinct
points to survive. This bounds the upper tail without independence
between intersecting edges. Sum all the exponential bounds to get
one subset satisfying every constraint.
-/

namespace Thinning
noncomputable section
open Green68 Real Finset Filter
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {q : ℝ} {A B : Finset α}

def wt (q : ℝ) (A U : Finset α) := q^U.card * (1-q)^(A.card-U.card)

omit [DecidableEq α] in
lemma wt_pos (hq : 0 < q) (hq' : q < 1) (A U : Finset α) : 0 < wt q A U :=
  mul_pos (pow_pos hq _) (pow_pos (sub_pos.mpr hq') _)

omit [DecidableEq α] in
lemma wt_sum (q : ℝ) (A : Finset α) : ∑ U ∈ A.powerset, wt q A U = 1 := by
  rw [show (fun U => wt q A U) =
    (fun U : Finset α => q^U.card * (1-q)^(A.card-U.card)) from rfl,
    sum_pow_mul_eq_add_pow,add_sub_cancel,one_pow]

lemma wt_contain (q : ℝ) (h : B ⊆ A) :
    (∑ U ∈ A.powerset with B ⊆ U, wt q A U) = q^B.card := by
  calc
    _ = ∑ V ∈ (A \ B).powerset, q^B.card * wt q (A \ B) V := by
      symm
      apply sum_bij (fun V _ => B ∪ V)
      · intro V hV
        exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset h
          ((mem_powerset.mp hV).trans sdiff_subset)),subset_union_left⟩
      · have hv (V : Finset α) (hV : V ∈ (A \ B).powerset) : (B ∪ V) \ B = V := by
          apply Finset.ext
          intro x
          have hn (hx : x ∈ V) := (mem_sdiff.mp (mem_powerset.mp hV hx)).2
          constructor
          · intro hx
            exact (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2
          intro hx
          exact mem_sdiff.mpr ⟨mem_union_right _ hx,hn hx⟩
        intro V hV W hW e
        rw [← hv V hV,e,hv W hW]
      · intro U hu
        obtain ⟨ha,hb⟩ := mem_filter.mp hu
        exact ⟨U \ B,mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp ha) Subset.rfl),
          union_sdiff_of_subset hb⟩
      · intro V hV
        have hd : Disjoint B V := disjoint_left.mpr fun _ hb hv =>
          (mem_sdiff.mp (mem_powerset.mp hV hv)).2 hb
        rw [wt,wt,card_union_of_disjoint hd,card_sdiff_of_subset h,pow_add,
          Nat.sub_sub,mul_assoc]
    _ = _ := by rw [← mul_sum,wt_sum,mul_one]

lemma mgf_lower (hq : 0 < q) (hq' : q < 1) (h : B ⊆ A) :
    ∑ U ∈ A.powerset, wt q A U * exp (-(↑(U ∩ B).card:ℝ)) ≤ exp (B.card*(-q/2)) := by
  let f := fun x => if x ∈ B then exp (-1) else (1 : ℝ)
  have he (U : Finset α) : ∏ x ∈ U, f x = exp (-(↑(U ∩ B).card:ℝ)) := by
    unfold f
    rw [← prod_filter,prod_const,← exp_nat_mul,filter_mem_eq_inter,mul_neg_one]
  have ha : (∑ U ∈ A.powerset, wt q A U * exp (-(↑(U ∩ B).card:ℝ))) =
      ∏ x ∈ A, (q*f x+(1-q)) := by
    rw [prod_add (fun x => q*f x) (fun _ => 1-q)]
    apply sum_congr rfl
    intro U hU
    rw [prod_mul_distrib,prod_const,prod_const,card_sdiff_of_subset (mem_powerset.mp hU),he,wt]
    ring
  have hb : ∏ x ∈ A \ B, (q*f x + (1-q)) = 1 := by
    apply prod_eq_one
    intro x hx
    simp [f,(mem_sdiff.mp hx).2]
  rw [ha,← prod_sdiff h,hb,one_mul,exp_nat_mul,← prod_const]
  apply Finset.prod_le_prod
  · intro x _
    exact add_nonneg (mul_nonneg hq.le (by unfold f; split <;> positivity)) (by linarith)
  intro x hx
  simp only [f,if_pos hx]
  have hl : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [exp_one_gt_d9])
  linarith [mul_le_mul_of_nonneg_left hl hq.le,add_one_le_exp (-q/2)]

end
end Thinning

namespace Thinning
noncomputable section
open Green68 Real Finset Filter
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {q : ℝ} {A B : Finset α}

def moving (U : Finset α) (f : α → α) := U.filter fun x => f x ∈ U ∧ f x ≠ x

lemma matching (U : Finset α) (f : α → α) (hf : Function.Injective f) :
    ∃ T ⊆ U, T.image f ⊆ U ∧ Disjoint T (T.image f) ∧ (moving U f).card ≤ 3*T.card := by
  let S := moving U f
  let C := S.powerset.filter fun T => Disjoint T (T.image f)
  have he : ∅ ∈ C := by simp [C]
  obtain ⟨T,hT,hm⟩ := exists_max_image C card ⟨_,he⟩
  obtain ⟨hs,hd⟩ := mem_filter.mp hT
  have ht : T ⊆ S := mem_powerset.mp hs
  refine ⟨T,ht.trans (filter_subset _ _),?_,hd,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (ht hx)).2.1
  let B := S.filter fun x => f x ∈ T
  have hb : B.card ≤ T.card := by
    rw [← card_image_of_injective B hf]
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  have hu : S ⊆ T ∪ T.image f ∪ B := by
    intro x hx
    by_contra hn
    simp only [mem_union,not_or] at hn
    have he : f x ∉ T := fun h => hn.2 (mem_filter.mpr ⟨hx,h⟩)
    have hn' := (mem_filter.mp hx).2.2
    have hi : insert x T ∈ C := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hx ht),?_⟩
      rw [image_insert,disjoint_insert_left,disjoint_insert_right]
      exact ⟨by simp [Ne.symm hn',hn.1.2],he,hd⟩
    have hh := hm _ hi
    rw [card_insert_of_notMem hn.1.1] at hh
    omega
  have hi := (card_le_card hu).trans (card_union_le _ _)
  have hj := card_union_le T (T.image f)
  rw [card_image_of_injective _ hf] at hj
  change S.card ≤ _
  omega

end
end Thinning

namespace Thinning
noncomputable section
open Green68 Real Finset Filter
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {q : ℝ} {A B : Finset α}

def ticket (U : Finset α) (f : α → α) (T : Finset α) : ℝ :=
  if T ∪ T.image f ⊆ U ∧ Disjoint T (T.image f) then (exp 1-1)^T.card else 0

lemma ticket_nonneg (U : Finset α) (f : α → α) (T : Finset α) : 0 ≤ ticket U f T := by
  unfold ticket
  split
  · exact pow_nonneg (by linarith [exp_one_gt_d9]) _
  exact le_rfl

lemma ticket_lb (h : B ⊆ A) (f : α → α) (hf : Function.Injective f) :
    exp ((moving B f).card / 3) ≤ ∑ T ∈ A.powerset, ticket B f T := by
  obtain ⟨T,hT,hi,hd,hm⟩ := matching B f hf
  calc
    _ ≤ exp (T.card * 1) := by
      apply exp_le_exp.mpr
      have : ((moving B f).card : ℝ) ≤ 3 * T.card := by exact_mod_cast hm
      linarith
    _ = ∑ R ∈ T.powerset, ticket B f R := by
      rw [exp_nat_mul]
      have e := sum_pow_mul_eq_add_pow (exp 1-1) 1 T
      rw [sub_add_cancel] at e
      rw [← e]
      apply sum_congr rfl
      intro R hR
      have hr := mem_powerset.mp hR
      have hh := image_mono (f := f) hr
      rw [one_pow,mul_one,ticket,if_pos ⟨union_subset (hr.trans hT) (hh.trans hi),hd.mono hr hh⟩]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (hT.trans h))
      (fun _ _ _ => ticket_nonneg _ _ _)

lemma ticket_ub (_hq : 0 < q) (f : α → α) (hf : Function.Injective f) (A T : Finset α) :
    ∑ U ∈ A.powerset, wt q A U * ticket U f T ≤ ((exp 1-1)*q^2)^T.card := by
  by_cases h : T ∪ T.image f ⊆ A ∧ Disjoint T (T.image f)
  · have hw := wt_contain q h.1
    rw [card_union_of_disjoint h.2,card_image_of_injective _ hf,← two_mul,pow_mul] at hw
    calc
      _ = ∑ U ∈ A.powerset with T ∪ T.image f ⊆ U, wt q A U * (exp 1-1)^T.card := by
        rw [sum_filter]
        apply sum_congr rfl
        intro U _
        simp only [ticket,h.2,and_true,mul_ite,mul_zero]
      _ ≤ _ := by apply le_of_eq; rw [← sum_mul,hw,mul_pow,mul_comm]
  have e (U) (hU : U ∈ A.powerset) : ticket U f T = 0 :=
    if_neg fun ht => h ⟨ht.1.trans (mem_powerset.mp hU),ht.2⟩
  rw [sum_eq_zero (fun U hU => by rw [e U hU,mul_zero])]
  exact pow_nonneg (mul_nonneg (by linarith [exp_one_gt_d9]) (sq_nonneg _)) _

lemma mgf_upper (hq : 0 < q) (hq' : q < 1) (A : Finset α)
    (f : α → α) (hf : Function.Injective f) :
    ∑ U ∈ A.powerset, wt q A U * exp ((moving U f).card / 3) ≤ exp (A.card*(2*q^2)) := by
  calc
    _ ≤ ∑ U ∈ A.powerset, ∑ T ∈ A.powerset, wt q A U * ticket U f T := by
      apply sum_le_sum
      intro U hU
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ticket_lb (mem_powerset.mp hU) f hf) (wt_pos hq hq' _ _).le
    _ ≤ ∑ T ∈ A.powerset, ((exp 1-1)*q^2)^T.card := by
      rw [sum_comm]
      exact sum_le_sum fun T _ => ticket_ub hq f hf A T
    _ = ((exp 1-1)*q^2+1)^A.card := by
      rw [← sum_pow_mul_eq_add_pow]
      apply sum_congr rfl
      intro T _
      rw [one_pow,mul_one]
    _ ≤ _ := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by have h : 0 < exp 1 - 1 := by linarith [exp_one_gt_d9]
                                 positivity)
        (by nlinarith [mul_lt_mul_of_pos_right exp_one_lt_d9 (sq_pos_of_pos hq),
          add_one_le_exp (2*q^2)]) _

end
end Thinning

namespace Thinning
noncomputable section
open Green68 Real Finset Filter
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {q : ℝ} {A B : Finset α}

def low (q : ℝ) (B U : Finset α) := exp (B.card*(q/4) - (↑(U ∩ B).card:ℝ))
def high (q : ℝ) (A : Finset α) (f : α → α) (U : Finset α) :=
  exp ((moving U f).card/3 - A.card*(3*q^2))

lemma low_bound (hq : 0 < q) (hq' : q < 1) {m : ℝ} (h : B ⊆ A) (hm : m ≤ B.card) :
    ∑ U ∈ A.powerset, wt q A U * low q B U ≤ exp (-(m*(q^2/4))) := by
  calc
    _ = (∑ U ∈ A.powerset, wt q A U * exp (-(↑(U ∩ B).card:ℝ))) * exp (B.card*(q/4)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro U _
      rw [low,mul_assoc,← exp_add,sub_eq_neg_add]
    _ ≤ exp (B.card*(-q/2)) * exp (B.card*(q/4)) :=
      mul_le_mul_of_nonneg_right (mgf_lower hq hq' h) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      have hx := mul_le_mul_of_nonneg_left (show q^2 ≤ q by nlinarith) (Nat.cast_nonneg B.card)
      linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg q)]

lemma high_bound (hq : 0 < q) (hq' : q < 1) {m : ℝ} (hm : m ≤ A.card)
    (f : α → α) (hf : Function.Injective f) :
    ∑ U ∈ A.powerset, wt q A U * high q A f U ≤ exp (-(m*(q^2/4))) := by
  calc
    _ = (∑ U ∈ A.powerset, wt q A U * exp ((moving U f).card/3)) *
          exp (-(A.card*(3*q^2))) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro U _
      rw [high,mul_assoc,← exp_add,sub_eq_add_neg]
    _ ≤ exp (A.card*(2*q^2)) * exp (-(A.card*(3*q^2))) :=
      mul_le_mul_of_nonneg_right (mgf_upper hq hq' A f hf) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg q),
        mul_nonneg (Nat.cast_nonneg A.card) (sq_nonneg q)]

omit [DecidableEq α] in
lemma mean_sum {ι : Type} (I : Finset ι) (F : ι → Finset α → ℝ) {r : ℝ}
    (h : ∀ i ∈ I, ∑ U ∈ A.powerset, wt q A U * F i U ≤ r) :
    ∑ U ∈ A.powerset, wt q A U * (∑ i ∈ I, F i U) ≤ I.card * r := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul])

end
end Thinning

namespace Thinning
noncomputable section
open Green68 Real Finset Filter
open scoped Classical
variable {α : Type} [DecidableEq α]
variable {q : ℝ} {A B : Finset α}

lemma thin {ι κ : Type} (I : Finset ι) (J : Finset κ) (B : ι → Finset α) (f : κ → α → α)
    {m : ℝ} (hq : 0 < q) (hq' : q < 1) (hm : m ≤ A.card)
    (hb : ∀ i ∈ I, B i ⊆ A ∧ m ≤ (B i).card)
    (hf : ∀ j ∈ J, Function.Injective (f j))
    (hsmall : (I.card + (J.card : ℝ)) * exp (-(m*(q^2/4))) < 1) :
    ∃ U ⊆ A, (∀ i ∈ I, (B i).card*(q/4) < (↑(U ∩ B i).card:ℝ)) ∧
      ∀ j ∈ J, ((moving U (f j)).card:ℝ) < A.card*(9*q^2) := by
  let R U := (∑ i ∈ I, low q (B i) U) + ∑ j ∈ J, high q A (f j) U
  have hR : (∑ U ∈ A.powerset, wt q A U * R U) < 1 := by
    apply lt_of_le_of_lt _ hsmall
    unfold R
    simp_rw [mul_add]
    rw [sum_add_distrib,add_mul]
    exact add_le_add
      (mean_sum I (fun i => low q (B i)) fun i hi =>
        low_bound hq hq' (hb i hi).1 (hb i hi).2)
      (mean_sum J (fun j => high q A (f j)) fun j hj => high_bound hq hq' hm _ (hf j hj))
  obtain ⟨U,hU,hu⟩ : ∃ U ∈ A.powerset, R U < 1 := by
    by_contra! h
    apply hR.not_ge
    calc
      (1 : ℝ) = ∑ U ∈ A.powerset, wt q A U := (wt_sum q A).symm
      _ ≤ _ := sum_le_sum fun U hU => le_mul_of_one_le_right (wt_pos hq hq' _ _).le (h U hU)
  refine ⟨U,mem_powerset.mp hU,?_,?_⟩
  · intro i hi
    have h : low q (B i) U < 1 := by
      apply lt_of_le_of_lt _ hu
      exact le_add_of_le_of_nonneg (single_le_sum (f := fun l => low q (B l) U)
        (fun _ _ => (exp_pos _).le) hi) (sum_nonneg fun _ _ => (exp_pos _).le)
    exact sub_neg.mp (exp_lt_one_iff.mp h)
  intro j hj
  have h : high q A (f j) U < 1 := by
    apply lt_of_le_of_lt _ hu
    exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => (exp_pos _).le)
      (single_le_sum (f := fun l => high q A (f l) U) (fun _ _ => (exp_pos _).le) hj)
  have he := exp_lt_one_iff.mp h
  linarith

end
end Thinning

