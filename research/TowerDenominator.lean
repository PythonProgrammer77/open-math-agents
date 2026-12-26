import TowerHeight
noncomputable section
namespace DenBound
open CutBound IsLocalRing
/-! # Clearing a prime with one denominator for MO 243113, by @PythonProgrammer77 and Codex. -/
section Saturation
variable {A B : Type} [CommRing A] [CommRing B]
/-- Perturb a chosen element by an element of L to miss a finite
antichain of primes. -/
lemma perturb (U : Finset (Ideal B)) (I L : Ideal B) (x : B)
    (hp : ∀ P ∈ U, P ∈ I.minimalPrimes)
    (hx : ∀ P ∈ U, L ≤ P → x ∉ P) :
    ∃ y ∈ L, ∀ P ∈ U, x + y ∉ P := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨0,L.zero_mem,by simp⟩
  | @insert P U hP ih =>
    obtain ⟨a,ha,h⟩ := ih (fun p h => hp p (Finset.mem_insert_of_mem h))
      (fun p h => hx p (Finset.mem_insert_of_mem h))
    have hm := Finset.mem_insert_self P U
    by_cases h' : x+a ∈ P
    · have nl : ¬ L ≤ P := by
        intro e
        exact hx P hm e (by simpa using P.sub_mem h' (e ha))
      have np : ∀ p ∈ U, ∃ b ∈ p, b ∉ P := by
        intro p hu
        by_contra! le
        have hle : p ≤ P := fun z hz => le z hz
        have e : P ≤ p := (hp P hm).2 (hp p (Finset.mem_insert_of_mem hu)).1 hle
        exact hP ((le_antisymm hle e) ▸ hu)
      obtain ⟨b,hb,hbp⟩ := Set.not_subset.mp nl
      choose! z hz hn using np
      let c := b * ∏ p ∈ U, z p
      have : P.IsPrime := (hp P hm).isPrime
      have hc : c ∉ P := (hp P hm).isPrime.mul_notMem hbp
        (fun hh => by obtain ⟨p,h,he⟩ := Ideal.IsPrime.prod_mem_iff.mp hh; exact hn p h he)
      refine ⟨a+c,L.add_mem ha (L.mul_mem_right _ hb),?_⟩
      intro p hmu hmem
      rw [← add_assoc] at hmem
      rcases Finset.mem_insert.mp hmu with rfl|hu
      · exact hc (by simpa using p.sub_mem hmem h')
      · have : p.IsPrime := (hp p (Finset.mem_insert_of_mem hu)).isPrime
        have e : c ∈ p := p.mul_mem_left _ (Ideal.IsPrime.prod_mem_iff.mpr ⟨p,hu,hz p hu⟩)
        exact h p hu (by simpa using p.sub_mem hmem e)
    · exact ⟨a,ha,fun p hmu => by rcases Finset.mem_insert.mp hmu with rfl|hu; exact h';exact h p hu⟩
end Saturation
section
variable {A : Type} [CommRing A]

/-- Single out one component by prime avoidance, then clear one
denominator there. The same denominator works for all elements of P. -/
lemma clearComponent (J P : Ideal A) [P.IsPrime]
    (hl : ∀ x ∈ P, ∃ d ∉ P, d*x ∈ J)
    (U : Finset (Ideal A)) (hu : ∀ p ∈ U, p.IsPrime ∧ (P ≤ p → P = p))
    (hc : ∀ a b, a*b ∈ J → b ∉ J → ∃ p ∈ U, a ∈ p) :
    ∃ d ∉ P, ∀ x ∈ P, d*x ∈ J := by
  classical
  have hex : ∃ y ∈ P, ∀ p ∈ U, P ≠ p → y ∉ p := by
    by_contra! h
    obtain ⟨p,hp,le⟩ := (Ideal.subset_union_prime (I := P)
      (s := U.filter (fun p => P ≠ p)) (f := fun p => p) ⊥ ⊥
      (fun p hp _ _ => (hu _ (Finset.mem_filter.mp hp).1).1)).mp (by
        intro y hy
        obtain ⟨p,hp,hn,hm⟩ := h y hy
        exact Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hp,hn⟩,hm⟩⟩)
    exact (Finset.mem_filter.mp hp).2 ((hu p (Finset.mem_filter.mp hp).1).2 le)
  obtain ⟨y,hy,hy'⟩ := hex
  obtain ⟨d,hd,hd'⟩ := hl y hy
  refine ⟨d,hd,fun x hx => ?_⟩
  obtain ⟨e,he,he'⟩ := hl x hx
  by_contra hn
  let I := J.colon (Ideal.span {d*x})
  have hyI : y ∈ I := Ideal.mem_colon_span_singleton.mpr (by
    rw [← mul_assoc,mul_comm y d];exact J.mul_mem_right _ hd')
  have heI : e ∈ I := Ideal.mem_colon_span_singleton.mpr (by
    rw [mul_left_comm];exact J.mul_mem_left _ he')
  obtain ⟨p,hp,le⟩ := (Ideal.subset_union_prime (I := I) (s := U) (f := fun p => p)
    ⊥ ⊥ (fun p hp _ _ => (hu p hp).1)).mp (by
      intro a ha
      obtain ⟨p,hp,hap⟩ := hc _ _ (Ideal.mem_colon_span_singleton.mp ha) hn
      exact Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hp,hap⟩⟩)
  by_cases h : P = p
  · exact he (h.symm ▸ le heI)
  exact hy' p hp h (le hyI)

lemma clearAt (J P : Ideal A) [P.IsPrime]
    (h : maximalIdeal (Localization.AtPrime P) ≤ J.map (algebraMap A (Localization.AtPrime P))) :
    ∀ x ∈ P, ∃ d ∉ P, d*x ∈ J := by
  intro x hx
  let S := Localization.AtPrime P
  have hm := h ((IsLocalization.AtPrime.to_map_mem_maximal_iff S P x).mpr hx)
  obtain ⟨⟨⟨y,hy⟩,s⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl S).mp hm
  have hd : algebraMap A S (s.val*x) = algebraMap A S y := by
    rw [map_mul,mul_comm];exact he
  obtain ⟨t,ht⟩ := (IsLocalization.eq_iff_exists P.primeCompl S).mp hd
  refine ⟨t.val*s.val,‹P.IsPrime›.mul_notMem t.property s.property,?_⟩
  change t.val * (s.val * x) = t.val*y at ht
  rw [mul_assoc,ht]
  exact J.mul_mem_left _ hy
end
section
variable {A : Type} [CommRing A]
lemma buildCuts
    (cover : ∀ (n : ℕ) (J : ℕ → Ideal A), J 0 = ⊥ → J n ≠ ⊤ →
      (∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧
        ∀ b, a*b ∈ J i → b ∈ J i) →
      ∃ U : Finset (Ideal A), (∀ P ∈ U, P ∈ (J n).minimalPrimes) ∧
        ∀ a b, a*b ∈ J n → b ∉ J n → ∃ P ∈ U, a ∈ P)
    (P : Ideal A) [P.IsPrime] (s : Finset (Localization.AtPrime P))
    (hs : ∀ y ∈ s, y ∈ maximalIdeal (Localization.AtPrime P))
    (ht : (s.card : ℕ∞) ≤ P.height) :
    ∃ J : ℕ → Ideal A, J 0 = ⊥ ∧ J s.card ≤ P ∧ (J s.card).FG ∧
      (∀ i < s.card, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧
        ∀ b, a*b ∈ J i → b ∈ J i) ∧
      ∀ y ∈ s, y ∈ (J s.card).map (algebraMap A (Localization.AtPrime P)) ⊔
        maximalIdeal (Localization.AtPrime P) * maximalIdeal (Localization.AtPrime P) := by
  classical
  let S := Localization.AtPrime P
  let m := maximalIdeal S
  let f := algebraMap A S
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ⊥,rfl,bot_le,Submodule.fg_bot,by simp,by simp⟩
  | @insert y s hy ih =>
    rw [Finset.card_insert_of_notMem hy] at ht ⊢
    have hh : (s.card : ℕ∞) < P.height :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self s.card) ht
    obtain ⟨J,h0,hP,fg,steps,hgen⟩ := ih (fun z hz => hs z (Finset.mem_insert_of_mem hz)) hh.le
    obtain ⟨⟨x,u⟩,hu⟩ := IsLocalization.surj P.primeCompl y
    change y * f u.val = f x at hu
    have hx : x ∈ P := (IsLocalization.AtPrime.to_map_mem_maximal_iff S P x).mp (by
      change f x ∈ m
      rw [← hu]
      exact m.mul_mem_right _ (hs y (Finset.mem_insert_self y s)))
    obtain ⟨U,hU,hcov⟩ := cover s.card J h0 (ne_top_of_le_ne_top ‹P.IsPrime›.ne_top hP) steps
    obtain ⟨a,ha,avoid⟩ := perturb U (J s.card) (P*P) x hU (by
      intro p hp le _
      have hg : P ≤ p := ((hU p hp).isPrime.mul_le.mp le).elim id id
      exact hh.not_ge ((Ideal.height_mono hg).trans
        (heightBound cover _ J h0 steps p (hU p hp))))
    have hreg (b : A) (hb : (x+a)*b ∈ J s.card) : b ∈ J s.card := by
      by_contra he
      obtain ⟨Q,hQ,hm⟩ := hcov _ _ hb he
      exact avoid Q hQ hm
    let L := J s.card ⊔ Ideal.span {x+a}
    let K (i : ℕ) := if i ≤ s.card then J i else L
    have hl : L ≤ P := sup_le hP ((Ideal.span_singleton_le_iff_mem _).mpr
      (P.add_mem hx (Ideal.mul_le_left ha)))
    have hfg : L.FG := Submodule.FG.sup fg (Submodule.fg_span_singleton _)
    refine ⟨K,by simp [K,h0],by simpa [K] using hl,by simpa [K] using hfg,?_,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
      · simpa [K,if_pos (Nat.le_of_lt h'),if_pos (show i+1 ≤ s.card from h')] using steps i h'
      · subst i
        exact ⟨x+a,by simp [K,L],by simpa [K] using hreg⟩
    intro z hz
    rw [show K (s.card+1) = L by simp [K]]
    rcases Finset.mem_insert.mp hz with rfl|hz'
    · apply (Ideal.unit_mul_mem_iff_mem _
        ((IsLocalization.AtPrime.isUnit_to_map_iff S P u.val).mpr u.property)).mp
      change f u.val * z ∈ L.map f ⊔ m*m
      rw [mul_comm (f u.val) z,hu]
      have hm := Ideal.mem_map_of_mem (algebraMap A S) ha
      rw [Ideal.map_mul,IsLocalization.AtPrime.map_eq_maximalIdeal] at hm
      have hl' : f (x+a) ∈ L.map f := Ideal.mem_map_of_mem f
        (show x+a ∈ L from (show Ideal.span {x+a} ≤ L from le_sup_right) (Ideal.subset_span (Set.mem_singleton _)))
      rw [map_add] at hl'
      have hsub : f x + f a - f a ∈ L.map f ⊔ m*m :=
        Ideal.sub_mem _ ((show L.map f ≤ L.map f ⊔ m*m from le_sup_left) hl')
          ((show m*m ≤ L.map f ⊔ m*m from le_sup_right) hm)
      rwa [add_sub_cancel_right] at hsub
    · have hle : (J s.card).map f ⊔ m*m ≤ L.map f ⊔ m*m :=
        sup_le_sup (Ideal.map_mono (show J s.card ≤ L from le_sup_left)) le_rfl
      exact hle (hgen z hz')
end
section
variable {A : Type} [CommRing A]

/-- At a regular localization the finite minimal prime covers give a
single denominator clearing the whole prime into a finite subideal. -/
theorem weakFromRegular
    (cover : ∀ (n : ℕ) (J : ℕ → Ideal A), J 0 = ⊥ → J n ≠ ⊤ →
      (∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧
        ∀ b, a*b ∈ J i → b ∈ J i) →
      ∃ U : Finset (Ideal A), (∀ P ∈ U, P ∈ (J n).minimalPrimes) ∧
        ∀ a b, a*b ∈ J n → b ∉ J n → ∃ P ∈ U, a ∈ P)
    (P : Ideal A) [P.IsPrime] [IsRegularLocalRing (Localization.AtPrime P)] :
    ∃ d ∉ P, ∃ I : Ideal A, I.FG ∧ I ≤ P ∧ ∀ x ∈ P, d*x ∈ I := by
  classical
  let S := Localization.AtPrime P
  let m := maximalIdeal S
  let f := algebraMap A S
  have fg : m.FG := IsNoetherian.noetherian m
  obtain ⟨s,hcard,hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank fg
  have hs : (s.card : ℕ∞) = P.height := by
    have he := IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P S] at he
    rw [hcard]
    exact_mod_cast he
  have hm : ∀ y ∈ s, y ∈ m := by
    intro y hy
    exact (show Submodule.span S (s : Set S) ≤ m from hspan.le) (Submodule.subset_span hy)
  obtain ⟨J,h0,hp,hfg,steps,hgen⟩ := buildCuts cover P s hm hs.le
  have hloc : m ≤ (J s.card).map f := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := m) fg
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    rw [Ideal.smul_eq_mul]
    exact hspan.ge.trans (Submodule.span_le.mpr (fun y hy => hgen y hy))
  obtain ⟨U,hU,hcov⟩ := cover s.card J h0 (ne_top_of_le_ne_top ‹P.IsPrime›.ne_top hp) steps
  obtain ⟨d,hd,hd'⟩ := clearComponent _ P (clearAt _ P hloc) U (by
    intro p h
    refine ⟨(hU p h).isPrime,fun hle => ?_⟩
    by_contra hne
    have := (hU p h).isPrime
    have hh := (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hne)).trans
      (heightBound cover _ J h0 steps p (hU p h))
    rw [← hs] at hh
    exact (show (s.card : ℕ∞) < (s.card : ℕ∞) + 1 by
      exact_mod_cast Nat.lt_succ_self s.card).not_ge hh) hcov
  exact ⟨d,hd,J s.card,hfg,hp,hd'⟩

theorem improveCover
    (cover : ∀ (n : ℕ) (J : ℕ → Ideal A), J 0 = ⊥ → J n ≠ ⊤ →
      (∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧
        ∀ b, a*b ∈ J i → b ∈ J i) →
      ∃ U : Finset (Ideal A), (∀ P ∈ U, P ∈ (J n).minimalPrimes) ∧
        ∀ a b, a*b ∈ J n → b ∉ J n → ∃ P ∈ U, a ∈ P)
    (reg : ∀ (P : Ideal A) [P.IsPrime], P.height < ⊤ →
      IsRegularLocalRing (Localization.AtPrime P)) :
    ∀ (n : ℕ) (J : ℕ → Ideal A), J 0 = ⊥ → J n ≠ ⊤ →
      (∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧
        ∀ b, a*b ∈ J i → b ∈ J i) →
      ∃ U : Finset (Ideal A), (∀ P ∈ U, P ∈ (J n).minimalPrimes ∧
          (∃ d ∉ P, ∃ I : Ideal A, I.FG ∧ I ≤ P ∧ ∀ x ∈ P, d*x ∈ I)) ∧
        ∀ a b, a*b ∈ J n → b ∉ J n → ∃ P ∈ U, a ∈ P := by
  intro n J h0 hn steps
  obtain ⟨U,hU,hcov⟩ := cover n J h0 hn steps
  refine ⟨U,fun P hp => ⟨hU P hp,?_⟩,hcov⟩
  have := (hU P hp).isPrime
  have := reg P (lt_of_le_of_lt (heightBound cover n J h0 steps P (hU P hp)) (by simp))
  exact weakFromRegular cover P
end
end DenBound
end
