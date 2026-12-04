import OMAReductions.R_Erdos461_erdos_461_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @PythonProgrammer77

/-! An exact period for the count of distinct smooth components.
The observation that repeated labels have odd cofactors comes from
@MikhailLevit1987. The finite residue search was described by @LucasGenova.
The proof transports the equality relation on all positions in the interval. -/

namespace SmoothPeriod461

open Finset Erdos461

theorem component_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (t : ℕ) :
    smoothComponent t (a*b) = smoothComponent t a * smoothComponent t b := by
  simpa only [smoothComponent,List.filter_append,List.prod_append] using
    ((Nat.perm_primeFactorsList_mul ha hb).filter (fun p => decide (p < t))).prod_eq

theorem component_of_smooth {u t : ℕ} (hu : u ∈ Nat.smoothNumbers t) :
    smoothComponent t u = u := by
  have pos := (Nat.mem_smoothNumbers_iff_forall_le.mp hu).1
  have lt (p : ℕ) (hp : p ∈ u.primeFactorsList) : p < t :=
    Nat.mem_smoothNumbers'.mp hu p (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp)
  unfold smoothComponent
  rw [List.filter_eq_self.mpr (by simpa using lt), Nat.prod_primeFactorsList pos]

theorem component_of_rough {v t : ℕ} (rough : ∀ p : ℕ, p.Prime → p < t → ¬ p ∣ v) :
    smoothComponent t v = 1 := by
  unfold smoothComponent
  have nil : v.primeFactorsList.filter (fun p => decide (p<t)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    simp only [decide_eq_true_eq]
    exact fun small => rough p (Nat.prime_of_mem_primeFactorsList hp) small
      (Nat.dvd_of_mem_primeFactorsList hp)
  rw [nil]
  rfl

/-- Factor a positive integer into its smooth part and a cofactor coprime
to every prime below the cutoff. -/
theorem split_component {m : ℕ} (hm : 0 < m) (t : ℕ) :
    ∃ v : ℕ, 0 < v ∧ m = smoothComponent t m * v ∧
      ∀ p : ℕ, p.Prime → p < t → ¬ p ∣ v := by
  let v := (m.primeFactorsList.filter (fun p => !(decide (p<t)))).prod
  have split : smoothComponent t m * v = m := by
    simpa only [smoothComponent,v,List.prod_append,Nat.prod_primeFactorsList hm.ne'] using
      (List.filter_append_perm (fun p => decide (p<t)) m.primeFactorsList).prod_eq
  have vp : 0 < v := by
    by_contra! h
    have vz : v = 0 := by omega
    rw [vz,mul_zero] at split
    omega
  refine ⟨v,vp,split.symm,?_⟩
  intro p hp small dvd
  obtain ⟨q,hq,pq⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp dvd
  have mem := List.mem_filter.mp hq
  have prime := Nat.prime_of_mem_primeFactorsList mem.1
  have eq : p = q := (Nat.prime_dvd_prime_iff_eq hp prime).mp pq
  subst q
  simpa [small] using mem.2


def modulus (t : ℕ) : ℕ :=
  (Icc 1 ((t-1)/2)).lcm id * ∏ p ∈ Nat.primesBelow t, p

/-- Congruence preserves each possible repeated label. Testing a label u
requires only divisibility by u and by up for primes p below t. -/
theorem small_congr {n m t : ℕ} (hn : 0 < n) (hm : 0 < m)
    (cong : Nat.ModEq (modulus t) n m) (small : smoothComponent t n ≤ (t-1)/2) :
    smoothComponent t m = smoothComponent t n := by
  let u := smoothComponent t n
  have us : u ∈ Nat.smoothNumbers t := smoothComponent_mem_smoothNumbers t n
  have up : 0 < u := Nat.pos_of_ne_zero (Nat.mem_smoothNumbers_iff_forall_le.mp us).1
  obtain ⟨v,_,hnv,hv⟩ := split_component hn t
  change n = u*v at hnv
  have base : u ∣ (Icc 1 ((t-1)/2)).lcm id :=
    dvd_lcm (f := id) (mem_Icc.mpr ⟨up,small⟩)
  have umod : u ∣ modulus t := dvd_mul_of_dvd_left base _
  have un : u ∣ n := ⟨v,hnv⟩
  obtain ⟨w,hw⟩ := (cong.dvd_iff umod).mp un
  have wp : w ≠ 0 := by rintro rfl; simp_all
  have rough (p : ℕ) (hp : p.Prime) (hlt : p < t) : ¬ p ∣ w := by
    intro hpw
    have prime : p ∣ ∏ q ∈ Nat.primesBelow t, q :=
      dvd_prod_of_mem id (Nat.mem_primesBelow.mpr ⟨hlt,hp⟩)
    have mod' : u*p ∣ modulus t := Nat.mul_dvd_mul base prime
    have pm : u*p ∣ m := hw ▸ Nat.mul_dvd_mul_left u hpw
    have pn := (cong.dvd_iff mod').mpr pm
    rw [hnv] at pn
    exact hv p hp hlt (Nat.dvd_of_mul_dvd_mul_left up pn)
  change smoothComponent t m = u
  rw [hw,component_mul up.ne' wp,component_of_smooth us,component_of_rough rough,mul_one]

/-- Equal labels on two different positive numbers are separated by twice
the common label, since their rough cofactors are both odd. -/
theorem separation {a b t : ℕ} (ha : 0 < a) (hab : a < b) (ht : 3 ≤ t)
    (h : smoothComponent t a = smoothComponent t b) :
    a+2*smoothComponent t a ≤ b := by
  let u := smoothComponent t a
  have up : 0 < u := Nat.pos_of_ne_zero
    (Nat.mem_smoothNumbers_iff_forall_le.mp (smoothComponent_mem_smoothNumbers t a)).1
  obtain ⟨v,_,hv,rv⟩ := split_component ha t
  obtain ⟨w,_,hw,rw'⟩ := split_component (ha.trans hab) t
  change a = u*v at hv
  rw [←h] at hw
  change b = u*w at hw
  have vodd := rv 2 Nat.prime_two (by omega)
  have wodd := rw' 2 Nat.prime_two (by omega)
  have vw : v < w := by
    rw [hv,hw] at hab
    exact (Nat.mul_lt_mul_left up).mp hab
  have step : v+2 ≤ w := by omega
  change a+2*u ≤ b
  rw [hv,hw]
  simpa only [Nat.mul_add,Nat.mul_comm u 2] using Nat.mul_le_mul_left u step

theorem equality_transfers {t n m i j : ℕ} (ht : 3 ≤ t)
    (hi : i ∈ Icc 1 t) (hj : j ∈ Icc 1 t) (cong : Nat.ModEq (modulus t) n m)
    (h : smoothComponent t (n+i) = smoothComponent t (n+j)) :
    smoothComponent t (m+i) = smoothComponent t (m+j) := by
  obtain ⟨ipos,imax⟩ := mem_Icc.mp hi
  obtain ⟨jpos,jmax⟩ := mem_Icc.mp hj
  by_cases eq : i=j
  · simp [eq]
  have small : smoothComponent t (n+i) ≤ (t-1)/2 := by
    rcases lt_or_gt_of_ne eq with low | high
    · have sep := separation (show 0 < n + i by omega) (show n + i < n + j by omega) ht h
      omega
    · have sep := separation (show 0 < n + j by omega) (show n + j < n + i by omega) ht h.symm
      rw [←h] at sep
      omega
  have a := small_congr (show 0 < n + i by omega) (show 0 < m + i by omega) (cong.add_right i) small
  have b := small_congr (show 0 < n + j by omega) (show 0 < m + j by omega) (cong.add_right j) (h ▸ small)
  exact a.trans (h.trans b.symm)

/-- Two maps inducing the same equality relation on a finite domain have
equally many values. -/
theorem card_image_partition {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (I : Finset α) (F : α → β) (G : α → γ)
    (h : ∀ i ∈ I, ∀ j ∈ I, F i = F j ↔ G i = G j) :
    (I.image F).card = (I.image G).card := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have rest := ih (fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have mem : F a ∈ I.image F ↔ G a ∈ I.image G := by
      constructor
      · intro hx
        obtain ⟨i,hi,eq⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨i,hi,(h i (mem_insert_of_mem hi) a (mem_insert_self a I)).mp eq⟩
      · intro hx
        obtain ⟨i,hi,eq⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨i,hi,(h i (mem_insert_of_mem hi) a (mem_insert_self a I)).mpr eq⟩
    rw [image_insert,image_insert]
    by_cases hf : F a ∈ I.image F
    · simpa [hf,mem.mp hf] using rest
    · have hg : G a ∉ I.image G := fun x => hf (mem.mpr x)
      rw [card_insert_of_notMem hf,card_insert_of_notMem hg,rest]

theorem offset_count (n t : ℕ) :
    f n t = ((Icc 1 t).image (fun i => smoothComponent t (n+i))).card := by
  have seg : (Icc 1 t).image (fun i => n+i) = Icc (n+1) (n+t) := by
    ext x
    simp only [mem_image,mem_Icc]
    constructor
    · rintro ⟨i,⟨_,_⟩,rfl⟩
      omega
    · rintro ⟨_,_⟩
      exact ⟨x-n,by omega,by omega⟩
  rw [f,←seg,image_image]
  rfl

theorem periodic {t : ℕ} (ht : 3 ≤ t) {n m : ℕ} (cong : Nat.ModEq (modulus t) n m) :
    f n t = f m t := by
  rw [offset_count,offset_count]
  exact card_image_partition _ _ _ (fun _ hi _ hj =>
    ⟨equality_transfers ht hi hj cong,equality_transfers ht hi hj cong.symm⟩)

end SmoothPeriod461

theorem OMA.solution : OMA.R_Erdos461_erdos_461_R1_H1_R1_H3_R1.H1 :=
  fun _ ht _ _ h => SmoothPeriod461.periodic ht h
