import FourDivisible

open Configuration Finset
open scoped Classical
namespace SignedTwelve
variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

/-- A 36-point set of type (0,3,4) canonically gives a balanced weight-25
    syndrome-one word, or extends along a line to a degree-four maximal arc. -/
theorem triSecantAlternative (h : ProjectivePlane.order P L=12) (s : P → ℤ)
    (binary : ∀ p, s p=0 ∨ s p=1) (size : ∑ p, s p=36)
    (types : ∀ l : L, lineSum s l=0 ∨ lineSum s l=3 ∨ lineSum s l=4) :
    (∃ x : P → ℤ, (∀ p, x p= -1 ∨ x p=0 ∨ x p=1) ∧
      (∑ p, x p)=1 ∧ (∑ p, (x p)^2)=25 ∧ ∀ l : L, lineSum x l % 3=1) ∨
    (∃ (axis : L) (e : P → ℤ), (∀ p, e p=0 ∨ e p=1) ∧
      (∀ p, e p=1 → p ∈ axis ∧ s p=0) ∧ (∑ p, e p)=4 ∧
      (∑ p, (s p+e p))=40 ∧
      ∀ l : L, lineSum (fun p => s p+e p) l=0 ∨ lineSum (fun p => s p+e p) l=4) := by
  classical
  let t (l : L) : ℤ := if lineSum s l=3 then 1 else 0
  let v (l : L) : ℤ := if lineSum s l=4 then 1 else 0
  have bt (l : L) : t l=0 ∨ t l=1 := by dsimp [t]; split <;> omega
  have snn (p : P) : 0 ≤ s p := by rcases binary p with e|e <;> omega
  have vnn (l : L) : 0 ≤ v l := by dsimp [v]; split <;> omega
  have sqs (p : P) : (s p)^2=s p := by rcases binary p with e|e <;> rw [e] <;> norm_num
  have count (l : L) : lineSum s l=3*t l+4*v l := by
    rcases types l with e|e|e <;> norm_num [t,v,e]
  have sqcount (l : L) : (lineSum s l)^2=4*lineSum s l-3*t l := by
    rcases types l with e|e|e <;> norm_num [t,e]
  have first := first_moment h s
  have second := second_moment h s
  simp_rw [sqs,sqcount] at second
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,first,size] at second
  have sizeT : ∑ l, t l=48 := by omega
  have pen (p : P) : 3*pencilTotal t p+4*pencilTotal v p=36+12*s p := by
    have eq := pencil h s p
    rw [size] at eq
    have loc (l : L) : (if p ∈ l then lineSum s l else 0) =
        3*(if p ∈ l then t l else 0)+4*(if p ∈ l then v l else 0) := by
      by_cases hp : p ∈ l <;> simp [hp,count]
    simp_rw [loc] at eq
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at eq
    exact eq
  have div (p : P) : pencilTotal t p % 4=0 := by have q := pen p; omega
  have on (p : P) (sp : s p=1) : pencilTotal t p + pencilTotal v p=13 := by
    have live (l : L) (hp : p ∈ l) : t l + v l=1 := by
      have le := value_le_lsum s snn hp
      rcases types l with eq|eq|eq <;> simp [t,v,eq]
      omega
    change (∑ l : L, if p ∈ l then t l else 0) + (∑ l : L, if p ∈ l then v l else 0)=13
    rw [← Finset.sum_add_distrib,← through_point h p]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hp : p ∈ l <;> simp [hp,live]
  obtain ⟨b,sz,rng,m1,m2,inc⟩ := fourDivisibleLift h t bt div
  have b12 : b=12 := by omega
  subst b
  have card : Fintype.card P=157 := by simpa [h] using ProjectivePlane.card_points P L
  by_cases large : ∃ p : P, pencilTotal t p=12
  · right
    let e (p : P) : ℤ := if pencilQuarter t p=3 then 1 else 0
    obtain ⟨axis,es,ea,meet⟩ := maskFortyEightTwelve h t bt div sizeT large
    change ∑ p, e p=4 at es
    change ∀ p, e p=1 → p ∈ axis at ea
    change ∀ l : L, lineSum e l=t l+(if axis=l then 4 else 0) at meet
    have ebin (p : P) : e p=0 ∨ e p=1 := by dsimp [e]; split <;> omega
    have deg (p : P) (hp : e p=1) : pencilTotal t p=12 := by
      have hi : pencilQuarter t p=3 := by by_contra hn; simp [e,hn] at hp
      have d := div p
      unfold pencilQuarter at hi
      omega
    have dis (p : P) (hp : e p=1) : s p=0 := by
      have a := deg p hp
      have b := pen p
      rcases binary p with z|z
      · exact z
      · have c := on p z
        omega
    obtain ⟨p,ep⟩ := large
    have eone : e p=1 := by simp [e,pencilQuarter,ep]
    have vn := pen p
    rw [ep,dis p eone] at vn
    have v0 : v axis=0 := by
      have le := value_le_lsum (P:=Dual L) (L:=Dual P) v vnn (ea p eone)
      change v axis ≤ pencilTotal v p at le
      have nn := vnn axis
      omega
    have t0 : t axis=0 := by
      have lim := lsum_le_total e (fun q => by rcases ebin q with z|z <;> omega) axis
      rw [meet,if_pos rfl,es] at lim
      rcases bt axis with z|z <;> omega
    refine ⟨axis,e,ebin,fun q hq => ⟨ea q hq,dis q hq⟩,es,?_,?_⟩
    · rw [Finset.sum_add_distrib,size,es]
      norm_num
    · intro l
      rw [lsum_add,meet]
      by_cases eq : axis=l
      · subst l
        rw [if_pos rfl,t0,count,t0,v0]
        omega
      · rw [if_neg eq]
        rcases types l with z|z|z <;> simp [t,z]
  · left
    let x (p : P) : ℤ := 1-pencilQuarter t p
    have band (p : P) : 0 ≤ pencilQuarter t p ∧ pencilQuarter t p ≤ 2 := by
      have a := rng p
      have d := div p
      have no : pencilTotal t p ≠ 12 := fun eq => large ⟨p,eq⟩
      unfold pencilQuarter at a ⊢
      omega
    have xsq (p : P) : (x p)^2 = 1-2*pencilQuarter t p+(pencilQuarter t p)^2 := by
      dsimp [x]; ring
    refine ⟨x,fun p => ?_,?_,?_,fun l => ?_⟩
    · have r := band p
      dsimp only [x]
      omega
    · simp only [x,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,m1]
      norm_num
    · simp only [xsq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
        Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,m1,m2]
      norm_num
    · simp only [x,lsum_sub,lsum_one h,inc]
      omega

#print axioms triSecantAlternative
end SignedTwelve
