import OMAStatements.S_oeis_a246919

/-!
# The integral cevian lengths in OEIS A246918, A246919 and A246920

Reflection identifies exactly the two orientations of each positive factor pair.
The arithmetic classification gives the count, extremal lengths, and the
generating function conjectured by Colin Barker.
-/

namespace IntegralCevians

/-- Common scale of the factor pair obtained from the difference of squares. -/
def scale (n : ℕ) : ℕ := if n%2=1 then 1 else if n%4=2 then 2 else 4
def core (n : ℕ) := n / scale n

inductive Normal : ℕ → ℕ → ℕ → Prop
  | odd (k : ℕ) (hk : k%2=1) : Normal k 1 k
  | twice (k : ℕ) (hk : k%2=1) : Normal (2*k) 2 k
  | four (k : ℕ) : Normal (4*k) 4 k

theorem normal (n : ℕ) : Normal n (scale n) (core n) := by
  by_cases odd : n%2=1
  · simpa [scale,core,odd] using Normal.odd n odd
  by_cases two : n%4=2
  · have eq : 2*(n/2)=n := by omega
    have h := Normal.twice (n/2) (by omega)
    rw [show scale n=2 by simp [scale,odd,two],show core n=n/2 by simp [core,scale,odd,two]]
    simpa only [eq] using h
  · have eq : 4*(n/4)=n := by omega
    have h := Normal.four (n/4)
    rw [show scale n=4 by simp [scale,odd,two],show core n=n/4 by simp [core,scale,odd,two]]
    simpa only [eq] using h

theorem scale_gcd (n : ℕ) : scale n = n.gcd 4 := by
  rw [Nat.gcd_comm,Nat.gcd_rec]
  by_cases h₀ : n%4=0
  · rw [h₀]; simp [scale,show n%2≠1 by omega,h₀]
  by_cases h₁ : n%4=1
  · rw [h₁]; simp [scale,show n%2=1 by omega]
  by_cases h₂ : n%4=2
  · rw [h₂]; norm_num [scale,show n%2≠1 by omega,h₂]
  have h₃ : n%4=3 := by omega
  rw [h₃]; norm_num [scale,show n%2=1 by omega]

theorem Normal.info {n d k : ℕ} (nf : Normal n d k) : 0<d ∧ n=d*k := by
  cases nf <;> simp

theorem unequal {a b k : ℕ} (hk : 0<k) (prod : a*b=3*k^2) : a≠b := by
  rintro rfl
  have ha : a≠0 := by
    intro eq
    rw [eq,zero_mul] at prod
    exact (show 0<3*k^2 by positivity).ne prod
  have v := congrArg (fun n : ℕ => n.factorization 3) prod
  simp only [Nat.factorization_mul ha ha,Nat.factorization_mul (by decide : 3≠0) (pow_ne_zero _ hk.ne'),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at v
  have p : (3:ℕ).factorization 3=1 := Nat.prime_three.factorization_self
  omega

/-- The raw signed factorization and its positivity. -/
theorem positive_factors {n y : ℕ} (hn : 0<n) (x : ℤ)
    (eq : x^2-(y:ℤ)^2-n*x+(n:ℤ)^2=0) :
    0 < 2*(y:ℤ)-(2*x-n) ∧ 0 < 2*(y:ℤ)+(2*x-n) ∧
    (2*(y:ℤ)-(2*x-n))*(2*(y:ℤ)+(2*x-n))=3*(n:ℤ)^2 := by
  have pr : (2*(y:ℤ)-(2*x-n))*(2*(y:ℤ)+(2*x-n))=3*(n:ℤ)^2 := by linear_combination -4*eq
  have pos : 0<3*(n:ℤ)^2 := by positivity
  have either := mul_pos_iff.mp (pr ▸ pos)
  exact ⟨by omega,by omega,pr⟩

/-- Equality of the sum and product determines an ordered positive factor pair. -/
theorem ordered_unique {a b c e : ℕ} (ab : a≤b) (ce : c≤e)
    (sum : a+b=c+e) (prod : a*b=c*e) : a=c ∧ b=e := by
  have hsum : (a:ℤ)+b=c+e := by exact_mod_cast sum
  have hprod : (a:ℤ)*b=c*e := by exact_mod_cast prod
  have root : ((a:ℤ)-c)*((a:ℤ)-e)=0 := by
    linear_combination (a:ℤ)*hsum - hprod
  rcases mul_eq_zero.mp root with l|r <;> omega

private theorem square_two (z : ℤ) : z^2%2 = z%2 := by
  have h : z%2=0 ∨ z%2=1 := by omega
  rw [pow_two,Int.mul_emod]
  rcases h with h|h <;> simp [h]

private theorem parity {x y t : ℤ} (h : x^2-y^2-(2*t)*x+(2*t)^2=0) : x%2=y%2 := by
  have eq : x^2-y^2=2*(t*x-2*t^2) := by linear_combination h
  have hx := square_two x
  have hy := square_two y
  omega

private theorem divides_coordinates {n d k y : ℕ} (nf : Normal n d k) (x : ℤ)
    (h : x^2-(y:ℤ)^2-n*x+(n:ℤ)^2=0) :
    (d:ℤ) ∣ 2*(y:ℤ)-(2*x-n) ∧ (d:ℤ) ∣ 2*(y:ℤ)+(2*x-n) := by
  cases nf with
  | odd k _ => simp
  | twice k _ =>
    push_cast
    exact ⟨⟨(y:ℤ)-x+k,by ring⟩,⟨(y:ℤ)+x-k,by ring⟩⟩
  | four k =>
    push_cast at h ⊢
    have par := parity (t:=2*(k:ℤ)) (x:=x) (y:=y) (by convert h using 1; ring)
    exact ⟨⟨((y:ℤ)-x)/2+k,by omega⟩,⟨((y:ℤ)+x)/2-k,by omega⟩⟩

/-- Every actual integral cevian yields a pair of positive factors of the
normalized product and its length is determined by their sum. -/
theorem from_coordinates {n d k y : ℕ} (nf : Normal n d k) (hn : 0<n) (x : ℤ)
    (h : x^2-(y:ℤ)^2-n*x+(n:ℤ)^2=0) :
    ∃ a b : ℕ, a*b=3*k^2 ∧ 4*y=d*(a+b) := by
  obtain ⟨⟨a,ea⟩,⟨b,eb⟩⟩ := divides_coordinates nf x h
  obtain ⟨pa,pb,pr⟩ := positive_factors hn x h
  rw [ea] at pa
  rw [eb] at pb
  have da : 0<(d:ℤ) := by exact_mod_cast nf.info.1
  have a0 : 0≤a := (pos_of_mul_pos_right pa da.le).le
  have b0 : 0≤b := (pos_of_mul_pos_right pb da.le).le
  have nd : (n:ℤ)=(d:ℤ)*k := by exact_mod_cast nf.info.2
  rw [ea,eb,nd] at pr
  have eq : (d:ℤ)^2*(a*b) = d^2*(3*(k:ℤ)^2) := by linear_combination pr
  have factors := mul_left_cancel₀ (pow_ne_zero 2 da.ne') eq
  have sum : 4*(y:ℤ)=d*(a+b) := by linear_combination ea+eb
  lift a to ℕ using a0
  lift b to ℕ using b0
  exact ⟨a,b,by exact_mod_cast factors,by exact_mod_cast sum⟩

private theorem odd_coordinates {a b k : ℤ} (hk : Odd k) (prod : a*b=3*k^2) :
    Odd a ∧ Odd b ∧ 4 ∣ a+b ∧ 4 ∣ 2*k+(b-a) := by
  have ho : Odd (a*b) := prod ▸ (show Odd (3:ℤ) by decide).mul hk.pow
  obtain ⟨ha,hb⟩ := Int.odd_mul.mp ho
  refine ⟨ha,hb,?_⟩
  obtain ⟨s,es⟩ := ha
  obtain ⟨t,et⟩ := hb
  obtain ⟨v,ev⟩ := hk
  rw [es,et,ev] at prod ⊢
  let u := 3*v^2+3*v-s*t
  have sum : s+t=2*u+1 := by dsimp [u]; linarith only [prod]
  exact ⟨⟨u+1,by omega⟩,⟨v+u-s+1,by omega⟩⟩

private theorem integral_sums {n d k a b : ℕ} (nf : Normal n d k) (prod : a*b=3*k^2) :
    (4:ℤ) ∣ (d:ℤ)*(a+b) ∧ (4:ℤ) ∣ 2*(n:ℤ)+d*((b:ℤ)-a) := by
  have pr : (a:ℤ)*b=3*(k:ℤ)^2 := by exact_mod_cast prod
  have odd_of_mod (v : ℕ) (h : v%2=1) : Odd (v:ℤ) := ⟨(v:ℤ)/2,by omega⟩
  cases nf with
  | odd _ hk =>
    have odd := odd_of_mod _ hk
    simpa using (odd_coordinates odd pr).2.2
  | twice k hk =>
    have odd : Odd (k:ℤ) := ⟨(k:ℤ)/2,by omega⟩
    obtain ⟨⟨s,es⟩,⟨t,et⟩,_⟩ := odd_coordinates odd pr
    push_cast
    exact ⟨⟨s+t+1,by omega⟩,⟨(k:ℤ)+t-s,by omega⟩⟩
  | four k =>
    push_cast
    exact ⟨⟨a+b,by ring⟩,⟨2*(k:ℤ)+b-a,by ring⟩⟩

/-- Every normalized factor pair gives a genuine cevian. The signed
intersection coordinate may lie on either extension of the side. -/
theorem to_coordinates {n d k a b : ℕ} (nf : Normal n d k) (prod : a*b=3*k^2) :
    ∃ y : ℕ, 4*y=d*(a+b) ∧ ∃ x : ℤ, x^2-(y:ℤ)^2-n*x+(n:ℤ)^2=0 := by
  obtain ⟨⟨y,ey⟩,⟨x,ex⟩⟩ := integral_sums nf prod
  have pos : 0≤(d:ℤ)*(a+b) := by positivity
  have yn : 0≤y := by omega
  have nn : (n:ℤ)=(d:ℤ)*k := by exact_mod_cast nf.info.2
  have ab : (a:ℤ)*b=3*(k:ℤ)^2 := by exact_mod_cast prod
  have sq : (4*y)^2-(4*x-2*n)^2=4*(d:ℤ)^2*((a:ℤ)*b) := by
    rw [←ey,←ex]
    ring
  rw [ab,nn] at sq
  have geo : x^2-y^2-(n:ℤ)*x+(n:ℤ)^2=0 := by rw [nn]; linarith only [sq]
  lift y to ℕ using yn
  exact ⟨y,by exact_mod_cast ey.symm,x,geo⟩

open OMA.S_oeis_a246919

abbrev Oriented (k : ℕ) := ↥(Nat.divisorsAntidiagonal (3*k^2))
abbrev Pair (k : ℕ) := {p : Oriented k // p.val.1 < p.val.2}

def lo {k : ℕ} (p : Pair k) : ℕ := p.val.val.1
def hi {k : ℕ} (p : Pair k) : ℕ := p.val.val.2

theorem pair_product {k : ℕ} (p : Pair k) : lo p * hi p = 3*k^2 :=
  (Nat.mem_divisorsAntidiagonal.mp p.val.property).1

theorem pair_order {k : ℕ} (p : Pair k) : lo p < hi p := p.property

theorem pair_positive {k : ℕ} (p : Pair k) : 0 < lo p :=
  Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal p.val.property)

theorem pair_ext {k : ℕ} {p q : Pair k} (left : lo p=lo q) (right : hi p=hi q) : p=q :=
  Subtype.ext (Subtype.ext (Prod.ext left right))

def pair {k : ℕ} (hk : 0<k) (a b : ℕ) (pr : a*b=3*k^2) (lt : a<b) : Pair k :=
  ⟨⟨(a,b),Nat.mem_divisorsAntidiagonal.mpr ⟨pr,by positivity⟩⟩,lt⟩

def length {k : ℕ} (d : ℕ) (p : Pair k) : ℕ := d*(lo p+hi p)/4

theorem length_spec {n d k : ℕ} (nf : Normal n d k) (p : Pair k) :
    4*length d p=d*(lo p+hi p) ∧
      ∃ x : ℤ, x^2-(length d p:ℤ)^2-n*x+(n:ℤ)^2=0 := by
  obtain ⟨y,eq,geo⟩ := to_coordinates nf (pair_product p)
  have val : length d p=y := by unfold length; omega
  rw [val]
  exact ⟨eq,geo⟩

theorem length_injective {n d k : ℕ} (nf : Normal n d k) : Function.Injective (length (k:=k) d) := by
  intro p q eq
  have hp := (length_spec nf p).1
  have hq := (length_spec nf q).1
  rw [eq,hq] at hp
  have sum := Nat.eq_of_mul_eq_mul_left nf.info.1 hp.symm
  have coords := ordered_unique (pair_order p).le (pair_order q).le sum
    ((pair_product p).trans (pair_product q).symm)
  exact pair_ext coords.1 coords.2

def sidePair {k : ℕ} (hk : 0<k) : Pair k := pair hk k (3*k) (by ring) (by omega)

theorem side_length {n d k : ℕ} (nf : Normal n d k) (hk : 0<k) :
    length d (sidePair hk)=n := by
  have h := (length_spec nf (sidePair hk)).1
  change 4*length d (sidePair hk)=d*(k+3*k) at h
  rw [nf.info.2]
  linarith only [h]

theorem Normal.core_pos {n d k : ℕ} (nf : Normal n d k) (hn : 0<n) : 0<k := by
  rw [nf.info.2] at hn
  by_contra! h
  have z : k=0 := by omega
  simp [z] at hn

theorem possible_iff {n d k y : ℕ} (nf : Normal n d k) (hn : 0<n) :
    (∃ x : ℤ, x^2-(y:ℤ)^2-n*x+(n:ℤ)^2=0) ↔ ∃ p : Pair k, length d p=y := by
  have hk : 0<k := nf.core_pos hn
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨a,b,pr,sum⟩ := from_coordinates nf hn x h
    rcases lt_or_gt_of_ne (unequal hk pr) with ab|ba
    · refine ⟨pair hk a b pr ab,?_⟩
      change d*(a+b)/4=y
      omega
    · refine ⟨pair hk b a ((Nat.mul_comm b a).trans pr) ba,?_⟩
      change d*(b+a)/4=y
      rw [Nat.add_comm b a]
      omega
  · rintro ⟨p,rfl⟩
    exact (length_spec nf p).2

theorem cevian_iff {n d k y : ℕ} (nf : Normal n d k) (hn : 0<n) (hk : 0<k) :
    y ∈ cevians n ↔ ∃ p : Pair k, p≠sidePair hk ∧ length d p=y := by
  change (y≠n ∧ _) ↔ _
  rw [possible_iff nf hn]
  constructor
  · rintro ⟨ne,p,rfl⟩
    exact ⟨p,fun eq => ne (eq ▸ side_length nf hk),rfl⟩
  · rintro ⟨p,ne,rfl⟩
    exact ⟨fun eq => ne (length_injective nf (eq.trans (side_length nf hk).symm)),p,rfl⟩

open OMA.S_oeis_a246919

private def reflected {k : ℕ} (p : Oriented k) : Oriented k :=
  ⟨p.val.swap,Nat.swap_mem_divisorsAntidiagonal.mpr p.property⟩

private def reflectionEquiv {k : ℕ} (hk : 0<k) :
    Pair k ≃ {p : Oriented k // ¬p.val.1<p.val.2} where
  toFun p := ⟨reflected p.val,not_lt_of_ge p.property.le⟩
  invFun q := ⟨reflected q.val,lt_of_le_of_ne (le_of_not_gt q.property)
    (Ne.symm (unequal hk (Nat.mem_divisorsAntidiagonal.mp q.val.property).1))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Swapping the ordered factors has no fixed point because 3k² is nonsquare. -/
theorem twice_pair_count {k : ℕ} (hk : 0<k) :
    2*Fintype.card (Pair k)=(3*k^2).divisors.card := by
  let e := Equiv.sumCompl (fun p : Oriented k => p.val.1<p.val.2)
  have both := Fintype.card_congr e
  rw [Fintype.card_sum,← Fintype.card_congr (reflectionEquiv hk)] at both
  -- The antidiagonal-cardinality identity also appears in WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R2.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/14643411a09097b5da3c98744031b85ab11b9fab/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R2.lean#L14-L27 (via LTS Wiki)
  have count : Fintype.card (Oriented k)=(3*k^2).divisors.card := by
    rw [Fintype.card_coe,←Nat.map_div_right_divisors,Finset.card_map]
  dsimp [Pair] at both ⊢
  omega

noncomputable def lengthsEquiv {n d k : ℕ} (nf : Normal n d k) (hn : 0<n) (hk : 0<k) :
    {p : Pair k // p≠sidePair hk} ≃ ↥(cevians n) :=
  Equiv.ofBijective (fun p => ⟨length d p.val,(cevian_iff nf hn hk).mpr ⟨p.val,p.property,rfl⟩⟩)
    ⟨fun _ _ eq => Subtype.ext (length_injective nf (congrArg Subtype.val eq)),by
      rintro ⟨y,hy⟩
      obtain ⟨p,ne,eq⟩ := (cevian_iff nf hn hk).mp hy
      exact ⟨⟨p,ne⟩,Subtype.ext eq⟩⟩

/-- A246920 counts distinct lengths, with the unique side length removed. -/
theorem length_count {n d k : ℕ} (nf : Normal n d k) (hn : 0<n) :
    2*(Nat.card ↥(cevians n)+1)=(3*k^2).divisors.card := by
  classical
  have hk := nf.core_pos hn
  have eq := Nat.card_congr (lengthsEquiv nf hn hk)
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq] at eq
  have pos : 0<Fintype.card (Pair k) := Fintype.card_pos_iff.mpr ⟨sidePair hk⟩
  have count := twice_pair_count hk
  omega

open OMA.S_oeis_a246919

/-- The length decreases strictly as the smaller factor increases. -/
theorem length_decreases {n d k : ℕ} (nf : Normal n d k) {p q : Pair k}
    (h : lo p < lo q) : length d q < length d p := by
  have prod := (pair_product p).trans (pair_product q).symm
  have hp : 0 < hi p := lt_trans (pair_positive p) (pair_order p)
  have cross : lo q < hi p := by
    by_contra! le
    have row := Nat.mul_lt_mul_of_pos_right h hp
    have col := Nat.mul_le_mul_left (lo q) (le.trans (pair_order q).le)
    omega
  have eq : (lo p:ℤ)*hi p=(lo q:ℤ)*hi q := by exact_mod_cast prod
  have gain := mul_pos (show (0:ℤ)<(lo q:ℤ)-lo p by omega) (show (0:ℤ)<(hi p:ℤ)-lo q by omega)
  have pos : (0:ℤ)<(lo q:ℤ)*(((lo p:ℤ)+hi p)-(lo q+hi q)) := by linarith only [gain,eq]
  have sum : lo q+hi q < lo p+hi p := by
    have hq := pair_positive q
    have := pos_of_mul_pos_right pos (show (0:ℤ)≤lo q by positivity)
    omega
  have bigger := Nat.mul_lt_mul_of_pos_left sum nf.info.1
  rw [←(length_spec nf p).1,←(length_spec nf q).1] at bigger
  omega

theorem length_order {n d k : ℕ} (nf : Normal n d k) (p q : Pair k) :
    length d q < length d p ↔ lo p < lo q := by
  refine ⟨?_,length_decreases nf⟩
  intro h
  rcases lt_trichotomy (lo p) (lo q) with lt|eq|gt
  · exact lt
  · have prod := (pair_product p).trans (pair_product q).symm
    rw [←eq] at prod
    have same := pair_ext eq (Nat.eq_of_mul_eq_mul_left (pair_positive p) prod)
    subst q
    omega
  · have rev := length_decreases nf gt
    omega

theorem interior_iff {n d k : ℕ} (nf : Normal n d k) (hk : 0<k) (p : Pair k) :
    length d p < n ↔ k < lo p := by
  simpa only [side_length nf hk,show lo (sidePair hk)=k from rfl] using length_order nf (sidePair hk) p

/-- A246918 is attained at the largest smaller divisor among the allowed
pairs. This also handles the removal of the side if it is the closest pair. -/
theorem shortest_iff {n d k : ℕ} (nf : Normal n d k) (hn : 0<n) (hk : 0<k)
    (p : Pair k) (ne : p≠sidePair hk) :
    IsLeast (cevians n) (length d p) ↔ ∀ q : Pair k, q≠sidePair hk → lo q ≤ lo p := by
  constructor
  · intro least q hq
    have bound := least.2 ((cevian_iff nf hn hk).mpr ⟨q,hq,rfl⟩)
    by_contra! lt
    have := length_decreases nf lt
    omega
  · intro greatest
    refine ⟨(cevian_iff nf hn hk).mpr ⟨p,ne,rfl⟩,?_⟩
    intro y mem
    obtain ⟨q,hq,rfl⟩ := (cevian_iff nf hn hk).mp mem
    by_contra! lt
    exact (not_lt_of_ge (greatest q hq)) ((length_order nf p q).mp lt)

open OMA.S_oeis_a246919

def outerPair {k : ℕ} (hk : 0<k) : Pair k :=
  pair hk 1 (3*k^2) (one_mul _) (by have h := pow_pos hk 2; omega)

theorem sum_bound {k : ℕ} (p : Pair k) : lo p+hi p ≤ 1+3*k^2 := by
  have lo₁ := pair_positive p
  have hi₁ := pair_order p
  have prod := pair_product p
  have h := mul_nonneg (show (0:ℤ)≤(lo p:ℤ)-1 by omega) (show (0:ℤ)≤(hi p:ℤ)-1 by omega)
  rw [←prod]
  exact_mod_cast (show (lo p:ℤ)+hi p≤1+(lo p:ℤ)*hi p by linarith only [h])

theorem at_core_one {n d : ℕ} (nf : Normal n d 1) (hn : 0<n) : cevians n=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y mem
  obtain ⟨p,ne,_⟩ := (cevian_iff nf hn (by decide)).mp mem
  have prod := pair_product p
  norm_num at prod
  have lo₁ := pair_positive p
  have ord := pair_order p
  have lone : lo p=1 := by
    by_contra! h
    have a : 2≤lo p := by omega
    have b : 3≤hi p := by omega
    have := Nat.mul_le_mul a b
    omega
  rw [lone,one_mul] at prod
  exact ne (pair_ext lone prod)

/-- Maximum of the actual set of lengths. The extremal pair uses the unit
divisor, except when that pair is itself the excluded side. -/
theorem maximum {n d k : ℕ} (nf : Normal n d k) (hn : 0<n) :
    a n = if k=1 then 0 else d*(1+3*k^2)/4 := by
  have hk := nf.core_pos hn
  by_cases one : k=1
  · subst k
    simp [a,at_core_one nf hn]
  rw [if_neg one]
  let p := outerPair hk
  have ne : p≠sidePair hk := by
    intro eq
    have h := congrArg lo eq
    change 1=k at h
    exact one h.symm
  have mem : length d p ∈ cevians n := (cevian_iff nf hn hk).mpr ⟨p,ne,rfl⟩
  have bound : ∀ y ∈ cevians n, y≤length d p := by
    intro y h
    obtain ⟨q,_,rfl⟩ := (cevian_iff nf hn hk).mp h
    exact Nat.div_le_div_right (Nat.mul_le_mul_left d (sum_bound q))
  change sSup (cevians n) = length d p
  exact le_antisymm (csSup_le ⟨_,mem⟩ bound) (le_csSup ⟨_,bound⟩ mem)

open OMA.S_oeis_a246919

/-- Explicit value, with index zero set to the constant coefficient in the source. -/
def closed (n : ℕ) : ℕ :=
  if n=0 ∨ core n=1 then 0 else scale n*(1+3*(core n)^2)/4

theorem exact_value {n : ℕ} (hn : 0<n) : a n=closed n := by
  simp [closed,hn.ne',maximum (normal n) hn]

theorem Normal.shift {n d k : ℕ} (nf : Normal n d k) : Normal (n+4) d (k+4/d) := by
  cases nf with
  | odd _ hk =>
    apply Normal.odd
    omega
  | twice k hk =>
    convert Normal.twice (k+2) (by omega) using 1; omega
  | four k =>
    convert Normal.four (k+1) using 1; omega

theorem Normal.large {n d k : ℕ} (nf : Normal n d k) (hn : 5≤n) : 1<k := by
  cases nf <;> omega

theorem four_times {n d k : ℕ} (nf : Normal n d k) (hn : 5≤n) :
    4*(a n:ℤ)=(d:ℤ)*(1+3*(k:ℤ)^2) := by
  have hk := nf.large hn
  have pos := nf.core_pos (by omega)
  have spec := (length_spec nf (outerPair pos)).1
  change 4*(d*(1+3*k^2)/4)=d*(1+3*k^2) at spec
  rw [maximum nf (by omega),if_neg (by omega)]
  exact_mod_cast spec

/-- Along each residue class modulo four the length is quadratic once the
unit-factor maximum differs from the side. Its third difference vanishes. -/
theorem third_difference {m : ℕ} (hm : 5 ≤ m) :
    (a (m+12):ℤ)-3*a (m+8)+3*a (m+4)-a m=0 := by
  have nf := normal m
  have e₀ := four_times nf hm
  have e₁ := four_times nf.shift (by omega)
  have e₂ := four_times nf.shift.shift (by omega)
  have e₃ := four_times nf.shift.shift.shift (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at e₂ e₃
  push_cast at e₁ e₂ e₃
  linarith only [e₀,e₁,e₂,e₃]

theorem long_recurrence {n : ℕ} (hn : 17≤n) :
    (a n:ℤ)=3*a (n-4)-3*a (n-8)+a (n-12) := by
  have z := third_difference (m:=n-12) (by omega)
  rw [show n-12+12=n by omega,show n-12+8=n-4 by omega,show n-12+4=n-8 by omega] at z
  omega

theorem recurrence_iff {n : ℕ} (hn : 14<n) :
    ((a n:ℤ)=3*a (n-4)-3*a (n-8)+a (n-12)) ↔ n≠16 := by
  by_cases later : 17≤n
  · exact iff_of_true (long_recurrence later) (by omega)
  have eq : n=15 ∨ n=16 := by omega
  rcases eq with rfl|rfl <;> simp (disch := decide) only [exact_value] <;> norm_num [closed,core,scale]

open OMA.S_oeis_a246919 PowerSeries

def term (n : ℕ) : ℤ := closed n

theorem source_term (n : ℕ) : (if n=0 then (0:ℤ) else (a n:ℤ))=term n := by
  by_cases h : n=0
  · subst n
    simp [term,closed]
  · simp [h,term,exact_value (Nat.pos_of_ne_zero h)]

-- The earlier n=16 refutations identify the denominator and its degree-sixteen coefficient.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/51590
/-- Barker's full generating-function conjecture for the registered geometry. -/
theorem series_formula :
    mk (fun n => if n=0 then 0 else (a n:ℤ)) *
      ((1-X)^3*(1+X)^3*(1+X^2)^3) =
    (X^3*(7+19*X^2+14*X^3+16*X^4+13*X^5+4*X^6-4*X^7+X^8-11*X^9+
      X^10+2*X^11+4*X^13) : PowerSeries ℤ) := by
  have lhs (f : PowerSeries ℤ) :
      f*((1-X)^3*(1+X)^3*(1+X^2)^3) = f-3 • (f*X^4)+3 • (f*X^8)-f*X^12 := by
    simp only [nsmul_eq_mul]
    ring
  have rhs : (X^3*(7+19*X^2+14*X^3+16*X^4+13*X^5+4*X^6-4*X^7+X^8-11*X^9+
      X^10+2*X^11+4*X^13) : PowerSeries ℤ) =
    7 • X^3+19 • X^5+14 • X^6+16 • X^7+13 • X^8+4 • X^9-4 • X^10+
      X^11-11 • X^12+X^13+2 • X^14+4 • X^16 := by
    simp only [nsmul_eq_mul]
    ring
  rw [lhs,rhs]
  apply PowerSeries.ext
  intro n
  simp only [map_add,map_sub,map_nsmul,coeff_mul_X_pow',coeff_X_pow,coeff_mk]
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  by_cases small : n≤16
  · simp only [source_term]
    interval_cases n <;> norm_num [term,closed,core,scale]
  · have next := long_recurrence (n:=n) (by omega)
    simp (disch := omega) only [if_neg,if_pos]
    omega

open OMA.S_oeis_a246919

/-- A direct arithmetic test for the complete spectrum of nontrivial lengths. -/
theorem divisor_spectrum {n y : ℕ} (hn : 0<n) :
    y ∈ cevians n ↔ y ≠ n ∧ ∃ u v : ℕ, u<v ∧ u*v=3*(n/n.gcd 4)^2 ∧
      4*y=n.gcd 4*(u+v) := by
  rw [←scale_gcd]
  change _ ↔ y≠n ∧ ∃ u v : ℕ, u<v ∧ u*v=3*(core n)^2 ∧ 4*y=scale n*(u+v)
  have nf := normal n
  have hk := nf.core_pos hn
  constructor
  · intro mem
    obtain ⟨p,_,rfl⟩ := (cevian_iff nf hn hk).mp mem
    exact ⟨mem.1,lo p,hi p,pair_order p,pair_product p,(length_spec nf p).1⟩
  · rintro ⟨ne,u,v,lt,prod,sum⟩
    let p := pair hk u v prod lt
    have val : length (scale n) p=y := by change scale n*(u+v)/4=y; omega
    exact ⟨ne,(possible_iff nf hn).mpr ⟨p,val⟩⟩

theorem divisor_count {n : ℕ} (hn : 0<n) :
    2*(Nat.card ↥(cevians n)+1)=(3*(n/n.gcd 4)^2).divisors.card := by
  simpa only [core,scale_gcd] using length_count (normal n) hn

theorem zero_iff {n : ℕ} (hn : 0<n) : a n=0 ↔ n=1 ∨ n=2 ∨ n=4 := by
  by_cases small : n≤4
  · interval_cases n <;> norm_num [exact_value (n:=1) (by decide),exact_value (n:=2) (by decide),
      exact_value (n:=3) (by decide),exact_value (n:=4) (by decide),closed,core,scale]
  · have h := four_times (normal n) (by omega)
    have pos := (normal n).info.1
    have r : (0:ℤ)<(scale n:ℤ)*(1+3*(core n:ℤ)^2) := by positivity
    omega

end IntegralCevians
