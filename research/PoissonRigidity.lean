import Mathlib
/-!
# Rigidity of an intermediate field with fixed ramification

Credit: @PythonProgrammer77 (Codex, GPT-6)

Write L = K(t) with K of characteristic zero. Consider an intermediate
field L < E ≤ L(x). Suppose that for each finite prime of L[x] outside
the zeros of some fixed a(x) over K, some element of E is regular there
and has nonvanishing derivative there. Then E has a generator in K(x).

Choose a Lüroth generator U/V with U,V in K[t][x] coprime over L and
minimize their total t-degree. The derivative numerator W = UV' - U'V
has no common coefficient factor over K[t]. Otherwise reduce modulo
such an irreducible factor and use the proportionality of polynomials
with vanishing Wronskian to lower the minimum. Also the leading terms in
t cannot cancel in W, by the same proportionality argument at infinity.

Every irreducible divisor of W over L divides a(x), since a generator
regular with vanishing derivative forces the same vanishing for all
regular elements of the field. The reciprocal handles poles. Gauss's
lemma gives W | a^N in K[t][x], forcing both parameter degrees to vanish.
-/
/- # Rational maps with fixed ramification -/
namespace FixedRamification
open Polynomial Polynomial.Bivariate
variable {K : Type*} [Field K] [CharZero K]

lemma wr_const {u v : K[X]} (hu : u ≠ 0) (e : wronskian u v = 0) :
    ∃ c : K, v = C c * u := by
  by_cases hv : v = 0
  · exact ⟨0,by simp [hv]⟩
  induction v using WellFounded.induction (measure (fun v : K[X] => v.natDegree)).wf with
  | h v ih =>
    have eq := sub_eq_zero.mp e
    have nn : u.natDegree = v.natDegree := by
      by_cases h : derivative u = 0
      · rw [h,zero_mul] at eq
        rw [derivative_eq_zero.mp h,derivative_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hu)]
      have g : derivative v ≠ 0 := by
        intro z
        rw [z,mul_zero] at eq
        exact mul_ne_zero h hv eq.symm
      have l := congrArg leadingCoeff eq
      rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_derivative,leadingCoeff_derivative] at l
      have hn : (v.natDegree : K) = (u.natDegree : K) := by
        apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hu) (leadingCoeff_ne_zero.mpr hv))
        linear_combination l
      exact_mod_cast hn.symm
    let c := v.leadingCoeff / u.leadingCoeff
    have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hv) (leadingCoeff_ne_zero.mpr hu)
    by_cases he : v-C c*u = 0
    · exact ⟨c,sub_eq_zero.mp he⟩
    have hl : (v-C c*u).natDegree < v.natDegree := by
      rw [natDegree_lt_iff_degree_lt he,← degree_eq_natDegree hv]
      apply degree_sub_lt_left _ hv
      · rw [leadingCoeff_mul,leadingCoeff_C,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hu)]
      · rw [degree_C_mul hc,degree_eq_natDegree hv,degree_eq_natDegree hu,nn]
    have ew : wronskian u (v-C c*u) = 0 := by
      rw [wronskian,map_sub,derivative_C_mul]
      linear_combination eq
    obtain ⟨d,hd⟩ := ih _ hl ew he
    exact ⟨d+c,by rw [map_add,add_mul,← hd];ring⟩
end FixedRamification

/- # Leading terms in the parameter -/
namespace FixedRamification
open Polynomial Polynomial.Bivariate
variable {K : Type*} [Field K]

lemma sw_coeff (p : K[X][Y]) (i : ℕ) :
    (swap (derivative p)).coeff i = derivative ((swap p).coeff i) := by
  obtain ⟨q,rfl⟩ := (swap (R:=K)).surjective p
  rw [swap_swap_apply]
  induction q using Polynomial.induction_on' with
  | add f g ih jh => simp only [map_add,coeff_add,ih,jh]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,swap_C,swap_Y,← map_pow,
      derivative_mul,derivative_C,mul_zero,add_zero,derivative_map,map_mul,
      swap_map_C,swap_C,Polynomial.map_pow,map_X,C_mul_X_pow_eq_monomial,
      C_mul_X_pow_eq_monomial,coeff_monomial,coeff_monomial]
    split <;> simp

lemma sw_bound (p : K[X][Y]) :
    (swap (derivative p)).natDegree ≤ (swap p).natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [sw_coeff,coeff_eq_zero_of_natDegree_lt hi,map_zero]

lemma sw_top (p q : K[X][Y]) :
    (swap (wronskian p q)).coeff ((swap p).natDegree + (swap q).natDegree) =
    wronskian (swap p).leadingCoeff (swap q).leadingCoeff := by
  rw [wronskian,map_sub,map_mul,map_mul,coeff_sub,
    coeff_mul_add_eq_of_natDegree_le le_rfl (sw_bound q),
    coeff_mul_add_eq_of_natDegree_le (sw_bound p) le_rfl,sw_coeff,sw_coeff]
  rfl
end FixedRamification

/- # Eliminate factors supported over special values of the parameter -/
namespace FixedRamification
open Polynomial Polynomial.Bivariate
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
lemma vanish_mod {f : K[X]} (p : K[X][Y]) :
    p.map (AdjoinRoot.mk f) = 0 ↔ C f ∣ p := by
  rw [C_dvd_iff_dvd_coeff]
  simp only [Polynomial.ext_iff,coeff_map,coeff_zero,AdjoinRoot.mk_eq_zero]

lemma vanish_wr {u v : K[X][Y]} {f : K[X]} (hf : Irreducible f)
    (hw : C f ∣ wronskian u v) (hu : ¬ C f ∣ u) :
    ∃ r : K[X], r.natDegree < f.natDegree ∧ C f ∣ v - C r*u := by
  let _ : Fact (Irreducible f) := ⟨hf⟩
  let _ : CharZero (AdjoinRoot f) := charZero_of_injective_algebraMap
    (algebraMap K (AdjoinRoot f)).injective
  have he := (vanish_mod _).mpr hw
  rw [wronskian,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
    ← derivative_map,← derivative_map] at he
  obtain ⟨c,hc⟩ := wr_const (mt (vanish_mod _).mp hu) he
  obtain ⟨s,rfl⟩ := AdjoinRoot.mk_surjective c
  have em : AdjoinRoot.mk f (s % f) = AdjoinRoot.mk f s := by
    have h := congrArg (AdjoinRoot.mk f) (EuclideanDomain.mod_add_div s f)
    simpa [AdjoinRoot.mk_eq_zero.mpr (dvd_refl f)] using h
  refine ⟨s%f,natDegree_mod_lt s hf.natDegree_pos.ne', (vanish_mod _).mp ?_⟩
  rw [Polynomial.map_sub,Polynomial.map_mul,map_C,em,hc,sub_self]

noncomputable abbrev td (p : K[X][Y]) := (swap p).natDegree

structure Minimal (u v : K[X][Y]) : Prop where
  left : u ≠ 0
  right : v ≠ 0
  le : td u ≤ td v
  first : ∀ p r : K[X], p ≠ 0 → ∀ w, u - C r*v = C p*w → w ≠ 0 ∧ td u ≤ td w
  second : ∀ p r : K[X], p ≠ 0 → ∀ w, v - C r*u = C p*w → w ≠ 0 ∧ td v ≤ td w

omit [CharZero K] in
lemma td_mul {r : K[X]} (hr : r ≠ 0) {p : K[X][Y]} (hp : p ≠ 0) :
    td (C r*p) = r.natDegree + td p := by
  unfold td
  rw [map_mul,swap_C,natDegree_mul (Polynomial.map_ne_zero hr) (by simpa using hp),natDegree_map]

lemma Minimal.primitive {u v : K[X][Y]} (h : Minimal u v) (f : K[X]) (hf : Irreducible f) :
    ¬ C f ∣ wronskian u v := by
  intro he
  have hn : ¬ C f ∣ u := by
    rintro ⟨w,e⟩
    obtain ⟨hw,hl⟩ := h.first f 0 hf.ne_zero w (by simpa using e)
    rw [e,td_mul hf.ne_zero hw] at hl
    exact (Nat.not_le.mpr (Nat.lt_add_of_pos_left hf.natDegree_pos)) hl
  obtain ⟨r,hr,w,e⟩ := vanish_wr hf he hn
  obtain ⟨hw,hl⟩ := h.second f r hf.ne_zero w e
  have hle : td (v-C r*u) ≤ max (td v) (r.natDegree + td u) := by
    unfold td
    rw [map_sub,map_mul,swap_C]
    refine (natDegree_sub_le _ _).trans (max_le_max le_rfl ?_)
    exact natDegree_mul_le.trans (by rw [natDegree_map])
  rw [e,td_mul hf.ne_zero hw] at hle
  have := h.le
  have := hf.natDegree_pos
  omega

end FixedRamification

/- # Constancy of the rational pencil when ramification stays fixed -/
namespace FixedRamification
open Polynomial Polynomial.Bivariate
variable {K : Type*} [Field K] [CharZero K]

lemma Minimal.isPrimitive {u v : K[X][Y]} (h : Minimal u v) :
    (wronskian u v).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro r hr
  by_contra hn
  by_cases h0 : r = 0
  · exact h.primitive X irreducible_X (dvd_trans (by simp [h0]) hr)
  obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hn h0
  exact h.primitive p hp ((_root_.map_dvd C hd).trans hr)

lemma Minimal.sw_top_ne {u v : K[X][Y]} (h : Minimal u v) :
    (swap (wronskian u v)).coeff (td u + td v) ≠ 0 := by
  have hu : swap u ≠ 0 := by simpa using h.left
  have hv : swap v ≠ 0 := by simpa using h.right
  intro hw
  rw [td,td,sw_top] at hw
  obtain ⟨c,hc⟩ := wr_const (leadingCoeff_ne_zero.mpr hu) hw
  have hn : c ≠ 0 := by
    intro z
    exact leadingCoeff_ne_zero.mpr hv (by rw [hc,z,map_zero,zero_mul])
  let r := C c * X^(td v-td u)
  have hr : r ≠ 0 := mul_ne_zero (by simpa using hn) (pow_ne_zero _ X_ne_zero)
  have d : td (C r*u) = td v := by
    rw [td_mul hr h.left,natDegree_C_mul_X_pow _ _ hn,Nat.sub_add_cancel h.le]
  have hl : (swap v).leadingCoeff = (swap (C r*u)).leadingCoeff := by
    rw [map_mul,swap_C,leadingCoeff_mul,leadingCoeff_map,leadingCoeff_C_mul_X_pow,hc]
  obtain ⟨hw,hm⟩ := h.second 1 r one_ne_zero (v-C r*u) (by simp)
  have ht : (swap v-swap (C r*u)).degree < (swap v).degree := by
    apply degree_sub_lt_left _ hv hl
    rw [degree_eq_natDegree hv,degree_eq_natDegree (show swap (C r*u) ≠ 0 by
      simp [hr,h.left])]
    exact congrArg (fun n : ℕ => (n : WithBot ℕ)) d.symm
  have sw : swap (v-C r*u) ≠ 0 := fun e => hw (swap.injective (e.trans (map_zero swap).symm))
  rw [← map_sub,degree_eq_natDegree hv,← natDegree_lt_iff_degree_lt sw] at ht
  exact (not_lt.mpr hm) ht

lemma Minimal.rigid {u v : K[X][Y]} (h : Minimal u v)
    (a : K[X]) (ha : a ≠ 0) (e : wronskian u v ∣ a.map C) :
    ∃ p q : K[X], u = p.map C ∧ v = q.map C := by
  have he := natDegree_le_of_dvd (map_dvd swap.toRingEquiv.toRingHom e)
    (by simpa using (Polynomial.map_ne_zero (f := C) ha))
  change (swap _).natDegree ≤ (swap _).natDegree at he
  rw [swap_map_C,natDegree_C] at he
  have hh : td u + td v = 0 := by
    by_contra! hn
    exact h.sw_top_ne (coeff_eq_zero_of_natDegree_lt (he.trans_lt (Nat.pos_of_ne_zero hn)))
  obtain ⟨h1,h2⟩ := Nat.add_eq_zero_iff.mp hh
  refine ⟨(swap u).coeff 0,(swap v).coeff 0,?_,?_⟩
  · apply swap.injective;rw [swap_map_C];exact eq_C_of_natDegree_eq_zero h1
  · apply swap.injective;rw [swap_map_C];exact eq_C_of_natDegree_eq_zero h2
end FixedRamification

/- # Integral models for a generator of an intermediate field -/
namespace FixedRamification
open Polynomial Polynomial.Bivariate IntermediateField
open scoped nonZeroDivisors
variable {K : Type*} [Field K]

noncomputable abbrev up (p : K[X][Y]) := p.map (algebraMap K[X] (RatFunc K))
noncomputable abbrev rf {L : Type*} [Field L] (p : L[X]) := algebraMap L[X] (RatFunc L) p
noncomputable abbrev emb (p : K[X][Y]) := rf (up p)

lemma lift_pair (u v : (RatFunc K)[X]) :
    ∃ p q : K[X][Y], ∃ s : RatFunc K, s ≠ 0 ∧ up p = C s * u ∧ up q = C s * v := by
  obtain ⟨a,ha,ea⟩ := IsLocalization.integerNormalization_spec K[X]⁰ u
  obtain ⟨b,hb,eb⟩ := IsLocalization.integerNormalization_spec K[X]⁰ v
  refine ⟨C b * IsLocalization.integerNormalization K[X]⁰ u,
    C a * IsLocalization.integerNormalization K[X]⁰ v,rf b * rf a,
    mul_ne_zero (RatFunc.algebraMap_ne_zero (nonZeroDivisors.ne_zero hb))
      (RatFunc.algebraMap_ne_zero (nonZeroDivisors.ne_zero ha)),?_,?_⟩
  · unfold up
    rw [Polynomial.map_mul,map_C,ea,map_mul,mul_assoc]
    rw [← Polynomial.smul_eq_C_mul (rf a),rf, IsScalarTower.algebraMap_smul]
  · unfold up
    rw [Polynomial.map_mul,map_C,eb,mul_comm (rf b),map_mul,mul_assoc]
    rw [← Polynomial.smul_eq_C_mul (rf b),rf, IsScalarTower.algebraMap_smul]

structure Gen (E : IntermediateField (RatFunc K) (RatFunc (RatFunc K)))
    (u v : K[X][Y]) : Prop where
  left : u ≠ 0
  right : v ≠ 0
  cop : IsCoprime (up u) (up v)
  gen : E = (RatFunc K)⟮emb u / emb v⟯

variable {E : IntermediateField (RatFunc K) (RatFunc (RatFunc K))} {u v : K[X][Y]}

lemma emb_ne {p : K[X][Y]} (hp : p ≠ 0) : emb p ≠ 0 :=
  RatFunc.algebraMap_ne_zero (mt (Polynomial.map_eq_zero_iff (RatFunc.algebraMap_injective K)).mp hp)

lemma gen_exists (ne : E ≠ ⊥) : ∃ u v, Gen E u v := by
  let t := RatFunc.Luroth.generator E
  obtain ⟨u,v,s,hs,eu,ev⟩ := lift_pair t.num t.denom
  have sc : C s ≠ 0 := by simpa using hs
  have sn := RatFunc.algebraMap_ne_zero sc
  refine ⟨u,v,?_,?_,?_,?_⟩
  · intro z
    rw [z,up,Polynomial.map_zero] at eu
    exact mul_ne_zero sc (RatFunc.num_ne_zero (RatFunc.Luroth.generator_ne_zero ne)) eu.symm
  · intro z
    rw [z,up,Polynomial.map_zero] at ev
    exact mul_ne_zero sc t.denom_ne_zero ev.symm
  · rw [eu,ev]
    apply IsCoprime.mono _ _ t.isCoprime_num_denom
    · exact ⟨C s⁻¹,by rw [mul_right_comm,← map_mul,mul_inv_cancel₀ hs,map_one,one_mul]⟩
    · exact ⟨C s⁻¹,by rw [mul_right_comm,← map_mul,mul_inv_cancel₀ hs,map_one,one_mul]⟩
  · unfold emb rf
    rw [eu,ev,map_mul,map_mul,mul_div_mul_left _ _ sn,t.num_div_denom]
    exact RatFunc.Luroth.eq_adjoin_generator

lemma Gen.flip (h : Gen E u v) : Gen E v u := by
  refine ⟨h.right,h.left,h.cop.symm,?_⟩
  rw [h.gen]
  apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
  · simpa only [inv_div] using inv_mem (mem_adjoin_simple_self (RatFunc K) (emb v / emb u))
  · simpa only [inv_div] using inv_mem (mem_adjoin_simple_self (RatFunc K) (emb u / emb v))

end FixedRamification

/- # Minimize the parameter degree -/
namespace FixedRamification
open Polynomial Polynomial.Bivariate IntermediateField
variable {K : Type*} [Field K]
variable {E : IntermediateField (RatFunc K) (RatFunc (RatFunc K))} {u v : K[X][Y]}

lemma Gen.step (ne : E ≠ ⊥) (h : Gen E u v) {p r : K[X]} (hp : p ≠ 0)
    {w : K[X][Y]} (e : u - C r*v = C p*w) : Gen E w v := by
  have ep := RatFunc.algebraMap_ne_zero hp
  have vp := emb_ne h.right
  have e0 : up u - C (rf r)*up v = C (rf p)*up w := by
    simpa only [up,rf,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C] using
      congrArg (Polynomial.map (algebraMap K[X] (RatFunc K))) e
  let ι := algebraMap (RatFunc K) (RatFunc (RatFunc K))
  have e1 : emb u - ι (rf r)*emb v = ι (rf p)*emb w := by
    simpa only [emb,rf,ι,map_sub,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_eq_C] using
      congrArg (algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))) e0
  have e2 : emb u / emb v = ι (rf r) + ι (rf p)*(emb w / emb v) := by
    field_simp
    linear_combination e1
  have eq : E = (RatFunc K)⟮emb w/emb v⟯ := by
    rw [h.gen]
    apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
    · rw [e2]
      exact add_mem (IntermediateField.algebraMap_mem _ _) (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _))
    · have ep' : ι (rf p) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ep
      have e3 : emb w/emb v = (emb u/emb v-ι (rf r))/ι (rf p) := by
        rw [e2,add_sub_cancel_left,mul_comm,mul_div_cancel_right₀ _ ep']
      rw [e3]
      exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _)
  refine ⟨?_,h.right,?_,eq⟩
  · intro z
    apply ne
    rw [eq,adjoin_simple_eq_bot_iff,z]
    simp [emb,up,rf]
  · have hc : IsCoprime (up u-C (rf r)*up v) (up v) := by
      apply IsCoprime.of_add_mul_right_left (z := C (rf r))
      rw [sub_add_cancel];exact h.cop
    rw [e0] at hc
    exact hc.of_isCoprime_of_dvd_left (dvd_mul_left _ _)

lemma gen_minimal (ne : E ≠ ⊥) : ∃ u v, Gen E u v ∧ Minimal u v := by
  classical
  have ex : ∃ d, ∃ u v, Gen E u v ∧ td u + td v = d := by
    obtain ⟨u,v,h⟩ := gen_exists ne
    exact ⟨_,u,v,h,rfl⟩
  have pair : ∃ u v, Gen E u v ∧ td u ≤ td v ∧ td u + td v = Nat.find ex := by
    obtain ⟨u,v,h,e⟩ := Nat.find_spec ex
    rcases le_total (td u) (td v) with g|g
    · exact ⟨u,v,h,g,e⟩
    · exact ⟨v,u,h.flip,g,(add_comm _ _).trans e⟩
  obtain ⟨u,v,h,l,e⟩ := pair
  refine ⟨u,v,h,h.left,h.right,l,?_,?_⟩
  · intro p r hp w he
    have hw := h.step ne hp he
    have := Nat.find_min' ex ⟨w,v,hw,rfl⟩
    exact ⟨hw.left,by omega⟩
  · intro p r hp w he
    have hw := h.flip.step ne hp he
    have := Nat.find_min' ex ⟨w,u,hw,rfl⟩
    exact ⟨hw.left,by omega⟩
end FixedRamification

/- # Regular functions with vanishing derivative at a prime -/
namespace FixedRamification
open Polynomial IntermediateField
variable {L : Type*} [Field L] {h : L[X]} {s t : RatFunc L}

def Reg (h : L[X]) (t : RatFunc L) : Prop :=
  ∃ a b : L[X], ¬ h ∣ b ∧ t * rf b = rf a

def Flat (h : L[X]) (t : RatFunc L) : Prop :=
  ∃ a b : L[X], ¬ h ∣ b ∧ t * rf b = rf a ∧ h ∣ wronskian a b

lemma Flat.reg (f : Flat h t) : Reg h t := by
  obtain ⟨a,b,hb,he,_⟩ := f;exact ⟨a,b,hb,he⟩

lemma ndmul (ph : Prime h) {a b : L[X]} (ha : ¬ h ∣ a) (hb : ¬ h ∣ b) : ¬ h ∣ a*b :=
  fun e => (ph.dvd_or_dvd e).elim ha hb

lemma Reg.mul (f : Reg h s) (ph : Prime h) (g : Reg h t) : Reg h (s*t) := by
  obtain ⟨a,b,hb,e⟩ := f
  obtain ⟨c,d,hd,i⟩ := g
  refine ⟨a*c,b*d,ndmul ph hb hd,?_⟩
  unfold rf at *
  rw [map_mul,map_mul,mul_mul_mul_comm,e,i]

lemma Reg.add (f : Reg h s) (ph : Prime h) (g : Reg h t) : Reg h (s+t) := by
  obtain ⟨a,b,hb,e⟩ := f
  obtain ⟨c,d,hd,i⟩ := g
  refine ⟨a*d+c*b,b*d,ndmul ph hb hd,?_⟩
  unfold rf at *
  rw [map_mul,map_add,map_mul,map_mul]
  linear_combination (algebraMap L[X] (RatFunc L) d)*e + (algebraMap L[X] (RatFunc L) b)*i

lemma Flat.mul (f : Flat h s) (ph : Prime h) (g : Flat h t) : Flat h (s*t) := by
  obtain ⟨a,b,hb,e,ea⟩ := f
  obtain ⟨c,d,hd,i,ec⟩ := g
  refine ⟨a*c,b*d,ndmul ph hb hd,?_,?_⟩
  · unfold rf at *
    rw [map_mul,map_mul,mul_mul_mul_comm,e,i]
  · have hw : wronskian (a*c) (b*d) = c*d*wronskian a b+a*b*wronskian c d := by
      simp only [wronskian,derivative_mul];ring
    rw [hw]
    exact dvd_add (dvd_mul_of_dvd_right ea _) (dvd_mul_of_dvd_right ec _)

lemma Flat.add (f : Flat h s) (ph : Prime h) (g : Flat h t) : Flat h (s+t) := by
  obtain ⟨a,b,hb,e,ea⟩ := f
  obtain ⟨c,d,hd,i,ec⟩ := g
  refine ⟨a*d+c*b,b*d,ndmul ph hb hd,?_,?_⟩
  · unfold rf at *
    rw [map_mul,map_add,map_mul,map_mul]
    linear_combination (algebraMap L[X] (RatFunc L) d)*e + (algebraMap L[X] (RatFunc L) b)*i
  · have hw : wronskian (a*d+c*b) (b*d) = d^2*wronskian a b+b^2*wronskian c d := by
      simp only [wronskian,derivative_mul,map_add];ring
    rw [hw]
    exact dvd_add (dvd_mul_of_dvd_right ea _) (dvd_mul_of_dvd_right ec _)

lemma Flat.inv (f : Flat h s) (ph : Prime h) (hs : s ≠ 0) (g : Reg h s⁻¹) : Flat h s⁻¹ := by
  obtain ⟨a,b,hb,e,ea⟩ := f
  obtain ⟨c,d,hd,i⟩ := g
  have hc : a*c = b*d := by
    apply RatFunc.algebraMap_injective L
    unfold rf at *
    rw [map_mul,map_mul,← e,← i,mul_mul_mul_comm,mul_inv_cancel₀ hs,one_mul]
  refine ⟨b,a,fun ha => ndmul ph hb hd (hc ▸ dvd_mul_of_dvd_left ha c),?_,?_⟩
  · rw [← e,inv_mul_cancel_left₀ hs]
  · rw [show wronskian b a = -wronskian a b by unfold wronskian;ring]
    exact dvd_neg.mpr ea

lemma flat_const (ph : Prime h) (a : L) : Flat h (algebraMap L (RatFunc L) a) := by
  refine ⟨C a,1,ph.not_dvd_one,?_,?_⟩
  · simp [rf,RatFunc.algebraMap_eq_C]
  · simp [wronskian]

lemma Flat.polynomial (f : Flat h s) (ph : Prime h) (p : L[X]) : Flat h (aeval s p) := by
  induction p using Polynomial.induction_on' with
  | add p q i j => rw [map_add];exact i.add ph j
  | monomial n a =>
    rw [aeval_monomial]
    induction n with
    | zero => simpa using flat_const ph a
    | succ n => rw [pow_succ,← mul_assoc];exact (by assumption : Flat h _).mul ph f
end FixedRamification

/- # Pass from a generator to the regular elements of its field -/
namespace FixedRamification
open Polynomial IntermediateField
variable {L : Type*} [Field L] {h : L[X]} {s t : RatFunc L}

lemma Flat.adjoin (f : Flat h s) (ph : Prime h)
    (g : Reg h t) (hm : t ∈ L⟮s⟯) : Flat h t := by
  classical
  by_cases ht : t = 0
  · simpa [ht] using flat_const ph 0
  obtain ⟨p,q,e⟩ := (mem_adjoin_simple_iff _ _).mp hm
  have hq : aeval s q ≠ 0 := by intro z; simp [e,z] at ht
  let d := EuclideanDomain.gcd p q
  obtain ⟨a,ha⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨b,hb⟩ := EuclideanDomain.gcd_dvd_right p q
  change p = d*a at ha
  change q = d*b at hb
  let x := EuclideanDomain.gcdA p q
  let y := EuclideanDomain.gcdB p q
  have hd : d = p*x+q*y := EuclideanDomain.gcd_eq_gcd_ab p q
  rw [hb,map_mul] at hq
  have hn := left_ne_zero_of_mul hq
  have bn := right_ne_zero_of_mul hq
  rw [ha,hb,map_mul,map_mul,mul_div_mul_left _ _ hn] at e
  have eq : 1 = a*x+b*y := by
    apply mul_left_cancel₀ (show d ≠ 0 by intro z;simp [z] at hn)
    rw [mul_one,mul_add,← mul_assoc,← mul_assoc,← ha,← hb];exact hd
  have ei : (aeval s b)⁻¹ = t * aeval s x + aeval s y := by
    have eu := congrArg (aeval s) eq
    rw [map_one,map_add,map_mul,map_mul] at eu
    apply mul_left_cancel₀ bn
    rw [mul_inv_cancel₀ bn,mul_add,← mul_assoc,e,mul_div_cancel₀ _ bn]
    exact eu
  have ir : Reg h (aeval s b)⁻¹ := by
    rw [ei];exact (g.mul ph (f.polynomial ph x).reg).add ph (f.polynomial ph y).reg
  rw [e,div_eq_mul_inv]
  exact (f.polynomial ph a).mul ph ((f.polynomial ph b).inv ph bn ir)

lemma Flat.wr (f : Flat h t) (ph : Prime h) (u v : L[X])
    (e : t * rf v = rf u) : h ∣ wronskian u v := by
  obtain ⟨a,b,hb,eg,hw⟩ := f
  have ec : u*b = a*v := by
    apply RatFunc.algebraMap_injective L
    unfold rf at *
    rw [map_mul,map_mul,← e,← eg,mul_right_comm]
  have de := congrArg derivative ec
  rw [derivative_mul,derivative_mul] at de
  have eq : b^2*wronskian u v = v^2*wronskian a b := by
    unfold wronskian
    linear_combination (b*derivative v+v*derivative b)*ec - b*v*de
  have h2 : h ∣ b^2*wronskian u v := by rw [eq];exact dvd_mul_of_dvd_right hw _
  exact (ph.dvd_or_dvd h2).resolve_left fun z => hb (ph.dvd_of_dvd_pow z)

lemma ramification {u v : L[X]} (hc : IsCoprime u v) (hv : v ≠ 0) (hu : u ≠ 0)
    (ph : Prime h) (hw : h ∣ wronskian u v) (g : Reg h t)
    (hm : t ∈ L⟮rf u/rf v⟯) : Flat h t := by
  by_cases e : h ∣ v
  · have nd : ¬ h ∣ u := fun eu => ph.not_isUnit (hc.isUnit_of_dvd' eu e)
    have f : Flat h (rf v/rf u) := by
      refine ⟨v,u,nd,div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hu),?_⟩
      rw [show wronskian v u = -wronskian u v by unfold wronskian;ring]
      exact dvd_neg.mpr hw
    apply f.adjoin ph g
    apply (show L⟮rf u/rf v⟯ ≤ L⟮rf v/rf u⟯ from adjoin_simple_le_iff.mpr ?_) hm
    simpa only [inv_div] using inv_mem (mem_adjoin_simple_self L (rf v/rf u))
  have f : Flat h (rf u/rf v) := ⟨u,v,e,div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hv),hw⟩
  exact f.adjoin ph g hm
end FixedRamification

/- # A family of intermediate fields with fixed possible ramification -/
namespace FixedRamification
open Polynomial IntermediateField
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
lemma dvd_power {L : Type*} [Field L] {w a : L[X]} (hw : w ≠ 0)
    (h : ∀ p : L[X], Prime p → p ∣ w → p ∣ a) : ∃ n : ℕ, w ∣ a^n := by
  induction w using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x hx => exact ⟨0,hx.dvd⟩
  | h₃ b p hb hp ih =>
    obtain ⟨n,en⟩ := ih hb (fun q hq eq => h q hq (dvd_mul_of_dvd_right eq _))
    exact ⟨n+1,by rw [pow_succ'];exact mul_dvd_mul (h p hp (dvd_mul_right _ _)) en⟩

/-- If only primes lying above a fixed polynomial over K can be ramified,
the intermediate field over K(t) has a generator defined over K. -/
theorem rigidity (E : IntermediateField (RatFunc K) (RatFunc (RatFunc K)))
    (ne : E ≠ ⊥) (a : K[X]) (ha : a ≠ 0)
    (test : ∀ h : (RatFunc K)[X], Prime h → ¬ h ∣ up (a.map C) →
      ∃ t ∈ E, Reg h t ∧ ¬ Flat h t) :
    ∃ p q : K[X], q ≠ 0 ∧ E = (RatFunc K)⟮emb (p.map C)/emb (q.map C)⟯ := by
  obtain ⟨u,v,g,m⟩ := gen_minimal ne
  have hw : wronskian u v ≠ 0 := by intro z;apply m.sw_top_ne;rw [z,map_zero,coeff_zero]
  have mw : up (wronskian u v) ≠ 0 :=
    mt (Polynomial.map_eq_zero_iff (RatFunc.algebraMap_injective K)).mp hw
  obtain ⟨n,hn⟩ := dvd_power (a:=up (a.map C)) mw (by
    intro h ph hd
    by_contra nd
    obtain ⟨t,hm,rt,ft⟩ := test h ph nd
    rw [g.gen] at hm
    have eu : up u ≠ 0 := mt (Polynomial.map_eq_zero_iff (RatFunc.algebraMap_injective K)).mp g.left
    have ev : up v ≠ 0 := mt (Polynomial.map_eq_zero_iff (RatFunc.algebraMap_injective K)).mp g.right
    apply ft (ramification g.cop ev eu ph _ rt hm)
    simpa only [up,wronskian,Polynomial.map_sub,Polynomial.map_mul,derivative_map] using hd)
  have e : wronskian u v ∣ (a^n).map C := by
    apply m.isPrimitive.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc K)
    rw [Polynomial.map_pow,Polynomial.map_pow]
    exact hn
  obtain ⟨p,q,rfl,rfl⟩ := m.rigid (a^n) (pow_ne_zero n ha) e
  refine ⟨p,q,fun z => g.right (by rw [z,Polynomial.map_zero]),g.gen⟩

end FixedRamification
