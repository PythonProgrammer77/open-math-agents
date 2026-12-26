import FormalConjectures.Arxiv.«math.0608009».PoissonConjecture
import Mathlib
/-!
# An affine-in-y witness in the image of a Keller pair suffices

Credit: @PythonProgrammer77 (Codex, GPT-6)

Let A = K[P,Q] in K[x,y], with {P,Q}=1 and K of characteristic zero.
Keller.criterion proves that the substitution is an automorphism if and
only if A contains a nonconstant element of y-degree at most one. No
degree bound is imposed on the generators or on the x-degree.

For t=a(x)y+b(x) in A with a nonzero, work in K(t)(x). Away from a=0,
if both P and Q have vanishing x-derivative at fixed t then {P,Q}=1
gives a contradiction. Apply FixedRamification.rigidity to the image
field over K(t). It yields a nonconstant rational function of x in
Frac(A). The prime contraction and derivative descent arguments from
my earlier one-pair work finish the proof.

This resolves the rational-function step in that reduction. To prove
the full conjecture one must still establish existence of such a witness
for every Keller pair.
-/
/-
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

/- # Basic coordinate and rational function criteria for a Keller pair -/
-- Credit: @PythonProgrammer77. From the earlier one-pair Poisson attempt.
namespace Keller
open MvPolynomial Arxiv.«math.0608009»

variable {K : Type*} [Field K]

theorem axes (i : (Fin 1 ⊕ Fin 1)) : i = (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) ∨ i = (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1) := by
  rcases i with i | i
  · exact Or.inl (congrArg Sum.inl (Subsingleton.elim i 0))
  · exact Or.inr (congrArg Sum.inr (Subsingleton.elim i 0))

theorem br (p q : MvPolynomial (Fin 1 ⊕ Fin 1) K) : poissonBracket p q =
    pderiv (Sum.inl 0) p * pderiv (Sum.inr 0) q - pderiv (Sum.inr 0) p * pderiv (Sum.inl 0) q := by
  simp [poissonBracket]

theorem mixed (i j : (Fin 1 ⊕ Fin 1)) (f : MvPolynomial (Fin 1 ⊕ Fin 1) K) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  by_cases hij : i = j
  · subst i
    rfl
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne hij,
    Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
  rw [add_right_comm m]
  ring

theorem degree_drop {f : MvPolynomial (Fin 1 ⊕ Fin 1) K} {i : (Fin 1 ⊕ Fin 1)} (hi : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hi)
    (fun s => s.sum fun _ e => e)
  have h : m + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hl := le_totalDegree h
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hl
  exact he.trans_lt (Nat.lt_of_succ_le hl)

variable [CharZero K]

theorem constant_of_zero (f : MvPolynomial (Fin 1 ⊕ Fin 1) K) (h : ∀ i, pderiv i f = 0) : f = C (coeff 0 f) := by
  classical
  ext m
  by_cases hm : m = 0
  · subst m
    simp
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! e
    exact hm (Finsupp.ext e)
  have a := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
  rw [h, coeff_zero, Finsupp.sub_add_single_one_cancel hi] at a
  have nz (k : ℕ) : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [coeff_C, if_neg (Ne.symm hm)]
  exact (mul_eq_zero.mp a.symm).resolve_right (nz _)

theorem integrate (f : Polynomial K) : ∃ g, Polynomial.derivative g = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨u, rfl⟩ := hf
    obtain ⟨v, rfl⟩ := hg
    exact ⟨u + v, map_add _ _ _⟩
  | monomial m a =>
    have hn : (↑(m + 1) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    refine ⟨Polynomial.C (a / ↑(m + 1)) * Polynomial.X ^ (m + 1), ?_⟩
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
      ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hn, Polynomial.C_mul_X_pow_eq_monomial]

omit [CharZero K] in
/-- The gradient identity behind the kernel argument. -/
theorem gradient {p q f : MvPolynomial (Fin 1 ⊕ Fin 1) K} (hpq : poissonBracket p q = 1)
    (hf : poissonBracket p f = 0) (i : (Fin 1 ⊕ Fin 1)) :
    pderiv i f = poissonBracket f q * pderiv i p := by
  rw [br] at hpq hf ⊢
  rcases axes i with rfl | rfl
  · linear_combination -(pderiv (Sum.inl 0) f) * hpq + (pderiv (Sum.inl 0) q) * hf
  · linear_combination -(pderiv (Sum.inr 0) f) * hpq + (pderiv (Sum.inr 0) q) * hf

/-- If p has a polynomial mate q, the centralizer of p is exactly K[p]. -/
theorem centralizer {p q : MvPolynomial (Fin 1 ⊕ Fin 1) K} (hpq : poissonBracket p q = 1)
    (f : MvPolynomial (Fin 1 ⊕ Fin 1) K) (hf : poissonBracket p f = 0) :
    ∃ u : Polynomial K, Polynomial.aeval p u = f := by
  induction f using WellFounded.induction (measure (fun z : MvPolynomial (Fin 1 ⊕ Fin 1) K => z.totalDegree)).wf with
  | h f ih =>
    by_cases hc : ∀ i, pderiv i f = 0
    · exact ⟨Polynomial.C (coeff 0 f), (Polynomial.aeval_C _ _).trans
        (constant_of_zero f hc).symm⟩
    push Not at hc
    obtain ⟨i, hi⟩ := hc
    let g := poissonBracket f q
    have grad : ∀ j, pderiv j f = g * pderiv j p := gradient hpq hf
    have smaller : g.totalDegree < f.totalDegree := by
      have lt := degree_drop hi
      rw [grad i] at hi lt
      rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hi) (right_ne_zero_of_mul hi)] at lt
      exact lt_of_le_of_lt (Nat.le_add_right _ _) lt
    have hg : poissonBracket p g = 0 := by
      have h := mixed (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1) (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) f
      rw [grad (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1), grad (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1), pderiv_mul, pderiv_mul, mixed (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1) (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) p] at h
      rw [br]
      linear_combination h
    obtain ⟨u, hu⟩ := ih g smaller hg
    obtain ⟨v, hv⟩ := integrate u
    have h0 : ∀ j, pderiv j (f - Polynomial.aeval p v) = 0 := by
      intro j
      rw [map_sub, Derivation.map_aeval, hv, hu, smul_eq_mul, grad j, sub_self]
    refine ⟨Polynomial.C (coeff 0 (f - Polynomial.aeval p v)) + v, ?_⟩
    rw [map_add, Polynomial.aeval_C, algebraMap_eq, ← constant_of_zero _ h0, sub_add_cancel]

variable (φ : MvPolynomial (Fin 1 ⊕ Fin 1) K →ₐ[K] MvPolynomial (Fin 1 ⊕ Fin 1) K)

section
omit [CharZero K]

theorem poisson (hp : IsPoissonEndomorphism φ) (f g : MvPolynomial (Fin 1 ⊕ Fin 1) K) :
    poissonBracket (φ f) (φ g) = φ (poissonBracket f g) := by
  have onX (i : (Fin 1 ⊕ Fin 1)) (z : MvPolynomial (Fin 1 ⊕ Fin 1) K) :
      poissonBracket (φ (X i)) (φ z) = φ (poissonBracket (X i) z) := by
    induction z using MvPolynomial.induction_on with
    | C c => simp [br, algHom_C, algebraMap_eq]
    | add a b ha hb =>
      simp only [br, map_add, map_sub, map_mul] at ha hb ⊢
      linear_combination ha + hb
    | mul_X a j ha =>
      have hj : poissonBracket (φ (X i)) (φ (X j)) = φ (poissonBracket (X i) (X j)) := by
        rw [hp i j]
        rcases axes i with rfl | rfl <;> rcases axes j with rfl | rfl <;> simp
      simp only [br, pderiv_mul, map_sub, map_add, map_mul] at ha hj ⊢
      linear_combination φ (X j) * ha + φ a * hj
  induction f using MvPolynomial.induction_on with
  | C c => simp [br, algHom_C, algebraMap_eq]
  | add a b ha hb =>
    simp only [br, map_add, map_sub, map_mul] at ha hb ⊢
    linear_combination ha + hb
  | mul_X a j ha =>
    have hj := onX j g
    simp only [br, pderiv_mul, map_sub, map_add, map_mul] at ha hj ⊢
    linear_combination φ (X j) * ha + φ a * hj

end

theorem injective (hp : IsPoissonEndomorphism φ) : Function.Injective φ := by
  suffices inj : ∀ f, φ f = 0 → f = 0 by
    intro f g h
    exact sub_eq_zero.mp (inj (f - g) (by rw [map_sub, h, sub_self]))
  intro f
  induction f using WellFounded.induction (measure (fun z : MvPolynomial (Fin 1 ⊕ Fin 1) K => z.totalDegree)).wf with
  | h f ih =>
    intro hf
    have all : ∀ i, pderiv i f = 0 := by
      intro i
      by_contra hi
      apply hi
      apply ih (pderiv i f) (degree_drop hi)
      rcases axes i with rfl | rfl
      · have e := poisson φ hp f (X (Sum.inr 0))
        rw [hf, br, br, pderiv_X_self, pderiv_X_of_ne (by decide : (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1) ≠ (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1))] at e
        simpa using e.symm
      · have e := poisson φ hp (X (Sum.inl 0)) f
        rw [hf, br, br, pderiv_X_self, pderiv_X_of_ne (by decide : (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) ≠ (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1))] at e
        simpa using e.symm
    have hc := constant_of_zero f all
    rw [hc, algHom_C, algebraMap_eq] at hf
    exact hc.trans hf

section
omit [CharZero K]

theorem y_stable (hp : IsPoissonEndomorphism φ) (hx : X (Sum.inl 0) ∈ φ.range)
    (f : MvPolynomial (Fin 1 ⊕ Fin 1) K) (hf : f ∈ φ.range) : pderiv (Sum.inr 0) f ∈ φ.range := by
  have h : poissonBracket (X (Sum.inl 0)) f = pderiv (Sum.inr 0) f := by
    rw [br, pderiv_X_self, pderiv_X_of_ne (by decide : (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) ≠ (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)), one_mul, zero_mul, sub_zero]
  rw [← h]
  obtain ⟨a, ha⟩ := hx
  change φ a = X (Sum.inl 0) at ha
  obtain ⟨b, hb⟩ := hf
  change φ b = f at hb
  exact ⟨poissonBracket a b, by change φ _ = _; rw [← poisson φ hp, ha, hb]⟩

theorem unit_reflect (hi : Function.Injective φ) (f : MvPolynomial (Fin 1 ⊕ Fin 1) K) (hu : IsUnit (φ f)) :
    IsUnit f := by
  obtain ⟨c, hc, he⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  have hf : f = C c := hi (he.trans (algHom_C φ c).symm)
  exact hf.symm ▸ hc.map (C : K →+* MvPolynomial (Fin 1 ⊕ Fin 1) K)

theorem height_two {u : MvPolynomial (Fin 1 ⊕ Fin 1) K} (hu : Irreducible u) {J : Ideal (MvPolynomial (Fin 1 ⊕ Fin 1) K)} [J.IsPrime]
    (hJ : ¬ J.IsMaximal) (huJ : u ∈ J) : Ideal.span {u} = J := by
  have hdim : ringKrullDim (MvPolynomial (Fin 1 ⊕ Fin 1) K) = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField K), Nat.card_eq_fintype_card]
    norm_num
  have : FiniteRingKrullDim (MvPolynomial (Fin 1 ⊕ Fin 1) K) := by
    rw [finiteRingKrullDim_iff_ne_bot_and_top, hdim]
    norm_num
    exact fun e => ENat.ofNat_ne_top 2 (WithBot.coe_injective e)
  have : (Ideal.span {u}).IsPrime := (Ideal.span_singleton_prime hu.ne_zero).mpr hu.prime
  by_contra hn
  have lt : Ideal.span {u} < J := lt_of_le_of_ne
    ((Ideal.span_singleton_le_iff_mem J).mpr huJ) hn
  have h0 : (⊥ : Ideal (MvPolynomial (Fin 1 ⊕ Fin 1) K)) < Ideal.span {u} :=
    bot_lt_iff_ne_bot.mpr (mt Ideal.span_singleton_eq_bot.mp hu.ne_zero)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime h0
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime lt
  apply hJ
  apply Ideal.isMaximal_of_height_eq_ringKrullDim
  refine le_antisymm Ideal.height_le_ringKrullDim_of_isPrime ?_
  rw [hdim, ← WithBot.coe_ofNat]
  apply WithBot.coe_le_coe.mpr
  rw [Ideal.height_bot, zero_add] at h1
  simpa only [one_add_one_eq_two] using (add_le_add_left h1 1).trans h2

theorem y_witness (hp : IsPoissonEndomorphism φ) (d : MvPolynomial (Fin 1 ⊕ Fin 1) K) (hd : ¬ IsUnit d) :
    ∃ f ∈ φ.range, ¬ d ∣ pderiv (Sum.inr 0) f := by
  by_contra! h
  have h1 := (isPoissonEndomorphism_one_iff φ).mp hp
  apply hd
  rw [isUnit_iff_dvd_one, ← h1, br]
  exact dvd_sub (dvd_mul_of_dvd_right (h (φ (X (Sum.inr 0))) ⟨X (Sum.inr 0), rfl⟩) _)
    (dvd_mul_of_dvd_left (h (φ (X (Sum.inl 0))) ⟨X (Sum.inl 0), rfl⟩) _)

end

theorem horizontal {a : MvPolynomial (Fin 1 ⊕ Fin 1) K} (ha : pderiv (Sum.inr 0) a = 0) :
    ∃ u : Polynomial K, Polynomial.aeval (X (Sum.inl 0) : MvPolynomial (Fin 1 ⊕ Fin 1) K) u = a := by
  apply centralizer (q := X (Sum.inr 0))
  · simp
  · rw [br, ha, pderiv_X_of_ne (by decide : (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) ≠ (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)), mul_zero, zero_mul, sub_self]

theorem horizontal_mem (hx : X (Sum.inl 0) ∈ φ.range) {a : MvPolynomial (Fin 1 ⊕ Fin 1) K} (ha : pderiv (Sum.inr 0) a = 0) :
    a ∈ φ.range := by
  obtain ⟨u, hu⟩ := horizontal ha
  obtain ⟨b, hb⟩ := hx
  change φ b = X (Sum.inl 0) at hb
  exact ⟨Polynomial.aeval b u, by
    change φ _ = _
    rw [← Polynomial.aeval_algHom_apply, hb, hu]⟩

/-- On a maximal residue field every element is algebraic and separable.
A derivative tangent to the prime divisor must therefore vanish on the
substitution image modulo that divisor. -/
theorem nonmaximal (hp : IsPoissonEndomorphism φ) {d : MvPolynomial (Fin 1 ⊕ Fin 1) K} (hd : Irreducible d) :
    ¬ (Ideal.comap φ (Ideal.span {d})).IsMaximal := by
  intro hm
  let J := Ideal.comap φ (Ideal.span {d})
  let _ := Ideal.Quotient.field J
  have : Module.Finite K (MvPolynomial (Fin 1 ⊕ Fin 1) K ⧸ J) := finite_of_finite_type_of_isJacobsonRing _ _
  have tangent (f : MvPolynomial (Fin 1 ⊕ Fin 1) K) : d ∣ poissonBracket d (φ f) := by
    let z := Ideal.Quotient.mkₐ K J f
    let μ := minpoly K z
    have hz : IsIntegral K z := Algebra.IsIntegral.isIntegral z
    have sep : μ.Separable := (minpoly.irreducible hz).separable
    have test (q : Polynomial K) : Polynomial.aeval z q = 0 ↔ d ∣ Polynomial.aeval (φ f) q := by
      unfold z
      rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap, Polynomial.aeval_algHom_apply φ,
        Ideal.mem_span_singleton]
    have hμ : Polynomial.aeval z μ = 0 := minpoly.aeval _ _
    have nd : ¬ d ∣ Polynomial.aeval (φ f) (Polynomial.derivative μ) :=
      mt (test _).mpr (sep.aeval_derivative_ne_zero hμ)
    obtain ⟨b, hb⟩ := (test _).mp hμ
    have he : Polynomial.aeval (φ f) (Polynomial.derivative μ) * poissonBracket d (φ f) =
        d * poissonBracket d b := by
      have h := congrArg (poissonBracket d) hb
      simp only [br, Derivation.map_aeval, smul_eq_mul, pderiv_mul] at h
      rw [br, br]
      linear_combination h
    exact (hd.prime.dvd_or_dvd (show d ∣ _ from ⟨_, he⟩)).resolve_left nd
  have dv (i : (Fin 1 ⊕ Fin 1)) : d ∣ pderiv i d := by
    have t₁ := tangent (X (Sum.inl 0))
    have t₂ := tangent (X (Sum.inr 0))
    have det := (isPoissonEndomorphism_one_iff φ).mp hp
    have h : pderiv i d = poissonBracket d (φ (X (Sum.inr 0))) * pderiv i (φ (X (Sum.inl 0))) -
        poissonBracket d (φ (X (Sum.inl 0))) * pderiv i (φ (X (Sum.inr 0))) := by
      rw [br, br]
      rw [br] at det
      rcases axes i with rfl | rfl
      · linear_combination -(pderiv (Sum.inl 0) d) * det
      · linear_combination -(pderiv (Sum.inr 0) d) * det
    rw [h]
    exact dvd_sub (dvd_mul_of_dvd_left t₂ _) (dvd_mul_of_dvd_left t₁ _)
  have zero (i : (Fin 1 ⊕ Fin 1)) : pderiv i d = 0 := by
    by_contra hi
    obtain ⟨b, hb⟩ := dv i
    have lt := degree_drop hi
    have hn : b ≠ 0 := right_ne_zero_of_mul (hb ▸ hi : d * b ≠ 0)
    rw [hb, totalDegree_mul_of_isDomain hd.ne_zero hn] at lt
    omega
  have eq := constant_of_zero d zero
  have hn : coeff 0 d ≠ 0 := by
    intro hz
    exact hd.ne_zero (eq.trans (by rw [hz, map_zero]))
  exact hd.not_isUnit (isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_iff_ne_zero.mpr hn, eq⟩)

/-- A common ambient prime divisor of two image elements lifts to a
nonunit common factor that can be removed inside the image. -/
theorem common (hp : IsPoissonEndomorphism φ) {a b d : MvPolynomial (Fin 1 ⊕ Fin 1) K} (hd : Irreducible d)
    (ha : a ∈ φ.range) (hb : b ∈ φ.range) (nda : d ∣ a) (ndb : d ∣ b)
    (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ u ∈ φ.range, ¬ IsUnit u ∧ ∃ s ∈ φ.range, ∃ t ∈ φ.range, a = u * s ∧ b = u * t := by
  obtain ⟨v, hv⟩ := ha
  obtain ⟨w, hw⟩ := hb
  change φ v = a at hv
  change φ w = b at hw
  let J := Ideal.comap φ (Ideal.span {d})
  have : (Ideal.span {d}).IsPrime := (Ideal.span_singleton_prime hd.ne_zero).mpr hd.prime
  have hj : J.IsPrime := Ideal.comap_isPrime _ _
  have hvj : v ∈ J := by rw [Ideal.mem_comap, hv, Ideal.mem_span_singleton]; exact nda
  have hwj : w ∈ J := by rw [Ideal.mem_comap, hw, Ideal.mem_span_singleton]; exact ndb
  have hh : J ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at hvj hwj
    rw [hvj, map_zero] at hv
    rw [hwj, map_zero] at hw
    exact hne.elim (fun h => h hv.symm) (fun h => h hw.symm)
  obtain ⟨u, hu, pu⟩ := hj.exists_mem_prime_of_ne_bot hh
  have he : Ideal.span {u} = J := height_two pu.irreducible (nonmaximal φ hp hd) hu
  rw [← he, Ideal.mem_span_singleton] at hvj hwj
  obtain ⟨s, rfl⟩ := hvj
  obtain ⟨t, rfl⟩ := hwj
  rw [map_mul] at hv hw
  exact ⟨φ u, ⟨u, rfl⟩, mt (unit_reflect φ (injective φ hp) u) pu.not_isUnit,
    φ s, ⟨s, rfl⟩, φ t, ⟨t, rfl⟩, hv.symm, hw.symm⟩

omit [CharZero K] in
theorem proper_factor_lt {a b : MvPolynomial (Fin 1 ⊕ Fin 1) K} (hn : a * b ≠ 0) (hu : ¬ IsUnit a) :
    b.totalDegree < (a * b).totalDegree := by
  have hpos : a.totalDegree ≠ 0 := by
    intro h
    have eq := totalDegree_eq_zero_iff_eq_C.mp h
    have nz : coeff 0 a ≠ 0 := by
      intro hz
      exact left_ne_zero_of_mul hn (eq.trans (by rw [hz, map_zero]))
    exact hu (isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_iff_ne_zero.mpr nz, eq⟩)
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  omega

omit [CharZero K] in
theorem unit_mem {a : MvPolynomial (Fin 1 ⊕ Fin 1) K} (hu : IsUnit a) : a ∈ φ.range := by
  obtain ⟨c, _, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  exact ⟨C c, algHom_C φ c⟩

/-- A polynomial which is rational in the pair is polynomial in the pair. -/
theorem remove_denominator (hp : IsPoissonEndomorphism φ)
    {f : MvPolynomial (Fin 1 ⊕ Fin 1) K} (a : MvPolynomial (Fin 1 ⊕ Fin 1) K) (ha : a ≠ 0) (ma : a ∈ φ.range) (haf : a * f ∈ φ.range) :
    f ∈ φ.range := by
  induction a using WellFounded.induction (measure (fun z : MvPolynomial (Fin 1 ⊕ Fin 1) K => z.totalDegree)).wf with
  | h a ih =>
    by_cases hu : IsUnit a
    · obtain ⟨c, hc, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
      have hn := hc.ne_zero
      have hv : (C c⁻¹ : MvPolynomial (Fin 1 ⊕ Fin 1) K) ∈ φ.range := ⟨C c⁻¹, algHom_C φ _⟩
      have h := φ.range.mul_mem hv haf
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul] at h
    obtain ⟨d, hd, hdv⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
    obtain ⟨u, _, nu, s, hs, t, ht, rfl, he⟩ := common φ hp hd ma haf hdv
      (dvd_mul_of_dvd_left hdv f) (.inl ha)
    rw [mul_assoc] at he
    rw [← mul_left_cancel₀ (left_ne_zero_of_mul ha) he] at ht
    exact ih s (proper_factor_lt ha nu) (right_ne_zero_of_mul ha) hs ht

/-- The last two nontrivial stages of ordinary differentiation in y supply a
nonzero horizontal denominator and its multiple by y. -/
theorem denominator (hp : IsPoissonEndomorphism φ) (hx : X (Sum.inl 0) ∈ φ.range)
    (f : MvPolynomial (Fin 1 ⊕ Fin 1) K) (hf : f ∈ φ.range) (hn : pderiv (Sum.inr 0) f ≠ 0) :
    ∃ a : MvPolynomial (Fin 1 ⊕ Fin 1) K, a ≠ 0 ∧ pderiv (Sum.inr 0) a = 0 ∧ a * X (Sum.inr 0) ∈ φ.range := by
  induction f using WellFounded.induction (measure (fun z : MvPolynomial (Fin 1 ⊕ Fin 1) K => z.totalDegree)).wf with
  | h f ih =>
    by_cases hh : pderiv (Sum.inr 0) (pderiv (Sum.inr 0) f) = 0
    · refine ⟨pderiv (Sum.inr 0) f, hn, hh, ?_⟩
      have hz : pderiv (Sum.inr 0) (f - pderiv (Sum.inr 0) f * X (Sum.inr 0)) = 0 := by
        rw [map_sub, pderiv_mul, hh, zero_mul, pderiv_X_self, mul_one, zero_add, sub_self]
      have h := φ.range.sub_mem hf (horizontal_mem φ hx hz)
      rwa [sub_sub_cancel] at h
    · exact ih _ (degree_drop hn) (y_stable φ hp hx f hf) hh

theorem bijective_of_x (hp : IsPoissonEndomorphism φ) (hx : X (Sum.inl 0) ∈ φ.range) :
    Function.Bijective φ := by
  obtain ⟨f, hf, hn⟩ := y_witness φ hp 0 (by simp)
  rw [zero_dvd_iff] at hn
  obtain ⟨a, ha, da, hay⟩ := denominator φ hp hx f hf hn
  have hy : X (Sum.inr 0) ∈ φ.range := remove_denominator φ hp a ha (horizontal_mem φ hx da) hay
  refine ⟨injective φ hp, ?_⟩
  intro g
  change g ∈ φ.range
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨C c, algHom_C φ c⟩
  | add a b ha hb => exact φ.range.add_mem ha hb
  | mul_X a i h =>
    apply φ.range.mul_mem h
    rcases axes i with rfl | rfl
    · exact hx
    · exact hy

/-- GCD descent. If a pair of elements of the image generates the ideal (a)
in the full polynomial ring, then a itself belongs to the image. -/
theorem bezout_mem (hp : IsPoissonEndomorphism φ) {s t r v : MvPolynomial (Fin 1 ⊕ Fin 1) K}
    (h : r * s - v * t = 1) (a : MvPolynomial (Fin 1 ⊕ Fin 1) K) (hs : a * s ∈ φ.range) (ht : a * t ∈ φ.range) :
    a ∈ φ.range := by
  induction a using WellFounded.induction (measure (fun z : MvPolynomial (Fin 1 ⊕ Fin 1) K => z.totalDegree)).wf with
  | h a ih =>
    by_cases ha : a = 0
    · exact ha.symm ▸ φ.range.zero_mem
    by_cases hu : IsUnit a
    · exact unit_mem φ hu
    obtain ⟨d, hd, hdv⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
    have hn : a * s ≠ 0 ∨ a * t ≠ 0 := by
      by_contra! he
      have hz := (mul_eq_zero.mp he.1).resolve_left ha
      have hw := (mul_eq_zero.mp he.2).resolve_left ha
      rw [hz, hw, mul_zero, mul_zero, sub_zero] at h
      exact zero_ne_one h
    obtain ⟨u, mu, nu, b, mb, c, mc, hb, hc⟩ := common φ hp hd hs ht
      (dvd_mul_of_dvd_left hdv _) (dvd_mul_of_dvd_left hdv _) hn
    let z := r * b - v * c
    have he : a = u * z := by
      unfold z
      linear_combination r * hb - v * hc - a * h
    rw [he] at ha hb hc
    have nz := left_ne_zero_of_mul ha
    rw [mul_assoc] at hb hc
    rw [← mul_left_cancel₀ nz hb] at mb
    rw [← mul_left_cancel₀ nz hc] at mc
    rw [he]
    apply φ.range.mul_mem mu
    apply ih z _ mb mc
    change z.totalDegree < a.totalDegree
    rw [he]
    exact proper_factor_lt ha nu

/-- Horizontal elements of the image can be differentiated in x inside it. -/
theorem dx_mem (hp : IsPoissonEndomorphism φ) {a : MvPolynomial (Fin 1 ⊕ Fin 1) K} (ha : a ∈ φ.range)
    (hor : pderiv (Sum.inr 0) a = 0) : pderiv (Sum.inl 0) a ∈ φ.range := by
  have det := (isPoissonEndomorphism_one_iff φ).mp hp
  rw [br, mul_comm (pderiv (Sum.inr 0) _)] at det
  have aux (i : (Fin 1 ⊕ Fin 1)) : pderiv (Sum.inl 0) a * pderiv (Sum.inr 0) (φ (X i)) ∈ φ.range := by
    have hb : poissonBracket a (φ (X i)) ∈ φ.range := by
      obtain ⟨b, hb⟩ := ha
      change φ b = a at hb
      rw [← hb]
      exact ⟨poissonBracket b (X i), (poisson φ hp _ _).symm⟩
    rwa [br, hor, zero_mul, sub_zero] at hb
  exact bezout_mem φ hp det _ (aux (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)) (aux (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1))

/-- Any nonconstant polynomial in x in the image forces an inverse. -/
theorem bijective_of_horizontal (hp : IsPoissonEndomorphism φ) (a : MvPolynomial (Fin 1 ⊕ Fin 1) K) (ha : a ∈ φ.range)
    (hor : pderiv (Sum.inr 0) a = 0) (ne : pderiv (Sum.inl 0) a ≠ 0) : Function.Bijective φ := by
  induction a using WellFounded.induction (measure (fun z : MvPolynomial (Fin 1 ⊕ Fin 1) K => z.totalDegree)).wf with
  | h a ih =>
    have ma := dx_mem φ hp ha hor
    have hd : pderiv (Sum.inr 0) (pderiv (Sum.inl 0) a) = 0 := by rw [mixed, hor, map_zero]
    by_cases hn : pderiv (Sum.inl 0) (pderiv (Sum.inl 0) a) = 0
    · have hconst : ∀ i, pderiv i (pderiv (Sum.inl 0) a) = 0 := by
        intro i
        rcases axes i with rfl | rfl
        · exact hn
        · exact hd
      have hz : ∀ i, pderiv i (a - pderiv (Sum.inl 0) a * X (Sum.inl 0)) = 0 := by
        intro i
        rw [map_sub, pderiv_mul, hconst i, zero_mul, zero_add]
        rcases axes i with rfl | rfl
        · rw [pderiv_X_self, mul_one, sub_self]
        · rw [pderiv_X_of_ne (by decide : (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) ≠ (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)), mul_zero, hor, sub_self]
      have hm : a - pderiv (Sum.inl 0) a * X (Sum.inl 0) ∈ φ.range := by
        exact ⟨C (coeff 0 _), (algHom_C φ _).trans (constant_of_zero _ hz).symm⟩
      have hm' := φ.range.sub_mem ha hm
      rw [sub_sub_cancel] at hm'
      exact bijective_of_x φ hp (remove_denominator φ hp _ ne ma hm')
    · exact ih _ (degree_drop ne) ma hd hn

section
omit [CharZero K]

theorem partial_dvd {a : MvPolynomial (Fin 1 ⊕ Fin 1) K} {i : (Fin 1 ⊕ Fin 1)} (h : a ∣ pderiv i a) : pderiv i a = 0 := by
  by_contra hi
  obtain ⟨b, hb⟩ := h
  have lt := degree_drop hi
  have hn : a * b ≠ 0 := hb ▸ hi
  rw [hb, totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at lt
  omega

theorem quotient_cancel {u a b : MvPolynomial (Fin 1 ⊕ Fin 1) K} (hu : u ≠ 0) (i : (Fin 1 ⊕ Fin 1)) :
    pderiv i (u * a) * (u * b) = (u * a) * pderiv i (u * b) ↔
      pderiv i a * b = a * pderiv i b := by
  rw [pderiv_mul, pderiv_mul]
  have eq :
      (pderiv i u * a + u * pderiv i a) * (u * b) -
      u * a * (pderiv i u * b + u * pderiv i b) =
      u ^ 2 * (pderiv i a * b - a * pderiv i b) := by ring
  rw [← sub_eq_zero, eq, mul_eq_zero, or_iff_right (pow_ne_zero 2 hu), sub_eq_zero]

end

/-- A rational function in the image field depending nontrivially on x alone
already suffices. The two tests are the numerators of its partial derivatives. -/
theorem bijective_of_ratio (hp : IsPoissonEndomorphism φ)
    (a b : MvPolynomial (Fin 1 ⊕ Fin 1) K) (ma : a ∈ φ.range) (mb : b ∈ φ.range)
    (hy : pderiv (Sum.inr 0) a * b = a * pderiv (Sum.inr 0) b)
    (hx : pderiv (Sum.inl 0) a * b ≠ a * pderiv (Sum.inl 0) b) : Function.Bijective φ := by
  induction a using WellFounded.induction (measure (fun z : MvPolynomial (Fin 1 ⊕ Fin 1) K => z.totalDegree)).wf
      generalizing b with
  | h a ih =>
    have ha : a ≠ 0 := by intro e; simp [e] at hx
    by_cases cop : IsRelPrime a b
    · have da : pderiv (Sum.inr 0) a = 0 :=
        partial_dvd (cop.dvd_of_dvd_mul_right (hy.symm ▸ dvd_mul_right a (pderiv (Sum.inr 0) b)))
      by_cases h : pderiv (Sum.inl 0) a = 0
      · have db : pderiv (Sum.inr 0) b = 0 := by
          rw [da, zero_mul] at hy
          exact (mul_eq_zero.mp hy.symm).resolve_left ha
        exact bijective_of_horizontal φ hp b mb db (fun e => hx (by rw [h, e, zero_mul, mul_zero]))
      · exact bijective_of_horizontal φ hp a ma da h
    · unfold IsRelPrime at cop
      push Not at cop
      obtain ⟨k, hka, hkb, nk⟩ := cop
      have hk : k ≠ 0 := by intro e; rw [e, zero_dvd_iff] at hka; exact ha hka
      obtain ⟨d, hd, hdv⟩ := WfDvdMonoid.exists_irreducible_factor nk hk
      obtain ⟨u, _, nu, s, ms, t, mt', rfl, rfl⟩ :=
        common φ hp hd ma mb (hdv.trans hka) (hdv.trans hkb) (.inl ha)
      have hu := left_ne_zero_of_mul ha
      exact ih s (proper_factor_lt ha nu) t ms mt' ((quotient_cancel hu (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)).mp hy)
        (mt (quotient_cancel hu (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1)).mpr hx)

end Keller

/- # Coordinates with the parameter t = a(x)y+b(x) -/
namespace Keller
open Polynomial Polynomial.Bivariate FixedRamification
open MvPolynomial (pderiv poissonBracket)
noncomputable section
abbrev Plane (K : Type*) [Field K] := MvPolynomial (Fin 1 ⊕ Fin 1) K
abbrev i : Fin 1 ⊕ Fin 1 := Sum.inl 0
abbrev j : Fin 1 ⊕ Fin 1 := Sum.inr 0
variable {K : Type*} [Field K]
abbrev x : Plane K := MvPolynomial.X i
abbrev y : Plane K := MvPolynomial.X j
abbrev hor (p : K[X]) := aeval (x : Plane K) p
abbrev FF (K : Type*) [Field K] := RatFunc (RatFunc K)
def pull (t : Plane K) : K[X][Y] →+* Plane K :=
  eval₂RingHom (aeval t).toRingHom x

lemma pull_C (t : Plane K) (p : K[X]) : pull t (C p) = aeval t p := by
  simp [pull]
lemma pull_X (t : Plane K) : pull t X = x := by
  simp [pull]
lemma pull_map (t : Plane K) (p : K[X]) : pull t (p.map C) = hor p := by
  induction p using Polynomial.induction_on' with
  | add p q h k => simp only [hor,Polynomial.map_add,map_add] at *;rw [h,k]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
      Polynomial.map_X,map_mul,map_pow,pull_C,pull_X,aeval_C]
    simp [hor]

def shift (a b : K[X]) : Plane K →+* FF K :=
  MvPolynomial.eval₂Hom (RatFunc.C.comp RatFunc.C)
    (Sum.elim (fun _ => RatFunc.X)
      (fun _ => (RatFunc.C (RatFunc.X : RatFunc K) - emb (b.map C)) / emb (a.map C)))

lemma shift_x (a b : K[X]) : shift a b x = RatFunc.X := by
  simp [shift,x,i]
lemma shift_y (a b : K[X]) :
    shift a b y = (RatFunc.C (RatFunc.X : RatFunc K) - emb (b.map C)) / emb (a.map C) := by
  simp [shift,y,j]
lemma shift_C (a b : K[X]) (r : K) :
    shift a b (MvPolynomial.C r) = RatFunc.C (RatFunc.C r) := by
  simp [shift]
lemma shift_hor (a b p : K[X]) :
    shift a b (hor p) = emb (p.map C) := by
  induction p using Polynomial.induction_on' with
  | add p q h k =>
    simp only [hor,emb,rf,up,Polynomial.map_add,map_add] at *
    rw [h,k]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    unfold hor emb rf up
    rw [map_mul,map_pow,aeval_X,aeval_C,MvPolynomial.algebraMap_eq,map_mul,map_pow,
      shift_x,shift_C]
    simp [Polynomial.map_mul,Polynomial.map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]

end
end Keller

/- # The substitution is injective -/
namespace Keller
open Polynomial Polynomial.Bivariate FixedRamification
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {a b : K[X]} {t : Plane K}

lemma shift_parameter (ha : a ≠ 0) (e : t = hor a*y+hor b) :
    shift a b t = RatFunc.C (RatFunc.X : RatFunc K) := by
  rw [e,map_add,map_mul,shift_y,shift_hor,shift_hor,
    mul_div_cancel₀ _ (emb_ne (Polynomial.map_ne_zero ha)),sub_add_cancel]

lemma shift_parameter_poly (ha : a ≠ 0) (e : t = hor a*y+hor b) (p : K[X]) :
    shift a b (aeval t p) = RatFunc.C (rf p) := by
  induction p using Polynomial.induction_on' with
  | add p q h k => unfold rf at *;rw [map_add,map_add,h,k,map_add,map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,MvPolynomial.algebraMap_eq,
      map_mul,map_pow,shift_parameter ha e,shift_C]
    unfold rf;rw [map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,map_mul,map_pow]

lemma shift_pull (ha : a ≠ 0) (e : t = hor a*y+hor b) (p : K[X][Y]) :
    shift a b (pull t p) = emb p := by
  induction p using Polynomial.induction_on' with
  | add p q h k =>
    simp only [emb,rf,up,Polynomial.map_add,map_add] at *
    rw [h,k]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,pull_C,pull_X,map_mul,map_pow,
      shift_parameter_poly ha e,shift_x]
    unfold emb rf up
    rw [Polynomial.map_mul,Polynomial.map_pow,map_C,Polynomial.map_X,map_mul,map_pow,
      RatFunc.algebraMap_C,RatFunc.algebraMap_X]

lemma clear_den (e : t = hor a*y+hor b) (f : Plane K) :
    ∃ n : ℕ, ∃ p : K[X][Y], f * hor a^n = pull t p := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0,C (C c),by rw [pow_zero,mul_one,pull_C,aeval_C,MvPolynomial.algebraMap_eq]⟩
  | add f g h k =>
    obtain ⟨n,p,hp⟩ := h
    obtain ⟨m,q,hq⟩ := k
    refine ⟨n+m,p*(a.map C)^m+q*(a.map C)^n,?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,pull_map,← hp,← hq,pow_add]
    ring
  | mul_X f k h =>
    obtain ⟨n,p,hp⟩ := h
    rcases axes k with rfl | rfl
    · exact ⟨n,p*X,by rw [map_mul,pull_X,← hp,mul_right_comm]⟩
    refine ⟨n+1,p*(C X-b.map C),?_⟩
    rw [map_mul,map_sub,pull_C,aeval_X,pull_map,← hp,e,add_sub_cancel_right,pow_succ]
    change f * y * _ = _
    ring

lemma shift_inj (ha : a ≠ 0) (e : t = hor a*y+hor b) : Function.Injective (shift a b) := by
  have hn : hor a ≠ 0 := by
    intro z
    have g := shift_hor a b a
    rw [z,map_zero] at g
    exact emb_ne (Polynomial.map_ne_zero ha) g.symm
  intro f g eq
  obtain ⟨n,p,hp⟩ := clear_den e (f-g)
  have z : emb p = 0 := by rw [← shift_pull ha e,hp.symm,map_mul,map_sub,eq,sub_self,zero_mul]
  have zp : p = 0 := by by_contra h;exact emb_ne h z
  rw [zp,map_zero] at hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (pow_ne_zero n hn))

end
end Keller

/- # Check the derivative numerator in substituted coordinates -/
namespace Keller
open Polynomial Polynomial.Bivariate FixedRamification
open MvPolynomial (pderiv poissonBracket pderiv_mul)
noncomputable section
variable {K : Type*} [Field K] {a b : K[X]} {t : Plane K}

lemma pull_deriv (t : Plane K) (p : K[X][Y]) :
    poissonBracket (pull t p) t = pull t (derivative p) * pderiv j t := by
  induction p using Polynomial.induction_on with
  | C r =>
    rw [pull_C,derivative_C,map_zero,br,Derivation.map_aeval,Derivation.map_aeval,
      smul_eq_mul,smul_eq_mul]
    ring
  | add p q h k =>
    simp only [br,map_add] at *
    linear_combination h+k
  | monomial n r h =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,
      map_add,map_mul (pull t) _ X,map_mul (pull t) _ X,pull_X]
    have mx : pderiv i (x : Plane K) = 1 := MvPolynomial.pderiv_X_self _
    have my : pderiv j (x : Plane K) = 0 := MvPolynomial.pderiv_X_of_ne (by decide : i ≠ j)
    rw [br] at h ⊢
    change pderiv i _ * _ - pderiv j _ * _ = _ at h ⊢
    rw [pderiv_mul (i:=i),pderiv_mul (i:=j),mx,my]
    linear_combination (x : Plane K) * h

lemma pull_wr {f : Plane K} {p q : K[X][Y]} (e : f*pull t q = pull t p) :
    poissonBracket f t * (pull t q)^2 = -(pull t (wronskian p q))*pderiv j t := by
  have de : pull t (derivative p) * pderiv j t =
      poissonBracket f t * pull t q + f * (pull t (derivative q) * pderiv j t) := by
    rw [← pull_deriv,← pull_deriv,← e,br,br,br,pderiv_mul,pderiv_mul]
    ring
  rw [wronskian,map_sub,map_mul,map_mul,← e]
  linear_combination -pull t q * de

lemma shift_repr (ha : a ≠ 0) (e : t = hor a*y+hor b) (f : Plane K) :
    ∃ n : ℕ, ∃ p : K[X][Y], f * pull t ((a.map C)^n) = pull t p ∧
      shift a b f * rf (up ((a.map C)^n)) = rf (up p) := by
  obtain ⟨n,p,hp⟩ := clear_den e f
  rw [← pull_map t,← map_pow] at hp
  refine ⟨n,p,hp,?_⟩
  change _ * emb _ = emb _
  rw [← shift_pull ha e,← shift_pull ha e,← map_mul,hp]

variable {h : (RatFunc K)[X]}

lemma shift_reg (ha : a ≠ 0) (e : t = hor a*y+hor b)
    (ph : Prime h) (hd : ¬ h ∣ up (a.map C)) (f : Plane K) :
    Reg h (shift a b f) := by
  obtain ⟨n,p,_,eg⟩ := shift_repr ha e f
  refine ⟨_,_,?_,eg⟩
  unfold up
  rw [Polynomial.map_pow]
  exact fun z => hd (ph.dvd_of_dvd_pow z)

lemma shift_flat (ha : a ≠ 0) (e : t = hor a*y+hor b) (et : pderiv j t = hor a)
    (ph : Prime h) (hd : ¬ h ∣ up (a.map C)) (f : Plane K) (hf : Flat h (shift a b f)) :
    Reg h (shift a b (poissonBracket f t) / rf h) := by
  obtain ⟨n,p,hp,eg⟩ := shift_repr ha e f
  let q := (a.map C)^n
  have hq : ¬ h ∣ up q := by
    unfold up q;rw [Polynomial.map_pow]
    exact fun z => hd (ph.dvd_of_dvd_pow z)
  have hw : h ∣ up (wronskian p q) := by
    simpa only [up,wronskian,Polynomial.map_sub,Polynomial.map_mul,derivative_map] using
      hf.wr ph (up p) (up q) eg
  obtain ⟨z,hz⟩ := hw
  have ec := congrArg (shift a b) (pull_wr hp)
  rw [map_mul,map_pow,map_mul,map_neg,shift_pull ha e,shift_pull ha e,et,shift_hor] at ec
  change shift a b _ * rf (up q)^2 = -(rf (up (wronskian p q)))*rf (up (a.map C)) at ec
  rw [hz] at ec
  refine ⟨-(z*up (a.map C)),(up q)^2,fun r => hq (ph.dvd_of_dvd_pow r),?_⟩
  unfold rf at *
  rw [map_pow,div_mul_eq_mul_div,ec,map_neg,map_mul,map_mul]
  have hn := RatFunc.algebraMap_ne_zero ph.ne_zero
  field_simp
end
end Keller

/- # The determinant rules out moving branch points -/
namespace Keller
open Polynomial FixedRamification
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {a b : K[X]} {t P Q : Plane K}
variable {E : IntermediateField (RatFunc K) (FF K)}

lemma fixed_test (ha : a ≠ 0) (e : t = hor a*y+hor b) (et : pderiv j t = hor a)
    (hpq : poissonBracket P Q = 1) (mp : shift a b P ∈ E) (mq : shift a b Q ∈ E)
    (h : (RatFunc K)[X]) (ph : Prime h) (hd : ¬ h ∣ up (a.map C)) :
    ∃ r ∈ E, Reg h r ∧ ¬ Flat h r := by
  by_contra! bad
  have rp := shift_flat ha e et ph hd P (bad _ mp (shift_reg ha e ph hd P))
  have rq := shift_flat ha e et ph hd Q (bad _ mq (shift_reg ha e ph hd Q))
  have rr := (rp.mul ph (shift_reg ha e ph hd (pderiv j Q))).add ph
    (rq.mul ph (shift_reg ha e ph hd (-pderiv j P)))
  have eq : poissonBracket P t * pderiv j Q + poissonBracket Q t * (-pderiv j P) = hor a := by
    rw [← et,br,br]
    rw [br] at hpq
    change pderiv i P * pderiv j Q - pderiv j P * pderiv i Q = 1 at hpq
    simp only [i,j] at hpq ⊢
    linear_combination pderiv (Sum.inr 0) t * hpq
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← map_mul,← map_mul,← map_add,
    eq,shift_hor] at rr
  obtain ⟨c,d,nd,ec⟩ := rr
  rw [div_mul_eq_mul_div,div_eq_iff (RatFunc.algebraMap_ne_zero ph.ne_zero)] at ec
  have he : up (a.map C)*d = c*h := by
    apply RatFunc.algebraMap_injective (RatFunc K)
    rw [map_mul,map_mul];exact ec
  exact nd ((ph.dvd_or_dvd (show h ∣ up (a.map C)*d by rw [he];exact dvd_mul_left _ _)).resolve_left hd)

lemma fixed_ne (ha : a ≠ 0) (e : t = hor a*y+hor b) (et : pderiv j t = hor a)
    (hpq : poissonBracket P Q = 1) (mp : shift a b P ∈ E) (mq : shift a b Q ∈ E) :
    E ≠ ⊥ := by
  let u := up (a.map C)
  have hn : u ≠ 0 := mt (Polynomial.map_eq_zero_iff (RatFunc.algebraMap_injective K)).mp
    (Polynomial.map_ne_zero ha)
  obtain ⟨h,ph,dh⟩ := exists_irreducible_of_natDegree_pos
    (f := X*u+C 1) (by rw [natDegree_add_C,natDegree_X_mul hn];omega)
  have nd : ¬ h ∣ u := by
    intro eq
    have := dvd_sub dh (dvd_mul_of_dvd_right eq X)
    rw [add_sub_cancel_left,map_one] at this
    exact ph.prime.not_dvd_one this
  obtain ⟨r,mr,_,nf⟩ := fixed_test ha e et hpq mp mq h ph.prime nd
  intro z
  rw [z,IntermediateField.mem_bot] at mr
  obtain ⟨c,rfl⟩ := mr
  exact nf (flat_const ph.prime c)

end
end Keller

/- # Return from the intermediate field to image polynomials -/
namespace Keller
open Polynomial FixedRamification IntermediateField
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {a b : K[X]} {t P Q : Plane K}

lemma ratio_in_image (ha : a ≠ 0) (e : t = hor a*y+hor b)
    (φ : Plane K →ₐ[K] Plane K) (ht : t ∈ φ.range)
    {z : FF K} (hz : z ∈ IntermediateField.adjoin (RatFunc K) (shift a b '' (φ.range : Set (Plane K)))) :
    ∃ f ∈ φ.range, ∃ g ∈ φ.range, shift a b g ≠ 0 ∧ z = shift a b f / shift a b g := by
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨f,hf,rfl⟩ := hz
    exact ⟨f,hf,1,one_mem _,by simp,by simp⟩
  | algebraMap c =>
    have mt (p : K[X]) : aeval t p ∈ φ.range := by
      obtain ⟨w,hw⟩ := ht
      exact ⟨aeval w p, by change φ _ = _; rw [← aeval_algHom_apply,show φ w = t from hw]⟩
    refine ⟨_,mt c.num,_,mt c.denom,?_,?_⟩
    · rw [shift_parameter_poly ha e,← RatFunc.algebraMap_eq_C]
      exact (map_ne_zero_iff _ (algebraMap (RatFunc K) (FF K)).injective).mpr
        (RatFunc.algebraMap_ne_zero c.denom_ne_zero)
    rw [shift_parameter_poly ha e,shift_parameter_poly ha e,← map_div₀,
      RatFunc.algebraMap_eq_C]
    exact congrArg RatFunc.C c.num_div_denom.symm
  | add x y _ _ hx hy =>
    obtain ⟨f,mf,g,mg,ng,rfl⟩ := hx
    obtain ⟨u,mu,v,mv,nv,rfl⟩ := hy
    exact ⟨f*v+u*g,add_mem (mul_mem mf mv) (mul_mem mu mg),g*v,mul_mem mg mv,
      by rw [map_mul];exact mul_ne_zero ng nv,
      by simp only [map_add,map_mul];field_simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f,mf,g,mg,ng,rfl⟩ := hx
    obtain ⟨u,mu,v,mv,nv,rfl⟩ := hy
    exact ⟨f*u,mul_mem mf mu,g*v,mul_mem mg mv,
      by rw [map_mul];exact mul_ne_zero ng nv,by rw [map_mul,map_mul,div_mul_div_comm]⟩
  | inv x _ hx =>
    obtain ⟨f,mf,g,mg,ng,rfl⟩ := hx
    by_cases nf : shift a b f = 0
    · exact ⟨0,zero_mem _,1,one_mem _,by simp,by simp [nf]⟩
    exact ⟨g,mg,f,mf,nf,inv_div _ _⟩

lemma return_ratio (ha : a ≠ 0) (e : t = hor a*y+hor b)
    (φ : Plane K →ₐ[K] Plane K) (ht : t ∈ φ.range)
    (p q : K[X]) (hq : q ≠ 0)
    (gen : IntermediateField.adjoin (RatFunc K) (shift a b '' (φ.range : Set (Plane K))) =
      (RatFunc K)⟮emb (p.map C)/emb (q.map C)⟯) :
    ∃ f ∈ φ.range, ∃ g ∈ φ.range, g ≠ 0 ∧ f * hor q = g * hor p := by
  have m := mem_adjoin_simple_self (RatFunc K) (emb (p.map C)/emb (q.map C))
  rw [← gen] at m
  obtain ⟨f,mf,g,mg,ng,eq⟩ := ratio_in_image ha e φ ht m
  refine ⟨f,mf,g,mg,fun z => ng (by rw [z,map_zero]),shift_inj ha e ?_⟩
  rw [map_mul,map_mul,shift_hor,shift_hor,mul_comm (shift a b g)]
  exact (div_eq_div_iff ng (emb_ne (Polynomial.map_ne_zero hq))).mp eq.symm

end
end Keller

/- # A nonconstant element of vertical degree at most one suffices -/
namespace Keller
open Polynomial FixedRamification IntermediateField Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {a b : K[X]} {t : Plane K}

lemma hor_ne {p : K[X]} (hp : p ≠ 0) : hor p ≠ 0 := by
  intro z
  have e := shift_hor p p p
  rw [z,map_zero] at e
  exact emb_ne (Polynomial.map_ne_zero hp) e.symm

lemma hor_dy (p : K[X]) : pderiv j (hor p) = 0 := by
  rw [hor,Derivation.map_aeval,MvPolynomial.pderiv_X_of_ne (by decide : i ≠ j),smul_zero]

lemma hor_dx (p : K[X]) : pderiv i (hor p) = hor (derivative p) := by
  rw [hor,Derivation.map_aeval,MvPolynomial.pderiv_X_self,smul_eq_mul,mul_one]

lemma ratio_iff {p q : K[X]} {f g : Plane K} (hq : q ≠ 0) (hg : g ≠ 0)
    (eq : f * hor q = g * hor p) (l : Fin 1 ⊕ Fin 1) :
    pderiv l f * g = f * pderiv l g ↔ pderiv l (hor p)*hor q = hor p*pderiv l (hor q) := by
  rw [← quotient_cancel (hor_ne hq), ← quotient_cancel hg l (a:=hor p) (b:=hor q),
    mul_comm (hor q) f,eq,mul_comm (hor q) g]

variable [CharZero K]

lemma linear_case (φ : Plane K →ₐ[K] Plane K) (hp : IsPoissonEndomorphism φ)
    (ht : t ∈ φ.range) (ha : a ≠ 0) (e : t = hor a*y+hor b) (et : pderiv j t = hor a) :
    Function.Bijective φ := by
  let E := IntermediateField.adjoin (RatFunc K) (shift a b '' (φ.range : Set (Plane K)))
  have m (f : Plane K) : shift a b (φ f) ∈ E :=
    IntermediateField.subset_adjoin _ _ ⟨φ f,⟨f,rfl⟩,rfl⟩
  have hpq : poissonBracket (φ x) (φ y) = 1 := (isPoissonEndomorphism_one_iff φ).mp hp
  have ne := fixed_ne ha e et hpq (m x) (m y)
  obtain ⟨p,q,hq,gen⟩ := rigidity E ne a ha (fixed_test ha e et hpq (m x) (m y))
  obtain ⟨f,mf,g,mg,ng,eq⟩ := return_ratio ha e φ ht p q hq gen
  apply bijective_of_ratio φ hp f g mf mg
  · rw [ratio_iff hq ng eq,hor_dy,hor_dy,zero_mul,mul_zero]
  · rw [ne_eq,ratio_iff hq ng eq,hor_dx,hor_dx]
    intro ec
    have hw : wronskian q p = 0 := by
      by_contra z
      apply hor_ne z
      unfold hor at *
      rw [wronskian,map_sub,map_mul,map_mul,mul_comm _ (aeval x (derivative p)),
        ec,mul_comm,sub_self]
    obtain ⟨c,rfl⟩ := wr_const hq hw
    apply ne
    rw [gen,adjoin_simple_eq_bot_iff]
    apply mem_bot.mpr
    refine ⟨RatFunc.C c,?_⟩
    have nz : emb (q.map C) ≠ 0 := emb_ne (Polynomial.map_ne_zero hq)
    unfold emb up rf at *
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_C,
      map_mul,mul_div_cancel_right₀ _ nz,RatFunc.algebraMap_C,RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]

/-- It suffices that some nonconstant element of the image be affine in y.
Neither generator needs to have low degree. -/
theorem low_vertical (φ : Plane K →ₐ[K] Plane K) (hp : IsPoissonEndomorphism φ)
    (t : Plane K) (ht : t ∈ φ.range) (h2 : pderiv j (pderiv j t) = 0)
    (hn : pderiv j t ≠ 0 ∨ pderiv i t ≠ 0) : Function.Bijective φ := by
  by_cases z : pderiv j t = 0
  · exact bijective_of_horizontal φ hp t ht z (hn.resolve_left (not_not.mpr z))
  obtain ⟨a,ea⟩ := horizontal h2
  change hor a = pderiv j t at ea
  have ha : a ≠ 0 := by intro r; apply z;rw [← ea,r,hor,map_zero]
  have h : pderiv j (t-hor a*y) = 0 := by
    rw [map_sub,MvPolynomial.pderiv_mul,hor_dy,MvPolynomial.pderiv_X_self,zero_mul,zero_add,
      mul_one,ea,sub_self]
  obtain ⟨b,hb⟩ := horizontal h
  change hor b = _ at hb
  exact linear_case φ hp ht ha (by rw [hb,add_sub_cancel]) ea.symm
end
end Keller

/- # Equivalence with a single nonconstant image witness -/
namespace Keller
open Arxiv.«math.0608009»
open MvPolynomial (pderiv)
variable {K : Type*} [Field K] [CharZero K]

theorem criterion (φ : Plane K →ₐ[K] Plane K) (hp : IsPoissonEndomorphism φ) :
    Function.Bijective φ ↔
      ∃ t ∈ φ.range, pderiv j (pderiv j t) = 0 ∧ (pderiv j t ≠ 0 ∨ pderiv i t ≠ 0) := by
  constructor
  · intro h
    exact ⟨y,h.surjective y,by simp [y],
      .inl (by rw [y,MvPolynomial.pderiv_X_self];exact one_ne_zero)⟩
  · rintro ⟨t,mt,h2,hn⟩
    exact low_vertical φ hp t mt h2 hn

/-- The single missing global existence assertion implies the exact one-pair conjecture. -/
theorem reduction (h : ∀ φ : Plane K →ₐ[K] Plane K, IsPoissonEndomorphism φ →
    ∃ t ∈ φ.range, pderiv j (pderiv j t) = 0 ∧ (pderiv j t ≠ 0 ∨ pderiv i t ≠ 0)) :
    PoissonConjectureFor K 1 := by
  intro φ hp
  exact (criterion φ hp).mpr (h φ hp)
end Keller
