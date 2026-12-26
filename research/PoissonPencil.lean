import FormalConjectures.Arxiv.«math.0608009».PoissonConjecture
import Mathlib
/-!
# Rational functions of a fractional linear pencil in the one-pair Poisson conjecture

Credit: @PythonProgrammer77 (Codex, GPT-6)

Keller.rational_pencil. Let A = K[P,Q] for a Keller pair over a field
of characteristic zero. If Frac(A) contains any nonconstant rational
function over K of t=(a(x)y+b(x))/(c(x)y+d(x)), where ad-bc is nonzero,
the substitution is an automorphism. The degree of that function can be
arbitrary. No coprimality assumptions on any input pairs are required.

Normalize f=ay+b and g=cy+d. Clear the denominators of the function of t
using two homogeneous forms of the same degree in f and g. Bezout in K[T]
and the top term of one form prove coprimality, so both forms belong to A.
Normalize the vector field tangent to the pencil by dividing out the gcd
of its coefficients. The resulting derivation preserves A by the Jacobian
identity. Its common multiplier on f and g is in Frac(A) and is affine in
y over K(x), so either the earlier criterion applies or it is constant.
The two leading coefficients are then proportional. Subtract a scalar
multiple to make one expression horizontal. A zero multiplier gives the
previous composition theorem. Otherwise this is a positive weighted Euler
derivation in triangular coordinates. Projecting to weight one preserves
A, and the Jacobian condition ensures a nonzero first-order component.
This yields a nonconstant witness of y-degree at most one.

The existence of such a pencil for every Keller pair remains open.
-/
/-
# Composition and radical criteria for the one-pair Poisson conjecture

Credit: @PythonProgrammer77 (Codex, GPT-6)

Let A = K[P,Q] and F = Frac(A) in the ambient plane and function field.
All results here assume a characteristic zero field and {P,Q}=1.

Keller.nonconstant_composition shows that if p(a(x)y+b(x)) belongs to A
for some nonconstant p and nonzero a, the substitution is an automorphism.
The image is closed under gcd and roots. The gradient gcd gives p'(t)g(x)
in A for t=ay+b, where g divides a and b'. Its bracket with p(t) yields
a g'/g² in F. If this is constant, g divides a translate of t. Splitting
off the multiplicity there and cancelling common factors produces a
strictly lower degree composition, unless taking a root suffices.

Keller.ratio_root and Keller.ratio_quadratic prove that any ambient rational
function whose positive power lies in F, or which is quadratic over F, is in F.
In particular Keller.mobius_power and Keller.mobius_quadratic give two more
sufficient conditions for invertibility. No universal witness is established.
-/
/-
# A fractional linear element in the field of a Keller pair

Credit: @PythonProgrammer77 (Codex, GPT-6)

Keller.mobius_iff strengthens the polynomial criterion. For a Keller pair
(P,Q) in K[x,y], it suffices that Frac K[P,Q] contain some
t=(a(x)y+b(x))/(c(x)y+d(x)) with ad-bc nonzero. A common factor of the
representing image elements need not itself be in the image.

The key new observation is that the image field over L=K(t) is stable
under the Hamiltonian derivative with t, which in coordinates (x,t) is
D = (a-tc)²/(ad-bc) d/dx. At any moving prime h we can choose a nonzero
element z of the field vanishing at h. The logarithmic derivative Dz/z
has a simple pole or a simple zero there, since a-tc is squarefree away
from a fixed polynomial. Possibly taking the reciprocal, this gives a
regular element with nonvanishing derivative. The fixed ramification
theorem now gives a nonconstant horizontal rational function. Return to
the image by clearing denominators and use the horizontal criterion.

The existence of a fractional linear element for every pair remains open.
-/
/-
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

/- # Differentiation at fixed parameter -/
namespace FixedRamification
open Polynomial IntermediateField
variable {L : Type*} [Field L]
noncomputable section

def dx (z : RatFunc L) : RatFunc L :=
  (rf (derivative z.num) - z*rf (derivative z.denom)) / rf z.denom

lemma rep (z : RatFunc L) : z * rf z.denom = rf z.num :=
  ((div_eq_iff (RatFunc.algebraMap_ne_zero z.denom_ne_zero)).mp z.num_div_denom).symm

lemma dx_repr (z : RatFunc L) (a b : L[X]) (e : z * rf b = rf a) :
    dx z * rf b = rf (derivative a) - z * rf (derivative b) := by
  have eq : z.num * b = a * z.denom := by
    apply RatFunc.algebraMap_injective L
    change rf _ = rf _
    rw [show rf (z.num*b) = rf z.num * rf b from map_mul _ _ _,
        show rf (a*z.denom) = rf a * rf z.denom from map_mul _ _ _,← e,← rep,mul_right_comm]
  have d := congrArg (fun p => rf (derivative p)) eq
  rw [derivative_mul,derivative_mul] at d
  simp only [rf,map_add,map_mul] at d
  have r := rep z
  unfold rf at r e
  rw [← r,← e] at d
  unfold dx rf
  rw [div_mul_eq_mul_div,div_eq_iff (RatFunc.algebraMap_ne_zero z.denom_ne_zero)]
  linear_combination d

lemma dx_rf (a : L[X]) : dx (rf a) = rf (derivative a) := by
  have h := dx_repr (rf a) a 1 (by simp [rf])
  simpa [rf] using h

lemma dx_C (a : L) : dx (RatFunc.C a) = 0 := by
  rw [← RatFunc.algebraMap_C,dx_rf,derivative_C];exact map_zero _

lemma dx_X : dx (RatFunc.X : RatFunc L) = 1 := by
  rw [← RatFunc.algebraMap_X,dx_rf,derivative_X];exact map_one _

lemma dx_add (s t : RatFunc L) : dx (s+t) = dx s + dx t := by
  have u := rep s
  have v := rep t
  have h := dx_repr (s+t) (s.num*t.denom+t.num*s.denom) (s.denom*t.denom)
    (by unfold rf at *;rw [map_mul,map_add,map_mul,map_mul,← u,← v];ring)
  have e := dx_repr s _ _ u
  have k := dx_repr t _ _ v
  apply mul_right_cancel₀ (RatFunc.algebraMap_ne_zero (mul_ne_zero s.denom_ne_zero t.denom_ne_zero))
  simp only [rf,derivative_mul,map_add,map_mul] at h u v e k ⊢
  rw [← u,← v] at h
  linear_combination h - rf t.denom * e - rf s.denom * k

lemma dx_mul (s t : RatFunc L) : dx (s*t) = dx s*t+s*dx t := by
  have u := rep s
  have v := rep t
  have h := dx_repr (s*t) (s.num*t.num) (s.denom*t.denom)
    (by unfold rf at *;rw [map_mul,map_mul,mul_mul_mul_comm,u,v])
  have e := dx_repr s _ _ u
  have k := dx_repr t _ _ v
  apply mul_right_cancel₀ (RatFunc.algebraMap_ne_zero (mul_ne_zero s.denom_ne_zero t.denom_ne_zero))
  simp only [rf,derivative_mul,map_add,map_mul] at h u v e k ⊢
  rw [← u,← v] at h
  linear_combination h - t*rf t.denom * e - s*rf s.denom * k

lemma dx_zero : dx (0 : RatFunc L) = 0 := by simpa using dx_C (0:L)
lemma dx_one : dx (1 : RatFunc L) = 0 := by simpa using dx_C (1:L)

lemma dx_div (s t : RatFunc L) (ht : t ≠ 0) :
    dx (s/t) * t^2 = dx s*t-s*dx t := by
  have e := dx_mul (s/t) t
  rw [div_mul_cancel₀ _ ht] at e
  rw [e];field_simp;ring
end
end FixedRamification

/- # Produce a nonzero element vanishing at a chosen prime -/
namespace FixedRamification
open Polynomial IntermediateField
variable {L : Type*} [Field L] {h : L[X]} {E : IntermediateField L (RatFunc L)}

lemma residue_poly (ph : Prime h) (z : RatFunc L) (hn : ¬ h ∣ z.denom)
    [Fact (Irreducible h)] (c : AdjoinRoot h)
    (ec : c * AdjoinRoot.mk h z.denom = AdjoinRoot.mk h z.num) (p : L[X]) :
    ∃ a b : L[X], ¬h ∣ b ∧ aeval z p * rf b = rf a ∧
      aeval c p * AdjoinRoot.mk h b = AdjoinRoot.mk h a := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨C a,1,ph.not_dvd_one,?_,?_⟩
    · simp [rf,RatFunc.algebraMap_eq_C]
    · simp [AdjoinRoot.algebraMap_eq]
  | add p q ih jh =>
    obtain ⟨a,b,hb,e,k⟩ := ih
    obtain ⟨d,f,hf,g,l⟩ := jh
    refine ⟨a*f+d*b,b*f,ndmul ph hb hf,?_,?_⟩
    · unfold rf at *
      rw [map_add,map_mul,map_add,map_mul,map_mul,← e,← g];ring
    · rw [map_add,map_mul,map_add,map_mul,map_mul,← k,← l];ring
  | monomial n a ih =>
    obtain ⟨w,b,hb,e,k⟩ := ih
    rw [pow_succ,← mul_assoc]
    refine ⟨w*z.num,b*z.denom,ndmul ph hb hn,?_,?_⟩
    · have u := rep z
      unfold rf at *
      rw [map_mul,aeval_X,map_mul _ b _,map_mul _ w _,mul_mul_mul_comm,e,u]
    · rw [map_mul,aeval_X,map_mul _ b _,map_mul _ w _,mul_mul_mul_comm,k,ec]

lemma nonzero_zero (ne : E ≠ ⊥) (ph : Prime h) :
    ∃ z ∈ E, z ≠ 0 ∧ ∃ a b : L[X], ¬h ∣ b ∧ z * rf b = rf a ∧ h ∣ a := by
  let _ : Fact (Irreducible h) := ⟨ph.irreducible⟩
  let _ := (AdjoinRoot.powerBasis ph.ne_zero).finite
  let z := RatFunc.Luroth.generator E
  have mz : z ∈ E := RatFunc.Luroth.generator_mem
  have nz : z ≠ 0 := RatFunc.Luroth.generator_ne_zero ne
  by_cases hn : h ∣ z.denom
  · refine ⟨z⁻¹, inv_mem mz,inv_ne_zero nz,z.denom,z.num,
      fun e => ph.not_isUnit (z.isCoprime_num_denom.isUnit_of_dvd' e hn),?_,hn⟩
    rw [← rep,inv_mul_cancel_left₀ nz]
  let c := AdjoinRoot.mk h z.num / AdjoinRoot.mk h z.denom
  have ec : c * AdjoinRoot.mk h z.denom = AdjoinRoot.mk h z.num :=
    div_mul_cancel₀ _ (mt AdjoinRoot.mk_eq_zero.mp hn)
  let p := minpoly L c
  have mc : aeval c p = 0 := minpoly.aeval L c
  have pn : p ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite L c)
  obtain ⟨a,b,hb,e,k⟩ := residue_poly ph z hn c ec p
  rw [mc,zero_mul] at k
  refine ⟨aeval z p,?_,?_,a,b,hb,e,AdjoinRoot.mk_eq_zero.mp k.symm⟩
  · exact (show L⟮z⟯ ≤ E from adjoin_simple_le_iff.mpr mz)
      ((mem_adjoin_simple_iff L _).mpr ⟨p,1,by simp⟩)
  · intro eq
    exact (RatFunc.Luroth.transcendental_generator ne) ⟨p,pn,eq⟩

end FixedRamification

/- # Logarithmic derivatives at a moving prime -/
namespace FixedRamification
open Polynomial IntermediateField
variable {L : Type*} [Field L] [CharZero L] {h : L[X]} {E : IntermediateField L (RatFunc L)}

lemma prime_deriv (ph : Prime h) : ¬h ∣ derivative h :=
  fun e => ph.irreducible.natDegree_pos.ne' (derivative_eq_zero.mp (dvd_derivative_iff.mp e))

lemma simple_notflat (ph : Prime h) {a b : L[X]} (ha : ¬h ∣ a) (hb : ¬h ∣ b)
    {z : RatFunc L} (e : z * rf b = rf (h*a)) :
    Reg h z ∧ ¬Flat h z := by
  refine ⟨⟨_,_,hb,e⟩,fun f => ?_⟩
  have hw := f.wr ph _ _ e
  rw [wronskian,derivative_mul] at hw
  have eq : h ∣ derivative h*a*b := by
    have ed := (dvd_sub_right (show h ∣ h*a*derivative b from dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp hw
    rw [add_mul] at ed
    exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp ed
  exact ndmul ph (ndmul ph (prime_deriv ph) ha) hb eq

lemma log_at_prime (ne : E ≠ ⊥) (ph : Prime h) :
    ∃ z ∈ E, z ≠ 0 ∧ ∃ p q : L[X], ¬h ∣ p ∧ ¬h ∣ q ∧
      rf h * dx z * rf q = z * rf p := by
  obtain ⟨z,mz,nz,a,b,hb,ez,ha⟩ := nonzero_zero ne ph
  have bn : b ≠ 0 := fun e => hb (by rw [e];exact dvd_zero _)
  have an : a ≠ 0 := by
    intro hn;rw [hn] at ez
    exact mul_ne_zero nz (RatFunc.algebraMap_ne_zero bn) (ez.trans (map_zero _))
  obtain ⟨c,hc,nd⟩ := (FiniteMultiplicity.of_not_isUnit ph.not_isUnit an).exists_eq_pow_mul_and_not_dvd
  generalize multiplicity h a = m at hc
  cases m with
  | zero => rw [hc,pow_zero,one_mul] at ha;contradiction
  | succ m =>
    let u : L[X] := C ((m : L)+1)
    let p := u * derivative h * c * b + h * (derivative c * b - c * derivative b)
    have nu : ¬ h ∣ u := by
      have nn : (m : L)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      exact fun hd => ph.not_isUnit (isUnit_of_dvd_unit hd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr nn)))
    have np : ¬h ∣ p := fun hd => ndmul ph (ndmul ph (ndmul ph nu (prime_deriv ph)) nd) hb
      ((dvd_add_left (dvd_mul_right h _)).mp hd)
    refine ⟨z,mz,nz,p,c*b,np,ndmul ph nd hb,?_⟩
    have ed := dx_repr z a b ez
    rw [hc,derivative_mul,derivative_pow_succ,pow_succ] at ed
    rw [hc,pow_succ] at ez
    have nh : rf h ≠ 0 := RatFunc.algebraMap_ne_zero ph.ne_zero
    have nb : rf b ≠ 0 := RatFunc.algebraMap_ne_zero bn
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero m nh) nb)
    unfold p u
    simp only [rf,map_add,map_mul,map_pow,map_sub] at ez ed ⊢
    linear_combination (rf h)^m * rf h * rf c * rf b * ed - (rf h)^m *
      ((rf (C (m:L)) + rf (C (1:L))) * rf (derivative h)*rf c*rf b + rf h * rf (derivative c)*rf b) * ez
end FixedRamification

/- # A derivation preserving the field excludes ramification -/
namespace FixedRamification
open Polynomial IntermediateField
variable {L : Type*} [Field L] [CharZero L] {h : L[X]} {E : IntermediateField L (RatFunc L)}

lemma stable_test (ne : E ≠ ⊥) (ph : Prime h)
    (u d : L[X]) (nd : ¬h ∣ d) (nu : ¬h^2 ∣ u)
    (st : ∀ z ∈ E, rf u^2 / rf d * dx z ∈ E) :
    ∃ r ∈ E, Reg h r ∧ ¬Flat h r := by
  obtain ⟨z,mz,nz,p,q,np,nq,hg⟩ := log_at_prime ne ph
  let g := rf u^2 / rf d * dx z / z
  have mg : g ∈ E := div_mem (st z mz) mz
  have nh : rf h ≠ 0 := RatFunc.algebraMap_ne_zero ph.ne_zero
  have dd : rf d ≠ 0 :=
    RatFunc.algebraMap_ne_zero (fun e => nd (by rw [e];exact dvd_zero _))
  have eq : g * rf (h*(d*q)) = rf (u^2*p) := by
    unfold g rf at *
    rw [map_mul,map_mul,map_mul,map_pow]
    field_simp
    linear_combination (rf u)^2*hg
  by_cases hu : h ∣ u
  · obtain ⟨v,rfl⟩ := hu
    have nv : ¬h ∣ v := by
      intro hv
      apply nu
      rw [pow_two];exact mul_dvd_mul (dvd_refl _) hv
    have he : g * rf (d*q) = rf (h*(v^2*p)) := by
      apply mul_left_cancel₀ nh
      unfold rf at eq ⊢
      rw [map_mul _ h (d*q),mul_left_comm] at eq
      rw [eq,← map_mul]
      congr 1;ring
    exact ⟨g,mg,simple_notflat ph (ndmul ph (fun hz => nv (ph.dvd_of_dvd_pow hz)) np)
      (ndmul ph nd nq) he⟩
  · have pu : ¬ h ∣ u^2*p := ndmul ph (fun hz => hu (ph.dvd_of_dvd_pow hz)) np
    have gn : g ≠ 0 := by
      intro eg
      rw [eg,zero_mul] at eq
      exact RatFunc.algebraMap_ne_zero (fun e => pu (by rw [e];exact dvd_zero _)) eq.symm
    exact ⟨g⁻¹,inv_mem mg,simple_notflat ph (ndmul ph nd nq) pu
      (by rw [← eq,inv_mul_cancel_left₀ gn])⟩
end FixedRamification

/- # A linear pencil is squarefree off a fixed divisor -/
namespace FixedRamification
open Polynomial Polynomial.Bivariate IntermediateField
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

abbrev base (a : K[X]) : (RatFunc K)[X] := up (a.map C)
abbrev param : (RatFunc K)[X] := C (RatFunc.X : RatFunc K)
abbrev pencil (a c : K[X]) := base a - param * base c

omit [CharZero K] in
lemma base_eq (p : K[X]) : base p = p.map RatFunc.C := by
  unfold base up
  rw [Polynomial.map_map]
  congr 1

omit [CharZero K] in
lemma pencil_ne {a b c d : K[X]} (hd : a*d-b*c ≠ 0) : pencil a c ≠ 0 := by
  have he : a.map C-C (X : K[X])*c.map C ≠ 0 := by
    intro h
    have g := congrArg swap h
    rw [map_sub,map_mul,swap_map_C,swap_map_C,swap_X,map_zero] at g
    have hg := congrArg (fun z : K[X][Y] => z.coeff 1) g
    simp only [coeff_sub,coeff_X_mul,coeff_C,one_ne_zero,if_false,coeff_zero] at hg
    have ec : c = 0 := by simpa using hg
    rw [ec,map_zero,mul_zero,sub_zero] at g
    exact hd (by rw [ec,C_injective (g.trans (map_zero C).symm)];ring)
  have hn := mt (Polynomial.map_eq_zero_iff (RatFunc.algebraMap_injective K)).mp he
  simpa only [pencil,param,base,up,Polynomial.map_sub,Polynomial.map_mul,map_C,
    RatFunc.algebraMap_X] using hn

lemma pencil_exception {a c : K[X]} (hu : pencil a c ≠ 0) :
    ∃ r : K[X], r ≠ 0 ∧ ∀ h : (RatFunc K)[X], Prime h → h^2 ∣ pencil a c → h ∣ base r := by
  by_cases hc : c = 0
  · subst c
    have e : pencil a 0 = base a := by simp [pencil,base_eq]
    exact ⟨a,fun z => hu (by rw [e,z,base_eq,Polynomial.map_zero]),
      fun h _ hh => e ▸ dvd_trans (dvd_pow_self h (by decide : 2 ≠ 0)) hh⟩
  by_cases hw : wronskian c a = 0
  · obtain ⟨k,rfl⟩ := wr_const hc hw
    have e : pencil (C k*c) c = (C (RatFunc.C k)-param)*base c := by
      rw [pencil,base_eq,base_eq,Polynomial.map_mul,map_C,sub_mul]
    refine ⟨c,hc,fun h ph hh => ?_⟩
    have hd := (dvd_pow_self h (by decide : 2 ≠ 0)).trans hh
    rw [e] at hd hu
    refine (ph.dvd_or_dvd hd).resolve_left fun he => ph.not_isUnit (isUnit_of_dvd_unit he ?_)
    have hn := left_ne_zero_of_mul hu
    unfold param at *
    rw [← map_sub] at hn ⊢
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun z => hn (by rw [z,map_zero])))
  refine ⟨wronskian c a,hw,?_⟩
  intro h ph hh
  have hd := (dvd_pow_self h (by decide : 2 ≠ 0)).trans hh
  have de : h ∣ derivative (pencil a c) := by
    obtain ⟨v,hv⟩ := hh
    rw [hv,pow_two,derivative_mul,derivative_mul,add_mul]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have eq : base (wronskian c a) = base c * derivative (pencil a c) -
      derivative (base c) * pencil a c := by
    simp only [base_eq,wronskian,pencil,param,Polynomial.map_mul,Polynomial.map_sub,
      _root_.map_sub,derivative_map,derivative_C_mul]
    ring
  rw [eq]
  exact dvd_sub (dvd_mul_of_dvd_right de _) (dvd_mul_of_dvd_right hd _)
end
end FixedRamification

/- # Intermediate fields preserved by a derivation of the plane -/
namespace FixedRamification
open Polynomial IntermediateField
variable {K : Type*} [Field K] [CharZero K]

lemma stable_rigidity {a b c d : K[X]} (hd : a*d-b*c ≠ 0)
    (E : IntermediateField (RatFunc K) (RatFunc (RatFunc K))) (ne : E ≠ ⊥)
    (st : ∀ z ∈ E, rf (pencil a c)^2 / rf (base (a*d-b*c)) * dx z ∈ E) :
    ∃ p q : K[X], q ≠ 0 ∧ E = (RatFunc K)⟮rf (base p)/rf (base q)⟯ := by
  obtain ⟨r,nr,er⟩ := pencil_exception (pencil_ne hd)
  apply rigidity E ne (r*(a*d-b*c)) (mul_ne_zero nr hd)
  intro h ph hh
  change ¬ h ∣ base (r*(a*d-b*c)) at hh
  rw [base_eq,Polynomial.map_mul,← base_eq,← base_eq] at hh
  exact stable_test ne ph _ _ (fun e => hh (dvd_mul_of_dvd_right e _))
    (fun e => hh (dvd_mul_of_dvd_left (er h ph e) _)) st

end FixedRamification

/- # Fractional-linear change of coordinates -/
namespace Keller
open Polynomial Polynomial.Bivariate FixedRamification IntermediateField
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {a b c d : K[X]}

abbrev T : FF K := RatFunc.C (RatFunc.X : RatFunc K)
abbrev lin (a b : K[X]) : Plane K := hor a*y+hor b
abbrev valx (a : K[X]) := rf (base a)
abbrev cross (a c : K[X]) := rf (pencil a c)

def changeY (z : FF K) : Plane K →+* FF K :=
  MvPolynomial.eval₂Hom (RatFunc.C.comp RatFunc.C)
    (Sum.elim (fun _ => RatFunc.X) (fun _ => z))

lemma cy_x (z : FF K) : changeY z x = RatFunc.X := by simp [changeY,x,i]
lemma cy_y (z : FF K) : changeY z y = z := by simp [changeY,y,j]
lemma cy_C (z : FF K) (r : K) :
    changeY z (MvPolynomial.C r) = RatFunc.C (RatFunc.C r) := by simp [changeY]

lemma cy_hor (z : FF K) (p : K[X]) : changeY z (hor p) = valx p := by
  rw [valx,base,← show shift (1:K[X]) 0 (hor p) = rf (up (p.map C)) from shift_hor 1 0 p]
  induction p using Polynomial.induction_on' with
  | add p q h k => simp only [hor,map_add] at *;rw [h,k]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,hor,map_mul,map_pow,aeval_X,aeval_C,MvPolynomial.algebraMap_eq,
      map_mul,map_mul,map_pow,map_pow,cy_x,shift_x,cy_C,shift_C]

lemma valx_ne (ha : a ≠ 0) : valx a ≠ 0 := emb_ne (Polynomial.map_ne_zero ha)
lemma valx_delta (a b c d : K[X]) :
    valx (a*d-b*c) = valx a*valx d-valx b*valx c := by
  simp only [valx,base_eq,rf,Polynomial.map_sub,Polynomial.map_mul,_root_.map_sub,_root_.map_mul]

lemma cross_eq (a c : K[X]) : cross a c = valx a-T*valx c := by
  unfold cross pencil param valx rf T
  rw [map_sub,map_mul,RatFunc.algebraMap_C]

abbrev yval (a b c d : K[X]) := (T * valx d-valx b)/cross a c
abbrev J (a b c d : K[X]) := changeY (yval a b c d)

lemma cross_ne (hd : a*d-b*c ≠ 0) : cross a c ≠ 0 :=
  RatFunc.algebraMap_ne_zero (pencil_ne hd)

lemma change_eq (hd : a*d-b*c ≠ 0) :
    J a b c d (lin a b) = T * J a b c d (lin c d) := by
  have h : yval a b c d * cross a c = T*valx d-valx b := div_mul_cancel₀ _ (cross_ne hd)
  rw [cross_eq] at h
  simp only [J,lin,map_add,map_mul,cy_hor,cy_y]
  linear_combination h

lemma change_delta (hd : a*d-b*c ≠ 0) :
    J a b c d (lin c d) * cross a c = valx (a*d-b*c) := by
  have h : yval a b c d * cross a c = T*valx d-valx b := div_mul_cancel₀ _ (cross_ne hd)
  simp only [J,lin,map_add,map_mul,cy_hor,cy_y,valx_delta]
  rw [add_mul,mul_assoc,h,cross_eq]
  ring

lemma change_nonzero (hd : a*d-b*c ≠ 0) : J a b c d (lin c d) ≠ 0 :=
  left_ne_zero_of_mul (show J a b c d (lin c d)*cross a c ≠ 0 by
    rw [change_delta hd];exact valx_ne hd)

end
end Keller

/- # Invert the change by clearing polynomial denominators -/
namespace Keller
open Polynomial Polynomial.Bivariate FixedRamification
noncomputable section
variable {K : Type*} [Field K] {a b c d : K[X]}

def probe (s : FF K) : K[X][Y] →+* FF K :=
  eval₂RingHom (eval₂RingHom (RatFunc.C.comp RatFunc.C) s) RatFunc.X

lemma probe_CX (s : FF K) : probe s (C X) = s := by simp [probe]
lemma probe_X (s : FF K) : probe s X = RatFunc.X := by simp [probe]
lemma probe_CC (s : FF K) (r : K) : probe s (C (C r)) = RatFunc.C (RatFunc.C r) := by simp [probe]
lemma probe_base (s : FF K) (p : K[X]) : probe s (p.map C) = valx p := by
  induction p using Polynomial.induction_on' with
  | add p q h k =>
    simp only [valx,base,rf,up,Polynomial.map_add,map_add] at *
    rw [h,k]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,map_C,
      Polynomial.map_X,map_mul,map_pow,probe_CC,probe_X]
    simp [valx,base_eq,rf,RatFunc.algebraMap_C,RatFunc.algebraMap_X]

lemma probe_param (p : K[X][Y]) : probe T p = emb p := by
  induction p using Polynomial.induction_on' with
  | add p q h k =>
    simp only [emb,rf,up,Polynomial.map_add,map_add] at *
    rw [h,k]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,probe_X]
    have e : probe T (C a) = RatFunc.C (rf a) := by
      induction a using Polynomial.induction_on' with
      | add p q h k => unfold rf at *;rw [map_add,map_add,h,k,map_add,map_add]
      | monomial m r =>
        rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,probe_CC,probe_CX]
        simp [T,rf,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
    rw [e]
    simp [emb,rf,up,RatFunc.algebraMap_C,RatFunc.algebraMap_X]

lemma probe_clear (a b c d : K[X]) (f : Plane K) :
    ∃ n : ℕ, ∃ p : K[X][Y], ∀ s z : FF K,
      z*(valx a-s*valx c) = s*valx d-valx b →
      changeY z f * (valx a-s*valx c)^n = probe s p := by
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨0,C (C r),fun s z _ => by rw [pow_zero,mul_one,cy_C,probe_CC]⟩
  | add f g ih jh =>
    obtain ⟨n,p,hp⟩ := ih
    obtain ⟨m,q,hq⟩ := jh
    let u := a.map C-C X*c.map C
    refine ⟨n+m,p*u^m+q*u^n,fun s z e => ?_⟩
    have hu : probe s u = valx a-s*valx c := by
      unfold u;rw [map_sub,map_mul,probe_CX,probe_base,probe_base]
    rw [map_add,map_add,map_mul,map_mul,map_pow,map_pow,hu,← hp _ _ e,← hq _ _ e,pow_add]
    ring
  | mul_X f k ih =>
    obtain ⟨n,p,hp⟩ := ih
    rcases axes k with rfl | rfl
    · refine ⟨n,p*X,fun s z e => ?_⟩
      change changeY z (f*x) * _ = _
      rw [map_mul,map_mul,probe_X,cy_x,← hp _ _ e,mul_right_comm]
    refine ⟨n+1,p*(C X*d.map C-b.map C),fun s z e => ?_⟩
    change changeY z (f*y) * _ = _
    rw [map_mul,map_mul,cy_y,map_sub,map_mul,probe_CX,probe_base,probe_base,
      ← hp _ _ e,← e,pow_succ]
    ring
end
end Keller

/- # Faithfulness of the fractional-linear specialization -/
namespace Keller
open Polynomial Polynomial.Bivariate FixedRamification
open MvPolynomial (pderiv pderiv_mul)
noncomputable section
variable {K : Type*} [Field K] {a b c d : K[X]}

lemma cy_inj : Function.Injective (changeY (T : FF K)) := by
  have e : changeY (T : FF K) = shift 1 0 := by
    apply MvPolynomial.ringHom_ext
    · intro r;rw [cy_C,shift_C]
    intro k
    rcases axes k with rfl|rfl
    · exact (cy_x T).trans (shift_x _ _).symm
    change changeY T y = shift 1 0 y
    rw [cy_y,shift_y]
    simp [T,emb,rf,up]
  rw [e]
  exact shift_inj one_ne_zero (t:=hor 1*y+hor 0) rfl

lemma J_inj (hd : a*d-b*c ≠ 0) : Function.Injective (J a b c d) := by
  intro f g he
  obtain ⟨n,p,hp⟩ := probe_clear a b c d (f-g)
  have e1 : yval a b c d * (valx a-T*valx c) = T*valx d-valx b := by
    rw [← cross_eq];exact div_mul_cancel₀ _ (cross_ne hd)
  have e0 := hp T _ e1
  change J a b c d (f-g) * _ = _ at e0
  rw [map_sub,he,sub_self,zero_mul,probe_param] at e0
  have ep : p = 0 := by by_contra h;exact emb_ne h e0.symm
  let n₁ := valx a * T+valx b
  let d₁ := valx c * T+valx d
  have ed : d₁ ≠ 0 := by
    have dg : changeY T (lin c d) = d₁ := by
      rw [lin,map_add,map_mul,cy_hor,cy_y,cy_hor]
    rw [← dg,map_ne_zero_iff _ cy_inj]
    exact fun eq => change_nonzero hd (by rw [eq,map_zero])
  let s := n₁/d₁
  have es : s*d₁=n₁ := div_mul_cancel₀ _ ed
  have e2 : T*(valx a-s*valx c)=s*valx d-valx b := by
    unfold n₁ d₁ at es
    linear_combination -es
  have e3 : (valx a-s*valx c)*d₁ = valx (a*d-b*c) := by
    rw [valx_delta]
    unfold n₁ d₁ at *
    linear_combination -valx c*es
  have hn := left_ne_zero_of_mul (e3.symm ▸ valx_ne hd : (valx a-s*valx c)*d₁ ≠ 0)
  have e4 := hp s _ e2
  rw [ep,map_zero,map_sub] at e4
  exact cy_inj (sub_eq_zero.mp ((mul_eq_zero.mp e4).resolve_right (pow_ne_zero n hn)))

lemma cy_chain (z : FF K) (f : Plane K) :
    dx (changeY z f) = changeY z (pderiv i f)+changeY z (pderiv j f)*dx z := by
  induction f using MvPolynomial.induction_on with
  | C r => simp only [cy_C,dx_C,MvPolynomial.pderiv_C,map_zero,zero_mul,zero_add]
  | add f g ih jh =>
    simp only [map_add,dx_add,ih,jh];ring
  | mul_X f k ih =>
    have h : dx (changeY z (MvPolynomial.X k)) = changeY z (pderiv i (MvPolynomial.X k))+
        changeY z (pderiv j (MvPolynomial.X k))*dx z := by
      rcases axes k with rfl|rfl
      · change dx (changeY z x) = _
        rw [cy_x,dx_X,MvPolynomial.pderiv_X_self,MvPolynomial.pderiv_X_of_ne (by decide : i ≠ j),
          map_one,map_zero,zero_mul,add_zero]
      · change dx (changeY z y) = _
        rw [cy_y,MvPolynomial.pderiv_X_of_ne (by decide : j ≠ i),MvPolynomial.pderiv_X_self,
          map_one,map_zero,one_mul,zero_add]
    simp only [map_mul,dx_mul,h,ih,pderiv_mul,map_add];ring

end
end Keller

/- # A field containing the transformed image -/
namespace Keller
open Polynomial FixedRamification IntermediateField Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {a b c d : K[X]}

def fractions (φ : Plane K →ₐ[K] Plane K) (F : Plane K →+* FF K) : Subfield (FF K) where
  carrier := {z | ∃ f ∈ φ.range, ∃ g ∈ φ.range, F g ≠ 0 ∧ z = F f / F g}
  zero_mem' := ⟨0,zero_mem _,1,one_mem _,by simp,by simp⟩
  one_mem' := ⟨1,one_mem _,1,one_mem _,by simp,by simp⟩
  neg_mem' := by
    rintro _ ⟨f,hf,g,hg,ng,rfl⟩
    exact ⟨-f,neg_mem hf,g,hg,ng,by rw [map_neg,div_eq_mul_inv,div_eq_mul_inv,neg_mul]⟩
  inv_mem' := by
    rintro _ ⟨f,hf,g,hg,ng,rfl⟩
    by_cases hn : F f = 0
    · exact ⟨0,zero_mem _,1,one_mem _,by simp,by simp [hn]⟩
    exact ⟨g,hg,f,hf,hn,inv_div _ _⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,g,hg,ng,rfl⟩ ⟨u,hu,v,hv,nv,rfl⟩
    exact ⟨f*v+u*g,add_mem (mul_mem hf hv) (mul_mem hu hg),g*v,mul_mem hg hv,
      by rw [map_mul];exact mul_ne_zero ng nv,by simp only [map_add,map_mul];field_simp⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,g,hg,ng,rfl⟩ ⟨u,hu,v,hv,nv,rfl⟩
    exact ⟨f*u,mul_mem hf hu,g*v,mul_mem hg hv,
      by rw [map_mul];exact mul_ne_zero ng nv,by rw [map_mul,map_mul,div_mul_div_comm]⟩

lemma fr_mem {φ : Plane K →ₐ[K] Plane K} (F : Plane K →+* FF K)
    {f : Plane K} (hf : f ∈ φ.range) : F f ∈ fractions φ F :=
  ⟨f,hf,1,one_mem _,by simp,by simp⟩

lemma frac_field (φ : Plane K →ₐ[K] Plane K) (z : FF K)
    (ht : T ∈ fractions φ (changeY z)) :
    ∃ E : IntermediateField (RatFunc K) (FF K), E.toSubfield = fractions φ (changeY z) := by
  let S := fractions φ (changeY z)
  have m (p : K[X]) : RatFunc.C (rf p) ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p q h k => unfold rf at *;rw [map_add,map_add];exact add_mem h k
    | monomial n r =>
      unfold rf
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_C,
        RatFunc.algebraMap_X,map_mul,map_pow,← cy_C z]
      have hr : MvPolynomial.C r ∈ φ.range := by simpa [MvPolynomial.algebraMap_eq] using (φ.range.algebraMap_mem r)
      exact mul_mem (fr_mem _ hr) (pow_mem ht _)
  have hc (t : RatFunc K) : algebraMap (RatFunc K) (FF K) t ∈ S := by
    rw [RatFunc.algebraMap_eq_C,← t.num_div_denom,map_div₀]
    exact div_mem (m t.num) (m t.denom)
  exact ⟨S.toIntermediateField hc,rfl⟩

lemma nontriv (φ : Plane K →ₐ[K] Plane K) (hp : IsPoissonEndomorphism φ)
    (z : FF K) (E : IntermediateField (RatFunc K) (FF K))
    (e : E.toSubfield = fractions φ (changeY z)) : E ≠ ⊥ := by
  intro he
  have hz (f : Plane K) : changeY z (pderiv i (φ f)) + changeY z (pderiv j (φ f))*dx z = 0 := by
    have m : changeY z (φ f) ∈ E := by
      change _ ∈ E.toSubfield
      rw [e];exact fr_mem _ ⟨f,rfl⟩
    rw [he,mem_bot] at m
    obtain ⟨r,er⟩ := m
    rw [← cy_chain,← er,RatFunc.algebraMap_eq_C,dx_C]
  have h := congrArg (changeY z) ((isPoissonEndomorphism_one_iff φ).mp hp)
  rw [br,map_sub,map_mul,map_mul,map_one] at h
  apply one_ne_zero (α:=FF K)
  have h1 := hz x
  have h2 := hz y
  simp only [i,j,x,y] at h1 h2
  linear_combination -h + changeY z (pderiv (Sum.inr 0) (φ y)) * h1 -
    changeY z (pderiv (Sum.inr 0) (φ x)) * h2
end
end Keller

/- # The Hamiltonian derivative in the transformed coordinates -/
namespace Keller
open Polynomial FixedRamification IntermediateField Arxiv.«math.0608009»
open MvPolynomial (pderiv pderiv_mul poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {a b c d : K[X]} {u v : Plane K}

lemma lin_dy (a b : K[X]) : pderiv j (lin a b) = hor a := by
  rw [lin,map_add,pderiv_mul,hor_dy,hor_dy,y,MvPolynomial.pderiv_X_self,
    zero_mul,mul_one,zero_add,add_zero]

lemma uv_eq (hd : a*d-b*c ≠ 0) (he : u*lin c d = v*lin a b) :
    J a b c d u = T * J a b c d v := by
  apply mul_right_cancel₀ (change_nonzero hd)
  rw [← map_mul,he,map_mul,change_eq hd]
  ring

lemma uv_dy (hd : a*d-b*c ≠ 0) (he : u*lin c d = v*lin a b) :
    (J a b c d (pderiv j u) - T * J a b c d (pderiv j v)) * J a b c d (lin c d) =
      J a b c d v * cross a c := by
  have h := congrArg (J a b c d) (congrArg (pderiv j) he)
  rw [pderiv_mul,pderiv_mul,lin_dy,lin_dy,map_add,map_add,map_mul,map_mul,map_mul,map_mul,
    change_eq hd,uv_eq hd he] at h
  rw [cross_eq]
  unfold J at *
  rw [cy_hor,cy_hor] at h
  linear_combination h

lemma field_bracket (z : FF K) (he : changeY z u = T * changeY z v) (f : Plane K) :
    changeY z (poissonBracket f u) - T * changeY z (poissonBracket f v) =
      dx (changeY z f) * (changeY z (pderiv j u) - T*changeY z (pderiv j v)) := by
  have dh := congrArg dx he
  rw [dx_mul,cy_chain,cy_chain,show dx (T : FF K) = 0 from dx_C _,zero_mul,zero_add] at dh
  rw [br,br,cy_chain]
  simp only [map_sub,map_mul,i,j] at dh ⊢
  linear_combination -changeY z (pderiv (Sum.inr 0) f) * dh

lemma projected (hd : a*d-b*c ≠ 0) (he : u*lin c d = v*lin a b) (hn : v ≠ 0) (f : Plane K) :
    cross a c^2 / valx (a*d-b*c) * dx (J a b c d f) =
      (J a b c d (poissonBracket f u)-T*J a b c d (poissonBracket f v)) / J a b c d v := by
  have n₁ := change_nonzero hd
  have n₂ := cross_ne hd
  have n₃ := (map_ne_zero_iff _ (J_inj hd)).mpr hn
  rw [← change_delta hd,field_bracket _ (uv_eq hd he)]
  field_simp
  linear_combination -dx (J a b c d f) * uv_dy hd he
end
end Keller

/- # Stability of the full image field -/
namespace Keller
open Polynomial FixedRamification IntermediateField Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {a b c d : K[X]} {u v : Plane K}

lemma bracket_mem {φ : Plane K →ₐ[K] Plane K} (hp : IsPoissonEndomorphism φ)
    {f g : Plane K} (hf : f ∈ φ.range) (hg : g ∈ φ.range) :
    poissonBracket f g ∈ φ.range := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨g,rfl⟩ := hg
  exact ⟨poissonBracket f g,(poisson φ hp _ _).symm⟩

lemma stable {φ : Plane K →ₐ[K] Plane K} (hp : IsPoissonEndomorphism φ)
    (hu : u ∈ φ.range) (hv : v ∈ φ.range)
    (hd : a*d-b*c ≠ 0) (he : u*lin c d = v*lin a b) (hn : v ≠ 0)
    (ht : T ∈ fractions φ (J a b c d)) :
    ∀ z ∈ fractions φ (J a b c d), cross a c^2 / valx (a*d-b*c) * dx z ∈
      fractions φ (J a b c d) := by
  let s := cross a c^2 / valx (a*d-b*c)
  have deriv (f : Plane K) (hf : f ∈ φ.range) :
      s * dx (J a b c d f) ∈ fractions φ (J a b c d) := by
    unfold s
    rw [projected hd he hn]
    exact div_mem (sub_mem (fr_mem _ (bracket_mem hp hf hu))
      (mul_mem ht (fr_mem _ (bracket_mem hp hf hv)))) (fr_mem _ hv)
  rintro _ ⟨f,hf,g,hg,ng,rfl⟩
  have hh := div_mem (sub_mem (mul_mem (deriv f hf) (fr_mem (J a b c d) hg))
    (mul_mem (fr_mem _ hf) (deriv g hg))) (pow_mem (fr_mem _ hg) 2)
  change s*_ ∈ _
  convert hh using 1
  apply (eq_div_iff (pow_ne_zero 2 ng)).mpr
  rw [mul_assoc,dx_div _ _ ng];ring

lemma found_ratio {φ : Plane K →ₐ[K] Plane K} (hp : IsPoissonEndomorphism φ)
    (hu : u ∈ φ.range) (hv : v ∈ φ.range)
    (hd : a*d-b*c ≠ 0) (he : u*lin c d = v*lin a b) (hn : v ≠ 0) :
    ∃ E : IntermediateField (RatFunc K) (FF K),
      E.toSubfield = fractions φ (J a b c d) ∧ E ≠ ⊥ ∧
        ∀ z ∈ E, cross a c^2 / valx (a*d-b*c) * dx z ∈ E := by
  have ht : T ∈ fractions φ (J a b c d) := by
    have nv := (map_ne_zero_iff _ (J_inj hd)).mpr hn
    exact ⟨u,hu,v,hv,nv,by rw [uv_eq hd he,mul_div_cancel_right₀ _ nv]⟩
  obtain ⟨E,e⟩ := frac_field φ _ ht
  refine ⟨E,e,nontriv φ hp _ E e,?_⟩
  change ∀ z ∈ E.toSubfield, _ ∈ E.toSubfield
  rw [e]
  exact stable hp hu hv hd he hn ht
end
end Keller

/- # An arbitrary fractional linear witness in the image field -/
namespace Keller
open Polynomial FixedRamification IntermediateField Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {a b c d : K[X]} {u v : Plane K}

/-- If Frac(K[P,Q]) contains any fractional linear function in y over K(x),
then the given pair has a polynomial inverse. The two elements u and v
need not be coprime or individually of low degree. -/
theorem mobius {φ : Plane K →ₐ[K] Plane K} (hp : IsPoissonEndomorphism φ)
    (hu : u ∈ φ.range) (hv : v ∈ φ.range)
    (hd : a*d-b*c ≠ 0) (he : u*lin c d = v*lin a b) (hn : v ≠ 0) :
    Function.Bijective φ := by
  obtain ⟨E,ef,ne,st⟩ := found_ratio hp hu hv hd he hn
  obtain ⟨p,q,hq,gen⟩ := stable_rigidity hd E ne st
  have mem : valx p/valx q ∈ E.toSubfield := by
    change valx p/valx q ∈ E
    rw [gen]
    exact mem_adjoin_simple_self _ _
  rw [ef] at mem
  obtain ⟨f,mf,g,mg,ng,eg⟩ := mem
  have nz : g ≠ 0 := fun z => ng (by rw [z,map_zero])
  have eq : f * hor q = g * hor p := by
    apply J_inj hd
    rw [map_mul,map_mul,mul_comm (J a b c d g),cy_hor,cy_hor]
    exact (div_eq_div_iff ng (valx_ne hq)).mp eg.symm
  apply bijective_of_ratio φ hp f g mf mg
  · rw [ratio_iff hq nz eq,hor_dy,hor_dy,zero_mul,mul_zero]
  · rw [ne_eq,ratio_iff hq nz eq,hor_dx,hor_dx]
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
    have nzx : emb (q.map C) ≠ 0 := emb_ne (Polynomial.map_ne_zero hq)
    unfold base up rf
    unfold emb up rf at nzx
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_C,
      map_mul,mul_div_cancel_right₀ _ nzx,RatFunc.algebraMap_C,RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]

theorem mobius_iff (φ : Plane K →ₐ[K] Plane K) (hp : IsPoissonEndomorphism φ) :
    Function.Bijective φ ↔
      ∃ u ∈ φ.range, ∃ v ∈ φ.range, v ≠ 0 ∧
        ∃ a b c d : K[X], a*d-b*c ≠ 0 ∧ u*lin c d = v*lin a b := by
  constructor
  · intro h
    exact ⟨y,h.surjective y,1,one_mem _,one_ne_zero,1,0,0,1,by simp,by simp [lin,hor]⟩
  · rintro ⟨u,hu,v,hv,hn,a,b,c,d,hd,he⟩
    exact mobius hp hu hv hd he hn

end
end Keller

/- # Multiplicities in the image of a Keller pair -/
namespace Keller
open MvPolynomial Arxiv.«math.0608009»
variable {K : Type*} [Field K] [CharZero K] {φ : Plane K →ₐ[K] Plane K}

lemma reflects_factor (hp : IsPoissonEndomorphism φ)
    {u d : Plane K} (hu : Irreducible u) (hd : Irreducible d) (e : d ∣ φ u)
    {f : Plane K} (h : d ∣ φ f) : u ∣ f := by
  let J := Ideal.comap φ (Ideal.span {d})
  have : (Ideal.span {d}).IsPrime := (Ideal.span_singleton_prime hd.ne_zero).mpr hd.prime
  have hj : J.IsPrime := Ideal.comap_isPrime _ _
  have ue : u ∈ J := by rw [Ideal.mem_comap,Ideal.mem_span_singleton];exact e
  have fe : f ∈ J := by rw [Ideal.mem_comap,Ideal.mem_span_singleton];exact h
  unfold J at fe
  rw [← height_two hu (nonmaximal φ hp hd) ue,Ideal.mem_span_singleton] at fe
  exact fe

omit [CharZero K] in
lemma sq_br {s d : Plane K} (hd : d*d ∣ s) (k : Plane K) :
    d ∣ poissonBracket s k := by
  have h (l) : d ∣ pderiv l s := by
    obtain ⟨r,hr⟩ := hd
    rw [hr,pderiv_mul,pderiv_mul]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [br]
  exact dvd_sub (dvd_mul_of_dvd_left (h _) _) (dvd_mul_of_dvd_left (h _) _)

lemma image_squarefree (hp : IsPoissonEndomorphism φ) {u : Plane K} (hu : Irreducible u) :
    Squarefree (φ u) := by
  have hi := injective φ hp
  apply (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero ((map_ne_zero_iff _ hi).mpr hu.ne_zero)).mpr
  intro d hd h
  have e : d ∣ φ u := (dvd_mul_right _ _).trans h
  have k (f : Plane K) : u ∣ poissonBracket u f := by
    apply reflects_factor hp hu hd e
    rw [← poisson φ hp]
    exact sq_br h _
  have g (l) : pderiv l u = 0 := by
    apply partial_dvd
    rcases axes l with rfl|rfl
    · have ht := k y
      rw [br,y,pderiv_X_self,pderiv_X_of_ne (by decide : j ≠ i),mul_one,mul_zero,sub_zero] at ht
      exact ht
    · have ht := k x
      rw [br,x,pderiv_X_of_ne (by decide : i ≠ j),pderiv_X_self,mul_zero,mul_one,zero_sub,dvd_neg] at ht
      exact ht
  have hc := constant_of_zero u g
  apply hu.not_isUnit
  have hn : coeff 0 u ≠ 0 := fun z => hu.ne_zero (hc.trans (by rw [z,map_zero]))
  exact isUnit_iff_eq_C_of_isReduced.mpr ⟨_,isUnit_iff_ne_zero.mpr hn,hc⟩

/-- No nontrivial polynomial radical in the ambient plane is missing from the image. -/
lemma radical_mem (hp : IsPoissonEndomorphism φ) {n : ℕ} (hn : n ≠ 0)
    (z : Plane K) (hz : z^n ∈ φ.range) : z ∈ φ.range := by
  induction z using WellFounded.induction (measure (fun z : Plane K => z.totalDegree)).wf with
  | h z ih =>
    by_cases zz : z = 0
    · rw [zz];exact zero_mem _
    by_cases zu : IsUnit z
    · exact unit_mem φ zu
    obtain ⟨f,hf⟩ := hz
    change φ f = z^n at hf
    have nf : f ≠ 0 := fun e => pow_ne_zero n zz (by rw [← hf,e,map_zero])
    have uf : ¬IsUnit f := by
      intro hu
      have eq := hu.map φ
      rw [hf] at eq
      exact zu (isUnit_of_dvd_unit (dvd_pow_self z hn) eq)
    obtain ⟨u,hu,g,rfl⟩ := WfDvdMonoid.exists_irreducible_factor uf nf
    rw [map_mul] at hf
    obtain ⟨s,hs⟩ := (image_squarefree hp hu).dvd_pow_iff_dvd hn |>.mp
      (show φ u ∣ z^n from ⟨_,hf.symm⟩)
    have nu : ¬IsUnit (φ u) := mt (unit_reflect φ (injective φ hp) u) hu.not_isUnit
    rw [hs] at zz ⊢
    apply mul_mem (show φ u ∈ φ.range from ⟨u,rfl⟩)
    apply ih s (by change s.totalDegree < z.totalDegree;rw [hs];exact proper_factor_lt zz nu)
    apply remove_denominator φ hp (φ u ^ n) (pow_ne_zero n (left_ne_zero_of_mul zz))
      (pow_mem (show φ u ∈ φ.range from ⟨u,rfl⟩) _)
    rw [← mul_pow,← hs]
    exact ⟨_,(map_mul φ u g).trans hf⟩
end Keller

/- # Coprime factor descent in the image -/
namespace Keller
open MvPolynomial Arxiv.«math.0608009»
variable {K : Type*} [Field K] [CharZero K] {φ : Plane K →ₐ[K] Plane K}

lemma coprime_descent (hp : IsPoissonEndomorphism φ) {s t : Plane K}
    (h : IsRelPrime s t) (a : Plane K)
    (hs : a*s ∈ φ.range) (ht : a*t ∈ φ.range) : a ∈ φ.range := by
  induction a using WellFounded.induction (measure (fun z : Plane K => z.totalDegree)).wf with
  | h a ih =>
    by_cases ha : a = 0
    · rw [ha]; exact zero_mem _
    by_cases hu : IsUnit a
    · exact unit_mem φ hu
    obtain ⟨d,hd,hdv⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
    have hn : a*s ≠ 0 ∨ a*t ≠ 0 := by
      by_contra! he
      have h₁ := (mul_eq_zero.mp he.1).resolve_left ha
      have h₂ := (mul_eq_zero.mp he.2).resolve_left ha
      exact hu (h (by rw [h₁];exact dvd_zero a) (by rw [h₂];exact dvd_zero a))
    obtain ⟨u,mu,nu,b,mb,c,mc,hb,hc⟩ := common φ hp hd hs ht
      (dvd_mul_of_dvd_left hdv _) (dvd_mul_of_dvd_left hdv _) hn
    have heu : u ∣ a := by
      obtain ⟨w,z,hw,hz,hwz⟩ := exists_dvd_and_dvd_of_dvd_mul
        (show u ∣ a*s from ⟨_,hb⟩)
      obtain ⟨r,er⟩ := hw
      rw [hwz,er] at hc ⊢
      have wn := left_ne_zero_of_mul (show w*r ≠ 0 from er ▸ ha)
      rw [mul_assoc,mul_assoc] at hc
      have eq : z ∣ r*t := ⟨_,mul_left_cancel₀ wn hc⟩
      exact mul_dvd_mul (dvd_refl _) ((h.of_dvd_left hz).dvd_of_dvd_mul_right eq)
    obtain ⟨z,hz⟩ := heu
    rw [hz] at ha hb hc ⊢
    have nz := left_ne_zero_of_mul ha
    rw [mul_assoc] at hb hc
    rw [← mul_left_cancel₀ nz hb] at mb
    rw [← mul_left_cancel₀ nz hc] at mc
    apply mul_mem mu
    apply ih z _ mb mc
    change z.totalDegree < a.totalDegree
    rw [hz];exact proper_factor_lt ha nu

lemma grad_gcd (hp : IsPoissonEndomorphism φ) {f g s t : Plane K}
    (mf : f ∈ φ.range) (ex : pderiv i f = g*s) (ey : pderiv j f = g*t)
    (rel : IsRelPrime s t) : g ∈ φ.range := by
  let P := φ x
  let Q := φ y
  have h : pderiv i P*pderiv j Q - pderiv j P*pderiv i Q = 1 :=
    (br P Q).symm.trans ((isPoissonEndomorphism_one_iff φ).mp hp)
  let r := s*pderiv j Q-t*pderiv i Q
  let v := pderiv i P*t-pderiv j P*s
  have hr : g*r ∈ φ.range := by
    have hb := bracket_mem hp mf (show Q ∈ φ.range from ⟨y,rfl⟩)
    convert hb using 1
    rw [br];unfold r i j at *
    rw [ex,ey];ring
  have hv : g*v ∈ φ.range := by
    have hb := bracket_mem hp (show P ∈ φ.range from ⟨x,rfl⟩) mf
    convert hb using 1
    rw [br];unfold v i j at *
    rw [ex,ey];ring
  refine coprime_descent hp ?_ g hr hv
  intro d dr dv
  apply rel
  · have e : s = pderiv i P*r+pderiv i Q*v := by
      unfold r v;linear_combination -s*h
    rw [e];exact dvd_add (dvd_mul_of_dvd_right dr _) (dvd_mul_of_dvd_right dv _)
  · have e : t = pderiv j P*r+pderiv j Q*v := by
      unfold r v;linear_combination -t*h
    rw [e];exact dvd_add (dvd_mul_of_dvd_right dr _) (dvd_mul_of_dvd_right dv _)

end Keller

/- # Horizontal factors and the gradient -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {a b : K[X]}

lemma hor_vars (p : K[X]) : j ∉ (hor p).vars := by
  induction p using Polynomial.induction_on' with
  | add p q h k =>
    rw [hor,map_add]
    exact fun hz => (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hz)).elim h k
  | monomial n r =>
    rw [hor,aeval_monomial,MvPolynomial.algebraMap_eq]
    intro hz
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hz) with hc|hx
    · simp at hc
    have := MvPolynomial.vars_pow _ _ hx
    simp [x,i,j] at this

lemma hor_factor [CharZero K] {u : Plane K} (ha : a ≠ 0) (hu : u ∣ hor a) :
    ∃ g : K[X], hor g = u := by
  apply horizontal
  apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
  intro hj
  obtain ⟨w,e⟩ := hu
  have hn := hor_ne ha
  have h0 : (hor a).degreeOf j = 0 :=
    not_not.mp (mt MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr (hor_vars _))
  rw [e] at hn h0
  rw [MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h0
  exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj) (Nat.add_eq_zero_iff.mp h0).1

def line0 : Plane K →+* K[X] :=
  MvPolynomial.eval₂Hom C (Sum.elim (fun _ => X) (fun _ => 0))

lemma line0_hor (p : K[X]) : line0 (hor p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q h k => simp only [hor,map_add] at *;rw [h,k]
  | monomial n r =>
    rw [hor,aeval_monomial,MvPolynomial.algebraMap_eq,map_mul,map_pow]
    simp [line0,x,i,C_mul_X_pow_eq_monomial]

lemma line0_y : line0 (y : Plane K) = 0 := by simp [line0,y,j]

lemma lin_dx (a b : K[X]) : pderiv i (lin a b) = hor (derivative a)*y+hor (derivative b) := by
  rw [lin,map_add,MvPolynomial.pderiv_mul,hor_dx,hor_dx,y,
    MvPolynomial.pderiv_X_of_ne (by decide : j ≠ i),mul_zero,add_zero]

variable [CharZero K] {φ : Plane K →ₐ[K] Plane K}

lemma gradient_factor (hp : IsPoissonEndomorphism φ) (ha : a ≠ 0) (p : K[X])
    (hm : aeval (lin a b) p ∈ φ.range) :
    ∃ g : K[X], g ≠ 0 ∧ g ∣ a ∧ g ∣ derivative b ∧
      aeval (lin a b) (derivative p)*hor g ∈ φ.range := by
  classical
  let _ := UniqueFactorizationMonoid.toGCDMonoid (Plane K)
  obtain ⟨s,t,hs,ht,hr⟩ := extract_gcd (pderiv i (lin a b)) (hor a)
  let w := gcd (pderiv i (lin a b)) (hor a)
  obtain ⟨g,hg⟩ := hor_factor ha (show w ∣ hor a from ⟨_,ht⟩)
  have hw : w ≠ 0 := left_ne_zero_of_mul (show w*t ≠ 0 by rw [← ht];exact hor_ne ha)
  have ng : g ≠ 0 := by intro z;apply hw;rw [← hg,z,hor,map_zero]
  unfold w at hg
  rw [← hg] at ht hs
  have ea := congrArg line0 ht
  have eb := congrArg line0 hs
  rw [map_mul,line0_hor,line0_hor] at ea
  rw [lin_dx,map_add,map_mul,line0_y,mul_zero,zero_add,line0_hor,map_mul,line0_hor] at eb
  refine ⟨g,ng,⟨_,ea⟩,⟨_,eb⟩,?_⟩
  apply grad_gcd hp (s:=s) (t:=t) hm
  · rw [Derivation.map_aeval,smul_eq_mul,hs,mul_assoc]
  · rw [Derivation.map_aeval,smul_eq_mul,lin_dy,ht,mul_assoc]
  intro d e f
  exact isUnit_of_dvd_unit (dvd_gcd e f) hr

end
end Keller

/- # A horizontal quotient forced by separability -/
namespace Keller
open Polynomial FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket pderiv_mul)
noncomputable section
variable {K : Type*} [Field K] {a b g : K[X]}

lemma at_linear_ne (ha : a ≠ 0) (b : K[X]) {p : K[X]} (hp : p ≠ 0) :
    aeval (lin a b) p ≠ 0 := by
  intro hn
  have e := shift_parameter_poly ha (t:=lin a b) rfl p
  rw [hn,map_zero] at e
  exact RatFunc.algebraMap_ne_zero hp (RatFunc.C_injective (e.symm.trans (map_zero _).symm))

lemma separate_bracket (a b g p : K[X]) :
    poissonBracket (aeval (lin a b) (derivative p)*hor g) (aeval (lin a b) p) =
      (aeval (lin a b) (derivative p))^2 * hor (derivative g*a) := by
  rw [br]
  change pderiv i _ * pderiv j _ - pderiv j _ * pderiv i _ = _
  rw [pderiv_mul,pderiv_mul,hor_dx,hor_dy,Derivation.map_aeval,Derivation.map_aeval,
    Derivation.map_aeval,Derivation.map_aeval,lin_dy]
  simp only [smul_eq_mul,hor,map_mul]; ring

variable [CharZero K] {φ : Plane K →ₐ[K] Plane K}

lemma horizontal_constraint (hp : IsPoissonEndomorphism φ) (nb : ¬ Function.Bijective φ)
    {f : Plane K} (nf : f ≠ 0) {u v : K[X]} (nv : v ≠ 0)
    (mu : f*hor u ∈ φ.range) (mv : f*hor v ∈ φ.range) :
    ∃ r : K, u = C r*v := by
  apply wr_const nv
  by_contra hw
  apply nb (bijective_of_ratio φ hp _ _ mu mv ?_ ?_)
  · apply (quotient_cancel nf j).mpr
    rw [hor_dy,hor_dy,zero_mul,mul_zero]
  intro hh
  have h := (quotient_cancel nf i).mp hh
  rw [hor_dx,hor_dx] at h
  apply hor_ne hw
  unfold hor at h ⊢
  rw [wronskian,map_sub,map_mul,map_mul,mul_comm _ (aeval x (derivative u)),h,mul_comm,sub_self]

lemma factor_constraint (hp : IsPoissonEndomorphism φ) (nb : ¬ Function.Bijective φ)
    (ha : a ≠ 0) {p : K[X]} (np : derivative p ≠ 0) (mg : g ≠ 0)
    (hm : aeval (lin a b) p ∈ φ.range)
    (mf : aeval (lin a b) (derivative p)*hor g ∈ φ.range) :
    ∃ r : K, derivative g*a = C r * g^2 := by
  have hu := bracket_mem hp mf hm
  rw [separate_bracket] at hu
  have hv := pow_mem mf 2
  rw [mul_pow,hor,← map_pow (aeval (x : Plane K)) g] at hv
  exact horizontal_constraint hp nb (pow_ne_zero 2 (at_linear_ne ha b np)) (pow_ne_zero 2 mg) hu hv

end
end Keller

/- # A common gradient factor divides a translated witness -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
variable {K : Type*} [Field K] [CharZero K] {a b g : K[X]}

lemma factor_translate (ha : a ≠ 0) (ng : g ≠ 0) (ga : g ∣ a)
    (gb : g ∣ derivative b) (e : ∃ r : K, derivative g * a = C r * g^2) :
    ∃ c : K, g ∣ b-C c := by
  by_cases hd : derivative g = 0
  · have hu : IsUnit g := isUnit_iff_degree_eq_zero.mpr
      (by rw [degree_eq_natDegree ng,derivative_eq_zero.mp hd];rfl)
    exact ⟨0,hu.dvd⟩
  obtain ⟨r,h⟩ := e
  have hn : r ≠ 0 := fun z => mul_ne_zero hd ha (h.trans (by rw [z,map_zero,zero_mul]))
  obtain ⟨s,hs⟩ := ga
  rw [hs,pow_two,← mul_assoc,← mul_assoc,mul_right_comm _ g] at h
  have hgd : derivative g ∣ g := by
    have eq := mul_right_cancel₀ ng h
    exact ⟨s*C r⁻¹,by rw [← mul_assoc,eq,mul_right_comm,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]⟩
  have hr : derivative g ∣ derivative (b%g) := by
    have hu := congrArg derivative (EuclideanDomain.mod_add_div b g)
    rw [map_add,derivative_mul] at hu
    have v := hgd.trans gb
    rw [← hu] at v
    exact (dvd_add_left (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hgd _))).mp v
  have hz : derivative (b%g) = 0 := by
    by_contra he
    have hl := natDegree_le_of_dvd hr he
    rw [natDegree_derivative,natDegree_derivative] at hl
    have hb := mt derivative_eq_zero.mpr he
    have hm := natDegree_mod_lt b (mt derivative_eq_zero.mpr hd)
    omega
  refine ⟨(b%g).coeff 0,b/g,?_⟩
  rw [← eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hz)]
  exact sub_eq_iff_eq_add'.mpr (EuclideanDomain.mod_add_div b g).symm

variable {φ : Plane K →ₐ[K] Plane K}

lemma centered_gradient (hp : IsPoissonEndomorphism φ) (nb : ¬ Function.Bijective φ)
    (ha : a ≠ 0) {p : K[X]} (np : derivative p ≠ 0)
    (hm : aeval (lin a b) p ∈ φ.range) :
    ∃ c : K, ∃ u : Plane K, u ≠ 0 ∧ u ∣ lin a b - MvPolynomial.C c ∧
      aeval (lin a b) (derivative p)*u ∈ φ.range := by
  obtain ⟨g,hg,ga,gb,mg⟩ := gradient_factor hp ha p hm
  obtain ⟨c,hc⟩ := factor_translate ha hg ga gb (factor_constraint hp nb ha np hg hm mg)
  refine ⟨c,hor g,hor_ne hg,?_,mg⟩
  rw [lin,add_sub_assoc]
  refine dvd_add (dvd_mul_of_dvd_left (_root_.map_dvd (aeval (x : Plane K)).toRingHom ga) _) ?_
  have hl := _root_.map_dvd (aeval (x : Plane K)).toRingHom hc
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_sub,aeval_C,MvPolynomial.algebraMap_eq] at hl
  exact hl
end Keller

/- # Split the multiplicity at the translated origin -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
variable {K : Type*} [Field K] [CharZero K]

lemma split_factor {p : K[X]} (pn : p.natDegree ≠ 0) (p0 : p.coeff 0 = 0) :
    (∃ n : ℕ, ∃ r : K[X], IsUnit r ∧ p = X^(n+1)*r) ∨
      ∃ n : ℕ, ∃ e r s : K[X], e ≠ 0 ∧ p = X^(n+1)*(e*r) ∧
        derivative p = X^n*(e*s) ∧ IsCoprime s X ∧ IsCoprime s r ∧
        s.natDegree ≠ 0 ∧ s.natDegree < p.natDegree := by
  classical
  have hp : p ≠ 0 := fun h => pn (by rw [h,natDegree_zero])
  obtain ⟨f,hf,nd⟩ := (FiniteMultiplicity.of_not_isUnit
    (irreducible_X (R:=K)).not_isUnit hp).exists_eq_pow_mul_and_not_dvd
  generalize multiplicity X p = m at hf
  cases m with
  | zero =>
    rw [hf,pow_zero,one_mul] at p0
    exact False.elim (nd (X_dvd_iff.mpr p0))
  | succ n =>
    by_cases hu : IsUnit f
    · exact .inl ⟨n,f,hu,hf⟩
    right
    let q := C ((n:K)+1)*f + X*derivative f
    have df : derivative p = X^n*q := by
      unfold q
      rw [hf,derivative_mul,derivative_X_pow,pow_succ,Nat.add_sub_cancel]
      push_cast;ring
    have fn : f ≠ 0 := fun z => nd (by rw [z];exact dvd_zero _)
    have nq : q ≠ 0 := by
      intro z
      exact pn (derivative_eq_zero.mp (by rw [df,z,mul_zero]))
    have eq : q.natDegree = f.natDegree := by
      have h := congrArg natDegree df
      rw [natDegree_derivative,natDegree_X_pow_mul n nq,hf,natDegree_X_pow_mul _ fn] at h
      omega
    have cf : IsCoprime X f := irreducible_X.coprime_iff_not_dvd.mpr nd
    have cq : IsCoprime X q := by
      rw [irreducible_X.coprime_iff_not_dvd]
      intro hx
      have h := (dvd_add_left (dvd_mul_right X (derivative f))).mp hx
      have he : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      apply nd
      rcases prime_X.dvd_or_dvd h with h|h
      · exact False.elim (prime_X.not_isUnit (isUnit_of_dvd_unit h
          (isUnit_C.mpr (isUnit_iff_ne_zero.mpr he))))
      exact h
    obtain ⟨r,s,fr,gs,hrs⟩ := extract_gcd f q
    have en := left_ne_zero_of_mul (show gcd f q*r ≠ 0 from fr ▸ fn)
    have es : s ∣ q := ⟨_,gs.trans (mul_comm _ _)⟩
    refine ⟨n,gcd f q,r,s,en,hf.trans (by rw [← fr]),df.trans (by rw [← gs]),
      isRelPrime_iff_isCoprime.mp (cq.symm.isRelPrime.of_dvd_left es),
      ((gcd_isUnit_iff _ _).mp hrs).symm,?_,?_⟩
    · intro z
      have ns : s ≠ 0 := right_ne_zero_of_mul (show gcd f q*s ≠ 0 from gs ▸ nq)
      have su : IsUnit s := isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ns,z];rfl)
      have qf : q ∣ f := by
        conv_lhs => rw [gs]
        exact (mul_dvd_mul (dvd_refl (gcd f q)) (show s ∣ r from su.dvd)).trans
          (dvd_of_eq fr.symm)
      have fq := (associated_of_dvd_of_natDegree_le qf fn eq.ge).dvd'
      have hh := (dvd_add_right (dvd_mul_left f (C ((n:K)+1)))).mp fq
      have du := dvd_derivative_iff.mp (cf.symm.dvd_of_dvd_mul_left hh)
      exact hu (isUnit_iff_degree_eq_zero.mpr (by
        rw [degree_eq_natDegree fn,derivative_eq_zero.mp du];rfl))
    · have := natDegree_le_of_dvd es nq
      rw [hf,natDegree_X_pow_mul _ fn]
      omega
end Keller

/- # Descend through arbitrary polynomial compositions -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
variable {K : Type*} [Field K] [CharZero K] {φ : Plane K →ₐ[K] Plane K}

lemma descend_comp (hp : IsPoissonEndomorphism φ) (t u : Plane K)
    (inj : ∀ s : K[X], s ≠ 0 → aeval t s ≠ 0) (nu : u ≠ 0) (ut : u ∣ t)
    {p : K[X]} (pn : p.natDegree ≠ 0) (pc : p.coeff 0 = 0)
    (mp : aeval t p ∈ φ.range) (md : aeval t (derivative p)*u ∈ φ.range) :
    t ∈ φ.range ∨ ∃ s : K[X], s.natDegree ≠ 0 ∧ s.natDegree < p.natDegree ∧
      aeval t s ∈ φ.range := by
  rcases split_factor pn pc with h|h
  · left
    obtain ⟨n,r,hr,ep⟩ := h
    rw [ep,map_mul,map_pow,aeval_X] at mp
    apply radical_mem hp (Nat.succ_ne_zero n)
    have m := unit_mem φ (hr.map (aeval t))
    have z : aeval t r ≠ 0 := (hr.map (aeval t)).ne_zero
    rw [mul_comm] at mp
    exact remove_denominator φ hp _ z m mp
  right
  obtain ⟨n,e,r,s,ne,ep,ed,cx,cr,ns,ds⟩ := h
  obtain ⟨v,hv⟩ := ut
  have nt : t ≠ 0 := by simpa using inj X X_ne_zero
  let w := t^n*aeval t e*u
  have nw : w ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero n nt) (inj _ ne)) nu
  have ms : w * aeval t s ∈ φ.range := by
    rw [ed,map_mul,map_pow,aeval_X,map_mul] at md
    unfold w; convert md using 1;ring
  have mr : w * (v*aeval t r) ∈ φ.range := by
    rw [ep,map_mul,map_pow,aeval_X,map_mul,pow_succ] at mp
    unfold w;convert mp using 1
    linear_combination -(t^n*aeval t e*aeval t r)*hv
  have cs := (cx.map (aeval t).toRingHom).isRelPrime
  change IsRelPrime (aeval t s) (aeval t X) at cs
  rw [aeval_X] at cs
  have cop : IsRelPrime (aeval t s) (v*aeval t r) :=
    (cs.of_dvd_right (by rw [hv];exact dvd_mul_left _ _)).mul_right
      (cr.map (aeval t).toRingHom).isRelPrime
  exact ⟨s,ns,ds,remove_denominator φ hp w nw (coprime_descent hp cop w ms mr) ms⟩

lemma nonconstant_composition (hp : IsPoissonEndomorphism φ) {a b : K[X]}
    (ha : a ≠ 0) (p : K[X]) (pn : p.natDegree ≠ 0)
    (mp : aeval (lin a b) p ∈ φ.range) : Function.Bijective φ := by
  by_contra nb
  induction p using WellFounded.induction (measure (fun p : K[X] => p.natDegree)).wf with
  | h p ih =>
    obtain ⟨c,u,nu,ut,mu⟩ := centered_gradient hp nb ha (mt derivative_eq_zero.mp pn) mp
    let t := lin a b-MvPolynomial.C c
    let q := p.comp (X+C c)-C (p.eval c)
    have dq : q.natDegree = p.natDegree := by
      unfold q;rw [natDegree_sub_C,natDegree_comp,natDegree_add_C,natDegree_X,mul_one]
    have qc : q.coeff 0 = 0 := by simp [q,coeff_zero_eq_eval_zero]
    have mt : aeval t q ∈ φ.range := by
      unfold q t
      rw [map_sub,aeval_comp,map_add,aeval_X,aeval_C,aeval_C,MvPolynomial.algebraMap_eq,
        sub_add_cancel]
      exact sub_mem mp (φ.range.algebraMap_mem _)
    have dm : aeval t (derivative q) * u ∈ φ.range := by
      unfold q t
      rw [derivative_sub,derivative_C,sub_zero,derivative_comp,derivative_add,
        derivative_X,derivative_C,add_zero,one_mul,aeval_comp,map_add,aeval_X,aeval_C,
        MvPolynomial.algebraMap_eq,sub_add_cancel]
      exact mu
    have inj (s : K[X]) (hs : s ≠ 0) : aeval t s ≠ 0 := by
      have e : t = lin a (b-C c) := by
        unfold t lin hor;rw [map_sub,aeval_C,MvPolynomial.algebraMap_eq,add_sub_assoc]
      rw [e];exact at_linear_ne ha _ hs
    rcases descend_comp hp t u inj nu ut (show q.natDegree ≠ 0 by rwa [dq]) qc mt dm with h|h
    · apply nb
      have hm : lin a b ∈ φ.range := by
        have hc : MvPolynomial.C c ∈ φ.range := by
          simpa [MvPolynomial.algebraMap_eq] using (φ.range.algebraMap_mem c)
        simpa [t] using add_mem h hc
      exact linear_case φ hp hm ha rfl (lin_dy _ _)
    obtain ⟨s,ns,ds,ms⟩ := h
    have d : (s.comp (X-C c)).natDegree = s.natDegree := by
      rw [natDegree_comp,natDegree_X_sub_C,mul_one]
    apply ih (s.comp (X-C c)) _ (by rwa [d])
    · rw [aeval_comp,map_sub,aeval_X,aeval_C,MvPolynomial.algebraMap_eq];exact ms
    change (s.comp (X-C c)).natDegree < p.natDegree
    rwa [d,← dq]

end Keller

/- # Roots and quadratic equations over the image field -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
variable {K : Type*} [Field K] [CharZero K] {φ : Plane K →ₐ[K] Plane K}
  {u v f g w : Plane K} {a b c d : K[X]}

/-- The image field is closed under taking radicals in the ambient function field. -/
lemma ratio_root (hp : IsPoissonEndomorphism φ) {n : ℕ} (hn : n ≠ 0)
    (hu : u ∈ φ.range) (hv : v ∈ φ.range) (ng : g ≠ 0)
    (he : u*g^n = v*f^n) : ∃ r ∈ φ.range, r*g = v*f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : (v*f)^(m+1) = g^(m+1)*(u*v^m) := by
    rw [mul_pow,pow_succ v];rw [pow_succ,pow_succ] at he
    linear_combination -v^m*he
  obtain ⟨r,hr⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hn).mp
    (show g^(m+1) ∣ (v*f)^(m+1) from ⟨_,h⟩)
  rw [hr,mul_pow] at h
  refine ⟨r,radical_mem hp hn r ?_,(mul_comm _ _).trans hr.symm⟩
  rw [mul_left_cancel₀ (pow_ne_zero _ ng) h]
  exact mul_mem hu (pow_mem hv _)

lemma ratio_quadratic (hp : IsPoissonEndomorphism φ)
    (hu : u ∈ φ.range) (hv : v ∈ φ.range) (hw : w ∈ φ.range)
    (ng : g ≠ 0) (he : v*f^2 + w*f*g + u*g^2 = 0) :
    ∃ r ∈ φ.range, r*g = v*f := by
  have hm : w^2-4*v*u ∈ φ.range :=
    sub_mem (pow_mem hw _) (mul_mem (mul_mem (φ.range.natCast_mem 4) hv) hu)
  have hd : (w^2-4*v*u)*g^2 = (1:Plane K)*(2*v*f+w*g)^2 := by
    linear_combination -4*v*he
  obtain ⟨r,mr,hr⟩ := ratio_root hp (by decide : 2 ≠ (0:ℕ)) hm (one_mem _) ng hd
  have h2 : (2 : Plane K) ≠ 0 := by norm_num
  have m2 : (2 : Plane K) ∈ φ.range := by simp
  have m : 2*(v*f) = (r-w)*g := by linear_combination -hr
  have hvf : g ∣ v*f := by
    have hunit : IsUnit (2:Plane K) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (2:K) ≠ 0 by norm_num)).map (MvPolynomial.C : K →+* Plane K)
    have e : 2 ∣ r-w := hunit.dvd
    obtain ⟨z,hz⟩ := e
    rw [hz,mul_assoc] at m
    exact ⟨z,(mul_left_cancel₀ h2 m).trans (mul_comm _ _)⟩
  obtain ⟨r',hr'⟩ := hvf
  refine ⟨r',remove_denominator φ hp 2 h2 m2 ?_,(mul_comm _ _).trans hr'.symm⟩
  have e : 2*r' = r-w := by
    apply mul_right_cancel₀ ng
    rw [mul_assoc,mul_comm r',← hr'];exact m
  rw [e];exact sub_mem mr hw

theorem mobius_power (hp : IsPoissonEndomorphism φ) {n : ℕ} (hn : n ≠ 0)
    (hu : u ∈ φ.range) (hv : v ∈ φ.range) (nv : v ≠ 0) (hd : a*d-b*c ≠ 0)
    (he : u*lin c d^n = v*lin a b^n) : Function.Bijective φ := by
  have ng : lin c d ≠ 0 := fun h => change_nonzero hd (by rw [h,map_zero])
  obtain ⟨r,mr,hr⟩ := ratio_root hp hn hu hv ng he
  exact mobius hp mr hv hd hr nv

theorem mobius_quadratic (hp : IsPoissonEndomorphism φ) (hu : u ∈ φ.range)
    (hv : v ∈ φ.range) (hw : w ∈ φ.range) (nv : v ≠ 0) (hd : a*d-b*c ≠ 0)
    (he : v*lin a b^2 + w*lin a b*lin c d + u*lin c d^2 = 0) : Function.Bijective φ := by
  have ng : lin c d ≠ 0 := fun h => change_nonzero hd (by rw [h,map_zero])
  obtain ⟨r,mr,hr⟩ := ratio_quadratic hp hu hv hw ng he
  exact mobius hp mr hv hd hr nv

end Keller

/- # Diagonal derivations on a polynomial plane -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {s t : Plane K}

def bins (s t : Plane K) : Submodule K (Plane K) :=
  Submodule.span K {u | ∃ n m : ℕ, u = s^n*t^m}

lemma bins_in (s t : Plane K) (n m : ℕ) : s^n*t^m ∈ bins s t :=
  Submodule.subset_span ⟨n,m,rfl⟩

lemma bins_mul {u v : Plane K} (hu : u ∈ bins s t) (hv : v ∈ bins s t) :
    u*v ∈ bins s t := by
  unfold bins at *
  induction hu,hv using Submodule.span_induction₂ with
  | mem_mem u v hu hv =>
    obtain ⟨n,m,rfl⟩ := hu
    obtain ⟨a,b,rfl⟩ := hv
    apply Submodule.subset_span
    exact ⟨n+a,m+b, by rw [pow_add,pow_add];ring⟩
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h k => rw [add_mul];exact add_mem h k
  | add_right _ _ _ _ _ _ h k => rw [mul_add];exact add_mem h k
  | smul_left r _ _ _ _ h => rw [smul_mul_assoc];exact Submodule.smul_mem _ r h
  | smul_right r _ _ _ _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ r h

lemma bins_const (s t : Plane K) (r : K) : MvPolynomial.C r ∈ bins s t := by
  have h := (bins s t).smul_mem r (bins_in s t 0 0)
  simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h

lemma bins_all {h b : K[X]} {a : K} (hh : h.natDegree = 1) (ha : a ≠ 0)
    (u : Plane K) : u ∈ bins (hor h) (lin (C a) b) := by
  let B := bins (hor h) (lin (C a) b)
  have m : hor h ∈ B := by simpa using bins_in (hor h) (lin (C a) b) 1 0
  have n : lin (C a) b ∈ B := by simpa using bins_in (hor h) (lin (C a) b) 0 1
  have mx : x ∈ B := by
    have h1 := eq_X_add_C_of_natDegree_le_one hh.le
    rw [← hh,coeff_natDegree] at h1
    have h0 : h.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (by intro e;rw [e,natDegree_zero] at hh;omega)
    have e : x = MvPolynomial.C h.leadingCoeff⁻¹ *
        (hor h - MvPolynomial.C (h.coeff 0)) := by
      unfold hor
      conv_rhs => arg 2;arg 1;arg 2;rw [h1]
      rw [map_add,map_mul,aeval_C,aeval_C,aeval_X,MvPolynomial.algebraMap_eq,
        add_sub_cancel_right,← mul_assoc,← map_mul,inv_mul_cancel₀ h0,map_one,one_mul]
    rw [e];exact bins_mul (bins_const _ _ _) (sub_mem m (bins_const _ _ _))
  have mb (p : K[X]) : hor p ∈ B := by
    induction p using Polynomial.induction_on' with

    | add p q hp hq => rw [hor,map_add];exact add_mem hp hq
    | monomial n r =>
      rw [hor,aeval_monomial,MvPolynomial.algebraMap_eq]
      apply bins_mul (bins_const _ _ _)
      clear * - mx B
      induction n with
      | zero => simpa using bins_in (hor h) (lin (C a) b) 0 0
      | succ n ih => rw [pow_succ];exact bins_mul ih mx
  have my : y ∈ B := by
    have e : y = MvPolynomial.C a⁻¹ * (lin (C a) b - hor b) := by
      rw [lin,add_sub_cancel_right,hor,aeval_C,MvPolynomial.algebraMap_eq,← mul_assoc,
        ← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
    rw [e];exact bins_mul (bins_const _ _ _) (sub_mem n (mb b))
  induction u using MvPolynomial.induction_on with
  | C c => exact bins_const _ _ _
  | add _ _ e f => exact add_mem e f
  | mul_X u k e =>
    apply bins_mul e
    rcases axes k with rfl|rfl
    · exact mx
    · exact my

end
end Keller

/- # Extracting weight one from a stable subalgebra -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {D : Derivation K (Plane K) (Plane K)}
  {s t : Plane K} {r k : K}

abbrev op (D : Derivation K (Plane K) (Plane K)) (p : K[X]) :=
  aeval (D.toLinearMap : Module.End K (Plane K)) p

lemma op_eval (h : D s = MvPolynomial.C r*s) (p : K[X]) :
    op D p s = MvPolynomial.C (p.eval r)*s := by
  unfold op
  induction p using Polynomial.induction_on with
  | C c =>
    rw [aeval_C,eval_C]
    change c • s = _
    rw [Algebra.smul_def,MvPolynomial.algebraMap_eq]
  | add p q e f => rw [map_add,LinearMap.add_apply,e,f,eval_add,map_add,add_mul]
  | monomial n c e =>
    rw [pow_succ',← mul_assoc,mul_comm (C c) X,mul_assoc,map_mul,aeval_X,
      Module.End.mul_apply,e]
    conv_rhs => rw [eval_mul,eval_X,map_mul]
    change D (MvPolynomial.C _ * s) = _
    rw [← MvPolynomial.algebraMap_eq,← Algebra.smul_def,D.map_smul_of_tower,h,
      Algebra.smul_def,MvPolynomial.algebraMap_eq];ring

lemma eig_pow (h : D s = MvPolynomial.C r*s) (n : ℕ) :
    D (s^n) = MvPolynomial.C (n*r)*s^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Derivation.leibniz,h,ih,smul_eq_mul,smul_eq_mul]
    rw [Nat.cast_succ,add_mul,one_mul,map_add];ring

lemma eig_product (h : D s = MvPolynomial.C r*s) (g : D t = MvPolynomial.C k*t)
    (n m : ℕ) : D (s^n*t^m) = MvPolynomial.C (n*r+m*k)*(s^n*t^m) := by
  rw [Derivation.leibniz,eig_pow g,eig_pow h,smul_eq_mul,smul_eq_mul,map_add];ring

lemma isolate [CharZero K] (h : D s = MvPolynomial.C r*s) (hr : r ≠ 0)
    (hs : pderiv j s = 0) (ht : pderiv j (pderiv j t) = 0)
    {d : ℕ} (hd : d ≠ 0) (g : D t = MvPolynomial.C (d*r)*t)
    {u : Plane K} (hu : u ∈ bins s t) :
    ∃ p : K[X], p.eval r ≠ 0 ∧ ∀ q : K[X], pderiv j (pderiv j (op D (p*q) u)) = 0 := by
  unfold bins at hu
  induction hu using Submodule.span_induction with
  | mem u e =>
    obtain ⟨n,m,rfl⟩ := e
    let z : K := n*r+m*(d*r)
    have E : D (s^n*t^m) = MvPolynomial.C z*(s^n*t^m) := eig_product h g n m
    by_cases hz : z = r
    · have en : n+m*d = 1 := by
        have he : ((n:K)+m*d)*r = 1*r := by unfold z at hz;rw [one_mul];linear_combination hz
        exact_mod_cast mul_right_cancel₀ hr he
      have le : m ≤ 1 := (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hd)).trans
        (by omega)
      refine ⟨1,by simp,fun q => ?_⟩
      rw [op_eval E]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with rfl|rfl <;>
        simp [hs,ht]
    refine ⟨X-C z,by simpa using sub_ne_zero.mpr (Ne.symm hz),fun q => ?_⟩
    rw [op_eval E];simp
  | zero => exact ⟨1,by simp,by simp⟩
  | add u v _ _ ih ik =>
    obtain ⟨p,np,hp⟩ := ih
    obtain ⟨l,nl,hl⟩ := ik
    refine ⟨p*l,by rw [eval_mul];exact mul_ne_zero np nl,fun q => ?_⟩
    rw [map_add,map_add,map_add,mul_assoc,hp,← mul_assoc,mul_comm p l,mul_assoc,hl,zero_add]
  | smul a u _ ih =>
    obtain ⟨p,np,hp⟩ := ih
    refine ⟨p,np,fun q => ?_⟩
    rw [map_smul,(pderiv j).map_smul_of_tower,(pderiv j).map_smul_of_tower,hp,smul_zero]

end
end Keller

/- # A linear functional detecting the first weight -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {s t H B : Plane K} {r k : K}

def flow (H B : Plane K) : Derivation K (Plane K) (Plane K) :=
  H • pderiv i + B • pderiv j

lemma flow_apply (H B u : Plane K) :
    flow H B u = H*pderiv i u+B*pderiv j u := by
  simp [flow,smul_eq_mul]

lemma flow_identity (u s t H B : Plane K) :
    flow H B u * poissonBracket s t =
      flow H B s * poissonBracket u t + flow H B t * poissonBracket s u := by
  simp only [flow_apply,br,i,j];ring

def first (E : Plane K →+* K) (t u : Plane K) : K := E (poissonBracket u t)

lemma first_mul (E : Plane K →+* K) (t u v : Plane K) :
    first E t (u*v) = first E t u * E v + E u * first E t v := by
  simp only [first,br,MvPolynomial.pderiv_mul,map_add,map_sub,map_mul];ring

lemma first_add (E : Plane K →+* K) (t u v : Plane K) :
    first E t (u+v) = first E t u + first E t v := by
  simp only [first,br,map_add,map_sub,map_mul];ring

lemma first_C (E : Plane K →+* K) (t : Plane K) (r : K) :
    first E t (MvPolynomial.C r) = 0 := by simp [first,br]

lemma first_eigen (hs : flow H B s = MvPolynomial.C r*s)
    (ht : flow H B t = MvPolynomial.C k*t)
    (E : Plane K →+* K) (hc : ∀ a : K, E (MvPolynomial.C a) = a)
    (es : E s = 0) (et : E t = 0) (e : first E t s ≠ 0) (u : Plane K) :
    first E t (flow H B u) = r * first E t u := by
  have h := flow_identity u s t H B
  rw [hs,ht] at h
  have z : E (flow H B u) = 0 := by
    have h1 := congrArg E h
    simp only [map_add,map_mul,es,et,mul_zero,zero_mul,zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right e
  have h2 := congrArg (first E t) h
  rw [first_add] at h2
  have tt : first E t t = 0 := by simp [first]
  simp only [first_mul,first_C,tt,z,es,et,map_mul,hc,mul_zero,zero_mul,zero_add,add_zero] at h2
  apply mul_right_cancel₀ e
  unfold first at *
  linear_combination h2

lemma first_op (E : Plane K →+* K) (hc : ∀ a : K, E (MvPolynomial.C a) = a)
    (hh : ∀ u, first E t (flow H B u) = r * first E t u) (u : Plane K) (p : K[X]) :
    first E t (op (flow H B) p u) = p.eval r * first E t u := by
  unfold op
  induction p using Polynomial.induction_on with
  | C c =>
    rw [aeval_C,eval_C]
    change first E t (c • u) = _
    rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,first_mul,first_C,hc,zero_mul,zero_add]
  | add p q e f => rw [map_add,LinearMap.add_apply,first_add,e,f,eval_add,add_mul]
  | monomial n c e =>
    rw [pow_succ',← mul_assoc,mul_comm (C c) X,mul_assoc,map_mul,aeval_X,Module.End.mul_apply]
    change first E t (flow H B _) = _
    rw [hh,e];simp;ring

lemma op_mem {φ : Plane K →ₐ[K] Plane K} {D : Derivation K (Plane K) (Plane K)}
    (st : ∀ u ∈ φ.range, D u ∈ φ.range)
    (u : Plane K) (mu : u ∈ φ.range) (p : K[X]) : op D p u ∈ φ.range := by
  unfold op
  induction p using Polynomial.induction_on with
  | C c =>
    rw [aeval_C]
    exact φ.range.smul_mem mu c
  | add p q e f => rw [map_add,LinearMap.add_apply];exact add_mem e f
  | monomial n c e =>
    rw [pow_succ',← mul_assoc,mul_comm (C c) X,mul_assoc,map_mul,aeval_X,Module.End.mul_apply]
    exact st _ e

end
end Keller

/- # A stable image under a positive weighted Euler derivation -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {h b : K[X]} {a r : K} {B : Plane K}

lemma line_shape (hh : h.natDegree = 1) :
    h = C h.leadingCoeff * X + C (h.coeff 0) := by
  have e := eq_X_add_C_of_natDegree_le_one hh.le
  rwa [← hh,coeff_natDegree] at e

lemma line_prime (hh : h.natDegree = 1) :
    derivative h = C h.leadingCoeff := by
  conv_lhs => rw [line_shape hh]
  simp

lemma joint_zero (hh : h.natDegree = 1) (ha : a ≠ 0) (b : K[X]) :
    ∃ E : Plane K →+* K, (∀ c, E (MvPolynomial.C c) = c) ∧ E (hor h) = 0 ∧
      E (lin (C a) b) = 0 ∧ first E (lin (C a) b) (hor h) ≠ 0 := by
  let z := -h.coeff 0 / h.leadingCoeff
  let w := -b.eval z / a
  let E : Plane K →+* K := MvPolynomial.eval (Sum.elim (fun _ => z) (fun _ => w))
  have ce (c) : E (MvPolynomial.C c) = c := by simp [E]
  have ex : E x = z := by simp [E,x,i]
  have ey : E y = w := by simp [E,y,j]
  have eh (p : K[X]) : E (hor p) = p.eval z := by
    induction p using Polynomial.induction_on' with
    | add u v hu hv => rw [hor,map_add,map_add,eval_add,← hu,← hv]
    | monomial n c =>
      rw [hor,aeval_monomial,MvPolynomial.algebraMap_eq,map_mul,map_pow,ce,ex,eval_monomial]
  have hl : h.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by intro e;rw [e,natDegree_zero] at hh;omega)
  refine ⟨E,ce,?_,?_,?_⟩
  · rw [eh]
    conv_lhs => arg 2;rw [line_shape hh]
    rw [eval_add,eval_mul,eval_C,eval_X,eval_C]
    unfold z;field_simp;ring
  · rw [lin,map_add,map_mul,eh,eh,eval_C,ey]
    unfold w;field_simp;ring
  · rw [first,br]
    change E (pderiv i _ * pderiv j _ - pderiv j _ * pderiv i _) ≠ _
    rw [hor_dy,zero_mul,sub_zero,hor_dx,line_prime hh,lin_dy,map_mul,eh,eh,eval_C,eval_C]
    exact mul_ne_zero hl ha

variable [CharZero K] {φ : Plane K →ₐ[K] Plane K}

lemma weighted (hp : IsPoissonEndomorphism φ) (hh : h.natDegree = 1) (ha : a ≠ 0)
    {d : ℕ} (hd : d ≠ 0)
    (st : ∀ u ∈ φ.range, flow (hor h) B u ∈ φ.range)
    (ht : flow (hor h) B (lin (C a) b) =
      MvPolynomial.C (d*h.leadingCoeff)*lin (C a) b) :
    Function.Bijective φ := by
  by_contra nb
  let t := lin (C a) b
  let D := flow (hor h) B
  have hs : D (hor h) = MvPolynomial.C h.leadingCoeff*hor h := by
    unfold D;rw [flow_apply,hor_dx,hor_dy,line_prime hh,hor,hor,aeval_C,
      MvPolynomial.algebraMap_eq,mul_zero,add_zero,mul_comm]
  have hr : h.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by intro e;rw [e,natDegree_zero] at hh;omega)
  obtain ⟨E,hc,es,et,e⟩ := joint_zero hh ha b
  have z (u : Plane K) (mu : u ∈ φ.range) : first E t u = 0 := by
    obtain ⟨p,np,eq⟩ := isolate hs hr (hor_dy _) (by rw [lin_dy,hor_dy]) hd ht
      (bins_all (b:=b) hh ha u)
    have h2 := eq 1
    rw [mul_one] at h2
    have hz : ¬ (pderiv j (op D p u) ≠ 0 ∨ pderiv i (op D p u) ≠ 0) :=
      fun z => nb (low_vertical φ hp _ (op_mem st _ mu p) h2 z)
    push Not at hz
    have H : first E t (op D p u) = 0 := by
      rw [first,br];unfold i j at hz;rw [hz.1,hz.2,zero_mul,zero_mul,sub_self,map_zero]
    rw [first_op E hc (first_eigen hs ht E hc es et e)] at H
    exact (mul_eq_zero.mp H).resolve_left np
  have e1 := z (φ x) ⟨x,rfl⟩
  have e2 := z (φ y) ⟨y,rfl⟩
  have h1 : poissonBracket (φ x) (φ y) = 1 := (isPoissonEndomorphism_one_iff φ).mp hp
  have hv : pderiv j t = MvPolynomial.C a := by
    rw [show t = lin (C a) b from rfl,lin_dy,hor,aeval_C,MvPolynomial.algebraMap_eq]
  have ident : poissonBracket (φ x) (φ y) * pderiv j t =
      poissonBracket (φ x) t * pderiv j (φ y) - poissonBracket (φ y) t * pderiv j (φ x) := by
    simp only [br,j];ring
  rw [h1,hv,one_mul] at ident
  apply ha
  rw [← hc a,ident,map_sub,map_mul,map_mul,show E (poissonBracket (φ x) t) = 0 from e1,
    show E (poissonBracket (φ y) t) = 0 from e2,zero_mul,zero_mul,sub_zero]

end
end Keller

/- # Auxiliary lemmas for binary forms -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {φ : Plane K →ₐ[K] Plane K}
  {h a b c d : K[X]} {f g u v B : Plane K} {k : K}

omit [CharZero K] in
lemma hor_dvd {a b : K[X]} (h : a ∣ b) : hor a ∣ hor b :=
  _root_.map_dvd (aeval (x : Plane K)).toRingHom h

omit [CharZero K] in
lemma hor_reflect {a b : K[X]} (h : hor a ∣ hor b) : a ∣ b := by
  have e := _root_.map_dvd line0 h
  rw [line0_hor,line0_hor] at e
  exact e

omit [CharZero K] in
lemma hor_eigen (e : flow (hor h) B (hor d) = MvPolynomial.C k * hor d) :
    h * derivative d = C k * d := by
  rw [flow_apply,hor_dx,hor_dy,mul_zero,add_zero] at e
  have l := congrArg line0 e
  rw [map_mul,map_mul,line0_hor,line0_hor,line0_hor] at l
  simpa [line0] using l

lemma eigen_degrees (nh : h ≠ 0) (nd : d ≠ 0) (nk : k ≠ 0)
    (e : h * derivative d = C k*d) :
    h.natDegree = 1 ∧ d.natDegree ≠ 0 ∧ k = d.natDegree*h.leadingCoeff := by
  have nc := C_ne_zero.mpr nk
  have nn : derivative d ≠ 0 :=
    right_ne_zero_of_mul (show h*derivative d ≠ 0 from e ▸ mul_ne_zero nc nd)
  have hd := mt derivative_eq_zero.mpr nn
  have he := congrArg natDegree e
  rw [natDegree_mul nh nn,natDegree_mul nc nd,natDegree_C,natDegree_derivative] at he
  refine ⟨by omega,hd,?_⟩
  have hl := congrArg leadingCoeff e
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_derivative] at hl
  apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr nd)
  linear_combination -hl

lemma eigen_lead (nk : k ≠ 0) (rel : IsRelPrime (lin a b) (hor d))
    (e : flow (hor h) B (lin a b) = MvPolynomial.C k * lin a b)
    (ed : flow (hor h) B (hor d) = MvPolynomial.C k * hor d) :
    a.natDegree = 0 := by
  have nk' : IsUnit (MvPolynomial.C k : Plane K) := (isUnit_iff_ne_zero.mpr nk).map _
  rw [flow_apply,lin_dy] at e
  rw [flow_apply,hor_dy,mul_zero,add_zero] at ed
  have rel' : IsRelPrime a h := by
    intro p pa ph
    have v : IsUnit (hor p) := by
      apply rel
      · apply (show IsRelPrime (hor p) (MvPolynomial.C k) from nk'.isRelPrime_right).dvd_of_dvd_mul_left
        rw [← e]
        exact dvd_add (dvd_mul_of_dvd_left (hor_dvd ph) _) (dvd_mul_of_dvd_right (hor_dvd pa) _)
      · apply (show IsRelPrime (hor p) (MvPolynomial.C k) from nk'.isRelPrime_right).dvd_of_dvd_mul_left
        rw [← ed];exact dvd_mul_of_dvd_left (hor_dvd ph) _
    simpa only [line0_hor] using v.map line0
  have hi := congrArg (pderiv j) e
  rw [map_add,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul,
    hor_dy,hor_dy,MvPolynomial.pderiv_C,lin_dy,mixed j i,lin_dy,hor_dx] at hi
  simp only [zero_mul,mul_zero,zero_add,add_zero] at hi
  have dv : hor a ∣ hor h * hor (derivative a) :=
    (dvd_add_left (dvd_mul_left (hor a) (pderiv j B))).mp (hi.symm ▸ dvd_mul_left _ _)
  exact derivative_eq_zero.mp (dvd_derivative_iff.mp
    (rel'.dvd_of_dvd_mul_left (hor_reflect (by unfold hor;rw [map_mul];exact dv))))

lemma positive_weights (hp : IsPoissonEndomorphism φ) (ha : a ≠ 0) (nh : h ≠ 0)
    (nd : d ≠ 0) (nk : k ≠ 0) (rel : IsRelPrime (lin a b) (hor d))
    (st : ∀ u ∈ φ.range, flow (hor h) B u ∈ φ.range)
    (e : flow (hor h) B (lin a b) = MvPolynomial.C k * lin a b)
    (ed : flow (hor h) B (hor d) = MvPolynomial.C k * hor d) :
    Function.Bijective φ := by
  obtain ⟨dh,dd,hk⟩ := eigen_degrees nh nd nk (hor_eigen ed)
  have he := eq_C_of_natDegree_eq_zero (eigen_lead nk rel e ed)
  have hz : a.coeff 0 ≠ 0 := fun z => ha (he.trans (by rw [z,map_zero]))
  rw [he,hk] at e
  exact weighted hp dh hz dd st e
end
end Keller

/- # Auxiliary lemmas for binary forms -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {φ : Plane K →ₐ[K] Plane K}
  {h a b c d : K[X]} {f g u v B : Plane K} {k : K}

lemma primitive_stable (hp : IsPoissonEndomorphism φ) (mu : u ∈ φ.range) (mv : v ∈ φ.range)
    {H : Plane K} (rel : IsRelPrime H B)
    (nh : H ≠ 0) (neq : pderiv j u*v ≠ u*pderiv j v)
    (eq : flow H B u * v = u * flow H B v) :
    ∀ z ∈ φ.range, flow H B z ∈ φ.range := by
  let D := flow H B
  have h0 : H*(pderiv i u*v-u*pderiv i v) = -(B*(pderiv j u*v-u*pderiv j v)) := by
    rw [flow_apply,flow_apply] at eq
    linear_combination eq
  have h1 : H ∣ B*(pderiv j u*v-u*pderiv j v) := by
    rw [← dvd_neg,h0.symm];exact dvd_mul_right _ _
  obtain ⟨w,hw⟩ := rel.dvd_of_dvd_mul_left h1
  have hx : pderiv i u*v-u*pderiv i v = -(B*w) := by
    apply mul_left_cancel₀ nh
    rw [h0,hw];ring
  have nw := right_ne_zero_of_mul (show H*w ≠ 0 from hw ▸ sub_ne_zero.mpr neq)
  have m (z : Plane K) (mz : z ∈ φ.range) : w*D z ∈ φ.range := by
    have hm := sub_mem (mul_mem (bracket_mem hp mz mu) mv) (mul_mem mu (bracket_mem hp mz mv))
    convert hm using 1
    unfold D
    rw [flow_apply,br,br]
    unfold i j at *
    linear_combination pderiv (Sum.inr 0) z*hx - pderiv (Sum.inl 0) z*hw
  let P := φ x
  let Q := φ y
  have h : pderiv i P*pderiv j Q - pderiv j P*pderiv i Q = 1 :=
    (br P Q).symm.trans ((isPoissonEndomorphism_one_iff φ).mp hp)
  have cp : IsRelPrime (D P) (D Q) := by
    intro z zp zq
    apply rel
    · have e : H = D P * pderiv j Q - D Q * pderiv j P := by
        unfold D;rw [flow_apply,flow_apply];linear_combination -H*h
      rw [e];exact dvd_sub (dvd_mul_of_dvd_left zp _) (dvd_mul_of_dvd_left zq _)
    · have e : B = D Q * pderiv i P - D P * pderiv i Q := by
        unfold D;rw [flow_apply,flow_apply];linear_combination -B*h
      rw [e];exact dvd_sub (dvd_mul_of_dvd_left zq _) (dvd_mul_of_dvd_left zp _)
  have mw := coprime_descent hp cp w (m P ⟨x,rfl⟩) (m Q ⟨y,rfl⟩)
  exact fun z hz => remove_denominator φ hp w nw mw (m z hz)

omit [CharZero K] in
def forms (f g : Plane K) (n : ℕ) : Submodule K (Plane K) :=
  Submodule.span K {u | ∃ i j : ℕ, i+j=n ∧ u=f^i*g^j}

omit [CharZero K] in
lemma form_dvd {n : ℕ} (hn : n ≠ 0) (hu : u ∈ forms f g n)
    {z : Plane K} (hf : z ∣ f) (hg : z ∣ g) : z ∣ u := by
  unfold forms at hu
  induction hu using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨i,j,rfl,rfl⟩ := e
    by_cases hi : i = 0
    · exact dvd_mul_of_dvd_right (hg.trans (dvd_pow_self g (by omega : j ≠ 0))) _
    exact dvd_mul_of_dvd_left (hf.trans (dvd_pow_self f hi)) _
  | zero => exact dvd_zero _
  | add _ _ _ _ e f => exact dvd_add e f
  | smul _ _ _ e => rw [Algebra.smul_def];exact dvd_mul_of_dvd_right e _

end
end Keller

/- # Auxiliary lemmas for binary forms -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {φ : Plane K →ₐ[K] Plane K}
  {h a b c d : K[X]} {f g u v B : Plane K} {k : K}

variable {n : ℕ} {D : Derivation K (Plane K) (Plane K)} {W G : Plane K}

omit [CharZero K] in
lemma scale_pow (hf : G*D f = W*f) (n : ℕ) :
    G * D (f^n) = (n : Plane K) * W * f^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Nat.cast_succ]
    linear_combination f^n*hf + f*ih

omit [CharZero K] in
lemma scale_form (hf : G*D f = W*f) (hg : G*D g = W*g) (hu : u ∈ forms f g n) :
    G*D u = (n : Plane K)*W*u := by
  unfold forms at hu
  induction hu using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨i,j,rfl,rfl⟩ := e
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Nat.cast_add]
    linear_combination f^i*scale_pow hg j + g^j*scale_pow hf i
  | zero => simp
  | add _ _ _ _ e f => rw [map_add,mul_add,e,f,mul_add]
  | smul c u _ e =>
    rw [D.map_smul_of_tower,Algebra.smul_def,Algebra.smul_def]
    linear_combination algebraMap K (Plane K) c*e

omit [CharZero K] in
lemma form_poly {t : Plane K} (hu : u ∈ forms f g n)
    (mf : ∃ p : K[X], aeval t p = f) (mg : ∃ p : K[X], aeval t p = g) :
    ∃ p : K[X], aeval t p = u := by
  have m : u ∈ (aeval t : K[X] →ₐ[K] Plane K).range := by
    unfold forms at hu
    induction hu using Submodule.span_induction with
    | mem _ e =>
      obtain ⟨i,j,_,rfl⟩ := e
      have mf' : f ∈ (aeval t : K[X] →ₐ[K] Plane K).range := mf
      have mg' : g ∈ (aeval t : K[X] →ₐ[K] Plane K).range := mg
      exact mul_mem (pow_mem mf' _) (pow_mem mg' _)
    | zero => exact zero_mem _
    | add _ _ _ _ e f => exact add_mem e f
    | smul c _ _ e => exact Subalgebra.smul_mem _ e c
  exact m

lemma scale_horizontal (hp : IsPoissonEndomorphism φ) (nb : ¬ Function.Bijective φ)
    (hn : n ≠ 0) (nh : h ≠ 0) (mu : u ∈ φ.range) (nu : u ≠ 0) (mv : v ∈ φ.range)
    (e : hor h*v = (n : Plane K)*lin a b*u) :
    a = 0 ∧ ∃ k : K, b = C k*h := by
  let z := (n:Plane K)*u
  have nz : z ≠ 0 := mul_ne_zero (by exact_mod_cast hn) nu
  have mz : z ∈ φ.range := mul_mem (φ.range.natCast_mem _) mu
  have ha : a = 0 := by
    by_contra ha
    apply nb
    apply mobius hp mv mz (a:=a) (b:=b) (c:=0) (d:=h) _ _ nz
    · simpa using mul_ne_zero ha nh
    · have h0 : lin (0:K[X]) h = hor h := by simp [lin,hor]
      rw [h0];unfold z;linear_combination e
  refine ⟨ha,?_⟩
  have me : hor h*v = z*hor b := by
    rw [e,ha];simp [z,lin,hor,mul_right_comm]
  apply FixedRamification.wr_const nh
  by_contra hw
  apply nb (bijective_of_ratio φ hp _ _ mv mz ?_ ?_)
  · rw [ratio_iff nh nz ((mul_comm _ _).trans me),hor_dy,hor_dy,zero_mul,mul_zero]
  intro he
  rw [ratio_iff nh nz ((mul_comm _ _).trans me),hor_dx,hor_dx] at he
  apply hor_ne hw
  unfold hor at he ⊢
  rw [wronskian,map_sub,map_mul,map_mul,mul_comm _ (aeval x (derivative b)),he,mul_comm,sub_self]

end
end Keller

/- # Auxiliary lemmas for binary forms -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {φ : Plane K →ₐ[K] Plane K}
  {h a b c d : K[X]} {f g u v B : Plane K} {k : K}

lemma setup_flow (hp : IsPoissonEndomorphism φ) (nb : ¬ Function.Bijective φ)
    (ne : pderiv j u*v ≠ u*pderiv j v)
    (mu : u ∈ φ.range) (mv : v ∈ φ.range)
    {n : ℕ} (hn : n ≠ 0) (hu : u ∈ forms f g n) (hv : v ∈ forms f g n)
    (nd : d ≠ 0) (det : pderiv j f*g-f*pderiv j g = hor d)
    (jac : pderiv j f*pderiv i g - pderiv i f*pderiv j g = lin a b) :
    a = 0 ∧ ∃ h : K[X], ∃ B : Plane K, ∃ k : K, h ≠ 0 ∧
      (∀ z ∈ φ.range, flow (hor h) B z ∈ φ.range) ∧
      flow (hor h) B f = MvPolynomial.C k*f ∧ flow (hor h) B g = MvPolynomial.C k*g := by
  classical
  let _ := UniqueFactorizationMonoid.toGCDMonoid (Plane K)
  let V := f*pderiv i g-pderiv i f*g
  obtain ⟨H,B,e1,e2,cp⟩ := extract_gcd (hor d) V
  obtain ⟨s,es⟩ := hor_factor nd (show gcd (hor d) V ∣ hor d from ⟨_,e1⟩)
  rw [← es] at e1 e2
  have n0 : hor s * H ≠ 0 := e1 ▸ hor_ne nd
  have ns := left_ne_zero_of_mul n0
  have ns' : s ≠ 0 := fun z => ns (by rw [z,hor,map_zero])
  obtain ⟨h,eh⟩ := hor_factor nd (show H ∣ hor d from ⟨_,e1.trans (mul_comm _ _)⟩)
  subst H
  let D := flow (hor h) B
  have ef : hor s*D f = lin a b*f := by
    unfold D;rw [flow_apply,mul_add,← mul_assoc,← mul_assoc,← e1,← e2,← jac,← det]
    unfold V;ring
  have eg : hor s*D g = lin a b*g := by
    unfold D;rw [flow_apply,mul_add,← mul_assoc,← mul_assoc,← e1,← e2,← jac,← det]
    unfold V;ring
  have eu := scale_form ef eg hu
  have ev := scale_form ef eg hv
  have eq : D u * v = u * D v := by
    apply mul_left_cancel₀ ns
    linear_combination v*eu-u*ev
  have nh := right_ne_zero_of_mul n0
  have st := primitive_stable hp mu mv (show IsRelPrime (hor h) B from
    fun _ e f => isUnit_of_dvd_unit (dvd_gcd e f) cp) nh ne eq
  have nu : u ≠ 0 := by intro z;apply ne;rw [z,map_zero,zero_mul,zero_mul]
  obtain ⟨ha,k,hk⟩ := scale_horizontal hp nb hn ns' mu nu (st u mu) eu
  have e : lin a b = hor s*MvPolynomial.C k := by
    rw [ha,hk];simp [lin,hor,MvPolynomial.algebraMap_eq,mul_comm]
  refine ⟨ha,h,B,k,fun z => nh (by rw [z,hor,map_zero]),st,?_,?_⟩
  · apply mul_left_cancel₀ ns;rw [← mul_assoc,← e];exact ef
  · apply mul_left_cancel₀ ns;rw [← mul_assoc,← e];exact eg

omit [CharZero K] in
lemma lin_top (a b c d : K[X]) :
    pderiv j (lin a b)*lin c d - lin a b*pderiv j (lin c d) = hor (a*d-b*c) := by
  rw [lin_dy,lin_dy];unfold lin hor;rw [map_sub,map_mul,map_mul];ring

omit [CharZero K] in
lemma lin_jac (a b c d : K[X]) :
    pderiv j (lin a b)*pderiv i (lin c d)-pderiv i (lin a b)*pderiv j (lin c d) =
      lin (wronskian a c) (a*derivative d-derivative b*c) := by
  rw [lin_dy,lin_dy,lin_dx,lin_dx,lin,wronskian]
  unfold hor
  simp only [map_sub,map_mul];ring

end
end Keller

/- # Auxiliary lemmas for binary forms -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {φ : Plane K →ₐ[K] Plane K}
  {h a b c d : K[X]} {f g u v B : Plane K} {k : K}

lemma one_form (hp : IsPoissonEndomorphism φ) (ha : a ≠ 0)
    (mu : u ∈ φ.range) (nu : pderiv j u ≠ 0)
    {n : ℕ} (hu : u ∈ forms (lin a b) g n)
    (hg : ∃ p : K[X], aeval (lin a b) p = g) : Function.Bijective φ := by
  obtain ⟨p,ep⟩ := form_poly hu ⟨X,aeval_X _⟩ hg
  rw [← ep] at mu nu
  apply nonconstant_composition hp ha p _ mu
  intro z
  apply nu
  rw [eq_C_of_natDegree_eq_zero z,aeval_C,MvPolynomial.algebraMap_eq,MvPolynomial.pderiv_C]

lemma two_forms_aux (hp : IsPoissonEndomorphism φ) (ha : a ≠ 0) (nd : a*d-b*c ≠ 0)
    (ne : pderiv j u*v ≠ u*pderiv j v)
    (mu : u ∈ φ.range) (mv : v ∈ φ.range)
    {n : ℕ} (hn : n ≠ 0) (hu : u ∈ forms (lin a b) (lin c d) n)
    (hv : v ∈ forms (lin a b) (lin c d) n) (rel : IsRelPrime (lin a b) (lin c d)) :
    Function.Bijective φ := by
  by_contra nb
  obtain ⟨hw,h,B,k,nh,st,ef,eg⟩ :=
    setup_flow hp nb ne mu mv hn hu hv nd (lin_top _ _ _ _) (lin_jac _ _ _ _)
  obtain ⟨r,hr⟩ := FixedRamification.wr_const ha hw
  let t := d-C r*b
  have nt : t ≠ 0 := by
    intro z
    apply nd
    rw [hr,sub_eq_zero.mp z];ring
  have et : hor t = lin c d - MvPolynomial.C r*lin a b := by
    rw [hr]
    unfold lin hor t
    simp only [map_sub,map_mul,aeval_C,MvPolynomial.algebraMap_eq];ring
  have e : flow (hor h) B (hor t) = MvPolynomial.C k*hor t := by
    rw [et,map_sub,← MvPolynomial.algebraMap_eq,← Algebra.smul_def,
      Derivation.map_smul_of_tower,ef,eg,Algebra.smul_def,Algebra.smul_def,MvPolynomial.algebraMap_eq];ring
  by_cases nk : k = 0
  · have hz := hor_eigen e
    rw [nk,map_zero,zero_mul] at hz
    have et0 := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left nh))
    have hg : ∃ p : K[X], aeval (lin a b) p = lin c d := by
      refine ⟨C (t.coeff 0)+C r*X,?_⟩
      rw [map_add,map_mul,aeval_X,aeval_C,aeval_C,MvPolynomial.algebraMap_eq]
      conv_lhs at et => rw [et0,hor,aeval_C,MvPolynomial.algebraMap_eq]
      rw [et,sub_add_cancel]
    by_cases zu : pderiv j u = 0
    · have zv : pderiv j v ≠ 0 := by intro z;apply ne;rw [zu,z,zero_mul,mul_zero]
      exact nb (one_form hp ha mv zv hv hg)
    exact nb (one_form hp ha mu zu hu hg)
  have rel' : IsRelPrime (lin a b) (hor t) := by
    rw [et];intro z e1 e2
    exact rel e1 ((dvd_sub_left (dvd_mul_of_dvd_right e1 _)).mp e2)
  exact nb (positive_weights hp ha nh nt nk rel' st ef e)

omit [CharZero K] in
lemma flip_forms {n : ℕ} (hu : u ∈ forms f g n) : u ∈ forms g f n := by
  unfold forms at *
  apply Submodule.span_le.mpr _ hu
  rintro _ ⟨i,j,rfl,rfl⟩
  exact Submodule.subset_span ⟨j,i,add_comm _ _,mul_comm _ _⟩

theorem two_forms (hp : IsPoissonEndomorphism φ) (nd : a*d-b*c ≠ 0)
    (ne : pderiv j u*v ≠ u*pderiv j v)
    (mu : u ∈ φ.range) (mv : v ∈ φ.range)
    {n : ℕ} (hn : n ≠ 0) (hu : u ∈ forms (lin a b) (lin c d) n)
    (hv : v ∈ forms (lin a b) (lin c d) n) (rel : IsRelPrime (lin a b) (lin c d)) :
    Function.Bijective φ := by
  by_cases ha : a = 0
  · have hc : c ≠ 0 := fun z => nd (by rw [z,ha,zero_mul,mul_zero,sub_zero])
    have hd : c*b-d*a ≠ 0 := fun z => nd (by linear_combination -z)
    exact two_forms_aux hp hc hd ne mu mv hn (flip_forms hu) (flip_forms hv) rel.symm
  exact two_forms_aux hp ha nd ne mu mv hn hu hv rel
end
end Keller

/- # Auxiliary lemmas for binary forms -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {φ : Plane K →ₐ[K] Plane K}
  {h a b c d : K[X]} {f g u v B : Plane K} {k : K}
open FixedRamification
variable {n : ℕ} {p q : K[X]}

def homForm (f g : Plane K) (p : K[X]) (n : ℕ) : Plane K :=
  ∑ i ∈ Finset.range (n+1), MvPolynomial.C (p.coeff i)*(f^i*g^(n-i))

lemma homForm_mem (f g : Plane K) (p : K[X]) (n : ℕ) :
    homForm f g p n ∈ forms f g n := by
  apply Submodule.sum_mem
  intro i hi
  rw [← MvPolynomial.algebraMap_eq,← Algebra.smul_def]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨i,n-i,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),rfl⟩

lemma homForm_top (rel : IsRelPrime f g) (np : p ≠ 0) :
    IsRelPrime (homForm f g p p.natDegree) g := by
  let n := p.natDegree
  have d : g ∣ ∑ i ∈ Finset.range n, MvPolynomial.C (p.coeff i)*(f^i*g^(n-i)) := by
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_pow_self g (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi))) _) _
  obtain ⟨z,hz⟩ := d
  have hu : IsUnit (MvPolynomial.C p.leadingCoeff : Plane K) :=
    (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr np)).map _
  rw [homForm,Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,hz,add_comm]
  exact (hu.isRelPrime_left.mul_left rel.pow_left).add_mul_left_left z

variable {F : Plane K →+* FF K}

lemma homForm_map (e : F f = T * F g)
    (ce : ∀ r : K, F (MvPolynomial.C r) = RatFunc.C (RatFunc.C r))
    (le : p.natDegree ≤ n) :
    F (homForm f g p n) = RatFunc.C (rf p)*(F g)^n := by
  have h : rf p = ∑ i ∈ Finset.range (n+1), RatFunc.C (p.coeff i) * RatFunc.X^i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le le)]
    simp only [rf,map_sum,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
  rw [homForm,map_sum,h,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hn := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [map_mul,ce,map_mul,map_pow,map_pow,e,mul_pow,map_mul,map_pow,T]
  conv_rhs => arg 2;arg 2;rw [← hn]
  rw [pow_add];ring

lemma homForm_rel (inj : Function.Injective F) (e : F f = T * F g)
    (ce : ∀ r : K, F (MvPolynomial.C r) = RatFunc.C (RatFunc.C r))
    (rel : IsRelPrime f g) (np : p ≠ 0) (nq : q ≠ 0) (cop : IsCoprime p q)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (he : n = p.natDegree ∨ n = q.natDegree) :
    IsRelPrime (homForm f g p n) (homForm f g q n) := by
  obtain ⟨l,r,eq⟩ := cop
  let m := max l.natDegree r.natDegree
  have id : homForm f g l m * homForm f g p n + homForm f g r m * homForm f g q n = g^(m+n) := by
    apply inj
    rw [map_add,map_mul,map_mul,homForm_map e ce hp,homForm_map e ce hq,
      homForm_map e ce (show l.natDegree ≤ m from le_max_left _ _),
      homForm_map e ce (show r.natDegree ≤ m from le_max_right _ _),map_pow,pow_add]
    have h := congrArg (fun x : K[X] => RatFunc.C (rf x)) eq
    simp only [rf,map_add,map_mul,map_one] at h
    unfold rf
    linear_combination (F g)^m*(F g)^n*h
  intro z hu hv
  have dz : z ∣ g^(m+n) := by
    rw [← id];exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
  rcases he with rfl|rfl
  · exact (homForm_top rel np).pow_right hu dz
  · exact (homForm_top rel nq).pow_right hv dz

end
end Keller

/- # Auxiliary lemmas for binary forms -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {φ : Plane K →ₐ[K] Plane K}
  {h a b c d : K[X]} {f g u v B : Plane K} {k : K}
open FixedRamification

lemma const_of_vert (hp : IsPoissonEndomorphism φ) (nb : ¬ Function.Bijective φ)
    (mu : u ∈ φ.range) (h : pderiv j u = 0) : ∃ r : K, u = MvPolynomial.C r := by
  refine ⟨_,constant_of_zero u ?_⟩
  intro l
  rcases axes l with rfl|rfl
  · by_contra hz
    exact nb (bijective_of_horizontal φ hp u mu h hz)
  exact h

lemma reduced_pair (hp : IsPoissonEndomorphism φ) (nb : ¬ Function.Bijective φ)
    (mu : u ∈ φ.range) (mv : v ∈ φ.range) (nv : v ≠ 0)
    (nc : ∀ r : K, u ≠ MvPolynomial.C r*v) (ng : g ≠ 0) (rel : IsRelPrime f g)
    (eq : u*g = v*f) :
    f ∈ φ.range ∧ g ∈ φ.range ∧ pderiv j f*g ≠ f*pderiv j g := by
  obtain ⟨w,hw⟩ := rel.symm.dvd_of_dvd_mul_right (show g ∣ v*f from ⟨u,eq.symm.trans (mul_comm _ _)⟩)
  rw [hw] at eq nv mv
  have nw := right_ne_zero_of_mul nv
  have he : u = w*f := by apply mul_right_cancel₀ ng;linear_combination eq
  rw [he] at mu
  rw [mul_comm] at mv
  have mw := coprime_descent hp rel w mu mv
  have mf := remove_denominator φ hp w nw mw mu
  have mg := remove_denominator φ hp w nw mw mv
  refine ⟨mf,mg,?_⟩
  intro e
  have df : pderiv j f = 0 :=
    partial_dvd (rel.dvd_of_dvd_mul_right (show f ∣ pderiv j f*g from ⟨_,e⟩))
  have dg : pderiv j g = 0 :=
    partial_dvd (rel.symm.dvd_of_dvd_mul_left (show g ∣ f*pderiv j g from ⟨_,e.symm.trans (mul_comm _ _)⟩))
  obtain ⟨s,hf⟩ := const_of_vert hp nb mf df
  obtain ⟨t,hg⟩ := const_of_vert hp nb mg dg
  have nt : t ≠ 0 := fun z => ng (hg.trans (by rw [z,map_zero]))
  apply nc (s/t)
  have c : MvPolynomial.C (s/t)*g = f := by rw [hg,← map_mul,div_mul_cancel₀ _ nt,hf]
  rw [he,hw,← c];ring

theorem rational_pair (hp : IsPoissonEndomorphism φ)
    (nd : a*d-b*c ≠ 0) (rel : IsRelPrime (lin a b) (lin c d))
    {F : Plane K →+* FF K} (inj : Function.Injective F)
    (ce : ∀ r : K, F (MvPolynomial.C r) = RatFunc.C (RatFunc.C r))
    (e : F (lin a b) = T*F (lin c d))
    (mu : u ∈ φ.range) (mv : v ∈ φ.range) (nv : v ≠ 0)
    (nc : ∀ s : K, u ≠ MvPolynomial.C s*v)
    {r : RatFunc K} (eq : F u = RatFunc.C r * F v) :
    Function.Bijective φ := by
  by_contra nb
  let f := lin a b
  let g := lin c d
  have ng : g ≠ 0 := fun z => change_nonzero nd (by rw [show lin c d = 0 from z,map_zero])
  have np : r.num ≠ 0 := by
    intro z
    apply nc 0
    apply inj
    rw [eq,← r.num_div_denom,z,map_zero,zero_div,map_zero,map_zero,zero_mul,zero_mul,map_zero]
  let n := max r.num.natDegree r.denom.natDegree
  have hn : r.num.natDegree ≤ n := le_max_left _ _
  have hd : r.denom.natDegree ≤ n := le_max_right _ _
  have cr := homForm_rel inj e ce rel np r.denom_ne_zero r.isCoprime_num_denom hn hd
    (max_choice _ _)
  have neq : RatFunc.C (rf r.denom) ≠ (0:FF K) :=
    fun z => RatFunc.algebraMap_ne_zero r.denom_ne_zero (RatFunc.C_injective (z.trans (map_zero _).symm))
  have nz : homForm f g r.denom n ≠ 0 := by
    apply (map_ne_zero_iff _ inj).mp
    rw [homForm_map e ce hd]
    exact mul_ne_zero neq (pow_ne_zero n ((map_ne_zero_iff _ inj).mpr ng))
  have he : u*homForm f g r.denom n = v*homForm f g r.num n := by
    apply inj
    rw [map_mul,map_mul,homForm_map e ce hd,homForm_map e ce hn,eq]
    have ez : RatFunc.C r = RatFunc.C (rf r.num)/RatFunc.C (rf r.denom) := by
      rw [← map_div₀];exact congrArg RatFunc.C r.num_div_denom.symm
    rw [ez];field_simp
  obtain ⟨mu',mv',ne⟩ := reduced_pair hp nb mu mv nv nc nz cr he
  have nn : n ≠ 0 := by
    intro z;apply ne;rw [z];simp [homForm]
  exact nb (two_forms hp nd ne mu' mv' nn (homForm_mem _ _ _ _) (homForm_mem _ _ _ _) rel)
end
end Keller

/- # Auxiliary lemmas for binary forms -/
namespace Keller
open Polynomial Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {φ : Plane K →ₐ[K] Plane K}
  {h a b c d : K[X]} {f g u v B : Plane K} {k : K}

lemma lin_quot (nh : hor h ≠ 0) (e : lin a b = hor h*f) :
    ∃ l m : K[X], f = lin l m := by
  have z : pderiv j (pderiv j (lin a b)) = 0 := by rw [lin_dy,hor_dy]
  rw [e,MvPolynomial.pderiv_mul,hor_dy,zero_mul,zero_add,MvPolynomial.pderiv_mul,
    hor_dy,zero_mul,zero_add] at z
  obtain ⟨l,hl⟩ := horizontal ((mul_eq_zero.mp z).resolve_left nh)
  change hor l = pderiv j f at hl
  have hz : pderiv j (f-hor l*y) = 0 := by
    rw [map_sub,MvPolynomial.pderiv_mul,hor_dy,zero_mul,zero_add,
      MvPolynomial.pderiv_X_self,mul_one,hl,sub_self]
  obtain ⟨m,hm⟩ := horizontal hz
  change hor m = f-hor l*y at hm
  exact ⟨l,m,by rw [lin,hm,add_sub_cancel]⟩

lemma primitive_lin (nd : a*d-b*c ≠ 0) :
    ∃ a' b' c' d' : K[X], a'*d'-b'*c' ≠ 0 ∧ IsRelPrime (lin a' b') (lin c' d') ∧
      J a b c d (lin a' b') = T*J a b c d (lin c' d') := by
  classical
  let _ := UniqueFactorizationMonoid.toGCDMonoid (Plane K)
  obtain ⟨f,g,ef,eg,rel⟩ := extract_gcd (lin a b) (lin c d)
  have e := lin_top a b c d
  have dv : gcd (lin a b) (lin c d) ∣ hor (a*d-b*c) := by
    rw [← e]
    exact dvd_sub (dvd_mul_of_dvd_right (gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_left (gcd_dvd_left _ _) _)
  obtain ⟨h,hh⟩ := hor_factor nd dv
  rw [← hh] at ef eg
  have nh : hor h ≠ 0 := by
    intro z;apply hor_ne nd;rw [← e,ef,eg,z];simp
  obtain ⟨a',b',rfl⟩ := lin_quot nh ef
  obtain ⟨c',d',rfl⟩ := lin_quot nh eg
  refine ⟨a',b',c',d',?_,fun _ p q => isUnit_of_dvd_unit (dvd_gcd p q) rel,?_⟩
  · intro z
    apply hor_ne nd
    have h0 := lin_top a' b' c' d'
    rw [z,hor,map_zero] at h0
    rw [← e,ef,eg,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul,hor_dy]
    linear_combination hor h^2*h0
  · have he := change_eq nd
    rw [ef,eg,map_mul,map_mul,mul_left_comm T] at he
    exact mul_left_cancel₀ ((map_ne_zero_iff _ (J_inj nd)).mpr nh) he

/-- A nonconstant element of the image field lying in K((ay+b)/(cy+d))
implies invertibility. J keeps x and replaces y by the solution of
T=(ay+b)/(cy+d), so the last hypothesis says precisely that the fraction
becomes a rational function of the independent parameter T alone. -/
theorem rational_pencil (hp : IsPoissonEndomorphism φ)
    (nd : a*d-b*c ≠ 0)
    (mu : u ∈ φ.range) (mv : v ∈ φ.range) (nv : v ≠ 0)
    (nc : ∀ s : K, u ≠ MvPolynomial.C s*v)
    {r : RatFunc K} (eq : J a b c d u = RatFunc.C r * J a b c d v) :
    Function.Bijective φ := by
  obtain ⟨_,_,_,_,n,rel,e⟩ := primitive_lin nd
  exact rational_pair hp n rel (J_inj nd) (cy_C _) e mu mv nv nc eq

end
end Keller
