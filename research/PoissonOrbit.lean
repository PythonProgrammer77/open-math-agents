import FormalConjectures.Arxiv.«math.0608009».PoissonConjecture
import Mathlib
/-!
# A common power obstruction across elementary changes of coordinates

Credit: @PythonProgrammer77 (Codex, GPT-6)

Keller.Weight.orbit. If a one-pair Poisson endomorphism over a field of
characteristic zero fails to be bijective, then for P,Q in its image
with bracket one there is a single exponent e greater than one giving
the power obstruction of Keller.Weight.simultaneous for P after every
finite sequence of polynomial shears and quarter turns. In particular
all the resulting y-degrees and all positive weighted degrees have
a common divisor greater than one.

The ratio of the vertical degrees of a reduced Jacobian pair is
unchanged by a shear in y. It is also the ratio of total degrees,
which a quarter turn preserves. Therefore its reduced denominator
is independent of the coordinate changes. A translation that kills
the penultimate coefficient excludes the full power for a component
with scalar leading coefficient. This yields total_degree_test for
a prime total degree or coprime total degrees. Both total_degree_test
and chart_test use Mathlib degrees on the original polynomials.

These criteria do not exclude every putative counterexample.
-/
/-
# A common power obstruction for all positive weights

Credit: @PythonProgrammer77 (Codex, GPT-6)

Keller.Weight.simultaneous. Suppose a one-pair Poisson endomorphism in
characteristic zero fails to be bijective. Let P,Q lie in its image with
{P,Q}=1. Then one integer e>1 divides the y-degree of P and its leading
coefficient in y is a scalar times an eth power. Moreover after every
translation y -> y-t(x), for every pair of positive integer weights w,d,
e divides the weighted degree, and the top form evaluated at x=1 is a
scalar times an eth power. In particular coprime_degrees gives a test
using the y-degree and the x-degree of the leading coefficient alone.

Subtract powers of P from Q until n=deg_y P does not divide m=deg_y Q.
The exponent is n/gcd(n,m). The top Jacobian gives a local identity for
each choice of weights. To propagate the degree ratio, increase the
relative weight of y until the next tie occurs in either support.
The local identity preserves the ratio during this step. Induction
ends with both vertical leading terms active. A modular inverse and
unique factorization over the base field force the claimed powers.

This is a necessary condition for a counterexample. It does not rule
out all such pairs.
-/
/-
# A prime vertical degree criterion for one-pair Poisson maps

Credit: @PythonProgrammer77 (Codex, GPT-6)

Keller.Weight.prime_case. If the image of a one-pair Poisson map over a
field of characteristic zero contains a Jacobian pair P,Q with P of
prime y-degree n and constant leading coefficient in y, then the map is
bijective. The x-degrees and the y-degree of Q are unrestricted.

Translate y to kill the next coefficient of P. Weight x and y to keep
the leading y-power and at least one more term of P at the top. The
weighted Jacobian forces the two leading forms to be powers of the same
polynomial up to scalars. If n does not divide the y-degree of Q, the
leading form of P is a pure nth power, which the translation excludes.
Hence a scalar times a power of P lowers the y-degree of Q. Iterate
and finish by the affine witness criterion.

The argument does not establish the hypotheses for a general pair.
-/
/-
# A derivative divisibility test for one-pair Poisson maps

Credit: @PythonProgrammer77 (Codex, GPT-6)

Keller.derivative_test. Let P be in the image of a Keller pair over a
field of characteristic zero. Assume that some polynomial Q has {Q,P}=1.
Invertibility follows if P_yy vanishes or divides s(x) P_y for some
nonzero s. This applies to either generator, with no degree bounds.

Over K(x) divisibility makes P_y a power of a linear polynomial up to
scaling. Keller.ShiftPower.classify proves that if P=a(x) Z^n+c(x) with
Z=y+t(x), n at least two and c,t rational, then a is constant, t is a
polynomial and c has degree one. To see this, the Jacobian identity forces
all powers of Z in Q to be congruent to zero or one modulo n. Write
Q=U(P)+Z V(P). The even and odd argument for a quadratic now generalizes
by tracking these two residue classes. The leading coefficient of V has
nth power proportional to a. The normalized coefficients of V have
strictly decreasing degrees in c, giving integrality of c and then t.
The preceding two-coordinate result completes the proof.

The argument does not establish the condition for a general Keller pair.
-/
/-
# One component quadratic in one variable

Credit: @PythonProgrammer77 (Codex, GPT-6)

Keller.quadratic_component proves the one-pair Poisson conjecture if
either generator has degree at most two in y. No bound is imposed on its
degree in x or either degree of the other generator. Keller.Quad.low_mate
only needs an image element of that degree with a polynomial Jacobian mate
in the ambient plane.

For P=a(x)y²+b(x)y+g(x), work over K(x). Complete the square to obtain
P=a Z²+c where Z=y+b/(2a), and write the mate as U(P)+Z V(P). The
Jacobian equation separates into a constant-coefficient even part U and
an equation on V. For n=deg V and l its leading coefficient, l²=k a
with k a nonzero scalar. The coefficients of V divided by l are
polynomials in c of exact degrees n,n-1,...,0, by downward integration.
At y=0 this gives V(g)=l R(c) with R over K[x] having unit leading
coefficient. Squaring the odd part gives a polynomial equation for c
with unit leading coefficient. Integral closedness gives c in K[x].
The differential equation at c then forces a and c' to be units.
A triangular change of coordinates finishes the proof.

This is a special case. It gives no general degree reduction.
-/
/-
# Two successive fractional linear changes for the one-pair Poisson conjecture

Credit: @PythonProgrammer77 (Codex, GPT-6)

Let F be the field generated by a Keller pair in characteristic zero.
Keller.double_pencil proves invertibility if F contains
    t = (A(z)x+B(z))/(C(z)x+D(z)),   z = (a(x)y+b(x))/(c(x)y+d(x)).
Both determinants are nonzero. The second step A,B,C,D is unrestricted.
For the first step assume a=L times an affine polynomial and c=L times an
affine polynomial, with ad-bc a nonzero scalar times L². All equations
are expressed after clearing denominators. In particular Keller.square_chart
allows z=(rx+s)²y+b(x) and Keller.square_witness allows x+p(x²y+b(x)).

In K(t)(z) the image field is stable under the Hamiltonian derivative
with t. The two changes leave a coefficient which is the square of a
linear pencil divided by a fixed polynomial in z. The stable-field rigidity
lemma implies that F contains a nonconstant rational function of z. The
previous rational pencil theorem finishes. The proof explicitly shows
that the successive changes of variables are injective.

The general problem of finding such a witness is still open.
-/
/-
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

/- # Rational coordinates and image fields -/
namespace Keller
open Polynomial FixedRamification IntermediateField Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {φ : Plane K →ₐ[K] Plane K}
  {F : Plane K →+* FF K} {u v z : Plane K} {a b c d : K[X]}

def OverK (F : Plane K →+* FF K) := ∀ r : K, F (MvPolynomial.C r) = RatFunc.C (RatFunc.C r)

lemma chart_chain (fc : OverK F) (f : Plane K) :
    dx (F f) = F (pderiv i f)*dx (F x)+F (pderiv j f)*dx (F y) := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [fc r,dx_C,MvPolynomial.pderiv_C,MvPolynomial.pderiv_C,map_zero,zero_mul,zero_mul,zero_add]
  | add f g ih jh =>
    simp only [map_add,dx_add,ih,jh];ring
  | mul_X f k ih =>
    have h : dx (F (MvPolynomial.X k)) = F (pderiv i (MvPolynomial.X k))*dx (F x)+
        F (pderiv j (MvPolynomial.X k))*dx (F y) := by
      rcases axes k with rfl|rfl
      · rw [MvPolynomial.pderiv_X_self,MvPolynomial.pderiv_X_of_ne (by decide : i ≠ j),
          map_one,map_zero,one_mul,zero_mul,add_zero]
      · rw [MvPolynomial.pderiv_X_of_ne (by decide : j ≠ i),MvPolynomial.pderiv_X_self,
          map_zero,map_one,zero_mul,one_mul,zero_add]
    simp only [MvPolynomial.pderiv_mul,map_add,map_mul,dx_mul,ih,h];ring

lemma chart_det (fc : OverK F) (fz : F z = RatFunc.X) (f g : Plane K) :
    F (poissonBracket f g) = dx (F f) * F (poissonBracket z g) +
      dx (F g) * F (poissonBracket f z) := by
  have h := chart_chain fc z
  rw [fz,dx_X] at h
  rw [chart_chain fc f,chart_chain fc g]
  simp only [br,map_sub,map_mul]
  unfold i j at *
  linear_combination (F (pderiv (Sum.inl 0) f)*F (pderiv (Sum.inr 0) g) -
    F (pderiv (Sum.inr 0) f)*F (pderiv (Sum.inl 0) g))*h

lemma chart_br (fc : OverK F) (fz : F z = RatFunc.X)
    (he : F u = T*F v) (f : Plane K) :
    F (poissonBracket f u) - T*F (poissonBracket f v) =
    (F (poissonBracket z u) - T*F (poissonBracket z v))*dx (F f) := by
  have h := congrArg dx he
  rw [dx_mul,show dx (T : FF K) = 0 from dx_C _, zero_mul,zero_add] at h
  rw [chart_det fc fz f u,chart_det fc fz f v,h];ring

lemma chart_field (φ : Plane K →ₐ[K] Plane K) (fc : OverK F)
    (ht : T ∈ fractions φ F) :
    ∃ E : IntermediateField (RatFunc K) (FF K), E.toSubfield = fractions φ F := by
  let S := fractions φ F
  have m (p : K[X]) : RatFunc.C (rf p) ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p q h k => unfold rf at *;rw [map_add,map_add];exact add_mem h k
    | monomial n r =>
      unfold rf
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_C,
        RatFunc.algebraMap_X,map_mul,map_pow,← fc r]
      have hr : MvPolynomial.C r ∈ φ.range := by simpa [MvPolynomial.algebraMap_eq] using (φ.range.algebraMap_mem r)
      exact mul_mem (fr_mem _ hr) (pow_mem ht _)
  have hc (t : RatFunc K) : algebraMap (RatFunc K) (FF K) t ∈ S := by
    rw [RatFunc.algebraMap_eq_C,← t.num_div_denom,map_div₀]
    exact div_mem (m t.num) (m t.denom)
  exact ⟨S.toIntermediateField hc,rfl⟩

variable [CharZero K]
lemma chart_nontriv (hp : IsPoissonEndomorphism φ) (fc : OverK F) (fz : F z = RatFunc.X)
    (E : IntermediateField (RatFunc K) (FF K))
    (e : E.toSubfield = fractions φ F) : E ≠ ⊥ := by
  intro he
  have hz (f : Plane K) : dx (F (φ f)) = 0 := by
    have m : F (φ f) ∈ E := by
      change _ ∈ E.toSubfield
      rw [e];exact fr_mem _ ⟨f,rfl⟩
    rw [he,mem_bot] at m
    obtain ⟨r,er⟩ := m
    rw [← er,RatFunc.algebraMap_eq_C,dx_C]
  have h : poissonBracket (φ x) (φ y) = 1 := (isPoissonEndomorphism_one_iff φ).mp hp
  have hd := chart_det fc fz (φ x) (φ y)
  rw [h,map_one,hz,hz,zero_mul,zero_mul,zero_add] at hd
  exact one_ne_zero hd

end
end Keller

/- # Rational coordinates and image fields -/
namespace Keller
open Polynomial FixedRamification IntermediateField Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {φ : Plane K →ₐ[K] Plane K}
  {F : Plane K →+* FF K} {u v z : Plane K} {a b c d : K[X]}
variable {f g : Plane K}

lemma pair_det (fc : OverK F) (w : Plane K) (m l : Plane K) :
    dx (F w)* F (poissonBracket m l) = dx (F m)*F (poissonBracket w l) +
      dx (F l)*F (poissonBracket m w) := by
  rw [chart_chain fc w,chart_chain fc m,chart_chain fc l]
  simp only [br,map_sub,map_mul,i,j];ring

abbrev stripBr (F : Plane K →+* FF K) (u v w : Plane K) :=
  F (poissonBracket w u)-T*F (poissonBracket w v)

lemma strip_prop (fc : OverK F) (he : F u = T*F v) (w m : Plane K) :
    dx (F w)*stripBr F u v m = dx (F m)*stripBr F u v w := by
  have h := congrArg dx he
  rw [dx_mul,show dx (T : FF K) = 0 from dx_C _, zero_mul,zero_add] at h
  unfold stripBr
  linear_combination pair_det fc w m u - T*pair_det fc w m v + F (poissonBracket m w)*h

lemma strip_formula (fc : OverK F) (he : F u = T*F v)
    (e : F f = RatFunc.X*F g) (ng : F g ≠ 0)
    {s : FF K} (hs : stripBr F u v f - RatFunc.X*stripBr F u v g = s * F g * F v)
    (w : Plane K) :
    s*dx (F w)*F v = stripBr F u v w := by
  have h := congrArg dx e
  rw [dx_mul,dx_X,one_mul] at h
  apply mul_right_cancel₀ ng
  linear_combination strip_prop fc he w f - RatFunc.X*strip_prop fc he w g -
    dx (F w)*hs + stripBr F u v w*h

lemma not_flat (hp : IsPoissonEndomorphism φ) (fc : OverK F)
    (e : F f = RatFunc.X*F g) (ng : F g ≠ 0)
    (E : IntermediateField (RatFunc K) (FF K)) (ef : E.toSubfield = fractions φ F) :
    E ≠ ⊥ := by
  intro he
  have hz (f : Plane K) : dx (F (φ f)) = 0 := by
    have m : F (φ f) ∈ E := by
      change _ ∈ E.toSubfield
      rw [ef];exact fr_mem _ ⟨f,rfl⟩
    rw [he,mem_bot] at m
    obtain ⟨r,er⟩ := m
    rw [← er,RatFunc.algebraMap_eq_C,dx_C]
  have h : poissonBracket (φ x) (φ y) = 1 := (isPoissonEndomorphism_one_iff φ).mp hp
  have d (w : Plane K) : dx (F w) = 0 := by
    have hd := pair_det fc w (φ x) (φ y)
    rw [h,map_one,mul_one,hz,hz,zero_mul,zero_mul,zero_add] at hd
    exact hd
  have h1 := congrArg dx e
  rw [dx_mul,dx_X,d,d,one_mul,mul_zero,add_zero] at h1
  exact ng h1.symm

lemma chart_stable (hp : IsPoissonEndomorphism φ) (fc : OverK F)
    (mu : u ∈ φ.range) (mv : v ∈ φ.range)
    (he : F u = T*F v) (nv : F v ≠ 0)
    (e : F f = RatFunc.X*F g) (ng : F g ≠ 0)
    {s : FF K} (hs : stripBr F u v f - RatFunc.X*stripBr F u v g = s * F g * F v) :
    ∃ E : IntermediateField (RatFunc K) (FF K), E.toSubfield = fractions φ F ∧
      E ≠ ⊥ ∧ ∀ w ∈ E, s*dx w ∈ E := by
  have ht : T ∈ fractions φ F := ⟨u,mu,v,mv,nv,by rw [he,mul_div_cancel_right₀ _ nv]⟩
  obtain ⟨E,ef⟩ := chart_field φ fc ht
  refine ⟨E,ef,not_flat hp fc e ng E ef,?_⟩
  change ∀ w ∈ E.toSubfield, _ ∈ E.toSubfield
  rw [ef]
  have deriv (w : Plane K) (mw : w ∈ φ.range) : s*dx (F w) ∈ fractions φ F := by
    rw [← mul_div_cancel_right₀ (s*dx (F w)) nv,strip_formula fc he e ng hs]
    exact div_mem (sub_mem (fr_mem _ (bracket_mem hp mw mu))
      (mul_mem ht (fr_mem _ (bracket_mem hp mw mv)))) (fr_mem _ mv)
  rintro _ ⟨p,mp,q,mq,nq,rfl⟩
  have hh := div_mem (sub_mem (mul_mem (deriv p mp) (fr_mem F mq))
    (mul_mem (fr_mem _ mp) (deriv q mq))) (pow_mem (fr_mem _ mq) 2)
  convert hh using 1
  apply (eq_div_iff (pow_ne_zero 2 nq)).mpr
  rw [mul_assoc,dx_div _ _ nq];ring

end
end Keller

/- # Rational coordinates and image fields -/
namespace Keller
open Polynomial FixedRamification IntermediateField Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {φ : Plane K →ₐ[K] Plane K}
  {F : Plane K →+* FF K} {u v z : Plane K} {a b c d : K[X]}
variable {f g : Plane K}

lemma form_var (fc : OverK F) (e : F f = RatFunc.X*F g)
    {p : K[X]} {n : ℕ} (le : p.natDegree ≤ n) :
    F (homForm f g p n) = valx p*(F g)^n := by
  have h : valx p = ∑ i ∈ Finset.range (n+1),
      RatFunc.C (RatFunc.C (p.coeff i)) * RatFunc.X^i := by
    rw [← cy_hor (T : FF K)]
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le le)]
    simp only [hor,map_sum,map_mul,map_pow,aeval_C,aeval_X,MvPolynomial.algebraMap_eq,cy_C,cy_x]
  rw [homForm,map_sum,h,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hn := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [map_mul,fc _,map_mul,map_pow,map_pow,e,mul_pow]
  conv_rhs => arg 2;arg 2;rw [← hn]
  rw [pow_add];ring

variable [CharZero K]
lemma transfer_horizontal (hp : IsPoissonEndomorphism φ) (fc : OverK F)
    (inj : Function.Injective F)
    (hd : a*d-b*c ≠ 0) (e : F (lin a b) = RatFunc.X*F (lin c d))
    (E : IntermediateField (RatFunc K) (FF K)) (ef : E.toSubfield = fractions φ F)
    (ne : E ≠ ⊥) {p q : K[X]} (nq : q ≠ 0)
    (gen : E = (RatFunc K)⟮valx p/valx q⟯) : Function.Bijective φ := by
  have mem : valx p/valx q ∈ E.toSubfield := by
    change valx p/valx q ∈ E
    rw [gen]
    exact mem_adjoin_simple_self _ _
  rw [ef] at mem
  obtain ⟨s,ms,t,mt,nt,eq⟩ := mem
  have nt' := (map_ne_zero_iff _ inj).mp nt
  have nc (r : K) : s ≠ MvPolynomial.C r*t := by
    intro hz
    rw [hz,map_mul,fc _,mul_div_cancel_right₀ _ nt] at eq
    apply ne
    rw [gen,adjoin_simple_eq_bot_iff,eq]
    exact mem_bot.mpr ⟨RatFunc.C r,by rw [RatFunc.algebraMap_eq_C]⟩
  let n := max p.natDegree q.natDegree
  have lp : p.natDegree ≤ n := le_max_left _ _
  have lq : q.natDegree ≤ n := le_max_right _ _
  have h : s*homForm (lin a b) (lin c d) q n = t*homForm (lin a b) (lin c d) p n := by
    apply inj
    rw [map_mul,map_mul,form_var fc e lp,form_var fc e lq]
    linear_combination F (lin c d)^n * (div_eq_div_iff nt (valx_ne nq)).mp eq.symm
  apply rational_pencil hp hd ms mt nt' nc (r:=rf p / rf q)
  have he := congrArg (J a b c d) h
  rw [map_mul,map_mul,homForm_map (change_eq hd) (cy_C _) lp,
    homForm_map (change_eq hd) (cy_C _) lq] at he
  have nq' : RatFunc.C (rf q) ≠ (0:FF K) :=
    fun z => RatFunc.algebraMap_ne_zero nq (RatFunc.C_injective (z.trans (map_zero _).symm))
  rw [map_div₀,div_mul_eq_mul_div]
  apply (eq_div_iff nq').mpr
  apply mul_right_cancel₀ (pow_ne_zero n (change_nonzero hd))
  linear_combination he

theorem chart_criterion (hp : IsPoissonEndomorphism φ) (fc : OverK F)
    (inj : Function.Injective F) (mu : u ∈ φ.range) (mv : v ∈ φ.range)
    (he : F u = T*F v) (nv : v ≠ 0)
    (hd : a*d-b*c ≠ 0) (e : F (lin a b) = RatFunc.X*F (lin c d))
    {A B C D : K[X]} (n : A*D-B*C ≠ 0)
    (hs : stripBr F u v (lin a b) - RatFunc.X*stripBr F u v (lin c d) =
      (cross A C)^2 / valx (A*D-B*C) * F (lin c d) * F v) : Function.Bijective φ := by
  have ng : F (lin c d) ≠ 0 := (map_ne_zero_iff _ inj).mpr
    (fun z => change_nonzero hd (by rw [z,map_zero]))
  obtain ⟨E,ef,ne,st⟩ := chart_stable hp fc mu mv he ((map_ne_zero_iff _ inj).mpr nv) e ng hs
  obtain ⟨p,q,nq,gen⟩ := stable_rigidity n E ne st
  exact transfer_horizontal hp fc inj hd e E ef ne nq gen
end
end Keller

/- # Rational coordinates and image fields -/
namespace Keller
open Polynomial FixedRamification IntermediateField Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {φ : Plane K →ₐ[K] Plane K}
  {F : Plane K →+* FF K} {u v z : Plane K} {a b c d : K[X]}

abbrev vert (p : K[X]) := aeval (y : Plane K) p
abbrev revDen (a c : K[X]) := vert a-x*vert c
abbrev revNum (b d : K[X]) := x*vert d-vert b

def atPair (w z : FF K) : Plane K →+* FF K :=
  MvPolynomial.eval₂Hom (RatFunc.C.comp RatFunc.C) (Sum.elim (fun _ => w) (fun _ => z))

lemma at_x (w z : FF K) : atPair w z x = w := by simp [atPair,x,i]
lemma at_y (w z : FF K) : atPair w z y = z := by simp [atPair,y,j]
lemma at_C (w z : FF K) : OverK (atPair w z) := by intro r;simp [atPair]
lemma at_vert (p : K[X]) (w : FF K) : atPair w RatFunc.X (vert p) = valx p := by
  have e (q : K[X]) : atPair w RatFunc.X (vert q) = changeY w (hor q) := by
    induction q using Polynomial.induction_on' with
    | add l r hl hr =>
      simp only [vert,hor,map_add] at *
      rw [hl,hr]
    | monomial n a =>
      rw [vert,hor,aeval_monomial,aeval_monomial,MvPolynomial.algebraMap_eq,
        map_mul,map_pow,at_y,map_mul,map_pow,cy_x,at_C _ _ _,cy_C]
  rw [e,cy_hor]

lemma rev_ne (hd : a*d-b*c ≠ 0) : revDen a c ≠ 0 := by
  intro z
  apply cross_ne hd
  have h := congrArg (atPair (T : FF K) RatFunc.X) z
  rwa [revDen,map_sub,map_mul,at_x,at_vert,at_vert,← cross_eq,map_zero] at h

abbrev second (F : Plane K →+* FF K) (a b c d : K[X]) :=
  atPair (F y) (F (revNum b d)/F (revDen a c))

lemma second_base (a b c d : K[X]) :
    second (atPair (T : FF K) RatFunc.X) a b c d = J a b c d := by
  unfold second revNum revDen
  rw [at_y,map_sub,map_sub,map_mul,map_mul,at_x,at_vert,at_vert,at_vert,at_vert,← cross_eq]
  rfl

lemma second_cleared (a b c d : K[X]) (f : Plane K) :
    ∃ n : ℕ, ∃ p : Plane K, ∀ H : Plane K →+* FF K, OverK H → H (revDen a c) ≠ 0 →
      second H a b c d f * H (revDen a c)^n = H p := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0,MvPolynomial.C r,fun H hc _ => ?_⟩
    rw [pow_zero,mul_one,hc _,second,at_C _ _ _]
  | add u v hu hv =>
    obtain ⟨n,p,hp⟩ := hu
    obtain ⟨m,q,hq⟩ := hv
    refine ⟨n+m,p*revDen a c^m+q*revDen a c^n,fun H hc hn => ?_⟩
    rw [map_add,map_add,map_mul,map_mul,map_pow,map_pow,← hp H hc hn,← hq H hc hn,pow_add];ring
  | mul_X u k hu =>
    obtain ⟨n,p,hp⟩ := hu
    rcases axes k with rfl|rfl
    · refine ⟨n,p*y,fun H hc hn => ?_⟩
      change second H a b c d (u*x) * _ = _
      rw [map_mul,map_mul,← hp H hc hn,second,at_x,mul_right_comm]
    refine ⟨n+1,p*revNum b d,fun H hc hn => ?_⟩
    change second H a b c d (u*y) * _ = _
    rw [map_mul,map_mul,← hp H hc hn,second,at_y,pow_succ]
    field_simp

lemma second_inj (hd : a*d-b*c ≠ 0) (fc : OverK F) (inj : Function.Injective F) :
    Function.Injective (second F a b c d) := by
  intro u v e
  obtain ⟨n,p,hp⟩ := second_cleared a b c d (u-v)
  have h := hp F fc ((map_ne_zero_iff _ inj).mpr (rev_ne hd))
  rw [map_sub,e,sub_self,zero_mul] at h
  have p0 := (map_eq_zero_iff _ inj).mp h.symm
  have nd : atPair (T : FF K) RatFunc.X (revDen a c) ≠ 0 := by
    rw [revDen,map_sub,map_mul,at_vert,at_vert,at_x,← cross_eq];exact cross_ne hd
  have h0 := hp (atPair (T : FF K) RatFunc.X) (at_C _ _) nd
  rw [second_base,p0,map_zero] at h0
  exact sub_eq_zero.mp ((map_eq_zero_iff _ (J_inj hd)).mp
    ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ nd)))

end
end Keller

/- # Rational coordinates and image fields -/
namespace Keller
open Polynomial FixedRamification IntermediateField Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {φ : Plane K →ₐ[K] Plane K}
  {F : Plane K →+* FF K} {u v z : Plane K} {a b c d : K[X]}

variable {A B C D : K[X]}

abbrev chain (a b c d A B C D : K[X]) := second (J A B C D) a b c d

lemma second_hor (F : Plane K →+* FF K) (fc : OverK F) (p : K[X]) :
    second F a b c d (hor p) = F (vert p) := by
  induction p using Polynomial.induction_on' with
  | add l r hl hr =>
    simp only [vert,hor,map_add] at *
    rw [hl,hr]
  | monomial n r =>
    rw [vert,hor,aeval_monomial,aeval_monomial,MvPolynomial.algebraMap_eq,
      map_mul,map_pow,map_mul,map_pow,fc _,second,at_C _ _ _,at_x]

lemma second_eq (hd : a*d-b*c ≠ 0) (fc : OverK F) (inj : Function.Injective F) :
    second F a b c d (lin a b) = F x * second F a b c d (lin c d) := by
  have hn := (map_ne_zero_iff _ inj).mpr (rev_ne hd)
  have h : F (revNum b d)/F (revDen a c)*F (revDen a c) = F (revNum b d) :=
    div_mul_cancel₀ _ hn
  simp only [revDen,revNum,map_sub,map_mul] at h
  simp only [lin,map_add,map_mul,second_hor F fc]
  rw [second,at_y]
  unfold revDen revNum;simp only [map_sub,map_mul];linear_combination h

lemma chain_eq (hd : a*d-b*c ≠ 0) (n : A*D-B*C ≠ 0) :
    chain a b c d A B C D (lin a b) = RatFunc.X*chain a b c d A B C D (lin c d) := by
  exact (second_eq hd (F:=J A B C D) (cy_C _) (J_inj n)).trans (by rw [J,cy_x])

lemma chain_x (a b c d A B C D : K[X]) :
    chain a b c d A B C D x = yval A B C D := by rw [chain,second,at_x,J,cy_y]

lemma chain_inj (hd : a*d-b*c ≠ 0) (n : A*D-B*C ≠ 0) :
    Function.Injective (chain a b c d A B C D) :=
  second_inj hd (cy_C _) (J_inj n)

abbrev stepFrac (f g : Plane K) (A B : K[X]) (n : ℕ) :=
  homForm f g A n*x+homForm f g B n

lemma step_map (hd : a*d-b*c ≠ 0) (n : A*D-B*C ≠ 0)
    {P Q : K[X]} {m : ℕ} (lp : P.natDegree ≤ m) (lq : Q.natDegree ≤ m) :
    chain a b c d A B C D (stepFrac (lin a b) (lin c d) P Q m) =
      J A B C D (lin P Q)*chain a b c d A B C D (lin c d)^m := by
  have fc : OverK (chain a b c d A B C D) := at_C _ _
  rw [stepFrac,map_add,map_mul,form_var fc (chain_eq hd n) lp,form_var fc (chain_eq hd n) lq,
    chain_x]
  conv_rhs => arg 1;rw [lin,map_add,map_mul,J,cy_y,cy_hor,cy_hor]
  ring

lemma step_eq (hd : a*d-b*c ≠ 0) (n : A*D-B*C ≠ 0)
    {m : ℕ} (la : A.natDegree ≤ m) (lb : B.natDegree ≤ m)
    (lc : C.natDegree ≤ m) (ld : D.natDegree ≤ m)
    (he : u*stepFrac (lin a b) (lin c d) C D m = v*stepFrac (lin a b) (lin c d) A B m) :
    chain a b c d A B C D u = T*chain a b c d A B C D v := by
  have h := congrArg (chain a b c d A B C D) he
  rw [map_mul,map_mul,step_map hd n la lb,step_map hd n lc ld,change_eq n] at h
  have ng := (map_ne_zero_iff _ (chain_inj hd n)).mpr
    (show lin c d ≠ 0 from fun z => change_nonzero hd (by rw [z,map_zero]))
  apply mul_right_cancel₀ (mul_ne_zero (change_nonzero n) (pow_ne_zero m ng))
  linear_combination h

end
end Keller

/- # Rational coordinates and image fields -/
namespace Keller
open Polynomial FixedRamification IntermediateField Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {φ : Plane K →ₐ[K] Plane K}
  {F : Plane K →+* FF K} {u v z : Plane K} {a b c d : K[X]}
variable {f g : Plane K} {A B C D : K[X]} {m : ℕ}

abbrev tangent (f g : Plane K) := flow (pderiv j f*g-f*pderiv j g)
    (f*pderiv i g-pderiv i f*g)
abbrev jac2 (f g : Plane K) := pderiv j f*pderiv i g-pderiv i f*pderiv j g

lemma tangent_br (f g w : Plane K) : tangent f g w =
    f*poissonBracket g w - g*poissonBracket f w := by
  simp only [tangent,flow_apply,br,i,j];ring

lemma tangent_form (f g : Plane K) (A : K[X]) (m : ℕ) :
    tangent f g (homForm f g A m) = (m:Plane K) * jac2 f g * homForm f g A m := by
  have e1 : 1*tangent f g f = jac2 f g*f := by rw [tangent,flow_apply,jac2];ring
  have e2 : 1*tangent f g g = jac2 f g*g := by rw [tangent,flow_apply,jac2];ring
  simpa only [one_mul] using scale_form e1 e2 (homForm_mem f g A m)

lemma tangent_step (f g : Plane K) (A B : K[X]) (m : ℕ) :
    tangent f g (stepFrac f g A B m) =
    (m:Plane K)*jac2 f g*stepFrac f g A B m +
      (pderiv j f*g-f*pderiv j g)*homForm f g A m := by
  have tx : tangent f g x = pderiv j f*g-f*pderiv j g := by
    rw [tangent,flow_apply,x,MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : i ≠ j),mul_one,mul_zero,add_zero]
  rw [stepFrac,map_add,Derivation.leibniz,tx,tangent_form,tangent_form,
    smul_eq_mul,smul_eq_mul];ring

lemma tangent_pair (he : u*stepFrac f g C D m = v*stepFrac f g A B m) :
    tangent f g u * stepFrac f g C D m - tangent f g v * stepFrac f g A B m =
      (pderiv j f*g-f*pderiv j g)*(v*homForm f g A m-u*homForm f g C m) := by
  have h := congrArg (tangent f g) he
  simp only [Derivation.leibniz,smul_eq_mul,tangent_step] at h
  linear_combination h - (m:Plane K)*jac2 f g*he

lemma step_identity (hd : a*d-b*c ≠ 0) (n : A*D-B*C ≠ 0)
    (la : A.natDegree ≤ m) (lb : B.natDegree ≤ m) (lc : C.natDegree ≤ m) (ld : D.natDegree ≤ m)
    (he : u*stepFrac (lin a b) (lin c d) C D m = v*stepFrac (lin a b) (lin c d) A B m) :
    let F := chain a b c d A B C D
    (F (tangent (lin a b) (lin c d) u)-T*F (tangent (lin a b) (lin c d) v)) *
      J A B C D (lin C D) = F (hor (a*d-b*c)) * F v * cross A C := by
  let H := chain a b c d A B C D
  have fc : OverK H := at_C _ _
  have h := congrArg H (tangent_pair he)
  rw [lin_top,map_sub,map_mul,map_mul,map_mul,map_sub,map_mul,map_mul,
    step_map hd n lc ld,step_map hd n la lb,change_eq n,
    form_var fc (chain_eq hd n) la,form_var fc (chain_eq hd n) lc,step_eq hd n la lb lc ld he] at h
  have ng := (map_ne_zero_iff _ (chain_inj hd n)).mpr
    (show lin c d ≠ 0 from fun z => change_nonzero hd (by rw [z,map_zero]))
  dsimp only
  rw [cross_eq]
  apply mul_right_cancel₀ (pow_ne_zero m ng)
  unfold H at *
  linear_combination h
end
end Keller

/- # Rational coordinates and image fields -/
namespace Keller
open Polynomial FixedRamification IntermediateField Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {φ : Plane K →ₐ[K] Plane K}
  {F : Plane K →+* FF K} {u v z : Plane K} {a b c d : K[X]}
variable {A B C D : K[X]} {m : ℕ}

lemma strip_identity (hd : a*d-b*c ≠ 0) (n : A*D-B*C ≠ 0)
    (la : A.natDegree ≤ m) (lb : B.natDegree ≤ m) (lc : C.natDegree ≤ m) (ld : D.natDegree ≤ m)
    (he : u*stepFrac (lin a b) (lin c d) C D m = v*stepFrac (lin a b) (lin c d) A B m) :
    let F := chain a b c d A B C D
    (stripBr F u v (lin a b) - RatFunc.X*stripBr F u v (lin c d)) * F (lin c d) *
      valx (A*D-B*C) = -(F (hor (a*d-b*c)) * F v * cross A C^2) := by
  have h := step_identity hd n la lb lc ld he
  dsimp only at h ⊢
  rw [tangent_br,tangent_br,map_sub,map_sub,map_mul,map_mul,map_mul,map_mul,chain_eq hd n] at h
  rw [← change_delta n]
  unfold stripBr
  linear_combination -cross A C*h

variable [CharZero K]
lemma more_rigid {P Q M : K[X]} (hpq : cross P Q ≠ 0) (hm : M ≠ 0)
    (E : IntermediateField (RatFunc K) (FF K)) (ne : E ≠ ⊥)
    (st : ∀ w ∈ E, cross P Q^2 / valx M * dx w ∈ E) :
    ∃ p q : K[X], q ≠ 0 ∧ E = (RatFunc K)⟮valx p/valx q⟯ := by
  have hn : pencil P Q ≠ 0 := fun z => hpq (by rw [cross,z,rf,map_zero])
  obtain ⟨r,nr,er⟩ := pencil_exception hn
  apply rigidity E ne (r*M) (mul_ne_zero nr hm)
  intro h ph hh
  change ¬ h ∣ base (r*M) at hh
  rw [base_eq,Polynomial.map_mul,← base_eq,← base_eq] at hh
  exact stable_test ne ph _ _ (fun e => hh (dvd_mul_of_dvd_right e _))
    (fun e => hh (dvd_mul_of_dvd_left (er h ph e) _)) st

lemma double_if (hp : IsPoissonEndomorphism φ) (mu : u ∈ φ.range) (mv : v ∈ φ.range) (nv : v ≠ 0)
    (hd : a*d-b*c ≠ 0) (n : A*D-B*C ≠ 0)
    (la : A.natDegree ≤ m) (lb : B.natDegree ≤ m) (lc : C.natDegree ≤ m) (ld : D.natDegree ≤ m)
    (he : u*stepFrac (lin a b) (lin c d) C D m = v*stepFrac (lin a b) (lin c d) A B m)
    {P Q M : K[X]} (nm : M ≠ 0)
    (hs : let F := chain a b c d A B C D
          F (hor (a*d-b*c))*cross A C^2*valx M = F (lin c d)^2*cross P Q^2) :
    Function.Bijective φ := by
  let F := chain a b c d A B C D
  have fc : OverK F := at_C _ _
  have inj : Function.Injective F := chain_inj hd n
  have e : F (lin a b) = RatFunc.X*F (lin c d) := chain_eq hd n
  have ht : F u = T*F v := step_eq hd n la lb lc ld he
  have ng : F (lin c d) ≠ 0 := (map_ne_zero_iff _ inj).mpr
    (fun z => change_nonzero hd (by rw [z,map_zero]))
  have nz : F (hor (a*d-b*c)) ≠ 0 := (map_ne_zero_iff _ inj).mpr (hor_ne hd)
  have nk : cross P Q ≠ 0 := by
    intro z
    apply mul_ne_zero (mul_ne_zero nz (pow_ne_zero 2 (cross_ne n))) (valx_ne nm)
    rw [hs,z,zero_pow (by decide : 2 ≠ 0),mul_zero]
  have hnm : -(M*(A*D-B*C)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero nm n)
  have id : stripBr F u v (lin a b) - RatFunc.X*stripBr F u v (lin c d) =
      cross P Q^2 / valx (-(M*(A*D-B*C))) * F (lin c d) * F v := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (eq_div_iff (valx_ne hnm)).mpr
    apply mul_right_cancel₀ ng
    have eq : valx (-(M*(A*D-B*C))) = -(valx M*valx (A*D-B*C)) := by
      simp only [valx,base_eq,rf,Polynomial.map_neg,Polynomial.map_mul,_root_.map_neg,_root_.map_mul]
    rw [eq]
    have h1 := strip_identity hd n la lb lc ld he
    dsimp only at hs h1
    unfold F
    linear_combination -valx M*h1 + chain a b c d A B C D v*hs
  obtain ⟨E,ef,ne,st⟩ := chart_stable hp fc mu mv ht ((map_ne_zero_iff _ inj).mpr nv) e ng id
  obtain ⟨p,q,nq,gen⟩ := more_rigid nk hnm E ne st
  exact transfer_horizontal hp fc inj hd e E ef ne nq gen

end
end Keller

/- # Rational coordinates and image fields -/
namespace Keller
open Polynomial FixedRamification IntermediateField Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {φ : Plane K →ₐ[K] Plane K}
  {F : Plane K →+* FF K} {u v z : Plane K} {a b c d : K[X]}
variable {A B L U V : K[X]} {k r s t w : K}

lemma raw_det (e : F (lin a b) = RatFunc.X*F (lin c d)) :
    F (hor (a*d-b*c)) = F (lin c d)*(F (hor a) - RatFunc.X*F (hor c)) := by
  rw [← lin_top,lin_dy,lin_dy,map_sub,map_mul,map_mul,e];ring

lemma value_C (k : K) : valx (C k) = RatFunc.C (RatFunc.C k) := by
  rw [← cy_hor (T : FF K),hor,aeval_C,MvPolynomial.algebraMap_eq,cy_C]

lemma value_line (r s : K) : valx (C r-X*C s) =
    RatFunc.C (RatFunc.C r) - RatFunc.X * RatFunc.C (RatFunc.C s) := by
  rw [← cy_hor (T : FF K),hor,map_sub,map_mul,aeval_C,aeval_C,aeval_X,
    MvPolynomial.algebraMap_eq,map_sub,map_mul,cy_x,cy_C,cy_C]

lemma line_pair (fc : OverK F)
    (ha : a = L*(C r*X+C s)) (hc : c = L*(C t*X+C w)) :
    F (hor a)-RatFunc.X*F (hor c) =
      F (hor L)*(valx (C r-X*C t)*F x+valx (C s-X*C w)) := by
  rw [ha,hc,value_line,value_line]
  unfold hor
  simp only [map_mul,map_add,aeval_C,aeval_X,MvPolynomial.algebraMap_eq,show ∀ j, F (MvPolynomial.C j) =
    RatFunc.C (RatFunc.C j) from fc]
  ring

lemma value_difference (U V A B : K[X]) :
    valx (V*A-U*B) = valx V*valx A-valx U*valx B := by
  simp only [valx,base_eq,rf,Polynomial.map_sub,Polynomial.map_mul,_root_.map_sub,_root_.map_mul]

lemma new_cross (U V : K[X]) (n : A*b-B*a ≠ 0) :
    (valx U*yval A B a b+valx V)*cross A a =
    cross (V*A-U*B) (V*a-U*b) := by
  have h : yval A B a b*cross A a = T*valx b-valx B := div_mul_cancel₀ _ (cross_ne n)
  rw [cross_eq,cross_eq,value_difference,value_difference]
  rw [cross_eq] at h
  linear_combination valx U*h

lemma split_delta (fc : OverK F) (inj : Function.Injective F)
    (hd : a*d-b*c ≠ 0)
    (hf : a*d-b*c = C k*L^2) (e : F (lin a b) = RatFunc.X*F (lin c d))
    {l q : FF K} (h : (F (hor a)-RatFunc.X*F (hor c))*l = F (hor L)*q) :
    F (hor (a*d-b*c))*l^2*valx (C k) = F (lin c d)^2*q^2 := by
  have nd := (map_ne_zero_iff _ inj).mpr (hor_ne hd)
  have ed : F (hor (a*d-b*c)) = valx (C k)*F (hor L)^2 := by
    rw [hf,hor,map_mul,map_pow,map_mul,map_pow,aeval_C,MvPolynomial.algebraMap_eq,fc _,value_C]
  have e' : F (hor (a*d-b*c))*l = F (lin c d)*F (hor L)*q := by
    rw [raw_det e,mul_assoc,h,mul_assoc]
  apply mul_left_cancel₀ nd
  linear_combination valx (C k) * (F (hor (a*d-b*c))*l + F (lin c d)*F (hor L)*q)*e'
    - F (lin c d)^2*q^2*ed
end
end Keller

/- # Rational coordinates and image fields -/
namespace Keller
open Polynomial FixedRamification IntermediateField Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {φ : Plane K →ₐ[K] Plane K}
  {F : Plane K →+* FF K} {u v z : Plane K} {a b c d : K[X]}
variable [CharZero K] {A B C D L : K[X]} {m : ℕ} {k r s t w : K}

/-- Put z=(ay+b)/(cy+d). It suffices that (A(z)x+B(z))/(C(z)x+D(z))
belongs to the image field, with a,c and the determinant as below.
The equation in the hypothesis is cleared by the mth power of cy+d. -/
theorem double_pencil (hp : IsPoissonEndomorphism φ)
    (mu : u ∈ φ.range) (mv : v ∈ φ.range) (nv : v ≠ 0)
    (hd : a*d-b*c ≠ 0) (n : A*D-B*C ≠ 0)
    (ha : a = L*(Polynomial.C r*X+Polynomial.C s))
    (hc : c = L*(Polynomial.C t*X+Polynomial.C w))
    (hf : a*d-b*c = Polynomial.C k*L^2)
    (la : A.natDegree ≤ m) (lb : B.natDegree ≤ m) (lc : C.natDegree ≤ m) (ld : D.natDegree ≤ m)
    (he : u*stepFrac (lin a b) (lin c d) C D m = v*stepFrac (lin a b) (lin c d) A B m) :
    Function.Bijective φ := by
  let U := Polynomial.C r-X*Polynomial.C t
  let V := Polynomial.C s-X*Polynomial.C w
  have nk : Polynomial.C k ≠ 0 := left_ne_zero_of_mul (hf ▸ hd : Polynomial.C k*L^2 ≠ 0)
  apply double_if hp mu mv nv hd n la lb lc ld he (P:=V*A-U*B) (Q:=V*C-U*D) nk
  dsimp only
  have fc : OverK (chain a b c d A B C D) := at_C _ _
  apply split_delta fc (chain_inj hd n) hd hf (chain_eq hd n)
  rw [line_pair fc ha hc,chain_x,mul_assoc,new_cross _ _ n]

omit [CharZero K] in
lemma homForm_one (z : Plane K) (la : A.natDegree ≤ m) :
    homForm z 1 A m = aeval z A := by
  conv_rhs => rw [A.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le la)]
  simp only [homForm,map_sum,map_mul,map_pow,aeval_C,aeval_X,
    MvPolynomial.algebraMap_eq,one_pow,mul_one]

omit [CharZero K] in
lemma step_one (z : Plane K) (la : A.natDegree ≤ m) (lb : B.natDegree ≤ m) :
    stepFrac z (lin 0 1) A B m = aeval z A*x + aeval z B := by
  have h : lin (0:K[X]) 1 = 1 := by simp [lin,hor]
  rw [stepFrac,h,homForm_one _ la,homForm_one _ lb]

/-- A second fractional linear step over any z=(rx+s)^2 y+b(x). -/
theorem square_chart (hp : IsPoissonEndomorphism φ)
    (mu : u ∈ φ.range) (mv : v ∈ φ.range) (nv : v ≠ 0)
    (nz : Polynomial.C r*X+Polynomial.C s ≠ 0)
    (ez : z = lin ((Polynomial.C r*X+Polynomial.C s)^2) b)
    (n : A*D-B*C ≠ 0)
    (he : u*(aeval z C*x+aeval z D) = v*(aeval z A*x+aeval z B)) :
    Function.Bijective φ := by
  let l := Polynomial.C r*X+Polynomial.C s
  have hd : l^2*1-b*0 ≠ 0 := by simpa using pow_ne_zero 2 nz
  let m := max (max A.natDegree B.natDegree) (max C.natDegree D.natDegree)
  have la : A.natDegree ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have lb : B.natDegree ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have lc : C.natDegree ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have ld : D.natDegree ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  apply double_pencil hp mu mv nv hd n (L:=l) (r:=r) (s:=s) (t:=0) (w:=0) (k:=1)
    (by rw [pow_two]) (by simp) (by simp) la lb lc ld
  rw [step_one _ lc ld,step_one _ la lb]
  exact ez ▸ he

/-- A polynomial family with unbounded vertical degree in both generators. -/
theorem square_witness (hp : IsPoissonEndomorphism φ) (p b : K[X])
    (hm : x + aeval (x^2*y + hor b) p ∈ φ.range) : Function.Bijective φ := by
  apply square_chart hp hm (one_mem _) one_ne_zero (z:=x^2*y+hor b) (r:=1) (s:=0) (b:=b)
    (A:=1) (B:=p) (C:=0) (D:=1) (by simp) _ (by simp) (by simp)
  simp [lin,hor]

end
end Keller

/- # A quadratic component of a Keller pair -/
namespace Keller.Quad
open Polynomial FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
local instance (priority := high) intRatAlg : Algebra ℤ (RatFunc K) := Ring.toIntAlgebra _
local instance diff (K : Type*) [Field K] : Differential (RatFunc K) where
  deriv := {
    toLinearMap := (show RatFunc K →+ RatFunc K from
      ⟨⟨dx,dx_zero⟩,dx_add⟩).toIntLinearMap
    map_one_eq_zero' := dx_one
    leibniz' := by
      intro a b
      change dx (a*b) = a*dx b+b*dx a
      rw [dx_mul,mul_comm (dx a),add_comm]
  }


abbrev dot (p : (RatFunc K)[X]) := Differential.mapCoeffs p

omit [CharZero K] in
lemma dot_c (r : RatFunc K) : dot (C r) = C (dx r) :=
  Differential.mapCoeffs_C r

omit [CharZero K] in
lemma dot_x : dot (X : (RatFunc K)[X]) = 0 := Differential.mapCoeffs_X

omit [CharZero K] in
lemma dot_mul (p q : (RatFunc K)[X]) : dot (p*q) = dot p*q+p*dot q := by
  rw [dot,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dot,dot];ring

omit [CharZero K] in
lemma dot_add (p q : (RatFunc K)[X]) : dot (p+q) = dot p+dot q := map_add _ _ _

omit [CharZero K] in
lemma dot_sub (p q : (RatFunc K)[X]) : dot (p-q) = dot p-dot q := map_sub _ _ _

omit [CharZero K] in
lemma dot_coeff (p : (RatFunc K)[X]) (i : ℕ) : (dot p).coeff i = dx (p.coeff i) :=
  Differential.coeff_mapCoeffs p i

omit [CharZero K] in
lemma dx_sub (s t : RatFunc K) : dx (s-t) = dx s-dx t :=
  map_sub (diff K).deriv s t

lemma dx_const {s : RatFunc K} (h : dx s = 0) : ∃ c : K, s = RatFunc.C c := by
  have d := dx_repr s _ _ (rep s)
  rw [h,zero_mul,eq_comm,sub_eq_zero] at d
  have wr : wronskian s.denom s.num = 0 := by
    apply RatFunc.algebraMap_injective K
    rw [wronskian,map_sub,map_mul,map_mul,map_zero,sub_eq_zero]
    unfold rf at d
    rw [d]
    have w := rep s
    unfold rf at w
    rw [← w];ring
  obtain ⟨c,hc⟩ := wr_const s.denom_ne_zero wr
  refine ⟨c,?_⟩
  have e := rep s
  unfold rf at e
  rw [hc,map_mul,RatFunc.algebraMap_C] at e
  exact mul_right_cancel₀ (RatFunc.algebraMap_ne_zero s.denom_ne_zero) e

lemma fixed_coeffs {p : (RatFunc K)[X]} (h : dot p = 0) :
    ∃ q : K[X], p = q.map RatFunc.C := by
  have hh (i : ℕ) : ∃ c : K, p.coeff i = RatFunc.C c :=
    dx_const (by rw [← dot_coeff,h,coeff_zero])
  choose c e using hh
  refine ⟨∑ i ∈ p.support, monomial i (c i),?_⟩
  rw [Polynomial.map_sum]
  simp only [map_monomial]
  simp_rw [← e]
  exact p.as_sum_support

end
end Keller.Quad

/- # A quadratic component of a Keller pair -/
namespace Keller.Quad
open Polynomial FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {L : Type*} [Field L] {a c : L}
abbrev quad (a c : L) := C a*X^2+C c

lemma quadratic_split (ha : a ≠ 0) (c : L) (Q : L[X]) :
    ∃ U V : L[X], Q = U.comp (quad a c)+X*V.comp (quad a c) := by
  have hx : X^2 = (C a⁻¹*(X-C c)).comp (quad a c) := by
    rw [mul_comp,C_comp,sub_comp,X_comp,C_comp,quad,add_sub_cancel_right,← mul_assoc,
      ← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  induction Q using Polynomial.induction_on with
  | C r => exact ⟨C r,0,by simp⟩
  | add p q hp hq =>
    obtain ⟨u,v,hu⟩ := hp
    obtain ⟨s,t,hs⟩ := hq
    exact ⟨u+s,v+t,by rw [hu,hs,add_comp,add_comp];ring⟩
  | monomial n b h =>
    obtain ⟨u,v,hu⟩ := h
    refine ⟨C a⁻¹*(X-C c)*v,u,?_⟩
    rw [pow_succ,← mul_assoc,hu,mul_comp,← hx];ring

lemma split_unique [CharZero L] (ha : a ≠ 0) {U V : L[X]}
    (h : U.comp (quad a c)+X*V.comp (quad a c) = 0) : U = 0 ∧ V = 0 := by
  have z (p : L[X]) (e : p.comp (quad a c) = 0) : p = 0 := by
    rcases comp_eq_zero_iff.mp e with g|⟨_,g⟩
    · exact g
    have t := congrArg natDegree g
    rw [natDegree_C,quad,natDegree_add_C,natDegree_C_mul ha,natDegree_X_pow] at t
    exact False.elim ((by decide : (2:ℕ) ≠ 0) t)
  have h' := congrArg (fun p : L[X] => p.comp (-X)) h
  have q : (quad a c).comp (-X) = quad a c := by simp [quad]
  simp only [add_comp,comp_assoc,q,mul_comp,X_comp,zero_comp] at h'
  constructor
  · apply z
    apply mul_left_cancel₀ (show (2:L[X]) ≠ 0 by norm_num)
    linear_combination h+h'
  · apply z
    apply mul_left_cancel₀ (show (2:L[X])*X ≠ 0 from mul_ne_zero (by norm_num) X_ne_zero)
    linear_combination h-h'

omit [CharZero K] in
lemma dot_comp (q p : (RatFunc K)[X]) :
    dot (q.comp p) = (dot q).comp p + dot p * (derivative q).comp p := by
  induction q using Polynomial.induction_on with
  | C r => rw [dot_c,C_comp,C_comp,dot_c,derivative_C,zero_comp,mul_zero,add_zero]
  | add q r h k =>
    rw [add_comp,dot_add,h,k,dot_add,derivative_add,add_comp,add_comp];ring
  | monomial n b h =>
    rw [pow_succ,← mul_assoc,mul_comp,X_comp,dot_mul,h]
    conv_rhs =>
      rw [dot_mul,dot_x,derivative_mul,derivative_X,mul_zero,add_zero,mul_one,
        mul_comp,X_comp,add_comp,mul_comp,X_comp]
    ring
end
end Keller.Quad

/- # A quadratic component of a Keller pair -/
namespace Keller.Quad
open Polynomial FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {a c : RatFunc K} {P Q V : (RatFunc K)[X]}

abbrev det (Q P : (RatFunc K)[X]) := dot Q*derivative P-derivative Q*dot P

def oddEq (a c : RatFunc K) (V : (RatFunc K)[X]) :=
  (X-C c)*(2*C a*dot V-C (dx a)*V) - C a*C (dx c)*V = C a

lemma split_det (ha : a ≠ 0) (h : det Q (quad a c) = 1) :
    ∃ U : K[X], ∃ V : (RatFunc K)[X],
      Q = (U.map RatFunc.C).comp (quad a c)+X*V.comp (quad a c) ∧ oddEq a c V := by
  obtain ⟨U,V,eq⟩ := quadratic_split ha c Q
  have ed : derivative (quad a c) = 2*C a*X := by
    rw [quad,pow_two,derivative_add,derivative_mul,derivative_C,derivative_C,derivative_mul,
      derivative_X];ring
  have ex : dot (quad a c) = C (dx a)*X^2+C (dx c) := by
    rw [quad,pow_two,dot_add,dot_mul,dot_mul,dot_x,dot_c,dot_c];ring
  have e : ((X-C c)*(2*C a*dot V-C (dx a)*V)-C a*C (dx c)*V-C a).comp (quad a c) +
      X*(2*C a^2*dot U).comp (quad a c) = 0 := by
    rw [eq,det,dot_add,dot_mul,dot_x,dot_comp,dot_comp,ed,derivative_add,
      derivative_mul,derivative_X,derivative_comp,derivative_comp,ed,ex] at h
    simp only [sub_comp,mul_comp,X_comp,C_comp,pow_comp,show (2:(RatFunc K)[X]).comp (quad a c) = 2 by simp]
    unfold quad at *
    linear_combination C a*h
  obtain ⟨e1,e2⟩ := split_unique ha e
  obtain ⟨u,eu⟩ := fixed_coeffs ((mul_eq_zero.mp e2).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (C_ne_zero.mpr ha))))
  exact ⟨u,V,by rw [← eu,← eq],sub_eq_zero.mp e1⟩

omit [CharZero K] in
lemma lead_eq (ha : a ≠ 0) (h : oddEq a c V) : V ≠ 0 ∧
    2*a*dx V.leadingCoeff - dx a*V.leadingCoeff = 0 := by
  unfold oddEq at h
  have nz : V ≠ 0 := by
    intro z;apply C_ne_zero.mpr ha;rw [← h,z];simp [dot]
  refine ⟨nz,?_⟩
  let n := V.natDegree
  have hv : V.coeff (n+1) = 0 := coeff_eq_zero_of_natDegree_lt (by unfold n;omega)
  have hh := congrArg (fun p : (RatFunc K)[X] => p.coeff (n+1)) h
  simp only [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,mul_assoc,coeff_ofNat_mul,dot_coeff,
    hv,dx_zero,coeff_C_succ,mul_zero,sub_zero] at hh
  rw [mul_assoc];exact hh

end
end Keller.Quad

/- # A quadratic component of a Keller pair -/
namespace Keller.Quad
open Polynomial FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {a c l s t : RatFunc K} {V : (RatFunc K)[X]}

omit [CharZero K] in
lemma dx_at (c : RatFunc K) (p : K[X]) :
    dx (aeval c p) = aeval c (derivative p)*dx c := by
  induction p using Polynomial.induction_on with
  | C r => rw [aeval_C,RatFunc.algebraMap_eq_C,dx_C,derivative_C,map_zero,zero_mul]
  | add p q h k => rw [derivative_add,map_add,map_add,dx_add,h,k,add_mul]
  | monomial n r ih =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,dx_mul,ih]
    conv_rhs => rw [derivative_mul,derivative_X,mul_one,map_add,map_mul,aeval_X]
    ring

lemma lead_square (ha : a ≠ 0) (hl : l ≠ 0) (h : 2*a*dx l - dx a*l = 0) :
    ∃ k : K, k ≠ 0 ∧ l^2 = RatFunc.C k*a := by
  have hz : dx (l^2/a) = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ha)
    rw [dx_div _ _ ha,pow_two,dx_mul]
    linear_combination l*h
  obtain ⟨k,hk⟩ := dx_const hz
  refine ⟨k,fun z => div_ne_zero (pow_ne_zero 2 hl) ha ?_,(div_eq_iff ha).mp hk⟩
  rw [hk,z,map_zero]

omit [CharZero K] in
lemma next_coeff (h : oddEq a c V) (i : ℕ) :
    2*a*dx (V.coeff i)-dx a*V.coeff i =
      c*(2*a*dx (V.coeff (i+1))-dx a*V.coeff (i+1))+a*dx c*V.coeff (i+1) := by
  unfold oddEq at h
  have hh := congrArg (fun p : (RatFunc K)[X] => p.coeff (i+1)) h
  simp only [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,mul_assoc,coeff_ofNat_mul,dot_coeff,
    coeff_C_succ] at hh
  linear_combination hh

lemma prim_step {p : K[X]} (hp : p ≠ 0) :
    ∃ q : K[X], q.natDegree = p.natDegree+1 ∧ 2*derivative q = 2*X*derivative p+p := by
  let r := 2*X*derivative p+p
  have cf (n : ℕ) : r.coeff n = (2*(n:K)+1)*p.coeff n := by
    cases n with
    | zero => simp [r,mul_assoc]
    | succ n =>
      rw [show r = 2*X*derivative p+p from rfl,coeff_add,mul_assoc,coeff_ofNat_mul,
        coeff_X_mul,coeff_derivative,Nat.cast_succ];ring
  have nt : r.coeff p.natDegree ≠ 0 := by
    rw [cf,coeff_natDegree]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (2*p.natDegree))
      (leadingCoeff_ne_zero.mpr hp)
  have dr : r.natDegree = p.natDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr
      fun i hi => by rw [cf,coeff_eq_zero_of_natDegree_lt hi,mul_zero]) nt
  obtain ⟨q,hq⟩ := integrate (C (2:K)⁻¹*r)
  have e : 2*derivative q = r := by
    rw [hq,← mul_assoc,show (2:K[X]) = C 2 by rw [map_ofNat],← map_mul,mul_inv_cancel₀ (by norm_num),
      map_one,one_mul]
  refine ⟨q,?_,e⟩
  have nz : derivative q ≠ 0 := by
    intro z;apply nt;rw [← e,z,mul_zero,coeff_zero]
  have h := congrArg natDegree e
  rw [natDegree_mul (by norm_num) nz,natDegree_ofNat,natDegree_derivative,dr] at h
  have k := mt derivative_eq_zero.mpr nz
  omega

end
end Keller.Quad

/- # A quadratic component of a Keller pair -/
namespace Keller.Quad
open Polynomial FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {a c l s t : RatFunc K} {V : (RatFunc K)[X]}

lemma descend_coeff (ha : a ≠ 0) (hl : l ≠ 0) (h : 2*a*dx l - dx a*l = 0)
    (e : 2*a*dx s-dx a*s = c*(2*a*dx t-dx a*t)+a*dx c*t)
    {p : K[X]} (hp : p ≠ 0) (et : t = l * aeval c p) :
    ∃ q : K[X], q ≠ 0 ∧ q.natDegree = p.natDegree+1 ∧ s = l * aeval c q := by
  obtain ⟨q,dq,eq⟩ := prim_step hp
  have hq := congrArg (aeval c) eq
  rw [map_mul,map_add,map_mul,map_mul,aeval_X,map_ofNat] at hq
  have he : dx (s/l-aeval c q) = 0 := by
    rw [dx_sub,dx_at]
    apply mul_right_cancel₀ (pow_ne_zero 2 hl)
    rw [sub_mul,dx_div _ _ hl,zero_mul]
    rw [et,dx_mul,dx_at] at e
    apply mul_left_cancel₀ (show (2:RatFunc K)*a ≠ 0 from mul_ne_zero (by norm_num) ha)
    linear_combination l*e + (c*l*aeval c p-s)*h - a*l^2*dx c*hq
  obtain ⟨v,hv⟩ := dx_const he
  have nd : (q+C v).natDegree = p.natDegree+1 := by rw [natDegree_add_C,dq]
  refine ⟨q+C v,fun z => by rw [z,natDegree_zero] at nd;omega,nd,?_⟩
  rw [map_add,aeval_C,RatFunc.algebraMap_eq_C,← hv,add_sub_cancel,
    mul_div_cancel₀ _ hl]

lemma coeff_family (ha : a ≠ 0) (h : oddEq a c V) :
    ∃ p : ℕ → K[X], ∀ i ≤ V.natDegree, p i ≠ 0 ∧
      (p i).natDegree = V.natDegree-i ∧ V.coeff i = V.leadingCoeff*aeval c (p i) := by
  obtain ⟨nv,el⟩ := lead_eq ha h
  have hn := leadingCoeff_ne_zero.mpr nv
  have ex (i : ℕ) (hi : i ≤ V.natDegree) :
      ∃ p : K[X], p ≠ 0 ∧ p.natDegree = V.natDegree-i ∧
        V.coeff i = V.leadingCoeff*aeval c p := by
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨1,one_ne_zero,by simp,by simp⟩
    | of_succ i hi ih =>
      obtain ⟨p,np,dp,ep⟩ := ih
      obtain ⟨q,nq,dq,eq⟩ := descend_coeff ha hn el (next_coeff h i) np ep
      exact ⟨q,nq,by omega,eq⟩
  choose! p e using ex
  exact ⟨p,e⟩

end
end Keller.Quad

/- # A quadratic component of a Keller pair -/
namespace Keller.Quad
open Polynomial FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {a c s : RatFunc K} {V : (RatFunc K)[X]} {k : K}

omit [CharZero K] in
lemma rf_map (p : K[X]) (c : RatFunc K) :
    aeval c (p.map C : (K[X])[X]) = aeval c p := by
  induction p using Polynomial.induction_on' with
  | add p q h e => rw [Polynomial.map_add,map_add,map_add,h,e]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,map_C,Polynomial.map_X,
      map_mul,map_mul,aeval_C,aeval_C,RatFunc.algebraMap_C,RatFunc.algebraMap_eq_C,map_pow,
      map_pow,aeval_X,aeval_X]

lemma scaled_eval (ha : a ≠ 0) (h : oddEq a c V) (g : K[X]) :
    ∃ R : (K[X])[X], IsUnit R.leadingCoeff ∧
      (V.eval <| rf g) = V.leadingCoeff * aeval c R := by
  obtain ⟨p,hp⟩ := coeff_family ha h
  let n := V.natDegree
  let R := ∑ i ∈ Finset.range (n+1), (p i).map C * C (g^i)
  have h0 := hp 0 (Nat.zero_le _)
  have hd : (p 0).natDegree = n := h0.2.1
  have hu : IsUnit (R.coeff n) := by
    unfold R
    rw [finsetSum_coeff,Finset.sum_eq_single_of_mem 0 (by simp)]
    · rw [pow_zero,map_one,mul_one,coeff_map,← hd,coeff_natDegree]
      exact (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr h0.1)).map _
    intro i hi i0
    have he := (hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2.1
    have lt : (p i).natDegree < n := by have hi' := Finset.mem_range.mp hi;unfold n at *;omega
    rw [coeff_mul_C,coeff_map,coeff_eq_zero_of_natDegree_lt lt,map_zero,zero_mul]
  have le : R.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have he := (hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2.1
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,add_zero]
    exact natDegree_map_le.trans (he.le.trans (Nat.sub_le _ _))
  have hn := natDegree_eq_of_le_of_coeff_ne_zero le hu.ne_zero
  refine ⟨R,by rw [leadingCoeff,hn];exact hu,?_⟩
  rw [eval_eq_sum_range' (show V.natDegree < n+1 from Nat.lt_succ_self _)]
  unfold R
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2.2,map_mul,rf_map,aeval_C,map_pow]
  unfold rf;ring

omit [CharZero K] in
lemma force_integral (_nk : k ≠ 0) (g q : K[X]) (R : (K[X])[X]) (hr : IsUnit R.leadingCoeff)
    (he : (c-rf g)*(aeval c R)^2 = rf q/RatFunc.C k) : ∃ p : K[X], c = rf p := by
  let S := (X-C g)*R^2
  let u := q*C k⁻¹
  have nr : R ≠ 0 := leadingCoeff_ne_zero.mp hr.ne_zero
  have ns : S.natDegree ≠ 0 := by
    unfold S
    rw [natDegree_mul (X_sub_C_ne_zero _) (pow_ne_zero _ nr),natDegree_X_sub_C]
    omega
  have lt : (C u).degree < S.degree :=
    lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero ns))
  have hl : IsUnit (S-C u).leadingCoeff := by
    rw [leadingCoeff_sub_of_degree_lt lt]
    unfold S;rw [leadingCoeff_mul,leadingCoeff_X_sub_C,leadingCoeff_pow,one_mul]
    exact hr.pow _
  have h0 : aeval c (S-C u) = 0 := by
    unfold S u
    rw [map_sub,map_mul,map_pow,map_sub,aeval_X,aeval_C,aeval_C,he,map_mul,
      RatFunc.algebraMap_C,map_inv₀,div_eq_mul_inv,sub_self]
  have h := isIntegral_leadingCoeff_smul _ _ h0
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  obtain ⟨r,er⟩ := hl.exists_right_inv
  refine ⟨r*z,?_⟩
  unfold rf
  rw [map_mul,hz,Algebra.smul_def,← mul_assoc,← map_mul,mul_comm r,er,map_one,one_mul]

end
end Keller.Quad

/- # A quadratic component of a Keller pair -/
namespace Keller.Quad
open Polynomial FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {a g q : K[X]} {c t : RatFunc K} {Q V : (RatFunc K)[X]}

lemma vertex_poly (ha : a ≠ 0) (hv : oddEq (rf a) c V)
    (et : rf a * t^2+c = rf g) (eq : t*(V.eval <| rf g) = rf q) :
    ∃ p : K[X], c = rf p := by
  have Han := RatFunc.algebraMap_ne_zero ha
  obtain ⟨nv,he⟩ := lead_eq Han hv
  obtain ⟨k,nk,hk⟩ := lead_square Han (leadingCoeff_ne_zero.mpr nv) he
  obtain ⟨R,hr,hR⟩ := scaled_eval Han hv g
  apply force_integral nk g (-(q^2)) R hr
  have nc : RatFunc.C k ≠ 0 := (map_ne_zero_iff _ RatFunc.C_injective).mpr nk
  apply (eq_div_iff nc).mpr
  have h := congrArg (fun s : RatFunc K => s^2) eq
  rw [hR,mul_pow,mul_pow,hk] at h
  have eq' : rf (-(q^2)) = -(rf q)^2 := by unfold rf;rw [map_neg,map_pow]
  rw [eq']
  linear_combination -h + (RatFunc.C k)*(aeval c R)^2 * et

lemma vertex_units (ha : a ≠ 0) {p : K[X]} (hv : oddEq (rf a) (rf p) V) :
    IsUnit a ∧ IsUnit (derivative p) := by
  have Han := RatFunc.algebraMap_ne_zero ha
  obtain ⟨nv,he⟩ := lead_eq Han hv
  obtain ⟨k,_,hk⟩ := lead_square Han (leadingCoeff_ne_zero.mpr nv) he
  obtain ⟨R,_,hR⟩ := scaled_eval Han hv p
  unfold oddEq at hv
  have h := congrArg (Polynomial.eval <| rf p) hv
  simp only [eval_sub,eval_mul,eval_C,eval_X,sub_self,zero_mul,zero_sub,dx_rf] at h
  have hz : rf (derivative p) * (V.eval <| rf p) = -1 := by
    apply mul_left_cancel₀ Han
    linear_combination -h
  have ht : a*derivative p*(derivative p*C k*(R.eval p)^2) = 1 := by
    apply RatFunc.algebraMap_injective K
    have h' := congrArg (fun x : RatFunc K => x^2) hz
    rw [hR,mul_pow,mul_pow,hk,neg_sq,one_pow] at h'
    have ht : aeval (rf p) R = rf (R.eval p) := by
      rw [aeval_def];exact eval₂_at_apply _ _
    rw [ht] at h'
    unfold rf at h'
    simp only [map_mul,map_pow,RatFunc.algebraMap_C,map_one]
    linear_combination h'
  have hu : IsUnit (a*derivative p) := isUnit_of_dvd_one ⟨_,ht.symm⟩
  exact ⟨isUnit_of_dvd_unit (dvd_mul_right _ _) hu,isUnit_of_dvd_unit (dvd_mul_left _ _) hu⟩

lemma vertex (ha : a ≠ 0) (h : det Q (quad (rf a) c) = 1)
    (et : rf a * t^2+c = rf g) (eq : Q.eval t = rf q) :
    IsUnit a ∧ ∃ p : K[X], c = rf p ∧ IsUnit (derivative p) := by
  obtain ⟨U,V,hq,hv⟩ := split_det (RatFunc.algebraMap_ne_zero ha) h
  have he : eval t (quad (rf a) c) = rf g := by
    rw [quad,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_C,et]
  rw [hq,eval_add,eval_mul,eval_X,eval_comp,eval_comp,he] at eq
  have hm : (Polynomial.eval <| rf g) (U.map RatFunc.C) = rf (U.comp g) := by
    rw [eval_map]
    clear eq hq
    induction U using Polynomial.induction_on' with
    | add u v e f =>
      rw [eval₂_add,add_comp,e,f]
      exact (map_add _ _ _).symm
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
        eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
      unfold rf;rw [map_mul,map_pow,RatFunc.algebraMap_C]
  have ez : t*(V.eval <| rf g) = rf (q-U.comp g) := by
    rw [hm] at eq
    unfold rf at *
    rw [map_sub];linear_combination eq
  obtain ⟨p,rfl⟩ := vertex_poly ha hv et ez
  have hp := vertex_units ha hv
  exact ⟨hp.1,p,rfl,hp.2⟩
end
end Keller.Quad

/- # A quadratic component of a Keller pair -/
namespace Keller.Quad
open Polynomial FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K]

def bend (t : RatFunc K) : Plane K →+* (RatFunc K)[X] :=
  MvPolynomial.eval₂Hom (C.comp RatFunc.C) (Sum.elim (fun _ => C RatFunc.X) (fun _ => X-C t))

lemma bend_x (t : RatFunc K) : bend t x = C RatFunc.X := by simp [bend,x,i]
lemma bend_y (t : RatFunc K) : bend t y = X-C t := by simp [bend,y,j]
lemma bend_C (t : RatFunc K) (r : K) :
    bend t (MvPolynomial.C r) = C (RatFunc.C r) := by simp [bend]
lemma bend_hor (t : RatFunc K) (p : K[X]) : bend t (hor p) = C (rf p) := by
  induction p using Polynomial.induction_on' with
  | add l r hl hr =>
    unfold hor rf at *
    rw [map_add,map_add,hl,hr,map_add,map_add]
  | monomial n c =>
    rw [hor,aeval_monomial,MvPolynomial.algebraMap_eq,map_mul,map_pow,bend_x,bend_C]
    unfold rf;rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_C,
      RatFunc.algebraMap_X,map_mul,map_pow]

lemma bend_zero (t : RatFunc K) (f : Plane K) :
    eval t (bend t f) = rf (line0 f) := by
  unfold rf
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [bend_C,eval_C,line0,MvPolynomial.eval₂Hom_C,RatFunc.algebraMap_C]
  | add a b ha hb => rw [map_add,map_add,map_add,eval_add,ha,hb]
  | mul_X a k ha =>
    rw [map_mul,eval_mul,map_mul,map_mul,ha]
    rcases axes k with rfl|rfl
    · change _ * eval t (bend t x) = _ * algebraMap _ _ (line0 x)
      rw [bend_x,eval_C,show line0 (x : Plane K) = X by simp [line0,x,i],RatFunc.algebraMap_X]
    change _ * eval t (bend t y) = _ * algebraMap _ _ (line0 y)
    rw [bend_y,eval_sub,eval_X,eval_C,sub_self,line0_y,map_zero]

lemma bend_chain (t : RatFunc K) (f : Plane K) :
    dot (bend t f) = bend t (pderiv i f)-C (dx t)*bend t (pderiv j f) ∧
    derivative (bend t f) = bend t (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [bend_C,dot_c,dx_C,derivative_C,MvPolynomial.pderiv_C,MvPolynomial.pderiv_C,
      map_zero,map_zero,mul_zero,sub_zero];exact ⟨rfl,rfl⟩
  | add p q h k =>
    simp only [map_add,h.1,h.2,k.1,k.2];exact ⟨by ring,trivial⟩
  | mul_X f k h =>
    have he : dot (bend t (MvPolynomial.X k)) =
        bend t (pderiv i (MvPolynomial.X k))-C (dx t)*bend t (pderiv j (MvPolynomial.X k)) ∧
        derivative (bend t (MvPolynomial.X k)) = bend t (pderiv j (MvPolynomial.X k)) := by
      rcases axes k with rfl|rfl
      · change dot (bend t x) = _ ∧ derivative (bend t x) = _
        rw [bend_x,dot_c,dx_X,derivative_C,MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne (by decide : i ≠ j),map_zero,map_one,map_one,mul_zero,sub_zero]
        exact ⟨rfl,rfl⟩
      change dot (bend t y) = _ ∧ derivative (bend t y) = _
      rw [bend_y,dot_sub,dot_x,dot_c,derivative_sub,derivative_X,derivative_C,
        MvPolynomial.pderiv_X_self,MvPolynomial.pderiv_X_of_ne (by decide : j ≠ i),
        map_one,map_zero,mul_one,sub_zero]
      exact ⟨rfl,rfl⟩
    simp only [map_mul,dot_mul,derivative_mul,MvPolynomial.pderiv_mul,map_add,h.1,h.2,he.1,he.2]
    exact ⟨by ring,trivial⟩

lemma bend_det (t : RatFunc K) {f g : Plane K} (h : poissonBracket f g = 1) :
    det (bend t f) (bend t g) = 1 := by
  have e := congrArg (bend t) h
  rw [br,map_sub,map_mul,map_mul,map_one] at e
  rw [det,(bend_chain t f).1,(bend_chain t g).1,(bend_chain t f).2,(bend_chain t g).2]
  unfold i j
  linear_combination e

end
end Keller.Quad

/- # A quadratic component of a Keller pair -/
namespace Keller.Quad
open Polynomial FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {a b c : K[X]} {P Q : Plane K}

lemma square_expansion (ha : a ≠ 0)
    (ep : P = hor a*y^2+hor b*y+hor c) (h : poissonBracket Q P = 1) :
    ∃ r : K, r ≠ 0 ∧ ∃ l p : K[X], p.natDegree = 1 ∧
      P = MvPolynomial.C r * (y+hor l)^2 + hor p := by
  let t := rf b/(2*rf a)
  let u := rf c-rf a*t^2
  have ht : rf b = 2*rf a*t := (mul_div_cancel₀ _
    (mul_ne_zero (by norm_num) (RatFunc.algebraMap_ne_zero ha))).symm
  have e : bend t P = quad (rf a) u := by
    rw [ep,map_add,map_add,map_mul,map_mul,map_pow,bend_y,bend_hor,bend_hor,bend_hor,quad]
    unfold u
    rw [ht,map_mul,map_mul,map_ofNat,map_sub,map_mul,map_pow];ring
  have hd := bend_det t h
  rw [e] at hd
  obtain ⟨hu,p,hp,dp⟩ := vertex ha hd (show rf a*t^2+u = rf c by unfold u;ring) (bend_zero t Q)
  obtain ⟨r,ur,er⟩ := Polynomial.isUnit_iff.mp hu
  have nr := ur.ne_zero
  let l := b*C (2*r)⁻¹
  have hl : rf l = t := by
    unfold l t rf
    rw [map_mul,← er,RatFunc.algebraMap_C,RatFunc.algebraMap_C,map_inv₀,map_mul,map_ofNat,
      div_eq_mul_inv]
  have eb : b = 2*a*l := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul,map_mul,map_ofNat,show algebraMap K[X] (RatFunc K) l = t from hl]
    exact ht
  have ec : c = p+a*l^2 := by
    apply RatFunc.algebraMap_injective K
    rw [map_add,map_mul,map_pow,show algebraMap K[X] (RatFunc K) l = t from hl]
    unfold u rf at hp
    linear_combination hp
  have nd := natDegree_eq_zero_of_isUnit dp
  rw [natDegree_derivative] at nd
  have np := mt derivative_eq_zero.mpr dp.ne_zero
  refine ⟨r,nr,l,p,by omega,?_⟩
  rw [ep,eb,ec,← er]
  unfold hor
  simp only [map_add,map_mul,map_pow,map_ofNat,aeval_C,MvPolynomial.algebraMap_eq];ring

lemma square_pair (φ : Plane K →ₐ[K] Plane K) (hp : IsPoissonEndomorphism φ)
    (mp : P ∈ φ.range) (h : poissonBracket Q P = 1)
    (ha : a ≠ 0) (ep : P = hor a*y^2+hor b*y+hor c) :
    Function.Bijective φ := by
  obtain ⟨r,_,l,p,dp,e⟩ := square_expansion ha ep h
  have np : p.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by intro z;rw [z,natDegree_zero] at dp;omega)
  apply square_chart hp mp (one_mem _) one_ne_zero
    (z:=y+hor l) (r:=0) (s:=1) (b:=l) (A:=C p.leadingCoeff)
    (B:=C r*X^2+C (p.coeff 0)) (C:=0) (D:=1)
    (by simp) (by simp [lin,hor]) (by simpa using C_ne_zero.mpr np)
  rw [e]
  conv_lhs => rw [line_shape dp]
  simp only [hor,map_add,map_mul,map_pow,aeval_C,aeval_X,map_zero,map_one,
    MvPolynomial.algebraMap_eq];ring
end
end Keller.Quad

/- # A quadratic component of a Keller pair -/
namespace Keller.Quad
open Polynomial FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {φ : Plane K →ₐ[K] Plane K} {P Q : Plane K}

omit [CharZero K] in
lemma third_zero (hd : P.degreeOf j ≤ 2) :
    pderiv j (pderiv j (pderiv j P)) = 0 := by
  apply MvPolynomial.ext
  intro m
  simp only [MvPolynomial.coeff_zero,MvPolynomial.coeff_pderiv]
  have h : MvPolynomial.coeff (m+Finsupp.single j 1+Finsupp.single j 1+Finsupp.single j 1) P = 0 := by
    by_contra h
    have e := MvPolynomial.monomial_le_degreeOf j (MvPolynomial.mem_support_iff.mpr h)
    simp only [Finsupp.add_apply,Finsupp.single_eq_same] at e
    omega
  rw [h,zero_mul,zero_mul,zero_mul]

lemma expand (h : pderiv j (pderiv j (pderiv j P)) = 0) :
    ∃ a b c : K[X], P = hor a*y^2+hor b*y+hor c := by
  obtain ⟨f,hf⟩ := horizontal h
  let a := C (2:K)⁻¹*f
  have ea : 2*hor a = pderiv j (pderiv j P) := by
    rw [← hf]
    unfold a hor x
    rw [map_mul,aeval_C,← mul_assoc,show (2:Plane K) = algebraMap K (Plane K) 2 by rw [map_ofNat],← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
    ring
  have h2 : pderiv j (pderiv j P-2*hor a*y) = 0 := by
    rw [map_sub,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul,hor_dy,
      MvPolynomial.pderiv_X_self]
    have hzero : pderiv j (2:Plane K) = 0 := by
      rw [show (2:Plane K) = MvPolynomial.C (2:K) by rw [map_ofNat],MvPolynomial.pderiv_C]
    simp [ea,hzero]
  obtain ⟨b,hb⟩ := horizontal h2
  change hor b = pderiv j P-2*hor a*y at hb
  have h1 : pderiv j (P-(hor a*y^2+hor b*y)) = 0 := by
    rw [map_sub,map_add,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul,hor_dy,hor_dy,
      MvPolynomial.pderiv_pow,MvPolynomial.pderiv_X_self,hb]
    norm_num;ring
  obtain ⟨c,hc⟩ := horizontal h1
  change hor c = P-_ at hc
  exact ⟨a,b,c,by rw [hc,add_sub_cancel]⟩

/-- The quadratic element can be any image element with a Jacobian mate in
the ambient plane. The mate need not be in the image. -/
theorem low_mate (hp : IsPoissonEndomorphism φ) (mp : P ∈ φ.range)
    (h : poissonBracket Q P = 1) (hd : P.degreeOf j ≤ 2) :
    Function.Bijective φ := by
  obtain ⟨a,b,c,e⟩ := expand (third_zero hd)
  by_cases ha : a = 0
  · have eq : P = lin b c := by rw [e,ha];simp [lin,hor]
    apply low_vertical φ hp P mp
    · rw [eq,lin_dy,hor_dy]
    by_contra! z
    rw [br] at h
    unfold i j at z
    rw [z.1,z.2,mul_zero,mul_zero,sub_zero] at h
    exact zero_ne_one h
  exact square_pair φ hp mp h ha e
end
end Keller.Quad

namespace Keller
open Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
variable {K : Type*} [Field K] [CharZero K] {φ : Plane K →ₐ[K] Plane K}

theorem quadratic_component (hp : IsPoissonEndomorphism φ)
    (hd : (φ x).degreeOf j ≤ 2 ∨ (φ y).degreeOf j ≤ 2) :
    Function.Bijective φ := by
  have h : poissonBracket (φ x) (φ y) = 1 := (isPoissonEndomorphism_one_iff φ).mp hp
  rcases hd with h1|h2
  · apply Quad.low_mate hp (show φ x ∈ φ.range from ⟨x,rfl⟩) (Q:=-φ y) _ h1
    rw [br,map_neg,map_neg];rw [br] at h
    linear_combination h
  exact Quad.low_mate hp (show φ y ∈ φ.range from ⟨y,rfl⟩) h h2
end Keller

/- # A shifted pure power component of arbitrary vertical degree -/
namespace Keller.ShiftPower
open Polynomial FixedRamification Arxiv.«math.0608009» Keller.Quad
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {a c : RatFunc K} {Q V : (RatFunc K)[X]}

abbrev model (n : ℕ) (a c : RatFunc K) := C a*X^n+C c

omit [CharZero K] in
lemma dot_pow_X (n : ℕ) : dot (X^n : (RatFunc K)[X]) = 0 := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [pow_succ,dot_mul,ih,dot_x,zero_mul,mul_zero,add_zero]

omit [CharZero K] in
lemma model_dot (n : ℕ) (a c : RatFunc K) :
    dot (model n a c) = C (dx a)*X^n+C (dx c) := by
  rw [model,dot_add,dot_mul,dot_c,dot_c,dot_pow_X,mul_zero,add_zero]

omit [CharZero K] in
lemma model_d (n : ℕ) (a c : RatFunc K) :
    derivative (model n a c) = (n:(RatFunc K)[X])*C a*X^(n-1) := by
  rw [model,derivative_add,derivative_mul,derivative_C,derivative_C,derivative_X_pow,map_natCast]
  ring

omit [CharZero K] in
lemma model_dx (hn : 2 ≤ n) (a c : RatFunc K) :
    X*derivative (model n a c) = (n:(RatFunc K)[X])*C a*X^n := by
  rw [model_d,mul_left_comm,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]

omit [CharZero K] in
lemma euler_coeff (Q : (RatFunc K)[X]) (j : ℕ) :
    (X*derivative Q).coeff j = j*Q.coeff j := by
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

omit [CharZero K] in
lemma degree_step (hn : 2 ≤ n) (h : det Q (model n a c) = 1) (j : ℕ) :
    (if n ≤ j then (n:RatFunc K)*a*dx (Q.coeff (j-n)) -
      dx a*((↑(j-n):RatFunc K)*Q.coeff (j-n)) else 0) -
      dx c*(j*Q.coeff j) = if 1 = j then 1 else 0 := by
  have he :
      ((n:(RatFunc K)[X])*C a*dot Q-C (dx a)*(X*derivative Q))*X^n -
        C (dx c)*(X*derivative Q) = X := by
    rw [det,model_dot] at h
    linear_combination X*h - dot Q * model_dx hn a c
  have eq := congrArg (fun q : (RatFunc K)[X] => q.coeff j) he
  simp only [coeff_sub,coeff_mul_X_pow',coeff_C_mul,mul_assoc (n:(RatFunc K)[X]),
    coeff_natCast_mul,dot_coeff,euler_coeff,coeff_X] at eq
  simpa only [mul_assoc] using eq

lemma support_step (hn : 2 ≤ n) (h : det Q (model n a c) = 1)
    (j : ℕ) (hj : Q.coeff j ≠ 0) (hj' : 1 < j) : n ≤ j ∧ Q.coeff (j-n) ≠ 0 := by
  have hc : dx c ≠ 0 := by
    intro z
    have e := degree_step hn h 1
    rw [if_neg (by omega : ¬n ≤ 1),z,zero_mul,sub_zero,if_pos rfl] at e
    exact zero_ne_one e
  have np : dx c*(j*Q.coeff j) ≠ 0 :=
    mul_ne_zero hc (mul_ne_zero (by exact_mod_cast (by omega : j ≠ 0)) hj)
  have e := degree_step hn h j
  rw [if_neg (by omega : ¬1=j),sub_eq_zero] at e
  split at e
  · rename_i he
    refine ⟨he,fun z => np ?_⟩
    rw [← e,z,dx_zero,mul_zero,mul_zero,mul_zero,sub_zero]
  exact False.elim (np e.symm)
end
end Keller.ShiftPower

/- # A shifted pure power component of arbitrary vertical degree -/
namespace Keller.ShiftPower
open Polynomial FixedRamification Arxiv.«math.0608009» Keller.Quad
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {a c : RatFunc K} {Q V : (RatFunc K)[X]}

lemma mate_split (ha : a ≠ 0) (hn : 2 ≤ n) (h : det Q (model n a c) = 1) :
    ∃ U V : (RatFunc K)[X], Q = U.comp (model n a c)+X*V.comp (model n a c) := by
  let p := model n a c
  let w := C a⁻¹*(X-C c)
  have hw : w.comp p = X^n := by
    unfold w;rw [mul_comp,C_comp,sub_comp,X_comp,C_comp]
    unfold p model
    rw [add_sub_cancel_right,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  have sp (i : ℕ) (hi : Q.coeff i ≠ 0) :
      ∃ U V : (RatFunc K)[X], X^i = U.comp p+X*V.comp p := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases il : 1 < i
      · obtain ⟨le,e⟩ := support_step hn h i hi il
        obtain ⟨U,V,eq⟩ := ih (i-n) (by omega) e
        refine ⟨U*w,V*w,?_⟩
        rw [mul_comp U w,mul_comp V w,hw]
        calc
          _ = X^(i-n)*(X^n : (RatFunc K)[X]) := by rw [← pow_add,Nat.sub_add_cancel le]
          _ = _ := by rw [eq];ring
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (not_lt.mp il) with rfl|rfl
      · exact ⟨1,0,by simp⟩
      exact ⟨0,1,by simp⟩
  choose! U V e using sp
  refine ⟨∑ i ∈ Q.support, C (Q.coeff i)*U i,∑ i ∈ Q.support, C (Q.coeff i)*V i,?_⟩
  conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
  rw [sum_comp,sum_comp,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comp,mul_comp,C_comp,e _ (mem_support_iff.mp hi)]
  unfold p;ring

omit [CharZero K] in
lemma split_unique (ha : a ≠ 0) (hn : 2 ≤ n) {U : (RatFunc K)[X]}
    (h : U.comp (model n a c)+X^(n-1)*V.comp (model n a c) = 0) : U = 0 ∧ V = 0 := by
  have d : (model n a c).natDegree = n := by
    rw [model,natDegree_add_C,natDegree_C_mul ha,natDegree_X_pow]
  have z (p : (RatFunc K)[X]) (e : p.comp (model n a c) = 0) : p = 0 := by
    rcases comp_eq_zero_iff.mp e with g|⟨_,g⟩
    · exact g
    have t := congrArg natDegree g
    rw [d,natDegree_C] at t;omega
  have hv : V.comp (model n a c) = 0 := by
    by_contra nv
    have e := congrArg natDegree (eq_neg_of_add_eq_zero_left h)
    rw [natDegree_neg,natDegree_mul (pow_ne_zero _ X_ne_zero) nv,natDegree_X_pow,
      natDegree_comp,natDegree_comp,d] at e
    have du : n ∣ n-1+V.natDegree*n := by rw [← e];exact dvd_mul_left _ _
    have dv : n ∣ n-1 := (Nat.dvd_add_left (dvd_mul_left n V.natDegree)).mp du
    have := Nat.le_of_dvd (by omega) dv
    omega
  rw [hv,mul_zero,add_zero] at h
  exact ⟨z _ h,z _ hv⟩
end
end Keller.ShiftPower

/- # A shifted pure power component of arbitrary vertical degree -/
namespace Keller.ShiftPower
open Polynomial FixedRamification Arxiv.«math.0608009» Keller.Quad
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {a c : RatFunc K} {Q V : (RatFunc K)[X]}

def eqn (n : ℕ) (a c : RatFunc K) (V : (RatFunc K)[X]) :=
  (X-C c)*((n:(RatFunc K)[X])*C a*dot V-C (dx a)*V) - C a*C (dx c)*V = C a

lemma mate_det (ha : a ≠ 0) (hn : 2 ≤ n) (h : det Q (model n a c) = 1) :
    ∃ U : K[X], ∃ V : (RatFunc K)[X],
      Q = (U.map RatFunc.C).comp (model n a c)+X*V.comp (model n a c) ∧ eqn n a c V := by
  obtain ⟨U,V,eq⟩ := mate_split ha hn h
  have e : ((X-C c)*((n:(RatFunc K)[X])*C a*dot V-C (dx a)*V)-C a*C (dx c)*V-C a).comp (model n a c) +
      X^(n-1)*((n:(RatFunc K)[X])*C a^2*dot U).comp (model n a c) = 0 := by
    rw [eq,det,dot_add,dot_mul,dot_x,dot_comp,dot_comp,model_d,derivative_add,
      derivative_mul,derivative_X,derivative_comp,derivative_comp,model_d,model_dot] at h
    simp only [sub_comp,mul_comp,X_comp,C_comp,pow_comp,
      show (n:(RatFunc K)[X]).comp (model n a c) = n by rw [← map_natCast C,C_comp,map_natCast]]
    have hz : (X : (RatFunc K)[X])^n = X*X^(n-1) := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]
    simp only [model,hz] at h ⊢
    linear_combination C a*h
  obtain ⟨e1,e2⟩ := split_unique ha hn e
  have nz : (n:(RatFunc K)[X]) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨u,eu⟩ := fixed_coeffs ((mul_eq_zero.mp e2).resolve_left
    (mul_ne_zero nz (pow_ne_zero _ (C_ne_zero.mpr ha))))
  exact ⟨u,V,by rw [← eu,← eq],sub_eq_zero.mp e1⟩

omit [CharZero K] in
lemma top_rule (ha : a ≠ 0) (h : eqn n a c V) : V ≠ 0 ∧
    n*a*dx V.leadingCoeff - dx a*V.leadingCoeff = 0 := by
  unfold eqn at h
  have nz : V ≠ 0 := by
    intro z;apply C_ne_zero.mpr ha;rw [← h,z];simp [dot]
  refine ⟨nz,?_⟩
  let j := V.natDegree
  have hv : V.coeff (j+1) = 0 := coeff_eq_zero_of_natDegree_lt (by unfold j;omega)
  have hh := congrArg (fun p : (RatFunc K)[X] => p.coeff (j+1)) h
  simp only [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,mul_assoc,coeff_natCast_mul,dot_coeff,
    hv,dx_zero,coeff_C_succ,mul_zero,sub_zero] at hh
  rw [mul_assoc];exact hh

omit [CharZero K] in
lemma coeff_rule (h : eqn n a c V) (i : ℕ) :
    n*a*dx (V.coeff i)-dx a*V.coeff i =
      c*(n*a*dx (V.coeff (i+1))-dx a*V.coeff (i+1))+a*dx c*V.coeff (i+1) := by
  unfold eqn at h
  have hh := congrArg (fun p : (RatFunc K)[X] => p.coeff (i+1)) h
  simp only [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,mul_assoc,coeff_natCast_mul,dot_coeff,
    coeff_C_succ] at hh
  linear_combination hh
end
end Keller.ShiftPower

/- # A shifted pure power component of arbitrary vertical degree -/
namespace Keller.ShiftPower
open Polynomial FixedRamification Arxiv.«math.0608009» Keller.Quad
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {a c : RatFunc K} {Q V : (RatFunc K)[X]}

lemma prim_step {p : K[X]} (hn : 2 ≤ n) (hp : p ≠ 0) :
    ∃ q : K[X], q.natDegree = p.natDegree+1 ∧ (n:K[X])*derivative q = (n:K[X])*X*derivative p+p := by
  have nzK : (n:K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let r := (n:K[X])*X*derivative p+p
  have cf (j : ℕ) : r.coeff j = ((n:K)*(j:K)+1)*p.coeff j := by
    cases j with
    | zero => simp [r,mul_assoc]
    | succ j =>
      rw [show r = (n:K[X])*X*derivative p+p from rfl,coeff_add,mul_assoc,coeff_natCast_mul,
        coeff_X_mul,coeff_derivative,Nat.cast_succ];ring
  have nt : r.coeff p.natDegree ≠ 0 := by
    rw [cf,coeff_natDegree]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (n*p.natDegree))
      (leadingCoeff_ne_zero.mpr hp)
  have dr : r.natDegree = p.natDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr
      fun i hi => by rw [cf,coeff_eq_zero_of_natDegree_lt hi,mul_zero]) nt
  obtain ⟨q,hq⟩ := integrate (C (n:K)⁻¹*r)
  have e : (n:K[X])*derivative q = r := by
    rw [hq,← mul_assoc,show (n:K[X]) = C (n:K) by rw [map_natCast],← map_mul,mul_inv_cancel₀ nzK,
      map_one,one_mul]
  refine ⟨q,?_,e⟩
  have nz : derivative q ≠ 0 := by
    intro z;apply nt;rw [← e,z,mul_zero,coeff_zero]
  have h := congrArg natDegree e
  rw [natDegree_mul (by exact_mod_cast (by omega : n ≠ 0)) nz,natDegree_natCast,natDegree_derivative,dr] at h
  have k := mt derivative_eq_zero.mpr nz
  omega


end
end Keller.ShiftPower

/- # A shifted pure power component of arbitrary vertical degree -/
namespace Keller.ShiftPower
open Polynomial FixedRamification Arxiv.«math.0608009» Keller.Quad
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {a c : RatFunc K} {Q V : (RatFunc K)[X]}

variable {l s t : RatFunc K}

lemma descend_coeff (hn : 2 ≤ n) (ha : a ≠ 0) (hl : l ≠ 0) (h : (n:RatFunc K)*a*dx l - dx a*l = 0)
    (e : (n:RatFunc K)*a*dx s-dx a*s = c*((n:RatFunc K)*a*dx t-dx a*t)+a*dx c*t)
    {p : K[X]} (hp : p ≠ 0) (et : t = l * aeval c p) :
    ∃ q : K[X], q ≠ 0 ∧ q.natDegree = p.natDegree+1 ∧ s = l * aeval c q := by
  obtain ⟨q,dq,eq⟩ := prim_step hn hp
  have hq := congrArg (aeval c) eq
  rw [map_mul,map_add,map_mul,map_mul,aeval_X,map_natCast] at hq
  have he : dx (s/l-aeval c q) = 0 := by
    rw [dx_sub,dx_at]
    apply mul_right_cancel₀ (pow_ne_zero 2 hl)
    rw [sub_mul,dx_div _ _ hl,zero_mul]
    rw [et,dx_mul,dx_at] at e
    apply mul_left_cancel₀ (show (n:RatFunc K)*a ≠ 0 from mul_ne_zero (by exact_mod_cast (by omega : n ≠ 0)) ha)
    linear_combination l*e + (c*l*aeval c p-s)*h - a*l^2*dx c*hq
  obtain ⟨v,hv⟩ := dx_const he
  have nd : (q+C v).natDegree = p.natDegree+1 := by rw [natDegree_add_C,dq]
  refine ⟨q+C v,fun z => by rw [z,natDegree_zero] at nd;omega,nd,?_⟩
  rw [map_add,aeval_C,RatFunc.algebraMap_eq_C,← hv,add_sub_cancel,
    mul_div_cancel₀ _ hl]

lemma coeff_family (hn : 2 ≤ n) (ha : a ≠ 0) (h : eqn n a c V) :
    ∃ p : ℕ → K[X], ∀ i ≤ V.natDegree, p i ≠ 0 ∧
      (p i).natDegree = V.natDegree-i ∧ V.coeff i = V.leadingCoeff*aeval c (p i) := by
  obtain ⟨nv,el⟩ := top_rule ha h
  have hlead := leadingCoeff_ne_zero.mpr nv
  have ex (i : ℕ) (hi : i ≤ V.natDegree) :
      ∃ p : K[X], p ≠ 0 ∧ p.natDegree = V.natDegree-i ∧
        V.coeff i = V.leadingCoeff*aeval c p := by
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨1,one_ne_zero,by simp,by simp⟩
    | of_succ i hi ih =>
      obtain ⟨p,np,dp,ep⟩ := ih
      obtain ⟨q,nq,dq,eq⟩ := descend_coeff hn ha hlead el (coeff_rule h i) np ep
      exact ⟨q,nq,by omega,eq⟩
  choose! p e using ex
  exact ⟨p,e⟩


end
end Keller.ShiftPower

/- # A shifted pure power component of arbitrary vertical degree -/
namespace Keller.ShiftPower
open Polynomial FixedRamification Arxiv.«math.0608009» Keller.Quad
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {a c : RatFunc K} {Q V : (RatFunc K)[X]}

lemma scaled_eval (hn : 2 ≤ n) (ha : a ≠ 0) (h : eqn n a c V) (g : K[X]) :
    ∃ R : (K[X])[X], IsUnit R.leadingCoeff ∧
      (V.eval <| rf g) = V.leadingCoeff * aeval c R := by
  obtain ⟨p,hp⟩ := coeff_family hn ha h
  let n := V.natDegree
  let R := ∑ i ∈ Finset.range (n+1), (p i).map C * C (g^i)
  have h0 := hp 0 (Nat.zero_le _)
  have hd : (p 0).natDegree = n := h0.2.1
  have hu : IsUnit (R.coeff n) := by
    unfold R
    rw [finsetSum_coeff,Finset.sum_eq_single_of_mem 0 (by simp)]
    · rw [pow_zero,map_one,mul_one,coeff_map,← hd,coeff_natDegree]
      exact (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr h0.1)).map _
    intro i hi i0
    have he := (hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2.1
    have lt : (p i).natDegree < n := by have hi' := Finset.mem_range.mp hi;unfold n at *;omega
    rw [coeff_mul_C,coeff_map,coeff_eq_zero_of_natDegree_lt lt,map_zero,zero_mul]
  have le : R.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have he := (hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2.1
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,add_zero]
    exact natDegree_map_le.trans (he.le.trans (Nat.sub_le _ _))
  have hn := natDegree_eq_of_le_of_coeff_ne_zero le hu.ne_zero
  refine ⟨R,by rw [leadingCoeff,hn];exact hu,?_⟩
  rw [eval_eq_sum_range' (show V.natDegree < n+1 from Nat.lt_succ_self _)]
  unfold R
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2.2,map_mul,rf_map,aeval_C,map_pow]
  unfold rf;ring

omit [CharZero K] in
lemma force_integral {k : K} (n : ℕ) (g q : K[X]) (R : (K[X])[X]) (hr : IsUnit R.leadingCoeff)
    (he : (c-rf g)*(aeval c R)^n = rf q/RatFunc.C k) : ∃ p : K[X], c = rf p := by
  let S := (X-C g)*R^n
  let u := q*C k⁻¹
  have nr : R ≠ 0 := leadingCoeff_ne_zero.mp hr.ne_zero
  have ns : S.natDegree ≠ 0 := by
    unfold S
    rw [natDegree_mul (X_sub_C_ne_zero _) (pow_ne_zero _ nr),natDegree_X_sub_C]
    omega
  have lt : (C u).degree < S.degree :=
    lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero ns))
  have hl : IsUnit (S-C u).leadingCoeff := by
    rw [leadingCoeff_sub_of_degree_lt lt]
    unfold S;rw [leadingCoeff_mul,leadingCoeff_X_sub_C,leadingCoeff_pow,one_mul]
    exact hr.pow _
  have h0 : aeval c (S-C u) = 0 := by
    unfold S u
    rw [map_sub,map_mul,map_pow,map_sub,aeval_X,aeval_C,aeval_C,he,map_mul,
      RatFunc.algebraMap_C,map_inv₀,div_eq_mul_inv,sub_self]
  have h := isIntegral_leadingCoeff_smul _ _ h0
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  obtain ⟨r,er⟩ := hl.exists_right_inv
  refine ⟨r*z,?_⟩
  unfold rf
  rw [map_mul,hz,Algebra.smul_def,← mul_assoc,← map_mul,mul_comm r,er,map_one,one_mul]


end
end Keller.ShiftPower

/- # A shifted pure power component of arbitrary vertical degree -/
namespace Keller.ShiftPower
open Polynomial FixedRamification Arxiv.«math.0608009» Keller.Quad
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {a c : RatFunc K} {Q V : (RatFunc K)[X]}

omit [CharZero K] in
lemma dx_power (l : RatFunc K) (n : ℕ) :
    dx (l^n) = n*l^(n-1)*dx l := by
  induction n with
  | zero => simp [dx_one]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n;simp
    rw [pow_succ,dx_mul,ih,Nat.cast_succ,Nat.succ_sub_one]
    have el : l^(n-1)*l = l^n := by rw [← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    linear_combination (n:RatFunc K)*dx l*el

lemma lead_power {l : RatFunc K} (hn : 2 ≤ n) (ha : a ≠ 0) (hl : l ≠ 0)
    (h : n*a*dx l - dx a*l = 0) :
    ∃ k : K, k ≠ 0 ∧ l^n = RatFunc.C k*a := by
  have hz : dx (l^n/a) = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ha)
    rw [dx_div _ _ ha,dx_power]
    have el : l^(n-1)*l = l^n := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
    linear_combination l^(n-1)*h + dx a*el
  obtain ⟨k,hk⟩ := dx_const hz
  refine ⟨k,fun z => div_ne_zero (pow_ne_zero n hl) ha ?_,(div_eq_iff ha).mp hk⟩
  rw [hk,z,map_zero]
end
end Keller.ShiftPower

/- # A shifted pure power component of arbitrary vertical degree -/
namespace Keller.ShiftPower
open Polynomial FixedRamification Arxiv.«math.0608009» Keller.Quad
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {a c : RatFunc K} {Q V : (RatFunc K)[X]}

variable {a g q : K[X]} {c t : RatFunc K} {Q V : (RatFunc K)[X]}

lemma vertex_poly (hn : 2 ≤ n) (ha : a ≠ 0) (hv : eqn n (rf a) c V)
    (et : rf a * t^n+c = rf g) (eq : t*(V.eval <| rf g) = rf q) :
    ∃ p : K[X], c = rf p := by
  have Han := RatFunc.algebraMap_ne_zero ha
  obtain ⟨nv,he⟩ := top_rule Han hv
  obtain ⟨k,nk,hk⟩ := lead_power hn Han (leadingCoeff_ne_zero.mpr nv) he
  obtain ⟨R,hr,hR⟩ := scaled_eval hn Han hv g
  apply force_integral (k:=k) n g (-(q^n)) R hr
  have nc : RatFunc.C k ≠ 0 := (map_ne_zero_iff _ RatFunc.C_injective).mpr nk
  apply (eq_div_iff nc).mpr
  have h := congrArg (fun s : RatFunc K => s^n) eq
  rw [hR,mul_pow,mul_pow,hk] at h
  have eq' : rf (-(q^n)) = -(rf q)^n := by unfold rf;rw [map_neg,map_pow]
  rw [eq']
  linear_combination -h + (RatFunc.C k)*(aeval c R)^n * et

lemma vertex_units (hn : 2 ≤ n) (ha : a ≠ 0) {p : K[X]} (hv : eqn n (rf a) (rf p) V) :
    IsUnit a ∧ IsUnit (derivative p) := by
  have Han := RatFunc.algebraMap_ne_zero ha
  obtain ⟨nv,he⟩ := top_rule Han hv
  obtain ⟨k,_,hk⟩ := lead_power hn Han (leadingCoeff_ne_zero.mpr nv) he
  obtain ⟨R,_,hR⟩ := scaled_eval hn Han hv p
  unfold eqn at hv
  have h := congrArg (Polynomial.eval <| rf p) hv
  simp only [eval_sub,eval_mul,eval_C,eval_X,sub_self,zero_mul,zero_sub,dx_rf] at h
  have hz : rf (derivative p) * (V.eval <| rf p) = -1 := by
    apply mul_left_cancel₀ Han
    linear_combination -h
  have ht : a*(derivative p)^n*(C k*(R.eval p)^n*(-1)^n) = 1 := by
    apply RatFunc.algebraMap_injective K
    have hz' : rf (derivative p) * (V.eval <| rf p) * (-1) = 1 := by rw [hz];ring
    have h' := congrArg (fun x : RatFunc K => x^n) hz'
    rw [hR,mul_pow,mul_pow,mul_pow,hk,one_pow] at h'
    have ht : aeval (rf p) R = rf (R.eval p) := by
      rw [aeval_def];exact eval₂_at_apply _ _
    rw [ht] at h'
    unfold rf at h'
    simp only [map_mul,map_pow,RatFunc.algebraMap_C,map_neg,map_one]
    linear_combination h'
  have hu : IsUnit (a*derivative p^n) := isUnit_of_dvd_one ⟨_,ht.symm⟩
  exact ⟨isUnit_of_dvd_unit (dvd_mul_right _ _) hu,isUnit_of_dvd_unit
    ((dvd_pow_self _ (by omega : n ≠ 0)).trans (dvd_mul_left _ _)) hu⟩

lemma vertex (hn : 2 ≤ n) (ha : a ≠ 0) (h : det Q (model n (rf a) c) = 1)
    (et : rf a * t^n+c = rf g) (eq : Q.eval t = rf q) :
    IsUnit a ∧ ∃ p : K[X], c = rf p ∧ IsUnit (derivative p) := by
  obtain ⟨U,V,hq,hv⟩ := mate_det (RatFunc.algebraMap_ne_zero ha) hn h
  have he : eval t (model n (rf a) c) = rf g := by
    rw [model,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_C,et]
  rw [hq,eval_add,eval_mul,eval_X,eval_comp,eval_comp,he] at eq
  have hm : (Polynomial.eval <| rf g) (U.map RatFunc.C) = rf (U.comp g) := by
    rw [eval_map]
    clear eq hq
    induction U using Polynomial.induction_on' with
    | add u v e f =>
      rw [eval₂_add,add_comp,e,f]
      exact (map_add _ _ _).symm
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
        eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
      unfold rf;rw [map_mul,map_pow,RatFunc.algebraMap_C]
  have ez : t*(V.eval <| rf g) = rf (q-U.comp g) := by
    rw [hm] at eq
    unfold rf at *
    rw [map_sub];linear_combination eq
  obtain ⟨p,rfl⟩ := vertex_poly hn ha hv et ez
  have hp := vertex_units hn ha hv
  exact ⟨hp.1,p,rfl,hp.2⟩

end
end Keller.ShiftPower

/- # A shifted pure power component of arbitrary vertical degree -/
namespace Keller.ShiftPower
open Polynomial FixedRamification Arxiv.«math.0608009» Keller.Quad
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {a : K[X]} {c t : RatFunc K}
  {P Q : Plane K} {φ : Plane K →ₐ[K] Plane K}

lemma bend_kernel (t : RatFunc K) (P : Plane K) (e : bend t P = 0) : P = 0 := by
  induction P using WellFounded.induction (measure (fun p : Plane K => p.totalDegree)).wf with
  | h P ih =>
    have hd : pderiv j P = 0 := by
      by_contra z
      apply z
      apply ih _ (show (pderiv j P).totalDegree < P.totalDegree from degree_drop z)
      rw [← (bend_chain t P).2,e,map_zero]
    obtain ⟨p,hp⟩ := horizontal hd
    change hor p = P at hp
    rw [← hp,bend_hor,C_eq_zero] at e
    have h : p = 0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective K)).mp e
    rw [← hp,h,hor,map_zero]

lemma classify (hn : 2 ≤ n) (ha : a ≠ 0) (ep : bend t P = model n (rf a) c)
    (h : poissonBracket Q P = 1) :
    ∃ r : K, r ≠ 0 ∧ ∃ l p : K[X], p.natDegree = 1 ∧ rf l = t ∧ c = rf p ∧
      P = MvPolynomial.C r * (y+hor l)^n + hor p := by
  have ed := bend_det t h
  rw [ep] at ed
  have eg := bend_zero t P
  rw [ep,model,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_C] at eg
  obtain ⟨hu,p,hp,dp⟩ := vertex hn ha ed eg (bend_zero t Q)
  obtain ⟨r,ur,er⟩ := Polynomial.isUnit_iff.mp hu
  have nr := ur.ne_zero
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  have ex : ∃ l : K[X], rf l = t := by
    apply IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (show 0 < n by omega)
    apply IsIntegrallyClosed.isIntegral_iff.mpr
    refine ⟨b*(line0 P-p),?_⟩
    rw [map_mul,map_sub]
    unfold rf at eg hp
    rw [← eg,← hp,add_sub_cancel_right,← mul_assoc,← map_mul,mul_comm b,hb,map_one,one_mul]
  obtain ⟨l,hl⟩ := ex
  have nd := natDegree_eq_zero_of_isUnit dp
  rw [natDegree_derivative] at nd
  have np := mt derivative_eq_zero.mpr dp.ne_zero
  refine ⟨r,nr,l,p,by omega,hl,hp,?_⟩
  apply sub_eq_zero.mp
  apply bend_kernel t
  rw [map_sub,ep,map_add,map_mul,map_pow,map_add,bend_y,bend_hor,bend_hor,
    bend_C,hl,sub_add_cancel,← hp,model,← er,rf,RatFunc.algebraMap_C,sub_self]

/-- A shifted pure power in the vertical variable, with rational shift
and rational remainder over K(x), and a polynomial Jacobian mate. -/
theorem criterion (hp : IsPoissonEndomorphism φ) (mp : P ∈ φ.range)
    (h : poissonBracket Q P = 1) (hn : 2 ≤ n) (ha : a ≠ 0)
    (ep : bend t P = model n (rf a) c) : Function.Bijective φ := by
  obtain ⟨r,_,l,p,dp,_,_,e⟩ := classify hn ha ep h
  have np : p.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by intro z;rw [z,natDegree_zero] at dp;omega)
  apply square_chart hp mp (one_mem _) one_ne_zero
    (z:=y+hor l) (r:=0) (s:=1) (b:=l) (A:=C p.leadingCoeff)
    (B:=C r*X^n+C (p.coeff 0)) (C:=0) (D:=1)
    (by simp) (by simp [lin,hor]) (by simpa using C_ne_zero.mpr np)
  rw [e]
  conv_lhs => rw [line_shape dp]
  simp only [hor,map_add,map_mul,map_pow,aeval_C,aeval_X,map_zero,map_one,
    MvPolynomial.algebraMap_eq];ring

end
end Keller.ShiftPower

/- # A shifted pure power component of arbitrary vertical degree -/
namespace Keller.ShiftPower
open Polynomial FixedRamification Arxiv.«math.0608009» Keller.Quad
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {a c : RatFunc K} {Q V : (RatFunc K)[X]}

omit [CharZero K] in
lemma base_coeff (P : Plane K) (i : ℕ) :
    ∃ b : K[X], (bend 0 P).coeff i = rf b := by
  induction P using MvPolynomial.induction_on generalizing i with
  | C r =>
    refine ⟨if i = 0 then C r else 0,?_⟩
    rw [bend_C,coeff_C]
    split <;> simp [rf,RatFunc.algebraMap_C]
  | add P Q hp hq =>
    obtain ⟨a,ha⟩ := hp i
    obtain ⟨b,hb⟩ := hq i
    exact ⟨a+b,by rw [map_add,coeff_add,ha,hb];exact (map_add _ _ _).symm⟩
  | mul_X P k hp =>
    rw [map_mul]
    rcases axes k with rfl|rfl
    · obtain ⟨b,hb⟩ := hp i
      refine ⟨b*X,?_⟩
      change (bend 0 P*bend 0 x).coeff i = _
      rw [bend_x,coeff_mul_C,hb]
      unfold rf;rw [map_mul,RatFunc.algebraMap_X]
    change ∃ b : K[X], (bend 0 P*bend 0 y).coeff i = _
    rw [bend_y,map_zero,sub_zero]
    cases i with
    | zero => exact ⟨0,by simp [rf]⟩
    | succ i => rw [coeff_mul_X];exact hp i

omit [CharZero K] in
lemma bend_comp (t : RatFunc K) (P : Plane K) :
    bend t P = (bend 0 P).comp (X-C t) := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [bend_C,bend_C,C_comp]
  | add P Q hp hq => rw [map_add,map_add,add_comp,hp,hq]
  | mul_X P k hp =>
    rw [map_mul,map_mul,mul_comp,hp]
    rcases axes k with rfl|rfl
    · change _ * bend t x = _ * (bend 0 x).comp _
      rw [bend_x,bend_x,C_comp]
    change _ * bend t y = _ * (bend 0 y).comp _
    rw [bend_y,bend_y,map_zero,sub_zero,X_comp]

lemma slope {q : (RatFunc K)[X]} (nq : derivative q ≠ 0)
    (h : derivative q ∣ q) :
    ∃ t : RatFunc K, let r := q.comp (X-C t)
                    C (r.natDegree : RatFunc K)*r = X*derivative r := by
  have nz : q ≠ 0 := fun z => nq (by rw [z,map_zero])
  obtain ⟨l,e⟩ := h
  have nl : l ≠ 0 := fun z => nz (e.trans (by rw [z,mul_zero]))
  have d := congrArg natDegree e
  rw [natDegree_mul nq nl,natDegree_derivative] at d
  have he := mt derivative_eq_zero.mpr nq
  have dl : l.natDegree = 1 := by omega
  have h0 := congrArg leadingCoeff e
  rw [leadingCoeff_mul,leadingCoeff_derivative] at h0
  have h1 : (q.natDegree:RatFunc K)*l.leadingCoeff = 1 := by
    apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr nz)
    linear_combination -h0
  have hs : C (q.natDegree:RatFunc K)*l = X+C ((q.natDegree:RatFunc K)*l.coeff 0) := by
    conv_lhs => arg 2;rw [line_shape dl]
    rw [mul_add,← mul_assoc,← map_mul,h1,map_one,one_mul,← map_mul]
  let t := (q.natDegree:RatFunc K)*l.coeff 0
  have hw : C (q.natDegree:RatFunc K)*q = (X+C t)*derivative q := by
    conv_lhs => arg 2;rw [e]
    rw [mul_left_comm,hs,mul_comm]
  refine ⟨t,?_⟩
  dsimp only
  have ht := congrArg (fun p : (RatFunc K)[X] => p.comp (X-C t)) hw
  rw [mul_comp,C_comp,mul_comp,add_comp,X_comp,C_comp,sub_add_cancel] at ht
  rw [natDegree_comp,natDegree_X_sub_C,mul_one,derivative_comp,derivative_sub,
    derivative_X,derivative_C,sub_zero,one_mul]
  exact ht
end
end Keller.ShiftPower

/- # A shifted pure power component of arbitrary vertical degree -/
namespace Keller.ShiftPower
open Polynomial FixedRamification Arxiv.«math.0608009» Keller.Quad
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {a c : RatFunc K} {Q V : (RatFunc K)[X]}

lemma sparse_shape {p : (RatFunc K)[X]} (hn : 2 ≤ p.natDegree)
    (h : C ((derivative p).natDegree : RatFunc K)*derivative p = X*derivative (derivative p)) :
    p = model p.natDegree p.leadingCoeff (p.coeff 0) := by
  ext i
  rw [model,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
  by_cases hi : i = p.natDegree
  · rw [if_pos hi,if_neg (by omega : i ≠ 0),mul_one,add_zero,hi,coeff_natDegree]
  rw [if_neg hi,mul_zero,zero_add]
  cases i with
  | zero => simp
  | succ i =>
    have he := congrArg (fun q : (RatFunc K)[X] => q.coeff i) h
    rw [coeff_C_mul,euler_coeff] at he
    have ne : ((derivative p).natDegree:RatFunc K) ≠ (i:RatFunc K) := by
      exact_mod_cast (show (derivative p).natDegree ≠ i by rw [natDegree_derivative];omega)
    have hz := (mul_eq_mul_right_iff.mp he).resolve_left ne
    rw [coeff_derivative] at hz
    rw [if_neg (by omega : i+1 ≠ 0)]
    exact (mul_eq_zero.mp hz).resolve_right (by exact_mod_cast Nat.succ_ne_zero i)

variable {φ : Plane K →ₐ[K] Plane K} {P R : Plane K}

theorem one_critical (hp : IsPoissonEndomorphism φ) (mp : P ∈ φ.range)
    (hm : poissonBracket R P = 1)
    (h : derivative (derivative (bend 0 P)) ∣ derivative (bend 0 P)) : Function.Bijective φ := by
  by_cases z : derivative (derivative (bend 0 P)) = 0
  · rw [z,zero_dvd_iff] at h
    have he := bend_kernel 0 (pderiv j P) (by rw [← (bend_chain 0 P).2,h])
    apply bijective_of_horizontal φ hp _ mp he
    intro hi
    rw [br] at hm
    unfold j at he
    rw [hi,he,mul_zero,mul_zero,sub_zero] at hm
    exact zero_ne_one hm
  have nz := z
  obtain ⟨t,e⟩ := slope nz h
  have ed : derivative (bend t P) = (derivative (bend 0 P)).comp (X-C t) := by
    rw [bend_comp,derivative_comp,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul]
  have hd : 2 ≤ (bend t P).natDegree := by
    rw [bend_comp,natDegree_comp,natDegree_X_sub_C,mul_one]
    have hd := mt derivative_eq_zero.mpr nz
    rw [natDegree_derivative] at hd;omega
  have sp := sparse_shape hd (by rw [ed];exact e)
  obtain ⟨a,ha⟩ := base_coeff P (bend 0 P).natDegree
  have top : (bend t P).leadingCoeff = rf a := by
    rw [bend_comp,leadingCoeff_comp (by simp : (X-C t).natDegree ≠ 0),
      leadingCoeff_X_sub_C,one_pow,mul_one,← ha,coeff_natDegree]
  have na : a ≠ 0 := by
    intro z
    have h0 : bend t P = 0 := leadingCoeff_eq_zero.mp (top.trans (by rw [z,rf,map_zero]))
    rw [h0,natDegree_zero] at hd;omega
  rw [top] at sp
  exact criterion hp mp hm hd na sp

end
end Keller.ShiftPower

/- # A divisibility test in the original polynomial plane -/
namespace Keller
open Polynomial FixedRamification Arxiv.«math.0608009» Keller.Quad
open MvPolynomial (pderiv poissonBracket)
variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K}
  {φ : Plane K →ₐ[K] Plane K}

/-- In particular, this covers any y-degree for which the second vertical
derivative divides the first after clearing a horizontal denominator. -/
theorem derivative_test (hp : IsPoissonEndomorphism φ) (mp : P ∈ φ.range)
    (hm : poissonBracket Q P = 1)
    (hd : pderiv j (pderiv j P) = 0 ∨
      ∃ s : K[X], s ≠ 0 ∧ pderiv j (pderiv j P) ∣ hor s * pderiv j P) :
    Function.Bijective φ := by
  rcases hd with z|⟨s,ns,l,hl⟩
  · apply low_vertical φ hp P mp z
    by_contra! h
    rw [br] at hm
    unfold i j at h
    rw [h.1,h.2,mul_zero,mul_zero,sub_zero] at hm
    exact zero_ne_one hm
  apply ShiftPower.one_critical hp mp hm
  have he := congrArg (bend 0) hl
  rw [map_mul,map_mul,bend_hor,← (bend_chain 0 (pderiv j P)).2,
    ← (bend_chain 0 P).2] at he
  have hu : IsUnit (C (rf s)) := isUnit_C.mpr
    (isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero ns))
  exact (show IsRelPrime (derivative (derivative (bend 0 P))) (C (rf s)) from
    hu.isRelPrime_right).dvd_of_dvd_mul_left ⟨_,he⟩
end Keller

/- # Weighted leading forms of a Keller pair -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
def chart (t : K[X]) : Plane K →+* K[X][Y] :=
  MvPolynomial.eval₂Hom (C.comp C) (Sum.elim (fun _ => C X) (fun _ => X-C t))

lemma chart_x (t : K[X]) : chart t x = C X := by simp [chart,x,i]
lemma chart_y (t : K[X]) : chart t y = X-C t := by simp [chart,y,j]
lemma chart_C (t : K[X]) (r : K) : chart t (MvPolynomial.C r) = C (C r) := by simp [chart]

lemma recover (t : K[X]) (f : Plane K) :
    eval₂ (aeval (x : Plane K)).toRingHom (y+hor t) (chart t f) = f := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [chart_C,eval₂_C];simp
  | add f g h k => rw [map_add,eval₂_add,h,k]
  | mul_X f k h =>
    rw [map_mul,eval₂_mul,h]
    rcases axes k with rfl|rfl
    · rw [chart_x,eval₂_C];simp [x]
    rw [chart_y,eval₂_sub,eval₂_X,eval₂_C];simp [hor,y]

lemma inject (t : K[X]) : Function.Injective (chart t) := by
  exact Function.LeftInverse.injective (recover t)

def dx (p : K[X][Y]) := swap (derivative (swap p))
lemma dx_coeff (p : K[X][Y]) (r : ℕ) : (dx p).coeff r = derivative (p.coeff r) := by
  rw [dx,sw_coeff,swap_swap_apply]
lemma dx_add (p q : K[X][Y]) : dx (p+q) = dx p + dx q := by simp [dx]
lemma dx_sub (p q : K[X][Y]) : dx (p-q) = dx p - dx q := by simp [dx]
lemma dx_mul (p q : K[X][Y]) : dx (p*q) = dx p*q+p*dx q := by
  simp only [dx,map_mul,derivative_mul,map_add,swap_swap_apply]
lemma dx_c (p : K[X]) : dx (C p) = C (derivative p) := by
  rw [dx,swap_C,derivative_map,swap_map_C]
lemma dx_x : dx (X : K[X][Y]) = 0 := by rw [dx,swap_Y,derivative_C,map_zero]

lemma transpose (p : K[X][Y]) (l r : ℕ) :
    ((swap p).coeff l).coeff r = (p.coeff r).coeff l := by
  induction p using Polynomial.induction_on' with
  | add f g h k => simp only [map_add,coeff_add,h,k]
  | monomial n a =>
    rw [swap_monomial,mul_comm,coeff_C_mul,coeff_map,coeff_monomial,mul_comm,coeff_C_mul,coeff_X_pow]
    split_ifs <;> simp_all
end
end Keller.Weight

/- # Weighted leading forms of a Keller pair -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
lemma chart_chain (t : K[X]) (f : Plane K) :
    dx (chart t f) = chart t (pderiv i f)-C (derivative t)*chart t (pderiv j f) ∧
    derivative (chart t f) = chart t (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [chart_C,dx_c,derivative_C,derivative_C,MvPolynomial.pderiv_C,MvPolynomial.pderiv_C,
      map_zero,map_zero,mul_zero,sub_zero];exact ⟨rfl,rfl⟩
  | add p q h k =>
    simp only [dx_add,map_add,h.1,h.2,k.1,k.2];exact ⟨by ring,trivial⟩
  | mul_X f k h =>
    have he : dx (chart t (MvPolynomial.X k)) =
        chart t (pderiv i (MvPolynomial.X k))-C (derivative t)*chart t (pderiv j (MvPolynomial.X k)) ∧
        derivative (chart t (MvPolynomial.X k)) = chart t (pderiv j (MvPolynomial.X k)) := by
      rcases axes k with rfl|rfl
      · change dx (chart t x) = _ ∧ derivative (chart t x) = _
        rw [chart_x,dx_c,derivative_X,derivative_C,MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne (by decide : i ≠ j),map_zero,map_one,map_one,mul_zero,sub_zero]
        exact ⟨rfl,rfl⟩
      change dx (chart t y) = _ ∧ derivative (chart t y) = _
      rw [chart_y,dx_sub,dx_x,dx_c,derivative_sub,derivative_X,derivative_C,
        MvPolynomial.pderiv_X_self,MvPolynomial.pderiv_X_of_ne (by decide : j ≠ i),
        map_one,map_zero,mul_one,sub_zero]
      exact ⟨rfl,rfl⟩
    simp only [map_mul,dx_mul,derivative_mul,MvPolynomial.pderiv_mul,map_add,h.1,h.2,he.1,he.2]
    exact ⟨by ring,trivial⟩

def jac (p q : K[X][Y]) := dx p * derivative q - derivative p * dx q

lemma chart_jac (t : K[X]) (h : poissonBracket P Q = 1) :
    jac (chart t P) (chart t Q) = 1 := by
  have e := congrArg (chart t) h
  rw [br,map_sub,map_mul,map_mul,map_one] at e
  rw [jac,(chart_chain t P).1,(chart_chain t Q).1,(chart_chain t P).2,(chart_chain t Q).2]
  unfold i j
  linear_combination e

def liftK (w : ℕ) : K[X] →+* K[X][Y] :=
  (mapRingHom C).comp (compRingHom (X^w))

def sc (w d : ℕ) : K[X][Y] →+* K[X][Y] :=
  eval₂RingHom (liftK w) (C X*X^d)

lemma sc_C (w d : ℕ) (p : K[X]) : sc w d (C p) = (p.comp (X^w)).map C := by
  simp [sc,liftK]

lemma sc_X (w d : ℕ) : sc w d (X : K[X][Y]) = C X*X^d := by
  simp [sc]

lemma sc_coeff (w d : ℕ) (p : K[X][Y]) (r : ℕ) :
    (swap (sc w d p)).coeff r = (p.coeff r).comp (X^w)*X^(d*r) := by
  induction p using Polynomial.induction_on' with
  | add f g h k => rw [map_add,map_add,coeff_add,coeff_add,add_comp,add_mul,h,k]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,sc_X,sc_C,map_mul,map_pow,swap_map_C,
      map_mul,swap_C,map_X,map_pow,swap_Y, mul_pow,← map_pow,← map_pow,← pow_mul,
      mul_comm (X^n),← mul_assoc,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp_all
end
end Keller.Weight

/- # Weighted leading forms of a Keller pair -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
def eu (p : K[X][Y]) := X*derivative p

lemma eu_coeff (p : K[X][Y]) (r : ℕ) :
    (eu p).coeff r = r*p.coeff r := by
  cases r with
  | zero => simp [eu]
  | succ j => rw [eu,coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

lemma eu_mul (p q : K[X][Y]) : eu (p*q) = eu p*q+p*eu q := by
  rw [eu,eu,eu,derivative_mul];ring
lemma eu_pow (n : ℕ) : eu (X^n : K[X][Y]) = (n:K[X][Y])*X^n := by
  cases n with
  | zero => simp [eu]
  | succ n =>
    rw [eu,derivative_X_pow,map_natCast,Nat.add_sub_cancel,pow_succ];ring
lemma dx_pow (n : ℕ) : dx (X^n : K[X][Y]) = 0 := by
  rw [dx,map_pow,swap_Y,← map_pow,derivative_C,map_zero]
lemma sc_chain (w d : ℕ) (p : K[X][Y]) :
    dx (sc w d p) = X^d*sc w d (derivative p) ∧
    eu (sc w d p) = (w:K[X][Y])*X^w*sc w d (dx p)+(d:K[X][Y])*(C X*X^d)*sc w d (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [sc_C,derivative_C,map_zero,dx_c,sc_C,dx,swap_map_C,derivative_C,map_zero,
      mul_zero, mul_zero,add_zero,eu,derivative_map,derivative_comp,Polynomial.map_mul]
    have e : (X : K[X][Y])*((derivative (X^w : K[X])).map C) = (w:K[X][Y])*X^w := by
      rw [← derivative_map,Polynomial.map_pow,Polynomial.map_X];exact eu_pow w
    rw [← mul_assoc,e]
    exact ⟨rfl,rfl⟩
  | add a b h k =>
    have ea : ∀ a b : K[X][Y], eu (a+b) = eu a+eu b :=
      fun a b => by rw [eu,eu,eu,map_add,mul_add]
    rw [map_add,dx_add,ea,map_add,dx_add,map_add,map_add,h.1,h.2,k.1,k.2]
    constructor <;> ring
  | monomial n a h =>
    rw [pow_succ,← mul_assoc,map_mul,sc_X,dx_mul,eu_mul,dx_mul (C X),dx_c,
      derivative_X,map_one,dx_pow,eu_mul (C X),eu_pow,show eu (C X : K[X][Y]) = 0 by simp [eu],
      h.1,h.2,dx_mul _ X,dx_x,derivative_mul (g:=X),derivative_X]
    simp only [map_mul,map_add,map_zero,map_one,sc_X]
    constructor <;> ring
end
end Keller.Weight

/- # Weighted leading forms of a Keller pair -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable {p q : K[X][Y]}

lemma sc_det (h : jac p q = 1) (w d : ℕ) :
    eu (sc w d p) * dx (sc w d q) - dx (sc w d p) * eu (sc w d q) = (w:K[X][Y])*X^(w+d) := by
  rw [(sc_chain w d p).1,(sc_chain w d p).2,(sc_chain w d q).1,(sc_chain w d q).2,pow_add]
  have e := congrArg (sc w d) h
  rw [jac,map_sub,map_mul,map_mul,map_one] at e
  linear_combination (w:K[X][Y])*X^w*X^d*e

lemma dx_le (p : K[X][Y]) : (dx p).natDegree ≤ p.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun r h => ?_
  rw [dx_coeff,coeff_eq_zero_of_natDegree_lt h,map_zero]

lemma eu_le (p : K[X][Y]) : (eu p).natDegree ≤ p.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun r h => ?_
  rw [eu_coeff,coeff_eq_zero_of_natDegree_lt h,mul_zero]

lemma top (h : jac p q = 1)
    (hdeg : w+d < (sc w d p).natDegree+(sc w d q).natDegree) :
    ((sc w d p).natDegree:K[X])*(sc w d p).leadingCoeff*derivative (sc w d q).leadingCoeff =
    derivative (sc w d p).leadingCoeff*((sc w d q).natDegree*(sc w d q).leadingCoeff) := by
  have e := congrArg (fun r : K[X][Y] => r.coeff ((sc w d p).natDegree+(sc w d q).natDegree))
    (sc_det h w d)
  simp only [coeff_sub,coeff_mul_add_eq_of_natDegree_le (eu_le _) (dx_le _),
    coeff_mul_add_eq_of_natDegree_le (dx_le _) (eu_le _),eu_coeff,dx_coeff,coeff_natCast_mul,
    coeff_X_pow,if_neg (ne_of_gt hdeg),mul_zero,sub_eq_zero] at e
  exact e
end
end Keller.Weight

/- # Weighted leading forms of a Keller pair -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable {p q : K[X][Y]} {r : ℕ}

lemma slice (hw : 0 < w) (d : ℕ) (hr : p.coeff r ≠ 0) :
    let a := (swap (sc w d p)).coeff r
    a ≠ 0 ∧ a.natDegree = w*(p.coeff r).natDegree+d*r := by
  dsimp only
  have h : (p.coeff r).comp (X^w) ≠ 0 := by
    rw [Ne,comp_eq_zero_iff]
    rintro (z|⟨_,z⟩)
    · exact hr z
    have e := congrArg natDegree z
    rw [natDegree_X_pow,natDegree_C] at e
    omega
  rw [sc_coeff]
  have hx : (X^ (d*r) : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  refine ⟨mul_ne_zero h hx,?_⟩
  rw [natDegree_mul h hx,natDegree_comp,natDegree_X_pow,natDegree_X_pow,mul_comm w]

lemma slice_le (hw : 0 < w) (d : ℕ) (hr : p.coeff r ≠ 0) :
    w*(p.coeff r).natDegree+d*r ≤ (sc w d p).natDegree := by
  obtain ⟨hn,e⟩ := slice hw d hr
  rw [← e]
  apply le_natDegree_of_ne_zero
  intro h
  have H := leadingCoeff_ne_zero.mpr hn
  rw [leadingCoeff,transpose,h,coeff_zero] at H
  contradiction

lemma slice_top (hw : 0 < w) (hr : p.coeff r ≠ 0)
    (e : w*(p.coeff r).natDegree+d*r = (sc w d p).natDegree) :
    (sc w d p).leadingCoeff.coeff r ≠ 0 := by
  obtain ⟨hn,hd⟩ := slice hw d hr
  rw [leadingCoeff,← transpose,← e,← hd]
  exact leadingCoeff_ne_zero.mpr hn

lemma top_le (w d : ℕ) (p : K[X][Y]) :
    (sc w d p).leadingCoeff.natDegree ≤ p.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun r h => ?_
  rw [leadingCoeff,← transpose,sc_coeff,coeff_eq_zero_of_natDegree_lt h,zero_comp,
    zero_mul,coeff_zero]

lemma bound (hw : 0 < w) (hb : ∀ r, p.coeff r ≠ 0 → w*(p.coeff r).natDegree+d*r ≤ n) :
    (sc w d p).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  ext r
  rw [← transpose]
  by_cases z : p.coeff r = 0
  · rw [sc_coeff,z,zero_comp,zero_mul,coeff_zero,coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt (((slice hw d z).2.le.trans (hb r z)).trans_lt hi)
end
end Keller.Weight

/- # Weighted leading forms of a Keller pair -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable {p q : K[X][Y]}

lemma nonzero (h : jac p q = 1) : p ≠ 0 ∧ q ≠ 0 := by
  constructor <;> intro e <;> simp [jac,e,dx] at h

lemma choose [CharZero K] (h : jac p q = 1) (hn : 2 ≤ p.natDegree)
    (hc : p.leadingCoeff.natDegree = 0) :
    ∃ w d : ℕ, 0 < w ∧ 0 < d ∧ w ≤ d*p.natDegree ∧
      (sc w d p).natDegree = d*p.natDegree ∧
      (sc w d p).leadingCoeff.natDegree = p.natDegree ∧
      ∃ r < p.natDegree, (sc w d p).leadingCoeff.coeff r ≠ 0 := by
  have ex : ∃ r < p.natDegree, 0 < (p.coeff r).natDegree := by
    by_contra! H
    have hz : dx p = 0 := by
      apply Polynomial.ext;intro r
      rw [dx_coeff,coeff_zero,derivative_eq_zero]
      rcases lt_trichotomy r p.natDegree with lt|eq|gt
      · exact Nat.eq_zero_of_le_zero (H _ lt)
      · subst r;exact hc
      · rw [coeff_eq_zero_of_natDegree_lt gt,natDegree_zero]
    rw [jac,hz,zero_mul,zero_sub] at h
    have u : IsUnit (-derivative p) := IsUnit.of_mul_eq_one (dx q) (by linear_combination h)
    obtain ⟨a,_,ha⟩ := Polynomial.isUnit_iff.mp u
    have he := congrArg natDegree ha
    rw [natDegree_C,natDegree_neg,natDegree_derivative] at he
    omega
  let w := p.natDegree.factorial
  have hw : 0 < w := Nat.factorial_pos _
  let slope := fun r : ℕ => w / (p.natDegree-r) * (p.coeff r).natDegree
  have eq (r : ℕ) (hr : r < p.natDegree) :
      slope r*(p.natDegree-r) = w*(p.coeff r).natDegree := by
    unfold slope
    rw [mul_right_comm,Nat.div_mul_cancel (Nat.dvd_factorial (by omega) (by omega))]
  obtain ⟨s,hs,gs⟩ := ex
  obtain ⟨l,hl,H⟩ := Finset.exists_max_image (Finset.range p.natDegree) slope
    ⟨s,Finset.mem_range.mpr hs⟩
  rw [Finset.mem_range] at hl
  let d := slope l
  have hwd : w ≤ d*p.natDegree := calc
    w ≤ w*(p.coeff s).natDegree := Nat.le_mul_of_pos_right _ gs
    _ = _ := (eq s hs).symm
    _ ≤ d*p.natDegree := Nat.mul_le_mul (H s (Finset.mem_range.mpr hs)) (Nat.sub_le _ _)
  have hd : 0 < d := Nat.pos_of_mul_pos_right (hw.trans_le hwd)
  have nl : p.coeff l ≠ 0 := by
    intro z
    have he : d = 0 := by simp [d,slope,z]
    omega
  have ht : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr (nonzero h).1
  have et : w*(p.coeff p.natDegree).natDegree+d*p.natDegree = d*p.natDegree := by
    change w*p.leadingCoeff.natDegree+_ = _
    rw [hc,mul_zero,zero_add]
  have e : (sc w d p).natDegree = d*p.natDegree := by
    apply le_antisymm _ (et.symm.le.trans (slice_le hw d ht))
    apply bound hw
    intro r nr
    rcases (le_natDegree_of_ne_zero nr).eq_or_lt with hr|hr
    · subst r;exact et.le
    rw [← eq r hr]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (H r (Finset.mem_range.mpr hr))) _).trans
      (by change d*_+_ ≤ _;rw [← mul_add,Nat.sub_add_cancel hr.le])
  refine ⟨w,d,hw,hd,hwd,e,le_antisymm (top_le _ _ _)
    (le_natDegree_of_ne_zero (slice_top hw ht (et.trans e.symm))),l,hl,slice_top hw nl ?_⟩
  rw [e,← eq l hl]
  change d*_+_ = _
  rw [← mul_add,Nat.sub_add_cancel hl.le]
end
end Keller.Weight

/- # Weighted leading forms of a Keller pair -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {p q : K[X][Y]} {u v : K[X]} {a b : ℕ}

lemma compare_top (hu : u ≠ 0) (hv : v ≠ 0)
    (e : (a:K[X])*u*derivative v = derivative u*((b:K[X])*v)) :
    a*v.natDegree = b*u.natDegree := by
  have l := congrArg leadingCoeff e
  rw [← map_natCast C a,← map_natCast C b,leadingCoeff_mul,leadingCoeff_mul,
    leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,
    leadingCoeff_derivative,leadingCoeff_derivative] at l
  have h : (a:K)*v.natDegree = (b:K)*u.natDegree := by
    apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hu) (leadingCoeff_ne_zero.mpr hv))
    linear_combination l
  exact_mod_cast h

lemma dependence (hu : u ≠ 0) (hv : v ≠ 0) (hn : 0 < n) (hm : 0 < m)
    (e : (n:K[X])*u*derivative v = derivative u*((m:K[X])*v)) :
    ∃ c : K, c ≠ 0 ∧ v^n = C c*u^m := by
  have z : wronskian (u^m) (v^n) = 0 := by
    rw [wronskian,derivative_pow,derivative_pow]
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [Nat.add_sub_cancel,Nat.add_sub_cancel,pow_succ,pow_succ,map_natCast,map_natCast]
        linear_combination u^m*v^n*e
  obtain ⟨c,hc⟩ := wr_const (pow_ne_zero m hu) z
  refine ⟨c,?_,hc⟩
  intro h
  rw [h,map_zero,zero_mul] at hc
  exact pow_ne_zero _ hv hc
end
end Keller.Weight

/- # Weighted leading forms of a Keller pair -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable {u v : K[X]}

lemma prime_power (hu : u ≠ 0) (hv : v ≠ 0) (hn : n.Prime)
    (hd : u.natDegree = n) {c : K} (hc : c ≠ 0)
    (e : v^n = C c*u^m) (hm : ¬n ∣ m) :
    ∃ a b : K, a ≠ 0 ∧ u = C a*(X + C b)^n := by
  have un := not_isUnit_of_natDegree_pos u (hd.symm ▸ hn.pos)
  obtain ⟨z,hz,zd⟩ := WfDvdMonoid.exists_irreducible_factor un hu
  have fh := FiniteMultiplicity.of_not_isUnit hz.not_isUnit hu
  have fg := FiniteMultiplicity.of_not_isUnit hz.not_isUnit hv
  have fk : FiniteMultiplicity z (C c*u^m) := by
    rw [← e]
    exact fg.pow hz.prime
  have me := congrArg (multiplicity z) e
  rw [multiplicity_mul hz.prime fk,
    multiplicity_of_isUnit_right hz.not_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)),
    zero_add,FiniteMultiplicity.multiplicity_pow hz.prime fg,
    FiniteMultiplicity.multiplicity_pow hz.prime fh] at me
  have div : n ∣ multiplicity z u := (hn.dvd_mul.mp ⟨_,me.symm⟩).resolve_left hm
  have le := Nat.le_of_dvd (multiplicity_pos_of_dvd zd) div
  have dn := (pow_dvd_pow z le).trans (pow_multiplicity_dvd z u)
  obtain ⟨r,er⟩ := dn
  have nr : r ≠ 0 := right_ne_zero_of_mul (er ▸ hu : z ^ n*r ≠ 0)
  have hr := congrArg natDegree er
  rw [natDegree_mul (pow_ne_zero _ hz.ne_zero) nr,natDegree_pow,hd] at hr
  have dz := hz.natDegree_pos
  have l : z.natDegree = 1 := by
    by_contra g
    have H := Nat.mul_le_mul_left n (by omega : 2 ≤ z.natDegree)
    have := hn.pos
    omega
  rw [l,mul_one] at hr
  have rz : r.natDegree = 0 := by omega
  have hl := leadingCoeff_ne_zero.mpr hz.ne_zero
  have el : z = C z.leadingCoeff * (X + C (z.coeff 0 / z.leadingCoeff)) := by
    rw [mul_add,← C_mul,mul_div_cancel₀ _ hl]
    exact eq_X_add_C_of_degree_eq_one (by rw [degree_eq_natDegree hz.ne_zero,l];rfl)
  refine ⟨z.leadingCoeff^n*r.coeff 0,z.coeff 0 / z.leadingCoeff,mul_ne_zero (pow_ne_zero _ hl) ?_,?_⟩
  · intro g
    apply nr
    rw [eq_C_of_natDegree_eq_zero rz,g,map_zero]
  rw [er]
  nth_rw 1 [el]
  nth_rw 1 [eq_C_of_natDegree_eq_zero rz]
  rw [mul_pow,map_mul,map_pow]
  ring
end
end Keller.Weight

/- # Weighted leading forms of a Keller pair -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {u v : K[X]}

lemma divides (hu : u ≠ 0) (hv : v ≠ 0) (hn : n.Prime) (hm : 0 < m)
    (hd : u.natDegree = n) (hz : u.coeff (n-1) = 0)
    (low : ∃ r < n, u.coeff r ≠ 0)
    (e : (n:K[X])*u*derivative v = derivative u*((m:K[X])*v)) : n ∣ m := by
  by_contra h
  obtain ⟨c,hc,he⟩ := dependence hu hv hn.pos hm e
  obtain ⟨a,b,na,ea⟩ := prime_power hu hv hn hd hc he h
  have h1 := hn.pos
  rw [ea,coeff_C_mul,coeff_X_add_C_pow,Nat.choose_symm h1,Nat.choose_one_right,
    show n-(n-1) = 1 by omega,pow_one] at hz
  have z := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left na)).resolve_right
    (by exact_mod_cast hn.ne_zero)
  obtain ⟨r,hr,nr⟩ := low
  apply nr
  rw [ea,z,map_zero,add_zero,coeff_C_mul_X_pow,if_neg hr.ne]
end
end Keller.Weight

/- # Weighted leading forms of a Keller pair -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {p q : K[X][Y]}

lemma step (h : jac p q = 1) (hn : p.natDegree.Prime) (hm : 2 ≤ q.natDegree)
    (hc : p.leadingCoeff.natDegree = 0) (hz : p.coeff (p.natDegree-1) = 0) :
    p.natDegree ∣ q.natDegree ∧ q.leadingCoeff.natDegree = 0 := by
  obtain ⟨w,d,hw,hd,hwd,ea,ht,hl⟩ := choose h hn.two_le hc
  have nq : q.coeff q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr (nonzero h).2
  have hb := slice_le hw d nq
  have lb : d*q.natDegree ≤ (sc w d q).natDegree := by omega
  have lt : w+d < (sc w d p).natDegree+(sc w d q).natDegree := by
    have := Nat.mul_le_mul_left d hm
    rw [ea]
    omega
  have e := top h lt
  have np : (sc w d p).leadingCoeff ≠ 0 := by
    intro z
    rw [z,natDegree_zero] at ht
    exact hn.ne_zero ht.symm
  have nv : (sc w d q).leadingCoeff ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    intro z
    rw [z,natDegree_zero] at lb
    exact (Nat.mul_pos hd (by omega : 0 < q.natDegree)).not_ge lb
  have g := compare_top np nv e
  rw [ht,ea,mul_right_comm] at g
  have gb := Nat.mul_right_cancel hn.pos g
  have gu := Nat.mul_le_mul_left d (top_le w d q)
  rw [gb] at gu
  have eb := le_antisymm gu lb
  have hq : q.leadingCoeff.natDegree = 0 := by
    change (q.coeff q.natDegree).natDegree = 0
    by_contra g'
    have pos := Nat.mul_pos hw (Nat.pos_of_ne_zero g')
    omega
  have hz' : (sc w d p).leadingCoeff.coeff (p.natDegree-1) = 0 := by
    rw [leadingCoeff,← transpose,sc_coeff,hz,zero_comp,zero_mul,coeff_zero]
  refine ⟨divides np nv hn (by omega : 0 < q.natDegree) ht hz' hl ?_,hq⟩
  rw [ea,eb,Nat.cast_mul,Nat.cast_mul] at e
  apply mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d:K[X]) ≠ 0)
  linear_combination e
end
end Keller.Weight

/- # Weighted leading forms of a Keller pair -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable {p q : K[X][Y]}

lemma cancel (np : p ≠ 0) (nq : q ≠ 0) (hm : 2 ≤ q.natDegree)
    (cp : p.leadingCoeff.natDegree = 0) (cq : q.leadingCoeff.natDegree = 0)
    (h : p.natDegree ∣ q.natDegree) :
    ∃ (c : K) (r : ℕ), (q-C (C c)*p^r).natDegree < q.natDegree := by
  obtain ⟨a,ha⟩ := natDegree_eq_zero.mp cp
  obtain ⟨b,hb⟩ := natDegree_eq_zero.mp cq
  have na : a ≠ 0 := by
    intro e;rw [e,map_zero] at ha;exact leadingCoeff_ne_zero.mpr np ha.symm
  have nb : b ≠ 0 := by
    intro e;rw [e,map_zero] at hb;exact leadingCoeff_ne_zero.mpr nq hb.symm
  obtain ⟨r,hr⟩ := h
  let c := b/a^r
  have nc := div_ne_zero nb (pow_ne_zero r na)
  have ec : (C c : K[X]) ≠ 0 := C_ne_zero.mpr nc
  refine ⟨c,r,?_⟩
  by_cases z : q - C (C c)*p^r = 0
  · rw [z,natDegree_zero];omega
  rw [natDegree_lt_iff_degree_lt z,← degree_eq_natDegree nq]
  apply degree_sub_lt_left _ nq
  · rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow,← ha,← hb,← map_pow,← map_mul,
      div_mul_cancel₀ _ (pow_ne_zero r na)]
  rw [degree_C_mul ec,degree_eq_natDegree nq,degree_eq_natDegree (pow_ne_zero r np),
    natDegree_pow,hr,mul_comm]

lemma subtract (h : poissonBracket P Q = 1) (c : K) (r : ℕ) :
    poissonBracket P (Q - MvPolynomial.C c*P^r) = 1 := by
  rw [br] at h ⊢
  simp only [map_sub,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,MvPolynomial.pderiv_pow]
  linear_combination h
end
end Keller.Weight

/- # Weighted leading forms of a Keller pair -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {φ : Plane K →ₐ[K] Plane K}

lemma small (hp : IsPoissonEndomorphism φ) (mq : Q ∈ φ.range) (h : poissonBracket P Q = 1)
    (t : K[X]) (hm : (chart t Q).natDegree ≤ 1) : Function.Bijective φ := by
  apply derivative_test hp mq h
  left
  apply inject t
  rw [map_zero,← (chart_chain t _).2,← (chart_chain t _).2,
    derivative_eq_zero,natDegree_derivative]
  omega

lemma depressed (hp : IsPoissonEndomorphism φ) (mp : P ∈ φ.range) (mq : Q ∈ φ.range)
    (h : poissonBracket P Q = 1) (t : K[X]) (hn : (chart t P).natDegree.Prime)
    (hc : (chart t P).leadingCoeff.natDegree = 0)
    (hz : (chart t P).coeff ((chart t P).natDegree-1) = 0) : Function.Bijective φ := by
  induction Q using WellFounded.induction (measure (fun f : Plane K => (chart t f).natDegree)).wf with
  | h Q ih =>
    by_cases l : (chart t Q).natDegree ≤ 1
    · exact small hp mq h t l
    have g := chart_jac t h
    have l' : 2 ≤ (chart t Q).natDegree := by omega
    obtain ⟨e,eq⟩ := step g hn l' hc hz
    obtain ⟨c,r,H⟩ := cancel (nonzero g).1 (nonzero g).2 l' hc eq e
    apply ih (Q-MvPolynomial.C c*P^r) _ _ (subtract h c r)
    · change (chart t _).natDegree < _
      rw [map_sub,map_mul,map_pow,chart_C]
      exact H
    exact φ.range.sub_mem mq (φ.range.mul_mem (φ.range.algebraMap_mem c) (φ.range.pow_mem mp r))
end
end Keller.Weight

/- # Weighted leading forms of a Keller pair -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable {p : K[X][Y]}

lemma translate (t : K[X]) (f : Plane K) :
    chart t f = (chart 0 f).comp (X + C (-t)) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [chart_C,chart_C,C_comp]
  | add a b h k => rw [map_add,map_add,add_comp,h,k]
  | mul_X a k h =>
    rw [map_mul,map_mul,mul_comp,h]
    rcases axes k with rfl|rfl
    · rw [chart_x,chart_x,C_comp]
    rw [chart_y,chart_y,map_zero,sub_zero,X_comp,map_neg,sub_eq_add_neg]

lemma next_translate (t : K[X]) (hp : 0 < p.natDegree) :
    (p.comp (X + C t)).coeff (p.natDegree-1) =
      p.coeff (p.natDegree-1) + p.leadingCoeff * (t*p.natDegree) := by
  let n := p.natDegree
  have e : p = ∑ i ∈ Finset.range (n+1), C (p.coeff i)*X^i := as_sum_range_C_mul_X_pow p
  nth_rw 1 [e]
  rw [Finset.sum_range_succ,add_comp,coeff_add,mul_comp,C_comp,pow_comp,X_comp,
    coeff_C_mul,coeff_X_add_C_pow]
  change _ + p.leadingCoeff*(t^(p.natDegree-(p.natDegree-1))*↑(p.natDegree.choose (p.natDegree-1))) = _
  rw [Nat.choose_symm hp,Nat.choose_one_right,
    show p.natDegree-(p.natDegree-1) = 1 by omega,pow_one]
  congr 1
  rw [← taylor_apply,map_sum,finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem (p.natDegree-1)
      (Finset.mem_range.mpr (by unfold n;omega))]
  · rw [C_mul_X_pow_eq_monomial,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow,
      Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,one_mul,mul_one]
  intro i hi hi'
  rw [Finset.mem_range] at hi
  unfold n at hi
  rw [C_mul_X_pow_eq_monomial,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow,
    Nat.choose_eq_zero_of_lt (by omega : i < p.natDegree-1),Nat.cast_zero,mul_zero,mul_zero]

lemma reduce [CharZero K] (np : p ≠ 0) (hn : 0 < p.natDegree)
    (hc : p.leadingCoeff.natDegree = 0) :
    ∃ t : K[X], (p.comp (X + C (-t))).coeff (p.natDegree-1) = 0 := by
  obtain ⟨a,ha⟩ := natDegree_eq_zero.mp hc
  have na : a ≠ 0 := by
    intro h;rw [h,map_zero] at ha;exact leadingCoeff_ne_zero.mpr np ha.symm
  have e : a*(p.natDegree:K) ≠ 0 := mul_ne_zero na (by exact_mod_cast hn.ne')
  refine ⟨C (a*(p.natDegree:K))⁻¹*p.coeff (p.natDegree-1),?_⟩
  rw [next_translate _ hn,← ha]
  have g : C a*(p.natDegree:K[X])*C (a*(p.natDegree:K))⁻¹ = 1 := by
    rw [← map_natCast C,← map_mul,← map_mul,mul_inv_cancel₀ e,map_one]
  linear_combination -p.coeff (p.natDegree-1)*g
end
end Keller.Weight

/- # Weighted leading forms of a Keller pair -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {φ : Plane K →ₐ[K] Plane K}

/-- If the image contains a Jacobian pair with a component monic up to
scalar of prime degree in y, then the Poisson endomorphism is bijective. -/
theorem prime_case (hp : IsPoissonEndomorphism φ) (mp : P ∈ φ.range) (mq : Q ∈ φ.range)
    (h : poissonBracket P Q = 1) (hn : (chart 0 P).natDegree.Prime)
    (hc : (chart 0 P).leadingCoeff.natDegree = 0) : Function.Bijective φ := by
  obtain ⟨t,e⟩ := reduce (nonzero (chart_jac 0 h)).1 hn.pos hc
  have nd : (chart t P).natDegree = (chart 0 P).natDegree := by
    rw [translate,natDegree_comp,natDegree_X_add_C,mul_one]
  apply depressed hp mp mq h t (nd.symm ▸ hn) _ _
  · rw [translate,leadingCoeff_comp (by rw [natDegree_X_add_C];decide),
      leadingCoeff_X_add_C,one_pow,mul_one,hc]
  rw [nd,translate];exact e
end
end Keller.Weight

/- # Power obstructions for an arbitrary vertical degree -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {p q : K[X][Y]} {u v : K[X]}

omit [CharZero K] in
lemma vertical_top (h : jac p q = 1) (hdeg : 1 < p.natDegree + q.natDegree) :
    (p.natDegree:K[X])*p.leadingCoeff*derivative q.leadingCoeff =
      derivative p.leadingCoeff*((q.natDegree:K[X])*q.leadingCoeff) := by
  have he : dx p*eu q - eu p*dx q = X := by
    rw [jac] at h
    rw [eu,eu];linear_combination X*h
  have e := congrArg (fun r : K[X][Y] => r.coeff (p.natDegree+q.natDegree)) he
  simp only [coeff_sub,coeff_mul_add_eq_of_natDegree_le (eu_le _) (dx_le _),
    coeff_mul_add_eq_of_natDegree_le (dx_le _) (eu_le _),eu_coeff,dx_coeff,
    coeff_X,if_neg (ne_of_lt hdeg),sub_eq_zero] at e
  exact e.symm

lemma primitive_top (hu : u ≠ 0) (hv : v ≠ 0) (hn : 0 < n) (hm : 0 < m)
    (e : (n:K[X])*u*derivative v = derivative u*((m:K[X])*v)) :
    ∃ c : K, c ≠ 0 ∧ v^(n/n.gcd m) = C c*u^(m/n.gcd m) := by
  have hg := Nat.gcd_pos_of_pos_left m hn
  refine dependence hu hv (Nat.div_gcd_pos_of_pos_left m hn)
    (by rw [Nat.gcd_comm];exact Nat.div_gcd_pos_of_pos_left n hm) ?_
  have en : ((n.gcd m:ℕ):K[X])*((n/n.gcd m:ℕ):K[X]) = n := by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have em : ((n.gcd m:ℕ):K[X])*((m/n.gcd m:ℕ):K[X]) = m := by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  apply mul_left_cancel₀ (by exact_mod_cast hg.ne' : (n.gcd m:K[X]) ≠ 0)
  rw [← en,← em] at e
  linear_combination e
end
end Keller.Weight

/- # Power obstructions for an arbitrary vertical degree -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable {u v : K[X]}

lemma power_form (hu : u ≠ 0) (hn : 1 < n) (cop : n.Coprime m) {c : K}
    (hc : c ≠ 0) (e : v^n = C c*u^m) :
    ∃ (a : K) (z : K[X]), a ≠ 0 ∧ u = C a*z^n := by
  obtain ⟨r,_,hr⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop.symm hn
  let l := m*r/n
  have h : m*r = 1 + n*l := by
    rw [← hr];exact (Nat.mod_add_div _ _).symm
  have g : (v^r)^n = (u^l)^n*(C (c^r)*u) := by
    rw [← pow_mul,mul_comm r n,pow_mul,e,mul_pow,← pow_mul,h,pow_add,pow_one,← pow_mul,
      mul_comm l n,map_pow]
    ring
  obtain ⟨z,hz⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by omega : n ≠ 0)).mp
    (show (u^l)^n ∣ (v^r)^n from ⟨_,g⟩)
  rw [hz,mul_pow] at g
  have H := mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hu)) g
  have ne := pow_ne_zero r hc
  exact ⟨(c^r)⁻¹,z,inv_ne_zero ne,by rw [H,← mul_assoc,← map_mul,inv_mul_cancel₀ ne,map_one,one_mul]⟩

def PowerObstruction (n : ℕ) (u : K[X]) : Prop :=
  ∃ e : ℕ, 1 < e ∧ e ∣ n ∧ ∃ (a : K) (z : K[X]), a ≠ 0 ∧ u = C a*z^e

lemma obstruction [CharZero K] (hu : u ≠ 0) (hv : v ≠ 0) (hn : 0 < n) (hm : 0 < m)
    (e : (n:K[X])*u*derivative v = derivative u*((m:K[X])*v)) (nd : ¬n ∣ m) :
    PowerObstruction n u := by
  have hg := Nat.gcd_pos_of_pos_left m hn
  have hl : 1 < n/n.gcd m := by
    have := Nat.div_gcd_pos_of_pos_left m hn
    by_contra! h
    have l := Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
    rw [show n/n.gcd m = 1 by omega,one_mul] at l
    exact nd (Nat.gcd_eq_left_iff_dvd.mp l)
  obtain ⟨c,hc,he⟩ := primitive_top hu hv hn hm e
  exact ⟨_,hl,⟨n.gcd m,(Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩,
    power_form hu hl (Nat.coprime_div_gcd_div_gcd hg) hc he⟩
end
end Keller.Weight

/- # Power obstructions for an arbitrary vertical degree -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {p q : K[X][Y]}

lemma lower (h : jac p q = 1) (hn : 0 < p.natDegree) (hm : 2 ≤ q.natDegree)
    (hd : p.natDegree ∣ q.natDegree) :
    ∃ (c : K) (r : ℕ), (q-C (C c)*p^r).natDegree < q.natDegree := by
  obtain ⟨np,nq⟩ := nonzero h
  obtain ⟨c,hc,e⟩ := primitive_top (leadingCoeff_ne_zero.mpr np) (leadingCoeff_ne_zero.mpr nq)
    hn (by omega : 0 < q.natDegree) (vertical_top h (by omega))
  rw [Nat.gcd_eq_left_iff_dvd.mpr hd,Nat.div_self hn,pow_one] at e
  let r := q.natDegree / p.natDegree
  refine ⟨c,r,?_⟩
  by_cases z : q - C (C c)*p^r = 0
  · rw [z,natDegree_zero];omega
  rw [natDegree_lt_iff_degree_lt z,← degree_eq_natDegree nq]
  apply degree_sub_lt_left _ nq
  · rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow]
    exact e
  rw [degree_C_mul (C_ne_zero.mpr hc),degree_eq_natDegree nq,degree_eq_natDegree (pow_ne_zero r np),
    natDegree_pow,Nat.div_mul_cancel hd]

variable {φ : Plane K →ₐ[K] Plane K}

lemma reduced_mate (hp : IsPoissonEndomorphism φ) (mp : P ∈ φ.range) (mq : Q ∈ φ.range)
    (h : poissonBracket P Q = 1) (t : K[X]) (hn : 0 < (chart t P).natDegree)
    (nb : ¬Function.Bijective φ) :
    ∃ q : Plane K, q ∈ φ.range ∧ poissonBracket P q = 1 ∧ 2 ≤ (chart t q).natDegree ∧
      ¬ (chart t P).natDegree ∣ (chart t q).natDegree := by
  induction Q using WellFounded.induction (measure (fun f : Plane K => (chart t f).natDegree)).wf with
  | h Q ih =>
    by_cases l : (chart t Q).natDegree ≤ 1
    · exact (nb (small hp mq h t l)).elim
    have g := chart_jac t h
    have l' : 2 ≤ (chart t Q).natDegree := by omega
    by_cases hd : (chart t P).natDegree ∣ (chart t Q).natDegree
    · obtain ⟨c,r,H⟩ := lower g hn l' hd
      apply ih (Q-MvPolynomial.C c*P^r) _ _ (subtract h c r)
      · change (chart t _).natDegree < _
        rw [map_sub,map_mul,map_pow,chart_C]
        exact H
      exact φ.range.sub_mem mq (φ.range.mul_mem (φ.range.algebraMap_mem c) (φ.range.pow_mem mp r))
    exact ⟨Q,mq,h,l',hd⟩

lemma terminal (hp : IsPoissonEndomorphism φ) (mp : P ∈ φ.range) (mq : Q ∈ φ.range)
    (h : poissonBracket P Q = 1) (t : K[X]) (hn : 0 < (chart t P).natDegree)
    (nb : ¬Function.Bijective φ) :
    ∃ q : K[X][Y], jac (chart t P) q = 1 ∧ 2 ≤ q.natDegree ∧
      ¬ (chart t P).natDegree ∣ q.natDegree := by
  obtain ⟨q,_,g,l,hd⟩ := reduced_mate hp mp mq h t hn nb
  exact ⟨_,chart_jac t g,l,hd⟩
end
end Keller.Weight

/- # Power obstructions for an arbitrary vertical degree -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {φ : Plane K →ₐ[K] Plane K}

theorem leading_obstruction (hp : IsPoissonEndomorphism φ) (mp : P ∈ φ.range) (mq : Q ∈ φ.range)
    (h : poissonBracket P Q = 1) (hn : 0 < (chart 0 P).natDegree)
    (nb : ¬Function.Bijective φ) :
    PowerObstruction (chart 0 P).natDegree (chart 0 P).leadingCoeff := by
  obtain ⟨q,g,hm,nd⟩ := terminal hp mp mq h 0 hn nb
  obtain ⟨np,nq⟩ := nonzero g
  exact obstruction (leadingCoeff_ne_zero.mpr np) (leadingCoeff_ne_zero.mpr nq)
    hn (by omega : 0 < q.natDegree) (vertical_top g (by omega)) nd

theorem coprime_degrees (hp : IsPoissonEndomorphism φ) (mp : P ∈ φ.range) (mq : Q ∈ φ.range)
    (h : poissonBracket P Q = 1)
    (hc : (chart 0 P).natDegree.Coprime (chart 0 P).leadingCoeff.natDegree) :
    Function.Bijective φ := by
  by_cases l : (chart 0 P).natDegree ≤ 1
  · apply small hp mp (P:=-Q) _ 0 l
    rw [br] at h ⊢
    rw [map_neg,map_neg];linear_combination h
  by_contra nb
  obtain ⟨e,he,hd,a,z,na,eq⟩ := leading_obstruction hp mp mq h (by omega) nb
  rw [eq,natDegree_C_mul na,natDegree_pow] at hc
  have := Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_mul_right e z.natDegree))
  omega

omit [CharZero K] in
lemma mul_obstruction {u : K[X]} (h : PowerObstruction n u) {z : K[X]} (hz : Irreducible z)
    (nu : u ≠ 0) : ¬ n.Coprime (multiplicity z u) := by
  obtain ⟨e,he,hd,a,r,na,eq⟩ := h
  have g := FiniteMultiplicity.of_not_isUnit hz.not_isUnit nu
  rw [eq] at g
  rw [eq,multiplicity_mul hz.prime g,
    multiplicity_of_isUnit_right hz.not_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr na)),zero_add]
  have nr : r ≠ 0 := by
    intro er
    rw [eq,er,zero_pow (by omega : e ≠ 0),mul_zero] at nu
    contradiction
  rw [FiniteMultiplicity.multiplicity_pow hz.prime
    (FiniteMultiplicity.of_not_isUnit hz.not_isUnit nr)]
  intro hc
  have d := Nat.dvd_gcd hd (dvd_mul_right e (multiplicity z r))
  rw [hc.gcd_eq_one,Nat.dvd_one] at d
  omega
end
end Keller.Weight

/- # Power obstructions for an arbitrary vertical degree -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {p q : K[X][Y]}

lemma top_ratio (h : jac p q = 1) (hn : 0 < p.natDegree) (hm : 2 ≤ q.natDegree)
    (hw : 0 < w) (hd : 0 < d)
    (hl : w ≤ (sc w d p).natDegree)
    (hs : (sc w d p).natDegree = w*p.leadingCoeff.natDegree + d*p.natDegree) :
    (sc w d p).leadingCoeff ≠ 0 ∧ (sc w d q).leadingCoeff ≠ 0 ∧
    (p.natDegree:K[X])*(sc w d p).leadingCoeff*derivative (sc w d q).leadingCoeff =
      derivative (sc w d p).leadingCoeff*((q.natDegree:K[X])*(sc w d q).leadingCoeff) := by
  obtain ⟨np,nq⟩ := nonzero h
  have ht := leadingCoeff_ne_zero.mpr np
  have hu := leadingCoeff_ne_zero.mpr nq
  have g := compare_top ht hu (vertical_top h (by omega))
  have sp := slice_top hw (show p.coeff p.natDegree ≠ 0 from ht) hs.symm
  have dp := le_antisymm (top_le w d p) (le_natDegree_of_ne_zero sp)
  have bp : (sc w d p).leadingCoeff ≠ 0 := by intro z;rw [z,coeff_zero] at sp;contradiction
  have bq : w*q.leadingCoeff.natDegree + d*q.natDegree ≤ (sc w d q).natDegree :=
    slice_le hw d (show q.coeff q.natDegree ≠ 0 from hu)
  have lt : w+d < (sc w d p).natDegree + (sc w d q).natDegree := by
    have := Nat.mul_le_mul_left d hm
    omega
  have bq' : (sc w d q).leadingCoeff ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    intro z
    rw [z,natDegree_zero] at bq
    have := Nat.mul_le_mul_left d hm
    omega
  have e := top h lt
  have r := compare_top bp bq' e
  rw [dp] at r
  have ratio : (sc w d q).natDegree*p.natDegree = (sc w d p).natDegree*q.natDegree := by
    apply le_antisymm
    · rw [← r];exact Nat.mul_le_mul_left _ (top_le _ _ _)
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ bq)
    rw [hs]
    nlinarith [congrArg (fun r => w*r) g]
  refine ⟨bp,bq',?_⟩
  have ca : (sc w d p).natDegree ≠ 0 := by omega
  apply mul_left_cancel₀ (by exact_mod_cast ca : ((sc w d p).natDegree:K[X]) ≠ 0)
  have eq := congrArg (Nat.cast : ℕ → K[X]) ratio
  rw [Nat.cast_mul,Nat.cast_mul] at eq
  linear_combination (p.natDegree:K[X])*e +
    derivative (sc w d p).leadingCoeff*(sc w d q).leadingCoeff*eq
end
end Keller.Weight

/- # Power obstructions for an arbitrary vertical degree -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable {p q : K[X][Y]} {l k r : ℕ}

abbrev W (p : K[X][Y]) (w d : ℕ) := (sc w d p).natDegree
abbrev R (p : K[X][Y]) (w d : ℕ) := (sc w d p).leadingCoeff.natDegree
abbrev val (p : K[X][Y]) (w d r : ℕ) := w*(p.coeff r).natDegree + d*r

lemma active (hw : 0 < w) (hd : 0 < d) (hp : p ≠ 0) (hn : 0 < p.natDegree) :
    p.coeff (R p w d) ≠ 0 ∧ val p w d (R p w d) = W p w d := by
  have b := slice_le hw d (show p.coeff p.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hp)
  have nz : (sc w d p).leadingCoeff ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    intro z
    rw [z,natDegree_zero] at b
    have := Nat.mul_pos hd hn
    omega
  have e : (sc w d p).leadingCoeff.coeff (R p w d) ≠ 0 := leadingCoeff_ne_zero.mpr nz
  rw [leadingCoeff,← transpose] at e
  have ne : p.coeff (R p w d) ≠ 0 := by
    intro z
    rw [sc_coeff,z,zero_comp,zero_mul,coeff_zero] at e
    contradiction
  refine ⟨ne,le_antisymm (slice_le hw d ne) ?_⟩
  exact (le_natDegree_of_ne_zero e).trans (slice hw d ne).2.le

def Hit (p : K[X][Y]) (w d l k : ℕ) : Prop :=
  ∃ i, p.coeff i ≠ 0 ∧ R p w d < i ∧
    l*W p w d+k*R p w d ≤ l*val p w d i+k*i

lemma no_hit_zero (hw : 0 < w) (hl : 0 < l) : ¬Hit p w d l 0 := by
  rintro ⟨i,hi,hr,h⟩
  rw [zero_mul,zero_mul,add_zero,add_zero] at h
  have e := le_antisymm (slice_le hw d hi) (Nat.le_of_mul_le_mul_left h hl)
  exact hr.not_ge (le_natDegree_of_ne_zero (slice_top hw hi e))

lemma hit_exists (hp : p ≠ 0) (hg : R p w d < p.natDegree) (l : ℕ) :
    ∃ k, Hit p w d l k := by
  let k := l*W p w d
  refine ⟨k,p.natDegree,leadingCoeff_ne_zero.mpr hp,hg,?_⟩
  have h := Nat.mul_le_mul_left k hg
  rw [Nat.mul_succ] at h
  change k+k*_ ≤ _+k*_
  omega

lemma hit_bound (hw : 0 < w) (hk : 0 < k)
    (hf : ∀ j, 0 < j → j ≤ p.natDegree → j ∣ l)
    (h : ¬ Hit p w d l (k-1)) {i : ℕ} (hi : p.coeff i ≠ 0) :
    l*val p w d i + k*i ≤ l*W p w d + k*R p w d := by
  have hb : val p w d i ≤ W p w d := slice_le hw d hi
  rcases le_or_gt i (R p w d) with g|g
  · exact Nat.add_le_add (Nat.mul_le_mul_left l hb) (Nat.mul_le_mul_left k g)
  have hn := lt_of_not_ge (fun he => h ⟨i,hi,g,he⟩)
  have hi' := le_natDegree_of_ne_zero hi
  obtain ⟨x,hx⟩ := hf (i-R p w d) (by omega) (by omega)
  have hA := Nat.mul_le_mul_left (k-1) g.le
  have hB := Nat.mul_le_mul_left k g.le
  have hC := Nat.mul_le_mul_left l hb
  have hu : (k-1)*(i-R p w d) < (x*(W p w d-val p w d i))*(i-R p w d) := by
    rw [Nat.mul_sub, mul_right_comm x, mul_comm x,← hx,Nat.mul_sub]
    omega
  have hle := Nat.le_of_lt_succ (by
    have := Nat.lt_of_mul_lt_mul_right hu
    omega : k < x*(W p w d-val p w d i)+1)
  have he := Nat.mul_le_mul_right (i-R p w d) hle
  rw [Nat.mul_sub,mul_right_comm x,mul_comm x,← hx,Nat.mul_sub] at he
  omega
end
end Keller.Weight

/- # Power obstructions for an arbitrary vertical degree -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable {p q : K[X][Y]} {l k : ℕ}

lemma advance (hw : 0 < w) (hd : 0 < d) (hp : p ≠ 0) (hn : 0 < p.natDegree)
    (hl : 0 < l) (hk : 0 < k)
    (hf : ∀ j, 0 < j → j ≤ p.natDegree → j ∣ l)
    (h : ¬Hit p w d l (k-1)) :
    W p (l*w) (l*d+k) = l*W p w d+k*R p w d ∧
    R p w d ≤ R p (l*w) (l*d+k) ∧
    (Hit p w d l k → R p w d < R p (l*w) (l*d+k)) := by
  have hw' := Nat.mul_pos hl hw
  have hv (i : ℕ) :
      val p (l*w) (l*d+k) i = l*val p w d i+k*i := by unfold val;ring
  obtain ⟨ne,e⟩ := active hw hd hp hn
  have he : val p (l*w) (l*d+k) (R p w d) = l*W p w d+k*R p w d := by rw [hv,e]
  have eq : W p (l*w) (l*d+k) = l*W p w d+k*R p w d := by
    apply le_antisymm _ (he.symm.le.trans (slice_le hw' _ ne))
    apply bound hw'
    intro i hi
    exact (hv i).le.trans (hit_bound hw hk hf h hi)
  refine ⟨eq,le_natDegree_of_ne_zero (slice_top hw' ne (he.trans eq.symm)),?_⟩
  rintro ⟨i,hi,hr,hit⟩
  have ha := le_antisymm (hit_bound hw hk hf h hi) hit
  exact hr.trans_le (le_natDegree_of_ne_zero (slice_top hw' hi
    ((hv i).trans (ha.trans eq.symm))))
end
end Keller.Weight

/- # Power obstructions for an arbitrary vertical degree -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {p q : K[X][Y]}

lemma horizontal_bound (hw : 0 < w) (h : W p w d < w) : dx p = 0 := by
  apply Polynomial.ext
  intro i
  rw [dx_coeff,coeff_zero,derivative_eq_zero]
  by_contra z
  have ne : p.coeff i ≠ 0 := by intro r; rw [r,natDegree_zero] at z;contradiction
  have e : val p w d i ≤ W p w d := slice_le hw d ne
  have g := Nat.le_mul_of_pos_right w (Nat.pos_of_ne_zero z)
  unfold val at e
  omega

lemma both_top (h : jac p q = 1) (hn : 2 ≤ p.natDegree) (hm : 2 ≤ q.natDegree)
    (hw : 0 < w) (hd : 0 < d) :
    w+d < W p w d+W q w d ∧
    (sc w d p).leadingCoeff ≠ 0 ∧ (sc w d q).leadingCoeff ≠ 0 := by
  obtain ⟨np,nq⟩ := nonzero h
  have bound' (f : K[X][Y]) (nf : f ≠ 0) (hf : 2 ≤ f.natDegree) :
      d < W f w d ∧ (sc w d f).leadingCoeff ≠ 0 := by
    have e := slice_le hw d (show f.coeff f.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr nf)
    have g := Nat.mul_le_mul_left d hf
    constructor
    · unfold W;omega
    apply leadingCoeff_ne_zero.mpr
    intro z;rw [z,natDegree_zero] at e;omega
  obtain ⟨dp,bp⟩ := bound' p np hn
  obtain ⟨dq,bq⟩ := bound' q nq hm
  refine ⟨?_,bp,bq⟩
  by_contra! g
  rw [jac,horizontal_bound hw (by omega : W p w d < w),
    horizontal_bound hw (by omega : W q w d < w),zero_mul,mul_zero,sub_zero] at h
  exact zero_ne_one h

lemma ratio_local (h : jac p q = 1) (hn : 2 ≤ p.natDegree) (hm : 2 ≤ q.natDegree)
    (hw : 0 < w) (hd : 0 < d) :
    W p w d*R q w d = W q w d*R p w d := by
  obtain ⟨lt,bp,bq⟩ := both_top h hn hm hw hd
  exact compare_top bp bq (top h lt)
end
end Keller.Weight

/- # Power obstructions for an arbitrary vertical degree -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {p q : K[X][Y]}

lemma crossing (h : jac p q = 1) (hn : 2 ≤ p.natDegree) (hm : 2 ≤ q.natDegree)
    (hw : 0 < w) (hd : 0 < d)
    (hg : R p w d < p.natDegree ∨ R q w d < q.natDegree) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ R p w d+R q w d < R p u v+R q u v ∧
      W p w d * W q u v = W q w d * W p u v := by
  classical
  let l := (p.natDegree+q.natDegree).factorial
  have hl : 0 < l := Nat.factorial_pos _
  obtain ⟨np,nq⟩ := nonzero h
  have ex : ∃ k : ℕ, Hit p w d l k ∨ Hit q w d l k := by
    rcases hg with g|g
    · obtain ⟨k,hk⟩ := hit_exists np g l;exact ⟨k,.inl hk⟩
    obtain ⟨k,hk⟩ := hit_exists nq g l;exact ⟨k,.inr hk⟩
  let k := Nat.find ex
  have e : Hit p w d l k ∨ Hit q w d l k := Nat.find_spec ex
  have hk : 0 < k := by
    by_contra! z
    rw [show k = 0 by omega] at e
    exact e.elim (no_hit_zero hw hl) (no_hit_zero hw hl)
  have hk' : k-1 < Nat.find ex := by change k-1 < k;omega
  obtain ⟨gp,gq⟩ := not_or.mp (Nat.find_min ex hk')
  obtain ⟨ep,lp,sp⟩ := advance hw hd np (by omega) hl hk
    (fun i hi hi' => Nat.dvd_factorial hi (by omega)) gp
  obtain ⟨eq,lq,sq⟩ := advance hw hd nq (by omega) hl hk
    (fun i hi hi' => Nat.dvd_factorial hi (by omega)) gq
  refine ⟨l*w,l*d+k,Nat.mul_pos hl hw,by omega,?_,?_⟩
  · rcases e with g|g
    · exact Nat.add_lt_add_of_lt_of_le (sp g) lq
    exact Nat.add_lt_add_of_le_of_lt lp (sq g)
  rw [ep,eq]
  have r := ratio_local h hn hm hw hd
  nlinarith [congrArg (fun a => k*a) r]
end
end Keller.Weight

/- # Power obstructions for an arbitrary vertical degree -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {p q : K[X][Y]}

lemma ratio (h : jac p q = 1) (hn : 2 ≤ p.natDegree) (hm : 2 ≤ q.natDegree)
    (hw : 0 < w) (hd : 0 < d) :
    W p w d*q.natDegree = W q w d*p.natDegree := by
  suffices ∀ k : ℕ, p.natDegree+q.natDegree ≤ R p w d+R q w d+k →
      W p w d*q.natDegree = W q w d*p.natDegree from
    this (p.natDegree+q.natDegree) (by omega)
  intro k
  induction k generalizing w d with
  | zero =>
    intro g
    have lp : R p w d ≤ p.natDegree := top_le _ _ _
    have lq : R q w d ≤ q.natDegree := top_le _ _ _
    have eq := ratio_local h hn hm hw hd
    rwa [show R p w d = p.natDegree by omega,show R q w d = q.natDegree by omega] at eq
  | succ k ih =>
    intro g
    by_cases gg : p.natDegree+q.natDegree ≤ R p w d+R q w d+k
    · exact ih hw hd gg
    obtain ⟨u,v,hu,hv,r,e⟩ := crossing h hn hm hw hd (by omega)
    have eq := ih hu hv (by omega)
    have pos : 0 < W p u v := by
      have l := slice_le hu v (show p.coeff p.natDegree ≠ 0 from
        leadingCoeff_ne_zero.mpr (nonzero h).1)
      have := Nat.mul_pos hv (by omega : 0 < p.natDegree)
      unfold W;omega
    apply Nat.mul_left_cancel pos
    nlinarith [congrArg (fun a => W p w d*a) eq,congrArg (fun a => a*p.natDegree) e]

lemma weighted_eq (h : jac p q = 1) (hn : 2 ≤ p.natDegree) (hm : 2 ≤ q.natDegree)
    (hw : 0 < w) (hd : 0 < d) :
    (p.natDegree:K[X])*(sc w d p).leadingCoeff*derivative (sc w d q).leadingCoeff =
      derivative (sc w d p).leadingCoeff*((q.natDegree:K[X])*(sc w d q).leadingCoeff) := by
  obtain ⟨lt,_,_⟩ := both_top h hn hm hw hd
  have e := top h lt
  have ca : (sc w d p).natDegree ≠ 0 := by
    have l := slice_le hw d (show p.coeff p.natDegree ≠ 0 from
      leadingCoeff_ne_zero.mpr (nonzero h).1)
    have := Nat.mul_pos hd (by omega : 0 < p.natDegree)
    omega
  apply mul_left_cancel₀ (by exact_mod_cast ca : ((sc w d p).natDegree:K[X]) ≠ 0)
  have eq := congrArg (Nat.cast : ℕ → K[X]) (ratio h hn hm hw hd).symm
  unfold W at eq
  rw [Nat.cast_mul,Nat.cast_mul] at eq
  linear_combination (p.natDegree:K[X])*e +
    derivative (sc w d p).leadingCoeff*(sc w d q).leadingCoeff*eq
end
end Keller.Weight

/- # Power obstructions for an arbitrary vertical degree -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {p q : K[X][Y]} {u v : K[X]}

def IsPower (e : ℕ) (u : K[X]) : Prop :=
  ∃ (a : K) (z : K[X]), a ≠ 0 ∧ u = C a*z^e

omit [CharZero K] in
lemma IsPower.degree {e : ℕ} (h : IsPower e u) : e ∣ u.natDegree := by
  obtain ⟨a,z,na,g⟩ := h
  rw [g,natDegree_C_mul na,natDegree_pow]
  exact dvd_mul_right _ _

lemma force (hu : u ≠ 0) (hv : v ≠ 0) (hn : 0 < n) (hm : 0 < m)
    (e : (n:K[X])*u*derivative v = derivative u*((m:K[X])*v))
    (hl : 1 < n/n.gcd m) : IsPower (n/n.gcd m) u := by
  obtain ⟨c,hc,he⟩ := primitive_top hu hv hn hm e
  exact power_form hu hl (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left m hn)) hc he

omit [CharZero K] in
lemma reduced_divides {a b : ℕ} (hn : 0 < n) (h : a*m = b*n) : n/n.gcd m ∣ a := by
  have hg := Nat.gcd_pos_of_pos_left m hn
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  refine ⟨b, Nat.mul_right_cancel hg ?_⟩
  rw [mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),h,mul_right_comm _ b,
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),mul_comm b]

omit [CharZero K] in
lemma chart_degree (t : K[X]) (P : Plane K) :
    (chart t P).natDegree = (chart 0 P).natDegree := by
  rw [translate,natDegree_comp,natDegree_X_add_C,mul_one]

lemma faces (h : jac p q = 1) (hn : 2 ≤ p.natDegree) (hm : 2 ≤ q.natDegree)
    (hw : 0 < w) (hd : 0 < d)
    (hl : 1 < p.natDegree/p.natDegree.gcd q.natDegree) :
    let e := p.natDegree/p.natDegree.gcd q.natDegree
    e ∣ W p w d ∧ e ∣ R p w d ∧ IsPower e (sc w d p).leadingCoeff := by
  obtain ⟨_,np,nq⟩ := both_top h hn hm hw hd
  have hp := force np nq (by omega : 0 < p.natDegree) (by omega : 0 < q.natDegree)
    (weighted_eq h hn hm hw hd) hl
  exact ⟨reduced_divides (by omega) (ratio h hn hm hw hd),hp.degree,hp⟩
end
end Keller.Weight

/- # Power obstructions for an arbitrary vertical degree -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {φ : Plane K →ₐ[K] Plane K}

/-- One exponent, independent of both the shear and the positive weights. -/
theorem simultaneous (hp : IsPoissonEndomorphism φ) (mp : P ∈ φ.range) (mq : Q ∈ φ.range)
    (h : poissonBracket P Q = 1) (nb : ¬Function.Bijective φ) :
    ∃ e : ℕ, 1 < e ∧ e ∣ (chart 0 P).natDegree ∧ IsPower e (chart 0 P).leadingCoeff ∧
      ∀ (t : K[X]) (w d : ℕ), 0 < w → 0 < d →
        e ∣ W (chart t P) w d ∧ e ∣ R (chart t P) w d ∧
        IsPower e (sc w d (chart t P)).leadingCoeff := by
  have hn : 2 ≤ (chart 0 P).natDegree := by
    by_contra! g
    apply nb
    apply small hp mp (P:=-Q) _ 0 (by omega)
    rw [br] at h ⊢
    rw [map_neg,map_neg];linear_combination h
  obtain ⟨q,_,H,hm,nd⟩ := reduced_mate hp mp mq h 0 (by omega) nb
  let n := (chart 0 P).natDegree
  let m := (chart 0 q).natDegree
  have gn : 0 < n := by unfold n;omega
  have gm : 0 < m := by unfold m;omega
  have hl : 1 < n/n.gcd m := by
    have := Nat.div_gcd_pos_of_pos_left m gn
    by_contra! g
    have l := Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
    rw [show n/n.gcd m = 1 by omega,one_mul] at l
    exact nd (Nat.gcd_eq_left_iff_dvd.mp l)
  obtain ⟨np,nq⟩ := nonzero (chart_jac 0 H)
  refine ⟨_,hl,⟨n.gcd m,(Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩,
    force (leadingCoeff_ne_zero.mpr np) (leadingCoeff_ne_zero.mpr nq) gn gm
      (vertical_top (chart_jac 0 H) (by omega)) hl,?_⟩
  intro t w d hw hd
  have g := faces (chart_jac t H) (by rw [chart_degree];exact hn)
    (by rw [chart_degree];exact hm) hw hd (by rw [chart_degree,chart_degree t q];exact hl)
  simp only [chart_degree] at g
  exact g
end
end Keller.Weight

/- # Elementary changes of coordinates -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}

def turn : Plane K →ₐ[K] Plane K :=
  MvPolynomial.aeval (Sum.elim (fun _ => -y) (fun _ => x))

def slide (t : K[X]) : Plane K →ₐ[K] Plane K :=
  MvPolynomial.aeval (Sum.elim (fun _ => x) (fun _ => y-hor t))

lemma turn_x : turn (x : Plane K) = -y := by simp [turn,x,i]
lemma turn_y : turn (y : Plane K) = x := by simp [turn,y,j]
lemma slide_x (t : K[X]) : slide t x = x := by simp [slide,x,i]
lemma slide_y (t : K[X]) : slide t y = y-hor t := by simp [slide,y,j]

lemma turn_poisson : IsPoissonEndomorphism (turn (K:=K)) := by
  apply (isPoissonEndomorphism_one_iff _).mpr
  change poissonBracket (turn (x : Plane K)) (turn y) = 1
  rw [turn_x,turn_y,br,map_neg,map_neg,MvPolynomial.pderiv_X_of_ne (by decide : j ≠ i),
    MvPolynomial.pderiv_X_of_ne (by decide : i ≠ j),MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_self]
  ring

lemma slide_poisson (t : K[X]) : IsPoissonEndomorphism (slide t) := by
  apply (isPoissonEndomorphism_one_iff _).mpr
  change poissonBracket (slide t x) (slide t y) = 1
  rw [slide_x,slide_y,br,map_sub,hor_dy,MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_self,MvPolynomial.pderiv_X_of_ne (by decide : i ≠ j)]
  ring

lemma chart_hor (p : K[X]) : chart 0 (hor p) = C p := by
  induction p using Polynomial.induction_on' with
  | add p q h k => unfold hor at *;rw [map_add,map_add,h,k,map_add]
  | monomial n c =>
    rw [hor,aeval_monomial,MvPolynomial.algebraMap_eq,map_mul,map_pow,chart_x,chart_C,
      ← C_mul_X_pow_eq_monomial,map_mul,map_pow]

lemma chart_slide (t : K[X]) (f : Plane K) : chart 0 (slide t f) = chart t f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [slide,chart]
  | add a b h k =>rw [map_add,map_add,map_add,h,k]
  | mul_X a k h =>
    rw [map_mul,map_mul,map_mul,h]
    rcases axes k with rfl|rfl
    · rw [slide_x,chart_x,chart_x]
    rw [slide_y,map_sub,chart_hor,chart_y,chart_y,map_zero,sub_zero]
end
end Keller.Weight

/- # Elementary changes of coordinates -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
lemma turn_chart (f : Plane K) : chart 0 (turn f) = (swap (chart 0 f)).comp (-X) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.algHom_C,MvPolynomial.algebraMap_eq,chart_C,swap_C_C,C_comp]
  | add a b h k =>rw [map_add,map_add,map_add,map_add,add_comp,h,k]
  | mul_X a k h =>
    rw [map_mul,map_mul,map_mul,map_mul,mul_comp,h]
    rcases axes k with rfl|rfl
    · rw [turn_x,map_neg,chart_y,map_zero,sub_zero,chart_x,swap_C,map_X,X_comp]
    rw [turn_y,chart_x,chart_y,map_zero,sub_zero,swap_Y,C_comp]

lemma comp_neg (p : K[X][Y]) (r : ℕ) :
    (p.comp (-X)).coeff r = (-1)^r * p.coeff r := by
  induction p using Polynomial.induction_on' with
  | add p q h k => rw [add_comp,coeff_add,coeff_add,h,k,mul_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,neg_eq_neg_one_mul (X:K[X][Y]),
      mul_pow,← map_one C,← map_neg,← map_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow,
      coeff_C_mul_X_pow]
    split
    · subst i;ring
    rw [mul_zero]

lemma turn_coeff (P : Plane K) (i j : ℕ) :
    ((chart 0 (turn P)).coeff i).coeff j = (-1)^i*((chart 0 P).coeff j).coeff i := by
  rw [turn_chart,comp_neg,← map_one C,← map_neg,← map_pow,coeff_C_mul,transpose]
end
end Keller.Weight

/- # Elementary changes of coordinates -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable {p q : K[X][Y]}

lemma total_le : W p 1 1 ≤ n ↔ ∀ i j : ℕ, (p.coeff i).coeff j ≠ 0 → i+j ≤ n := by
  constructor
  · intro h i j e
    have g := le_natDegree_of_ne_zero e
    have ne : p.coeff i ≠ 0 := by intro z;rw [z,coeff_zero] at e;contradiction
    have z := (slice_le (by decide : 0 < 1) 1 ne).trans h
    rw [one_mul,one_mul] at z
    omega
  intro h
  apply bound (by decide : 0 < 1)
  intro i hi
  rw [one_mul,one_mul,add_comm]
  exact h _ _ (leadingCoeff_ne_zero.mpr hi)

abbrev D (P : Plane K) := (chart 0 P).natDegree
abbrev T (P : Plane K) := W (chart 0 P) 1 1

lemma turn_total (P : Plane K) : T (turn P) = T P := by
  apply le_antisymm
  · apply total_le.mpr
    intro i j h
    rw [turn_coeff] at h
    rw [add_comm]
    exact total_le.mp (le_refl (T P)) j i (right_ne_zero_of_mul h)
  apply total_le.mpr
  intro i j h
  rw [add_comm]
  apply total_le.mp (le_refl (T (turn P))) j i
  rw [turn_coeff]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h
end
end Keller.Weight

/- # Elementary changes of coordinates -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K]

def Bad (P Q : Plane K) : Prop :=
  poissonBracket P Q = 1 ∧ ∃ φ : Plane K →ₐ[K] Plane K,
    IsPoissonEndomorphism φ ∧ P ∈ φ.range ∧ Q ∈ φ.range ∧ ¬Function.Bijective φ

lemma Bad.map (h : Bad P Q) {α : Plane K →ₐ[K] Plane K} (ha : IsPoissonEndomorphism α) :
    Bad (α P) (α Q) := by
  obtain ⟨g,φ,hp,⟨p,rfl⟩,⟨q,rfl⟩,nb⟩ := h
  refine ⟨by rw [poisson α ha,g,map_one],α.comp φ,?_,⟨p,rfl⟩,⟨q,rfl⟩,?_⟩
  · apply (isPoissonEndomorphism_one_iff _).mpr
    rw [AlgHom.comp_apply,AlgHom.comp_apply,poisson α ha,(isPoissonEndomorphism_one_iff φ).mp hp,
      map_one]
  intro h
  apply nb
  refine ⟨injective φ hp,fun z => ?_⟩
  obtain ⟨u,hu⟩ := h.surjective (α z)
  exact ⟨u,injective α ha hu⟩

lemma Bad.bounds (h : Bad P Q) : 2 ≤ D P ∧ 2 ≤ D Q := by
  obtain ⟨g,φ,hp,mp,mq,nb⟩ := h
  constructor
  · by_contra! h
    apply nb
    apply small hp mp (P:=-Q) _ 0 (Nat.le_of_lt_succ h)
    rw [br] at g ⊢
    rw [map_neg,map_neg];linear_combination g
  by_contra! h
  exact nb (small hp mq g 0 (Nat.le_of_lt_succ h))
end
end Keller.Weight

/- # Elementary changes of coordinates -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K]

lemma Bad.total_eq (h : Bad P Q) : T P*D Q = T Q*D P :=
  ratio (chart_jac 0 h.1) h.bounds.1 h.bounds.2 (by decide) (by decide)

lemma Bad.pos (h : Bad P Q) : 0 < T P := by
  have b := h.bounds.1
  have e := slice_le (by decide : 0 < 1) 1
    (show (chart 0 P).coeff (D P) ≠ 0 from leadingCoeff_ne_zero.mpr (nonzero (chart_jac 0 h.1)).1)
  rw [one_mul,one_mul] at e
  exact lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 2) b) ((Nat.le_add_left _ _).trans e)

lemma Bad.turn_eq (h : Bad P Q) : D (turn P)*D Q = D (turn Q)*D P := by
  have r := (h.map turn_poisson).total_eq
  rw [turn_total,turn_total] at r
  apply Nat.mul_left_cancel h.pos
  nlinarith [congrArg (fun a => D (turn P)*a) h.total_eq,congrArg (fun a => D P*a) r]

inductive Move (K : Type*) [Field K] where
  | quarter
  | shear (t : K[X])

def act : List (Move K) → Plane K → Plane K
  | [], f => f
  | .quarter :: s, f => turn (act s f)
  | .shear t :: s, f => slide t (act s f)

lemma Bad.move (h : Bad P Q) (s : List (Move K)) :
    Bad (act s P) (act s Q) ∧ D (act s P)*D Q = D (act s Q)*D P := by
  induction s with
  | nil => exact ⟨h,mul_comm _ _⟩
  | cons a s ih =>
    rcases a with _|t
    · refine ⟨ih.1.map turn_poisson,?_⟩
      have l := ih.1.bounds.1
      apply Nat.mul_left_cancel (by omega : 0 < D (act s P))
      simp only [act]
      nlinarith [congrArg (fun a => D (turn (act s P))*a) ih.2,
        congrArg (fun a => D P*a) ih.1.turn_eq]
    refine ⟨ih.1.map (slide_poisson t),?_⟩
    simp only [act,D,chart_slide,chart_degree]
    exact ih.2
end
end Keller.Weight

/- # Elementary changes of coordinates -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
lemma divides_ratio {a b : ℕ} (hn : 0 < n) (ha : 0 < a) (eq : a*m = b*n) :
    n/n.gcd m ∣ a/a.gcd b := by
  apply reduced_divides (b:=b/a.gcd b) hn
  apply Nat.mul_right_cancel (Nat.gcd_pos_of_pos_left b ha)
  rw [mul_right_comm _ m,mul_right_comm _ n,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),eq]

variable [CharZero K]

lemma Bad.invariant (h : Bad P Q) (s : List (Move K)) :
    D (act s P)/(D (act s P)).gcd (D (act s Q)) = D P/(D P).gcd (D Q) := by
  obtain ⟨h',eq⟩ := h.move s
  have hn := h.bounds.1
  have ha := h'.bounds.1
  exact Nat.dvd_antisymm
    (divides_ratio (by omega) (by omega) (by rw [mul_comm,mul_comm (D Q),eq]))
    (divides_ratio (by omega) (by omega) eq)

def AllFaces (P : Plane K) (e : ℕ) : Prop :=
  e ∣ D P ∧ IsPower e (chart 0 P).leadingCoeff ∧
    ∀ w d : ℕ, 0 < w → 0 < d →
      e ∣ W (chart 0 P) w d ∧ e ∣ R (chart 0 P) w d ∧ IsPower e (sc w d (chart 0 P)).leadingCoeff

lemma Bad.all_faces (h : Bad P Q) (gt : 1 < D P/(D P).gcd (D Q)) :
    AllFaces P (D P/(D P).gcd (D Q)) := by
  have g := chart_jac 0 h.1
  obtain ⟨np,nq⟩ := nonzero g
  obtain ⟨hn,hm⟩ := h.bounds
  unfold D at hn hm
  refine ⟨⟨(D P).gcd (D Q),(Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩,
    force (leadingCoeff_ne_zero.mpr np) (leadingCoeff_ne_zero.mpr nq)
      (by omega : 0 < (chart 0 P).natDegree) (by omega : 0 < (chart 0 Q).natDegree) (vertical_top g (by omega)) gt,?_⟩
  exact fun _ _ hw hd => faces g hn hm hw hd gt
end
end Keller.Weight

/- # Elementary changes of coordinates -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {φ : Plane K →ₐ[K] Plane K}

/-- In a counterexample, the same exponent works after arbitrarily many
alternating polynomial shears and quarter turns. -/
theorem orbit (hp : IsPoissonEndomorphism φ) (mp : P ∈ φ.range) (mq : Q ∈ φ.range)
    (h : poissonBracket P Q = 1) (nb : ¬Function.Bijective φ) :
    ∃ e : ℕ, 1 < e ∧ ∀ s : List (Move K), AllFaces (act s P) e := by
  have b : Bad P Q := ⟨h,φ,hp,mp,mq,nb⟩
  have gn : 0 < D P := lt_of_lt_of_le (by decide : 0 < 2) b.bounds.1
  obtain ⟨q,mq',H,_,nd⟩ := reduced_mate hp mp mq h 0 gn nb
  have b' : Bad P q := ⟨H,φ,hp,mp,mq',nb⟩
  have hl : 1 < D P/(D P).gcd (D q) := by
    have := Nat.div_gcd_pos_of_pos_left (D q) gn
    by_contra! g
    have l := Nat.div_mul_cancel (Nat.gcd_dvd_left (D P) (D q))
    rw [show D P/(D P).gcd (D q) = 1 by omega,one_mul] at l
    exact nd (Nat.gcd_eq_left_iff_dvd.mp l)
  refine ⟨_,hl,fun s => ?_⟩
  rw [← b'.invariant s]
  exact (b'.move s).1.all_faces (by rw [b'.invariant];exact hl)

/-- Two coprime degrees in different coordinate systems also suffice. -/
theorem two_charts (hp : IsPoissonEndomorphism φ) (mp : P ∈ φ.range) (mq : Q ∈ φ.range)
    (h : poissonBracket P Q = 1) {s t : List (Move K)}
    (hc : (D (act s P)).Coprime (D (act t P))) : Function.Bijective φ := by
  by_contra nb
  obtain ⟨e,he,a⟩ := orbit hp mp mq h nb
  have d := Nat.dvd_gcd (a s).1 (a t).1
  rw [hc.gcd_eq_one,Nat.dvd_one] at d
  omega
end
end Keller.Weight

/- # Elementary changes of coordinates -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {u : K[X]}

/-- A depressed polynomial of degree n with a lower term cannot be a
scalar times the nth power of a polynomial. -/
lemma no_full_power (hn : 2 ≤ n) (hd : u.natDegree = n)
    (hz : u.coeff (n-1) = 0) (low : ∃ r < n, u.coeff r ≠ 0) : ¬IsPower n u := by
  rintro ⟨c,z,nc,e⟩
  have l := hd
  rw [e,natDegree_C_mul nc,natDegree_pow] at l
  have dz : z.natDegree = 1 := Nat.mul_left_cancel (by omega : 0 < n) (by rw [mul_one,l])
  have nz : z ≠ 0 := by intro h;rw [h,natDegree_zero] at dz;contradiction
  have hl := leadingCoeff_ne_zero.mpr nz
  let b := z.coeff 0 / z.leadingCoeff
  have el : z = C z.leadingCoeff * (X + C b) := by
    unfold b
    rw [mul_add,← C_mul,mul_div_cancel₀ _ hl]
    exact eq_X_add_C_of_degree_eq_one (by rw [degree_eq_natDegree nz,dz];rfl)
  have ea : u = C (c*z.leadingCoeff^n)*(X + C b)^n := by
    rw [e];nth_rw 1 [el];rw [mul_pow,← mul_assoc,map_mul,map_pow]
  have na := mul_ne_zero nc (pow_ne_zero n hl)
  have h1 : 1 ≤ n := by omega
  rw [ea,coeff_C_mul,coeff_X_add_C_pow,Nat.choose_symm h1,Nat.choose_one_right,
    show n-(n-1) = 1 by omega,pow_one] at hz
  have z' := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left na)).resolve_right
    (by exact_mod_cast (by omega : n ≠ 0))
  obtain ⟨r,hr,nr⟩ := low
  apply nr
  rw [ea,z',map_zero,add_zero,coeff_C_mul_X_pow,if_neg hr.ne]

lemma Bad.common (h : Bad P Q) (hc : (chart 0 P).leadingCoeff.natDegree = 0) :
    ¬ (D P).Coprime (D Q) := by
  intro g
  obtain ⟨hn,hm⟩ := h.bounds
  have H := chart_jac 0 h.1
  obtain ⟨t,ht⟩ := reduce (nonzero H).1 (by change 0 < D P;omega) hc
  have b := h.map (slide_poisson t)
  have hl : (chart 0 (slide t P)).leadingCoeff.natDegree = 0 := by
    rw [chart_slide,translate,leadingCoeff_comp (by rw [natDegree_X_add_C];decide),
      leadingCoeff_X_add_C,one_pow,mul_one,hc]
  have ep : D (slide t P) = D P := by rw [D,chart_slide,chart_degree]
  have eq : D (slide t Q) = D Q := by rw [D,chart_slide,chart_degree]
  have hz : (chart 0 (slide t P)).coeff (D P-1) = 0 := by
    rw [chart_slide,translate];exact ht
  obtain ⟨w,d,hw,hd,_,_,htop,r,hr,nr⟩ := choose (chart_jac 0 b.1) b.bounds.1 hl
  have hfaces : AllFaces (slide t P) (D P) := by
    have u : D (slide t P)/(D (slide t P)).gcd (D (slide t Q)) = D P := by
      rw [ep,eq,g.gcd_eq_one,Nat.div_one]
    exact u ▸ b.all_faces (by rw [u];omega)
  have hz' : (sc w d (chart 0 (slide t P))).leadingCoeff.coeff (D P-1) = 0 := by
    rw [leadingCoeff,← transpose,sc_coeff,hz,zero_comp,zero_mul,coeff_zero]
  exact no_full_power hn (htop.trans ep) hz' ⟨r,hr.trans_eq ep,nr⟩ (hfaces.2.2 w d hw hd).2.2
end
end Keller.Weight

/- # Elementary changes of coordinates -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {φ : Plane K →ₐ[K] Plane K}

omit [CharZero K] in
lemma Bad.upper (b : Bad P Q) :
    (chart 0 P).leadingCoeff.natDegree + D P ≤ T P := by
  have h := slice_le (by decide : 0 < 1) 1 (show (chart 0 P).coeff (D P) ≠ 0 from
    leadingCoeff_ne_zero.mpr (nonzero (chart_jac 0 b.1)).1)
  rw [one_mul,one_mul] at h
  exact h

lemma Bad.total_common (b : Bad P Q) : ¬ (T P).Coprime (T Q) := by
  intro hc
  obtain ⟨hn,hm⟩ := b.bounds
  have H := b.total_eq
  have up := b.upper
  have v : T P ∣ D P := hc.dvd_of_dvd_mul_left ⟨D Q,H.symm⟩
  have ep := Nat.le_of_dvd (by omega : 0 < D P) v
  have he : D P = T P := by omega
  rw [he,mul_comm (T Q)] at H
  have eq := Nat.mul_left_cancel b.pos H
  apply b.common (by omega)
  rwa [he,eq]

theorem coprime_total (hp : IsPoissonEndomorphism φ) (mp : P ∈ φ.range) (mq : Q ∈ φ.range)
    (h : poissonBracket P Q = 1) (hc : (T P).Coprime (T Q)) : Function.Bijective φ := by
  by_contra nb
  exact (show Bad P Q from ⟨h,φ,hp,mp,mq,nb⟩).total_common hc

theorem prime_total (hp : IsPoissonEndomorphism φ) (mp : P ∈ φ.range) (mq : Q ∈ φ.range)
    (h : poissonBracket P Q = 1) (ht : (T P).Prime) : Function.Bijective φ := by
  by_contra nb
  have b : Bad P Q := ⟨h,φ,hp,mp,mq,nb⟩
  obtain ⟨e,he,a⟩ := orbit hp mp mq h nb
  have H : AllFaces P e := a []
  have u : e ∣ T P := (H.2.2 1 1 (by decide) (by decide)).1
  have g : e = T P := ((Nat.dvd_prime ht).mp u).resolve_left (by omega)
  have lo := Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < 2) b.bounds.1) H.1
  have hi := b.upper
  have eq : D P = T P := by omega
  exact nb (prime_case hp mp mq h (show (D P).Prime by rwa [eq]) (by omega))
end
end Keller.Weight

/- # Elementary changes of coordinates -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}

abbrev Exp := (Fin 1 ⊕ Fin 1) →₀ ℕ
abbrev pairExp (a b : ℕ) : Exp := Finsupp.single i a + Finsupp.single j b

lemma pair_i (a b : ℕ) : pairExp a b i = a := by simp [pairExp,i,j]
lemma pair_j (a b : ℕ) : pairExp a b j = b := by simp [pairExp,i,j]
lemma decomp (r : Exp) : pairExp (r i) (r j) = r := by
  ext k
  rcases axes k with rfl|rfl
  · exact pair_i _ _
  exact pair_j _ _

lemma size (r : Exp) : r.sum (fun _ e => e) = r i+r j := by
  nth_rw 1 [← decomp r]
  rw [pairExp,Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl,Finsupp.sum_single_index rfl]

lemma chart_coeff (p : Plane K) (r : Exp) :
    ((chart 0 p).coeff (r j)).coeff (r i) = MvPolynomial.coeff r p := by
  induction p using MvPolynomial.induction_on' with
  | add p q h k => rw [map_add,coeff_add,coeff_add,MvPolynomial.coeff_add,h,k]
  | monomial m c =>
    have e : MvPolynomial.monomial m c = MvPolynomial.C c*x^(m i)*y^(m j) := by
      nth_rw 1 [← decomp m]
      rw [pairExp,MvPolynomial.monomial_add_single,← zero_add (Finsupp.single i (m i) : Exp),
        MvPolynomial.monomial_add_single,MvPolynomial.monomial_zero']
    rw [MvPolynomial.coeff_monomial,e,map_mul,map_mul,map_pow,map_pow,chart_C,chart_x,
      chart_y,map_zero,sub_zero,← map_pow,← map_mul,coeff_C_mul_X_pow]
    split
    · rename_i he
      rw [coeff_C_mul_X_pow]
      split
      · rename_i g
        have eq : m = r := by rw [← decomp m,← g,← he,decomp]
        rw [if_pos eq]
      · rename_i g
        rw [if_neg (by rintro rfl;exact g rfl)]
    · rename_i g
      rw [coeff_zero,if_neg (by rintro rfl;exact g rfl)]
end
end Keller.Weight

/- # Elementary changes of coordinates -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}

lemma T_eq (P : Plane K) : T P = P.totalDegree := by
  apply le_antisymm
  · apply total_le.mpr
    intro r s h
    have g : MvPolynomial.coeff (pairExp s r) P ≠ 0 := by
      rw [← chart_coeff,pair_i,pair_j]
      exact h
    have e := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr g)
    rwa [size,pair_i,pair_j,add_comm] at e
  rw [MvPolynomial.totalDegree,Finset.sup_le_iff]
  intro r hr
  rw [size,add_comm]
  exact total_le.mp (le_refl (T P)) (r j) (r i) (by
    rw [chart_coeff];exact MvPolynomial.mem_support_iff.mp hr)

lemma D_eq (P : Plane K) : D P = P.degreeOf j := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro r hr
    ext s
    by_contra g
    rw [coeff_zero] at g
    have z : MvPolynomial.coeff (pairExp s r) P ≠ 0 := by
      rw [← chart_coeff,pair_i,pair_j];exact g
    have e := MvPolynomial.monomial_le_degreeOf j (MvPolynomial.mem_support_iff.mpr z)
    rw [pair_j] at e
    exact hr.not_ge e
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro r hr
  apply le_natDegree_of_ne_zero
  have g := MvPolynomial.mem_support_iff.mp hr
  rw [← chart_coeff] at g
  intro z;rw [z,coeff_zero] at g;contradiction
end
end Keller.Weight

/- # Elementary changes of coordinates -/
namespace Keller.Weight
open Polynomial Polynomial.Bivariate FixedRamification Arxiv.«math.0608009»
open MvPolynomial (pderiv poissonBracket)
noncomputable section
variable {K : Type*} [Field K] {P Q : Plane K} {w d n m : ℕ}
variable [CharZero K] {φ : Plane K →ₐ[K] Plane K}

theorem total_degree_test (hp : IsPoissonEndomorphism φ)
    (hc : (φ x).totalDegree.Prime ∨ (φ y).totalDegree.Prime ∨
      (φ x).totalDegree.Coprime (φ y).totalDegree) : Function.Bijective φ := by
  have h : poissonBracket (φ x) (φ y) = 1 := (isPoissonEndomorphism_one_iff φ).mp hp
  have mx : φ x ∈ φ.range := ⟨x,rfl⟩
  have my : φ y ∈ φ.range := ⟨y,rfl⟩
  rw [← T_eq,← T_eq] at hc
  rcases hc with h1|h2|h3
  · exact prime_total hp mx my h h1
  · apply prime_total hp my (φ.range.neg_mem mx) _ h2
    rw [br] at h ⊢
    rw [map_neg,map_neg];linear_combination h
  exact coprime_total hp mx my h h3

theorem chart_test (hp : IsPoissonEndomorphism φ) {s t : List (Move K)}
    (hc : ((act s (φ x)).degreeOf j).Coprime ((act t (φ x)).degreeOf j)) : Function.Bijective φ := by
  have h : poissonBracket (φ x) (φ y) = 1 := (isPoissonEndomorphism_one_iff φ).mp hp
  rw [← D_eq,← D_eq] at hc
  exact two_charts hp ⟨x,rfl⟩ ⟨y,rfl⟩ h hc
end
end Keller.Weight
