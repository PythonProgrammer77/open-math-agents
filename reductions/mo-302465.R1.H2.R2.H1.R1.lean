import OMAReductions.R_mo_302465_R1_H2_R2
import Mathlib

/-!
# Two squarefree differences in Sun's representation problem

An input n = 128b+113 is represented with multiplier 3 when b = 1
modulo 3. If n-16 has a nontrivial square divisor and n has no
two-square representation, an integral quaternion rotation supplies a
representation with multiplier 4. Thus only the two progressions
113 and 369 modulo 384 with n and n-16 both squarefree remain.

For n=16+q²r choose a prime p dividing n that is 3 modulo 4. Start
with any Legendre representation of r. A lattice of index p² in the
integral quaternions supplies a norm-p divisor of (4,qx,qy,qz).
Conjugation followed by division by p preserves the three-square
norm while exchanging its two even-coordinate patterns modulo 4.
A final integral rotation of norm q selects two equal multiples of
four modulo eight, giving the required x²+32y²+32z² representation.

Proof and Lean formalization for this reduction: @PythonProgrammer77
with OpenAI Codex. The factor constructors and integral rotation
identities in SunNewFactor are adapted from @jh005479-sudo's parent
reduction. The three-square theorem and its contributors are credited
there. The congruence-lattice argument uses Mathlib's Minkowski theorem
and adapts the geometric setup of the parent three-dimensional proof.
The parity switch is related to Jones and Pall, Regular and semi-regular
positive ternary quadratic forms (1938), Theorems 5 and 6.
Source for the question: https://mathoverflow.net/questions/302465
-/


namespace SunFixedThree

theorem get_pair (a b c h : ℕ) (e : a^2+b^2+c^2=12*h+10) :
    (3 ∣ a ∧ 3 ∣ b) ∨ (3 ∣ a ∧ 3 ∣ c) ∨ (3 ∣ b ∧ 3 ∣ c) := by
  have z : (a:ZMod 3)^2+(b:ZMod 3)^2+(c:ZMod 3)^2=1 := by
    have q := congrArg (fun n : ℕ => (n:ZMod 3)) e
    push_cast at q
    simpa only [show (12:ZMod 3)=0 by decide,show (10:ZMod 3)=1 by decide,zero_mul,zero_add] using q
  have tab : ∀ x y z : ZMod 3, x^2+y^2+z^2=1 →
      (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (y=0 ∧ z=0) := by decide
  simpa only [ZMod.natCast_eq_zero_iff] using tab a b c z

theorem from_pair (h a b c : ℕ) (db : 3∣b) (dc : 3∣c) (sum : a^2+b^2+c^2=12*h+10) :
    ∃ w y z : ℤ, (48*(h:ℤ)+49) = w^2+3^2*(1+2*y^2+2*z^2) := by
  obtain ⟨b,rfl⟩ := db
  obtain ⟨c,rfl⟩ := dc
  have s : (a:ℤ)^2+(3*b:ℤ)^2+(3*c:ℤ)^2=12*h+10 := by exact_mod_cast sum
  refine ⟨2*a, (b:ℤ)+c, (b:ℤ)-c, ?_⟩
  linear_combination -4*s

theorem progression (h : ℕ) :
    ∃ w y z : ℤ, 48*(h:ℤ)+49=w^2+3^2*(1+2*y^2+2*z^2) := by
  have avoid : ¬ ∃ i j : ℕ, 12*h+10=4^i*(8*j+7) := by
    rintro ⟨i,j,eq⟩
    cases i with
    | zero => simp at eq;omega
    | succ i =>
      have he : 12*h+10=4*(4^i*(8*j+7)) := by rw [eq,pow_succ];ring
      omega
  obtain ⟨a,b,c,eq⟩ := OMAmo302465R1H1Legendre.legendre_three_squares (12*h+10) (fun i j he => avoid ⟨i,j,he⟩)
  rcases get_pair a b c h eq with p|p|p
  · exact from_pair h c a b p.1 p.2 (by omega)
  · exact from_pair h b a c p.1 p.2 (by omega)
  · exact from_pair h a b c p.1 p.2 eq

end SunFixedThree

open MeasureTheory
namespace SunSquareFactor
set_option maxHeartbeats 1500000 in
theorem small_four (p : ℕ) (hp : 0<p) (g h : ℤ) :
    ∃ a b i j : ℤ, ¬(a=0 ∧ b=0 ∧ i=0 ∧ j=0) ∧
      a^2+b^2+(g*a-h*b+p*i)^2+(h*a+g*b+p*j)^2 < 2*p := by
  classical
  have hpr : (0:ℝ)<p := by exact_mod_cast hp
  obtain ⟨r,hr0,hr2⟩ : ∃ r : ℝ, 0<r ∧ r^2=2*p :=
    ⟨Real.sqrt (2*p),Real.sqrt_pos.mpr (by positivity),Real.sq_sqrt (by positivity)⟩
  let M : Matrix (Fin 4) (Fin 4) ℝ := !![1,0,0,0; 0,1,0,0; g,-(h:ℝ),p,0; h,g,0,p]
  have hdet : M.det=(p:ℝ)^2 := by
    rw [Matrix.det_of_isLowerTriangular M (by
      intro i j lt;fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by exact (by decide : ¬ _) lt))]
    simp [Fin.prod_univ_four,M,pow_two]
  let f := Matrix.toLin' M
  have hfdet : LinearMap.det f=(p:ℝ)^2 := by exact (LinearMap.det_toLin' M).trans hdet
  let T : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap
  let B : Set (Fin 4 → ℝ) := T ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) r)
  let s := f ⁻¹' B
  have ball : volume B=ENNReal.ofReal r^4*ENNReal.ofReal (Real.pi^2/2) := by
    have le := (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 4))) (ε := r)).nullMeasurableSet
    rw [InnerProductSpace.volume_ball_of_dim_even (k:=2) (by simp) _ _] at le
    norm_num [Nat.factorial] at le
    exact le
  have vol : volume s=ENNReal.ofReal |((p:ℝ)^2)⁻¹| * (ENNReal.ofReal r^4*ENNReal.ofReal (Real.pi^2/2)) := by
    have z := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 4 → ℝ)) (f:=f)
      (by rw [hfdet];positivity) B
    rw [hfdet,ball] at z;exact z
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 4)) (volume : Measure (Fin 4 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 4))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun,volume_pi,Measure.pi_pi];simp
  have sym : ∀ v ∈ s,-v ∈ s := by
    intro v hv; simpa [s,B] using hv
  have conv : Convex ℝ s := ((convex_ball (0 : EuclideanSpace ℝ (Fin 4)) r).linear_preimage T).linear_preimage f
  have volumeBound : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 4)))*
      2^Module.finrank ℝ (Fin 4 → ℝ) < volume s := by
    rw [hF,vol,Module.finrank_fin_fun,one_mul,←ENNReal.ofReal_pow hr0.le,
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    rw [show (2:ENNReal)^4=ENNReal.ofReal 16 by norm_num,
      ENNReal.ofReal_lt_ofReal_iff (by positivity),abs_of_pos (by positivity)]
    have scale : ((p:ℝ)^2)⁻¹ * (r^4*(Real.pi^2/2))=2*Real.pi^2 := by
      rw [show r^4=(r^2)^2 by ring,hr2];field_simp <;> ring
    rw [scale];nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  have : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4))));infer_instance
  obtain ⟨v,v0,hv⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund sym conv volumeBound
  have hint := ((Pi.basisFun ℝ (Fin 4)).mem_span_iff_repr_mem ℤ (v : Fin 4 → ℝ)).mp v.2
  obtain ⟨a,ha⟩ := hint 0
  obtain ⟨b,hb⟩ := hint 1
  obtain ⟨i,hi⟩ := hint 2
  obtain ⟨j,hj⟩ := hint 3
  rw [Pi.basisFun_repr] at ha hb hi hj
  simp only [algebraMap_int_eq,eq_intCast] at ha hb hi hj
  refine ⟨a,b,i,j,?_,?_⟩
  · rintro ⟨h0,h1,h2,h3⟩;apply v0;apply Subtype.ext;funext k
    fin_cases k <;> simp [←ha,←hb,←hi,←hj,h0,h1,h2,h3]
  · have bound : ‖T (f (v : Fin 4 → ℝ))‖ < r := by simpa [s,B] using hv
    have sq : ‖T (f (v : Fin 4 → ℝ))‖^2 < r^2 := by gcongr
    rw [EuclideanSpace.real_norm_sq_eq,hr2,Fin.sum_univ_four] at sq
    simp [T,f,M,dotProduct,Fin.sum_univ_four,←ha,←hb,←hi,←hj,sub_eq_add_neg] at sq
    push_cast
    exact_mod_cast (by linarith only [sq] : (a:ℝ)^2+(b:ℝ)^2+
      ((g:ℝ)*a-h*b+p*i)^2+((h:ℝ)*a+g*b+p*j)^2 < 2*p)

end SunSquareFactor

namespace SunSquareFactor

theorem quaternion_divisor (p : ℕ) [Fact p.Prime] (hp : p%4=3) (a b c d : ZMod p)
    (ha : a≠0) (hn : a^2+b^2+c^2+d^2=0) :
    ∃ A B C D : ℤ, A^2+B^2+C^2+D^2=p ∧ a*A+b*B+c*C+d*D=0 ∧ b*A-a*B-c*D+d*C=0 ∧
  c*A-a*C-d*B+b*D=0 ∧ d*A-a*D-b*C+c*B=0 := by
  have pp := Fact.out (p:=p.Prime)
  have den : a^2+b^2≠0 := by
    intro hz;apply (ZMod.exists_sq_eq_neg_one_iff.mp ?_) hp
    refine ⟨b/a,?_⟩;field_simp;linear_combination -hz
  let g := (a*c+b*d)/(a^2+b^2)
  let h := (a*d-b*c)/(a^2+b^2)
  have ec : c=a*g-b*h := by dsimp [g,h];field_simp;ring
  have ed : d=a*h+b*g := by dsimp [g,h];field_simp;ring
  have one : 1+g^2+h^2=0 := by
    apply (mul_eq_zero.mp (show (a^2+b^2)*(1+g^2+h^2)=0 by
      rw [ec,ed] at hn;linear_combination hn)).resolve_left den
  obtain ⟨A,B,i,j,nz,lt⟩ := small_four p pp.pos g.val h.val
  let C : ℤ := (g.val:ℤ)*A-(h.val:ℤ)*B+p*i
  let D : ℤ := (h.val:ℤ)*A+(g.val:ℤ)*B+p*j
  have cmod : (C:ZMod p)=g*A-h*B := by simp [C]
  have dmod : (D:ZMod p)=h*A+g*B := by simp [D]
  have e0 : (((A^2+B^2+C^2+D^2:ℤ):ZMod p))=0 := by
    push_cast;rw [cmod,dmod];linear_combination ((A:ZMod p)^2+(B:ZMod p)^2)*one
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e0
  have pos : 0 < A^2+B^2+C^2+D^2 := by
    by_contra! ez
    have a0 : A=0 := by nlinarith [sq_nonneg C,sq_nonneg D,sq_nonneg B,sq_nonneg A]
    have b0 : B=0 := by nlinarith [sq_nonneg C,sq_nonneg D,sq_nonneg B,sq_nonneg A]
    have c0 : C=0 := by nlinarith [sq_nonneg C,sq_nonneg D,sq_nonneg B,sq_nonneg A]
    have d0 : D=0 := by nlinarith [sq_nonneg C,sq_nonneg D,sq_nonneg B,sq_nonneg A]
    have pi : (p:ℤ)≠0 := by exact_mod_cast pp.ne_zero
    simp [C,a0,b0,pp.ne_zero] at c0
    simp [D,a0,b0,pp.ne_zero] at d0
    exact nz ⟨a0,b0,c0,d0⟩
  have eq : A^2+B^2+C^2+D^2=(p:ℤ) := by
    change A^2+B^2+C^2+D^2 < 2*(p:ℤ) at lt
    obtain ⟨k, hk⟩ := dv
    have ppos : 0<(p:ℤ) := by exact_mod_cast pp.pos
    have kp : 0<k := (mul_pos_iff_of_pos_left ppos).mp (by linarith only [pos,hk])
    have k2 : k<2 := (mul_lt_mul_iff_right₀ ppos).mp (by linarith only [lt,hk] : (p:ℤ)*k<p*2)
    have : k=1 := by omega
    simpa [this] using hk
  refine ⟨A,B,C,D,eq,?_⟩
  rw [cmod,dmod,ec,ed]
  constructor
  · linear_combination (a*A+b*B)*one
  constructor
  · linear_combination (b*A-a*B)*one
  constructor <;> ring

end SunSquareFactor

namespace SunSquareFactor

theorem spin_partner (p : ℕ) [Fact p.Prime] (hp : p%4=3) (t x y z : ℤ)
    (ht : (t:ZMod p)≠0) (ha : (4:ZMod p)≠0)
    (hn : (4:ZMod p)^2+(t*x:ZMod p)^2+(t*y:ZMod p)^2+(t*z:ZMod p)^2=0)
    (hv : (x:ZMod 4)^2+(y:ZMod 4)^2+(z:ZMod 4)^2=1)
    (hodd : ((x:ZMod 8)^2+(y:ZMod 8)^2+(z:ZMod 8)^2)=1) :
    ∃ X Y Z : ℤ, X^2+Y^2+Z^2=x^2+y^2+z^2 ∧
      (((fun x y z : ZMod 4 => (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (y=0 ∧ z=0)) X Y Z) ↔ ¬ ((fun x y z : ZMod 4 => (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (y=0 ∧ z=0)) x y z)) := by
  let spinX {R : Type} [CommRing R] (a b c d x y z : R) : R :=
    (a^2+b^2-c^2-d^2)*x+2*(b*c-a*d)*y+2*(b*d+a*c)*z
  let spinY {R : Type} [CommRing R] (a b c d x y z : R) : R :=
    2*(b*c+a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d-a*b)*z
  let spinZ {R : Type} [CommRing R] (a b c d x y z : R) : R :=
    2*(b*d-a*c)*x+2*(c*d+a*b)*y+(a^2-b^2-c^2+d^2)*z
  let side (x y z : ZMod 4) : Prop := (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (y=0 ∧ z=0)
  letI (x y z : ZMod 4) : Decidable (side x y z) := by dsimp [side]; infer_instance
  obtain ⟨a,b,c,d,norm,rr,ii,jj,kk⟩ := quaternion_divisor p hp 4 (t*x) (t*y) (t*z) ha hn
  let U := spinX a b c d x y z
  let V := spinY a b c d x y z
  let W := spinZ a b c d x y z
  have u0 : (U:ZMod p)=0 := by
    apply (mul_eq_zero.mp (show (t:ZMod p)*U=0 by
      dsimp [U,spinX];push_cast
      linear_combination (a:ZMod p)*ii+(b:ZMod p)*rr+(c:ZMod p)*kk-(d:ZMod p)*jj)).resolve_left ht
  have v0 : (V:ZMod p)=0 := by
    apply (mul_eq_zero.mp (show (t:ZMod p)*V=0 by
      dsimp [V,spinY];push_cast
      linear_combination (a:ZMod p)*jj-(b:ZMod p)*kk+(c:ZMod p)*rr+(d:ZMod p)*ii)).resolve_left ht
  have w0 : (W:ZMod p)=0 := by
    apply (mul_eq_zero.mp (show (t:ZMod p)*W=0 by
      dsimp [W,spinZ];push_cast
      linear_combination (a:ZMod p)*kk+(b:ZMod p)*jj-(c:ZMod p)*ii+(d:ZMod p)*rr)).resolve_left ht
  obtain ⟨X,hX⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd U p).mp u0
  obtain ⟨Y,hY⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd V p).mp v0
  obtain ⟨Z,hZ⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd W p).mp w0
  refine ⟨X,Y,Z,?_,?_⟩
  · have len : U^2+V^2+W^2 = (a^2+b^2+c^2+d^2)^2*(x^2+y^2+z^2) := by
      dsimp [U,V,W,spinX,spinY,spinZ];ring
    rw [hX,hY,hZ,norm] at len
    apply (mul_left_cancel₀ (show (p:ℤ)^2≠0 by exact pow_ne_zero _ (by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero)) _)
    linear_combination len
  · have p4 : (p:ZMod 4)=3 := (ZMod.natCast_eq_natCast_iff' p 3 4).mpr (by simpa using hp)
    have n4 : (a:ZMod 4)^2+(b:ZMod 4)^2+(c:ZMod 4)^2+(d:ZMod 4)^2=3 := by
      rw [←p4];simpa using congrArg (fun m : ℤ => (m:ZMod 4)) norm
    have XX : (X:ZMod 4)=3*spinX (a:ZMod 4) b c d x y z := by
      have h := congrArg (fun m : ℤ => (m:ZMod 4)) hX
      dsimp [U,spinX] at h ⊢;push_cast at h;rw [p4] at h
      rw [h,←mul_assoc,show (3:ZMod 4)*3=1 by decide,one_mul]
    have YY : (Y:ZMod 4)=3*spinY (a:ZMod 4) b c d x y z := by
      have h := congrArg (fun m : ℤ => (m:ZMod 4)) hY
      dsimp [V,spinY] at h ⊢;push_cast at h;rw [p4] at h
      rw [h,←mul_assoc,show (3:ZMod 4)*3=1 by decide,one_mul]
    have ZZ : (Z:ZMod 4)=3*spinZ (a:ZMod 4) b c d x y z := by
      have h := congrArg (fun m : ℤ => (m:ZMod 4)) hZ
      dsimp [W,spinZ] at h ⊢;push_cast at h;rw [p4] at h
      rw [h,←mul_assoc,show (3:ZMod 4)*3=1 by decide,one_mul]
    let down := ZMod.castHom (by decide : 4∣8) (ZMod 4)
    have classify : ∀ a b c : ZMod 8, a^2+b^2+c^2=1 →
        side (down a) (down b) (down c) ∨ side (down a+2) (down b+2) (down c+2) := by decide
    have ok : side x y z ∨ side ((x:ZMod 4)+2) ((y:ZMod 4)+2) ((z:ZMod 4)+2) := by
      simpa only [map_intCast] using classify x y z hodd
    have tab : ∀ a b c d x y z : ZMod 4, a^2+b^2+c^2+d^2=3 → x^2+y^2+z^2=1 → (side x y z ∨ side (x+2) (y+2) (z+2)) →
        (side (3*spinX a b c d x y z) (3*spinY a b c d x y z) (3*spinZ a b c d x y z) ↔
          ¬ side x y z) := by decide
    rw [XX,YY,ZZ];exact tab _ _ _ _ _ _ _ n4 hv ok

end SunSquareFactor

namespace SunSquareFactor

theorem choose_triple (q r n : ℕ) (eqn : n=16+q*q*r) (h8 : r%8=1)
    (noSum : ¬ ∃ w x : ℤ, x≠0 ∧ (n:ℤ)=w^2+x^2) :
    ∃ x y z : ℤ, x^2+y^2+z^2=r ∧ (((fun x y z : ZMod 4 => (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (y=0 ∧ z=0)) x y z) ↔ q%4=1) := by
  classical
  let side (x y z : ZMod 4) : Prop := (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (y=0 ∧ z=0)
  have witness : ∃ p ∈ n.primeFactors, p%4=3 := by
    by_contra miss
    obtain ⟨a,b,ab⟩ := (Nat.eq_sq_add_sq_iff (n:=n)).mpr (fun p hp h => False.elim (miss ⟨p,hp,h⟩))
    have eq : (n:ℤ)=(a:ℤ)^2+(b:ℤ)^2 := by exact_mod_cast ab
    apply noSum
    by_cases hb : b=0
    · have ha : a≠0 := by rintro rfl; simp [hb] at ab; omega
      exact ⟨b,a,by exact_mod_cast ha,by linarith⟩
    · exact ⟨a,b,by exact_mod_cast hb,eq⟩
  obtain ⟨p,mem,hp⟩ := witness
  letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors mem⟩
  have hn : (n:ZMod p)=0 := (ZMod.natCast_eq_zero_iff n p).mpr (Nat.dvd_of_mem_primeFactors mem)
  have h4 : (4:ZMod p)≠0 := by
    intro z
    have dv := (ZMod.natCast_eq_zero_iff 4 p).mp z
    have le := Nat.le_of_dvd (by decide : 0<4) dv
    have e : p=3 := by omega
    rw [e] at dv; norm_num at dv
  obtain ⟨i,j,k,eq⟩ := OMAmo302465R1H1Legendre.legendre_three_squares r (by
    intro a b h
    cases a with
    | zero => simp at h;omega
    | succ a =>
      have h' : r=4*(4^a*(8*b+7)) := by rw [h,pow_succ];ring
      omega)
  have norm : (i:ℤ)^2+(j:ℤ)^2+(k:ℤ)^2=r := by exact_mod_cast eq
  have len : (4:ZMod p)^2+(q*i:ZMod p)^2+(q*j:ZMod p)^2+(q*k:ZMod p)^2=0 := by
    have h := congrArg (fun s : ℕ => (s:ZMod p)) eqn
    have v := congrArg (fun s : ℕ => (s:ZMod p)) eq
    push_cast at h v
    rw [hn] at h
    linear_combination (q:ZMod p)^2*v - h
  have hq : (q:ZMod p)≠0 := by
    intro z;rw [z] at len;simp [h4] at len
  have r8 : (r:ZMod 8)=1 := (ZMod.natCast_eq_natCast_iff' r 1 8).mpr (by simpa using h8)
  have r4 : (r:ZMod 4)=1 := (ZMod.natCast_eq_natCast_iff' r 1 4).mpr (by omega)
  have v8 : (i:ZMod 8)^2+(j:ZMod 8)^2+(k:ZMod 8)^2=1 := by
    rw [←r8];simpa using congrArg (fun s : ℕ => (s:ZMod 8)) eq
  have v4 : (i:ZMod 4)^2+(j:ZMod 4)^2+(k:ZMod 4)^2=1 := by
    rw [←r4];simpa using congrArg (fun s : ℕ => (s:ZMod 4)) eq
  obtain ⟨X,Y,Z,eq',flip⟩ := spin_partner p hp q i j k (by simpa using hq) h4 (by simpa using len) (by simpa using v4) (by simpa using v8)
  by_cases hit : side (i:ℤ) (j:ℤ) (k:ℤ) ↔ q%4=1
  · exact ⟨i,j,k,norm,hit⟩
  · have switch {A B : Prop} (h : ¬(A ↔ B)) : ¬A ↔ B := by
      by_cases a : A <;> by_cases b : B <;> simp_all
    exact ⟨X,Y,Z,eq'.trans norm,flip.trans (switch hit)⟩

end SunSquareFactor

/- The quaternion rotation identities, residue computations and norm-factor constructors are adapted from the upstream reduction by jh005479-sudo. The residue selection below uses a single odd square factor and one prescribed residue pattern. -/
namespace SunNewFactor
open SunSquareFactor
private theorem three_residue (n : ℕ) (rn : n%8=1 ∨ n%8=3) :
    ∃ a b c : ℕ, a^2+b^2+c^2=n := by
  apply OMAmo302465R1H1Legendre.legendre_three_squares
  intro i j h
  cases i with
  | zero => simp at h; omega
  | succ i =>
    have hd : 4 ∣ n := ⟨4^i*(8*j+7),by rw [h,pow_succ]; ring⟩
    omega

private theorem signs {a : ℕ} (odd : a%2=1) : ∃ s : ℤ, (1+4*s)^2=(a:ℤ)^2 := by
  have odd' : (a:ℤ)%2=1 := by exact_mod_cast odd
  by_cases plus : (a:ℤ)%4=1
  · exact ⟨((a:ℤ)-1)/4,by rw [show 1+4*(((a:ℤ)-1)/4)=(a:ℤ) by omega]⟩
  · refine ⟨(-(a:ℤ)-1)/4,?_⟩
    rw [show 1+4*((-(a:ℤ)-1)/4)= -(a:ℤ) by omega]
    ring
private theorem pair {a b : ℤ} (h₁ : (a : ZMod 8)+b=0) (h₂ : (a : ZMod 8)-b=0) :
    a^2+b^2=32*((a+b)/8)^2+32*((a-b)/8)^2 := by
  have p := (ZMod.intCast_zmod_eq_zero_iff_dvd (a+b) 8).mp (by push_cast; exact h₁)
  have q := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) 8).mp (by push_cast; exact h₂)
  have ha : 8*((a+b)/8)=a+b := by omega
  have hb : 8*((a-b)/8)=a-b := by omega
  generalize (a+b)/8=g at *
  generalize (a-b)/8=k at *
  have ae : a=4*g+4*k := by omega
  have be : b=4*g-4*k := by omega
  rw [ae,be]; ring

private theorem mixed_triple (n : ℕ) (hn : n%4=1 ∨ n%4=2) :
    ∃ b c d : ℕ, b%2=1 ∧ d%2=0 ∧ b^2+c^2+d^2=n := by
  have ok : ∀ i j : ℕ, n ≠ 4^i*(8*j+7) := by
    intro i j eq
    cases i with
    | zero => simp at eq; omega
    | succ i =>
      have dv : 4 ∣ n := ⟨4^i*(8*j+7),by rw [eq,pow_succ]; ring⟩
      omega
  obtain ⟨x,y,z,sum⟩ := OMAmo302465R1H1Legendre.legendre_three_squares n ok
  have m (x : ℕ) : x ≡ x%4 [MOD 4] := by simp [Nat.ModEq]
  have eq := (((m x).pow 2).add ((m y).pow 2)).add ((m z).pow 2)
  rw [sum] at eq
  have tab : ∀ a b c : Fin 4, ((a.val^2+b.val^2+c.val^2)%4=1 ∨ (a.val^2+b.val^2+c.val^2)%4=2) →
      (a.val%2=1 ∧ c.val%2=0) ∨ (a.val%2=1 ∧ b.val%2=0) ∨
      (b.val%2=1 ∧ c.val%2=0) ∨ (b.val%2=1 ∧ a.val%2=0) ∨
      (c.val%2=1 ∧ a.val%2=0) ∨ (c.val%2=1 ∧ b.val%2=0) := by decide
  have cases := tab ⟨x%4,by omega⟩ ⟨y%4,by omega⟩ ⟨z%4,by omega⟩
  dsimp at cases
  change n%4= _ at eq
  specialize cases (by rwa [← eq])
  rcases cases with h|h|h|h|h|h
  · exact ⟨x,y,z,by omega,by omega,sum⟩
  · exact ⟨x,z,y,by omega,by omega,by linarith⟩
  · exact ⟨y,x,z,by omega,by omega,by linarith⟩
  · exact ⟨y,z,x,by omega,by omega,by linarith⟩
  · exact ⟨z,y,x,by omega,by omega,by linarith⟩
  · exact ⟨z,x,y,by omega,by omega,by linarith⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
theorem select_square (q n : ℕ) (gt : 1<q) (odd : q%2=1) (hn : n%8=1)
    (x y z : ℤ) (norm : x^2+y^2+z^2=n) (sel : ((fun x y z : ZMod 4 => (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (y=0 ∧ z=0)) x y z) ↔ q%4=1) :
    ∃ w y z : ℤ, (q:ℤ)^2*n=w^2+32*y^2+32*z^2 := by
  let side (x y z : ZMod 4) : Prop := (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (y=0 ∧ z=0)
  let V (R : Type) := R × R × R
  let Q (R : Type) := R × R × R × R

  let len {R : Type} [CommRing R] (v : V R) := v.1^2+v.2.1^2+v.2.2^2
  let mass {R : Type} [CommRing R] (h : Q R) := h.1^2+h.2.1^2+h.2.2.1^2+h.2.2.2^2

  let rotate {R : Type} [CommRing R] (h : Q R) (v : V R) : V R :=
    let (a,b,c,d) := h
    let (x,y,z) := v
    ⟨(a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z,
     2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z,
     2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z⟩


  let move {R : Type} [CommRing R] (k : Fin 4) (h : Q R) (v : V R) : V R :=
    match k with
    | 0 => ⟨mass h*v.1,mass h*v.2.1,mass h*v.2.2⟩
    | 1 => rotate h v
    | 2 => rotate ⟨h.1,h.2.1,h.2.2.1,-h.2.2.2⟩ v
    | 3 => rotate ⟨h.1,h.2.1,-h.2.2.1,h.2.2.2⟩ v

  have size_move (k : Fin 4) (h : Q ℤ) (v : V ℤ) :
      len (move k h v) = mass h ^ 2 * len v := by
    obtain ⟨a,b,c,d⟩ := h
    obtain ⟨x,y,z⟩ := v
    fin_cases k <;> dsimp [len,move,mass,rotate] <;> ring

  let rz (v : V ℤ) : V (ZMod 8) := ⟨v.1,v.2.1,v.2.2⟩
  let qz (v : Q ℤ) : Q (ZMod 8) := ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩

  have cast_move (k : Fin 4) (h : Q ℤ) (v : V ℤ) :
      rz (move k h v) = move k (qz h) (rz v) := by
    obtain ⟨a,b,c,d⟩ := h
    obtain ⟨x,y,z⟩ := v
    fin_cases k <;> simp [rz,qz,move,mass,rotate]

  let core {R : Type} [CommRing R] (j : Bool) : Q R := ⟨if j then 2 else 0,1,1,1⟩
  let liftQ (j : Bool) (s t u : ℤ) : Q ℤ := ⟨if j then 2 else 0,1+4*s,1+4*t,1+4*u⟩

  have residue_move (k : Fin 4) (j : Bool) (s t u : ℤ) (v : V (ZMod 8)) :
      move k (qz (liftQ j s t u)) v = move k (core j) v := by
    obtain ⟨x,y,z⟩ := v
    have eight : (8 : ZMod 8)=0 := by decide
    have sixteen : (16 : ZMod 8)=0 := by decide
    have thirtytwo : (32 : ZMod 8)=0 := by decide
    cases j <;> fin_cases k <;> apply Prod.ext
    all_goals try apply Prod.ext
    all_goals dsimp [qz,move,liftQ,core,rotate,mass]
    all_goals push_cast
    all_goals ring_nf
    all_goals simp only [eight,sixteen,thirtytwo,mul_zero,zero_mul,add_zero,zero_add,sub_zero,zero_sub,neg_zero]
    all_goals ring

  let ready (v : V (ZMod 8)) : Prop :=
    (v.2.1+v.2.2=0 ∧ v.2.1-v.2.2=0) ∨ (v.1+v.2.2=0 ∧ v.1-v.2.2=0) ∨
    (v.1+v.2.1=0 ∧ v.1-v.2.1=0)
  letI (v : V (ZMod 8)) : Decidable (ready v) := by dsimp only [ready]; infer_instance


  have factor (p : ℕ) (hp : p%4=3) :
      ∃ (j : Bool) (s t u : ℤ), mass (liftQ j s t u) = (p:ℤ) := by
    let j := decide (p%8=7)
    let n := p - (if j then 4 else 0)
    have hn : n%8=3 := by dsimp [n,j]; split <;> simp_all <;> omega
    obtain ⟨a,b,c,e⟩ := three_residue n (Or.inr hn)
    have table : ∀ a b c : Fin 4, (a.val^2+b.val^2+c.val^2)%4=3 →
        a.val%2=1 ∧ b.val%2=1 ∧ c.val%2=1 := by decide
    have rem : (a^2+b^2+c^2)%4=3 := by rw [e]; omega
    have reduce (x : ℕ) : x ≡ x%4 [MOD 4] := by simp [Nat.ModEq]
    have congr := (((reduce a).pow 2).add ((reduce b).pow 2)).add ((reduce c).pow 2)
    have odd := table ⟨a%4,by omega⟩ ⟨b%4,by omega⟩ ⟨c%4,by omega⟩
    dsimp at odd
    have threeOdds := odd (Eq.trans (Eq.symm congr) rem)
    obtain ⟨s,hs⟩ := signs (a:=a) (by omega)
    obtain ⟨t,ht⟩ := signs (a:=b) (by omega)
    obtain ⟨u,hu⟩ := signs (a:=c) (by omega)
    refine ⟨j,s,t,u,?_⟩
    dsimp [mass,liftQ]
    rw [hs,ht,hu]
    have sum : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=(n:ℤ) := by exact_mod_cast e
    by_cases h : p%8=7
    · have E : j=true := by simp [j,h]
      have P : n+4=p := by dsimp [n]; rw [E]; simp; omega
      have P' : (n:ℤ)+4=p := by exact_mod_cast P
      rw [E]; norm_num; linarith
    · have E : j=false := by simp [j,h]
      have P : n=p := by simp [n,E]
      rw [E]; norm_num; rw [← P]; linarith
  have extract {v : V ℤ} (h : ready (rz v)) :
      ∃ w y z : ℤ, len v = w^2+32*y^2+32*z^2 := by
    obtain ⟨a,b,c⟩ := v
    dsimp [len,rz,ready] at *
    rcases h with h|h|h
    · exact ⟨a,(b+c)/8,(b-c)/8,by linarith [pair h.1 h.2]⟩
    · exact ⟨b,(a+c)/8,(a-c)/8,by linarith [pair h.1 h.2]⟩
    · exact ⟨c,(a+b)/8,(a-b)/8,by linarith [pair h.1 h.2]⟩
  let coreOdd {R : Type} [CommRing R] (j : Bool) : Q R := ⟨1,2,if j then 2 else 0,0⟩
  let liftOdd (j : Bool) (a b c d : ℤ) : Q ℤ :=
    ⟨1+4*a,2+4*b,(if j then 2 else 0)+4*c,4*d⟩
  let alt {R : Type} [CommRing R] (k : Fin 3) (h : Q R) (v : V R) : V R :=
    match k with
    | 0 => move 0 h v
    | 1 => move 1 h v
    | 2 => move 1 ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩ v

  have size_alt (k : Fin 3) (h : Q ℤ) (v : V ℤ) :
      len (alt k h v)= mass h ^ 2*len v := by
    fin_cases k
    · exact size_move 0 h v
    · exact size_move 1 h v
    · let t : Q ℤ := ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩
      calc
        len (move 1 t v) = mass t ^ 2*len v := size_move 1 t v
        _ = mass h ^ 2*len v := by dsimp [t,mass]; ring

  have cast_alt (k : Fin 3) (h : Q ℤ) (v : V ℤ) :
      rz (alt k h v)=alt k (qz h) (rz v) := by
    fin_cases k
    · exact cast_move 0 h v
    · exact cast_move 1 h v
    · exact cast_move 1 ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩ v

  have residue_alt (k : Fin 3) (j : Bool) (a b c d : ℤ) (v : V (ZMod 8)) :
      alt k (qz (liftOdd j a b c d)) v = alt k (coreOdd j) v := by
    obtain ⟨x,y,z⟩ := v
    have eight : (8 : ZMod 8)=0 := by decide
    have sixteen : (16 : ZMod 8)=0 := by decide
    have thirtytwo : (32 : ZMod 8)=0 := by decide
    have twentyfour : (24 : ZMod 8)=0 := by decide
    cases j <;> fin_cases k <;> apply Prod.ext
    all_goals try apply Prod.ext
    all_goals dsimp [alt,qz,move,liftOdd,coreOdd,rotate,mass]
    all_goals push_cast
    all_goals ring_nf
    all_goals simp only [eight,sixteen,twentyfour,thirtytwo,mul_zero,zero_mul,add_zero,zero_add,sub_zero,zero_sub,neg_zero]
    all_goals ring


  have odd_factor (q : ℕ) (gt : 1<q) (cls : q%4=1) :
      ∃ (j : Bool) (a b c d : ℤ), mass (liftOdd j a b c d) = (q:ℤ) := by
    have decomp : ∃ (a : ℤ) (r : ℕ), (r%4=1 ∨ r%4=2) ∧
        (q:ℤ)=(1+4*a)^2+4*(r:ℤ) := by
      have cases : q%16=1 ∨ q%16=5 ∨ q%16=9 ∨ q%16=13 := by omega
      rcases cases with h|h|h|h
      · refine ⟨-1,(q-9)/4,Or.inr (by omega),?_⟩; norm_num; omega
      · refine ⟨0,(q-1)/4,Or.inl (by omega),?_⟩; norm_num; omega
      · refine ⟨0,(q-1)/4,Or.inr (by omega),?_⟩; norm_num; omega
      · refine ⟨-1,(q-9)/4,Or.inl (by omega),?_⟩; norm_num; omega
    obtain ⟨a,r,rem,E⟩ := decomp
    obtain ⟨b,c,d,hb,hd,sum⟩ := mixed_triple r rem
    let j := decide (c%2=1)
    refine ⟨j,a,((b:ℤ)-1)/2,(c:ℤ)/2,(d:ℤ)/2,?_⟩
    have B : 2+4*(((b:ℤ)-1)/2)=2*b := by omega
    have D : 4*((d:ℤ)/2)=2*d := by omega
    have C : (if j then 2 else 0)+4*((c:ℤ)/2)=2*c := by dsimp [j]; split <;> simp_all <;> omega
    dsimp only [liftOdd,mass]
    rw [B,C,D]
    have S : (b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2=(r:ℤ) := by exact_mod_cast sum
    linarith [E,S]

  let v : V ℤ := (x,y,z)
  let down := ZMod.castHom (by decide : 4∣8) (ZMod 4)
  let starts (a b c : ZMod 8) := side (down a) (down b) (down c)
  letI (a b c : ZMod 8) : Decidable (starts a b c) := by dsimp [starts,side]; infer_instance
  have how : starts x y z ↔ q%4=1 := by simpa only [starts,map_intCast] using sel
  have rem : (n:ZMod 8)=1 := (ZMod.natCast_eq_natCast_iff' n 1 8).mpr (by simpa using hn)
  have cls : len ((x:ZMod 8),(y:ZMod 8),(z:ZMod 8))=1 := by
    rw [←rem]; dsimp [len]; simpa using congrArg (fun a : ℤ => (a:ZMod 8)) norm
  have vlen : len v = (n:ℤ) := norm
  by_cases hq : q%4=3
  · have tab : ∀ j : Bool, ∀ x y z : ZMod 8, len (x,y,z)=1 → ¬ starts x y z →
        ∃ k : Fin 4, ready (move k (core j) (x,y,z)) := by decide
    obtain ⟨j,s,t,u,hm⟩ := factor q hq
    obtain ⟨k,H⟩ := tab j x y z cls (fun h => by have := how.mp h; omega)
    let A := liftQ j s t u
    have done : ready (rz (move k A v)) := by
      rw [cast_move,residue_move];exact H
    obtain ⟨w,a,b,o⟩ := extract done
    rw [size_move,hm,vlen] at o
    exact ⟨w,a,b,o⟩
  · have tab : ∀ j : Bool, ∀ x y z : ZMod 8, len (x,y,z)=1 → starts x y z →
        ∃ k : Fin 3, ready (alt k (coreOdd j) (x,y,z)) := by decide
    obtain ⟨j,a,b,c,d,hm⟩ := odd_factor q gt (by omega)
    obtain ⟨k,H⟩ := tab j x y z cls (how.mpr (by omega))
    let A := liftOdd j a b c d
    have done : ready (rz (alt k A v)) := by
      rw [cast_alt,residue_alt];exact H
    obtain ⟨w,a',b',o⟩ := extract done
    rw [size_alt,hm,vlen] at o
    exact ⟨w,a',b',o⟩
end SunNewFactor

namespace SunSquareFactor

/-- If n is 1 modulo 8 and has no two-square representation, a single
nontrivial square divisor of n-16 suffices for Sun's representation with x=4. -/
theorem nonsquarefree_difference (n : ℕ) (big : 16<n) (h8 : n%8=1) (h : ¬Squarefree (n-16))
    (noSum : ¬ ∃ w x : ℤ, x≠0 ∧ (n:ℤ)=w^2+x^2) :
    ∃ w y z : ℤ, (n:ℤ)=w^2+4^2*(1+2*y^2+2*z^2) := by
  classical
  have div : ∃ q : ℕ, q*q ∣ n-16 ∧ q≠1 := by
    by_contra! allunit
    apply h
    intro q hd
    exact Nat.isUnit_iff.mpr (allunit q hd)
  obtain ⟨q,⟨r,hr⟩,hne⟩ := div
  have gt : 1<q := by
    by_cases q=0
    · subst q; simp at hr; omega
    · omega
  have eqn : n=16+q*q*r := by omega
  have odd : q%2=1 := by
    by_contra! even
    have qq : 2∣q := by omega
    have : 2 ∣ n-16 := hr ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left qq q) r
    omega
  have eq8 : (q:ZMod 8)*(q:ZMod 8)*r=1 := by
    have z := congrArg (fun a : ℕ => (a:ZMod 8)) eqn
    push_cast at z
    have rr : (n:ZMod 8)=1 := (ZMod.natCast_eq_natCast_iff' n 1 8).mpr (by simpa using h8)
    simpa only [rr,show (16:ZMod 8)=0 by decide,zero_add] using z.symm
  have t8 : ∀ i j : ZMod 8, i*i*j=1 → j=1 := by decide
  have r8 : r%8=1 := (ZMod.natCast_eq_natCast_iff' r 1 8).mp (t8 _ _ eq8)
  obtain ⟨x,y,z,norm,sel⟩ := choose_triple q r n eqn r8 noSum
  obtain ⟨w,a,b,rep⟩ := SunNewFactor.select_square q r gt odd r8 x y z norm sel
  have eqz : (n:ℤ)=16+q*q*(r:ℤ) := by exact_mod_cast eqn
  exact ⟨w,a,b,by linear_combination eqz+rep⟩
end SunSquareFactor

namespace OMA.R_mo_302465_R1_H2_R2_H1_R1

/-- The remaining class n = 113 modulo 384, with both n and n-16 squarefree. -/
def H1 : Prop := ∀ k : ℕ, Squarefree (384*k+113) → Squarefree (384*k+97) →
    (¬ ∃ w x : ℤ, x≠0 ∧ 384*(k:ℤ)+113=w^2+x^2) →
    ∃ w x y z : ℤ, x≠0 ∧ 384*(k:ℤ)+113=w^2+x^2*(1+2*y^2+2*z^2)

/-- The remaining class n = 369 modulo 384, with both n and n-16 squarefree. -/
def H2 : Prop := ∀ k : ℕ, Squarefree (384*k+369) → Squarefree (384*k+353) →
    (¬ ∃ w x : ℤ, x≠0 ∧ 384*(k:ℤ)+369=w^2+x^2) →
    ∃ w x y z : ℤ, x≠0 ∧ 384*(k:ℤ)+369=w^2+x^2*(1+2*y^2+2*z^2)

theorem main : H1 → H2 → OMA.R_mo_302465_R1_H2_R2.H1 := by
  intro low high n b eq sf noSum _
  by_cases diff : Squarefree (n-16)
  · let k := b/3
    have split : b=3*k ∨ b=3*k+1 ∨ b=3*k+2 := by dsimp [k];omega
    rcases split with e|e|e
    · have ne : n=384*k+113 := by omega
      have eqz : (n:ℤ)=384*(k:ℤ)+113 := by exact_mod_cast ne
      rw [ne] at sf diff
      rw [eqz] at noSum ⊢
      exact low k sf (by rwa [show 384*k+113-16=384*k+97 by omega] at diff) noSum
    · obtain ⟨w,y,z,rep⟩ := SunFixedThree.progression (8*k+4)
      have ne : (n:ℤ)=48*(8*(k:ℤ)+4)+49 := by omega
      exact ⟨w,3,y,z,by decide,by push_cast at rep; linarith⟩
    · have ne : n=384*k+369 := by omega
      have eqz : (n:ℤ)=384*(k:ℤ)+369 := by exact_mod_cast ne
      rw [ne] at sf diff
      rw [eqz] at noSum ⊢
      exact high k sf (by rwa [show 384*k+369-16=384*k+353 by omega] at diff) noSum
  · obtain ⟨w,y,z,rep⟩ := SunSquareFactor.nonsquarefree_difference n (by omega) (by omega) diff noSum
    exact ⟨w,4,y,z,by decide,rep⟩

end OMA.R_mo_302465_R1_H2_R2_H1_R1
