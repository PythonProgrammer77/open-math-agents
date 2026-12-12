import Mathlib
import OMAStatements.S_oeis_a245688


namespace FibonacciNorm
open OMA.S_oeis_a245688
def F (n : ℕ) : ℤ := Nat.fib n
def L (n : ℕ) : ℤ := lucas n

theorem F2 (n : ℕ) : F (n+2)=F n+F (n+1) := by simp [F,Nat.fib_add_two]
theorem L2 (n : ℕ) : L (n+2)=L n+L (n+1) := by simp [L,lucas,add_comm]

theorem lucas_fib (n : ℕ) : L n=2*F (n+1)-F n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 => rw [L2,h0,h1,show n+2+1=(n+1)+2 by omega,F2 (n+1),F2 n]; ring

def dot (m n : ℕ) := F m*F n+F (m+1)*F (n+1)
def cross (m n : ℕ) := F (m+1)*F n-F m*F (n+1)
def re (m n : ℕ) := F m*F n-F (m+1)*F (n+1)
def im (m n : ℕ) := F (m+1)*F n+F m*F (n+1)
def twist (m n : ℕ) := 2*re m n+im m n

theorem cross_small (m d : ℕ) : cross m (m+d)=(-1:ℤ)^m*F d := by
  induction m with
  | zero => simp [cross,F]
  | succ m ih =>
    have neg : cross (m+1) (m+1+d) = -cross m (m+d) := by
      simp only [cross,show m+1+d=(m+d)+1 by omega,F2]
      ring
    rw [neg,ih,pow_succ]; ring

theorem twist_small (m d : ℕ) : twist m (m+d)=-(-1:ℤ)^m*L d := by
  induction m with
  | zero => simp [twist,re,im,F,lucas_fib]; ring
  | succ m ih =>
    have neg : twist (m+1) (m+1+d) = -twist m (m+d) := by
      simp only [twist,re,im,show m+1+d=(m+d)+1 by omega,F2]
      ring
    rw [neg,ih,pow_succ]; ring

theorem dot_large (m n : ℕ) : dot m n=F (m+n+1) := by
  have ht := Nat.fib_add m n
  simp only [dot,F]
  rw [show m+n+1=m+(n+1) by omega]
  norm_cast
  simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.mul_comm] using ht.symm

theorem twist_large (m n : ℕ) : 2*im m n-re m n=L (m+n+1) := by
  rw [lucas_fib,← dot_large m n,
    show m+n+1+1=(m+1)+n+1 by omega,← dot_large (m+1) n]
  simp only [im,re,dot,F2]
  ring

#print axioms cross_small
#print axioms twist_small
#print axioms dot_large
#print axioms twist_large
end FibonacciNorm
namespace FibonacciNorm

private theorem Lpos (n : ℕ) : 0<L n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 => rw [L2]; omega

private theorem Fnonneg (n : ℕ) : 0≤F n := by simp [F]

theorem addL (r d : ℕ) : L (r+d+1)=F r*L d+F (r+1)*L (d+1) := by
  induction r using Nat.twoStepInduction with
  | zero => simp [F]
  | one => rw [show 1+d+1=d+2 by omega,L2]; simp [F]
  | more r h0 h1 =>
    rw [show r+2+d+1=(r+d+1)+2 by omega,L2,h0,show r+d+1+1=r+1+d+1 by omega,h1,
      show r+2+1=(r+1)+2 by omega,F2 (r+1),F2 r]
    ring

theorem coordinate_bound {a b B : ℤ} (minB : 13≤B) (small : a^2+b^2<B) :
    |a+2*b|≤B-6 := by
  by_contra! high
  have pos : 0≤B-5 := by omega
  have le : B-5 ≤ |a+2*b| := by omega
  have sq := mul_self_le_mul_self pos le
  have sqabs : |a+2*b| * |a+2*b|=(a+2*b)^2 := by rw [←sq_abs (a+2*b)]; ring
  rw [sqabs] at sq
  nlinarith [sq_nonneg (2*a-b),mul_nonneg (show 0≤B-13 by omega) (show 0≤B-2 by omega),
    show a^2+b^2+1≤B by omega]

theorem dominant {c v S T B e : ℤ} (td : 1≤T) (sb : B*T≤S) (big : 6≤B)
    (vb : |v|≤B-6) (unit : |e|≤5) (eq : c*S+v*T=e) : c=0 := by
  by_contra nonzero
  have cpos : 1≤ |c| := by have := abs_pos.mpr nonzero; omega
  have spos : 0≤S := le_trans (mul_nonneg (by omega) (by omega)) sb
  have high : S ≤ |c*S| := by rw [abs_mul,abs_of_nonneg spos]; nlinarith [mul_nonneg (show 0≤ |c| - 1 by omega) spos]
  have bound : |c*S| ≤ |e| + |v| * T := by
    rw [show c*S=e+(-(v*T)) by linarith]
    simpa [abs_mul,abs_of_nonneg (show 0≤T by omega)] using abs_add_le e (-(v*T))
  nlinarith [mul_le_mul_of_nonneg_right vb (show 0≤T by omega)]

theorem Lbound (m d : ℕ) (dp : 0<d) : F (2*m+1)*L d ≤ L (m+(m+d)+1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt dp)
  rw [show m+(m+(t+1))+1=2*m+(t+1)+1 by omega,addL]
  have mon : L (t+1)≤L (t+1+1) := by rw [L2]; have:=Lpos t; omega
  nlinarith [mul_le_mul_of_nonneg_left mon (Fnonneg (2*m+1)),mul_nonneg (Fnonneg (2*m)) (Lpos (t+1)).le]

/-- If the two larger factors use their canonical Gaussian factors, and their
orientations agree, a unit imaginary coordinate forces the remaining norm to
be five and the larger indices to differ by two. -/
theorem same_pair {m d : ℕ} {a b e : ℤ} (dp : 0<d) (minB : 13≤F (2*m+1))
    (small : a^2+b^2<F (2*m+1)) (unit : |e|=1)
    (coord : a*im m (m+d)+b*re m (m+d)=e) :
    a^2+b^2=5 ∧ d=1 := by
  let sg:= -(-1:ℤ)^m
  have one : |sg|=1 := by simp [sg,abs_pow]
  have lo := twist_small m d
  change 2*re m (m+d)+im m (m+d)=sg*L d at lo
  have hi := twist_large m (m+d)
  have eq : (2*a-b)*L (m+(m+d)+1)+((a+2*b)*sg)*L d=5*e := by
    linear_combination 5*coord-(2*a-b)*hi-(a+2*b)*lo
  have absent := dominant (show 1≤L d by have:=Lpos d; omega) (Lbound m d dp) (by omega : 6≤F (2*m+1))
    (show |(a+2*b)*sg|≤F (2*m+1)-6 by rw [abs_mul,one,mul_one]; exact coordinate_bound minB small)
    (show |5*e|≤5 by rw [abs_mul,unit]; decide) eq
  have e1 : a*(sg*L d)=e := by rw [←lo]; linear_combination coord+re m (m+d)*absent
  have abse := congrArg abs e1
  simp only [abs_mul,one,one_mul,abs_of_pos (Lpos d),unit] at abse
  have ap : 0< |a| := by by_contra! h; have zz : |a|=0 := le_antisymm h (abs_nonneg _); rw [zz,zero_mul] at abse; omega
  have ld := Lpos d
  have la : L d=1 := by nlinarith [mul_nonneg (show 0≤ |a| - 1 by omega) ld.le]
  rw [la,mul_one] at abse
  have di : d=1 := by
    by_contra! no
    obtain ⟨t,ht⟩ : ∃ t:ℕ, d=t+2 := ⟨d-2,by omega⟩
    rw [ht,L2] at la; have:=Lpos t; have:=Lpos (t+1); omega
  refine ⟨?_,di⟩
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h] at abse
    have bb : b=2 := by omega
    norm_num [abse,bb]
  · rw [abs_of_nonpos h] at abse
    have aa : a= -1 := by omega
    have bb : b= -2 := by omega
    norm_num [aa,bb]

theorem opposite_pair {m d : ℕ} {a b e : ℤ} (dp : 0<d)
    (minB : 13≤F (2*m+1)) (lower : 1<a^2+b^2) (small : a^2+b^2<F (2*m+1))
    (unit : |e|=1) (coord : b*dot m (m+d)+a*cross m (m+d)=e) : False := by
  let sg:=(-1:ℤ)^m
  have one : |sg|=1 := by simp [sg,abs_pow]
  have dp' : 1≤F d := by
    have := Nat.fib_pos.mpr dp
    change 1≤(Nat.fib d : ℤ)
    omega
  have bound : F (2*m+1)*F d ≤ F (m+(m+d)+1) := by
    rw [show m+(m+d)+1=2*m+d+1 by omega,← dot_large]
    have mono : F d ≤ F (d+1) := by unfold F; exact_mod_cast Nat.fib_le_fib_succ (n:=d)
    dsimp [dot]
    nlinarith [mul_nonneg (Fnonneg (2*m)) (Fnonneg d),mul_le_mul_of_nonneg_left mono (Fnonneg (2*m+1))]
  have ab : |a| ≤ F (2*m+1)-6 := by
    have t := coordinate_bound (a:=a) (b:=0) minB (by nlinarith [sq_nonneg b])
    simpa using t
  rw [dot_large,cross_small] at coord
  have eq : b*F (m+(m+d)+1)+(a*sg)*F d=e := by simpa [sg,mul_assoc] using coord
  have zero := dominant dp' bound (by omega : 6≤F (2*m+1))
    (show |a*sg|≤F (2*m+1)-6 by rw [abs_mul,one,mul_one]; exact ab) (by omega : |e|≤5) eq
  rw [zero,zero_mul,zero_add] at eq
  have ah := congrArg abs eq
  simp only [abs_mul,one,mul_one,abs_of_nonneg (Fnonneg d),unit] at ah
  have le := mul_le_mul_of_nonneg_left dp' (abs_nonneg a)
  rw [mul_one] at le
  rw [zero] at lower
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h] at ah le
    have lim : a≤1 := by omega
    interval_cases a <;> norm_num at lower
  · rw [abs_of_nonpos h] at ah le
    have lim : -1≤a := by omega
    interval_cases a <;> norm_num at lower

#print axioms opposite_pair
#print axioms same_pair
end FibonacciNorm
namespace FibonacciNorm

abbrev G := GaussianInt
def gauss (a b : ℤ) : G := ⟨a,b⟩
def z (m : ℕ) : G := gauss (F m) (F (m+1))

theorem norm_gauss (a b : ℤ) : (gauss a b).norm=a^2+b^2 := by
  change a*a-(-1)*b*b=_
  ring

theorem norm_z (m : ℕ) : (z m).norm=F (2*m+1) := by
  rw [z,norm_gauss,show 2*m+1=m+m+1 by omega,←dot_large]
  dsimp [dot]
  ring

theorem gauss_prime {g : G} {p : ℕ} (prime : p.Prime) (nm : g.norm=p) : Prime g := by
  have na : g.norm.natAbs=p := by rw [nm]; simp
  apply irreducible_iff_prime.mp
  constructor
  · intro u
    exact prime.ne_one (na ▸ Zsqrtd.norm_eq_one_iff.mpr u)
  · intro a b eq
    have prod : a.norm.natAbs*b.norm.natAbs=p := by
      rw [←Int.natAbs_mul,←Zsqrtd.norm_mul,←eq,na]
    have div : a.norm.natAbs ∣ p := ⟨b.norm.natAbs,prod.symm⟩
    rcases prime.eq_one_or_self_of_dvd _ div with h|h
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h)
    · rw [h] at prod
      have b1 := Nat.eq_of_mul_eq_mul_left prime.pos (show p*b.norm.natAbs=p*1 by simpa using prod)
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp b1)

theorem peel {g Z : G} {p : ℕ} {K : ℤ} (prime : p.Prime) (ng : g.norm=p)
    (nZ : Z.norm=(p:ℤ)*K) : ∃ w : G, w.norm=K ∧ (Z=g*w ∨ Z=star g*w) := by
  have div : g.norm ∣ Z.norm := ⟨K,by rw [ng,nZ]⟩
  have castdiv : (g.norm:G) ∣ (Z.norm:G) := map_dvd (Int.castRingHom G) div
  rw [Zsqrtd.norm_eq_mul_conj,Zsqrtd.norm_eq_mul_conj] at castdiv
  have fac := (gauss_prime prime ng).dvd_mul.mp ((dvd_mul_right g (star g)).trans castdiv)
  have oriented : g ∣ Z ∨ star g ∣ Z := by
    rcases fac with h|h
    · exact Or.inl h
    · obtain ⟨u,hu⟩:=h
      exact Or.inr ⟨star u,by simpa [mul_comm] using congrArg star hu⟩
  have cancel (x w : G) (nx : x.norm=p) (e : Z=x*w) : w.norm=K := by
    rw [e,Zsqrtd.norm_mul,nx] at nZ
    exact mul_left_cancel₀ (by exact_mod_cast prime.ne_zero : (p:ℤ)≠0) nZ
  rcases oriented with ⟨w,h⟩|⟨w,h⟩
  · exact ⟨w,cancel g w ng h,Or.inl h⟩
  · exact ⟨w,cancel (star g) w (by simpa using ng) h,Or.inr h⟩

#print axioms norm_z
#print axioms gauss_prime
#print axioms peel
end FibonacciNorm
namespace FibonacciNorm
open OMA.S_oeis_a245688

theorem pair_norm (m n : ℕ) : F (2*m+1)*F (2*n+1)=re m n ^ 2+im m n ^ 2 := by
  rw [show 2*m+1=m+m+1 by omega,show 2*n+1=n+n+1 by omega,←dot_large m m,←dot_large n n]
  simp only [dot,re,im]
  ring

theorem five_norm (m d : ℕ) : 5*(F (2*m+1)*F (2*(m+d)+1))=
    L (m+(m+d)+1)^2+L d^2 := by
  calc
    _ = (2*im m (m+d)-re m (m+d))^2+(twist m (m+d))^2 := by
      rw [pair_norm]; dsimp [twist]; ring
    _ = _ := by
      rw [twist_large,twist_small,mul_pow,neg_sq,←pow_mul,Nat.mul_comm m 2,pow_mul]
      norm_num

private theorem canonical_class {Z W w : G} {m d : ℕ}
    (first : Z=z m*W ∨ Z=star (z m)*W)
    (second : W=z (m+d)*w ∨ W=star (z (m+d))*w)
    (small : w.re^2+w.im^2<F (2*m+1)) (gt : 1<w.re^2+w.im^2)
    (u : |Z.im|=1) (dp : 0<d) (big : 13≤F (2*m+1)) :
    w.re^2+w.im^2=5 ∧ d=1 := by
  rcases first with hf|hf <;> rcases second with hs|hs
  · apply same_pair dp big small u
    rw [hf,hs]; simp [z,gauss,im,re]; ring
  · exfalso
    apply opposite_pair dp big gt small u
    rw [hf,hs]; simp [z,gauss,cross,dot]; ring
  · exfalso
    apply opposite_pair (a:= -w.re) (b:=w.im) dp big (by simpa using gt)
      (by simpa using small) u
    rw [hf,hs]; simp [z,gauss,cross,dot]; ring
  · have eq : (-w.re)^2+w.im^2=5 ∧ d=1 := by
      apply same_pair dp big (by simpa using small) u
      rw [hf,hs]; simp [z,gauss,im,re]; ring
    simpa using eq

/-- The other factor A may be arbitrary. If the two larger Fibonacci values
are primes at these odd indices, the only possibility is the Lucas family. -/
theorem two_prime_factors {N A m d : ℕ} (lower : 1<A) (dp : 0<d)
    (minB : 13≤Nat.fib (2*m+1)) (smaller : A<Nat.fib (2*m+1))
    (p : (Nat.fib (2*m+1)).Prime) (q : (Nat.fib (2*(m+d)+1)).Prime)
    (product : N^2+1=A*Nat.fib (2*m+1)*Nat.fib (2*(m+d)+1)) :
    A=5 ∧ d=1 ∧ N=lucas (2*(m+1)) := by
  let Z:=gauss N 1
  have normZ : Z.norm=F (2*m+1)*(F (2*(m+d)+1)*A) := by
    rw [show Z.norm=(N:ℤ)^2+1^2 from norm_gauss ..,one_pow]
    have eq : (N:ℤ)^2+1=(A:ℤ)*F (2*m+1)*F (2*(m+d)+1) := by unfold F; exact_mod_cast product
    rw [eq]; ring
  obtain ⟨W,nw,o₁⟩:=peel p (norm_z m) normZ
  obtain ⟨w,normw,o₂⟩:=peel q (norm_z (m+d)) nw
  have wn : w.re^2+w.im^2=(A:ℤ) := (norm_gauss w.re w.im).symm.trans normw
  have B : (A:ℤ)<F (2*m+1) := by unfold F; exact_mod_cast smaller
  have big : 13≤F (2*m+1) := by unfold F; exact_mod_cast minB
  obtain ⟨a5,d1⟩:=canonical_class o₁ o₂ (wn ▸ B) (wn ▸ (by exact_mod_cast lower))
    (by change |(1:ℤ)|=1; decide) dp big
  have av : A=5 := by rw [wn] at a5; exact_mod_cast a5
  refine ⟨av,d1,?_⟩
  subst d
  have eq := five_norm m 1
  have l1 : L 1=1 := by decide
  rw [show m+(m+1)+1=2*(m+1) by omega,l1] at eq
  have np : (N:ℤ)^2+1=5*(F (2*m+1)*F (2*(m+1)+1)) := by
    subst A; unfold F; rw [←mul_assoc]; exact_mod_cast product
  have zp : 0≤L (2*(m+1)) := by unfold L; positivity
  have zn : 0≤(N:ℤ) := by positivity
  have out : (N:ℤ)=L (2*(m+1)) := by nlinarith
  unfold L at out
  exact_mod_cast out

#print axioms two_prime_factors
end FibonacciNorm
namespace FibonacciNorm
open OMA.S_oeis_a245688

private theorem odd_prime_index {j : ℕ} (p : (Nat.fib j).Prime) (h : 5≤Nat.fib j) :
    ∃m, j=2*m+1 := by
  by_cases odd : j%2=1
  · exact ⟨j/2,by omega⟩
  obtain ⟨t,rfl⟩ : ∃t,j=2*t := ⟨j/2,by omega⟩
  have ht : 3≤t := by
    by_contra! tiny
    interval_cases t <;> contradiction
  have fd : Nat.fib t ∣ Nat.fib (2*t) := Nat.fib_dvd _ _ (show t ∣ 2*t from dvd_mul_left t 2)
  have lo : 2≤Nat.fib t := (show 2=Nat.fib 3 by decide) ▸ Nat.fib_mono ht
  have hi : Nat.fib t < Nat.fib (2*t) := (Nat.fib_lt_fib (by omega)).mpr (by omega)
  rcases p.eq_one_or_self_of_dvd _ fd with h|h <;> omega

private theorem ten_coordinates {a b x y : ℤ} (q : a^2+b^2=10)
    (low : 2≤x) (order : x≤y) (high : y≤2*x) : x*b+y*a≠1 := by
  have range (r t : ℤ) (s : r^2+t^2=10) : -3≤r ∧ r≤3 := by
    constructor
    · by_contra! h
      nlinarith [sq_nonneg t, mul_nonneg (show 0≤ -r-4 by omega) (show 0≤ -r+4 by omega)]
    · by_contra! h
      nlinarith [sq_nonneg t, mul_nonneg (show 0≤ r-4 by omega) (show 0≤ r+4 by omega)]
  obtain ⟨alo,ahi⟩:=range a b q
  obtain ⟨blo,bhi⟩:=range b a (by linarith)
  interval_cases a <;> interval_cases b <;> norm_num at q <;> simp_all <;> omega

private theorem no_ten {N k : ℕ} (big : 5<Nat.fib (2*k+1))
    (p : (Nat.fib (2*k+1)).Prime) (prod : N^2+1=10*Nat.fib (2*k+1)) : False := by
  have hk : 3≤k := by
    by_contra! small
    interval_cases k <;> contradiction
  let Z:=gauss N 1
  have nZ : Z.norm=F (2*k+1)*10 := by
    rw [show Z.norm=(N:ℤ)^2+1^2 from norm_gauss ..,one_pow,mul_comm]
    unfold F
    exact_mod_cast prod
  obtain ⟨w,nw,alt⟩:=peel p (norm_z k) nZ
  have normw : w.re^2+w.im^2=10 := (norm_gauss w.re w.im).symm.trans nw
  have xlo : 2≤F k := by
    unfold F; exact_mod_cast (show 2≤Nat.fib k from (show Nat.fib 3=2 by decide) ▸ Nat.fib_mono hk)
  have up : F k≤F (k+1) := by unfold F; exact_mod_cast Nat.fib_le_fib_succ
  have up2 : F (k+1)≤2*F k := by
    obtain ⟨t,rfl⟩ : ∃t,k=t+1 := ⟨k-1,by omega⟩
    rw [show t+1+1=t+2 by omega,F2]
    have le : F t≤F (t+1) := by unfold F; exact_mod_cast Nat.fib_le_fib_succ
    omega
  rcases alt with h|h
  · exact ten_coordinates normw xlo up up2 (by simpa [Z,gauss,z,add_comm] using (congrArg Zsqrtd.im h).symm)
  · apply ten_coordinates (a:= -w.re) (b:=w.im) (by simpa using normw) xlo up up2
    have hh:= (congrArg Zsqrtd.im h).symm
    simp [Z,gauss,z] at hh
    linear_combination hh

private theorem small_dvd (n : ℕ) : ¬3 ∣ n^2+1 ∧ ¬4 ∣ n^2+1 := by
  constructor
  · rintro ⟨x,h⟩
    have e:=congrArg (fun t:ℕ => (t:ZMod 3)) h
    push_cast at e
    rw [show (3:ZMod 3)=0 by decide,zero_mul] at e
    exact (show ∀ v:ZMod 3, v^2+1≠0 by decide) (n:ZMod 3) e
  · rintro ⟨x,h⟩
    have e:=congrArg (fun t:ℕ => (t:ZMod 4)) h
    push_cast at e
    rw [show (4:ZMod 4)=0 by decide,zero_mul] at e
    exact (show ∀ v:ZMod 4, v^2+1≠0 by decide) (n:ZMod 4) e

/-- For all prime Fibonacci values B<C and every 1<A<B, a square plus one
equal to ABC belongs to the Lucas family and forces the two indices to be two apart. -/
theorem all_two_largest_prime {N A j k : ℕ} (one : 1<A) (ab : A<Nat.fib j)
    (bc : Nat.fib j<Nat.fib k) (p : (Nat.fib j).Prime) (q : (Nat.fib k).Prime)
    (prod : N^2+1=A*Nat.fib j*Nat.fib k) :
    A=5 ∧ k=j+2 ∧ N=lucas (j+1) ∧ ∃t, N=lucas (2*t) := by
  by_cases large : 13≤Nat.fib j
  · obtain ⟨m,rfl⟩:=odd_prime_index p (by omega)
    obtain ⟨t,rfl⟩:=odd_prime_index q (by omega)
    have lt : m<t := by
      by_contra! h
      have := Nat.fib_mono (show 2*t+1≤2*m+1 by omega)
      omega
    obtain ⟨d,hd⟩ : ∃d,t=m+d := ⟨t-m,by omega⟩
    subst t
    obtain ⟨ha,hd,hn⟩:=two_prime_factors one (by omega) large ab p q prod
    exact ⟨ha,by omega,by convert hn using 2; omega,m+1,hn⟩
  have sj : j≤6 := by
    by_contra! hj
    have h:=Nat.fib_mono (show 7≤j by omega)
    have : Nat.fib 7=13 := by decide
    omega
  have bs : Nat.fib j=3 ∨ Nat.fib j=5 := by
    interval_cases j <;> norm_num [Nat.fib_add_two,Nat.prime_def_lt] at * <;> try omega
  have ⟨no3,no4⟩:= small_dvd N
  rcases bs with b|b
  · exfalso; apply no3; rw [prod,b]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rw [b] at ab bc prod
  have other : A=2 ∨ A=3 ∨ A=4 := by omega
  rcases other with rfl|rfl|rfl
  · exfalso
    obtain ⟨t,rfl⟩:=odd_prime_index q (by omega)
    exact no_ten bc q (by simpa using prod)
  · exfalso; apply no3; rw [prod]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exfalso; apply no4; rw [prod]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

#print axioms all_two_largest_prime
end FibonacciNorm
namespace FibonacciNorm

/-- At an odd prime power the two square roots of -1 are negatives of one another. -/
theorem root_sign {p : ℕ} (prime : p.Prime) (odd : 2<p) (e : ℕ) {N R : ℤ}
    (hn : (p:ℤ)^(e+1) ∣ N^2+1) (hr : (p:ℤ)^(e+1) ∣ R^2+1) :
    (p:ℤ)^(e+1) ∣ N-R ∨ (p:ℤ)^(e+1) ∣ N+R := by
  have hp := Nat.prime_iff_prime_int.mp prime
  have both : (p:ℤ)^(e+1) ∣ (N-R)*(N+R) := by
    rw [show (N-R)*(N+R)=(N^2+1)-(R^2+1) by ring]; exact dvd_sub hn hr
  by_cases a : (p:ℤ) ∣ N-R
  · left
    apply hp.pow_dvd_of_dvd_mul_right _ _ both
    intro b
    have h2r : (p:ℤ) ∣ 2*R := by rw [show 2*R=(N+R)-(N-R) by ring]; exact dvd_sub b a
    have no2 : ¬(p:ℤ) ∣ 2 := by intro ev; have := Int.le_of_dvd (by decide : (0:ℤ)<2) ev; omega
    have rd := (hp.dvd_mul.mp h2r).resolve_left no2
    have sub := dvd_sub ((dvd_pow_self (p:ℤ) (by omega : e+1≠0)).trans hr) (rd.pow (by decide : 2≠0))
    exact hp.not_dvd_one (by simpa using sub)
  · exact Or.inr (hp.pow_dvd_of_dvd_mul_left _ a both)

/-- The same sign is forced when the modulus has a single factor of two. -/
theorem root_sign_twice {p : ℕ} (prime : p.Prime) (odd : 2<p) (e : ℕ) {N R : ℤ}
    (hn : 2*(p:ℤ)^(e+1) ∣ N^2+1) (hr : 2*(p:ℤ)^(e+1) ∣ R^2+1) :
    2*(p:ℤ)^(e+1) ∣ N-R ∨ 2*(p:ℤ)^(e+1) ∣ N+R := by
  have hN := (dvd_mul_right (2:ℤ) ((p:ℤ)^(e+1))).trans hn
  have hR := (dvd_mul_right (2:ℤ) ((p:ℤ)^(e+1))).trans hr
  have oddN : Odd N := by
    rcases Int.even_or_odd N with ⟨a,ha⟩|h
    · obtain ⟨b,hb⟩:=hN
      rw [ha] at hb
      ring_nf at hb
      omega
    · exact h
  have oddR : Odd R := by
    rcases Int.even_or_odd R with ⟨a,ha⟩|h
    · obtain ⟨b,hb⟩:=hR
      rw [ha] at hb
      ring_nf at hb
      omega
    · exact h
  have cp : IsCoprime (2:ℤ) ((p:ℤ)^(e+1)) := by
    have cop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (prime.odd_of_ne_two (by omega))
    exact (Nat.isCoprime_iff_coprime.mpr cop).pow_right
  rcases root_sign prime odd e ((dvd_mul_left _ _).trans hn) ((dvd_mul_left _ _).trans hr) with a|a
  · exact Or.inl (cp.mul_dvd ((even_iff_two_dvd).mp (oddN.sub_odd oddR)) a)
  · exact Or.inr (cp.mul_dvd ((even_iff_two_dvd).mp (oddN.add_odd oddR)) a)

theorem catalan_gap (m : ℕ) :
    F (2*m+3)^2+1=F (2*m+5)*F (2*m+1) := by
  have h:=Int.fib_add_sq_sub_fib_mul_fib_add_two_mul ((2*m+1:ℕ):ℤ) 2
  rw [show ((2*m+1:ℕ):ℤ)+2=((2*m+3:ℕ):ℤ) by push_cast; ring,
      show ((2*m+1:ℕ):ℤ)+2*2=((2*m+5:ℕ):ℤ) by push_cast; ring] at h
  simp only [Int.fib_natCast,Int.natAbs_natCast,pow_succ,pow_mul] at h
  norm_num [pow_mul] at h
  unfold F
  nlinarith

/-- A sharp lower bound on a square root of -1 for an odd Fibonacci modulus
whose odd part is a prime power. The lower bound is attained by the Catalan identity. -/
theorem fibonacci_root_lower {m p N M : ℕ} (prime : p.Prime) (odd : 2<p) (e : ℕ)
    (shape : Nat.fib (2*m+5)=p^(e+1) ∨ Nat.fib (2*m+5)=2*p^(e+1))
    (prod : N^2+1=M*Nat.fib (2*m+5)) :
    Nat.fib (2*m+3)≤N ∧ Nat.fib (2*m+1)≤M := by
  let C:=F (2*m+5)
  let R:=F (2*m+3)
  have cat : R^2+1=C*F (2*m+1) := catalan_gap m
  have cp : 0<C := by dsimp [C,F]; exact_mod_cast Nat.fib_pos.mpr (by omega : 0<2*m+5)
  have rp : 0<R := by dsimp [R,F]; exact_mod_cast Nat.fib_pos.mpr (by omega : 0<2*m+3)
  have rz : 2*R≤C := by
    dsimp [C,R]
    rw [show 2*m+5=(2*m+3)+2 by omega,F2 (2*m+3)]
    have mono : F (2*m+3)≤F (2*m+3+1) := by unfold F; exact_mod_cast Nat.fib_le_fib_succ
    omega
  have eq : (N:ℤ)^2+1=C*M := by dsimp [C,F]; rw [mul_comm]; exact_mod_cast prod
  have ndiv : C ∣ (N:ℤ)^2+1 := ⟨M,eq⟩
  have rdiv : C ∣ R^2+1 := ⟨_,cat⟩
  have sign : C ∣ (N:ℤ)-R ∨ C ∣ (N:ℤ)+R := by
    rcases shape with h|h
    · have cv : C=(p:ℤ)^(e+1) := by dsimp [C,F]; exact_mod_cast h
      rw [cv] at ndiv rdiv ⊢; exact root_sign prime odd e ndiv rdiv
    · have cv : C=2*(p:ℤ)^(e+1) := by dsimp [C,F]; exact_mod_cast h
      rw [cv] at ndiv rdiv ⊢; exact root_sign_twice prime odd e ndiv rdiv
  have nn : 0≤(N:ℤ) := by positivity
  have near : R≤N := by
    by_contra! no
    rcases sign with h|h
    · have h' : C ∣ R-(N:ℤ) := by simpa using dvd_neg.mpr h
      have := Int.le_of_dvd (by omega : 0<R-(N:ℤ)) h'
      omega
    · have := Int.le_of_dvd (by omega : 0<(N:ℤ)+R) h
      omega
  have qle : F (2*m+1)≤M := by
    have le:=sq_le_sq' (by omega : - (N:ℤ)≤R) near
    exact le_of_mul_le_mul_left (show C*F (2*m+1)≤C*M by linarith) cp
  dsimp [R,F] at near
  unfold F at qle
  exact ⟨by exact_mod_cast near,by exact_mod_cast qle⟩

/-- If the two smaller factors have indices i,j and the odd-index largest
Fibonacci number is a prime power or twice an odd prime power, its index is at most i+j+2. -/
theorem largest_index_bound {m p N i j : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j)
    (prime : p.Prime) (odd : 2<p) (e : ℕ)
    (shape : Nat.fib (2*m+5)=p^(e+1) ∨ Nat.fib (2*m+5)=2*p^(e+1))
    (prod : N^2+1=Nat.fib i*Nat.fib j*Nat.fib (2*m+5)) :
    2*m+5 ≤ i+j+2 := by
  have lower:=(fibonacci_root_lower prime odd e shape prod).2
  obtain ⟨a,rfl⟩ : ∃a,i=a+1 := ⟨i-1,by omega⟩
  obtain ⟨b,rfl⟩ : ∃b,j=b+1 := ⟨j-1,by omega⟩
  have up : Nat.fib (a+1)*Nat.fib (b+1)<Nat.fib (a+b+1) := by
    have pos:=Nat.mul_pos (Nat.fib_pos.mpr (by omega : 0<a)) (Nat.fib_pos.mpr (by omega : 0<b))
    rw [Nat.fib_add]
    omega
  by_contra! no
  have h:=Nat.fib_mono (show a+b+1≤2*m+1 by omega)
  omega

#print axioms largest_index_bound
#print axioms fibonacci_root_lower
end FibonacciNorm
namespace FibonacciNorm
open OMA.S_oeis_a245688

private def u : G := gauss 0 1
private def h : G := gauss 1 1
private theorem un : u.norm=1 := by decide
private theorem hn : h.norm=2 := by decide
private theorem hs : star h=h * star u := by decide
private theorem hu : h=star h*u := by decide

private theorem ramified {Z : G} {C : ℤ} (e : Z.norm=2*C) :
    ∃w:G,w.norm=C ∧ Z=h*w := by
  obtain ⟨w,nw,hw⟩:=peel Nat.prime_two hn e
  rcases hw with yes|conj
  · exact ⟨w,nw,yes⟩
  · refine ⟨star u*w,?_,?_⟩
    · simp [Zsqrtd.norm_mul,un,nw]
    · rw [conj,hs,mul_assoc]

def SimpleNorm (B : ℕ) := B.Prime ∨ ∃p:ℕ,p.Prime ∧ B=2*p

/-- The prime of norm two is associated to its conjugate. This allows an
extra factor of two in either rational norm without any coprimality condition. -/
theorem peel_simple {g Z : G} {B : ℕ} {K : ℤ} (s : SimpleNorm B) (ng : g.norm=B)
    (nZ : Z.norm=(B:ℤ)*K) : ∃w:G,w.norm=K ∧ (Z=g*w ∨ Z=star g*w) := by
  rcases s with p|⟨p,prime,rfl⟩
  · exact peel p ng nZ
  have ng' : g.norm=2*(p:ℤ) := by exact_mod_cast ng
  obtain ⟨v,nv,gv⟩:=ramified ng'
  have nz' : Z.norm=2*((p:ℤ)*K) := by push_cast at nZ; rw [nZ]; ring
  obtain ⟨V,nV,ZV⟩:=ramified nz'
  obtain ⟨w,nw,sw⟩:=peel prime nv nV
  rcases sw with yes|conj
  · exact ⟨w,nw,Or.inl (by rw [ZV,yes,gv,mul_assoc])⟩
  · refine ⟨u*w,by simp [Zsqrtd.norm_mul,nw,un],Or.inr ?_⟩
    rw [ZV,conj,gv,star_mul]
    calc
      h*(star v*w) = (star h*u)*(star v*w) := congrArg (·*(star v*w)) hu
      _ = _ := by ac_rfl

theorem two_simple_factors {N A m d : ℕ} (lower : 1<A) (dp : 0<d)
    (minB : 13≤Nat.fib (2*m+1)) (smaller : A<Nat.fib (2*m+1))
    (p : SimpleNorm (Nat.fib (2*m+1))) (q : SimpleNorm (Nat.fib (2*(m+d)+1)))
    (product : N^2+1=A*Nat.fib (2*m+1)*Nat.fib (2*(m+d)+1)) :
    A=5 ∧ d=1 ∧ N=lucas (2*(m+1)) := by
  let Z:=gauss N 1
  have normZ : Z.norm=F (2*m+1)*(F (2*(m+d)+1)*A) := by
    rw [show Z.norm=(N:ℤ)^2+1^2 from norm_gauss ..,one_pow]
    have eq : (N:ℤ)^2+1=(A:ℤ)*F (2*m+1)*F (2*(m+d)+1) := by unfold F; exact_mod_cast product
    rw [eq]; ring
  obtain ⟨W,nw,o₁⟩:=peel_simple p (norm_z m) normZ
  obtain ⟨w,normw,o₂⟩:=peel_simple q (norm_z (m+d)) nw
  have wn : w.re^2+w.im^2=(A:ℤ) := (norm_gauss w.re w.im).symm.trans normw
  have B : (A:ℤ)<F (2*m+1) := by unfold F; exact_mod_cast smaller
  have big : 13≤F (2*m+1) := by unfold F; exact_mod_cast minB
  obtain ⟨a5,d1⟩:=canonical_class o₁ o₂ (wn ▸ B) (wn ▸ (by exact_mod_cast lower))
    (by change |(1:ℤ)|=1; decide) dp big
  have av : A=5 := by rw [wn] at a5; exact_mod_cast a5
  refine ⟨av,d1,?_⟩
  subst d
  have eq := five_norm m 1
  have l1 : L 1=1 := by decide
  rw [show m+(m+1)+1=2*(m+1) by omega,l1] at eq
  have np : (N:ℤ)^2+1=5*(F (2*m+1)*F (2*(m+1)+1)) := by
    subst A; unfold F; rw [←mul_assoc]; exact_mod_cast product
  have zp : 0≤L (2*(m+1)) := by unfold L; positivity
  have zn : 0≤(N:ℤ) := by positivity
  have out : (N:ℤ)=L (2*(m+1)) := by nlinarith
  unfold L at out
  exact_mod_cast out


#print axioms two_simple_factors
end FibonacciNorm

namespace FibonacciNorm
open OMA.S_oeis_a245688
private theorem eight : ¬SimpleNorm 8 := by
  rintro (p|⟨q,p,h⟩)
  · exact (by decide : ¬Nat.Prime 8) p
  · have : q=4 := by omega
    subst q
    exact (by decide : ¬Nat.Prime 4) p

private theorem simple_product {a b : ℕ} (ha : 3≤a) (hb : 3≤b) :
    ¬SimpleNorm (a*b) := by
  rintro (h|⟨p,prime,fact⟩)
  · rcases h.eq_one_or_self_of_dvd a (dvd_mul_right a b) with lo|hi
    · omega
    · nlinarith
  · have div : p ∣ a*b := fact ▸ dvd_mul_left p 2
    rcases prime.dvd_mul.mp div with h|h
    · have le:=Nat.le_of_dvd (by omega) h
      nlinarith [Nat.mul_le_mul le hb]
    · have le:=Nat.le_of_dvd (by omega) h
      nlinarith [Nat.mul_le_mul ha le]

private theorem odd_simple_index {j : ℕ} (s : SimpleNorm (Nat.fib j))
    (big : 5≤Nat.fib j) : ∃m,j=2*m+1 := by
  by_cases h : j%2=1
  · exact ⟨j/2,by omega⟩
  obtain ⟨t,rfl⟩ : ∃t,j=2*t := ⟨j/2,by omega⟩
  by_cases ht : 4≤t
  · exfalso
    have f : 3≤Nat.fib t := (show Nat.fib 4=3 by decide) ▸ Nat.fib_mono ht
    have h := Nat.fib_le_fib_succ (n:=t)
    rw [Nat.fib_two_mul] at s
    exact simple_product f (by omega) s
  · have : t≤3 := by omega
    interval_cases t <;> first | contradiction | exact (eight s).elim

private theorem no_ten_simple {N k : ℕ} (big : 5<Nat.fib (2*k+1))
    (p : SimpleNorm (Nat.fib (2*k+1))) (prod : N^2+1=10*Nat.fib (2*k+1)) : False := by
  have hk : 3≤k := by
    by_contra! small
    interval_cases k <;> contradiction
  let Z:=gauss N 1
  have nZ : Z.norm=F (2*k+1)*10 := by
    rw [show Z.norm=(N:ℤ)^2+1^2 from norm_gauss ..,one_pow,mul_comm]
    unfold F
    exact_mod_cast prod
  obtain ⟨w,nw,alt⟩:=peel_simple p (norm_z k) nZ
  have normw : w.re^2+w.im^2=10 := (norm_gauss w.re w.im).symm.trans nw
  have xlo : 2≤F k := by
    unfold F; exact_mod_cast (show 2≤Nat.fib k from (show Nat.fib 3=2 by decide) ▸ Nat.fib_mono hk)
  have up : F k≤F (k+1) := by unfold F; exact_mod_cast Nat.fib_le_fib_succ
  have up2 : F (k+1)≤2*F k := by
    obtain ⟨t,rfl⟩ : ∃t,k=t+1 := ⟨k-1,by omega⟩
    rw [show t+1+1=t+2 by omega,F2]
    have le : F t≤F (t+1) := by unfold F; exact_mod_cast Nat.fib_le_fib_succ
    omega
  rcases alt with h|h
  · exact ten_coordinates normw xlo up up2 (by simpa [Z,gauss,z,add_comm] using (congrArg Zsqrtd.im h).symm)
  · apply ten_coordinates (a:= -w.re) (b:=w.im) (by simpa using normw) xlo up up2
    have hh:= (congrArg Zsqrtd.im h).symm
    simp [Z,gauss,z] at hh
    linear_combination hh


theorem all_two_largest_simple {N A j k : ℕ} (one : 1<A) (ab : A<Nat.fib j)
    (bc : Nat.fib j<Nat.fib k) (p : SimpleNorm (Nat.fib j)) (q : SimpleNorm (Nat.fib k))
    (prod : N^2+1=A*Nat.fib j*Nat.fib k) :
    A=5 ∧ k=j+2 ∧ N=lucas (j+1) ∧ ∃t, N=lucas (2*t) := by
  by_cases large : 13≤Nat.fib j
  · obtain ⟨m,rfl⟩:=odd_simple_index p (by omega)
    obtain ⟨t,rfl⟩:=odd_simple_index q (by omega)
    have lt : m<t := by
      by_contra! h
      have := Nat.fib_mono (show 2*t+1≤2*m+1 by omega)
      omega
    obtain ⟨d,hd⟩ : ∃d,t=m+d := ⟨t-m,by omega⟩
    subst t
    obtain ⟨ha,hd,hn⟩:=two_simple_factors one (by omega) large ab p q prod
    exact ⟨ha,by omega,by convert hn using 2; omega,m+1,hn⟩
  have sj : j≤6 := by
    by_contra! hj
    have h:=Nat.fib_mono (show 7≤j by omega)
    have : Nat.fib 7=13 := by decide
    omega
  have bs : Nat.fib j=3 ∨ Nat.fib j=5 := by
    interval_cases j <;> first | exact (eight p).elim | decide | (norm_num [Nat.fib_add_two] at ab <;> omega)
  have ⟨no3,no4⟩:= small_dvd N
  rcases bs with b|b
  · exfalso; apply no3; rw [prod,b]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rw [b] at ab bc prod
  have other : A=2 ∨ A=3 ∨ A=4 := by omega
  rcases other with rfl|rfl|rfl
  · exfalso
    obtain ⟨t,rfl⟩:=odd_simple_index q (by omega)
    exact no_ten_simple bc q (by simpa using prod)
  · exfalso; apply no3; rw [prod]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exfalso; apply no4; rw [prod]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _


#print axioms all_two_largest_simple
end FibonacciNorm
