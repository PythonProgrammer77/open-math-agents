import Envelope
namespace SquareSisyphus

private def leader (r : ℕ) : ℤ := [7,3,23,21,17,9,11,19,13,1][r%10]!
def shifts (r : ℕ) : ℕ := [2,4,1,1,1,2,2,1,1,5][r%10]!

private lemma cycle (r : ℕ) :
    1≤leader r ∧ leader r≤23 ∧ 1 ≤ shifts r ∧
      leader (r+1)=(2:ℤ)^(shifts r)*leader r-25 := by
  unfold leader shifts
  rw [show (r+1)%10=(r%10+1)%10 by omega]
  generalize hv : r%10=v
  have h : v<10 := by omega
  interval_cases v <;> decide

private def lin : ℕ → ℤ
  | 0 => -20
  | r+1 => 2^(shifts r)*lin r-(20-80*(r+1:ℤ))
private def con : ℕ → ℤ
  | 0 => -1
  | r+1 => 2^(shifts r)*con r-(8*(r+1:ℤ)^2-4*(r+1:ℤ)+1)

def pathValue (r : ℕ) (t : ℤ) : ℤ := 8*leader r*t^2+lin r*t+con r
def incZ (k : ℤ) := 8*k^2+4*k+1

theorem path_start (t : ℤ) : pathValue 0 t+incZ (5*t)=256*t^2 := by
  change 8*7*t^2+(-20)*t+(-1)+(8*(5*t)^2+4*(5*t)+1)=256*t^2
  ring

theorem path_step (r : ℕ) (t : ℤ) :
    pathValue (r+1) t+incZ (5*t-(r+1:ℤ))=2^(shifts r)*pathValue r t := by
  simp only [pathValue,lin,con,incZ,(cycle r).2.2.2];ring

theorem path_odd (r : ℕ) (t : ℤ) : Odd (pathValue r t) := by
  have oddinc (k : ℤ) : Odd (incZ k) := ⟨4*k^2+2*k,by unfold incZ;ring⟩
  cases r with
  | zero =>
    have z:=path_start t
    obtain ⟨i,hi⟩:=oddinc (5*t)
    exact ⟨128*t^2-i-1,by linarith⟩
  | succ r =>
    have z:=path_step r t
    obtain ⟨i,hi⟩:=oddinc (5*t-(r+1:ℤ))
    have nz : shifts r ≠ 0 := Nat.ne_of_gt (cycle r).2.2.1
    obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero nz
    rw [hj,pow_succ] at z
    exact ⟨2^j*pathValue r t-i-1,by linarith⟩

private lemma eventual_quadratic (a b c : ℤ) (ha : 1≤a) :
    ∃ K : ℕ, ∀ t : ℕ, K≤t → 0 < a*(t:ℤ)^2+b*t+c := by
  refine ⟨(2-b).toNat+(1-c).toNat+1,fun t ht => ?_⟩
  have pos : (0:ℤ)≤t := by exact_mod_cast Nat.zero_le t
  have hb : 0 ≤ (t:ℤ)+b-2 := by omega
  have hc : 1 ≤ (t:ℤ)+c := by omega
  nlinarith only [pos,hc,mul_nonneg pos hb,mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (t:ℤ))]

private lemma interior (r : ℕ) : ∃ K : ℕ, ∀ t : ℕ, K≤t →
    0<pathValue r t ∧ pathValue r t+28*(5*(t:ℤ)-r) < 8*(5*(t:ℤ)-r)^2+41 := by
  have h:=cycle r
  obtain ⟨I,hI⟩:=eventual_quadratic (8*leader r) (lin r) (con r) (by omega)
  obtain ⟨J,hJ⟩:=eventual_quadratic (200-8*leader r) (-80*(r:ℤ)-140-lin r)
    (8*(r:ℤ)^2+28*r+41-con r) (by omega)
  refine ⟨max I J,fun t ht => ⟨hI t ((le_max_left ..).trans ht),?_⟩⟩
  have z:=hJ t ((le_max_right ..).trans ht)
  unfold pathValue
  linarith only [z]

/-- Arbitrarily long finite backward traces respect the sharp envelope. At
scale t=2^s the last sum is 2^(2s+8), hence its odd endpoint is exactly 1. -/
theorem fixed_windows (d : ℕ) : ∃ K : ℕ, ∀ t : ℕ, K≤t → ∀ r≤d,
    0<pathValue r t ∧ Odd (pathValue r t) ∧
    pathValue r t+28*(5*(t:ℤ)-r) < 8*(5*(t:ℤ)-r)^2+41 := by
  induction d with
  | zero =>
    obtain ⟨K,hK⟩:=interior 0
    refine ⟨K,fun t ht r hr => ?_⟩
    have e : r=0 := by omega
    subst r;exact ⟨(hK t ht).1,path_odd ..,(hK t ht).2⟩
  | succ d ih =>
    obtain ⟨K,hK⟩:=ih
    obtain ⟨J,hJ⟩:=interior (d+1)
    refine ⟨max K J,fun t ht r hr => ?_⟩
    rcases le_or_gt r d with le|gt
    · exact hK t ((le_max_left ..).trans ht) r le
    · have e : r=d+1 := by omega
      subst r
      have z:=hJ t ((le_max_right ..).trans ht)
      exact ⟨z.1,path_odd ..,z.2⟩
#print axioms path_start
#print axioms path_step
#print axioms fixed_windows
end SquareSisyphus
