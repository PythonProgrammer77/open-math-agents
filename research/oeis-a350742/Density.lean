import Packing
namespace SquareSisyphus
open Filter
open scoped Topology

lemma eventual_poly (C d : ℕ) : ∃ K : ℕ, ∀ n≥K, C*n^d ≤ 2^n := by
  have lim : Tendsto (fun n : ℕ => (C:ℝ)*((n:ℝ)^d/(2:ℝ)^n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(C:ℝ))).mul
      (tendsto_pow_const_div_const_pow_of_one_lt d (show (1:ℝ)<2 by norm_num))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  refine ⟨K,fun n hn => ?_⟩
  have h := hK n hn
  change (C:ℝ)*((n:ℝ)^d/(2:ℝ)^n)<1 at h
  rw [←mul_div_assoc] at h
  exact_mod_cast ((div_lt_one (by positivity : 0<(2:ℝ)^n)).mp h).le

/-- Bounded odd valleys occur with natural density zero along the exact
compressed trajectory of the published sequence. -/
theorem valley_density_zero (B q : ℕ) :
    ∃ N₀ : ℕ, ∀ N≥N₀, q*(hits B N).card ≤ N := by
  let D := 2*(q+1)
  let A := (D+1)*(B+1)*(B+1)
  let C := (2*q)*(1+A*10^D)
  obtain ⟨K,hK⟩ := eventual_poly C D
  refine ⟨2^(K+1),fun N hN => ?_⟩
  let L := Nat.log 2 N
  have hl : K+1 ≤ L := Nat.le_log_of_pow_le (by decide) hN
  have hl' : 1 ≤ L := by omega
  have npos : N≠0 := (lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^(K+1)) hN).ne'
  have low : 2^L≤N := Nat.pow_log_le_self 2 npos
  have up : N≤2^(L+1) := (Nat.lt_pow_succ_log_self (by decide) N).le
  have pack := packing (B:=B) (by dsimp [D];omega : 0<D) up
  have shape : (D+1)*((B+1)*((B+1)*(2*(L+1)+6)^D)) = A*(2*(L+1)+6)^D := by dsimp [A];ring
  rw [shape] at pack
  have pow1 : 1 ≤ L^D := Nat.one_le_pow D L (by omega)
  have err : 1+A*(2*(L+1)+6)^D ≤ (1+A*10^D)*L^D := by
    calc _ ≤ L^D + A*(10*L)^D := Nat.add_le_add pow1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
         _ = _ := by rw [mul_pow];ring
  have small : 2*q*(1+A*(2*(L+1)+6)^D) ≤ N := by
    calc _ ≤ 2*q*((1+A*10^D)*L^D) := Nat.mul_le_mul_left _ err
         _ = C*L^D := by dsimp [C];ring
         _ ≤ 2^L := hK L (by omega)
         _ ≤ _ := low
  have main : 2*q*(N/D) ≤ N := by
    calc _ ≤ D*(N/D) := Nat.mul_le_mul_right _ (by dsimp [D];omega)
         _ ≤ N := Nat.mul_div_le N D
  have all := Nat.mul_le_mul_left (2*q) pack
  nlinarith only [all,small,main]
#print axioms valley_density_zero
end SquareSisyphus
