import OMAReductions.R_Erdos839_erdos_839_parts_i_R2_H2_R1

/-! A repeated prefix sum modulo d produces a missing value in the same
residue class as the final term of the block. Disjoint boxes then give a
quantitative lower bound on the omissions along each progression. -/
open Finset Erdos839

namespace Windows839

theorem missing_sum {a : ℕ → ℕ} (hp : ∀ n, 0 < a n) (hm : StrictMono a)
    (hf : SumOfConsecutiveFree a) {j k : ℕ} (hjk : j < k) :
    (∑ l ∈ Icc j k, a l) ∉ Set.range a := by
  rintro ⟨i, hi⟩
  have hk : k ∈ Icc j k := mem_Icc.mpr ⟨hjk.le,le_rfl⟩
  have hj : j ∈ (Icc j k).erase k := mem_erase.mpr ⟨hjk.ne,mem_Icc.mpr ⟨le_rfl,hjk.le⟩⟩
  have hsmall := Finset.single_le_sum (f := a) (fun l _ => Nat.zero_le (a l)) hj
  have split := Finset.sum_erase_add (Icc j k) a hk
  have hjpos := hp j
  have hki : a k < a i := by omega
  exact hf i j k hjk.le (hm.lt_iff_lt.mp hki) hi

theorem repeated_residue {a : ℕ → ℕ} {d r : ℕ} (hd : 0 < d)
    (b : Fin (d+1) → ℕ) (hb : StrictMono b) (hv : ∀ i, a (b i) % d = r % d) :
    ∃ i j : Fin (d+1), i < j ∧ (∑ l ∈ Icc (b i) (b j), a l) % d = r % d := by
  let P (n : ℕ) := ∑ l ∈ range n, a l
  let c (i : Fin (d+1)) : Fin d := ⟨P (b i) % d, Nat.mod_lt _ hd⟩
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  have eqn {i j : Fin (d+1)} (lt : i < j) (he : c i=c j) :
      (∑ l ∈ Icc (b i) (b j), a l) % d = r % d := by
    have hi := hb lt
    have hh := congrArg Fin.val he
    change P (b i) % d = P (b j) % d at hh
    have heq := Finset.sum_range_add_sum_Ico a hi.le
    change P (b i) + _ = P (b j) at heq
    have zero : (∑ l ∈ Ico (b i) (b j), a l) % d = 0 := by
      have hcon : P (b i) + (∑ l ∈ Ico (b i) (b j), a l) ≡ P (b i) + 0 [MOD d] := by
        rw [heq, Nat.add_zero]
        exact hh.symm
      exact Nat.ModEq.add_left_cancel' _ hcon
    have int_eq : Icc (b i) (b j) = Ico (b i) (b j+1) := by
      ext x
      simp only [mem_Icc,mem_Ico]
      omega
    rw [int_eq, Finset.sum_Ico_succ_top hi.le, Nat.add_mod, zero,
        Nat.zero_add, Nat.mod_mod, hv]
  rcases lt_or_gt_of_ne hij with lt | gt
  · exact ⟨i,j,lt,eqn lt he⟩
  · exact ⟨j,i,gt,eqn gt he.symm⟩


private lemma separation {a : ℕ → ℕ} (hm : StrictMono a) {i j : ℕ} (hij : i≤j) :
    a i + (j-i) ≤ a j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have h : a j < a (j+1) := hm (Nat.lt_succ_self j)
    change a i + (j+1-i) ≤ a (j+1)
    omega

theorem local_gap {a : ℕ → ℕ} (hp : ∀ n, 0 < a n) (hm : StrictMono a)
    (hf : SumOfConsecutiveFree a) (s d : ℕ) (hd : 0 < d) :
    ∃ k x : ℕ, 1≤k ∧ k≤d^2+1 ∧ k*s ≤ x ∧ x ≤ k*(s+d^2) ∧
      x % d = s % d ∧ x ∉ Set.range a := by
  have width (i : Fin (d+1)) : d*i.val ≤ d^2 := by
    simpa [sq] using Nat.mul_le_mul_left d (show i.val ≤ d by omega)
  have residue (i : Fin (d+1)) : (s+d*i.val) % d = s % d := by simp
  by_cases h : ∀ i : Fin (d+1), s+d*i.val ∈ Set.range a
  · choose b hb using h
    have hmono : StrictMono b := by
      intro i j hij
      apply hm.lt_iff_lt.mp
      rw [hb,hb]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij hd) s
    obtain ⟨i,j,hij,hres⟩ := repeated_residue (a := a) (r := s) hd b hmono
      (fun i => by rw [hb]; exact residue i)
    have hi := hmono hij
    let B := Icc (b i) (b j)
    let x := ∑ l ∈ B, a l
    have minv : s ≤ a (b i) := by rw [hb]; omega
    have maxv : a (b j) ≤ s+d^2 := by rw [hb]; have := width j; omega
    have sep := separation hm hi.le
    have length : B.card = b j + 1 - b i := Nat.card_Icc ..
    refine ⟨B.card,x,by omega,by omega,?_,?_,hres,missing_sum hp hm hf hi⟩
    · calc
        B.card*s = ∑ _l ∈ B, s := by simp
        _ ≤ x := sum_le_sum fun l hl => minv.trans (hm.monotone (mem_Icc.mp hl).1)
    · calc
        x ≤ ∑ _l ∈ B, (s+d^2) := sum_le_sum fun l hl =>
          (hm.monotone (mem_Icc.mp hl).2).trans maxv
        _ = B.card*(s+d^2) := by simp
  · push Not at h
    obtain ⟨i,hi⟩ := h
    refine ⟨1,s+d*i.val,by decide,by omega,by simp,?_,residue i,hi⟩
    simpa using Nat.add_le_add_left (width i) s

open scoped Classical

theorem deficit {a : ℕ → ℕ} (hp : ∀ n, 0 < a n) (hm : StrictMono a)
    (hf : SumOfConsecutiveFree a) (d r B : ℕ) (hd : 0<d) (hr : r<d) :
    let K := d^2+1
    let H := (range (K*(r+B*(d^2+d))+1)).filter (fun x => x%d=r ∧ x ∉ Set.range a)
    B ≤ K*H.card := by
  classical
  let K := d^2+1
  let D := d^2+d
  let start (i : ℕ) := r+i*D
  let H := (range (K*(r+B*D)+1)).filter (fun x => x%d=r ∧ x ∉ Set.range a)
  change B ≤ K*H.card
  choose k x kpos kmax lo hi res miss using fun i : ℕ => local_gap hp hm hf (start i) d hd
  have separate {i j : ℕ} (hij : i<j) : start i+d^2 < start j := by
    have h := Nat.mul_le_mul_right D (show i+1≤j from hij)
    rw [Nat.add_mul,one_mul] at h
    change r+i*D+d^2 < r+j*D
    have : d^2 < D := by dsimp [D]; omega
    omega
  have ceiling {i : ℕ} (hiB : i<B) : start i+d^2 ≤ r+B*D :=
    (separate hiB).le
  have distinct {i j : ℕ} (hij : i<j) (eq : k i=k j) : x i < x j := by
    calc
      x i ≤ k i*(start i+d^2) := hi i
      _ < k i*start j := Nat.mul_lt_mul_of_pos_left (separate hij) (kpos i)
      _ = k j*start j := by rw [eq]
      _ ≤ x j := lo j
  let f (i : ℕ) := (k i,x i)
  have maps : Set.MapsTo f (range B) (↑(Icc 1 K ×ˢ H : Finset (ℕ × ℕ))) := by
    intro i h
    change (k i,x i) ∈ (Icc 1 K ×ˢ H : Finset (ℕ × ℕ))
    have hB := mem_range.mp h
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨kpos i,kmax i⟩,mem_filter.mpr ⟨?_,?_,miss i⟩⟩
    · exact mem_range.mpr (Nat.lt_succ_of_le ((hi i).trans (Nat.mul_le_mul (kmax i) (ceiling hB))))
    · have form : start i = r + (i*(d+1))*d := by dsimp [start,D]; ring
      simpa [form,Nat.mod_eq_of_lt hr] using res i
  have inj : Set.InjOn f (range B) := by
    intro i _ j _ eq
    have e1 : k i=k j := congrArg Prod.fst eq
    have e2 : x i=x j := congrArg Prod.snd eq
    exact le_antisymm (le_of_not_gt fun h => (distinct h e1.symm).ne e2.symm)
      (le_of_not_gt fun h => (distinct h e1).ne e2)
  simpa [card_product] using card_le_card_of_injOn f maps inj

end Windows839

theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_i_R2_H2_R1.H1 := by
  intro a hp hm hf d r B hd hr
  exact Windows839.deficit hp hm hf d r B hd hr
