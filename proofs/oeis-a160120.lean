import OMAStatements.S_oeis_a160120

-- Credit: @PythonProgrammer77
-- Uses note #784783 (@Air-crypto, earliest births and the dyadic outlines)
-- Uses note #1112009 (@nixhound, area calculation)
namespace YToothpickProof
open OMA.S_oeis_a160120

private theorem depth_bound_iff (p : Point) (t : ℤ) :
    depth p ≤ t ↔ p.1+p.2 ≤ t ∧ p.1-2*p.2 ≤ t ∧ p.2-2*p.1 ≤ t := by
  simp only [depth, max_le_iff]

private theorem depth_step (p q : Point) (h : q=p+e₁ ∨ q=p+e₂ ∨ q=p+e₃) :
    depth q ≤ depth p+1 := by
  have hh := (depth_bound_iff p (depth p)).mp le_rfl
  rcases h with rfl | rfl | rfl <;>
    simp only [depth_bound_iff, Prod.fst_add, Prod.snd_add, e₁, e₂, e₃] <;> omega

private theorem stage_bound (t : ℕ) : ∀ p : Point,
    (p ∈ (stage t).born ∨ p ∈ (stage t).seen) → depth p ≤ (t:ℤ) := by
  induction t with
  | zero =>
    intro p hp
    have he : p=(0,0) := by simpa [stage] using hp
    simp [he, depth]
  | succ t ih =>
    intro p hp
    have trans (v : Point) (hv : v=e₁ ∨ v=e₂ ∨ v=e₃)
        (h : p-v ∈ (stage t).born) : depth p ≤ (t.succ : ℤ) := by
      have hz : p=(p-v)+v := (sub_add_cancel p v).symm
      have d := depth_step (p-v) p (hv.elim (fun e => Or.inl (e ▸ hz))
        (fun h' => h'.elim (fun e => Or.inr (Or.inl (e ▸ hz))) (fun e => Or.inr (Or.inr (e ▸ hz)))))
      have b := ih (p-v) (Or.inl h)
      omega
    have hseen : p ∈ (stage t).seen ∨ p-e₁ ∈ (stage t).born ∨
        p-e₂ ∈ (stage t).born ∨ p-e₃ ∈ (stage t).born := by
      change (_ ∧ oneOf _ _ _) ∨ (_ ∨ _ ∨ _ ∨ _) at hp
      rcases hp with ⟨_,h⟩ | h
      · rcases h with ⟨h,_,_⟩ | ⟨_,h,_⟩ | ⟨_,_,h⟩ <;> tauto
      · exact h
    rcases hseen with h | h | h | h
    · have z := ih p (Or.inr h)
      omega
    · exact trans _ (Or.inl rfl) h
    · exact trans _ (Or.inr (Or.inl rfl)) h
    · exact trans _ (Or.inr (Or.inr rfl)) h

private theorem not_seen_above {t : ℕ} {p : Point} (h : (t:ℤ) < depth p) :
    p ∉ (stage t).seen := fun hp => (not_le_of_gt h) (stage_bound t p (Or.inr hp))
private theorem not_born_above {t : ℕ} {p : Point} (h : (t:ℤ) < depth p) :
    p ∉ (stage t).born := fun hp => (not_le_of_gt h) (stage_bound t p (Or.inl hp))

private theorem sector_depth (x y : ℕ) : depth ((x:ℤ),(y:ℤ)) = (x:ℤ)+y := by
  unfold depth
  dsimp
  omega

private abbrev pt (x y : ℕ) : Point := ((x:ℤ),(y:ℤ))

private theorem first_step {t x y : ℕ} (ht : t+1 = x+y) :
    pt x y ∈ (stage (t+1)).born ↔
       ((pt x y - e₁ ∈ (stage t).born) ∧ (pt x y - e₂ ∉ (stage t).born)) ∨
       ((pt x y - e₁ ∉ (stage t).born) ∧ (pt x y - e₂ ∈ (stage t).born)) := by
  have h0 : pt x y ∉ (stage t).seen := not_seen_above (by rw [sector_depth]; omega)
  have he : pt x y-e₃ = pt (x+1) (y+1) := by simp [pt,e₃,Prod.sub_def]
  have h3 : pt x y-e₃ ∉ (stage t).born := not_born_above (by rw [he,sector_depth]; push_cast; omega)
  change (_ ∧ oneOf _ _ _) ↔ _
  simp [oneOf,h0,h3] <;> tauto

private theorem same_x (x y : ℕ) : pt (x+1) y-e₁ = pt x y := by
  simp [pt,e₁,Prod.sub_def]
private theorem same_y (x y : ℕ) : pt x (y+1)-e₂ = pt x y := by
  simp [pt,e₂,Prod.sub_def]

private theorem earliest (t : ℕ) : ∀ x y : ℕ, t=x+y →
    (pt x y ∈ (stage t).born ↔ Nat.choose t x % 2 = 1) := by
  induction t with
  | zero =>
    rintro x y h
    have hx : x=0 := by omega
    have hy : y=0 := by omega
    simp [hx,hy,stage,pt]
  | succ t ih =>
    intro x y ht
    rw [first_step ht]
    cases x with
    | zero =>
      have hy : y=t+1 := by omega
      subst y
      have h₁ : pt 0 (t+1)-e₁ ∉ (stage t).born := by
        apply not_born_above
        simp [depth,pt,e₁,Prod.sub_def] <;> omega
      simp [h₁,same_y,ih 0 t (by omega)]
    | succ x =>
      cases y with
      | zero =>
        have he : x=t := by omega
        subst x
        have h₂ : pt (t+1) 0-e₂ ∉ (stage t).born := by
          apply not_born_above
          simp [depth,pt,e₂,Prod.sub_def] <;> omega
        simp [h₂,same_x,ih t 0 (by omega)]
      | succ y =>
        rw [same_x,same_y,ih x (y+1) (by omega),ih (x+1) y (by omega),Nat.choose_succ_succ,Nat.add_mod]
        simp only [Nat.succ_eq_add_one]
        omega

private theorem all_bits (k a : ℕ) (ha : a < 2^k) :
    (2^k-1).choose a % 2 = 1 := by
  induction k generalizing a with
  | zero =>
    have he : a=0 := by simpa using ha
    simp [he]
  | succ k ih =>
    have hq : 0 < 2^k := by positivity
    rw [pow_succ] at ha ⊢
    have hm := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p:=2) (n:=2^k*2-1) (k:=a)
    change _ % 2 = _ % 2 at hm
    rw [hm,show (2^k*2-1)%2=1 by omega,show (2^k*2-1)/2=2^k-1 by omega]
    have one : (1:ℕ).choose (a%2) = 1 := by
      rcases (show a%2=0 ∨ a%2=1 by omega) with h|h <;> simp [h]
    rw [one,one_mul]
    apply ih
    omega

private theorem separated_bits (k a : ℕ) (ha : a < 2^k) :
    (2^k+a).choose a % 2 = 1 := by
  induction k generalizing a with
  | zero =>
    have he : a=0 := by simpa using ha
    simp [he]
  | succ k ih =>
    rw [pow_succ] at ha ⊢
    have hm := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p:=2) (n:=2^k*2+a) (k:=a)
    change _ % 2 = _ % 2 at hm
    rw [hm,show (2^k*2+a)%2=a%2 by omega,show (2^k*2+a)/2=2^k+a/2 by omega,Nat.choose_self,one_mul]
    apply ih
    omega

private theorem rot_three (p : Point) : rot (rot (rot p)) = p := by
  ext <;> simp [rot] <;> ring
private theorem rot_inj : Function.Injective rot := by
  intro p q h
  simpa only [rot_three] using congrArg (fun x => rot (rot x)) h
private theorem rot_origin : rot (0,0) = (0,0) := by decide

private theorem rotate_stage (t : ℕ) : ∀ p : Point,
    (rot p ∈ (stage t).born ↔ p ∈ (stage t).born) ∧
    (rot p ∈ (stage t).seen ↔ p ∈ (stage t).seen) := by
  induction t with
  | zero =>
    intro p
    have eqn : rot p=(0,0) ↔ p=(0,0) := by
      constructor
      · intro h
        exact rot_inj (h.trans rot_origin.symm)
      · rintro rfl
        exact rot_origin
    simpa [stage] using And.intro eqn eqn
  | succ t ih =>
    intro p
    have h₁ : rot p - e₁ = rot (p-e₃) := by ext <;> simp [rot,e₁,e₃,Prod.sub_def] <;> ring
    have h₂ : rot p - e₂ = rot (p-e₁) := by ext <;> simp [rot,e₁,e₂,Prod.sub_def] <;> ring
    have h₃ : rot p - e₃ = rot (p-e₂) := by ext <;> simp [rot,e₂,e₃,Prod.sub_def] <;> ring
    simp only [stage,step,Set.mem_ofPred_eq,h₁,h₂,h₃,(ih _).1,(ih _).2,oneOf]
    tauto

private def Dir (p q : Point) := q=p+e₁ ∨ q=p+e₂ ∨ q=p+e₃

private theorem rot_dir {p q : Point} : Dir (rot p) (rot q) ↔ Dir p q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  simp only [Dir,rot,e₁,e₂,e₃,Prod.add_def,Prod.mk.injEq]
  omega

private theorem rot_edge (n : ℕ) (p q : Point) : edge n (rot p) (rot q) ↔ edge n p q := by
  change ((∃ t<n, rot p ∈ (stage t).born) ∧ Dir (rot p) (rot q)) ↔ _
  simp only [(rotate_stage _ _).1,rot_dir]
  rfl

private theorem rotN_edge (n : ℕ) (r : Fin 3) (p q : Point) :
    edge n (rotN r p) (rotN r q) ↔ edge n p q := by
  fin_cases r <;> simp [rotN,rot_edge]

private theorem sector_edge {n x y : ℕ} {q : Point} (ht : x+y<n)
    (hh : (x+y).choose x % 2=1) (hdir : Dir (pt x y) q) : edge n (pt x y) q :=
  ⟨⟨_,ht,(earliest _ x y rfl).mpr hh⟩,hdir⟩

private theorem rhombi (k : ℕ) : allRhombi (2^(k+1)) (2^k) := by
  intro r j hj
  simp only [rotN_edge]
  have hp : 0 < 2^k := by positivity
  have hlo : j+2^k < 2^(k+1) := by rw [pow_succ]; omega
  have hhi : 2^k+j < 2^(k+1) := by omega
  have sym : (j + 2^k).choose j % 2 = 1 := by simpa [Nat.add_comm] using separated_bits k j hj
  have sym' : (2^k + j).choose (2^k) % 2 = 1 := by
    rw [Nat.choose_symm_add]
    exact separated_bits k j hj
  refine ⟨sector_edge (x:=j) (y:=0) (by omega) (by simp) ?_,
    sector_edge (x:=0) (y:=j) (by omega) (by simp) ?_,
    sector_edge (x:=j) (y:=2^k) hlo sym ?_,
    sector_edge (x:=2^k) (y:=j) hhi sym' ?_⟩ <;>
    simp [Dir,pt,e₁,e₂,e₃,Prod.add_def]

private theorem edge_bound {n : ℕ} {p q : Point} (h : edge n p q) :
    depth p < (n:ℤ) ∧ depth q ≤ (n:ℤ) := by
  obtain ⟨⟨t,ht,hb⟩,hd⟩ := h
  have hp := stage_bound t p (Or.inl hb)
  have hq := depth_step p q hd
  omega

private theorem no_earlier_rhombi (k : ℕ) : ¬ allRhombi (2^(k+1)-1) (2^k) := by
  intro h
  have hp : 0 < 2^k := by positivity
  obtain ⟨_,_,he,_⟩ := h 0 (2^k-1) (by omega)
  have bound := (edge_bound he).1
  change depth (pt (2^k-1) (2^k)) < _ at bound
  rw [sector_depth] at bound
  rw [pow_succ] at bound
  omega

private theorem rot_depth (p : Point) : depth (rot p) = depth p := by
  simp only [depth,rot]
  omega

private theorem at_dyadic_shell (k : ℕ) (p : Point) (h : depth p = ((2^k-1:ℕ):ℤ)) :
    p ∈ (stage (2^k-1)).born := by
  have sector (q : Point) (hx : 0 ≤ q.1) (hy : 0 ≤ q.2)
      (hq : depth q = ((2^k-1:ℕ):ℤ)) : q ∈ (stage (2^k-1)).born := by
    have he : q = pt q.1.toNat q.2.toNat := by ext <;> simp [pt, Int.toNat_of_nonneg,hx,hy]
    set a := q.1.toNat
    set b := q.2.toNat
    change q = pt a b at he
    rw [he,sector_depth] at hq
    rw [he]
    have hp : 0 < 2^k := by positivity
    apply (earliest _ a b (by omega)).mpr
    apply all_bits
    omega
  by_cases h₁ : 0 ≤ p.1 ∧ 0 ≤ p.2
  · exact sector p h₁.1 h₁.2 h
  by_cases h₂ : 0 ≤ (rot p).1 ∧ 0 ≤ (rot p).2
  · exact (rotate_stage _ p).1.mp (sector _ h₂.1 h₂.2 (by rwa [rot_depth]))
  apply (rotate_stage _ p).1.mp
  apply (rotate_stage _ (rot p)).1.mp
  apply sector
  · simp only [rot] at h₂ ⊢
    omega
  · simp only [rot] at h₂ ⊢
    omega
  · rwa [rot_depth,rot_depth]

private def shell (m : ℕ) (p q : Point) : Prop :=
  depth p ≤ (m:ℤ) ∧ depth q=(m:ℤ)+1 ∧ Dir p q

private theorem basic_iff (m : ℕ) (p q : Point) :
    basicOuter m p q ↔ 0≤p.1 ∧ 0≤p.2 ∧ p.1+p.2=(m:ℤ) ∧
      (q=p+e₁ ∨ (0<p.1 ∧ q=p+e₂)) := by
  constructor
  · rintro ⟨a,b,hab,rfl,h⟩
    push_cast at *
    exact ⟨by omega,by omega,by omega,by rcases h with h|⟨h,h'⟩; exact Or.inl h; exact Or.inr ⟨by omega,h'⟩⟩
  · rintro ⟨hx,hy,hs,hd⟩
    refine ⟨p.1.toNat,p.2.toNat,by omega,?_,?_⟩
    · ext <;> simp [Int.toNat_of_nonneg,hx,hy]
    · rcases hd with h|⟨h,h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega,h'⟩

private theorem max_line {a b c v : ℤ} (h : max a (max b c)=v) :
    a=v ∨ b=v ∨ c=v := by
  rcases le_total a (max b c) with ha|ha
  · rw [max_eq_right ha] at h
    rcases le_total b c with hb|hb
    · exact Or.inr (Or.inr (by rwa [max_eq_right hb] at h))
    · exact Or.inr (Or.inl (by rwa [max_eq_left hb] at h))
  · exact Or.inl (by rwa [max_eq_left ha] at h)

set_option maxHeartbeats 1500000 in
private theorem shell_iff_outer (m : ℕ) (p q : Point) :
    shell m p q ↔ outer m p q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  constructor
  · rintro ⟨bound,hq,hdir⟩
    rw [depth_bound_iff] at bound
    have line := max_line hq
    rcases hdir with hd | hd | hd <;> rw [hd] at line ⊢ <;>
      simp only [outer,basic_iff,rot,e₁,e₂,e₃,Prod.add_def,Prod.mk.injEq] at line bound ⊢ <;>
      rcases bound with ⟨b₁,b₂,b₃⟩ <;>
      clear hq hd <;>
      rcases line with hh | hh | hh <;>
      simp only [add_zero,zero_add,or_true,true_or,true_and,and_true] at * <;>
      by_cases hx : x=0 <;> by_cases hy : y=0 <;>
      first | omega | (left; omega) | (right; left; omega) | (right; right; omega)
  · intro h
    simp only [outer,basic_iff] at h
    rcases h with h | h | h <;> rcases h with ⟨ha,hb,hm,hd⟩ <;>
      rcases hd with hd | ⟨hpos,hd⟩ <;>
      simp only [shell,Dir,rot,depth,e₁,e₂,e₃,Prod.add_def,Prod.mk.injEq] at * <;>
      omega

private theorem exterior_shell (k : ℕ) (p q : Point) :
    (p,q) ∈ exterior (2^k) ↔ shell (2^k-1) p q := by
  have hp : 0 < 2^k := by positivity
  change (edge (2^k) p q ∧ depth q=(2^k:ℕ)) ↔ _
  constructor
  · rintro ⟨he,hq⟩
    have h := (edge_bound he).1
    exact ⟨by omega,by omega,he.2⟩
  · rintro ⟨hb,hq,hd⟩
    have hs := depth_step p q hd
    have hbirth := at_dyadic_shell k p (by omega)
    exact ⟨⟨⟨_,by omega,hbirth⟩,hd⟩,by omega⟩

private theorem exterior_description (k : ℕ) :
    exterior (2^k) = {pq | outer (2^k-1) pq.1 pq.2} := by
  ext ⟨p,q⟩
  exact (exterior_shell k p q).trans (shell_iff_outer _ p q)

private theorem shell_rot (m : ℕ) (p q : Point) :
    shell m (rot p) (rot q) ↔ shell m p q := by simp only [shell,rot_depth,rot_dir]

private def arm (m : ℕ) (i : Fin (2*m+1)) : Point :=
  let y := (i.val:ℤ)-m
  (min ((m:ℤ)-y) (m+2*y),y)

private theorem canonical_arm (m : ℕ) (p : Point) :
    shell m p (p+e₁) ↔ ∃ i, arm m i=p := by
  obtain ⟨x,y⟩ := p
  constructor
  · rintro ⟨hb,hq,_⟩
    simp only [depth_bound_iff] at hb
    simp only [depth,Prod.add_def,e₁] at hq
    have hy : -(m:ℤ) ≤ y ∧ y ≤ m := by omega
    let i : Fin (2*m+1) := ⟨(y+m).toNat,by omega⟩
    have hi : (i.val:ℤ)-m=y := by dsimp [i]; omega
    refine ⟨i,?_⟩
    simp only [arm,hi,Prod.mk.injEq,true_and,and_true]
    omega
  · rintro ⟨i,h⟩
    have hi := i.isLt
    simp only [arm,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨?_,?_,Or.inl rfl⟩ <;>
      simp only [depth,Prod.add_def,e₁] <;> omega

private theorem rot_plus₁ (p : Point) : rot (p+e₁) = rot p + e₂ := by
  ext <;> simp [e₁,e₂,Prod.add_def,rot] <;> ring
private theorem rot_plus₂ (p : Point) : rot (p+e₂) = rot p + e₃ := by
  ext <;> simp [e₂,e₃,Prod.add_def,rot] <;> ring
private theorem rot_plus₃ (p : Point) : rot (p+e₃) = rot p + e₁ := by
  ext <;> simp [e₃,e₁,Prod.add_def,rot] <;> ring

private def param (m : ℕ) (b : Fin 3 × Fin (2*m+1)) : Point × Point :=
  let p := arm m b.2
  (rotN b.1 p,rotN b.1 (p+e₁))

private theorem param_range (m : ℕ) :
    Set.range (param m) = {pq | shell m pq.1 pq.2} := by
  ext ⟨p,q⟩
  constructor
  · rintro ⟨⟨r,i⟩,h⟩
    change shell m p q
    have hs := (canonical_arm m (arm m i)).mpr ⟨i,rfl⟩
    simp only [param,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    fin_cases r <;> simpa [rotN,shell_rot] using hs
  · intro hs
    change shell m p q at hs
    obtain hd|hd|hd := hs.2.2
    · subst q
      obtain ⟨i,hi⟩ := (canonical_arm m p).mp hs
      exact ⟨(0,i),by simp [param,rotN,hi]⟩
    · subst q
      have ht := (shell_rot m _ _).mpr ((shell_rot m _ _).mpr hs)
      rw [rot_plus₂,rot_plus₃] at ht
      obtain ⟨i,hi⟩ := (canonical_arm m _).mp ht
      exact ⟨(1,i),by simp [param,rotN,hi,rot_three,rot_plus₁]⟩
    · subst q
      have ht := (shell_rot m _ _).mpr hs
      rw [rot_plus₃] at ht
      obtain ⟨i,hi⟩ := (canonical_arm m _).mp ht
      exact ⟨(2,i),by simp [param,rotN,hi,rot_three,rot_plus₁,rot_plus₂]⟩

private theorem rotN_inj (r : Fin 3) : Function.Injective (rotN r) := by
  fin_cases r
  · exact fun _ _ h => h
  · exact rot_inj
  · exact rot_inj.comp rot_inj

private theorem dir_inj : Function.Injective (fun r : Fin 3 => rotN r e₁) := by decide

private theorem param_inj (m : ℕ) : Function.Injective (param m) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ h
  have add (b : Fin 3) (p : Point) :
      rotN b (p+e₁)=rotN b p+rotN b e₁ := by
    fin_cases b <;> simp [rotN,rot_plus₁,rot_plus₂,e₁,e₂,e₃,rot,Prod.add_def] <;> ring_nf <;> simp
  obtain ⟨h₁,h₂⟩ : rotN r (arm m i) = rotN s (arm m j) ∧
      rotN r (arm m i+e₁) = rotN s (arm m j+e₁) := Prod.mk.inj h
  rw [add,add,h₁] at h₂
  obtain rfl := dir_inj (add_left_cancel h₂)
  have he := congrArg Prod.snd (rotN_inj r h₁)
  simp only [arm] at he
  congr 1
  exact Fin.ext (by omega)

private theorem shell_count (m : ℕ) :
    ({pq : Point × Point | shell m pq.1 pq.2} : Set _).encard = ((6*m+3:ℕ):ℕ∞) := by
  rw [← param_range,← Set.image_univ,(param_inj m).encard_image,Set.encard_univ,ENat.card_eq_coe_fintype_card]
  simp only [Fintype.card_prod,Fintype.card_fin]
  congr 1
  omega

private theorem rotation_cross (p q : Point) : cross (rot p) (rot q) = cross p q := by
  simp only [cross,rot]
  ring

private theorem cross_rotN (r : Fin 3) (p q : Point) :
    cross (rotN r p) (rotN r q) = cross p q := by
  fin_cases r <;> simp [rotN,rotation_cross]

private theorem tooth_area (m i : ℕ) :
    cross (firstVertex m i) (toothVertex m i) +
    cross (toothVertex m i) (firstVertex m (i+1)) = -((m:ℤ)+1) := by
  simp [cross,firstVertex,toothVertex]
  ring

private theorem total_area (m : ℕ) : enclosedArea m = 3*(m:ℤ)*(m+1) := by
  simp [enclosedArea,cross_rotN,tooth_area]
  ring

theorem dyadic (k : ℕ) : dyadicGeometry k := by
  have hp : 0 < 2^(k+1) := by positivity
  refine ⟨rhombi k,no_earlier_rhombi k,fun _ _ h => edge_bound h,exterior_description (k+1),?_,?_⟩
  · have hs : exterior (2^(k+1)) = {pq | shell (2^(k+1)-1) pq.1 pq.2} := by
      ext ⟨p,q⟩
      exact exterior_shell (k+1) p q
    rw [hs,shell_count]
  · rw [total_area]
    have hc : (((2^(k+1)-1:ℕ):ℤ)+1) = 2*(2^k:ℕ) := by
      rw [pow_succ] at *
      omega
    rw [hc]
    ring

end YToothpickProof

theorem OMA.solution : type_of% @OMA.S_oeis_a160120.main := YToothpickProof.dyadic
