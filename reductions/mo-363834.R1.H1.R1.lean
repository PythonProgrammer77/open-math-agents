import OMAReductions.R_mo_363834_R1

-- Reduction mo-363834.R1.H1.R1 of step mo-363834.R1.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_mo_363834_R1_H1_R1

open Finset

/-- All odd-sized subsets of every finite cyclic group of odd order admit a rainbow circle.
Choose a cut leaving one more even than odd representative. Alternate the two
increasing lists. The path sums increase and are odd. The even closing sum
lies within one period of both extreme path sums. -/
theorem odd_cyclic_arrangement (G : Type) [AddCommGroup G] [Fintype G]
    (oddG : Odd (Fintype.card G)) (cyc : IsAddCyclic G) (A : Finset G)
    (size : 3 ≤ A.card) (oddA : Odd A.card) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G)+(f (finRotate _ i) : G)) := by
  classical
  let liftAt (N t x : ℕ) := if x < t then x+N else x
  let evensAt (S : Finset ℕ) (N t : ℕ) := S.filter fun x => liftAt N t x % 2 = 0

  have step_counts (S : Finset ℕ) (N t : ℕ) :
      (evensAt S N t).card ≤ (evensAt S N (t+1)).card+1 ∧
      (evensAt S N (t+1)).card ≤ (evensAt S N t).card+1 := by
    have eq (z : ℕ) (hz : z ≠ t) : liftAt N t z=liftAt N (t+1) z := by
      simp only [liftAt,show (z < t)=(z < t+1) by apply propext;omega]
    have l : evensAt S N t ⊆ insert t (evensAt S N (t+1)) := by
      intro z hz
      by_cases e : z=t
      · simp [e]
      · apply mem_insert_of_mem
        obtain ⟨a,b⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨a,by rwa [←eq z e]⟩
    have r : evensAt S N (t+1) ⊆ insert t (evensAt S N t) := by
      intro z hz
      by_cases e : z=t
      · simp [e]
      · apply mem_insert_of_mem
        obtain ⟨a,b⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨a,by rwa [eq z e]⟩
    exact ⟨(card_le_card l).trans (card_insert_le _ _),(card_le_card r).trans (card_insert_le _ _)⟩

  have walk_hits (v : ℕ→ℕ) (b k : ℕ) (h0 : v 0 ≤ k) (hb : k ≤ v b)
      (step : ∀ i < b, v (i+1) ≤ v i+1) : ∃ i ≤ b,v i=k := by
    induction b with
    | zero => exact ⟨0,le_rfl,by omega⟩
    | succ b ih =>
      by_cases h : k ≤ v b
      · obtain ⟨i,hi,e⟩ := ih h (fun i a=>step i (by omega))
        exact ⟨i,by omega,e⟩
      · have hs := step b (by omega)
        exact ⟨b+1,le_rfl,by omega⟩

  have balance_cut (S : Finset ℕ) (N m : ℕ) (oddN : N%2=1)
      (small : ∀ x∈S,x < N) (size : S.card=2*m+1) :
      ∃ t ≤ N,(evensAt S N t).card=m+1 := by
    let c := fun t => (evensAt S N t).card
    have comp : c 0+c N=S.card := by
      have h : evensAt S N N = S.filter (fun x => ¬ liftAt N 0 x % 2=0) := by
        ext x
        simp only [evensAt,mem_filter]
        constructor <;> rintro ⟨e,f⟩ <;> refine ⟨e,?_⟩ <;>
          simp only [liftAt,small x e,if_true,Nat.not_lt_zero,if_false] at * <;> omega
      unfold c;rw [h]
      exact Finset.card_filter_add_card_filter_not _
    by_cases h0 : c 0 ≤ m
    · exact walk_hits c N (m+1) (by omega) (by omega) (fun i _=>(step_counts S N i).2)
    · let v := fun t => c (N-t)
      have s0 : v 0 ≤ m+1 := by dsimp [v];omega
      have sN : m+1 ≤ v N := by dsimp [v];simp;omega
      obtain ⟨i,hi,e⟩ := walk_hits v N (m+1) s0 sN (by
        intro i hi
        have h := (step_counts S N (N-(i+1))).1
        simpa [v,c, show N-(i+1)+1=N-i by omega] using h)
      exact ⟨N-i,by omega,e⟩

  have three_shifts (N a b : ℤ) (hn : 0 < N) (lo : -2*N < b-a) (hi : b-a < 2*N)
      (h : a ≡ b [ZMOD N]) : b=a-N ∨ b=a ∨ b=a+N := by
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
    have l : -1 ≤ z := by
      by_contra! hl
      have hv := mul_le_mul_of_nonneg_left (show z≤ -2 by omega) hn.le
      nlinarith
    have u : z ≤ 1 := by
      by_contra! hu
      have hv := mul_le_mul_of_nonneg_left (show 2 ≤ z by omega) hn.le
      nlinarith
    interval_cases z <;> omega

  have close_path (N t lo : ℤ) (n : ℕ) (hn : 2 ≤ n) (hN : N%2=1)
      (f : ℕ→ℤ) (span : ∀ i ≤ n, lo ≤ f i ∧ f i < lo+N)
      (inc : ∀ j, j+2 ≤ n → f j < f (j+2))
      (par : ∀ j < n, (f j+f (j+1))%2=t%2)
      (last : (f n+f 0)%2 ≠ t%2) :
      Function.Injective (fun i : Fin (n+1) =>
        (if i.val=n then f n+f 0 else f i.val+f (i.val+1)) % N) := by
    let s := fun j => f j+f (j+1)
    have npos : 0 < N := by
      have := span 0 (by omega);omega
    have mono : StrictMonoOn s (Set.Iic (n-1)) := by
      apply strictMonoOn_Iic_of_lt_succ
      intro j hj
      change f j+f (j+1) < f (j+1)+f (j+2)
      have := inc j (by omega);omega
    have sep (i : ℕ) (hi : i < n) : ¬ s i ≡ f n+f 0 [ZMOD N] := by
      have low : s 0 ≤ s i := mono.monotoneOn (show 0 ≤ n-1 by omega) (show i ≤ n-1 by omega) (by omega)
      have high : s i ≤ s (n-1) := mono.monotoneOn (show i ≤ n-1 by omega) (show n-1 ≤ n-1 from le_rfl) (by omega)
      change f 0+f 1 ≤ s i at low
      change s i ≤ f (n-1)+f (n-1+1) at high
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at high
      have a := span 1 (by omega);have b := span n le_rfl
      have c := span (n-1) (by omega);have d := span 0 (by omega)
      intro h
      rcases three_shifts N (s i) (f n+f 0) npos (by omega) (by omega) h with q|q|q
      · omega
      · have ht := par i hi
        change s i%2=t%2 at ht
        rw [q] at last;contradiction
      · omega
    intro i j h
    apply Fin.ext
    by_cases ei : i.val=n <;> by_cases ej : j.val=n
    · omega
    · simp only [ei,ej,if_true,if_false] at h
      exact False.elim (sep j.val (by omega) h.symm)
    · simp only [ei,ej,if_true,if_false] at h
      exact False.elim (sep i.val (by omega) h)
    · simp only [ei,ej,if_false] at h
      have pi := par i.val (by omega);have pj := par j.val (by omega)
      have a := span i.val (by omega); have b := span (i.val+1) (by omega)
      have c := span j.val (by omega); have d := span (j.val+1) (by omega)
      rcases three_shifts N _ _ npos (by omega) (by omega) (show f i.val+f (i.val+1) ≡ f j.val+f (j.val+1) [ZMOD N] from h) with q|q|q
      · omega
      · exact mono.injOn (show i.val ≤ n-1 by omega) (show j.val ≤ n-1 by omega) q.symm
      · omega

  let walk (e o : ℕ→ℕ) (j : ℕ) := if j%2=0 then e (j/2) else o (j/2)

  have walk_inj {e o : ℕ→ℕ} {m : ℕ}
      (he : StrictMonoOn e (Set.Iic m)) (ho : StrictMonoOn o (Set.Iio m))
      (pe : ∀ j ≤ m, e j%2=0) (po : ∀ j < m,o j%2=1) :
      Set.InjOn (walk e o) (Set.Iic (2*m)) := by
    intro i hi j hj h
    change i ≤ 2*m at hi
    change j ≤ 2*m at hj
    by_cases ei : i%2=0 <;> by_cases ej : j%2=0 <;> simp [walk,ei,ej] at h
    · have := he.injOn (show i/2 ≤ m by omega) (show j/2 ≤ m by omega) h;omega
    · have := pe (i/2) (by omega);have := po (j/2) (by omega);omega
    · have := po (i/2) (by omega);have := pe (j/2) (by omega);omega
    · have := ho.injOn (show i/2 < m by omega) (show j/2 < m by omega) h;omega

  have walk_edges {e o : ℕ→ℕ} {m N l : ℕ} (hm : 0 < m) (oddN : N%2=1)
      (he : StrictMonoOn e (Set.Iic m)) (ho : StrictMonoOn o (Set.Iio m))
      (pe : ∀ j ≤ m, e j%2=0) (po : ∀ j < m,o j%2=1)
      (se : ∀ j ≤ m, l ≤ e j ∧ e j < l+N) (so : ∀ j < m, l ≤ o j ∧ o j < l+N) :
      Function.Injective (fun i : Fin (2*m+1) =>
        ((walk e o i.val : ℕ) : ZMod N)+((walk e o (finRotate _ i).val : ℕ) : ZMod N)) := by
    let f := fun j => ((walk e o j : ℕ):ℤ)
    have parity (i : ℕ) (hi : i ≤ 2*m) : f i%2=(i%2:ℕ) := by
      by_cases hp : i%2=0
      · have hh := pe (i/2) (by omega)
        simp [f,walk,hp];omega
      · have h1 : i%2=1 := by omega
        simp [f,walk,h1]
        have := po (i/2) (by omega)
        omega
    have edge := close_path (N:ℤ) 1 (l:ℤ) (2*m) (by omega) (by exact_mod_cast oddN) f (by
      intro i hi
      by_cases hp : i%2=0
      · have := se (i/2) (by omega);simpa [f,walk,hp] using (show (l:ℤ) ≤ e (i/2) ∧ (e (i/2):ℤ) < (l:ℤ)+N by omega)
      · have := so (i/2) (by omega);simpa [f,walk,hp] using (show (l:ℤ) ≤ o (i/2) ∧ (o (i/2):ℤ) < (l:ℤ)+N by omega)) (by
      intro j hj
      have eq : (j+2)%2=j%2 := by omega
      by_cases hp : j%2=0
      · have h := he (show j/2 ≤ m by omega) (show (j+2)/2 ≤ m by omega) (show j/2 < (j+2)/2 by omega)
        simpa [f,walk,eq,hp] using h
      · have h := ho (show j/2 < m by omega) (show (j+2)/2 < m by omega) (show j/2 < (j+2)/2 by omega)
        simpa [f,walk,eq,hp] using h) (by
      intro j hj;have := parity j (by omega);have := parity (j+1) (by omega);omega) (by
      have := parity (2*m) le_rfl;have := parity 0 (by omega);omega)
    have castedge (i : Fin (2*m+1)) :
        ((if i.val=2*m then f (2*m)+f 0 else f i.val+f (i.val+1) : ℤ) : ZMod N)=
        (walk e o i.val : ZMod N)+(walk e o (finRotate _ i).val : ZMod N) := by
      rw [coe_finRotate]
      by_cases hi : i.val=2*m
      · have eq : i=Fin.last (2*m) := Fin.ext hi
        simp [hi,eq,f]
      · have ne : i≠Fin.last (2*m) := fun eq => hi (congrArg Fin.val eq)
        simp [hi,ne,f]
    intro i j h
    apply edge
    apply (ZMod.intCast_eq_intCast_iff _ _ N).mp
    simpa only [castedge] using h

  let ordered (S : Finset ℕ) (k : ℕ) (hk : S.card=k) (j : ℕ) : ℕ :=
    if h : j<k then S.orderEmbOfFin hk ⟨j,h⟩ else 0

  have ordered_mem {S : Finset ℕ} {k j : ℕ} (hk : S.card=k) (hj : j<k) :
      ordered S k hk j ∈ S := by
    simp only [ordered,dif_pos hj]
    exact S.orderEmbOfFin_mem hk _

  have ordered_mono {S : Finset ℕ} {k : ℕ} (hk : S.card=k) :
      StrictMonoOn (ordered S k hk) (Set.Iio k) := by
    intro i hi j hj hij
    change i<k at hi
    change j<k at hj
    simp only [ordered,dif_pos hi,dif_pos hj]
    exact (S.orderEmbOfFin hk).strictMono (show (⟨i,hi⟩ : Fin k)<⟨j,hj⟩ from hij)

  have lift_bounds {N x t : ℕ} (ht : t≤N) (hx : x<N) :
      t ≤ liftAt N t x ∧ liftAt N t x < t+N := by
    unfold liftAt
    split <;> omega

  have lift_residue {N x t : ℕ} (hx : x<N) : liftAt N t x % N=x := by
    unfold liftAt
    split <;> simp [Nat.mod_eq_of_lt hx]

  have select_lists (S : Finset ℕ) (N m : ℕ) (oddN : N%2=1)
      (small : ∀ x∈S,x<N) (size : S.card=2*m+1) :
      ∃ t ≤ N, ∃ e o : ℕ→ℕ, StrictMonoOn e (Set.Iic m) ∧ StrictMonoOn o (Set.Iio m) ∧
      (∀ j ≤ m, e j%2=0 ∧ ∃ x∈S,e j=liftAt N t x) ∧
      (∀ j < m, o j%2=1 ∧ ∃ x∈S,o j=liftAt N t x) := by
    classical
    obtain ⟨t,ht,hc⟩ := balance_cut S N m oddN small size
    let E := evensAt S N t
    let O := S\E
    have sub : E ⊆ S := filter_subset _ _
    have co : O.card=m := by
      rw [show O=S\E from rfl,card_sdiff_of_subset sub]
      change (evensAt S N t).card=m+1 at hc
      change S.card-(evensAt S N t).card=m
      omega
    have inj (T : Finset ℕ) (s : T ⊆ S) : (T.image (liftAt N t)).card=T.card := by
      apply card_image_iff.mpr
      intro x hx y hy eq
      simpa only [lift_residue (small x (s hx)),lift_residue (small y (s hy))] using congrArg (· % N) eq
    have ce := (inj E sub).trans hc
    have cod := (inj O (sdiff_subset)).trans co
    let e := ordered (E.image (liftAt N t)) (m+1) ce
    let o := ordered (O.image (liftAt N t)) m cod
    refine ⟨t,ht,e,o,?_,ordered_mono cod,?_,?_⟩
    · intro a ha b hb hab
      exact ordered_mono ce (show a < m + 1 from Nat.lt_succ_of_le ha) (show b < m + 1 from Nat.lt_succ_of_le hb) hab
    · intro j hj
      have h := ordered_mem ce (Nat.lt_succ_of_le hj)
      obtain ⟨x,hx,eq⟩ := mem_image.mp h
      obtain ⟨xs,xp⟩ := mem_filter.mp (show x∈evensAt S N t from hx)
      exact ⟨(congrArg (· % 2) eq.symm).trans xp,x,xs,eq.symm⟩
    · intro j hj
      obtain ⟨x,hx,eq⟩ := mem_image.mp (ordered_mem cod hj)
      obtain ⟨xs,xo⟩ := mem_sdiff.mp hx
      have p : liftAt N t x%2≠0 := fun hp => xo (mem_filter.mpr ⟨xs,hp⟩)
      exact ⟨(congrArg (· % 2) eq.symm).trans (show liftAt N t x%2=1 by omega),x,xs,eq.symm⟩
  let N := Nat.card G
  have hN : N%2=1 := by
    obtain ⟨k,hk⟩ := oddG
    dsimp [N];rw [Nat.card_eq_fintype_card];omega
  have : NeZero N := ⟨by omega⟩
  let iso : ZMod N ≃+ G := zmodAddCyclicAddEquiv cyc
  let rep := fun x : G => (iso.symm x).val
  let S := A.image rep
  have small (x : ℕ) (hx : x∈S) : x<N := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact ZMod.val_lt _
  obtain ⟨m,hcard⟩ := oddA
  have cardA : A.card=2*m+1 := by omega
  have cardS : S.card=2*m+1 :=
    (A.card_image_of_injective ((ZMod.val_injective N).comp iso.symm.injective)).trans cardA
  obtain ⟨t,ht,e,o,he,ho,pe,po⟩ := select_lists S N m hN small cardS
  have represented (j : ℕ) (hj : j≤2*m) : ∃ x∈S,walk e o j=liftAt N t x := by
    by_cases h : j%2=0
    · simpa [walk,h] using (pe (j/2) (by omega)).2
    · simpa [walk,h] using (po (j/2) (by omega)).2
  have castrep (x : ℕ) (hx : x∈S) : ((liftAt N t x : ℕ) : ZMod N)=(x:ZMod N) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ N).mpr
    change liftAt N t x%N=x%N
    rw [lift_residue (small _ hx), Nat.mod_eq_of_lt (small _ hx)]
  have mem (i : Fin (2*m+1)) : iso (walk e o i.val : ZMod N)∈A := by
    obtain ⟨_,xs,eq⟩ := represented i.val (by omega)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp xs
    rw [eq,castrep _ (mem_image_of_mem rep ha)]
    simpa [rep] using ha
  let f : Fin (2*m+1) → A := fun i => ⟨iso (walk e o i.val : ZMod N),mem i⟩
  have inj := walk_inj he ho (fun j hj=>(pe j hj).1) (fun j hj=>(po j hj).1)
  have fi : Function.Injective f := by
    intro i j h
    have hcast := iso.injective (congrArg Subtype.val h)
    obtain ⟨x,hx,ex⟩ := represented i.val (by omega)
    obtain ⟨y,hy,ey⟩ := represented j.val (by omega)
    change (walk e o i.val:ZMod N)=(walk e o j.val:ZMod N) at hcast
    rw [ex,ey,castrep x hx,castrep y hy] at hcast
    have eq := (ZMod.natCast_eq_natCast_iff x y N).mp hcast
    change x%N=y%N at eq
    rw [Nat.mod_eq_of_lt (small _ hx),Nat.mod_eq_of_lt (small _ hy)] at eq
    apply Fin.ext
    exact inj (show i.val≤2*m by omega) (show j.val≤2*m by omega) (by rw [ex,ey,eq])
  let g := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fi,by simpa using cardA.symm⟩)
  have edge := walk_edges (m:=m) (N:=N) (l:=t) (e:=e) (o:=o) (by omega) hN he ho
    (fun j hj=>(pe j hj).1) (fun j hj=>(po j hj).1) (by
      intro j hj
      obtain ⟨x,hx,eq⟩ := (pe j hj).2
      rw [eq];exact lift_bounds ht (small x hx)) (by
      intro j hj
      obtain ⟨x,hx,eq⟩ := (po j hj).2
      rw [eq];exact lift_bounds ht (small x hx))
  have finish : ∃ f : Fin (2*m+1) ≃ A, Function.Injective (fun i => (f i : G)+(f (finRotate _ i) : G)) := by
    refine ⟨g,?_⟩
    intro i j eq
    apply edge
    apply iso.injective
    simpa only [map_add, g, Equiv.ofBijective_apply, f] using eq
  let P := fun n => ∃ f : Fin n ≃ A, Function.Injective (fun i => (f i : G)+(f (finRotate _ i) : G))
  exact Eq.mpr (congrArg P cardA) finish

theorem successor_rotate {n : ℕ} (i : Fin n) (hi : i.val+1<n) :
    (finRotate _ i).succ=i.succ+1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have h : i≠Fin.last n := fun eq => by rw [eq] at hi; simp at hi
    apply Fin.ext
    rw [Fin.val_succ,coe_finRotate_of_ne_last h,Fin.val_add_one_of_lt]
    · rfl
    · change i.val+1<n+1;omega

theorem puncture {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G) (x : G)
    (hx : x∉A) (n : ℕ) (size : A.card=n)
    (g : Fin (n+1) ≃ ↥(insert x A : Finset G))
    (good : Function.Injective (fun i => (g i : G)+(g (finRotate _ i) : G))) :
    ∃ f : Fin n ≃ A, Set.InjOn (fun i => (f i : G)+(f (finRotate _ i) : G))
      {i | i.val+1<n} := by
  let x' : ↥(insert x A : Finset G) := ⟨x,mem_insert_self _ _⟩
  let j := g.symm x'
  let idx := fun i : Fin n => j+i.succ
  have hinj : Function.Injective idx := by
    intro a b h
    exact Fin.succ_injective _ (add_left_cancel h)
  have mem (i : Fin n) : (g (idx i) : G) ∈ A := by
    rcases mem_insert.mp (g (idx i)).2 with eq|hs
    · have he : idx i=j := g.injective ((Subtype.ext eq).trans (g.apply_symm_apply x').symm)
      have hz := add_left_cancel (show j+i.succ=j+0 by simpa [idx] using he)
      exact False.elim (Fin.succ_ne_zero i hz)
    · exact hs
  let f : Fin n → A := fun i=>⟨(g (idx i) : G),mem i⟩
  have fi : Function.Injective f := by
    intro i k h
    apply hinj
    apply g.injective
    apply Subtype.ext
    exact congrArg (fun a : A => (a:G)) h
  let p := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fi,by simpa using size.symm⟩)
  have comm (i : Fin n) (hi : i.val+1<n) : idx (finRotate _ i)=finRotate _ (idx i) := by
    dsimp only [idx]
    rw [successor_rotate i hi,finRotate_apply,add_assoc]
  refine ⟨p,?_⟩
  intro i hi k hk eq
  apply hinj
  apply good
  change (g (idx i):G)+(g (idx (finRotate _ i)):G)=
    (g (idx k):G)+(g (idx (finRotate _ k)):G) at eq
  simpa only [comm i hi,comm k hk] using eq

theorem rainbow_path (G : Type) [AddCommGroup G] [Fintype G] (oddG : Odd (Fintype.card G))
    (cyc : IsAddCyclic G) (A : Finset G) (small : 3≤A.card) (ev : Even A.card) :
    ∃ f : Fin A.card ≃ A, Set.InjOn (fun i => (f i : G)+(f (finRotate _ i) : G))
      {i | i.val+1<A.card} := by
  classical
  have lt : A.card<Fintype.card G := by
    have le := A.card_le_univ
    obtain ⟨m,hm⟩ := oddG
    obtain ⟨k,hk⟩ := ev
    omega
  obtain ⟨x,hx⟩ : ∃ x : G,x∉A := by
    by_contra! h
    have he : A=univ := eq_univ_of_forall h
    rw [he,card_univ] at lt;omega
  have sz : (insert x A).card=A.card+1 := card_insert_of_notMem hx
  obtain ⟨k,hk⟩ := ev
  have oddB : Odd (insert x A).card := ⟨k,by omega⟩
  obtain ⟨g,hg⟩ := odd_cyclic_arrangement G oddG cyc (insert x A) (by omega) oddB
  let P := fun n => ∃ g : Fin n ≃ ↥(insert x A : Finset G),
    Function.Injective (fun i => (g i : G)+(g (finRotate _ i) : G))
  obtain ⟨p,hp⟩ := Eq.mp (congrArg P sz) (show P (insert x A).card from ⟨g,hg⟩)
  exact puncture A x hx _ rfl p hp

/-- Repair the sole closing-edge collision in the sparse even case. -/
def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) → IsAddCyclic G →
  ∀ A : Finset G, 6 ≤ A.card → Even A.card → 2*A.card ≤ Fintype.card G →
  ∀ f : Fin A.card ≃ A,
    Set.InjOn (fun i => (f i : G)+(f (finRotate _ i) : G)) {i | i.val+1<A.card} →
    (∃ i j : Fin A.card, i.val+1=A.card ∧ j.val+1<A.card ∧
      (f i : G)+(f (finRotate _ i) : G) = (f j : G)+(f (finRotate _ j) : G)) →
    ∃ g : Fin A.card ≃ A, Function.Injective (fun i => (g i : G)+(g (finRotate _ i) : G))

/-- Repair the sole closing-edge collision in the dense even case. -/
def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) → IsAddCyclic G →
  ∀ A : Finset G, 6 ≤ A.card → Even A.card → Fintype.card G < 2*A.card →
  ∀ f : Fin A.card ≃ A,
    Set.InjOn (fun i => (f i : G)+(f (finRotate _ i) : G)) {i | i.val+1<A.card} →
    (∃ i j : Fin A.card, i.val+1=A.card ∧ j.val+1<A.card ∧
      (f i : G)+(f (finRotate _ i) : G) = (f j : G)+(f (finRotate _ j) : G)) →
    ∃ g : Fin A.card ≃ A, Function.Injective (fun i => (g i : G)+(g (finRotate _ i) : G))

theorem main : H1 → H2 → OMA.R_mo_363834_R1.H1 := by
  classical
  intro h₁ h₂ G _ _ hG cyc A hA
  rcases Nat.even_or_odd A.card with ev|odd
  · have six : 6 ≤ A.card := by obtain ⟨k,hk⟩ := ev; omega
    obtain ⟨f,path⟩ := rainbow_path G hG cyc A (by omega) ev
    let s := fun i : Fin A.card => (f i : G)+(f (finRotate _ i) : G)
    by_cases full : Function.Injective s
    · exact ⟨f,full⟩
    obtain ⟨i,j,eq,ne⟩ : ∃ i j, s i=s j ∧ i≠j := by
      by_contra! h
      exact full (fun a b hab => h a b hab)
    have conflict : ∃ a b : Fin A.card, a.val+1=A.card ∧ b.val+1<A.card ∧ s a=s b := by
      by_cases hi : i.val+1<A.card
      · have hj : ¬ j.val+1<A.card := fun hj => ne (path hi hj eq)
        exact ⟨j,i,by omega,hi,eq.symm⟩
      · have hj : j.val+1<A.card := by
          by_contra h
          exact ne (Fin.ext (by omega))
        exact ⟨i,j,by omega,hj,eq⟩
    rcases le_or_gt (2*A.card) (Fintype.card G) with sparse|dense
    · exact h₁ G hG cyc A six ev sparse f path conflict
    · exact h₂ G hG cyc A six ev dense f path conflict
  · exact odd_cyclic_arrangement G hG cyc A (by omega) odd

end OMA.R_mo_363834_R1_H1_R1
