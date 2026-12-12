import Mathlib
import OMAStatements.S_oeis_a109385

/- Source attribution for the symmetric rank-run equivalence below: @vick33, upstream proof oeis-a109385.R1.H1 (blob 4c5777fa2c6a4cf4a379c92a5cbf01606e4e2ff7). Knuth and Igarashi give the symmetric rank-run method. -/



/-!
# Growth of the symmetric prime-implicant maximum

A symmetric truth set is specified by the weights it accepts. A maximal face
selects a maximal run [a,b] of accepted weights and has a fixed true
coordinates, b-a free coordinates, and n-b fixed false coordinates.

Duplicate one weight level, or add a false level at either end. Across these
n+3 new words the images of each old run contribute 3(n+1) times its original
number of faces. For n ≥ 3 the average gives the doubling bound. Direct
finite evaluation covers one and two variables.

The symmetric-function counting interpretation is given in OEIS A109385 and
Knuth, The Art of Computer Programming, Volume 4A, §7.1.1, Exercise 116.
-/


open Finset OMA.S_oeis_a109385
namespace SymmetricBelts

abbrev rankSet (f : TruthSet n) := f.image card
def truth (n : ℕ) (w : Finset ℕ) : TruthSet n := (assignments n).filter fun s => s.card∈w

@[simp] theorem mem_assign (s : Assignment n) : s∈assignments n := by simp [assignments]
@[simp] theorem mem_truth {s : Assignment n} : s∈truth n w ↔ s.card∈w := by simp [truth]

theorem sym_truth (n : ℕ) (w : Finset ℕ) : symmetric (truth n w)=true := by
  rw [symmetric,decide_eq_true_eq]
  intro x _ y _ h
  simp [h]

theorem word_rep {f : TruthSet n} (hf : symmetric f=true) : truth n (rankSet f)=f := by
  rw [symmetric,decide_eq_true_eq] at hf
  ext x
  rw [mem_truth]
  exact ⟨fun h => by obtain ⟨y,hy,he⟩ := mem_image.mp h; exact (hf y (mem_assign _) x (mem_assign _) he).mp hy,
    fun h => mem_image.mpr ⟨x,h,rfl⟩⟩

def run (w : Finset ℕ) (a b : ℕ) : Prop :=
  a≤b ∧ (∀ k, a≤k → k≤b → k∈w) ∧ (0<a → a-1∉w) ∧ b+1∉w

noncomputable instance (w : Finset ℕ) (a b : ℕ) : Decidable (run w a b) := Classical.propDecidable _

theorem bounded_word {f : TruthSet n} {k} (h : k∈rankSet f) : k≤n := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  simpa using card_le_univ x

private theorem intermediate {lo hi : Assignment n} (h : lo⊆hi) {k : ℕ}
    (hk : lo.card≤k) (hK : k≤hi.card) : ∃ s, lo⊆s ∧ s⊆hi ∧ s.card=k := by
  have cc := card_sdiff_of_subset h
  obtain ⟨u,hs,hu⟩ := exists_subset_card_eq (by omega : k-lo.card≤(hi\lo).card)
  have hd : Disjoint lo u := disjoint_left.mpr (fun x hx hxu => (mem_sdiff.mp (hs hxu)).2 hx)
  exact ⟨lo∪u,subset_union_left,union_subset h (hs.trans sdiff_subset),
    by rw [card_union_of_disjoint hd,hu]; omega⟩

private theorem imp_iff {lo hi : Assignment n} (h : lo⊆hi) :
    implicant (truth n w) lo hi=true ↔ ∀ k, lo.card≤k → k≤hi.card → k∈w := by
  simp only [implicant,decide_eq_true_eq,mem_powerset,mem_truth]
  constructor
  · intro a k hk hK
    obtain ⟨s,ls,sh,rfl⟩ := intermediate h hk hK
    exact a.2 s sh ls
  · exact fun a => ⟨h, fun s sh ls => a _ (card_le_card ls) (card_le_card sh)⟩

theorem maximal_iff {lo hi : Assignment n} {w : Finset ℕ} (hw : ∀ k∈w,k≤n) (h : lo⊆hi) :
    (implicant (truth n w) lo hi=true ∧
      (∀ i∈lo, implicant (truth n w) (lo.erase i) hi=false) ∧
      (∀ i∈univ \ hi, implicant (truth n w) lo (insert i hi)=false)) ↔
    run w lo.card hi.card := by
  have lt := card_le_card h
  rw [imp_iff h]
  constructor
  · rintro ⟨mid,lower,upper⟩
    refine ⟨lt,mid,?_,?_⟩
    · intro hp hm
      obtain ⟨i,hi'⟩ := card_pos.mp hp
      have z := lower i hi'
      have one : implicant (truth n w) (lo.erase i) hi=true := by
        apply (imp_iff ((erase_subset i lo).trans h)).mpr
        rw [card_erase_of_mem hi']
        intro k hk hK
        by_cases e : k=lo.card-1
        · simpa [e] using hm
        · exact mid _ (by omega) hK
      simp_all
    · intro hm
      have hc := hw _ hm
      have lt' : hi.card < (univ : Assignment n).card := by simpa using hc
      obtain ⟨i,_,out⟩ := exists_mem_notMem_of_card_lt_card lt'
      have z := upper i (by simp [out])
      have one : implicant (truth n w) lo (insert i hi)=true := by
        apply (imp_iff (h.trans (subset_insert ..))).mpr
        rw [card_insert_of_notMem out]
        intro k hk hK
        by_cases e : k=hi.card+1
        · simpa [e] using hm
        · exact mid _ hk (by omega)
      simp_all
  · rintro ⟨_,mid,lower,upper⟩
    refine ⟨mid,?_,?_⟩
    · intro i hi'
      apply Bool.eq_false_iff.mpr
      intro use
      have cl := card_pos.mpr (show lo.Nonempty from ⟨i,hi'⟩)
      have all := (imp_iff ((erase_subset i lo).trans h)).mp use
      rw [card_erase_of_mem hi'] at all
      exact lower cl (all _ le_rfl (by omega))
    · intro i hi'
      have out := (mem_sdiff.mp hi').2
      apply Bool.eq_false_iff.mpr
      intro use
      have all := (imp_iff (h.trans (subset_insert i hi))).mp use
      rw [card_insert_of_notMem out] at all
      exact upper (all _ (by omega) le_rfl)

end SymmetricBelts


namespace OrbitFaces
open Finset OMA.S_oeis_a109385

/-- The signed contribution of an implicant and its one-coordinate extensions.
Support sets may consist of individual assignments or orbit labels. -/
theorem signed_face {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset α) (s T : Finset β) (ext : α → Finset β) :
    (∑ D ∈ E.powerset, if s ∪ D.biUnion ext ⊆ T then (-1:ℤ)^D.card else 0)
    = if s⊆T ∧ ∀ i∈E, ¬ ext i⊆T then 1 else 0 := by
  classical
  by_cases ok : s⊆T
  · let S:=E.filter (fun i => ext i ⊆ T)
    have hfilter : E.powerset.filter (fun D => s ∪ D.biUnion ext ⊆ T)=S.powerset := by
      ext D
      simp only [mem_filter,mem_powerset,union_subset_iff,ok,true_and,biUnion_subset]
      constructor
      · rintro ⟨a,b⟩ i hi
        exact mem_filter.mpr ⟨a hi,b i hi⟩
      · intro h
        exact ⟨fun i hi => (mem_filter.mp (h hi)).1,fun i hi => (mem_filter.mp (h hi)).2⟩
    rw [←sum_filter,hfilter,Finset.sum_powerset_neg_one_pow_card]
    have he : S=∅ ↔ ∀ i∈E, ¬ext i⊆T := by simp [S,Finset.filter_eq_empty_iff]
    simp [ok,he]
  · have never (D : Finset α) : ¬s ∪ D.biUnion ext ⊆ T := by
      intro h; exact ok ((union_subset_iff.mp h).1)
    simp [never,ok]

def points {n : ℕ} (l h : Assignment n) : TruthSet n := h.powerset.filter fun x => l⊆x

/-- The support of a face after assigning any labels to the vertices. -/
theorem pullback_implicant {n : ℕ} {β : Type*} [DecidableEq β]
    (label : Assignment n → β) (t : Finset β) (l h : Assignment n) :
    implicant ((assignments n).filter (fun x => label x∈t)) l h = true ↔
    l⊆h ∧ (points l h).image label ⊆ t := by
  simp only [implicant,decide_eq_true_eq,points,Finset.image_subset_iff]
  constructor
  · rintro ⟨ok,all⟩
    exact ⟨ok,fun x hx => (Finset.mem_filter.mp (all x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)).2⟩
  · rintro ⟨ok,all⟩
    refine ⟨ok,fun x hx hl => Finset.mem_filter.mpr ⟨?_,all x (Finset.mem_filter.mpr ⟨hx,hl⟩)⟩⟩
    simp [assignments]

#print axioms signed_face
#print axioms pullback_implicant
end OrbitFaces

namespace OrbitFaces
open Finset OMA.S_oeis_a109385
variable {n : ℕ}
abbrev P (n : ℕ) := Equiv.Perm (Fin n)
abbrev Flag (n : ℕ) := Assignment n × Assignment n
def prefixSet (n k : ℕ) : Assignment n := univ.filter fun x => x.val<k
theorem prefix_card {k : ℕ} (h : k≤n) : (prefixSet n k).card=k := by
  rw [prefixSet,Fin.card_filter_val_lt,Nat.min_eq_right h]
theorem prefix_sub {i j : ℕ} (h : i≤j) : prefixSet n i⊆prefixSet n j := by
  intro x hx
  simp [prefixSet] at hx ⊢
  omega

def act (g : P n) (a : Assignment n) := a.map g.toEmbedding
@[simp] theorem act_card (g : P n) (a : Assignment n) : (act g a).card=a.card := card_map _
theorem act_sub (g : P n) {a b : Assignment n} (h : a⊆b) : act g a⊆act g b := map_subset_map.mpr h
@[simp] theorem act_comp (g h : P n) (a : Assignment n) : act g (act h a)=act (g*h) a := by
  simp only [act,map_map]; rfl
@[simp] theorem act_one (a : Assignment n) : act (1:P n) a=a := by
  change a.map (Function.Embedding.refl _) = a
  simp
def chain (g : P n) (k : ℕ) := act g (prefixSet n k)
theorem chain_sub (g : P n) {i j : ℕ} (h : i≤j) : chain g i ⊆ chain g j := act_sub g (prefix_sub h)
theorem chain_card (g : P n) {k : ℕ} (h : k≤n) : (chain g k).card=k := by simp [chain,prefix_card h]

private def color (a b : Assignment n) (x : Fin n) : Fin 3 :=
  if x∈a then 0 else if x∈b then 1 else 2

private theorem fiber_size (a b : Assignment n) (ab : a⊆b) (i : Fin 3) :
    Fintype.card {x // color a b x=i} =
      if i=0 then a.card else if i=1 then b.card-a.card else n-b.card := by
  classical
  rw [Fintype.card_subtype]
  fin_cases i
  · simp only [Fin.isValue]
    apply congrArg Finset.card; ext x; simp only [mem_filter,mem_univ,true_and,mem_sdiff,mem_compl]; by_cases ha:x∈a <;> by_cases hb:x∈b <;> simp_all [color]
  · simp only [Fin.isValue]
    rw [←Finset.card_sdiff_of_subset ab]
    apply congrArg Finset.card; ext x; simp only [mem_filter,mem_univ,true_and,mem_sdiff,mem_compl]; by_cases ha:x∈a <;> by_cases hb:x∈b <;> simp_all [color,ab]
  · simp only [Fin.isValue]
    have h : (bᶜ).card=n-b.card := by simp [card_compl]
    rw [←h]
    apply congrArg Finset.card; ext x; simp only [mem_filter,mem_univ,true_and,mem_sdiff,mem_compl]; by_cases ha:x∈a <;> by_cases hb:x∈b <;> simp_all [color] <;> exact hb (ab ha)

private theorem transport_flags {a b c d : Assignment n} (ab : a⊆b) (cd : c⊆d)
    (ac : a.card=c.card) (bd : b.card=d.card) :
    ∃g:P n,act g a=c ∧ act g b=d := by
  classical
  let f:=color a b
  let t:=color c d
  have hc (i : Fin 3) : Fintype.card {x // f x=i}=Fintype.card {x // t x=i} := by
    dsimp [f,t]; rw [fiber_size a b ab,fiber_size c d cd,ac,bd]
  let eqs (i : Fin 3) : {x // f x=i} ≃ {x // t x=i} := Fintype.equivOfCardEq (hc i)
  let g:P n := (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight eqs).trans (Equiv.sigmaFiberEquiv t))
  have hg (x : Fin n) : t (g x)=f x := (eqs (f x) ⟨x,rfl⟩).property
  have class0 (x : Fin n) : g x∈c ↔ x∈a := by
    have h:=hg x
    dsimp [f,t,color] at h
    split at h <;> split at h <;> simp_all <;> split at h <;> simp_all
  have class01 (x : Fin n) : g x∈d ↔ x∈b := by
    have h:=hg x
    dsimp [f,t,color] at h
    by_cases a0 : x∈a
    · exact iff_of_true (cd ((class0 x).mpr a0)) (ab a0)
    have c0 : g x∉c := by simpa [class0] using a0
    simp only [if_neg a0,if_neg c0] at h
    split at h <;> split at h <;> simp_all
  refine ⟨g,?_,?_⟩
  · ext x; obtain ⟨y,rfl⟩:=g.surjective x
    simpa [act] using (class0 y).symm
  · ext x; obtain ⟨y,rfl⟩:=g.surjective x
    simpa [act] using (class01 y).symm

theorem exists_arrange {l h : Assignment n} (lh : l⊆h) :
    ∃g:P n, chain g l.card=l ∧ chain g h.card=h := by
  apply transport_flags (prefix_sub (card_le_card lh)) lh
  · apply prefix_card; simpa using card_le_univ l
  · apply prefix_card; simpa using card_le_univ h

#print axioms exists_arrange
end OrbitFaces

namespace OrbitFaces
open Finset OMA.S_oeis_a109385 SymmetricBelts
variable {n : ℕ}
def MaxFace (f : TruthSet n) (l h : Assignment n) : Prop :=
  implicant f l h=true ∧ (∀i∈l,implicant f (l.erase i) h=false) ∧
    (∀i∈univ\h,implicant f l (insert i h)=false)
def Ends (f : TruthSet n) : Prop := ∀ l h, MaxFace f l h →
  (∀x:Assignment n,x⊆l → x.card+1=l.card → x∉f) ∧
  (∀x:Assignment n,h⊆x → h.card+1=x.card → x∉f)
theorem face_info {f : TruthSet n} {l h : Assignment n} (q : MaxFace f l h) :
    l⊆h ∧ ∀x,l⊆x → x⊆h → x∈f := by
  have t:=q.1
  rw [implicant,decide_eq_true_eq] at t
  exact ⟨t.1,fun x lx xh => t.2 x (mem_powerset.mpr xh) lx⟩

/-- Every order-convex truth set satisfies the boundary condition. -/
theorem ends_convex {f : TruthSet n}
    (conv : ∀ a∈f,∀ b∈f,∀ x:Assignment n,a⊆x → x⊆b → x∈f) : Ends f := by
  intro l h q
  obtain ⟨lh,all⟩:=face_info q
  have lf:=all l Subset.rfl lh
  have hf:=all h lh Subset.rfl
  constructor
  · intro x xl size xf
    have ex : ∃i∈l,i∉x := by
      by_contra! no
      have:=card_le_card (show l⊆x from no)
      omega
    obtain ⟨i,il,ix⟩:=ex
    have yes : implicant f (l.erase i) h=true := by
      rw [implicant,decide_eq_true_eq]
      refine ⟨(erase_subset _ _).trans lh,fun y yh ly => conv x xf h hf y ?_ (mem_powerset.mp yh)⟩
      exact (subset_erase.mpr ⟨xl,ix⟩).trans ly
    have no:=q.2.1 i il
    simp [yes] at no
  · intro x hx size xf
    have ex : ∃i∈x,i∉h := by
      by_contra! no
      have:=card_le_card (show x⊆h from no)
      omega
    obtain ⟨i,ix,ih⟩:=ex
    have yes : implicant f l (insert i h)=true := by
      rw [implicant,decide_eq_true_eq]
      exact ⟨lh.trans (subset_insert _ _),fun y yh ly =>
        conv l lf x xf y ly ((mem_powerset.mp yh).trans (insert_subset ix hx))⟩
    have no:=q.2.2 i (by simpa using ih)
    simp [yes] at no

noncomputable def faces (f : TruthSet n) : Finset (Flag n) := by
  classical
  let T:Finset ((h : Assignment n) × Assignment n) :=
    (assignments n).sigma fun h => h.powerset.filter fun l => MaxFace f l h
  exact T.image fun t => (t.2,t.1)
theorem faces_card (f : TruthSet n) : (faces f).card=primeCount f := by
  classical
  rw [faces,card_image_of_injective,card_sigma]
  · unfold primeCount
    apply sum_congr rfl
    intro hi _
    apply congrArg Finset.card
    ext lo
    simp [MaxFace]
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    rcases Prod.mk.inj h with ⟨rfl,rfl⟩; rfl
theorem in_faces {f : TruthSet n} {l h : Assignment n} :
    (l,h)∈faces f ↔ MaxFace f l h := by
  classical
  constructor
  · rintro z
    obtain ⟨⟨a,b⟩,hm,e⟩:=mem_image.mp z
    rcases Prod.mk.inj e with ⟨rfl,rfl⟩
    exact (mem_filter.mp (mem_sigma.mp hm).2).2
  · intro q
    apply mem_image.mpr
    refine ⟨⟨h,l⟩,mem_sigma.mpr ⟨?_,mem_filter.mpr ⟨mem_powerset.mpr (face_info q).1,q⟩⟩,rfl⟩
    simp [assignments]

def word (f : TruthSet n) (g : P n) : Finset ℕ := (range (n+1)).filter fun k => chain g k∈f
theorem word_bounded (f : TruthSet n) (g : P n) : ∀ k∈word f g,k≤n :=
  fun k hk => by have:=mem_range.mp (mem_filter.mp hk).1; omega

theorem sees_run {f : TruthSet n} (hd : Ends f) {l h : Assignment n} (q : MaxFace f l h)
    {g : P n} (al : chain g l.card=l) (ah : chain g h.card=h) :
    run (word f g) l.card h.card := by
  obtain ⟨lh,inside⟩:=face_info q
  have hbn : h.card≤n := by simpa using card_le_univ h
  have han:=le_trans (card_le_card lh) hbn
  obtain ⟨down,up⟩:=hd l h q
  refine ⟨card_le_card lh,?_,?_,?_⟩
  · intro k lo hi
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega),inside _ ?_ ?_⟩
    · rw [←al];exact chain_sub g lo
    · rw [←ah];exact chain_sub g hi
  · intro pos hm
    apply down (chain g (l.card-1)) _ _ (mem_filter.mp hm).2
    · exact (chain_sub g (show l.card-1≤l.card by omega)).trans al.subset
    · rw [chain_card g (by omega)];omega
  · intro hm
    have bn:=word_bounded f g _ hm
    apply up (chain g (h.card+1)) _ _ (mem_filter.mp hm).2
    · exact ah.symm.subset.trans (chain_sub g (show h.card≤h.card+1 by omega))
    · rw [chain_card g bn]

#print axioms ends_convex
#print axioms sees_run
end OrbitFaces

namespace OrbitFaces
open Finset OMA.S_oeis_a109385 SymmetricBelts
variable {n : ℕ}
noncomputable def arrange (q : Flag n) : P n :=
  if h:q.1⊆q.2 then (exists_arrange h).choose else 1
theorem arranged (q : Flag n) (h : q.1⊆q.2) :
    chain (arrange q) q.1.card=q.1 ∧ chain (arrange q) q.2.card=q.2 := by
  simp only [arrange,dif_pos h]
  exact (exists_arrange h).choose_spec

def pull (g : P n) (q : Flag n) : Flag n := (act g⁻¹ q.1,act g⁻¹ q.2)
noncomputable def encode (t : P n × Flag n) : (_ : P n) × Flag n :=
  let y:=pull t.1 t.2
  ⟨t.1*arrange y,y⟩
theorem encode_inj : Function.Injective (@encode n) := by
  rintro ⟨g,q⟩ ⟨h,r⟩ e
  have second : pull g q=pull h r := congrArg Sigma.snd e
  have first : g*arrange (pull g q)=h*arrange (pull h r) := congrArg Sigma.fst e
  rw [second] at first
  obtain rfl : g=h := mul_right_cancel first
  have q1:=congrArg (fun z:Flag n => act g z.1) second
  have q2:=congrArg (fun z:Flag n => act g z.2) second
  simp [pull] at q1 q2
  exact congrArg (Prod.mk g) (Prod.ext q1 q2)

theorem encode_mem {f : TruthSet n} (hd : Ends f) (t : P n × Flag n) (inQ : t.2∈faces f) :
    (encode t).2∈faces (truth n (word f (encode t).1)) := by
  rcases t with ⟨g,l,h⟩
  let y:=pull g (l,h)
  let p:=g*arrange y
  change (y.1,y.2)∈faces (truth n (word f p))
  have q:=in_faces.mp inQ
  have yl : y.1⊆y.2 := act_sub g⁻¹ (face_info q).1
  obtain ⟨al,ah⟩:=arranged y yl
  have eqlo : y.1.card=l.card := by simp [y,pull]
  have eqhi : y.2.card=h.card := by simp [y,pull]
  have lfix: chain p l.card=l := by
    rw [←eqlo]
    change act (g*arrange y) _=l
    rw [←act_comp,show act (arrange y) (prefixSet n y.1.card)=y.1 from al]
    simp [y,pull]
  have hfix: chain p h.card=h := by
    rw [←eqhi]
    change act (g*arrange y) _=h
    rw [←act_comp,show act (arrange y) (prefixSet n y.2.card)=y.2 from ah]
    simp [y,pull]
  exact in_faces.mpr ((maximal_iff (word_bounded f p) yl).mpr
    (by rw [eqlo,eqhi]; exact sees_run hd q lfix hfix))

/-- Every function with exposed lower and upper endpoints on each maximal
face is bounded by the canonical symmetric supremum, in every dimension. -/
theorem bounded_by_symmetric {f : TruthSet n} (hd : Ends f) :
    primeCount f ≤ ((functionsOn n).filter (fun g => symmetric g=true)).sup primeCount := by
  classical
  let G : Finset (P n):=univ
  let best:=((functionsOn n).filter (fun g => symmetric g=true)).sup primeCount
  let image:Finset ((_ : P n) × Flag n) := G.sigma fun g => faces (truth n (word f g))
  have bound : (G ×ˢ faces f).card ≤ image.card := by
    apply card_le_card_of_injOn encode _ encode_inj.injOn
    intro t ht
    exact mem_sigma.mpr ⟨mem_univ _,encode_mem hd t (mem_product.mp ht).2⟩
  have single (g : P n) : primeCount (truth n (word f g))≤best := by
    apply le_sup
    apply mem_filter.mpr
    refine ⟨?_,sym_truth ..⟩
    simp [functionsOn,assignments]
  have gp : 0<G.card := card_pos.mpr ⟨1,mem_univ _⟩
  apply Nat.le_of_mul_le_mul_left _ gp
  calc
    G.card*primeCount f = (G ×ˢ faces f).card := by simp [faces_card]
    _ ≤ image.card := bound
    _ = ∑ g∈G, primeCount (truth n (word f g)) := by simp [image,card_sigma,faces_card]
    _ ≤ ∑ _∈G, best := sum_le_sum fun g _ => single g
    _ = G.card*best := by simp

theorem convex_bound {f : TruthSet n}
    (conv : ∀ a∈f,∀ b∈f,∀ x:Assignment n,a⊆x → x⊆b → x∈f) :
    primeCount f ≤ ((functionsOn n).filter (fun g => symmetric g=true)).sup primeCount :=
  bounded_by_symmetric (ends_convex conv)

#print axioms encode_inj
#print axioms bounded_by_symmetric
#print axioms convex_bound
end OrbitFaces

namespace OrbitFaces
open Finset OMA.S_oeis_a109385 SymmetricBelts
variable {n : ℕ}

/-- An upward edge whose two endpoints satisfy the Boolean function. -/
def step (f : TruthSet n) (x y : Assignment n) : Prop :=
  x∈f ∧ y∈f ∧ x⊆y ∧ x.card+1=y.card

private theorem face_path {f : TruthSet n} {l h : Assignment n} (lh : l⊆h)
    (all : ∀x,l⊆x → x⊆h → x∈f) : Relation.ReflTransGen (step f) l h := by
  by_cases e:l=h
  · subst h; exact .refl
  have ex : ∃i∈h,i∉l := by
    by_contra! no
    exact e (le_antisymm lh no)
  obtain ⟨i,ih,il⟩:=ex
  have le : l⊆h.erase i := subset_erase.mpr ⟨lh,il⟩
  have sub:=erase_subset i h
  have path:=face_path le (fun x a b=>all x a (b.trans sub))
  exact path.tail ⟨all _ le sub,all _ lh Subset.rfl,sub,by
    rw [card_erase_of_mem ih]; have:=card_pos.mpr ⟨i,ih⟩;omega⟩
termination_by h.card
decreasing_by exact card_erase_lt_of_mem ih

/-- It suffices that the endpoints of any upward path of true vertices fill
their interval. In particular this holds for separate order-convex components. -/
def FillsPaths (f : TruthSet n) : Prop :=
  ∀x∈f,∀ y∈f,Relation.ReflTransGen (step f) x y → ∀z:Assignment n,x⊆z → z⊆y → z∈f

theorem ends_paths {f : TruthSet n} (fill : FillsPaths f) : Ends f := by
  intro l h q
  obtain ⟨lh,all⟩:=face_info q
  have lf:=all l Subset.rfl lh
  have hf:=all h lh Subset.rfl
  have path:=face_path lh all
  constructor
  · intro x xl size xf
    have ex : ∃i∈l,i∉x := by
      by_contra! no
      have:=card_le_card (show l⊆x from no);omega
    obtain ⟨i,il,ix⟩:=ex
    have longer:=path.head (show step f x l from ⟨xf,lf,xl,size⟩)
    have yes: implicant f (l.erase i) h=true := by
      rw [implicant,decide_eq_true_eq]
      refine ⟨(erase_subset _ _).trans lh,fun y yh ly =>
        fill x xf h hf longer y ((subset_erase.mpr ⟨xl,ix⟩).trans ly) (mem_powerset.mp yh)⟩
    have no:=q.2.1 i il
    simp [yes] at no
  · intro x hx size xf
    have ex : ∃i∈x,i∉h := by
      by_contra! no
      have:=card_le_card (show x⊆h from no);omega
    obtain ⟨i,ix,ih⟩:=ex
    have longer:=path.tail (show step f h x from ⟨hf,xf,hx,size⟩)
    have yes : implicant f l (insert i h)=true := by
      rw [implicant,decide_eq_true_eq]
      exact ⟨lh.trans (subset_insert _ _),fun y yh ly =>
        fill l lf x xf longer y ly ((mem_powerset.mp yh).trans (insert_subset ix hx))⟩
    have no:=q.2.2 i (by simpa using ih)
    simp [yes] at no

theorem filled_path_bound {f : TruthSet n} (fill : FillsPaths f) :
    primeCount f ≤ ((functionsOn n).filter (fun g => symmetric g=true)).sup primeCount :=
  bounded_by_symmetric (ends_paths fill)

#print axioms filled_path_bound
end OrbitFaces

namespace OrbitFaces
open Finset OMA.S_oeis_a109385
variable {n : ℕ}

/-- Whenever three true vertices follow an upward two-edge path around a
coordinate square, the fourth vertex is also true. -/
def Diamonds (f : TruthSet n) : Prop :=
  ∀ b∈f,∀ i j:Fin n,i∉b → j∉b → i≠j → insert i b∈f →
    insert j (insert i b)∈f → insert j b∈f

private theorem descend {f : TruthSet n} (diamond : Diamonds f) {a b : Assignment n}
    (ab : a⊆b) (j : Fin n) (out : j∉b) (all : ∀x,a⊆x → x⊆b → x∈f)
    (top : insert j b∈f) : insert j a∈f := by
  by_cases eq:a=b
  · simpa [eq] using top
  have ex : ∃i∈b,i∉a := by
    by_contra! h
    exact eq (le_antisymm ab h)
  obtain ⟨i,ib,ia⟩:=ex
  have low : a⊆b.erase i := subset_erase.mpr ⟨ab,ia⟩
  have sub:=erase_subset i b
  have prev:=diamond (b.erase i) (all _ low sub) i j (notMem_erase _ _) (fun h=>out (sub h))
    (by rintro rfl;exact out ib) (by simpa [insert_erase ib] using all b ab Subset.rfl)
    (by simpa [insert_erase ib] using top)
  exact descend diamond low j (fun h=>out (sub h)) (fun x h k=>all _ h (k.trans sub)) prev
termination_by b.card
decreasing_by exact card_erase_lt_of_mem ib

private theorem step_insert {f : TruthSet n} {a b : Assignment n} (s : step f a b) :
    ∃i:Fin n, i∉a ∧ b=insert i a := by
  obtain ⟨_,_,le,card⟩:=s
  have ex : ∃i∈b,i∉a := by
    by_contra! h
    have:=card_le_card (show b⊆a from h);omega
  obtain ⟨i,ib,ia⟩:=ex
  exact ⟨i,ia,(eq_of_subset_of_card_le (insert_subset ib le)
    (by rw [card_insert_of_notMem ia,card])).symm⟩

private theorem path_subset {f : TruthSet n} {a b : Assignment n}
    (p : Relation.ReflTransGen (step f) a b) : a⊆b := by
  induction p with
  | refl => exact Subset.rfl
  | tail _ s ih => exact ih.trans s.2.2.1

theorem fills_of_diamonds {f : TruthSet n} (d : Diamonds f) : FillsPaths f := by
  intro a af z zf path
  induction path with
  | refl => intro x ax xa; simpa [le_antisymm ax xa] using af
  | @tail y z path s ih =>
    have yf:=s.1
    have ay:=path_subset path
    obtain ⟨j,jy,rfl⟩:=step_insert s
    intro x ax xz
    have inside : ∀t,a⊆t → t⊆y → t∈f := ih yf
    by_cases jx:j∈x
    · have low : x.erase j⊆y := subset_insert_iff.mp xz
      have sub : a⊆x.erase j := subset_erase.mpr ⟨ax,fun h=>jy (ay h)⟩
      have filled := descend d low j jy (fun t l h=>inside t (sub.trans l) h) zf
      simpa [insert_erase jx] using filled
    · exact inside x ax ((subset_insert_iff_of_notMem jx).mp xz)

theorem diamond_bound {f : TruthSet n} (d : Diamonds f) :
    primeCount f ≤ ((functionsOn n).filter (fun g => symmetric g=true)).sup primeCount :=
  filled_path_bound (fills_of_diamonds d)

#print axioms diamond_bound
end OrbitFaces

namespace OrbitFaces
open Finset OMA.S_oeis_a109385
open scoped symmDiff
variable {n : ℕ}
def turn (m x : Assignment n) := x ∆ m
@[simp] theorem turn_invol (m x : Assignment n) : turn m (turn m x)=x := by
  ext i; simp only [turn,mem_symmDiff]; tauto
def rotated (m : Assignment n) (f : TruthSet n) :=
  (assignments n).filter fun x => turn m x∈f
@[simp] theorem in_rot {m x : Assignment n} {f : TruthSet n} : x∈rotated m f ↔ turn m x∈f := by
  simp [rotated,assignments]
@[simp] theorem rot_invol (m : Assignment n) (f : TruthSet n) : rotated m (rotated m f)=f := by ext; simp

def turnFlag (m : Assignment n) (q : Flag n) : Flag n :=
  ((q.1\m) ∪ (m\q.2),(q.2\m) ∪ (m\q.1))
@[simp] theorem flag_invol (m : Assignment n) (q : Flag n) : turnFlag m (turnFlag m q)=q := by
  apply Prod.ext <;> ext x <;> simp only [turnFlag,mem_union,mem_sdiff] <;> tauto

def within (q r : Flag n) := r.1⊆q.1 ∧ q.2⊆r.2
theorem turn_within (m : Assignment n) {q r : Flag n} (h : within q r) :
    within (turnFlag m q) (turnFlag m r) := by
  rcases h with ⟨a,b⟩
  constructor <;> intro x hx <;> simp only [turnFlag,mem_union,mem_sdiff] at hx ⊢ <;> grind
theorem turn_valid (m : Assignment n) {q : Flag n} (h : q.1⊆q.2) :
    (turnFlag m q).1⊆(turnFlag m q).2 := by
  intro x hx
  simp only [turnFlag,mem_union,mem_sdiff] at hx ⊢
  grind
theorem turn_point (m x : Assignment n) : turnFlag m (x,x) = (turn m x,turn m x) := by
  apply Prod.ext <;> ext t <;> simp only [turnFlag,turn,mem_symmDiff,mem_union,mem_sdiff] <;> tauto

private theorem imp_turn_one {f : TruthSet n} (m : Assignment n) {q : Flag n}
    (h : implicant f q.1 q.2=true) : implicant (rotated m f) (turnFlag m q).1 (turnFlag m q).2=true := by
  rw [implicant,decide_eq_true_eq] at h ⊢
  refine ⟨turn_valid m h.1,fun x upper lower => in_rot.mpr ?_⟩
  have inn : within (x,x) (turnFlag m q) := ⟨lower,mem_powerset.mp upper⟩
  have inv:=turn_within m inn
  rw [turn_point,flag_invol] at inv
  exact h.2 _ (mem_powerset.mpr inv.2) inv.1

theorem imp_turn {f : TruthSet n} (m : Assignment n) {q : Flag n} :
    implicant (rotated m f) (turnFlag m q).1 (turnFlag m q).2=true ↔ implicant f q.1 q.2=true :=
  ⟨fun h=>by simpa using imp_turn_one m h,imp_turn_one m⟩

private theorem restrict_imp {f : TruthSet n} {q r : Flag n} (qr : within q r) (ok : q.1⊆q.2)
    (h : implicant f r.1 r.2=true) : implicant f q.1 q.2=true := by
  rw [implicant,decide_eq_true_eq] at h ⊢
  exact ⟨ok,fun x hx lo=>h.2 _ (mem_powerset.mpr ((mem_powerset.mp hx).trans qr.2)) (qr.1.trans lo)⟩

theorem max_global {f : TruthSet n} {q : Flag n} :
    MaxFace f q.1 q.2 ↔ implicant f q.1 q.2=true ∧
    ∀ r:Flag n,within q r → implicant f r.1 r.2=true → q=r := by
  rcases q with ⟨l,h⟩
  constructor
  · intro a
    refine ⟨a.1,?_⟩
    rintro ⟨u,v⟩ ⟨ul,hv⟩ imp
    have lh:=(face_info a).1
    apply Prod.ext
    · apply le_antisymm _ ul
      intro i il
      by_contra iu
      have t := restrict_imp (q:=(l.erase i,h)) (r:=(u,v)) ⟨subset_erase.mpr ⟨ul,iu⟩,hv⟩
        ((erase_subset _ _).trans lh) imp
      have no:=a.2.1 i il
      simp [t] at no
    · apply le_antisymm hv
      intro i iv
      by_contra ih
      have t:=restrict_imp (q:=(l,insert i h)) (r:=(u,v)) ⟨ul,insert_subset iv hv⟩
        (lh.trans (subset_insert _ _)) imp
      have no:=a.2.2 i (by simpa using ih)
      simp [t] at no
  · rintro ⟨yes,maximal⟩
    refine ⟨yes,?_,?_⟩
    · intro i il
      apply Bool.eq_false_iff.mpr
      intro imp
      have eq:=congrArg Prod.fst (maximal (l.erase i,h) ⟨erase_subset _ _,Subset.rfl⟩ imp)
      change l=l.erase i at eq
      exact (notMem_erase i l) (eq ▸ il)
    · intro i ih
      apply Bool.eq_false_iff.mpr
      intro imp
      have eq:=congrArg Prod.snd (maximal (l,insert i h) ⟨Subset.rfl,subset_insert _ _⟩ imp)
      have im : i∈h := by change h=insert i h at eq; rw [eq]; simp
      exact (mem_sdiff.mp ih).2 im

theorem max_turn_one {f : TruthSet n} (m : Assignment n) {q : Flag n} (s : MaxFace f q.1 q.2) :
    MaxFace (rotated m f) (turnFlag m q).1 (turnFlag m q).2 := by
  apply max_global.mpr
  refine ⟨imp_turn_one m s.1,?_⟩
  intro r sub h
  have within' := turn_within m sub
  rw [flag_invol] at within'
  have hi:=imp_turn_one m h
  rw [rot_invol] at hi
  have eq:=(max_global.mp s).2 (turnFlag m r) within' hi
  simpa using congrArg (turnFlag m) eq

theorem rotate_count (m : Assignment n) (f : TruthSet n) : primeCount (rotated m f)=primeCount f := by
  have mono (f : TruthSet n) : primeCount f≤primeCount (rotated m f) := by
    rw [←faces_card,←faces_card]
    apply card_le_card_of_injOn (turnFlag m)
    · rintro ⟨a,b⟩ h
      exact in_faces.mpr (max_turn_one m (in_faces.mp h))
    · exact (show Function.Injective (turnFlag m) from
        fun a b h=>by simpa using congrArg (turnFlag m) h).injOn
  exact le_antisymm (by simpa using mono (rotated m f)) (mono f)

#print axioms rotate_count
end OrbitFaces

namespace OrbitFaces
open Finset OMA.S_oeis_a109385
variable {n : ℕ}
def toggle (i : Fin n) (x : Assignment n) := turn {i} x
private theorem comm_toggle (m x : Assignment n) (i : Fin n) :
    toggle i (turn m x)=turn m (toggle i x) := by
  ext k; simp only [toggle,turn,mem_symmDiff,mem_singleton];tauto
private theorem toggle_add {x : Assignment n} {j : Fin n} (h : j∉x) : toggle j x=insert j x := by
  ext i; simp only [toggle,turn,mem_symmDiff,mem_singleton,mem_insert];grind
private theorem toggle_del {x : Assignment n} {j : Fin n} (h : j∉x) : toggle j (insert j x)=x := by
  rw [←toggle_add h]; exact turn_invol _ _

/-- Each square with three true vertices gives one parity equation for the
coordinate reversals: its missing corner must have both bits equal after reversal. -/
def Compatible (f : TruthSet n) (m : Assignment n) : Prop :=
  ∀x:Assignment n,∀ i j:Fin n,i≠j → x∉f → toggle i x∈f → toggle j x∈f →
    toggle j (toggle i x)∈f → (i∈turn m x ↔ j∈turn m x)

theorem diamonds_of_signs {f : TruthSet n} {m : Assignment n} (s : Compatible f m) :
    Diamonds (rotated m f) := by
  intro b bot i j ib jb neq mid top
  by_contra miss
  let v:=insert j b
  have iv : i∉v := by simp [v,neq,ib]
  have jv : j∈v := by simp [v]
  have diag : toggle j (toggle i v)=insert i b := by
    rw [toggle_add iv]
    change toggle j (insert i (insert j b))=insert i b
    rw [insert_comm i j,toggle_del (by simp [Ne.symm neq,jb])]
  have ii : toggle i (turn m v)∈f := by
    rw [comm_toggle,toggle_add iv]
    change turn m (insert i (insert j b))∈f
    rw [insert_comm i j]
    exact in_rot.mp top
  have jj : toggle j (turn m v)∈f := by
    rw [comm_toggle]
    change turn m (toggle j (insert j b))∈f
    rw [toggle_del jb]
    exact in_rot.mp bot
  have ij : toggle j (toggle i (turn m v))∈f := by
    rw [comm_toggle,comm_toggle,diag]
    exact in_rot.mp mid
  have e:=s (turn m v) i j neq (fun h=>miss (in_rot.mpr h)) ii jj ij
  rw [turn_invol] at e
  exact iv (e.mpr jv)

theorem signed_square_bound {f : TruthSet n} {m : Assignment n} (s : Compatible f m) :
    primeCount f ≤ ((functionsOn n).filter (fun g => symmetric g=true)).sup primeCount := by
  rw [←rotate_count m f]
  exact diamond_bound (diamonds_of_signs s)

#print axioms signed_square_bound
end OrbitFaces

namespace OrbitFaces
open Finset OMA.S_oeis_a109385
def table (n mask : ℕ) : TruthSet n := (assignments n).filter fun s => mask.testBit (∑i∈s,2^i.val)
def peak : TruthSet 5 := table 5 2080237503
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem peak_count : primeCount peak=29 := by decide +kernel

theorem peak_incompatible (m : Assignment 5) : ¬Compatible peak m := by
  intro h
  let a:Assignment 5:={1,2}
  let b:Assignment 5:={0,1,3}
  have x:=h a 0 1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y:=h b 0 1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp [turn,mem_symmDiff,a,b] at x y
  tauto

#print axioms peak_count
#print axioms peak_incompatible
end OrbitFaces
