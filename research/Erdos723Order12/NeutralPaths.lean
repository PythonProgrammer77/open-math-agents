import MinimumOrbits

open Configuration Finset
namespace SignedTwelve.MinimumOrbits

private def nb (b : Bool) : ℕ := if b then 1 else 0
def step (v : K) (a : Bool) : K := -v - if a then 1 else 0
def erased (v : K) (a : Bool) : ℕ := nb (a && decide (v= -1))

private theorem path_cell : ∀ (v : K) (a b c : Bool),
    mark (step v c)*mark v*mark (step v a)*mark (step (step v a) b) +
    erased v c + erased v a + erased (step v a) b ≤
    mark v + nb (a && c) + nb (a && b) := by decide

private theorem star_cell : ∀ (v : K) (a b c : Bool),
    mark v*mark (step v a)*mark (step v b)*mark (step v c) +
    erased v a + erased v b + erased v c ≤
    mark v + nb (a && b) + nb (a && c) + nb (b && c) := by decide

def onLine {P L : Type} [Membership P L] [DecidableRel (fun (p : P) (l : L) => p∈l)]
    (l : L) (p : P) : Bool := decide (p∈l)

private theorem single_intersection {P L : Type} [Membership P L] [Fintype P]
    [DecidableRel (fun (p : P) (l : L) => p∈l)] [HasPoints P L] (a b : L) (ne : a≠b) :
    ∑ p : P, nb (onLine a p && onLine b p) = 1 := by
  classical
  obtain ⟨x,hx,unique⟩ := HasPoints.existsUnique_point P L a b ne
  have eqp (p : P) : nb (onLine a p && onLine b p) = if p=x then 1 else 0 := by
    by_cases e : p=x
    · subst p; simp [nb,onLine,hx.1,hx.2]
    · have h : ¬ (p∈a ∧ p∈b) := fun both => e (unique p both)
      simp [nb,onLine,h,e]
  simp [eqp]

theorem path_intersection {P L : Type} [Membership P L] [Fintype P] [HasPoints P L]
    [DecidableRel (fun (p : P) (l : L) => p∈l)]
    (f : P → K) (a b c : L) (ac : a≠c) (ab : a≠b)
    (bigC : 5 ≤ ∑ p, erased (f p) (onLine c p))
    (bigA : 5 ≤ ∑ p, erased (f p) (onLine a p))
    (bigB : 5 ≤ ∑ p, erased (step (f p) (onLine a p)) (onLine b p)) :
    (∑ p, mark (step (f p) (onLine c p))*mark (f p)*mark (step (f p) (onLine a p))*
      mark (step (step (f p) (onLine a p)) (onLine b p))) + 13 ≤ wt f := by
  have s := Finset.sum_le_sum (s:=univ) (fun p _ =>
    path_cell (f p) (onLine a p) (onLine b p) (onLine c p))
  simp only [Finset.sum_add_distrib,single_intersection a c ac,single_intersection a b ab] at s
  unfold wt
  omega

theorem star_intersection {P L : Type} [Membership P L] [Fintype P] [HasPoints P L]
    [DecidableRel (fun (p : P) (l : L) => p∈l)]
    (f : P → K) (a b c : L) (ac : a≠c) (ab : a≠b) (bc : b≠c)
    (bigA : 5 ≤ ∑ p, erased (f p) (onLine a p))
    (bigB : 5 ≤ ∑ p, erased (f p) (onLine b p))
    (bigC : 5 ≤ ∑ p, erased (f p) (onLine c p)) :
    (∑ p, mark (f p)*mark (step (f p) (onLine a p))*mark (step (f p) (onLine b p))*
      mark (step (f p) (onLine c p))) + 12 ≤ wt f := by
  have s := Finset.sum_le_sum (s:=univ) (fun p _ =>
    star_cell (f p) (onLine a p) (onLine b p) (onLine c p))
  simp only [Finset.sum_add_distrib,single_intersection a c ac,single_intersection a b ab,
    single_intersection b c bc] at s
  unfold wt
  omega

/-- The finite graph step in the multiplicity bound for a fixed common subset. -/
theorem common_family_card {V : Type} (F : Finset V) (edge : V → V → Prop)
    (symm : ∀ a b, edge a b → edge b a)
    (close : ∀ a∈F, ∀ b∈F, a≠b → edge a b ∨ ∃ c∈F, edge a c ∧ edge c b)
    (path : ∀ a∈F, ∀ b∈F, ∀ c∈F, ∀ d∈F, edge a b → edge b c → edge c d →
      a≠c → b≠d → a≠d → False)
    (star : ∀ a∈F, ∀ b∈F, ∀ c∈F, ∀ d∈F, edge a b → edge a c → edge a d →
      b≠c → b≠d → c≠d → False) : F.card ≤ 3 := by
  classical
  by_contra! many
  by_cases clique : ∀ a∈F, ∀ b∈F, a≠b → edge a b
  · obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := Finset.three_lt_card_iff.mp many
    exact star a ha b hb c hc d hd (clique a ha b hb ab) (clique a ha c hc ac)
      (clique a ha d hd ad) bc bd cd
  push Not at clique
  obtain ⟨a,ha,b,hb,ab,nab⟩ := clique
  obtain adj | ⟨c,hc,ac,cb⟩ := close a ha b hb ab
  · exact nab adj
  have extra : ∃ d∈F, d∉({a,b,c} : Finset V) := by
    by_contra! h
    have sub : F ⊆ ({a,b,c} : Finset V) := h
    have bound := (Finset.card_le_card sub).trans Finset.card_le_three
    omega
  obtain ⟨d,hd,nd⟩ := extra
  have da : d≠a := fun e => nd (by simp [e])
  have db : d≠b := fun e => nd (by simp [e])
  have dc : d≠c := fun e => nd (by simp [e])
  obtain cd | ⟨y,hy,cy,yd⟩ := close c hc d hd dc.symm
  · exact star c hc a ha b hb d hd (symm a c ac) cb cd ab da.symm db.symm
  by_cases e : y=a
  · subst y
    exact path b hb c hc a ha d hd (symm c b cb) cy yd ab.symm dc.symm db.symm
  exact path a ha c hc y hy d hd ac cy yd (Ne.symm e) dc.symm da.symm

end SignedTwelve.MinimumOrbits
#print axioms SignedTwelve.MinimumOrbits.path_intersection
#print axioms SignedTwelve.MinimumOrbits.star_intersection
#print axioms SignedTwelve.MinimumOrbits.common_family_card
