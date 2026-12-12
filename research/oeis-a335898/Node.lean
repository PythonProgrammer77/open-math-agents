import Fast
namespace QuotientWindow
def node (V q r : ℕ) (a b c : Bool) := decide (out (short_step a r
  (if q=0 ∨ b=false then 0 else if q=1 ∨ c=false then V else 2*V))=1)

theorem checked_node (i s q r V : ℕ) (a b c : Bool) (hv : 2*v i=V)
    (hq : s/V=q) (hr : s%V=r)
    (A : fast i (1+q)=a) (B : fast i (1+(q-1))=b) (C : fast i (1+(q-2))=c) :
    fast (i+1) s=node V q r a b c := by
  simp only [fast,origin_phase,hv,hq,hr,A,B,C,node]

#print axioms checked_node
end QuotientWindow
