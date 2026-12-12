import Fast
namespace QuotientWindow
open OMA.S_oeis_a335898
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

theorem rise_h3 : ∃ n, a n=17 ∧ a (n+1)=18 := by
  obtain ⟨j,_,A,B⟩ := certificate 1 4112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨4112+j+2,A,B⟩
#print axioms rise_h3

theorem rise_h4 : ∃ n, a n=33 ∧ a (n+1)=34 := by
  obtain ⟨j,_,A,B⟩ := certificate 2 123070 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨123070+j+2,A,B⟩
#print axioms rise_h4

theorem rise_h5 : ∃ n, a n=65 ∧ a (n+1)=66 := by
  obtain ⟨j,_,A,B⟩ := certificate 3 7756478 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨7756478+j+2,A,B⟩
#print axioms rise_h5

theorem rise_h6 : ∃ n, a n=129 ∧ a (n+1)=130 := by
  obtain ⟨j,_,A,B⟩ := certificate 4 990133951 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨990133951+j+2,A,B⟩
#print axioms rise_h6

theorem rise_h7 : ∃ n, a n=257 ∧ a (n+1)=258 := by
  obtain ⟨j,_,A,B⟩ := certificate 5 251260207614 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨251260207614+j+2,A,B⟩
#print axioms rise_h7

theorem rise_h8 : ∃ n, a n=513 ∧ a (n+1)=514 := by
  obtain ⟨j,_,A,B⟩ := certificate 6 128379814708222 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨128379814708222+j+2,A,B⟩
#print axioms rise_h8

theorem rise_h9 : ∃ n, a n=1025 ∧ a (n+1)=1026 := by
  obtain ⟨j,_,A,B⟩ := certificate 7 131332284817229823 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨131332284817229823+j+2,A,B⟩
#print axioms rise_h9

theorem rise_h10 : ∃ n, a n=2049 ∧ a (n+1)=2050 := by
  obtain ⟨j,_,A,B⟩ := certificate 8 268924122142544496638 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨268924122142544496638+j+2,A,B⟩
#print axioms rise_h10

theorem rise_h12 : ∃ n, a n=8193 ∧ a (n+1)=8194 := by
  obtain ⟨j,_,A,B⟩ := certificate 10 9017378891759323493994479614 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨9017378891759323493994479614+j+2,A,B⟩
#print axioms rise_h12
end QuotientWindow
