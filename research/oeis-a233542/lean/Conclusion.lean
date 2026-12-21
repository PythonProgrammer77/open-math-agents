import Verified
import OMAReductions.R_oeis_a233542_R2

namespace Sun

open OMA.R_oeis_a233542_R2

/-- The kernel-checked certificate supplies the initial range of the reduction. -/
theorem initial : H1 :=
  fun n hn hcap => verified n hn (by omega)

/-- Only the two uniform estimates are assumed here. -/
theorem conditional : H2 → H3 → type_of% @OMA.S_oeis_a233542.main :=
  OMA.R_oeis_a233542_R2.main initial

#print axioms OMA.R_oeis_a233542_R2.split_survivor
#print axioms OMA.R_oeis_a233542_R2.main
#print axioms Sun.initial
#print axioms Sun.conditional

end Sun
