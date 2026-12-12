import Moving
namespace Rule137
theorem axis_guard_0 (v10_5 v10_6 v10_7 v11_6 v12_5 v12_6 v12_7 v20_4 v20_5 v20_6 v20_7 v20_8 v21_5 v21_6 v21_7 v30_5 v30_6 v30_7 v31_6 v40_5 v40_7 v41_4 v41_5 v41_6 v41_7 v41_8 v42_5 v42_6 v42_7 v43_6 v50_4 v50_5 v50_6 v50_7 v50_8 v51_5 v51_7 v52_5 v52_6 v52_7 v53_6 v60_5 v60_7 : Bool)
    (h0 : v10_5 = true → v10_6 = true)
    (h1 : v20_6 = rule v10_6 v11_6 v11_6 v10_7 v10_5)
    (h2 : v10_7 = true → v10_6 = true)
    (h3 : v11_6 = true → v10_6 = true)
    (h4 : v30_5 = rule v20_5 v21_5 v21_5 v20_6 v20_4)
    (h5 : v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5)
    (h6 : v30_7 = rule v20_7 v21_7 v21_7 v20_8 v20_6)
    (h7 : v40_5 = true → v41_5 = true)
    (h8 : v40_7 = true → v41_7 = true)
    (h9 : v41_4 = true → v41_5 = true)
    (h10 : v51_5 = rule v41_5 v42_5 v40_5 v41_6 v41_4)
    (h11 : v51_7 = rule v41_7 v42_7 v40_7 v41_8 v41_6)
    (h12 : v41_8 = true → v41_7 = true)
    (h13 : v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5)
    (h14 : v50_5 = true → v50_6 = true)
    (h15 : v50_5 = true → v50_4 = true)
    (h16 : v60_5 = rule v50_5 v51_5 v51_5 v50_6 v50_4)
    (h17 : v50_7 = true → v50_8 = true)
    (h18 : v50_7 = true → v50_6 = true)
    (h19 : v60_7 = rule v50_7 v51_7 v51_7 v50_8 v50_6)
    (window : ((((((((((v10_6 && !v20_5) && !v20_6) && !v20_7) && v30_6) && !v40_5) && !v40_7) && !v60_5) && !v60_7) && !(!v20_4 && !v30_5)) && !(!v20_8 && !v30_7)) = false) :
    (((((guarded true v12_6 v11_6 v12_7 v12_5) || (guarded false v21_6 v20_6 v21_7 v21_5)) || (guarded true v30_6 v31_6 v30_7 v30_5)) || (guarded false v41_6 v42_6 v41_7 v41_5)) || (guarded true v52_6 v53_6 v52_7 v52_5)) = true := by
  by_contra h
  have ng : (((((guarded true v12_6 v11_6 v12_7 v12_5) || (guarded false v21_6 v20_6 v21_7 v21_5)) || (guarded true v30_6 v31_6 v30_7 v30_5)) || (guarded false v41_6 v42_6 v41_7 v41_5)) || (guarded true v52_6 v53_6 v52_7 v52_5)) = false := Bool.eq_false_of_not_eq_true h
  simp only [Bool.or_eq_false_iff] at ng
  obtain ⟨⟨⟨⟨g0,g1⟩,g2⟩,g3⟩,g4⟩ := ng
  have leaf0 : (v10_6) = true := by
    by_contra hh
    have wrong : (v10_6) = false := Bool.eq_false_of_not_eq_true hh
    have k0 : v12_6 = true := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded true v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = true)) v12_6 v11_6 v12_7 v12_5 g0
    have k1 : v21_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false)) v21_6 v20_6 v21_7 v21_5 g1
    have k2 : v20_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false)) v21_6 v20_6 v21_7 v21_5 g1 k1
    have k3 : v21_7 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false)) v21_6 v20_6 v21_7 v21_5 g1 k1 k2
    have k4 : v21_5 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false) → (v21_5 = false)) v21_6 v20_6 v21_7 v21_5 g1 k1 k2 k3
    have k5 : v30_6 = true := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded true v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = true)) v30_6 v31_6 v30_7 v30_5 g2
    have k6 : v20_7 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k1 k2 k5
    have k7 : v20_5 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false) → (v20_5 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k1 k2 k5 k6
    have k8 : v41_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false)) v41_6 v42_6 v41_7 v41_5 g3
    have k9 : v42_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false)) v41_6 v42_6 v41_7 v41_5 g3 k8
    have k10 : v41_7 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false)) v41_6 v42_6 v41_7 v41_5 g3 k8 k9
    have k11 : v40_7 = false := (by decide : ∀ (v40_7 v41_7 : Bool), (v40_7 = true → v41_7 = true) → (v41_7 = false) → (v40_7 = false)) v40_7 v41_7 h8 k10
    have k12 : v41_8 = false := (by decide : ∀ (v41_8 v41_7 : Bool), (v41_8 = true → v41_7 = true) → (v41_7 = false) → (v41_8 = false)) v41_8 v41_7 h12 k10
    have k13 : v41_5 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false) → (v41_5 = false)) v41_6 v42_6 v41_7 v41_5 g3 k8 k9 k10
    have k14 : v40_5 = false := (by decide : ∀ (v40_5 v41_5 : Bool), (v40_5 = true → v41_5 = true) → (v41_5 = false) → (v40_5 = false)) v40_5 v41_5 h7 k13
    have k15 : v41_4 = false := (by decide : ∀ (v41_4 v41_5 : Bool), (v41_4 = true → v41_5 = true) → (v41_5 = false) → (v41_4 = false)) v41_4 v41_5 h9 k13
    have k16 : v52_6 = true := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded true v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = true)) v52_6 v53_6 v52_7 v52_5 g4
    have k17 : v43_6 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k8 k9 k16
    have k18 : v42_7 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k8 k9 k16 k17
    have k19 : v51_7 = true := (by decide : ∀ (v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 : Bool), (v51_7 = rule v41_7 v42_7 v40_7 v41_8 v41_6) → (v41_6 = false) → (v41_7 = false) → (v40_7 = false) → (v41_8 = false) → (v42_7 = false) → (v51_7 = true)) v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 h11 k8 k10 k11 k12 k18
    have k20 : v42_5 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false) → (v42_5 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k8 k9 k16 k17 k18
    have k21 : v51_5 = true := (by decide : ∀ (v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 : Bool), (v51_5 = rule v41_5 v42_5 v40_5 v41_6 v41_4) → (v41_6 = false) → (v41_5 = false) → (v40_5 = false) → (v41_4 = false) → (v42_5 = false) → (v51_5 = true)) v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 h10 k8 k13 k14 k15 k20
    have k22 : v10_6 = false := (by decide : ∀ (v10_6 : Bool), ((v10_6) = false) → (v10_6 = false)) v10_6 wrong
    have k23 : v10_5 = false := (by decide : ∀ (v10_5 v10_6 : Bool), (v10_5 = true → v10_6 = true) → (v10_6 = false) → (v10_5 = false)) v10_5 v10_6 h0 k22
    have k24 : v10_7 = false := (by decide : ∀ (v10_7 v10_6 : Bool), (v10_7 = true → v10_6 = true) → (v10_6 = false) → (v10_7 = false)) v10_7 v10_6 h2 k22
    have k25 : v11_6 = true := (by decide : ∀ (v20_6 v10_6 v11_6 v10_7 v10_5 : Bool), (v20_6 = rule v10_6 v11_6 v11_6 v10_7 v10_5) → (v20_6 = false) → (v10_6 = false) → (v10_5 = false) → (v10_7 = false) → (v11_6 = true)) v20_6 v10_6 v11_6 v10_7 v10_5 h1 k2 k22 k23 k24
    exact (by decide : ∀ (v11_6 v10_6 : Bool), (v11_6 = true → v10_6 = true) → (v10_6 = false) → (v11_6 = true) → (False)) v11_6 v10_6 h3 k22 k25
  have leaf1 : (!v20_5) = true := by
    by_contra hh
    have wrong : (!v20_5) = false := Bool.eq_false_of_not_eq_true hh
    have k27 : v12_6 = true := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded true v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = true)) v12_6 v11_6 v12_7 v12_5 g0
    have k28 : v21_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false)) v21_6 v20_6 v21_7 v21_5 g1
    have k29 : v20_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false)) v21_6 v20_6 v21_7 v21_5 g1 k28
    have k30 : v21_7 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false)) v21_6 v20_6 v21_7 v21_5 g1 k28 k29
    have k31 : v21_5 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false) → (v21_5 = false)) v21_6 v20_6 v21_7 v21_5 g1 k28 k29 k30
    have k32 : v30_6 = true := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded true v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = true)) v30_6 v31_6 v30_7 v30_5 g2
    have k33 : v20_7 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k28 k29 k32
    have k34 : v20_5 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false) → (v20_5 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k28 k29 k32 k33
    have k35 : v41_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false)) v41_6 v42_6 v41_7 v41_5 g3
    have k36 : v42_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false)) v41_6 v42_6 v41_7 v41_5 g3 k35
    have k37 : v41_7 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false)) v41_6 v42_6 v41_7 v41_5 g3 k35 k36
    have k38 : v40_7 = false := (by decide : ∀ (v40_7 v41_7 : Bool), (v40_7 = true → v41_7 = true) → (v41_7 = false) → (v40_7 = false)) v40_7 v41_7 h8 k37
    have k39 : v41_8 = false := (by decide : ∀ (v41_8 v41_7 : Bool), (v41_8 = true → v41_7 = true) → (v41_7 = false) → (v41_8 = false)) v41_8 v41_7 h12 k37
    have k40 : v41_5 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false) → (v41_5 = false)) v41_6 v42_6 v41_7 v41_5 g3 k35 k36 k37
    have k41 : v40_5 = false := (by decide : ∀ (v40_5 v41_5 : Bool), (v40_5 = true → v41_5 = true) → (v41_5 = false) → (v40_5 = false)) v40_5 v41_5 h7 k40
    have k42 : v41_4 = false := (by decide : ∀ (v41_4 v41_5 : Bool), (v41_4 = true → v41_5 = true) → (v41_5 = false) → (v41_4 = false)) v41_4 v41_5 h9 k40
    have k43 : v52_6 = true := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded true v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = true)) v52_6 v53_6 v52_7 v52_5 g4
    have k44 : v43_6 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k35 k36 k43
    have k45 : v42_7 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k35 k36 k43 k44
    have k46 : v51_7 = true := (by decide : ∀ (v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 : Bool), (v51_7 = rule v41_7 v42_7 v40_7 v41_8 v41_6) → (v41_6 = false) → (v41_7 = false) → (v40_7 = false) → (v41_8 = false) → (v42_7 = false) → (v51_7 = true)) v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 h11 k35 k37 k38 k39 k45
    have k47 : v42_5 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false) → (v42_5 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k35 k36 k43 k44 k45
    have k48 : v51_5 = true := (by decide : ∀ (v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 : Bool), (v51_5 = rule v41_5 v42_5 v40_5 v41_6 v41_4) → (v41_6 = false) → (v41_5 = false) → (v40_5 = false) → (v41_4 = false) → (v42_5 = false) → (v51_5 = true)) v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 h10 k35 k40 k41 k42 k47
    exact (by decide : ∀ (v20_5 : Bool), ((!v20_5) = false) → (v20_5 = false) → (False)) v20_5 wrong k34
  have leaf2 : (!v20_6) = true := by
    by_contra hh
    have wrong : (!v20_6) = false := Bool.eq_false_of_not_eq_true hh
    have k50 : v12_6 = true := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded true v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = true)) v12_6 v11_6 v12_7 v12_5 g0
    have k51 : v21_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false)) v21_6 v20_6 v21_7 v21_5 g1
    have k52 : v20_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false)) v21_6 v20_6 v21_7 v21_5 g1 k51
    have k53 : v21_7 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false)) v21_6 v20_6 v21_7 v21_5 g1 k51 k52
    have k54 : v21_5 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false) → (v21_5 = false)) v21_6 v20_6 v21_7 v21_5 g1 k51 k52 k53
    have k55 : v30_6 = true := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded true v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = true)) v30_6 v31_6 v30_7 v30_5 g2
    have k56 : v20_7 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k51 k52 k55
    have k57 : v20_5 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false) → (v20_5 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k51 k52 k55 k56
    have k58 : v41_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false)) v41_6 v42_6 v41_7 v41_5 g3
    have k59 : v42_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false)) v41_6 v42_6 v41_7 v41_5 g3 k58
    have k60 : v41_7 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false)) v41_6 v42_6 v41_7 v41_5 g3 k58 k59
    have k61 : v40_7 = false := (by decide : ∀ (v40_7 v41_7 : Bool), (v40_7 = true → v41_7 = true) → (v41_7 = false) → (v40_7 = false)) v40_7 v41_7 h8 k60
    have k62 : v41_8 = false := (by decide : ∀ (v41_8 v41_7 : Bool), (v41_8 = true → v41_7 = true) → (v41_7 = false) → (v41_8 = false)) v41_8 v41_7 h12 k60
    have k63 : v41_5 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false) → (v41_5 = false)) v41_6 v42_6 v41_7 v41_5 g3 k58 k59 k60
    have k64 : v40_5 = false := (by decide : ∀ (v40_5 v41_5 : Bool), (v40_5 = true → v41_5 = true) → (v41_5 = false) → (v40_5 = false)) v40_5 v41_5 h7 k63
    have k65 : v41_4 = false := (by decide : ∀ (v41_4 v41_5 : Bool), (v41_4 = true → v41_5 = true) → (v41_5 = false) → (v41_4 = false)) v41_4 v41_5 h9 k63
    have k66 : v52_6 = true := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded true v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = true)) v52_6 v53_6 v52_7 v52_5 g4
    have k67 : v43_6 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k58 k59 k66
    have k68 : v42_7 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k58 k59 k66 k67
    have k69 : v51_7 = true := (by decide : ∀ (v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 : Bool), (v51_7 = rule v41_7 v42_7 v40_7 v41_8 v41_6) → (v41_6 = false) → (v41_7 = false) → (v40_7 = false) → (v41_8 = false) → (v42_7 = false) → (v51_7 = true)) v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 h11 k58 k60 k61 k62 k68
    have k70 : v42_5 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false) → (v42_5 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k58 k59 k66 k67 k68
    have k71 : v51_5 = true := (by decide : ∀ (v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 : Bool), (v51_5 = rule v41_5 v42_5 v40_5 v41_6 v41_4) → (v41_6 = false) → (v41_5 = false) → (v40_5 = false) → (v41_4 = false) → (v42_5 = false) → (v51_5 = true)) v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 h10 k58 k63 k64 k65 k70
    exact (by decide : ∀ (v20_6 : Bool), ((!v20_6) = false) → (v20_6 = false) → (False)) v20_6 wrong k52
  have leaf3 : (!v20_7) = true := by
    by_contra hh
    have wrong : (!v20_7) = false := Bool.eq_false_of_not_eq_true hh
    have k73 : v12_6 = true := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded true v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = true)) v12_6 v11_6 v12_7 v12_5 g0
    have k74 : v21_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false)) v21_6 v20_6 v21_7 v21_5 g1
    have k75 : v20_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false)) v21_6 v20_6 v21_7 v21_5 g1 k74
    have k76 : v21_7 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false)) v21_6 v20_6 v21_7 v21_5 g1 k74 k75
    have k77 : v21_5 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false) → (v21_5 = false)) v21_6 v20_6 v21_7 v21_5 g1 k74 k75 k76
    have k78 : v30_6 = true := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded true v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = true)) v30_6 v31_6 v30_7 v30_5 g2
    have k79 : v20_7 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k74 k75 k78
    have k80 : v20_5 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false) → (v20_5 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k74 k75 k78 k79
    have k81 : v41_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false)) v41_6 v42_6 v41_7 v41_5 g3
    have k82 : v42_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false)) v41_6 v42_6 v41_7 v41_5 g3 k81
    have k83 : v41_7 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false)) v41_6 v42_6 v41_7 v41_5 g3 k81 k82
    have k84 : v40_7 = false := (by decide : ∀ (v40_7 v41_7 : Bool), (v40_7 = true → v41_7 = true) → (v41_7 = false) → (v40_7 = false)) v40_7 v41_7 h8 k83
    have k85 : v41_8 = false := (by decide : ∀ (v41_8 v41_7 : Bool), (v41_8 = true → v41_7 = true) → (v41_7 = false) → (v41_8 = false)) v41_8 v41_7 h12 k83
    have k86 : v41_5 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false) → (v41_5 = false)) v41_6 v42_6 v41_7 v41_5 g3 k81 k82 k83
    have k87 : v40_5 = false := (by decide : ∀ (v40_5 v41_5 : Bool), (v40_5 = true → v41_5 = true) → (v41_5 = false) → (v40_5 = false)) v40_5 v41_5 h7 k86
    have k88 : v41_4 = false := (by decide : ∀ (v41_4 v41_5 : Bool), (v41_4 = true → v41_5 = true) → (v41_5 = false) → (v41_4 = false)) v41_4 v41_5 h9 k86
    have k89 : v52_6 = true := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded true v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = true)) v52_6 v53_6 v52_7 v52_5 g4
    have k90 : v43_6 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k81 k82 k89
    have k91 : v42_7 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k81 k82 k89 k90
    have k92 : v51_7 = true := (by decide : ∀ (v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 : Bool), (v51_7 = rule v41_7 v42_7 v40_7 v41_8 v41_6) → (v41_6 = false) → (v41_7 = false) → (v40_7 = false) → (v41_8 = false) → (v42_7 = false) → (v51_7 = true)) v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 h11 k81 k83 k84 k85 k91
    have k93 : v42_5 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false) → (v42_5 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k81 k82 k89 k90 k91
    have k94 : v51_5 = true := (by decide : ∀ (v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 : Bool), (v51_5 = rule v41_5 v42_5 v40_5 v41_6 v41_4) → (v41_6 = false) → (v41_5 = false) → (v40_5 = false) → (v41_4 = false) → (v42_5 = false) → (v51_5 = true)) v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 h10 k81 k86 k87 k88 k93
    exact (by decide : ∀ (v20_7 : Bool), ((!v20_7) = false) → (v20_7 = false) → (False)) v20_7 wrong k79
  have leaf4 : (v30_6) = true := by
    by_contra hh
    have wrong : (v30_6) = false := Bool.eq_false_of_not_eq_true hh
    have k96 : v12_6 = true := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded true v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = true)) v12_6 v11_6 v12_7 v12_5 g0
    have k97 : v21_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false)) v21_6 v20_6 v21_7 v21_5 g1
    have k98 : v20_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false)) v21_6 v20_6 v21_7 v21_5 g1 k97
    have k99 : v21_7 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false)) v21_6 v20_6 v21_7 v21_5 g1 k97 k98
    have k100 : v21_5 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false) → (v21_5 = false)) v21_6 v20_6 v21_7 v21_5 g1 k97 k98 k99
    have k101 : v30_6 = true := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded true v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = true)) v30_6 v31_6 v30_7 v30_5 g2
    have k102 : v20_7 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k97 k98 k101
    have k103 : v20_5 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false) → (v20_5 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k97 k98 k101 k102
    have k104 : v41_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false)) v41_6 v42_6 v41_7 v41_5 g3
    have k105 : v42_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false)) v41_6 v42_6 v41_7 v41_5 g3 k104
    have k106 : v41_7 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false)) v41_6 v42_6 v41_7 v41_5 g3 k104 k105
    have k107 : v40_7 = false := (by decide : ∀ (v40_7 v41_7 : Bool), (v40_7 = true → v41_7 = true) → (v41_7 = false) → (v40_7 = false)) v40_7 v41_7 h8 k106
    have k108 : v41_8 = false := (by decide : ∀ (v41_8 v41_7 : Bool), (v41_8 = true → v41_7 = true) → (v41_7 = false) → (v41_8 = false)) v41_8 v41_7 h12 k106
    have k109 : v41_5 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false) → (v41_5 = false)) v41_6 v42_6 v41_7 v41_5 g3 k104 k105 k106
    have k110 : v40_5 = false := (by decide : ∀ (v40_5 v41_5 : Bool), (v40_5 = true → v41_5 = true) → (v41_5 = false) → (v40_5 = false)) v40_5 v41_5 h7 k109
    have k111 : v41_4 = false := (by decide : ∀ (v41_4 v41_5 : Bool), (v41_4 = true → v41_5 = true) → (v41_5 = false) → (v41_4 = false)) v41_4 v41_5 h9 k109
    have k112 : v52_6 = true := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded true v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = true)) v52_6 v53_6 v52_7 v52_5 g4
    have k113 : v43_6 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k104 k105 k112
    have k114 : v42_7 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k104 k105 k112 k113
    have k115 : v51_7 = true := (by decide : ∀ (v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 : Bool), (v51_7 = rule v41_7 v42_7 v40_7 v41_8 v41_6) → (v41_6 = false) → (v41_7 = false) → (v40_7 = false) → (v41_8 = false) → (v42_7 = false) → (v51_7 = true)) v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 h11 k104 k106 k107 k108 k114
    have k116 : v42_5 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false) → (v42_5 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k104 k105 k112 k113 k114
    have k117 : v51_5 = true := (by decide : ∀ (v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 : Bool), (v51_5 = rule v41_5 v42_5 v40_5 v41_6 v41_4) → (v41_6 = false) → (v41_5 = false) → (v40_5 = false) → (v41_4 = false) → (v42_5 = false) → (v51_5 = true)) v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 h10 k104 k109 k110 k111 k116
    exact (by decide : ∀ (v30_6 : Bool), ((v30_6) = false) → (v30_6 = true) → (False)) v30_6 wrong k101
  have leaf5 : (!v40_5) = true := by
    by_contra hh
    have wrong : (!v40_5) = false := Bool.eq_false_of_not_eq_true hh
    have k119 : v12_6 = true := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded true v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = true)) v12_6 v11_6 v12_7 v12_5 g0
    have k120 : v21_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false)) v21_6 v20_6 v21_7 v21_5 g1
    have k121 : v20_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false)) v21_6 v20_6 v21_7 v21_5 g1 k120
    have k122 : v21_7 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false)) v21_6 v20_6 v21_7 v21_5 g1 k120 k121
    have k123 : v21_5 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false) → (v21_5 = false)) v21_6 v20_6 v21_7 v21_5 g1 k120 k121 k122
    have k124 : v30_6 = true := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded true v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = true)) v30_6 v31_6 v30_7 v30_5 g2
    have k125 : v20_7 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k120 k121 k124
    have k126 : v20_5 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false) → (v20_5 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k120 k121 k124 k125
    have k127 : v41_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false)) v41_6 v42_6 v41_7 v41_5 g3
    have k128 : v42_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false)) v41_6 v42_6 v41_7 v41_5 g3 k127
    have k129 : v41_7 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false)) v41_6 v42_6 v41_7 v41_5 g3 k127 k128
    have k130 : v40_7 = false := (by decide : ∀ (v40_7 v41_7 : Bool), (v40_7 = true → v41_7 = true) → (v41_7 = false) → (v40_7 = false)) v40_7 v41_7 h8 k129
    have k131 : v41_8 = false := (by decide : ∀ (v41_8 v41_7 : Bool), (v41_8 = true → v41_7 = true) → (v41_7 = false) → (v41_8 = false)) v41_8 v41_7 h12 k129
    have k132 : v41_5 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false) → (v41_5 = false)) v41_6 v42_6 v41_7 v41_5 g3 k127 k128 k129
    have k133 : v40_5 = false := (by decide : ∀ (v40_5 v41_5 : Bool), (v40_5 = true → v41_5 = true) → (v41_5 = false) → (v40_5 = false)) v40_5 v41_5 h7 k132
    have k134 : v41_4 = false := (by decide : ∀ (v41_4 v41_5 : Bool), (v41_4 = true → v41_5 = true) → (v41_5 = false) → (v41_4 = false)) v41_4 v41_5 h9 k132
    have k135 : v52_6 = true := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded true v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = true)) v52_6 v53_6 v52_7 v52_5 g4
    have k136 : v43_6 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k127 k128 k135
    have k137 : v42_7 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k127 k128 k135 k136
    have k138 : v51_7 = true := (by decide : ∀ (v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 : Bool), (v51_7 = rule v41_7 v42_7 v40_7 v41_8 v41_6) → (v41_6 = false) → (v41_7 = false) → (v40_7 = false) → (v41_8 = false) → (v42_7 = false) → (v51_7 = true)) v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 h11 k127 k129 k130 k131 k137
    have k139 : v42_5 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false) → (v42_5 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k127 k128 k135 k136 k137
    have k140 : v51_5 = true := (by decide : ∀ (v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 : Bool), (v51_5 = rule v41_5 v42_5 v40_5 v41_6 v41_4) → (v41_6 = false) → (v41_5 = false) → (v40_5 = false) → (v41_4 = false) → (v42_5 = false) → (v51_5 = true)) v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 h10 k127 k132 k133 k134 k139
    exact (by decide : ∀ (v40_5 : Bool), ((!v40_5) = false) → (v40_5 = false) → (False)) v40_5 wrong k133
  have leaf6 : (!v40_7) = true := by
    by_contra hh
    have wrong : (!v40_7) = false := Bool.eq_false_of_not_eq_true hh
    have k142 : v12_6 = true := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded true v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = true)) v12_6 v11_6 v12_7 v12_5 g0
    have k143 : v21_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false)) v21_6 v20_6 v21_7 v21_5 g1
    have k144 : v20_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false)) v21_6 v20_6 v21_7 v21_5 g1 k143
    have k145 : v21_7 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false)) v21_6 v20_6 v21_7 v21_5 g1 k143 k144
    have k146 : v21_5 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false) → (v21_5 = false)) v21_6 v20_6 v21_7 v21_5 g1 k143 k144 k145
    have k147 : v30_6 = true := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded true v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = true)) v30_6 v31_6 v30_7 v30_5 g2
    have k148 : v20_7 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k143 k144 k147
    have k149 : v20_5 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false) → (v20_5 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k143 k144 k147 k148
    have k150 : v41_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false)) v41_6 v42_6 v41_7 v41_5 g3
    have k151 : v42_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false)) v41_6 v42_6 v41_7 v41_5 g3 k150
    have k152 : v41_7 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false)) v41_6 v42_6 v41_7 v41_5 g3 k150 k151
    have k153 : v40_7 = false := (by decide : ∀ (v40_7 v41_7 : Bool), (v40_7 = true → v41_7 = true) → (v41_7 = false) → (v40_7 = false)) v40_7 v41_7 h8 k152
    have k154 : v41_8 = false := (by decide : ∀ (v41_8 v41_7 : Bool), (v41_8 = true → v41_7 = true) → (v41_7 = false) → (v41_8 = false)) v41_8 v41_7 h12 k152
    have k155 : v41_5 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false) → (v41_5 = false)) v41_6 v42_6 v41_7 v41_5 g3 k150 k151 k152
    have k156 : v40_5 = false := (by decide : ∀ (v40_5 v41_5 : Bool), (v40_5 = true → v41_5 = true) → (v41_5 = false) → (v40_5 = false)) v40_5 v41_5 h7 k155
    have k157 : v41_4 = false := (by decide : ∀ (v41_4 v41_5 : Bool), (v41_4 = true → v41_5 = true) → (v41_5 = false) → (v41_4 = false)) v41_4 v41_5 h9 k155
    have k158 : v52_6 = true := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded true v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = true)) v52_6 v53_6 v52_7 v52_5 g4
    have k159 : v43_6 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k150 k151 k158
    have k160 : v42_7 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k150 k151 k158 k159
    have k161 : v51_7 = true := (by decide : ∀ (v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 : Bool), (v51_7 = rule v41_7 v42_7 v40_7 v41_8 v41_6) → (v41_6 = false) → (v41_7 = false) → (v40_7 = false) → (v41_8 = false) → (v42_7 = false) → (v51_7 = true)) v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 h11 k150 k152 k153 k154 k160
    have k162 : v42_5 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false) → (v42_5 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k150 k151 k158 k159 k160
    have k163 : v51_5 = true := (by decide : ∀ (v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 : Bool), (v51_5 = rule v41_5 v42_5 v40_5 v41_6 v41_4) → (v41_6 = false) → (v41_5 = false) → (v40_5 = false) → (v41_4 = false) → (v42_5 = false) → (v51_5 = true)) v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 h10 k150 k155 k156 k157 k162
    exact (by decide : ∀ (v40_7 : Bool), ((!v40_7) = false) → (v40_7 = false) → (False)) v40_7 wrong k153
  have leaf7 : (!v60_5) = true := by
    by_contra hh
    have wrong : (!v60_5) = false := Bool.eq_false_of_not_eq_true hh
    have k165 : v12_6 = true := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded true v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = true)) v12_6 v11_6 v12_7 v12_5 g0
    have k166 : v21_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false)) v21_6 v20_6 v21_7 v21_5 g1
    have k167 : v20_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false)) v21_6 v20_6 v21_7 v21_5 g1 k166
    have k168 : v21_7 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false)) v21_6 v20_6 v21_7 v21_5 g1 k166 k167
    have k169 : v21_5 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false) → (v21_5 = false)) v21_6 v20_6 v21_7 v21_5 g1 k166 k167 k168
    have k170 : v30_6 = true := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded true v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = true)) v30_6 v31_6 v30_7 v30_5 g2
    have k171 : v20_7 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k166 k167 k170
    have k172 : v20_5 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false) → (v20_5 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k166 k167 k170 k171
    have k173 : v41_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false)) v41_6 v42_6 v41_7 v41_5 g3
    have k174 : v42_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false)) v41_6 v42_6 v41_7 v41_5 g3 k173
    have k175 : v41_7 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false)) v41_6 v42_6 v41_7 v41_5 g3 k173 k174
    have k176 : v40_7 = false := (by decide : ∀ (v40_7 v41_7 : Bool), (v40_7 = true → v41_7 = true) → (v41_7 = false) → (v40_7 = false)) v40_7 v41_7 h8 k175
    have k177 : v41_8 = false := (by decide : ∀ (v41_8 v41_7 : Bool), (v41_8 = true → v41_7 = true) → (v41_7 = false) → (v41_8 = false)) v41_8 v41_7 h12 k175
    have k178 : v41_5 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false) → (v41_5 = false)) v41_6 v42_6 v41_7 v41_5 g3 k173 k174 k175
    have k179 : v40_5 = false := (by decide : ∀ (v40_5 v41_5 : Bool), (v40_5 = true → v41_5 = true) → (v41_5 = false) → (v40_5 = false)) v40_5 v41_5 h7 k178
    have k180 : v41_4 = false := (by decide : ∀ (v41_4 v41_5 : Bool), (v41_4 = true → v41_5 = true) → (v41_5 = false) → (v41_4 = false)) v41_4 v41_5 h9 k178
    have k181 : v52_6 = true := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded true v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = true)) v52_6 v53_6 v52_7 v52_5 g4
    have k182 : v43_6 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k173 k174 k181
    have k183 : v42_7 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k173 k174 k181 k182
    have k184 : v51_7 = true := (by decide : ∀ (v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 : Bool), (v51_7 = rule v41_7 v42_7 v40_7 v41_8 v41_6) → (v41_6 = false) → (v41_7 = false) → (v40_7 = false) → (v41_8 = false) → (v42_7 = false) → (v51_7 = true)) v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 h11 k173 k175 k176 k177 k183
    have k185 : v42_5 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false) → (v42_5 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k173 k174 k181 k182 k183
    have k186 : v51_5 = true := (by decide : ∀ (v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 : Bool), (v51_5 = rule v41_5 v42_5 v40_5 v41_6 v41_4) → (v41_6 = false) → (v41_5 = false) → (v40_5 = false) → (v41_4 = false) → (v42_5 = false) → (v51_5 = true)) v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 h10 k173 k178 k179 k180 k185
    have k187 : v60_5 = true := (by decide : ∀ (v60_5 : Bool), ((!v60_5) = false) → (v60_5 = true)) v60_5 wrong
    have k188 : v50_5 = true := (by decide : ∀ (v60_5 v50_5 v51_5 v50_6 v50_4 : Bool), (v60_5 = rule v50_5 v51_5 v51_5 v50_6 v50_4) → (v51_5 = true) → (v60_5 = true) → (v50_5 = true)) v60_5 v50_5 v51_5 v50_6 v50_4 h16 k186 k187
    have k189 : v50_6 = true := (by decide : ∀ (v50_5 v50_6 : Bool), (v50_5 = true → v50_6 = true) → (v50_5 = true) → (v50_6 = true)) v50_5 v50_6 h14 k188
    have k190 : v50_4 = true := (by decide : ∀ (v50_5 v50_4 : Bool), (v50_5 = true → v50_4 = true) → (v50_5 = true) → (v50_4 = true)) v50_5 v50_4 h15 k188
    exact (by decide : ∀ (v60_5 v50_5 v51_5 v50_6 v50_4 : Bool), (v60_5 = rule v50_5 v51_5 v51_5 v50_6 v50_4) → (v51_5 = true) → (v60_5 = true) → (v50_5 = true) → (v50_6 = true) → (v50_4 = true) → (False)) v60_5 v50_5 v51_5 v50_6 v50_4 h16 k186 k187 k188 k189 k190
  have leaf8 : (!v60_7) = true := by
    by_contra hh
    have wrong : (!v60_7) = false := Bool.eq_false_of_not_eq_true hh
    have k192 : v12_6 = true := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded true v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = true)) v12_6 v11_6 v12_7 v12_5 g0
    have k193 : v21_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false)) v21_6 v20_6 v21_7 v21_5 g1
    have k194 : v20_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false)) v21_6 v20_6 v21_7 v21_5 g1 k193
    have k195 : v21_7 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false)) v21_6 v20_6 v21_7 v21_5 g1 k193 k194
    have k196 : v21_5 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false) → (v21_5 = false)) v21_6 v20_6 v21_7 v21_5 g1 k193 k194 k195
    have k197 : v30_6 = true := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded true v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = true)) v30_6 v31_6 v30_7 v30_5 g2
    have k198 : v20_7 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k193 k194 k197
    have k199 : v20_5 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false) → (v20_5 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k193 k194 k197 k198
    have k200 : v41_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false)) v41_6 v42_6 v41_7 v41_5 g3
    have k201 : v42_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false)) v41_6 v42_6 v41_7 v41_5 g3 k200
    have k202 : v41_7 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false)) v41_6 v42_6 v41_7 v41_5 g3 k200 k201
    have k203 : v40_7 = false := (by decide : ∀ (v40_7 v41_7 : Bool), (v40_7 = true → v41_7 = true) → (v41_7 = false) → (v40_7 = false)) v40_7 v41_7 h8 k202
    have k204 : v41_8 = false := (by decide : ∀ (v41_8 v41_7 : Bool), (v41_8 = true → v41_7 = true) → (v41_7 = false) → (v41_8 = false)) v41_8 v41_7 h12 k202
    have k205 : v41_5 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false) → (v41_5 = false)) v41_6 v42_6 v41_7 v41_5 g3 k200 k201 k202
    have k206 : v40_5 = false := (by decide : ∀ (v40_5 v41_5 : Bool), (v40_5 = true → v41_5 = true) → (v41_5 = false) → (v40_5 = false)) v40_5 v41_5 h7 k205
    have k207 : v41_4 = false := (by decide : ∀ (v41_4 v41_5 : Bool), (v41_4 = true → v41_5 = true) → (v41_5 = false) → (v41_4 = false)) v41_4 v41_5 h9 k205
    have k208 : v52_6 = true := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded true v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = true)) v52_6 v53_6 v52_7 v52_5 g4
    have k209 : v43_6 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k200 k201 k208
    have k210 : v42_7 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k200 k201 k208 k209
    have k211 : v51_7 = true := (by decide : ∀ (v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 : Bool), (v51_7 = rule v41_7 v42_7 v40_7 v41_8 v41_6) → (v41_6 = false) → (v41_7 = false) → (v40_7 = false) → (v41_8 = false) → (v42_7 = false) → (v51_7 = true)) v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 h11 k200 k202 k203 k204 k210
    have k212 : v42_5 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false) → (v42_5 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k200 k201 k208 k209 k210
    have k213 : v51_5 = true := (by decide : ∀ (v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 : Bool), (v51_5 = rule v41_5 v42_5 v40_5 v41_6 v41_4) → (v41_6 = false) → (v41_5 = false) → (v40_5 = false) → (v41_4 = false) → (v42_5 = false) → (v51_5 = true)) v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 h10 k200 k205 k206 k207 k212
    have k214 : v60_7 = true := (by decide : ∀ (v60_7 : Bool), ((!v60_7) = false) → (v60_7 = true)) v60_7 wrong
    have k215 : v50_7 = true := (by decide : ∀ (v60_7 v50_7 v51_7 v50_8 v50_6 : Bool), (v60_7 = rule v50_7 v51_7 v51_7 v50_8 v50_6) → (v51_7 = true) → (v60_7 = true) → (v50_7 = true)) v60_7 v50_7 v51_7 v50_8 v50_6 h19 k211 k214
    have k216 : v50_8 = true := (by decide : ∀ (v50_7 v50_8 : Bool), (v50_7 = true → v50_8 = true) → (v50_7 = true) → (v50_8 = true)) v50_7 v50_8 h17 k215
    have k217 : v50_6 = true := (by decide : ∀ (v50_7 v50_6 : Bool), (v50_7 = true → v50_6 = true) → (v50_7 = true) → (v50_6 = true)) v50_7 v50_6 h18 k215
    exact (by decide : ∀ (v60_7 v50_7 v51_7 v50_8 v50_6 : Bool), (v60_7 = rule v50_7 v51_7 v51_7 v50_8 v50_6) → (v51_7 = true) → (v60_7 = true) → (v50_7 = true) → (v50_8 = true) → (v50_6 = true) → (False)) v60_7 v50_7 v51_7 v50_8 v50_6 h19 k211 k214 k215 k216 k217
  have leaf9 : (!(!v20_4 && !v30_5)) = true := by
    by_contra hh
    have wrong : (!(!v20_4 && !v30_5)) = false := Bool.eq_false_of_not_eq_true hh
    have k219 : v12_6 = true := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded true v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = true)) v12_6 v11_6 v12_7 v12_5 g0
    have k220 : v21_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false)) v21_6 v20_6 v21_7 v21_5 g1
    have k221 : v20_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false)) v21_6 v20_6 v21_7 v21_5 g1 k220
    have k222 : v21_7 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false)) v21_6 v20_6 v21_7 v21_5 g1 k220 k221
    have k223 : v21_5 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false) → (v21_5 = false)) v21_6 v20_6 v21_7 v21_5 g1 k220 k221 k222
    have k224 : v30_6 = true := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded true v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = true)) v30_6 v31_6 v30_7 v30_5 g2
    have k225 : v20_7 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k220 k221 k224
    have k226 : v20_5 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false) → (v20_5 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k220 k221 k224 k225
    have k227 : v41_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false)) v41_6 v42_6 v41_7 v41_5 g3
    have k228 : v42_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false)) v41_6 v42_6 v41_7 v41_5 g3 k227
    have k229 : v41_7 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false)) v41_6 v42_6 v41_7 v41_5 g3 k227 k228
    have k230 : v40_7 = false := (by decide : ∀ (v40_7 v41_7 : Bool), (v40_7 = true → v41_7 = true) → (v41_7 = false) → (v40_7 = false)) v40_7 v41_7 h8 k229
    have k231 : v41_8 = false := (by decide : ∀ (v41_8 v41_7 : Bool), (v41_8 = true → v41_7 = true) → (v41_7 = false) → (v41_8 = false)) v41_8 v41_7 h12 k229
    have k232 : v41_5 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false) → (v41_5 = false)) v41_6 v42_6 v41_7 v41_5 g3 k227 k228 k229
    have k233 : v40_5 = false := (by decide : ∀ (v40_5 v41_5 : Bool), (v40_5 = true → v41_5 = true) → (v41_5 = false) → (v40_5 = false)) v40_5 v41_5 h7 k232
    have k234 : v41_4 = false := (by decide : ∀ (v41_4 v41_5 : Bool), (v41_4 = true → v41_5 = true) → (v41_5 = false) → (v41_4 = false)) v41_4 v41_5 h9 k232
    have k235 : v52_6 = true := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded true v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = true)) v52_6 v53_6 v52_7 v52_5 g4
    have k236 : v43_6 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k227 k228 k235
    have k237 : v42_7 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k227 k228 k235 k236
    have k238 : v51_7 = true := (by decide : ∀ (v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 : Bool), (v51_7 = rule v41_7 v42_7 v40_7 v41_8 v41_6) → (v41_6 = false) → (v41_7 = false) → (v40_7 = false) → (v41_8 = false) → (v42_7 = false) → (v51_7 = true)) v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 h11 k227 k229 k230 k231 k237
    have k239 : v42_5 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false) → (v42_5 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k227 k228 k235 k236 k237
    have k240 : v51_5 = true := (by decide : ∀ (v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 : Bool), (v51_5 = rule v41_5 v42_5 v40_5 v41_6 v41_4) → (v41_6 = false) → (v41_5 = false) → (v40_5 = false) → (v41_4 = false) → (v42_5 = false) → (v51_5 = true)) v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 h10 k227 k232 k233 k234 k239
    have k241 : v20_4 = false := (by decide : ∀ (v20_4 v30_5 : Bool), ((!(!v20_4 && !v30_5)) = false) → (v20_4 = false)) v20_4 v30_5 wrong
    have k242 : v30_5 = true := (by decide : ∀ (v30_5 v20_5 v21_5 v20_6 v20_4 : Bool), (v30_5 = rule v20_5 v21_5 v21_5 v20_6 v20_4) → (v20_6 = false) → (v21_5 = false) → (v20_5 = false) → (v20_4 = false) → (v30_5 = true)) v30_5 v20_5 v21_5 v20_6 v20_4 h4 k221 k223 k226 k241
    exact (by decide : ∀ (v20_4 v30_5 : Bool), ((!(!v20_4 && !v30_5)) = false) → (v20_4 = false) → (v30_5 = true) → (False)) v20_4 v30_5 wrong k241 k242
  have leaf10 : (!(!v20_8 && !v30_7)) = true := by
    by_contra hh
    have wrong : (!(!v20_8 && !v30_7)) = false := Bool.eq_false_of_not_eq_true hh
    have k244 : v12_6 = true := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded true v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = true)) v12_6 v11_6 v12_7 v12_5 g0
    have k245 : v21_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false)) v21_6 v20_6 v21_7 v21_5 g1
    have k246 : v20_6 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false)) v21_6 v20_6 v21_7 v21_5 g1 k245
    have k247 : v21_7 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false)) v21_6 v20_6 v21_7 v21_5 g1 k245 k246
    have k248 : v21_5 = false := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded false v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = false) → (v20_6 = false) → (v21_7 = false) → (v21_5 = false)) v21_6 v20_6 v21_7 v21_5 g1 k245 k246 k247
    have k249 : v30_6 = true := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded true v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = true)) v30_6 v31_6 v30_7 v30_5 g2
    have k250 : v20_7 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k245 k246 k249
    have k251 : v20_5 = false := (by decide : ∀ (v30_6 v20_6 v21_6 v20_7 v20_5 : Bool), (v30_6 = rule v20_6 v21_6 v21_6 v20_7 v20_5) → (v21_6 = false) → (v20_6 = false) → (v30_6 = true) → (v20_7 = false) → (v20_5 = false)) v30_6 v20_6 v21_6 v20_7 v20_5 h5 k245 k246 k249 k250
    have k252 : v41_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false)) v41_6 v42_6 v41_7 v41_5 g3
    have k253 : v42_6 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false)) v41_6 v42_6 v41_7 v41_5 g3 k252
    have k254 : v41_7 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false)) v41_6 v42_6 v41_7 v41_5 g3 k252 k253
    have k255 : v40_7 = false := (by decide : ∀ (v40_7 v41_7 : Bool), (v40_7 = true → v41_7 = true) → (v41_7 = false) → (v40_7 = false)) v40_7 v41_7 h8 k254
    have k256 : v41_8 = false := (by decide : ∀ (v41_8 v41_7 : Bool), (v41_8 = true → v41_7 = true) → (v41_7 = false) → (v41_8 = false)) v41_8 v41_7 h12 k254
    have k257 : v41_5 = false := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded false v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = false) → (v42_6 = false) → (v41_7 = false) → (v41_5 = false)) v41_6 v42_6 v41_7 v41_5 g3 k252 k253 k254
    have k258 : v40_5 = false := (by decide : ∀ (v40_5 v41_5 : Bool), (v40_5 = true → v41_5 = true) → (v41_5 = false) → (v40_5 = false)) v40_5 v41_5 h7 k257
    have k259 : v41_4 = false := (by decide : ∀ (v41_4 v41_5 : Bool), (v41_4 = true → v41_5 = true) → (v41_5 = false) → (v41_4 = false)) v41_4 v41_5 h9 k257
    have k260 : v52_6 = true := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded true v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = true)) v52_6 v53_6 v52_7 v52_5 g4
    have k261 : v43_6 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k252 k253 k260
    have k262 : v42_7 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k252 k253 k260 k261
    have k263 : v51_7 = true := (by decide : ∀ (v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 : Bool), (v51_7 = rule v41_7 v42_7 v40_7 v41_8 v41_6) → (v41_6 = false) → (v41_7 = false) → (v40_7 = false) → (v41_8 = false) → (v42_7 = false) → (v51_7 = true)) v51_7 v41_7 v42_7 v40_7 v41_8 v41_6 h11 k252 k254 k255 k256 k262
    have k264 : v42_5 = false := (by decide : ∀ (v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 : Bool), (v52_6 = rule v42_6 v43_6 v41_6 v42_7 v42_5) → (v41_6 = false) → (v42_6 = false) → (v52_6 = true) → (v43_6 = false) → (v42_7 = false) → (v42_5 = false)) v52_6 v42_6 v43_6 v41_6 v42_7 v42_5 h13 k252 k253 k260 k261 k262
    have k265 : v51_5 = true := (by decide : ∀ (v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 : Bool), (v51_5 = rule v41_5 v42_5 v40_5 v41_6 v41_4) → (v41_6 = false) → (v41_5 = false) → (v40_5 = false) → (v41_4 = false) → (v42_5 = false) → (v51_5 = true)) v51_5 v41_5 v42_5 v40_5 v41_6 v41_4 h10 k252 k257 k258 k259 k264
    have k266 : v20_8 = false := (by decide : ∀ (v20_8 v30_7 : Bool), ((!(!v20_8 && !v30_7)) = false) → (v20_8 = false)) v20_8 v30_7 wrong
    have k267 : v30_7 = true := (by decide : ∀ (v30_7 v20_7 v21_7 v20_8 v20_6 : Bool), (v30_7 = rule v20_7 v21_7 v21_7 v20_8 v20_6) → (v20_6 = false) → (v21_7 = false) → (v20_7 = false) → (v20_8 = false) → (v30_7 = true)) v30_7 v20_7 v21_7 v20_8 v20_6 h6 k246 k247 k250 k266
    exact (by decide : ∀ (v20_8 v30_7 : Bool), ((!(!v20_8 && !v30_7)) = false) → (v20_8 = false) → (v30_7 = true) → (False)) v20_8 v30_7 wrong k266 k267
  rw [leaf0, leaf1, leaf2, leaf3, leaf4, leaf5, leaf6, leaf7, leaf8, leaf9, leaf10] at window
  contradiction
theorem axis_guard_1 (v10_6 v11_6 v12_5 v12_6 v12_7 v20_4 v20_5 v20_6 v20_7 v20_8 v21_5 v21_6 v21_7 v30_4 v30_5 v30_6 v30_7 v30_8 v31_6 v40_3 v40_4 v40_5 v40_6 v40_7 v40_8 v40_9 v41_4 v41_5 v41_6 v41_7 v41_8 v42_6 v50_4 v50_6 v50_8 v52_5 v52_6 v52_7 v53_6 : Bool)
    (h0 : v50_6 = rule v40_6 v41_6 v41_6 v40_7 v40_5)
    (h1 : v30_8 = true → v30_7 = true)
    (h2 : v40_6 = rule v30_6 v31_6 v31_6 v30_7 v30_5)
    (h3 : v30_4 = true → v30_5 = true)
    (h4 : v10_6 = true → v11_6 = true)
    (h5 : v50_8 = rule v40_8 v41_8 v41_8 v40_9 v40_7)
    (h6 : v40_8 = true → v40_9 = true)
    (h7 : v40_6 = true → v40_7 = true)
    (h8 : v40_6 = true → v40_5 = true)
    (h9 : v50_4 = rule v40_4 v41_4 v41_4 v40_5 v40_3)
    (h10 : v40_4 = true → v40_3 = true)
    (h11 : v21_7 = true → v20_7 = true)
    (h12 : v21_5 = true → v20_5 = true)
    (h13 : v20_8 = true → v20_7 = true)
    (h14 : v30_7 = rule v20_7 v21_7 v21_7 v20_8 v20_6)
    (h15 : v20_6 = true → v20_5 = true)
    (h16 : v20_6 = true → v20_7 = true)
    (h17 : v30_5 = rule v20_5 v21_5 v21_5 v20_6 v20_4)
    (h18 : v20_4 = true → v20_5 = true)
    (window : (((((((((((((!v10_6 && v20_5) && v20_7) && !v30_4) && !v30_5) && !v30_6) && !v30_7) && !v30_8) && v40_5) && v40_6) && v40_7) && !v50_4) && !v50_6) && !v50_8) = false) :
    (((((guarded false v12_6 v11_6 v12_7 v12_5) || (guarded true v21_6 v20_6 v21_7 v21_5)) || (guarded false v30_6 v31_6 v30_7 v30_5)) || (guarded true v41_6 v42_6 v41_7 v41_5)) || (guarded false v52_6 v53_6 v52_7 v52_5)) = true := by
  by_contra h
  have ng : (((((guarded false v12_6 v11_6 v12_7 v12_5) || (guarded true v21_6 v20_6 v21_7 v21_5)) || (guarded false v30_6 v31_6 v30_7 v30_5)) || (guarded true v41_6 v42_6 v41_7 v41_5)) || (guarded false v52_6 v53_6 v52_7 v52_5)) = false := Bool.eq_false_of_not_eq_true h
  simp only [Bool.or_eq_false_iff] at ng
  obtain ⟨⟨⟨⟨g0,g1⟩,g2⟩,g3⟩,g4⟩ := ng
  have leaf0 : (!v10_6) = true := by
    by_contra hh
    have wrong : (!v10_6) = false := Bool.eq_false_of_not_eq_true hh
    have k269 : v12_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false)) v12_6 v11_6 v12_7 v12_5 g0
    have k270 : v11_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false)) v12_6 v11_6 v12_7 v12_5 g0 k269
    have k271 : v10_6 = false := (by decide : ∀ (v10_6 v11_6 : Bool), (v10_6 = true → v11_6 = true) → (v11_6 = false) → (v10_6 = false)) v10_6 v11_6 h4 k270
    have k272 : v12_7 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false)) v12_6 v11_6 v12_7 v12_5 g0 k269 k270
    have k273 : v12_5 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false) → (v12_5 = false)) v12_6 v11_6 v12_7 v12_5 g0 k269 k270 k272
    have k274 : v21_6 = true := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded true v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = true)) v21_6 v20_6 v21_7 v21_5 g1
    have k275 : v30_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false)) v30_6 v31_6 v30_7 v30_5 g2
    have k276 : v31_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false)) v30_6 v31_6 v30_7 v30_5 g2 k275
    have k277 : v30_7 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false)) v30_6 v31_6 v30_7 v30_5 g2 k275 k276
    have k278 : v30_8 = false := (by decide : ∀ (v30_8 v30_7 : Bool), (v30_8 = true → v30_7 = true) → (v30_7 = false) → (v30_8 = false)) v30_8 v30_7 h1 k277
    have k279 : v30_5 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false)) v30_6 v31_6 v30_7 v30_5 g2 k275 k276 k277
    have k280 : v40_6 = true := (by decide : ∀ (v40_6 v30_6 v31_6 v30_7 v30_5 : Bool), (v40_6 = rule v30_6 v31_6 v31_6 v30_7 v30_5) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false) → (v40_6 = true)) v40_6 v30_6 v31_6 v30_7 v30_5 h2 k275 k276 k277 k279
    have k281 : v30_4 = false := (by decide : ∀ (v30_4 v30_5 : Bool), (v30_4 = true → v30_5 = true) → (v30_5 = false) → (v30_4 = false)) v30_4 v30_5 h3 k279
    have k282 : v40_7 = true := (by decide : ∀ (v40_6 v40_7 : Bool), (v40_6 = true → v40_7 = true) → (v40_6 = true) → (v40_7 = true)) v40_6 v40_7 h7 k280
    have k283 : v40_5 = true := (by decide : ∀ (v40_6 v40_5 : Bool), (v40_6 = true → v40_5 = true) → (v40_6 = true) → (v40_5 = true)) v40_6 v40_5 h8 k280
    have k284 : v50_6 = false := (by decide : ∀ (v50_6 v40_6 v41_6 v40_7 v40_5 : Bool), (v50_6 = rule v40_6 v41_6 v41_6 v40_7 v40_5) → (v40_6 = true) → (v40_7 = true) → (v40_5 = true) → (v50_6 = false)) v50_6 v40_6 v41_6 v40_7 v40_5 h0 k280 k282 k283
    have k285 : v41_6 = true := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded true v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = true)) v41_6 v42_6 v41_7 v41_5 g3
    have k286 : v52_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false)) v52_6 v53_6 v52_7 v52_5 g4
    have k287 : v53_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false)) v52_6 v53_6 v52_7 v52_5 g4 k286
    have k288 : v52_7 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false)) v52_6 v53_6 v52_7 v52_5 g4 k286 k287
    have k289 : v52_5 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false) → (v52_5 = false)) v52_6 v53_6 v52_7 v52_5 g4 k286 k287 k288
    exact (by decide : ∀ (v10_6 : Bool), ((!v10_6) = false) → (v10_6 = false) → (False)) v10_6 wrong k271
  have leaf1 : (v20_5) = true := by
    by_contra hh
    have wrong : (v20_5) = false := Bool.eq_false_of_not_eq_true hh
    have k291 : v12_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false)) v12_6 v11_6 v12_7 v12_5 g0
    have k292 : v11_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false)) v12_6 v11_6 v12_7 v12_5 g0 k291
    have k293 : v10_6 = false := (by decide : ∀ (v10_6 v11_6 : Bool), (v10_6 = true → v11_6 = true) → (v11_6 = false) → (v10_6 = false)) v10_6 v11_6 h4 k292
    have k294 : v12_7 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false)) v12_6 v11_6 v12_7 v12_5 g0 k291 k292
    have k295 : v12_5 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false) → (v12_5 = false)) v12_6 v11_6 v12_7 v12_5 g0 k291 k292 k294
    have k296 : v21_6 = true := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded true v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = true)) v21_6 v20_6 v21_7 v21_5 g1
    have k297 : v30_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false)) v30_6 v31_6 v30_7 v30_5 g2
    have k298 : v31_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false)) v30_6 v31_6 v30_7 v30_5 g2 k297
    have k299 : v30_7 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false)) v30_6 v31_6 v30_7 v30_5 g2 k297 k298
    have k300 : v30_8 = false := (by decide : ∀ (v30_8 v30_7 : Bool), (v30_8 = true → v30_7 = true) → (v30_7 = false) → (v30_8 = false)) v30_8 v30_7 h1 k299
    have k301 : v30_5 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false)) v30_6 v31_6 v30_7 v30_5 g2 k297 k298 k299
    have k302 : v40_6 = true := (by decide : ∀ (v40_6 v30_6 v31_6 v30_7 v30_5 : Bool), (v40_6 = rule v30_6 v31_6 v31_6 v30_7 v30_5) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false) → (v40_6 = true)) v40_6 v30_6 v31_6 v30_7 v30_5 h2 k297 k298 k299 k301
    have k303 : v30_4 = false := (by decide : ∀ (v30_4 v30_5 : Bool), (v30_4 = true → v30_5 = true) → (v30_5 = false) → (v30_4 = false)) v30_4 v30_5 h3 k301
    have k304 : v40_7 = true := (by decide : ∀ (v40_6 v40_7 : Bool), (v40_6 = true → v40_7 = true) → (v40_6 = true) → (v40_7 = true)) v40_6 v40_7 h7 k302
    have k305 : v40_5 = true := (by decide : ∀ (v40_6 v40_5 : Bool), (v40_6 = true → v40_5 = true) → (v40_6 = true) → (v40_5 = true)) v40_6 v40_5 h8 k302
    have k306 : v50_6 = false := (by decide : ∀ (v50_6 v40_6 v41_6 v40_7 v40_5 : Bool), (v50_6 = rule v40_6 v41_6 v41_6 v40_7 v40_5) → (v40_6 = true) → (v40_7 = true) → (v40_5 = true) → (v50_6 = false)) v50_6 v40_6 v41_6 v40_7 v40_5 h0 k302 k304 k305
    have k307 : v41_6 = true := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded true v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = true)) v41_6 v42_6 v41_7 v41_5 g3
    have k308 : v52_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false)) v52_6 v53_6 v52_7 v52_5 g4
    have k309 : v53_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false)) v52_6 v53_6 v52_7 v52_5 g4 k308
    have k310 : v52_7 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false)) v52_6 v53_6 v52_7 v52_5 g4 k308 k309
    have k311 : v52_5 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false) → (v52_5 = false)) v52_6 v53_6 v52_7 v52_5 g4 k308 k309 k310
    have k312 : v20_5 = false := (by decide : ∀ (v20_5 : Bool), ((v20_5) = false) → (v20_5 = false)) v20_5 wrong
    have k313 : v21_5 = false := (by decide : ∀ (v21_5 v20_5 : Bool), (v21_5 = true → v20_5 = true) → (v20_5 = false) → (v21_5 = false)) v21_5 v20_5 h12 k312
    have k314 : v20_6 = false := (by decide : ∀ (v20_6 v20_5 : Bool), (v20_6 = true → v20_5 = true) → (v20_5 = false) → (v20_6 = false)) v20_6 v20_5 h15 k312
    have k315 : v20_4 = true := (by decide : ∀ (v30_5 v20_5 v21_5 v20_6 v20_4 : Bool), (v30_5 = rule v20_5 v21_5 v21_5 v20_6 v20_4) → (v30_5 = false) → (v20_5 = false) → (v21_5 = false) → (v20_6 = false) → (v20_4 = true)) v30_5 v20_5 v21_5 v20_6 v20_4 h17 k301 k312 k313 k314
    exact (by decide : ∀ (v20_4 v20_5 : Bool), (v20_4 = true → v20_5 = true) → (v20_5 = false) → (v20_4 = true) → (False)) v20_4 v20_5 h18 k312 k315
  have leaf2 : (v20_7) = true := by
    by_contra hh
    have wrong : (v20_7) = false := Bool.eq_false_of_not_eq_true hh
    have k317 : v12_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false)) v12_6 v11_6 v12_7 v12_5 g0
    have k318 : v11_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false)) v12_6 v11_6 v12_7 v12_5 g0 k317
    have k319 : v10_6 = false := (by decide : ∀ (v10_6 v11_6 : Bool), (v10_6 = true → v11_6 = true) → (v11_6 = false) → (v10_6 = false)) v10_6 v11_6 h4 k318
    have k320 : v12_7 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false)) v12_6 v11_6 v12_7 v12_5 g0 k317 k318
    have k321 : v12_5 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false) → (v12_5 = false)) v12_6 v11_6 v12_7 v12_5 g0 k317 k318 k320
    have k322 : v21_6 = true := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded true v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = true)) v21_6 v20_6 v21_7 v21_5 g1
    have k323 : v30_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false)) v30_6 v31_6 v30_7 v30_5 g2
    have k324 : v31_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false)) v30_6 v31_6 v30_7 v30_5 g2 k323
    have k325 : v30_7 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false)) v30_6 v31_6 v30_7 v30_5 g2 k323 k324
    have k326 : v30_8 = false := (by decide : ∀ (v30_8 v30_7 : Bool), (v30_8 = true → v30_7 = true) → (v30_7 = false) → (v30_8 = false)) v30_8 v30_7 h1 k325
    have k327 : v30_5 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false)) v30_6 v31_6 v30_7 v30_5 g2 k323 k324 k325
    have k328 : v40_6 = true := (by decide : ∀ (v40_6 v30_6 v31_6 v30_7 v30_5 : Bool), (v40_6 = rule v30_6 v31_6 v31_6 v30_7 v30_5) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false) → (v40_6 = true)) v40_6 v30_6 v31_6 v30_7 v30_5 h2 k323 k324 k325 k327
    have k329 : v30_4 = false := (by decide : ∀ (v30_4 v30_5 : Bool), (v30_4 = true → v30_5 = true) → (v30_5 = false) → (v30_4 = false)) v30_4 v30_5 h3 k327
    have k330 : v40_7 = true := (by decide : ∀ (v40_6 v40_7 : Bool), (v40_6 = true → v40_7 = true) → (v40_6 = true) → (v40_7 = true)) v40_6 v40_7 h7 k328
    have k331 : v40_5 = true := (by decide : ∀ (v40_6 v40_5 : Bool), (v40_6 = true → v40_5 = true) → (v40_6 = true) → (v40_5 = true)) v40_6 v40_5 h8 k328
    have k332 : v50_6 = false := (by decide : ∀ (v50_6 v40_6 v41_6 v40_7 v40_5 : Bool), (v50_6 = rule v40_6 v41_6 v41_6 v40_7 v40_5) → (v40_6 = true) → (v40_7 = true) → (v40_5 = true) → (v50_6 = false)) v50_6 v40_6 v41_6 v40_7 v40_5 h0 k328 k330 k331
    have k333 : v41_6 = true := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded true v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = true)) v41_6 v42_6 v41_7 v41_5 g3
    have k334 : v52_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false)) v52_6 v53_6 v52_7 v52_5 g4
    have k335 : v53_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false)) v52_6 v53_6 v52_7 v52_5 g4 k334
    have k336 : v52_7 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false)) v52_6 v53_6 v52_7 v52_5 g4 k334 k335
    have k337 : v52_5 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false) → (v52_5 = false)) v52_6 v53_6 v52_7 v52_5 g4 k334 k335 k336
    have k338 : v20_7 = false := (by decide : ∀ (v20_7 : Bool), ((v20_7) = false) → (v20_7 = false)) v20_7 wrong
    have k339 : v21_7 = false := (by decide : ∀ (v21_7 v20_7 : Bool), (v21_7 = true → v20_7 = true) → (v20_7 = false) → (v21_7 = false)) v21_7 v20_7 h11 k338
    have k340 : v20_8 = false := (by decide : ∀ (v20_8 v20_7 : Bool), (v20_8 = true → v20_7 = true) → (v20_7 = false) → (v20_8 = false)) v20_8 v20_7 h13 k338
    have k341 : v20_6 = true := (by decide : ∀ (v30_7 v20_7 v21_7 v20_8 v20_6 : Bool), (v30_7 = rule v20_7 v21_7 v21_7 v20_8 v20_6) → (v30_7 = false) → (v20_7 = false) → (v21_7 = false) → (v20_8 = false) → (v20_6 = true)) v30_7 v20_7 v21_7 v20_8 v20_6 h14 k325 k338 k339 k340
    have k342 : v20_5 = true := (by decide : ∀ (v20_6 v20_5 : Bool), (v20_6 = true → v20_5 = true) → (v20_6 = true) → (v20_5 = true)) v20_6 v20_5 h15 k341
    exact (by decide : ∀ (v20_6 v20_7 : Bool), (v20_6 = true → v20_7 = true) → (v20_7 = false) → (v20_6 = true) → (False)) v20_6 v20_7 h16 k338 k341
  have leaf3 : (!v30_4) = true := by
    by_contra hh
    have wrong : (!v30_4) = false := Bool.eq_false_of_not_eq_true hh
    have k344 : v12_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false)) v12_6 v11_6 v12_7 v12_5 g0
    have k345 : v11_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false)) v12_6 v11_6 v12_7 v12_5 g0 k344
    have k346 : v10_6 = false := (by decide : ∀ (v10_6 v11_6 : Bool), (v10_6 = true → v11_6 = true) → (v11_6 = false) → (v10_6 = false)) v10_6 v11_6 h4 k345
    have k347 : v12_7 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false)) v12_6 v11_6 v12_7 v12_5 g0 k344 k345
    have k348 : v12_5 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false) → (v12_5 = false)) v12_6 v11_6 v12_7 v12_5 g0 k344 k345 k347
    have k349 : v21_6 = true := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded true v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = true)) v21_6 v20_6 v21_7 v21_5 g1
    have k350 : v30_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false)) v30_6 v31_6 v30_7 v30_5 g2
    have k351 : v31_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false)) v30_6 v31_6 v30_7 v30_5 g2 k350
    have k352 : v30_7 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false)) v30_6 v31_6 v30_7 v30_5 g2 k350 k351
    have k353 : v30_8 = false := (by decide : ∀ (v30_8 v30_7 : Bool), (v30_8 = true → v30_7 = true) → (v30_7 = false) → (v30_8 = false)) v30_8 v30_7 h1 k352
    have k354 : v30_5 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false)) v30_6 v31_6 v30_7 v30_5 g2 k350 k351 k352
    have k355 : v40_6 = true := (by decide : ∀ (v40_6 v30_6 v31_6 v30_7 v30_5 : Bool), (v40_6 = rule v30_6 v31_6 v31_6 v30_7 v30_5) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false) → (v40_6 = true)) v40_6 v30_6 v31_6 v30_7 v30_5 h2 k350 k351 k352 k354
    have k356 : v30_4 = false := (by decide : ∀ (v30_4 v30_5 : Bool), (v30_4 = true → v30_5 = true) → (v30_5 = false) → (v30_4 = false)) v30_4 v30_5 h3 k354
    have k357 : v40_7 = true := (by decide : ∀ (v40_6 v40_7 : Bool), (v40_6 = true → v40_7 = true) → (v40_6 = true) → (v40_7 = true)) v40_6 v40_7 h7 k355
    have k358 : v40_5 = true := (by decide : ∀ (v40_6 v40_5 : Bool), (v40_6 = true → v40_5 = true) → (v40_6 = true) → (v40_5 = true)) v40_6 v40_5 h8 k355
    have k359 : v50_6 = false := (by decide : ∀ (v50_6 v40_6 v41_6 v40_7 v40_5 : Bool), (v50_6 = rule v40_6 v41_6 v41_6 v40_7 v40_5) → (v40_6 = true) → (v40_7 = true) → (v40_5 = true) → (v50_6 = false)) v50_6 v40_6 v41_6 v40_7 v40_5 h0 k355 k357 k358
    have k360 : v41_6 = true := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded true v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = true)) v41_6 v42_6 v41_7 v41_5 g3
    have k361 : v52_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false)) v52_6 v53_6 v52_7 v52_5 g4
    have k362 : v53_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false)) v52_6 v53_6 v52_7 v52_5 g4 k361
    have k363 : v52_7 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false)) v52_6 v53_6 v52_7 v52_5 g4 k361 k362
    have k364 : v52_5 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false) → (v52_5 = false)) v52_6 v53_6 v52_7 v52_5 g4 k361 k362 k363
    exact (by decide : ∀ (v30_4 : Bool), ((!v30_4) = false) → (v30_4 = false) → (False)) v30_4 wrong k356
  have leaf4 : (!v30_5) = true := by
    by_contra hh
    have wrong : (!v30_5) = false := Bool.eq_false_of_not_eq_true hh
    have k366 : v12_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false)) v12_6 v11_6 v12_7 v12_5 g0
    have k367 : v11_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false)) v12_6 v11_6 v12_7 v12_5 g0 k366
    have k368 : v10_6 = false := (by decide : ∀ (v10_6 v11_6 : Bool), (v10_6 = true → v11_6 = true) → (v11_6 = false) → (v10_6 = false)) v10_6 v11_6 h4 k367
    have k369 : v12_7 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false)) v12_6 v11_6 v12_7 v12_5 g0 k366 k367
    have k370 : v12_5 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false) → (v12_5 = false)) v12_6 v11_6 v12_7 v12_5 g0 k366 k367 k369
    have k371 : v21_6 = true := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded true v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = true)) v21_6 v20_6 v21_7 v21_5 g1
    have k372 : v30_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false)) v30_6 v31_6 v30_7 v30_5 g2
    have k373 : v31_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false)) v30_6 v31_6 v30_7 v30_5 g2 k372
    have k374 : v30_7 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false)) v30_6 v31_6 v30_7 v30_5 g2 k372 k373
    have k375 : v30_8 = false := (by decide : ∀ (v30_8 v30_7 : Bool), (v30_8 = true → v30_7 = true) → (v30_7 = false) → (v30_8 = false)) v30_8 v30_7 h1 k374
    have k376 : v30_5 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false)) v30_6 v31_6 v30_7 v30_5 g2 k372 k373 k374
    have k377 : v40_6 = true := (by decide : ∀ (v40_6 v30_6 v31_6 v30_7 v30_5 : Bool), (v40_6 = rule v30_6 v31_6 v31_6 v30_7 v30_5) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false) → (v40_6 = true)) v40_6 v30_6 v31_6 v30_7 v30_5 h2 k372 k373 k374 k376
    have k378 : v30_4 = false := (by decide : ∀ (v30_4 v30_5 : Bool), (v30_4 = true → v30_5 = true) → (v30_5 = false) → (v30_4 = false)) v30_4 v30_5 h3 k376
    have k379 : v40_7 = true := (by decide : ∀ (v40_6 v40_7 : Bool), (v40_6 = true → v40_7 = true) → (v40_6 = true) → (v40_7 = true)) v40_6 v40_7 h7 k377
    have k380 : v40_5 = true := (by decide : ∀ (v40_6 v40_5 : Bool), (v40_6 = true → v40_5 = true) → (v40_6 = true) → (v40_5 = true)) v40_6 v40_5 h8 k377
    have k381 : v50_6 = false := (by decide : ∀ (v50_6 v40_6 v41_6 v40_7 v40_5 : Bool), (v50_6 = rule v40_6 v41_6 v41_6 v40_7 v40_5) → (v40_6 = true) → (v40_7 = true) → (v40_5 = true) → (v50_6 = false)) v50_6 v40_6 v41_6 v40_7 v40_5 h0 k377 k379 k380
    have k382 : v41_6 = true := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded true v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = true)) v41_6 v42_6 v41_7 v41_5 g3
    have k383 : v52_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false)) v52_6 v53_6 v52_7 v52_5 g4
    have k384 : v53_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false)) v52_6 v53_6 v52_7 v52_5 g4 k383
    have k385 : v52_7 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false)) v52_6 v53_6 v52_7 v52_5 g4 k383 k384
    have k386 : v52_5 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false) → (v52_5 = false)) v52_6 v53_6 v52_7 v52_5 g4 k383 k384 k385
    exact (by decide : ∀ (v30_5 : Bool), ((!v30_5) = false) → (v30_5 = false) → (False)) v30_5 wrong k376
  have leaf5 : (!v30_6) = true := by
    by_contra hh
    have wrong : (!v30_6) = false := Bool.eq_false_of_not_eq_true hh
    have k388 : v12_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false)) v12_6 v11_6 v12_7 v12_5 g0
    have k389 : v11_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false)) v12_6 v11_6 v12_7 v12_5 g0 k388
    have k390 : v10_6 = false := (by decide : ∀ (v10_6 v11_6 : Bool), (v10_6 = true → v11_6 = true) → (v11_6 = false) → (v10_6 = false)) v10_6 v11_6 h4 k389
    have k391 : v12_7 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false)) v12_6 v11_6 v12_7 v12_5 g0 k388 k389
    have k392 : v12_5 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false) → (v12_5 = false)) v12_6 v11_6 v12_7 v12_5 g0 k388 k389 k391
    have k393 : v21_6 = true := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded true v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = true)) v21_6 v20_6 v21_7 v21_5 g1
    have k394 : v30_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false)) v30_6 v31_6 v30_7 v30_5 g2
    have k395 : v31_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false)) v30_6 v31_6 v30_7 v30_5 g2 k394
    have k396 : v30_7 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false)) v30_6 v31_6 v30_7 v30_5 g2 k394 k395
    have k397 : v30_8 = false := (by decide : ∀ (v30_8 v30_7 : Bool), (v30_8 = true → v30_7 = true) → (v30_7 = false) → (v30_8 = false)) v30_8 v30_7 h1 k396
    have k398 : v30_5 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false)) v30_6 v31_6 v30_7 v30_5 g2 k394 k395 k396
    have k399 : v40_6 = true := (by decide : ∀ (v40_6 v30_6 v31_6 v30_7 v30_5 : Bool), (v40_6 = rule v30_6 v31_6 v31_6 v30_7 v30_5) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false) → (v40_6 = true)) v40_6 v30_6 v31_6 v30_7 v30_5 h2 k394 k395 k396 k398
    have k400 : v30_4 = false := (by decide : ∀ (v30_4 v30_5 : Bool), (v30_4 = true → v30_5 = true) → (v30_5 = false) → (v30_4 = false)) v30_4 v30_5 h3 k398
    have k401 : v40_7 = true := (by decide : ∀ (v40_6 v40_7 : Bool), (v40_6 = true → v40_7 = true) → (v40_6 = true) → (v40_7 = true)) v40_6 v40_7 h7 k399
    have k402 : v40_5 = true := (by decide : ∀ (v40_6 v40_5 : Bool), (v40_6 = true → v40_5 = true) → (v40_6 = true) → (v40_5 = true)) v40_6 v40_5 h8 k399
    have k403 : v50_6 = false := (by decide : ∀ (v50_6 v40_6 v41_6 v40_7 v40_5 : Bool), (v50_6 = rule v40_6 v41_6 v41_6 v40_7 v40_5) → (v40_6 = true) → (v40_7 = true) → (v40_5 = true) → (v50_6 = false)) v50_6 v40_6 v41_6 v40_7 v40_5 h0 k399 k401 k402
    have k404 : v41_6 = true := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded true v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = true)) v41_6 v42_6 v41_7 v41_5 g3
    have k405 : v52_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false)) v52_6 v53_6 v52_7 v52_5 g4
    have k406 : v53_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false)) v52_6 v53_6 v52_7 v52_5 g4 k405
    have k407 : v52_7 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false)) v52_6 v53_6 v52_7 v52_5 g4 k405 k406
    have k408 : v52_5 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false) → (v52_5 = false)) v52_6 v53_6 v52_7 v52_5 g4 k405 k406 k407
    exact (by decide : ∀ (v30_6 : Bool), ((!v30_6) = false) → (v30_6 = false) → (False)) v30_6 wrong k394
  have leaf6 : (!v30_7) = true := by
    by_contra hh
    have wrong : (!v30_7) = false := Bool.eq_false_of_not_eq_true hh
    have k410 : v12_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false)) v12_6 v11_6 v12_7 v12_5 g0
    have k411 : v11_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false)) v12_6 v11_6 v12_7 v12_5 g0 k410
    have k412 : v10_6 = false := (by decide : ∀ (v10_6 v11_6 : Bool), (v10_6 = true → v11_6 = true) → (v11_6 = false) → (v10_6 = false)) v10_6 v11_6 h4 k411
    have k413 : v12_7 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false)) v12_6 v11_6 v12_7 v12_5 g0 k410 k411
    have k414 : v12_5 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false) → (v12_5 = false)) v12_6 v11_6 v12_7 v12_5 g0 k410 k411 k413
    have k415 : v21_6 = true := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded true v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = true)) v21_6 v20_6 v21_7 v21_5 g1
    have k416 : v30_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false)) v30_6 v31_6 v30_7 v30_5 g2
    have k417 : v31_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false)) v30_6 v31_6 v30_7 v30_5 g2 k416
    have k418 : v30_7 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false)) v30_6 v31_6 v30_7 v30_5 g2 k416 k417
    have k419 : v30_8 = false := (by decide : ∀ (v30_8 v30_7 : Bool), (v30_8 = true → v30_7 = true) → (v30_7 = false) → (v30_8 = false)) v30_8 v30_7 h1 k418
    have k420 : v30_5 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false)) v30_6 v31_6 v30_7 v30_5 g2 k416 k417 k418
    have k421 : v40_6 = true := (by decide : ∀ (v40_6 v30_6 v31_6 v30_7 v30_5 : Bool), (v40_6 = rule v30_6 v31_6 v31_6 v30_7 v30_5) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false) → (v40_6 = true)) v40_6 v30_6 v31_6 v30_7 v30_5 h2 k416 k417 k418 k420
    have k422 : v30_4 = false := (by decide : ∀ (v30_4 v30_5 : Bool), (v30_4 = true → v30_5 = true) → (v30_5 = false) → (v30_4 = false)) v30_4 v30_5 h3 k420
    have k423 : v40_7 = true := (by decide : ∀ (v40_6 v40_7 : Bool), (v40_6 = true → v40_7 = true) → (v40_6 = true) → (v40_7 = true)) v40_6 v40_7 h7 k421
    have k424 : v40_5 = true := (by decide : ∀ (v40_6 v40_5 : Bool), (v40_6 = true → v40_5 = true) → (v40_6 = true) → (v40_5 = true)) v40_6 v40_5 h8 k421
    have k425 : v50_6 = false := (by decide : ∀ (v50_6 v40_6 v41_6 v40_7 v40_5 : Bool), (v50_6 = rule v40_6 v41_6 v41_6 v40_7 v40_5) → (v40_6 = true) → (v40_7 = true) → (v40_5 = true) → (v50_6 = false)) v50_6 v40_6 v41_6 v40_7 v40_5 h0 k421 k423 k424
    have k426 : v41_6 = true := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded true v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = true)) v41_6 v42_6 v41_7 v41_5 g3
    have k427 : v52_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false)) v52_6 v53_6 v52_7 v52_5 g4
    have k428 : v53_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false)) v52_6 v53_6 v52_7 v52_5 g4 k427
    have k429 : v52_7 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false)) v52_6 v53_6 v52_7 v52_5 g4 k427 k428
    have k430 : v52_5 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false) → (v52_5 = false)) v52_6 v53_6 v52_7 v52_5 g4 k427 k428 k429
    exact (by decide : ∀ (v30_7 : Bool), ((!v30_7) = false) → (v30_7 = false) → (False)) v30_7 wrong k418
  have leaf7 : (!v30_8) = true := by
    by_contra hh
    have wrong : (!v30_8) = false := Bool.eq_false_of_not_eq_true hh
    have k432 : v12_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false)) v12_6 v11_6 v12_7 v12_5 g0
    have k433 : v11_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false)) v12_6 v11_6 v12_7 v12_5 g0 k432
    have k434 : v10_6 = false := (by decide : ∀ (v10_6 v11_6 : Bool), (v10_6 = true → v11_6 = true) → (v11_6 = false) → (v10_6 = false)) v10_6 v11_6 h4 k433
    have k435 : v12_7 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false)) v12_6 v11_6 v12_7 v12_5 g0 k432 k433
    have k436 : v12_5 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false) → (v12_5 = false)) v12_6 v11_6 v12_7 v12_5 g0 k432 k433 k435
    have k437 : v21_6 = true := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded true v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = true)) v21_6 v20_6 v21_7 v21_5 g1
    have k438 : v30_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false)) v30_6 v31_6 v30_7 v30_5 g2
    have k439 : v31_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false)) v30_6 v31_6 v30_7 v30_5 g2 k438
    have k440 : v30_7 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false)) v30_6 v31_6 v30_7 v30_5 g2 k438 k439
    have k441 : v30_8 = false := (by decide : ∀ (v30_8 v30_7 : Bool), (v30_8 = true → v30_7 = true) → (v30_7 = false) → (v30_8 = false)) v30_8 v30_7 h1 k440
    have k442 : v30_5 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false)) v30_6 v31_6 v30_7 v30_5 g2 k438 k439 k440
    have k443 : v40_6 = true := (by decide : ∀ (v40_6 v30_6 v31_6 v30_7 v30_5 : Bool), (v40_6 = rule v30_6 v31_6 v31_6 v30_7 v30_5) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false) → (v40_6 = true)) v40_6 v30_6 v31_6 v30_7 v30_5 h2 k438 k439 k440 k442
    have k444 : v30_4 = false := (by decide : ∀ (v30_4 v30_5 : Bool), (v30_4 = true → v30_5 = true) → (v30_5 = false) → (v30_4 = false)) v30_4 v30_5 h3 k442
    have k445 : v40_7 = true := (by decide : ∀ (v40_6 v40_7 : Bool), (v40_6 = true → v40_7 = true) → (v40_6 = true) → (v40_7 = true)) v40_6 v40_7 h7 k443
    have k446 : v40_5 = true := (by decide : ∀ (v40_6 v40_5 : Bool), (v40_6 = true → v40_5 = true) → (v40_6 = true) → (v40_5 = true)) v40_6 v40_5 h8 k443
    have k447 : v50_6 = false := (by decide : ∀ (v50_6 v40_6 v41_6 v40_7 v40_5 : Bool), (v50_6 = rule v40_6 v41_6 v41_6 v40_7 v40_5) → (v40_6 = true) → (v40_7 = true) → (v40_5 = true) → (v50_6 = false)) v50_6 v40_6 v41_6 v40_7 v40_5 h0 k443 k445 k446
    have k448 : v41_6 = true := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded true v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = true)) v41_6 v42_6 v41_7 v41_5 g3
    have k449 : v52_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false)) v52_6 v53_6 v52_7 v52_5 g4
    have k450 : v53_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false)) v52_6 v53_6 v52_7 v52_5 g4 k449
    have k451 : v52_7 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false)) v52_6 v53_6 v52_7 v52_5 g4 k449 k450
    have k452 : v52_5 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false) → (v52_5 = false)) v52_6 v53_6 v52_7 v52_5 g4 k449 k450 k451
    exact (by decide : ∀ (v30_8 : Bool), ((!v30_8) = false) → (v30_8 = false) → (False)) v30_8 wrong k441
  have leaf8 : (v40_5) = true := by
    by_contra hh
    have wrong : (v40_5) = false := Bool.eq_false_of_not_eq_true hh
    have k454 : v12_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false)) v12_6 v11_6 v12_7 v12_5 g0
    have k455 : v11_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false)) v12_6 v11_6 v12_7 v12_5 g0 k454
    have k456 : v10_6 = false := (by decide : ∀ (v10_6 v11_6 : Bool), (v10_6 = true → v11_6 = true) → (v11_6 = false) → (v10_6 = false)) v10_6 v11_6 h4 k455
    have k457 : v12_7 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false)) v12_6 v11_6 v12_7 v12_5 g0 k454 k455
    have k458 : v12_5 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false) → (v12_5 = false)) v12_6 v11_6 v12_7 v12_5 g0 k454 k455 k457
    have k459 : v21_6 = true := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded true v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = true)) v21_6 v20_6 v21_7 v21_5 g1
    have k460 : v30_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false)) v30_6 v31_6 v30_7 v30_5 g2
    have k461 : v31_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false)) v30_6 v31_6 v30_7 v30_5 g2 k460
    have k462 : v30_7 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false)) v30_6 v31_6 v30_7 v30_5 g2 k460 k461
    have k463 : v30_8 = false := (by decide : ∀ (v30_8 v30_7 : Bool), (v30_8 = true → v30_7 = true) → (v30_7 = false) → (v30_8 = false)) v30_8 v30_7 h1 k462
    have k464 : v30_5 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false)) v30_6 v31_6 v30_7 v30_5 g2 k460 k461 k462
    have k465 : v40_6 = true := (by decide : ∀ (v40_6 v30_6 v31_6 v30_7 v30_5 : Bool), (v40_6 = rule v30_6 v31_6 v31_6 v30_7 v30_5) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false) → (v40_6 = true)) v40_6 v30_6 v31_6 v30_7 v30_5 h2 k460 k461 k462 k464
    have k466 : v30_4 = false := (by decide : ∀ (v30_4 v30_5 : Bool), (v30_4 = true → v30_5 = true) → (v30_5 = false) → (v30_4 = false)) v30_4 v30_5 h3 k464
    have k467 : v40_7 = true := (by decide : ∀ (v40_6 v40_7 : Bool), (v40_6 = true → v40_7 = true) → (v40_6 = true) → (v40_7 = true)) v40_6 v40_7 h7 k465
    have k468 : v40_5 = true := (by decide : ∀ (v40_6 v40_5 : Bool), (v40_6 = true → v40_5 = true) → (v40_6 = true) → (v40_5 = true)) v40_6 v40_5 h8 k465
    have k469 : v50_6 = false := (by decide : ∀ (v50_6 v40_6 v41_6 v40_7 v40_5 : Bool), (v50_6 = rule v40_6 v41_6 v41_6 v40_7 v40_5) → (v40_6 = true) → (v40_7 = true) → (v40_5 = true) → (v50_6 = false)) v50_6 v40_6 v41_6 v40_7 v40_5 h0 k465 k467 k468
    have k470 : v41_6 = true := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded true v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = true)) v41_6 v42_6 v41_7 v41_5 g3
    have k471 : v52_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false)) v52_6 v53_6 v52_7 v52_5 g4
    have k472 : v53_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false)) v52_6 v53_6 v52_7 v52_5 g4 k471
    have k473 : v52_7 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false)) v52_6 v53_6 v52_7 v52_5 g4 k471 k472
    have k474 : v52_5 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false) → (v52_5 = false)) v52_6 v53_6 v52_7 v52_5 g4 k471 k472 k473
    exact (by decide : ∀ (v40_5 : Bool), ((v40_5) = false) → (v40_5 = true) → (False)) v40_5 wrong k468
  have leaf9 : (v40_6) = true := by
    by_contra hh
    have wrong : (v40_6) = false := Bool.eq_false_of_not_eq_true hh
    have k476 : v12_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false)) v12_6 v11_6 v12_7 v12_5 g0
    have k477 : v11_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false)) v12_6 v11_6 v12_7 v12_5 g0 k476
    have k478 : v10_6 = false := (by decide : ∀ (v10_6 v11_6 : Bool), (v10_6 = true → v11_6 = true) → (v11_6 = false) → (v10_6 = false)) v10_6 v11_6 h4 k477
    have k479 : v12_7 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false)) v12_6 v11_6 v12_7 v12_5 g0 k476 k477
    have k480 : v12_5 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false) → (v12_5 = false)) v12_6 v11_6 v12_7 v12_5 g0 k476 k477 k479
    have k481 : v21_6 = true := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded true v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = true)) v21_6 v20_6 v21_7 v21_5 g1
    have k482 : v30_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false)) v30_6 v31_6 v30_7 v30_5 g2
    have k483 : v31_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false)) v30_6 v31_6 v30_7 v30_5 g2 k482
    have k484 : v30_7 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false)) v30_6 v31_6 v30_7 v30_5 g2 k482 k483
    have k485 : v30_8 = false := (by decide : ∀ (v30_8 v30_7 : Bool), (v30_8 = true → v30_7 = true) → (v30_7 = false) → (v30_8 = false)) v30_8 v30_7 h1 k484
    have k486 : v30_5 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false)) v30_6 v31_6 v30_7 v30_5 g2 k482 k483 k484
    have k487 : v40_6 = true := (by decide : ∀ (v40_6 v30_6 v31_6 v30_7 v30_5 : Bool), (v40_6 = rule v30_6 v31_6 v31_6 v30_7 v30_5) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false) → (v40_6 = true)) v40_6 v30_6 v31_6 v30_7 v30_5 h2 k482 k483 k484 k486
    have k488 : v30_4 = false := (by decide : ∀ (v30_4 v30_5 : Bool), (v30_4 = true → v30_5 = true) → (v30_5 = false) → (v30_4 = false)) v30_4 v30_5 h3 k486
    have k489 : v40_7 = true := (by decide : ∀ (v40_6 v40_7 : Bool), (v40_6 = true → v40_7 = true) → (v40_6 = true) → (v40_7 = true)) v40_6 v40_7 h7 k487
    have k490 : v40_5 = true := (by decide : ∀ (v40_6 v40_5 : Bool), (v40_6 = true → v40_5 = true) → (v40_6 = true) → (v40_5 = true)) v40_6 v40_5 h8 k487
    have k491 : v50_6 = false := (by decide : ∀ (v50_6 v40_6 v41_6 v40_7 v40_5 : Bool), (v50_6 = rule v40_6 v41_6 v41_6 v40_7 v40_5) → (v40_6 = true) → (v40_7 = true) → (v40_5 = true) → (v50_6 = false)) v50_6 v40_6 v41_6 v40_7 v40_5 h0 k487 k489 k490
    have k492 : v41_6 = true := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded true v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = true)) v41_6 v42_6 v41_7 v41_5 g3
    have k493 : v52_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false)) v52_6 v53_6 v52_7 v52_5 g4
    have k494 : v53_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false)) v52_6 v53_6 v52_7 v52_5 g4 k493
    have k495 : v52_7 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false)) v52_6 v53_6 v52_7 v52_5 g4 k493 k494
    have k496 : v52_5 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false) → (v52_5 = false)) v52_6 v53_6 v52_7 v52_5 g4 k493 k494 k495
    exact (by decide : ∀ (v40_6 : Bool), ((v40_6) = false) → (v40_6 = true) → (False)) v40_6 wrong k487
  have leaf10 : (v40_7) = true := by
    by_contra hh
    have wrong : (v40_7) = false := Bool.eq_false_of_not_eq_true hh
    have k498 : v12_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false)) v12_6 v11_6 v12_7 v12_5 g0
    have k499 : v11_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false)) v12_6 v11_6 v12_7 v12_5 g0 k498
    have k500 : v10_6 = false := (by decide : ∀ (v10_6 v11_6 : Bool), (v10_6 = true → v11_6 = true) → (v11_6 = false) → (v10_6 = false)) v10_6 v11_6 h4 k499
    have k501 : v12_7 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false)) v12_6 v11_6 v12_7 v12_5 g0 k498 k499
    have k502 : v12_5 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false) → (v12_5 = false)) v12_6 v11_6 v12_7 v12_5 g0 k498 k499 k501
    have k503 : v21_6 = true := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded true v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = true)) v21_6 v20_6 v21_7 v21_5 g1
    have k504 : v30_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false)) v30_6 v31_6 v30_7 v30_5 g2
    have k505 : v31_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false)) v30_6 v31_6 v30_7 v30_5 g2 k504
    have k506 : v30_7 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false)) v30_6 v31_6 v30_7 v30_5 g2 k504 k505
    have k507 : v30_8 = false := (by decide : ∀ (v30_8 v30_7 : Bool), (v30_8 = true → v30_7 = true) → (v30_7 = false) → (v30_8 = false)) v30_8 v30_7 h1 k506
    have k508 : v30_5 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false)) v30_6 v31_6 v30_7 v30_5 g2 k504 k505 k506
    have k509 : v40_6 = true := (by decide : ∀ (v40_6 v30_6 v31_6 v30_7 v30_5 : Bool), (v40_6 = rule v30_6 v31_6 v31_6 v30_7 v30_5) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false) → (v40_6 = true)) v40_6 v30_6 v31_6 v30_7 v30_5 h2 k504 k505 k506 k508
    have k510 : v30_4 = false := (by decide : ∀ (v30_4 v30_5 : Bool), (v30_4 = true → v30_5 = true) → (v30_5 = false) → (v30_4 = false)) v30_4 v30_5 h3 k508
    have k511 : v40_7 = true := (by decide : ∀ (v40_6 v40_7 : Bool), (v40_6 = true → v40_7 = true) → (v40_6 = true) → (v40_7 = true)) v40_6 v40_7 h7 k509
    have k512 : v40_5 = true := (by decide : ∀ (v40_6 v40_5 : Bool), (v40_6 = true → v40_5 = true) → (v40_6 = true) → (v40_5 = true)) v40_6 v40_5 h8 k509
    have k513 : v50_6 = false := (by decide : ∀ (v50_6 v40_6 v41_6 v40_7 v40_5 : Bool), (v50_6 = rule v40_6 v41_6 v41_6 v40_7 v40_5) → (v40_6 = true) → (v40_7 = true) → (v40_5 = true) → (v50_6 = false)) v50_6 v40_6 v41_6 v40_7 v40_5 h0 k509 k511 k512
    have k514 : v41_6 = true := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded true v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = true)) v41_6 v42_6 v41_7 v41_5 g3
    have k515 : v52_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false)) v52_6 v53_6 v52_7 v52_5 g4
    have k516 : v53_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false)) v52_6 v53_6 v52_7 v52_5 g4 k515
    have k517 : v52_7 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false)) v52_6 v53_6 v52_7 v52_5 g4 k515 k516
    have k518 : v52_5 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false) → (v52_5 = false)) v52_6 v53_6 v52_7 v52_5 g4 k515 k516 k517
    exact (by decide : ∀ (v40_7 : Bool), ((v40_7) = false) → (v40_7 = true) → (False)) v40_7 wrong k511
  have leaf11 : (!v50_4) = true := by
    by_contra hh
    have wrong : (!v50_4) = false := Bool.eq_false_of_not_eq_true hh
    have k520 : v12_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false)) v12_6 v11_6 v12_7 v12_5 g0
    have k521 : v11_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false)) v12_6 v11_6 v12_7 v12_5 g0 k520
    have k522 : v10_6 = false := (by decide : ∀ (v10_6 v11_6 : Bool), (v10_6 = true → v11_6 = true) → (v11_6 = false) → (v10_6 = false)) v10_6 v11_6 h4 k521
    have k523 : v12_7 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false)) v12_6 v11_6 v12_7 v12_5 g0 k520 k521
    have k524 : v12_5 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false) → (v12_5 = false)) v12_6 v11_6 v12_7 v12_5 g0 k520 k521 k523
    have k525 : v21_6 = true := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded true v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = true)) v21_6 v20_6 v21_7 v21_5 g1
    have k526 : v30_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false)) v30_6 v31_6 v30_7 v30_5 g2
    have k527 : v31_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false)) v30_6 v31_6 v30_7 v30_5 g2 k526
    have k528 : v30_7 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false)) v30_6 v31_6 v30_7 v30_5 g2 k526 k527
    have k529 : v30_8 = false := (by decide : ∀ (v30_8 v30_7 : Bool), (v30_8 = true → v30_7 = true) → (v30_7 = false) → (v30_8 = false)) v30_8 v30_7 h1 k528
    have k530 : v30_5 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false)) v30_6 v31_6 v30_7 v30_5 g2 k526 k527 k528
    have k531 : v40_6 = true := (by decide : ∀ (v40_6 v30_6 v31_6 v30_7 v30_5 : Bool), (v40_6 = rule v30_6 v31_6 v31_6 v30_7 v30_5) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false) → (v40_6 = true)) v40_6 v30_6 v31_6 v30_7 v30_5 h2 k526 k527 k528 k530
    have k532 : v30_4 = false := (by decide : ∀ (v30_4 v30_5 : Bool), (v30_4 = true → v30_5 = true) → (v30_5 = false) → (v30_4 = false)) v30_4 v30_5 h3 k530
    have k533 : v40_7 = true := (by decide : ∀ (v40_6 v40_7 : Bool), (v40_6 = true → v40_7 = true) → (v40_6 = true) → (v40_7 = true)) v40_6 v40_7 h7 k531
    have k534 : v40_5 = true := (by decide : ∀ (v40_6 v40_5 : Bool), (v40_6 = true → v40_5 = true) → (v40_6 = true) → (v40_5 = true)) v40_6 v40_5 h8 k531
    have k535 : v50_6 = false := (by decide : ∀ (v50_6 v40_6 v41_6 v40_7 v40_5 : Bool), (v50_6 = rule v40_6 v41_6 v41_6 v40_7 v40_5) → (v40_6 = true) → (v40_7 = true) → (v40_5 = true) → (v50_6 = false)) v50_6 v40_6 v41_6 v40_7 v40_5 h0 k531 k533 k534
    have k536 : v41_6 = true := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded true v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = true)) v41_6 v42_6 v41_7 v41_5 g3
    have k537 : v52_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false)) v52_6 v53_6 v52_7 v52_5 g4
    have k538 : v53_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false)) v52_6 v53_6 v52_7 v52_5 g4 k537
    have k539 : v52_7 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false)) v52_6 v53_6 v52_7 v52_5 g4 k537 k538
    have k540 : v52_5 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false) → (v52_5 = false)) v52_6 v53_6 v52_7 v52_5 g4 k537 k538 k539
    have k541 : v50_4 = true := (by decide : ∀ (v50_4 : Bool), ((!v50_4) = false) → (v50_4 = true)) v50_4 wrong
    have k542 : v40_4 = true := (by decide : ∀ (v50_4 v40_4 v41_4 v40_5 v40_3 : Bool), (v50_4 = rule v40_4 v41_4 v41_4 v40_5 v40_3) → (v40_5 = true) → (v50_4 = true) → (v40_4 = true)) v50_4 v40_4 v41_4 v40_5 v40_3 h9 k534 k541
    have k543 : v40_3 = false := (by decide : ∀ (v50_4 v40_4 v41_4 v40_5 v40_3 : Bool), (v50_4 = rule v40_4 v41_4 v41_4 v40_5 v40_3) → (v40_5 = true) → (v50_4 = true) → (v40_4 = true) → (v40_3 = false)) v50_4 v40_4 v41_4 v40_5 v40_3 h9 k534 k541 k542
    exact (by decide : ∀ (v40_4 v40_3 : Bool), (v40_4 = true → v40_3 = true) → (v40_4 = true) → (v40_3 = false) → (False)) v40_4 v40_3 h10 k542 k543
  have leaf12 : (!v50_6) = true := by
    by_contra hh
    have wrong : (!v50_6) = false := Bool.eq_false_of_not_eq_true hh
    have k545 : v12_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false)) v12_6 v11_6 v12_7 v12_5 g0
    have k546 : v11_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false)) v12_6 v11_6 v12_7 v12_5 g0 k545
    have k547 : v10_6 = false := (by decide : ∀ (v10_6 v11_6 : Bool), (v10_6 = true → v11_6 = true) → (v11_6 = false) → (v10_6 = false)) v10_6 v11_6 h4 k546
    have k548 : v12_7 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false)) v12_6 v11_6 v12_7 v12_5 g0 k545 k546
    have k549 : v12_5 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false) → (v12_5 = false)) v12_6 v11_6 v12_7 v12_5 g0 k545 k546 k548
    have k550 : v21_6 = true := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded true v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = true)) v21_6 v20_6 v21_7 v21_5 g1
    have k551 : v30_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false)) v30_6 v31_6 v30_7 v30_5 g2
    have k552 : v31_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false)) v30_6 v31_6 v30_7 v30_5 g2 k551
    have k553 : v30_7 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false)) v30_6 v31_6 v30_7 v30_5 g2 k551 k552
    have k554 : v30_8 = false := (by decide : ∀ (v30_8 v30_7 : Bool), (v30_8 = true → v30_7 = true) → (v30_7 = false) → (v30_8 = false)) v30_8 v30_7 h1 k553
    have k555 : v30_5 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false)) v30_6 v31_6 v30_7 v30_5 g2 k551 k552 k553
    have k556 : v40_6 = true := (by decide : ∀ (v40_6 v30_6 v31_6 v30_7 v30_5 : Bool), (v40_6 = rule v30_6 v31_6 v31_6 v30_7 v30_5) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false) → (v40_6 = true)) v40_6 v30_6 v31_6 v30_7 v30_5 h2 k551 k552 k553 k555
    have k557 : v30_4 = false := (by decide : ∀ (v30_4 v30_5 : Bool), (v30_4 = true → v30_5 = true) → (v30_5 = false) → (v30_4 = false)) v30_4 v30_5 h3 k555
    have k558 : v40_7 = true := (by decide : ∀ (v40_6 v40_7 : Bool), (v40_6 = true → v40_7 = true) → (v40_6 = true) → (v40_7 = true)) v40_6 v40_7 h7 k556
    have k559 : v40_5 = true := (by decide : ∀ (v40_6 v40_5 : Bool), (v40_6 = true → v40_5 = true) → (v40_6 = true) → (v40_5 = true)) v40_6 v40_5 h8 k556
    have k560 : v50_6 = false := (by decide : ∀ (v50_6 v40_6 v41_6 v40_7 v40_5 : Bool), (v50_6 = rule v40_6 v41_6 v41_6 v40_7 v40_5) → (v40_6 = true) → (v40_7 = true) → (v40_5 = true) → (v50_6 = false)) v50_6 v40_6 v41_6 v40_7 v40_5 h0 k556 k558 k559
    have k561 : v41_6 = true := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded true v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = true)) v41_6 v42_6 v41_7 v41_5 g3
    have k562 : v52_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false)) v52_6 v53_6 v52_7 v52_5 g4
    have k563 : v53_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false)) v52_6 v53_6 v52_7 v52_5 g4 k562
    have k564 : v52_7 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false)) v52_6 v53_6 v52_7 v52_5 g4 k562 k563
    have k565 : v52_5 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false) → (v52_5 = false)) v52_6 v53_6 v52_7 v52_5 g4 k562 k563 k564
    exact (by decide : ∀ (v50_6 : Bool), ((!v50_6) = false) → (v50_6 = false) → (False)) v50_6 wrong k560
  have leaf13 : (!v50_8) = true := by
    by_contra hh
    have wrong : (!v50_8) = false := Bool.eq_false_of_not_eq_true hh
    have k567 : v12_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false)) v12_6 v11_6 v12_7 v12_5 g0
    have k568 : v11_6 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false)) v12_6 v11_6 v12_7 v12_5 g0 k567
    have k569 : v10_6 = false := (by decide : ∀ (v10_6 v11_6 : Bool), (v10_6 = true → v11_6 = true) → (v11_6 = false) → (v10_6 = false)) v10_6 v11_6 h4 k568
    have k570 : v12_7 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false)) v12_6 v11_6 v12_7 v12_5 g0 k567 k568
    have k571 : v12_5 = false := (by decide : ∀ (v12_6 v11_6 v12_7 v12_5 : Bool), ((guarded false v12_6 v11_6 v12_7 v12_5) = false) → (v12_6 = false) → (v11_6 = false) → (v12_7 = false) → (v12_5 = false)) v12_6 v11_6 v12_7 v12_5 g0 k567 k568 k570
    have k572 : v21_6 = true := (by decide : ∀ (v21_6 v20_6 v21_7 v21_5 : Bool), ((guarded true v21_6 v20_6 v21_7 v21_5) = false) → (v21_6 = true)) v21_6 v20_6 v21_7 v21_5 g1
    have k573 : v30_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false)) v30_6 v31_6 v30_7 v30_5 g2
    have k574 : v31_6 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false)) v30_6 v31_6 v30_7 v30_5 g2 k573
    have k575 : v30_7 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false)) v30_6 v31_6 v30_7 v30_5 g2 k573 k574
    have k576 : v30_8 = false := (by decide : ∀ (v30_8 v30_7 : Bool), (v30_8 = true → v30_7 = true) → (v30_7 = false) → (v30_8 = false)) v30_8 v30_7 h1 k575
    have k577 : v30_5 = false := (by decide : ∀ (v30_6 v31_6 v30_7 v30_5 : Bool), ((guarded false v30_6 v31_6 v30_7 v30_5) = false) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false)) v30_6 v31_6 v30_7 v30_5 g2 k573 k574 k575
    have k578 : v40_6 = true := (by decide : ∀ (v40_6 v30_6 v31_6 v30_7 v30_5 : Bool), (v40_6 = rule v30_6 v31_6 v31_6 v30_7 v30_5) → (v30_6 = false) → (v31_6 = false) → (v30_7 = false) → (v30_5 = false) → (v40_6 = true)) v40_6 v30_6 v31_6 v30_7 v30_5 h2 k573 k574 k575 k577
    have k579 : v30_4 = false := (by decide : ∀ (v30_4 v30_5 : Bool), (v30_4 = true → v30_5 = true) → (v30_5 = false) → (v30_4 = false)) v30_4 v30_5 h3 k577
    have k580 : v40_7 = true := (by decide : ∀ (v40_6 v40_7 : Bool), (v40_6 = true → v40_7 = true) → (v40_6 = true) → (v40_7 = true)) v40_6 v40_7 h7 k578
    have k581 : v40_5 = true := (by decide : ∀ (v40_6 v40_5 : Bool), (v40_6 = true → v40_5 = true) → (v40_6 = true) → (v40_5 = true)) v40_6 v40_5 h8 k578
    have k582 : v50_6 = false := (by decide : ∀ (v50_6 v40_6 v41_6 v40_7 v40_5 : Bool), (v50_6 = rule v40_6 v41_6 v41_6 v40_7 v40_5) → (v40_6 = true) → (v40_7 = true) → (v40_5 = true) → (v50_6 = false)) v50_6 v40_6 v41_6 v40_7 v40_5 h0 k578 k580 k581
    have k583 : v41_6 = true := (by decide : ∀ (v41_6 v42_6 v41_7 v41_5 : Bool), ((guarded true v41_6 v42_6 v41_7 v41_5) = false) → (v41_6 = true)) v41_6 v42_6 v41_7 v41_5 g3
    have k584 : v52_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false)) v52_6 v53_6 v52_7 v52_5 g4
    have k585 : v53_6 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false)) v52_6 v53_6 v52_7 v52_5 g4 k584
    have k586 : v52_7 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false)) v52_6 v53_6 v52_7 v52_5 g4 k584 k585
    have k587 : v52_5 = false := (by decide : ∀ (v52_6 v53_6 v52_7 v52_5 : Bool), ((guarded false v52_6 v53_6 v52_7 v52_5) = false) → (v52_6 = false) → (v53_6 = false) → (v52_7 = false) → (v52_5 = false)) v52_6 v53_6 v52_7 v52_5 g4 k584 k585 k586
    have k588 : v50_8 = true := (by decide : ∀ (v50_8 : Bool), ((!v50_8) = false) → (v50_8 = true)) v50_8 wrong
    have k589 : v40_8 = true := (by decide : ∀ (v50_8 v40_8 v41_8 v40_9 v40_7 : Bool), (v50_8 = rule v40_8 v41_8 v41_8 v40_9 v40_7) → (v40_7 = true) → (v50_8 = true) → (v40_8 = true)) v50_8 v40_8 v41_8 v40_9 v40_7 h5 k580 k588
    have k590 : v40_9 = false := (by decide : ∀ (v50_8 v40_8 v41_8 v40_9 v40_7 : Bool), (v50_8 = rule v40_8 v41_8 v41_8 v40_9 v40_7) → (v40_7 = true) → (v50_8 = true) → (v40_8 = true) → (v40_9 = false)) v50_8 v40_8 v41_8 v40_9 v40_7 h5 k580 k588 k589
    exact (by decide : ∀ (v40_8 v40_9 : Bool), (v40_8 = true → v40_9 = true) → (v40_8 = true) → (v40_9 = false) → (False)) v40_8 v40_9 h6 k589 k590
  rw [leaf0, leaf1, leaf2, leaf3, leaf4, leaf5, leaf6, leaf7, leaf8, leaf9, leaf10, leaf11, leaf12, leaf13] at window
  contradiction
#print axioms axis_guard_0
#print axioms axis_guard_1
end Rule137
