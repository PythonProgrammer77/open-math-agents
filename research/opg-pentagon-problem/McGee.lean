import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Tactic

/-! An explicit 24-vertex obstruction to every proposed pentagon threshold at most seven.
The vertices form a 24-cycle with twelve additional edges (the McGee graph). -/
namespace PentagonMcGee

open SimpleGraph
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

private def index (x : Fin 24) : BitVec 5 := BitVec.ofNat 5 x.val

private def forward (a b : BitVec 5) : Bool :=
  (a < 23 && b == a + 1) || (a == 23 && b == 0) ||
  (a == 0 && b == 12) ||
  (a == 1 && b == 8) ||
  (a == 2 && b == 19) ||
  (a == 3 && b == 15) ||
  (a == 4 && b == 11) ||
  (a == 5 && b == 22) ||
  (a == 6 && b == 18) ||
  (a == 7 && b == 14) ||
  (a == 9 && b == 21) ||
  (a == 10 && b == 17) ||
  (a == 13 && b == 20) ||
  (a == 16 && b == 23)

private def link (a b : BitVec 5) : Bool := forward a b || forward b a

def graph : SimpleGraph (Fin 24) where
  Adj x y := link (index x) (index y) = true
  symm := ⟨fun x y h => by simpa only [link, Bool.or_comm] using h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj := fun x y => inferInstanceAs (Decidable (link (index x) (index y) = true))

theorem cubic : graph.IsRegularOfDegree 3 := by
  change ∀ v : Fin 24, graph.degree v = 3
  decide +kernel


private def InMask (a : Fin 5) (mask : Nat) : Prop := mask.testBit a.val = true
private instance (a : Fin 5) (n : Nat) : Decidable (InMask a n) := inferInstanceAs (Decidable (_ = true))

private theorem shrink {x y : Fin 5} {a b c : Nat}
    (valid : ∀ i j : Fin 5, InMask i a → InMask j b → (cycleGraph 5).Adj i j → InMask i c)
    (hx : InMask x a) (hy : InMask y b) (h : (cycleGraph 5).Adj x y) : InMask x c :=
  valid x y hx hy h

/-- Propagate the two possible neighbours of each label until some vertex has no label left.
Every constraint update and every branch is checked on the five labels by the kernel. -/
theorem no_pentagon : ¬ Nonempty (graph →g cycleGraph 5) := by
  rintro ⟨f⟩
  let c (x : Fin 24) := f x - f 0
  have rot : ∀ a b t : Fin 5, (cycleGraph 5).Adj a b →
      (cycleGraph 5).Adj (a-t) (b-t) := by decide
  have e (x y : Fin 24) (h : graph.Adj x y) : (cycleGraph 5).Adj (c x) (c y) :=
    rot _ _ _ (f.map_rel h)
  have allm : ∀ i : Fin 5, InMask i 31 := by decide
  have start : InMask (c 0) 1 := by simp [c, InMask]
  have m1 : InMask (c 1) 18 := shrink (by decide) (allm (c 1)) start (e 1 0 (by decide))
  have m2 : InMask (c 12) 18 := shrink (by decide) (allm (c 12)) start (e 12 0 (by decide))
  have m3 : InMask (c 23) 18 := shrink (by decide) (allm (c 23)) start (e 23 0 (by decide))
  have m4 : InMask (c 2) 13 := shrink (by decide) (allm (c 2)) m1 (e 2 1 (by decide))
  have m5 : InMask (c 8) 13 := shrink (by decide) (allm (c 8)) m1 (e 8 1 (by decide))
  have m6 : InMask (c 3) 30 := shrink (by decide) (allm (c 3)) m4 (e 3 2 (by decide))
  have m7 : InMask (c 19) 30 := shrink (by decide) (allm (c 19)) m4 (e 19 2 (by decide))
  have m8 : InMask (c 7) 30 := shrink (by decide) (allm (c 7)) m5 (e 7 8 (by decide))
  have m9 : InMask (c 9) 30 := shrink (by decide) (allm (c 9)) m5 (e 9 8 (by decide))
  have m10 : InMask (c 11) 13 := shrink (by decide) (allm (c 11)) m2 (e 11 12 (by decide))
  have m11 : InMask (c 13) 13 := shrink (by decide) (allm (c 13)) m2 (e 13 12 (by decide))
  have m12 : InMask (c 14) 30 := shrink (by decide) (allm (c 14)) m11 (e 14 13 (by decide))
  have m13 : InMask (c 20) 30 := shrink (by decide) (allm (c 20)) m11 (e 20 13 (by decide))
  have m14 : InMask (c 16) 13 := shrink (by decide) (allm (c 16)) m3 (e 16 23 (by decide))
  have m15 : InMask (c 22) 13 := shrink (by decide) (allm (c 22)) m3 (e 22 23 (by decide))
  have m16 : InMask (c 4) 30 := shrink (by decide) (allm (c 4)) m10 (e 4 11 (by decide))
  have m17 : InMask (c 10) 30 := shrink (by decide) (allm (c 10)) m10 (e 10 11 (by decide))
  have m18 : InMask (c 15) 30 := shrink (by decide) (allm (c 15)) m14 (e 15 16 (by decide))
  have m19 : InMask (c 17) 30 := shrink (by decide) (allm (c 17)) m14 (e 17 16 (by decide))
  have m20 : InMask (c 5) 30 := shrink (by decide) (allm (c 5)) m15 (e 5 22 (by decide))
  have m21 : InMask (c 21) 30 := shrink (by decide) (allm (c 21)) m15 (e 21 22 (by decide))
  have m22 := (show ∀ j : Fin 5, InMask j 18 → InMask j 2 ∨ InMask j 16 by decide) _ m1
  rcases m22 with h1 | h1
  ·
    have m23 : InMask (c 2) 5 := shrink (by decide) m4 h1 (e 2 1 (by decide))
    have m24 : InMask (c 8) 5 := shrink (by decide) m5 h1 (e 8 1 (by decide))
    have m25 : InMask (c 3) 26 := shrink (by decide) m6 m23 (e 3 2 (by decide))
    have m26 : InMask (c 19) 26 := shrink (by decide) m7 m23 (e 19 2 (by decide))
    have m27 : InMask (c 4) 28 := shrink (by decide) m16 m25 (e 4 3 (by decide))
    have m28 : InMask (c 15) 28 := shrink (by decide) m18 m25 (e 15 3 (by decide))
    have m29 : InMask (c 7) 26 := shrink (by decide) m8 m24 (e 7 8 (by decide))
    have m30 : InMask (c 9) 26 := shrink (by decide) m9 m24 (e 9 8 (by decide))
    have m31 : InMask (c 10) 28 := shrink (by decide) m17 m30 (e 10 9 (by decide))
    have m32 : InMask (c 21) 28 := shrink (by decide) m21 m30 (e 21 9 (by decide))
    have m33 : InMask (c 18) 29 := shrink (by decide) (allm (c 18)) m26 (e 18 19 (by decide))
    have m34 : InMask (c 20) 28 := shrink (by decide) m13 m26 (e 20 19 (by decide))
    have m35 : InMask (c 6) 29 := shrink (by decide) (allm (c 6)) m29 (e 6 7 (by decide))
    have m36 : InMask (c 14) 28 := shrink (by decide) m12 m29 (e 14 7 (by decide))
    have m37 := (show ∀ j : Fin 5, InMask j 5 → InMask j 1 ∨ InMask j 4 by decide) _ m23
    rcases m37 with h2 | h2
    ·
      have m38 : InMask (c 3) 18 := shrink (by decide) m25 h2 (e 3 2 (by decide))
      have m39 : InMask (c 19) 18 := shrink (by decide) m26 h2 (e 19 2 (by decide))
      have m40 : InMask (c 4) 12 := shrink (by decide) m27 m38 (e 4 3 (by decide))
      have m41 : InMask (c 15) 12 := shrink (by decide) m28 m38 (e 15 3 (by decide))
      have m42 : InMask (c 11) 12 := shrink (by decide) m10 m40 (e 11 4 (by decide))
      have m43 : InMask (c 16) 12 := shrink (by decide) m14 m41 (e 16 15 (by decide))
      have m44 : InMask (c 18) 13 := shrink (by decide) m33 m39 (e 18 19 (by decide))
      have m45 : InMask (c 20) 12 := shrink (by decide) m34 m39 (e 20 19 (by decide))
      have m46 : InMask (c 13) 12 := shrink (by decide) m11 m45 (e 13 20 (by decide))
      have m47 : InMask (c 6) 28 := shrink (by decide) m35 m44 (e 6 18 (by decide))
      have m48 := (show ∀ j : Fin 5, InMask j 18 → InMask j 2 ∨ InMask j 16 by decide) _ m38
      rcases m48 with h3 | h3
      ·
        have m49 : InMask (c 4) 4 := shrink (by decide) m40 h3 (e 4 3 (by decide))
        have m50 : InMask (c 15) 4 := shrink (by decide) m41 h3 (e 15 3 (by decide))
        have m51 : InMask (c 5) 10 := shrink (by decide) m20 m49 (e 5 4 (by decide))
        have m52 : InMask (c 11) 8 := shrink (by decide) m42 m49 (e 11 4 (by decide))
        have m53 : InMask (c 6) 20 := shrink (by decide) m47 m51 (e 6 5 (by decide))
        have m54 : InMask (c 22) 5 := shrink (by decide) m15 m51 (e 22 5 (by decide))
        have m55 : InMask (c 7) 10 := shrink (by decide) m29 m53 (e 7 6 (by decide))
        have m56 : InMask (c 18) 9 := shrink (by decide) m44 m53 (e 18 6 (by decide))
        have m57 : InMask (c 14) 20 := shrink (by decide) m36 m55 (e 14 7 (by decide))
        have m58 : InMask (c 10) 20 := shrink (by decide) m31 m52 (e 10 11 (by decide))
        have m59 : InMask (c 12) 16 := shrink (by decide) m2 m52 (e 12 11 (by decide))
        have m60 : InMask (c 13) 8 := shrink (by decide) m46 m59 (e 13 12 (by decide))
        have m61 : InMask (c 20) 4 := shrink (by decide) m45 m60 (e 20 13 (by decide))
        have m62 : InMask (c 15) 0 := shrink (by decide) m50 m57 (e 15 14 (by decide))
        exact (show ∀ i : Fin 5, ¬ InMask i 0 by decide) _ m62
      ·
        have m63 : InMask (c 4) 8 := shrink (by decide) m40 h3 (e 4 3 (by decide))
        have m64 : InMask (c 15) 8 := shrink (by decide) m41 h3 (e 15 3 (by decide))
        have m65 : InMask (c 5) 20 := shrink (by decide) m20 m63 (e 5 4 (by decide))
        have m66 : InMask (c 11) 4 := shrink (by decide) m42 m63 (e 11 4 (by decide))
        have m67 : InMask (c 6) 8 := shrink (by decide) m47 m65 (e 6 5 (by decide))
        have m68 : InMask (c 22) 9 := shrink (by decide) m15 m65 (e 22 5 (by decide))
        have m69 : InMask (c 7) 16 := shrink (by decide) m29 m67 (e 7 6 (by decide))
        have m70 : InMask (c 18) 4 := shrink (by decide) m44 m67 (e 18 6 (by decide))
        have m71 : InMask (c 8) 1 := shrink (by decide) m24 m69 (e 8 7 (by decide))
        have m72 : InMask (c 14) 8 := shrink (by decide) m36 m69 (e 14 7 (by decide))
        have m73 : InMask (c 9) 18 := shrink (by decide) m30 m71 (e 9 8 (by decide))
        have m74 : InMask (c 10) 12 := shrink (by decide) m31 m73 (e 10 9 (by decide))
        have m75 : InMask (c 21) 12 := shrink (by decide) m32 m73 (e 21 9 (by decide))
        have m76 : InMask (c 10) 8 := shrink (by decide) m74 m66 (e 10 11 (by decide))
        have m77 : InMask (c 12) 2 := shrink (by decide) m2 m66 (e 12 11 (by decide))
        have m78 : InMask (c 13) 4 := shrink (by decide) m46 m77 (e 13 12 (by decide))
        have m79 : InMask (c 20) 8 := shrink (by decide) m45 m78 (e 20 13 (by decide))
        have m80 : InMask (c 15) 0 := shrink (by decide) m64 m72 (e 15 14 (by decide))
        exact (show ∀ i : Fin 5, ¬ InMask i 0 by decide) _ m80
    ·
      have m81 : InMask (c 3) 10 := shrink (by decide) m25 h2 (e 3 2 (by decide))
      have m82 : InMask (c 19) 10 := shrink (by decide) m26 h2 (e 19 2 (by decide))
      have m83 : InMask (c 4) 20 := shrink (by decide) m27 m81 (e 4 3 (by decide))
      have m84 : InMask (c 15) 20 := shrink (by decide) m28 m81 (e 15 3 (by decide))
      have m85 : InMask (c 5) 10 := shrink (by decide) m20 m83 (e 5 4 (by decide))
      have m86 : InMask (c 11) 9 := shrink (by decide) m10 m83 (e 11 4 (by decide))
      have m87 : InMask (c 6) 21 := shrink (by decide) m35 m85 (e 6 5 (by decide))
      have m88 : InMask (c 22) 5 := shrink (by decide) m15 m85 (e 22 5 (by decide))
      have m89 : InMask (c 18) 25 := shrink (by decide) m33 m87 (e 18 6 (by decide))
      have m90 : InMask (c 10) 20 := shrink (by decide) m31 m86 (e 10 11 (by decide))
      have m91 : InMask (c 14) 8 := shrink (by decide) m36 m84 (e 14 15 (by decide))
      have m92 : InMask (c 16) 9 := shrink (by decide) m14 m84 (e 16 15 (by decide))
      have m93 : InMask (c 17) 22 := shrink (by decide) m19 m92 (e 17 16 (by decide))
      have m94 : InMask (c 10) 4 := shrink (by decide) m90 m93 (e 10 17 (by decide))
      have m95 : InMask (c 18) 9 := shrink (by decide) m89 m93 (e 18 17 (by decide))
      have m96 : InMask (c 6) 20 := shrink (by decide) m87 m95 (e 6 18 (by decide))
      have m97 : InMask (c 19) 2 := shrink (by decide) m82 m95 (e 19 18 (by decide))
      have m98 : InMask (c 18) 1 := shrink (by decide) m95 m97 (e 18 19 (by decide))
      have m99 : InMask (c 20) 4 := shrink (by decide) m34 m97 (e 20 19 (by decide))
      have m100 : InMask (c 13) 8 := shrink (by decide) m11 m99 (e 13 20 (by decide))
      have m101 : InMask (c 21) 8 := shrink (by decide) m32 m99 (e 21 20 (by decide))
      have m102 : InMask (c 9) 16 := shrink (by decide) m30 m101 (e 9 21 (by decide))
      have m103 : InMask (c 22) 4 := shrink (by decide) m88 m101 (e 22 21 (by decide))
      have m104 : InMask (c 23) 2 := shrink (by decide) m3 m103 (e 23 22 (by decide))
      have m105 : InMask (c 16) 1 := shrink (by decide) m92 m104 (e 16 23 (by decide))
      have m106 : InMask (c 7) 10 := shrink (by decide) m29 m96 (e 7 6 (by decide))
      have m107 : InMask (c 6) 16 := shrink (by decide) m96 m98 (e 6 18 (by decide))
      have m108 : InMask (c 17) 18 := shrink (by decide) m93 m98 (e 17 18 (by decide))
      have m109 : InMask (c 9) 0 := shrink (by decide) m102 m94 (e 9 10 (by decide))
      exact (show ∀ i : Fin 5, ¬ InMask i 0 by decide) _ m109
  ·
    have m110 : InMask (c 2) 9 := shrink (by decide) m4 h1 (e 2 1 (by decide))
    have m111 : InMask (c 8) 9 := shrink (by decide) m5 h1 (e 8 1 (by decide))
    have m112 : InMask (c 3) 22 := shrink (by decide) m6 m110 (e 3 2 (by decide))
    have m113 : InMask (c 19) 22 := shrink (by decide) m7 m110 (e 19 2 (by decide))
    have m114 : InMask (c 4) 14 := shrink (by decide) m16 m112 (e 4 3 (by decide))
    have m115 : InMask (c 15) 14 := shrink (by decide) m18 m112 (e 15 3 (by decide))
    have m116 : InMask (c 7) 22 := shrink (by decide) m8 m111 (e 7 8 (by decide))
    have m117 : InMask (c 9) 22 := shrink (by decide) m9 m111 (e 9 8 (by decide))
    have m118 : InMask (c 10) 14 := shrink (by decide) m17 m117 (e 10 9 (by decide))
    have m119 : InMask (c 21) 14 := shrink (by decide) m21 m117 (e 21 9 (by decide))
    have m120 : InMask (c 18) 15 := shrink (by decide) (allm (c 18)) m113 (e 18 19 (by decide))
    have m121 : InMask (c 20) 14 := shrink (by decide) m13 m113 (e 20 19 (by decide))
    have m122 : InMask (c 6) 15 := shrink (by decide) (allm (c 6)) m116 (e 6 7 (by decide))
    have m123 : InMask (c 14) 14 := shrink (by decide) m12 m116 (e 14 7 (by decide))
    have m124 := (show ∀ j : Fin 5, InMask j 9 → InMask j 1 ∨ InMask j 8 by decide) _ m110
    rcases m124 with h2 | h2
    ·
      have m125 : InMask (c 3) 18 := shrink (by decide) m112 h2 (e 3 2 (by decide))
      have m126 : InMask (c 19) 18 := shrink (by decide) m113 h2 (e 19 2 (by decide))
      have m127 : InMask (c 4) 12 := shrink (by decide) m114 m125 (e 4 3 (by decide))
      have m128 : InMask (c 15) 12 := shrink (by decide) m115 m125 (e 15 3 (by decide))
      have m129 : InMask (c 11) 12 := shrink (by decide) m10 m127 (e 11 4 (by decide))
      have m130 : InMask (c 16) 12 := shrink (by decide) m14 m128 (e 16 15 (by decide))
      have m131 : InMask (c 18) 13 := shrink (by decide) m120 m126 (e 18 19 (by decide))
      have m132 : InMask (c 20) 12 := shrink (by decide) m121 m126 (e 20 19 (by decide))
      have m133 : InMask (c 13) 12 := shrink (by decide) m11 m132 (e 13 20 (by decide))
      have m134 : InMask (c 6) 14 := shrink (by decide) m122 m131 (e 6 18 (by decide))
      have m135 := (show ∀ j : Fin 5, InMask j 18 → InMask j 2 ∨ InMask j 16 by decide) _ m125
      rcases m135 with h3 | h3
      ·
        have m136 : InMask (c 4) 4 := shrink (by decide) m127 h3 (e 4 3 (by decide))
        have m137 : InMask (c 15) 4 := shrink (by decide) m128 h3 (e 15 3 (by decide))
        have m138 : InMask (c 5) 10 := shrink (by decide) m20 m136 (e 5 4 (by decide))
        have m139 : InMask (c 11) 8 := shrink (by decide) m129 m136 (e 11 4 (by decide))
        have m140 : InMask (c 6) 4 := shrink (by decide) m134 m138 (e 6 5 (by decide))
        have m141 : InMask (c 22) 5 := shrink (by decide) m15 m138 (e 22 5 (by decide))
        have m142 : InMask (c 7) 2 := shrink (by decide) m116 m140 (e 7 6 (by decide))
        have m143 : InMask (c 18) 8 := shrink (by decide) m131 m140 (e 18 6 (by decide))
        have m144 : InMask (c 8) 1 := shrink (by decide) m111 m142 (e 8 7 (by decide))
        have m145 : InMask (c 14) 4 := shrink (by decide) m123 m142 (e 14 7 (by decide))
        have m146 : InMask (c 9) 18 := shrink (by decide) m117 m144 (e 9 8 (by decide))
        have m147 : InMask (c 10) 12 := shrink (by decide) m118 m146 (e 10 9 (by decide))
        have m148 : InMask (c 21) 12 := shrink (by decide) m119 m146 (e 21 9 (by decide))
        have m149 : InMask (c 10) 4 := shrink (by decide) m147 m139 (e 10 11 (by decide))
        have m150 : InMask (c 12) 16 := shrink (by decide) m2 m139 (e 12 11 (by decide))
        have m151 : InMask (c 13) 8 := shrink (by decide) m133 m150 (e 13 12 (by decide))
        have m152 : InMask (c 20) 4 := shrink (by decide) m132 m151 (e 20 13 (by decide))
        have m153 : InMask (c 15) 0 := shrink (by decide) m137 m145 (e 15 14 (by decide))
        exact (show ∀ i : Fin 5, ¬ InMask i 0 by decide) _ m153
      ·
        have m154 : InMask (c 4) 8 := shrink (by decide) m127 h3 (e 4 3 (by decide))
        have m155 : InMask (c 15) 8 := shrink (by decide) m128 h3 (e 15 3 (by decide))
        have m156 : InMask (c 5) 20 := shrink (by decide) m20 m154 (e 5 4 (by decide))
        have m157 : InMask (c 11) 4 := shrink (by decide) m129 m154 (e 11 4 (by decide))
        have m158 : InMask (c 6) 10 := shrink (by decide) m134 m156 (e 6 5 (by decide))
        have m159 : InMask (c 22) 9 := shrink (by decide) m15 m156 (e 22 5 (by decide))
        have m160 : InMask (c 7) 20 := shrink (by decide) m116 m158 (e 7 6 (by decide))
        have m161 : InMask (c 18) 5 := shrink (by decide) m131 m158 (e 18 6 (by decide))
        have m162 : InMask (c 14) 10 := shrink (by decide) m123 m160 (e 14 7 (by decide))
        have m163 : InMask (c 10) 10 := shrink (by decide) m118 m157 (e 10 11 (by decide))
        have m164 : InMask (c 12) 2 := shrink (by decide) m2 m157 (e 12 11 (by decide))
        have m165 : InMask (c 13) 4 := shrink (by decide) m133 m164 (e 13 12 (by decide))
        have m166 : InMask (c 20) 8 := shrink (by decide) m132 m165 (e 20 13 (by decide))
        have m167 : InMask (c 15) 0 := shrink (by decide) m155 m162 (e 15 14 (by decide))
        exact (show ∀ i : Fin 5, ¬ InMask i 0 by decide) _ m167
    ·
      have m168 : InMask (c 3) 20 := shrink (by decide) m112 h2 (e 3 2 (by decide))
      have m169 : InMask (c 19) 20 := shrink (by decide) m113 h2 (e 19 2 (by decide))
      have m170 : InMask (c 4) 10 := shrink (by decide) m114 m168 (e 4 3 (by decide))
      have m171 : InMask (c 15) 10 := shrink (by decide) m115 m168 (e 15 3 (by decide))
      have m172 : InMask (c 5) 20 := shrink (by decide) m20 m170 (e 5 4 (by decide))
      have m173 : InMask (c 11) 5 := shrink (by decide) m10 m170 (e 11 4 (by decide))
      have m174 : InMask (c 6) 11 := shrink (by decide) m122 m172 (e 6 5 (by decide))
      have m175 : InMask (c 22) 9 := shrink (by decide) m15 m172 (e 22 5 (by decide))
      have m176 : InMask (c 18) 7 := shrink (by decide) m120 m174 (e 18 6 (by decide))
      have m177 : InMask (c 10) 10 := shrink (by decide) m118 m173 (e 10 11 (by decide))
      have m178 : InMask (c 14) 4 := shrink (by decide) m123 m171 (e 14 15 (by decide))
      have m179 : InMask (c 16) 5 := shrink (by decide) m14 m171 (e 16 15 (by decide))
      have m180 : InMask (c 17) 26 := shrink (by decide) m19 m179 (e 17 16 (by decide))
      have m181 : InMask (c 10) 8 := shrink (by decide) m177 m180 (e 10 17 (by decide))
      have m182 : InMask (c 18) 5 := shrink (by decide) m176 m180 (e 18 17 (by decide))
      have m183 : InMask (c 6) 10 := shrink (by decide) m174 m182 (e 6 18 (by decide))
      have m184 : InMask (c 19) 16 := shrink (by decide) m169 m182 (e 19 18 (by decide))
      have m185 : InMask (c 18) 1 := shrink (by decide) m182 m184 (e 18 19 (by decide))
      have m186 : InMask (c 20) 8 := shrink (by decide) m121 m184 (e 20 19 (by decide))
      have m187 : InMask (c 13) 4 := shrink (by decide) m11 m186 (e 13 20 (by decide))
      have m188 : InMask (c 21) 4 := shrink (by decide) m119 m186 (e 21 20 (by decide))
      have m189 : InMask (c 9) 2 := shrink (by decide) m117 m188 (e 9 21 (by decide))
      have m190 : InMask (c 22) 8 := shrink (by decide) m175 m188 (e 22 21 (by decide))
      have m191 : InMask (c 23) 16 := shrink (by decide) m3 m190 (e 23 22 (by decide))
      have m192 : InMask (c 16) 1 := shrink (by decide) m179 m191 (e 16 23 (by decide))
      have m193 : InMask (c 7) 20 := shrink (by decide) m116 m183 (e 7 6 (by decide))
      have m194 : InMask (c 6) 2 := shrink (by decide) m183 m185 (e 6 18 (by decide))
      have m195 : InMask (c 17) 18 := shrink (by decide) m180 m185 (e 17 18 (by decide))
      have m196 : InMask (c 9) 0 := shrink (by decide) m189 m181 (e 9 10 (by decide))
      exact (show ∀ i : Fin 5, ¬ InMask i 0 by decide) _ m196

private theorem index_inj : ∀ a b : Fin 24, index a = index b → a = b := by decide

/-- The alternating quantifiers discard impossible edges before enumerating another vertex. -/
private theorem no3 : ∀ v0 : Fin 24, 
    ∀ v1 : Fin 24, graph.Adj v0 v1 → 
    ∀ v2 : Fin 24, graph.Adj v1 v2 → v0 ≠ v2 → 
    graph.Adj v2 v0 → v1 ≠ v0 → v2 ≠ v1 → False := by decide +kernel

private theorem no4 : ∀ v0 : Fin 24, 
    ∀ v1 : Fin 24, graph.Adj v0 v1 → 
    ∀ v2 : Fin 24, graph.Adj v1 v2 → v0 ≠ v2 → 
    ∀ v3 : Fin 24, graph.Adj v2 v3 → v1 ≠ v3 → 
    graph.Adj v3 v0 → v2 ≠ v0 → v3 ≠ v1 → False := by decide +kernel

private theorem no5 : ∀ v0 : Fin 24, 
    ∀ v1 : Fin 24, graph.Adj v0 v1 → 
    ∀ v2 : Fin 24, graph.Adj v1 v2 → v0 ≠ v2 → 
    ∀ v3 : Fin 24, graph.Adj v2 v3 → v1 ≠ v3 → 
    ∀ v4 : Fin 24, graph.Adj v3 v4 → v2 ≠ v4 → 
    graph.Adj v4 v0 → v3 ≠ v0 → v4 ≠ v1 → False := by decide +kernel

private theorem no6 : ∀ v0 : Fin 24, 
    ∀ v1 : Fin 24, graph.Adj v0 v1 → 
    ∀ v2 : Fin 24, graph.Adj v1 v2 → v0 ≠ v2 → 
    ∀ v3 : Fin 24, graph.Adj v2 v3 → v1 ≠ v3 → 
    ∀ v4 : Fin 24, graph.Adj v3 v4 → v2 ≠ v4 → 
    ∀ v5 : Fin 24, graph.Adj v4 v5 → v3 ≠ v5 → 
    graph.Adj v5 v0 → v4 ≠ v0 → v5 ≠ v1 → False := by decide +kernel

theorem seven_le_girth : (7 : ℕ∞) ≤ graph.egirth := by
  apply le_egirth.mpr
  intro x w hw
  have enough : 7 ≤ w.length := by
    by_contra! small
    have low := hw.three_le_length
    let v (i : ℕ) := w.getVert i
    have step (i : ℕ) (hi : i < w.length) : graph.Adj (v i) (v (i+1)) :=
      w.adj_getVert_succ hi
    have last (i : ℕ) (hi : i+1 = w.length) : graph.Adj (v i) (v 0) := by
      have h := step i (by omega)
      simpa [v, hi] using h
    have distinct (i j : ℕ) (hi : i < w.length) (hj : j < w.length) (hne : i ≠ j) :
        v i ≠ v j := fun eq => hne (hw.getVert_injOn'
          (by change i ≤ w.length - 1; omega) (by change j ≤ w.length - 1; omega) eq)
    have cases : w.length = 3 ∨ w.length = 4 ∨ w.length = 5 ∨ w.length = 6 := by omega
    rcases cases with h | h | h | h
    · exact no3 (v 0)
        (v 1)
        (step 0 (by omega))
        (v 2)
        (step 1 (by omega))
        (distinct 0 2 (by omega) (by omega) (by decide))
        (last 2 (by omega))
        (distinct 1 0 (by omega) (by omega) (by decide))
        (distinct 2 1 (by omega) (by omega) (by decide))
    · exact no4 (v 0)
        (v 1)
        (step 0 (by omega))
        (v 2)
        (step 1 (by omega))
        (distinct 0 2 (by omega) (by omega) (by decide))
        (v 3)
        (step 2 (by omega))
        (distinct 1 3 (by omega) (by omega) (by decide))
        (last 3 (by omega))
        (distinct 2 0 (by omega) (by omega) (by decide))
        (distinct 3 1 (by omega) (by omega) (by decide))
    · exact no5 (v 0)
        (v 1)
        (step 0 (by omega))
        (v 2)
        (step 1 (by omega))
        (distinct 0 2 (by omega) (by omega) (by decide))
        (v 3)
        (step 2 (by omega))
        (distinct 1 3 (by omega) (by omega) (by decide))
        (v 4)
        (step 3 (by omega))
        (distinct 2 4 (by omega) (by omega) (by decide))
        (last 4 (by omega))
        (distinct 3 0 (by omega) (by omega) (by decide))
        (distinct 4 1 (by omega) (by omega) (by decide))
    · exact no6 (v 0)
        (v 1)
        (step 0 (by omega))
        (v 2)
        (step 1 (by omega))
        (distinct 0 2 (by omega) (by omega) (by decide))
        (v 3)
        (step 2 (by omega))
        (distinct 1 3 (by omega) (by omega) (by decide))
        (v 4)
        (step 3 (by omega))
        (distinct 2 4 (by omega) (by omega) (by decide))
        (v 5)
        (step 4 (by omega))
        (distinct 3 5 (by omega) (by omega) (by decide))
        (last 5 (by omega))
        (distinct 4 0 (by omega) (by omega) (by decide))
        (distinct 5 1 (by omega) (by omega) (by decide))
  exact_mod_cast enough

/-- A uniform bound that solves the original problem must be at least eight. -/
theorem threshold_at_least_eight (g : ℕ)
    (works : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → (g : ℕ∞) ≤ G.egirth → Nonempty (G →g cycleGraph 5)) :
    8 ≤ g := by
  by_contra! h
  have hg : (g : ℕ∞) ≤ 7 := by exact_mod_cast (show g ≤ 7 by omega)
  exact no_pentagon (works _ graph cubic (hg.trans seven_le_girth))

#print axioms threshold_at_least_eight
end PentagonMcGee
