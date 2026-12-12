import Transfer
namespace Rule137

/-- The two eastern faces may have any common value. The strip can therefore
have fixed dimensions even when the wavefront is arbitrarily far away. -/
theorem strip_of_equal_faces (t : ℕ) (a b : ℤ) (w h : ℕ)
    (same : face t (a+w) (b+h)=face t (a+w) b) :
    face t a b=face t a (b+h)+(rect (vertex (t+1)) a b w h-rect (vertex t) a b w h) := by
  rw [four_corners,same]
  ring

/-- Two histories with the same rectangle parity change and three matching
corner faces must agree on the fourth face. -/
theorem fourth_from_three (s t : ℕ) (a b c d : ℤ) (w h : ℕ)
    (changeEq : rect (vertex (s+1)) a b w h-rect (vertex s) a b w h =
      rect (vertex (t+1)) c d w h-rect (vertex t) c d w h)
    (ne : face s (a+w) (b+h)=face t (c+w) (d+h))
    (nw : face s a (b+h)=face t c (d+h))
    (se : face s (a+w) b=face t (c+w) d) :
    face s a b=face t c d := by
  rw [four_corners,four_corners,ne,nw,se] at changeEq
  linear_combination changeEq

/-- Recover the row-six cell from a fixed-width parity strip and an axis
observation whenever the two opposite corner faces match. -/
theorem finite_row_six (t : ℕ) (a : ℤ) (w : ℕ)
    (same : face t (a+w) a=face t (a+w) (a-6)) :
    bit2 (OMA.S_oeis_a279142.cell 137 t (2*a-5) 6) =
      bit2 (OMA.S_oeis_a279142.cell 137 t (2*a+1) 0) +
      (rect (vertex (t+1)) a (a-6) w 6-rect (vertex t) a (a-6) w 6) := by
  have idx : a-6+(6:ℕ)=a := by norm_num
  have h := strip_of_equal_faces t a (a-6) w 6 (by rw [idx];exact same)
  simp only [face,oddF] at h
  rw [idx,show a+(a-6)+1=2*a-5 by ring,show a-(a-6)=6 by ring,
      show a+a+1=2*a+1 by ring,sub_self] at h
  linear_combination h

#print axioms fourth_from_three
#print axioms finite_row_six
end Rule137
