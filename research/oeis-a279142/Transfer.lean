import Height
namespace Rule137

/-- Moving one corner down to the axis replaces its face by the time
difference of a strip whose width is its distance from that axis. -/
theorem strip_transfer (t : ℕ) (a b : ℤ) (w h : ℕ)
    (far : (t:ℤ)<2*(a+w)+1) :
    face t a b = face t a (b+h) +
      (rect (vertex (t+1)) a b w h-rect (vertex t) a b w h) := by
  rw [four_corners,face_vanish t (a+w) (b+h) (Or.inl far),face_vanish t (a+w) b (Or.inl far)]
  ring

/-- The row-six gate at physical coordinates (2a-5,6) transfers exactly
to the odd axis cell (2a+1,0) and a six-row strip of even sites. -/
theorem row_six (t : ℕ) (a : ℤ) (w : ℕ) (far : (t:ℤ)<2*(a+w)+1) :
    bit2 (OMA.S_oeis_a279142.cell 137 t (2*a-5) 6) =
      bit2 (OMA.S_oeis_a279142.cell 137 t (2*a+1) 0) +
      (rect (vertex (t+1)) a (a-6) w 6-rect (vertex t) a (a-6) w 6) := by
  have h := strip_transfer t a (a-6) w 6 far
  simp only [face,oddF] at h
  rw [show a-6+(6:ℕ)=a by norm_num,show a+(a-6)+1=2*a-5 by ring,
      show a-(a-6)=6 by ring,show a+a+1=2*a+1 by ring,sub_self] at h
  linear_combination h

#print axioms strip_transfer
#print axioms row_six
end Rule137
