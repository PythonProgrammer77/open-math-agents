import Mathlib

namespace SignedTwelve.HoleBudget

private def pairs (d : ℤ) : ℤ := d*(d-1)/2

private def balanced (k d : ℕ) (shift : ℤ) : ℤ :=
  let a : ℤ := d/k
  let b := d%k
  (k-b : ℕ)*pairs (a-shift)+(b:ℤ)*pairs (a+1-shift)

private def usePoint (t : ℕ) (shift : ℤ) : ℤ :=
  if t=0 then 0 else pairs ((t:ℤ)-shift)

private def reject (z zeros : ℕ) (p q : ℤ) : Bool :=
  decide (pairs z - p < 60 ∨ pairs z - 13*(z:ℤ) + 157 - (zeros:ℤ) - q < 36)

private def checkCluster (z₀ t : ℕ) : Bool :=
  reject (z₀+t) 24 (pairs t+3*balanced 4 z₀ 0)
    (pairs ((t:ℤ)-1)+3*balanced 4 z₀ 1)

private def checkTriangle (z₀ a b c : ℕ) : Bool :=
  let e (s : ℕ) := if s=0 then 0 else 1
  let i := 5-e a-e b
  let j := 5-e a-e c
  let k := 5-e b-e c
  if z₀>i*j ∨ z₀>i*k ∨ z₀>j*k ∨ a>k ∨ b>j ∨ c>i then true else
    let bill (shift : ℤ) := usePoint a shift+usePoint b shift+usePoint c shift+
      balanced i (z₀+c) shift+balanced j (z₀+b) shift+balanced k (z₀+a) shift
    reject (z₀+a+b+c) (21+e a+e b+e c) (bill 0) (bill 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The pair-intersection and shifted pair-intersection budgets do not
    permit six exterior points of degree five in any of the retained cases. -/
theorem fiveHoleBudget :
    ((List.range 17).all fun z => (List.range 6).all fun t => checkCluster z (t+1)) &&
    ((List.range 26).all fun z =>
      (List.range 6).all fun a => (List.range 6).all fun b =>
      (List.range 6).all fun c => checkTriangle z a b c) = true := by
  decide +kernel

#print axioms fiveHoleBudget
end SignedTwelve.HoleBudget
