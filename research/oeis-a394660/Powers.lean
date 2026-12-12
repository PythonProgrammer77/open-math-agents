import Certificates
namespace SmoothGap
private theorem liftBit {m a b c f : ℕ} (old : 3^a ≡ b [MOD m])
    (step : b^2*3^f ≡ c [MOD m]) : 3^(a*2+f) ≡ c [MOD m] := by
  rw [pow_add,pow_mul]
  exact ((old.pow 2).mul_right _).trans step

theorem three_period : 3^118800 ≡ 1 [MOD mixedMod] := by
  have h0 : 3^0 ≡ 1 [MOD mixedMod] := by decide
  have h1 : 3^1 ≡ 3 [MOD mixedMod] := by
    rw [show 1 = 0*2+1 by decide]
    exact @liftBit mixedMod 0 1 3 1 h0 (by decide)
  have h3 : 3^3 ≡ 27 [MOD mixedMod] := by
    rw [show 3 = 1*2+1 by decide]
    exact @liftBit mixedMod 1 3 27 1 h1 (by decide)
  have h7 : 3^7 ≡ 2187 [MOD mixedMod] := by
    rw [show 7 = 3*2+1 by decide]
    exact @liftBit mixedMod 3 27 2187 1 h3 (by decide)
  have h14 : 3^14 ≡ 4782969 [MOD mixedMod] := by
    rw [show 14 = 7*2+0 by decide]
    exact @liftBit mixedMod 7 2187 4782969 0 h7 (by decide)
  have h29 : 3^29 ≡ 68630377364883 [MOD mixedMod] := by
    rw [show 29 = 14*2+1 by decide]
    exact @liftBit mixedMod 14 4782969 68630377364883 1 h14 (by decide)
  have h58 : 3^58 ≡ 387911728762830869981829 [MOD mixedMod] := by
    rw [show 58 = 29*2+0 by decide]
    exact @liftBit mixedMod 29 68630377364883 387911728762830869981829 0 h29 (by decide)
  have h116 : 3^116 ≡ 270944272812089826588466 [MOD mixedMod] := by
    rw [show 116 = 58*2+0 by decide]
    exact @liftBit mixedMod 58 387911728762830869981829 270944272812089826588466 0 h58 (by decide)
  have h232 : 3^232 ≡ 58853233426368254110136 [MOD mixedMod] := by
    rw [show 232 = 116*2+0 by decide]
    exact @liftBit mixedMod 116 270944272812089826588466 58853233426368254110136 0 h116 (by decide)
  have h464 : 3^464 ≡ 441856405306914824946911 [MOD mixedMod] := by
    rw [show 464 = 232*2+0 by decide]
    exact @liftBit mixedMod 232 58853233426368254110136 441856405306914824946911 0 h232 (by decide)
  have h928 : 3^928 ≡ 249241080724578718682351 [MOD mixedMod] := by
    rw [show 928 = 464*2+0 by decide]
    exact @liftBit mixedMod 464 441856405306914824946911 249241080724578718682351 0 h464 (by decide)
  have h1856 : 3^1856 ≡ 444385250854722989635651 [MOD mixedMod] := by
    rw [show 1856 = 928*2+0 by decide]
    exact @liftBit mixedMod 928 249241080724578718682351 444385250854722989635651 0 h928 (by decide)
  have h3712 : 3^3712 ≡ 66436366726951571261811 [MOD mixedMod] := by
    rw [show 3712 = 1856*2+0 by decide]
    exact @liftBit mixedMod 1856 444385250854722989635651 66436366726951571261811 0 h1856 (by decide)
  have h7425 : 3^7425 ≡ 308147194761131928708078 [MOD mixedMod] := by
    rw [show 7425 = 3712*2+1 by decide]
    exact @liftBit mixedMod 3712 66436366726951571261811 308147194761131928708078 1 h3712 (by decide)
  have h14850 : 3^14850 ≡ 438317202059581092185939 [MOD mixedMod] := by
    rw [show 14850 = 7425*2+0 by decide]
    exact @liftBit mixedMod 7425 308147194761131928708078 438317202059581092185939 0 h7425 (by decide)
  have h29700 : 3^29700 ≡ 121259894369090892745331 [MOD mixedMod] := by
    rw [show 29700 = 14850*2+0 by decide]
    exact @liftBit mixedMod 14850 438317202059581092185939 121259894369090892745331 0 h14850 (by decide)
  have h59400 : 3^59400 ≡ 339898686583878855798366 [MOD mixedMod] := by
    rw [show 59400 = 29700*2+0 by decide]
    exact @liftBit mixedMod 29700 121259894369090892745331 339898686583878855798366 0 h29700 (by decide)
  have h118800 : 3^118800 ≡ 1 [MOD mixedMod] := by
    rw [show 118800 = 59400*2+0 by decide]
    exact @liftBit mixedMod 59400 339898686583878855798366 1 0 h59400 (by decide)
  exact h118800
#print axioms three_period
end SmoothGap
