import Entries
import Trial

namespace Sun

/-- Check a totient by primality or one step of its multiplicative recurrence. -/
def phiCheck (n : ℕ) : Bool :=
  if n ≤ 1 then phi n == n
  else
    let d := divisor n
    if d = 0 then test n && (phi n == n - 1)
    else
      1 < d && d < n && test d && n % d == 0 &&
        (phi n == (if (n/d)%d = 0 then d else d - 1) * phi (n/d))

def check (n : ℕ) : Bool :=
  phiCheck n && (if n ≤ 5 then true else
    let k := witness n
    0 < k && k ^ 2 < n && test (phi (k ^ 2) * phi (n - k ^ 2) - 1))

def chunk : ℕ → ℕ → Bool
  | 0, b => check b
  | i+1, b => chunk i b && chunk i (b + 2^i)

end Sun
