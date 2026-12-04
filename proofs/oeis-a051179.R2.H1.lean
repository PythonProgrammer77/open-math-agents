import OMAReductions.R_oeis_a051179_R2
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four consecutive records for the prime factors of Fermat-number products

The witnesses for F₈ and F₉ come from Brent–Pollard and A. K. Lenstra,
H. W. Lenstra, Manasse and Pollard, respectively. Richard P. Brent gives the
F₁₀ and F₁₁ factorizations and historical references in *Factorization of the
tenth Fermat number*, Math. Comp. 68 (1999), 429–451, Table 1 and sections 6–9.
https://maths-people.anu.edu.au/brent/pd/rpb161.pdf
The decimal values are tabulated in https://oeis.org/A070592/b070592.txt.

For each n in {8,9,10,11}, the displayed prime q dividing Fₙ exceeds Fₙ₋₁.
Every prime divisor of the preceding product divides some Fⱼ with j < n.
This proof follows that comparison from reduction R2 and the desk note by
@bouchetcyril-commits. The new certificates below formalize these known records.

The elliptic certificate checker is the one in the merged project proof
`proofs/OeisA38771.conjecture2.R1.H1.R1.H4.lean`. Its attribution follows.
PARI/GP 2.17.3 supplied the curve data. Lean checks each scalar multiplication,
primality of the terminal factors, and divisibility by the four stated primes.
-/

/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace Hex.ECPP



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/

def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/

def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/

def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/

def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




/-- Replay the remaining `bits` of `q`, from high index to low index. -/

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/

def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/

def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  letI : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end Hex.ECPP

namespace FermatFactorRecords

open OMA.S_oeis_a051179 Finset

/-- The binary Lucas certificate for the terminal factors follows the merged
reduction `oeis-a113890.R1.H1.R1`, which cites @KoaOkano for modular powering. -/
private lemma binaryPower (p f a e : ℕ) :
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%p)
      (fun _ recur b j =>
        if j = 0 then 1%p
        else if j%2 = 0 then recur (b*b%p) (j/2)
        else b * recur (b*b%p) (j/2) % p) f a e = a^e%p := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    dsimp only
    split_ifs with zero even
    · subst e; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2
      omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two,
        ← pow_mul, ← pow_succ']
      congr 2
      omega

private lemma listPrimeFactor {q : ℕ} (prime : q.Prime) (fs : List (ℕ × ℕ))
    (known : ∀ x ∈ fs, x.1.Prime)
    (divides : q ∣ (fs.map fun x => x.1 ^ x.2).prod) :
    ∃ x ∈ fs, q = x.1 := by
  induction fs with
  | nil => simp at divides; exact (prime.ne_one divides).elim
  | cons z zs ih =>
    simp only [List.map_cons, List.prod_cons] at divides
    rcases prime.dvd_mul.mp divides with left | right
    · exact ⟨z, by simp, (Nat.prime_dvd_prime_iff_eq prime
        (known z (by simp))).mp (prime.dvd_of_dvd_pow left)⟩
    · obtain ⟨w, hw, he⟩ := ih (fun x hx => known x (List.mem_cons_of_mem _ hx)) right
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

/-- Lucas primality with a complete factorization of p - 1 and binary modular powers. -/
private theorem prime_of_binary_lucas_certificate (p a : ℕ) (fs : List (ℕ × ℕ)) (hp : 2 ≤ p)
    (prod : (fs.map fun x => x.1 ^ x.2).prod = p-1)
    (known : ∀ x ∈ fs, x.1.Prime)
    (checked :
      let power := fun e : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%p)
          (fun _ recur b j => if j = 0 then 1%p
            else if j%2 = 0 then recur (b*b%p) (j/2)
            else b * recur (b*b%p) (j/2) % p) (e.log2+1) a e
      power (p-1) = 1 ∧ fs.all (fun x => decide (power ((p-1)/x.1) ≠ 1)) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · have one : a^(p-1)%p = 1 := (binaryPower p ((p-1).log2+1) a (p-1)).symm.trans checked.1
    have castOne : ((a^(p-1) : ℕ) : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, one, Nat.cast_one]
    simpa only [Nat.cast_pow] using castOne
  · intro q hq hd
    obtain ⟨x,hx,rfl⟩ := listPrimeFactor hq fs known (prod.symm ▸ hd)
    intro bad
    have one : a^((p-1)/x.1)%p = 1%p := by
      rw [← ZMod.natCast_eq_natCast_iff']
      simpa only [Nat.cast_pow, Nat.cast_one] using bad
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at one
    exact (of_decide_eq_true (List.all_eq_true.mp checked.2 x hx))
      ((binaryPower p (((p-1)/x.1).log2+1) a ((p-1)/x.1)).trans one)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas4931 : Nat.Prime 4931 :=
by
  apply prime_of_binary_lucas_certificate 4931 6 [(2, 1), (5, 1), (17, 1), (29, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas5179 : Nat.Prime 5179 :=
by
  apply prime_of_binary_lucas_certificate 5179 2 [(2, 1), (3, 1), (863, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas7043 : Nat.Prime 7043 :=
by
  apply prime_of_binary_lucas_certificate 7043 2 [(2, 1), (7, 1), (503, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas12113 : Nat.Prime 12113 :=
by
  apply prime_of_binary_lucas_certificate 12113 3 [(2, 4), (757, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · decide +kernel
    · decide +kernel
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas17239 : Nat.Prime 17239 :=
by
  apply prime_of_binary_lucas_certificate 17239 6 [(2, 1), (3, 1), (13, 2), (17, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas155371 : Nat.Prime 155371 :=
by
  apply prime_of_binary_lucas_certificate 155371 2 [(2, 1), (3, 1), (5, 1), (5179, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact lucas5179
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas625397 : Nat.Prime 625397 :=
by
  apply prime_of_binary_lucas_certificate 625397 2 [(2, 2), (17, 2), (541, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas1206731 : Nat.Prime 1206731 :=
by
  apply prime_of_binary_lucas_certificate 1206731 6 [(2, 1), (5, 1), (7, 1), (17239, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact lucas17239
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas5088793 : Nat.Prime 5088793 :=
by
  apply prime_of_binary_lucas_certificate 5088793 5 [(2, 3), (3, 1), (43, 1), (4931, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact lucas4931
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas8755559 : Nat.Prime 8755559 :=
by
  apply prime_of_binary_lucas_certificate 8755559 7 [(2, 1), (7, 1), (625397, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact lucas625397
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas12810377 : Nat.Prime 12810377 :=
by
  apply prime_of_binary_lucas_certificate 12810377 3 [(2, 3), (479, 1), (3343, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas7745142947 : Nat.Prime 7745142947 :=
by
  apply prime_of_binary_lucas_certificate 7745142947 2 [(2, 1), (761, 1), (5088793, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact lucas5088793
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas14656805767 : Nat.Prime 14656805767 :=
by
  apply prime_of_binary_lucas_certificate 14656805767 3 [(2, 1), (3, 3), (31, 1), (8755559, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact lucas8755559
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas15388233713 : Nat.Prime 15388233713 :=
by
  apply prime_of_binary_lucas_certificate 15388233713 3 [(2, 4), (797, 1), (1206731, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact lucas1206731
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas7847999193631 : Nat.Prime 7847999193631 :=
by
  apply prime_of_binary_lucas_certificate 7847999193631 6 [(2, 1), (3, 1), (5, 1), (17, 1), (15388233713, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact lucas15388233713
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas69291636642049 : Nat.Prime 69291636642049 :=
by
  apply prime_of_binary_lucas_certificate 69291636642049 7 [(2, 8), (3, 1), (7043, 1), (12810377, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact lucas7043
    · exact lucas12810377
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas7865516187637483 : Nat.Prime 7865516187637483 :=
by
  apply prime_of_binary_lucas_certificate 7865516187637483 3 [(2, 1), (3, 1), (11, 1), (47, 1), (173, 1), (14656805767, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact lucas14656805767
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas229493900558466289 : Nat.Prime 229493900558466289 :=
by
  apply prime_of_binary_lucas_certificate 229493900558466289 13 [(2, 4), (3, 2), (23, 1), (69291636642049, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact lucas69291636642049
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas1181378937502623943 : Nat.Prime 1181378937502623943 :=
by
  apply prime_of_binary_lucas_certificate 1181378937502623943 3 [(2, 1), (3, 6), (233, 1), (449, 1), (7745142947, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact lucas7745142947
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lucas20426945777491629802791717827 : Nat.Prime 20426945777491629802791717827 :=
by
  apply prime_of_binary_lucas_certificate 20426945777491629802791717827 2 [(2, 1), (433, 1), (1597, 1), (12113, 1), (155371, 1), (7847999193631, 1)] (by decide) (by decide +kernel)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact lucas12113
    · exact lucas155371
    · exact lucas7847999193631
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor8Step5 : Nat.Prime 446419618213090621900718017 :=
  Hex.ECPP.compact_sound _ 0
    99252875342546994606166821
    432123426501114695214973131
    _ lucas1181378937502623943 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor8Step4 : Nat.Prime 2494146406956534147746427883873 :=
  Hex.ECPP.compact_sound _ 0
    551533004623761003352280882136
    17918021765569945025401492486
    _ factor8Step5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor8Step3 : Nat.Prime 274464393209558858746675459054296840572179 :=
  Hex.ECPP.compact_sound _ 0
    242152688840494110930387116620581590503826
    249554291239768456922689646305937329778906
    _ factor8Step4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor8Step2 : Nat.Prime 993514954113436154365231122274553717767249252636392013 :=
  Hex.ECPP.compact_sound _ 0
    174777167036379989746601874100864886292134673430299532
    675281750681856615216365931787872883556195997526408882
    _ factor8Step3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor8Step1 : Nat.Prime 129269211224561518352923317011930783961040683515091954030571 :=
  Hex.ECPP.compact_sound _ 0
    68948667244290891143336616144430139410958053938619866858743
    79819545099423412352719509420562115727246465251103723326343
    _ factor8Step2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor8 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 :=
  Hex.ECPP.compact_sound _ 0
    65406119927358229645862946883091462734511605334506876636372226
    69991487624898502456568023542151819397257393595407175473768173
    _ factor8Step1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor9Step10 : Nat.Prime 4719176553664094753286975334725648101 :=
  Hex.ECPP.compact_sound _ 4206840307271987978926804361660092944
    364910017659240612447453086738081363
    2889573285801924320143090981098289042
    _ lucas20426945777491629802791717827 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor9Step9 : Nat.Prime 129774504843124192602138090075219281189025917 :=
  Hex.ECPP.compact_sound _ 1
    110451685396991073580563043785481565747428265
    36706793686303568242650993319462088750650327
    _ factor9Step10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor9Step8 : Nat.Prime 584029135576695842686720891656689951742089451547169 :=
  Hex.ECPP.compact_sound _ 280121635734684181162906276084887406441999965253207
    350102049152597647837186166537191200188275555876558
    160509139984744992143642040766895694964636212111942
    _ factor9Step9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor9Step7 : Nat.Prime 41586149359060625644323859341393884453301849872467333095917137 :=
  Hex.ECPP.compact_sound _ 76894289700016481280026053570117645951737725463857594035447
    22281877149912675314003953783790676499311301158395196675974037
    2052813896502535054087281931874097150619019992641969729221642
    _ factor9Step8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor9Step6 : Nat.Prime 3202133500647668174612937169287391015090527088788996263303332033 :=
  Hex.ECPP.compact_sound _ 973827174475522463725930139901736309571583464682522706045807268
    1822880501958376528228565056938104123975619325632699747333217453
    1990242635199400904020032254030950749778000890048994185435397648
    _ factor9Step7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor9Step5 : Nat.Prime 329819750566709821985132528436602175316777190597137326392595822361 :=
  Hex.ECPP.compact_sound _ 329819750566709821985132528436602175316777190594789048437036398361
    26713196854731126384433447961994700704791280504691714729405592660
    103808938600431008137415804378403236522777550029227233130382768699
    _ factor9Step6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor9Step4 : Nat.Prime 25066301043069946470870072161181757334400120762626021226175717368601 :=
  Hex.ECPP.compact_sound _ 15504863145878994923807694216565575838256543527856827352538621528603
    8586619174137774857090269639722569473986770846058993814706097551106
    23156444765688185497005002977045476478346769658232728547320745284099
    _ factor9Step5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor9Step3 : Nat.Prime 728577106117871064122309517436908958090376339148679033835061556885536577 :=
  Hex.ECPP.compact_sound _ 539914821170344463694114211309149098187343920087403031800830196172007705
    713780880088798909945379242680585966138829639535592646632208988023450266
    446742621577310656729727572995015880108958248197595121603329853084876130
    _ factor9Step4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor9Step2 : Nat.Prime 27120933522937839285679681087121985322136393942420525776394504239864125412407694307913109 :=
  Hex.ECPP.compact_sound _ 24168161653365503870028447494783560539091778934909229433447504621656391017605218970138548
    1959173366002843629067878178349514376993113908938777810221560534685908283500971693262525
    1989365581004990552646410110091729805479839647354962976125479529415277163105699075134850
    _ factor9Step3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor9Step1 : Nat.Prime 1716759404230395373899970235884114523286899956244306339781286162746031605687363392077838286426613 :=
  Hex.ECPP.compact_sound _ 0
    631036433976871228974698918297294638523514828583539844326838354867198296414117516027583442267513
    319861686831309937635335958937588416165055757931957260606594659327298263881447371608259310702669
    _ factor9Step2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor9 : Nat.Prime 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 :=
  Hex.ECPP.compact_sound _ 421286988774935445393462079058834559143713697400548274943140067628253029124811281359369664103566025
    135929650299854213459755906375162254068083188640994278458212338734478827242939130843036764571216350
    683313162388881715283084366328189750471218943472263342828315069930592762238243747011205370377141183
    _ factor9Step1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step30 : Nat.Prime 1159689594010854752171113 :=
  Hex.ECPP.compact_sound _ 0
    1109526040877190054480117
    504663552260089567276673
    _ lucas229493900558466289 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step29 : Nat.Prime 2014074773467055421851064426156249838057201 :=
  Hex.ECPP.compact_sound _ 0
    645914154462096485902742095721338803913559
    1946881801572646921033386074841724812791486
    _ factor10Step30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step28 : Nat.Prime 129441963365372597856208654368489725203501487963033 :=
  Hex.ECPP.compact_sound _ 27405974700696616888083788566260453714052622073887
    13142395149810853791065006616882578058243397385448
    43592739433677654344561405892673734738542324088084
    _ factor10Step29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step27 : Nat.Prime 326769764417714854658105937495513925961389609115865232769 :=
  Hex.ECPP.compact_sound _ 305761592458286563380034426679434959912756932030388990444
    256494299584511111490923397659316226498714628703130379380
    295406067972504232206297011270251919374590245317050388319
    _ factor10Step28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step26 : Nat.Prime 304756265698186658044353314804275931129338361137047513002340953 :=
  Hex.ECPP.compact_sound _ 197522004814172865251803027933698289365162620374140273722615660
    232044458578236808175476339239813293278816778424533301393398905
    73356732797421343118281390580021142677885717987536220213945916
    _ factor10Step27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step25 : Nat.Prime 141022314933604265810287679649560423614968146114160650567542931315971807 :=
  Hex.ECPP.compact_sound _ 141022314933604265810287679649560423408190467005832621867348912102659807
    15864048863194034785386908416454495970071691287011410543339510021999958
    121016588136304451545626342446365788852908240667222231942698269444495240
    _ factor10Step26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step24 : Nat.Prime 180228210752925454956737378044294016104173249579522453649720987293738823366783 :=
  Hex.ECPP.compact_sound _ 0
    106758257832373001018669360555611166290931745046159127483130686195670340071085
    34923371833393102650325617643072642804265440582894108459720150213137405156956
    _ factor10Step25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step23 : Nat.Prime 902201516556697488160652332953882706511621695572177934776599004462476687363966692339 :=
  Hex.ECPP.compact_sound _ 0
    660656617389034495548719168601751072883123960933191335185383510681885591078101945416
    71051546501372643131808456189849390664707567710635700155750333983815133236977001848
    _ factor10Step24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step22 : Nat.Prime 2061825190633911002300401699991012929258672482848357723481164989045828269494904346542771057122657 :=
  Hex.ECPP.compact_sound _ 43506805475966716597022713854607426592841781474861993100582927582177443365640620757721998170601
    1106539765843851377327747452358984645846932075809500711529281383329226044856148525978234397103296
    1300806381699542963337569219240305013363663765918170749680474186938727295927621667600233183499788
    _ factor10Step23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step21 : Nat.Prime 6511264570273797284374691572588618740728180287559940589812583590920044460115010363425516380760668342869 :=
  Hex.ECPP.compact_sound _ 5995746461259608526314911083888340120873656844320152218551763282466681819978365039187279030111334524202
    3838391137629516744719349827298034898597886602762451165150106113231011354904087992775145408560875393216
    3719942827556790107455569110373302849573017626474327383922748162637420410043852139725183058735419208186
    _ factor10Step22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step20 : Nat.Prime 360207121387669762514154121982770095205896036969611037448591180402885233479985292720189281490640053836467037769 :=
  Hex.ECPP.compact_sound _ 0
    209772872235005042308261323492601020754799198089495603226291023432952239987030104031424118663220760662251106060
    178961850982275544955904044198143281094308449042664522240934067321082856956675707625675588747465070637204210746
    _ factor10Step21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step19 : Nat.Prime 72072199856727888694646254754410907750855742435654181968396386634801258689616284392338534589423645581226578655880900135321 :=
  Hex.ECPP.compact_sound _ 72072199856727888694646254754410907750855742435654181968396386634801258689616284392338534589423645581226578655880749607321
    10958724735679181625197087601505498026046480684267603301791327144005596255324904891971522803302201344156845346885794856217
    8437670912740507326327419124329103234721095941940768674441227212523238515457564219270034827616342626924321872139536525141
    _ factor10Step20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step18 : Nat.Prime 1806655167179755577363751283220225530219395148934304333039654869091802204981030838211170032969290889499117717435254952355907733609 :=
  Hex.ECPP.compact_sound _ 1
    617148012030140930547104977091513451545963084003823117056484745016959257884830155761781346096739286062789123095724747897423443385
    1123720945143258186316791545362600943610883048470899271921678614457246729634912758860945456443218712292155276121960745768438077998
    _ factor10Step19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step17 : Nat.Prime 45166379179493889434093782080505638255484878723357608325991371727331546907650893554556215968454742515753810694968437354621399967821 :=
  Hex.ECPP.compact_sound _ 65001711982057095168000
    16121230133142088134330830344974527614231635566962853498365662717019437948160994145471771892548571336651430400090291462094683100580
    32552085434936346541245015804388767902758790217419676143536199553754827283204073730025406897031529720189857605435628762219847185584
    _ factor10Step18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step16 : Nat.Prime 1113382148529333870162324895524749196563125615789413751329442521751113137970716885790876515570192859681569091150931080836401450852497579448636561 :=
  Hex.ECPP.compact_sound _ 1113382148529333870162324895524749196563125615789413751329442521751113137970716885790876515570192859681569091150931080836401450852497579396968686
    1041480398276314237293287256123125570379617016729701809914829178374476320660547066451068966597265302553668531540994517953337347399049609449794963
    987303509542987336860971141164172577866409180578845678951567276358505934087871006925323924566706967790454542240248016051291159856187530712344520
    _ factor10Step17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step15 : Nat.Prime 26721171564704012883895797492593980717515014778945930031906620522026715321635683524993819986750313966729488415154887665157285248464544088286472251 :=
  Hex.ECPP.compact_sound _ 23142040356216798989038486275040765189317413415814664260713810578001197424913370301324276437243060240912343392197309740535991065420374166976720934
    19546160281529353612825363445158147555936107307084189230796616182100017525390799706727356321538398489654183262662335685776196347546962391714737348
    2545229596256957396489921240912486672736774860366889580868080125586215749667932484653138914015443954372345786563049183745721216362310446629890859
    _ factor10Step16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step14 : Nat.Prime 86100170634343425287292912219027103175169791057723537728089851273142600233165163655768650519633349484281758061584741138045914284689310785934261319951834629 :=
  Hex.ECPP.compact_sound _ 57367693610160111554966254788561760516673463470325210470289355456464199744344015313974461368634823766112372366757116624805300718028185104510535273921212724
    81746501892534240671635026321178554874074902576790164926076391421195868448684157293787902946290435890676225121231818366262737249214064853592089845672326005
    35023025724729483681745704158732864157813003126983659024093636772582528440424283348275781867297549260440980266758989477802136045523177090419449458770591495
    _ factor10Step15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step13 : Nat.Prime 48371764663739211073803456427947178780635789974557545283942703164061697951794054139188930590465717796624501490018345044750749983541361101517154221985960841564477 :=
  Hex.ECPP.compact_sound _ 0
    25543006255677529930347238908725123872227266954315106942229691812834805614140810468916600805674795374723716808415550502605164934783866853896035552383588036314813
    28508060915498371745998595458420256162056173290646149069157366555542700887067893179619928357849323169921047518960188795275627236896952565733694939076388344074534
    _ factor10Step14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step12 : Nat.Prime 49524415443911452734481118991168732103799560213861277030513773837758124152287354655201891557398273123160020135989204378699471791566518701013437830999843581290312639863 :=
  Hex.ECPP.compact_sound _ 525334435891693502176231980514181829312999375409192912095517029132825469282541833508046584054852534835355662434669800917891756076487954114007443441510121251294193124
    1518653296520210554235356007804462181887876392703795870813152907646460570450801631169526150882915166367930328073210804512470450846724096520888179012039042753556752084
    7288891799994787219980683454155847738538286566476142909157920016147549424659051144543192588952330573499780118296946261979448029048317620427408968102485119880992562874
    _ factor10Step13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step11 : Nat.Prime 51233638383992675380268148028857715231245275840431991512339521899942908533388438520117050399673924480476816535378802464249369072398467311219535624688811741372405507358136685903596002547 :=
  Hex.ECPP.compact_sound _ 0
    12412769259987716928004208586456312905037119001786120242442838871246247312563984239258214693834585223501784468583729957598924277690355106416875220367431899608919645296966838744852430254
    34612401487665487068808107927820345180820984798667933469139892987719182914575960615663147090028524334847212634024844484465032260006573676411303774265001344849870715529527654991617694601
    _ factor10Step12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step10 : Nat.Prime 4508560177791355433463597026539478940349584273958015253085877927194975950938182589770300435169840611856837365860234746904620979789317885021271343129719442503833173886954091373054680282731 :=
  Hex.ECPP.compact_sound _ 4508560177791355433463597026539478940349584273958015253085877927194975950938182589770300435169840611856837365860234746904620979789317885021271343129719442503833173886954091373054628614856
    3286087844304589844389175281214920462896629796488631092419359451398500123358880011524502361618924529345185588815887790469455358475030782462700234590858599138176046938849814200660660093796
    2807622093700382928122963475966479850128417496880527610522861565563386352586645398428289941148349961983552078526143444973831898951998206203633083894850313166264319998793076896368089508862
    _ factor10Step11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step9 : Nat.Prime 129864567361102201905485448752443151397829425427086671349885627814924087290823411315743733734632362016173061618791518722652724828537071666064473650681734387113224577827752610261562188264799163 :=
  Hex.ECPP.compact_sound _ 0
    66926461750408123591112085404807705192175923972826680324527463651550334352985667942512556834968990053952921136942946170410661361472311212572802198246518518480235371962576637484431901645804324
    52957935037159848046185110927265526086253197898234895551609956531373504368275696062709105085862007771949513791166409971781566983934758566550391295980006550250854746065580604357522340380445759
    _ factor10Step10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step8 : Nat.Prime 1510360241571940827959714061032974515293936427320734155373777020378332794544019377569977505629350188481901529600763807266449762431108651310182906666436918330270860488060005911005437736832901125484697 :=
  Hex.ECPP.compact_sound _ 700158713105013793637760491375168855764721446150542608359790934516432220731767940541505148546612632152183784208208787141703875003247913469481383355459972616640582100115752900640253383261837884757729
    70369104413339070056772902735823791378001965324256588483524183996790414757613675839282297830052134551091948033068154529490390562734802394978858728161382108987747244686210114149721107544848558270006
    1271254176624367391596127404662082987369099869736418964877152878401536145083600923324270443999000871250069963502425363054092860390620935137297664066057751621337000379021510849532738066526742328133150
    _ factor10Step9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step7 : Nat.Prime 12938288048631969459060148184156370535858849959606816918493553142511114539537311291220974935145534651246453329405198901796850118157600722826646683249697592228064547515075127656874611042727409525308959088153 :=
  Hex.ECPP.compact_sound _ 4858388022680099771454412966285418511241697302817499300802163737092378411229595599060137661298024941400547484656913080353271400025563141323702213412523356218172330690855314401020136268148169915164623357182
    11751201224500560534513819306158408542704540399342832871641931576544492709119385435625345907815505973716339859168395426764798611632317817863449641673599475900460601648069179707519972774648628005510644106763
    4711997529519217922651364070351402122864240866626416527112591372161842521486054473182877296004359955480463230497957715397113359245558836311785065797402295138012378945768715091014806930718293262479534068441
    _ factor10Step8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step6 : Nat.Prime 1936771152863865404235090762130919574624318827003423244980055450561916268766958739116741400966740518549032758013542304844875058557625288380181091585130828904898484318215237727124403110783130341364493887460221231 :=
  Hex.ECPP.compact_sound _ 221836233028799880808784046631212022326243406760629610957200884643114157050754495482496394239687536331830569618040573169418874189785305732590737413373107684195235423774924191221522712154981072164760018747404595
    26417588407935707189401442162215664773450922107032871584835352198739215119748483047973680267667361051390994161840017494338244230178252899479025606696383677073395810733055460099397941579324328008682426306394403
    225391809227235117738136283675513792218422380310971080316716174614084016131676367990278317535380487913987857814039969461895363430442514100225967524330579172528675916734640964097519389787313199873573655072191999
    _ factor10Step7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step5 : Nat.Prime 8583101843652908235555410902027763572527277562341040207963617553199403393247005643537194977111695888104807636242778974385507374003203450940737356845410989104971501418523296041621209163223272686281666989012862130438396162923733 :=
  Hex.ECPP.compact_sound _ 1126954260198607996729560756959470080103227063878426720014079063819382598221362363100487133515107742662113534135256730635644238590143913790284987835393859210472180306305206919978733680084147215646894615693036586885536217307690
    2938756368786343049678341820030901335732132489545686149016351820826711259840803336898537876459430990208353493143640775725876705694056339351684520063575271452193857176066300079912038125122482943600333369536548314925186561460432
    3455060900586433971440866933308973444656957628584586526699102751424086534411728994278048968384693188643051942969884002495451040260047144271746419428211435036567938200925852594566709828733370381002800391132443591648446981971663
    _ factor10Step6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step4 : Nat.Prime 47661964537804599432039196738960171118243972303679796274821968272916287042700622338562043707901247266645996804056163127628332233146889127991606509662077603941998653217565921536732309958365603398862615872612015839028879044600004771 :=
  Hex.ECPP.compact_sound _ 2765069051151487901309340219108710523683266698667298060625461700480327678304184133895182586081177729686974367993304880551904696214704560099680049177517299040769663609795590948687299286076965606850658989111526298417228932189089163
    20555286109942685784131810731017068890954259537869079501228587366229621597604271557402222652031124703414085671591244392659304539926997050293909238671287327510464387555087062485933382437235628675055112383158749050213619250016740878
    20952903732097206214568037194065758873193549439925766560532590209229166138730446146617645186626654470926471320073613531814999113738347696306896480481479116476768279095236975002237499592778220048634608373035042304285192656035888967
    _ factor10Step5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step3 : Nat.Prime 3622309304873149556834978952160973004986541895079664516886469588741637815245247297730715321800494792265095757108268300371181284824488860204479002537140706518312699919389668622907634115742039137156331369995549348242702856030180236353 :=
  Hex.ECPP.compact_sound _ 3622309304873149556834978952160973004986541895079664516886469588741637815245247297730715321800494792265095757108268300371181284824488860204479002537140706518312699919389668622907634115742039137156331369995549348242702856030029708353
    2886454446130705754951404210179940079800576341670463374176799295604058154111453727970780007054875702917543469363748650718143643677693302147386649936315224123755155504335724474139403990015189108270768831124322525762004065987736659763
    817610386643084112326222047898448411998364054162120029887760667004328014326943215013533062650219630735231365714197156441552080032745455659694504259290966809213947649046868697848006131819037726421930178261463438322356955341619923798
    _ factor10Step4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step2 : Nat.Prime 19609610583410257942017910969592732462446977907387931236241808766850227508905343033837018178381045723013951329639754065545102932062745379407330381131697901057382590921648045830906952018484204577322920658193107300285798463363616012129554928691437 :=
  Hex.ECPP.compact_sound _ 0
    685266090383014759446642577914063913618566430904446530843410405521917732112085722586004170080820893527172287161505512579999341041677467630767539915467294184395831221450546328326812680208097303541605338191246907057561035635933009993321206362584
    19197598992552646152655186459539512988886437431435950319406200314376702456222933941723347019053369730208822583477096833589163737773000980942465628607794710202264582813604624091021093779352663638007257083964626788387763941139865166207465092968289
    _ factor10Step3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10Step1 : Nat.Prime 398898698487731467056528344943455363751096424592085297207630873935267327986152487994312623784627232097549797947531877201318496701155876022762876538683334536618460364546164632770768865220585227957856296127813438316632305317586462987314351641457670979 :=
  Hex.ECPP.compact_sound _ 41274349922346411141614805171777374868991660757071438799384603099947464193834833104491666864838659796923452795829697339074202405604557328996379679103820303831588539074805543871495643163803636822373634021610504481998383221180338810759619917898088148
    232135357040660953626984361871618295437910234123665470280161275493665092940854467193068902918883013659907443659776401973215239355075661920306474370365324112324534483792808460935075007044687066189018208215376547754064613766136955279810229095325314785
    154298124547942757247347107618027228542420940289869279861970474581115175626808071364455193615054525248659043390591129490087302331747312072143701800452944112258170326203636561517461437192294977235895906043838874302865038101433754807419303215697416695
    _ factor10Step2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor10 : Nat.Prime 130439874405488189727484768796509903946608530841611892186895295776832416251471863574140227977573104895898783928842923844831149032913798729088601617946094119449010595906710130531906171018354491609619193912488538116080712299672322806217820753127014424577 :=
  Hex.ECPP.compact_sound _ 0
    36749791024036844727371260159406915248043347937493237502923294096626892600300236102277817121479754217650334498156439410359932100661174518390643941282134404766714350395135446484900651207460621620287892166828872891357107790589883129887090516597868344699
    17246867017715467450883796035377406168677812946441782282855020515707322321816866498868439827858464969119612437516162798971485688041901189232637569796741856038869130436958878642684080071765270781349978068068709503352502503779325727664260185517183794133
    _ factor10Step1 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step71 : Nat.Prime 5646048276918389609894551 :=
  Hex.ECPP.compact_sound _ 0
    5434170510803809192431427
    738268442730564447894924
    _ lucas7865516187637483 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step70 : Nat.Prime 192357878035071069495571647165001 :=
  Hex.ECPP.compact_sound _ 0
    120103533867228066884258315931554
    99197856178065596242374717901819
    _ factor11Step71 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step69 : Nat.Prime 76728287464263253415656044891935463877 :=
  Hex.ECPP.compact_sound _ 0
    39779875923686635555859782631667744104
    56190993047746152069936044873506311688
    _ factor11Step70 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step68 : Nat.Prime 42947201070659535097607767720229647512142987 :=
  Hex.ECPP.compact_sound _ 0
    35317054925920711090049707460780857745933483
    6842697523782323124110499149056038771655847
    _ factor11Step69 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step67 : Nat.Prime 12413890474421273402633261756769802815396697603975908571 :=
  Hex.ECPP.compact_sound _ 0
    5689241633139698485388700481522655450061701738926151694
    6173926178366521314610305944403924993586703618391446070
    _ factor11Step68 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step66 : Nat.Prime 132294830785907510651862670542570506595386233116688817737213 :=
  Hex.ECPP.compact_sound _ 0
    112336194140669733561493026104713188551883600292806525067357
    83683710062043317007493724144630304778060686643489386421076
    _ factor11Step67 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step65 : Nat.Prime 10580698599011375277098994133170360305528680507657713687913909911757 :=
  Hex.ECPP.compact_sound _ 0
    8993647966596392533474325991405840356409520515265466445196937774620
    1505915258032875745514291327190340353277850893541643124684157287554
    _ factor11Step66 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step64 : Nat.Prime 286041039091149749934361476780979684132122603196881768211304075603383100761422756324493 :=
  Hex.ECPP.compact_sound _ 286041039091149749934361476780979684132122603196881768211304075603383100761422756324492
    129505516421875470576245474650571007081787326013387955643289852144816335584705784726598
    274825211857150890608003707848722254330308731673050396872975957738880028646178813057552
    _ factor11Step65 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step63 : Nat.Prime 10297477407281390997637013164115268628756413515984825744583083696961817681486551653347849 :=
  Hex.ECPP.compact_sound _ 0
    7532981088412816483419528830105246114210171924980401555145179524853821298003530311645224
    3981293792542009010911782031539024862836960288955881978718370802102286831229939580490928
    _ factor11Step64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step62 : Nat.Prime 20063368138366694747803010797659414745090534697134625968464041827477252349596418912852119051441 :=
  Hex.ECPP.compact_sound _ 0
    17403755560216587036842811240811543930355314607375629553134426123172464665091525101364703995254
    7972857016880168018906438016147042354540265858776249838482467263796832239345105474666234937274
    _ factor11Step63 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step61 : Nat.Prime 26793168257869500721514291781996467502413897320356585910218327286132820815773026328553924929735922106383 :=
  Hex.ECPP.compact_sound _ 23821016673321369722994580984355195109134652497898306342643468477250865825462543774970090478035483148378
    1906068996995484062093777795954365170123697909242580173708885548019923503368678401212336143985308677577
    19653676857055692899952207392539951109628027442303753409481639851529327138682222782831899841651194543067
    _ factor11Step62 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step60 : Nat.Prime 69662237470460701875937158633190815506276133032927122995865459212806978018200073773631365197978739314047963 :=
  Hex.ECPP.compact_sound _ 27287056584990076192903299874037850942505324386106497058085477960838279671492661574149242765122040819116893
    44629218829936844230079170923445447462371761533114811711383796801204107484886537517174803119759718024598422
    33608718413435326257061461680713733607954423456886411912998665773943326718544371900047946236167972653475697
    _ factor11Step61 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step59 : Nat.Prime 811947544188014435825078818691454413369900525243558739993905856146976867234623934346678377146705090880055518068085170899 :=
  Hex.ECPP.compact_sound _ 811947544188014435825078818691454413369900525243558739993905856146976867234623934346678377146705090880055518067934642899
    81257523212332809488087522545156864702987778654062080763233886438436575730335520127402362325530964375489331814545801561
    71975270253444443675743923595891713342473498404616370097472824825016827180606675243264344535679553289522225151729944989
    _ factor11Step60 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step58 : Nat.Prime 80205186418964336260653550434800601300253627300763601081758476603034127859271978453709306284221098647329640606879697268592103256025039 :=
  Hex.ECPP.compact_sound _ 80205186418964336260653550434800601300253627300763601081758476603034127859271978453709306284221098647329640606879697268592099864930255
    63476535538224427580311848693337869774452637151024374815014937570735686971049333032358005304924868375512187508090005773400053085955633
    31465502141524570884502103889313967811527259233766528645742718628541759531763617639800337014104096922218484270733664970633684105296768
    _ factor11Step59 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step57 : Nat.Prime 3448823016015466459208102668696425855910905973932834846515614493930471429620452458612865457546731388808109747687808973680706499923852137 :=
  Hex.ECPP.compact_sound _ 3448823016015466459208102668696425855910905973932834846515614493930471429620452458612865457546731388808109747687808971332428544364428137
    3123455475523149145478013362129026771826914902071652006452354895689699294990745459358991821768764576368458674945601538475312922040263442
    2679879199545979251015287244531210707644184218684089418578538498380166847529524847439099289451161052182640488425807409203928143522593971
    _ factor11Step58 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step56 : Nat.Prime 1875704476074299712236592382218587737402552610230903022304754223584977651436951509312921187275667729810560026893423590836746063368616768032463 :=
  Hex.ECPP.compact_sound _ 1875704476074299712236592382218587737402552610230903022304754223584977651436951509312921187275667729810560026893423590836743715090661208608463
    443315851645624167048928338395323238477884158496859296797146545915133006155022203201526726199021241874338606389419242789064705737830585679506
    1166663137941462220151030259267951161757688420949195527971158231192235619151391314255535934922235660158370875508741393597716273707352225485462
    _ factor11Step57 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step55 : Nat.Prime 20632749236817296834602516204404465111428078712539933245352296459434754452923597697510216097663284852444639286347997607819419833708828912284747 :=
  Hex.ECPP.compact_sound _ 20632749236817296834602516204404465111428078712539933245352296459434754452923597697510216097663284852444639286347997607819417485430873352860747
    13008852968177055791883118981605226279679641308505136164557453509560367466507678334821069510509034918062182014297776712450772788525503188969060
    13798502955197143146831817370839451890026971542805438850488516882086487566166232151404740963154515777465809354508123455387380196311254550766907
    _ factor11Step56 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step54 : Nat.Prime 742778972525422686045690583358560744011410833651437596832682672539651158614514071562533992127470513077368736881512694781069406578696793430279933 :=
  Hex.ECPP.compact_sound _ 742778972525422686045690583358560744011410833651437596832682672539651158614514071562533992127470513077368736881512694781004404866714736335111933
    249771585621152199511200653613155877277679480116852663318497297173147818326820832162596152897659481808946003439143309867177192481650654441490515
    261947456377371544657489270399228135476025864999269256281897510435264889259640692503205804786894086872855590613751506384428378307736099353034093
    _ factor11Step55 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step53 : Nat.Prime 6109771151269900405974966264807146850542883444368478245014799589559302325283814457526428588125611694400223761252774588149881179636180855378997946870164393 :=
  Hex.ECPP.compact_sound _ 3017782533172346074882134340567150410674675613480880034986903412078509239673733493009774471470027144950401722325652184168040584685389777091183892262462905
    1165204786323870023847233142297124061144448057534316604350913647803679068927490415710857872326166053467688363098956947155585409271562399573113927020967890
    3134931235983151635228887723397607319742907656832968646555924952794492741539453779229746833692135267233515870728524575241966800267247820309343297776359
    _ factor11Step54 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step52 : Nat.Prime 61197948418206738045810087944611894556658840989473091704235708697659333166786750544982891876346158467440280191902517460087436384323656050547483257068330935430931 :=
  Hex.ECPP.compact_sound _ 61197948418206738045810087944611894556658840989473091704235708697659333166786750544982891876346158467440280191902517460087436384323656050547483257068330784902931
    22341926927155035986671041636524660556438196050266923021050925979282592170736125499883978299044278113572012565735953159932165193532392001281862359860959728068456
    49445097371402629989080868546064305791586489119717448032192896789157050869013141780093020645453479209094419216288931309656426210737222982007056997209870623893859
    _ factor11Step53 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step51 : Nat.Prime 6201454446688404801905911576930258226391350936739294569285301196138072443208443288656906161116058840594701482548894961569910625881000103285683761813418782200937808566349 :=
  Hex.ECPP.compact_sound _ 3044587964765455360023656855359759988340714028902925922860374184299324540644334457200530823982057675275646631509174219122428199755583111261468697719741844788130078836948
    2034407912450023030063388692666243753614427344560126193675425967529436935075232346659633714037746330177546390977142129274905730338332166678762608637438042132584981112363
    35709913298331134203405079395488487186982191215701139737878475897337680597693349461701450470974726996877714584755766794068775870772863742764762856453208981572192704101
    _ factor11Step52 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step50 : Nat.Prime 6868428779284162266067014797066368084718979378958050042812511178541747210517876455117149550194528820229776774445069866805480731825484672220440839361709868876795320016736978391681 :=
  Hex.ECPP.compact_sound _ 4944780819168596248364669502609953796883144189543794558167663952281174409965953703386355671951277272350265209231032500255962795804010966817834900802379627407359667945455862136400
    831043354805845625592068434974189589931237306056618411896487286927386526809113254918174761872045614698001427168145758067041982771600164414502131477132540364310337462247960105932
    4988506040079403784374302076262884764550848199434157871852126129300374528141208025912825757489393050211183674843199673124474179794662856329879948281008084978746193188361734652358
    _ factor11Step51 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step49 : Nat.Prime 356052479489311687710647980065123455143747172025806356169357766984425633646036197556817915570099053353090403987782494867394834075935700174059814255808279087435521868491812857164491669 :=
  Hex.ECPP.compact_sound _ 133698975838637365318329602837310030934097010408551178310335155069774944938012582867723185561888379356900959173210025579738054511819956660220466083216779822407405525913235521521978938
    58327971398062200749512672930945969812670808496151069774427268411463285385482246070482044772698737631187923095724561130770239548165946816656861884517127464258006007149297312194346673
    52007012287403172496210801665731326655411727093497238356949572851905000451692769498430049528465152525565663149066008885841014408795170813183403685806176845361720491320249213177948251
    _ factor11Step50 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step48 : Nat.Prime 17090519015486961010111103043125925846899864257238705096129172815252430415009737482727259947295477480416721211475231046964526710171628593548573663065874850339955691328526928260905738197 :=
  Hex.ECPP.compact_sound _ 0
    3441552810005328392592005937629956739045998597272978511823102117991277607657019124571572397898653713016194609016624744795339210801159768399082972072799384944057476773661820899984439536
    12950235758606628263304258497934072970793537359245063824995725721432493139328866792891624414386423724500162614698000795328192771109816109117654964393308931351878809839074819265127672127
    _ factor11Step49 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step47 : Nat.Prime 95074557283153964099248066228909525486303944863018916449766588371249270398699169616411747086815174872763734703338201095507515309171001936294204949433076180124902537897814592787863090929203 :=
  Hex.ECPP.compact_sound _ 95074557283153964099248066228909525486303944863018916449766588371249270398699169616411747086815174872763734703338201095507515309171001936294204949433075973347223429569785892593843877617203
    54583287243484807836557238800241349688983447325211043874742774738625915823302004824271101783305836355332559533393344083870299751242754157892425019533997688666283378349321082039149475847140
    52916963774249699678836068401950238697871982734270979144397051530593712760927923730413317191560190511250426471771122946512415264751938294986832398661674576803727984919451150220735468299147
    _ factor11Step48 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step46 : Nat.Prime 119197774598316931188011197769439836752623913510933763309596895811694276128595609808721511826162075131777193739764679706735255354292110851726011547043906118409380203254303501306760829379788339693419 :=
  Hex.ECPP.compact_sound _ 119197774598316931188011197769439836752623913510933763309596895811694276128595609808721511826162075131777193739764679706735255354292110851726011547043906118409379996476624392978732129185769126381419
    83690484411272559180351740193017250683962941033655160067301022693622612691955077792254166467193122264521864835917691492517469198503347161799252169845599762446241416276755782070239244650868037484923
    103963346670376108927808034383596384279167287385957841928106856126200138188534812456945005558799615599905992133253675013687842865323022074285515158180802455886840517683779348645495927157859756700833
    _ factor11Step47 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step45 : Nat.Prime 106324414941698702619705988410340334383340530851752916872160431064031294306707283949379588548936571036462335071370028747409166934186043736391837307686391976955005188855645640211257720829963606076836751 :=
  Hex.ECPP.compact_sound _ 106324414941698702619705988410340334383340530851752916872160431064031294306707283949379588548936571036462335071370028747409166934186043736391837307686391976955005188648867961102929692129769586863524751
    19883013464216236727806092355275658930371553163674072066627435262605047658453710264775128099664571703371578260874845434837859322309921426156089881048493146690183582128665034148073453383984613767963054
    47177796165308221667424803768812497082587196723167629809881343868926542169863233560433168897831497670170401125047438411941238272089286619706497767029617543846017111971993900392834406968162680572183794
    _ factor11Step46 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step44 : Nat.Prime 1716516849794746553669562354509343362412600217436281708491992529653821469760095591451395872469610004985952783874776288932797177968078749118868154655802956495647538402246458817052702981131230955112479778111323517 :=
  Hex.ECPP.compact_sound _ 0
    71025234593508496866141787809540652593079555908503871262552395420389533324583512084235081840581299345874857953245471391069373993261148047513528682793000622814996183542839664066787833468999732140047121640653435
    716130071646033695335259363234090447742252918973687955853384429802712288129837916141181763826257865778668390482048571445569641144350486984007720606469232199386992317180848160940824491467872336328644432331446319
    _ factor11Step45 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step43 : Nat.Prime 3342058306550371539994637904229691526617332623348440486433909455235990401622906116555867763698330679707650098238534510964182470378418100867402822236190239105392779348786536192272996820303431682954324953726489284603 :=
  Hex.ECPP.compact_sound _ 1441985159709447639068904842756115395951290977845816683642952327653636823214110422779653880036987340239369807809911341205546300388128899976409412864377734002024030767988830410872698766186981010324152076837700585131
    1167737137269086027104694114668190143813302051061645662191810725484632800448577186619011125882135855690242656398128333399549036183416770295936296732594397097771690382239624030982566850559573976321672562257748955374
    1700749741988114221696275365389837720987244772763314261536747120871524411535639992061891207432205033206837525577151881288594819029766792625884229529323622673103644897255002099483844533486816331665788299504866158971
    _ factor11Step44 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step42 : Nat.Prime 91291664701729948986493528991938253741079057939386000327428670679226313810731303479840083833183600846894170102343545266854415080238705569786002731483476080225247687194751884169615229262129479185058733289998077316423181 :=
  Hex.ECPP.compact_sound _ 51667875
    85962172853934841461788857771080030604380868066131293521926118999228754761024691607213759767500745199732803740282483985908388966790694531312610378299052425611449693318259722387219550001499655017751497934089923772998738
    10526224113031925616616573629444243993075678636666716855113154638988097333060323548453446583461716598525663347611175944893610063893675779329372314589068808925011985269118067118500555525507862846001977433115007956224684
    _ factor11Step43 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step41 : Nat.Prime 1374667884160340515435533224261500666318043297029709228011753747377408868051530559903480371862042900618295693536088872386942903476744719176429021491270109373657313580606362045730709054136807239569398621079942972714894920367006196967 :=
  Hex.ECPP.compact_sound _ 1846402901797800776120304204882499511104403832958599424123421607709496482801151041098254600583884865556125647999518604036848727665491415907713104049676379922240283406546765073739406525335718553894208472771783978865925127254502927
    883639176538718343884010543979853121215577890193713580665798696073669220106440198517324081301497648328300989666705226268204875722725606213898811746541121221116728969663565539372132115880960741983015760719192704202017628798491574616
    150951249980295719847878697024126699248101209543661393094059480211471223493009452228179043395623483626652984491844140681497762791418782917646172577403899197244823347821389329831379308122974747782864077490202366770697375831138023720
    _ factor11Step42 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step40 : Nat.Prime 9393770991723540346780469319459376619273687781559765534270671044643565461288245256611474665433320368688713729047766732137482632428926441161232589026647547816360994447623606015220563554839689391937377982639418628558653685166673263576788311 :=
  Hex.ECPP.compact_sound _ 6913936887838832588121043775563732944714194468876987926047867186891247549672007084327304881226927225068712802012145766661377659737217445298974895553374941253340309049324830363406378989276876062479560456019640525189469498626750616997244614
    2602302758474736897825625533283656033543319059230483017321891399552231300091592265371191190041062949441033666976629084441000785685790998548787103238095641212208022573391758647211579600602236219481096746280489921401559169463073967187712071
    2983615999367276597252256949909001234536979123173284683819604295085647195740036570034269842864568706561415313396653614464114841505469520169272328428471373731508431530258884934109488269919810740946544299342293082173163139592633880945501148
    _ factor11Step41 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step39 : Nat.Prime 20354784804612342645123328299886428304979039977046150668204936805490514783105232344910256775638046424759279206125760695820050157005830016929792322395274687993248443584958881998271931592342761795197883558226258239091286397989899436232093983900959890181 :=
  Hex.ECPP.compact_sound _ 11177332344200052548767003324668523509935071812578967539300043360663827551734929056946237095719512364261406500944842054759387738791078517258445006430723677800773893865594291439966537874649145722212167885915615966683313582095096967901308498329808189696
    14138782201471924808067927123991977680187551649162357747047633809726730499246962217628715833330434334510807977005273951799035231781456736860854888556958816164327355669257541991382192233168194509309616701215243824643496017483144980930035681588513143370
    306241620920816408214014827187862425434248537086788703706799109874003773494447147742890815900986848507941316520434467827632397557804103077175147532556000856065777214730474416914944121299897633540535521911503117041702270179134395229360961846244645010
    _ factor11Step40 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step38 : Nat.Prime 9159653162075554190305497734948892737240567989670767800692221562470731652397354555209615549037120891141675642756592313119022565675810557349104222567775621945495270989768476120955671046337923935898150173445914318349421000624696898911141397138927163382317 :=
  Hex.ECPP.compact_sound _ 6868844040772406978999840976958245732846025459687467168636632622734751275910941395748031458043136792969889469923187734544461325284907913469191487932440448416708714651447143373101966799918246499554415232215159591891722295092895572958996047971258239867467
    2866232868070162000483609773670372434823854331363718918547626702517452567018429015820653164531312965682289059869901583914009205200558951100580273699355596860922261654178301752496240560797251307279876826051406218417525055211391156343280924513970277009613
    2719000310590261590766184740993658128371510698048642013419429846237675660948227455435224208921208472260884806539906223717992919132678876905518730452087446456958294901189147134815827702468638840494759476377773065275926756627852229827228726180283995234498
    _ factor11Step39 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step37 : Nat.Prime 638968244933228584761521216492299808457164782391443091008488683976395769339587056416867571085280516245152151163057123170869895159500073353150665628707707607625839500268163946929495807881872712510945520192179109997625022949991875929510867939633059848816052911 :=
  Hex.ECPP.compact_sound _ 143275524575628596016365348681218509219245552173534533257543639775500818713005868347763706595410793074753403059812619079876068062730058496730965436077467868164938522088426683850858327752139918752432183688569818726434604608254707696510682602467622411040188339
    260284076456587240457355798292235408438718363662289957095164043299035922366366501140828746598459901470318890897843990612409784060346560300867863717891753302517391779569341542543366153016058137390116836415002085191891057692003573212064616784832321553371435166
    119439412675349421028544025757825760319260444536615619508605004746029859729581367888807346898718664580873397363505767055360533946244296884425670627381560162699263891605385586757082751321701830917746408676527502136929774595292266957393110663322002413850766345
    _ factor11Step38 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step36 : Nat.Prime 3194841224666142923807606082461499042285823911957215455042443419881978846697935282084337855426402581225760755815285615854349475799044363228789362547856011352628335290847935521595127550848326004694601354932077607783936398795765599873041372731644063241663729267 :=
  Hex.ECPP.compact_sound _ 3194841224666142923807606082461499042285823911957215455042443419881978846697935282084337855426402581225760755815285615854349475799044363228789362547856011352628335290847935521595127550848326004694601354932077607783936398795765599873041372731644060888803888755
    431470287377659436719565624158318793003116199908917912102135540206132841908768272991876425964184327763303996062801505472762389899881373826633022433155830141723581759318651630037358975130887827263411712623991108735457390159972684382978492609490905477717317914
    2893105336671907725979856489697183919628203361026657568759185549369912108254178927581066628541502082236743688520459350061188445094866106651450022319115813404572467142720512323468152435684813310733163766229242357078619674441223095820711168624802954725287952473
    _ factor11Step37 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step35 : Nat.Prime 35661694720860293273108512585074463661635477794786975516997300783271631810507856815068570164673468737444877702834646316806658404382642015812410670404648154392098303673454460611718794091041240367266351280660752397567934344339508576168949044450717411413683132390550083001 :=
  Hex.ECPP.compact_sound _ 11534301600313797971269973671152171256882181872030889078020250244037617525364712539806710489574302945177947926968053862953458087250248697576758717726175188133810485698153909708197889787376553817277614478393706174966693347210784209835968436147269267919610828471640823883
    35567781876215479621711263110444202904346837650293545659475544649883449801539805699777950618672393615690404568257671914550624879097026797243993746044763831907729111966342617488159978600603133668718716215542651819838036586392192695832242764425240177863902124722650282026
    16966636499902693932880850343586180797574163696281248326778046768239735859679665874800872126406749454365538054888888314637560115007838930700114656596509422312443000139553097591584516735651042017213935301250587630075096990047525830630091921027782309880859990260315264105
    _ factor11Step36 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step34 : Nat.Prime 149341415961454798286063903531989020466321175476764845946918081061077966268154731356498250988518316398713056203794211989853253014597565610751503422152383372367410778176175812536649743841628757665734974217471795255865658409414798320860997133443564201920639339477440464117325435130162880612557 :=
  Hex.ECPP.compact_sound _ 149341415961454798286063903531989020466321175476764845946918081061077966268154731356498250988518316398713056203794211989853253014597565610751503422152383372367410778176175812536649743841628757665734974217471795255865658409414798320860997133443564201920639339477440464117325435130162880612556
    52405036140196784397552675629015686058624396650012996960485642999522714073715486630354851304969002118864336361492834992632321336318384398592923778937508058797122917735853107795422397121591207150932874466128619502392109085082101911189839486659699532212891839977043061604370438069778972275001
    86098992293686699421548386962786582959691714344832582725459419164626474556845214041078030332981860915141815365370468552178236086520233521147422205970729280321776246839827792559581025901613832197794483125993837112850443028740908640791509056649166935078521400289468591813416043874775616277931
    _ factor11Step35 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step33 : Nat.Prime 583549044065313279571223839964887053658802065715475530535201304138784114867388054145083855267368516516592488994370418848747758649238739465396116846549581812874955494619664518239085284183646339422627987118991149834338494015222549506567696903218290303331274779481204168549600783356928013854315775127 :=
  Hex.ECPP.compact_sound _ 112482955877380096269205193940651947369920260114886718358906393875856788871648185817054004116212839494259898817222369987577048514147139929539715675704495970691528872473221804024632640450242229391022819384191847418818560512479917713432743644671351382117044778633797816642480346024618114902502560113
    307858628845128936443654990017718164292735780358680030474806042932053335826548795630075965811343234938425534513503504484636467029146369747506793260214272534503730626568645625947671263863052039194522545704341370816101349894663580895330665178454723417850618458116465243268796066645126606708529402580
    385109546360642328771471724713936666267592211439357467158868485458952023755713801186639377226852286702917857202984691045241920863039884770249611082462026178525307915404453601759463963480378144327146413283406276964683675427042757141226944981502767195103404637014019631814845424657137841212529324978
    _ factor11Step34 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step32 : Nat.Prime 20424216542285964784992834398771046878058072300041643568732045644857444020358581895077934934357898078080737114802964659706171552723355881288864089629023263057842651145305150311809003303615893601981018371379343128962144113003809650549152283032235646505264554327350735312004655538713003003127892371567 :=
  Hex.ECPP.compact_sound _ 20424216542285964784992834398771046878058072300041643568732045644857444020358581895077934934357898078080737114802964659706171552723355881288864089629023263057842651145305150311809003303615893601981018371379343128962144113003809650549152283032235646505264554327350735312004655538713003000775032531055
    10673930398709549006126907344899334876807865534174457118054292034013211793525725508281416334265740265471670326691375844262989324363013039625393091387139207125078640177318649673443448721127026476349583768102486028260523156998655074743116670448620070122811754858457467566508033895683580402184893863489
    17952747405849184243520390250904235290132174732052398947680329703851181701606684948770689036863142417701650167233588805250017861606861108972014818176726049498425900881612871246566418334857782261147224435933524007185542791723126784397607784682432200819400034421579277285466170157367080657560373509206
    _ factor11Step33 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step31 : Nat.Prime 40848433084571929569985668797542093756116144600083287137464091289714888040717163790155869868715796156161474229605929319412343105446711762577728179258331259004772677478265674395789289674792879747439996968332506299292372340015294937365894058719642704385958375674908944762240690631232393909952034188061 :=
  Hex.ECPP.compact_sound _ 29952192088836836503171883425612561224166257824322133582198570821034847659000132920894718460945373338537160263916825878778444651501401161447731659600726861558045948431891273918757847303235576195311575978059819140647614148481865002929685801595157145715417472658992115137256237313500561012767913204290
    25630252090091945258633307981719571179663248079844196200059745752001038527422752264906980829770463415305596067345214786071438419207417833601062894445160723012976588000697414972512219614848132950441894389437050077962971233836023345934543718694407755872148070227030140654594933636283113148748156852745
    23675577034442428828131609705601856088620857145323671311007367516923268747180768314559147523325918718131955781362803532576878078398630215212979238590552533585282594577768321911380674436145919178680299425712721793772722856645601376686129844518592216144243916419735365852726503748201698254298223678686
    _ factor11Step32 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step30 : Nat.Prime 39356198975559432410864522330699083529111465721697644575045390570810313465701725079737685786541739406780739414524195115444890799461637935179001191141845035316375160472614599363373437854453411697843600720712644412011279720109587579427538583343007145571618227160281059259302388879876978405207220418595950149 :=
  Hex.ECPP.compact_sound _ 29908119911547827824571010057954634847222728523042754463023177236849719080539022232633371486684542181297977005767425716819478017409761549729820767838278798953644529633646755899628332352645969088500790680508706934230697521811113035028123184386448126722114125781857712619044239810506285125905790626213943632
    17595300277847178091377011168883274365449899157420094256441594775661243653225656773238370362532897773103776800877544739317291715179017097335881323090903997685098738281023789682941910382926175397350779701129712172868116945334201763934542628403208632576187045028973096999510474148394496600313186182241800850
    31345998099233833055964406210976420192227538738708168588152371406962117792747783215258959414222162762910578404566313293816935263962458861844895514711940922905577860105672955248644420136541385262204913659195477039843557278599592380523258155525052892520035876323750178344492176123762103505076143986678198876
    _ factor11Step31 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step29 : Nat.Prime 25342228059287435396468648516832910909228377479375121502495976178381511005950522395461559055546385368285448638627611567156008367412581312411840116115585162979481459850347405128821628067301081352671123765428470787731706119329199699598219419059811650486233073304134724559048578983177862701583274000890570178952745213 :=
  Hex.ECPP.compact_sound _ 2666825386826408153172829260002220251879371320596900793434947759974181711663726026125246824533322115601424840110171946371411362304696767778350228710193124389697786940214197569547366624735431583751458867309027978864967826639365854513692187515455842270024607880461411707556508044892495545748964524696409657643115922
    7176164966485739931550074856419092709728463698165547243602780592752751702218316420886465989800966517538304376985350387613908796766730913669210119919415164697612899382863377517108943629305914040013228998250458805392817845235222529329392036937889163994227952904386963549901471665208255305449045175638627400530816431
    298144293434202265580727727076784179055289321100670707120419571415991074765721331817061405632243496988055836395171492810783389073004463060320310372097391912864697793317628309682973855869438747708487984615486956762927910157972682406925925543377265121664920865485168335073960449918387985842911376336064746288161740
    _ factor11Step30 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step28 : Nat.Prime 415040440007431228130196440847508448868392332770864536257393200225629222346167009391255083701820736778851947877612027335920279515572203685741013423970290240698861952794818034803457923909772125687424969018353355330064763506039456789766232736274637357229402128836693988447172835240569107959982412017718528719929438930460867141 :=
  Hex.ECPP.compact_sound _ 79596779946267821488345112062200149934954892302548642796595622296857696014650631712985439473982264992314826469036520233612533182006023782338037316043966754677838424293641994526698573890233875213986194320339172618890630781798815857330314942216512656351240668376599314278221967165864759763574552383165089199453787775075452893
    235240017438627486398165674136859318237701799771301109085901530042384710518741168765556214084021688171104357986669020947785546257328261354137147017950112920245856606130539175901987106072361837167645451544521356427848672015656310437638891696237294082158841495364208203426551970624750849117849584728491435924142531233631698268
    273064472600458656861165379636950550996377642219150122757701592324181729622586925988204312231273957820517346588979178970919317717726685211560854223306114760478304056733851409681870523543543551389835631104579447494893923710127590760246654840026364393025433465720700291370939496956938880585785269790528022037559099316576331190
    _ factor11Step29 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step27 : Nat.Prime 333696611045198460777762039740660839493594664316884201125646065967078522178001276911285797766450176744510446920029517764013764935519429492130560428156634788227141189177569456428730232685055154081452100948215570640887194782675453184343915447309728191905865825917361624692561213569684657514528126172318343030419463929421845657659747273 :=
  Hex.ECPP.compact_sound _ 333696611045198460777762039740660839493594664316884201125646065967078522178001276911285797766450176744510446920029517764013764935519429492130560428156634788227141189177569456428730232685055154081452100948215570640887194782675453184343915447309728191905865825917361624692561213569684657514528126172318343030419463929421845657608079398
    239612828891850030523312885377607342871774182709868474614226299259732071351477374193045768330796871983398609370633020622025382166115144479345933216483810141505914837046844365573088705450233545029330128056110587151185912794294310508047144731168694399946170461815026085544766124768907038195209342531305778909790216320340612590371514572
    52133979509138342759459793051319287383292737156875869137556945767708080958144693933272441597573067882000559060427004226006332339889830725778209148545442058811099448844994541646431381467097582520364074912367228323963603761802275936318684613318946324147109719825333679837557175378057074626794003685688108153214514682580973088542469941
    _ factor11Step28 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step26 : Nat.Prime 24681536139347058952966391507378238332304235751534023052057285623188995814373686445466342745997720872730970695993063251897514109690759082955944771508177335476432270916335417704641532578066691987028640555136192820324660467606276483135198989830426143304144449919791337617959740594084449579832475693097254849464950038639774179536056729840787 :=
  Hex.ECPP.compact_sound _ 3418390978018709774872436055423502080765441059318479633588759596134876791489815245285784632261341208498332083109538807315219987151486342018756971745458207555436689958203386104386680491510840043510002884729632624445034090129723062606754719415179250264590714575276204887810023767340421388611578341925157174710080847294674967280649615914885
    14649466771033245134716254432396084357544989368669236988010476206950928999899452551196310872813795945645391936260253716815501336868865793419765578106137935615565982027101431553821408250694855434271160315391488620048335827130338377214609513451196214871400049729092835438020546912123429949494749257487379960891749296614165357538586906083240
    6902894470599882313511961335662219371411459408970773882041724593182107714449680346391779230720898363533441464310510328003359813202444088323926642463988821111591051155554659164288513138234596324885632602939834635034300075221184559988982911562780431948672963069986632149733348635035419451175545780275559077263924904455297366400884379584526
    _ factor11Step27 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step25 : Nat.Prime 9502391413648617696892060730340621757937130764340598875042054964927763388533869281504541957209122536001423717957329351980542932230942246938038737030648274158426424302789252476072049785929729690532424996686323649457259079031495103165776791825286930365076251005985484571453050404763989867274321794614107273464159482867260196639709224872181877 :=
  Hex.ECPP.compact_sound _ 9502391413648617696892060730340621757937130764340598875042054964927763388533869281504541957209122536001423717957329351980542932230942246938038737030648274158426424302789252476072049785929729690532424996686323649457259079031495103165776791825286930365076251005985484571453050404763989867274321794614107273464159482867260196639706872012341365
    4168777768694320642822712920454764606339436942092929542337438446398713346864017504299000039707468876607654737704631100153536507308892258379422980707895002158478412249130672936544014443294156641262546109594727500340961986452451534003968364281234936885017773342578429556707745746067413181655951248610428165933712143954845459053236457459889389
    9075605024477037959194797983210925446769165009900143984094575729138100132144043649384812892631660202865677591248356129501211090739178502583055089162473118888294494759532387315479242287554323130419907453452734503624831582562266248555618898896333386300798186233672640582098395361613529556763655210250214375243325234049404870927529763491006176
    _ factor11Step26 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step24 : Nat.Prime 626287361604070123000498654657565388983779050296761492448904007717460494817036497675478133597359288813257385524731448378469805822441989428670984258976175562751793305835564530401202251688124591334247961446264572189837563140926988050983505169054361459133630748885144336650950753185642272435162130636481703359793519765125640304067131641121221938175284357 :=
  Hex.ECPP.compact_sound _ 240052163183683976635018230967626830645374010055758925252538948115497709587773307383481813632822672883923471529283994946896999257347980133110739410019880912463606940440574008795508051038837540959653130509231513690557082179346096553430593836015593867993097495366905177557336875227468287621177088894651352722806341339201398970176218988328244123857341269
    515422855944073721238878645248276645578915802899325714550576038019838079602455834592018270321133358371582442790346572113597857832887217227433831199900832191808668111118502532028527433618771360415611749137045851108853443506880480471852276872746961433326766605493566245686060390148170185348417796363934675027804411893758060471658302522791845503110362238
    392100226826945755281941735350356578794486775589468383426469582436212808247515790835318707134313646830847415664265540038970153587177369830119416872091168639244121113993962463764550145307328611764929300477156319196599000422259834142974707036772023635429187567165181080854239888447475406161669655540962404673196028499105615743476699999720568146505066102
    _ factor11Step25 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step23 : Nat.Prime 755864820099135854372927535194215781593705501975879283458454085858265861257777907053144743122415003557506285025828664896845324659438252995826584965863448769813634404313870818432306602281163633140587099749517870557471260264174619760489468436703830592342189905798640947824959995014605983865394383153781501588588731278436733768669266957399692558715651046345876453 :=
  Hex.ECPP.compact_sound _ 594725607814478506951998090936082581745133772577687175247207419250987907557009160881404990237961912216799751011412121885758544519602499142008761527082768962773970114349759447601443013392104292955518233389373129521433361537359562330163774977758077712240543408360064121854473984477368663229069207546589323214750038013135114783714451410799372831104628678849534467
    329230570420579761445328200483414751082204066997719456467985577900761707295941826751662899302130173809606546310624856828611843949055183653027792178537901262267014438018766250561261736301541353141348181258462430849380557458494321434010960800197034302296022676589796041524008235434688175551745776525736566880904887991871576559244049103845162473961594867970136473
    336132788495936907831035438719345074202438286884260411162823602385712016417057607477359362835903688101076716308066157785347648673681793430529172597566763756870294317442985752468803612543424636517291216766967673829551404730905475046776771495829145865669250872282139881032152679051612956120393256683705109096109650697688351864915713673290885362610408215659997360
    _ factor11Step24 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step22 : Nat.Prime 280228616215690973699117145628888026812950758344615974052303181760078763675456979269146709683605656962888197079126880430657375227479962353700292918220390014736320918868407497623849600415664088522277870891563114052131136437657846132985707944952426819418051135548654118147771064607903738653276478742050990919138240794127130108632448133786271894807902419486097761284495661745791 :=
  Hex.ECPP.compact_sound _ 0
    276010771926163865626817614508972511729198053268045259981460652993431255682083876958078587798273689496480097605135684815218064195744937252847920512589063549599311745748497527198245085829956016133974510943523868176192713835207103271818486643677723382879787957145003870963052660647261424785899804056221163311828418485397700226815216484657969006044366850904032912477481491820532
    102700237693693579694993335857431493551391438306354753128973069828540695147531721668804265069225774203314264432693951966670338028034962976185919326271594722166379226958248726527328851317095685148607848332830549392619622000592035516482749721554461359926554017862700638852325873604613195632852215467026562381928316085337435818639738281272447331187812994133332138958636331228394
    _ factor11Step23 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step21 : Nat.Prime 53803894313412666950230491960746501148086545602166267018042210897935122625687740019676168259252286136874533839192361042686216043676152771910456240298314882829373616422734239543779123279807951255906901743107875044673072367842493565820443287077493901789022006030290648577998647906742976156090191758950525178669974756154771303019091765568337035414518897937124519508540867557431601 :=
  Hex.ECPP.compact_sound _ 22820482304969919161784542855866736961605561238000069814378618761486839239234489025782354283018011615308059727005344206996304704373374545175492286681099774607187917754465251642930469930675877040403886794636797545153517941725744311754946641163807976396082749031149907934057576475161470039352648005837001891693774622525804302050426501673925963119796725581637957670209439856805393
    21481227838647873638898078092826572225416807056808371039001809412539508997136561648529222643650663981017718116873767235612384879919382024089728687946861899049117772780566938709098786382785183150018897624149594012795337286746521793968729771641403919180474507155243907113983137260032961074179278483876463606879431999728053556460752246183821648787205210821856312201023738833253257
    45786229712220757647624629892126472391865992611087322622296793757330505198736548746687644014158083421838107884533187428668481074467778419882078262040530370282160514377288444940701966124538997014033351548179058564984765866720608447849543989834725919193346201012329277850617442940655284164116995348335458975772441913899157188830718645611030363538972139011497162747960630925848846
    _ factor11Step22 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step20 : Nat.Prime 37638595510828244418160835499183075605360676586679271363534625877388970914835023319251893216774008238002646827753113347876316889539878622580645247689609026738761385722684535601552396796865804821771578013647254572802491275022103186773516378857365806652122666404307684533330367433022284051410144264230672983663020353996884033856504810796327939692931037980723711574807246231270076486373371 :=
  Hex.ECPP.compact_sound _ 7568544013781110588053172230531232659868259775723137721608615621612909985920089924903870474255004039857349436999646312580593907991813940657784613908966493950998736040805193594419661369511607046563977037377711225137860442469602600271853225923849164614693811417292309955542366759570873336888435670041409679101686521582038330557793724794823147820795983123812429137865995694732458536580478
    6939083775218564686656645951717250012898204357891543788970028087765013423417431567297103860643111710916488076036710453821113804022648755430259846157125212489240338278203725041048598025762672864884640096653183999606450741817315464811947426821085756637260299640086762584288034637558053604146460466765579911132550470850414864213704122866500236528419787299895740115312926654994854119455817
    27581305550282366679952929111677265001805930609831236693891307613188338550666957181401182025858729742747628453014341435182277789560329789946765775762979449574662736888748857380266751639807658099526245418888581989125154433824946574309809643020736590750350663049612872590523867988172658823509627449349296297235741513081369042685154928630487992538104424233711013704555687894084633249024256
    _ factor11Step21 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step19 : Nat.Prime 951163319043244938190254059279127600050294380786293949062916135521035188782966614412815186127117182255019461481696634457855120771490845640639038684489404648957542575505180296741031133750467901769052494494665752002304791674470870014824457389433835104587183839724141698709250448582829454704220903335151261091639492769648370503973813845826612130754261748469791290815475804614609064807162782740473455377 :=
  Hex.ECPP.compact_sound _ 951163319043244938190254059279127600050294380786293949062916135521035188782966614412815186127117182255019461481696634457855120771490845640639038684489404648957542575505180296741031133750467901769052494494665752002304791674470870014824457389433835104587183839724141698709250448582829454704220903335151261091639492769648370503973813845826612130754261748469791290815475804614609064807162782737082360593
    554461114663540536311150167677359665269154124877311039615601729872784621564315656595084259210802895866456932111074233611201088332362867588692108937899967537052360599854631892289043559192639092115978269845955102911500497184430881636801240598861134148353545279110493385884671158886027246899334104952273920500845110159764241696471013877052789400034678716846314256148001178813033245134539569936810350900
    121127785861273734073770164850230640709668671643102066238231921137759997888368059610131050853530527337399155321910160481145089942435207244174360233056751104769052158671914804228958751679758595754412012694122241165569911767506341701660320492496246170979597804766428547622781878368812080401579957780374615491164913184289776500094006807083115821837253211311586829388068189286180011796274874291769863190
    _ factor11Step20 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step18 : Nat.Prime 263428335578498449778843388673450139242168421989775090134326923456343367350637908019361739833850204009741863642126895591572562777038393768003933098855966425821452711164734774085128651533807954692617685050542586836333362305741161924470262759355200047456428704568739279168842225270291123700903315830535267973322374635319155253677830464125924834164021236428955193341469414868464374908395933583848467013619167587 :=
  Hex.ECPP.compact_sound _ 263428335578498449778843388673450139242168421989775090134326923456343367350637908019361739833850204009741863642126895591572562777038393768003933098855966425821452711164734774085128651533807954692617685050542586836333362305741161924470262759355200047456428704568739279168842225270291123700903315830535267973322374635319155253677830464125924834164021236428955193341469414868464374908395933583848467013468639587
    211729116843165562641934908166185994404133416579790553709642370433168753417327577460034520931761594307385645845694949398059929933807314942210858110022535946496752494315765777990612408403944290557137461108398632349700131234551642963183749867137102827061704833033820986150564464432069836083034916206992243438331677038082230759474065558057864354787597009840536260025223368982893169070738428439578570050417675303
    248060320919733217436720023793193296430810074928550943922186300311182183301306817400107997623922800452710495641428256687332192396950931974830493776055049594591022364202079941050642813279651886465980439239618511999975192993931695434831036901991393874399308766649387947862731066350753973228392113045748002626933129323118092580411819163795879753887016371260302731051719114947845126228895801595358186121988727878
    _ factor11Step19 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step17 : Nat.Prime 2543998825760501302594180670977838499649355078797617274476621502414164567557662300616049568606986393527363817237066447116521554902372346022325111001521857741059166445402569356463864457726549080422330683925736812147893193412337243888429674972564339521471671726668142352829830161371907815022281788444997234899017989689340023451924799997212905511979403819305771197255743804060981667448921261498543385885707646287144337 :=
  Hex.ECPP.compact_sound _ 2004590441005997258694712572343937841270243366023420884572424008137896520122047805615992374402297367173069364551469865428883844649966782981920156457553367157596536845013291761974543774733196564547900279049566248012731493372340267811398914927440701278348690177512430543917053632705026461220062146620513272085224757783320951526211169281269490992772178958420218662793921958675813927994745262040999813069986269957775761
    859179882121731318400168412313599648400893624063601355811488307925971027224825533261587812939390201852153710526964973616264984092479953317068118957783660996613942596286657002508767823149030589482762292769608203796357598212645194496999825669303830991001045769385882198032536973490100822334065725982359989958113534809284040827917804402068633625732513916508654927146401995844041427939408754317618695699589688112570331
    2524958526874238173093660332699863392890137702473662568354936100892903777812951070510682342889065102819818266428226876318457732130888129758084932923723891840333802021789884925441085466342469446035816442118981626090056825301088050935643485516654367487524070304109868098969057140416637198365466894786201062056747599090942510935026794149356357056546626853570848900100363802192580482246672513713502767051871973573999504
    _ factor11Step18 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step16 : Nat.Prime 124655942462264563827114852877914086482818398861083246449354453618294063810325452730186428861742333282840827044616255908709556190216244955093930439074571029311899155824725898466729358428600904940694203512361102431559304809344123866394692723814170654980312940548103619290380033331907473399112691826964774593203527470936429365944083653603314460770387577092416656252970218292331587475346243992980475243762498216012288581 :=
  Hex.ECPP.compact_sound _ 56973844720768096263643747505277152081213120761543546725258345812590961544130311043266897023492953080429394795438041989258275972062875319676592955821265267802971214655521401666195790641570856351766816534774298955401424835236990126762914772204504744319685131687512916402272507822434952220882495528826475991249503300180193906831130273311174373170994490494930722342113786465783952252233464778536866853466123170753227308
    75138629960726728610867043487292897212340325901626176944866486261672416931541409806268800324635206233949014096784506637715874854297819563707911815299719540316447429276534315572961470036004463755563145912617700760011665030271597831410512685447253143827050073060304925441949896890148741278430911759363318923367704378358082928819344292006017228897893221940650225592844529500307506497678922440120342268970963569686853935
    20788366119543640757989143238511512088627694294901264559011656420919974976976838307316469105618499057740416154451658754167263440623834846649112770642177478208155122396514129376844471284399738450844999815451917509643192487173724053857114913883861331608284978892578107947311935511297119468547967147893119464117952345238033869425164699043998863257614057070223238308055031127604244320201799617853782544517165735354356937
    _ factor11Step17 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step15 : Nat.Prime 1495871309547174765925378234534969037793820786332998957392253443419528765723905432762237146340907999394089924535395070904514674282594939461127165268894852351742789869896710781600752301143210859288330442148333174034117734198403830382194248234985782505295794412791513383945352880639631112877502830669763070883412574012522844320700875300237891909571503755958404464590784176851854431327394755342994113663213429881772234283 :=
  Hex.ECPP.compact_sound _ 867094758841456347868042480890026394364623895052622279169842058717722323335082850983651129912045082570337730626742394343138754754779905690660105649271205840174247315473439939185013444935566031810740109062846055344480140322532964546125841726288053187425004518585724980787445709074405611827493029751279927613300624260269239489955041894024143277814311654700405225137764845910012728472615277084778305208486879055375559016
    943860202938348869425860176144807276757652000458525330974724860155447990343040893267897393549734489669291277342862452280105102835935554701673948488335791835233357884349208578914361106074777429073514280183577628321831633543114702233747547924410194362870061396968584276881710667443375949997816043915362847769731925622984060568249018018606349873083006022171630441911629400856106948219358831845720685646768864277920029080
    417508218674076963535809861392953141862453314032325722372037078151780690236818466062571512569796092128375640208783627256184749191292819075182956547850511619569020949574924792227110600185661093884843694960527297228778087482764810208282625460344392833659381399312586822665827022108375733010383703060484899214537929059159157681155376353764878580886876189959250094389794839072646491220544170060810214197233328607517575391
    _ factor11Step16 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step14 : Nat.Prime 471604843632247335628059921380074223514295673127990914296013135360318253498541389692383267364044405876974124598198539399137245875747989158849022521489748995786301105072205904826050778733721230818691226826547148149661043368942123284167303481872998356272441520255971733881954679323442936919441169097477330138629037186891521843201939094503908784820382859084040575968971856968062773714069448224265831313610998566172452592010803 :=
  Hex.ECPP.compact_sound _ 426223476117083698650931865722454376053289736895816578169252083030899774128313284681161834543186156661668946454015433156039440339691447660354882971907017466174290673805391462132195690721451042786848575177797360474527185543410333439493938181122114543696902572675894042058187972213269007636008035547696501505656332792130808953506278999185645957873341383666370919901921232805727106463650208275546056884247765626955503972872696
    425592217980056724785709641450363438599859123030922514959132464720896481023401877023374567226985599257048587651274156416242354678324634598209067735548895718805453050907147409362084848602006390315381336726415157395296304619697596883495305913393406216468163668206453123476023213676874606766454779592630586826717105838252701481734821107244369070005930689030567114111159613983839644631189073118607181139553687116401285030058730
    139034676029793272544300103368824446171897647468609322342082176751150475534850776468144693085985982348774176582099796887169524978572832743293107330023932139039882446893114446723465691904034174601436773184440956312879366638254977598187190785284952594399503237330894924129741717877006708645624478588272760222959458108381811151664418170098629945436124606601287881696259592654129163172040860768744902817004487126404969166880457
    _ factor11Step15 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step13 : Nat.Prime 74461694891958499041529744151478897091637049516022236122079399790211408729021995499568460085091446976492720933473187162310791940106046393014531230955309248311436026701764956251661920192927368672339158446629477966463194696621343237722430404570895689350179256364501588696853867962388017790245682249841401266323091084632919262415457553260337230797203965907594206931859278218468425836822254964845036621817948914138236100501526914137233 :=
  Hex.ECPP.compact_sound _ 74461694891958499041529744151478897091637049516022236122079399790211408729021995499568460085091446976492720933473187162310791940106046393014531230955309248311436026701764956251661920192927368672339158446629477966463194696621343237722430404570895689350179256364501588696853867962388017790245682249841401266323091084632919262415457553260337230797203965907594206931859278218468425836822254964845036621817948914073234388519469818969233
    31653155070971860504143733519331131279859169455208611692359851544504063521616908827587639227975727350338104291586328496033272004371838208493279807145621631014028918507326876352147393705904398613694392518038405340478964099074665586716799231125005956938273214565217116781261330301122802091194079481257964192344466233518294020469799598761354874981464102897318497815301718452052123366894582260664573975566298280804143574597334279817290
    2733582349316324545543864249004218668924044394948516322185866699707957488760764778964180773715816072977944396143356758892517167691128454046821359448074948630086483498346296679502168567259534059694322696540717508020742372543977702568706584459201041349697994571758125450185267982635110326208005545393936207919026939981856583035879748100665817547409704957225559465475215448279088782509230396405965856500538944217225621187110800639741
    _ factor11Step14 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step12 : Nat.Prime 4169854913949675946325665672482818237131674772897245222836446388251838888825231747975833764765121030683592372274498481089404348645938598008813748933497317905440417495298837550093067530803932645650992873011250766121942743585685538977976878771838760522529877510698308999229676376040500604386568183252384393833571859943271253823371926966211622336479305138837225681396852700651306665706216698188683073984439181058723514673181928248792093 :=
  Hex.ECPP.compact_sound _ 1207287099089075261387780579768280018556689723490601733699953309098655404899363511338088657850407453820653845274333309863221659944519503307305012104882565873636286218047254514897452454889604143611782345993739745753990107417730062460345074325905472050543743617730805755957201291973841221205013972703059511893295825065624342644368789656650146032716390578057339202285842536356048012902895407362418152211790213476627949486421463259864401
    3401808522457910649916096603973408761206219139270318238826017220589986917011842201437722999480039393883988163648279192229972178925375176304528915072633325659334520587913675592509395433304343278328115208356078895610071696516015030745930791627316257859495385542744477238700365196329416264459696719615606928030013018942340317971356728000697389950240970343670161699851280653939373166296842203920097509779442192976123240561724622752538447
    1584723624379011669073691068226376398780582270544759562754862501971753466938835379561516531950122405391611360866031165070034266751511961017571161769704784731980663554126170050999816394305714073032659253625495417096104104016783190513003344599970273113760906472280429269377668447305622993407202921730564259241351844370761901492035111529125055642059262708574852433202867957688097897970436812116079721086881903056414122890737734267089331
    _ factor11Step13 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step11 : Nat.Prime 55378982720982121522815104743692111592561995857602373278500545301370705951058938201849097888209885832495803166461888696429785091031028311768496652992077936999566847801079551521841293873424993506644463303196975775427443039943381789360262474688718385516870017471178948606713782830450797241582190368135466133069528731501529609257555092965033235615187441261292138687648630245313068464072893638297412136926781367666989412298481417141453623102285129 :=
  Hex.ECPP.compact_sound _ 55378982720982121522815104743692111592561995857602373278500545301370705951058938201849097888209885832495803166461888696429785091031028311768496652992077936999566847801079551521841293873424993506644463303196975775427443039943381789360262474688718385516870017471178948606713782830450797241582190368135466133069528731501529609257555092965033235615187441261292138687648630245313068464072893638297412136926781367666989412298416415429471566007117129
    19087091280227545316153158958247028326668085989939250694722361255037228675526457555778601396128307796873883845092373253200426231969513745530260962400327645412709008795064008162850003156859113754517596692765492731175966444690495053820295365089058075236604276405449878486843074371647854141594276192565855722585450267137373269749996355296772740494206827065074053417305022300346456359521289207180637762602033828129539732545181161855178672554028719
    34582534915716495343359708358802014639722034430281722499285179579192396957969237647747452441315411101520655517124577051935829163208224504853983039837692430616276490100235706494270645343499253108474692898682658837510933959136426654544422615945047678607650344630337233551905911297896397505494359584527718753245145050278845358821697957884926133772817570459739680291944237948319914380877770661935319130918548370608229830981585808947556084511188602
    _ factor11Step12 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step10 : Nat.Prime 2015323083333380887106540593689587225897557408826418116941458013309874315590419614843244066284216468164534901950192389317380086802376571021901739397519612769087589495875510885358327094177075353208437731403668652410701543303185578795185055584127850470331310756095003612712065435742932230075765858526342101725303605671810581304524842144314350164560895151395349927969987395184976956848014144525565879670307963355746917414832466665431592903910423764807799424307620641 :=
  Hex.ECPP.compact_sound _ 243992679324835609046414303876010483571594122396200085766928410275494463703168504406863809561135480218106300005691694574835926195749403360415665796486287542657765558427091567485077971811041837561907368260042676579558125038106920801907492254960162341931230754382294460775337180868507435681089503653922370102845057735124105600639902317027706764315275724914116609653005482508183815597110659326599468109447965533097855068021278180494966899640493851602392218760148712
    1022306635112907113233144589046350722395197016183959590187336711793261127089161613711149359462744594306722737182869081864042977413031211312973394964015170854766054767692053136271195194098559941851667426323706565458172442507190306575896947637938709903226492727928795630084779719907220167012645450444023372720599384600111306378562513718029257658983380711507526981653314226580556045696205977190216845071615225849371111416603148579205700321935944953700684286434448381
    539305695557016732635139839738304487838048694205407645275607929885806621358603069826793384459207122785316647948572979441602413443816078753418906194468703381665215503970388357457789381281666072948704242558028518257924453025242855820820540231924636632848678802651900899774847483346141435642597832305271872704817276161450571823376277683555756735333530324234689985133132247044073121625515041928314811644636753685053038372841155032011960567683939670336714081512042504
    _ factor11Step11 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step9 : Nat.Prime 296957945003389340383907789167946800077843023683098697893720983685362566036718216225615066269718213089568817041896534374381085755054007044646346263901048432388018152071194347480028453093384197086578840893590757694137578476592300375635951032965098443829013058640006757876403783865195960726489931428347588463110024133431824125527508294169797873722559755912360305851196190985134502474282437184761364327845515734869390256914720839878470543396848419508218464614253531772667427 :=
  Hex.ECPP.compact_sound _ 296957945003389340383907789167946800077843023683098697893720983685362566036718216225615066269718213089568817041896534374381085755054007044646346263901048432388018152071194347480028453093384197086578840893590757694137578476592300375635951032965098443829013058640006757876403783865195960726489931428347588463110024133431824125527508294169797873722559755912360305851196190985134502474282437184761364327845515734869390256914720839878470543396848419508153462902271474677499427
    76337176961736423394819247456097887844040609969448885874315830683306662282939198094137086611652983067013047208223303204460558654382198817779584833541107003686850174105192076859336849572928380329315686376418687150599377479458409911237272671176967716087253723086780800783360573441780101606189007380866687714145293921345064507420312652825337031912047349722190068178145693252542522600076681531891163059915260999421698166367493619935131109886523694057840854455765255145741413
    254057752827643008843824237097142156402151846090474249887612480479309708216222019791014144625016123572168424608326546571234537961577132182415128718515891054528878814120170098882564884329643299504444689401115797718486569974228749750086875816007370544949173176204051916060050178633350831731890997579534800087756152962855297580253712117701358778324816134032195737297547154473710798190570463216296498052227419144092668945755728873423333939685336515802615333900622101331970786
    _ factor11Step10 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step8 : Nat.Prime 2286576176526097920956089976593190360599391282359859973781651574377291758482730264937236010276830240789679891222603314682734360313915854243776866232038072929387739770948196475596219088819058317566657074880648834244859354269760712892396825906166737042525186825382985611276131777396068891700837816329545874568303675644764372541270007891429010015866751743967701328239670801683523801178235062057872244152342692223460257034641268619840655405580378337899351347950074921746857510111 :=
  Hex.ECPP.compact_sound _ 1042070423920894790792048971785371055419338810707470924163756857253287096551395470221793766550417622871840656178121151738210579563479770795359655404384505857819692050605458879270090405284911932727212523053694412053378851976296700699330113688128341705357027443157027209591251639070559260358821869218858969114605153030470678485974208878224095178075855785438764899904737218036403480944772079109062896886251329112173705020811483382438812824104746065154495652538705932698574441056
    132044045130581733125339568015256326274778518037215148544049756660441109892438359672229902055651762780835429628739043572400276189870799144971563263380706130810609364388793777045224507236290062970750921160384189831921866084119300119764686848495676471269655401555466312967297091127774935510790427400049726630795112000861837771397922106354891939095434594321740724898004653561224277349623004759667185450698458280912945026933089580672306951760877977724407628470939859893950998702
    526014020203979563180599810417019572753270515974267969503777877245306194024116677834782867709832167088559543862787741611948944453657221839682953288611740584700045558145273124279507070541624081476281589570258178347486299639828524772378730347048468668771594379481753884029517047354975081565004186964932784088161708112770136661606821789429057747534391042539217272547126756882538048258909371593636572385851720030294992671786720620386175788411279989254623169919529146984076708740
    _ factor11Step9 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step7 : Nat.Prime 7487797645728357448733824415034026695164571684948868306450426241992177653022920845596504187514000169403465671816717503920598773430947962351721471073104686581396151235628764151521984136787113590990633187602161322680444989389294167372735828822689584313756306880935798437965735193701971516209691074810018879851456640514487773194402480685062049731512072121008707369182756387300698466911581083607834860792783738291847034623189273544600757807835009025386625810072548067104153242762149654867 :=
  Hex.ECPP.compact_sound _ 7303250899504983976782036995349680249648727124760911829466803911563090303492160128837446920136573109510553419178871948320775320800339183312386332666774732750375034896583739745570388586937483100776204502245037178920862740838202220325330989345028650000188580227815389702548210066869816482913476734133394717197602765214362462276682699974128032191204992971792321314441728903492375870667029715004451026790389867901439421398695426203066790877834270763272939349038927733783560651500560884064
    5290415168376243188624187819847998693482473176438733367213694104551063524648162433448241772301600112861165560968200408406462548558001452911208261650598392469020773901095953136712169950153101495728215462333692021801689938506524554992169957785131735919336389992488407060584846146196312130399805060396872339615205234582081676930624225601062404274417306827941772548880458067330204481013407137618302629801078325817650688020506845038975969642431063049927186804732218938903493519477548455613
    5903718650624240744851898755430880982641786971750306903665038515762737433878872308585375642047931931775787409057882870398923006673131977066283995354888267525105693974748585637445979221477606083566077537857376115218010210129134126636541576060484065100618369170014150190883421065154251405030405084261460009306098949204990287040054091641053635210646661830794813564276702028460395523925434313855224022833535497111269126227473119715552996960324895806397168753624147989870876510597029524134
    _ factor11Step8 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step6 : Nat.Prime 26769404558110659629743242569014419157764572581722791211335519861216382952872605211193640963566083103282818713796193655077538950871494989017305832892306002213474985049518553009505576595946255975844216872780718375700910004865120589150577251125897255632917301189192155596933068592738906826334008733898708723659767484892322165200254953484672380967750444211932867524341971439115886794781781798692249400311290982355828614290578690999346329169735094844143768530699099128160281830323753556970382736354519659 :=
  Hex.ECPP.compact_sound _ 26769404558110659629743242569014419157764572581722791211335519861216382952872605211193640963566083103282818713796193655077538950871494989017305832892306002213474985049518553009505576595946255975844216872780718375700910004865120589150577251125897255632917301189192155596933068592738906826334008733898708723659767484892322165200254953484672380967750444211932867524341971439115886794781781798692249400311290982355828614290578690999346329169735094844143768530699099127953504151215425528270188717141207659
    20215460106489640219871080121289158069224676459344446779685607709693811275895989724371112986653429211440747589063150226429181715037961037430099732633147292153953101111004209789374163964278488632675371326597084779279202256255772215715097993837546960605928011256171548472410452983337160897678831502110189838812863880925367084631691023985076141706168491906868545901398265578931169633513622902192780645922571379066131578916851825773841391614725237385937923488892387804772064561962961339960325785727895506
    16456965409188073954604863646948467685602395351792811071322213163038214827776490000762340172257418620445800737748190041841595471956297625149023862176031637642946341774375507627899724275638225892620840739141872378924505078765764565994770897411536402254420624567606982531798567893567790987588262853182966229045301523996450540262435191654177335079403378483909485342956565581823662148849000725423467655456036259437514415006677149091329920658908704810673127791919398106856252298371369699396261834602737056
    _ factor11Step7 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step5 : Nat.Prime 42847959732973819727501183389084266876244135568945349588389167800456155670998272426968036227618115105972405564323817856152141663892744005167013409199193595213788110728297983017949722859984459147019492996603366141689616349174296140446282596916066193639279712319513563005132367439975980848956063675978694296779204435699891692765154091949367982710882498899486812019590393334171382974280499784389596288772164266645502350679067624485476839306800068408667787142356666280819004504999854704609499935563496591101126206787 :=
  Hex.ECPP.compact_sound _ 9897721691702195328596443911048308202549054858461703839466163617862634509077609131888334055225911673412408659486549456117897726529716751706027572777351770297778923742534696917937584215650971723033229015495549939153365510427005413665513383300006753210721623481192365908524933588829933258410020780597762991938677336530089206780349898920390237772093089813627992940218112889036834796829194141429098246076930590698270135798592688751438615938305312307206875219778098419440435462091077736234451413874422203917026223444
    8529814556398969944588136216386994454330680397243070754360380790579065725415318488704040007818503747404831744174905343858028019286235474616314419749755122883692950134802644783365507487225049510581872812649756170374658901886437263733983110802619278855635249253405398970670781999364260979265788381762559271236397164852229712987536738376804916387007651536342624694115517451777813571937087617321697012223319247302855596532801518861453184105222440640684819714247252230887199669942823542706278545867610289223904123727
    41697429822503639719096513154704883420265874778386134903588443394566653869787519061642404363198606116217612647779269021887967440126446374331300922483072189907864533633709529101454876174454629471021563304491155525932847020844740453258070814480950832018746712781710610412130365156489783902278618952640743113424608083390791521946628095433109215417790003075745921324995249831768712956003261882346975623697933483071302386701191967812144957459826913526257471839098334251927528795054665943689027469677457567374868225213
    _ factor11Step6 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step4 : Nat.Prime 34634035275853259282082575502881246105563071955876321736221011051983168068685966384778259419940042502618929239685365201848352021171693403190693867323402919024810827722361793746775435575158690302035153690708580060419518124005795379003955923858279903973531678265749759066111031267424882448767751698670875739340463882997496061594843319453005773155530456148321010901655781805261675356393560595571838197456105884698546012796908528539707739458611844689402572738150755091543184043482359761364954378326019322634359397193046803869323597 :=
  Hex.ECPP.compact_sound _ 19679056801855160206984837241312165751562503566360331878791402596043054828634730938833234905716775073568458339922186996242344391385002986190597086681925451273253280863219605678055704170128698493707653109911526982096674664052598578090609555856422821888040180188385648461518316894842829075112351793290398814722931512156509891695259537475137112322951399792261110947425966082803007068343683662059588867178372980109825231566353667156559127666901406167231571948919947192583133500279959252725924750568367519436778158148412723507229672
    22270868511345813006630044354661065043791990357828091931971799021041033093940268775391645850986829922633334922230862884809309095120477864570346668521321726242766275758009299219031751524127479964536219987355224580981103354651483815712902154035078135120168899852696851181240214701825073008418766141303033700561449800960655035760625513739602657697124778384804364419883460467993168967863249429371489681661090121416699845796901033590476961215589292455228847144216603719089568101506043745985113106121696760611021125694540259570689632
    12785041579970567839129051490260572397406868073875104761023176057018659692757037601165966180672947778464163101323253380802952575976699117462274465548478104477641242007215073346011432412066903286736085232265236452593753998955077258007505886321370523881116122026579354189478756628131515105376666054476074909000632007102326983434537972340889006502904196746557136537656745480512758239704419627991899620195438109208291879194345410795404142309195770403493296898690443168533336152597448867008757574117673886638501131175678048275574327
    _ factor11Step5 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step3 : Nat.Prime 1548765343610170462228317124659051609448507140732028649421478951758760141426188143769976361193029539672793319643117996062097835256388124350975899410069808907398194991061818250557003876456915515465452835303565334479120978181581141851024965066389342478366853165194649975843668489124655583643239749522446732883828252230593008376138872773563642818595520166866489395973535616042685022732833041976186968665793119216722219102207206635021610709423356331363229903822887100696523320314444424454891555357929067704026599851523329563386941988680349 :=
  Hex.ECPP.compact_sound _ 1548765343610170462228317124659051609448507140732028649421478951758760141426188143769976361193029539672793319643117996062097835256388124350975899410069808907398194991061818250557003876456915515465452835303565334479120978181581141851024965066389342478366853165194649975843668489124655583643239749522446732883828252230593008376138872773563642818595520166866489395973535616042685022732833041976186968665793119216722219102207206635021610709423356331363229903822887100696523320314444424454891555357929067704026599851523329563386941937012474
    1413231021173668713356538881998579540747206233789431039946275462843926867267235148970571845138387079699781253818143145957570663761680535094202173985963059870182686712903818412774585315814299799422233146834689751325825953627152531248357895661992828651282381754408574493479345211966742562341858391147164968284724524559916256924405551428110011976459726404337910661713765053739674400091959344934804669744635421601653220295644033486042331921474111374187780832968431919415071252301060506780612729550949587316926891714038521562352872328658051
    1309292795452705470625673543988892882626364542097752218314854128605014317036162221489253089368233246013329476003067542943493759766265897086665047879426933046486622929783105769412139584259321524626358333446252130460424012625127591943579527475876387262286162132464394984647297060468844134952493787423872850501786146698717652372962122409131560475636229295519805426045622741003288545810949551176930602855548639066034179136838884329484711391485096540031066469670537435101274283882507065684113149646653480060405928761190890495858862284909252
    _ factor11Step4 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step2 : Nat.Prime 3518794860682307290182736507225365256667008223743169091485600178395903041320299462645386292630563114136586422229164087053086281702513818525417243459678605837608699019692451065265512807310112051137508841809700439936562862428552354285528720630836586110849490391322244745203183704367427773970565887551468036650044294444767891594678394943719746359475474209057038984047744384747436238864858589173587508061125174827244565401808808859687987628014441456613896107474123360415494807478477437370184632121050045678002604607369617482237006118137063387 :=
  Hex.ECPP.compact_sound _ 3518794860682307290182736507225365256667008223743169091485600178395903041320299462645386292630563114136586422229164087053086281702513818525417243459678605837608699019692451065265512807310112051137508841809700439936562862428552354285528720630836586110849490391322244745203183704367427773970565887551468036650044294444767891594678394943719746359475474209057038984047744384747436238864858589173587508061125174827244565401808808859687987628014441456613896107474123360415494807478477437370184632121050045678002604607369617482237006118085395512
    1072964172925667484174195311309878643306614448239038846850318566535960884346759190343900193286315314599048177063202331706200396439777380631366287447560947699850846033604416165161468950296688983639405998862360613984037466451487030645833358041606876561933283787179043401283656480948535283269679976044308574229518393036030667041083914631481324742491802941855467659603194578191316034021020162126040356762047847770106419333423703678303319657408045538055050836562773919323515328360328640489894804536114363980664143538360817583674493280494615483
    3485247053591266664330253110416101843686335771161055232582470952972475459131871921124189113061163158639078853006506238870676818263375012140934573799643878663020406563227361499480768821862534270915623120444282144613592955319089122717364610135384556001817552041183604652536765029447423707414071538406224842269176583005093713953960674554646993181884959105793169605085946237494088110755369017371215181909898233355587875611151457662412167566436341097814589354691895347390316512590425313083344051387777925001684226740287865005830655506929215911
    _ factor11Step3 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11Step1 : Nat.Prime 23497937747766524408369853475374177363438523805803382795663573508577804165271879617591334841959781668650211449040361015155228445877184377067653997141540009562524558544119003066959551012730296826322676861681370400910362188456493103796774724747118055184393457349750582063401708319668115461812886548556846458450620711711642485317921735059144851006156335188613414774042327754915744635316319129385201649369348872975715702642809428651334522739557608623158343162338848596120130811274213428130429948069649019541742781008184820215347632634859306188475073055153663 :=
  Hex.ECPP.compact_sound _ 14896275325718581236794931490330650411169468396414884282238790180558125309356357625803076821165307602296908615359152147909926754104396049420771138901943829029820653728705548220746979933104852298729996625644848206757756361947413349548223346474253638599198955676985627260115705306191726660716256014724762917491798529180957732156768884429735899245022421486483817046554442036343868774786553490318833256484606604846557412588860105138555672963269013567432450680931195425613338917123712019891863315988323586969137268588605757750134533977078766093363751656784128
    5821664661600500242831446587881722133197074472286882104738058355086646916770037043899052608285861747680335606976714457087031307754805340377384071743223522026823281433864066299114671970969943077010431433667040587978097988945296944074368153384299648572712311505015538935283309164334694201142271322242715286906872773393992374950437012610479133881264762114555000924715875177845130888267566631712951327046982773280025462329686914516671999833338544361480146416718480727432350563984185757886327165304248247925050058337033992787580174226086198115853903583428158
    1233480834518864214269215280496655881661857822363150072631476572848397466476489016277883833843444734315493668432715729796621179158320705448937207850460316181021690965356990128200564615406388316639232459987606990646710583550879074823900816625682970827616452416017167625938407639468443948393112893912012555620267816531737792300415593578701970003404708248256791478059732412002550362055953342443721901292473871659298170595363896030798049842701132243872042484987952998042975757257605376807837958029415484421868429062152970839890652334607730700809025373880291
    _ factor11Step2 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem factor11 : Nat.Prime 173462447179147555430258970864309778377421844723664084649347019061363579192879108857591038330408837177983810868451546421940712978306134189864280826014542758708589243873685563973118948869399158545506611147420216132557017260564139394366945793220968665108959685482705388072645828554151936401912464931182546092879815733057795573358504982279280090942872567591518912118622751714319229788100979251036035496917279912663527358783236647193154777091427745377038294584918917590325110939381322486044298573971650711059244462177542540706913047034664643603491382441723306598834177 :=
  Hex.ECPP.compact_sound _ 173462447179147555430258970864309778377421844723664084649347019061363579192879108857591038330408837177983810868451546421940712978306134189864280826014542758708589243873685563973118948869399158545506611147420216132557017260564139394366945793220968665108959685482705388072645828554151936401912464931182546092879815733057795573358504982279280090942872567591518912118622751714319229788100979251036035496917279912663527358783236647193154777091427745377038294584918917590325110939381322486044298573971650711059244462177542540706913047034664643603491382441723306547166302
    94444485321312868984984852592509057156235156406803051152252208801660390336643798592859292407194117257846296414651241089654111272422561391799202577238405454510795239504790224118724953096566301233493740152485775862566432023267296945722012414558455359975666562191443497177557474638148462361433888875027550758045864209734015082279028117075029893550054304833491431303250657212859067911176358191133708768770374014191424433003801780766052534979786183649972107681625810515889392521444655981725266520833353952752876747982471258330166137570651615471158607635738509638223004
    12306695779460966624460940307326429656080508981980985106792067202926427558341418675404909863910701882528969097079939121834425854338720595258820461643467526701327798224564429079227009776144807068190297786810365053754246650697469193267169425494882575749588165370428067768327014753486914300395731244360231253381586609954812678196010142123962960445650735264110574824324256820691636484998730285619530185934341091487955841422396702590186433062056417430872187771461949071294803839372239116400022855866354272910269508178661682697553325640620390461018209546381492325805563
    _ factor11Step1 (by decide +kernel)

private theorem factor_record {n q : ℕ} (hq : q.Prime) (hd : q ∣ Nat.fermatNumber n)
    (larger : Nat.fermatNumber (n-1) < q) :
    ∃ q ∈ (a (n+1)).primeFactors, ∀ p ∈ (a n).primeFactors, p < q := by
  have product (m : ℕ) : a m = ∏ j ∈ range m, Nat.fermatNumber j := by
    rw [Nat.prod_fermatNumber, Nat.fermatNumber, a]
    omega
  refine ⟨q, Nat.mem_primeFactors.mpr ⟨hq, ?_, ?_⟩, ?_⟩
  · rw [product, prod_range_succ]
    exact dvd_mul_of_dvd_right hd _
  · rw [product, Nat.prod_fermatNumber]
    have := Nat.three_le_fermatNumber (n + 1)
    omega
  · intro p hp
    obtain ⟨pp, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    rw [product] at hdiv
    obtain ⟨j, hj, hdj⟩ := (pp.prime.dvd_finsetProd_iff Nat.fermatNumber).mp hdiv
    have hjn : j < n := mem_range.mp hj
    have positive := Nat.three_le_fermatNumber j
    exact (Nat.le_of_dvd (by omega) hdj).trans_lt ((Nat.fermatNumber_mono (by omega : j ≤ n-1)).trans_lt larger)


end FermatFactorRecords

open FermatFactorRecords

theorem OMA.solution : OMA.R_oeis_a051179_R2.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact factor_record factor8 (by decide +kernel) (by decide +kernel)
  · exact factor_record factor9 (by decide +kernel) (by decide +kernel)
  · exact factor_record factor10 (by decide +kernel) (by decide +kernel)
  · exact factor_record factor11 (by decide +kernel) (by decide +kernel)
