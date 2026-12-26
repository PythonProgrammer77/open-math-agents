import Mathlib

/-! The twelve-state transfer from the strip decomposition. -/
namespace Strip
abbrev V := Fin 12 → ℤ

def step (x : V) : V :=
  ![x 0 + 3*x 1 + 2*x 2 + 2*x 3 + x 4 + x 5 + x 6 + x 7,
    x 1,
    x 1 + x 2 + x 3,
    x 1 + x 2 + x 3 + x 5,
    x 0 + 3*x 1 + x 3 + x 4 + x 5 + x 7 + x 8 + x 9,
    x 1 + x 3 + x 5,
    x 1 + x 2 + x 3 + x 6 + x 7,
    x 0 + 3*x 1 + x 4 + x 7 + x 8 + 2*x 9 + 2*x 10 + x 11,
    x 1 + x 8 + x 9,
    x 1 + x 8 + x 9 + x 10,
    x 1 + x 9 + x 10,
    x 0 + x 1 + x 9 + x 10 + x 11]

structure Reduced where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  f : ℤ
  g : ℤ

def embed (r : Reduced) : V :=
  ![r.a,r.g,r.c,r.d,r.b,r.c,r.f,r.a,r.c,r.d,r.c,r.f]

def T (r : Reduced) : Reduced :=
  ⟨2*r.a+r.b+3*r.c+2*r.d+r.f+3*r.g, 2*r.a+r.b+2*r.c+2*r.d+3*r.g,
    r.c+r.d+r.g, 2*r.c+r.d+r.g, r.a+r.c+r.d+r.f+r.g, r.g⟩

theorem collapse (r : Reduced) : step (embed r) = embed (T r) := by
  funext i
  fin_cases i
  · change r.a + 3*r.g + 2*r.c + 2*r.d + r.b + r.c + r.f + r.a = (T r).a
    unfold T
    ring
  · change r.g = (T r).g
    unfold T
    ring
  · change r.g + r.c + r.d = (T r).c
    unfold T
    ring
  · change r.g + r.c + r.d + r.c = (T r).d
    unfold T
    ring
  · change r.a + 3*r.g + r.d + r.b + r.c + r.a + r.c + r.d = (T r).b
    unfold T
    ring
  · change r.g + r.d + r.c = (T r).c
    unfold T
    ring
  · change r.g + r.c + r.d + r.f + r.a = (T r).f
    unfold T
    ring
  · change r.a + 3*r.g + r.b + r.a + r.c + 2*r.d + 2*r.c + r.f = (T r).a
    unfold T
    ring
  · change r.g + r.c + r.d = (T r).c
    unfold T
    ring
  · change r.g + r.c + r.d + r.c = (T r).d
    unfold T
    ring
  · change r.g + r.d + r.c = (T r).c
    unfold T
    ring
  · change r.a + r.g + r.d + r.c + r.f = (T r).f
    unfold T
    ring

def ways : ℕ → V
  | 0 => ![0,1,0,0,0,0,0,0,0,0,0,0]
  | n+1 => step (ways n)

def reduced : ℕ → Reduced
  | 0 => ⟨0,0,0,0,0,1⟩
  | n+1 => T (reduced n)

theorem compressed (n : ℕ) : ways n = embed (reduced n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ways,ih,collapse,reduced]

def walks (n : ℕ) := ways (n+1) 0

theorem formula (n : ℕ) : walks n = (reduced (n+1)).a := by
  rw [walks,compressed]
  rfl

set_option maxHeartbeats 1000000 in
theorem recurrence (n : ℕ) : walks (n+5) =
    6*walks (n+4) - 9*walks (n+3) - walks (n+2) + 4*walks (n+1) + walks n := by
  simp only [formula]
  simp only [reduced,T]
  ring

theorem initial : [walks 0, walks 1, walks 2, walks 3, walks 4] = [3,18,79,309,1137] := by
  simp only [formula]
  decide +kernel
end Strip
