"""Write the standalone official-verifier input to stdout, from the two Lean sources."""
import hashlib
from pathlib import Path


root = Path(__file__).resolve().parent
matrix_file = root / 'MatrixCount.lean'
expected = '2a6ba1a8d4218b31d50ac3f6fb47a1f91f87e56bfa45d51a6b43f2da302f72c4'
if hashlib.sha256(matrix_file.read_bytes()).hexdigest() != expected:
    raise SystemExit('MatrixCount.lean must match the source supplied in issue 200662.')


def body(text):
    # The project allows its registered import and performs its own audit.
    lines = [line for line in text.splitlines() if not line.startswith(('import ', '#print axioms '))]
    return '\n'.join(lines).strip() + '\n'


matrix = body(matrix_file.read_text())
# The checker allows explicit fieldwise extensionality lemmas. The registered
# module imports all of Mathlib, where the tokens ≤m and <m also denote matroid minors.
matrix = matrix.replace('@[ext] structure', 'structure').replace('≤m.', '≤ m.').replace('<m.', '< m.')
matrix = matrix.replace('def GapSpace (n', '''theorem MatrixData.ext {r s : MatrixData} (a : r.a=s.a) (b : r.b=s.b) (l : r.rs=s.rs) : r=s := by
  cases r; cases s; congr

theorem GapData.ext {r s : GapData} (x : r.x=s.x) (y : r.y=s.y) (p : r.p=s.p) (q : r.q=s.q)
    (l : r.gs=s.gs) : r=s := by
  cases r; cases s; congr

def GapSpace (n''')
bridge = '''
/-- The registered numerical sequence equals the cardinality of the original game classes. -/
theorem A163250.Classification.registered_count (n : ℕ) :
    OMA.S_oeis_a163250.a n = Nat.card (A163250.Classification.VotingGameClass n) :=
  (A163250.Classification.count_voting_games_nat n).symm

theorem OMA.solution : type_of% @OMA.S_oeis_a163250.main := by
  intro n hn
  simp only [A163250.Classification.registered_count]
  exact A163250.Classification.voting_game_recurrence n hn
'''
print('import OMAStatements.S_oeis_a163250\n\n' + matrix + '\n' +
      body((root / 'VotingGames.lean').read_text()) + '\n' + bridge, end='')
