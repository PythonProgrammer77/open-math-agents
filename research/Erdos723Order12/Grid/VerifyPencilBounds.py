"""Verify the six-block bound in rational arithmetic without an optimization library."""
from fractions import Fraction
from pathlib import Path
import json
from PencilLP import model
from PencilFourier import character_table
here=Path(__file__).resolve().parent
table=character_table()
assert table==json.loads((here/'pencil-fourier.json').read_text())['character_table']
words,rows=model(here,6);constraints=dict(rows)
dual={int(k):Fraction(v) for k,v in json.loads((here/'pencil-six-dual.json').read_text()).items()}
assert min(dual.values())>=0
score=[sum(v*constraints[j][i] for j,v in dual.items()) for i in range(len(words))]
assert all(v<=-1 for v in score[1:])
assert score[0]+1==Fraction(59535,157)<3**6
print(len(words),'shapes and',len(dual),'exact character inequalities; orbit size at most',score[0]+1)
