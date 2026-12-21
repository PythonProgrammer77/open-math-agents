import os,pathlib,re
o=pathlib.Path(os.environ['OLD'])/'compute';n=pathlib.Path(os.environ['OUT'])/'audit'
def first(p):
 return [s.rsplit(' ',1)[0] if s.startswith('checkpoint') else s for s in p.read_text().splitlines() if not s.startswith('#')]
def second(p):
 return [s.split(' seconds=')[0] for s in p.read_text().splitlines() if not s.startswith('Euler sieve ready')]
assert first(o/'scan.log')==first(n/'replay-first.log')
assert second(o/'confirmed.log')==second(n/'replay-second.log')
print('Exact match on records and checkpoints')
