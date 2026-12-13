from pathlib import Path
import os
import subprocess
import sys

project = Path(os.environ['RAMSEY_LEAN_PROJECT'])
packages = sorted((project / '.lake/packages').glob('*/.lake/build/lib/lean'))
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, packages + [project / '.lake/build/lib/lean'])))
command = [os.environ.get('LEAN', 'lean'), '-j1', 'QuartetCoverage.lean']
result = subprocess.run(command, env=env, cwd=Path(__file__).resolve().parent)
sys.exit(result.returncode)
