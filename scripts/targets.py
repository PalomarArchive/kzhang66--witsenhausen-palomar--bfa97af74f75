"""Create checks for every indexed result in the selected registration copy."""
from pathlib import Path
import sys
root = Path(sys.argv[1])
rows = [s.split('\t') for s in Path(__file__).with_name('results.tsv').read_text().splitlines()]
assert len(rows)==32 and len({r[2] for r in rows})==32
if not root.is_dir() or not (root/'V14AllOptimalPairs.lean').is_file():
    raise SystemExit('Expected a generated registration copy')
selected = [(label, module, 'Wits.Gaussian.'+name) for label,module,name in rows
            if (root/(module+'.lean')).is_file()]
if len(list(root.glob('*.lean')))>=12171 and len(selected)!=len(rows):
    raise SystemExit('Missing indexed modules')
out=root/'RegistrationChecks.lean'
if out.exists():
    raise SystemExit('Use a fresh working copy')
with out.open('w') as f:
    print('/- Migration checks for existing v14 results. Preserve all hypotheses. -/\nmodule',file=f)
    for m in sorted({row[1] for row in selected}):
        print('import '+m,file=f)
    for label,module,name in selected:
        print(f'\n-- {label} ({module})\n#check {name}\n#print axioms {name}',file=f)
print(f'Generated {len(selected)} type and axiom queries. Run Lean to check them.')
