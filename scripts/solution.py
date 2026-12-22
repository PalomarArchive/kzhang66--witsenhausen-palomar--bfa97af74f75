"""Write Solution.lean from the statements of Challenge.lean.

Each theorem is restated word for word and proved by the theorem of the same name in
the `Bridge` library. `--check` compares the file on disk with the generated text.
"""
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
challenge = (root / 'Challenge.lean').read_text()

HEADER = '''module

public import Bridge.Structure
public import Bridge.Construction
public import Bridge.SignalTest
public import Bridge.Jumps
public import Bridge.Costs

@[expose] public section

/-!
# Optimal control laws in Witsenhausen's counterexample: solution

The statements are those of `Challenge.lean`. Each one follows from the theorem of the same
name in `Bridge/`, which translates it into the corresponding theorem of the library
`Wits/`. The definition `construct` is a program on rational numbers, compiled by Lean.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

set_option autoImplicit false

namespace Witsenhausen

'''

def names():
    return re.findall(r'^theorem (\S+)', challenge, re.M)

def block(name):
    """Docstring and statement of a declaration, without the final `:= by sorry`."""
    i = re.search(r'^(theorem|def) ' + re.escape(name) + r'\b', challenge, re.M).start()
    doc = challenge.rindex('/--', 0, i)
    end = challenge.index(':= by\n  sorry', i)
    return challenge[doc:end].rstrip()

def arguments(statement):
    """Explicit arguments of the declaration, read from its binders."""
    s = statement[re.search(r'^(theorem|def) \S+', statement, re.M).end():]
    found, depth, start = [], 0, 0
    for i, c in enumerate(s):
        if c in '([{⟨':
            if depth == 0:
                start = i
            depth += 1
        elif c in ')]}⟩':
            depth -= 1
            if depth == 0:
                assert s[start] == '('
                binder = s[start + 1:i]
                found += binder[:binder.index(':')].split()
        elif c == ':' and depth == 0:
            return found
    raise ValueError(statement)

def text():
    out = [HEADER]
    done = False
    for name in names():
        s = block(name)
        if not done and 'construct f g' in s:
            c = block('construct')
            out.append(c + ' :=\n  Bridge.construct ' + ' '.join(arguments(c)) + '\n\n')
            done = True
        out.append(s + ' :=\n  Bridge.' + name + ' ' + ' '.join(arguments(s)) + '\n\n')
    out.append('end Witsenhausen\n\nend\n')
    return ''.join(out)

if __name__ == '__main__':
    path = root / 'Solution.lean'
    if '--check' in sys.argv:
        if path.read_text() != text():
            raise SystemExit('Solution.lean differs from the statements of Challenge.lean')
        print('Solution.lean restates', len(names()), 'theorems')
    else:
        path.write_text(text())
