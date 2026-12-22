"""Write Bridge/Definitions.lean from Challenge.lean.

The definitions are copied word for word. The theorem statements and `construct`, whose value
the solution supplies, are left out. `--check` compares the file on disk with the result.
"""
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
START = re.compile(r'^(/--|/-!|theorem |def |structure |abbrev |namespace |end |end$|open '
                   r'|noncomputable |set_option |public |module|@\[)')

def split(text):
    """Top-level blocks, each joined with its docstring."""
    blocks, current, depth = [], [], 0
    for line in text.split('\n'):
        after_doc = current and current[0].startswith('/--') and current[-1].endswith('-/')
        if depth == 0 and START.match(line) and not after_doc and current:
            blocks.append('\n'.join(current))
            current = []
        current.append(line)
        depth += line.count('/-') - line.count('-/')
    return blocks + ['\n'.join(current)]

def first_line(block):
    if block.startswith('/--'):
        block = block[block.index('-/') + 2:].lstrip('\n')
    return block.split('\n')[0]

def text():
    out = []
    for block in split((root / 'Challenge.lean').read_text()):
        if first_line(block).startswith(('theorem ', 'def construct ')):
            continue
        if block.startswith('/-!') and '# Optimal control laws' in block:
            block = '/-! The definitions of `Challenge.lean`, copied verbatim. -/\n'
        out.append(block)
    return re.sub(r'\n{3,}', '\n\n', '\n'.join(out))

if __name__ == '__main__':
    path = root / 'Bridge' / 'Definitions.lean'
    if '--check' in sys.argv:
        if path.read_text() != text():
            raise SystemExit('Bridge/Definitions.lean differs from the definitions of Challenge.lean')
        print('Bridge/Definitions.lean matches the definitions of Challenge.lean')
    else:
        path.write_text(text())
