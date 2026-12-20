"""Prepare a separate Palomar working copy of the published Lean development.
Only registration-related compatibility edits belong here. The v14 sources
and the paper remain unchanged. Generated files still need a Lean build.
"""
import argparse, hashlib, json, re, tarfile, urllib.request, concurrent.futures
from pathlib import Path

REV = 'f0e003c66effc42237cb3acd7bde676f989f5a29'
BASE = f'https://raw.githubusercontent.com/kzhang66/kzhang66.github.io/{REV}/assets/Lean/'
ARCHIVE = 'a0486243493388b80d0d0a237aa92a02f48c503c7032af2945f10a1b87ff5a1b'
SUPPLEMENT = 'a32cad22465836709b2f1bb0ff13293cb271f6bbec7c4cab708868333960f1f3'
EXTRA = 'V14AllOptimalPairs'
HEADER = f'''/- Palomar registration copy of the existing v14 formalization.
Source revision {REV}. Original proofs archived separately.
This copy is for toolchain compatibility and statement comparison. -/
module
'''
MOVES = {
    'Mathlib.Analysis.SpecialFunctions.Integrals':'Mathlib.Analysis.SpecialFunctions.Integrals.Basic',
    'Mathlib.Data.Complex.ExponentialBounds':'Mathlib.Analysis.Complex.ExponentialBounds',
    'Mathlib.Data.Real.Pi.Bounds':'Mathlib.Analysis.Real.Pi.Bounds',
    'Mathlib.MeasureTheory.Measure.CharacteristicFunction':'Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic',
    'Mathlib.Probability.Distributions.Gaussian':'Mathlib.Probability.Distributions.Gaussian.Real',
}

def checked(data, expected):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError('Source checksum mismatch')
    return data

def get(path):
    with urllib.request.urlopen(BASE + path, timeout=120) as r:
        return r.read()

def emit(out, name, source):
    # Preserve declaration bodies. Split only the two long tables at top-level defs.
    lines = source.splitlines(keepends=True)
    imports = [s.split()[1] for s in lines if s.startswith('import ')]
    body = ''.join(s for s in lines if not s.startswith('import '))
    prefix = HEADER + ''.join('public import '+MOVES.get(m,m)+'\n' for m in imports)
    prefix += '\n@[expose] public section\n'
    if len(lines)>9900:
        start = body.index('\ndef ')+1
        namespace = re.search(r'^namespace (\S+)',body,re.M)[1]
        header, rest = body[:start],body[start:]
        i = 0
        while len(rest.splitlines())>9800:
            pos = ''.join(rest.splitlines(True)[:9400]).rfind('\ndef ')+1
            if not pos:
                raise ValueError(name)
            part = name+'Chunk'+str(i)
            (out/(part+'.lean')).write_text(prefix+header+rest[:pos]+'\nend '+namespace+'\n')
            prefix = HEADER+'public import '+part+'\n\n@[expose] public section\n'
            rest = rest[pos:]
            i += 1
        body = header+rest
    (out/(name+'.lean')).write_text(prefix+body)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--scope',choices=['construction','analytic','all'],default='construction')
    parser.add_argument('--cache',type=Path,default=Path('.source-cache'))
    parser.add_argument('--out',type=Path,default=Path('Port'))
    a=parser.parse_args()
    a.cache.mkdir(exist_ok=True,parents=True)
    archive=a.cache/'v14.tar.xz'
    supplement=a.cache/(EXTRA+'.lean')
    if not archive.exists():
        with concurrent.futures.ThreadPoolExecutor(5) as pool:
            parts=pool.map(get,[f'parts/v14.part{i:02d}' for i in range(19)])
            archive.write_bytes(checked(b''.join(parts),ARCHIVE))
    checked(archive.read_bytes(),ARCHIVE)
    if not supplement.exists():
        supplement.write_bytes(checked(get('all-pairs/'+supplement.name),SUPPLEMENT))
    extra=checked(supplement.read_bytes(),SUPPLEMENT)
    with tarfile.open(archive,'r:xz') as t:
        files={m.name:t.extractfile(m).read() for m in t if m.isfile()}
    root='Witsenhausen-v14/'
    index=json.loads(files[root+'modules.json'])
    sources={n:checked(files[root+'src/'+n+'.lean'],v['sha256']) for n,v in index.items()}
    if len(sources)!=12166:
        raise ValueError('Unexpected module count')
    selected=set()
    def add(n):
        if n not in selected:
            selected.add(n)
            for dep in index[n]['imports']:
                add(dep)
    add('V14Theorem31')
    if a.scope=='analytic':
        for row in files[root+'results.tsv'].decode().splitlines():
            label,n,_=row.split('\t')
            if not label.startswith('6'):
                add(n)
    if a.scope=='all':
        selected.update(index)
    a.out.mkdir(parents=True,exist_ok=False)
    for n in sorted(selected):
        emit(a.out,n,sources[n].decode())
    emit(a.out,EXTRA,extra.decode())
    sizes={p.name:len(p.read_bytes().splitlines()) for p in a.out.glob('*.lean')}
    if max(sizes.values())>10000:
        raise ValueError('Line limit exceeded')
    print(f'{len(selected)} archive modules plus supplement, {len(sizes)} files, longest {max(sizes.values())} lines')

if __name__=='__main__':
    main()
