"""Compare every statement and definition of the ported library with the original sources.

usage: python3 scripts/compare_port.py ARCHIVE_SRC SUPPLEMENT

ARCHIVE_SRC is the directory `Witsenhausen-v14/src` of the original archive and SUPPLEMENT is
the original file `V14AllOptimalPairs.lean`. For a theorem we compare the statement, and for
other declarations the full text. Comments, attributes and visibility are ignored.
"""
import re
import sys
from pathlib import Path

new = Path(__file__).resolve().parent.parent / 'Wits'
old = Path(sys.argv[1])
extra = Path(sys.argv[2])
KW=r'(?:theorem|lemma|def|abbrev|structure|instance|class|inductive|irreducible_def)'
START=re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable |scoped |local |unsafe |partial |nonrec |public |meta )*('+KW+r')\b\s*(\S*)',re.M)
def strip(t):
    t=re.sub(r'/-.*?-/','',t,flags=re.S); return re.sub(r'--[^\n]*','',t)
def decls(t):
    t=strip(t); ms=list(START.finditer(t)); out=[]
    ends=[m.start() for m in ms[1:]]+[len(t)]
    for m,e in zip(ms,ends):
        body=t[m.start():e]
        # cut trailing commands
        body=re.split(r'\n(?=(?:namespace|section|end|open|variable|set_option|include|omit|attribute|local|noncomputable section|#|macro|syntax|elab|run_cmd|public section|@\[expose\]|notation|scoped)\b|#|@\[)',body)[0]
        k=m.group(1)
        if k in('theorem','lemma'):
            # statement: up to first ':=' or ' where'/'|' at depth 0
            d=0;i=0
            while i<len(body):
                c=body[i]
                if c in '([{⟨': d+=1
                elif c in ')]}⟩': d-=1
                elif d==0 and body.startswith(':=',i): break
                i+=1
            # allow let ... := inside statement: extend while text before contains 'let' unmatched
            s=body[:i]
            while re.search(r'\blet\b[^;\n]*$',s.split(';')[-1]) and body.find(':=',i+2)>0:
                i=body.find(':=',i+2); s=body[:i]
        else: s=body
        s=re.sub(r'\b(private|protected|noncomputable|public|meta|theorem|lemma)\b','',s)
        s=re.sub(r'@\[[^\]]*\]','',s)
        out.append((m.group(2),' '.join(s.split())))
    return out
REN=[('NoAtoms','NullSingletonClass')]
def norm(s):
    for a,b in REN: s=s.replace(a,b)
    return s
nd=0;tot=0
for p in sorted(new.glob('*.lean')):
    q=old/p.name
    if not q.exists(): q=extra
    if not q.exists(): print('NO ORIGINAL',p.name); continue
    A=decls(q.read_text()); B=decls(p.read_text()); tot+=len(B)
    A=[(n,norm(s)) for n,s in A]
    if A==B: continue
    da=dict(A);db=dict(B)
    for n in list(dict.fromkeys([x for x,_ in A]+[x for x,_ in B])):
        if da.get(n)!=db.get(n):
            nd+=1; print(f'## {p.name} {n}\n - {str(da.get(n))[:400]}\n + {str(db.get(n))[:400]}')
print('declarations',tot,'differences',nd)
