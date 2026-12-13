#!/usr/bin/env python3
"""Generate one small application file. OAI.NumberTheory.ABC.Main is external.

The output is a verification artifact. This is NOT an ordinary OMA submission:
it deliberately names the extra dependency that would need approval.
"""
import argparse
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent
PID='Erdos137.erdos_137.variants.multiple_powerful_factors'
R2='OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2'
ABC='OAI.NumberTheory.ABC.Main'
BRANCH='cf6301851d11f36de39cf1633e29d82c1e61d1db'
URL=f'https://github.com/lefttosolve2/open-math-agents/blob/{BRANCH}/reductions/{PID}'
MODS=['ChooseBound','ChooseUpper','ChooseMany','Seven','Rows','High','Uniform','Quantitative137']

def text(n):
    return (HERE/(n+'.lean')).read_text(encoding='utf-8')

def extract(n):
    s=re.sub(r'^import .*?$','',text(n),flags=re.M)
    return s.partition('\n#print axioms')[0].strip()

def make(standalone=False):
    first='Mathlib' if standalone else 'FormalConjectures.ErdosProblems.«137»'
    src=f"""import {first}
import {ABC}

-- Problem: Erdős Problem 137 — multiple powerful factors
-- Credit: @yxchen-leo
-- OpenAI, integer ABC, 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Audit copy, requires an additional verified dependency.
-- Apache-2.0. Source: {URL}.R2.lean#L166-L195 (via LTS Wiki)
-- @FelixDou, truncated to the two transfer lemmas.
-- Source: {URL}.R2.H2.R1.lean (via LTS Wiki)
-- @nathanrblum-lab, truncated to the single row estimate.

{extract('Statement137')}

namespace {R2}
{fragment('Reduction137','lemma unique_multiple','theorem main')}
end {R2}

namespace {R2}_H2_R1
open UniqueFactorizationMonoid
{fragment('Fixed137','lemma radical_sq_le_single','lemma radical_mul_le')}
end {R2}_H2_R1

"""
    src+='\n\n'.join(extract(n) for n in MODS)
    if standalone:
        src+='\n\n'+text('Solution137').split('\nnamespace Erdos137\n',1)[1].split('\nend Erdos137',1)[0].strip().replace(
            'theorem erdos_137.', 'theorem Erdos137.erdos_137.').replace(
            'E137Proof.solution k','E137Proof.Elementary.solution k')
    else:
        src+=f'\n\ntheorem OMA.solution : type_of% @{PID} := by\n  exact E137Proof.Elementary.solution'
    return src+'\n'

def fragment(n,a,b):
    s=text(n)
    return s[s.index(a):s.index(b,s.index(a)+1)].strip()

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('output',type=Path)
    ap.add_argument('--standalone',action='store_true')
    opt=ap.parse_args()
    out=opt.output
    out.parent.mkdir(parents=True,exist_ok=True)
    data=make(opt.standalone).encode('utf-8')
    out.write_bytes(data)
    print(len(data),'bytes',len(data.splitlines()),'lines')
