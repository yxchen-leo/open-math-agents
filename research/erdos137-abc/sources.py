#!/usr/bin/env python3
"""Extract the three LTS ingredients, verifying the pinned SHA-256 values."""
from pathlib import Path
import argparse
import hashlib
import urllib.request

HERE=Path(__file__).resolve().parent
REV='cf6301851d11f36de39cf1633e29d82c1e61d1db'
PROBLEM='Erdos137.erdos_137.variants.multiple_powerful_factors'
BASE='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/'+REV+'/'
ITEMS=[
    ('R2','reductions','fa515b25f83095f04cff2c59973d232f17098e728bd333d3818d2d773ef9793a','Reduction137'),
    ('R2.H2.R1','reductions','22651104ecb638033244bb82b26c5fae55c1c70ec21af58b506b3367180a085e','Fixed137'),
    ('R2.H1','proofs','94e85a50b5ce98edf7e2c45685e8dc72a87cf81b5b83561de78bdfbd9f38f0f4','Polynomial137'),
]
def render(label,raw):
    s=raw.decode('utf-8').replace('\r\n','\n')
    url=BASE+('proofs' if label=='R2.H1' else 'reductions')+'/'+PROBLEM+'.'+label+'.lean'
    header='-- Apache-2.0. Source via the Left to Solve Wiki.\n-- '+url+'\n'
    if label=='R2':
        s=s.replace('import FormalConjectures.ErdosProblems.«137»','import Statement137')
        s=s.replace('type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors','E137Proof.Goal')
        header+='-- Modified to use the definitionally equal standalone statement. Credit @FelixDou.\n'
    else:
        s=s.replace('import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2',
                    'import Reduction137')
        if label=='R2.H1':
            s=s.split('\ntheorem OMA.solution :',1)[0]
            # The product set is reducible but the newer simplifier sometimes
            # writes it as {p | ...}. Use the intended type before rewriting.
            line='      conv => rw [this]; lhs; intro; rw [mul_comm]'
            assert s.count(line)==1
            s=s.replace(line,'      change Integrable _ (volume.restrict (Tx ×ˢ Ty))\n'+line)
            # The name of the ordered product lemma changed between versions.
            # This small proof works in both. The argument in prod_bounds is unchanged.
            lemma="""private lemma prod137_mono {S : Finset ℕ} {f g : ℕ → ℝ}
    (h0 : ∀ i ∈ S, 0 ≤ f i) (h1 : ∀ i ∈ S, f i ≤ g i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha]
    have sub : S ⊆ insert a S := Finset.subset_insert _ _
    have h := h1 a (Finset.mem_insert_self _ _)
    exact mul_le_mul h (ih (fun i hi => h0 i (sub hi)) (fun i hi => h1 i (sub hi)))
      (Finset.prod_nonneg (fun i hi => h0 i (sub hi))) ((h0 _ (Finset.mem_insert_self _ _)).trans h)

"""
            i=s.index('private lemma prod_bounds {x : ℕ → ℝ}')
            j=s.index('private lemma sum_bounds {x : ℕ → ℝ}',i)
            assert s[i:j].count('Finset.prod_le_prod')==2
            s=s[:i]+lemma+s[i:j].replace('Finset.prod_le_prod','prod137_mono')+s[j:]
            header+='-- Compatibility edits for the product of sets and products of nonnegative reals.\n'
            header+='-- Modified import and omitted the final alias of H1Finish.polynomial.\n'
        else:
            header+='-- Modified import. Both parity hypotheses are discharged in one step.\n'
    return header+s.rstrip()+'\n'

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache',type=Path,default=Path('lts'))
    p.add_argument('--fetch',action='store_true')
    p.add_argument('--check',action='store_true')
    args=p.parse_args()
    for label,folder,digest,module in ITEMS:
        src=args.cache/('pinned-factors.'+label+'.lean')
        if src.is_file():
            raw=src.read_bytes()
        elif args.fetch:
            raw=urllib.request.urlopen(BASE+folder+'/'+PROBLEM+'.'+label+'.lean',timeout=90).read()
        else:
            raise FileNotFoundError(src)
        if hashlib.sha256(raw).hexdigest()!=digest:
            raise ValueError(f'hash mismatch for {src}')
        dst=HERE/(module+'.lean')
        data=render(label,raw).encode('utf-8')
        if args.check:
            if dst.read_bytes()!=data:
                raise ValueError(f'unexpected modification of {dst}')
        else:
            dst.write_bytes(data)
        print(module,len(data),hashlib.sha256(data).hexdigest())
if __name__=='__main__':
    main()
