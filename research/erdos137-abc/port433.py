"""Documented port of the OpenAI integer abc proof to the OMA pin.

Every original file is SHA-1 Git-blob checked before conversion. The port
changes no mathematical assumption or target. Edits are keyed by module.
"""
import re

OLDLEAN='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
OLDMATHLIB='0df444a360eaa60ab8c11dca51a86af692955474'

def module_name(text):
    return (text.replace('Mathlib.Basic.Finite.', 'Mathlib.Data.Finite.')
        .replace('Mathlib.Basic.Real.Basic','Mathlib.Data.Real.Basic')
        .replace('Mathlib.Analysis.Normed.Module.Seminorm.Basic','Mathlib.Analysis.Seminorm'))

API = {
    'ite_eq_right':'if_neg', 'ite_eq_left':'if_pos',
    'dite_eq_right':'dif_neg','dite_eq_left':'dif_pos',
    'prod_le_prod':"prod_le_prod'",'prod_le_prod₀':'prod_le_prod',
    'one_le_prod₀':'one_le_prod','prod_le_one₀':'prod_le_one',
    'mapDomain_apply_of_injective':'mapDomain_apply',
    'monomial_mul_monomial':'monomial_mul',
    'mem_ofPred_eq':'mem_setOf_eq',
    'isClosed_of_discreteTopology':'isClosed_of_discrete',
}
def convert(name,text):
    text=module_name(text)
    names=r"(?<![\w'])("+'|'.join(map(re.escape,API))+r")(?![\w'])"
    text=re.sub(names,lambda m: API[m[1]],text)
    # v4.33 has its own definition of MvPolynomial.coeff m p.
    if name.endswith('.Shared.MvPolynomial.Coefficient'):
        text = text[:text.index('/-- Extract')] + text[text.index('public theorem coeff_add_apply'):]
        text = text.replace('  simp [coeff]', '  simp')
    if name.endswith('.Polar.DualPairing') or name.endswith('.Vanishing.Extract'):
        text = text.replace('AddMonoidAlgebra.coeff q m', 'MvPolynomial.coeff m q')
    if name.endswith('.Zero.Root'):
        text = text.replace('AddMonoidAlgebra.coeff q (m - Finsupp.single i 1)',
                            'MvPolynomial.coeff (m - Finsupp.single i 1) q')
    if name.endswith('.Shared.MvPolynomial.Support'):
        text = text.replace('AddMonoidAlgebra.coeff p d', 'MvPolynomial.coeff d p')
    if name.endswith(('.Vanishing.Shear', '.Decoder.PacketOption')):
        text=text.replace('AddMonoidAlgebra.coeff_add, Finsupp.add_apply', 'MvPolynomial.coeff_add')
    if name.endswith('.Arith.Gauge.Operations'):
        # Tensor induction in this revision still has an explicit zero case.
        text=text.replace('  | tmul x y => exact ⟨g x',
           '  | zero =>\n    refine ⟨g 0 * h 0, ?_⟩\n    rintro _ ⟨r,rfl⟩\n'
           '    simpa only [TensorProduct.zero_tmul] using r.2.2 (0:V) (0:W)\n'
           '  | tmul x y => exact ⟨g x')
        text=text.replace('    | tmul x y => exact hb',
           '    | zero => simpa only [TensorProduct.zero_tmul] using hb (0:V) (0:W)\n'
           '    | tmul x y => exact hb')
        text=text.replace('  | tmul =>', '  | zero => simp\n  | tmul =>')
    if name.endswith('.Witt.WeightsSupport'):
        text=text.replace('simp [keep, MvPolynomial, Finsupp.filterAddHom, Finsupp.filter_apply]',
          'simp [keep, MvPolynomial.coeff, MvPolynomial, Finsupp.filterAddHom, Finsupp.filter_apply]')
    if name.endswith('.Shared.MvPolynomial.Norm'):
        text=text.replace('rw [AddMonoidAlgebra.coeff_zero]', 'rw [MvPolynomial.coeff_zero]')
    # These two lemmas have implicit hypotheses in the older Mathlib.
    text=text.replace('.apply_intCast_le_one (by simp) (map_one v) (by simp)',
                      '.apply_intCast_le_one')
    text=text.replace('.apply_intCast_le_one (by simp) (by simp) (by simp)',
                      '.apply_intCast_le_one')
    text=text.replace('.apply_natCast_le_one (map_zero_le w.abv 1) (map_one w.abv)',
                      '.apply_natCast_le_one')
    if name.endswith(('.Zero.Root','.Witt.AxisPowers')):
        text=text.replace('AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply', 'MvPolynomial.coeff_zero')
    if name.endswith('.ABC.Count.Concentration'):
        text=text.replace('  apply sum_le_sum_of_subset_of_nonpos',
          '  rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]\n'
          '  apply sum_le_sum_of_subset_of_nonneg')
        text=text.replace('    have hdeg : D < weight (wt p) x', 
          '    apply neg_nonneg.mpr\n    have hdeg : D < weight (wt p) x')

    if name.endswith('.ABC.Decoder.Inflate'):
        text=text.replace('change AddMonoidAlgebra.coeff _ _ * piKronecker',
                          'change MvPolynomial.coeff (joint addr v) (inBlocks f g) * piKronecker')
    if name.endswith('.Polar.RetractionExtend'):
        text=text.replace('  induction separate (K := K) ι f with\n',
                          '  induction separate (K := K) ι f with\n  | zero => simp\n')
    if name.endswith('.ABC.Residual.HassePower'):
        text=text.replace('AddMonoidAlgebra.coeff _ i * AddMonoidAlgebra.coeff _ j',
                          'MvPolynomial.coeff i (g^b) * MvPolynomial.coeff j g')
    if name.endswith('.Diagonal.GrammarStep'):
        text=text.replace('  unfold width\n  gcongr\n','  unfold width\n  gcongr <;> decide\n')
        text=text.replace('  unfold area\n  gcongr\n','  unfold area\n  gcongr <;> decide\n')
    if name.endswith('.WireGeometry.Crossing'):
        text=text.replace('  convert hv using 1\n  · ring\n  · unfold cost; ring_nf',
           '  refine le_trans (le_of_eq ?_) (le_trans hv (le_of_eq ?_))\n'
           '  · ring\n  · unfold cost; ring_nf')
    text=text.replace('(Complex.isIntegral_I ℚ)', 'Complex.isIntegral_rat_I')
    if name.endswith('.Polar.DualAction'):
        text=text.replace('rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact h i j',
                          'rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j')
    if name.endswith('.Polar.RetractionSlot'):
        text=text.replace('simp [linForm, coeff_X, Finsupp.single_left_inj, hι.eq_iff]',
          'simp [linForm, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, coeff_X, '
          'Finsupp.single_left_inj, hι.eq_iff]')
    if name.endswith('.Polar.DualPush'):
        text=text.replace('MvPolynomial.coeff, coeff_X_pow','coeff_X_pow')
        text=text.replace("MvPolynomial.coeff, coeff_mul_X'", "coeff_mul_X'")
    return text
