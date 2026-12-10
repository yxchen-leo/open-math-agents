import OMAReductions.R_oeis_a006512_R3
import Mathlib

-- The small-conductor estimate, the large-sieve dispersion bound, and the positive sieve main term.
namespace OMA.R_oeis_a006512_R3_H1_R2
open Finset Real Filter MeasureTheory
open scoped Classical

private theorem integral_scale (S : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hcount : ∀ᶠ z : ℕ in atTop, c*(z:ℝ)^5 ≤ (S z:ℝ)*(log (z:ℝ))^2) :
    ∃ a z₀ : ℕ, 0 < a ∧ ∀ z ≥ z₀, z^5 ≤ a*(Nat.log 2 (z+1)+1)^2*S z := by
  obtain ⟨z₀, h₀⟩ := eventually_atTop.1 hcount
  obtain ⟨a, ha⟩ := exists_nat_ge (1/c)
  have ha' : 0 < a := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1/c) ha)
  refine ⟨a, max z₀ 2, ha', ?_⟩
  intro z hz
  have hz2 : 2 ≤ z := (le_max_right _ _).trans hz
  let L := Nat.log 2 (z+1) + 1
  have hzpos : 0 < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hp : z < 2 ^ L :=
    lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (z+1))
  have hp' : (z : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast hp.le
  have hlog := Real.log_le_log hzpos hp'
  rw [Real.log_pow] at hlog
  have hlog2 : log 2 ≤ (1:ℝ) := by linarith [Real.log_two_lt_d9]
  have hl : log (z : ℝ) ≤ (L : ℝ) :=
    hlog.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg L : (0 : ℝ) ≤ L))
  have hl0 : 0 ≤ log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  have hsquare : (log (z : ℝ))^2 ≤ (L : ℝ)^2 := by gcongr
  have hs := h₀ z ((le_max_left _ _).trans hz)
  have hac : 1 ≤ (a:ℝ)*c := (div_le_iff₀ hc).mp ha
  have hreal : (z : ℝ)^5 ≤ (a:ℝ)*(L:ℝ)^2*(S z : ℝ) := by
    calc
      (z : ℝ)^5 = 1 * (z : ℝ)^5 := (one_mul _).symm
      _ ≤ ((a:ℝ)*c) * (z:ℝ)^5 := mul_le_mul_of_nonneg_right hac (by positivity)
      _ = (a:ℝ)*(c*(z:ℝ)^5) := mul_assoc .. 
      _ ≤ (a:ℝ)*((S z : ℝ)*(log (z:ℝ))^2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ (a:ℝ)*((S z : ℝ)*(L:ℝ)^2) := by gcongr
      _ = _ := by ring
  change z^5 ≤ a * L^2 * (S z)
  exact_mod_cast hreal



def H1 : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C > (0:ℝ), ∀ᶠ x : ℕ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (Real.log x)^B →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
      ‖∑ n ∈ Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤ C*x/(Real.log x)^A

def H2 : Prop :=
  (∀ A B : ℝ, 0 < A → 0 < B → ∃ C > (0:ℝ), ∀ᶠ x : ℕ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (Real.log x)^B →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
      ‖∑ n ∈ Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤ C*x/(Real.log x)^A) →
  let E (z : ℕ) : ℝ :=
    let u : ℕ := z^5 / 2 - 2
    let v : ℕ := z^5 - 2
    ∑ d ∈ (Icc 1 ⌊(u:ℝ)^(9/20:ℝ)⌋₊).filter Odd,
      |((((Ioc u v).filter fun p : ℕ => p.Prime ∧ d ∣ p+2).card : ℕ) : ℝ)
         - ((v.primeCounting : ℝ) - u.primeCounting) / d.totient|
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ z : ℕ in atTop, E z * (log (z : ℝ))^3 ≤ K * (z:ℝ)^5

def H3 : Prop :=
  (let g (p : ℕ) := ((p.totient : ℝ))⁻¹
  let V (P : Finset ℕ) (n : ℕ) := ∏ p ∈ range n, (1 - if p ∈ P then g p else 0)
  let b (P : Finset ℕ) (z p : ℕ) := if p ∈ P then g p * (V P p / V P (z+1)) else 0
  (∃ K : ℝ, 0 < K ∧ ∀ w z : ℕ, 2 ≤ w → w ≤ z → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
    V P (w+1) / V P (z+1) ≤ (1+K/log w)*(log z/log w)) ∧
  (∃ K : ℝ, 0 < K ∧ ∀ w : ℝ, ∀ z : ℕ, 2 ≤ w → w ≤ z → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) → ∀ f h : ℝ → ℝ,
    ContinuousOn f (Set.Icc w z) →
    (∀ t ∈ Set.Ioo w (z:ℝ), HasDerivWithinAt f (h t) (Set.Ioi t) t) →
    IntegrableOn h (Set.Icc w (z:ℝ)) → (∀ t ∈ Set.Icc w (z:ℝ), 0 ≤ f t) →
    (∀ t ∈ Set.Icc w (z:ℝ), 0 ≤ h t) → (∀ t ∈ Set.Icc w (z:ℝ), f t*log z ≤ f z*log t) →
    (∑ p ∈ Ioc ⌊w⌋₊ z, f p*b P z p) ≤
      log z * (∫ t in Set.Ioc w (z:ℝ), f t * (1/(t*(log t)^2))) + 2*K*f z/log w) ∧
  (∀ z : ℕ, 33 ≤ z → (z:ℝ)^5 ≤ 1296 *
    (((z^5-2).primeCounting : ℝ) - ((z^5/2-2).primeCounting : ℝ)) * log z)) →
  let E (z : ℕ) : ℝ :=
    let u : ℕ := z^5 / 2 - 2
    let v : ℕ := z^5 - 2
    ∑ d ∈ (Icc 1 ⌊(u:ℝ)^(9/20:ℝ)⌋₊).filter Odd,
      |((((Ioc u v).filter fun p : ℕ => p.Prime ∧ d ∣ p+2).card : ℕ) : ℝ)
         - ((v.primeCounting : ℝ) - u.primeCounting) / d.totient|
  let S (z : ℕ) : ℕ :=
    ((Ioc (z^5/2) (z^5)).filter fun n : ℕ =>
      3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z < q).card
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : ℕ in atTop, c*(z:ℝ)^5 ≤ ((S z : ℝ)+E z)*(log (z:ℝ))^2

def H4 : Prop :=
  let g (p : ℕ) := ((p.totient : ℝ))⁻¹
  let V (P : Finset ℕ) (n : ℕ) := ∏ p ∈ range n, (1 - if p ∈ P then g p else 0)
  let b (P : Finset ℕ) (z p : ℕ) := if p ∈ P then g p * (V P p / V P (z+1)) else 0
  (∃ K : ℝ, 0 < K ∧ ∀ w z : ℕ, 2 ≤ w → w ≤ z → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
    V P (w+1) / V P (z+1) ≤ (1+K/log w)*(log z/log w)) ∧
  (∃ K : ℝ, 0 < K ∧ ∀ w : ℝ, ∀ z : ℕ, 2 ≤ w → w ≤ z → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) → ∀ f h : ℝ → ℝ,
    ContinuousOn f (Set.Icc w z) →
    (∀ t ∈ Set.Ioo w (z:ℝ), HasDerivWithinAt f (h t) (Set.Ioi t) t) →
    IntegrableOn h (Set.Icc w (z:ℝ)) → (∀ t ∈ Set.Icc w (z:ℝ), 0 ≤ f t) →
    (∀ t ∈ Set.Icc w (z:ℝ), 0 ≤ h t) → (∀ t ∈ Set.Icc w (z:ℝ), f t*log z ≤ f z*log t) →
    (∑ p ∈ Ioc ⌊w⌋₊ z, f p*b P z p) ≤
      log z * (∫ t in Set.Ioc w (z:ℝ), f t * (1/(t*(log t)^2))) + 2*K*f z/log w) ∧
  (∀ z : ℕ, 33 ≤ z → (z:ℝ)^5 ≤ 1296 *
    (((z^5-2).primeCounting : ℝ) - ((z^5/2-2).primeCounting : ℝ)) * log z)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a006512_R3.H1 := by
  intro hsw hlarge hsieve hprime
  let E (z : ℕ) : ℝ :=
    let u : ℕ := z^5 / 2 - 2
    let v : ℕ := z^5 - 2
    ∑ d ∈ (Icc 1 ⌊(u:ℝ)^(9/20:ℝ)⌋₊).filter Odd,
      |((((Ioc u v).filter fun p : ℕ => p.Prime ∧ d ∣ p+2).card : ℕ) : ℝ)
         - ((v.primeCounting : ℝ) - u.primeCounting) / d.totient|
  let S (z : ℕ) : ℕ :=
    ((Ioc (z^5/2) (z^5)).filter fun n : ℕ =>
      3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z < q).card
  obtain ⟨K,hK,hE⟩ := hlarge hsw
  obtain ⟨c,hc,hS⟩ := hsieve hprime
  change ∀ᶠ z : ℕ in atTop, E z * (log (z:ℝ))^3 ≤ K*(z:ℝ)^5 at hE
  change ∀ᶠ z : ℕ in atTop, c*(z:ℝ)^5 ≤ ((S z:ℝ)+E z)*(log (z:ℝ))^2 at hS
  apply integral_scale S (c := c/2) (by positivity)
  have hg := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2*K/c)
  filter_upwards [hE,hS,hg,eventually_ge_atTop (2:ℕ)] with z he hs hl hz
  let l := log (z:ℝ)
  have hlpos : 0 < l := log_pos (by exact_mod_cast (show 1 < z by omega))
  change 2*K/c ≤ l at hl
  have hkc := (div_le_iff₀ hc).mp hl
  have hx : 0 ≤ (z:ℝ)^5 := by positivity
  change E z * l^3 ≤ K*(z:ℝ)^5 at he
  have hpay : E z * l^2 ≤ c/2*(z:ℝ)^5 := by
    by_contra! hf
    nlinarith only [he, mul_le_mul_of_nonneg_right hkc hx, mul_lt_mul_of_pos_right hf hlpos]
  change c*(z:ℝ)^5 ≤ ((S z : ℝ)+E z)*l^2 at hs
  change c/2*(z:ℝ)^5 ≤ (S z : ℝ)*l^2
  nlinarith only [hs, hpay]

end OMA.R_oeis_a006512_R3_H1_R2
