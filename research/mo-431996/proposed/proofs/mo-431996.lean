import OMAStatements.S_mo_431996

-- Problem: A trace inequality for arbitrary finite PSD matrices
-- Credit: @yxchen-leo
-- Source: https://mathoverflow.net/questions/431996

/-!
# A trace inequality for noncommuting positive semidefinite matrices

MathOverflow 431996, question by gondolf
https://mathoverflow.net/questions/431996/a-matrix-inequality

Theorem `MO431996.mo431996` proves the question for complex matrices, including
singular inputs. `MO431996.mo431996_equality` characterizes equality.
The proof uses the integral representation of fractional powers
and a comparison on the eigenvectors of R (tI + Y)⁻¹ Rᴴ. No simultaneous
diagonalization is assumed. The stronger constant in the comments is separate.
-/

open Matrix MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder NNReal
noncomputable section
namespace MO431996
variable {n : Type*} [Fintype n]

/-- Real part of the Hermitian pairing on column vectors. -/
def ip (x y : n → ℂ) : ℝ := (star x ⬝ᵥ y).re

def q (H : (Matrix n n ℂ)) (x : n → ℂ) : ℝ := ip x (H *ᵥ x)

lemma ip_comm (x y : n → ℂ) : ip x y = ip y x := by
  unfold ip
  rw [star_dotProduct]
  rfl

lemma ip_move (H : (Matrix n n ℂ)) (x y : n → ℂ) :
    ip (H *ᵥ x) y = ip x (Hᴴ *ᵥ y) := by
  unfold ip
  rw [star_mulVec, dotProduct_mulVec]

lemma ip_smul (x y : n → ℂ) (t : ℝ) : ip x (t • y) = t * ip x y := by
  rw [ip, dotProduct_smul, Complex.real_smul, Complex.mul_re]
  simp [ip]

lemma q_nn {H : (Matrix n n ℂ)} (hH : H.PosSemidef) (x : n → ℂ) : 0 ≤ q H x :=
  hH.re_dotProduct_nonneg x

lemma ip_add (u v w : n → ℂ) : ip u (v+w) = ip u v + ip u w := by
  simp [ip, dotProduct_add]

lemma q_add (H K : (Matrix n n ℂ)) (x : n → ℂ) : q (H + K) x = q H x + q K x := by
  simp [q, add_mulVec, ip_add]

lemma q_smul (t : ℝ) (H : (Matrix n n ℂ)) (x : n → ℂ) : q (t • H) x = t * q H x := by
  rw [q, smul_mulVec, ip_smul, q]

variable [DecidableEq n]

lemma q_one (x : n → ℂ) : q (1 : (Matrix n n ℂ)) x = ip x x := by simp [q]

omit [DecidableEq n] in
lemma q_mul (L H : (Matrix n n ℂ)) (x : n → ℂ) :
    q (Lᴴ * H * L) x = q H (L *ᵥ x) := by
  simp only [q, ip_move, mulVec_mulVec, mul_assoc]

omit [DecidableEq n] in
lemma q_cs {H : (Matrix n n ℂ)} (hH : H.PosSemidef) (u v : n → ℂ) :
    ip u (H *ᵥ v) ^ 2 ≤ q H u * q H v := by
  have h : ∀ a : ℝ, 0 ≤ q H v * (a*a) + (2 * ip u (H *ᵥ v)) * a + q H u := by
    intro a
    have hz := q_nn hH (u + a • v)
    have hs : ip v (H *ᵥ u) = ip u (H *ᵥ v) := by
      rw [ip_comm, ip_move, hH.isHermitian.eq]
    have hl : ∀ y, ip (u + a • v) y = ip u y + a * ip v y := by
      intro y
      rw [ip_comm, ip_add, ip_smul, ip_comm y u, ip_comm y v]
    rw [q, mulVec_add, mulVec_smul, hl, ip_add, ip_smul, ip_add, ip_smul, hs] at hz
    unfold q
    linarith
  have h' := discrim_le_zero h
  unfold discrim at h'
  nlinarith

lemma pd_mul_inv {H : (Matrix n n ℂ)} (hH : H.PosDef) : H * H⁻¹ = 1 :=
  Matrix.mul_nonsing_inv H (H.isUnit_iff_isUnit_det.mp hH.isUnit)

lemma q_inverse_cs {H : (Matrix n n ℂ)} (hH : H.PosDef) (u v : n → ℂ) :
    ip u v ^ 2 ≤ q H u * q H⁻¹ v := by
  have h := q_cs hH.posSemidef u (H⁻¹ *ᵥ v)
  unfold q at *
  rw [mulVec_mulVec, pd_mul_inv hH, one_mulVec, ip_comm (H⁻¹ *ᵥ v) v] at h
  exact h

/-- Real variable part of the argument for a single eigenvector. -/
lemma scalar_bound {t a b z m g d l : ℝ}
    (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < l)
    (he : a+b = l⁻¹) (h1 : 1 ≤ z * m)
    (h2 : t*m^2 ≤ a*(1+b))
    (hg : 1 ≤ (1+a)*g) (hd : z^2 ≤ (1+a)*d) :
    t*l ≤ t*g + d ∧ (t*g + d ≤ t*l → b = 0) := by
  have h3 : t ≤ z^2 * (a*(1+b)) := by
    calc
      t ≤ t * (z*m)^2 := by nlinarith [mul_nonneg ht.le (show 0 ≤ (z*m)^2 - 1 by nlinarith)]
      _ = z^2 * (t*m^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg z)
  have h4 : t*(1+a) ≤ (a+b)*(t+z^2) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+b by linarith)
    have h5 : 0 ≤ b*z^2*(1+b) := by positivity
    linarith [mul_nonneg ht.le (sq_nonneg b)]
  have hh : t+z^2 ≤ (1+a)*(t*g+d) := by
    linarith [mul_le_mul_of_nonneg_left hg ht.le]
  have h6 : (a+b)*l = 1 := by rw [he, inv_mul_cancel₀ hl.ne']
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < (a+b)*(1+a) by
      rw [he]
      positivity)
    calc
      (a+b)*(1+a)*(t*l) = (a+b)*l*(t*(1+a)) := by ring
      _ = t*(1+a) := by rw [h6, one_mul]
      _ ≤ _ := h4
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (add_nonneg ha hb)
  · intro hrev
    have hh' : (a+b)*(t+z^2) ≤ t*(1+a) := by
      calc
        _ ≤ (a+b)*((1+a)*(t*g+d)) := mul_le_mul_of_nonneg_left hh (add_nonneg ha hb)
        _ ≤ (a+b)*((1+a)*(t*l)) := by gcongr
        _ = (a+b)*l*(t*(1+a)) := by ring
        _ = _ := by rw [h6, one_mul]
    have h7 : t*b^2 ≤ 0 := by
      have h5 : 0 ≤ b*z^2*(1+b) := by positivity
      linarith [mul_le_mul_of_nonneg_left hh' (show 0 ≤ 1+b by linarith)]
    by_contra hne
    exact (not_lt_of_ge h7) (mul_pos ht (sq_pos_of_ne_zero hne))

omit [DecidableEq n] in
lemma q_zero_vec {H : (Matrix n n ℂ)} (h : H.PosSemidef) (x : n → ℂ) (h0 : q H x = 0) :
    H *ᵥ x = 0 := by
  apply (h.dotProduct_mulVec_zero_iff x).mp
  exact Complex.ext h0 (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg x)).2.symm

lemma q_shift (t : ℝ) (H : (Matrix n n ℂ)) (x : n → ℂ) :
    q (t • (1 : (Matrix n n ℂ)) + H) x = t * ip x x + q H x := by
  rw [q_add, q_smul, q_one]

omit [DecidableEq n] in
lemma q_star (R : (Matrix n n ℂ)) (v : n → ℂ) : q (Rᴴ * R) v = ip (R *ᵥ v) (R *ᵥ v) := by
  rw [q, ip_move R, mulVec_mulVec]

omit [DecidableEq n] in
lemma q_congr (R H : (Matrix n n ℂ)) (e : n → ℂ) : q (R * H * Rᴴ) e = q H (Rᴴ *ᵥ e) := by
  simpa only [conjTranspose_conjTranspose] using q_mul Rᴴ H e

lemma energy_cs {R V : (Matrix n n ℂ)} {v e : n → ℂ} (hV : V.PosDef)
    (hr : R *ᵥ v = e) (u : n → ℂ) :
    ip e u ^ 2 ≤ q V v * q (R * V⁻¹ * Rᴴ) u := by
  rw [← hr, ip_move, q_congr]
  exact q_inverse_cs hV v (Rᴴ *ᵥ u)

omit [Fintype n] in
lemma q_shift_def {t : ℝ} (ht : 0 < t) {X : (Matrix n n ℂ)} (hX : X.PosSemidef) :
    (t • (1 : (Matrix n n ℂ)) + X).PosDef :=
  (PosDef.one.smul ht).add_posSemidef hX

/-- The diagonal comparison in an eigenbasis of R (tI + Y)⁻¹ Rᴴ. -/
lemma diag_comparison {C Y L R D V W G T : (Matrix n n ℂ)} {t l : ℝ} {e : n → ℂ}
    (ht : 0 < t) (hC : C.PosSemidef) (hY : Y.PosSemidef)
    (hL : L.IsHermitian) (hR : R = L * C) (hD : D = L * C * L)
    (hC2 : C*C = Rᴴ * R + Y)
    (hV : V = t • (1 : (Matrix n n ℂ)) + Rᴴ * R) (hW : W = t • (1 : (Matrix n n ℂ)) + Y)
    (hG : G = R * V⁻¹ * Rᴴ) (hT : T = R * W⁻¹ * Rᴴ)
    (he : ip e e = 1) (hev : T *ᵥ e = l • e) :
    t * q T e ≤ t * q G e + q (Dᴴ * G * D) e ∧
    (t * q G e + q (Dᴴ * G * D) e ≤ t * q T e → (Y * Rᴴ) *ᵥ e = 0) := by
  have pv : V.PosDef := hV.symm ▸ q_shift_def ht (posSemidef_conjTranspose_mul_self R)
  have pw : W.PosDef := hW.symm ▸ q_shift_def ht hY
  have pg : G.PosSemidef := hG.symm ▸ pv.posSemidef.inv.mul_mul_conjTranspose_same R
  have hte : q T e = l := by rw [q, hev, ip_smul, he, mul_one]
  rw [q_mul, hte]
  by_cases hl : 0 < l
  · let v := l⁻¹ • (W⁻¹ *ᵥ (Rᴴ *ᵥ e))
    have hr : R *ᵥ v = e := by
      dsimp only [v]
      rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec, ← hT, hev,
        inv_smul_smul₀ hl.ne']
    have hw : W *ᵥ v = l⁻¹ • (Rᴴ *ᵥ e) := by
      dsimp only [v]
      rw [mulVec_smul, mulVec_mulVec, pd_mul_inv pw, one_mulVec]
    have hx : q (Rᴴ * R) v = 1 := by rw [q_star, hr, he]
    have hv : q V v = 1 + t * ip v v := by rw [hV, q_shift, hx, add_comm]
    have heq : t * ip v v + q Y v = l⁻¹ := by
      rw [← q_shift, ← hW, q, hw, ip_smul, ← ip_move, hr, he, mul_one]
    have hc : q (C*C) v = 1 + q Y v := by rw [hC2, q_add, hx]
    have h1 : 1 ≤ q D e * q C v := by
      have h := q_cs hC (L *ᵥ e) v
      rw [ip_move, hL.eq, mulVec_mulVec, ← hR, hr, he, one_pow,
        ← q_mul, hL.eq, ← hD] at h
      exact h
    have h2 : t * q C v ^ 2 ≤ (t * ip v v) * (1 + q Y v) := by
      have h := q_cs (PosSemidef.one (n := n) (R := ℂ)) v (C *ᵥ v)
      rw [one_mulVec, q_one, q_one, ip_move C, hC.isHermitian.eq,
        mulVec_mulVec, ← q, ← q, hc] at h
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h ht.le
    have hg := energy_cs pv hr e
    rw [he, one_pow, hv, ← hG] at hg
    have hd := energy_cs pv hr (D *ᵥ e)
    rw [hv, ← hG] at hd
    have hn : 0 ≤ ip v v := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).1
    obtain ⟨hle,hzero⟩ := scalar_bound ht (mul_nonneg ht.le hn) (q_nn hY v) hl heq h1 h2 hg hd
    refine ⟨hle, fun hrev => ?_⟩
    have hz : Y *ᵥ v = 0 := q_zero_vec hY v (hzero hrev)
    have hve : Rᴴ *ᵥ e = l • (t • v) := by
      rw [hW, add_mulVec, smul_mulVec, one_mulVec, hz, add_zero] at hw
      rw [hw, smul_inv_smul₀ hl.ne']
    rw [← mulVec_mulVec, hve, mulVec_smul, mulVec_smul, hz, smul_zero, smul_zero]
  · refine ⟨(mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hl)).trans
      (add_nonneg (mul_nonneg ht.le (q_nn pg e)) (q_nn pg _)), fun _ => ?_⟩
    rw [hT, q_congr] at hte
    have hn : Rᴴ *ᵥ e = 0 := by
      by_contra hne
      have hpos : 0 < q W⁻¹ (Rᴴ *ᵥ e) := pw.inv.re_dotProduct_pos hne
      exact hl (hte ▸ hpos)
    rw [← mulVec_mulVec, hn, mulVec_zero]

omit [DecidableEq n] in
/-- Real trace as a sum of real quadratic forms over the columns of a unitary. -/
lemma q_col (H U : (Matrix n n ℂ)) (j : n) : q H (U.col j) = ((Uᴴ * H * U) j j).re := by
  rw [mul_assoc]
  simp only [q, ip, mul_apply, conjTranspose_apply, mulVec, dotProduct, Matrix.col, Pi.star_apply, transpose_apply]

lemma column_unit (U : Matrix.unitaryGroup n ℂ) (j : n) :
    ip ((U : (Matrix n n ℂ)).col j) ((U : (Matrix n n ℂ)).col j) = 1 := by
  have hu : (U : (Matrix n n ℂ))ᴴ * (U : (Matrix n n ℂ)) = 1 := U.property.1
  rw [← q_one, q_col, mul_one, hu, one_apply_eq, Complex.one_re]

lemma sum_diag (H : (Matrix n n ℂ)) (U : Matrix.unitaryGroup n ℂ) :
    H.trace.re = ∑ i, q H ((U : (Matrix n n ℂ)).col i) := by
  have hu : (U : (Matrix n n ℂ)) * (U : (Matrix n n ℂ))ᴴ = 1 := U.property.2
  have hs : ((U : (Matrix n n ℂ))ᴴ * H * (U : (Matrix n n ℂ))).trace = H.trace := by
    rw [trace_mul_cycle, hu, one_mul]
  simp only [q_col]
  conv_lhs => rw [← hs]
  rw [trace, Complex.re_sum]
  rfl

theorem sum_trace {T H Z : (Matrix n n ℂ)} {t : ℝ} (hT : T.IsHermitian)
    (h : ∀ (e : n → ℂ) (l : ℝ), ip e e = 1 → T *ᵥ e = l • e →
      t * q T e ≤ q H e ∧ (q H e ≤ t * q T e → Z *ᵥ e = 0)) :
    t * T.trace.re ≤ H.trace.re ∧ (H.trace.re ≤ t * T.trace.re → Z = 0) := by
  let U : (Matrix n n ℂ) := hT.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := hT.eigenvectorUnitary.property.2
  have he (i : n) := h (U.col i) (hT.eigenvalues i)
    (column_unit hT.eigenvectorUnitary i) (hT.mulVec_eigenvectorBasis i)
  have hh : ∀ i ∈ Finset.univ, t * q T (U.col i) ≤ q H (U.col i) :=
    fun i _ => (he i).1
  rw [sum_diag T hT.eigenvectorUnitary, sum_diag H hT.eigenvectorUnitary, Finset.mul_sum]
  have hl := Finset.sum_le_sum hh
  refine ⟨hl, fun hr => ?_⟩
  have hz := (Finset.sum_eq_sum_iff_of_le hh).mp (le_antisymm hl hr)
  have hf : Z * U = 0 := by
    ext i j
    have hc := (he j).2 (hz j (Finset.mem_univ j)).ge
    exact congrFun hc i
  calc
    Z = Z * (U * Uᴴ) := by rw [hu, mul_one]
    _ = 0 := by rw [← mul_assoc, hf, zero_mul]

omit [DecidableEq n] in
lemma cycle_gram (R H : (Matrix n n ℂ)) : (R * H * Rᴴ).trace = (Rᴴ * R * H).trace :=
  Matrix.trace_mul_cycle _ _ _

omit [DecidableEq n] in
lemma trace_sandwich {R D A G : (Matrix n n ℂ)} (hD : D * Dᴴ = R * A * Rᴴ) :
    (Dᴴ * G * D).trace = (Rᴴ * G * R * A).trace := by
  calc
    _ = (D * Dᴴ * G).trace := trace_mul_cycle _ _ _
    _ = (R * A * Rᴴ * G).trace := by rw [hD]
    _ = ((R*A) * (Rᴴ * G)).trace := by rw [mul_assoc]
    _ = _ := by rw [trace_mul_comm, mul_assoc (Rᴴ * G)]

lemma rearrange_trace {t : ℝ} {A B X V : (Matrix n n ℂ)}
    (hAB : A+B = 1) (hv : V = t • (1 : (Matrix n n ℂ)) + X) (pv : V.PosDef) :
    t * (X * V⁻¹).trace.re + (X * V⁻¹ * X * A).trace.re =
    (X*A).trace.re + t * (X * V⁻¹ * B).trace.re := by
  have h1 : X * V⁻¹ * X = X - t • (X * V⁻¹) := by
    have h2 : X * V⁻¹ * V = X := by
      rw [mul_assoc, nonsing_inv_mul _ (V.isUnit_iff_isUnit_det.mp pv.isUnit), mul_one]
    have h3 : X * V⁻¹ * (t • (1 : (Matrix n n ℂ)) + X) = X := by rw [← hv, h2]
    rw [mul_add, Matrix.mul_smul, mul_one, add_comm] at h3
    exact eq_sub_of_add_eq h3
  have h2 : (X * V⁻¹ * A).trace.re + (X * V⁻¹ * B).trace.re =
      (X * V⁻¹).trace.re := by
    rw [← Complex.add_re, ← trace_add, ← mul_add, hAB, mul_one]
  rw [h1, sub_mul, Matrix.smul_mul, trace_sub, trace_smul, Complex.sub_re, Complex.smul_re,
    smul_eq_mul, ← h2]
  ring

/-- Trace estimate for the two resolvents, allowing noninvertible inputs. -/
theorem resolvent_trace {A B C X Y : (Matrix n n ℂ)} {t : ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (hY : Y.PosSemidef) (hAB : A+B = 1)
    (hX : X = C * A * C) (hsum : C*C = X+Y) (ht : 0 < t) :
    t * (X * (t • (1 : (Matrix n n ℂ)) + Y)⁻¹).trace.re ≤
      (X * A).trace.re + t * (X * (t • (1 : (Matrix n n ℂ)) + X)⁻¹ * B).trace.re ∧
    ((X * A).trace.re + t * (X * (t • (1 : (Matrix n n ℂ)) + X)⁻¹ * B).trace.re ≤
     t * (X * (t • (1 : (Matrix n n ℂ)) + Y)⁻¹).trace.re → Y * X = 0) := by
  let L := CFC.sqrt A
  let R := L * C
  let D := L * C * L
  let V := t • (1 : (Matrix n n ℂ)) + X
  let W := t • (1 : (Matrix n n ℂ)) + Y
  let G := R * V⁻¹ * Rᴴ
  let T := R * W⁻¹ * Rᴴ
  have hL : L.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hL2 : L * L = A := CFC.sqrt_mul_sqrt_self A (nonneg_iff_posSemidef.mpr hA)
  have hgram : Rᴴ * R = X := by
    dsimp only [R]
    rw [conjTranspose_mul, hC.isHermitian.eq, hL.eq, mul_assoc, ← mul_assoc L L,
      hL2, hX, mul_assoc]
  have hd : D * Dᴴ = R * A * Rᴴ := by
    change (R * L) * (R * L)ᴴ = _
    rw [conjTranspose_mul, hL.eq, mul_assoc, ← mul_assoc L L, hL2]
    simp only [mul_assoc]
  have hv : V.PosDef := q_shift_def ht (hgram ▸ posSemidef_conjTranspose_mul_self R)
  have hw : W.PosDef := q_shift_def ht hY
  have hT : T.IsHermitian := (hw.posSemidef.inv.mul_mul_conjTranspose_same R).isHermitian
  have h : t * T.trace.re ≤ (t • G + Dᴴ * G * D).trace.re ∧
      ((t • G + Dᴴ * G * D).trace.re ≤ t * T.trace.re → Y * Rᴴ = 0) := by
    refine sum_trace hT ?_
    intro e l he hev
    rw [q_add, q_smul]
    exact diag_comparison ht hC hY hL rfl rfl (by rw [hgram, hsum]) (by rw [hgram])
      rfl rfl rfl he hev
  have hprod : Rᴴ * G * R * A = X * V⁻¹ * X * A := by
    dsimp only [G]
    rw [← hgram]
    simp only [mul_assoc]
  have hG : G.trace = (X * V⁻¹).trace := by rw [← hgram]; exact cycle_gram R _
  have hT' : T.trace = (X * W⁻¹).trace := by rw [← hgram]; exact cycle_gram R _
  rw [hT', trace_add, Complex.add_re, trace_smul, Complex.smul_re, smul_eq_mul,
    hG, trace_sandwich hd, hprod, rearrange_trace hAB rfl hv] at h
  refine ⟨h.1, fun he => ?_⟩
  rw [← hgram, ← mul_assoc, h.2 he, zero_mul]

def trMap (X B : (Matrix n n ℂ)) : (Matrix n n ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((Matrix.traceLinearMap n ℝ ℂ).comp
    ((LinearMap.mulRight ℝ B).comp (LinearMap.mulLeft ℝ X))).toContinuousLinearMap

lemma trMap_apply (X B H : (Matrix n n ℂ)) : trMap X B H = (X * H * B).trace.re := rfl

lemma kernel_repr {X : (Matrix n n ℂ)} (hX : 0 ≤ X) {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : 0 < t) :
    cfcₙ (Real.rpowIntegrand₀₁ s t) X =
      t^s • (t⁻¹ • (1 : (Matrix n n ℂ)) - (t • (1 : (Matrix n n ℂ)) + X)⁻¹) := by
  have hc : ContinuousOn (Real.rpowIntegrand₀₁ s t) (quasispectrum ℝ X) :=
    (Real.continuousOn_rpowIntegrand₀₁_Ici hs ht).mono (by grind)
  rw [cfcₙ_eq_cfc hc Real.rpowIntegrand₀₁_zero_right]
  have hn : ∀ r ∈ spectrum ℝ X, t+r ≠ 0 := by grind
  have hh : ContinuousOn (fun z : ℝ => (t+z)⁻¹) (spectrum ℝ X) :=
    (continuousOn_const.add continuousOn_id).inv₀ hn
  unfold Real.rpowIntegrand₀₁
  rw [cfc_const_mul .., cfc_sub (fun _ : ℝ => t⁻¹) (fun z : ℝ => (t+z)⁻¹) X,
    cfc_const .., cfc_inv _ _ hn .., cfc_const_add .., cfc_id' ..,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    ← Matrix.nonsing_inv_eq_ringInverse]

theorem integrate_eq {X Y : (Matrix n n ℂ)} (hX : 0 ≤ X) (hY : 0 ≤ Y) {s : ℝ} (hs : s ∈ Ioo 0 1)
    {F G : (Matrix n n ℂ) →L[ℝ] ℝ}
    (h : ∀ t : ℝ, 0 < t →
     F (t⁻¹ • (1 : (Matrix n n ℂ)) - (t • (1 : (Matrix n n ℂ)) + X)⁻¹) ≤
     G (t⁻¹ • (1 : (Matrix n n ℂ)) - (t • (1 : (Matrix n n ℂ)) + Y)⁻¹)) :
    F (X ^ s) ≤ G (Y ^ s) ∧
    (G (Y ^ s) ≤ F (X ^ s) → ∃ t : ℝ, 0 < t ∧
      G (t⁻¹ • (1 : (Matrix n n ℂ)) - (t • (1 : (Matrix n n ℂ)) + Y)⁻¹) ≤
      F (t⁻¹ • (1 : (Matrix n n ℂ)) - (t • (1 : (Matrix n n ℂ)) + X)⁻¹)) := by
  by_cases htriv : (1 : (Matrix n n ℂ)) = 0
  · have hz : ∀ x : (Matrix n n ℂ), x = 0 := fun x => by
      simpa only [one_mul, zero_mul] using congrArg (fun y => y * x) htriv
    rw [hz (X ^ s), hz (Y ^ s), map_zero, map_zero]
    refine ⟨le_rfl, fun _ => ⟨1, zero_lt_one, ?_⟩⟩
    rw [hz ((1 : ℝ)⁻¹ • (1 : (Matrix n n ℂ)) - ((1 : ℝ) • (1 : (Matrix n n ℂ)) + X)⁻¹),
      hz ((1 : ℝ)⁻¹ • (1 : (Matrix n n ℂ)) - ((1 : ℝ) • (1 : (Matrix n n ℂ)) + Y)⁻¹), map_zero, map_zero]
  let p : ℝ≥0 := ⟨s, hs.1.le⟩
  have hp : p ∈ Ioo 0 1 := ⟨hs.1,hs.2⟩
  obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁ (Matrix n n ℂ) hp
  obtain ⟨iX, eX⟩ := hμ X hX
  obtain ⟨iY, eY⟩ := hμ Y hY
  have hn : μ.restrict (Ioi 0) ≠ 0 := by
    intro hz
    have ho := (hμ 1 (show (0 : (Matrix n n ℂ)) ≤ 1 from zero_le_one)).2
    rw [CFC.nnrpow_eq_rpow hp.1, CFC.one_rpow, hz, integral_zero_measure] at ho
    exact htriv ho
  have : (ae (μ.restrict (Ioi 0))).NeBot := ae_neBot.mpr hn
  let f (t : ℝ) := F (cfcₙ (Real.rpowIntegrand₀₁ s t) X)
  let g (t : ℝ) := G (cfcₙ (Real.rpowIntegrand₀₁ s t) Y)
  have hle : f ≤ᵐ[μ.restrict (Ioi 0)] g := by
    filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    dsimp only [f, g]
    rw [kernel_repr hX hs ht, kernel_repr hY hs ht, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h t ht) (Real.rpow_nonneg (le_of_lt ht) s)
  have hf : Integrable f (μ.restrict (Ioi 0)) := F.integrable_comp iX
  have hg : Integrable g (μ.restrict (Ioi 0)) := G.integrable_comp iY
  have fi : F (X ^ s) = ∫ t in Ioi 0, f t ∂μ := by
    change F (X ^ (p : ℝ)) = _
    rw [← CFC.nnrpow_eq_rpow (a := X) hp.1, eX, ← F.integral_comp_comm iX]
    rfl
  have gi : G (Y ^ s) = ∫ t in Ioi 0, g t ∂μ := by
    change G (Y ^ (p : ℝ)) = _
    rw [← CFC.nnrpow_eq_rpow (a := Y) hp.1, eY, ← G.integral_comp_comm iY]
    rfl
  rw [fi,gi]
  have hfg := integral_mono_ae hf hg hle
  refine ⟨hfg, fun hrev => ?_⟩
  have he := (integral_eq_iff_of_ae_le hf hg hle).mp (le_antisymm hfg hrev)
  obtain ⟨t,hte,ht⟩ := (he.and (ae_restrict_mem (μ := μ) measurableSet_Ioi)).exists
  refine ⟨t, ht, ?_⟩
  dsimp only [f, g] at hte
  rw [kernel_repr hX hs ht, kernel_repr hY hs ht, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hte
  exact (mul_left_cancel₀ (Real.rpow_pos_of_pos ht s).ne' hte).ge

lemma pow_plus {X : (Matrix n n ℂ)} (hX : 0 ≤ X) {s : ℝ} (hs : 0 < s) :
    X ^ (1 + s) = X * X ^ s := by
  let p : ℝ≥0 := ⟨s, hs.le⟩
  have hp : 0 < p := hs
  have he : (1 + s) = ((1 + p : ℝ≥0) : ℝ) := by rfl
  rw [he, ← CFC.nnrpow_eq_rpow (show 0 < 1+p by positivity), CFC.nnrpow_add zero_lt_one hp,
    CFC.nnrpow_one X hX, CFC.nnrpow_eq_rpow hp]
  rfl

lemma kernel_le {X A B C Y : (Matrix n n ℂ)} (hA : A.PosSemidef) (hC : C.PosSemidef)
    (hY : Y.PosSemidef) (hAB : A+B=1) (hX : X = C * A * C)
    (hsum : C*C = X+Y) {t : ℝ} (ht : 0 < t) :
    trMap X B (t⁻¹ • (1 : (Matrix n n ℂ)) - (t • (1 : (Matrix n n ℂ)) + X)⁻¹) ≤
    trMap X 1 (t⁻¹ • (1 : (Matrix n n ℂ)) - (t • (1 : (Matrix n n ℂ)) + Y)⁻¹) ∧
    (trMap X 1 (t⁻¹ • (1 : (Matrix n n ℂ)) - (t • (1 : (Matrix n n ℂ)) + Y)⁻¹) ≤
     trMap X B (t⁻¹ • (1 : (Matrix n n ℂ)) - (t • (1 : (Matrix n n ℂ)) + X)⁻¹) → Y * X = 0) := by
  have hr := resolvent_trace hA hC hY hAB hX hsum ht
  have hab : (X*A).trace.re + (X*B).trace.re = X.trace.re := by
    rw [← Complex.add_re, ← trace_add, ← mul_add, hAB, mul_one]
  simp only [trMap_apply, mul_sub, sub_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
    trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul]
  constructor
  · apply le_of_mul_le_mul_left _ ht
    simp only [mul_sub, ← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne', one_mul]
    linarith [hr.1]
  · intro hrev
    apply hr.2
    have hm := mul_le_mul_of_nonneg_left hrev ht.le
    simp only [mul_sub, ← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne', one_mul] at hm
    linarith

omit [DecidableEq n] in
lemma psd_sandwich {C X : (Matrix n n ℂ)} (hC : C.PosSemidef) (hX : X.PosSemidef) :
    (C * X * C).PosSemidef := by
  simpa only [hC.isHermitian.eq] using hX.mul_mul_conjTranspose_same C

omit [DecidableEq n] in
lemma real_trace {P Q : (Matrix n n ℂ)} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (P*Q).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (P*Q).trace = _
  rw [← trace_conjTranspose, conjTranspose_mul, hP.eq, hQ.eq, trace_mul_comm]

lemma right_zero {X Y : (Matrix n n ℂ)} {s : ℝ} (hY : Y.PosSemidef) (hs : s ∈ Ioo 0 1)
    (hxy : X * Y = 0) : ((Y ^ s) * X).trace.re ≤ 0 := by
  have hy : 0 ≤ Y := nonneg_iff_posSemidef.mpr hY
  have hz : ∀ t : ℝ, 0 < t →
      trMap X 1 (t⁻¹ • (1 : (Matrix n n ℂ)) - (t • (1 : (Matrix n n ℂ)) + Y)⁻¹) ≤
      (0 : (Matrix n n ℂ) →L[ℝ] ℝ) (t⁻¹ • (1 : (Matrix n n ℂ)) - (t • (1 : (Matrix n n ℂ)) + Y)⁻¹) := by
    intro t ht
    let W := t • (1 : (Matrix n n ℂ)) + Y
    have hw : W.PosDef := q_shift_def ht hY
    have hm : X * W = t • X := by
      dsimp [W]
      rw [mul_add, Matrix.mul_smul, mul_one, hxy, add_zero]
    have hxi : X * W⁻¹ = t⁻¹ • X := by
      calc
        _ = (t⁻¹ • (X * W)) * W⁻¹ := by rw [hm, inv_smul_smul₀ ht.ne']
        _ = _ := by rw [Matrix.smul_mul, mul_assoc, pd_mul_inv hw, mul_one]
    rw [trMap_apply, mul_one, mul_sub, Matrix.mul_smul, mul_one, hxi, sub_self, trace_zero]
    exact le_rfl
  have hf := (integrate_eq hy hy hs hz).1
  rw [trMap_apply, mul_one, trace_mul_comm] at hf
  exact hf

lemma psd_product {P Q : (Matrix n n ℂ)} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P*Q).trace.re := by
  let L := CFC.sqrt P
  have hL : L.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hL2 : L * L = P := CFC.sqrt_mul_sqrt_self P (nonneg_iff_posSemidef.mpr hP)
  have ht := (psd_sandwich hL hQ).trace_nonneg
  rw [trace_mul_cycle, hL2] at ht
  exact (Complex.nonneg_iff.mp ht).1

/-- The noncommutative trace inequality asked in MathOverflow 431996.
The inequality on complex numbers includes equality of the imaginary parts. -/
theorem comparison_iff {A B C : (Matrix n n ℂ)} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC : C.PosSemidef) (hAB : A+B=1) {s : ℝ} (hs : 0<s) (hs' : s<1) :
    ((C*A*C) ^ (1+s) * B).trace ≤ ((C*B*C)^s * (C*A*C)).trace ∧
    (((C*A*C) ^ (1+s) * B).trace = ((C*B*C)^s * (C*A*C)).trace ↔
      (C*A*C) * (C*B*C) = 0) := by
  let X := C*A*C
  let Y := C*B*C
  have px : X.PosSemidef := psd_sandwich hC hA
  have py : Y.PosSemidef := psd_sandwich hC hB
  have hx : 0 ≤ X := nonneg_iff_posSemidef.mpr px
  have hy : 0 ≤ Y := nonneg_iff_posSemidef.mpr py
  have hsxy : C*C = X+Y := by
    dsimp only [X,Y]
    rw [← add_mul, ← mul_add, hAB, mul_one]
  have hsI : s ∈ Ioo 0 1 := ⟨hs, hs'⟩
  have kr (t : ℝ) (ht : 0 < t) := kernel_le (X := X) hA hC py hAB rfl hsxy ht
  obtain ⟨h,he⟩ := integrate_eq hx hy hsI (F := trMap X B) (G := trMap X 1)
    (fun t ht => (kr t ht).1)
  rw [trMap_apply, trMap_apply, mul_one, ← pow_plus hx hs, trace_mul_comm X (Y^s)] at h he
  have hx' : (X ^ (1+s)).IsHermitian :=
    (nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian
  have hy' : (Y ^ s).IsHermitian :=
    (nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian
  have him := (real_trace hx' hB.isHermitian).trans (real_trace hy' px.isHermitian).symm
  refine ⟨Complex.le_def.mpr ⟨h, him⟩, ?_⟩
  constructor
  · intro heq
    obtain ⟨t,ht,hr⟩ := he (congrArg Complex.re heq).ge
    have hz := (kr t ht).2 hr
    have hz' := congrArg Matrix.conjTranspose hz
    rw [conjTranspose_mul, px.isHermitian.eq, py.isHermitian.eq, conjTranspose_zero] at hz'
    exact hz'
  · intro hz
    have h0 := right_zero py hsI (show X*Y = 0 from hz)
    have hn := psd_product (P := X ^ (1+s)) (nonneg_iff_posSemidef.mp CFC.rpow_nonneg) hB
    exact Complex.ext (le_antisymm h (h0.trans hn)) him

/-- Inequality as posed. -/
theorem mo431996 {A B C : (Matrix n n ℂ)} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC : C.PosSemidef) (hAB : A+B=1) {s : ℝ} (hs : 0<s) (hs' : s<1) :
    ((C*A*C) ^ (1+s) * B).trace ≤ ((C*B*C)^s * (C*A*C)).trace := by
  exact (comparison_iff hA hB hC hAB hs hs').1

/-- Equality occurs exactly when the two sandwiched matrices have orthogonal supports. -/
theorem mo431996_equality {A B C : (Matrix n n ℂ)} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC : C.PosSemidef) (hAB : A+B=1) {s : ℝ} (hs : 0<s) (hs' : s<1) :
    ((C*A*C) ^ (1+s) * B).trace = ((C*B*C)^s * (C*A*C)).trace ↔
      (C*A*C) * (C*B*C) = 0 :=
  (comparison_iff hA hB hC hAB hs hs').2

end MO431996

theorem OMA.solution : type_of% @OMA.S_mo_431996.main := by
  intro n A B C s hA hB hC hAB hs hs1
  exact MO431996.mo431996 hA hB hC hAB hs hs1
