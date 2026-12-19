import Target

private lemma hasFDerivAt_proj4 (i : Fin 4) (x : Fin 4 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ => y i) (ContinuousLinearMap.proj (R := ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt

private def gradCLM (d0 d1 d2 d3 : ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  d0 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) +
  d1 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) +
  d2 • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) +
  d3 • ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4)

private lemma gradCLM_apply (d0 d1 d2 d3 : ℝ) (v : Fin 4 → ℝ) :
    gradCLM d0 d1 d2 d3 v = d0 * v 0 + d1 * v 1 + d2 * v 2 + d3 * v 3 := by
  simp [gradCLM]

private lemma hasFDerivAt_div_helper {f g : (Fin 4 → ℝ) → ℝ} {f' g' : (Fin 4 → ℝ) →L[ℝ] ℝ}
    {x : Fin 4 → ℝ} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y)
      ((g x)⁻¹ • f' + f x • (-((g x ^ 2)⁻¹ • g'))) x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) (-((g x ^ 2)⁻¹ • g')) x := by
    have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(g x ^ 2)⁻¹) (g x) := hasDerivAt_inv hg0
    simpa [Function.comp_def] using h1.comp_hasFDerivAt x hg
  have hmul := hf.mul hinv
  have heq : (fun y => f y / g y) = (fun y => f y * (g y)⁻¹) := by
    funext y; exact div_eq_mul_inv (f y) (g y)
  rw [heq]
  convert hmul using 1
  ext v
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_hamiltonian92BC (a4 a3 a2 a0 : ℝ) (x : Fin 4 → ℝ) (hz : x 1 ≠ 0) :
    HasFDerivAt
      (fun y : Fin 4 → ℝ =>
        (2 * y 2 * y 3 + y 0 * (y 3) ^ 2) / 2 +
          (-(y 0 ^ 3) + 2 * y 0 * y 1 + a4 * (y 0 ^ 2 - y 1) - a3 * y 0 + a2 - a0 / y 1))
      (gradCLM
        ((x 3) ^ 2 / 2 - 3 * (x 0) ^ 2 + 2 * x 1 + 2 * a4 * x 0 - a3)
        (2 * x 0 - a4 + a0 / (x 1) ^ 2)
        (x 3)
        (x 2 + x 0 * x 3))
      x := by
  have h0 := hasFDerivAt_proj4 0 x
  have h1 := hasFDerivAt_proj4 1 x
  have h2 := hasFDerivAt_proj4 2 x
  have h3 := hasFDerivAt_proj4 3 x
  have hkin := hasFDerivAt_div_helper
    (((((hasFDerivAt_const (2 : ℝ) x).mul h2).mul h3).add (h0.mul (h3.pow 2))))
    (hasFDerivAt_const (2 : ℝ) x) (by norm_num)
  have hpot := ((((((h0.pow 3).neg.add (((hasFDerivAt_const (2 : ℝ) x).mul h0).mul h1)).add
      ((hasFDerivAt_const a4 x).mul ((h0.pow 2).sub h1))).sub
      ((hasFDerivAt_const a3 x).mul h0)).add (hasFDerivAt_const a2 x)).sub
      (hasFDerivAt_div_helper (hasFDerivAt_const a0 x) h1 hz))
  have hH := hkin.add hpot
  convert hH using 1
  ext v
  simp only [gradCLM_apply, add_apply, sub_apply,
    neg_apply, smul_apply, zero_apply,
    ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  field_simp [hz]
  ring

private lemma hasFDerivAt_firstIntegral92BC (a4 a3 a1 a0 : ℝ) (x : Fin 4 → ℝ) (hz : x 1 ≠ 0) :
    HasFDerivAt
      (fun y : Fin 4 → ℝ =>
        (-((y 2) ^ 2) - 2 * y 0 * y 2 * y 3 + (y 1 - (y 0) ^ 2) * (y 3) ^ 2) / 2 -
          (y 1 ^ 2 - y 0 ^ 2 * y 1 + a4 * y 0 * y 1 - a3 * y 1 + a1 - (a0 * y 0) / y 1))
      (gradCLM
        (-x 2 * x 3 - x 0 * (x 3) ^ 2 + 2 * x 0 * x 1 - a4 * x 1 + a0 / x 1)
        ((x 3) ^ 2 / 2 - 2 * x 1 + (x 0) ^ 2 - a4 * x 0 + a3 - a0 * x 0 / (x 1) ^ 2)
        (-x 2 - x 0 * x 3)
        (-x 0 * x 2 + (x 1 - (x 0) ^ 2) * x 3))
      x := by
  have h0 := hasFDerivAt_proj4 0 x
  have h1 := hasFDerivAt_proj4 1 x
  have h2 := hasFDerivAt_proj4 2 x
  have h3 := hasFDerivAt_proj4 3 x
  have hkin := hasFDerivAt_div_helper
    (((((h2.pow 2).neg.sub ((((hasFDerivAt_const (2 : ℝ) x).mul h0).mul h2).mul h3)).add
      ((h1.sub (h0.pow 2)).mul (h3.pow 2)))))
    (hasFDerivAt_const (2 : ℝ) x) (by norm_num)
  have hpot := ((((((h1.pow 2).sub ((h0.pow 2).mul h1)).add
      (((hasFDerivAt_const a4 x).mul h0).mul h1)).sub
      ((hasFDerivAt_const a3 x).mul h1)).add (hasFDerivAt_const a1 x)).sub
      (hasFDerivAt_div_helper ((hasFDerivAt_const a0 x).mul h0) h1 hz))
  have hF := hkin.sub hpot
  convert hF using 1
  ext v
  simp only [gradCLM_apply, add_apply, sub_apply,
    neg_apply, smul_apply, zero_apply,
    ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  field_simp [hz]
  ring

private lemma eval_sepPoly92BC (a4 a3 a2 a1 a0 h f lam : ℝ) :
    (Polynomial.C h * Polynomial.X ^ 2 - Polynomial.C f * Polynomial.X -
      (Polynomial.X ^ 5 + Polynomial.C a4 * Polynomial.X ^ 4 +
        Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C a2 * Polynomial.X ^ 2 +
        Polynomial.C a1 * Polynomial.X + Polynomial.C a0)).eval lam =
      h * lam ^ 2 - f * lam -
        (lam ^ 5 + a4 * lam ^ 4 + a3 * lam ^ 3 + a2 * lam ^ 2 + a1 * lam + a0) := by
  simp [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]

private lemma deriv_eval_sepPoly92BC (a4 a3 a2 a1 a0 h f lam : ℝ) :
    (Polynomial.C h * Polynomial.X ^ 2 - Polynomial.C f * Polynomial.X -
      (Polynomial.X ^ 5 + Polynomial.C a4 * Polynomial.X ^ 4 +
        Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C a2 * Polynomial.X ^ 2 +
        Polynomial.C a1 * Polynomial.X + Polynomial.C a0)).derivative.eval lam =
      2 * h * lam - f -
        (5 * lam ^ 4 + 4 * a4 * lam ^ 3 + 3 * a3 * lam ^ 2 + 2 * a2 * lam + a1) := by
  simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_pow, Polynomial.derivative_X,
    zero_mul, zero_add, mul_one, Nat.cast_ofNat, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_zero]
  ring

private lemma exists_neg_root_cubic (b2 b1 b0 : ℝ) (hb0 : 0 < b0) :
    ∃ t : ℝ, t < 0 ∧ t ^ 3 + b2 * t ^ 2 + b1 * t + b0 = 0 := by
  let g : ℝ → ℝ := fun t => t ^ 3 + b2 * t ^ 2 + b1 * t + b0
  have hcont : Continuous g := by fun_prop
  set M : ℝ := |b2| + |b1| + b0 + 1
  have hM1 : 1 ≤ M := by
    have : 0 ≤ |b2| := abs_nonneg b2
    have : 0 ≤ |b1| := abs_nonneg b1
    linarith
  have hMpos : 0 < M := by linarith
  have hg_neg : g (-M) < 0 := by
    dsimp [g]
    have h1 : b2 * (-M) ^ 2 ≤ |b2| * M ^ 2 := by
      have : b2 ≤ |b2| := le_abs_self b2
      nlinarith
    have h2 : b1 * (-M) ≤ |b1| * M := by
      have : -b1 ≤ |b1| := neg_le_abs b1
      nlinarith
    have hM2 : M ≤ M ^ 2 := by nlinarith [hM1]
    have h3 : |b1| * M ≤ |b1| * M ^ 2 := mul_le_mul_of_nonneg_left hM2 (abs_nonneg b1)
    have h4 : b0 ≤ b0 * M ^ 2 := by nlinarith [hM1, hb0]
    have h5 : (|b2| + |b1| + b0) * M ^ 2 < M ^ 3 := by
      have hlt : |b2| + |b1| + b0 < M := by linarith
      nlinarith
    nlinarith
  have hg_pos : 0 < g 0 := by
    dsimp [g]; linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (g (-M)) (g 0) := ⟨le_of_lt hg_neg, le_of_lt hg_pos⟩
  have hsub := intermediate_value_Icc (by linarith : -M ≤ 0) hcont.continuousOn
  rcases hsub hmem with ⟨t, ⟨_, ht_le⟩, hgt⟩
  have ht_ne : t ≠ 0 := by
    intro h0
    rw [h0] at hgt
    dsimp [g] at hgt
    linarith
  exact ⟨t, lt_of_le_of_ne ht_le ht_ne, hgt⟩

private lemma forward_case_nonzero_p (a4 a3 a2 a1 a0 h f w z p1 p2 a b l1 l2 : ℝ)
    (hl1_ne : l1 ≠ 0) (hl2_ne : l2 ≠ 0)
    (hw_l : w = -(l1 + l2)) (hz_l : z = l1 * l2)
    (hH : (2 * p1 * p2 + w * p2 ^ 2) / 2 +
      (-(w ^ 3) + 2 * w * z + a4 * (w ^ 2 - z) - a3 * w + a2 - a0 / z) = h)
    (hF : (-(p1 ^ 2) - 2 * w * p1 * p2 + (z - w ^ 2) * p2 ^ 2) / 2 -
      (z ^ 2 - w ^ 2 * z + a4 * w * z - a3 * z + a1 - (a0 * w) / z) = f)
    (hw_eq : a * (p2 ^ 2 / 2 - 3 * w ^ 2 + 2 * z + 2 * a4 * w - a3) +
      b * (-p1 * p2 - w * p2 ^ 2 + 2 * w * z - a4 * z + a0 / z) = 0)
    (hp1_eq : a * p2 + b * (-p1 - w * p2) = 0)
    (hb_ne : b ≠ 0) (hl : a + b * l1 = 0) :
    (h * l1 ^ 2 - f * l1 -
        (l1 ^ 5 + a4 * l1 ^ 4 + a3 * l1 ^ 3 + a2 * l1 ^ 2 + a1 * l1 + a0) = 0) ∧
    (2 * h * l1 - f -
        (5 * l1 ^ 4 + 4 * a4 * l1 ^ 3 + 3 * a3 * l1 ^ 2 + 2 * a2 * l1 + a1) = 0) := by
  have ha_eq : a = -b * l1 := by linarith only [hl]
  have hp_rel : p1 = l2 * p2 := by
    have h1 : b * (l2 * p2 - p1) = 0 := by
      rw [ha_eq, hw_l] at hp1_eq
      linear_combination hp1_eq
    have h2 : l2 * p2 - p1 = 0 := (mul_eq_zero.mp h1).resolve_left hb_ne
    linarith only [h2]
  have hw_red : -l1 * (p2 ^ 2 / 2 - 3 * w ^ 2 + 2 * z + 2 * a4 * w - a3) +
      (-p1 * p2 - w * p2 ^ 2 + 2 * w * z - a4 * z + a0 / z) = 0 := by
    have h1 : b * (-l1 * (p2 ^ 2 / 2 - 3 * w ^ 2 + 2 * z + 2 * a4 * w - a3) +
        (-p1 * p2 - w * p2 ^ 2 + 2 * w * z - a4 * z + a0 / z)) = 0 := by
      rw [ha_eq] at hw_eq
      linear_combination hw_eq
    exact (mul_eq_zero.mp h1).resolve_left hb_ne
  constructor
  · rw [← hH, ← hF, hw_l, hz_l, hp_rel]
    field_simp [hl1_ne, hl2_ne]
    ring
  · have hident :
        2 * h * l1 - f - (5 * l1 ^ 4 + 4 * a4 * l1 ^ 3 + 3 * a3 * l1 ^ 2 + 2 * a2 * l1 + a1) =
        -(l1 - l2) * (-l1 * (p2 ^ 2 / 2 - 3 * w ^ 2 + 2 * z + 2 * a4 * w - a3) +
          (-p1 * p2 - w * p2 ^ 2 + 2 * w * z - a4 * z + a0 / z)) := by
      rw [← hH, ← hF, hw_l, hz_l, hp_rel]
      field_simp [hl1_ne, hl2_ne]
      ring
    rw [hident, hw_red, mul_zero]

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro a4 a3 a2 a1 a0 ha0 _ h f
  constructor
  · rintro ⟨x, hz, hdisc, hH, hF, a, b, hab, hlin⟩
    have hfH := (hasFDerivAt_hamiltonian92BC a4 a3 a2 a0 x hz).fderiv
    have hfF := (hasFDerivAt_firstIntegral92BC a4 a3 a1 a0 x hz).fderiv
    have hcomp : ∀ v : Fin 4 → ℝ,
        a * (gradCLM
          ((x 3) ^ 2 / 2 - 3 * (x 0) ^ 2 + 2 * x 1 + 2 * a4 * x 0 - a3)
          (2 * x 0 - a4 + a0 / (x 1) ^ 2)
          (x 3)
          (x 2 + x 0 * x 3) v) +
        b * (gradCLM
          (-x 2 * x 3 - x 0 * (x 3) ^ 2 + 2 * x 0 * x 1 - a4 * x 1 + a0 / x 1)
          ((x 3) ^ 2 / 2 - 2 * x 1 + (x 0) ^ 2 - a4 * x 0 + a3 - a0 * x 0 / (x 1) ^ 2)
          (-x 2 - x 0 * x 3)
          (-x 0 * x 2 + (x 1 - (x 0) ^ 2) * x 3) v) = 0 := by
      intro v
      have hv := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L v) hlin
      simpa [hfH, hfF, smul_eq_mul] using hv
    have hw_eq : a * ((x 3) ^ 2 / 2 - 3 * (x 0) ^ 2 + 2 * x 1 + 2 * a4 * x 0 - a3) +
        b * (-x 2 * x 3 - x 0 * (x 3) ^ 2 + 2 * x 0 * x 1 - a4 * x 1 + a0 / x 1) = 0 := by
      have := hcomp (Pi.single 0 1)
      simpa [gradCLM_apply] using this
    have hz_eq : a * (2 * x 0 - a4 + a0 / (x 1) ^ 2) +
        b * ((x 3) ^ 2 / 2 - 2 * x 1 + (x 0) ^ 2 - a4 * x 0 + a3 - a0 * x 0 / (x 1) ^ 2) = 0 := by
      have := hcomp (Pi.single 1 1)
      simpa [gradCLM_apply] using this
    have hp1_eq : a * (x 3) + b * (-x 2 - x 0 * x 3) = 0 := by
      have := hcomp (Pi.single 2 1)
      simpa [gradCLM_apply] using this
    have hp2_eq : a * (x 2 + x 0 * x 3) + b * (-x 0 * x 2 + (x 1 - (x 0) ^ 2) * x 3) = 0 := by
      have := hcomp (Pi.single 3 1)
      simpa [gradCLM_apply] using this
    set s := Real.sqrt ((x 0) ^ 2 - 4 * x 1) with hs_def
    have hs2 : s ^ 2 = (x 0) ^ 2 - 4 * x 1 := Real.sq_sqrt hdisc
    set l1 := (-x 0 + s) / 2 with hl1_def
    set l2 := (-x 0 - s) / 2 with hl2_def
    have hw_l : x 0 = -(l1 + l2) := by
      rw [hl1_def, hl2_def]; ring
    have hz_l : x 1 = l1 * l2 := by
      rw [hl1_def, hl2_def]
      nlinarith [hs2]
    have hl1_ne : l1 ≠ 0 := by
      intro h0; apply hz; rw [hz_l, h0, zero_mul]
    have hl2_ne : l2 ≠ 0 := by
      intro h0; apply hz; rw [hz_l, h0, mul_zero]
    by_cases hp : x 2 = 0 ∧ x 3 = 0
    · rcases hp with ⟨hp1, hp2⟩
      have hPl1 : h * l1 ^ 2 - f * l1 -
          (l1 ^ 5 + a4 * l1 ^ 4 + a3 * l1 ^ 3 + a2 * l1 ^ 2 + a1 * l1 + a0) = 0 := by
        rw [← hH, ← hF, hw_l, hz_l, hp1, hp2]
        field_simp [hl1_ne, hl2_ne]
        ring
      have hPl2 : h * l2 ^ 2 - f * l2 -
          (l2 ^ 5 + a4 * l2 ^ 4 + a3 * l2 ^ 3 + a2 * l2 ^ 2 + a1 * l2 + a0) = 0 := by
        rw [← hH, ← hF, hw_l, hz_l, hp1, hp2]
        field_simp [hl1_ne, hl2_ne]
        ring
      have hdet :
          (-3 * (x 0) ^ 2 + 2 * x 1 + 2 * a4 * x 0 - a3) *
            (-2 * x 1 + (x 0) ^ 2 - a4 * x 0 + a3 - a0 * x 0 / (x 1) ^ 2) -
          (2 * x 0 - a4 + a0 / (x 1) ^ 2) *
            (2 * x 0 * x 1 - a4 * x 1 + a0 / x 1) = 0 := by
        rw [hp1, hp2] at hw_eq
        rw [hp2] at hz_eq
        rcases hab with ha | hb
        · have h1 : a * ((-3 * (x 0) ^ 2 + 2 * x 1 + 2 * a4 * x 0 - a3) *
              (-2 * x 1 + (x 0) ^ 2 - a4 * x 0 + a3 - a0 * x 0 / (x 1) ^ 2) -
            (2 * x 0 - a4 + a0 / (x 1) ^ 2) *
              (2 * x 0 * x 1 - a4 * x 1 + a0 / x 1)) = 0 := by
            linear_combination
              (-2 * x 1 + (x 0) ^ 2 - a4 * x 0 + a3 - a0 * x 0 / (x 1) ^ 2) * hw_eq -
              (2 * x 0 * x 1 - a4 * x 1 + a0 / x 1) * hz_eq
          exact (mul_eq_zero.mp h1).resolve_left ha
        · have h1 : b * ((-3 * (x 0) ^ 2 + 2 * x 1 + 2 * a4 * x 0 - a3) *
              (-2 * x 1 + (x 0) ^ 2 - a4 * x 0 + a3 - a0 * x 0 / (x 1) ^ 2) -
            (2 * x 0 - a4 + a0 / (x 1) ^ 2) *
              (2 * x 0 * x 1 - a4 * x 1 + a0 / x 1)) = 0 := by
            linear_combination
              (-3 * (x 0) ^ 2 + 2 * x 1 + 2 * a4 * x 0 - a3) * hz_eq -
              (2 * x 0 - a4 + a0 / (x 1) ^ 2) * hw_eq
          exact (mul_eq_zero.mp h1).resolve_left hb
      have hprod :
          (2 * h * l1 - f - (5 * l1 ^ 4 + 4 * a4 * l1 ^ 3 + 3 * a3 * l1 ^ 2 + 2 * a2 * l1 + a1)) *
          (2 * h * l2 - f - (5 * l2 ^ 4 + 4 * a4 * l2 ^ 3 + 3 * a3 * l2 ^ 2 + 2 * a2 * l2 + a1)) = 0 := by
        have hident :
            (2 * h * l1 - f - (5 * l1 ^ 4 + 4 * a4 * l1 ^ 3 + 3 * a3 * l1 ^ 2 + 2 * a2 * l1 + a1)) *
            (2 * h * l2 - f - (5 * l2 ^ 4 + 4 * a4 * l2 ^ 3 + 3 * a3 * l2 ^ 2 + 2 * a2 * l2 + a1)) =
            l1 * l2 * (l1 - l2) ^ 2 *
              ((-3 * (x 0) ^ 2 + 2 * x 1 + 2 * a4 * x 0 - a3) *
                (-2 * x 1 + (x 0) ^ 2 - a4 * x 0 + a3 - a0 * x 0 / (x 1) ^ 2) -
              (2 * x 0 - a4 + a0 / (x 1) ^ 2) *
                (2 * x 0 * x 1 - a4 * x 1 + a0 / x 1)) := by
          rw [← hH, ← hF, hw_l, hz_l, hp1, hp2]
          field_simp [hl1_ne, hl2_ne]
          ring
        rw [hident, hdet, mul_zero]
      rcases mul_eq_zero.mp hprod with hd1 | hd2
      · exact ⟨l1, by rw [eval_sepPoly92BC]; exact hPl1, by rw [deriv_eval_sepPoly92BC]; exact hd1⟩
      · exact ⟨l2, by rw [eval_sepPoly92BC]; exact hPl2, by rw [deriv_eval_sepPoly92BC]; exact hd2⟩
    · have hdet_p : (a + b * l1) * (a + b * l2) = 0 := by
        have hident1 : x 2 * ((a + b * l1) * (a + b * l2)) = 0 := by
          have hcomb :
              (a * x 0 + b * (x 1 - (x 0) ^ 2)) * (a * x 3 + b * (-x 2 - x 0 * x 3)) -
              (a - b * x 0) * (a * (x 2 + x 0 * x 3) + b * (-x 0 * x 2 + (x 1 - (x 0) ^ 2) * x 3)) = 0 := by
            rw [hp1_eq, hp2_eq]; ring
          have hrew :
              (a * x 0 + b * (x 1 - (x 0) ^ 2)) * (a * x 3 + b * (-x 2 - x 0 * x 3)) -
              (a - b * x 0) * (a * (x 2 + x 0 * x 3) + b * (-x 0 * x 2 + (x 1 - (x 0) ^ 2) * x 3)) =
              -x 2 * ((a + b * l1) * (a + b * l2)) := by
            rw [hw_l, hz_l]; ring
          linarith only [hcomb, hrew]
        have hident2 : x 3 * ((a + b * l1) * (a + b * l2)) = 0 := by
          have hcomb :
              (a - b * x 0) * (a * x 3 + b * (-x 2 - x 0 * x 3)) +
              b * (a * (x 2 + x 0 * x 3) + b * (-x 0 * x 2 + (x 1 - (x 0) ^ 2) * x 3)) = 0 := by
            rw [hp1_eq, hp2_eq]; ring
          have hrew :
              (a - b * x 0) * (a * x 3 + b * (-x 2 - x 0 * x 3)) +
              b * (a * (x 2 + x 0 * x 3) + b * (-x 0 * x 2 + (x 1 - (x 0) ^ 2) * x 3)) =
              x 3 * ((a + b * l1) * (a + b * l2)) := by
            rw [hw_l, hz_l]; ring
          linarith only [hcomb, hrew]
        by_cases hx2 : x 2 = 0
        · have hx3 : x 3 ≠ 0 := fun h3 => hp ⟨hx2, h3⟩
          exact (mul_eq_zero.mp hident2).resolve_left hx3
        · exact (mul_eq_zero.mp hident1).resolve_left hx2
      have hb_ne : b ≠ 0 := by
        intro hb0
        rw [hb0] at hdet_p
        have ha2 : a * a = 0 := by linear_combination hdet_p
        have ha0' : a = 0 := mul_self_eq_zero.mp ha2
        rcases hab with ha | hb
        · exact ha ha0'
        · exact hb hb0
      rcases mul_eq_zero.mp hdet_p with hl | hl
      · have ⟨h1, h2⟩ := forward_case_nonzero_p a4 a3 a2 a1 a0 h f (x 0) (x 1) (x 2) (x 3)
          a b l1 l2 hl1_ne hl2_ne hw_l hz_l hH hF hw_eq hp1_eq hb_ne hl
        exact ⟨l1, by rw [eval_sepPoly92BC]; exact h1, by rw [deriv_eval_sepPoly92BC]; exact h2⟩
      · have hw_l' : x 0 = -(l2 + l1) := by linarith only [hw_l]
        have hz_l' : x 1 = l2 * l1 := by linarith only [hz_l, mul_comm l1 l2]
        have ⟨h1, h2⟩ := forward_case_nonzero_p a4 a3 a2 a1 a0 h f (x 0) (x 1) (x 2) (x 3)
          a b l2 l1 hl2_ne hl1_ne hw_l' hz_l' hH hF hw_eq hp1_eq hb_ne hl
        exact ⟨l2, by rw [eval_sepPoly92BC]; exact h1, by rw [deriv_eval_sepPoly92BC]; exact h2⟩
  · rintro ⟨r, hPr, hdPr⟩
    rw [eval_sepPoly92BC] at hPr
    rw [deriv_eval_sepPoly92BC] at hdPr
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0] at hPr
      linarith only [hPr, ha0]
    have hb0 : 0 < a0 / r ^ 2 := div_pos ha0 (sq_pos_of_ne_zero hr0)
    rcases exists_neg_root_cubic (2 * r + a4) (3 * r ^ 2 + 2 * a4 * r + a3) (a0 / r ^ 2) hb0 with
      ⟨l2, hl2_neg, hQ⟩
    have hl2_ne : l2 ≠ 0 := ne_of_lt hl2_neg
    have hQ' : a0 + a3 * l2 * r ^ 2 + a4 * l2 ^ 2 * r ^ 2 + 2 * a4 * l2 * r ^ 3 +
        l2 ^ 3 * r ^ 2 + 2 * l2 ^ 2 * r ^ 3 + 3 * l2 * r ^ 4 = 0 := by
      have h1 : r ^ 2 * (l2 ^ 3 + (2 * r + a4) * l2 ^ 2 + (3 * r ^ 2 + 2 * a4 * r + a3) * l2 +
          a0 / r ^ 2) = 0 := by rw [hQ, mul_zero]
      field_simp [hr0] at h1
      linarith only [h1]
    refine ⟨![-(r + l2), r * l2, 0, 0], ?_, ?_, ?_, ?_, -r, 1, Or.inr one_ne_zero, ?_⟩
    · simp [hr0, hl2_ne]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have : (-(r + l2)) ^ 2 - 4 * (r * l2) = (r - l2) ^ 2 := by ring
      rw [this]
      exact sq_nonneg (r - l2)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_div, zero_add]
      have hmul : r ^ 2 * l2 * ((-((-(r + l2)) ^ 3) + 2 * -(r + l2) * (r * l2) +
            a4 * ((-(r + l2)) ^ 2 - r * l2) - a3 * -(r + l2) + a2 - a0 / (r * l2)) - h) = 0 := by
        field_simp [hr0, hl2_ne]
        linear_combination (l2 - r) * hQ' - l2 * r * hdPr + l2 * hPr
      have hrl : r ^ 2 * l2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr0) hl2_ne
      have hsol := (mul_eq_zero.mp hmul).resolve_left hrl
      linarith only [hsol]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, zero_pow (by norm_num : 2 ≠ 0), neg_zero, sub_zero, add_zero,
        zero_div, zero_sub]
      have hmul : r * l2 * (-((r * l2) ^ 2 - (-(r + l2)) ^ 2 * (r * l2) +
            a4 * -(r + l2) * (r * l2) - a3 * (r * l2) + a1 - a0 * -(r + l2) / (r * l2)) - f) = 0 := by
        field_simp [hr0, hl2_ne]
        linear_combination (l2 - r) * hQ' + 2 * l2 * hPr - l2 * r * hdPr
      have hrl : r * l2 ≠ 0 := mul_ne_zero hr0 hl2_ne
      have hsol := (mul_eq_zero.mp hmul).resolve_left hrl
      linarith only [hsol]
    · have hz' : (![-(r + l2), r * l2, 0, 0] : Fin 4 → ℝ) 1 ≠ 0 := by simp [hr0, hl2_ne]
      have hfH := (hasFDerivAt_hamiltonian92BC a4 a3 a2 a0 ![-(r + l2), r * l2, 0, 0] hz').fderiv
      have hfF := (hasFDerivAt_firstIntegral92BC a4 a3 a1 a0 ![-(r + l2), r * l2, 0, 0] hz').fderiv
      rw [hfH, hfF]
      ext v
      simp only [add_apply, smul_apply, zero_apply, gradCLM_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), neg_zero, sub_zero, add_zero,
        zero_div, zero_sub, zero_add]
      field_simp [hr0, hl2_ne]
      linear_combination (r * l2 * v 0 + l2 * v 1) * hQ'
