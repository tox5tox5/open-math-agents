import OMAReductions.R_ABC_abc_variants_quality_R1

-- Reduction ABC.abc.variants.quality.R1.H2.R2 of step ABC.abc.variants.quality.R1.H2
-- Credit: @tox5tox5

/-!
# The quality step from Ellenberg's quartic family

The step asks that for every `ε > 0` only finitely many coprime triples `a + b = c` (with
`c` and `ab` not squarefree) have `rad(abc)^(1+ε) < c`.

* `H1` (elementary, the same statement as `ABC.abc.R2.H1`): the quartic map
  `a + b = c ↦ a⁴ + b(c+a)(c²+a²) = c⁴` keeps coprimality, puts `16` in the product and
  multiplies the radical by at most `4c³`.
* `H2` (the hard part, the same statement as `ABC.abc.R2.H2`): a uniform height bound on
  exceptional quartic triples (Ellenberg, *Congruence ABC implies ABC*, arXiv:math/9909098).

Proof of `main`: an exceptional triple with `c ≥ N` has an exceptional quartic image at some
`δ > 0` (the transfer lemma below, from `ABC.abc.R2` by @perturbedmuffin), so `H2` gives
`c ≤ c⁴ ≤ M`. Hence every exceptional triple lies in the box `a, b, c ≤ max N M`.
So this step closes as soon as `ABC.abc.R2.H2` is proved.
-/

namespace OMA.R_ABC_abc_variants_quality_R1_H2_R2

/-- Ellenberg's quartic map (the statement of `ABC.abc.R2.H1`). -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    ∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧
      ({A, B, C} : Set ℕ).Pairwise Nat.Coprime ∧ A + B = C ∧
      A = a ^ 4 ∧ C = c ^ 4 ∧ 16 ∣ A * B * C ∧
      ABC.radical (A * B * C) ≤ 4 * c ^ 3 * ABC.radical (a * b * c)

/-- Height bound on exceptional quartic triples (the statement of `ABC.abc.R2.H2`). -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C →
    ({A, B, C} : Set ℕ).Pairwise Nat.Coprime → A + B = C →
    (∃ u : ℕ, A = u ^ 4) → (∃ v : ℕ, C = v ^ 4) → 16 ∣ A * B * C →
    (ABC.radical (A * B * C) : ℝ) ^ (1 + δ) < C → C ≤ M

/-- From `ABC.abc.R2` (credit @perturbedmuffin): an exceptional triple at exponent `1+ε`
has an exceptional quartic image at exponent `1+δ`. -/
lemma radical_transfer : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ c r R : ℕ, N ≤ c → 0 < c → (r : ℝ) ^ (1 + ε) < c →
      R ≤ 4 * c ^ 3 * r → (R : ℝ) ^ (1 + δ) < (c : ℝ) ^ 4 := by
  intro ε hε
  let δ := ε / (8 * (1 + ε))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he : 0 < 1 + ε := by linarith
  have hexp : (1 + ε)⁻¹ = 1 - 8 * δ := by
    dsimp [δ]
    field_simp [he.ne']
    ring
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 : ℝ) ^ δ⁻¹ + 1)
  refine ⟨δ, hd, N, ?_⟩
  intro c r R hNc hc hr hR
  have hcpos : 0 < (c : ℝ) := by exact_mod_cast hc
  have hthresh : (4 : ℝ) ^ δ⁻¹ + 1 < c := hN.trans_le (by exact_mod_cast hNc)
  have hc1 : 1 < (c : ℝ) := by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) δ⁻¹]
  have hfour : (4 : ℝ) ≤ (c : ℝ) ^ δ := by
    calc
      4 = ((4 : ℝ) ^ δ⁻¹) ^ δ := (Real.rpow_inv_rpow (by norm_num) hd.ne').symm
      _ ≤ (c : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) (by linarith) hd.le
  have hrad : (r : ℝ) ≤ (c : ℝ) ^ (1 + ε)⁻¹ := by
    have h := Real.rpow_lt_rpow (by positivity) hr (inv_pos.mpr he)
    rw [Real.rpow_rpow_inv (by positivity) he.ne'] at h
    exact h.le
  have hbound : (R : ℝ) ≤ (c : ℝ) ^ (δ + 3 + (1 + ε)⁻¹) := by
    calc
      (R : ℝ) ≤ 4 * (c : ℝ) ^ 3 * r := by exact_mod_cast hR
      _ ≤ (c : ℝ) ^ δ * (c : ℝ) ^ 3 * (c : ℝ) ^ (1 + ε)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfour (by positivity))
          hrad (by positivity) (by positivity)
      _ = (c : ℝ) ^ (δ + 3 + (1 + ε)⁻¹) := by
        rw [Real.rpow_add hcpos, Real.rpow_add hcpos]
        norm_num
  have hgap : (δ + 3 + (1 + ε)⁻¹) * (1 + δ) < 4 := by
    rw [hexp]
    nlinarith [sq_nonneg δ]
  calc
    (R : ℝ) ^ (1 + δ) ≤ ((c : ℝ) ^ (δ + 3 + (1 + ε)⁻¹)) ^ (1 + δ) :=
      Real.rpow_le_rpow (by positivity) hbound (by linarith)
    _ = (c : ℝ) ^ ((δ + 3 + (1 + ε)⁻¹) * (1 + δ)) :=
      (Real.rpow_mul hcpos.le _ _).symm
    _ < (c : ℝ) ^ (4 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hc1 hgap
    _ = (c : ℝ) ^ 4 := by norm_num

theorem main : H1 → H2 → OMA.R_ABC_abc_variants_quality_R1.H2 := by
  intro hmap hht ε hε
  obtain ⟨δ, hδ, N, hN⟩ := radical_transfer ε hε
  obtain ⟨M, hM⟩ := hht δ hδ
  apply ((Set.finite_Iic (max N M)).prod
    ((Set.finite_Iic (max N M)).prod (Set.finite_Iic (max N M)))).subset
  intro ⟨a, b, c⟩ h
  simp only [Set.mem_setOf_eq] at h
  obtain ⟨ha, hb, hc, hcop, hsum, -, -, hexc⟩ := h
  have hcK : c ≤ max N M := by
    by_cases hcN : N ≤ c
    · obtain ⟨A, B, C, hA, hB, hC, hcop', hsum', hAeq, hCeq, h16, hrad⟩ :=
        hmap a b c ha hb hc hcop hsum
      have hT := hN c (ABC.radical (a * b * c)) (ABC.radical (A * B * C)) hcN hc hexc hrad
      have hCM := hM A B C hA hB hC hcop' hsum' ⟨a, hAeq⟩ ⟨c, hCeq⟩ h16
        (hT.trans_eq (by rw [hCeq]; push_cast; ring))
      have h1 : c ≤ c ^ 4 := Nat.le_self_pow (by norm_num) c
      have h2 : c ^ 4 ≤ M := by rw [← hCeq]; exact hCM
      exact (h1.trans h2).trans (le_max_right N M)
    · exact (Nat.le_of_lt (Nat.lt_of_not_le hcN)).trans (le_max_left N M)
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

end OMA.R_ABC_abc_variants_quality_R1_H2_R2
