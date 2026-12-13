/-
Comparator solution for `ComparatorChallenges.FermatCatalanChallenge` (see README and NOTICE).
No `#eval`, no IO, no `initialize`, no file or network access.

It proves the two statements of the challenge (formal-conjectures, `FermatCatalanConjecture.lean` at 8d74a57a,
with the import and the two attributes changed) under the same names, from OpenAI's
`OAI.NumberTheory.ABC.Effective.log_radical_bound` (openai/math, commit 0a7d702):
  * `FermatCatalanConjecture.fermat_catalan : fermatCatalanConjecture`
  * `FermatCatalanConjecture.fermat_catalan.variants.darmon_granville`
The three definitions are repeated word for word from the challenge (with their docstrings).
The bridge (namespace `FermatCatalanFromABC`) is proved in Mathlib; the only non-Mathlib input is OpenAI's
theorem. It is the classical deduction of the Fermat-Catalan conjecture from the abc conjecture (Darmon and
Granville, 1995, Section 5b), composed with OpenAI's explicit abc theorem; the explicit bound on the values is
about tow_4(134,400,002).
-/
module

public import Mathlib
public import OAI.NumberTheory.ABC.Effective.Main

/-!
# Fermat-Catalan conjecture — solution

From OpenAI's effective abc (`log_radical_bound`), via the bridge below.
-/

@[expose] public section

open scoped Function

namespace FermatCatalanConjecture

/--
The set of solutions to the Fermat-Catalan Conjecture, i.e. the
set of solutions $(a,b,c,m,n,k)$ to the equation $a^m + b^n = c^k$
where $\frac 1 m + \frac 1 n + \frac 1 k < 1$.
-/
def FermatCatalanSet' : Set (Fin 6 → ℕ) :=
    { f : Fin 6 → ℕ |
        (∀ i, 0 < f i) ∧
        (({0, 1, 2} : Set <| Fin 6).Pairwise (Nat.Coprime on f)) ∧
        (f 0) ^ (f 3) + (f 1) ^ (f 4) = (f 2) ^ (f 5) ∧
        ∑ i ∈ Finset.Icc 3 5, (1 / f i : ℝ) < 1 }

def FermatCatalanSet : Set (ℕ × ℕ × ℕ) :=
    (fun f => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) '' FermatCatalanSet'

/-- The proposition that the Fermat-Catalan Conjecture is true. -/
def fermatCatalanConjecture : Prop :=
  FermatCatalanSet.Finite

end FermatCatalanConjecture

/-! ## The bridge (proved in Mathlib; generic in the threshold `T` and the radical `r`) -/

namespace FermatCatalanFromABC

def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

lemma rad_le {n : ℕ} (hn : n ≠ 0) : rad n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)

lemma rad_pow_mul (S T U s t u : ℕ) (hS : S ≠ 0) (hT : T ≠ 0) (hU : U ≠ 0)
    (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) :
    rad (S ^ s * T ^ t * U ^ u) = rad (S * T * U) := by
  unfold rad
  rw [Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero _ hS) (pow_ne_zero _ hT)) (pow_ne_zero _ hU),
    Nat.primeFactors_mul (pow_ne_zero _ hS) (pow_ne_zero _ hT),
    Nat.primeFactors_pow _ hs, Nat.primeFactors_pow _ ht, Nat.primeFactors_pow _ hu,
    Nat.primeFactors_mul (mul_ne_zero hS hT) hU, Nat.primeFactors_mul hS hT]

/-- The shape of OpenAI's `log_radical_bound`, generic in `T` and `r`. -/
def LogRadicalBoundOf (T : ℝ → ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (T η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (r (a * b * c))

lemma log_le_div_log {A x c : ℕ} (hA : 0 < A) (hx : 0 < x) (h : A ^ x ≤ c) :
    Real.log A ≤ (1 / (x : ℝ)) * Real.log c := by
  have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hxpos : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have h1 : Real.log ((A : ℝ) ^ x) ≤ Real.log (c : ℝ) := by
    apply Real.log_le_log (pow_pos hApos x)
    exact_mod_cast h
  rw [Real.log_pow] at h1
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hxpos, mul_comm (Real.log (A : ℝ)) (x : ℝ)]
  exact h1

theorem gfe_outside_box_gen {T : ℝ → ℕ} {r : ℕ → ℕ} (hr : ∀ n, r n = n.primeFactors.prod id)
    (h : LogRadicalBoundOf T r) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {A B C x y z : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hcop : Nat.Coprime A B) (heq : A ^ x + B ^ y = C ^ z)
    (hσ : (1 : ℝ) / x + 1 / y + 1 / z ≤ 1 - η) :
    Real.log ((C ^ z : ℕ) : ℝ) < (T η : ℝ) := by
  by_contra hcon
  have hmain := h η hη0 hη1 (A ^ x) (B ^ y) (C ^ z) (pow_pos hA x) (pow_pos hB y) heq
    (Nat.Coprime.pow x y hcop) (not_lt.mp hcon)
  rw [hr] at hmain
  have hrad : (A ^ x * B ^ y * C ^ z).primeFactors.prod id ≤ A * B * C := by
    have e : (A ^ x * B ^ y * C ^ z).primeFactors.prod id = rad (A ^ x * B ^ y * C ^ z) := rfl
    rw [e, rad_pow_mul A B C x y z hA.ne' hB.ne' hC.ne' hx.ne' hy.ne' hz.ne']
    exact rad_le (Nat.mul_pos (Nat.mul_pos hA hB) hC).ne'
  have hradpos : 0 < (A ^ x * B ^ y * C ^ z).primeFactors.prod id :=
    rad_pos (A ^ x * B ^ y * C ^ z)
  have hA0 : (A : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA).ne'
  have hB0 : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
  have hC0 : (C : ℝ) ≠ 0 := (Nat.cast_pos.mpr hC).ne'
  have hlog : Real.log (((A ^ x * B ^ y * C ^ z).primeFactors.prod id : ℕ) : ℝ)
      ≤ Real.log A + Real.log B + Real.log C := by
    have h1 : Real.log (((A ^ x * B ^ y * C ^ z).primeFactors.prod id : ℕ) : ℝ)
        ≤ Real.log ((A * B * C : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hradpos) (by exact_mod_cast hrad)
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_ne_zero hA0 hB0) hC0,
      Real.log_mul hA0 hB0] at h1
    exact h1
  have hCz1 : 1 ≤ C ^ z := pow_pos hC z
  have hL0 : 0 ≤ Real.log ((C ^ z : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hCz1
  have hAx := log_le_div_log hA hx (show A ^ x ≤ C ^ z by rw [← heq]; exact Nat.le_add_right _ _)
  have hBy := log_le_div_log hB hy (show B ^ y ≤ C ^ z by rw [← heq]; exact Nat.le_add_left _ _)
  have hCz := log_le_div_log hC hz (le_refl (C ^ z))
  have hsum : Real.log A + Real.log B + Real.log C ≤ (1 - η) * Real.log ((C ^ z : ℕ) : ℝ) := by
    calc Real.log A + Real.log B + Real.log C
        ≤ 1 / (x : ℝ) * Real.log ((C ^ z : ℕ) : ℝ) + 1 / (y : ℝ) * Real.log ((C ^ z : ℕ) : ℝ)
          + 1 / (z : ℝ) * Real.log ((C ^ z : ℕ) : ℝ) := by linarith
      _ = (1 / (x : ℝ) + 1 / y + 1 / z) * Real.log ((C ^ z : ℕ) : ℝ) := by ring
      _ ≤ (1 - η) * Real.log ((C ^ z : ℕ) : ℝ) := by nlinarith [hσ, hL0]
  linarith

lemma recip_sum_le_41_42_sorted {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : (1 : ℝ) / x + 1 / y + 1 / z < 1) : (1 : ℝ) / x + 1 / y + 1 / z ≤ 41 / 42 := by
  by_contra hc
  have hc' : (41 : ℝ) / 42 < 1 / x + 1 / y + 1 / z := not_le.mp hc
  have hy : 0 < y := by omega
  have hz : 0 < z := by omega
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have hyx : (1 : ℝ) / y ≤ 1 / x := one_div_le_one_div_of_le hxr (by exact_mod_cast hxy)
  have hzy : (1 : ℝ) / z ≤ 1 / y := one_div_le_one_div_of_le hyr (by exact_mod_cast hyz)
  have hy0 : (0 : ℝ) < 1 / y := div_pos one_pos hyr
  have hz0 : (0 : ℝ) < 1 / z := div_pos one_pos hzr
  have hx3 : x ≤ 3 := by
    by_contra hx4
    have : (1 : ℝ) / x ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 4 ≤ x by omega))
    linarith
  interval_cases x
  · simp only [Nat.cast_one] at h
    linarith
  · simp only [Nat.cast_ofNat] at h hc' hyx
    have hy4 : y ≤ 4 := by
      by_contra hy5
      have : (1 : ℝ) / y ≤ 1 / 5 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 5 ≤ y by omega))
      linarith
    interval_cases y
    · simp only [Nat.cast_ofNat] at h
      linarith
    · have hz6 : z ≤ 6 := by
        by_contra hz7
        have : (1 : ℝ) / z ≤ 1 / 7 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 7 ≤ z by omega))
        simp only [Nat.cast_ofNat] at hc'
        linarith
      interval_cases z <;> norm_num at h
    · have hz4 : z ≤ 4 := by
        by_contra hz5
        have : (1 : ℝ) / z ≤ 1 / 5 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 5 ≤ z by omega))
        simp only [Nat.cast_ofNat] at hc'
        linarith
      interval_cases z
      norm_num at h
  · simp only [Nat.cast_ofNat] at h hc' hyx
    have hy3 : y ≤ 3 := by
      by_contra hy4
      have : (1 : ℝ) / y ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 4 ≤ y by omega))
      linarith
    interval_cases y
    have hz3 : z ≤ 3 := by
      by_contra hz4
      have : (1 : ℝ) / z ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 4 ≤ z by omega))
      simp only [Nat.cast_ofNat] at hc'
      linarith
    interval_cases z
    norm_num at h

lemma recip_sum_le_41_42 {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : (1 : ℝ) / x + 1 / y + 1 / z < 1) : (1 : ℝ) / x + 1 / y + 1 / z ≤ 41 / 42 := by
  have key : ∀ a b c : ℕ, 0 < a → a ≤ b → b ≤ c →
      (1 : ℝ) / a + 1 / b + 1 / c < 1 → (1 : ℝ) / a + 1 / b + 1 / c ≤ 41 / 42 :=
    fun a b c ha hab hbc hh => recip_sum_le_41_42_sorted ha hab hbc hh
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3 <;>
    first
    | linarith [key x y z hx (by omega) (by omega) (by linarith)]
    | linarith [key x z y hx (by omega) (by omega) (by linarith)]
    | linarith [key y x z hy (by omega) (by omega) (by linarith)]
    | linarith [key y z x hy (by omega) (by omega) (by linarith)]
    | linarith [key z x y hz (by omega) (by omega) (by linarith)]
    | linarith [key z y x hz (by omega) (by omega) (by linarith)]

theorem fermat_catalan_outside_box_gen {T : ℝ → ℕ} {r : ℕ → ℕ}
    (hr : ∀ n, r n = n.primeFactors.prod id) (h : LogRadicalBoundOf T r)
    {A B C x y z : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hcop : Nat.Coprime A B) (heq : A ^ x + B ^ y = C ^ z)
    (hσ : (1 : ℝ) / x + 1 / y + 1 / z < 1) :
    Real.log ((C ^ z : ℕ) : ℝ) < (T (1 / 42) : ℝ) := by
  have hs := recip_sum_le_41_42 hx hy hz hσ
  exact gfe_outside_box_gen hr h (by norm_num) (by norm_num) hA hB hC hx hy hz hcop heq
    (by linarith)

/-- A coprime solution has `C^z ≤ ⌈exp (T (1/42))⌉₊`. -/
lemma pow_le_bound {T : ℝ → ℕ} {r : ℕ → ℕ}
    (hr : ∀ n, r n = n.primeFactors.prod id) (h : LogRadicalBoundOf T r)
    {A B C x y z : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hcop : Nat.Coprime A B) (heq : A ^ x + B ^ y = C ^ z)
    (hσ : (1 : ℝ) / x + 1 / y + 1 / z < 1) :
    C ^ z ≤ ⌈Real.exp (T (1 / 42) : ℝ)⌉₊ := by
  have hfc := fermat_catalan_outside_box_gen hr h hA hB hC hx hy hz hcop heq hσ
  have hcpos : (0 : ℝ) < ((C ^ z : ℕ) : ℝ) := by exact_mod_cast pow_pos hC z
  have hlt : ((C ^ z : ℕ) : ℝ) < Real.exp (T (1 / 42) : ℝ) :=
    (Real.log_lt_iff_lt_exp hcpos).mp hfc
  exact le_of_lt (Nat.lt_ceil.mpr hlt)

theorem fermatCatalan_of_logRadicalBound {T : ℝ → ℕ} {r : ℕ → ℕ}
    (hr : ∀ n, r n = n.primeFactors.prod id) (h : LogRadicalBoundOf T r) :
    FermatCatalanConjecture.fermatCatalanConjecture := by
  unfold FermatCatalanConjecture.fermatCatalanConjecture FermatCatalanConjecture.FermatCatalanSet
  apply Set.Finite.subset ((Set.finite_Iic (a := ⌈Real.exp (T (1 / 42) : ℝ)⌉₊)).prod
    ((Set.finite_Iic (a := ⌈Real.exp (T (1 / 42) : ℝ)⌉₊)).prod
      (Set.finite_Iic (a := ⌈Real.exp (T (1 / 42) : ℝ)⌉₊))))
  rintro ⟨a, b, c⟩ ⟨f, hf, hfeq⟩
  obtain ⟨hpos, hpw, heq, hsum⟩ := hf
  have hcop : Nat.Coprime (f 0) (f 1) := hpw (x := 0) (y := 1) (by simp) (by simp) (by decide)
  have hsum' : (1 : ℝ) / (f 3 : ℝ) + 1 / (f 4 : ℝ) + 1 / (f 5 : ℝ) < 1 := by
    have hI : Finset.Icc (3 : Fin 6) 5 = {3, 4, 5} := by decide
    rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      at hsum
    linarith
  have hcB := pow_le_bound hr h (hpos 0) (hpos 1) (hpos 2) (hpos 3) (hpos 4) (hpos 5) hcop heq hsum'
  simp only [Prod.mk.injEq] at hfeq
  obtain ⟨rfl, rfl, rfl⟩ := hfeq
  simp only [Set.mem_prod, Set.mem_Iic]
  refine ⟨?_, ?_, hcB⟩ <;> omega

/-- If `a^m + a^n = a^k` with `a > 0`, then `a ≤ 2`. -/
lemma all_equal_le_two {a m n k : ℕ} (ha : 0 < a) (heq : a ^ m + a ^ n = a ^ k) : a ≤ 2 := by
  by_contra h3
  have ha3 : 3 ≤ a := by omega
  have ha1 : 1 < a := by omega
  have hm0 : 0 < a ^ m := pow_pos ha m
  have hn0 : 0 < a ^ n := pow_pos ha n
  rcases le_total m n with hmn | hnm
  · have h1 : a ^ m ≤ a ^ n := Nat.pow_le_pow_right ha hmn
    have h2 : a ^ n < a ^ k := by omega
    have h3' : a ^ k < a ^ (n + 1) := by
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left (a ^ n) ha3]
    have hk1 : n < k := (Nat.pow_lt_pow_iff_right ha1).mp h2
    have hk2 : k < n + 1 := (Nat.pow_lt_pow_iff_right ha1).mp h3'
    omega
  · have h1 : a ^ n ≤ a ^ m := Nat.pow_le_pow_right ha hnm
    have h2 : a ^ m < a ^ k := by omega
    have h3' : a ^ k < a ^ (m + 1) := by
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left (a ^ m) ha3]
    have hk1 : m < k := (Nat.pow_lt_pow_iff_right ha1).mp h2
    have hk2 : k < m + 1 := (Nat.pow_lt_pow_iff_right ha1).mp h3'
    omega

/-- Stated with projections `p.1, p.2.1, p.2.2` (no pattern match), so that this module creates no
auxiliary matcher identical to the one of the challenge's statement: Lean reuses identical matchers
within a module, and the statement of `darmon_granville` below must elaborate exactly as in the challenge. -/
theorem darmonGranville_of_logRadicalBound {T : ℝ → ℕ} {r : ℕ → ℕ}
    (hr : ∀ n, r n = n.primeFactors.prod id) (h : LogRadicalBoundOf T r)
    (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (H : (1 / m : ℝ) + 1 / n + 1 / k < 1) :
    {p : ℕ × ℕ × ℕ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 ^ m + p.2.1 ^ n = p.2.2 ^ k ∧
      ({p.1, p.2.1, p.2.2} : Set ℕ).Pairwise Nat.Coprime}.Finite := by
  apply Set.Finite.subset ((Set.finite_Iic (a := max ⌈Real.exp (T (1 / 42) : ℝ)⌉₊ 2)).prod
    ((Set.finite_Iic (a := max ⌈Real.exp (T (1 / 42) : ℝ)⌉₊ 2)).prod
      (Set.finite_Iic (a := max ⌈Real.exp (T (1 / 42) : ℝ)⌉₊ 2))))
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, heq, hpw⟩
  dsimp only at ha hb hc heq hpw
  simp only [Set.mem_prod, Set.mem_Iic]
  have hB2 : 2 ≤ max ⌈Real.exp (T (1 / 42) : ℝ)⌉₊ 2 := le_max_right _ _
  have hBc : ⌈Real.exp (T (1 / 42) : ℝ)⌉₊ ≤ max ⌈Real.exp (T (1 / 42) : ℝ)⌉₊ 2 := le_max_left _ _
  have bound_of_cop : Nat.Coprime a b →
      a ≤ max ⌈Real.exp (T (1 / 42) : ℝ)⌉₊ 2 ∧ b ≤ max ⌈Real.exp (T (1 / 42) : ℝ)⌉₊ 2 ∧
        c ≤ max ⌈Real.exp (T (1 / 42) : ℝ)⌉₊ 2 := by
    intro hcop
    have hcB := pow_le_bound hr h ha hb hc hm hn hk hcop heq H
    have hcc : c ≤ c ^ k := Nat.le_self_pow hk.ne' c
    have haa : a ≤ a ^ m := Nat.le_self_pow hm.ne' a
    have hbb : b ≤ b ^ n := Nat.le_self_pow hn.ne' b
    refine ⟨?_, ?_, ?_⟩ <;> omega
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      have h2 := all_equal_le_two ha heq
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · have hac' : Nat.Coprime a c := hpw (x := a) (y := c) (by simp) (by simp) hac
      have hdvd : a ∣ c ^ k := by
        have h1 : a ∣ a ^ m := by simpa using Nat.pow_dvd_pow a (show 1 ≤ m from hm)
        have h2 : a ∣ a ^ n := by simpa using Nat.pow_dvd_pow a (show 1 ≤ n from hn)
        rw [← heq]
        exact Nat.dvd_add h1 h2
      have ha1 : a = 1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right k hac') hdvd
      subst ha1
      exact bound_of_cop (Nat.coprime_one_left 1)
  · exact bound_of_cop (hpw (x := a) (y := b) (by simp) (by simp) hab)

end FermatCatalanFromABC

/-! ## The two statements of the challenge, proved -/

namespace FermatCatalanConjecture

/--
The **Fermat–Catalan conjecture** states that the equation
$a^m + b^n = c^k$ has only finitely many solutions $(a,b,c,m,n,k)$ with distinct triplets of values
$(a^m, b^n, c^k)$ where $a, b, c$ are positive coprime integers and $m, n, k$ are positive integers satisfying
$\frac 1 m + \frac 1 n + \frac 1 k < 1$.
-/
theorem fermat_catalan : fermatCatalanConjecture :=
  FermatCatalanFromABC.fermatCatalan_of_logRadicalBound
    (T := OAI.NumberTheory.ABC.Effective.heightThreshold) (r := OAI.NumberTheory.ABC.radical)
    (fun _ => rfl) OAI.NumberTheory.ABC.Effective.log_radical_bound

/--
By the **Darmon-Granville** theorem,
for any fixed choice of positive integers m, n and k satisfying $\frac 1 m + \frac 1 n + \frac 1 k < 1$,
only finitely many coprime triples $(a, b, c)$ solving $a^m + b^n = c^k$ exist.
-/
theorem fermat_catalan.variants.darmon_granville
    (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (H : (1 / m : ℝ) + 1 / n + 1 / k < 1) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ a^m + b^n = c^k ∧
      ({a, b, c} : Set _).Pairwise Nat.Coprime}.Finite := by
  apply Set.Finite.subset (FermatCatalanFromABC.darmonGranville_of_logRadicalBound
    (T := OAI.NumberTheory.ABC.Effective.heightThreshold) (r := OAI.NumberTheory.ABC.radical)
    (fun _ => rfl) OAI.NumberTheory.ABC.Effective.log_radical_bound m n k hm hn hk H)
  rintro ⟨a, b, c⟩ hx
  exact hx

end FermatCatalanConjecture

/-! ## The explicit form of the bound, with OpenAI's threshold -/

namespace FermatCatalanFromABC

/-- Every coprime solution of `A^x + B^y = C^z` in positive integers with `1/x + 1/y + 1/z < 1` has
`log (C^z) < heightThreshold (1/42)`, OpenAI's threshold for `η = 1/42`. -/
theorem fermat_catalan_outside_box_openai {A B C x y z : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hcop : Nat.Coprime A B) (heq : A ^ x + B ^ y = C ^ z)
    (hσ : (1 : ℝ) / x + 1 / y + 1 / z < 1) :
    Real.log ((C ^ z : ℕ) : ℝ) < (OAI.NumberTheory.ABC.Effective.heightThreshold (1 / 42) : ℝ) :=
  fermat_catalan_outside_box_gen (T := OAI.NumberTheory.ABC.Effective.heightThreshold)
    (r := OAI.NumberTheory.ABC.radical) (fun _ => rfl) OAI.NumberTheory.ABC.Effective.log_radical_bound
    hA hB hC hx hy hz hcop heq hσ

end FermatCatalanFromABC
