import OMAStatements.S_mo_74679

-- Euler summation with a coprimality condition (MathOverflow 74679).
-- Uses Möbius inversion and integration by parts; the absolute constant is one.

open scoped BigOperators ArithmeticFunction.Moebius
open Finset ArithmeticFunction

namespace OMAEuler

private theorem mob_indicator (q : ℕ) (hq : 0 < q) (k : ℤ) :
    (∑ d ∈ q.divisors, if (d : ℤ) ∣ k then (μ d : ℝ) else 0) =
      if Int.gcd k q = 1 then 1 else 0 := by
  have hpred (d : ℕ) (hd : d ∈ q.divisors) :
      (d : ℤ) ∣ k ↔ d ∣ Nat.gcd k.natAbs q := by
    rw [Nat.dvd_gcd_iff]
    rw [Int.natCast_dvd, and_iff_left (Nat.dvd_of_mem_divisors hd)]
  let g := Nat.gcd k.natAbs q
  have hsum : (∑ d ∈ g.divisors, μ d) = (1 : ArithmeticFunction ℤ) g := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta]
  calc
    _ = ∑ d ∈ q.divisors, if d ∣ g then (μ d : ℝ) else 0 := by
      apply sum_congr rfl
      intro d hd
      simp [hpred d hd, g]
    _ = ∑ d ∈ g.divisors, (μ d : ℝ) := by
      rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd hq.ne' (Nat.gcd_dvd_right _ _)]
    _ = _ := by
      rw [← Int.cast_sum, hsum, ArithmeticFunction.one_apply]
      have he : g = Int.gcd k (q : ℤ) := by simp [g, Int.gcd]
      simp only [he]
      split <;> simp

private theorem mob_totient (q : ℕ) (hq : 0 < q) :
    (∑ d ∈ q.divisors, (μ d : ℝ) / (d : ℝ)) = (Nat.totient q : ℝ) / q := by
  have h0 := (sum_eq_iff_sum_mul_moebius_eq
      (f := fun n => (Nat.totient n : ℝ)) (g := fun n => (n : ℝ))).mp
      (fun n _ => by exact_mod_cast Nat.sum_totient n) q hq
  have h1 : ∑ d ∈ q.divisors, (μ d : ℝ) * (q / d : ℕ) = (Nat.totient q : ℝ) := by
    rw [Nat.sum_divisorsAntidiagonal (fun x y => (μ x : ℝ) * (y : ℝ))] at h0
    exact h0
  rw [← h1, sum_div]
  apply sum_congr rfl
  intro d hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqdiv := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  have hqdiv' : ((q / d : ℕ) : ℝ) * d = q := by exact_mod_cast hqdiv
  field_simp
  rw [mul_assoc, mul_comm (d : ℝ), hqdiv']

private noncomputable def zinterval (a b : ℝ) := Finset.Ioc ⌊a⌋ ⌊b⌋

private theorem card_multiples (a b : ℝ) (hab : a ≤ b) (d : ℕ) (hd : 0 < d) :
    (↑((zinterval a b).filter (fun k : ℤ => (d : ℤ) ∣ k)).card : ℝ) =
      (↑(⌊b / (d : ℝ)⌋ : ℤ) : ℝ) - (↑(⌊a / (d : ℝ)⌋ : ℤ) : ℝ) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let e : ℤ ↪ ℤ := ⟨fun z => z * d, mul_left_injective₀ (by exact_mod_cast hd.ne')⟩
  have he : ((zinterval a b).filter (fun k : ℤ => (d : ℤ) ∣ k)) =
      (zinterval (a / d) (b / d)).map e := by
    ext x
    simp only [zinterval, mem_map, mem_filter, mem_Ioc, Int.floor_lt, Int.le_floor,
      dvd_iff_exists_eq_mul_left, e, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hh, w, rfl⟩
      exact ⟨w, ⟨(div_lt_iff₀ hdR).2 (by push_cast at hh; exact hh.1),
        (le_div_iff₀ hdR).2 (by push_cast at hh; exact hh.2)⟩, rfl⟩
    · rintro ⟨w, hh, rfl⟩
      exact ⟨⟨by push_cast; exact (div_lt_iff₀ hdR).1 hh.1,
        by push_cast; exact (le_div_iff₀ hdR).1 hh.2⟩, w, rfl⟩
  rw [he, card_map, zinterval]
  exact_mod_cast Int.card_Ioc_of_le _ _ (Int.floor_le_floor (div_le_div_of_nonneg_right hab hdR.le))

private noncomputable def countCoprime (a b : ℝ) (q : ℕ) : ℝ :=
    ↑((zinterval a b).filter (fun k : ℤ => Int.gcd k q = 1)).card

private theorem count_unfold (a b : ℝ) (q : ℕ) (hq : 0 < q) :
    countCoprime a b q = ∑ d ∈ q.divisors, (μ d : ℝ) *
        (↑((zinterval a b).filter (fun k : ℤ => (d : ℤ) ∣ k)).card : ℝ) := by
  unfold countCoprime
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp only [Nat.cast_one]
  simp_rw [← mob_indicator q hq]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
  apply sum_congr rfl
  intro k hk
  split <;> simp [*]

private theorem count_discrepancy (a b : ℝ) (hab : a ≤ b) (q : ℕ) (hq : 0 < q) :
    |countCoprime a b q - (Nat.totient q : ℝ) / q * (b-a)| ≤ (q.divisors.card : ℝ) := by
  rw [count_unfold a b q hq, ← mob_totient q hq, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ q.divisors, (1 : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hdpos := Nat.pos_of_mem_divisors hd
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      rw [card_multiples a b hab d hdpos]
      rw [show (μ d : ℝ) * (↑(⌊b / (d : ℝ)⌋ : ℤ) - ↑(⌊a / (d : ℝ)⌋ : ℤ)) -
          (μ d : ℝ) / d * (b - a) =
          (μ d : ℝ) * (↑(⌊b / (d : ℝ)⌋ : ℤ) - ↑(⌊a / (d : ℝ)⌋ : ℤ) -
            (b / d - a / d)) by ring]
      rw [abs_mul]
      have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      have habs : |↑(⌊b / (d : ℝ)⌋ : ℤ) - ↑(⌊a / (d : ℝ)⌋ : ℤ) -
            (b / d - a / d)| ≤ (1 : ℝ) := by
        have ha0 := Int.floor_le (a / (d : ℝ))
        have ha1 := Int.lt_floor_add_one (a / (d : ℝ))
        have hb0 := Int.floor_le (b / (d : ℝ))
        have hb1 := Int.lt_floor_add_one (b / (d : ℝ))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr hm) (abs_nonneg
        ((↑(⌊b / (d : ℝ)⌋ : ℤ) : ℝ) - ↑(⌊a / (d : ℝ)⌋ : ℤ) - (b / d - a / d)))]
    _ = _ := by simp

open Set MeasureTheory
open scoped Interval

private noncomputable def zcop (a b : ℝ) (q : ℕ) : Finset ℤ :=
  (zinterval a b).filter (fun k : ℤ => Int.gcd k q = 1)

private theorem mem_zcop {a b : ℝ} {q : ℕ} {k : ℤ} :
    k ∈ zcop a b q ↔ (a < (k : ℝ) ∧ (k : ℝ) ≤ b) ∧ Int.gcd k q = 1 := by
  simp only [zcop, zinterval, Finset.mem_filter, Finset.mem_Ioc, Int.floor_lt, Int.le_floor]

private theorem count_indicator {a b : ℝ} {q : ℕ} {t : ℝ} (ht : t ≤ b) (g : ℝ → ℝ) :
    (∑ k ∈ zcop a b q, (Set.Ici (k : ℝ)).indicator g t) = (countCoprime a t q) * g t := by
  have he : (zcop a b q).filter (fun (k : ℤ) => (k : ℝ) ≤ t) = zcop a t q := by
    ext k
    simp only [Finset.mem_filter, mem_zcop]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, hg⟩, hk⟩
      exact ⟨⟨ha, hk⟩, hg⟩
    · rintro ⟨⟨ha, hk⟩, hg⟩
      exact ⟨⟨⟨ha, hk.trans ht⟩, hg⟩, hk⟩
  simp only [Set.indicator_apply, Set.mem_Ici]
  rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul]
  rfl

private theorem first_ftc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) {c : ℝ} (hc : c ∈ Icc a b) :
    (∫ t in c..b, derivWithin f (Icc a b) t) = f b - f c := by
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc hc.1 le_rfl
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.2 (hf.continuousOn.mono hsub)
  · intro x hx
    have hx' : x ∈ Ioo a b := ⟨hc.1.trans_lt hx.1, hx.2⟩
    exact ((hf.differentiableOn (by norm_num) x (Ioo_subset_Icc_self hx')).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hx'.1 hx'.2)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hc.2]
    exact (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)).mono hsub

private theorem analytic_sum {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (q : ℕ) :
    (∑ k ∈ zcop a b q, f (k : ℝ)) = countCoprime a b q * f b -
      ∫ t in Icc a b, countCoprime a t q * derivWithin f (Icc a b) t := by
  let g := derivWithin f (Icc a b)
  have hg : IntegrableOn g (Icc a b) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)).integrableOn_Icc
  have hL : ∀ k ∈ zcop a b q, f (k : ℝ) = f b -
      ∫ t in Icc a b, (Ici (k : ℝ)).indicator g t := by
    intro k hk
    have hc : (k : ℝ) ∈ Icc a b := ⟨(mem_zcop.mp hk).1.1.le, (mem_zcop.mp hk).1.2⟩
    rw [setIntegral_indicator measurableSet_Ici]
    have he : Icc a b ∩ Ici (k : ℝ) = Icc (k : ℝ) b := by
      ext t
      simp only [mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hc.1.trans h.1, h.2⟩, h.1⟩⟩
    rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc.2,
      first_ftc hab hf hc]
    ring
  rw [Finset.sum_congr rfl hL, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [← integral_finsetSum]
  · exact setIntegral_congr_fun measurableSet_Icc (fun t ht => count_indicator ht.2 g)
  · exact fun k _ => hg.indicator measurableSet_Ici

private theorem weighted_integrable {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (q : ℕ) :
    IntegrableOn (fun t => countCoprime a t q * derivWithin f (Icc a b) t) (Icc a b) := by
  let g := derivWithin f (Icc a b)
  have hg : IntegrableOn g (Icc a b) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)).integrableOn_Icc
  have hs : IntegrableOn (fun t => ∑ k ∈ zcop a b q, (Ici (k : ℝ)).indicator g t) (Icc a b) :=
    integrable_finsetSum _ (fun _ _ => hg.indicator measurableSet_Ici)
  apply hs.congr_fun _ measurableSet_Icc
  exact fun t ht => count_indicator ht.2 g

private theorem smooth_sum {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    (∫ t in a..b, f t) = (b-a) * f b - ∫ t in Icc a b, (t-a) * derivWithin f (Icc a b) t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  have hu : ∀ x ∈ [[a,b]], HasDerivWithinAt (fun t : ℝ => t-a) 1 [[a,b]] x :=
    fun x _ => ((hasDerivAt_id x).sub_const a).hasDerivWithinAt
  have hv : ∀ x ∈ [[a,b]], HasDerivWithinAt f (derivWithin f (Icc a b) x) [[a,b]] x := by
    rw [uIcc_of_le hab.le]
    exact fun x hx => (hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have hvi : IntervalIntegrable (derivWithin f (Icc a b)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv
    (intervalIntegrable_const (c := (1 : ℝ))) hvi
  simp only [sub_self, zero_mul, sub_zero, one_mul] at h
  linarith


private theorem euler_coprime : ∃ C : ℝ, ∀ (a b : ℝ), a < b → ∀ f : ℝ → ℝ,
    ContDiffOn ℝ 1 f (Set.Icc a b) → ∀ q : ℕ, 0 < q →
      |(∑ k ∈ (Finset.Ioc ⌊a⌋ ⌊b⌋).filter (fun k : ℤ => Int.gcd k q = 1), f (k : ℝ)) -
        (Nat.totient q : ℝ) / q * ∫ x in a..b, f x| ≤
        C * ((Nat.divisors q).card : ℝ) *
          (sSup ((fun x => |f x|) '' Set.Icc a b) +
            ∫ x in a..b, |derivWithin f (Set.Icc a b) x|) := by
  refine ⟨1, ?_⟩
  intro a b hab f hf q hq
  let ρ : ℝ := (q.totient : ℝ) / q
  let T : ℝ := q.divisors.card
  let g := derivWithin f (Icc a b)
  let D : ℝ → ℝ := fun t => countCoprime a t q - ρ * (t-a)
  have hD (t : ℝ) (ht : t ∈ Icc a b) : |D t| ≤ T := count_discrepancy a t ht.1 q hq
  have hcont : ContinuousOn g (Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hLi : IntegrableOn (fun t => ρ * ((t-a) * g t)) (Icc a b) :=
    (continuousOn_const.mul ((continuous_id.sub continuous_const).continuousOn.mul hcont)).integrableOn_Icc
  have hDi : IntegrableOn (fun t => D t * g t) (Icc a b) := by
    convert (weighted_integrable hab hf q).sub hLi using 1
    ext t
    simp only [Pi.sub_apply]
    unfold D g
    ring
  have hTg : IntegrableOn (fun t => T * |g t|) (Icc a b) :=
    (continuousOn_const.mul hcont.abs).integrableOn_Icc
  have hJ : |∫ t in Icc a b, D t * g t| ≤ T * (∫ t in Icc a b, |g t|) := by
    rw [← integral_const_mul]
    calc
      _ ≤ (∫ t in Icc a b, |D t * g t|) := by
        simp only [← Real.norm_eq_abs]
        exact MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ _ := by
        refine integral_mono_ae hDi.abs hTg ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hD t ht) (abs_nonneg _)
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hsup : |f b| ≤ sSup ((fun x => |f x|) '' Icc a b) := by
    have hc : IsCompact ((fun x => |f x|) '' Icc a b) :=
      isCompact_Icc.image_of_continuousOn hf.continuousOn.abs
    exact le_csSup hc.bddAbove ⟨b, hb, rfl⟩
  change |(∑ k ∈ zcop a b q, f (k : ℝ)) - ρ * (∫ x in a..b, f x)| ≤ _
  rw [analytic_sum hab hf q, smooth_sum hab hf]
  have hE : (∫ t in Icc a b, D t * g t) =
      (∫ t in Icc a b, countCoprime a t q * g t) - ρ * (∫ t in Icc a b, (t-a) * g t) := by
    calc
      _ = ∫ t in Icc a b, countCoprime a t q * g t - ρ * ((t-a) * g t) := by
        apply integral_congr_ae
        filter_upwards with t
        unfold D
        ring
      _ = _ := by rw [integral_sub (weighted_integrable hab hf q) hLi, integral_const_mul]
  rw [show countCoprime a b q * f b -
      (∫ t in Icc a b, countCoprime a t q * derivWithin f (Icc a b) t) -
      ρ * ((b-a) * f b - ∫ t in Icc a b, (t-a) * derivWithin f (Icc a b) t) =
      D b * f b - (∫ t in Icc a b, D t * g t) by rw [hE]; unfold D g; ring]
  change |D b * f b - (∫ t in Icc a b, D t * g t)| ≤
    1 * T * (sSup ((fun x => |f x|) '' Icc a b) + ∫ x in a..b, |g x|)
  rw [one_mul, mul_add, intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
  exact (abs_sub _ _).trans (add_le_add (by
    rw [abs_mul]
    exact mul_le_mul (hD b hb) hsup (abs_nonneg _) (by unfold T; positivity)) hJ)

end OMAEuler

theorem OMA.solution : type_of% @OMA.S_mo_74679.main :=
  OMAEuler.euler_coprime
