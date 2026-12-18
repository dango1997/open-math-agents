import OMAStatements.S_mo_294813

open scoped ENNReal NNReal Topology ProbabilityTheory
open Filter Finset MeasureTheory ProbabilityTheory Set


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private def walkSum (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  ∑ j ∈ Finset.range (n+1), X j

private theorem prefix_lp {X : ℕ → Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 μ) (n : ℕ) :
    MemLp (walkSum X n) 2 μ := memLp_finsetSum' _ (fun j _ => hX j)

-- Centered independent increments make the partial sums a martingale.
private theorem prefix_martingale {X : ℕ → Ω → ℝ} (hm : ∀ j, Measurable (X j))
    (hX : ∀ n, MemLp (X n) 2 μ) (hi : iIndepFun X μ)
    (h0 : ∀ j, μ[X j] = 0) :
    Martingale (walkSum X) (Filtration.natural X (fun j => (hm j).stronglyMeasurable)) μ := by
  let : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  let hsm : ∀ j, StronglyMeasurable (X j) := fun j => (hm j).stronglyMeasurable
  let F := Filtration.natural X hsm
  refine martingale_of_condExp_sub_eq_zero_nat ?_ (fun n => (prefix_lp hX n).integrable one_le_two) ?_
  · intro n
    unfold walkSum
    apply Finset.stronglyMeasurable_sum
    intro j hj
    have hj' : j ≤ n := by simpa using hj
    exact (Filtration.stronglyAdapted_natural hsm j).mono (F.mono hj')
  · intro n
    have he : walkSum X (n+1) - walkSum X n = X (n+1) := by
      simp [walkSum, Finset.sum_range_succ]
    rw [he]
    simpa only [h0, Pi.zero_def] using hi.condExp_natural_ae_eq_of_lt hsm (Nat.lt_succ_self n)

private theorem prefix_square_submartingale {X : ℕ → Ω → ℝ} (hm : ∀ j, Measurable (X j))
    (hX : ∀ n, MemLp (X n) 2 μ) (hi : iIndepFun X μ)
    (h0 : ∀ j, μ[X j] = 0) :
    Submartingale (fun n => walkSum X n ^ 2)
      (Filtration.natural X (fun j => (hm j).stronglyMeasurable)) μ := by
  let : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  let F := Filtration.natural X (fun j => (hm j).stronglyMeasurable)
  have hmgl := prefix_martingale hm hX hi h0
  refine ⟨fun n => (hmgl.stronglyAdapted n).pow 2, ?_, fun n => (prefix_lp hX n).integrable_sq⟩
  intro i j hij
  have hvar : 0 ≤ᵐ[μ] Var[walkSum X j; μ | F i] := by
    unfold ProbabilityTheory.condVar
    apply condExp_nonneg
    exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)
  filter_upwards [hmgl.2 i j hij, hvar,
    condVar_ae_eq_condExp_sq_sub_sq_condExp (F.le i) (prefix_lp hX j)] with x h1 h2 h3
  change walkSum X i x ^ 2 ≤ (μ[walkSum X j ^ 2 | F i]) x
  rw [h3] at h2
  simp only [Pi.sub_apply, Pi.pow_apply] at h2
  rw [h1] at h2
  exact sub_nonneg.mp (show 0 ≤ _ from h2)

private theorem prefix_second_moment {X : ℕ → Ω → ℝ}
    (hX : ∀ n, MemLp (X n) 2 μ) (hi : iIndepFun X μ)
    (h0 : ∀ j, μ[X j] = 0) (v : ℝ) (hv : ∀ j, variance (X j) μ = v) (n : ℕ) :
    (∫ x, walkSum X n x ^ 2 ∂μ) = ((n : ℝ) + 1) * v := by
  let : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  have he : μ[walkSum X n] = 0 := by
    rw [walkSum]
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum]
    · simp [h0]
    · exact fun j _ => (hX j).integrable one_le_two
  rw [← variance_of_integral_eq_zero (prefix_lp hX n).aemeasurable he, walkSum,
    IndepFun.variance_sum (fun j _ => hX j) (fun j _ k _ hjk => hi.indepFun hjk)]
  simp [hv]



private noncomputable def absWalkMax (X : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun j => |walkSum X j x|)

omit [MeasurableSpace Ω] in
private theorem absWalkMax_nonneg (X : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) :
    0 ≤ absWalkMax X n x :=
  (abs_nonneg (walkSum X 0 x)).trans (Finset.le_sup' (f := fun j => |walkSum X j x|)
    (Finset.mem_range.mpr (Nat.succ_pos n)))

private theorem absWalkMax_measurable {X : ℕ → Ω → ℝ} (hm : ∀ j, Measurable (X j)) (n : ℕ) :
    Measurable (absWalkMax X n) := by
  unfold absWalkMax
  refine measurable_range_sup'' fun j _ => ?_
  simp only [walkSum, Finset.sum_apply]
  exact (Finset.measurable_sum _ fun k _ => hm k).abs

-- Apply Doob to the square of the partial sums and integrate the tail.
private theorem absWalkMax_tail {X : ℕ → Ω → ℝ} (hm : ∀ j, Measurable (X j))
    (hX : ∀ n, MemLp (X n) 2 μ) (hi : iIndepFun X μ)
    (h0 : ∀ j, μ[X j] = 0) (v : ℝ) (hv : ∀ j, variance (X j) μ = v)
    (n : ℕ) (t : ℝ) (ht : 0 < t) :
    μ {x | t ≤ absWalkMax X n x} ≤ ENNReal.ofReal (((n:ℝ)+1) * v / t^2) := by
  let : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  let ε : ℝ≥0 := ⟨t ^ 2, sq_nonneg t⟩
  have h := maximal_ineq (prefix_square_submartingale hm hX hi h0)
    (fun i x => sq_nonneg (walkSum X i x)) (ε := ε) n
  have he : {x | (ε : ℝ) ≤ (Finset.range (n+1)).sup'
      Finset.nonempty_range_add_one (fun k => walkSum X k x ^ 2)} =
      {x | t ≤ absWalkMax X n x} := by
    ext x
    simp only [Set.mem_ofPred_eq, absWalkMax, Finset.le_sup'_iff]
    apply exists_congr
    intro k
    refine and_congr_right fun _ => ?_
    change t^2 ≤ walkSum X k x ^ 2 ↔ t ≤ |walkSum X k x|
    rw [← sq_abs (walkSum X k x), sq_le_sq₀ ht.le (abs_nonneg _)]
  simp only [Pi.pow_apply] at h
  rw [he] at h
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht)]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ht)).ne')
    (by simp)).2
  change _ * ENNReal.ofReal (ε : ℝ) ≤ _
  rw [← ENNReal.coe_nnreal_eq ε, mul_comm, ← prefix_second_moment hX hi h0 v hv n]
  exact h.trans (ENNReal.ofReal_le_ofReal
    (setIntegral_le_integral (prefix_lp hX n).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)))

private theorem expectation_of_tail [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hm : Measurable Z) (hn : ∀ x, 0 ≤ Z x) {v : ℝ} (hv : 0 ≤ v)
    (htail : ∀ t > 0, μ {x | t ≤ Z x} ≤ ENNReal.ofReal (v / t^2)) :
    (∫⁻ x, ENNReal.ofReal (Z x) ∂μ) ≤ ENNReal.ofReal (2 * Real.sqrt v + 1) := by
  let c := Real.sqrt v + 1
  have hc : 0 < c := by dsimp [c]; positivity
  rw [lintegral_eq_lintegral_meas_le μ (ae_of_all _ hn) hm.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi hc.le, lintegral_union measurableSet_Ioi
      (disjoint_left.mpr fun _ hl hr => not_lt_of_ge hl.2 hr)]
  have hsmall : (∫⁻ t in Ioc 0 c, μ {x | t ≤ Z x}) ≤ ENNReal.ofReal c :=
    (lintegral_mono (g := fun _ => 1) fun _ => prob_le_one).trans (by simp [Real.volume_Ioc])
  have hre (t : ℝ) (ht : t ∈ Ioi c) : v * t ^ (-2:ℝ) = v / t^2 := by
    rw [Real.rpow_neg (hc.le.trans ht.le), Real.rpow_two, div_eq_mul_inv]
  have hi : IntegrableOn (fun t : ℝ => v * t ^ (-2:ℝ)) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hc).const_mul v
  have hlarge : (∫⁻ t in Ioi c, μ {x | t ≤ Z x}) ≤ ENNReal.ofReal (v / c) := by
    refine (lintegral_mono_ae (g := fun t => ENNReal.ofReal (v * t ^ (-2:ℝ))) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hre t ht]
      exact htail t (hc.trans ht)
    rw [← ofReal_integral_eq_lintegral_ofReal hi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hc]
    · norm_num [Real.rpow_neg_one, div_eq_mul_inv]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hv (Real.rpow_nonneg (hc.le.trans ht.le) _)
  refine (add_le_add hsmall hlarge).trans ?_
  rw [← ENNReal.ofReal_add hc.le (div_nonneg hv hc.le)]
  apply ENNReal.ofReal_le_ofReal
  have hvc : v / c ≤ Real.sqrt v := (div_le_iff₀ hc).2 (by
    dsimp [c]; nlinarith [Real.sq_sqrt hv, Real.sqrt_nonneg v])
  dsimp [c] at *
  linarith

-- A summable sequence of integral bounds gives an integrable common envelope.
private theorem series_envelope {f : ℕ → Ω → ℝ} (hf : ∀ k, AEMeasurable (f k) μ)
    (hn : ∀ k x, 0 ≤ f k x) {b : ℕ → ℝ} (hb : Summable b)
    (hbn : ∀ k, 0 ≤ b k)
    (hle : ∀ k, (∫⁻ x, ENNReal.ofReal (f k x) ∂μ) ≤ ENNReal.ofReal (b k)) :
    ∃ G : Ω → ℝ, Integrable G μ ∧ (∀ᵐ x ∂μ, 0 ≤ G x ∧ ∀ k, f k x ≤ G x)
      ∧ (∫ x, G x ∂μ) ≤ ∑' k, b k := by
  let H : Ω → ℝ≥0∞ := fun x => ∑' k, ENNReal.ofReal (f k x)
  have hH : AEMeasurable H μ := AEMeasurable.tsum (fun k => (hf k).ennreal_ofReal)
  have hI : (∫⁻ x, H x ∂μ) ≤ ENNReal.ofReal (∑' k, b k) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hbn hb]
    change (∫⁻ x, ∑' k, ENNReal.ofReal (f k x) ∂μ) ≤ _
    rw [lintegral_tsum (fun k => (hf k).ennreal_ofReal)]
    exact ENNReal.tsum_le_tsum hle
  have hfin : (∫⁻ x, H x ∂μ) ≠ ∞ :=
    (hI.trans_lt ENNReal.ofReal_lt_top).ne
  have hTop : ∀ᵐ x ∂μ, H x ≠ ∞ := (ae_lt_top' hH hfin).mono (fun _ h => h.ne)
  have hG := (integrable_toReal_iff hH hTop).2 hfin
  refine ⟨fun x => (H x).toReal, hG, ?_, ?_⟩
  · filter_upwards [hTop] with x hx
    refine ⟨ENNReal.toReal_nonneg, fun k => ?_⟩
    have h := ENNReal.toReal_mono hx (ENNReal.le_tsum (f := fun k => ENNReal.ofReal (f k x)) k)
    simpa only [ENNReal.toReal_ofReal (hn k x)] using h
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      hG.1, lintegral_congr_ae (hTop.mono (fun x h => ENNReal.ofReal_toReal h))]
    simpa only [ENNReal.toReal_ofReal (tsum_nonneg hbn)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hI

omit [MeasurableSpace Ω] in
private theorem dyadic_address (N n : ℕ) (hn : N ≤ n) :
    ∃ k : ℕ, 2 ^ k * (N+1) ≤ n+1 ∧ n ≤ 2 ^ (k+1) * (N+1)-1 := by
  let L := N+1
  let q := (n+1)/L
  have hL : 0 < L := Nat.succ_pos N
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hL).2 (by simpa [L] using hn)
  refine ⟨Nat.log 2 q, (Nat.le_div_iff_mul_le hL).1 (Nat.pow_log_le_self 2 (by omega)), ?_⟩
  have hh := (Nat.div_lt_iff_lt_mul hL).1
    (Nat.lt_pow_succ_log_self (b := 2) (by decide) q)
  change n+1 < 2 ^ (Nat.log 2 q + 1) * (N+1) at hh
  omega

private theorem dyadic_series (v L : ℝ) (hL : 0 < L) :
    let a := 2 * Real.sqrt 2 * Real.sqrt v / Real.sqrt L
    let b := fun k : ℕ => a * (1 / Real.sqrt 2) ^ k + (1 / L) * (1 / 2) ^ k
    Summable b ∧ (∑' k, b k) = a / (1 - 1 / Real.sqrt 2) + 2 / L ∧
    ∀ k : ℕ, (2 * Real.sqrt ((2 : ℝ) ^ (k+1) * L * v) + 1) / ((2 : ℝ)^k*L) = b k := by
  dsimp only
  have ht : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]; norm_num
  have hr : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).2 ht
  have hr0 : 0 ≤ 1 / Real.sqrt 2 := by positivity
  have hb1 := (summable_geometric_of_lt_one hr0 hr).mul_left
    (2 * Real.sqrt 2 * Real.sqrt v / Real.sqrt L)
  have hb2 := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (1 / L)
  refine ⟨hb1.add hb2, ?_, ?_⟩
  · rw [hb1.tsum_add hb2, tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr,
      tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    ring
  · intro k
    have h2sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have hLsq := Real.sq_sqrt hL.le
    have hs : Real.sqrt ((2:ℝ)^k) = Real.sqrt 2 ^ k := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm k,
        pow_mul, h2sq]
    rw [pow_succ (2 : ℝ) k, Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)^k*2*L),
      Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)^k*2), Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)^k), hs,
      div_pow, div_pow]
    simp only [one_pow]
    have h2p : (Real.sqrt 2 ^ k)^2 = (2 : ℝ)^k := by
      rw [← pow_mul, mul_comm k, pow_mul, h2sq]
    rw [← h2p, ← hLsq]
    simp only [Real.sqrt_sq (Real.sqrt_nonneg L)]
    field_simp [(by positivity : (0:ℝ) < Real.sqrt L).ne',
      (by positivity : (0:ℝ) < Real.sqrt 2).ne']

-- Group indices by the dyadic scale of their denominators.
private theorem prefix_envelope {X : ℕ → Ω → ℝ} (hm : ∀ j, Measurable (X j))
    (hX : ∀ n, MemLp (X n) 2 μ) (hi : iIndepFun X μ)
    (h0 : ∀ j, μ[X j] = 0) (v : ℝ) (hv : ∀ j, variance (X j) μ = v) (N : ℕ) :
    ∃ G : Ω → ℝ, Integrable G μ ∧ (∀ᵐ x ∂μ, 0 ≤ G x ∧
      ∀ n ≥ N, |walkSum X n x| / ((n:ℝ)+1) ≤ G x) ∧
      (∫ x, G x ∂μ) ≤ (2 * Real.sqrt 2 * Real.sqrt v / Real.sqrt ((N:ℝ)+1)) /
        (1 - 1 / Real.sqrt 2) + 2 / ((N:ℝ)+1) := by
  let : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  have hv0 : 0 ≤ v := hv 0 ▸ variance_nonneg _ _
  let L := N+1
  let D : ℕ → ℕ := fun k => 2^(k+1)*L-1
  let den : ℕ → ℝ := fun k => (2:ℝ)^k * ((N:ℝ)+1)
  let f : ℕ → Ω → ℝ := fun k x => absWalkMax X (D k) x / den k
  have hD (k : ℕ) : ((D k : ℕ) : ℝ)+1 = (2:ℝ)^(k+1)*((N:ℝ)+1) := by
    have hnat : D k + 1 = 2^(k+1)*L := Nat.sub_add_cancel (Nat.succ_le_of_lt (by dsimp [L]; positivity))
    exact_mod_cast hnat
  have hden (k : ℕ) : 0 < den k := by dsimp [den]; positivity
  rcases dyadic_series v ((N:ℝ)+1) (by positivity) with ⟨hb, hbval, hbid⟩
  have hf (k : ℕ) : AEMeasurable (f k) μ := ((absWalkMax_measurable hm (D k)).div_const _).aemeasurable
  have hn (k : ℕ) (x : Ω) : 0 ≤ f k x := div_nonneg (absWalkMax_nonneg X _ _) (hden k).le
  have hle k : (∫⁻ x, ENNReal.ofReal (f k x) ∂μ) ≤ ENNReal.ofReal
      (2 * Real.sqrt 2 * Real.sqrt v / Real.sqrt ((N:ℝ)+1) * (1 / Real.sqrt 2) ^ k +
      (1 / ((N:ℝ)+1)) * (1 / 2) ^ k) := by
    dsimp only at hbid
    rw [← hbid k, ← hD k]
    change (∫⁻ x, ENNReal.ofReal (absWalkMax X (D k) x / den k) ∂μ) ≤
      ENNReal.ofReal ((2 * Real.sqrt ((((D k : ℕ):ℝ)+1)*v) + 1) / den k)
    simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (absWalkMax_nonneg X (D k) _)]
    rw [lintegral_mul_const _ (absWalkMax_measurable hm (D k)).ennreal_ofReal]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.sqrt _ + 1)]
    gcongr
    exact expectation_of_tail (absWalkMax_measurable hm (D k))
      (absWalkMax_nonneg X (D k)) (by positivity) (absWalkMax_tail hm hX hi h0 v hv (D k))
  obtain ⟨G, hG, hGbound, hGmean⟩ := series_envelope hf hn hb (fun k => by positivity) hle
  refine ⟨G, hG, ?_, hGmean.trans_eq hbval⟩
  filter_upwards [hGbound] with x hx
  refine ⟨hx.1, fun n hn' => ?_⟩
  obtain ⟨k, hk, hkn⟩ := dyadic_address N n hn'
  have hcast : den k ≤ (n:ℝ)+1 := by
    dsimp [den]
    exact_mod_cast hk
  have hmax : |walkSum X n x| ≤ absWalkMax X (D k) x :=
    Finset.le_sup' (fun j => |walkSum X j x|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  calc
    _ ≤ |walkSum X n x| / den k :=
      div_le_div_of_nonneg_left (abs_nonneg _) (hden k) hcast
    _ ≤ f k x := div_le_div_of_nonneg_right hmax (hden k).le
    _ ≤ G x := hx.2 k


open OMA.S_mo_294813 in
theorem OMA.solution : type_of% @OMA.S_mo_294813.main := by
  intro Ω mΩ μ X hm hi hid hLp0
  let : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  let c : ℝ := μ[X 0]
  let Y : ℕ → Ω → ℝ := fun n x => X n x - c
  have hX (n : ℕ) := (hid n).memLp_iff.2 hLp0
  have hYm (n : ℕ) : Measurable (Y n) := (hm n).sub_const c
  have hY (n : ℕ) : MemLp (Y n) 2 μ := (hX n).sub (memLp_const c)
  have hYi : iIndepFun Y μ := hi.comp (fun _ r => r-c) (fun _ => measurable_id.sub_const c)
  have hY0 (n : ℕ) : μ[Y n] = 0 := by
    change (∫ x, X n x - c ∂μ) = 0
    rw [integral_sub ((hX n).integrable one_le_two) (integrable_const c), (hid n).integral_eq]
    simp [c]
  let v := variance (X 0) μ
  have hYv (n : ℕ) : variance (Y n) μ = v := by
    exact (variance_sub_const (hm n).aestronglyMeasurable c).trans (hid n).variance_eq
  have heq (n : ℕ) (x : Ω) :
      sampleAverage X n x - c = walkSum Y n x / ((n:ℝ)+1) := by
    simp only [sampleAverage, walkSum, Y, Finset.sum_apply, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    change _ = (partialSum X n x - ((n:ℝ)+1)*c) / ((n:ℝ)+1)
    field_simp
  have hM (n : ℕ) : Measurable (sampleAverage X n) :=
    (Finset.measurable_sum _ fun j _ => hm j).div_const _
  have hEnv := prefix_envelope hYm hY hYi hY0 v hYv
  have hEnv' (N : ℕ) :
      ∃ G : Ω → ℝ, Integrable G μ ∧ (∀ᵐ x ∂μ, 0 ≤ G x ∧
        ∀ n ≥ N, |sampleAverage X n x - c| ≤ G x) ∧
        (∫ x, G x ∂μ) ≤ (2 * Real.sqrt 2 * Real.sqrt v / Real.sqrt ((N:ℝ)+1)) /
          (1 - 1 / Real.sqrt 2) + 2 / ((N:ℝ)+1) := by
    obtain ⟨G,hG,hGb,hGi⟩ := hEnv N
    refine ⟨G,hG,?_,hGi⟩
    filter_upwards [hGb] with x hx
    refine ⟨hx.1, fun n hn => ?_⟩
    rw [heq, abs_div, abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)+1)]
    exact hx.2 n hn
  obtain ⟨G0,hG0,hG0b,_⟩ := hEnv' 0
  have habs (x : Ω) (H : ℝ) (hh : ∀ n, |sampleAverage X n x-c| ≤ H) :
      (|allMax X x| ≤ |c| + H ∧ ∀ N, |runningMax X N x| ≤ |c| + H ∧
        runningMax X N x ≤ allMax X x) := by
    have hbounds (n : ℕ) : -( |c| + H) ≤ sampleAverage X n x ∧
        sampleAverage X n x ≤ |c| + H := by
      obtain ⟨hl, hu⟩ := abs_le.mp (hh n)
      exact ⟨by linarith [neg_abs_le c], by linarith [le_abs_self c]⟩
    have hbd : BddAbove (Set.range (fun n => sampleAverage X n x)) :=
      ⟨_, Set.forall_mem_range.2 fun n => (hbounds n).2⟩
    have hl := le_ciSup hbd
    have hu := ciSup_le (fun n => (hbounds n).2)
    refine ⟨abs_le.mpr ⟨(hbounds 0).1.trans (hl 0), hu⟩, fun N => ?_⟩
    obtain ⟨n, hn, he⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
      (fun j => sampleAverage X j x)
    change runningMax X N x = _ at he
    rw [he]
    exact ⟨abs_le.mpr (hbounds n), hl n⟩
  have hdom : Integrable (fun x => |c| + G0 x) μ := (integrable_const _).add hG0
  have hI : Integrable (allMax X) μ := by
    apply hdom.mono' ((Measurable.iSup hM).aestronglyMeasurable)
    filter_upwards [hG0b] with x hx
    exact (habs x (G0 x) fun n => hx.2 n (Nat.zero_le n)).1
  refine ⟨hI, fun N => ?_⟩
  have hRI : Integrable (runningMax X N) μ := by
    apply hdom.mono' ((measurable_range_sup'' fun n _ => hM n).aestronglyMeasurable)
    filter_upwards [hG0b] with x hx
    exact (habs x (G0 x) fun n => hx.2 n (Nat.zero_le n)).2 N |>.1
  refine ⟨hRI, ?_, ?_⟩
  · exact sub_nonneg.mpr (integral_mono_ae hRI hI (hG0b.mono fun x hx =>
      (habs x (G0 x) fun n => hx.2 n (Nat.zero_le n)).2 N |>.2))
  · obtain ⟨G,hG,hGb,hGi⟩ := hEnv' N
    have hpoint : ∀ᵐ x ∂μ, allMax X x - runningMax X N x ≤ 2 * G x := by
      filter_upwards [hGb] with x hx
      have hlo : c - G x ≤ runningMax X N x := by
        have hn := (abs_le.mp (hx.2 N le_rfl)).1
        have hN : sampleAverage X N x ≤ runningMax X N x :=
          Finset.le_sup' (fun j => sampleAverage X j x) (Finset.mem_range.mpr (Nat.lt_succ_self N))
        linarith
      have hup : allMax X x ≤ runningMax X N x + 2 * G x := by
        apply ciSup_le
        intro n
        by_cases hn : n ≤ N
        · have hn' : sampleAverage X n x ≤ runningMax X N x :=
            Finset.le_sup' (fun j => sampleAverage X j x) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
          linarith [hx.1]
        · have hn' := (abs_le.mp (hx.2 n (by omega))).2
          linarith
      linarith
    rw [← integral_sub hI hRI]
    refine (integral_mono_ae (hI.sub hRI) (hG.const_mul 2) hpoint).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hGi (by norm_num)).trans_eq ?_
    ring

