import OMAStatements.S_mo_160534
import Mathlib
open OMA.S_mo_160534 Set
private lemma two {g : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (dg : Differentiable ℝ g) (dd : Differentiable ℝ (deriv g))
    (ha : g a = 0) (hb : g b = 0)
    (hz : ∀ x ∈ Icc a b, deriv (deriv g) x = 0) : ∀ x ∈ Icc a b, g x = 0 := by
  have constant (f : ℝ → ℝ) (d : Differentiable ℝ f)
      (z : ∀ x ∈ Icc a b, deriv f x = 0) :=
    constant_of_has_deriv_right_zero d.continuous.continuousOn fun y hy =>
      (z y (mem_Icc_of_Ico hy)) ▸ (d y).hasDerivAt.hasDerivWithinAt
  obtain ⟨c, hc, h0⟩ := exists_deriv_eq_zero ab dg.continuous.continuousOn (ha.trans hb.symm)
  have hd := constant _ dd hz
  rw [hd c (Ioo_subset_Icc_self hc)] at h0
  simpa [ha] using constant g dg (fun y hy => (hd y hy).trans h0)

private lemma noHingedZero {h : ℝ} (hh : 0 < h) : ¬ eigen h (fun _ => 0) (hinged h) 0 := by
  rintro ⟨f, hf, ⟨ha,hb,h2a,h2b⟩, ⟨x,hx,hn⟩, eq⟩
  have ab : -h < h := by linarith
  have d (n : ℕ) (hn : n < 4) := ContDiff.differentiable_iteratedDeriv n hf (by exact_mod_cast hn)
  have z := two (g := iteratedDeriv 2 f) ab (d 2 (by decide)) (by simpa [iteratedDeriv_succ] using d 3 (by decide)) h2a h2b (by intro y hy; simpa [iteratedDeriv_succ] using eq y hy)
  exact hn (two ab (by simpa using d 0 (by decide)) (by simpa [iteratedDeriv_succ] using d 1 (by decide)) ha hb (by simpa [iteratedDeriv_succ] using z) x hx)

theorem OMA.solution : type_of% @OMA.S_mo_160534.main :=
  ⟨fun h hh => ⟨⟨fun _ => 1, contDiff_const, fun n hn => by interval_cases n <;> simp [iteratedDeriv_succ],
    ⟨0, ⟨by linarith, by linarith⟩, by norm_num⟩, fun x _ => by simp [iteratedDeriv_succ]⟩, noHingedZero hh⟩,
   _, fun _ => 1, fun _ => rfl, fun _ => rfl, noHingedZero Real.pi_pos, Real.sin, Real.contDiff_sin,
   by simp [hinged, iteratedDeriv_succ], ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩,
   fun x _ => by simp [iteratedDeriv_succ]⟩

