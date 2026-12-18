import OMAStatements.S_mo_445566

open OMA.S_mo_445566
open Set MeasureTheory
open scoped BigOperators

private abbrev Laur := AddMonoidAlgebra ℂ (Fin 2 → ℤ)

private noncomputable def sqPoly : Laur :=
  AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] 1 +
    AddMonoidAlgebra.single ![0, 1] 1 + AddMonoidAlgebra.single ![1, 1] 1

private theorem eval_add (x : Fin 2 → ℂˣ) (f g : Laur) :
    evalLaurent x (f + g) = evalLaurent x f + evalLaurent x g := by
  simp only [evalLaurent, AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index'
  · intro m
    exact zero_mul _
  · intro m a b
    exact add_mul _ _ _

private theorem eval_extra (x : Fin 2 → ℂˣ) :
    evalLaurent x (AddMonoidAlgebra.single ![0, 0] 1) = 1 := by
  simp [evalLaurent, AddMonoidAlgebra.coeff_single, Fin.prod_univ_two]

private theorem msq (f : Laur)
    (H : ∀ m : Fin 2 → ℤ, (∀ i, m i = 0 ∨ m i = 1) → f.coeff m ≠ 0) :
    univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) 1) ⊆ newtonPolytope f := by
  let v : Set (Fin 2 → ℝ) := univ.pi (fun _ : Fin 2 => ({0, 1} : Set ℝ))
  have hv : v ⊆ ((fun (m : Fin 2 → ℤ) j => (m j : ℝ)) '' (f.coeff.support : Set (Fin 2 → ℤ))) := by
    intro x hx
    have hx' (i : Fin 2) : x i = 0 ∨ x i = 1 := by simpa [v] using hx i (mem_univ i)
    let m : Fin 2 → ℤ := fun i => if x i = 0 then 0 else 1
    refine ⟨m, Finsupp.mem_support_iff.mpr (H m (fun i => by
      rcases hx' i with hi | hi <;> simp [m, hi])), ?_⟩
    funext i
    rcases hx' i with hi | hi <;> simp [m, hi]
  have he : convexHull ℝ v = univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) 1) := by
    simp [v, convexHull_pair, segment_eq_Icc]
  rw [← he]
  exact convexHull_mono hv

private theorem sq_ne (m : Fin 2 → ℤ) (h : ∀ i, m i = 0 ∨ m i = 1) :
    sqPoly.coeff m ≠ 0 ∧
      (sqPoly + AddMonoidAlgebra.single ![0, 0] 1).coeff m ≠ 0 := by
  have hm : m = ![m 0, m 1] := by
    funext i
    fin_cases i <;> rfl
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1
  all_goals
    rw [h0, h1] at hm
    rw [hm]
    norm_num [sqPoly, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Matrix.vecCons_inj]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445566.main) := by
  intro h
  let f : Fin 2 → Laur := ![sqPoly, sqPoly + AddMonoidAlgebra.single ![0, 0] 1]
  have hroot : ¬ ∃ x : Fin 2 → ℂˣ, ∀ i, evalLaurent x (f i) = 0 := by
    rintro ⟨x, hx⟩
    have h0 : evalLaurent x sqPoly = 0 := hx 0
    have h1 : evalLaurent x (sqPoly + AddMonoidAlgebra.single ![0, 0] 1) = 0 := hx 1
    rw [eval_add, eval_extra, h0, zero_add] at h1
    exact one_ne_zero h1
  have hbox : univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) 1) ⊆
      minkowskiSum (fun i => newtonPolytope (f i)) := by
    intro x hx
    refine ⟨![0, x], ?_, by simp [Fin.sum_univ_two]⟩
    intro i
    fin_cases i
    · apply msq _ (fun m hm => (sq_ne m hm).1)
      intro j _
      change (0 : ℝ) ∈ Icc 0 1
      norm_num
    · exact msq _ (fun m hm => (sq_ne m hm).2) hx
  have hv : volume (univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) 1)) = 1 := by
    rw [volume_pi_pi]
    simp
  have hin := measure_mono (μ := volume) hbox
  rw [hv, h 2 (by decide) f hroot] at hin
  exact not_le_of_gt zero_lt_one hin
