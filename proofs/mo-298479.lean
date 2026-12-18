import OMAStatements.S_mo_298479
open OMA.S_mo_298479

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298479.main) := by
  intro H
  have e := H 2 2 (fun _ => 1 / 2) (by intro; norm_num) (by norm_num [Fin.sum_univ_two]) (by decide)
  have h (f : (Fin 2 → Fin 2) → ℝ) :
      ∑ x, f x = ∑ a : Fin 2, ∑ b : Fin 2, f ![a,b] := by
    rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp f, Fintype.sum_prod_type]
    rfl
  have g (f : (Fin 1 → Fin 2) → ℝ) :
      ∑ x, f x = ∑ a : Fin 2, f (fun _ => a) := (Equiv.sum_comp (Equiv.funUnique (Fin 1) _).symm f).symm
  have k : ∀ x : Fin 2 → Fin 2, K1 x = if x 0 = x 1 then 0 else 2 := by decide
  have b : ∀ (x : Fin 1 → Fin 2) i, B x i = if x 0 = i then 1 else 0 := by decide
  norm_num [expect,h,g,k,b,Fin.prod_univ_two,Fin.sum_univ_two,Function.update] at e
