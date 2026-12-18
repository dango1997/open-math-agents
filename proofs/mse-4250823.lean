import OMAStatements.S_mse_4250823

open CategoryTheory
open OMA.S_mse_4250823

theorem OMA.solution : type_of% @OMA.S_mse_4250823.main := by
  intro inst
  constructor
  · rintro X ⟨a, b, h⟩
    refine summable_of_ne_finset_zero (s := Finset.Icc a b) fun i hi => ?_
    let _ := ModuleCat.isZero_iff_subsingleton.mp (h i (by simpa using hi))
    simp [eulerTerm, Module.finrank_zero_of_subsingleton]
  · let K : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
      { X := fun _ => ModuleCat.of ℚ ℚ, d := fun _ _ => 0 }
    have e (i : ℤ) : (DerivedCategory.homologyFunctor _ i).obj
        (DerivedCategory.Q.obj K) ≅ ModuleCat.of ℚ ℚ :=
      (DerivedCategory.homologyFunctorFactors _ i).app K ≪≫
        (K.sc i).leftHomologyIso.symm ≪≫
        (ShortComplex.LeftHomologyData.ofZeros (K.sc i) rfl rfl).leftHomologyIso
    refine ⟨_, fun i => ⟨e i⟩, ?_⟩
    intro hs
    apply Set.infinite_univ (α := ℤ)
    refine (hs.hasFiniteSupport_of_discreteTopology _).subset fun i _ => ?_
    simp [Function.mem_support, eulerTerm, (e i).toLinearEquiv.finrank_eq]

