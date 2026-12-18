import OMAStatements.S_mo_391275
open OMA.S_mo_391275

theorem OMA.solution : type_of% @OMA.S_mo_391275.main := by
  let f : Sphere → ℂ := fun x => x.1 0
  have hf : f ∈ V2 := ⟨fun i => if i = 0 then 1 else 0, by simp [f]⟩
  refine ⟨f,hf,f,hf,?_⟩
  rintro ⟨A,h,H⟩
  let e (i : Fin 3) : Sphere := ⟨fun j => if j = i then 1 else 0, by simp [ite_pow]⟩
  have E := congrArg (fun g : Fin 3 → ℂ => ∑ i, g i) (funext fun i => H (e i))
  simp [e,f,Pi.mul_apply,Fin.sum_univ_three] at E h
  grind
