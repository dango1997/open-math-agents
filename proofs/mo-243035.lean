import OMAStatements.S_mo_243035
open OMA.S_mo_243035

theorem OMA.solution : type_of% @OMA.S_mo_243035.main := by
  intro n p q r hr
  have e (u : Forms n) : symbol r u = r^4 • u := by
    funext a b I J
    cases a <;> cases b <;> simp [symbol,hol,anti,holAdj,antiAdj] <;> ring
  simp [e]
  have h : r^4 ≠ 0 := by positivity
  refine ⟨fun v hv => ?_,fun v hv => ⟨_,⟨?_,smul_inv_smul₀ h v⟩,fun u hu =>
    hu.2 ▸ (inv_smul_smul₀ h u).symm⟩⟩ <;>
    exact fun _ _ _ _ z => by simp [hv _ _ _ _ z]
