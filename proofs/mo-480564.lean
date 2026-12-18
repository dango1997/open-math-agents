import OMAStatements.S_mo_480564

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace PadicVariableCover

private def proj {Y : Type} (U : Set Y) : U ⊕ Y → Y :=
  Sum.elim Subtype.val id

private def tag {Y : Type} (U : Set Y) : U ⊕ Y → Bool :=
  Sum.elim (fun _ => true) (fun _ => false)

private theorem continuous_proj {Y : Type} [TopologicalSpace Y] (U : Set Y) :
    Continuous (proj U) := continuous_subtype_val.sumElim continuous_id

private def liftInside {Y : Type} (U : Set Y) (y : U) (b : Bool) :
    (proj U) ⁻¹' U :=
  ⟨if b then Sum.inl y else Sum.inr y.1, by cases b <;> exact y.2⟩

private def inside {Y : Type} [TopologicalSpace Y] (U : Set Y) :
    (proj U) ⁻¹' U ≃ₜ U × Bool where
  toFun x := (⟨proj U x.1, x.2⟩, tag U x.1)
  invFun x := liftInside U x.1 x.2
  left_inv := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    cases x <;> rfl
  right_inv := by
    rintro ⟨y, b⟩
    cases b <;> rfl
  continuous_toFun := by
    have ht : Continuous (tag U) := continuous_const.sumElim continuous_const
    exact ((continuous_proj U).comp continuous_subtype_val).subtype_mk (fun x => x.2)
      |>.prodMk (ht.comp continuous_subtype_val)
  continuous_invFun := by
    rw [continuous_prod_of_discrete_right]
    intro b
    cases b
    · exact (continuous_inr.comp continuous_subtype_val).subtype_mk (fun x => x.2)
    · exact continuous_inl.subtype_mk (fun x => x.2)

private def outside {Y : Type} [TopologicalSpace Y] (U : Set Y) :
    (proj U) ⁻¹' Uᶜ ≃ₜ (Uᶜ : Set Y) × Unit where
  toFun x := (⟨proj U x.1, x.2⟩, ())
  invFun x := ⟨Sum.inr x.1.1, x.1.2⟩
  left_inv := by
    rintro ⟨x, hx⟩
    cases x with
    | inl u => exact (hx u.2).elim
    | inr y => rfl
  right_inv := by
    rintro ⟨y, ⟨⟩⟩
    rfl
  continuous_toFun :=
    ((continuous_proj U).comp continuous_subtype_val).subtype_mk (fun x => x.2) |>.prodMk continuous_const
  continuous_invFun :=
    (continuous_inr.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk (fun x => x.1.2)

private theorem covers {Y : Type} [TopologicalSpace Y] {U : Set Y} (hU : IsClopen U) :
    IsCoveringMap (proj U) := by
  intro y
  by_cases hy : y ∈ U
  · have h : IsEvenlyCovered (proj U) y Bool :=
      ⟨inferInstance, U, hy, hU.2, hU.2.preimage (continuous_proj U), inside U, fun _ => rfl⟩
    exact h.to_isEvenlyCovered_preimage
  · have h : IsEvenlyCovered (proj U) y Unit :=
      ⟨inferInstance, Uᶜ, hy, hU.1.isOpen_compl, hU.1.isOpen_compl.preimage (continuous_proj U),
        outside U, fun _ => rfl⟩
    exact h.to_isEvenlyCovered_preimage

private theorem no_product {Y D : Type} {U : Set Y} {y₀ y₁ : Y}
    (hy₀ : y₀ ∈ U) (hy₁ : y₁ ∉ U)
    (e : U ⊕ Y ≃ Y × D) (he : ∀ x, (e x).1 = proj U x) : False := by
  let x0 : U ⊕ Y := Sum.inl ⟨y₀, hy₀⟩
  let x1 : U ⊕ Y := Sum.inr y₀
  let d0 : D := (e x0).2
  let d1 : D := (e x1).2
  have hd : d0 ≠ d1 := by
    intro hd
    have heq : e x0 = e x1 := Prod.ext ((he x0).trans (he x1).symm) hd
    have hx := e.injective heq
    change (Sum.inl ⟨y₀, hy₀⟩ : U ⊕ Y) = Sum.inr y₀ at hx
    cases hx
  have hR (x : U ⊕ Y) (hx : proj U x = y₁) : x = Sum.inr y₁ := by
    cases x with
    | inl u =>
      change u.1 = y₁ at hx
      exact (hy₁ (hx ▸ u.2)).elim
    | inr y =>
      exact congrArg Sum.inr hx
  have h0 := hR (e.symm (y₁, d0)) (by rw [← he, Equiv.apply_symm_apply])
  have h1 := hR (e.symm (y₁, d1)) (by rw [← he, Equiv.apply_symm_apply])
  apply hd
  have hp : (y₁, d0) = (y₁, d1) := e.symm.injective (h0.trans h1.symm)
  exact (Prod.mk.inj hp).2

end PadicVariableCover

open PadicVariableCover in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480564.main) := by
  intro h
  let _ : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  let K := ℚ_[2]
  let Y := Fin 1 → K
  let V : Set Y := (fun y => y 0) ⁻¹' Metric.ball (0 : K) 1
  have hV : IsClopen V :=
    (IsUltrametricDist.isClopen_ball (0 : K) 1).preimage (continuous_apply 0)
  let U : Opens Y := ⟨V, hV.2⟩
  have h0 : (0 : Y) ∈ V := by
    change dist (0 : K) 0 < 1
    simp
  have h1 : (1 : Y) ∉ V := by
    change ¬dist (1 : K) 0 < 1
    simp
  let f : U ⊕ Y → Y := proj V
  have hsm : ContMDiff (𝓘(K, Y)) (𝓘(K, Y)) ω f :=
    (contMDiff_subtype_val (I := 𝓘(K, Y)) (U := U)).sumElim contMDiff_id
  obtain ⟨D, _, _, e, he⟩ := h 2 1 1 (U ⊕ Y) f hsm
    (fun y => ⟨Sum.inr y, rfl⟩) (covers hV)
  exact no_product h0 h1 e.toEquiv he
