import OMAStatements.S_mo_404976

-- Use the signed conjugation action of the Coxeter group on its reflections.
-- The signs record left inversions and permit induction on a reduced prefix.

namespace OMACoxeter
open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
private theorem conj_simple_self (i : B) (t : W) :
    cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i = t := by
  simp [cs.simple_mul_simple_self, mul_assoc]

private theorem conj_simple_eq_simple (i : B) (t : W) :
    cs.simple i * t * cs.simple i = cs.simple i ↔ t = cs.simple i := by
  constructor
  · intro h
    simpa [conj_simple_self, cs.simple_mul_simple_self] using
      congrArg (fun z => cs.simple i * z * cs.simple i) h
  · rintro rfl
    simp [cs.simple_mul_simple_self]

variable [DecidableEq W]

private def signStep (i : B) (x : W × Bool) : W × Bool :=
  (cs.simple i * x.1 * cs.simple i, x.2 ^^ decide (x.1 = cs.simple i))

private theorem signStep_involutive (i : B) : Function.Involutive (signStep cs i) := by
  rintro ⟨t,b⟩
  apply Prod.ext
  · exact conj_simple_self cs i t
  · change ((b ^^ decide (t = cs.simple i)) ^^
      decide (cs.simple i * t * cs.simple i = cs.simple i)) = b
    simp only [conj_simple_eq_simple, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private def signPerm (i : B) : Equiv.Perm (W × Bool) :=
  (signStep_involutive cs i).toPerm _

private theorem signPerm_inv (i : B) : (signPerm cs i)⁻¹ = signPerm cs i := rfl

private def signedWord (ω : List B) : Equiv.Perm (W × Bool) :=
  (ω.map (signPerm cs)).prod

private theorem signedWord_cons (i : B) (ω : List B) :
    signedWord cs (i :: ω) = signPerm cs i * signedWord cs ω := rfl

private theorem signedWord_inv_cons (i : B) (ω : List B) (t : W) (b : Bool) :
    ((signedWord cs (i :: ω))⁻¹) (t,b) =
      ((signedWord cs ω)⁻¹)
        (cs.simple i * t * cs.simple i, b ^^ decide (t = cs.simple i)) := by
  rw [signedWord_cons, mul_inv_rev, signPerm_inv]
  rfl

private theorem signedWord_inv_fst (ω : List B) (t : W) (b : Bool) :
    (((signedWord cs ω)⁻¹) (t,b)).1 = (cs.wordProd ω)⁻¹ * t * cs.wordProd ω := by
  induction ω generalizing t b with
  | nil => simp [signedWord]
  | cons i ω ih => rw [signedWord_inv_cons, ih, cs.wordProd_cons, mul_inv_rev, cs.inv_simple]; simp [mul_assoc]

private theorem signedWord_inv_snd (ω : List B) (t : W) (b : Bool) :
    (((signedWord cs ω)⁻¹) (t,b)).2 = (b ^^ decide ((cs.leftInvSeq ω).count t % 2 = 1)) := by
  induction ω generalizing t b with
  | nil => simp [signedWord]
  | cons i ω ih =>
    rw [signedWord_inv_cons, ih, CoxeterSystem.leftInvSeq, List.count_cons]
    have hc : ((cs.leftInvSeq ω).map (MulAut.conj (cs.simple i))).count t =
        (cs.leftInvSeq ω).count (cs.simple i * t * cs.simple i) := by
      have he : MulAut.conj (cs.simple i) (cs.simple i * t * cs.simple i) = t := by
        rw [MulAut.conj_apply, cs.inv_simple, conj_simple_self]
      nth_rw 1 [← he]
      exact List.count_map_of_injective _ _ (MulAut.conj (cs.simple i)).injective _
    rw [hc]
    by_cases ht : t = cs.simple i
    · subst t
      rw [cs.simple_mul_simple_self, one_mul]
      set n := (cs.leftInvSeq ω).count (cs.simple i)
      by_cases hpar : n % 2 = 1
      · have hn : ¬ (n + 1) % 2 = 1 := by omega
        cases b <;> simp [hpar, hn]
      · have hn : (n + 1) % 2 = 1 := by omega
        cases b <;> simp [hpar, hn]
    · simp [ht, Ne.symm ht]

private theorem signedWord_alt (i j : B) (m : ℕ) :
    signedWord cs (alternatingWord i j (2*m)) = (signPerm cs i * signPerm cs j) ^ m := by
  induction m with
  | zero => simp [alternatingWord, signedWord]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, alternatingWord_succ', alternatingWord_succ']
    simp [parity_simps, signedWord_cons, ih, pow_succ', mul_assoc]

omit [DecidableEq W] in
private theorem alt_reflection_period (i j : B) (k : ℕ) :
    cs.wordProd (alternatingWord j i (2 * (k + M i j) + 1)) =
      cs.wordProd (alternatingWord j i (2 * k + 1)) := by
  simp only [cs.prod_alternatingWord_eq_mul_pow]
  rw [if_neg (by simp [parity_simps] : ¬Even (2 * (k + M i j) + 1)), if_neg (by simp [parity_simps] : ¬Even (2 * k + 1))]
  rw [show (2 * (k + M i j) + 1) / 2 = k + M i j by omega,
    show (2*k+1)/2 = k by omega, pow_add, cs.simple_mul_simple_pow' i j, mul_one]

omit [DecidableEq W] in
private theorem alt_reflection_halves (i j : B) :
    let L := cs.leftInvSeq (alternatingWord i j (2 * M i j))
    L.drop (M i j) = L.take (M i j) := by
  let m := M i j
  let L := cs.leftInvSeq (alternatingWord i j (2*m))
  change L.drop m = L.take m
  have hlen : L.length = 2*m := by simp [L]
  apply List.ext_getElem
  · simp [hlen]; omega
  · intro k h1 h2
    have hk : k < m := by simp [hlen] at h2; omega
    simp only [List.getElem_drop, List.getElem_take]
    dsimp only [L]
    rw [cs.getElem_leftInvSeq_alternatingWord i j m (m+k) (by omega),
      cs.getElem_leftInvSeq_alternatingWord i j m k (by omega), add_comm m k]
    exact alt_reflection_period cs i j k

private theorem signPerm_liftable : M.IsLiftable (signPerm cs) := by
  intro i j
  let m := M i j
  let ω := alternatingWord i j (2*m)
  have hω : cs.wordProd ω = 1 := by
    simp [ω, m, cs.prod_alternatingWord_eq_mul_pow, cs.simple_mul_simple_pow]
  have hprod : signedWord cs ω = (signPerm cs i * signPerm cs j)^m := by
    simp [ω, signedWord_alt]
  rw [← hprod, ← inv_eq_one]
  apply Equiv.ext
  rintro ⟨t,b⟩
  apply Prod.ext
  · rw [signedWord_inv_fst, hω]; simp
  · rw [signedWord_inv_snd]
    have hh := alt_reflection_halves cs i j
    change (cs.leftInvSeq ω).drop m = (cs.leftInvSeq ω).take m at hh
    have hsplit := List.take_append_drop m (cs.leftInvSeq ω)
    rw [hh] at hsplit
    have he := congrArg (List.count t) hsplit
    simp only [List.count_append] at he
    have hz : ¬ (cs.leftInvSeq ω).count t % 2 = 1 := by omega
    simp [hz]


private def signedAction : W →* Equiv.Perm (W × Bool) :=
  cs.lift ⟨signPerm cs, signPerm_liftable cs⟩

private theorem signedAction_simple (i : B) :
    signedAction cs (cs.simple i) = signPerm cs i := by
  exact cs.lift_apply_simple (signPerm_liftable cs) i

private theorem signedAction_word (ω : List B) :
    signedAction cs (cs.wordProd ω) = signedWord cs ω := by
  induction ω with
  | nil => simp [signedWord]
  | cons i ω ih => rw [cs.wordProd_cons, map_mul, signedAction_simple, ih, signedWord_cons]

private def signBool (w t : W) : Bool :=
  (((signedAction cs w)⁻¹) (t,false)).2

private theorem signedAction_inv_apply (w t : W) (b : Bool) :
    ((signedAction cs w)⁻¹) (t,b) = (w⁻¹ * t * w, b ^^ signBool cs w t) := by
  obtain ⟨ω, _, rfl⟩ := cs.exists_isReduced w
  apply Prod.ext
  · simp only [signedAction_word]
    exact signedWord_inv_fst cs ω t b
  · unfold signBool
    simp only [signedAction_word, signedWord_inv_snd, Bool.false_xor]

private theorem signBool_mul (u w t : W) :
    signBool cs (u * w) t = (signBool cs u t ^^ signBool cs w (u⁻¹ * t * u)) := by
  unfold signBool at ⊢
  rw [map_mul, mul_inv_rev]
  change (((signedAction cs w)⁻¹) (((signedAction cs u)⁻¹) (t,false))).2 = _
  simp only [signedAction_inv_apply, Bool.false_xor]

private theorem signBool_simple (i : B) (t : W) :
    signBool cs (cs.simple i) t = decide (t = cs.simple i) := by
  unfold signBool
  rw [signedAction_simple, signPerm_inv]
  exact Bool.false_xor _

private theorem signBool_self (t : W) (ht : cs.IsReflection t) : signBool cs t t = true := by
  obtain ⟨u,i,rfl⟩ := ht
  have h1 : u⁻¹ * (u * cs.simple i * u⁻¹) * u = cs.simple i := by group
  have h2 : (u * cs.simple i)⁻¹ * (u * cs.simple i * u⁻¹) * (u * cs.simple i) = cs.simple i := by
    simp [mul_inv_rev, cs.inv_simple, mul_assoc]
  rw [signBool_mul, signBool_mul, h1, h2, signBool_simple]
  have h0 : signBool cs (u * u⁻¹) (u * cs.simple i * u⁻¹) = false := by
    simp [signBool]
  rw [signBool_mul, h1] at h0
  cases hu : signBool cs u (u * cs.simple i * u⁻¹) <;>
    cases hv : signBool cs u⁻¹ (cs.simple i) <;> simp_all

private theorem leftInv_of_signBool {w t : W} (h : signBool cs w t = true) :
    cs.IsLeftInversion w t := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [signBool, signedAction_word, signedWord_inv_snd] at h
  apply cs.isLeftInversion_of_mem_leftInvSeq hω
  by_contra hn
  simp [List.count_eq_zero_of_not_mem hn] at h

private theorem signBool_of_leftInv {w t : W} (h : cs.IsLeftInversion w t) :
    signBool cs w t = true := by
  by_contra hn
  have hfalse : signBool cs w t = false := Bool.eq_false_of_not_eq_true hn
  have he : t⁻¹ * t * t = t := by group
  have hmark : signBool cs (t*w) t = true := by
    rw [signBool_mul, signBool_self cs t h.1, he, hfalse]
    decide
  have hh := (leftInv_of_signBool cs hmark).2
  rw [← mul_assoc, h.1.mul_self, one_mul] at hh
  exact Nat.lt_asymm h.2 hh

private theorem leftInv_simple_mul_iff {i : B} {w t : W} (ht : t ≠ cs.simple i) :
    cs.IsLeftInversion (cs.simple i * w) (cs.simple i * t * cs.simple i) ↔
      cs.IsLeftInversion w t := by
  have hs : cs.simple i * t * cs.simple i ≠ cs.simple i := by
    exact mt (conj_simple_eq_simple cs i t).mp ht
  have hsnd : signBool cs (cs.simple i * w) (cs.simple i * t * cs.simple i) =
      signBool cs w t := by
    rw [signBool_mul, signBool_simple, cs.inv_simple, conj_simple_self]
    simp [hs]
  exact ⟨fun h => leftInv_of_signBool cs (hsnd ▸ signBool_of_leftInv cs h),
    fun h => leftInv_of_signBool cs (hsnd.symm ▸ signBool_of_leftInv cs h)⟩

private theorem weakBackward (ω : List B) (w : W) (hω : cs.IsReduced ω)
    (h : ∀ t : W, cs.IsLeftInversion (cs.wordProd ω) t → cs.IsLeftInversion w t) :
    cs.length w = cs.length (cs.wordProd ω) + cs.length ((cs.wordProd ω)⁻¹ * w) := by
  induction ω generalizing w with
  | nil => simp
  | cons i ω ih =>
    have htail : cs.IsReduced ω := by simpa using hω.drop 1
    have hcons : cs.length (cs.simple i * cs.wordProd ω) = cs.length (cs.wordProd ω) + 1 := by
      rw [← cs.wordProd_cons, hω.eq, htail.eq, List.length_cons]
    have hs : cs.IsLeftInversion (cs.wordProd (i :: ω)) (cs.simple i) :=
      cs.isLeftInversion_of_mem_leftInvSeq hω (by simp [CoxeterSystem.leftInvSeq])
    have hdec : cs.length (cs.simple i*w) + 1 = cs.length w := by
      have hlt := (h _ hs).2
      rcases cs.length_simple_mul w i with he | he
      · omega
      · exact he
    have htw : cs.simple i * (cs.simple i * w) = w := by
      rw [← mul_assoc, cs.simple_mul_simple_self, one_mul]
    have hsub : ∀ t : W, cs.IsLeftInversion (cs.wordProd ω) t →
        cs.IsLeftInversion (cs.simple i * w) t := by
      intro t ht
      have htne : t ≠ cs.simple i := by
        intro he
        rw [he] at ht
        exact (not_lt_of_ge (by omega)) ht.2
      have hh := (leftInv_simple_mul_iff cs (i := i) (w := cs.wordProd ω) htne).mpr ht
      rw [← cs.wordProd_cons] at hh
      have hw := h _ hh
      rw [← htw] at hw
      exact (leftInv_simple_mul_iff cs htne).mp hw
    have hrec := ih (cs.simple i*w) htail hsub
    rw [cs.wordProd_cons, hcons, mul_inv_rev, cs.inv_simple, mul_assoc]
    omega

end OMACoxeter


theorem OMA.solution : type_of% @OMA.S_mo_404976.main := by
  classical
  intro B W _ M cs u w
  constructor
  · intro h t ht
    change cs.length w = cs.length u + cs.length (u⁻¹ * w) at h
    change cs.IsLeftInversion u t at ht
    change cs.IsLeftInversion w t
    have hle := cs.length_mul_le (t * u) (u⁻¹ * w)
    rw [show t * u * (u⁻¹ * w) = t * w by group] at hle
    exact ⟨ht.1, by have := ht.2; omega⟩
  · intro h
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
    exact OMACoxeter.weakBackward cs ω w hω (fun t ht => h (show t ∈ OMA.S_mo_404976.invSet cs (cs.wordProd ω) from ht))
