import Mathlib

namespace PEqualNP.Outside.L_clb_472_aux

lemma unit_diff (q q' : ℕ) (hq : q ≤ Nat.minFac q') (i i' : ℕ) (hi : i < q) (hi' : i' < q) (h : i ≠ i') :
    IsUnit ((i : ZMod q') - (i' : ZMod q')) := by
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · have hc : (i' - i).Coprime q' := (Nat.coprime_of_lt_minFac (by omega) (by omega)).symm
    have hu := (ZMod.isUnit_iff_coprime (i' - i) q').mpr hc
    have : (i : ZMod q') - (i' : ZMod q') = -(((i' - i : ℕ)) : ZMod q') := by
      rw [Nat.cast_sub h1.le]; ring
    rw [this]; exact hu.neg
  · have hc : (i - i').Coprime q' := (Nat.coprime_of_lt_minFac (by omega) (by omega)).symm
    have hu := (ZMod.isUnit_iff_coprime (i - i') q').mpr hc
    rw [← Nat.cast_sub h1.le]; exact hu

lemma cast_eq (q' a b : ℕ) (h : a % q' = b % q') : (a : ZMod q') = (b : ZMod q') :=
  (ZMod.natCast_eq_natCast_iff' a b q').mpr h

lemma eq_of_cast (q' : ℕ) (a b : Fin q') (h : ((a : ℕ) : ZMod q') = ((b : ℕ) : ZMod q')) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b q').mp h
  rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
  exact Fin.ext this

def phi (q' i i' : ℕ) (hq : 0 < q') (ab : Fin q' × Fin q') : Fin q' × Fin q' :=
  (⟨((ab.1 : ℕ) + (ab.2 : ℕ) * i) % q', Nat.mod_lt _ hq⟩, ⟨((ab.1 : ℕ) + (ab.2 : ℕ) * i') % q', Nat.mod_lt _ hq⟩)

lemma phi_inj (q q' : ℕ) (hq' : 0 < q') (hq : q ≤ Nat.minFac q') (i i' : ℕ) (hi : i < q) (hi' : i' < q) (h : i ≠ i') :
    Function.Injective (phi q' i i' hq') := by
  rintro ⟨a, b⟩ ⟨a2, b2⟩ he
  simp only [phi, Prod.mk.injEq, Fin.mk.injEq] at he
  obtain ⟨e1, e2⟩ := he
  have c1 := cast_eq q' _ _ e1
  have c2 := cast_eq q' _ _ e2
  push_cast at c1 c2
  have hu := unit_diff q q' hq i i' hi hi' h
  have hb : ((b : ℕ) : ZMod q') = ((b2 : ℕ) : ZMod q') := by
    have : (((b : ℕ) : ZMod q') - ((b2 : ℕ) : ZMod q')) * ((i : ZMod q') - (i' : ZMod q')) = 0 := by
      linear_combination c1 - c2
    have := (hu.mul_left_eq_zero).mp this
    exact sub_eq_zero.mp this
  have ha : ((a : ℕ) : ZMod q') = ((a2 : ℕ) : ZMod q') := by
    rw [hb] at c1; linear_combination c1
  rw [eq_of_cast q' a a2 ha, eq_of_cast q' b b2 hb]

lemma main :
    ∀ q q' : ℕ, 2 ≤ q' → q ≤ Nat.minFac q' →
  (∀ (i i' : Fin q) (y y' : Fin q'), i ≠ i' →
    ∃! ab : Fin q' × Fin q',
      (y : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (i : ℕ)) % q' ∧
      (y' : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (i' : ℕ)) % q') ∧
  (∀ (i : Fin q) (y y' : Fin q') (ab : Fin q' × Fin q'), y ≠ y' →
    ¬ ((y : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (i : ℕ)) % q' ∧
      (y' : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (i : ℕ)) % q')) := by
  intro q q' hq' hq
  refine ⟨?_, ?_⟩
  · intro i i' y y' hii
    have hne : (i : ℕ) ≠ (i' : ℕ) := fun h => hii (Fin.ext h)
    have inj := phi_inj q q' (by omega) hq i i' i.2 i'.2 hne
    have bij := (Finite.injective_iff_bijective).mp inj
    obtain ⟨ab, hab⟩ := bij.2 (y, y')
    refine ⟨ab, ?_, ?_⟩
    · simp only [phi, Prod.mk.injEq] at hab
      exact ⟨(congrArg Fin.val hab.1).symm, (congrArg Fin.val hab.2).symm⟩
    · rintro ab2 ⟨h1, h2⟩
      apply inj
      rw [hab]
      simp only [phi, Prod.mk.injEq]
      exact ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
  · intro i y y' ab hyy ⟨h1, h2⟩
    exact hyy (Fin.ext (h1.trans h2.symm))

end PEqualNP.Outside.L_clb_472_aux

theorem PEqualNP.Outside.L_clb_472 :
    ∀ q q' : ℕ, 2 ≤ q' → q ≤ Nat.minFac q' →
  (∀ (i i' : Fin q) (y y' : Fin q'), i ≠ i' →
    ∃! ab : Fin q' × Fin q',
      (y : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (i : ℕ)) % q' ∧
      (y' : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (i' : ℕ)) % q') ∧
  (∀ (i : Fin q) (y y' : Fin q') (ab : Fin q' × Fin q'), y ≠ y' →
    ¬ ((y : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (i : ℕ)) % q' ∧
      (y' : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (i : ℕ)) % q')) :=
  PEqualNP.Outside.L_clb_472_aux.main
