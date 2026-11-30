import PEqualNP.Defs

namespace Grant9792.MixedClauses

variable {I U V : Type}
def Fires (L : I → U → Prop) (R : I → V → Prop) (a : U) (b : V) : Prop :=
  ∀ i, L i a ∨ R i b

/-- The crossed dyad selects a physically distinct mask whenever two
other dyads fire. Its left and right witnesses come from opposite pairs. -/
theorem opposingMask (L : I → U → Prop) (R : I → V → Prop)
    {a c : U} {b d : V} (ab : Fires L R a b) (cd : Fires L R c d)
    (ad : ¬ Fires L R a d) :
    ∃ i, ¬ L i a ∧ R i b ∧ L i c ∧ ¬ R i d := by
  classical
  by_contra! no
  apply ad
  intro i
  by_cases x : L i a
  · exact Or.inl x
  by_cases y : R i d
  · exact Or.inr y
  exact False.elim (y (no i x ((ab i).resolve_left x) ((cd i).resolve_right y)))

/-- Project the accepted points to their signatures on genuinely mixed
clauses. Along an induced matching no two of these signatures are comparable. -/
theorem mixedAntichain {K : Type} (L : I → U → Prop) (R : I → V → Prop)
    (x : K → U) (y : K → V) (yes : ∀ j, Fires L R (x j) (y j))
    (cross : ∀ j k, j ≠ k → ¬ Fires L R (x j) (y k))
    {j k : K} (h : j ≠ k) :
    ∃ i, (∃ u, L i u) ∧ (∃ v, R i v) ∧ L i (x j) ∧ ¬ L i (x k) := by
  obtain ⟨i, nk, rk, lj, _⟩ := opposingMask L R (yes k) (yes j) (cross k j h.symm)
  exact ⟨i, ⟨_,lj⟩, ⟨_,rk⟩, lj, nk⟩

/-- On an induced matching of size two, a channel safe on both
monochromatic shores requires at least four different raw clauses. -/
theorem four [Fintype I] (L : I → U → Prop) (R : I → V → Prop)
    {a c : U} {b d : V} (ab : Fires L R a b) (cd : Fires L R c d)
    (ad : ¬ Fires L R a d) (cb : ¬ Fires L R c b)
    (leftMiss : ∃ i, ∀ u, ¬ L i u) (rightMiss : ∃ i, ∀ v, ¬ R i v) :
    4 ≤ Fintype.card I := by
  classical
  obtain ⟨i, nia, rib, lic, _⟩ := opposingMask L R ab cd ad
  obtain ⟨j, _, rjd, lja, _⟩ := opposingMask L R cd ab cb
  obtain ⟨k,hk⟩ := leftMiss
  obtain ⟨l,hl⟩ := rightMiss
  have ij : i ≠ j := by rintro rfl; exact nia lja
  have ik : i ≠ k := by rintro rfl; exact hk c lic
  have il : i ≠ l := by rintro rfl; exact hl b rib
  have jk : j ≠ k := by rintro rfl; exact hk a lja
  have jl : j ≠ l := by rintro rfl; exact hl d rjd
  have kl : k ≠ l := by
    rintro rfl
    exact hl b ((ab k).resolve_left (hk a))
  have hle := Finset.card_le_card (Finset.subset_univ ({i,j,k,l} : Finset I))
  simpa [ij,ik,il,jk,jl,kl] using hle

end Grant9792.MixedClauses
