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

namespace Grant9792.FiveGap
open Grant9792.MixedClauses

def edges : List (Nat × Nat) := [(0, 15), (0, 21), (0, 23), (1, 16), (1, 22), (2, 13), (2, 17), (2, 23), (3, 13), (3, 14), (3, 18), (4, 14), (4, 15), (4, 19), (5, 13), (5, 15), (5, 16), (5, 20), (6, 14), (6, 16), (6, 17), (6, 21), (7, 15), (7, 17), (7, 18), (7, 22), (8, 16), (8, 18), (8, 19), (8, 23), (9, 17), (9, 19), (9, 20), (10, 18), (10, 20), (10, 21), (11, 13), (11, 19), (11, 21), (11, 22), (12, 14), (12, 20), (12, 22), (12, 23)]
def gaps : List (Nat × Nat) := [(0,15),(2,13),(3,13),(5,13),(11,13)]
theorem fourAtFrontier {I : Type} [Fintype I] (L R : I → Nat → Prop)
    (onGap : ∀ x y, (x,y) ∈ gaps → Fires L R x y)
    (safe : ∀ x y, Fires L R x y → (x,y) ∈ edges)
    (leftMiss : ∃ i, ∀ u, ¬L i u) (rightMiss : ∃ i, ∀ v, ¬R i v) :
    4 ≤ Fintype.card I := by
  apply four L R (onGap 0 15 (by decide)) (onGap 2 13 (by decide)) _ _ leftMiss rightMiss
  · exact fun h => (by decide : (0,13) ∉ edges) (safe _ _ h)
  · exact fun h => (by decide : (2,15) ∉ edges) (safe _ _ h)

/-- Any direct neighborhood meets the missing neighbors of a given
center in at most one point, including when the direct center is reused. -/
theorem privateLeaves {U V : Type} (G D : U → V → Prop)
    (sub : ∀ a b, D a b → G a b)
    (square : ∀ a c b d, a ≠ c → b ≠ d → G a b → G a d → G c b → G c d → False)
    {a c : U} {b d : V}
    (ab : G a b) (cb : G c b) (missing : ¬D a b)
    (ad : D a d) (cd : D c d) : a=c := by
  by_contra h
  have bd : b ≠ d := by rintro rfl; exact missing ad
  exact square a c b d h bd ab (sub _ _ ad) cb (sub _ _ cd)

end Grant9792.FiveGap
