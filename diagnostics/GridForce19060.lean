import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19060

abbrev Rows := Finset (Fin 16)

def sameSide (m : Fin 3) (s : Bool) (p q : Fin 16) : Bool :=
  (List.finRange 4).all fun j =>
    if ((j.val == 0 || j.val == m.val+1) == s)
    then Nat.testBit p.val j.val == Nat.testBit q.val j.val else true

theorem twoMoves : ∀ (m : Fin 3) (p q : Fin 16), ∃ r : Fin 16,
    sameSide m true p r = true ∧ sameSide m false r q = true := by decide +kernel

theorem uniformPairing (choice : Fin 16 → Fin 3)
    (covers : ∀ p q s, sameSide (choice p) s p q = true → choice q = choice p) :
    ∀ p q, choice p = choice q := by
  intro p q
  obtain ⟨r,a,b⟩ := twoMoves (choice p) p q
  have rEq := covers p r true a
  have qEq := covers r q false (by simpa only [rEq] using b)
  exact rEq.symm.trans qEq.symm

def face (m : Fin 3) (s : Bool) (p : Fin 16) : Rows :=
  Finset.univ.filter fun q => sameSide m s p q = true

def half (j : Fin 8) : Rows :=
  Finset.univ.filter fun p => Nat.testBit p.val (j.val / 2) = decide (j.val % 2 = 1)

theorem facePairCut : ∀ (m : Fin 3) (s t : Bool) (p q : Fin 16),
    face m s p = face m t q ∨ (face m s p ∩ face m t q).card ≤ 1 := by decide +kernel

theorem halfCut : ∀ (m : Fin 3) (s : Bool) (p : Fin 16) (j : Fin 8),
    face m s p ⊆ half j ∨ (face m s p ∩ half j).card ≤ 2 := by decide +kernel

theorem sizeFace : ∀ (m : Fin 3) (s : Bool) (p : Fin 16), (face m s p).card = 4 := by decide +kernel

theorem properHalfMeet : ∀ i j : Fin 8,
    half i = half j ∨ (half i ∩ half j).card ≤ 4 := by decide +kernel

def FacesAt (m : Fin 3) (A : Rows) : Prop :=
  ∃ s p, A=face m s p

def LocalPiece (m : Fin 3) (A : Rows) : Prop :=
  ∃ F, FacesAt m F ∧ A⊆F

def OnGrid (m : Fin 3) (A : Rows) : Prop := LocalPiece m A ∨ ∃ j, A=half j

theorem novelMeet (m : Fin 3) (A B : Rows)
    (a : OnGrid m A) (b : OnGrid m B)
    (laminar : ∀ F, FacesAt m F → A⊆F → B⊆F → A⊆B ∨ B⊆A ∨ Disjoint A B)
    (novelA : ¬ A⊆B) (novelB : ¬ B⊆A)
    (large : 3≤(A∩B).card) :
    ∃ i j, A=half i ∧ B=half j ∧ (A∩B).card≤4 := by
  classical
  have avoid (X Y F : Rows) (sub : X⊆F) (small : (F∩Y).card≤2) (big : 3≤(X∩Y).card) : False := by
    have bound := Finset.card_le_card (show X∩Y ⊆ F∩Y from fun x h =>
      Finset.mem_inter.mpr ⟨sub (Finset.mem_inter.mp h).1,(Finset.mem_inter.mp h).2⟩)
    omega
  rcases a with ⟨_,⟨s,p,rfl⟩,ax⟩ | ⟨i,rfl⟩
  · rcases b with ⟨_,⟨t,q,rfl⟩,by'⟩ | ⟨j,rfl⟩
    · rcases facePairCut m s t p q with eq | sm
      · rcases laminar _ ⟨s,p,rfl⟩ ax (by simpa only [eq] using by') with le | le | dis
        · exact False.elim (novelA le)
        · exact False.elim (novelB le)
        · rw [Finset.disjoint_iff_inter_eq_empty.mp dis] at large
          simp at large
      · have bound := Finset.card_le_card (show A∩B ⊆ face m s p ∩ face m t q from fun x h =>
          Finset.mem_inter.mpr ⟨ax (Finset.mem_inter.mp h).1,by' (Finset.mem_inter.mp h).2⟩)
        omega
    · rcases halfCut m s p j with sub | small
      · exact False.elim (novelA (ax.trans sub))
      · exact False.elim (avoid _ _ _ ax small large)
  · rcases b with ⟨_,⟨t,q,rfl⟩,by'⟩ | ⟨j,rfl⟩
    · rcases halfCut m t q i with sub | small
      · exact False.elim (novelB (by'.trans sub))
      · exact False.elim (avoid _ _ _ by' small (by simpa only [Finset.inter_comm] using large))
    · refine ⟨i,j,rfl,rfl,?_⟩
      rcases properHalfMeet i j with eq | le
      · exact False.elim (novelA (le_of_eq eq))
      · exact le

end PEqualNP.Outside.L_meta_19060
