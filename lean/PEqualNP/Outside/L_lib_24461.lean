import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24461 :
    ∀ (n : ℕ) (Adj : Fin n → Fin n → Prop),
      (∃ c : Fin n → Fin 3, ∀ x y, Adj x y → c x ≠ c y) ↔
      ∃ (I : Fin n → Prop) (g : Fin n → Bool), (∀ x y, I x → I y → ¬ Adj x y) ∧
        (∀ x, ¬ I x → ∃ y, I y ∧ (Adj x y ∨ Adj y x)) ∧
        (∀ x y, ¬ I x → ¬ I y → Adj x y → g x ≠ g y) := by
  classical
  intro n Adj
  constructor
  · rintro ⟨colour, proper⟩
    let independent (S : Finset (Fin n)) : Prop :=
      ∀ x y, x ∈ S → y ∈ S → ¬ Adj x y
    let zeroClass : Finset (Fin n) := Finset.univ.filter fun x => colour x = 0
    have zeroIndependent : independent zeroClass := by
      intro x y hx hy adjacent
      apply proper x y adjacent
      exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    let candidates : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun S => zeroClass ⊆ S ∧ independent S
    have hasCandidate : candidates.Nonempty := by
      refine ⟨zeroClass, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact ⟨fun _ h => h, zeroIndependent⟩
    obtain ⟨I, hI, largest⟩ := Finset.exists_max_image candidates Finset.card hasCandidate
    obtain ⟨includesZero, independentI⟩ := (Finset.mem_filter.mp hI).2
    refine ⟨fun x => x ∈ I, fun x => decide (colour x = 1), independentI, ?_, ?_⟩
    · intro x hx
      by_contra noNeighbour
      have extend : independent (insert x I) := by
        intro u v hu hv adjacent
        rw [Finset.mem_insert] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact proper _ _ adjacent rfl
        · exact noNeighbour ⟨v, hv, Or.inl adjacent⟩
        · exact noNeighbour ⟨u, hu, Or.inr adjacent⟩
        · exact independentI u v hu hv adjacent
      have newCandidate : insert x I ∈ candidates := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, extend⟩
        intro y hy
        exact Finset.mem_insert_of_mem (includesZero hy)
      have cardBound := largest (insert x I) newCandidate
      rw [Finset.card_insert_of_notMem hx] at cardBound
      omega
    · have encodeDistinct : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 →
          decide (a = 1) = decide (b = 1) → a = b := by
        intro a b
        fin_cases a <;> fin_cases b <;> decide
      intro x y hx hy adjacent sameBit
      apply proper x y adjacent
      apply encodeDistinct (colour x) (colour y) _ _ sameBit
      · intro sameZero
        exact hx (includesZero (by simp [zeroClass, sameZero]))
      · intro sameZero
        exact hy (includesZero (by simp [zeroClass, sameZero]))
  · rintro ⟨I, g, independentI, _, colourOutside⟩
    let colour : Fin n → Fin 3 := fun x => if I x then 0 else if g x then 1 else 2
    refine ⟨colour, ?_⟩
    intro x y adjacent
    by_cases hx : I x <;> by_cases hy : I y
    · exact (independentI x y hx hy adjacent).elim
    · cases bit : g y <;> simp [colour, hx, hy, bit]
    · cases bit : g x <;> simp [colour, hx, hy, bit]
    · have different := colourOutside x y hx hy adjacent
      cases bx : g x <;> cases by' : g y <;> simp_all [colour]
