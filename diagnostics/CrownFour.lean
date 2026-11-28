import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10007.CrownFour
abbrev W := Fin 16
abbrev K := Fin 4
abbrev D := Fin 6
def grp (t : K) (w : W) : Fin 4 := ([0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 0, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3] : List (Fin 4)).getD (16*t.val+w.val) 0
def onlyAt (t : K) (a b : W) : Prop :=
  ∀ s : K, a.val.testBit s.val=true → b.val.testBit s.val=false → s=t
set_option maxRecDepth 12000 in
theorem finiteCut : ∀ t a b, grp t a=grp t b → onlyAt t a b ∨ onlyAt t b a := by
  decide +kernel

theorem forced (w : D → W) (t : K) : ∃ i j : D, i≠j ∧ onlyAt t (w i) (w j) := by
  classical
  have col : ∃ i j : D, i≠j ∧ grp t (w i)=grp t (w j) := by
    by_contra h
    have inj : Function.Injective (fun i => grp t (w i)) := by
      intro i j e
      by_contra n
      exact h ⟨i,j,n,e⟩
    have ans := Fintype.card_le_of_injective _ inj
    norm_num at ans
  obtain ⟨i,j,n,e⟩ := col
  rcases finiteCut _ _ _ e with ab|ba
  · exact ⟨i,j,n,ab⟩
  · exact ⟨j,i,Ne.symm n,ba⟩

/-- Every one of four slots covering the six-direction crown contains a full
fiber of the point-to-direction map. -/
theorem fullFiber {P : Type*} (dir : P → D) (contains : K → P → Prop) (w : D → W)
    (cover : ∀ p i, i ≠ dir p → ∃ s : K, contains s p ∧ (w i).val.testBit s.val=true)
    (legal : ∀ p s, contains s p → (w (dir p)).val.testBit s.val=false) (t : K) :
    ∃ j, ∀ p, dir p=j → contains t p := by
  obtain ⟨i,j,n,single⟩ := forced w t
  refine ⟨j,?_⟩
  intro p eq
  have diff : i ≠ dir p := fun e => n (e.trans eq)
  obtain ⟨s,cp,bi⟩ := cover p i diff
  have bj := legal p s cp
  rw [eq] at bj
  have st := single s bi bj
  exact st ▸ cp
end PEqualNP.Outside.L_meta_10007.CrownFour
