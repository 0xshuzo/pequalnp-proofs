import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18397.HighDegree
abbrev V (k : Nat) := Fin k × Fin k
def matched {k} (X Y : Finset (V k)) := ∃ a∈X, a∈Y
def row {k} (X : Finset (V k)) := ∃ i, ∀ j, (i,j)∈X
def col {k} (Y : Finset (V k)) := ∃ j, ∀ i, (i,j)∈Y
def H {k} (X Y : Finset (V k)) := matched X Y ∨ row X
def K {k} (X Y : Finset (V k)) := matched X Y ∨ col Y

theorem exactAnd {k} (X Y : Finset (V k)) : matched X Y ↔ H X Y ∧ K X Y := by
  constructor
  · exact fun e => ⟨Or.inl e,Or.inl e⟩
  · rintro ⟨e|⟨i,ri⟩,f|⟨j,cj⟩⟩
    · exact e
    · exact e
    · exact f
    · exact ⟨(i,j),ri j,cj i⟩

theorem outside {k} (U : Finset (V k)) (f : V k → Fin k) (small : U.card<k) :
    ∃ i, ∀ e∈U, f e≠i := by
  classical
  by_contra! full
  have cov : (Finset.univ : Finset (Fin k)) ⊆ U.image f := by
    intro a _
    obtain ⟨e,he,eq⟩ := full a
    exact Finset.mem_image.mpr ⟨e,he,eq⟩
  have count := (Finset.card_le_card cov).trans (Finset.card_image_le (s:=U) (f:=f))
  have h : k ≤ U.card := by simpa using count
  omega

theorem neitherAfterPins {k} (U V' : Finset (V k)) (small : U.card+V'.card<k) :
    (∃ X Y, Disjoint X U ∧ Disjoint Y V' ∧ H X Y ∧ ¬matched X Y) ∧
    (∃ X Y, Disjoint X U ∧ Disjoint Y V' ∧ K X Y ∧ ¬matched X Y) := by
  classical
  obtain ⟨i,none⟩ := outside U Prod.fst (by omega)
  obtain ⟨j,away⟩ := outside V' Prod.snd (by omega)
  let R := Finset.univ.filter (fun z : V k => z.1=i)
  let C := Finset.univ.filter (fun z : V k => z.2=j)
  have ru : Disjoint R U := Finset.disjoint_left.mpr (fun z hz h => none z h (Finset.mem_filter.mp hz).2)
  have cv : Disjoint C V' := Finset.disjoint_left.mpr (fun z hz h => away z h (Finset.mem_filter.mp hz).2)
  constructor
  · refine ⟨R,∅,ru,by simp,Or.inr ⟨i,?_⟩,?_⟩
    · intro b
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · simp [matched]
  · refine ⟨∅,C,by simp,cv,Or.inr ⟨j,?_⟩,?_⟩
    · intro a
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · simp [matched]

end PEqualNP.Outside.L_meta_18397.HighDegree
