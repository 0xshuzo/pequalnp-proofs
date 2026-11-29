import PEqualNP.Defs

namespace FreeCoordinate
variable {P J K : Type} [DecidableEq P] [DecidableEq J] [DecidableEq K]
  [Fintype P] [Fintype J] [Fintype K]
def Old (A : K → Finset P) (L : Finset P) (p : P) : Prop :=
  ∃ k, p ∈ A k ∧ Disjoint (A k) L
instance (A : K → Finset P) (L : Finset P) (p : P) : Decidable (Old A L p) := by
  unfold Old; infer_instance
def leaks (A : K → Finset P) (L : Finset P) : Finset P :=
  Finset.univ.filter (fun p => p ∉ L ∧ ¬Old A L p)
theorem memLeaks (A : K → Finset P) (L : Finset P) (p : P) :
    p ∈ leaks A L ↔ p ∉ L ∧ ¬Old A L p := by simp [leaks]
def Works (A : K → Finset P) (lines : J → Finset P) (U : Finset P) : Prop :=
  ∀ j p, p ∉ lines j → Old A (lines j) p ∨ (p∈U ∧ Disjoint U (lines j))
def allLeaks (A : K → Finset P) (lines : J → Finset P) : Finset P :=
  Finset.univ.biUnion (fun j => leaks A (lines j))
theorem included (A : K → Finset P) (lines : J → Finset P) (j : J) :
    leaks A (lines j) ⊆ allLeaks A lines := by
  intro p hp
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hp⟩
theorem criterion (A : K → Finset P) (lines : J → Finset P) :
    (∃ U, Works A lines U) ↔
    ∀ j, (leaks A (lines j)).Nonempty → Disjoint (allLeaks A lines) (lines j) := by
  constructor
  · rintro ⟨U,h⟩
    have sub (j : J) (p : P) (hp : p∈leaks A (lines j)) : p∈U ∧ Disjoint U (lines j) := by
      obtain ⟨outside,missing⟩ := (memLeaks _ _ _).mp hp
      exact (h j p outside).resolve_left missing
    have hU : allLeaks A lines ⊆ U := by
      intro p hp
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hp
      exact (sub j p hj).1
    intro j hne
    obtain ⟨p,hp⟩ := hne
    exact Disjoint.mono_left hU (sub j p hp).2
  · intro ok
    refine ⟨allLeaks A lines,?_⟩
    intro j p h
    by_cases old : Old A (lines j) p
    · exact Or.inl old
    · have mem := (memLeaks A (lines j) p).mpr ⟨h,old⟩
      exact Or.inr ⟨included A lines j mem,ok j ⟨p,mem⟩⟩

theorem pencil (A : K → Finset P) (lines : J → Finset P) (U : Finset P)
    (ok : Works A lines U) (p : P) (hp : p∈U) (j : J) (hj : p∈lines j) :
    leaks A (lines j) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨outside,missing⟩ := (memLeaks _ _ _).mp hq
  obtain ⟨_,d⟩ := (ok j q outside).resolve_left missing
  exact Finset.disjoint_left.mp d hp hj
end FreeCoordinate
