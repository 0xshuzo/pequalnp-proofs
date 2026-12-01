import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.GuardEnvelope
variable {R C : Type}
abbrev Rel (R C : Type) := R → C → Prop
def hit (G : Rel R C) (X : Set R) (Y : Set C) := ∃ r∈X, ∃ c∈Y, G r c
def hood (G : Rel R C) (X : Set R) : Set C := {c | ∃ r∈X, G r c}
def guard (K : Rel R C) (U X : Set R) (Y : Set C) :=
  (∃ r∈X, r∉U) ∨ ∃ c∈Y, c∈hood K U
def test (K : Rel R C) (B : Set (Set R)) (X : Set R) (Y : Set C) :=
  ∀ U∈B, guard K U X Y

theorem protects (K : Rel R C) (B : Set (Set R)) (X : Set R) (Y : Set C) :
    hit K X Y → test K B X Y := by
  rintro ⟨r,x,c,y,k⟩ U _
  by_cases u : r∈U
  · exact Or.inr ⟨c,y,r,u,k⟩
  · exact Or.inl ⟨r,x,u⟩

theorem safety (K G : Rel R C) (B : Set (Set R)) :
    (∀ X Y, test K B X Y → hit G X Y) ↔
      ∀ X, ∃ U∈B, X⊆U ∧ hood K U ⊆ hood G X := by
  classical
  constructor
  · intro ok X
    by_contra none
    let Y : Set C := {c | c∉hood G X}
    have accepted : test K B X Y := by
      intro U b
      by_cases sub : X⊆U
      · right
        by_contra no
        apply none
        refine ⟨U,b,sub,?_⟩
        intro c k
        by_contra g
        exact no ⟨c,g,k⟩
      · left
        by_contra n
        apply sub
        intro r x
        by_contra p
        exact n ⟨r,x,p⟩
    obtain ⟨r,x,c,y,g⟩ := ok X Y accepted
    exact y ⟨r,x,g⟩
  · intro ok X Y accepted
    obtain ⟨U,b,sub,h⟩ := ok X
    rcases accepted U b with ⟨r,x,p⟩ | ⟨c,y,k⟩
    · exact (p (sub x)).elim
    · obtain ⟨r,x,g⟩ := h k
      exact ⟨r,x,c,y,g⟩

theorem withExterior (K H G : Rel R C) (B : Set (Set R))
    (cover : ∀ r c, G r c ↔ H r c ∨ K r c) :
    (∀ X Y, (hit H X Y ∨ test K B X Y) ↔ hit G X Y) ↔
      ∀ X, ∃ U∈B, X⊆U ∧ hood K U⊆hood G X := by
  constructor
  · intro ok
    apply (safety K G B).mp
    exact fun X Y h => (ok X Y).mp (Or.inr h)
  · intro cond X Y
    constructor
    · rintro (⟨r,x,c,y,h⟩|t)
      · exact ⟨r,x,c,y,(cover _ _).mpr (Or.inl h)⟩
      · exact (safety K G B).mpr cond X Y t
    · rintro ⟨r,x,c,y,g⟩
      rcases (cover _ _).mp g with h|k
      · exact Or.inl ⟨r,x,c,y,h⟩
      · exact Or.inr (protects K B X Y ⟨r,x,c,y,k⟩)

end PEqualNP.Outside.L_meta_9743.GuardEnvelope
