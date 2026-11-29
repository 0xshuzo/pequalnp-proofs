import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18397.Sharp
abbrev I := Fin 10
def hit (E : Finset (I × I)) (X Y : Finset I) := ∃ p∈X, ∃ l∈Y, (p,l)∈E

def E : Finset (I × I) := ([(0,4),(0,5),(0,6),(1,4),(1,7),(1,8),(2,5),(2,7),(2,9),(3,6),(3,8),(3,9),(4,2),(4,3),(5,1),(5,3),(6,1),(6,2),(7,0),(7,3),(8,0),(8,2),(9,0),(9,1)] : List (I × I)).toFinset
def A : Finset (I × I) := ([(0,0),(1,1),(2,2),(3,3)] : List (I × I)).toFinset
def B : Finset (I × I) := ([(4,4),(5,5),(6,6),(7,7),(8,8),(9,9)] : List (I × I)).toFinset

set_option maxHeartbeats 0 in
theorem noSquare : ∀ p q l k : I, p≠q → l≠k → ¬((p,l)∈E ∧ (p,k)∈E ∧ (q,l)∈E ∧ (q,k)∈E) := by decide +kernel
theorem cross : ∀ e ∈ A, ∀ f ∈ B, (e.1,f.2)∈E ∨ (f.1,e.2)∈E := by decide +kernel

theorem exactly (X Y : Finset I) : hit E X Y ↔ (hit E X Y ∨ hit A X Y) ∧ (hit E X Y ∨ hit B X Y) := by
  constructor
  · exact fun h => ⟨Or.inl h,Or.inl h⟩
  · rintro ⟨e|⟨p,hp,l,hl,a⟩,e'|⟨q,hq,k,hk,b⟩⟩
    · exact e
    · exact e
    · exact e'
    · rcases cross (p,l) a (q,k) b with yes|yes
      · exact ⟨p,hp,k,hk,yes⟩
      · exact ⟨q,hq,l,hl,yes⟩

theorem dirty (x y : I) : ((hit E {x} {y} ∨ hit A {x} {y}) ∧ (x,y)∉E ↔ (x,y)∈A) ∧
    ((hit E {x} {y} ∨ hit B {x} {y}) ∧ (x,y)∉E ↔ (x,y)∈B) := by
  have da : Disjoint A E := by decide
  have db : Disjoint B E := by decide
  simp only [hit,Finset.mem_singleton,exists_eq_left]
  exact ⟨by grind [Finset.disjoint_left.mp da],by grind [Finset.disjoint_left.mp db]⟩

theorem diagonalCover (T : Finset (I × I)) (U V : Finset I) (diag : ∀ e∈T,e.1=e.2)
    (cov : ∀ e∈T,e.1∈U ∨ e.2∈V) : T.card≤U.card+V.card := by
  classical
  have sub : T.image Prod.fst ⊆ U∪V := by
    intro z h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    rcases cov e he with h|h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ ((diag e he).symm ▸ h)
  have pay := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn] at pay
  · exact pay.trans (Finset.card_union_le U V)
  · intro x hx y hy h
    exact Prod.ext h ((diag x hx).symm.trans (h.trans (diag y hy)))

theorem sizes (U V : Finset I) :
    ((∀ e∈A,e.1∈U ∨ e.2∈V) → 4≤U.card+V.card) ∧
    ((∀ e∈B,e.1∈U ∨ e.2∈V) → 6≤U.card+V.card) := by
  have a : A.card=4 := by decide
  have b : B.card=6 := by decide
  constructor
  · intro h
    rw [←a]
    exact diagonalCover A U V (by decide) h
  · intro h
    rw [←b]
    exact diagonalCover B U V (by decide) h

end PEqualNP.Outside.L_meta_18397.Sharp
