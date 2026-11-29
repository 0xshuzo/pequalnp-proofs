import PEqualNP.Defs

namespace ArmInterval9743
variable {V : Type} [DecidableEq V]
def graph (E : V→V→Prop) (X : Finset V) := ∃ a∈X,∃ b∈X,E a b
def touches (E : V→V→Prop) (X : Finset V) (s : V) := ∃v∈X,E s v ∨ E v s

theorem insertGraph (E : V→V→Prop) (noLoop : ∀ s,¬E s s) (X : Finset V) (s : V) :
    graph E (insert s X) ↔ graph E X ∨ touches E X s := by
  constructor
  · rintro ⟨a,ha,b,hb,e⟩
    rcases Finset.mem_insert.mp ha with rfl|am <;> rcases Finset.mem_insert.mp hb with rfl|bm
    · exact False.elim (noLoop _ e)
    · exact Or.inr ⟨_,bm,Or.inl e⟩
    · exact Or.inr ⟨_,am,Or.inr e⟩
    · exact Or.inl ⟨_,am,_,bm,e⟩
  · rintro (⟨a,ha,b,hb,e⟩|⟨v,hv,e⟩)
    · exact ⟨_,Finset.mem_insert_of_mem ha,_,Finset.mem_insert_of_mem hb,e⟩
    · rcases e with e|e
      · exact ⟨_,Finset.mem_insert_self _ _,_,Finset.mem_insert_of_mem hv,e⟩
      · exact ⟨_,Finset.mem_insert_of_mem hv,_,Finset.mem_insert_self _ _,e⟩

theorem interval (E : V→V→Prop) (noloop : ∀v,¬E v v) (a b : Finset V→Prop)
    (monA : ∀ {X Y},X⊆Y → a X → a Y) (monB : ∀ {X Y},X⊆Y → b X → b Y)
    (correct : ∀X,graph E X ↔ a X ∧ b X) (X : Finset V) :
    (graph E X ∨ ∃v∈X,a {v}) → a X := by
  rintro (yes|⟨v,hv,yes⟩)
  · exact ((correct X).mp yes).1
  · exact monA (Finset.singleton_subset_iff.mpr hv) yes

theorem allTouches (E : V→V→Prop) (noloop : ∀v,¬E v v) (a b : Finset V→Prop)
    (monA : ∀ {X Y},X⊆Y → a X → a Y) (monB : ∀ {X Y},X⊆Y → b X → b Y)
    (correct : ∀X,graph E X ↔ a X ∧ b X) (X : Finset V) (yes : a X) :
    graph E X ∨ ∀v,b {v} → touches E X v := by
  classical
  by_cases ok : graph E X
  · exact Or.inl ok
  · right
    intro v bv
    have yes' := monA (Finset.subset_insert _ _) yes
    have other := monB (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v X)) bv
    exact ((insertGraph E noloop X v).mp ((correct _).mpr ⟨yes',other⟩)).resolve_left ok

theorem crosses (E : V→V→Prop) (noloop : ∀v,¬E v v) (a b : Finset V→Prop)
    (monA : ∀ {X Y},X⊆Y → a X → a Y) (monB : ∀ {X Y},X⊆Y → b X → b Y)
    (correct : ∀X,graph E X ↔ a X ∧ b X) {u v : V} (au : a {u}) (bv : b {v}) :
    E v u ∨ E u v := by
  have lone : ¬ graph E {u} := by
    rintro ⟨x,hx,y,hy,adj⟩
    obtain rfl := Finset.mem_singleton.mp hx
    obtain rfl := Finset.mem_singleton.mp hy
    exact noloop _ adj
  obtain ⟨w,mem,hit⟩ := ((allTouches E noloop a b monA monB correct {u} au).resolve_left lone) v bv
  simpa [Finset.mem_singleton.mp mem] using hit
end ArmInterval9743
