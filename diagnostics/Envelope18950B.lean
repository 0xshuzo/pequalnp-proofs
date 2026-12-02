import PEqualNP.Defs
namespace Grant18950.Envelope
variable {V : Type} [DecidableEq V] (G : V→V→Prop)
def edge (X : Finset V) := ∃ a∈X,∃ b∈X,G a b
def dominates (I X : Finset V) := ∀a,(∃i∈I,G i a)→∃z∈X,G z a
def lower (I X : Finset V) := edge G (X∪I)
def upper (I X : Finset V) := edge G X ∨ dominates G I X

theorem monotone_edge {X Y : Finset V} (sub : X⊆Y) : edge G X→edge G Y := by
  rintro ⟨a,ha,b,hb,e⟩
  exact ⟨a,sub ha,b,sub hb,e⟩

/-- An ignored set has a forced first factor and bounds all opposite errors on every board. -/
theorem envelope {I : Finset V} {A B : Finset V→Prop} (symm : Symmetric G) (irr : ∀ z : V, ¬G z z)
    (correct : ∀ X,A X ∧ B X ↔ edge G X) (ignores : ∀ X,A (X∪I) ↔ A X)
    (mono : ∀ X Y : Finset V,X⊆Y → B X → B Y) :
    (∀X,lower G I X → A X) ∧ (∀X,B X → upper G I X) := by
  have force (X : Finset V) (hot : lower G I X) : A X :=
    (ignores X).mp (((correct _).mpr hot).1)
  refine ⟨force,?_⟩
  intro X bx
  by_cases old : edge G X
  · exact Or.inl old
  right
  intro a ha
  obtain ⟨i,hi,adj⟩:=ha
  let Y:=insert a X
  have hot : lower G I Y := ⟨i,Finset.mem_union.mpr (Or.inr hi),a,
    Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _)),adj⟩
  obtain ⟨u,hu,v,hv,uv⟩:=(correct Y).mp ⟨force Y hot,mono _ _ (Finset.subset_insert _ _) bx⟩
  rcases Finset.mem_insert.mp hu with rfl|u0 <;> rcases Finset.mem_insert.mp hv with rfl|v0
  · exact (irr _ uv).elim
  · exact ⟨v,v0,symm uv⟩
  · exact ⟨u,u0,uv⟩
  · exact (old ⟨u,u0,v,v0,uv⟩).elim

theorem exactFactors {I X : Finset V} (symm : Symmetric G) (ind : ¬edge G I) :
    lower G I X ∧ upper G I X ↔ edge G X := by
  constructor
  · rintro ⟨⟨a,ha,b,hb,e⟩,ok|dom⟩
    · exact ok
    rcases Finset.mem_union.mp ha with ax|ai <;> rcases Finset.mem_union.mp hb with bx|bi
    · exact ⟨a,ax,b,bx,e⟩
    · obtain ⟨u,hu,ua⟩:=dom a ⟨b,bi,symm e⟩
      exact ⟨u,hu,a,ax,ua⟩
    · obtain ⟨u,hu,ub⟩:=dom b ⟨a,ai,e⟩
      exact ⟨u,hu,b,bx,ub⟩
    · exact (ind ⟨a,ai,b,bi,e⟩).elim
  · intro yes
    exact ⟨monotone_edge _ Finset.subset_union_left yes,Or.inl yes⟩

theorem monotoneFactors {I X Y : Finset V} (sub : X⊆Y) :
    (lower G I X → lower G I Y) ∧ (upper G I X → upper G I Y) := by
  refine ⟨monotone_edge G (Finset.union_subset_union sub (Finset.Subset.refl I)),?_⟩
  rintro (yes|dom)
  · exact Or.inl (monotone_edge _ sub yes)
  right
  intro a ha
  obtain ⟨z,h,e⟩:=dom a ha
  exact ⟨z,sub h,e⟩

theorem invariant (I X : Finset V) : lower G I (X∪I) ↔ lower G I X := by simp [lower,Finset.union_assoc]

/-- Every nonempty ignored independent set admits the two strict witnesses when it has a neighbor. -/
theorem strictFactors {I : Finset V} (irr : ∀ z : V, ¬G z z) (free : ¬edge G I)
    {i a : V} (hi : i∈I) (adj : G i a) :
    (upper G I I ∧ ¬lower G I I) ∧ (lower G I {a} ∧ ¬upper G I {a}) := by
  refine ⟨⟨Or.inr (fun _ q=>q),by simpa [lower] using free⟩,?_⟩
  refine ⟨⟨i,Finset.mem_union.mpr (Or.inr hi),a,Finset.mem_union.mpr (Or.inl (Finset.mem_singleton_self _)),adj⟩,?_⟩
  rintro (⟨u,hu,v,hv,e⟩|dom)
  · rw [Finset.mem_singleton.mp hu,Finset.mem_singleton.mp hv] at e
    exact irr _ e
  · obtain ⟨u,hu,ua⟩:=dom a ⟨i,hi,adj⟩
    rw [Finset.mem_singleton.mp hu] at ua
    exact irr _ ua
end Grant18950.Envelope
