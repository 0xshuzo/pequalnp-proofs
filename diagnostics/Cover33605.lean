import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_33605.Cover
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every variable is a vertex of the bipartite graph. P and Q index private degree-one vertices. -/
def covers (edge : V → V → Prop) (A B L R P Q : Finset V) : Prop :=
  (∀ v, v ∈ L ∨ v ∈ R) ∧
  (∀ u v, edge u v → u ∈ L ∨ v ∈ R) ∧
  (∀ v ∈ A, v ∈ P ∨ v ∈ R) ∧ (∀ v ∈ B, v ∈ L ∨ v ∈ Q)

def separator (edge : V → V → Prop) (A B H Z : Finset V) : Prop :=
  (∀ v ∈ A, v ∉ H → v ∈ Z) ∧
  (∀ v ∈ B, v ∉ H → v ∉ Z) ∧
  ∀ u v, edge u v → u ∉ H → v ∉ H → u ∈ Z → v ∈ Z

theorem extract (edge : V → V → Prop) (A B L R P Q : Finset V)
    (ok : covers edge A B L R P Q) :
    let l := L ∪ Q
    let r := R ∪ P
    let H := l ∩ r
    separator edge A B H r ∧ Fintype.card V + H.card ≤ L.card + R.card + P.card + Q.card := by
  classical
  dsimp only
  let l := L ∪ Q
  let r := R ∪ P
  change separator edge A B (l ∩ r) r ∧ _
  obtain ⟨diag,arcs,src,snk⟩ := ok
  have lu : l ∪ r = Finset.univ := by
    ext v
    simp only [Finset.mem_univ,iff_true,Finset.mem_union,l,r]
    rcases diag v with left|right
    · exact Or.inl (Or.inl left)
    · exact Or.inr (Or.inl right)
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro v ha _
      rcases src v ha with p|rr
      · exact Finset.mem_union_right _ p
      · exact Finset.mem_union_left _ rr
    · intro v hb outside rr
      apply outside
      refine Finset.mem_inter.mpr ⟨?_,rr⟩
      rcases snk v hb with ll|q
      · exact Finset.mem_union_left _ ll
      · exact Finset.mem_union_right _ q
    · intro u v e ou _ ur
      rcases arcs u v e with ul|vr
      · exact (ou (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ul,ur⟩)).elim
      · exact Finset.mem_union_left _ vr
  · have card := Finset.card_union_add_card_inter l r
    rw [lu,Finset.card_univ] at card
    have leL : l.card ≤ L.card+Q.card := Finset.card_union_le
    have leR : r.card ≤ R.card+P.card := Finset.card_union_le
    change Fintype.card V + (l ∩ r).card ≤ _
    omega

theorem construct (edge : V → V → Prop) (A B H Z : Finset V)
    (ok : separator edge A B H Z) :
    ∃ L R : Finset V, covers edge A B L R ∅ ∅ ∧
      L.card+R.card = Fintype.card V + H.card := by
  classical
  let l := (Finset.univ \ Z) ∪ H
  let r := Z ∪ H
  have al (v : V) : v ∈ l ↔ v ∉ Z ∨ v ∈ H := by simp [l]
  have ar (v : V) : v ∈ r ↔ v ∈ Z ∨ v ∈ H := Finset.mem_union
  have diag (v : V) : v ∈ l ∨ v ∈ r := by
    by_cases hz : v ∈ Z
    · exact Or.inr ((ar v).mpr (Or.inl hz))
    · exact Or.inl ((al v).mpr (Or.inl hz))
  have lu : l ∪ r = Finset.univ := by
    ext v
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    exact diag v
  have lr : l ∩ r = H := by
    ext v
    rw [Finset.mem_inter,al,ar]
    tauto
  refine ⟨l,r,⟨diag,?_,?_,?_⟩,?_⟩
  · intro u v e
    by_cases ll : u ∈ l
    · exact Or.inl ll
    · have uz : u ∈ Z := by
        by_contra nz
        exact ll ((al _).mpr (Or.inl nz))
      have uh : u ∉ H := fun h => ll ((al _).mpr (Or.inr h))
      by_cases vh : v ∈ H
      · exact Or.inr ((ar _).mpr (Or.inr vh))
      · exact Or.inr ((ar _).mpr (Or.inl (ok.2.2 u v e uh vh uz)))
  · intro v ha
    by_cases hv : v ∈ H
    · exact Or.inr ((ar _).mpr (Or.inr hv))
    · exact Or.inr ((ar _).mpr (Or.inl (ok.1 v ha hv)))
  · intro v hb
    by_cases hv : v ∈ H
    · exact Or.inl ((al _).mpr (Or.inr hv))
    · exact Or.inl ((al _).mpr (Or.inl (ok.2.1 v hb hv)))
  · simpa only [lu,lr,Finset.card_univ] using (Finset.card_union_add_card_inter l r).symm

theorem budget (edge : V → V → Prop) (A B : Finset V) (q : Nat) :
    (∃ H Z : Finset V, H.card ≤ q ∧ separator edge A B H Z) ↔
    ∃ L R P Q : Finset V, covers edge A B L R P Q ∧
      L.card+R.card+P.card+Q.card ≤ Fintype.card V+q := by
  constructor
  · rintro ⟨H,Z,h,ok⟩
    obtain ⟨l,r,c,eq⟩ := construct edge A B H Z ok
    exact ⟨l,r,∅,∅,c,by simpa [eq] using Nat.add_le_add_left h (Fintype.card V)⟩
  · rintro ⟨l,r,p,t,c,n⟩
    obtain ⟨s,h⟩ := extract edge A B l r p t c
    exact ⟨_,_,by omega,s⟩

end PEqualNP.Outside.L_meta_33605.Cover
