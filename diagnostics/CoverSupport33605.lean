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
    have leL : l.card ≤ L.card+Q.card := Finset.card_union_le _ _
    have leR : r.card ≤ R.card+P.card := Finset.card_union_le _ _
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

namespace PEqualNP.Outside.L_meta_33605

theorem permanent_support {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I Nat) :
    0 < A.permanent ↔ ∃ p : Equiv.Perm I, ∀ i, 0 < A (p i) i := by
  classical
  have eq : A.permanent = Fintype.card (Σ p : Equiv.Perm I, ∀ i, Fin (A (p i) i)) := by
    simp only [Matrix.permanent, Fintype.card_sigma, Fintype.card_pi, Fintype.card_fin]
  rw [eq,Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨p,w⟩⟩
    exact ⟨p,fun i => Nat.zero_lt_of_lt (w i).isLt⟩
  · rintro ⟨p,h⟩
    exact ⟨⟨p,fun i => ⟨0,h i⟩⟩⟩

end PEqualNP.Outside.L_meta_33605

namespace PEqualNP.Outside.L_meta_33605.Cover
variable {V : Type*} [Fintype V] [DecidableEq V]

def matrixCover (A : Matrix V V Nat) (l r : Finset V) :=
  ∀ i j, 0 < A i j → i ∈ l ∨ j ∈ r

theorem support_by_cover (A : Matrix V V Nat) :
    0 < A.permanent ↔ ∀ l r : Finset V, matrixCover A l r →
      Fintype.card V ≤ l.card+r.card := by
  classical
  rw [PEqualNP.Outside.L_meta_33605.permanent_support]
  constructor
  · rintro ⟨p,hp⟩ l r cov
    let other := Finset.univ \ r
    have split : other.card+r.card=Fintype.card V := by
      simpa [other] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ r)
    have sub : other.image p ⊆ l := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact (cov (p j) j (hp j)).resolve_right (Finset.mem_sdiff.mp hj).2
    have le := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ p.injective] at le
    omega
  · intro mincov
    let N (j : V) := Finset.univ.filter (fun i => 0 < A i j)
    have hall (s : Finset V) : s.card ≤ (s.biUnion N).card := by
      let r := Finset.univ \ s
      have split : r.card+s.card=Fintype.card V := by
        simpa [r] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
      have cov : matrixCover A (s.biUnion N) r := by
        intro i j h
        by_cases js : j ∈ s
        · exact Or.inl (Finset.mem_biUnion.mpr ⟨j,js,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,js⟩)
      have lower := mincov _ _ cov
      omega
    obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
    let p : Equiv.Perm V := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩)
    exact ⟨p,fun j => (Finset.mem_filter.mp (mem j)).2⟩

theorem optimal_support (A : Matrix V V Nat) (l r : Finset V) (cov : matrixCover A l r)
    (best : ∀ l' r', matrixCover A l' r' → l.card+r.card ≤ l'.card+r'.card) :
    0 < A.permanent ↔ l.card+r.card=Fintype.card V := by
  rw [support_by_cover]
  constructor
  · intro lower
    have hi := best (Finset.univ : Finset V) ∅ (fun i _ _ => Or.inl (Finset.mem_univ i))
    have low := lower _ _ cov
    simp at hi
    omega
  · intro h l' r' c
    rw [←h]
    exact best _ _ c

end PEqualNP.Outside.L_meta_33605.Cover

namespace PEqualNP.Outside.L_meta_33605.Cover
variable {V : Type*} [Fintype V] [DecidableEq V]

def blocked (edge : V → V → Prop) (A B H : Finset V) :=
  ¬∃ u ∈ A, u ∉ H ∧ ∃ v ∈ B, v ∉ H ∧
    Relation.ReflTransGen (fun i j => i ∉ H ∧ j ∉ H ∧ edge i j) u v

theorem zone_iff (edge : V → V → Prop) (A B H : Finset V) :
    (∃ Z, separator edge A B H Z) ↔ blocked edge A B H := by
  classical
  constructor
  · rintro ⟨Z,h⟩ ⟨u,ua,uh,v,vb,vh,path⟩
    apply h.2.1 v vb vh
    have beginZone := h.1 u ua uh
    clear vb vh
    induction path with
    | refl => exact beginZone
    | tail _ e ih => exact h.2.2 _ _ e.2.2 e.1 e.2.1 ih
  · intro no
    let VReach (v : V) := ∃ u ∈ A, u ∉ H ∧
      Relation.ReflTransGen (fun i j => i ∉ H ∧ j ∉ H ∧ edge i j) u v
    let Z := Finset.univ.filter VReach
    have mem (v : V) : v ∈ Z ↔ VReach v := by simp [Z]
    refine ⟨Z,?_,?_,?_⟩
    · exact fun v va vh => (mem v).mpr ⟨v,va,vh,.refl⟩
    · intro v vb vh vz
      obtain ⟨u,ua,uh,path⟩ := (mem v).mp vz
      exact no ⟨u,ua,uh,v,vb,vh,path⟩
    · intro u v e uh vh uz
      obtain ⟨w,wa,wh,path⟩ := (mem u).mp uz
      exact (mem v).mpr ⟨w,wa,wh,path.tail ⟨uh,vh,e⟩⟩

theorem path_budget (edge : V → V → Prop) (A B : Finset V) (q : Nat) :
    (∃ H : Finset V, H.card ≤ q ∧ blocked edge A B H) ↔
    ∃ L R P Q : Finset V, covers edge A B L R P Q ∧
      L.card+R.card+P.card+Q.card ≤ Fintype.card V+q := by
  rw [← budget]
  constructor
  · rintro ⟨H,small,b⟩
    obtain ⟨Z,c⟩ := (zone_iff edge A B H).mpr b
    exact ⟨H,Z,small,c⟩
  · rintro ⟨H,Z,small,c⟩
    exact ⟨H,small,(zone_iff edge A B H).mp ⟨Z,c⟩⟩
end PEqualNP.Outside.L_meta_33605.Cover
