import Mathlib.Combinatorics.Hall.Basic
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

theorem permanent_support {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I Nat) :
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

namespace PEqualNP.Outside.L_meta_33605.Cover
variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

def padded (A : Matrix V V Nat) : Matrix (V ⊕ D) (V ⊕ D) Nat
  | .inl i,.inl j => A i j
  | .inl _,.inr _ => 1
  | .inr _,.inl _ => 1
  | .inr _,.inr _ => 0

def realPart (S : Finset (V ⊕ D)) := Finset.univ.filter (fun v => Sum.inl v ∈ S)
def dummyPart (S : Finset (V ⊕ D)) := Finset.univ.filter (fun d => Sum.inr d ∈ S)

private theorem part_card (S : Finset (V ⊕ D)) :
    S.card = (realPart S).card+(dummyPart S).card := by
  have split : (realPart S).disjSum (dummyPart S) = S := by
    ext x
    cases x <;> simp [realPart,dummyPart]
  rw [←Finset.card_disjSum,split]

theorem padded_threshold (A : Matrix V V Nat) (bound : Fintype.card D ≤ Fintype.card V) :
    0 < (padded (D := D) A).permanent ↔
      ∀ l r, matrixCover A l r → Fintype.card V ≤ l.card+r.card+Fintype.card D := by
  classical
  rw [support_by_cover]
  constructor
  · intro test l r cov
    let l' : Finset (V ⊕ D) := l.disjSum (Finset.univ : Finset D)
    let r' : Finset (V ⊕ D) := r.disjSum (Finset.univ : Finset D)
    have lifted : matrixCover (padded A) l' r' := by
      intro i j h
      cases i with
      | inl i =>
        cases j with
        | inl j => simpa [l',r'] using cov i j h
        | inr j => exact Or.inr (by simp [r'])
      | inr i => exact Or.inl (by simp [l'])
    have le := test l' r' lifted
    simp only [l',r',Finset.card_disjSum,Finset.card_univ,Fintype.card_sum] at le
    omega
  · intro test l r cov
    let l0 := realPart l
    let r0 := realPart r
    let l1 := dummyPart l
    let r1 := dummyPart r
    have cl : l.card=l0.card+l1.card := part_card l
    have cr : r.card=r0.card+r1.card := part_card r
    have base : matrixCover A l0 r0 := by
      intro i j h
      simpa [l0,r0,realPart] using cov (.inl i) (.inl j) h
    have low := test _ _ base
    have lr : l0=Finset.univ ∨ r1=Finset.univ := by
      by_cases h : l0=Finset.univ
      · exact Or.inl h
      · right
        have miss : ∃ i : V, i ∉ l0 := by
          by_contra! no
          exact h (Finset.eq_univ_of_forall no)
        obtain ⟨i,hi⟩ := miss
        apply Finset.eq_univ_of_forall
        intro j
        have ej := cov (.inl i) (.inr j) (by change 0<1; decide)
        simpa [l0,realPart,r1,dummyPart] using ej.resolve_left (by simpa [l0,realPart] using hi)
    have rl : r0=Finset.univ ∨ l1=Finset.univ := by
      by_cases h : r0=Finset.univ
      · exact Or.inl h
      · right
        have miss : ∃ j : V, j ∉ r0 := by
          by_contra! no
          exact h (Finset.eq_univ_of_forall no)
        obtain ⟨j,hj⟩ := miss
        apply Finset.eq_univ_of_forall
        intro i
        have ei := cov (.inr i) (.inl j) (by change 0<1; decide)
        simpa [r0,realPart,l1,dummyPart] using ei.resolve_right (by simpa [r0,realPart] using hj)
    simp only [Fintype.card_sum]
    rcases lr with h|h <;> rcases rl with k|k <;>
      have ch := congrArg Finset.card h <;> have ck := congrArg Finset.card k <;>
      simp only [Finset.card_univ] at ch ck <;> omega
end PEqualNP.Outside.L_meta_33605.Cover

namespace PEqualNP.Outside.L_meta_33605.Cover
variable {V : Type*} [Fintype V] [DecidableEq V]
def affordable (A : Matrix V V Nat) (k : Nat) :=
  ∃ l r, matrixCover A l r ∧ l.card+r.card≤k
def maskRow (A : Matrix V V Nat) (x : V) : Matrix V V Nat := fun i j => if i=x then 0 else A i j
def maskCol (A : Matrix V V Nat) (y : V) : Matrix V V Nat := fun i j => if j=y then 0 else A i j

theorem pivot (A : Matrix V V Nat) (x y : V) (pos : 0<A x y) (k : Nat) :
    affordable A (k+1) ↔ affordable (maskRow A x) k ∨ affordable (maskCol A y) k := by
  classical
  constructor
  · rintro ⟨l,r,cov,le⟩
    rcases cov x y pos with hx|hy
    · left
      refine ⟨l.erase x,r,?_,?_⟩
      · intro i j h
        by_cases ix : i=x
        · simp [maskRow,ix] at h
        · rw [maskRow,if_neg ix] at h
          rcases cov i j h with hl|hr
          · exact Or.inl (Finset.mem_erase.mpr ⟨ix,hl⟩)
          · exact Or.inr hr
      · have d := Finset.card_erase_add_one hx
        omega
    · right
      refine ⟨l,r.erase y,?_,?_⟩
      · intro i j h
        by_cases jy : j=y
        · simp [maskCol,jy] at h
        · rw [maskCol,if_neg jy] at h
          rcases cov i j h with hl|hr
          · exact Or.inl hl
          · exact Or.inr (Finset.mem_erase.mpr ⟨jy,hr⟩)
      · have d := Finset.card_erase_add_one hy
        omega
  · rintro (⟨l,r,cov,le⟩|⟨l,r,cov,le⟩)
    · refine ⟨insert x l,r,?_,?_⟩
      · intro i j h
        by_cases ix : i=x
        · exact Or.inl (Finset.mem_insert.mpr (Or.inl ix))
        · rcases cov i j (by simpa [maskRow,ix] using h) with hl|hr
          · exact Or.inl (Finset.mem_insert.mpr (Or.inr hl))
          · exact Or.inr hr
      · have bound := Finset.card_insert_le x l
        omega
    · refine ⟨l,insert y r,?_,?_⟩
      · intro i j h
        by_cases jy : j=y
        · exact Or.inr (Finset.mem_insert.mpr (Or.inl jy))
        · rcases cov i j (by simpa [maskCol,jy] using h) with hl|hr
          · exact Or.inl hl
          · exact Or.inr (Finset.mem_insert.mpr (Or.inr hr))
      · have bound := Finset.card_insert_le y r
        omega

end PEqualNP.Outside.L_meta_33605.Cover

namespace PEqualNP.Outside.L_meta_33605.Cover
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem one_query (A : Matrix V V Nat) (k : Nat) (hk : k<Fintype.card V) :
    affordable A k ↔ (padded (D := Fin (Fintype.card V-(k+1))) A).permanent=0 := by
  classical
  have th := padded_threshold (D := Fin (Fintype.card V-(k+1))) A
    (by simp only [Fintype.card_fin]; omega)
  simp only [Fintype.card_fin] at th
  constructor
  · rintro ⟨l,r,c,h⟩
    by_contra nonzero
    have low := th.mp (Nat.pos_of_ne_zero nonzero) l r c
    omega
  · intro zero
    by_contra bad
    have pos := th.mpr (by
      intro l r cov
      have gt : k<l.card+r.card := by
        by_contra! h
        exact bad ⟨l,r,cov,h⟩
      omega)
    omega
end PEqualNP.Outside.L_meta_33605.Cover

namespace PEqualNP.Outside.L_meta_33605.Cover
variable {V : Type*} [Fintype V] [DecidableEq V]
def recover (bit : Matrix V V Nat → Nat → Bool) (pick : Matrix V V Nat → Option (V × V)) :
    Nat → Matrix V V Nat → Finset V × Finset V
  | 0,_ => (∅,∅)
  | k+1,A =>
    match pick A with
    | none => (∅,∅)
    | some (x,y) =>
      if bit (maskRow A x) k then
        let z := recover bit pick k (maskRow A x)
        (insert x z.1,z.2)
      else
        let z := recover bit pick k (maskCol A y)
        (z.1,insert y z.2)

theorem recover_spec (bit : Matrix V V Nat → Nat → Bool) (pick : Matrix V V Nat → Option (V × V))
    (ok : ∀ A k, bit A k=true ↔ affordable A k)
    (noneSpec : ∀ A, pick A=none → ∀ i j, A i j=0)
    (someSpec : ∀ A x y, pick A=some (x,y) → 0<A x y) :
    ∀ k A, affordable A k →
      let z := recover bit pick k A
      matrixCover A z.1 z.2 ∧ z.1.card+z.2.card≤k := by
  classical
  intro k
  induction k with
  | zero =>
    rintro A ⟨l,r,c,h⟩
    have le : l=∅ := Finset.card_eq_zero.mp (by omega)
    have re : r=∅ := Finset.card_eq_zero.mp (by omega)
    subst l; subst r
    exact ⟨c,by simp [recover]⟩
  | succ k ih =>
    intro A feasible
    cases how : pick A with
    | none =>
      refine ⟨?_,by simp [recover,how]⟩
      intro i j h
      rw [noneSpec A how i j] at h
      omega
    | some pair =>
      rcases pair with ⟨x,y⟩
      cases tag : bit (maskRow A x) k with
      | true =>
        have sub := ih _ ((ok _ _).mp tag)
        simp only [recover,how,tag,if_true] at ⊢
        constructor
        · intro i j h
          by_cases ix : i=x
          · exact Or.inl (Finset.mem_insert.mpr (Or.inl ix))
          · rcases sub.1 i j (by simpa [maskRow,ix] using h) with l|r
            · exact Or.inl (Finset.mem_insert.mpr (Or.inr l))
            · exact Or.inr r
        · have le := sub.2
          have ins := Finset.card_insert_le x (recover bit pick k (maskRow A x)).1
          omega
      | false =>
        have no : ¬affordable (maskRow A x) k := fun h => Bool.noConfusion (tag.symm.trans ((ok _ _).mpr h))
        have sub := ih _ (((pivot A x y (someSpec A x y how) k).mp feasible).resolve_left no)
        simp only [recover,how,tag,Bool.false_eq_true,if_false] at ⊢
        constructor
        · intro i j h
          by_cases jy : j=y
          · exact Or.inr (Finset.mem_insert.mpr (Or.inl jy))
          · rcases sub.1 i j (by simpa [maskCol,jy] using h) with l|r
            · exact Or.inl l
            · exact Or.inr (Finset.mem_insert.mpr (Or.inr r))
        · have le := sub.2
          have ins := Finset.card_insert_le y (recover bit pick k (maskCol A y)).2
          omega
end PEqualNP.Outside.L_meta_33605.Cover

namespace PEqualNP.Outside.L_meta_33605.Cover
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def incident (edge : V → V → Prop) (A B : Finset V) :
    Matrix (V ⊕ V) (V ⊕ V) Nat := by
  classical
  exact fun i j => match i,j with
  | .inl x,.inl y => if x=y ∨ edge x y then 1 else 0
  | .inl x,.inr y => if x=y ∧ x ∈ B then 1 else 0
  | .inr x,.inl y => if x=y ∧ x ∈ A then 1 else 0
  | .inr _,.inr _ => 0

theorem incident_cover (edge : V → V → Prop) (A B : Finset V) (l r : Finset (V ⊕ V)) :
    matrixCover (incident edge A B) l r ↔
      covers edge A B (realPart l) (realPart r) (dummyPart l) (dummyPart r) := by
  classical
  constructor
  · intro test
    refine ⟨?_,?_,?_,?_⟩
    · intro v
      simpa [realPart] using test (.inl v) (.inl v) (by simp [incident])
    · intro x y e
      simpa [realPart] using test (.inl x) (.inl y) (by simp [incident,e])
    · intro v h
      simpa [dummyPart,realPart] using test (.inr v) (.inl v) (by simp [incident,h])
    · intro v h
      simpa [dummyPart,realPart] using test (.inl v) (.inr v) (by simp [incident,h])
  · rintro ⟨diag,arc,src,snk⟩ i j h
    cases i with
    | inl x =>
      cases j with
      | inl y =>
        by_cases eq : x=y
        · subst y
          simpa [realPart] using diag x
        · by_cases e : edge x y
          · simpa [realPart] using arc x y e
          · simp [incident,eq,e] at h
      | inr y =>
        by_cases eq : x=y
        · subst y
          by_cases b : x ∈ B
          · simpa [dummyPart,realPart] using snk x b
          · simp [incident,b] at h
        · simp [incident,eq] at h
    | inr x =>
      cases j with
      | inl y =>
        by_cases eq : x=y
        · subst y
          by_cases a : x ∈ A
          · simpa [dummyPart,realPart] using src x a
          · simp [incident,a] at h
        · simp [incident,eq] at h
      | inr y => simp [incident] at h

theorem path_iff_affordable (edge : V → V → Prop) (A B : Finset V) (q : Nat) :
    (∃ H, H.card ≤ q ∧ blocked edge A B H) ↔
      affordable (incident edge A B) (Fintype.card V+q) := by
  classical
  rw [path_budget]
  constructor
  · rintro ⟨l,r,p,t,cost,bound⟩
    refine ⟨l.disjSum p,r.disjSum t,(incident_cover edge A B _ _).mpr ?_,?_⟩
    · simpa [realPart,dummyPart] using cost
    · simp only [Finset.card_disjSum]
      omega
  · rintro ⟨l,r,cost,bound⟩
    refine ⟨_,_,_,_,(incident_cover edge A B l r).mp cost,?_⟩
    have cl := part_card l
    have cr := part_card r
    omega

end PEqualNP.Outside.L_meta_33605.Cover
