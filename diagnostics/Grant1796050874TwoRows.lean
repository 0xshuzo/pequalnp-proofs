import PEqualNP.Defs
namespace SplitCompletion
variable {R S : Type}
abbrev Graph (R S : Type) := R → S → Prop
def accepts (G : Graph R S) (X : Set R) (Y : Set S) := ∃ r∈X,∃ s∈Y,G r s
def interlocks (G A B : Graph R S) :=
  ∀ r s u v, A r s → ¬G r s → B u v → ¬G u v → G r v ∨ G u s
theorem exact_iff (G A B : Graph R S) (ga : ∀ r s, G r s → A r s) (gb : ∀ r s,G r s → B r s) :
    (∀ X Y, (accepts A X Y ∧ accepts B X Y) ↔ accepts G X Y) ↔ interlocks G A B := by
  classical
  constructor
  · intro h r s u v a ng b nh
    let X : Set R := {r,u}
    let Y : Set S := {s,v}
    have uX : u∈X := by simp [X]
    have rX : r∈X := by simp [X]
    have vY : v∈Y := by simp [Y]
    have sY : s∈Y := by simp [Y]
    obtain ⟨i,hi,j,hj,yes⟩ := (h X Y).mp ⟨⟨r,rX,s,sY,a⟩,⟨u,uX,v,vY,b⟩⟩
    have I : i=r ∨ i=u := by simpa [X] using hi
    have J : j=s ∨ j=v := by simpa [Y] using hj
    rcases I with rfl|rfl <;> rcases J with rfl|rfl <;> tauto
  · intro h X Y
    constructor
    · rintro ⟨⟨r,hr,s,hs,a⟩,⟨u,hu,v,hv,b⟩⟩
      by_cases n : G r s
      · exact ⟨r,hr,s,hs,n⟩
      by_cases m : G u v
      · exact ⟨u,hu,v,hv,m⟩
      rcases h r s u v a n b m with x|y
      · exact ⟨r,hr,v,hv,x⟩
      · exact ⟨u,hu,s,hs,y⟩
    · rintro ⟨r,hr,s,hs,g⟩
      exact ⟨⟨r,hr,s,hs,ga _ _ g⟩,⟨r,hr,s,hs,gb _ _ g⟩⟩
def mergePair (G : Graph R S) (r t : R) : Graph R S := fun u v =>
  G u v ∨ (u=r ∧ G t v) ∨ (u=t ∧ G r v)
def breadth (G : Graph R S) (r t : R) := ∀ u, u≠t → ∃ v,G t v ∧ ¬G r v ∧ ¬G u v
theorem pairIff (G B : Graph R S) (r t : R) (gb : ∀ u v,G u v → B u v)
    (w : breadth G r t) (w' : breadth G t r) (ne : r≠t) :
    (∀ X Y,(accepts (mergePair G r t) X Y ∧ accepts B X Y) ↔ accepts G X Y) ↔
    (∀ u v,B u v → ¬G u v → G r v ∧ G t v) := by
  classical
  rw [exact_iff G (mergePair G r t) B (fun _ _ h => Or.inl h) gb]
  constructor
  · intro h u v b n
    have notAtR : u≠r := by
      intro heq
      subst u
      obtain ⟨j,tj,rj,_⟩ := w r ne
      exact (h r j r v (Or.inr (Or.inl ⟨rfl,tj⟩)) rj b n).elim n rj
    have notAtT : u≠t := by
      intro heq
      subst u
      obtain ⟨j,rj,tj,_⟩ := w' t ne.symm
      exact (h t j t v (Or.inr (Or.inr ⟨rfl,rj⟩)) tj b n).elim n tj
    obtain ⟨j,tj,rj,uj⟩ := w u notAtT
    obtain ⟨k,rk,tk,uk⟩ := w' u notAtR
    exact ⟨(h r j u v (Or.inr (Or.inl ⟨rfl,tj⟩)) rj b n).resolve_right uj,
      (h t k u v (Or.inr (Or.inr ⟨rfl,rk⟩)) tk b n).resolve_right uk⟩
  · intro h i j u v a ij b uv
    obtain ⟨rv,tv⟩ := h u v b uv
    rcases a with g|⟨rr,_⟩|⟨tt,_⟩
    · exact (ij g).elim
    · exact Or.inl (rr.symm ▸ rv)
    · exact Or.inl (tt.symm ▸ tv)
end SplitCompletion

namespace SplitCompletion
variable {R S : Type}
abbrev Sig (R S : Type) := Set R → Set S → Prop
def mono (A : Sig R S) := ∀ X X' Y Y', X⊆X' → Y⊆Y' → A X Y → A X' Y'
def edgeShadow (A : Sig R S) : Graph R S := fun u v => A {u} {v}
theorem siblingShadow (G : Graph R S) (A B : Sig R S) (ma : mono A) (mb : mono B)
    (exactRoot : ∀ X Y, A X Y ∧ B X Y ↔ accepts G X Y)
    (r t : R) (ne : r≠t) (w : breadth G r t) (w' : breadth G t r)
    (unionOn : ∀ u v,mergePair G r t u v → edgeShadow A u v) :
    ∀ u v,edgeShadow B u v → ¬G u v → G r v ∧ G t v := by
  classical
  have ax (X : Set R) (Y : Set S) (h : accepts (mergePair G r t) X Y) : A X Y := by
    obtain ⟨u,hu,v,hv,g⟩ := h
    exact ma _ _ _ _ (Set.singleton_subset_iff.mpr hu) (Set.singleton_subset_iff.mpr hv) (unionOn u v g)
  have bx (X : Set R) (Y : Set S) (h : accepts (edgeShadow B) X Y) : B X Y := by
    obtain ⟨u,hu,v,hv,b⟩ := h
    exact mb _ _ _ _ (Set.singleton_subset_iff.mpr hu) (Set.singleton_subset_iff.mpr hv) b
  have edges (u : R) (v : S) (h : G u v) : edgeShadow B u v :=
    ((exactRoot {u} {v}).mpr ⟨u,by simp,v,by simp,h⟩).2
  apply (pairIff G (edgeShadow B) r t edges w w' ne).mp
  intro X Y
  constructor
  · rintro ⟨a,b⟩
    exact (exactRoot X Y).mp ⟨ax X Y a,bx X Y b⟩
  · rintro ⟨u,hu,v,hv,g⟩
    exact ⟨⟨u,hu,v,hv,Or.inl g⟩,⟨u,hu,v,hv,edges u v g⟩⟩
/-- Tests a sibling on arbitrary independent supports and a known first-branch dyad. -/
theorem guard (G : Graph R S) (A B : Sig R S) (ma : mono A) (mb : mono B)
    (safe : ∀ X Y, A X Y ∧ B X Y → accepts G X Y)
    {r : R} {s : S} (spurious : edgeShadow A r s) (hole : ¬G r s)
    {X : Set R} {Y : Set S} (right : B X Y) (indep : ¬accepts G X Y) :
    (∃ v∈Y,G r v) ∨ ∃ u∈X,G u s := by
  classical
  have aa : A (insert r X) (insert s Y) := ma _ _ _ _
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) spurious
  have bb : B (insert r X) (insert s Y) := mb _ _ _ _ (Set.subset_insert _ _) (Set.subset_insert _ _) right
  obtain ⟨u,hu,v,hv,e⟩ := safe _ _ ⟨aa,bb⟩
  rcases Set.mem_insert_iff.mp hu with rfl|ux <;> rcases Set.mem_insert_iff.mp hv with rfl|vy
  · exact (hole e).elim
  · exact Or.inl ⟨_,vy,e⟩
  · exact Or.inr ⟨_,ux,e⟩
  · exact (indep ⟨_,ux,_,vy,e⟩).elim
end SplitCompletion

namespace SplitCompletion.Board
open Finset
abbrev V := Fin 21
def nb (p : V) : Finset V := univ.filter fun q => (#[1179808,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480][p.val]!).testBit q.val
def hood (b : Bool) (r : V) : Finset V := if b then univ.filter fun c => r ∈ nb c else nb r
def graph (b : Bool) (r c : V) := c∈hood b r
theorem nocycle : ∀ b r s, r≠s → ((hood b r) ∩ (hood b s)).card ≤ 1 := by decide +kernel
theorem degree : ∀ b r, 4≤(hood b r).card := by decide +kernel
def listed : List (Nat×Nat) := [(0, 26), (0, 28), (0, 38), (0, 41), (1, 21), (1, 22), (1, 27), (1, 29), (1, 39), (2, 22), (2, 23), (2, 28), (2, 30), (2, 40), (3, 23), (3, 24), (3, 29), (3, 31), (3, 41), (4, 21), (4, 24), (4, 25), (4, 30), (4, 32), (5, 22), (5, 25), (5, 26), (5, 31), (5, 33), (6, 23), (6, 26), (6, 27), (6, 32), (6, 34), (7, 24), (7, 27), (7, 28), (7, 33), (7, 35), (8, 25), (8, 28), (8, 29), (8, 34), (8, 36), (9, 26), (9, 29), (9, 30), (9, 35), (9, 37), (10, 27), (10, 30), (10, 31), (10, 36), (10, 38), (11, 28), (11, 31), (11, 32), (11, 37), (11, 39), (12, 29), (12, 32), (12, 33), (12, 38), (12, 40), (13, 30), (13, 33), (13, 34), (13, 39), (13, 41), (14, 21), (14, 31), (14, 34), (14, 35), (14, 40), (15, 22), (15, 32), (15, 35), (15, 36), (15, 41), (16, 21), (16, 23), (16, 33), (16, 36), (16, 37), (17, 22), (17, 24), (17, 34), (17, 37), (17, 38), (18, 23), (18, 25), (18, 35), (18, 38), (18, 39), (19, 24), (19, 26), (19, 36), (19, 39), (19, 40), (20, 25), (20, 27), (20, 37), (20, 40), (20, 41)]
instance (b : Bool) (i j : V) : Decidable (graph b i j) := by unfold graph; infer_instance
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem correct : ∀ b (r c : V), graph b r c ↔ (if b then (c.val,21+r.val) else (r.val,21+c.val))∈listed := by decide +kernel

theorem escape (b : Bool) (r t x y : V) (er : r≠t) (ex : x≠t) (ey : y≠t) :
    ∃ j, graph b t j ∧ ¬graph b r j ∧ ¬graph b x j ∧ ¬graph b y j := by
  classical
  by_contra neg
  let T := hood b t
  let P := T ∩ hood b r
  let X := T ∩ hood b x
  let Y := T ∩ hood b y
  have sub : T ⊆ (P ∪ X) ∪ Y := by
    intro j hj
    by_cases rj : j∈hood b r
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hj,rj⟩))
    by_cases xj : j∈hood b x
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hj,xj⟩))
    by_cases yj : j∈hood b y
    · exact mem_union_right _ (mem_inter.mpr ⟨hj,yj⟩)
    exact (neg ⟨j,hj,rj,xj,yj⟩).elim
  have a : P.card≤1 := nocycle b t r er.symm
  have d : X.card≤1 := nocycle b t x ex.symm
  have e : Y.card≤1 := nocycle b t y ey.symm
  have h : 4≤T.card := degree b t
  have i := card_le_card sub
  have k := card_union_le (P∪X) Y
  have l := card_union_le P X
  omega

theorem singleColumn (b : Bool) (r t v w : V) (ne : r≠t)
    (vr : graph b r v) (vt : graph b t v) (wr : graph b r w) (wt : graph b t w) : v=w :=
  card_le_one.mp (nocycle b r t ne) _ (mem_inter.mpr ⟨vr,vt⟩) _ (mem_inter.mpr ⟨wr,wt⟩)
end SplitCompletion.Board

namespace SplitCompletion.Board
theorem wide (b : Bool) (r t : V) (ne : r≠t) : breadth (graph b) r t := by
  intro u h
  obtain ⟨j,tj,rj,uj,_⟩ := escape b r t u u ne h h
  exact ⟨j,tj,rj,uj⟩
theorem dyadColumns (b : Bool) (A B : Sig V V) (am : mono A) (bm : mono B)
    (root : ∀ X Y,A X Y ∧ B X Y ↔ accepts (graph b) X Y)
    {r t : V} (ne : r≠t) (merged : ∀ u v, mergePair (graph b) r t u v → edgeShadow A u v)
    {x y v w : V} (xv : edgeShadow B x v) (yw : edgeShadow B y w) (nv : ¬graph b x v) (nw : ¬graph b y w) : v=w := by
  have ss := siblingShadow (graph b) A B am bm root r t ne (wide b r t ne) (wide b t r ne.symm) merged
  exact singleColumn b r t v w ne (ss x v xv nv).1 (ss x v xv nv).2 (ss y w yw nw).1 (ss y w yw nw).2

theorem twoRowHalf (b : Bool) (A B : Sig V V) (am : mono A) (bm : mono B)
    (safe : ∀ X Y,A X Y ∧ B X Y → accepts (graph b) X Y)
    {r t x y : V} (ne : r≠t) (released : ∀ j,graph b t j → edgeShadow A r j)
    (on : B {x,y} ∅) : x=t ∨ y=t := by
  classical
  by_cases ex : x=t
  · exact Or.inl ex
  by_cases ey : y=t
  · exact Or.inr ey
  obtain ⟨j,tj,rj,xj,yj⟩ := escape b r t x y ne ex ey
  have off : ¬accepts (graph b) ({x,y} : Set V) ∅ := by simp [accepts]
  rcases guard (graph b) A B am bm safe (released j tj) rj on off with ⟨v,hv,_⟩|⟨v,hv,edge⟩
  · exact False.elim hv
  · have h : v=x ∨ v=y := by simpa using hv
    exact False.elim (h.elim (fun e => xj (e ▸ edge)) (fun e => yj (e ▸ edge)))

theorem onlyRowPair (b : Bool) (A B : Sig V V) (am : mono A) (bm : mono B)
    (safe : ∀ X Y,A X Y ∧ B X Y → accepts (graph b) X Y)
    {r t x y : V} (ne : r≠t) (merged : ∀ u v,mergePair (graph b) r t u v → edgeShadow A u v)
    (on : B {x,y} ∅) : (x=r ∨ y=r) ∧ (x=t ∨ y=t) := by
  constructor
  · exact twoRowHalf b A B am bm safe ne.symm (fun j h => merged t j (Or.inr (Or.inr ⟨rfl,h⟩))) on
  · exact twoRowHalf b A B am bm safe ne (fun j h => merged r j (Or.inr (Or.inl ⟨rfl,h⟩))) on
end SplitCompletion.Board
