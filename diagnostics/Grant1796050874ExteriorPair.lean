import Mathlib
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

namespace SplitCompletion
variable {R S : Type}
def augmented (G : Graph R S) (T : Sig R S) : Sig R S := fun X Y => accepts G X Y ∨ T X Y
theorem augmentedUp (G : Graph R S) (T : Sig R S) (m : mono T) : mono (augmented G T) := by
  intro X Z Y W xz yw on
  rcases on with ⟨r,rx,s,sy,g⟩|yes
  · exact Or.inl ⟨r,xz rx,s,yw sy,g⟩
  · exact Or.inr (m _ _ _ _ xz yw yes)
theorem siblingWithExterior (G : Graph R S) (outside A B : Sig R S) (am : mono A) (bm : mono B)
    (safe : ∀ X Y,outside X Y ∨ A X Y ∧ B X Y → accepts G X Y)
    {r t : R} (ne : r≠t) (wide : breadth G r t) (wide' : breadth G t r)
    (release : ∀ u v,mergePair G r t u v → ¬G u v → edgeShadow A u v)
    {u : R} {v : S} (b : edgeShadow B u v) (n : ¬G u v) : G r v ∧ G t v := by
  classical
  have root (X : Set R) (Y : Set S) :
      augmented G A X Y ∧ augmented G B X Y ↔ accepts G X Y := by
    constructor
    · rintro ⟨h,k⟩
      rcases h with g|a
      · exact g
      rcases k with g|b'
      · exact g
      exact safe X Y (Or.inr ⟨a,b'⟩)
    · intro g
      exact ⟨Or.inl g,Or.inl g⟩
  have merged (x : R) (y : S) (h : mergePair G r t x y) : edgeShadow (augmented G A) x y := by
    by_cases p : G x y
    · exact Or.inl ⟨x,by simp,y,by simp,p⟩
    · exact Or.inr (release x y h p)
  exact siblingShadow G _ _ (augmentedUp G A am) (augmentedUp G B bm) root
    r t ne wide wide' merged u v (Or.inr b) n
end SplitCompletion
