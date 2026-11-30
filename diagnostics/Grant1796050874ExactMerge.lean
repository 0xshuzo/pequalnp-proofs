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
      rintro rfl
      obtain ⟨j,tj,rj,_⟩ := w r ne
      exact (h r j r v (Or.inr (Or.inl ⟨rfl,tj⟩)) rj b n).elim n rj
    have notAtT : u≠t := by
      rintro rfl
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
