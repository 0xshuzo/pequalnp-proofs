import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.SignedFace

variable {R C I : Type}
def Lit (a : R → Prop) (b : C → Prop) (row : (R → Prop) → Prop)
    (pos neg : C → Prop) : Prop :=
  row a ∨ (∃ c, b c ∧ pos c) ∨ ∃ c, (¬ b c) ∧ neg c

def Holds (A : I → (R → Prop) → Prop) (P N : I → C → Prop)
    (a : R → Prop) (b : C → Prop) : Prop :=
  ∀ i, Lit a b (A i) (P i) (N i)

theorem exposed {G K : R → C → Prop} {A : I → (R → Prop) → Prop} {P N : I → C → Prop}
    (r : R) (dark : ¬ Holds A P N (· = r) (fun d => ¬ G r d))
    (lit : ∀ c, K r c → Holds A P N (· = r) (fun d => (¬ G r d) ∨ d=c)) :
    ∃ i, (∀ d, P i d → G r d) ∧ (∀ c, K r c → P i c) := by
  classical
  obtain ⟨i,hi⟩ := not_forall.mp dark
  refine ⟨i,?_,?_⟩
  · intro d hp
    by_contra ng
    exact hi (Or.inr (Or.inl ⟨d,ng,hp⟩))
  · intro c hc
    rcases lit c hc i with a|⟨d,hd,p⟩|⟨d,hd,n⟩
    · exact False.elim (hi (Or.inl a))
    · rcases hd with f|eq
      · exact False.elim (hi (Or.inr (Or.inl ⟨d,f,p⟩)))
      · exact eq ▸ p
    · exact False.elim (hi (Or.inr (Or.inr ⟨d,fun h => hd (Or.inl h),n⟩)))

theorem twoRoots {K : R → C → Prop} {A : I → (R → Prop) → Prop} {P N : I → C → Prop}
    (b : C) (one : ∀ i c, N i c → c=b)
    (blank : ∀ s, ¬ Holds A P N (fun _ => False) s)
    (point : ∀ r c, K r c → Holds A P N (· = r) (· = c)) :
    ∃ i j, (¬ A i (fun _ => False)) ∧ (¬ A j (fun _ => False)) ∧
      (∀ c, ¬ P i c) ∧ (∀ c, P j c → c=b) ∧
      ∀ r c, K r c → A i (· = r) ∨ A j (· = r) := by
  classical
  obtain ⟨i,hi⟩ := not_forall.mp (blank (fun _ => True))
  obtain ⟨j,hj⟩ := not_forall.mp (blank (· ≠ b))
  have pi (c) : ¬ P i c := fun p => hi (Or.inr (Or.inl ⟨c,True.intro,p⟩))
  have pj (c) (p : P j c) : c=b := by
    by_contra h
    exact hj (Or.inr (Or.inl ⟨c,h,p⟩))
  have nj (c) : ¬ N j c := by
    intro n
    exact hj (Or.inr (Or.inr ⟨c,fun h => h (one j c n),n⟩))
  refine ⟨i,j,fun a => hi (Or.inl a),fun a => hj (Or.inl a),pi,pj,?_⟩
  intro r c hit
  by_cases eq : c=b
  · left
    rcases point r c hit i with a|⟨d,_,p⟩|⟨d,hd,n⟩
    · exact a
    · exact False.elim (pi d p)
    · exact False.elim (hd ((one i d n).trans eq.symm))
  · right
    rcases point r c hit j with a|⟨d,hd,p⟩|⟨d,_,n⟩
    · exact a
    · exact False.elim (eq (hd.symm.trans (pj d p)))
    · exact False.elim (nj d n)

end PEqualNP.Outside.L_meta_9838.SignedFace
