import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_167.Fold
open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]
def Covered (π : List (Clause V)) (q : Clause V) : Prop :=
  ∃ c ∈ π, c ⊆ q

theorem Covered.mono {π : List (Clause V)} {q r : Clause V} (h : Covered π q)
    (s : q ⊆ r) : Covered π r := by
  obtain ⟨c, hc, sc⟩ := h
  exact ⟨c,hc,sc.trans s⟩

theorem Covered.keep {π : List (Clause V)} {q : Clause V} (h : Covered π q)
    (σ : List (Clause V)) : Covered (σ ++ π) q := by
  obtain ⟨c,hc,s⟩ := h
  exact ⟨c,List.mem_append_right _ hc,s⟩

theorem join {F : Set (Clause V)} {π : List (Clause V)} (der : IsDerivation F π)
    (t : Clause V) (x : V) (hp : Covered π (insert (x,true) t))
    (hn : Covered π (insert (x,false) t)) :
    ∃ σ : List (Clause V), σ.length ≤ 1 ∧ IsDerivation F (σ ++ π) ∧ Covered (σ ++ π) t := by
  classical
  obtain ⟨a,ha,sa⟩ := hp
  obtain ⟨b,hb,sb⟩ := hn
  by_cases pos : (x,true) ∈ a
  · by_cases neg : (x,false) ∈ b
    · let r := a.erase (x,true) ∪ b.erase (x,false)
      refine ⟨[r],by decide,IsDerivation.res der ha hb ⟨x,pos,neg,rfl⟩,r,by simp,?_⟩
      intro l hl
      rcases Finset.mem_union.mp hl with p|n
      · have e := Finset.mem_erase.mp p
        exact (Finset.mem_insert.mp (sa e.2)).resolve_left e.1
      · have e := Finset.mem_erase.mp n
        exact (Finset.mem_insert.mp (sb e.2)).resolve_left e.1
    · refine ⟨[],by decide,der,b,hb,?_⟩
      intro l hl
      exact (Finset.mem_insert.mp (sb hl)).resolve_left (by rintro rfl; exact neg hl)
  · refine ⟨[],by decide,der,a,ha,?_⟩
    intro l hl
    exact (Finset.mem_insert.mp (sa hl)).resolve_left (by rintro rfl; exact pos hl)

theorem switchCut {F : Set (Clause V)} {π : List (Clause V)} (der : IsDerivation F π)
    (t : Clause V) (x u v : V)
    (pu : Covered π (insert (u,true) (insert (x,true) t)))
    (pv : Covered π (insert (v,true) (insert (x,true) t)))
    (nx : Covered π (insert (x,false) t))
    (nuv : Covered π (insert (u,false) (insert (v,false) t))) :
    ∃ σ : List (Clause V), σ.length ≤ 3 ∧ IsDerivation F (σ ++ π) ∧ Covered (σ ++ π) t := by
  classical
  let tx := insert (x,true) t
  let q := insert (v,false) tx
  have hp : Covered π (insert (u,true) q) := pu.mono (by
    intro l hl
    simp only [q,tx,Finset.mem_insert] at hl ⊢
    tauto)
  have hn : Covered π (insert (u,false) q) := nuv.mono (by
    intro l hl
    simp only [q,tx,Finset.mem_insert] at hl ⊢
    tauto)
  obtain ⟨a,la,da,ca⟩ := join der q u hp hn
  obtain ⟨b,lb,db,cb⟩ := join da tx v (pv.keep a) ca
  obtain ⟨c,lc,dc,cc⟩ := join db t x cb ((nx.keep a).keep b)
  refine ⟨c ++ b ++ a,?_,?_,?_⟩
  · simp only [List.length_append]
    omega
  · simpa only [List.append_assoc] using dc
  · simpa only [List.append_assoc] using cc

end PEqualNP.Outside.L_pcx_167.Fold
