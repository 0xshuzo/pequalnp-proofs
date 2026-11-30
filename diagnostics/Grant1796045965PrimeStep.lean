import PEqualNP.Defs
namespace Grant1796045965.PrimeStep
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
def valid (F : Set (Clause V)) (C : Clause V) :=
  ∀ x, (∀ A∈F, ClauseSat x A) → ClauseSat x C

theorem semantic {x : V→Bool} {P Q J : Clause V} (rr : IsResolvent P Q J)
    (hp : ClauseSat x P) (hq : ClauseSat x Q) : ClauseSat x J := by
  obtain ⟨v,y,n,rfl⟩ := rr
  obtain ⟨a,ha,on⟩ := hp
  obtain ⟨b,hb,on'⟩ := hq
  by_cases e : a=(v,true)
  · by_cases f : b=(v,false)
    · subst a; subst b; simp_all
    · exact ⟨b,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨f,hb⟩),on'⟩
  · exact ⟨a,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,ha⟩),on⟩

theorem shadow {F K : Set (Clause V)} (coverage : ∀ C, valid F C → ∃ P∈K,P⊆C)
    {A B R P Q : Clause V} (rr : IsResolvent A B R)
    (vp : valid F P) (vq : valid F Q) (pa : P⊆A) (qb : Q⊆B) :
    P⊆R ∨ Q⊆R ∨ ∃ J T, IsResolvent P Q J ∧ T∈K ∧ T⊆J ∧ T⊆R := by
  classical
  obtain ⟨v,_,_,rfl⟩ := rr
  by_cases on : (v,true)∈P
  · by_cases off : (v,false)∈Q
    · right; right
      let J := P.erase (v,true) ∪ Q.erase (v,false)
      have join : IsResolvent P Q J := ⟨v,on,off,rfl⟩
      obtain ⟨T,kt,sub⟩ := coverage J (fun z h => semantic join (vp z h) (vq z h))
      refine ⟨J,T,join,kt,sub,?_⟩
      intro l hl
      rcases Finset.mem_union.mp (sub hl) with lp|lq
      · obtain ⟨ne,mem⟩ := Finset.mem_erase.mp lp
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,pa mem⟩)
      · obtain ⟨ne,mem⟩ := Finset.mem_erase.mp lq
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,qb mem⟩)
    · right;left
      intro l h;exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun e=>off (e ▸ h),qb h⟩)
  · left
    intro l h;exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e=>on (e ▸ h),pa h⟩)
end Grant1796045965.PrimeStep
