import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_181_aux.GuardLift
open PEqualNP.ProofComplexity
variable {U V : Type} [DecidableEq U] [DecidableEq V]

inductive Billed (F : Set (Clause U)) : ℕ → List (Clause U) → Prop where
| nil : Billed F 0 []
| ax {n π C} : Billed F n π → C∈F → Billed F n (C::π)
| res {n π C D R} : Billed F n π → C∈π → D∈π → IsResolvent C D R → Billed F (n+1) (R::π)

theorem bill {F : Set (Clause U)} {π} (h : IsDerivation F π) :
    ∃n≤π.length,Billed F n π := by
  induction h with
  | nil => exact ⟨0,by simp,.nil⟩
  | ax h a ih =>
    obtain ⟨n,hn,d⟩:=ih
    exact ⟨n,by simp;omega,.ax d a⟩
  | res h c d r ih =>
    obtain ⟨n,hn,b⟩:=ih
    exact ⟨n+1,by simpa using hn,.res b c d r⟩

def literal (f : U→Finset V) (pol : U→Bool) (l : Literal U) : LinEq V :=
  (f l.1, if l.2 then pol l.1 else !(pol l.1))

theorem erased {C : Clause U} {φ : Literal U→LinEq V} {X E : LinClause V}
    (h : X ⊆ C.image φ ∪ E) (pivot : Literal U) :
    X.erase (φ pivot) ⊆ (C.erase pivot).image φ ∪ E := by
  intro x hx
  obtain ⟨different,mem⟩:=Finset.mem_erase.mp hx
  rcases Finset.mem_union.mp (h mem) with hit|hit
  · obtain ⟨u,hu,eqn⟩:=Finset.mem_image.mp hit
    have ne:u≠pivot := by rintro rfl;exact different eqn.symm
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,Finset.mem_erase.mpr ⟨ne,hu⟩,eqn⟩)
  · exact Finset.mem_union_right _ hit

def Sim (φ : Literal U→LinEq V) (E : LinClause V)
    (π : List (Clause U)) (ρ : List (LinClause V)) :=
  ∀ C∈π,∃X∈ρ,X⊆C.image φ ∪ E

theorem compile (f : U→Finset V) (pol : U→Bool) (E : LinClause V)
    (F : Set (Clause U)) (G : Set (LinClause V)) (prefixRows : List (LinClause V))
    (pre : IsLinDerivation G prefixRows)
    (paid : ∀ C∈F,∃X∈prefixRows,X⊆C.image (literal f pol) ∪ E)
    {n π} (d : Billed F n π) :
    ∃ out, IsLinDerivation G (out++prefixRows) ∧ out.length≤n ∧
      Sim (literal f pol) E π (out++prefixRows) := by
  classical
  let φ := literal f pol
  induction d with
  | nil => exact ⟨[],pre,by simp,by intro C hc;simp at hc⟩
  | @ax n π C d ax ih =>
    obtain ⟨l,hl,len,sim⟩:=ih
    refine ⟨l,hl,len,?_⟩
    intro X hx
    rcases List.mem_cons.mp hx with rfl|old
    · obtain ⟨W,hw,sub⟩:=paid C ax
      exact ⟨W,List.mem_append_right _ hw,sub⟩
    · exact sim X old
  | @res n π C D R d c dmem resol ih =>
    obtain ⟨v,hv,hn,rfl⟩:=resol
    obtain ⟨l,hl,len,sim⟩:=ih
    obtain ⟨X,xmem,xsub⟩:=sim C c
    obtain ⟨Y,ymem,ysub⟩:=sim D dmem
    let a : LinEq V:=φ (v,true)
    let b : LinEq V:=φ (v,false)
    let A:=C.erase (v,true)
    let B:=D.erase (v,false)
    let goal:=(A∪B).image φ ∪ E
    have left : X.erase a ⊆ goal := by
      intro q h
      rcases Finset.mem_union.mp (erased xsub (v,true) h) with e|e
      · obtain ⟨u,hu,eqn⟩:=Finset.mem_image.mp e
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,Finset.mem_union_left B hu,eqn⟩)
      · exact Finset.mem_union_right _ e
    have right : Y.erase b ⊆ goal := by
      intro q h
      rcases Finset.mem_union.mp (erased ysub (v,false) h) with e|e
      · obtain ⟨u,hu,eqn⟩:=Finset.mem_image.mp e
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,Finset.mem_union_right A hu,eqn⟩)
      · exact Finset.mem_union_right _ e
    have reuse (W) (hw : W∈l++prefixRows) (sub : W⊆goal) :
        Sim φ E ((A∪B)::π) (l++prefixRows) := by
      intro Z hz
      rcases List.mem_cons.mp hz with rfl|old
      · exact ⟨W,hw,sub⟩
      · exact sim Z old
    by_cases yes:a∈X
    · by_cases no:b∈Y
      · let Z:=X.erase a ∪ Y.erase b
        have add : IsLinDerivation G (Z::(l++prefixRows)) := by
          cases ep : pol v with
          | false =>
            apply IsLinDerivation.res hl xmem ymem
            refine ⟨f v,?_,?_,?_⟩
            · simpa [a,φ,literal,ep] using yes
            · simpa [b,φ,literal,ep] using no
            · simp [Z,a,b,φ,literal,ep]
          | true =>
            apply IsLinDerivation.res hl ymem xmem
            refine ⟨f v,?_,?_,?_⟩
            · simpa [b,φ,literal,ep] using no
            · simpa [a,φ,literal,ep] using yes
            · simp [Z,a,b,φ,literal,ep,Finset.union_comm]
        refine ⟨Z::l,add,by simpa using len,?_⟩
        intro W hw
        rcases List.mem_cons.mp hw with rfl|old
        · exact ⟨Z,List.mem_cons_self,Finset.union_subset left right⟩
        · obtain ⟨T,mt,st⟩:=sim W old
          exact ⟨T,List.mem_cons_of_mem _ mt,st⟩
      · have eqn : Y.erase b=Y := Finset.erase_eq_of_notMem no
        exact ⟨l,hl,by omega,reuse Y ymem (eqn ▸ right)⟩
    · have eqn : X.erase a=X := Finset.erase_eq_of_notMem yes
      exact ⟨l,hl,by omega,reuse X xmem (eqn ▸ left)⟩
end PEqualNP.Outside.L_pcx_181_aux.GuardLift
