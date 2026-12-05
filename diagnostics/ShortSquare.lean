import PEqualNP.Defs

namespace ShortSquare
open PEqualNP.ProofComplexity Finset
variable {V : Type} [DecidableEq V]
abbrev C (V : Type) := Clause V
def hasSub (π : List (C V)) (c : C V) := ∃ d ∈ π, d ⊆ c
def extendsTape (π τ : List (C V)) := ∀ c ∈ π, c ∈ τ

theorem carry {π τ : List (C V)} {c : C V} (s : extendsTape π τ)
    (h : hasSub π c) : hasSub τ c := by
  obtain ⟨d,mem,sub⟩ := h
  exact ⟨d,s _ mem,sub⟩

theorem one {F : Set (C V)} {π : List (C V)} (d : IsDerivation F π)
    {p n z : C V} (hp : hasSub π p) (hn : hasSub π n) (v : V)
    (pos : p.erase (v,true) ⊆ z) (neg : n.erase (v,false) ⊆ z) :
    ∃ τ, IsDerivation F τ ∧ extendsTape π τ ∧ τ.length ≤ π.length+1 ∧ hasSub τ z := by
  obtain ⟨a,ma,sa⟩ := hp
  obtain ⟨b,mb,sb⟩ := hn
  by_cases pa : (v,true) ∈ a
  · by_cases nb : (v,false) ∈ b
    · let c := a.erase (v,true) ∪ b.erase (v,false)
      refine ⟨c::π, IsDerivation.res d ma mb ⟨v,pa,nb,rfl⟩,
        fun j hj => List.mem_cons_of_mem _ hj, by simp,
        c, List.mem_cons_self, ?_⟩
      intro l hl
      rcases Finset.mem_union.mp hl with hl | hl
      · exact pos (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1, sa (Finset.mem_erase.mp hl).2⟩)
      · exact neg (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1, sb (Finset.mem_erase.mp hl).2⟩)
    · refine ⟨π,d,fun _ h => h,by omega,b,mb,?_⟩
      intro l hl
      exact neg (Finset.mem_erase.mpr ⟨fun eq => nb (eq ▸ hl),sb hl⟩)
  · refine ⟨π,d,fun _ h => h,by omega,a,ma,?_⟩
    intro l hl
    exact pos (Finset.mem_erase.mpr ⟨fun eq => pa (eq ▸ hl),sa hl⟩)

def demand (x y : V) : C V := {(x,true),(y,true)}
def guardWord (x y : V) : C V := {(x,false),(y,false)}
def unitWord (x : V) : C V := {(x,false)}

theorem cutRow {F : Set (C V)} {π : List (C V)} (d : IsDerivation F π)
    (x y z : V) (dy : hasSub π (demand y z))
    (gy : hasSub π (guardWord x y)) (gz : hasSub π (guardWord x z)) :
    ∃ τ, IsDerivation F τ ∧ extendsTape π τ ∧ τ.length ≤ π.length+2 ∧ hasSub τ (unitWord x) := by
  let middle : C V := {(z,true),(x,false)}
  obtain ⟨τ,dt,st,lt,mid⟩ := one d dy gy y (z:=middle)
    (by intro l h; simp_all [demand,middle] <;> aesop)
    (by intro l h; simp_all [guardWord,middle] <;> aesop)
  obtain ⟨υ,du,su,lu,hu⟩ := one dt mid (carry st gz) z (z:=unitWord x)
    (by intro l h; simp_all [middle,unitWord] <;> aesop)
    (by intro l h; simp_all [guardWord,unitWord] <;> aesop)
  exact ⟨υ,du,fun i hi => su i (st i hi),by omega,hu⟩

theorem finish {F : Set (C V)} {π : List (C V)} (d : IsDerivation F π)
    (x w y z : V) (dx : hasSub π (demand x w)) (dy : hasSub π (demand y z))
    (gxy : hasSub π (guardWord x y)) (gxz : hasSub π (guardWord x z))
    (gwy : hasSub π (guardWord w y)) (gwz : hasSub π (guardWord w z)) :
    ∃ ρ, IsRefutation F ρ ∧ ρ.length ≤ π.length + 6 := by
  obtain ⟨τ,dt,st,lt,ux⟩ := cutRow d x y z dy gxy gxz
  obtain ⟨υ,du,su,lu,uw⟩ := cutRow dt w y z (carry st dy) (carry st gwy) (carry st gwz)
  obtain ⟨η,de,se,le,hw⟩ := one du (carry su (carry st dx)) (carry su ux) x
    (z:={(w,true)}) (by intro l h; simp_all [demand] <;> aesop) (by simp [unitWord])
  obtain ⟨ρ,dr,sr,lr,empty⟩ := one de hw (carry se uw) w
    (z:=∅) (by simp) (by simp [unitWord])
  obtain ⟨c,mc,sc⟩ := empty
  have ec : c=∅ := Finset.Subset.antisymm sc (Finset.empty_subset _)
  exact ⟨ρ,⟨dr,ec ▸ mc⟩,by omega⟩

end ShortSquare
