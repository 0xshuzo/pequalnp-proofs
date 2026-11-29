import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_166.ColumnTag
open PEqualNP.ProofComplexity
abbrev H := Fin 4
abbrev V := H × H
abbrev C := Clause V
def aligns (h : H) (A : C) : Prop :=
  (∀ r : H, ((r,h),false) ∉ A) ∧
  (∀ r j : H, ((r,j),true) ∈ A → ((r,h),true) ∈ A)
def family (h : H) : Set C :=
  {A | (∃ i : H, A=Finset.univ.image (fun j : H=>((i,j),true))) ∨
     ∃ i i' j : H,i≠i' ∧ j≠h ∧ A={((i,j),false),((i',j),false)}}
theorem initial {h : H} {A : C} (ax : A ∈ family h) : aligns h A := by
  rcases ax with ⟨i,rfl⟩|⟨i,k,j,_,ne,rfl⟩
  · refine ⟨by simp,?_⟩
    intro r t m
    obtain ⟨l,_,e⟩ := Finset.mem_image.mp m
    have eq : i=r := congrArg (fun x : Literal V=>x.1.1) e
    exact Finset.mem_image.mpr ⟨h,Finset.mem_univ _,by rw [eq]⟩
  · constructor
    · intro r
      simp [Ne.symm ne]
    · intro r z m
      simp at m

theorem merge {h : H} {A B : C} {v : V} (ha : aligns h A) (hb : aligns h B)
    (off : v.2≠h) :
    aligns h (A.erase (v,true) ∪ B.erase (v,false)) := by
  constructor
  · intro r m
    rcases Finset.mem_union.mp m with l|r'
    · exact ha.1 r (Finset.mem_erase.mp l).2
    · exact hb.1 r (Finset.mem_erase.mp r').2
  · intro r j m
    rcases Finset.mem_union.mp m with l|r'
    · have keep : ((r,h),true) ≠ (v,true) := by
        intro e
        exact off (congrArg (fun x : Literal V=>x.1.2) e).symm
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨keep,ha.2 _ _ (Finset.mem_erase.mp l).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simp,hb.2 _ _ (Finset.mem_erase.mp r').2⟩)

/-- Arbitrary ordinary ancestors with all pivots outside one hole. -/
inductive Ledger (h : H) : List C → Prop
  | nil : Ledger h []
  | ax {l A} : Ledger h l → A∈family h → Ledger h (A::l)
  | res {l A B} (v : V) : Ledger h l → A∈l → B∈l → v.2≠h →
      (v,true)∈A → (v,false)∈B → Ledger h ((A.erase (v,true) ∪ B.erase (v,false))::l)
theorem ordinary {h : H} {l} (d : Ledger h l) : IsDerivation (family h) l := by
  induction d with
  | nil => exact .nil
  | ax _ a ih => exact .ax ih a
  | res v _ pa pb _ aa bb ih => exact .res ih pa pb ⟨v,aa,bb,rfl⟩
theorem tagged {h : H} {l} (d : Ledger h l) : ∀A∈l,aligns h A := by
  induction d with
  | nil => simp
  | ax _ a ih =>
    intro A m
    rcases List.mem_cons.mp m with rfl|old
    · exact initial a
    · exact ih _ old
  | res v _ pa pb off _ _ ih =>
    intro A m
    rcases List.mem_cons.mp m with rfl|old
    · exact merge (ih _ pa) (ih _ pb) off
    · exact ih _ old
end PEqualNP.Outside.L_pcx_166.ColumnTag
