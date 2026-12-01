import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_134_PinControls
open PEqualNP.ProofComplexity
abbrev U := Fin 5 × Fin 2
abbrev V := Fin 3 × Fin 2
abbrev LC := LinClause V
def origin (i j : Fin 5) (k : Nat) : Clause U :=
  Finset.univ.image (fun b : Fin 2 => ((i,b), !k.testBit b.val)) ∪
  Finset.univ.image (fun b : Fin 2 => ((j,b), !k.testBit b.val))
theorem originMem (i j : Fin 5) (k : Nat) (ne : i≠j) : origin i j k∈BPHP 5 2 :=
  ⟨i,j,fun b=>k.testBit b.val,ne,rfl⟩
def pinnedHit (h : Nat) (C : Clause U) : Bool :=
  C.any fun l => decide (3 ≤ l.1.1.val) && ((if l.1.1.val=3 then false else h.testBit l.1.2.val)==l.2)
def project (C : Clause U) : Clause V :=
  C.biUnion fun l => if hv : l.1.1.val<3 then {(((⟨l.1.1.val,hv⟩ : Fin 3),l.1.2),l.2)} else ∅
def restricted (h : Nat) : Set (Clause V) :=
  {D | ∃ C∈BPHP 5 2, pinnedHit h C=false ∧ project C=D}
abbrev F (h : Nat) := (fun C => linOfClause C) '' restricted h
theorem available (h : Nat) (i j : Fin 5) (k : Nat) (ne : i≠j)
    (live : pinnedHit h (origin i j k)=false) : linOfClause (project (origin i j k)) ∈ F h :=
  ⟨_,⟨_,originMem i j k ne,live,rfl⟩,rfl⟩
theorem lineAt (l : List LC) (k : Nat) (h : k<l.length) : l[k]∈l := List.getElem_mem h

namespace Pin01
def l0 : LC := {(({(0,0)} : Finset V),true),(({(0,1)} : Finset V),false),(({(1,0)} : Finset V),true),(({(1,1)} : Finset V),false)}
def p0 : List LC := l0 :: []
theorem d0 : IsLinDerivation (F 1) p0 := by
  apply IsLinDerivation.ax IsLinDerivation.nil
  have eq : l0=linOfClause (project (origin 0 1 2)) := by decide +kernel
  rw [eq]
  exact available 1 0 1 2 (by decide) (by decide +kernel)
def l1 : LC := {(({(0,0)} : Finset V),false),(({(0,1)} : Finset V),false),(({(1,0)} : Finset V),false),(({(1,1)} : Finset V),false)}
def p1 : List LC := l1 :: p0
theorem d1 : IsLinDerivation (F 1) p1 := by
  apply IsLinDerivation.ax d0
  have eq : l1=linOfClause (project (origin 0 1 3)) := by decide +kernel
  rw [eq]
  exact available 1 0 1 3 (by decide) (by decide +kernel)
def l2 : LC := {(({(0,0)} : Finset V),true),(({(0,1)} : Finset V),false),(({(2,0)} : Finset V),true),(({(2,1)} : Finset V),false)}
def p2 : List LC := l2 :: p1
theorem d2 : IsLinDerivation (F 1) p2 := by
  apply IsLinDerivation.ax d1
  have eq : l2=linOfClause (project (origin 0 2 2)) := by decide +kernel
  rw [eq]
  exact available 1 0 2 2 (by decide) (by decide +kernel)
def l3 : LC := {(({(0,0)} : Finset V),false),(({(0,1)} : Finset V),false),(({(2,0)} : Finset V),false),(({(2,1)} : Finset V),false)}
def p3 : List LC := l3 :: p2
theorem d3 : IsLinDerivation (F 1) p3 := by
  apply IsLinDerivation.ax d2
  have eq : l3=linOfClause (project (origin 0 2 3)) := by decide +kernel
  rw [eq]
  exact available 1 0 2 3 (by decide) (by decide +kernel)
def l4 : LC := {(({(0,0)} : Finset V),true),(({(0,1)} : Finset V),true)}
def p4 : List LC := l4 :: p3
theorem d4 : IsLinDerivation (F 1) p4 := by
  apply IsLinDerivation.ax d3
  have eq : l4=linOfClause (project (origin 0 3 0)) := by decide +kernel
  rw [eq]
  exact available 1 0 3 0 (by decide) (by decide +kernel)
def l5 : LC := {(({(0,0)} : Finset V),false),(({(0,1)} : Finset V),true)}
def p5 : List LC := l5 :: p4
theorem d5 : IsLinDerivation (F 1) p5 := by
  apply IsLinDerivation.ax d4
  have eq : l5=linOfClause (project (origin 0 4 1)) := by decide +kernel
  rw [eq]
  exact available 1 0 4 1 (by decide) (by decide +kernel)
def l6 : LC := {(({(1,0)} : Finset V),true),(({(1,1)} : Finset V),false),(({(2,0)} : Finset V),true),(({(2,1)} : Finset V),false)}
def p6 : List LC := l6 :: p5
theorem d6 : IsLinDerivation (F 1) p6 := by
  apply IsLinDerivation.ax d5
  have eq : l6=linOfClause (project (origin 1 2 2)) := by decide +kernel
  rw [eq]
  exact available 1 1 2 2 (by decide) (by decide +kernel)
def l7 : LC := {(({(1,0)} : Finset V),false),(({(1,1)} : Finset V),false),(({(2,0)} : Finset V),false),(({(2,1)} : Finset V),false)}
def p7 : List LC := l7 :: p6
theorem d7 : IsLinDerivation (F 1) p7 := by
  apply IsLinDerivation.ax d6
  have eq : l7=linOfClause (project (origin 1 2 3)) := by decide +kernel
  rw [eq]
  exact available 1 1 2 3 (by decide) (by decide +kernel)
def l8 : LC := {(({(1,0)} : Finset V),true),(({(1,1)} : Finset V),true)}
def p8 : List LC := l8 :: p7
theorem d8 : IsLinDerivation (F 1) p8 := by
  apply IsLinDerivation.ax d7
  have eq : l8=linOfClause (project (origin 1 3 0)) := by decide +kernel
  rw [eq]
  exact available 1 1 3 0 (by decide) (by decide +kernel)
def l9 : LC := {(({(1,0)} : Finset V),false),(({(1,1)} : Finset V),true)}
def p9 : List LC := l9 :: p8
theorem d9 : IsLinDerivation (F 1) p9 := by
  apply IsLinDerivation.ax d8
  have eq : l9=linOfClause (project (origin 1 4 1)) := by decide +kernel
  rw [eq]
  exact available 1 1 4 1 (by decide) (by decide +kernel)
def l10 : LC := {(({(2,0)} : Finset V),true),(({(2,1)} : Finset V),true)}
def p10 : List LC := l10 :: p9
theorem d10 : IsLinDerivation (F 1) p10 := by
  apply IsLinDerivation.ax d9
  have eq : l10=linOfClause (project (origin 2 3 0)) := by decide +kernel
  rw [eq]
  exact available 1 2 3 0 (by decide) (by decide +kernel)
def l11 : LC := {(({(2,0)} : Finset V),false),(({(2,1)} : Finset V),true)}
def p11 : List LC := l11 :: p10
theorem d11 : IsLinDerivation (F 1) p11 := by
  apply IsLinDerivation.ax d10
  have eq : l11=linOfClause (project (origin 2 4 1)) := by decide +kernel
  rw [eq]
  exact available 1 2 4 1 (by decide) (by decide +kernel)
def l12 : LC := {(({(0,0)} : Finset V),true),(({(0,1)} : Finset V),false),(({(1,1)} : Finset V),false),(({(2,0)} : Finset V),false),(({(2,1)} : Finset V),false)}
def p12 : List LC := l12 :: p11
theorem d12 : IsLinDerivation (F 1) p12 := IsLinDerivation.res (C:=l7) (D:=l0) d11 (lineAt p11 4 (by decide +kernel)) (lineAt p11 11 (by decide +kernel)) ⟨({(1,0)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l13 : LC := {(({(0,1)} : Finset V),false),(({(1,1)} : Finset V),false),(({(2,0)} : Finset V),false),(({(2,1)} : Finset V),false)}
def p13 : List LC := l13 :: p12
theorem d13 : IsLinDerivation (F 1) p13 := IsLinDerivation.res (C:=l3) (D:=l12) d12 (lineAt p12 9 (by decide +kernel)) (lineAt p12 0 (by decide +kernel)) ⟨({(0,0)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l14 : LC := {(({(0,1)} : Finset V),false),(({(1,1)} : Finset V),false),(({(2,0)} : Finset V),false)}
def p14 : List LC := l14 :: p13
theorem d14 : IsLinDerivation (F 1) p14 := IsLinDerivation.res (C:=l13) (D:=l11) d13 (lineAt p13 0 (by decide +kernel)) (lineAt p13 2 (by decide +kernel)) ⟨({(2,1)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l15 : LC := {(({(0,0)} : Finset V),false),(({(0,1)} : Finset V),false),(({(1,1)} : Finset V),false),(({(2,0)} : Finset V),true),(({(2,1)} : Finset V),false)}
def p15 : List LC := l15 :: p14
theorem d15 : IsLinDerivation (F 1) p15 := IsLinDerivation.res (C:=l1) (D:=l6) d14 (lineAt p14 13 (by decide +kernel)) (lineAt p14 8 (by decide +kernel)) ⟨({(1,0)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l16 : LC := {(({(0,1)} : Finset V),false),(({(1,1)} : Finset V),false),(({(2,0)} : Finset V),true),(({(2,1)} : Finset V),false)}
def p16 : List LC := l16 :: p15
theorem d16 : IsLinDerivation (F 1) p16 := IsLinDerivation.res (C:=l15) (D:=l2) d15 (lineAt p15 0 (by decide +kernel)) (lineAt p15 13 (by decide +kernel)) ⟨({(0,0)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l17 : LC := {(({(0,1)} : Finset V),false),(({(1,1)} : Finset V),false),(({(2,0)} : Finset V),true)}
def p17 : List LC := l17 :: p16
theorem d17 : IsLinDerivation (F 1) p17 := IsLinDerivation.res (C:=l16) (D:=l10) d16 (lineAt p16 0 (by decide +kernel)) (lineAt p16 6 (by decide +kernel)) ⟨({(2,1)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l18 : LC := {(({(0,1)} : Finset V),false),(({(1,1)} : Finset V),false)}
def p18 : List LC := l18 :: p17
theorem d18 : IsLinDerivation (F 1) p18 := IsLinDerivation.res (C:=l14) (D:=l17) d17 (lineAt p17 3 (by decide +kernel)) (lineAt p17 0 (by decide +kernel)) ⟨({(2,0)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l19 : LC := {(({(1,1)} : Finset V),true)}
def p19 : List LC := l19 :: p18
theorem d19 : IsLinDerivation (F 1) p19 := IsLinDerivation.res (C:=l9) (D:=l8) d18 (lineAt p18 9 (by decide +kernel)) (lineAt p18 10 (by decide +kernel)) ⟨({(1,0)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l20 : LC := {(({(0,1)} : Finset V),false)}
def p20 : List LC := l20 :: p19
theorem d20 : IsLinDerivation (F 1) p20 := IsLinDerivation.res (C:=l18) (D:=l19) d19 (lineAt p19 1 (by decide +kernel)) (lineAt p19 0 (by decide +kernel)) ⟨({(1,1)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l21 : LC := {(({(0,1)} : Finset V),true)}
def p21 : List LC := l21 :: p20
theorem d21 : IsLinDerivation (F 1) p21 := IsLinDerivation.res (C:=l5) (D:=l4) d20 (lineAt p20 15 (by decide +kernel)) (lineAt p20 16 (by decide +kernel)) ⟨({(0,0)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l22 : LC := ∅
def p22 : List LC := l22 :: p21
theorem d22 : IsLinDerivation (F 1) p22 := IsLinDerivation.res (C:=l20) (D:=l21) d21 (lineAt p21 1 (by decide +kernel)) (lineAt p21 0 (by decide +kernel)) ⟨({(0,1)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem exactLength : ∃ t : List LC, IsLinRefutation (restricted 1) t ∧ t.length=23 :=
  ⟨p22,⟨d22,List.Mem.head _⟩,by decide +kernel⟩
end Pin01

namespace Pin03
def l0 : LC := {(({(0,0)} : Finset V),false),(({(0,1)} : Finset V),true),(({(1,0)} : Finset V),false),(({(1,1)} : Finset V),true)}
def p0 : List LC := l0 :: []
theorem d0 : IsLinDerivation (F 3) p0 := by
  apply IsLinDerivation.ax IsLinDerivation.nil
  have eq : l0=linOfClause (project (origin 0 1 1)) := by decide +kernel
  rw [eq]
  exact available 3 0 1 1 (by decide) (by decide +kernel)
def l1 : LC := {(({(0,0)} : Finset V),true),(({(0,1)} : Finset V),false),(({(1,0)} : Finset V),true),(({(1,1)} : Finset V),false)}
def p1 : List LC := l1 :: p0
theorem d1 : IsLinDerivation (F 3) p1 := by
  apply IsLinDerivation.ax d0
  have eq : l1=linOfClause (project (origin 0 1 2)) := by decide +kernel
  rw [eq]
  exact available 3 0 1 2 (by decide) (by decide +kernel)
def l2 : LC := {(({(0,0)} : Finset V),false),(({(0,1)} : Finset V),true),(({(2,0)} : Finset V),false),(({(2,1)} : Finset V),true)}
def p2 : List LC := l2 :: p1
theorem d2 : IsLinDerivation (F 3) p2 := by
  apply IsLinDerivation.ax d1
  have eq : l2=linOfClause (project (origin 0 2 1)) := by decide +kernel
  rw [eq]
  exact available 3 0 2 1 (by decide) (by decide +kernel)
def l3 : LC := {(({(0,0)} : Finset V),true),(({(0,1)} : Finset V),false),(({(2,0)} : Finset V),true),(({(2,1)} : Finset V),false)}
def p3 : List LC := l3 :: p2
theorem d3 : IsLinDerivation (F 3) p3 := by
  apply IsLinDerivation.ax d2
  have eq : l3=linOfClause (project (origin 0 2 2)) := by decide +kernel
  rw [eq]
  exact available 3 0 2 2 (by decide) (by decide +kernel)
def l4 : LC := {(({(0,0)} : Finset V),true),(({(0,1)} : Finset V),true)}
def p4 : List LC := l4 :: p3
theorem d4 : IsLinDerivation (F 3) p4 := by
  apply IsLinDerivation.ax d3
  have eq : l4=linOfClause (project (origin 0 3 0)) := by decide +kernel
  rw [eq]
  exact available 3 0 3 0 (by decide) (by decide +kernel)
def l5 : LC := {(({(0,0)} : Finset V),false),(({(0,1)} : Finset V),false)}
def p5 : List LC := l5 :: p4
theorem d5 : IsLinDerivation (F 3) p5 := by
  apply IsLinDerivation.ax d4
  have eq : l5=linOfClause (project (origin 0 4 3)) := by decide +kernel
  rw [eq]
  exact available 3 0 4 3 (by decide) (by decide +kernel)
def l6 : LC := {(({(1,0)} : Finset V),false),(({(1,1)} : Finset V),true),(({(2,0)} : Finset V),false),(({(2,1)} : Finset V),true)}
def p6 : List LC := l6 :: p5
theorem d6 : IsLinDerivation (F 3) p6 := by
  apply IsLinDerivation.ax d5
  have eq : l6=linOfClause (project (origin 1 2 1)) := by decide +kernel
  rw [eq]
  exact available 3 1 2 1 (by decide) (by decide +kernel)
def l7 : LC := {(({(1,0)} : Finset V),true),(({(1,1)} : Finset V),false),(({(2,0)} : Finset V),true),(({(2,1)} : Finset V),false)}
def p7 : List LC := l7 :: p6
theorem d7 : IsLinDerivation (F 3) p7 := by
  apply IsLinDerivation.ax d6
  have eq : l7=linOfClause (project (origin 1 2 2)) := by decide +kernel
  rw [eq]
  exact available 3 1 2 2 (by decide) (by decide +kernel)
def l8 : LC := {(({(1,0)} : Finset V),true),(({(1,1)} : Finset V),true)}
def p8 : List LC := l8 :: p7
theorem d8 : IsLinDerivation (F 3) p8 := by
  apply IsLinDerivation.ax d7
  have eq : l8=linOfClause (project (origin 1 3 0)) := by decide +kernel
  rw [eq]
  exact available 3 1 3 0 (by decide) (by decide +kernel)
def l9 : LC := {(({(1,0)} : Finset V),false),(({(1,1)} : Finset V),false)}
def p9 : List LC := l9 :: p8
theorem d9 : IsLinDerivation (F 3) p9 := by
  apply IsLinDerivation.ax d8
  have eq : l9=linOfClause (project (origin 1 4 3)) := by decide +kernel
  rw [eq]
  exact available 3 1 4 3 (by decide) (by decide +kernel)
def l10 : LC := {(({(2,0)} : Finset V),true),(({(2,1)} : Finset V),true)}
def p10 : List LC := l10 :: p9
theorem d10 : IsLinDerivation (F 3) p10 := by
  apply IsLinDerivation.ax d9
  have eq : l10=linOfClause (project (origin 2 3 0)) := by decide +kernel
  rw [eq]
  exact available 3 2 3 0 (by decide) (by decide +kernel)
def l11 : LC := {(({(2,0)} : Finset V),false),(({(2,1)} : Finset V),false)}
def p11 : List LC := l11 :: p10
theorem d11 : IsLinDerivation (F 3) p11 := by
  apply IsLinDerivation.ax d10
  have eq : l11=linOfClause (project (origin 2 4 3)) := by decide +kernel
  rw [eq]
  exact available 3 2 4 3 (by decide) (by decide +kernel)
def l12 : LC := {(({(0,0)} : Finset V),false),(({(0,1)} : Finset V),true),(({(1,0)} : Finset V),false)}
def p12 : List LC := l12 :: p11
theorem d12 : IsLinDerivation (F 3) p12 := IsLinDerivation.res (C:=l9) (D:=l0) d11 (lineAt p11 2 (by decide +kernel)) (lineAt p11 11 (by decide +kernel)) ⟨({(1,1)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l13 : LC := {(({(0,0)} : Finset V),false),(({(0,1)} : Finset V),true),(({(2,0)} : Finset V),false)}
def p13 : List LC := l13 :: p12
theorem d13 : IsLinDerivation (F 3) p13 := IsLinDerivation.res (C:=l11) (D:=l2) d12 (lineAt p12 1 (by decide +kernel)) (lineAt p12 10 (by decide +kernel)) ⟨({(2,1)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l14 : LC := {(({(1,0)} : Finset V),true),(({(1,1)} : Finset V),false),(({(2,0)} : Finset V),true)}
def p14 : List LC := l14 :: p13
theorem d14 : IsLinDerivation (F 3) p14 := IsLinDerivation.res (C:=l7) (D:=l10) d13 (lineAt p13 6 (by decide +kernel)) (lineAt p13 3 (by decide +kernel)) ⟨({(2,1)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l15 : LC := {(({(0,0)} : Finset V),false),(({(0,1)} : Finset V),true),(({(1,0)} : Finset V),true),(({(1,1)} : Finset V),false)}
def p15 : List LC := l15 :: p14
theorem d15 : IsLinDerivation (F 3) p15 := IsLinDerivation.res (C:=l13) (D:=l14) d14 (lineAt p14 1 (by decide +kernel)) (lineAt p14 0 (by decide +kernel)) ⟨({(2,0)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l16 : LC := {(({(0,0)} : Finset V),false),(({(0,1)} : Finset V),true),(({(1,0)} : Finset V),true)}
def p16 : List LC := l16 :: p15
theorem d16 : IsLinDerivation (F 3) p16 := IsLinDerivation.res (C:=l15) (D:=l8) d15 (lineAt p15 0 (by decide +kernel)) (lineAt p15 7 (by decide +kernel)) ⟨({(1,1)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l17 : LC := {(({(0,0)} : Finset V),false),(({(0,1)} : Finset V),true)}
def p17 : List LC := l17 :: p16
theorem d17 : IsLinDerivation (F 3) p17 := IsLinDerivation.res (C:=l12) (D:=l16) d16 (lineAt p16 4 (by decide +kernel)) (lineAt p16 0 (by decide +kernel)) ⟨({(1,0)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l18 : LC := {(({(0,0)} : Finset V),false)}
def p18 : List LC := l18 :: p17
theorem d18 : IsLinDerivation (F 3) p18 := IsLinDerivation.res (C:=l5) (D:=l17) d17 (lineAt p17 12 (by decide +kernel)) (lineAt p17 0 (by decide +kernel)) ⟨({(0,1)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l19 : LC := {(({(1,0)} : Finset V),false),(({(1,1)} : Finset V),true),(({(2,0)} : Finset V),false)}
def p19 : List LC := l19 :: p18
theorem d19 : IsLinDerivation (F 3) p19 := IsLinDerivation.res (C:=l11) (D:=l6) d18 (lineAt p18 7 (by decide +kernel)) (lineAt p18 12 (by decide +kernel)) ⟨({(2,1)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l20 : LC := {(({(0,0)} : Finset V),true),(({(0,1)} : Finset V),false),(({(2,0)} : Finset V),true)}
def p20 : List LC := l20 :: p19
theorem d20 : IsLinDerivation (F 3) p20 := IsLinDerivation.res (C:=l3) (D:=l10) d19 (lineAt p19 16 (by decide +kernel)) (lineAt p19 9 (by decide +kernel)) ⟨({(2,1)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l21 : LC := {(({(0,0)} : Finset V),true),(({(0,1)} : Finset V),false),(({(1,0)} : Finset V),false),(({(1,1)} : Finset V),true)}
def p21 : List LC := l21 :: p20
theorem d21 : IsLinDerivation (F 3) p21 := IsLinDerivation.res (C:=l19) (D:=l20) d20 (lineAt p20 1 (by decide +kernel)) (lineAt p20 0 (by decide +kernel)) ⟨({(2,0)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l22 : LC := {(({(0,0)} : Finset V),true),(({(0,1)} : Finset V),false),(({(1,0)} : Finset V),false)}
def p22 : List LC := l22 :: p21
theorem d22 : IsLinDerivation (F 3) p22 := IsLinDerivation.res (C:=l9) (D:=l21) d21 (lineAt p21 12 (by decide +kernel)) (lineAt p21 0 (by decide +kernel)) ⟨({(1,1)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l23 : LC := {(({(0,0)} : Finset V),true),(({(0,1)} : Finset V),false),(({(1,0)} : Finset V),true)}
def p23 : List LC := l23 :: p22
theorem d23 : IsLinDerivation (F 3) p23 := IsLinDerivation.res (C:=l1) (D:=l8) d22 (lineAt p22 21 (by decide +kernel)) (lineAt p22 14 (by decide +kernel)) ⟨({(1,1)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l24 : LC := {(({(0,0)} : Finset V),true),(({(0,1)} : Finset V),false)}
def p24 : List LC := l24 :: p23
theorem d24 : IsLinDerivation (F 3) p24 := IsLinDerivation.res (C:=l22) (D:=l23) d23 (lineAt p23 1 (by decide +kernel)) (lineAt p23 0 (by decide +kernel)) ⟨({(1,0)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l25 : LC := {(({(0,0)} : Finset V),true)}
def p25 : List LC := l25 :: p24
theorem d25 : IsLinDerivation (F 3) p25 := IsLinDerivation.res (C:=l24) (D:=l4) d24 (lineAt p24 0 (by decide +kernel)) (lineAt p24 20 (by decide +kernel)) ⟨({(0,1)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
def l26 : LC := ∅
def p26 : List LC := l26 :: p25
theorem d26 : IsLinDerivation (F 3) p26 := IsLinDerivation.res (C:=l18) (D:=l25) d25 (lineAt p25 7 (by decide +kernel)) (lineAt p25 0 (by decide +kernel)) ⟨({(0,0)} : Finset V),by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem exactLength : ∃ t : List LC, IsLinRefutation (restricted 3) t ∧ t.length=27 :=
  ⟨p26,⟨d26,List.Mem.head _⟩,by decide +kernel⟩
end Pin03
end PEqualNP.Outside.L_pcx_134_PinControls
