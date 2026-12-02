import Mathlib

namespace PEqualNP.Outside.L_gct_229_aux.Pencil
noncomputable section

theorem scalarSplit (a b c d : ℂ)
    (h : ∀ s t : ℂ,(2*(a*s+b*t)-s)*(2*(c*s+d*t)-t)=s*t) :
    (b=0 ∧ c=0 ∧ (2*a-1)*(2*d-1)=1) ∨ (a=1/2 ∧ d=1/2 ∧ 4*b*c=1) := by
  have p : (2*a-1)*(2*c)=0 := by linear_combination h 1 0
  have q : (2*b)*(2*d-1)=0 := by linear_combination h 0 1
  have o : (2*a-1)*(2*d-1)+4*b*c=1 := by linear_combination h 1 1-h 1 0-h 0 1
  rcases mul_eq_zero.mp p with ha|hc <;> rcases mul_eq_zero.mp q with hb|hd
  · rw [ha] at o
    exfalso
    apply (one_ne_zero : (1 : ℂ)≠0)
    linear_combination -(o-2*c*hb)
  · right
    exact ⟨by linear_combination ha/2,by linear_combination hd/2,by simpa [ha] using o⟩
  · left
    exact ⟨by linear_combination hb/2,by linear_combination hc/2,by linear_combination o-2*b*hc⟩
  · exfalso
    rw [hd] at o
    apply (one_ne_zero : (1 : ℂ)≠0)
    linear_combination -(o-2*b*hc)

theorem twoStraight (a b c d : ℂ) (ab : a+b=0) (cd : c+d=0)
   (f : (2*a-1)*(2*c-1)=1) (g : (2*b-1)*(2*d-1)=1) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have eb : b= -a := by linear_combination ab
  have ed : d= -c := by linear_combination cd
  rw [eb,ed] at g
  have ac : a*c=0 := by linear_combination (f+g)/8
  have h : a+c=0 := by linear_combination (g-f)/4
  rcases mul_eq_zero.mp ac with za|zc
  · exact ⟨za,by linear_combination ab-za,by linear_combination h-za,by linear_combination cd-h+za⟩
  · exact ⟨by linear_combination h-zc,by linear_combination ab-h+zc,zc,by linear_combination cd-zc⟩

theorem denseModes (a b c d : Fin 4 → ℂ)
    (sa : a 0+a 1+a 2+a 3=1) (sb : b 0+b 1+b 2+b 3=0)
    (sd : d 0+d 1+d 2+d 3=1)
    (h : ∀ i s t,(2*(a i*s+b i*t)-s)*(2*(c i*s+d i*t)-t)=s*t) :
    (∀ i,b i=0 ∧ c i=0) ∨ ∃ i j : Fin 4, i≠j ∧
        (a i=0 ∧ b i=0 ∧ c i=0 ∧ d i=0) ∧ (a j=0 ∧ b j=0 ∧ c j=0 ∧ d j=0) := by
  rcases scalarSplit _ _ _ _ (h 0) with ⟨b0,c0,g0⟩|⟨a0,d0,g0⟩
  · rcases scalarSplit _ _ _ _ (h 1) with ⟨b1,c1,g1⟩|⟨a1,d1,g1⟩
    · rcases scalarSplit _ _ _ _ (h 2) with ⟨b2,c2,g2⟩|⟨a2,d2,g2⟩
      · rcases scalarSplit _ _ _ _ (h 3) with ⟨b3,c3,g3⟩|⟨a3,d3,g3⟩
        · left
          intro i
          fin_cases i
          · exact ⟨b0,c0⟩
          · exact ⟨b1,c1⟩
          · exact ⟨b2,c2⟩
          · exact ⟨b3,c3⟩
        · exfalso
          have zz : b 3=0 := by linear_combination sb-b0-b1-b2
          rw [zz] at g3
          norm_num at g3
      · rcases scalarSplit _ _ _ _ (h 3) with ⟨b3,c3,g3⟩|⟨a3,d3,g3⟩
        · exfalso
          have zz : b 2=0 := by linear_combination sb-b0-b1-b3
          rw [zz] at g2
          norm_num at g2
        · right
          have A : a 0+a 1=0 := by linear_combination sa-a2-a3
          have D : d 0+d 1=0 := by linear_combination sd-d2-d3
          obtain ⟨A1,A2,D1,D2⟩ := twoStraight _ _ _ _ A D g0 g1
          exact ⟨0,1,by decide,⟨A1,b0,c0,D1⟩,⟨A2,b1,c1,D2⟩⟩
    · rcases scalarSplit _ _ _ _ (h 2) with ⟨b2,c2,g2⟩|⟨a2,d2,g2⟩
      · rcases scalarSplit _ _ _ _ (h 3) with ⟨b3,c3,g3⟩|⟨a3,d3,g3⟩
        · exfalso
          have zz : b 1=0 := by linear_combination sb-b0-b2-b3
          rw [zz] at g1
          norm_num at g1
        · right
          have A : a 0+a 2=0 := by linear_combination sa-a1-a3
          have D : d 0+d 2=0 := by linear_combination sd-d1-d3
          obtain ⟨A1,A2,D1,D2⟩ := twoStraight _ _ _ _ A D g0 g2
          exact ⟨0,2,by decide,⟨A1,b0,c0,D1⟩,⟨A2,b2,c2,D2⟩⟩
      · rcases scalarSplit _ _ _ _ (h 3) with ⟨b3,c3,g3⟩|⟨a3,d3,g3⟩
        · right
          have A : a 0+a 3=0 := by linear_combination sa-a1-a2
          have D : d 0+d 3=0 := by linear_combination sd-d1-d2
          obtain ⟨A1,A2,D1,D2⟩ := twoStraight _ _ _ _ A D g0 g3
          exact ⟨0,3,by decide,⟨A1,b0,c0,D1⟩,⟨A2,b3,c3,D2⟩⟩
        · exfalso
          have A : a 0= -1/2 := by linear_combination sa-a1-a2-a3
          have D : d 0= -1/2 := by linear_combination sd-d1-d2-d3
          rw [A,D] at g0
          norm_num at g0
  · rcases scalarSplit _ _ _ _ (h 1) with ⟨b1,c1,g1⟩|⟨a1,d1,g1⟩
    · rcases scalarSplit _ _ _ _ (h 2) with ⟨b2,c2,g2⟩|⟨a2,d2,g2⟩
      · rcases scalarSplit _ _ _ _ (h 3) with ⟨b3,c3,g3⟩|⟨a3,d3,g3⟩
        · exfalso
          have zz : b 0=0 := by linear_combination sb-b1-b2-b3
          rw [zz] at g0
          norm_num at g0
        · right
          have A : a 1+a 2=0 := by linear_combination sa-a0-a3
          have D : d 1+d 2=0 := by linear_combination sd-d0-d3
          obtain ⟨A1,A2,D1,D2⟩ := twoStraight _ _ _ _ A D g1 g2
          exact ⟨1,2,by decide,⟨A1,b1,c1,D1⟩,⟨A2,b2,c2,D2⟩⟩
      · rcases scalarSplit _ _ _ _ (h 3) with ⟨b3,c3,g3⟩|⟨a3,d3,g3⟩
        · right
          have A : a 1+a 3=0 := by linear_combination sa-a0-a2
          have D : d 1+d 3=0 := by linear_combination sd-d0-d2
          obtain ⟨A1,A2,D1,D2⟩ := twoStraight _ _ _ _ A D g1 g3
          exact ⟨1,3,by decide,⟨A1,b1,c1,D1⟩,⟨A2,b3,c3,D2⟩⟩
        · exfalso
          have A : a 1= -1/2 := by linear_combination sa-a0-a2-a3
          have D : d 1= -1/2 := by linear_combination sd-d0-d2-d3
          rw [A,D] at g1
          norm_num at g1
    · rcases scalarSplit _ _ _ _ (h 2) with ⟨b2,c2,g2⟩|⟨a2,d2,g2⟩
      · rcases scalarSplit _ _ _ _ (h 3) with ⟨b3,c3,g3⟩|⟨a3,d3,g3⟩
        · right
          have A : a 2+a 3=0 := by linear_combination sa-a0-a1
          have D : d 2+d 3=0 := by linear_combination sd-d0-d1
          obtain ⟨A1,A2,D1,D2⟩ := twoStraight _ _ _ _ A D g2 g3
          exact ⟨2,3,by decide,⟨A1,b2,c2,D1⟩,⟨A2,b3,c3,D2⟩⟩
        · exfalso
          have A : a 2= -1/2 := by linear_combination sa-a0-a1-a3
          have D : d 2= -1/2 := by linear_combination sd-d0-d1-d3
          rw [A,D] at g2
          norm_num at g2
      · rcases scalarSplit _ _ _ _ (h 3) with ⟨b3,c3,g3⟩|⟨a3,d3,g3⟩
        · exfalso
          have A : a 3= -1/2 := by linear_combination sa-a0-a1-a2
          have D : d 3= -1/2 := by linear_combination sd-d0-d1-d2
          rw [A,D] at g3
          norm_num at g3
        · exfalso
          apply (one_ne_zero : (1 : ℂ)≠0)
          linear_combination sa-a0-a1-a2-a3

end
end PEqualNP.Outside.L_gct_229_aux.Pencil
