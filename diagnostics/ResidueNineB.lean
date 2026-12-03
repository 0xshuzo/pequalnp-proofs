import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238_Frobenius
open scoped BigOperators

theorem repeatCode {K : Type*} [CommRing K] (three : (3:K)=0) (x : Fin 9 → K)
    (m0 : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8=0)
    (m1 : x 1 + (2) * x 2 + x 4 + (2) * x 5 + x 7 + (2) * x 8=0)
    (m2 : x 2 + x 5 + x 8=0)
    (m3 : x 3 + x 4 + x 5 + (2) * x 6 + (2) * x 7 + (2) * x 8=0)
    (m4 : x 4 + (2) * x 5 + (2) * x 7 + x 8=0)
    (m5 : x 5 + (2) * x 8=0)
    (m6 : x 6 + x 7 + x 8=0)
    : (∀ j : Fin 3, x ⟨j.val,by omega⟩ = x ⟨j.val+3,by omega⟩ ∧ x ⟨j.val+3,by omega⟩ = x ⟨j.val+6,by omega⟩) ∧ x 0+x 1+x 2=0 := by
  constructor
  · intro j; fin_cases j
    · constructor
      · change x 0 = x 3
        linear_combination m0 + (-1) * m1 + m2 + m3 + (-1) * m4 + m5 + ((-1) * x 3 + (-1) * x 6 + (-1) * x 8) * three
      · change x 3 = x 6
        linear_combination m3 + (-1) * m4 + m5 + ((-1) * x 6 + (-1) * x 8) * three
    · constructor
      · change x 1 = x 4
        linear_combination m1 + m2 + m4 + m5 + ((-1) * x 2 + (-1) * x 4 + (-2) * x 5 + (-1) * x 7 + (-2) * x 8) * three
      · change x 4 = x 7
        linear_combination m4 + m5 + ((-1) * x 5 + (-1) * x 7 + (-1) * x 8) * three
    · constructor
      · change x 2 = x 5
        linear_combination m2 + m5 + ((-1) * x 5 + (-1) * x 8) * three
      · change x 5 = x 8
        linear_combination m5 + ((-1) * x 8) * three
  · linear_combination m0 + (-1) * m3 + m6 + (0) * three


def periodicSupport (S : Finset (Fin 9)) : Nat :=
  ((Finset.univ : Finset (Fin 3)).filter (fun j=>
    (⟨j.val,by omega⟩ : Fin 9)∈S ∧ (⟨j.val+3,by omega⟩ : Fin 9)∈S ∧
      (⟨j.val+6,by omega⟩ : Fin 9)∈S)).card

theorem fivePins : ∀ S ∈ (Finset.univ : Finset (Fin 9)).powerset, S.card ≤ 5 → periodicSupport S ≤ 1 := by
  decide +kernel

theorem supportSix {K : Type*} [CommRing K] [DecidableEq K] (x : Fin 9 → K)
    (rep : ∀ j : Fin 3, x ⟨j.val,by omega⟩ = x ⟨j.val+3,by omega⟩ ∧ x ⟨j.val+3,by omega⟩ = x ⟨j.val+6,by omega⟩)
    (sum : x 0+x 1+x 2=0) (bare : (Finset.univ.filter (fun i=>x i ≠ 0)).card ≤ 5) :
    ∀ i, x i=0 := by
  classical
  let S := Finset.univ.filter (fun i=>x i≠0)
  have hs := fivePins S (Finset.mem_powerset.mpr (Finset.subset_univ _)) bare
  let T := (Finset.univ : Finset (Fin 3)).filter (fun j=>
    (⟨j.val,by omega⟩ : Fin 9)∈S ∧ (⟨j.val+3,by omega⟩ : Fin 9)∈S ∧ (⟨j.val+6,by omega⟩ : Fin 9)∈S)
  have small : T.card ≤ 1 := hs
  have mem (j : Fin 3) (h : x ⟨j.val,by omega⟩ ≠ 0) : j∈T := by
    have r := rep j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [S,←r.1,←r.2] using h⟩
  have unique (i j : Fin 3) (hi : x ⟨i.val,by omega⟩ ≠ 0) (hj : x ⟨j.val,by omega⟩ ≠ 0) : i=j :=
    Finset.card_le_one.mp small i (mem i hi) j (mem j hj)
  have a : x 0=0 := by
    by_contra ha
    have b : x 1=0 := by by_contra hb; exact (by decide : (0:Fin 3)≠1) (unique 0 1 ha hb)
    have c : x 2=0 := by by_contra hc; exact (by decide : (0:Fin 3)≠2) (unique 0 2 ha hc)
    exact ha (by simpa [b,c] using sum)
  have b : x 1=0 := by
    by_contra hb
    have c : x 2=0 := by by_contra hc; exact (by decide : (1:Fin 3)≠2) (unique 1 2 hb hc)
    exact hb (by simpa [a,c] using sum)
  have c : x 2=0 := by simpa [a,b] using sum
  have r0 := rep 0
  have r1 := rep 1
  have r2 := rep 2
  change x 0=x 3 ∧ x 3=x 6 at r0
  change x 1=x 4 ∧ x 4=x 7 at r1
  change x 2=x 5 ∧ x 5=x 8 at r2
  intro i
  fin_cases i <;> grind

end PEqualNP.Outside.L_gct_238_Frobenius
