import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_613_aux
namespace Envelope

theorem make {V : Type*} (B : ℕ) (R : (V → ℤ) → Prop)
    (zero : R (fun _ => 0))
    (bound : ∀ z, R z → ∀ i j, z j - z i ≤ (B : ℤ)) :
    ∃ d : V → V → Fin (B+1),
      (∀ z, R z → ∀ i j, z j - z i ≤ ((d i j).val : ℤ)) ∧
      (∀ i j, ∃ z, R z ∧ z j - z i = ((d i j).val : ℤ)) ∧
      ∀ {k : ℕ} (p : Fin (k+1) → V) (h : Fin (k+1) → ℤ),
        (∀ i j,h j - h i ≤ ((d (p i) (p j)).val : ℤ)) →
        ∃ x : V → ℤ, (∀ i,x (p i)=h i) ∧ ∀ a b,x b - x a ≤ ((d a b).val : ℤ) := by
  classical
  let S (i j : V) := (Finset.range (B+1)).filter (fun t => ∃ z,R z ∧ z j-z i=(t : ℤ))
  have nz (i j : V) : (S i j).Nonempty := by
    refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
    exact ⟨_,zero,by simp⟩
  let M (i j : V) := (S i j).max' (nz i j)
  have mem (i j : V) : M i j ∈ S i j := Finset.max'_mem _ _
  have small (i j : V) : M i j < B+1 := Finset.mem_range.mp (Finset.mem_filter.mp (mem i j)).1
  let d (i j : V) : Fin (B+1) := ⟨M i j,small i j⟩
  have att (i j : V) : ∃ z,R z ∧ z j-z i=((d i j).val : ℤ) := (Finset.mem_filter.mp (mem i j)).2
  have major (z : V → ℤ) (hz : R z) (i j : V) : z j-z i ≤ ((d i j).val : ℤ) := by
    by_cases hn : z j-z i < 0
    · have h0 : 0 ≤ ((d i j).val : ℤ) := by positivity
      omega
    · let q := (z j-z i).toNat
      have eq : (q : ℤ) = z j-z i := Int.toNat_of_nonneg (by omega)
      have hB := bound z hz i j
      have inS : q ∈ S i j := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),⟨z,hz,eq.symm⟩⟩
      have le : q ≤ M i j := Finset.le_max' _ _ inS
      change z j-z i ≤ (M i j : ℤ)
      omega
  have self (a : V) : ((d a a).val : ℤ)=0 := by
    obtain ⟨z,_,he⟩ := att a a
    omega
  have tri (a b c : V) : ((d a c).val : ℤ) ≤ (d a b).val+(d b c).val := by
    obtain ⟨z,hz,e⟩ := att a c
    have := major z hz a b
    have := major z hz b c
    omega
  refine ⟨d,major,att,?_⟩
  intro k p h fit
  let x (b : V) := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (k+1))).Nonempty)
    (fun i => h i + (d (p i) b).val)
  have upper (b : V) (i : Fin (k+1)) : x b ≤ h i+(d (p i) b).val := Finset.inf'_le _ (Finset.mem_univ _)
  have lower (b : V) (v : ℤ) (e : ∀ i,v ≤ h i+(d (p i) b).val) : v ≤ x b := Finset.le_inf' _ _ (fun i _ => e i)
  refine ⟨x,?_,?_⟩
  · intro i
    apply le_antisymm
    · have := upper (p i) i
      have := self (p i)
      omega
    · apply lower
      intro j
      have := fit j i
      omega
  · intro a b
    have le : x b - (d a b).val ≤ x a := by
      apply lower
      intro i
      have := tri (p i) a b
      have := upper b i
      omega
    omega

end Envelope
end PEqualNP.Outside.L_pcx_613_aux
