import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9341.ForcedPencils

open Finset
abbrev V := Fin 21
def tight (s : Finset V) (d : V → Nat) := Finset.univ.filter (fun i => i ∉ s ∧ d i = 3)

theorem fees (s : Finset V) (d : V → Nat) (h : Nat)
    (inside : ∀ i ∈ s, h ≤ d i) (outside : ∀ i ∉ s, 3 ≤ d i) :
    (21 - s.card) * 4 + s.card * h ≤ (∑ i, d i) + (tight s d).card := by
  classical
  have one (i : V) : (if i ∈ s then h else 4) ≤
      d i + (if i ∉ s ∧ d i = 3 then 1 else 0) := by
    by_cases hi : i ∈ s
    · simpa [hi] using inside i hi
    · have ld := outside i hi
      by_cases eq : d i = 3 <;> simp [hi, eq] <;> omega
  have g := Finset.sum_le_sum (s := (univ : Finset V)) (fun i _ => one i)
  have a : (∑ i : V, if i ∈ s then h else 4) = s.card*h + (21-s.card)*4 := by
    rw [Finset.sum_ite]
    simp [Finset.filter_not, Finset.card_compl]
  have b : (∑ i : V, (if i ∉ s ∧ d i = 3 then 1 else 0 : Nat)) = (tight s d).card := by
    simp [tight, Finset.sum_ite]
  rw [a,Finset.sum_add_distrib,b] at g
  omega

theorem twelve (s : Finset V) (b : Nat) (d : V → Nat)
    (smaller : s.card ≤ b) (area : s.card*b ≤ 28)
    (spent : ∑ i, d i ≤ 72)
    (localFee : ∀ i, 16 ≤ (if i ∈ s then b else 0) + 6*d i) :
    2 ≤ (tight s d).card := by
  have a5 : s.card ≤ 5 := by
    by_contra! z
    have p := Nat.mul_le_mul z (z.trans smaller)
    omega
  have out (i : V) (hi : i ∉ s) : 3 ≤ d i := by
    have q := localFee i
    simp [hi] at q
    omega
  by_cases small : s.card ≤ 2
  · have q := fees s d 0 (fun _ _ => Nat.zero_le _) out
    omega
  · have a3 : 3 ≤ s.card := by omega
    have b9 : b ≤ 9 := by
      have t := Nat.mul_le_mul_right b a3
      omega
    have ins (i : V) (hi : i ∈ s) : 2 ≤ d i := by
      have q := localFee i
      simp [hi] at q
      omega
    have q := fees s d 2 ins out
    omega

theorem thirteen (d : V → Nat) (out : ∀ i, 3 ≤ d i) (spent : ∑ i, d i ≤ 78) :
    6 ≤ (tight ∅ d).card := by
  have q := fees ∅ d 0 (by simp) (fun i _ => out i)
  simp only [Finset.card_empty, Nat.sub_zero, Nat.zero_mul, Nat.add_zero] at q
  omega

end PEqualNP.Outside.L_meta_9341.ForcedPencils
