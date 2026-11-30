import PEqualNP.Defs
import Mathlib

namespace P19004.CutCeiling
abbrev P := Fin 13
abbrev D := Fin 4
def offset (d : D) : ℕ := [0,1,3,9].getD d.val 0
def line (p : P) (d : D) : P := ⟨(13 + offset d - p.val)%13, Nat.mod_lt _ (by decide)⟩
def flagsGone (A B : Finset P) : Finset (P×D) :=
  Finset.univ.filter (fun e => e.1∈A ∨ line e.1 e.2∈B)
def retained (A B : Finset P) : Finset (P×D) := Finset.univ \ flagsGone A B
theorem decode : (∀ p l : P, (p.val+l.val)%13∈([0,1,3,9]:List ℕ) ↔ ∃ d:D,line p d=l) ∧
    (∀ p q : P, ∀ i j : D, line p i=line p j → i=j) ∧
    (∀ p : P, ∀ d : D,line (line p d) d=p) := by decide +kernel
def swapE : (P×D) ↪ (P×D) := ⟨fun e => (line e.1 e.2,e.2),by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have h2 : i=j := congrArg Prod.snd h
  subst j
  have h1 : line p i=line q i := congrArg Prod.fst h
  have := congrArg (fun v => line v i) h1
  simp only [decode.2.2] at this
  exact congrArg (fun x => (x,i)) this⟩
lemma lostP (A B : Finset P) : 4*A.card≤(flagsGone A B).card := by
  have inc : A.product (Finset.univ : Finset D) ⊆ flagsGone A B := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl (Finset.mem_product.mp he).1⟩
  simpa [Nat.mul_comm] using Finset.card_le_card inc
lemma lostL (A B : Finset P) : 4*B.card≤(flagsGone A B).card := by
  have inc : (B.product (Finset.univ : Finset D)).map swapE ⊆ flagsGone A B := by
    intro e he
    obtain ⟨⟨b,d⟩,hb,rfl⟩ := Finset.mem_map.mp he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Or.inr ?_⟩
    change line (line b d) d∈B
    rw [decode.2.2]
    exact (Finset.mem_product.mp hb).1
  simpa [Nat.mul_comm] using Finset.card_le_card inc

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma twoVertices : ∀ p l : P, (flagsGone {p} {l}).card = 7 ∨ (flagsGone {p} {l}).card=8 := by decide +kernel

theorem lostAtLeast (A B : Finset P) (proper : 0<A.card+B.card) :
    A.card+B.card+3 ≤ (flagsGone A B).card := by
  have hp := lostP A B
  have hl := lostL A B
  by_cases p : A.card=1
  · by_cases q : B.card=1
    · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp p
      obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp q
      have d := twoVertices a b
      simp only [Finset.card_singleton]
      omega
    · omega
  · omega

theorem methodCeiling (A B : Finset P) (proper : 0<A.card+B.card) :
    (retained A B).card - 1 + A.card+B.card ≤ 48 := by
  have loss := lostAtLeast A B proper
  have erased : (flagsGone A B).card ≤ 52 := by
    simpa using Finset.card_le_univ (flagsGone A B)
  have hA : A.card ≤ 13 := by simpa using Finset.card_le_univ A
  have hB : B.card ≤ 13 := by simpa using Finset.card_le_univ B
  simp only [retained,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have total : (Finset.univ : Finset (P×D)).card=52 := by decide
  rw [total]
  omega
end P19004.CutCeiling
