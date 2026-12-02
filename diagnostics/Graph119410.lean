import Mathlib
import PEqualNP.Defs

open Finset
open scoped BigOperators

namespace PEqualNP.Outside.L_meta_119410

variable {V : Type} [Fintype V] [DecidableEq V]

def completeOn (N : V → Finset V) (s : Finset V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → b ∈ N a

def strong (N : V → Finset V) (k : ℕ) (u : V) : Finset V :=
  (N u).filter fun w => k - 2 ≤ ((N u) ∩ (N w)).card

def candidates (N : V → Finset V) (k : ℕ) : Finset V :=
  univ.filter fun u => k - 1 ≤ (strong N k u).card

def confirmed (N : V → Finset V) (k : ℕ) : Finset V :=
  (candidates N k).filter fun u => k - 1 ≤ ((N u) ∩ candidates N k).card

theorem storedClique {N : V → Finset V} {s : Finset V} {k : ℕ}
    (ks : s.card = k) (cl : completeOn N s) : k ≤ (confirmed N k).card := by
  classical
  have strongInside {a : V} (ha : a ∈ s) : s.erase a ⊆ strong N k a := by
    intro b hb
    obtain ⟨hba, hbs⟩ := Finset.mem_erase.mp hb
    apply Finset.mem_filter.mpr
    refine ⟨cl a ha b hbs hba.symm, ?_⟩
    have sub : (s.erase a).erase b ⊆ (N a) ∩ (N b) := by
      intro c hc
      obtain ⟨hcb, hca'⟩ := Finset.mem_erase.mp hc
      obtain ⟨hca, hcs⟩ := Finset.mem_erase.mp hca'
      exact Finset.mem_inter.mpr ⟨cl a ha c hcs hca.symm, cl b hbs c hcs hcb.symm⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, ks] at h
    omega
  have inc : s ⊆ candidates N k := by
    intro a ha
    apply Finset.mem_filter.mpr
    have h := Finset.card_le_card (strongInside ha)
    rw [Finset.card_erase_of_mem ha, ks] at h
    exact ⟨Finset.mem_univ _,h⟩
  have sub : s ⊆ confirmed N k := by
    intro a ha
    apply Finset.mem_filter.mpr
    have il : s.erase a ⊆ (N a) ∩ candidates N k := by
      intro b hb
      obtain ⟨hne,hbs⟩ := Finset.mem_erase.mp hb
      exact Finset.mem_inter.mpr ⟨cl a ha b hbs hne.symm,inc hbs⟩
    have h := Finset.card_le_card il
    rw [Finset.card_erase_of_mem ha,ks] at h
    exact ⟨inc ha,h⟩
  simpa [ks] using Finset.card_le_card sub

theorem exactDegreeClique {N : V → Finset V} (noLoop : ∀ a, a ∉ N a)
    (sym : ∀ a b, b ∈ N a → a ∈ N b) {k : ℕ} (hk : 3 ≤ k)
    {a : V} (ha : a ∈ candidates N k) (small : (N a).card < k) :
    ∃ s : Finset V, s.card = k ∧ completeOn N s := by
  classical
  have u : k - 1 ≤ (strong N k a).card := (Finset.mem_filter.mp ha).2
  have sub : strong N k a ⊆ N a := Finset.filter_subset _ _
  have bound := Finset.card_le_card sub
  have exactSize : (N a).card = k-1 := by omega
  have same : strong N k a = N a := Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨insert a (N a),?_,?_⟩
  · rw [Finset.card_insert_of_notMem (noLoop a),exactSize]
    omega
  · intro p hp q hq hne
    obtain (rfl | hp) := Finset.mem_insert.mp hp
    · exact (Finset.mem_insert.mp hq).resolve_left hne.symm
    obtain (rfl | hq) := Finset.mem_insert.mp hq
    · exact sym _ _ hp
    have hp' : p ∈ strong N k a := same.symm ▸ hp
    have many := (Finset.mem_filter.mp hp').2
    have inside : (N a) ∩ (N p) ⊆ (N a).erase p := by
      intro b hb
      obtain ⟨hba,hbp⟩ := Finset.mem_inter.mp hb
      exact Finset.mem_erase.mpr ⟨fun h => noLoop p (h ▸ hbp),hba⟩
    have rev : (N a ∩ N p) = (N a).erase p :=
      Finset.eq_of_subset_of_card_le inside (by rw [Finset.card_erase_of_mem hp,exactSize]; omega)
    have hq' : q ∈ (N a).erase p := Finset.mem_erase.mpr ⟨hne.symm,hq⟩
    exact (Finset.mem_inter.mp (rev.symm ▸ hq')).2

theorem linearExcessSound {N : V → Finset V} (noLoop : ∀ a, a ∉ N a)
    (sym : ∀ a b, b ∈ N a → a ∈ N b) {k : ℕ} (hk : 3 ≤ k)
    (budget : ∑ v : V, (N v).card ≤ k*(k+1)) (yes : k ≤ (confirmed N k).card) :
    ∃ s : Finset V, s.card = k ∧ completeOn N s := by
  classical
  by_contra impossible
  let A := candidates N k
  have high (a : V) (ha : a ∈ A) : k ≤ (N a).card := by
    by_contra! short
    exact impossible (exactDegreeClique noLoop sym hk ha short)
  have confSub : confirmed N k ⊆ A := Finset.filter_subset _ _
  have lower : k ≤ A.card := yes.trans (Finset.card_le_card confSub)
  have sumLower : A.card*k ≤ ∑ a ∈ A, (N a).card := by
    simpa using (Finset.sum_le_sum (s:=A) (f:=fun _ => k) (g:=fun a => (N a).card) high)
  have sumBound (S : Finset V) : ∑ a ∈ S, (N a).card ≤ k*(k+1) :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans budget
  by_cases small : A.card ≤ k
  · have size : A.card = k := by omega
    have full : confirmed N k = A := Finset.eq_of_subset_of_card_le confSub (by omega)
    apply impossible
    refine ⟨A,size,?_⟩
    intro a ha b hb hne
    have qualified : a ∈ confirmed N k := full.symm ▸ ha
    have many : k-1 ≤ ((N a) ∩ A).card := (Finset.mem_filter.mp qualified).2
    have sub : (N a) ∩ A ⊆ A.erase a := by
      intro z hz
      obtain ⟨hn,hin⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_erase.mpr ⟨fun he => noLoop a (he ▸ hn),hin⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_erase_of_mem ha,size]; exact many)
    have hmem : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hne.symm,hb⟩
    exact (Finset.mem_inter.mp (eq.symm ▸ hmem)).1
  · have minSum : k*(k+1) ≤ ∑ a ∈ A, (N a).card := by
      calc
        k*(k+1) = (k+1)*k := Nat.mul_comm _ _
        _ ≤ A.card*k := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := sumLower
    have size : A.card = k+1 := by
      by_contra! ne
      have gt : k+2 ≤ A.card := by omega
      have p := Nat.mul_le_mul_right k gt
      have q := sumBound A
      nlinarith
    have inside (a : V) (ha : a ∈ A) : N a ⊆ A := by
      intro b hb
      by_contra hba
      have pos : 0 < (N b).card := Finset.card_pos.mpr ⟨a,sym a b hb⟩
      have total := sumBound (insert b A)
      rw [Finset.sum_insert hba] at total
      omega
    obtain ⟨T,tsub,tcard⟩ := Finset.exists_subset_card_eq lower
    apply impossible
    refine ⟨T,tcard,?_⟩
    intro a ha b hb hne
    have haA := tsub ha
    have sub : N a ⊆ A.erase a := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun he => noLoop a (he ▸ hz),inside a haA hz⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_erase_of_mem haA,size]
      simpa using high a haA)
    have hmem : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hne.symm,tsub hb⟩
    exact eq.symm ▸ hmem

end PEqualNP.Outside.L_meta_119410
