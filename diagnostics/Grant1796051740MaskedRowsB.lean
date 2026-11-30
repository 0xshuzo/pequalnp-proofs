import PEqualNP.Outside.L_meta_25875

namespace DotPortRows
open Finset PEqualNP.Outside.L_meta_25875.Fibers
open scoped Matrix

lemma enumeration (k : Nat) : Function.Bijective (fun j : Fin (2^k) => ψ k j.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => Fin.ext (ψ_inj k _ _ x.isLt y.isLt h), ?_⟩
  simp [ZMod.card]

lemma values (k : Nat) (v : Fin k → ZMod 2) (nz : v ≠ 0) (c : ZMod 2) :
    ((univ : Finset (Fin (2 ^ k))).filter (fun j => v ⬝ᵥ ψ k j.val = c)).card = 2^(k-1) := by
  classical
  have ij := enumeration k
  have ind : LinearIndependent (ZMod 2) (fun _ : Fin 1 => v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    rcases z2_cases (g 0) with z | o
    · exact z
    · have bad : v=0 := by simpa [Fin.sum_univ_one,o] using hg
      exact False.elim (nz bad)
  rw [← fiber k 1 (fun _ : Fin 1 => v) ind (fun _ => c)]
  apply Finset.card_bij (fun j _ => ψ k j.val)
  · intro j hj
    simp only [mem_filter,mem_univ,true_and] at hj ⊢
    exact fun _ => hj
  · intro x _ y _ h
    exact ij.1 h
  · intro w hw
    obtain ⟨j,hj⟩ := ij.2 w
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,hj⟩
    change ψ k j.val = w at hj
    rw [hj]
    exact (mem_filter.mp hw).2 (0 : Fin 1)

theorem balancedRows (k : Nat) (hk : 1 ≤ k) (x : Fin (2^k)) (ne : x.val ≠ 0) (b : Bool) :
    ((univ : Finset (Fin (2^k))).filter (fun j => dot k x j = b)).card = 2^k/2 := by
  classical
  have nz : ψ k x.val ≠ 0 := fun h => ne ((ψ_zero_iff _ _ x.isLt).mp h)
  have ch (j : Fin (2^k)) : dot k x j = b ↔ ψ k x.val ⬝ᵥ ψ k j.val = β b := by
    rw [← dot_eq]
    cases dot k x j <;> cases b <;> decide
  have price := values k (ψ k x.val) nz (β b)
  simp only [← ch] at price
  rw [price]
  obtain ⟨l,eq⟩ : ∃ l,k=l+1 := ⟨k-1,by omega⟩
  subst k
  simp [pow_succ]

theorem distance (k : Nat) (hk : 1 ≤ k) (a b : Fin (2^k)) (ne : a ≠ b) :
    (univ.filter (fun j => dot k a j ≠ dot k b j)).card = 2^k/2 := by
  classical
  have nz := ψ_add_ne k _ _ a.isLt b.isLt (fun eq => ne (Fin.ext eq))
  have eq (j : Fin (2^k)) : dot k a j ≠ dot k b j ↔
      (ψ k a.val + ψ k b.val) ⬝ᵥ ψ k j.val = 1 := by
    rw [bool_ne,dot_eq,dot_eq,add_dotProduct]
  simp only [eq]
  rw [values k _ nz 1]
  obtain ⟨l,e⟩ : ∃ l,k=l+1 := ⟨k-1,by omega⟩
  subst k
  simp [pow_succ]

theorem maskPrice (k : Nat) (hk : 1 ≤ k) (a b : Fin (2^k)) (ne : a ≠ b)
    (A B : Finset (Fin (2^k))) (blank : Fin (2^k) → Bool)
    (ha : ∀ j ∉ A, dot k a j = blank j) (hb : ∀ j ∉ B, dot k b j = blank j) :
    2^k/2 ≤ A.card + B.card := by
  classical
  have sub : univ.filter (fun j => dot k a j ≠ dot k b j) ⊆ A ∪ B := by
    intro j hj
    by_contra hn
    have na : j ∉ A := fun h => hn (mem_union_left _ h)
    have nb : j ∉ B := fun h => hn (mem_union_right _ h)
    exact (mem_filter.mp hj).2 ((ha j na).trans (hb j nb).symm)
  rw [← distance k hk a b ne]
  exact (card_le_card sub).trans (card_union_le A B)

theorem paid (N L size w : Nat) (wide : 64 ≤ N) (even : 2 ∣ N)
    (used : 2*N ≤ L+2) (reads : L+w ≤ size+3) (mask : N/2 ≤ w) :
    9*N < 4*size := by omega
end DotPortRows
