import PEqualNP.Defs
namespace CycleRigidity8949
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem rigid {k : Nat} (row col : Fin k → V)
    (rowInj : Function.Injective row) (colInj : Function.Injective col)
    (apart : ∀ i j,row i ≠ col j) (onto : ∀ v, (∃ i,row i=v) ∨ ∃ j,col j=v)
    (step : Fin k → Fin k) (cyclic : ∀ i j, ∃ n : Nat, step^[n] i = j)
    (G : SimpleGraph V) (diag : ∀ i,G.Adj (row i) (col i))
    (next : ∀ i,G.Adj (row i) (col (step i))) (S : Finset V)
    (cov : ∀a b,G.Adj a b → a∈S ∨ b∈S) (budget : S.card≤k) :
    S = univ.image row ∨ S = (univ.image row)ᶜ := by
  classical
  let P := univ.filter fun i => row i ∈ S
  let Q := univ.filter fun i => col i ∈ S
  have pin (i) : i∈P ↔ row i∈S := by simp [P]
  have qin (i) : i∈Q ↔ col i∈S := by simp [Q]
  have disj : Disjoint (P.image row) (Q.image col) := by
    apply disjoint_left.mpr
    rintro y h j
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,he⟩ := mem_image.mp j
    exact apart i j he.symm
  have incl : (P.image row) ∪ (Q.image col) ⊆ S := by
    intro x hx
    rcases mem_union.mp hx with l | r
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp l
      exact (pin i).1 hi
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp r
      exact (qin i).1 hi
  have cnt := card_le_card incl
  rw [card_union_of_disjoint disj,card_image_of_injective _ rowInj,card_image_of_injective _ colInj] at cnt
  have missing : Pᶜ ⊆ Q := by
    intro i hi
    exact (qin i).2 ((cov _ _ (diag i)).resolve_left (fun h => (mem_compl.mp hi) ((pin i).2 h)))
  have pc : (Pᶜ).card + P.card = k := by
    have h := card_add_card_compl P
    simpa [Nat.add_comm] using h
  have eq : Pᶜ=Q := eq_of_subset_of_card_le missing (by omega)
  have closed (i : Fin k) (hi : i∈Pᶜ) : step i ∈ Pᶜ := by
    rw [eq]
    exact (qin _).2 ((cov _ _ (next i)).resolve_left (fun h => (mem_compl.mp hi) ((pin i).2 h)))
  have stepn (i : Fin k) (hi : i∈Pᶜ) (n : Nat) : step^[n] i ∈Pᶜ := by
    induction n with
    | zero => exact hi
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact closed _ ih
  have rs : (univ.image row).card=k := by simp [card_image_of_injective _ rowInj]
  have cs : (univ.image col).card=k := by simp [card_image_of_injective _ colInj]
  by_cases existsI : (Pᶜ).Nonempty
  · obtain ⟨i,hi⟩ := existsI
    have all (j : Fin k) : j∈Q := by
      obtain ⟨n,hn⟩ := cyclic i j
      rw [←eq,←hn]
      exact stepn i hi n
    have inc : univ.image col ⊆ S := by
      rintro _ hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact (qin j).1 (all j)
    have ec := eq_of_subset_of_card_le inc (by omega)
    right
    rw [←ec]
    ext y
    simp only [mem_image,mem_univ,true_and,mem_compl]
    constructor
    · rintro ⟨j,rfl⟩ ⟨i,e⟩
      exact apart i j e
    · intro h
      exact (onto y).resolve_left h
  · left
    have inc : univ.image row ⊆ S := by
      rintro _ hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      apply (pin j).1
      by_contra hn
      exact existsI ⟨j,mem_compl.mpr hn⟩
    exact (eq_of_subset_of_card_le inc (by omega)).symm
end CycleRigidity8949
