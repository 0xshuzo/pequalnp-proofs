import PEqualNP.Defs

namespace Residual18862
variable {U I : Type} [DecidableEq U]
inductive Tape (step : U → U → U → Prop) (S : Finset U) : Nat → Finset U → Prop where
  | nil : Tape step S 0 S
  | snoc {n B a b w} : Tape step S n B → a ∈ B → b ∈ B → step a b w →
      Tape step S (n+1) (insert w B)

end Residual18862
namespace Fresh18862
open Residual18862
abbrev Row (n : ℕ) := Fin n → Bool
abbrev Term (n : ℕ) := Set (Row n)
def base (n : ℕ) : Set (Term n) := {∅,Set.univ} ∪ Set.range (fun i : Fin n => {x : Row n | x i=true})
noncomputable def avail {n} (L : List (Term n)) : Set (Term n) := by
  classical
  exact base n ∪ ↑L.toFinset
def legal {n} (L : List (Term n)) := ∀ i T, L[i]? = some T →
    ∃ A ∈ avail (L.take i), ∃ B ∈ avail (L.take i), T=A∩B ∨ T=A∪B

noncomputable def words {n : ℕ} {U : Type} [DecidableEq U]
    (sig : Term n → U) (L : List (Term n)) : Finset U :=
  (L.map sig).toFinset

/-- Only the first appearance of a signature outside the free pool costs a gate. -/
theorem squeeze {n : ℕ} {U : Type} [DecidableEq U] {step : U → U → U → Prop}
    (sig : Term n → U) (B : Finset U)
    (raw : ∀ A ∈ base n, sig A ∈ B)
    (gate : ∀ A C T : Term n, T=A∩C ∨ T=A∪C → step (sig A) (sig C) (sig T))
    (L : List (Term n)) (leg : legal L) :
    Tape step B ((words sig L) \ B).card (B ∪ words sig L) := by
  classical
  induction L using List.reverseRecOn with
  | nil => simpa [words] using (Tape.nil (step:=step) (S:=B))
  | append_singleton L T ih =>
    have prev : legal L := by
      intro i S hi
      have h := (List.getElem?_eq_some_iff.mp hi).1
      have h2 := leg i S ((List.getElem?_append_left h).trans hi)
      rwa [List.take_append_of_le_length h.le] at h2
    have hist := ih prev
    obtain ⟨A,ha,C,hc,expr⟩ := leg L.length T (by simp)
    rw [List.take_append_length] at ha hc
    have inBank (q : Term n) (hq : q ∈ avail L) : sig q ∈ B ∪ words sig L := by
      rcases hq with h|h
      · exact Finset.mem_union_left _ (raw q h)
      · have hm : q ∈ L := by simpa using h
        exact Finset.mem_union_right _ (by simpa [words] using List.mem_map_of_mem (f:=sig) hm)
    have last : words sig (L++[T]) = insert (sig T) (words sig L) := by
      ext w
      simp [words, or_comm]
    rw [last]
    by_cases h : sig T ∈ B ∪ words sig L
    · have hbank : B ∪ insert (sig T) (words sig L) = B ∪ words sig L := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert] at *
        aesop
      have hdiff : insert (sig T) (words sig L) \ B = words sig L \ B := by
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at *
        aesop
      simpa only [hbank,hdiff] using hist
    · have ht := Tape.snoc hist (inBank A ha) (inBank C hc) (gate A C T expr)
      have hbank : B ∪ insert (sig T) (words sig L) = insert (sig T) (B ∪ words sig L) := by
        ext w
        simp only [Finset.mem_insert, Finset.mem_union]
        tauto
      have hdiff : insert (sig T) (words sig L) \ B = insert (sig T) (words sig L \ B) := by
        have hB : sig T ∉ B := fun hb => h (Finset.mem_union_left _ hb)
        ext w
        simp only [Finset.mem_insert, Finset.mem_sdiff] at *
        aesop
      have missing : sig T ∉ words sig L \ B := fun hw => h (Finset.mem_union_right _ (Finset.mem_sdiff.mp hw).1)
      simpa only [hbank,hdiff,Finset.card_insert_of_notMem missing] using ht

end Fresh18862
