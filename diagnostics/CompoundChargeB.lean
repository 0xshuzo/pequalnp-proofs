import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_189_aux.Charge
open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

def pairs (C : KLine V) : Finset (KTerm V) := C.filter (fun T => T.card = 2)
def newPairs (C R : KLine V) : ℕ := ((pairs R) \ pairs C).card

theorem rawPairs (C : Clause V) : pairs (kLineOfClause C) = ∅ := by
  ext T
  simp only [pairs, Finset.mem_filter, kLineOfClause, Finset.mem_image,
    Finset.notMem_empty, iff_false, not_and]
  rintro ⟨l, _, rfl⟩
  simp

theorem weakCharge (C R : KLine V) : (pairs R).card ≤ (pairs C).card + newPairs C R := by
  have sub : pairs R ⊆ pairs C ∪ (pairs R \ pairs C) := by
    intro l hl
    by_cases h : l ∈ pairs C
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hl,h⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

theorem introCharge {C D R : KLine V} (h : IsResKAndIntro C D R) :
    (pairs R).card ≤ (pairs C).card + (pairs D).card + 1 := by
  obtain ⟨a,b,_,_,rfl⟩ := h
  have sub : pairs ((C.erase a ∪ D.erase b) ∪ {a ∪ b}) ⊆
      (pairs C ∪ pairs D) ∪ {a ∪ b} := by
    intro T hT
    obtain ⟨m,c⟩ := Finset.mem_filter.mp hT
    rcases Finset.mem_union.mp m with h | h
    · apply Finset.mem_union_left
      rcases Finset.mem_union.mp h with x | x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp x).2,c⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp x).2,c⟩)
    · exact Finset.mem_union_right _ h
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_union_le (pairs C ∪ pairs D) ({a ∪ b} : Finset (KTerm V))
  have h3 := Finset.card_union_le (pairs C) (pairs D)
  simp only [Finset.card_singleton] at h2
  omega

theorem elimCharge {C R : KLine V} (hw : ∀ t ∈ C, t.card ≤ 2) (h : IsResKAndElim C R) :
    (pairs R).card ≤ (pairs C).card := by
  obtain ⟨a,b,ha,hab,_,rfl⟩ := h
  apply Finset.card_le_card
  intro t ht
  obtain ⟨m,c⟩ := Finset.mem_filter.mp ht
  apply Finset.mem_filter.mpr
  refine ⟨?_,c⟩
  rcases Finset.mem_union.mp m with x | x
  · exact (Finset.mem_erase.mp x).2
  · have e : t = b := Finset.mem_singleton.mp x
    subst t
    have eq : b = a := Finset.eq_of_subset_of_card_le hab (by have := hw a ha; omega)
    exact eq.symm ▸ ha

theorem cutCharge {C D : KLine V} {T : KTerm V} (ht : T ∈ C) :
    (pairs (C.erase T ∪ (D \ T.image (fun l => ({(l.1, !l.2)} : KTerm V))))).card +
      (if T.card = 2 then 1 else 0) ≤ (pairs C).card + (pairs D).card := by
  have sub : pairs (C.erase T ∪ (D \ T.image (fun l => ({(l.1, !l.2)} : KTerm V)))) ⊆
      (pairs C).erase T ∪ pairs D := by
    intro t h
    obtain ⟨m,c⟩ := Finset.mem_filter.mp h
    rcases Finset.mem_union.mp m with x | x
    · obtain ⟨ne,mem⟩ := Finset.mem_erase.mp x
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr ⟨mem,c⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp x).1,c⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  by_cases e : T.card = 2
  · have ht' : T ∈ pairs C := Finset.mem_filter.mpr ⟨ht,e⟩
    have := Finset.card_erase_of_mem ht'
    have := Finset.card_pos.mpr ⟨T,ht'⟩
    simp only [if_pos e]
    omega
  · have := Finset.card_le_card (Finset.erase_subset T (pairs C))
    simp only [if_neg e]
    omega

/-- A tree whose counts are compound cuts and the number of paid pair introductions
    (one per binary introduction and the actual newly added pairs at each weakening). -/
inductive Tree : KLine V → ℕ → ℕ → Prop
 | ax (A : Clause V) : Tree (kLineOfClause A) 0 0
 | weak {A R c b} : Tree A c b → IsResKWeakening A R → Tree R c (b + newPairs A R)
 | elim {A R c b} : Tree A c b → (∀ T ∈ A, T.card ≤ 2) → IsResKAndElim A R → Tree R c b
 | intro {A B R c d e f} : Tree A c d → Tree B e f → IsResKAndIntro A B R →
     Tree R (c+e) (d+f+1)
 | cut {A B T c d e f} : Tree A c d → Tree B e f → T ∈ A → T.Nonempty →
     (∀ l ∈ T, ({(l.1,!l.2)} : KTerm V) ∈ B) →
     Tree (A.erase T ∪ (B \ T.image (fun l => ({(l.1,!l.2)} : KTerm V))))
       (c+e+(if T.card = 2 then 1 else 0)) (d+f)

def chargeIn {A D : KLine V} {T : KTerm V} {c b : ℕ} (_ : Tree D c b) (ht : T ∈ A) :=
  cutCharge (D := D) ht

theorem charge {R : KLine V} {cuts births : ℕ} (h : Tree R cuts births) :
    cuts + (pairs R).card ≤ births := by
  induction h with
  | ax A => simp [rawPairs]
  | weak t hw ih =>
    rename_i A R c b
    have := weakCharge A R
    omega
  | elim t w h ih => have := elimCharge w h; omega
  | intro t s h ih jh => have := introCharge h; omega
  | cut t s ht _ _ ih jh =>
    have := chargeIn s ht
    omega

end PEqualNP.Outside.L_pcx_189_aux.Charge
