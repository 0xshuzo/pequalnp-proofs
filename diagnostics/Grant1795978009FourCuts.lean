import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18820

theorem saturated_codes (L R : Fin 16 → Set (Fin 16))
    (diag : ∀ i, ∃ w, w ∈ L i ∧ w ∈ R i)
    (off : ∀ i j, i ≠ j → ∀ w, w ∈ L i → w ∈ R j → False) :
    ∃ p : Fin 16 ≃ Fin 16, ∀ i, L i = {p i} ∧ R i = {p i} := by
  classical
  choose f hL hR using diag
  have inj : Function.Injective f := by
    intro i j e
    by_contra h
    exact off i j h (f i) (hL i) (e.symm ▸ hR j)
  let p : Fin 16 ≃ Fin 16 := Equiv.ofBijective f
    ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨p, fun i => ⟨?_, ?_⟩⟩
  · ext w
    constructor
    · intro hw
      obtain ⟨j,rfl⟩ := p.surjective w
      by_cases e : i = j
      · subst j
        rfl
      · exact False.elim (off i j e (p j) hw (hR j))
    · intro hw
      change w = p i at hw
      exact hw.symm ▸ hL i
  · ext w
    constructor
    · intro hw
      obtain ⟨j,rfl⟩ := p.surjective w
      by_cases e : i = j
      · subst j
        rfl
      · exact False.elim (off j i (Ne.symm e) (p j) (hL j) hw)
    · intro hw
      change w = p i at hw
      exact hw.symm ▸ hR i

private theorem arithmetic : ∀ a b q : Fin 8, a.val+b.val+q.val ≤ 7 →
    a.val*b.val+2*q.val ≤ 14 := by decide +kernel

theorem reverse_bank_floor (a b q : Nat)
    (parents : Fin 16 → ((Fin a × Fin b) ⊕ (Fin q × Fin 2)))
    (distinct : Function.Injective parents) : 8 ≤ a + b + q := by
  have h := Fintype.card_le_of_injective parents distinct
  simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod] at h
  by_contra! lt
  have h' := arithmetic ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨q, by omega⟩
    (by change a + b + q ≤ 7; omega)
  change a*b+2*q ≤ 14 at h'
  omega

theorem four_cut_price (f s a b q : Nat)
    (parents : Fin 16 → ((Fin a × Fin b) ⊕ (Fin q × Fin 2)))
    (distinct : Function.Injective parents)
    (transpose : 16 + a + b + q + (32 - 8) ≤ f)
    (ending : f + 4 + 3 ≤ s) : 55 ≤ s := by
  have := reverse_bank_floor a b q parents distinct
  omega

end PEqualNP.Outside.L_meta_18820
