import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_564_aux

/-- The central row and column are always available. A noncentral row can otherwise
use only its own column, controlled by its diagonal bit. -/
def hub {α : Type*} (p : α) (b : α → Prop) (i j : α) : Prop :=
  i = p ∨ j = p ∨ (i = j ∧ b i)

theorem hub_iff {α : Type*} [DecidableEq α] (p : α) (b : α → Prop) :
    (∃ σ : Equiv.Perm α, ∀ i, hub p b i (σ i)) ↔
    ∀ i, i ≠ p → ¬ b i → ∀ j, j ≠ p → ¬ b j → i = j := by
  classical
  constructor
  · rintro ⟨σ,h⟩ i ip hi j jp hj
    have out (u : α) (up : u ≠ p) (hu : ¬ b u) : σ u = p := by
      rcases h u with e | e | e
      · exact False.elim (up e)
      · exact e
      · exact False.elim (hu e.2)
    exact σ.injective ((out i ip hi).trans (out j jp hj).symm)
  · intro unique
    by_cases hex : ∃ i, i ≠ p ∧ ¬ b i
    · obtain ⟨i,ip,hi⟩ := hex
      refine ⟨Equiv.swap i p,?_⟩
      intro j
      by_cases jp : j = p
      · exact Or.inl jp
      by_cases ji : j = i
      · subst j
        exact Or.inr (Or.inl (Equiv.swap_apply_left _ _))
      refine Or.inr (Or.inr ⟨(Equiv.swap_apply_of_ne_of_ne ji jp).symm,?_⟩)
      by_contra hj
      exact ji (unique j jp hj i ip hi)
    · refine ⟨Equiv.refl α,?_⟩
      intro i
      by_cases ip : i = p
      · exact Or.inl ip
      refine Or.inr (Or.inr ⟨rfl,?_⟩)
      by_contra hi
      exact hex ⟨i,ip,hi⟩

/-- A nonempty zero observation inside an affine fiber occupies at least a
1/card(B) share. Neither the observation nor the target map needs to be onto. -/
theorem affine_price {A B H : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup H]
    [Fintype A] [Fintype B] [DecidableEq H] [DecidableEq B]
    (F : A →+ H) (P : A →+ B) (t : H) (z : A) (fz : F z = t) (pz : P z = 0) :
    (Finset.univ.filter (fun a => F a = t)).card ≤ Fintype.card B *
      (Finset.univ.filter (fun a => F a = t ∧ P a = 0)).card := by
  classical
  let rep (b : B) : A := if e : ∃ a, F a = t ∧ P a = b then e.choose else z
  have rep_spec (a : A) (ha : F a = t) :
      F (rep (P a)) = t ∧ P (rep (P a)) = P a := by
    have e : ∃ x, F x = t ∧ P x = P a := ⟨a,ha,rfl⟩
    simpa [rep,dif_pos e] using e.choose_spec
  let key (a : A) := (P a,a - rep (P a) + z)
  let Z := Finset.univ.filter (fun a => F a = t ∧ P a = 0)
  have hc : (Finset.univ.filter (fun a => F a = t)).card ≤
      ((Finset.univ : Finset B) ×ˢ Z).card := by
    apply Finset.card_le_card_of_injOn key
    · intro a ha
      have fa := (Finset.mem_filter.mp ha).2
      have r := rep_spec a fa
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
      · change F (a - rep (P a) + z) = t
        rw [map_add,map_sub,fa,r.1,fz,sub_self,zero_add]
      · change P (a - rep (P a) + z) = 0
        rw [map_add,map_sub,r.2,pz,sub_self,zero_add]
    · intro a ha c hc' eq
      have h1 : P a = P c := congrArg Prod.fst eq
      have h2 : a - rep (P a) + z = c - rep (P c) + z := congrArg Prod.snd eq
      rw [h1] at h2
      exact sub_left_inj.mp (add_right_cancel h2)
  simpa [Z] using hc

/-- In particular if omitting any one bundle remains feasible and omitting any
two is impossible, the number of equal-cost bundles is bounded by the alphabet. -/
theorem threshold_price {I A B H : Type*} [Fintype I] [Nonempty I]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup H]
    [Fintype A] [Fintype B] [DecidableEq H] [DecidableEq B]
    (F : A →+ H) (P : I → A →+ B) (t : H)
    (single : ∀ i, ∃ a, F a = t ∧ P i a = 0)
    (pair : ∀ a, F a = t → ∀ i j, P i a = 0 → P j a = 0 → i = j) :
    Fintype.card I ≤ Fintype.card B := by
  classical
  let S := Finset.univ.filter (fun a => F a = t)
  let Z (i : I) := Finset.univ.filter (fun a => F a = t ∧ P i a = 0)
  have total : ∑ i, (Z i).card ≤ S.card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro a ha
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
    · intro i hi j hj ne
      apply Finset.disjoint_left.mpr
      intro a hai haj
      have a1 := (Finset.mem_filter.mp hai).2
      have a2 := (Finset.mem_filter.mp haj).2
      exact ne (pair a a1.1 i j a1.2 a2.2)
  have each (i : I) : S.card ≤ Fintype.card B * (Z i).card := by
    obtain ⟨z,fz,pz⟩ := single i
    exact affine_price F (P i) t z fz pz
  have b : Fintype.card I * S.card ≤ Fintype.card B * S.card := calc
    Fintype.card I * S.card = ∑ _i : I, S.card := by simp
    _ ≤ ∑ i, Fintype.card B * (Z i).card := Finset.sum_le_sum fun i _ => each i
    _ = Fintype.card B * ∑ i, (Z i).card := by rw [Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ total
  have pos : 0 < S.card := by
    obtain ⟨z,h,_⟩ := single (Classical.choice (inferInstance : Nonempty I))
    exact Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  exact Nat.le_of_mul_le_mul_right b pos

end PEqualNP.Outside.L_clb_564_aux
