import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_516_aux

private def Violates (N : ℕ) (ρ : Fin N → Option Bool) : Prop :=
  (∃ i : Fin N, (i : ℕ) = 0 ∧ ρ i = some false) ∨
  (∃ i j : Fin N, (j : ℕ) = (i : ℕ) + 1 ∧ ρ i = some true ∧ ρ j = some false) ∨
  (∃ i : Fin N, (i : ℕ) + 1 = N ∧ ρ i = some true)

private def ind (F : Type) [Field F] {N : ℕ} (ρ : Fin N → Option Bool) : (Fin N → Bool) → F :=
  fun x => if ∀ i : Fin N, ρ i = none ∨ ρ i = some (x i) then 1 else 0

private lemma exists_functional (F : Type) [Field F] :
    ∀ (t N : ℕ), 2 ^ t ≤ N →
      ∃ L : ((Fin N → Bool) → F) →ₗ[F] F,
        L (fun _ => 1) = 1 ∧
        ∀ ρ : Fin N → Option Bool,
          (Finset.univ.filter (fun i : Fin N => ρ i ≠ none)).card ≤ t →
          Violates N ρ →
          L (ind F ρ) = 0 := by
  intro t
  induction t with
  | zero =>
    intro N hN
    let L : ((Fin N → Bool) → F) →ₗ[F] F :=
      { toFun := fun f => f (fun _ => false)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨L, rfl, ?_⟩
    intro ρ hcard hviol
    have hall_none : ∀ i : Fin N, ρ i = none := by
      intro i
      by_contra hne
      have hpos : 0 < (Finset.univ.filter (fun j : Fin N => ρ j ≠ none)).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      omega
    rcases hviol with ⟨i, _, hi⟩ | ⟨i, _, _, hi, _⟩ | ⟨i, _, hi⟩
    · rw [hall_none i] at hi; cases hi
    · rw [hall_none i] at hi; cases hi
    · rw [hall_none i] at hi; cases hi
  | succ t ih =>
    intro N hN
    let N1 : ℕ := 2 ^ t
    let N2 : ℕ := N - N1
    have hN1_pos : 1 ≤ N1 := Nat.one_le_pow t 2 (by omega)
    have hN1_le : 2 ^ t ≤ N1 := le_refl _
    have hN2_le : 2 ^ t ≤ N2 := by
      have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
      omega
    have hN2_pos : 1 ≤ N2 := le_trans (Nat.one_le_pow t 2 (by omega)) hN2_le
    obtain ⟨L1, hL1_one, hL1_zero⟩ := ih N1 hN1_le
    obtain ⟨L2, hL2_one, hL2_zero⟩ := ih N2 hN2_le
    let join : (Fin N1 → Bool) → (Fin N2 → Bool) → (Fin N → Bool) := fun u v i =>
      if h : i.val < N1 then u ⟨i.val, h⟩ else v ⟨i.val - N1, by omega⟩
    let LA : ((Fin N → Bool) → F) →ₗ[F] F :=
      { toFun := fun f => L1 (fun u => f (join u (fun _ => false)))
        map_add' := fun f g => by
          have : (fun u => (f + g) (join u (fun _ => false))) =
              (fun u => f (join u (fun _ => false))) + (fun u => g (join u (fun _ => false))) := rfl
          rw [this, map_add]
        map_smul' := fun c f => by
          have : (fun u => (c • f) (join u (fun _ => false))) =
              c • (fun u => f (join u (fun _ => false))) := rfl
          rw [this, map_smul]; rfl }
    let LB : ((Fin N → Bool) → F) →ₗ[F] F :=
      { toFun := fun f => L1 (fun u => L2 (fun v => f (join u v)))
        map_add' := fun f g => by
          have h1 : (fun u => L2 (fun v => (f + g) (join u v))) =
              (fun u => L2 (fun v => f (join u v))) + (fun u => L2 (fun v => g (join u v))) := by
            funext u
            have : (fun v => (f + g) (join u v)) = (fun v => f (join u v)) + (fun v => g (join u v)) := rfl
            rw [this, map_add]; rfl
          rw [h1, map_add]
        map_smul' := fun c f => by
          have h1 : (fun u => L2 (fun v => (c • f) (join u v))) =
              c • (fun u => L2 (fun v => f (join u v))) := by
            funext u
            have : (fun v => (c • f) (join u v)) = c • (fun v => f (join u v)) := rfl
            rw [this, map_smul]; rfl
          rw [h1, map_smul]; rfl }
    let LC : ((Fin N → Bool) → F) →ₗ[F] F :=
      { toFun := fun f => L2 (fun v => f (join (fun _ => true) v))
        map_add' := fun f g => by
          have : (fun v => (f + g) (join (fun _ => true) v)) =
              (fun v => f (join (fun _ => true) v)) + (fun v => g (join (fun _ => true) v)) := rfl
          rw [this, map_add]
        map_smul' := fun c f => by
          have : (fun v => (c • f) (join (fun _ => true) v)) =
              c • (fun v => f (join (fun _ => true) v)) := rfl
          rw [this, map_smul]; rfl }
    let L : ((Fin N → Bool) → F) →ₗ[F] F := LA - LB + LC
    refine ⟨L, ?_, ?_⟩
    · simp only [L, LinearMap.add_apply, LinearMap.sub_apply, LA, LB, LC, LinearMap.coe_mk,
        AddHom.coe_mk, hL2_one, hL1_one]
      ring
    · intro ρ hcard hviol
      let ρ1 : Fin N1 → Option Bool := fun i => ρ ⟨i.val, by omega⟩
      let ρ2 : Fin N2 → Option Bool := fun j => ρ ⟨N1 + j.val, by omega⟩
      have hind_split : ∀ u v, ind F ρ (join u v) = ind F ρ1 u * ind F ρ2 v := by
        intro u v
        simp only [ind]
        have hiff : (∀ i : Fin N, ρ i = none ∨ ρ i = some (join u v i)) ↔
            (∀ i : Fin N1, ρ1 i = none ∨ ρ1 i = some (u i)) ∧
            (∀ j : Fin N2, ρ2 j = none ∨ ρ2 j = some (v j)) := by
          constructor
          · intro h
            refine ⟨fun i => ?_, fun j => ?_⟩
            · have hi := h ⟨i.val, by omega⟩
              simpa [ρ1, join, i.isLt] using hi
            · have hj := h ⟨N1 + j.val, by omega⟩
              have hnot : ¬ (N1 + j.val < N1) := by omega
              have hsub : N1 + j.val - N1 = j.val := by omega
              simpa [ρ2, join, hnot, hsub] using hj
          · rintro ⟨h1, h2⟩ i
            by_cases hi : i.val < N1
            · simpa [ρ1, join, hi] using h1 ⟨i.val, hi⟩
            · have h2' := h2 ⟨i.val - N1, by omega⟩
              have heq : (⟨N1 + (i.val - N1), by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
              simpa [ρ2, join, hi, heq] using h2'
        by_cases h1 : ∀ i : Fin N1, ρ1 i = none ∨ ρ1 i = some (u i)
        · by_cases h2 : ∀ j : Fin N2, ρ2 j = none ∨ ρ2 j = some (v j)
          · have h12 : ∀ i : Fin N, ρ i = none ∨ ρ i = some (join u v i) := hiff.mpr ⟨h1, h2⟩
            simp [h1, h2, h12]
          · have h12 : ¬ ∀ i : Fin N, ρ i = none ∨ ρ i = some (join u v i) := fun h => h2 (hiff.mp h).2
            simp [h1, h2, h12]
        · have h12 : ¬ ∀ i : Fin N, ρ i = none ∨ ρ i = some (join u v i) := fun h => h1 (hiff.mp h).1
          simp [h1, h12]
      have hL_eval : L (ind F ρ) =
          L1 (ind F ρ1) * ind F ρ2 (fun _ => false) -
          L1 (ind F ρ1) * L2 (ind F ρ2) +
          ind F ρ1 (fun _ => true) * L2 (ind F ρ2) := by
        simp only [L, LinearMap.add_apply, LinearMap.sub_apply, LA, LB, LC, LinearMap.coe_mk,
          AddHom.coe_mk]
        have hA : L1 (fun u => ind F ρ (join u (fun _ => false))) =
            L1 (ind F ρ1) * ind F ρ2 (fun _ => false) := by
          have : (fun u => ind F ρ (join u (fun _ => false))) =
              ind F ρ2 (fun _ => false) • ind F ρ1 := by
            funext u; simp [hind_split, smul_eq_mul, mul_comm]
          rw [this, map_smul, smul_eq_mul, mul_comm]
        have hB : L1 (fun u => L2 (fun v => ind F ρ (join u v))) =
            L1 (ind F ρ1) * L2 (ind F ρ2) := by
          have hinner : (fun u => L2 (fun v => ind F ρ (join u v))) =
              L2 (ind F ρ2) • ind F ρ1 := by
            funext u
            have : (fun v => ind F ρ (join u v)) = ind F ρ1 u • ind F ρ2 := by
              funext v; simp [hind_split, smul_eq_mul]
            rw [this, map_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
          rw [hinner, map_smul, smul_eq_mul, mul_comm]
        have hC : L2 (fun v => ind F ρ (join (fun _ => true) v)) =
            ind F ρ1 (fun _ => true) * L2 (ind F ρ2) := by
          have : (fun v => ind F ρ (join (fun _ => true) v)) =
              ind F ρ1 (fun _ => true) • ind F ρ2 := by
            funext v; simp [hind_split, smul_eq_mul]
          rw [this, map_smul, smul_eq_mul]
        rw [hA, hB, hC]

      have hcard_split :
          (Finset.univ.filter (fun i : Fin N1 => ρ1 i ≠ none)).card +
          (Finset.univ.filter (fun j : Fin N2 => ρ2 j ≠ none)).card =
          (Finset.univ.filter (fun i : Fin N => ρ i ≠ none)).card := by
        let S1 := (Finset.univ.filter (fun i : Fin N1 => ρ1 i ≠ none)).image
          (fun i : Fin N1 => (⟨i.val, by omega⟩ : Fin N))
        let S2 := (Finset.univ.filter (fun j : Fin N2 => ρ2 j ≠ none)).image
          (fun j : Fin N2 => (⟨N1 + j.val, by omega⟩ : Fin N))
        have hd : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [S1, S2, Finset.mem_image] at hx1 hx2
          rcases hx1 with ⟨i, _, rfl⟩
          rcases hx2 with ⟨j, _, hj⟩
          have := congrArg Fin.val hj
          dsimp at this
          omega
        have hu : S1 ∪ S2 = Finset.univ.filter (fun i : Fin N => ρ i ≠ none) := by
          ext i
          simp only [Finset.mem_union, S1, S2, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, ρ1, ρ2]
          constructor
          · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> assumption
          · intro hi
            by_cases hlt : i.val < N1
            · left; exact ⟨⟨i.val, hlt⟩, hi, Fin.ext rfl⟩
            · right; refine ⟨⟨i.val - N1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
              have heq : (⟨N1 + (i.val - N1), by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
              rwa [heq]
        rw [← hu, Finset.card_union_of_disjoint hd]
        have hc1 : S1.card = (Finset.univ.filter (fun i : Fin N1 => ρ1 i ≠ none)).card :=
          Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg (fun x : Fin N => x.val) h; dsimp at this; omega))
        have hc2 : S2.card = (Finset.univ.filter (fun j : Fin N2 => ρ2 j ≠ none)).card :=
          Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg (fun x : Fin N => x.val) h; dsimp at this; omega))
        rw [hc1, hc2]
      set c1 := (Finset.univ.filter (fun i : Fin N1 => ρ1 i ≠ none)).card
      set c2 := (Finset.univ.filter (fun j : Fin N2 => ρ2 j ≠ none)).card
      have hc12 : c1 + c2 ≤ t + 1 := by omega

      have hleft : Violates N1 ρ1 → (∃ i : Fin N1, ρ1 i = some false) → L (ind F ρ) = 0 := by
        intro hv1 ⟨i0, hi0⟩
        have hind1_true : ind F ρ1 (fun _ => true) = 0 := by
          simp only [ind]
          have hnot : ¬ ∀ i : Fin N1, ρ1 i = none ∨ ρ1 i = some true := by
            intro h; rcases h i0 with h' | h' <;> rw [hi0] at h' <;> cases h'
          simp [hnot]
        rw [hL_eval, hind1_true, zero_mul, add_zero]
        by_cases hc1_le : c1 ≤ t
        · rw [hL1_zero ρ1 hc1_le hv1]; ring
        · have hc2_zero : c2 = 0 := by omega
          have hρ2_none : ∀ j : Fin N2, ρ2 j = none := by
            intro j; by_contra hne
            have : 0 < c2 := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
            omega
          have hind2_one : ind F ρ2 = fun _ => 1 := by
            funext v; simp [ind, hρ2_none]
          rw [hind2_one, hL2_one]; ring

      have hright : Violates N2 ρ2 → (∃ j : Fin N2, ρ2 j = some true) → L (ind F ρ) = 0 := by
        intro hv2 ⟨j0, hj0⟩
        have hind2_false : ind F ρ2 (fun _ => false) = 0 := by
          simp only [ind]
          have hnot : ¬ ∀ j : Fin N2, ρ2 j = none ∨ ρ2 j = some false := by
            intro h; rcases h j0 with h' | h' <;> rw [hj0] at h' <;> cases h'
          simp [hnot]
        rw [hL_eval, hind2_false, mul_zero, zero_sub]
        by_cases hc2_le : c2 ≤ t
        · rw [hL2_zero ρ2 hc2_le hv2]; ring
        · have hc1_zero : c1 = 0 := by omega
          have hρ1_none : ∀ i : Fin N1, ρ1 i = none := by
            intro i; by_contra hne
            have : 0 < c1 := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
            omega
          have hind1_one : ind F ρ1 = fun _ => 1 := by
            funext u; simp [ind, hρ1_none]
          rw [hind1_one, hL1_one]; ring
      rcases hviol with ⟨i, hi0, hρi⟩ | ⟨i, j, hij, hρi, hρj⟩ | ⟨i, hiN, hρi⟩
      ·
        have hi_lt : i.val < N1 := by omega
        refine hleft (Or.inl ⟨⟨i.val, hi_lt⟩, hi0, ?_⟩) ⟨⟨i.val, hi_lt⟩, ?_⟩ <;>
          simpa [ρ1] using hρi
      ·
        by_cases hj_lt : j.val < N1
        ·
          refine hleft (Or.inr (Or.inl ⟨⟨i.val, by omega⟩, ⟨j.val, hj_lt⟩, hij, ?_, ?_⟩))
            ⟨⟨j.val, hj_lt⟩, ?_⟩ <;> simpa [ρ1] using (by first | exact hρi | exact hρj)
        · by_cases hi_lt : i.val < N1
          ·
            have hi_eq : i.val + 1 = N1 := by omega
            have hj_eq : j.val = N1 := by omega
            have hv1 : Violates N1 ρ1 := Or.inr (Or.inr ⟨⟨i.val, hi_lt⟩, hi_eq, by simpa [ρ1] using hρi⟩)
            have hρ2_0 : ρ2 ⟨0, by omega⟩ = some false := by
              have heq : (⟨N1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
              simp only [ρ2, Fin.val_zero, add_zero, heq]
              exact hρj
            have hv2 : Violates N2 ρ2 := Or.inl ⟨⟨0, by omega⟩, rfl, hρ2_0⟩
            have hc1_pos : 1 ≤ c1 := Finset.card_pos.mpr ⟨⟨i.val, hi_lt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ρ1, hρi]⟩⟩
            have hc2_pos : 1 ≤ c2 := Finset.card_pos.mpr ⟨⟨0, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hρ2_0]⟩⟩
            rw [hL_eval, hL1_zero ρ1 (by omega) hv1, hL2_zero ρ2 (by omega) hv2]
            ring
          ·
            have hρ2i : ρ2 ⟨i.val - N1, by omega⟩ = some true := by
              have heq : (⟨N1 + (i.val - N1), by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
              simpa [ρ2, heq] using hρi
            have hρ2j : ρ2 ⟨j.val - N1, by omega⟩ = some false := by
              have heq : (⟨N1 + (j.val - N1), by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
              simpa [ρ2, heq] using hρj
            exact hright (Or.inr (Or.inl ⟨⟨i.val - N1, by omega⟩, ⟨j.val - N1, by omega⟩,
              by dsimp; omega, hρ2i, hρ2j⟩)) ⟨⟨i.val - N1, by omega⟩, hρ2i⟩
      ·
        have hρ2i : ρ2 ⟨i.val - N1, by omega⟩ = some true := by
          have heq : (⟨N1 + (i.val - N1), by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
          simpa [ρ2, heq] using hρi
        exact hright (Or.inr (Or.inr ⟨⟨i.val - N1, by omega⟩, by dsimp; omega, hρ2i⟩))
          ⟨⟨i.val - N1, by omega⟩, hρ2i⟩

end PEqualNP.Outside.L_clb_516_aux

theorem PEqualNP.Outside.L_clb_516 : ∀ (F : Type) [Field F] (N t : ℕ), 2 ^ t ≤ N →
  (fun _ : Fin N → Bool => (1 : F)) ∉ Submodule.span F
    {g : (Fin N → Bool) → F | ∃ ρ : Fin N → Option Bool,
      (Finset.univ.filter (fun i : Fin N => ρ i ≠ none)).card ≤ t ∧
      ((∃ i : Fin N, (i : ℕ) = 0 ∧ ρ i = some false) ∨
        (∃ i j : Fin N, (j : ℕ) = (i : ℕ) + 1 ∧ ρ i = some true ∧ ρ j = some false) ∨
        (∃ i : Fin N, (i : ℕ) + 1 = N ∧ ρ i = some true)) ∧
      g = fun x : Fin N → Bool => if ∀ i : Fin N, ρ i = none ∨ ρ i = some (x i) then 1 else 0} := by
  intro F _ N t hNt hmem
  obtain ⟨L, hL1, hL0⟩ := PEqualNP.Outside.L_clb_516_aux.exists_functional F t N hNt
  have hzero : L (fun _ : Fin N → Bool => (1 : F)) = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro g ⟨ρ, hcard, hviol, rfl⟩
      exact hL0 ρ hcard hviol
    · exact map_zero L
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [map_smul, hx, smul_zero]
  rw [hL1] at hzero
  exact one_ne_zero hzero
