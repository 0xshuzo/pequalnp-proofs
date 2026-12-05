import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24493

variable {n : ℕ} (adj : Fin n → Fin n → Bool)

def family (S : Finset (Fin n)) :=
  S.powerset.filter (fun I => (∀ x ∈ I, ∀ y ∈ I, adj x y = false) ∧
    ∀ x ∈ S, x ∉ I → ∃ y ∈ I, adj x y = true)

def hood (S : Finset (Fin n)) (u : Fin n) :=
  S.filter (fun x => x = u ∨ adj u x = true)

lemma remove_vertex {S I : Finset (Fin n)} {u : Fin n}
    (sym : ∀ a b, adj a b = adj b a)
    (hi : I ∈ family adj S) (hu : u ∈ I) :
    I.erase u ∈ family adj (S \ hood adj S u) := by
  obtain ⟨hsub, hind, hdom⟩ := Finset.mem_filter.mp hi
  have hs := Finset.mem_powerset.mp hsub
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hne, hxi⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_sdiff.mpr ⟨hs hxi, by simp [hood, hne, hind u hu x hxi]⟩
  · intro x hx y hy
    exact hind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
  · intro x hx hn
    obtain ⟨hxs, hxn⟩ := Finset.mem_sdiff.mp hx
    have haway : ¬ (x = u ∨ adj u x = true) := fun h =>
      hxn (Finset.mem_filter.mpr ⟨hxs, h⟩)
    obtain ⟨y, hy, he⟩ := hdom x hxs (fun h =>
      hn (Finset.mem_erase.mpr ⟨fun e => haway (Or.inl e), h⟩))
    refine ⟨y, Finset.mem_erase.mpr ⟨?_, hy⟩, he⟩
    rintro rfl
    exact haway (Or.inr ((sym x y) ▸ he))

lemma cube_bound (k : ℕ) : k^3 ≤ 3^k := by
  match k with
  | 0 | 1 | 2 => decide
  | j + 3 =>
    induction j with
    | zero => decide
    | succ i ih =>
      rw [show i.succ + 3 = (i + 3) + 1 by omega, pow_succ]
      calc
        (i + 3 + 1)^3 ≤ (i + 3)^3 * 3 := by nlinarith [Nat.zero_le (i^3), Nat.zero_le (i^2)]
        _ ≤ 3^(i+3) * 3 := Nat.mul_le_mul_right _ ih

lemma count (sym : ∀ a b, adj a b = adj b a) (S : Finset (Fin n)) :
    (family adj S).card ^ 3 ≤ 3 ^ S.card := by
  classical
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    subst m
    rcases S.eq_empty_or_nonempty with rfl | hS
    · have hc : (family adj ∅).card ≤ 1 := by
        simpa using (Finset.card_le_card (Finset.filter_subset _ _) :
          (family adj ∅).card ≤ (∅ : Finset (Fin n)).powerset.card)
      simpa using Nat.pow_le_pow_left hc 3
    obtain ⟨v, hv, hmin⟩ := S.exists_min_image (fun u => (hood adj S u).card) hS
    let H := hood adj S v
    have hvH : v ∈ H := Finset.mem_filter.mpr ⟨hv, Or.inl rfl⟩
    let R := fun u => S \ hood adj S u
    let F := fun u => (family adj (R u)).image (insert u)
    have hcover : family adj S ⊆ H.biUnion F := by
      intro I hI
      obtain ⟨hsub, _, hdom⟩ := Finset.mem_filter.mp hI
      have hit : ∃ u ∈ H, u ∈ I := by
        by_cases hvi : v ∈ I
        · exact ⟨v, hvH, hvi⟩
        · obtain ⟨u, hui, he⟩ := hdom v hv hvi
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hsub hui, Or.inr he⟩, hui⟩
      obtain ⟨u, hu, hui⟩ := hit
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr
        ⟨I.erase u, remove_vertex adj sym hI hui, Finset.insert_erase hui⟩⟩
    obtain ⟨w, hw, hmax⟩ := H.exists_max_image (fun u => (family adj (R u)).card) ⟨v, hvH⟩
    have hc := (Finset.card_le_card hcover).trans
      (Finset.card_biUnion_le_card_mul H F _ (fun u hu => Finset.card_image_le.trans (hmax u hu)))
    have he : (R w).card + (hood adj S w).card = S.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hm : H.card ≤ (hood adj S w).card := hmin w (Finset.mem_filter.mp hw).1
    have hp := Finset.card_pos.mpr (show H.Nonempty from ⟨v, hvH⟩)
    have hr := ih (R w).card (by omega) (R w) rfl
    calc
      _ ≤ (H.card * (family adj (R w)).card)^3 := Nat.pow_le_pow_left hc _
      _ = H.card^3 * (family adj (R w)).card^3 := mul_pow _ _ _
      _ ≤ 3^H.card * 3^(R w).card := Nat.mul_le_mul (cube_bound _) hr
      _ = 3^(H.card + (R w).card) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end PEqualNP.Outside.L_lib_24493

theorem PEqualNP.Outside.L_lib_24493 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  ((S.powerset.filter (fun I => (∀ x ∈ I, ∀ y ∈ I, adj x y = false) ∧
      ∀ x ∈ S, x ∉ I → ∃ y ∈ I, adj x y = true)).card) ^ 3 ≤ 3 ^ S.card) := by
  intro n adj S sym _
  exact L_lib_24493.count adj sym S
