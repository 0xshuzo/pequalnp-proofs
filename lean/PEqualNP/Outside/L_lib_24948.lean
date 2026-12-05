import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24948 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n), a ≠ b →
  3 * (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card =
  3 * (Finset.univ.filter fun c : Fin n → Fin 3 => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a ≠ c b).card +
  (Finset.univ.filter fun c : Fin n → Fin 3 =>
      ∀ x y, (∃ u v : Fin n, (if u = b then a else u) = x ∧ (if v = b then a else v) = y ∧ adj u v = true) → c x ≠ c y).card := by
  classical
  intro n adj a b hab
  let proj (x : Fin n) := if x = b then a else x
  let put (c : Fin n → Fin 3) (z : Fin 3) (x : Fin n) := if x = b then z else c x
  have away (x : Fin n) : proj x ≠ b := by by_cases h : x = b <;> simp [proj,h,hab]
  let P (c : Fin n → Fin 3) := ∀ u v, adj u v = true → c u ≠ c v
  let M (c : Fin n → Fin 3) := ∀ x y, (∃ u v, proj u = x ∧ proj v = y ∧ adj u v = true) → c x ≠ c y
  let good := Finset.univ.filter P
  let same := good.filter fun c => c a = c b
  let diff := good.filter fun c => ¬ c a = c b
  let merged := Finset.univ.filter M
  have partition : same.card + diff.card = good.card := Finset.card_filter_add_card_filter_not (s := good) (fun c => c a = c b)
  have normalize (c : Fin n → Fin 3) (hc : c ∈ same) (x : Fin n) : c (proj x) = c x := by
    have eq := (Finset.mem_filter.mp hc).2
    by_cases h : x = b <;> simp [proj,h,eq]
  have count : merged.card = (same ×ˢ (Finset.univ : Finset (Fin 3))).card := by
    apply Finset.card_bij' (fun c _ => (fun x => c (proj x), c b))
      (fun p _ => put p.1 p.2)
    · intro c hc
      have hm := (Finset.mem_filter.mp hc).2
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩, Finset.mem_univ _⟩
      · intro u v edge
        exact hm _ _ ⟨u,v,rfl,rfl,edge⟩
      · simp [proj,hab]
    · rintro ⟨c,z⟩ hp
      have hc := (Finset.mem_product.mp hp).1
      have proper := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rintro x y ⟨u,v,rfl,rfl,edge⟩
      simpa only [put,if_neg (away _),normalize c hc] using (show c u ≠ c v from proper u v edge)
    · intro c hc
      funext x
      by_cases h : x = b <;> simp [put,proj,h]
    · rintro ⟨c,z⟩ hp
      have hc := (Finset.mem_product.mp hp).1
      apply Prod.ext
      · funext x
        simp [put,away,normalize c hc]
      · simp [put]
  have mult : merged.card = same.card * 3 := by simpa using count
  change 3 * good.card = 3 * _ + merged.card
  have dcard : (Finset.univ.filter (fun c : Fin n → Fin 3 => P c ∧ c a ≠ c b)).card = diff.card := by
    simp [diff,good,Finset.filter_filter]
  rw [dcard,mult,← partition]
  omega
