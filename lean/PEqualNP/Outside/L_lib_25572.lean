import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25572_aux

private theorem nodup4_ne (a b c d : ℕ) (hnd : [a, b, c, d].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem range4_eq_four (a b c d : ℕ) (hnd : [a, b, c, d].Nodup)
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) :
    Finset.range 4 = ({a, b, c, d} : Finset ℕ) := by
  rcases nodup4_ne a b c d hnd with ⟨hab, hac, had, hbc, hbd, hcd⟩
  ext x
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem sum_range4_perm (f : ℕ → ZMod 2) (a b c d : ℕ) (hnd : [a, b, c, d].Nodup)
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) :
    (Finset.range 4).sum f = f a + f b + f c + f d := by
  rcases nodup4_ne a b c d hnd with ⟨hab, hac, had, hbc, hbd, hcd⟩
  rw [range4_eq_four a b c d hnd ha hb hc hd]
  rw [Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton]
  ring

private theorem sum_range4_std (f : ℕ → ZMod 2) :
    (Finset.range 4).sum f = f 0 + f 1 + f 2 + f 3 := by
  simp [Finset.sum_range_succ]

private theorem count_range4_perm (P : ℕ → Prop) [DecidablePred P]
    (a b c d : ℕ) (hnd : [a, b, c, d].Nodup)
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) :
    ((Finset.range 4).filter P).card =
      (if P a then 1 else 0) + (if P b then 1 else 0) +
      (if P c then 1 else 0) + (if P d then 1 else 0) := by
  rcases nodup4_ne a b c d hnd with ⟨hab, hac, had, hbc, hbd, hcd⟩
  rw [Finset.card_filter, range4_eq_four a b c d hnd ha hb hc hd]
  rw [Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton]
  omega

private theorem count_range4_std (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range 4).filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
      (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := by
  rw [Finset.card_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]

private theorem card_prod_filter (V : Finset ℕ) (inc : ℕ → ℕ → ℕ) (j : ℕ) :
    ((V ×ˢ Finset.range 4).filter (fun q => inc q.1 q.2 = j)).card =
      ∑ u ∈ V, ((Finset.range 4).filter (fun s => inc u s = j)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [Finset.card_filter]

private theorem four_unique_two (V : Finset ℕ) (inc : ℕ → ℕ → ℕ)
    (hfour : ∀ j : ℕ, ((V ×ˢ Finset.range 4).filter (fun q => inc q.1 q.2 = j)).card = 0 ∨
                      ((V ×ˢ Finset.range 4).filter (fun q => inc q.1 q.2 = j)).card = 2)
    (u1 s1 u2 s2 : ℕ) (hu1 : u1 ∈ V) (hs1 : s1 < 4) (hu2 : u2 ∈ V) (hs2 : s2 < 4)
    (hne : (u1, s1) ≠ (u2, s2)) (heq : inc u1 s1 = inc u2 s2) :
    ∀ u ∈ V, ∀ s < 4, inc u s = inc u1 s1 → (u = u1 ∧ s = s1) ∨ (u = u2 ∧ s = s2) := by
  let F := (V ×ˢ Finset.range 4).filter (fun q => inc q.1 q.2 = inc u1 s1)
  have hsub : ({(u1, s1), (u2, s2)} : Finset (ℕ × ℕ)) ⊆ F := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu1, Finset.mem_range.mpr hs1⟩, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu2, Finset.mem_range.mpr hs2⟩, heq.symm⟩
  have hcard2 : ({(u1, s1), (u2, s2)} : Finset (ℕ × ℕ)).card = 2 := by
    rw [Finset.card_pair hne]
  have hle : 2 ≤ ((V ×ˢ Finset.range 4).filter (fun q => inc q.1 q.2 = inc u1 s1)).card :=
    hcard2 ▸ Finset.card_le_card hsub
  have hF2 : F.card = 2 := by
    dsimp only [F]
    rcases hfour (inc u1 s1) with h0 | h2
    · omega
    · exact h2
  have heqF : ({(u1, s1), (u2, s2)} : Finset (ℕ × ℕ)) = F :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  intro u hu s hs hinc
  have hmem : (u, s) ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_range.mpr hs⟩, hinc⟩
  rw [← heqF] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  exact hmem

private theorem four_other_end (V : Finset ℕ) (inc : ℕ → ℕ → ℕ)
    (hfour : ∀ j : ℕ, ((V ×ˢ Finset.range 4).filter (fun q => inc q.1 q.2 = j)).card = 0 ∨
                      ((V ×ˢ Finset.range 4).filter (fun q => inc q.1 q.2 = j)).card = 2)
    (u1 s1 : ℕ) (hu1 : u1 ∈ V) (hs1 : s1 < 4) :
    ∃ u2 s2 : ℕ, u2 ∈ V ∧ s2 < 4 ∧ (u2, s2) ≠ (u1, s1) ∧ inc u2 s2 = inc u1 s1 := by
  let F := (V ×ˢ Finset.range 4).filter (fun q => inc q.1 q.2 = inc u1 s1)
  have hmem1 : (u1, s1) ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu1, Finset.mem_range.mpr hs1⟩, rfl⟩
  have hpos : 0 < ((V ×ˢ Finset.range 4).filter (fun q => inc q.1 q.2 = inc u1 s1)).card :=
    Finset.card_pos.mpr ⟨(u1, s1), hmem1⟩
  have hF2 : F.card = 2 := by
    dsimp only [F]
    rcases hfour (inc u1 s1) with h0 | h2
    · omega
    · exact h2
  have hne_empty : (F.erase (u1, s1)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hmem1, hF2]
    decide
  rcases hne_empty with ⟨⟨u2, s2⟩, hmem2⟩
  rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem2
  exact ⟨u2, s2, hmem2.2.1.1, hmem2.2.1.2, hmem2.1, hmem2.2.2⟩

private theorem loopB_false_iff (inc : ℕ → ℕ → ℕ) (v : ℕ) :
    ((List.range 4).any (fun i => (List.range 4).any (fun i' => i != i' && inc v i == inc v i'))) = false ↔
      ∀ i < 4, ∀ i' < 4, inc v i = inc v i' → i = i' := by
  rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
  simp only [List.mem_range, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_exists, not_and]
  constructor
  · intro h i hi i' hi' heq
    by_contra hne
    exact h i hi i' hi' hne heq
  · intro h i hi i' hi' hne heq
    exact hne (h i hi i' hi' heq)

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem zmod2_eq_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a + b + b = b := by rw [h, zero_add]
    rw [add_assoc, zmod2_add_self, add_zero] at h1
    exact h1
  · rintro rfl
    exact zmod2_add_self a

private theorem zmod2_natCast_mod2 (n : ℕ) : (((n % 2 : ℕ) : ZMod 2)) = (n : ZMod 2) :=
  ZMod.natCast_mod n 2

private theorem getD4 (a b c d : ℕ) :
    [a, b, c, d].getD 0 0 = a ∧ [a, b, c, d].getD 1 0 = b ∧
    [a, b, c, d].getD 2 0 = c ∧ [a, b, c, d].getD 3 0 = d :=
  ⟨rfl, rfl, rfl, rfl⟩

end PEqualNP.Outside.L_lib_25572_aux

theorem PEqualNP.Outside.L_lib_25572 : ∀ (V : Finset ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ),
  let four : (ℕ → ℕ → ℕ) → Finset ℕ → Prop := fun inc V =>
    ∀ j : ℕ, ((V ×ˢ Finset.range 4).filter (fun q => inc q.1 q.2 = j)).card = 0 ∨
      ((V ×ˢ Finset.range 4).filter (fun q => inc q.1 q.2 = j)).card = 2
  let conn : (ℕ → ℕ → ℕ) → Finset ℕ → Prop := fun inc V =>
    ∀ S : Finset ℕ, S ⊆ V → S.Nonempty →
      (∀ u ∈ S, ∀ v ∈ V, (∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc u i = inc v i') → v ∈ S) → S = V
  let solv : (ℕ → ℕ → ℕ) → Finset ℕ → (ℕ → ℕ) → Prop := fun inc V c =>
    ∃ x : ℕ → ZMod 2, ∀ v ∈ V, (Finset.range 4).sum (fun i => x (inc v i)) = ((c v : ℕ) : ZMod 2)
  let loopB : (ℕ → ℕ → ℕ) → ℕ → Bool := fun inc v =>
    (List.range 4).any (fun i => (List.range 4).any (fun i' => i != i' && inc v i == inc v i'));
  four inc V → conn inc V → 2 ≤ V.card →
  (∀ v0 v1 i0 il ic ic2 j0 j1 js js' : ℕ,
    (∀ u ∈ V, loopB inc u = false) → v0 ∈ V → v1 ∈ V → v0 ≠ v1 →
    [i0, il, ic, ic2].Nodup → i0 < 4 → il < 4 → ic < 4 → ic2 < 4 →
    [j0, j1, js, js'].Nodup → j0 < 4 → j1 < 4 → js < 4 → js' < 4 →
    inc v0 i0 = inc v1 j0 →
    let inc' : ℕ → ℕ → ℕ := fun u s =>
      if u = v0 then [inc v0 i0, inc v0 il, inc v1 j1, inc v0 ic2].getD s 0
      else if u = v1 then [inc v0 i0, inc v0 ic, inc v1 js, inc v1 js'].getD s 0
      else inc u s
    let c' : ℕ → ℕ := fun u =>
      if u = v0 then (if loopB inc' v0 = true then 0 else (c v0 + c v1) % 2)
      else if u = v1 then (if loopB inc' v0 = true then (c v0 + c v1) % 2 else 0)
      else c u;
    four inc' V ∧ conn inc' V ∧ (solv inc V c ↔ solv inc' V c') ∧
      (inc v1 j1 = inc v0 il → loopB inc' v0 = true ∧ c' v0 = 0)) ∧
  (∀ v w p1 p2 pa pb s : ℕ, v ∈ V → w ∈ V → w ≠ v →
    [p1, p2, pa, pb].Nodup → p1 < 4 → p2 < 4 → pa < 4 → pb < 4 →
    inc v p1 = inc v p2 → inc v pa ≠ inc v pb → inc v pa ≠ inc v p1 → inc v pb ≠ inc v p1 →
    c v % 2 = 0 → s < 4 → inc w s = inc v pb →
    let inc' : ℕ → ℕ → ℕ := fun u q => if u = w ∧ q = s then inc v pa else inc u q;
    four inc' (V.erase v) ∧ conn inc' (V.erase v) ∧ (solv inc V c ↔ solv inc' (V.erase v) c)) := by
  intro V inc c
  dsimp only
  intro hfour hconn hcard2
  constructor
  · intro v0 v1 i0 il ic ic2 j0 j1 js js' hnol hv0 hv1 hv01 hnd0 hi0 hil hic hic2 hnd1 hj0 hj1 hjs hjs' hshared
    let inc' : ℕ → ℕ → ℕ := fun u s =>
      if u = v0 then [inc v0 i0, inc v0 il, inc v1 j1, inc v0 ic2].getD s 0
      else if u = v1 then [inc v0 i0, inc v0 ic, inc v1 js, inc v1 js'].getD s 0
      else inc u s
    let c' : ℕ → ℕ := fun u =>
      if u = v0 then (if (List.range 4).any (fun i => (List.range 4).any (fun i' => i != i' && inc' v0 i == inc' v0 i')) = true then 0 else (c v0 + c v1) % 2)
      else if u = v1 then (if (List.range 4).any (fun i => (List.range 4).any (fun i' => i != i' && inc' v0 i == inc' v0 i')) = true then (c v0 + c v1) % 2 else 0)
      else c u
    have hfour' : ∀ j : ℕ, ((V ×ˢ Finset.range 4).filter (fun q => inc' q.1 q.2 = j)).card = 0 ∨
        ((V ×ˢ Finset.range 4).filter (fun q => inc' q.1 q.2 = j)).card = 2 := by
      intro j
      have heq_card : ((V ×ˢ Finset.range 4).filter (fun q => inc' q.1 q.2 = j)).card =
          ((V ×ˢ Finset.range 4).filter (fun q => inc q.1 q.2 = j)).card := by
        rw [PEqualNP.Outside.L_lib_25572_aux.card_prod_filter,
            PEqualNP.Outside.L_lib_25572_aux.card_prod_filter]
        have hv1_in : v1 ∈ V.erase v0 := Finset.mem_erase.mpr ⟨hv01.symm, hv1⟩
        rw [← Finset.add_sum_erase _ _ hv0, ← Finset.add_sum_erase _ _ hv1_in,
            ← Finset.add_sum_erase _ _ hv0, ← Finset.add_sum_erase _ _ hv1_in]
        have hrest : ∑ u ∈ (V.erase v0).erase v1, ((Finset.range 4).filter (fun s => inc' u s = j)).card =
            ∑ u ∈ (V.erase v0).erase v1, ((Finset.range 4).filter (fun s => inc u s = j)).card := by
          refine Finset.sum_congr rfl ?_
          intro u hu
          have hu1 : u ≠ v1 := (Finset.mem_erase.mp hu).1
          have hu0 : u ≠ v0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
          congr 1; ext s
          simp only [Finset.mem_filter, inc', if_neg hu0, if_neg hu1]
        rw [hrest]
        have h0_old := PEqualNP.Outside.L_lib_25572_aux.count_range4_perm (fun s => inc v0 s = j) i0 il ic ic2 hnd0 hi0 hil hic hic2
        have h1_old := PEqualNP.Outside.L_lib_25572_aux.count_range4_perm (fun s => inc v1 s = j) j0 j1 js js' hnd1 hj0 hj1 hjs hjs'
        have h0_new := PEqualNP.Outside.L_lib_25572_aux.count_range4_std (fun s => inc' v0 s = j)
        have h1_new := PEqualNP.Outside.L_lib_25572_aux.count_range4_std (fun s => inc' v1 s = j)
        have hg0 := PEqualNP.Outside.L_lib_25572_aux.getD4 (inc v0 i0) (inc v0 il) (inc v1 j1) (inc v0 ic2)
        have hg1 := PEqualNP.Outside.L_lib_25572_aux.getD4 (inc v0 i0) (inc v0 ic) (inc v1 js) (inc v1 js')
        rw [h0_new, h1_new, h0_old, h1_old]
        simp only [inc', if_pos rfl, if_neg hv01.symm, ite_true, hg0.1, hg0.2.1, hg0.2.2.1, hg0.2.2.2,
          hg1.1, hg1.2.1, hg1.2.2.1, hg1.2.2.2]
        rw [hshared]
        omega
      rw [heq_card]
      exact hfour j
    have hconn' : ∀ S : Finset ℕ, S ⊆ V → S.Nonempty →
        (∀ u ∈ S, ∀ v ∈ V, (∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc' u i = inc' v i') → v ∈ S) → S = V := by
      intro S hSV hSne hScl
      have hv01_iff : v0 ∈ S ↔ v1 ∈ S := by
        constructor
        · intro h0
          exact hScl v0 h0 v1 hv1 ⟨0, by decide, 0, by decide, by simp [inc', hv01.symm]⟩
        · intro h1
          exact hScl v1 h1 v0 hv0 ⟨0, by decide, 0, by decide, by simp [inc', hv01.symm]⟩
      have hinc_to_new : ∀ u ∈ V, ∀ i < 4,
          (u ≠ v0 ∧ u ≠ v1 ∧ inc' u i = inc u i) ∨
          ((u = v0 ∨ u = v1) ∧ ((∃ s < 4, inc' v0 s = inc u i) ∨ (∃ s < 4, inc' v1 s = inc u i))) := by
        intro u hu i hi
        by_cases hu0 : u = v0
        · right; refine ⟨Or.inl hu0, ?_⟩
          subst hu0
          have hmem : i ∈ Finset.range 4 := Finset.mem_range.mpr hi
          rw [PEqualNP.Outside.L_lib_25572_aux.range4_eq_four i0 il ic ic2 hnd0 hi0 hil hic hic2] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · left; exact ⟨0, by decide, by simp [inc']⟩
          · left; exact ⟨1, by decide, by simp [inc']⟩
          · right; exact ⟨1, by decide, by simp [inc', hv01.symm]⟩
          · left; exact ⟨3, by decide, by simp [inc']⟩
        · by_cases hu1 : u = v1
          · right; refine ⟨Or.inr hu1, ?_⟩
            subst hu1
            have hmem : i ∈ Finset.range 4 := Finset.mem_range.mpr hi
            rw [PEqualNP.Outside.L_lib_25572_aux.range4_eq_four j0 j1 js js' hnd1 hj0 hj1 hjs hjs'] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl
            · right; exact ⟨0, by decide, by simp [inc', hv01.symm, hshared]⟩
            · left; exact ⟨2, by decide, by simp [inc']⟩
            · right; exact ⟨2, by decide, by simp [inc', hv01.symm]⟩
            · right; exact ⟨3, by decide, by simp [inc', hv01.symm]⟩
          · left; exact ⟨hu0, hu1, by simp [inc', hu0, hu1]⟩
      apply hconn S hSV hSne
      intro u hu v hv ⟨i, hi, i', hi', heq⟩
      have huV : u ∈ V := hSV hu
      rcases hinc_to_new u huV i hi with ⟨_, _, hu_eq⟩ | ⟨hu01, ⟨s, hs, hs0⟩ | ⟨s, hs, hs1⟩⟩
      · rcases hinc_to_new v hv i' hi' with ⟨_, _, hv_eq⟩ | ⟨hv01', ⟨s', hs', hs'0⟩ | ⟨s', hs', hs'1⟩⟩
        · exact hScl u hu v hv ⟨i, hi, i', hi', by rw [hu_eq, hv_eq, heq]⟩
        · have hv0S : v0 ∈ S := hScl u hu v0 hv0 ⟨i, hi, s', hs', by rw [hu_eq, hs'0, heq]⟩
          rcases hv01' with rfl | rfl
          · exact hv0S
          · exact hv01_iff.mp hv0S
        · have hv1S : v1 ∈ S := hScl u hu v1 hv1 ⟨i, hi, s', hs', by rw [hu_eq, hs'1, heq]⟩
          rcases hv01' with rfl | rfl
          · exact hv01_iff.mpr hv1S
          · exact hv1S
      · have hv0S : v0 ∈ S := by rcases hu01 with rfl | rfl; exact hu; exact hv01_iff.mpr hu
        rcases hinc_to_new v hv i' hi' with ⟨_, _, hv_eq⟩ | ⟨hv01', _⟩
        · exact hScl v0 hv0S v hv ⟨s, hs, i', hi', by rw [hs0, hv_eq, heq]⟩
        · rcases hv01' with rfl | rfl; exact hv0S; exact hv01_iff.mp hv0S
      · have hv1S : v1 ∈ S := by rcases hu01 with rfl | rfl; exact hv01_iff.mp hu; exact hu
        rcases hinc_to_new v hv i' hi' with ⟨_, _, hv_eq⟩ | ⟨hv01', _⟩
        · exact hScl v1 hv1S v hv ⟨s, hs, i', hi', by rw [hs1, hv_eq, heq]⟩
        · rcases hv01' with rfl | rfl; exact hv01_iff.mpr hv1S; exact hv1S
    have hsolv_iff :
        (∃ x : ℕ → ZMod 2, ∀ v ∈ V, (Finset.range 4).sum (fun i => x (inc v i)) = ((c v : ℕ) : ZMod 2)) ↔
        (∃ x : ℕ → ZMod 2, ∀ v ∈ V, (Finset.range 4).sum (fun i => x (inc' v i)) = ((c' v : ℕ) : ZMod 2)) := by
      have he0_uniq := PEqualNP.Outside.L_lib_25572_aux.four_unique_two V inc hfour v0 i0 v1 j0 hv0 hi0 hv1 hj0
        (fun h => hv01 (Prod.mk.inj h).1) hshared
      have he0_ne_u : ∀ u ∈ V, u ≠ v0 → u ≠ v1 → ∀ s < 4, inc u s ≠ inc v0 i0 := by
        intro u hu hu0 hu1 s hs heq
        rcases he0_uniq u hu s hs heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hu0 rfl
        · exact hu1 rfl
      have hnol0 := (PEqualNP.Outside.L_lib_25572_aux.loopB_false_iff inc v0).mp (hnol v0 hv0)
      have hnol1 := (PEqualNP.Outside.L_lib_25572_aux.loopB_false_iff inc v1).mp (hnol v1 hv1)
      rcases PEqualNP.Outside.L_lib_25572_aux.nodup4_ne i0 il ic ic2 hnd0 with ⟨hi0l, hi0c, hi0c2, _, _, _⟩
      rcases PEqualNP.Outside.L_lib_25572_aux.nodup4_ne j0 j1 js js' hnd1 with ⟨hj01, hj0s, hj0s', _, _, _⟩
      have he0_il : inc v0 il ≠ inc v0 i0 := fun h => hi0l (hnol0 il hil i0 hi0 h).symm
      have he0_ic : inc v0 ic ≠ inc v0 i0 := fun h => hi0c (hnol0 ic hic i0 hi0 h).symm
      have he0_ic2 : inc v0 ic2 ≠ inc v0 i0 := fun h => hi0c2 (hnol0 ic2 hic2 i0 hi0 h).symm
      have he0_j1 : inc v1 j1 ≠ inc v0 i0 := fun h => hj01 (hnol1 j1 hj1 j0 hj0 (h.trans hshared)).symm
      have he0_js : inc v1 js ≠ inc v0 i0 := fun h => hj0s (hnol1 js hjs j0 hj0 (h.trans hshared)).symm
      have he0_js' : inc v1 js' ≠ inc v0 i0 := fun h => hj0s' (hnol1 js' hjs' j0 hj0 (h.trans hshared)).symm
      constructor
      · rintro ⟨x, hx⟩
        have hsum0 : x (inc v0 i0) + x (inc v0 il) + x (inc v0 ic) + x (inc v0 ic2) = (c v0 : ZMod 2) := by
          rw [← PEqualNP.Outside.L_lib_25572_aux.sum_range4_perm (fun i => x (inc v0 i)) i0 il ic ic2 hnd0 hi0 hil hic hic2]
          exact hx v0 hv0
        have hsum1 : x (inc v0 i0) + x (inc v1 j1) + x (inc v1 js) + x (inc v1 js') = (c v1 : ZMod 2) := by
          rw [hshared, ← PEqualNP.Outside.L_lib_25572_aux.sum_range4_perm (fun i => x (inc v1 i)) j0 j1 js js' hnd1 hj0 hj1 hjs hjs']
          exact hx v1 hv1
        have hg0 := PEqualNP.Outside.L_lib_25572_aux.getD4 (inc v0 i0) (inc v0 il) (inc v1 j1) (inc v0 ic2)
        have hg1 := PEqualNP.Outside.L_lib_25572_aux.getD4 (inc v0 i0) (inc v0 ic) (inc v1 js) (inc v1 js')
        by_cases hlp : (List.range 4).any (fun i => (List.range 4).any (fun i' => i != i' && inc' v0 i == inc' v0 i')) = true
        · have hc'0 : c' v0 = 0 := by dsimp only [c']; rw [if_pos rfl, if_pos hlp]
          have hc'1 : c' v1 = (c v0 + c v1) % 2 := by dsimp only [c']; rw [if_neg hv01.symm, if_pos rfl, if_pos hlp]
          let x' : ℕ → ZMod 2 := fun e => if e = inc v0 i0 then x (inc v0 il) + x (inc v1 j1) + x (inc v0 ic2) else x e
          refine ⟨x', ?_⟩
          intro u hu
          by_cases hu0 : u = v0
          · rw [hu0, hc'0, PEqualNP.Outside.L_lib_25572_aux.sum_range4_std]
            simp only [inc', ite_true, hg0.1, hg0.2.1, hg0.2.2.1, hg0.2.2.2, x', if_neg he0_il, if_neg he0_j1, if_neg he0_ic2, Nat.cast_zero]
            have h1 := PEqualNP.Outside.L_lib_25572_aux.zmod2_add_self (x (inc v0 il) + x (inc v1 j1) + x (inc v0 ic2))
            linear_combination h1
          · by_cases hu1 : u = v1
            · rw [hu1, hc'1, PEqualNP.Outside.L_lib_25572_aux.sum_range4_std]
              simp only [inc', if_neg hv01.symm, ite_true, hg1.1, hg1.2.1, hg1.2.2.1, hg1.2.2.2, x',
                if_neg he0_ic, if_neg he0_js, if_neg he0_js',
                PEqualNP.Outside.L_lib_25572_aux.zmod2_natCast_mod2, Nat.cast_add]
              have h1 := PEqualNP.Outside.L_lib_25572_aux.zmod2_add_self (x (inc v0 i0))
              linear_combination hsum0 + hsum1 - h1
            · have hcongr : (Finset.range 4).sum (fun i => x' (inc' u i)) = (Finset.range 4).sum (fun i => x (inc u i)) := by
                refine Finset.sum_congr rfl ?_
                intro s hs
                have hs4 : s < 4 := Finset.mem_range.mp hs
                simp only [inc', if_neg hu0, if_neg hu1, x', if_neg (he0_ne_u u hu hu0 hu1 s hs4)]
              rw [hcongr, hx u hu]
              simp only [c', if_neg hu0, if_neg hu1]
        · have hc'0 : c' v0 = (c v0 + c v1) % 2 := by dsimp only [c']; rw [if_pos rfl, if_neg hlp]
          have hc'1 : c' v1 = 0 := by dsimp only [c']; rw [if_neg hv01.symm, if_pos rfl, if_neg hlp]
          let x' : ℕ → ZMod 2 := fun e => if e = inc v0 i0 then x (inc v0 ic) + x (inc v1 js) + x (inc v1 js') else x e
          refine ⟨x', ?_⟩
          intro u hu
          by_cases hu0 : u = v0
          · rw [hu0, hc'0, PEqualNP.Outside.L_lib_25572_aux.sum_range4_std]
            simp only [inc', ite_true, hg0.1, hg0.2.1, hg0.2.2.1, hg0.2.2.2, x',
              if_neg he0_il, if_neg he0_j1, if_neg he0_ic2,
              PEqualNP.Outside.L_lib_25572_aux.zmod2_natCast_mod2, Nat.cast_add]
            have h1 := PEqualNP.Outside.L_lib_25572_aux.zmod2_add_self (x (inc v0 i0))
            linear_combination hsum0 + hsum1 - h1
          · by_cases hu1 : u = v1
            · rw [hu1, hc'1, PEqualNP.Outside.L_lib_25572_aux.sum_range4_std]
              simp only [inc', if_neg hv01.symm, ite_true, hg1.1, hg1.2.1, hg1.2.2.1, hg1.2.2.2, x',
                if_neg he0_ic, if_neg he0_js, if_neg he0_js', Nat.cast_zero]
              have h1 := PEqualNP.Outside.L_lib_25572_aux.zmod2_add_self (x (inc v0 ic) + x (inc v1 js) + x (inc v1 js'))
              linear_combination h1
            · have hcongr : (Finset.range 4).sum (fun i => x' (inc' u i)) = (Finset.range 4).sum (fun i => x (inc u i)) := by
                refine Finset.sum_congr rfl ?_
                intro s hs
                have hs4 : s < 4 := Finset.mem_range.mp hs
                simp only [inc', if_neg hu0, if_neg hu1, x', if_neg (he0_ne_u u hu hu0 hu1 s hs4)]
              rw [hcongr, hx u hu]
              simp only [c', if_neg hu0, if_neg hu1]
      · rintro ⟨x', hx'⟩
        have hg0 := PEqualNP.Outside.L_lib_25572_aux.getD4 (inc v0 i0) (inc v0 il) (inc v1 j1) (inc v0 ic2)
        have hg1 := PEqualNP.Outside.L_lib_25572_aux.getD4 (inc v0 i0) (inc v0 ic) (inc v1 js) (inc v1 js')
        have hsum0' : x' (inc v0 i0) + x' (inc v0 il) + x' (inc v1 j1) + x' (inc v0 ic2) = (c' v0 : ZMod 2) := by
          have h := hx' v0 hv0
          rw [PEqualNP.Outside.L_lib_25572_aux.sum_range4_std] at h
          simpa only [inc', ite_true, hg0.1, hg0.2.1, hg0.2.2.1, hg0.2.2.2] using h
        have hsum1' : x' (inc v0 i0) + x' (inc v0 ic) + x' (inc v1 js) + x' (inc v1 js') = (c' v1 : ZMod 2) := by
          have h := hx' v1 hv1
          rw [PEqualNP.Outside.L_lib_25572_aux.sum_range4_std] at h
          simpa only [inc', if_neg hv01.symm, ite_true, hg1.1, hg1.2.1, hg1.2.2.1, hg1.2.2.2] using h
        have hc_sum : (c' v0 : ZMod 2) + (c' v1 : ZMod 2) = (c v0 : ZMod 2) + (c v1 : ZMod 2) := by
          dsimp only [c']
          rw [if_pos rfl, if_neg hv01.symm, if_pos rfl]
          split_ifs <;> simp [PEqualNP.Outside.L_lib_25572_aux.zmod2_natCast_mod2]
        let x : ℕ → ZMod 2 := fun e => if e = inc v0 i0 then x' (inc v0 il) + x' (inc v0 ic) + x' (inc v0 ic2) + (c v0 : ZMod 2) else x' e
        refine ⟨x, ?_⟩
        intro u hu
        by_cases hu0 : u = v0
        · rw [hu0, PEqualNP.Outside.L_lib_25572_aux.sum_range4_perm (fun i => x (inc v0 i)) i0 il ic ic2 hnd0 hi0 hil hic hic2]
          simp only [x, ite_true, if_neg he0_il, if_neg he0_ic, if_neg he0_ic2]
          have h1 := PEqualNP.Outside.L_lib_25572_aux.zmod2_add_self (x' (inc v0 il) + x' (inc v0 ic) + x' (inc v0 ic2))
          linear_combination h1
        · by_cases hu1 : u = v1
          · rw [hu1, PEqualNP.Outside.L_lib_25572_aux.sum_range4_perm (fun i => x (inc v1 i)) j0 j1 js js' hnd1 hj0 hj1 hjs hjs']
            rw [← hshared]
            simp only [x, ite_true, if_neg he0_j1, if_neg he0_js, if_neg he0_js']
            have h1 := PEqualNP.Outside.L_lib_25572_aux.zmod2_add_self (x' (inc v0 i0))
            have h2 := PEqualNP.Outside.L_lib_25572_aux.zmod2_add_self (c v0 : ZMod 2)
            linear_combination hsum0' + hsum1' + hc_sum - h1 + h2
          · have hcongr : (Finset.range 4).sum (fun i => x (inc u i)) = (Finset.range 4).sum (fun i => x' (inc' u i)) := by
              refine Finset.sum_congr rfl ?_
              intro s hs
              have hs4 : s < 4 := Finset.mem_range.mp hs
              simp only [inc', if_neg hu0, if_neg hu1, x, if_neg (he0_ne_u u hu hu0 hu1 s hs4)]
            rw [hcongr, hx' u hu]
            simp only [c', if_neg hu0, if_neg hu1]
    refine ⟨hfour', hconn', hsolv_iff, ?_⟩
    intro hj1il
    have hlp : (List.range 4).any (fun i => (List.range 4).any (fun i' => i != i' && inc' v0 i == inc' v0 i')) = true := by
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      refine ⟨1, by decide, 2, by decide, by decide, ?_⟩
      simp only [inc', if_pos rfl, List.getD_cons_zero, List.getD_cons_succ]
      exact hj1il.symm
    refine ⟨hlp, ?_⟩
    change c' v0 = 0
    dsimp only [c']
    rw [if_pos rfl, if_pos hlp]
  · intro v w p1 p2 pa pb s hv hw hwv hnd hp1 hp2 hpa hpb hloop hab halp hblp hcv hs hws
    let inc' : ℕ → ℕ → ℕ := fun u q => if u = w ∧ q = s then inc v pa else inc u q
    rcases PEqualNP.Outside.L_lib_25572_aux.nodup4_ne p1 p2 pa pb hnd with ⟨hp12, hp1a, hp1b, hp2a, hp2b, hpab⟩
    have hloop_uniq := PEqualNP.Outside.L_lib_25572_aux.four_unique_two V inc hfour v p1 v p2 hv hp1 hv hp2
      (fun h => hp12 (Prod.mk.inj h).2) hloop
    have heb_uniq := PEqualNP.Outside.L_lib_25572_aux.four_unique_two V inc hfour v pb w s hv hpb hw hs
      (fun h => hwv (Prod.mk.inj h).1.symm) hws.symm
    have hoa := PEqualNP.Outside.L_lib_25572_aux.four_other_end V inc hfour v pa hv hpa
    rcases hoa with ⟨w', s', hw'V, hs'4, hw'ne, hw'ea⟩
    have hw'ne_v : w' ≠ v := by
      intro hveq
      subst hveq
      have hmem : s' ∈ Finset.range 4 := Finset.mem_range.mpr hs'4
      rw [PEqualNP.Outside.L_lib_25572_aux.range4_eq_four p1 p2 pa pb hnd hp1 hp2 hpa hpb] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact halp hw'ea.symm
      · exact halp (hw'ea.symm.trans hloop.symm)
      · exact hw'ne rfl
      · exact hab hw'ea.symm
    have hea_uniq := PEqualNP.Outside.L_lib_25572_aux.four_unique_two V inc hfour v pa w' s' hv hpa hw'V hs'4
      (fun h => hw'ne_v (Prod.mk.inj h).1.symm) hw'ea.symm
    have hw's'_ne_ws : ¬(w' = w ∧ s' = s) := by
      rintro ⟨rfl, rfl⟩
      exact hab (hw'ea.symm.trans hws)
    have hfour' : ∀ j : ℕ, (((V.erase v) ×ˢ Finset.range 4).filter (fun q => inc' q.1 q.2 = j)).card = 0 ∨
        (((V.erase v) ×ˢ Finset.range 4).filter (fun q => inc' q.1 q.2 = j)).card = 2 := by
      intro j
      rw [PEqualNP.Outside.L_lib_25572_aux.card_prod_filter]
      have hw_in : w ∈ V.erase v := Finset.mem_erase.mpr ⟨hwv, hw⟩
      have hold_split : ((V ×ˢ Finset.range 4).filter (fun q => inc q.1 q.2 = j)).card =
          ((Finset.range 4).filter (fun q => inc v q = j)).card +
          ((Finset.range 4).filter (fun q => inc w q = j)).card +
          ∑ u ∈ (V.erase v).erase w, ((Finset.range 4).filter (fun q => inc u q = j)).card := by
        rw [PEqualNP.Outside.L_lib_25572_aux.card_prod_filter,
            ← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ _ hw_in]
        omega
      have hnew_split : ∑ u ∈ V.erase v, ((Finset.range 4).filter (fun q => inc' u q = j)).card =
          ((Finset.range 4).filter (fun q => inc' w q = j)).card +
          ∑ u ∈ (V.erase v).erase w, ((Finset.range 4).filter (fun q => inc u q = j)).card := by
        rw [← Finset.add_sum_erase _ _ hw_in]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro u hu
        have huw : u ≠ w := (Finset.mem_erase.mp hu).1
        congr 1; ext q
        simp only [Finset.mem_filter, inc', huw, false_and, ite_false]
      have hw_rel : ((Finset.range 4).filter (fun q => inc' w q = j)).card + (if inc v pb = j then 1 else 0) =
          ((Finset.range 4).filter (fun q => inc w q = j)).card + (if inc v pa = j then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter]
        have hs_mem : s ∈ Finset.range 4 := Finset.mem_range.mpr hs
        rw [← Finset.add_sum_erase _ _ hs_mem, ← Finset.add_sum_erase _ _ hs_mem]
        have hother : ∑ q ∈ (Finset.range 4).erase s, (if inc' w q = j then 1 else 0) =
            ∑ q ∈ (Finset.range 4).erase s, (if inc w q = j then 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro q hq
          have hqs : q ≠ s := (Finset.mem_erase.mp hq).1
          simp only [inc', hqs, and_false, ite_false]
        rw [hother]
        have hws_new : inc' w s = inc v pa := by simp [inc']
        rw [hws_new, hws]
        omega
      have hv_cnt := PEqualNP.Outside.L_lib_25572_aux.count_range4_perm (fun q => inc v q = j) p1 p2 pa pb hnd hp1 hp2 hpa hpb
      rw [hloop] at hv_cnt
      have hfj := hfour j
      rw [hold_split] at hfj
      rw [hnew_split]
      by_cases hj1 : inc v p2 = j
      · have hja : inc v pa ≠ j := fun h => halp (h.trans (hj1.symm.trans hloop.symm))
        have hjb : inc v pb ≠ j := fun h => hblp (h.trans (hj1.symm.trans hloop.symm))
        simp only [if_pos hj1, if_neg hja, if_neg hjb] at hv_cnt hw_rel
        omega
      · by_cases hja : inc v pa = j
        · have hjb : inc v pb ≠ j := fun h => hab (hja.trans h.symm)
          simp only [if_neg hj1, if_pos hja, if_neg hjb] at hv_cnt hw_rel
          omega
        · by_cases hjb : inc v pb = j
          · simp only [if_neg hj1, if_neg hja, if_pos hjb] at hv_cnt hw_rel
            have hws_pos : 1 ≤ ((Finset.range 4).filter (fun q => inc w q = j)).card := by
              rw [Finset.one_le_card]
              exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hws.trans hjb⟩⟩
            omega
          · simp only [if_neg hj1, if_neg hja, if_neg hjb] at hv_cnt hw_rel
            omega
    have hconn' : ∀ S : Finset ℕ, S ⊆ V.erase v → S.Nonempty →
        (∀ u ∈ S, ∀ u' ∈ V.erase v, (∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc' u i = inc' u' i') → u' ∈ S) → S = V.erase v := by
      intro S hSV hSne hScl
      have hw_in : w ∈ V.erase v := Finset.mem_erase.mpr ⟨hwv, hw⟩
      have hw'_in : w' ∈ V.erase v := Finset.mem_erase.mpr ⟨hw'ne_v, hw'V⟩
      have hww'_iff : w ∈ S ↔ w' ∈ S := by
        have hinc_w : inc' w s = inc v pa := by simp [inc']
        have hinc_w' : inc' w' s' = inc v pa := by simp [inc', hw's'_ne_ws, hw'ea]
        constructor
        · intro hwS
          exact hScl w hwS w' hw'_in ⟨s, hs, s', hs'4, by rw [hinc_w, hinc_w']⟩
        · intro hw'S
          exact hScl w' hw'S w hw_in ⟨s', hs'4, s, hs, by rw [hinc_w', hinc_w]⟩
      let SV : Finset ℕ := if w ∈ S then insert v S else S
      have hSV_sub : SV ⊆ V := by
        dsimp only [SV]
        split_ifs
        · exact Finset.insert_subset hv (hSV.trans (Finset.erase_subset v V))
        · exact hSV.trans (Finset.erase_subset v V)
      have hSV_ne : SV.Nonempty := by
        dsimp only [SV]
        split_ifs
        · exact ⟨v, Finset.mem_insert_self v S⟩
        · exact hSne
      have hv_notin_S : v ∉ S := fun hvS => (Finset.mem_erase.mp (hSV hvS)).1 rfl
      have hSV_cl : ∀ u ∈ SV, ∀ u' ∈ V, (∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc u i = inc u' i') → u' ∈ SV := by
        intro u hu u' hu' ⟨i, hi, i', hi', heq⟩
        by_cases huu' : u' = u
        · rw [huu']; exact hu
        by_cases huv : u = v
        · have hwS : w ∈ S := by
            rw [huv] at hu
            dsimp only [SV] at hu
            split_ifs at hu with hwS
            · exact hwS
            · exact absurd hu hv_notin_S
          have hSV_eq : SV = insert v S := by simp [SV, hwS]
          rw [hSV_eq]
          by_cases hu'v : u' = v
          · rw [hu'v]; exact Finset.mem_insert_self v S
          · apply Finset.mem_insert_of_mem
            rw [huv] at heq
            have hmem : i ∈ Finset.range 4 := Finset.mem_range.mpr hi
            rw [PEqualNP.Outside.L_lib_25572_aux.range4_eq_four p1 p2 pa pb hnd hp1 hp2 hpa hpb] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl
            · rcases hloop_uniq u' hu' i' hi' heq.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact absurd rfl hu'v
            · rcases hloop_uniq u' hu' i' hi' (heq.symm.trans hloop.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact absurd rfl hu'v
            · rcases hea_uniq u' hu' i' hi' heq.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hu'v
              · exact hww'_iff.mp hwS
            · rcases heb_uniq u' hu' i' hi' heq.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hu'v
              · exact hwS
        · have huS : u ∈ S := by
            dsimp only [SV] at hu
            split_ifs at hu with hwS
            · exact (Finset.mem_insert.mp hu).resolve_left huv
            · exact hu
          by_cases hu'v : u' = v
          · rw [hu'v] at heq ⊢
            have hmem : i' ∈ Finset.range 4 := Finset.mem_range.mpr hi'
            rw [PEqualNP.Outside.L_lib_25572_aux.range4_eq_four p1 p2 pa pb hnd hp1 hp2 hpa hpb] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            have hwS : w ∈ S := by
              rcases hmem with rfl | rfl | rfl | rfl
              · rcases hloop_uniq u (hSV_sub hu) i hi heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact absurd rfl huv
              · rcases hloop_uniq u (hSV_sub hu) i hi (heq.trans hloop.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact absurd rfl huv
              · rcases hea_uniq u (hSV_sub hu) i hi heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact absurd rfl huv
                · exact hww'_iff.mpr huS
              · rcases heb_uniq u (hSV_sub hu) i hi heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact absurd rfl huv
                · exact huS
            simp [SV, hwS]
          · have hnot_ws_u : ¬(u = w ∧ i = s) := by
              rintro ⟨huw, his⟩
              rw [huw, his] at heq
              rcases heb_uniq u' hu' i' hi' (heq.symm.trans hws) with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hu'v h1
              · exact huu' (h1.trans huw.symm)
            have hnot_ws_u' : ¬(u' = w ∧ i' = s) := by
              rintro ⟨hu'w, hi's⟩
              rw [hu'w, hi's] at heq
              rcases heb_uniq u (hSV_sub hu) i hi (heq.trans hws) with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact huv h1
              · exact huu' (hu'w.trans h1.symm)
            have hu'S : u' ∈ S := hScl u huS u' (Finset.mem_erase.mpr ⟨hu'v, hu'⟩)
              ⟨i, hi, i', hi', by simp [inc', hnot_ws_u, hnot_ws_u', heq]⟩
            dsimp only [SV]
            split_ifs
            · exact Finset.mem_insert_of_mem hu'S
            · exact hu'S
      have hSV_all : SV = V := hconn SV hSV_sub hSV_ne hSV_cl
      have hv_in_SV : v ∈ SV := hSV_all.symm ▸ hv
      have hwS : w ∈ S := by
        dsimp only [SV] at hv_in_SV
        split_ifs at hv_in_SV with hwS
        · exact hwS
        · exact absurd hv_in_SV hv_notin_S
      have hins : insert v S = V := by simpa [SV, hwS] using hSV_all
      ext u
      rw [← hins, Finset.mem_erase, Finset.mem_insert]
      constructor
      · intro huS
        exact ⟨fun huv => hv_notin_S (huv ▸ huS), Or.inr huS⟩
      · rintro ⟨huv, rfl | huS⟩
        · exact absurd rfl huv
        · exact huS
    have hsolv' :
        (∃ x : ℕ → ZMod 2, ∀ u ∈ V, (Finset.range 4).sum (fun i => x (inc u i)) = ((c u : ℕ) : ZMod 2)) ↔
        (∃ x : ℕ → ZMod 2, ∀ u ∈ V.erase v, (Finset.range 4).sum (fun i => x (inc' u i)) = ((c u : ℕ) : ZMod 2)) := by
      have hcv0 : ((c v : ℕ) : ZMod 2) = 0 := by
        rw [← PEqualNP.Outside.L_lib_25572_aux.zmod2_natCast_mod2, hcv, Nat.cast_zero]
      constructor
      · rintro ⟨x, hx⟩
        have hxv := hx v hv
        rw [PEqualNP.Outside.L_lib_25572_aux.sum_range4_perm (fun i => x (inc v i)) p1 p2 pa pb hnd hp1 hp2 hpa hpb,
            hloop, hcv0] at hxv
        have hlp0 := PEqualNP.Outside.L_lib_25572_aux.zmod2_add_self (x (inc v p2))
        have hsum_ab : x (inc v pa) + x (inc v pb) = 0 := by linear_combination hxv - hlp0
        have heq_ab : x (inc v pa) = x (inc v pb) :=
          (PEqualNP.Outside.L_lib_25572_aux.zmod2_eq_iff _ _).mp hsum_ab
        refine ⟨x, ?_⟩
        intro u hu
        have huV : u ∈ V := (Finset.mem_erase.mp hu).2
        rw [← hx u huV]
        refine Finset.sum_congr rfl ?_
        intro q _
        dsimp only [inc']
        split_ifs with hqs
        · rcases hqs with ⟨rfl, rfl⟩
          rw [hws, heq_ab]
        · rfl
      · rintro ⟨x', hx'⟩
        let x : ℕ → ZMod 2 := fun e => if e = inc v pb then x' (inc v pa) else x' e
        refine ⟨x, ?_⟩
        intro u hu
        by_cases huv : u = v
        · rw [huv, PEqualNP.Outside.L_lib_25572_aux.sum_range4_perm (fun i => x (inc v i)) p1 p2 pa pb hnd hp1 hp2 hpa hpb,
              hloop, hcv0]
          have h1 : inc v p2 ≠ inc v pb := fun h => hblp (h.symm.trans hloop.symm)
          simp only [x, if_neg h1, if_neg hab, if_pos rfl]
          have ha1 := PEqualNP.Outside.L_lib_25572_aux.zmod2_add_self (x' (inc v p2))
          have ha2 := PEqualNP.Outside.L_lib_25572_aux.zmod2_add_self (x' (inc v pa))
          linear_combination ha1 + ha2
        · have hu_er : u ∈ V.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
          rw [← hx' u hu_er]
          refine Finset.sum_congr rfl ?_
          intro q hq
          have hq4 : q < 4 := Finset.mem_range.mp hq
          by_cases hqs : u = w ∧ q = s
          · rcases hqs with ⟨huw, hqs'⟩
            rw [huw, hqs']
            have h1 : inc' w s = inc v pa := by simp [inc']
            rw [h1, hws]
            simp only [x, ite_true]
          · have hneb : inc u q ≠ inc v pb := by
              intro h
              rcases heb_uniq u hu q hq4 h with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
              · exact huv rfl
              · exact hqs ⟨rfl, rfl⟩
            simp only [inc', if_neg hqs, x, if_neg hneb]
    exact ⟨hfour', hconn', hsolv'⟩
