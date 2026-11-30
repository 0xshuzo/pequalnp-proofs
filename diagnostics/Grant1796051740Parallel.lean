import PEqualNP.Outside.L_meta_25875
namespace PEqualNP.Outside.L_meta_25875.Retained
open Finset PEqualNP.Outside.L_meta_25875.CircuitAnalysis
lemma forcedParallel {k e : ℕ} (hk : 3 ≤ k) (rf cf H : I k → Bool) (A : I k → I k → Bool)
    (B T U : Finset (I k)) (a b c d : I k)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (p q s t : Bool) (m1 : misses B T A H a b p q) (m2 : misses B U A H c d s t)
    (ha : (err A (table rf cf) B a).card ≤ e) (hb : (err A (table rf cf) B b).card ≤ e)
    (hc : (err A (table rf cf) B c).card ≤ e) (hd : (err A (table rf cf) B d).card ≤ e)
    (hbudget : 2^k - B.card + T.card + U.card + 4*e < 2^(k-3)) :
    (a.val ^^^ b.val ^^^ c.val ^^^ d.val) = 0 := by
  let tweak := fun i : I k => if i = a then !p else if i = b then q else if i = c then !s else t
  let rf' := fun i => xor (rf i) (tweak i)
  let G := table rf' cf
  let X := univ.filter (fun j => G a j ≠ G b j ∧ G a j ≠ G c j ∧ G a j = G d j)
  let D := err A (table rf cf) B
  let Z := Bᶜ ∪ T ∪ U ∪ D a ∪ D b ∪ D c ∪ D d
  have htweak : tweak a = !p ∧ tweak b = q ∧ tweak c = !s ∧ tweak d = t := by
    simp [tweak, Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
  have hG (i j : I k) : G i j = xor (table rf cf i j) (tweak i) := by
    simp only [G, table, rf']
    generalize dot i j = x, rf i = y, cf j = z, tweak i = u
    revert x y z u; decide
  have logic : ∀ x y z w h p' q' s' t' : Bool,
      xor x (!p') ≠ xor y q' → xor x (!p') ≠ xor z (!s') → xor x (!p') = xor w t' →
      (xor x h = p' ∧ xor y h = q') ∨ (xor z h = s' ∧ xor w h = t') := by
    intro x; cases x <;> intro y <;> cases y <;> decide +kernel
  have sub : X ⊆ Z := by
    intro j hj
    by_contra hn
    simp only [Z, mem_union, mem_compl, not_or, not_not] at hn
    obtain ⟨⟨⟨⟨⟨⟨hjB,hjT⟩,hjU⟩,hja⟩,hjb⟩,hjc⟩,hjd⟩ := hn
    have eqv (i : I k) (hi : j ∉ D i) : table rf cf i j = A i j := by
      by_contra h
      exact hi (mem_filter.mpr ⟨hjB,Ne.symm h⟩)
    have hh := (mem_filter.mp hj).2
    simp only [hG, eqv a hja,eqv b hjb,eqv c hjc,eqv d hjd,htweak.1,htweak.2.1,
      htweak.2.2.1,htweak.2.2.2] at hh
    rcases logic _ _ _ _ (H j) _ _ _ _ hh.1 hh.2.1 hh.2.2 with h | h
    · exact m1 j hjB hjT h
    · exact m2 j hjB hjU h
  have hcZ : Z.card ≤ 2^k - B.card + T.card + U.card + 4*e := by
    have h0 := card_union_le Bᶜ T
    have h1 := card_union_le (Bᶜ ∪ T) U
    have h2 := card_union_le (Bᶜ ∪ T ∪ U) (D a)
    have h3 := card_union_le (Bᶜ ∪ T ∪ U ∪ D a) (D b)
    have h4 := card_union_le (Bᶜ ∪ T ∪ U ∪ D a ∪ D b) (D c)
    have h5 := card_union_le (Bᶜ ∪ T ∪ U ∪ D a ∪ D b ∪ D c) (D d)
    simp only [card_compl,Fintype.card_fin] at h0
    change (D a).card ≤ e at ha
    change (D b).card ≤ e at hb
    change (D c).card ≤ e at hc
    change (D d).card ≤ e at hd
    dsimp only [Z]; omega
  have sm := (card_le_card sub).trans_lt (hcZ.trans_lt hbudget)
  have calcX := PEqualNP.Outside.L_meta_25875.Fibers.enumeration k rf' cf hk a b c d hab hac had hbc hbd hcd
  change X.card = (if _ then (if (rf' a != rf' b) = (rf' c != rf' d) then _ else _) else _) at calcX
  by_contra hn
  rw [if_neg hn] at calcX
  omega
end PEqualNP.Outside.L_meta_25875.Retained
