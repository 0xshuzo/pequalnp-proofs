import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25555_aux

open scoped Classical

private def isBase (n : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n) (i : ℕ) : Prop :=
  ∃ f : Fin 4 → Fin n, ∀ x y : Fin 4, x ≠ y → ∃ u v : Fin n, p i u = f x ∧ p i v = f y ∧ D i u v = true

private def isSplit (n : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n) (i : ℕ) : Prop :=
  ∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b : Fin n,
    p i1 = p i ∧
    D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
    D i2 = D i ∧
    p i2 = (fun u => if p i u = p i b then p i a else p i u)

private def isWeak (n : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n) (i : ℕ) : Prop :=
  ∃ i1 : ℕ, i1 < i ∧ ∃ q : Fin n → Fin n,
    p i = (fun u => q (p i1 u)) ∧ ∀ u v : Fin n, D i1 u v = true → D i u v = true

private def respects (n m : ℕ) (D : Fin n → Fin n → Bool) (p : Fin n → Fin n) (c : Fin n → Fin m) : Prop :=
  (∀ u v : Fin n, p u = p v → c u = c v) ∧ ∀ u v : Fin n, D u v = true → c u ≠ c v

private noncomputable def children (n len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n)
    (hstep : ∀ i, i < len → isBase n D p i ∨ isSplit n D p i ∨ isWeak n D p i) (i : ℕ) : Finset ℕ :=
  if hi : i < len then
    if hb : isBase n D p i then ∅
    else if hs : isSplit n D p i then
      let i1 := Classical.choose hs
      let i2 := Classical.choose (Classical.choose_spec hs)
      {i1, i2}
    else
      have hw : isWeak n D p i := by
        rcases hstep i hi with h1 | h2 | h3
        · exact absurd h1 hb
        · exact absurd h2 hs
        · exact h3
      {Classical.choose hw}
  else ∅

private theorem children_lt (n len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n)
    (hstep : ∀ i, i < len → isBase n D p i ∨ isSplit n D p i ∨ isWeak n D p i)
    (i j : ℕ) (hj : j ∈ children n len D p hstep i) : j < i := by
  unfold children at hj
  split_ifs at hj with hi hb hs
  · simp at hj
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    have hspec := Classical.choose_spec (Classical.choose_spec hs)
    rcases hj with rfl | rfl
    · exact hspec.1
    · exact hspec.2.1
  · simp only [Finset.mem_singleton] at hj
    subst hj
    have hw : isWeak n D p i := by
      rcases hstep i hi with h1 | h2 | h3
      · exact absurd h1 hb
      · exact absurd h2 hs
      · exact h3
    exact (Classical.choose_spec hw).1
  · simp at hj

private theorem children_card_base (n len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n)
    (hstep : ∀ i, i < len → isBase n D p i ∨ isSplit n D p i ∨ isWeak n D p i)
    (i : ℕ) (hi : i < len) (hb : isBase n D p i) :
    (children n len D p hstep i).card = 0 := by
  unfold children
  rw [dif_pos hi, dif_pos hb]
  simp

private theorem children_card_split (n len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n)
    (hstep : ∀ i, i < len → isBase n D p i ∨ isSplit n D p i ∨ isWeak n D p i)
    (i : ℕ) (hi : i < len) (hb : ¬ isBase n D p i) (hs : isSplit n D p i) :
    (children n len D p hstep i).card ≤ 2 := by
  unfold children
  rw [dif_pos hi, dif_neg hb, dif_pos hs]
  exact Finset.card_le_two

private theorem children_card_weak (n len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n)
    (hstep : ∀ i, i < len → isBase n D p i ∨ isSplit n D p i ∨ isWeak n D p i)
    (i : ℕ) (hi : i < len) (hb : ¬ isBase n D p i) (hs : ¬ isSplit n D p i) :
    (children n len D p hstep i).card ≤ 1 := by
  unfold children
  rw [dif_pos hi, dif_neg hb, dif_neg hs]
  simp

private theorem step_respects (n len m : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n)
    (hstep : ∀ i, i < len → isBase n D p i ∨ isSplit n D p i ∨ isWeak n D p i)
    (i : ℕ) (hi : i < len) (hnb : ¬ isBase n D p i) (c : Fin n → Fin m)
    (hc : respects n m (D i) (p i) c) :
    ∃ j ∈ children n len D p hstep i, respects n m (D j) (p j) c := by
  unfold children
  rw [dif_pos hi, dif_neg hnb]
  by_cases hs : isSplit n D p i
  · rw [dif_pos hs]
    let i1 := Classical.choose hs
    let i2 := Classical.choose (Classical.choose_spec hs)
    have hspec := Classical.choose_spec (Classical.choose_spec hs)
    rcases hspec.2.2 with ⟨a, b, hp1, hD1, hD2, hp2⟩
    by_cases hab : c a = c b
    · refine ⟨i2, by simp [i2], ?_, ?_⟩
      · intro u v huv
        rw [hp2] at huv
        dsimp only at huv
        split_ifs at huv with h1 h2 h2
        · exact (hc.1 u b h1).trans (hc.1 v b h2).symm
        · exact (hc.1 u b h1).trans (hab.symm.trans (hc.1 a v huv))
        · exact (hc.1 u a huv).trans (hab.trans (hc.1 v b h2).symm)
        · exact hc.1 u v huv
      · rw [hD2]; exact hc.2
    · refine ⟨i1, by simp [i1], ?_, ?_⟩
      · rw [hp1]; exact hc.1
      · intro u v huv
        rw [hD1] at huv
        dsimp only at huv
        split_ifs at huv with h
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact Ne.symm hab
        · exact hc.2 u v huv
  · rw [dif_neg hs]
    have hw : isWeak n D p i := by
      rcases hstep i hi with h1 | h2 | h3
      · exact absurd h1 hnb
      · exact absurd h2 hs
      · exact h3
    let i1 := Classical.choose hw
    have hspec := Classical.choose_spec hw
    rcases hspec.2 with ⟨q, hp1, hD1⟩
    refine ⟨i1, by simp [i1], ?_, ?_⟩
    · intro u v huv
      exact hc.1 u v (by rw [hp1]; exact congrArg q huv)
    · intro u v huv
      exact hc.2 u v (hD1 u v huv)

private noncomputable def baseTuple (n : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n)
    (i : ℕ) (hb : isBase n D p i) : Fin 4 → Fin n := fun x =>
  let f := Classical.choose hb
  let hf := Classical.choose_spec hb
  let y : Fin 4 := if x = 0 then 1 else 0
  have hxy : x ≠ y := by fin_cases x <;> decide
  Classical.choose (hf x y hxy)

private theorem baseTuple_rainbow (n m : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n)
    (i : ℕ) (hb : isBase n D p i) (c : Fin n → Fin m) (hc : respects n m (D i) (p i) c) :
    ∀ x y : Fin 4, x ≠ y → c (baseTuple n D p i hb x) ≠ c (baseTuple n D p i hb y) := by
  let f := Classical.choose hb
  have hf := Classical.choose_spec hb
  have hspec : ∀ x : Fin 4, p i (baseTuple n D p i hb x) = f x := by
    intro x
    let y : Fin 4 := if x = 0 then 1 else 0
    have hxy : x ≠ y := by fin_cases x <;> decide
    rcases Classical.choose_spec (hf x y hxy) with ⟨v, hu, _, _⟩
    exact hu
  intro x y hxy heq
  rcases hf x y hxy with ⟨u, v, hu, hv, huv⟩
  have h1 : c (baseTuple n D p i hb x) = c u := hc.1 _ u ((hspec x).trans hu.symm)
  have h2 : c (baseTuple n D p i hb y) = c v := hc.1 _ v ((hspec y).trans hv.symm)
  exact hc.2 u v huv (h1.symm.trans (heq.trans h2))

end PEqualNP.Outside.L_lib_25555_aux

theorem PEqualNP.Outside.L_lib_25555 : ∀ (n len : ℕ) (adj : Fin n → Fin n → Bool) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  0 < len → D (len - 1) = adj → p (len - 1) = (fun u => u) →
  (∀ i, i < len →
    ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → ∃ u v : Fin n, p i u = f x ∧ p i v = f y ∧ D i u v = true) ∨
      (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b : Fin n,
        p i1 = p i ∧
        D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
        D i2 = D i ∧
        p i2 = (fun u => if p i u = p i b then p i a else p i u)) ∨
      (∃ i1 : ℕ, i1 < i ∧ ∃ q : Fin n → Fin n,
        p i = (fun u => q (p i1 u)) ∧ ∀ u v, D i1 u v = true → D i u v = true))) →
  ∃ (r : ℕ) (S : Fin r → Fin 4 → Fin n) (b : Fin r → ℕ),
    Function.Injective b ∧
    (∀ k : Fin r, b k < len ∧
      ∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → ∃ u v : Fin n, p (b k) u = f x ∧ p (b k) v = f y ∧ D (b k) u v = true) ∧
    (∀ (m : ℕ) (c : Fin n → Fin m), (∀ u v, adj u v = true → c u ≠ c v) →
      ∃ k : Fin r, ∀ x y : Fin 4, x ≠ y → c (S k x) ≠ c (S k y)) ∧
    2 * r ≤ len + 1 := by
  intro n len adj D p _ _ hlen hDlast hplast hstep
  classical
  let ch := PEqualNP.Outside.L_lib_25555_aux.children n len D p hstep
  let edge : ℕ → ℕ → Prop := fun i j => j ∈ ch i
  let root : ℕ := len - 1
  let U : Finset ℕ := (Finset.range len).filter fun j => Relation.ReflTransGen edge root j
  have hlt_edge : ∀ i j, edge i j → j < i :=
    PEqualNP.Outside.L_lib_25555_aux.children_lt n len D p hstep
  have hle_rtg : ∀ a b, Relation.ReflTransGen edge a b → b ≤ a := by
    intro a b h
    induction h with
    | refl => exact le_rfl
    | tail _ hstep' ih => exact (Nat.le_of_lt (hlt_edge _ _ hstep')).trans ih
  have hrootU : root ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Relation.ReflTransGen.refl⟩
  have hU_lt : ∀ i ∈ U, i < len := fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hU_closed : ∀ i ∈ U, ∀ j ∈ ch i, j ∈ U := by
    intro i hi j hj
    have hrtg := (Finset.mem_filter.mp hi).2
    have hjlt : j < len := Nat.lt_trans (hlt_edge i j hj) (hU_lt i hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, Relation.ReflTransGen.tail hrtg hj⟩
  let B : Finset ℕ := U.filter fun i => PEqualNP.Outside.L_lib_25555_aux.isBase n D p i
  let Sp : Finset ℕ := U.filter fun i =>
    ¬ PEqualNP.Outside.L_lib_25555_aux.isBase n D p i ∧ PEqualNP.Outside.L_lib_25555_aux.isSplit n D p i
  let Wk : Finset ℕ := U.filter fun i =>
    ¬ PEqualNP.Outside.L_lib_25555_aux.isBase n D p i ∧ ¬ PEqualNP.Outside.L_lib_25555_aux.isSplit n D p i
  have hEU_bound : 2 * B.card ≤ len + 1 := by
    let EU : Finset (ℕ × ℕ) := (U ×ˢ U).filter fun q => q.2 ∈ ch q.1
    have hpar : ∀ j ∈ U.erase root, ∃ i ∈ U, j ∈ ch i := by
      intro j hj
      have hjne : j ≠ root := (Finset.mem_erase.mp hj).1
      have hjU : j ∈ U := (Finset.mem_erase.mp hj).2
      have hrtg := (Finset.mem_filter.mp hjU).2
      cases hrtg with
      | refl => exact absurd rfl hjne
      | tail h1 h2 =>
        rename_i i
        have hiU : i ∈ U := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_of_le_of_lt (hle_rtg root i h1) (by omega)), h1⟩
        exact ⟨i, hiU, h2⟩
    have hlower : U.card - 1 ≤ EU.card := by
      have herase : (U.erase root).card = U.card - 1 := Finset.card_erase_of_mem hrootU
      rw [← herase]
      let par : ℕ → ℕ := fun j => if hj : j ∈ U.erase root then Classical.choose (hpar j hj) else 0
      have hinj : Set.InjOn (fun j => (par j, j)) (U.erase root) := by
        intro j1 _ j2 _ heq; exact congrArg Prod.snd heq
      calc
        (U.erase root).card = ((U.erase root).image fun j => (par j, j)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ EU.card := by
          apply Finset.card_le_card
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
          have hspec := Classical.choose_spec (hpar j hj)
          have hpar_eq : par j = Classical.choose (hpar j hj) := dif_pos hj
          rw [hpar_eq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hspec.1, (Finset.mem_erase.mp hj).2⟩, hspec.2⟩
    have hupper : EU.card ≤ 2 * Sp.card + Wk.card := by
      have hfib : EU.card = ∑ i ∈ U, (EU.filter fun q => q.1 = i).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := U)
          (fun q hq => (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)]
        apply Finset.sum_congr rfl
        intro i _; rw [Finset.card_eq_sum_ones]
      have hfiber_le : ∀ i ∈ U, (EU.filter fun q => q.1 = i).card ≤ (ch i).card := by
        intro i _
        have hinj : Set.InjOn Prod.snd (↑(EU.filter fun q => q.1 = i) : Set (ℕ × ℕ)) := by
          intro q1 hq1 q2 hq2 heq
          have h1 := (Finset.mem_filter.mp hq1).2
          have h2 := (Finset.mem_filter.mp hq2).2
          exact Prod.ext (h1.trans h2.symm) heq
        calc
          (EU.filter fun q => q.1 = i).card = ((EU.filter fun q => q.1 = i).image Prod.snd).card :=
            (Finset.card_image_of_injOn hinj).symm
          _ ≤ (ch i).card := by
            apply Finset.card_le_card
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨q, hq, rfl⟩
            have hqEU := (Finset.mem_filter.mp hq).1
            have hq1 := (Finset.mem_filter.mp hq).2
            have hqch := (Finset.mem_filter.mp hqEU).2
            rw [hq1] at hqch; exact hqch
      have hd1 : Disjoint B Sp := by
        rw [Finset.disjoint_left]; intro i hi hsi
        exact (Finset.mem_filter.mp hsi).2.1 (Finset.mem_filter.mp hi).2
      have hd2 : Disjoint (B ∪ Sp) Wk := by
        rw [Finset.disjoint_left]; intro i hi hwi
        have hw := (Finset.mem_filter.mp hwi).2
        rcases Finset.mem_union.mp hi with hb | hs
        · exact hw.1 (Finset.mem_filter.mp hb).2
        · exact hw.2 (Finset.mem_filter.mp hs).2.2
      have hunion : B ∪ Sp ∪ Wk = U := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, B, Sp, Wk]
        tauto
      calc
        EU.card = ∑ i ∈ U, (EU.filter fun q => q.1 = i).card := hfib
        _ ≤ ∑ i ∈ U, (ch i).card := Finset.sum_le_sum hfiber_le
        _ = (∑ i ∈ B, (ch i).card) + (∑ i ∈ Sp, (ch i).card) + (∑ i ∈ Wk, (ch i).card) := by
          rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1]
        _ ≤ (∑ i ∈ B, 0) + (∑ i ∈ Sp, 2) + (∑ i ∈ Wk, 1) := by
          apply Nat.add_le_add
          · apply Nat.add_le_add
            · apply Finset.sum_le_sum; intro i hi
              rw [PEqualNP.Outside.L_lib_25555_aux.children_card_base n len D p hstep i
                (hU_lt i (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2]
            · apply Finset.sum_le_sum; intro i hi
              exact PEqualNP.Outside.L_lib_25555_aux.children_card_split n len D p hstep i
                (hU_lt i (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
          · apply Finset.sum_le_sum; intro i hi
            exact PEqualNP.Outside.L_lib_25555_aux.children_card_weak n len D p hstep i
              (hU_lt i (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
        _ = 2 * Sp.card + Wk.card := by simp [mul_comm]
    have hd1 : Disjoint B Sp := by
      rw [Finset.disjoint_left]; intro i hi hsi
      exact (Finset.mem_filter.mp hsi).2.1 (Finset.mem_filter.mp hi).2
    have hd2 : Disjoint (B ∪ Sp) Wk := by
      rw [Finset.disjoint_left]; intro i hi hwi
      have hw := (Finset.mem_filter.mp hwi).2
      rcases Finset.mem_union.mp hi with hb | hs
      · exact hw.1 (Finset.mem_filter.mp hb).2
      · exact hw.2 (Finset.mem_filter.mp hs).2.2
    have hunion : B ∪ Sp ∪ Wk = U := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, B, Sp, Wk]; tauto
    have hUcard : U.card = B.card + Sp.card + Wk.card := by
      rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hUle : U.card ≤ len := by
      calc U.card ≤ (Finset.range len).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = len := Finset.card_range len
    have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨root, hrootU⟩
    omega
  let e : Fin B.card ≃ {i // i ∈ B} := B.equivFin.symm
  let b : Fin B.card → ℕ := fun k => (e k).val
  have hbB : ∀ k, b k ∈ B := fun k => (e k).property
  have hbBase : ∀ k, PEqualNP.Outside.L_lib_25555_aux.isBase n D p (b k) :=
    fun k => (Finset.mem_filter.mp (hbB k)).2
  let S : Fin B.card → Fin 4 → Fin n := fun k =>
    PEqualNP.Outside.L_lib_25555_aux.baseTuple n D p (b k) (hbBase k)
  refine ⟨B.card, S, b, ?_, ?_, ?_, hEU_bound⟩
  · intro k1 k2 h
    exact e.injective (Subtype.ext h)
  · intro k
    exact ⟨hU_lt (b k) (Finset.mem_filter.mp (hbB k)).1, hbBase k⟩
  · intro m c hc
    have hwalk : ∀ i, i ∈ U → PEqualNP.Outside.L_lib_25555_aux.respects n m (D i) (p i) c →
        ∃ j ∈ B, PEqualNP.Outside.L_lib_25555_aux.respects n m (D j) (p j) c := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hiU hci
        by_cases hb : PEqualNP.Outside.L_lib_25555_aux.isBase n D p i
        · exact ⟨i, Finset.mem_filter.mpr ⟨hiU, hb⟩, hci⟩
        · rcases PEqualNP.Outside.L_lib_25555_aux.step_respects n len m D p hstep i (hU_lt i hiU) hb c hci with
            ⟨j, hjch, hcj⟩
          exact ih j (hlt_edge i j hjch) (hU_closed i hiU j hjch) hcj
    have hroot_resp : PEqualNP.Outside.L_lib_25555_aux.respects n m (D root) (p root) c := by
      refine ⟨?_, ?_⟩
      · intro u v huv; rw [hplast] at huv; exact congrArg c huv
      · rw [hDlast]; exact hc
    rcases hwalk root hrootU hroot_resp with ⟨j, hjB, hcj⟩
    let k : Fin B.card := e.symm ⟨j, hjB⟩
    have hbk : b k = j := by
      dsimp only [b, k]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hjB⟩)
    refine ⟨k, ?_⟩
    have hcbk : PEqualNP.Outside.L_lib_25555_aux.respects n m (D (b k)) (p (b k)) c := by
      rw [hbk]; exact hcj
    exact PEqualNP.Outside.L_lib_25555_aux.baseTuple_rainbow n m D p (b k) (hbBase k) c hcbk
