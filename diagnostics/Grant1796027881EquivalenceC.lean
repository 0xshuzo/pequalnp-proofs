import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_18974.Orbit

private def badList : List ℕ :=
  [67100672, 25018369, 7962627, 24444933, 7405575, 6815755, 23330829, 5799955,
   22282261, 21757977, 19988517, 19415081, 6619269, 2179233]

private def lutR (d1 d2 : Fin 13) : ℕ :=
  match d1.val with
  | 0 => match d2.val with | 0 => 25018369 | 1 => 7962627 | 2 => 24444933 | 3 => 7962627 | 4 => 7962627 | 5 => 24444933 | 6 => 24444933 | 7 => 24444933 | 8 => 24444933 | 9 => 7962627 | 10 => 7962627 | 11 => 24444933 | _ => 7962627
  | 1 => match d2.val with | 0 => 7962627 | 1 => 7962627 | 2 => 7405575 | 3 => 6815755 | 4 => 5799955 | 5 => 23330829 | 6 => 19415081 | 7 => 22282261 | 8 => 19988517 | 9 => 6815755 | 10 => 21757977 | 11 => 23330829 | _ => 7405575
  | 2 => match d2.val with | 0 => 24444933 | 1 => 7405575 | 2 => 24444933 | 3 => 23330829 | 4 => 22282261 | 5 => 19988517 | 6 => 19988517 | 7 => 6619269 | 8 => 2179233 | 9 => 19415081 | 10 => 19415081 | 11 => 22282261 | _ => 6815755
  | 3 => match d2.val with | 0 => 7962627 | 1 => 6815755 | 2 => 23330829 | 3 => 7962627 | 4 => 21757977 | 5 => 19415081 | 6 => 7405575 | 7 => 23330829 | 8 => 22282261 | 9 => 6815755 | 10 => 7405575 | 11 => 19988517 | _ => 5799955
  | 4 => match d2.val with | 0 => 7962627 | 1 => 5799955 | 2 => 22282261 | 3 => 21757977 | 4 => 7962627 | 5 => 6815755 | 6 => 19415081 | 7 => 6815755 | 8 => 7405575 | 9 => 7405575 | 10 => 23330829 | 11 => 19988517 | _ => 23330829
  | 5 => match d2.val with | 0 => 24444933 | 1 => 23330829 | 2 => 19988517 | 3 => 19415081 | 4 => 6815755 | 5 => 24444933 | 6 => 19988517 | 7 => 2179233 | 8 => 22282261 | 9 => 7405575 | 10 => 22282261 | 11 => 6619269 | _ => 19415081
  | 6 => match d2.val with | 0 => 24444933 | 1 => 19415081 | 2 => 19988517 | 3 => 7405575 | 4 => 19415081 | 5 => 19988517 | 6 => 24444933 | 7 => 22282261 | 8 => 6619269 | 9 => 23330829 | 10 => 6815755 | 11 => 2179233 | _ => 22282261
  | 7 => match d2.val with | 0 => 24444933 | 1 => 22282261 | 2 => 6619269 | 3 => 23330829 | 4 => 6815755 | 5 => 2179233 | 6 => 22282261 | 7 => 24444933 | 8 => 19415081 | 9 => 19988517 | 10 => 7405575 | 11 => 19415081 | _ => 19988517
  | 8 => match d2.val with | 0 => 24444933 | 1 => 19988517 | 2 => 2179233 | 3 => 22282261 | 4 => 7405575 | 5 => 22282261 | 6 => 6619269 | 7 => 19415081 | 8 => 24444933 | 9 => 23330829 | 10 => 19988517 | 11 => 19415081 | _ => 6815755
  | 9 => match d2.val with | 0 => 7962627 | 1 => 6815755 | 2 => 19415081 | 3 => 6815755 | 4 => 7405575 | 5 => 7405575 | 6 => 23330829 | 7 => 19988517 | 8 => 23330829 | 9 => 7962627 | 10 => 5799955 | 11 => 22282261 | _ => 21757977
  | 10 => match d2.val with | 0 => 7962627 | 1 => 21757977 | 2 => 19415081 | 3 => 7405575 | 4 => 23330829 | 5 => 22282261 | 6 => 6815755 | 7 => 7405575 | 8 => 19988517 | 9 => 5799955 | 10 => 7962627 | 11 => 6815755 | _ => 23330829
  | 11 => match d2.val with | 0 => 24444933 | 1 => 23330829 | 2 => 22282261 | 3 => 19988517 | 4 => 19988517 | 5 => 6619269 | 6 => 2179233 | 7 => 19415081 | 8 => 19415081 | 9 => 22282261 | 10 => 6815755 | 11 => 24444933 | _ => 7405575
  | _ => match d2.val with | 0 => 7962627 | 1 => 7405575 | 2 => 6815755 | 3 => 5799955 | 4 => 23330829 | 5 => 19415081 | 6 => 22282261 | 7 => 19988517 | 8 => 6815755 | 9 => 21757977 | 10 => 23330829 | 11 => 7405575 | _ => 7962627

private def lutA (d1 d2 : Fin 13) : Fin 13 :=
  match d1.val with
  | 0 => match d2.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 9 | 4 => 3 | 5 => 3 | 6 => 9 | 7 => 9 | 8 => 3 | 9 => 3 | 10 => 9 | 11 => 1 | _ => 1
  | 1 => match d2.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 3 | 6 => 3 | 7 => 9 | 8 => 3 | 9 => 3 | 10 => 1 | 11 => 1 | _ => 1
  | 2 => match d2.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 9 | 7 => 1 | 8 => 1 | 9 => 9 | 10 => 1 | 11 => 1 | _ => 1
  | 3 => match d2.val with | 0 => 9 | 1 => 1 | 2 => 1 | 3 => 9 | 4 => 1 | 5 => 1 | 6 => 9 | 7 => 9 | 8 => 3 | 9 => 9 | 10 => 9 | 11 => 1 | _ => 1
  | 4 => match d2.val with | 0 => 3 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 9 | 7 => 9 | 8 => 3 | 9 => 3 | 10 => 9 | 11 => 9 | _ => 3
  | 5 => match d2.val with | 0 => 3 | 1 => 3 | 2 => 1 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 3 | 7 => 1 | 8 => 3 | 9 => 3 | 10 => 3 | 11 => 1 | _ => 3
  | 6 => match d2.val with | 0 => 9 | 1 => 3 | 2 => 9 | 3 => 9 | 4 => 9 | 5 => 3 | 6 => 9 | 7 => 9 | 8 => 1 | 9 => 9 | 10 => 9 | 11 => 1 | _ => 9
  | 7 => match d2.val with | 0 => 9 | 1 => 9 | 2 => 1 | 3 => 9 | 4 => 9 | 5 => 1 | 6 => 9 | 7 => 9 | 8 => 3 | 9 => 9 | 10 => 9 | 11 => 9 | _ => 3
  | 8 => match d2.val with | 0 => 3 | 1 => 3 | 2 => 1 | 3 => 3 | 4 => 3 | 5 => 3 | 6 => 1 | 7 => 3 | 8 => 3 | 9 => 3 | 10 => 1 | 11 => 1 | _ => 3
  | 9 => match d2.val with | 0 => 3 | 1 => 3 | 2 => 9 | 3 => 9 | 4 => 3 | 5 => 3 | 6 => 9 | 7 => 9 | 8 => 3 | 9 => 3 | 10 => 1 | 11 => 1 | _ => 1
  | 10 => match d2.val with | 0 => 9 | 1 => 1 | 2 => 1 | 3 => 9 | 4 => 9 | 5 => 3 | 6 => 9 | 7 => 9 | 8 => 1 | 9 => 1 | 10 => 9 | 11 => 1 | _ => 1
  | 11 => match d2.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 9 | 5 => 1 | 6 => 1 | 7 => 9 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 1 | _ => 1
  | _ => match d2.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 9 | 7 => 3 | 8 => 3 | 9 => 1 | 10 => 1 | 11 => 1 | _ => 1

private def lutB (d1 d2 : Fin 13) : Fin 13 :=
  match d1.val with
  | 0 => match d2.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 0 | 7 => 2 | 8 => 2 | 9 => 0 | 10 => 1 | 11 => 2 | _ => 1
  | 1 => match d2.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 4 | 8 => 2 | 9 => 0 | 10 => 3 | 11 => 2 | _ => 1
  | 2 => match d2.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 5 | 9 => 0 | 10 => 3 | 11 => 2 | _ => 1
  | 3 => match d2.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 2 | 8 => 4 | 9 => 0 | 10 => 1 | 11 => 2 | _ => 1
  | 4 => match d2.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => 3 | 7 => 3 | 8 => 2 | 9 => 1 | 10 => 3 | 11 => 5 | _ => 3
  | 5 => match d2.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 2 | 9 => 0 | 10 => 0 | 11 => 2 | _ => 3
  | 6 => match d2.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 3 | 5 => 0 | 6 => 0 | 7 => 2 | 8 => 7 | 9 => 0 | 10 => 1 | 11 => 7 | _ => 0
  | 7 => match d2.val with | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 2 | 4 => 3 | 5 => 0 | 6 => 2 | 7 => 2 | 8 => 5 | 9 => 2 | 10 => 2 | 11 => 5 | _ => 5
  | 8 => match d2.val with | 0 => 2 | 1 => 2 | 2 => 5 | 3 => 4 | 4 => 2 | 5 => 2 | 6 => 7 | 7 => 5 | 8 => 2 | 9 => 2 | 10 => 5 | 11 => 5 | _ => 3
  | 9 => match d2.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 0 | 7 => 2 | 8 => 2 | 9 => 0 | 10 => 4 | 11 => 4 | _ => 4
  | 10 => match d2.val with | 0 => 1 | 1 => 3 | 2 => 3 | 3 => 1 | 4 => 3 | 5 => 0 | 6 => 1 | 7 => 2 | 8 => 5 | 9 => 4 | 10 => 1 | 11 => 3 | _ => 3
  | 11 => match d2.val with | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 5 | 5 => 2 | 6 => 7 | 7 => 5 | 8 => 5 | 9 => 4 | 10 => 3 | 11 => 2 | _ => 2
  | _ => match d2.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 0 | 7 => 5 | 8 => 3 | 9 => 4 | 10 => 3 | 11 => 2 | _ => 1

private lemma orbit_empty :
    ∀ i : Fin 13, false = (67100672 : ℕ).testBit ((1 : Fin 13) * i + (0 : Fin 13)).val := by
  decide

private lemma orbit_r_mem : ∀ d1 d2 : Fin 13, lutR d1 d2 ∈ badList := by decide
private lemma orbit_a_mem : ∀ d1 d2 : Fin 13, lutA d1 d2 ∈ ([1, 3, 9] : List (Fin 13)) := by decide

private lemma orbit_bits :
    ∀ d1 d2 j : Fin 13,
      decide (j = 0 ∨ j = d1 ∨ j = d2) =
        (lutR d1 d2).testBit ((lutA d1 d2) * j + (lutB d1 d2)).val := by
  decide

private lemma card_le_three_triple {α : Type*} [DecidableEq α] (S : Finset α)
    (hne : S.Nonempty) (hcard : S.card ≤ 3) :
    ∃ x y z : α, S = {x, y, z} := by
  rcases hne with ⟨x, hx⟩
  by_cases h1 : (S.erase x).Nonempty
  · rcases h1 with ⟨y, hy'⟩
    have hy : y ∈ S := Finset.mem_of_mem_erase hy'
    by_cases h2 : ((S.erase x).erase y).Nonempty
    · rcases h2 with ⟨z, hz''⟩
      have hz' : z ∈ S.erase x := Finset.mem_of_mem_erase hz''
      have hz : z ∈ S := Finset.mem_of_mem_erase hz'
      refine ⟨x, y, z, ?_⟩
      have hsub : ({x, y, z} : Finset α) ⊆ S := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hcard0 : (((S.erase x).erase y).erase z).card = 0 := by
        rw [Finset.card_erase_of_mem hz'', Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx]
        omega
      have hempty : ((S.erase x).erase y).erase z = ∅ := Finset.card_eq_zero.mp hcard0
      ext w
      constructor
      · intro hw
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hw3 : w ∈ ((S.erase x).erase y).erase z :=
          Finset.mem_erase.mpr ⟨hnot.2.2, Finset.mem_erase.mpr ⟨hnot.2.1, Finset.mem_erase.mpr ⟨hnot.1, hw⟩⟩⟩
        rw [hempty] at hw3
        exact Finset.notMem_empty w hw3
      · exact fun hw => hsub hw
    · rw [Finset.not_nonempty_iff_eq_empty] at h2
      refine ⟨x, y, y, ?_⟩
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw
        by_contra hnot
        push Not at hnot
        have hw2 : w ∈ (S.erase x).erase y :=
          Finset.mem_erase.mpr ⟨hnot.2.1, Finset.mem_erase.mpr ⟨hnot.1, hw⟩⟩
        rw [h2] at hw2
        exact Finset.notMem_empty w hw2
      · rintro (rfl | rfl | rfl) <;> assumption
  · rw [Finset.not_nonempty_iff_eq_empty] at h1
    refine ⟨x, x, x, ?_⟩
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      by_contra hnot
      push Not at hnot
      have hw1 : w ∈ S.erase x := Finset.mem_erase.mpr ⟨hnot.1, hw⟩
      rw [h1] at hw1
      exact Finset.notMem_empty w hw1
    · rintro (rfl | rfl | rfl) <;> exact hx

theorem orbits_main :
    ∀ S : Finset (Fin 13), S.card ≤ 3 →
      ∃ r ∈ ([67100672, 25018369, 7962627, 24444933, 7405575, 6815755, 23330829, 5799955,
              22282261, 21757977, 19988517, 19415081, 6619269, 2179233] : List ℕ),
      ∃ a ∈ ([1, 3, 9] : List (Fin 13)), ∃ b : Fin 13,
        ∀ i : Fin 13, decide (i ∈ S) = r.testBit (a * i + b).val := by
  intro S hcard
  by_cases hempty : S = ∅
  · subst hempty
    refine ⟨67100672, by decide, 1, by decide, 0, ?_⟩
    intro i
    simpa using orbit_empty i
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨x, y, z, rfl⟩ := card_le_three_triple S hne hcard
    let d1 : Fin 13 := y - x
    let d2 : Fin 13 := z - x
    refine ⟨lutR d1 d2, orbit_r_mem d1 d2, lutA d1 d2, orbit_a_mem d1 d2, lutB d1 d2 - lutA d1 d2 * x, ?_⟩
    intro i
    have hidx : lutA d1 d2 * i + (lutB d1 d2 - lutA d1 d2 * x) =
        lutA d1 d2 * (i - x) + lutB d1 d2 := by
      rw [mul_sub, add_sub_assoc', sub_add_eq_add_sub, add_comm (lutA d1 d2 * i) (lutB d1 d2), add_sub_assoc]
    rw [hidx, ← orbit_bits d1 d2 (i - x)]
    apply Bool.eq_iff_iff.mpr
    simp only [Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq, sub_eq_zero]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (sub_left_inj.mp h))
      · exact Or.inr (Or.inr (sub_left_inj.mp h))

end PEqualNP.Outside.L_meta_18974.Orbit

theorem PEqualNP.Outside.L_meta_18974.orbitLaw : ∀ (x1 : Finset (Fin (13 : ℕ))), x1.card ≤ (3 : ℕ) → ∃ x3 ∈ [(67100672 : ℕ), (25018369 : ℕ), (7962627 : ℕ), (24444933 : ℕ), (7405575 : ℕ), (6815755 : ℕ), (23330829 : ℕ), (5799955 : ℕ), (22282261 : ℕ), (21757977 : ℕ), (19988517 : ℕ), (19415081 : ℕ), (6619269 : ℕ), (2179233 : ℕ)], ∃ x4 ∈ [(1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))], ∃ (x5 : Fin (13 : ℕ)), ∀ (x6 : Fin (13 : ℕ)), Decidable.decide (x6 ∈ x1) = x3.testBit ↑(x4 * x6 + x5) := by
  exact PEqualNP.Outside.L_meta_18974.Orbit.orbits_main

namespace PEqualNP.Outside.L_meta_18974.Mono

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.BlindGate

theorem foldl_mono (gs : List Gate) (hAO : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ (w1 w2 : List Bool),
      w1.length = w2.length →
      (∀ i, w1.getD i false ≤ w2.getD i false) →
      ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) w1).getD i false ≤
           (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) w2).getD i false := by
  induction gs with
  | nil => intro w1 w2 _ hle i; exact hle i
  | cons g gs ih =>
    intro w1 w2 hlen hle
    have hg := hAO g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or :=
      fun g' hg' => hAO g' (List.mem_cons_of_mem g hg')
    have hstep : g.op.eval (g.inputs.map fun k => w1.getD k false) ≤
                 g.op.eval (g.inputs.map fun k => w2.getD k false) := by
      rcases hg with hop | hop <;> rw [hop]
      · simp only [GateOp.eval]
        cases h1 : (g.inputs.map fun k => w1.getD k false).all id
        · exact Bool.false_le _
        · have h2 : (g.inputs.map fun k => w2.getD k false).all id = true := by
            rw [List.all_eq_true] at h1 ⊢
            intro b hb
            rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
            have h1k := h1 (w1.getD k false) (List.mem_map.mpr ⟨k, hk, rfl⟩)
            have hle_k := hle k
            simp only [id] at h1k ⊢
            rw [h1k] at hle_k
            exact Bool.eq_true_of_true_le hle_k
          rw [h2]
      · simp only [GateOp.eval]
        cases h1 : (g.inputs.map fun k => w1.getD k false).any id
        · exact Bool.false_le _
        · have h2 : (g.inputs.map fun k => w2.getD k false).any id = true := by
            rw [List.any_eq_true] at h1 ⊢
            rcases h1 with ⟨b, hb, hbtrue⟩
            rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
            refine ⟨w2.getD k false, List.mem_map.mpr ⟨k, hk, rfl⟩, ?_⟩
            have hle_k := hle k
            simp only [id] at hbtrue ⊢
            rw [hbtrue] at hle_k
            exact Bool.eq_true_of_true_le hle_k
          rw [h2]
    apply ih hgs
    · simp [hlen]
    · intro i
      by_cases hi : i < w1.length
      · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by omega)]
        exact hle i
      · by_cases heq : i = w1.length
        · subst heq
          have h1 : (w1 ++ [g.op.eval (g.inputs.map fun k => w1.getD k false)]).getD w1.length false =
              g.op.eval (g.inputs.map fun k => w1.getD k false) := by simp [List.getD_eq_getElem?_getD]
          have h2 : (w2 ++ [g.op.eval (g.inputs.map fun k => w2.getD k false)]).getD w1.length false =
              g.op.eval (g.inputs.map fun k => w2.getD k false) := by rw [hlen]; simp [List.getD_eq_getElem?_getD]
          rw [h1, h2]
          exact hstep
        · have hge1 : (w1 ++ [g.op.eval (g.inputs.map fun k => w1.getD k false)]).length ≤ i := by simp; omega
          have hge2 : (w2 ++ [g.op.eval (g.inputs.map fun k => w2.getD k false)]).length ≤ i := by simp [← hlen]; omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

end PEqualNP.Outside.L_meta_18974.Mono

namespace PEqualNP.Outside.L_meta_18974.Finite
open PEqualNP.CircuitLowerBounds



set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem key : ∀ a b c d : Fin 13, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (Finset.univ.filter fun e : Fin 13 =>
      ¬(a = e ∨ a = e + 1 ∨ a = e + 3 ∨ a = e + 9) ∧ ¬(b = e ∨ b = e + 1 ∨ b = e + 3 ∨ b = e + 9) ∧
      ¬(c = e ∨ c = e + 1 ∨ c = e + 3 ∨ c = e + 9) ∧ ¬(d = e ∨ d = e + 1 ∨ d = e + 3 ∨ d = e + 9)).card ≤ 3 := by
  decide +kernel

end PEqualNP.Outside.L_meta_18974.Finite

open PEqualNP.Outside.L_meta_18974.Finite PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_18974.smallSide : ∀ (x1 x2 : Finset (Fin (13 : ℕ))), (∀ x3 ∈ x1, ∀ x5 ∈ x2, ¬(x3 = x5 ∨ x3 = x5 + (1 : Fin (13 : ℕ)) ∨ x3 = x5 + (3 : Fin (13 : ℕ)) ∨ x3 = x5 + (9 : Fin (13 : ℕ)))) → x1.card ≤ (3 : ℕ) ∨ x2.card ≤ (3 : ℕ) := by
  intro X Y h
  by_contra hc
  push_neg at hc
  obtain ⟨hX, hY⟩ := hc
  have h4 : ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, ∃ d ∈ X, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
    have c1 : (X.erase a).card = X.card - 1 := Finset.card_erase_of_mem ha
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < (X.erase a).card)
    have c2 : ((X.erase a).erase b).card = (X.erase a).card - 1 := Finset.card_erase_of_mem hb
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < ((X.erase a).erase b).card)
    have c3 : (((X.erase a).erase b).erase c).card = ((X.erase a).erase b).card - 1 :=
      Finset.card_erase_of_mem hc
    obtain ⟨d, hd⟩ := Finset.card_pos.1 (by omega : 0 < (((X.erase a).erase b).erase c).card)
    simp only [Finset.mem_erase] at hb hc hd
    exact ⟨a, ha, b, hb.2, c, hc.2.2, d, hd.2.2.2, fun h => hb.1 h.symm, fun h => hc.2.1 h.symm,
      fun h => hd.2.2.1 h.symm, fun h => hc.1 h.symm, fun h => hd.2.1 h.symm, fun h => hd.1 h.symm⟩
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd⟩ := h4
  have hsub : Y ⊆ Finset.univ.filter fun e : Fin 13 =>
      ¬(a = e ∨ a = e + 1 ∨ a = e + 3 ∨ a = e + 9) ∧ ¬(b = e ∨ b = e + 1 ∨ b = e + 3 ∨ b = e + 9) ∧
      ¬(c = e ∨ c = e + 1 ∨ c = e + 3 ∨ c = e + 9) ∧ ¬(d = e ∨ d = e + 1 ∨ d = e + 3 ∨ d = e + 9) := by
    intro e he
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h a ha e he, h b hb e he, h c hc e he, h d hd e he⟩
  have h1 := Finset.card_le_card hsub
  have h2 := key a b c d hab hac had hbc hbd hcd
  omega
namespace PEqualNP.Outside.L_meta_18974
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev V := Fin 13
abbrev A := Finset V
def seeds : List Nat := [67117057,67239937,67100672,25018369,7962627,24444933,7405575,6815755,23330829,5799955,22282261,21757977,19988517,19415081,6619269,2179233]
def units : List V := [1,3,9]
def I (p l:V) : Prop := ∃ d∈([0,1,3,9]:List V), p=l+d
instance (p l:V) : Decidable (I p l) := by unfold I;infer_instance
def inputs (P L:A) : Fin 26 → Bool := Fin.append (fun i=>decide (i∈P)) (fun j=>decide (j∈L))
def sample (r:Nat) (a b:V) (q:Bool):Fin 26→Bool :=
  let P := fun i : V => r.testBit (a*i+b).val
  let L := fun i : V => r.testBit ((a*i+b).val+13)
  if q=true then Fin.append (fun i => L (-i)) (fun i => P (-i)) else Fin.append P L
def tested (C:Circuit) := ∀ r∈seeds, ∀ a∈units, ∀ (b:V) (q:Bool), circuitFun 26 C (sample r a b q)=r.testBit 26
def actual (v:Fin 26→Bool) := decide (∃ p l:V,I p l ∧ v (Fin.castAdd 13 p)=true ∧ v (Fin.natAdd 13 l)=true)
def complete (C:Circuit) := ∀ v, circuitFun 26 C v = actual v
def avoid (P:A) := Finset.univ.filter (fun l => ∀ p∈P, ¬ I p l)
def avoidR (L:A) := Finset.univ.filter (fun p => ∀ l∈L, ¬ I p l)
def boundary (C:Circuit) :=
 (∀ p l:V, I p l → circuitFun 26 C (inputs {p} {l})=true) ∧
 (∀ P:A, P.card≤3 → circuitFun 26 C (inputs P (avoid P))=false) ∧
 (∀ L:A, L.card≤3 → circuitFun 26 C (inputs (avoidR L) L)=false)
theorem toBoundary (C:Circuit) (hc:tested C) : boundary C := by
  let bad : List ℕ := [67100672,25018369,7962627,24444933,7405575,6815755,23330829,
    5799955,22282261,21757977,19988517,19415081,6619269,2179233]
  let good : List ℕ := [67117057,67239937]
  let A : List (Fin 13) := [1,3,9]
  let I := fun p l : Fin 13 => ∃ d ∈ ([0,1,3,9] : List (Fin 13)), p = l+d
  let left := fun (r : ℕ) (a b i : Fin 13) => r.testBit (a*i+b).val
  let right := fun (r : ℕ) (a b i : Fin 13) => r.testBit ((a*i+b).val+13)
  let vals := fun (S : Finset (Fin 13)) (i : Fin 13) => decide (i ∈ S)
  let avoid := fun (S : Finset (Fin 13)) => Finset.univ.filter (fun l => ∀ p ∈ S, ¬ I p l)
  let avoid' := fun (S : Finset (Fin 13)) => Finset.univ.filter (fun p => ∀ l ∈ S, ¬ I p l)
  have high : (∀ r ∈ good, r.testBit 26 = true) ∧ (∀ r ∈ bad, r.testBit 26 = false) := by
    dsimp only [good,bad]
    decide +kernel
  have masks : ∀ r ∈ bad, ∀ j : Fin 13,
      r.testBit (j.val+13) = decide (∀ i : Fin 13, r.testBit i.val = true → ¬ I i j) := by
    dsimp only [bad,I]
    decide +kernel
  have geom : ∀ a ∈ A, ∀ b : Fin 13, (∀ t : Fin 13, ∃ i : Fin 13, a*i+b=t) ∧
      ∀ i j : Fin 13, I i j ↔ I (a*i+b) (a*j+b) := by
    dsimp only [A,I]
    decide +kernel
  have dual : ∀ p l : Fin 13, I p l ↔ I (-l) (-p) := by
    dsimp only [I]
    decide +kernel
  have flags : ∀ p l : Fin 13, I p l → ∃ r ∈ good, ∃ a ∈ A, ∃ b : Fin 13,
      (∀ i : Fin 13, decide (i=p) = left r a b i) ∧
      (∀ i : Fin 13, decide (i=l) = right r a b i) := by
    dsimp only [I,good,A,left,right]
    decide +kernel
  have boundaries (S : Finset (Fin 13)) (small : S.card ≤ 3) :
      ∃ r ∈ bad, ∃ a ∈ A, ∃ b : Fin 13,
        vals S = left r a b ∧ vals (avoid S) = right r a b := by
    obtain ⟨r,hr,a,ha,b,h⟩ := orbitLaw S small
    refine ⟨r,hr,a,ha,b,funext h,?_⟩
    funext j
    change decide (j ∈ Finset.univ.filter _) = r.testBit ((a*j+b).val+13)
    rw [masks r hr]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply decide_eq_decide.mpr
    constructor
    · intro hn t ht
      obtain ⟨i,rfl⟩ := (geom a ha b).1 t
      exact fun inc => hn i (of_decide_eq_true ((h i).trans ht)) ((geom a ha b).2 i j |>.mpr inc)
    · intro hn i hi inc
      exact hn (a*i+b) ((h i).symm.trans (decide_eq_true hi)) ((geom a ha b).2 i j |>.mp inc)
  have check (r : ℕ) (hr : r ∈ good ++ bad) (a : Fin 13) (ha : a ∈ A) (b : Fin 13) :
      circuitFun 26 C (Fin.append (left r a b) (right r a b)) = r.testBit 26 ∧
      circuitFun 26 C (Fin.append (fun i => right r a b (-i)) (fun i => left r a b (-i))) = r.testBit 26 :=
    ⟨hc r hr a ha b false, hc r hr a ha b true⟩
  refine ⟨?_,?_,?_⟩
  · intro p l h
    obtain ⟨r,hr,a,ha,b,hp,hl⟩ := flags p l h
    have ep : vals {p} = left r a b := funext (by simpa [vals] using hp)
    have el : vals {l} = right r a b := funext (by simpa [vals] using hl)
    change circuitFun 26 C (Fin.append (vals {p}) (vals {l})) = true
    rw [ep,el,(check r (List.mem_append_left _ hr) a ha b).1,high.1 r hr]
  · intro S h
    obtain ⟨r,hr,a,ha,b,hp,hl⟩ := boundaries S h
    change circuitFun 26 C (Fin.append (vals S) (vals (avoid S))) = false
    rw [hp,hl,(check r (List.mem_append_right _ hr) a ha b).1,high.2 r hr]
  · intro S h
    let T := S.image (fun i : Fin 13 => -i)
    have ht : T.card ≤ 3 := (Finset.card_image_le).trans h
    have mem (i : Fin 13) : i ∈ T ↔ -i ∈ S := by
      simp only [T, Finset.mem_image]
      constructor
      · rintro ⟨j,hj,rfl⟩
        simpa only [neg_neg] using hj
      · intro hi
        exact ⟨-i,hi,neg_neg i⟩
    obtain ⟨r,hr,a,ha,b,hp,hl⟩ := boundaries T ht
    have ep : vals (avoid' S) = fun i => right r a b (-i) := by
      funext i
      rw [← hl]
      change decide (i ∈ Finset.univ.filter _) = decide (-i ∈ Finset.univ.filter _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply decide_eq_decide.mpr
      constructor
      · intro hn j hj hij
        exact hn (-j) ((mem j).mp hj) (by simpa only [neg_neg] using (dual j (-i)).mp hij)
      · intro hn j hj hij
        exact hn (-j) ((mem (-j)).mpr (by simpa only [neg_neg] using hj)) ((dual i j).mp hij)
    have el : vals S = fun i => left r a b (-i) := by
      funext i
      rw [← hp]
      change decide (i ∈ S) = decide (-i ∈ T)
      simp only [mem,neg_neg]
    change circuitFun 26 C (Fin.append (vals (avoid' S)) (vals S)) = false
    rw [ep,el,(check r (List.mem_append_right _ hr) a ha b).2,high.2 r hr]

theorem evalMono {C:Circuit} (hm:Monotone2 C) {x y:Fin 26→Bool}
  (xy:∀ k, x k=true → y k=true) (on:circuitFun 26 C x=true) : circuitFun 26 C y=true := by
  have hh : ∀ g∈C.gates, g.op=GateOp.and ∨ g.op=GateOp.or := fun g hg => (hm g hg).1
  have le : circuitFun 26 C x ≤ circuitFun 26 C y := by
    apply Mono.foldl_mono C.gates hh (List.ofFn x) (List.ofFn y) (by simp)
    intro i
    by_cases hi:i<26
    · simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,↓reduceDIte,Option.getD_some]
      cases e:x ⟨i,hi⟩
      · exact Bool.false_le _
      · rw [xy _ e]
    · have hx : (List.ofFn x).length ≤ i := by simp;omega
      have hy : (List.ofFn y).length ≤ i := by simp;omega
      rw [List.getD_eq_default _ _ hx,List.getD_eq_default _ _ hy]
  exact Bool.eq_true_of_true_le (on ▸ le)

theorem extending {P L P' L':A} (lp:P⊆P') (ll:L⊆L') (i:Fin 26)
    (h:inputs P L i=true): inputs P' L' i=true := by
  induction i using @Fin.addCases 13 13 with
  | left j =>
    simp only [inputs,Fin.append_left,decide_eq_true_eq] at h ⊢
    exact lp h
  | right j =>
    simp only [inputs,Fin.append_right,decide_eq_true_eq] at h ⊢
    exact ll h

theorem fromBoundary {C:Circuit} (hm:Monotone2 C) (bc:boundary C) : complete C := by
  intro x
  let P:A := Finset.univ.filter (fun p:V=>x (Fin.castAdd 13 p)=true)
  let L:A := Finset.univ.filter (fun l:V=>x (Fin.natAdd 13 l)=true)
  have hP (p:V) : p∈P ↔ x (Fin.castAdd 13 p)=true := by simp [P]
  have hL (l:V) : l∈L ↔ x (Fin.natAdd 13 l)=true := by simp [L]
  have hx:inputs P L=x := by
    funext i
    induction i using @Fin.addCases 13 13 with
    | left j => simp [inputs,P,Fin.append_left]
    | right j =>
      change Fin.append (fun i:V=>decide (i∈P)) (fun l:V=>decide (l∈L)) (Fin.natAdd 13 j) = x (Fin.natAdd 13 j)
      rw [Fin.append_right]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact hL j
  apply Bool.eq_iff_iff.mpr
  change circuitFun 26 C x=true ↔ decide (∃p l:V, I p l ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true)=true
  rw [decide_eq_true_eq]
  constructor
  · intro on
    by_contra noFlag
    have free (p:V) (hp:p∈P) (l:V) (hl:l∈L) : ¬I p l :=
      fun edge=>noFlag ⟨p,l,edge,(hP p).mp hp,(hL l).mp hl⟩
    have small := smallSide P L (fun p hp l hl => by
      simpa [I, List.mem_cons,List.not_mem_nil] using free p hp l hl)
    rw [←hx] at on
    rcases small with sl|sr
    · have inc : L⊆avoid P := fun l hl=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun p hp=>free p hp l hl⟩
      have bad := evalMono hm (extending (P':=P) (by exact fun _ h=>h) inc) on
      rw [bc.2.1 P sl] at bad
      contradiction
    · have inc : P⊆avoidR L := fun p hp=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun l hl=>free p hp l hl⟩
      have bad := evalMono hm (extending inc (L':=L) (by exact fun _ h=>h)) on
      rw [bc.2.2 L sr] at bad
      contradiction
  · rintro ⟨p,l,edge,hp,hl⟩
    rw [←hx]
    exact evalMono hm (extending (Finset.singleton_subset_iff.mpr ((hP p).mpr hp))
      (Finset.singleton_subset_iff.mpr ((hL l).mpr hl))) (bc.1 p l edge)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry67117057 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 67117057 a b q)=(67117057:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry67239937 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 67239937 a b q)=(67239937:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry67100672 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 67100672 a b q)=(67100672:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry25018369 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 25018369 a b q)=(25018369:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry7962627 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 7962627 a b q)=(7962627:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry24444933 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 24444933 a b q)=(24444933:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry7405575 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 7405575 a b q)=(7405575:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry6815755 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 6815755 a b q)=(6815755:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry23330829 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 23330829 a b q)=(23330829:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry5799955 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 5799955 a b q)=(5799955:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry22282261 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 22282261 a b q)=(22282261:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry21757977 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 21757977 a b q)=(21757977:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry19988517 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 19988517 a b q)=(19988517:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry19415081 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 19415081 a b q)=(19415081:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry6619269 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 6619269 a b q)=(6619269:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry2179233 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 2179233 a b q)=(2179233:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
theorem fullToTested (C:Circuit) (h:complete C): tested C := by
  intro r hr a ha b q
  rw [h]
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact geometry67117057 a ha b q
  · exact geometry67239937 a ha b q
  · exact geometry67100672 a ha b q
  · exact geometry25018369 a ha b q
  · exact geometry7962627 a ha b q
  · exact geometry24444933 a ha b q
  · exact geometry7405575 a ha b q
  · exact geometry6815755 a ha b q
  · exact geometry23330829 a ha b q
  · exact geometry5799955 a ha b q
  · exact geometry22282261 a ha b q
  · exact geometry21757977 a ha b q
  · exact geometry19988517 a ha b q
  · exact geometry19415081 a ha b q
  · exact geometry6619269 a ha b q
  · exact geometry2179233 a ha b q

theorem circuitEquivalence (C:Circuit) (hm:Monotone2 C) : tested C ↔ complete C := ⟨fun ht=>fromBoundary hm (toBoundary C ht),fullToTested C⟩

theorem exactEquivalence : (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.MetaComplexity.Monotone2 x1 ∧     x1.size ≤ (63 : ℕ) ∧       ∀ x2 ∈ [(67117057 : ℕ), (67239937 : ℕ), (67100672 : ℕ), (25018369 : ℕ), (7962627 : ℕ), (24444933 : ℕ), (7405575 : ℕ), (6815755 : ℕ), (23330829 : ℕ), (5799955 : ℕ), (22282261 : ℕ), (21757977 : ℕ), (19988517 : ℕ), (19415081 : ℕ), (6619269 : ℕ), (2179233 : ℕ)],         ∀ x4 ∈ [(1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))],           ∀ (x6 : Fin (13 : ℕ)) (x7 : Bool),             have x8 : Fin (13 : ℕ) → Bool := fun (x8 : Fin (13 : ℕ)) => x2.testBit ↑(x4 * x8 + x6);             have x9 : Fin (13 : ℕ) → Bool := fun (x9 : Fin (13 : ℕ)) => x2.testBit (↑(x4 * x9 + x6) + (13 : ℕ));             PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x1 (if x7 = Bool.true then Fin.append (fun (x10 : Fin (13 : ℕ)) => x9 (-x10)) fun (x10 : Fin (13 : ℕ)) => x8 (-x10) else Fin.append x8 x9) = x2.testBit (26 : ℕ)) ↔ (∃ C:Circuit, Monotone2 C ∧ C.size≤63 ∧ complete C) := by
  change (∃ C:Circuit, Monotone2 C ∧ C.size≤63 ∧ tested C) ↔ _
  constructor
  · rintro ⟨C,m,s,h⟩; exact ⟨C,m,s,(circuitEquivalence C m).mp h⟩
  · rintro ⟨C,m,s,h⟩; exact ⟨C,m,s,(circuitEquivalence C m).mpr h⟩
end PEqualNP.Outside.L_meta_18974
