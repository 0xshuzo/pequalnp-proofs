import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_776

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private inductive FTree (m : ℕ)
  | leaf (i : Fin m)
  | node (isAnd : Bool) (l r : FTree m)

private def FTree.eval {m : ℕ} (x : Fin m → Bool) : FTree m → Bool
  | .leaf i => x i
  | .node true l r => l.eval x && r.eval x
  | .node false l r => l.eval x || r.eval x

private def FTree.depth {m : ℕ} : FTree m → ℕ
  | .leaf _ => 0
  | .node _ l r => max l.depth r.depth + 1

private def FTree.numLeaves {m : ℕ} : FTree m → ℕ
  | .leaf _ => 1
  | .node _ l r => l.numLeaves + r.numLeaves

private lemma wires_getD_lt_foldl (gs : List Gate) (acc : List Bool) (i : ℕ) (hi : i < acc.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) acc).getD i false =
      acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [List.length_append]; omega

private lemma wires_gate_val (gs : List Gate) (acc : List Bool) (j : ℕ) (hj : j < gs.length) :
    (∀ a ∈ gs[j].inputs, a < acc.length + j) →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) acc).getD
      (acc.length + j) false =
      gs[j].op.eval (gs[j].inputs.map fun a =>
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) acc).getD a false) := by
  induction gs generalizing acc j with
  | nil => cases hj
  | cons g0 gs ih =>
      intro hlt
      cases j with
      | zero =>
          simp only [Nat.add_zero] at hlt ⊢
          simp only [List.foldl_cons, List.getElem_cons_zero]
          set v := g0.op.eval (g0.inputs.map fun k => acc.getD k false)
          have h1 : (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
              (acc ++ [v])).getD acc.length false = (acc ++ [v]).getD acc.length false :=
            wires_getD_lt_foldl gs (acc ++ [v]) acc.length (by rw [List.length_append]; simp)
          rw [h1]
          have h2 : (acc ++ [v]).getD acc.length false = v := by simp [List.getD_eq_getElem?_getD]
          rw [h2]; dsimp only [v]; congr 1
          refine List.map_congr_left (fun a ha => ?_)
          have ha_lt : a < acc.length := hlt a ha
          symm
          rw [wires_getD_lt_foldl gs (acc ++ [v]) a (by rw [List.length_append]; omega)]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ha_lt]
      | succ j =>
          simp only [List.foldl_cons, List.getElem_cons_succ]
          have hlen : (acc ++ [g0.op.eval (g0.inputs.map fun k => acc.getD k false)]).length + j =
              acc.length + (j + 1) := by rw [List.length_append, List.length_singleton]; omega
          rw [← hlen]
          exact ih (acc ++ [g0.op.eval (g0.inputs.map fun k => acc.getD k false)]) j
            (by simp only [List.length_cons] at hj; omega) (fun a ha => by rw [hlen]; exact hlt a ha)

private lemma depths_getD_lt_foldl (gs : List Gate) (acc : List ℕ) (i : ℕ) (hi : i < acc.length) :
    (gs.foldl (fun d g => d ++ [(g.inputs.map fun k => d.getD k 0).foldr max 0 + 1]) acc).getD i 0 =
      acc.getD i 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [List.length_append]; omega

private lemma depths_gate_val (gs : List Gate) (acc : List ℕ) (j : ℕ) (hj : j < gs.length) :
    (∀ a ∈ gs[j].inputs, a < acc.length + j) →
    (gs.foldl (fun d g => d ++ [(g.inputs.map fun k => d.getD k 0).foldr max 0 + 1]) acc).getD
      (acc.length + j) 0 =
      (gs[j].inputs.map fun a =>
        (gs.foldl (fun d g => d ++ [(g.inputs.map fun k => d.getD k 0).foldr max 0 + 1]) acc).getD a 0).foldr max 0 + 1 := by
  induction gs generalizing acc j with
  | nil => cases hj
  | cons g0 gs ih =>
      intro hlt
      cases j with
      | zero =>
          simp only [Nat.add_zero] at hlt ⊢
          simp only [List.foldl_cons, List.getElem_cons_zero]
          set v := (g0.inputs.map fun k => acc.getD k 0).foldr max 0 + 1
          have h1 : (gs.foldl (fun d g => d ++ [(g.inputs.map fun k => d.getD k 0).foldr max 0 + 1])
              (acc ++ [v])).getD acc.length 0 = (acc ++ [v]).getD acc.length 0 :=
            depths_getD_lt_foldl gs (acc ++ [v]) acc.length (by rw [List.length_append]; simp)
          rw [h1]
          have h2 : (acc ++ [v]).getD acc.length 0 = v := by simp [List.getD_eq_getElem?_getD]
          rw [h2]; dsimp only [v]; congr 2
          refine List.map_congr_left (fun a ha => ?_)
          have ha_lt : a < acc.length := hlt a ha
          symm
          rw [depths_getD_lt_foldl gs (acc ++ [v]) a (by rw [List.length_append]; omega)]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ha_lt]
      | succ j =>
          simp only [List.foldl_cons, List.getElem_cons_succ]
          have hlen : (acc ++ [(g0.inputs.map fun k => acc.getD k 0).foldr max 0 + 1]).length + j =
              acc.length + (j + 1) := by rw [List.length_append, List.length_singleton]; omega
          rw [← hlen]
          exact ih (acc ++ [(g0.inputs.map fun k => acc.getD k 0).foldr max 0 + 1]) j
            (by simp only [List.length_cons] at hj; omega) (fun a ha => by rw [hlen]; exact hlt a ha)

private def wireTree (m : ℕ) (ψ : Circuit)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ)) :
    (w : ℕ) → w < m + ψ.gates.length → FTree m
  | w, hw =>
      if h : w < m then .leaf ⟨w, h⟩
      else
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        let g := ψ.gates.get j
        have hlen : g.inputs.length = 2 := h2 g (List.get_mem ψ.gates j)
        let a := g.inputs[0]'(by omega)
        let b := g.inputs[1]'(by omega)
        have ha : a < w := by have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
        let isAnd : Bool := match g.op with | GateOp.and => true | _ => false
        .node isAnd (wireTree m ψ h2 hacyc a (by omega)) (wireTree m ψ h2 hacyc b (by omega))
termination_by w => w

private def wireUsed (m : ℕ) (ψ : Circuit)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ)) :
    (w : ℕ) → w < m + ψ.gates.length → Finset (Fin ψ.gates.length)
  | w, hw =>
      if h : w < m then ∅
      else
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        let g := ψ.gates.get j
        have hlen : g.inputs.length = 2 := h2 g (List.get_mem ψ.gates j)
        let a := g.inputs[0]'(by omega)
        let b := g.inputs[1]'(by omega)
        have ha : a < w := by have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
        insert j (wireUsed m ψ h2 hacyc a (by omega) ∪ wireUsed m ψ h2 hacyc b (by omega))
termination_by w => w

private lemma wireUsed_le (m : ℕ) (ψ : Circuit)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ)) :
    ∀ (w : ℕ) (hw : w < m + ψ.gates.length) (k : Fin ψ.gates.length),
      k ∈ wireUsed m ψ h2 hacyc w hw → m + (k : ℕ) ≤ w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw k hk
      rw [wireUsed] at hk
      by_cases hlt : w < m
      · rw [dif_pos hlt] at hk; exact (Finset.notMem_empty k hk).elim
      · rw [dif_neg hlt] at hk
        simp only [Finset.mem_insert, Finset.mem_union] at hk
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        have hlen : (ψ.gates.get j).inputs.length = 2 := h2 _ (List.get_mem ψ.gates j)
        let a := (ψ.gates.get j).inputs[0]'(by omega)
        let b := (ψ.gates.get j).inputs[1]'(by omega)
        have ha : a < w := by
          have := hacyc j a (List.getElem_mem (l := (ψ.gates.get j).inputs) (n := 0) (by omega))
          dsimp [j] at this; omega
        have hb : b < w := by
          have := hacyc j b (List.getElem_mem (l := (ψ.gates.get j).inputs) (n := 1) (by omega))
          dsimp [j] at this; omega
        rcases hk with rfl | hka | hkb
        · dsimp [j]; omega
        · have := ih a ha (by omega) k hka; omega
        · have := ih b hb (by omega) k hkb; omega

private lemma wireUsed_parent (m : ℕ) (ψ : Circuit)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ)) :
    ∀ (w : ℕ) (hw : w < m + ψ.gates.length) (k : Fin ψ.gates.length),
      k ∈ wireUsed m ψ h2 hacyc w hw → m + (k : ℕ) < w →
      ∃ p ∈ wireUsed m ψ h2 hacyc w hw,
        (k : ℕ) < (p : ℕ) ∧ m + (k : ℕ) ∈ (ψ.gates.get p).inputs := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw k hk hkw
      have hk' := hk
      rw [wireUsed] at hk'
      by_cases hlt : w < m
      · rw [dif_pos hlt] at hk'; exact (Finset.notMem_empty k hk').elim
      · rw [dif_neg hlt] at hk'
        simp only [Finset.mem_insert, Finset.mem_union] at hk'
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        have hlen : (ψ.gates.get j).inputs.length = 2 := h2 _ (List.get_mem ψ.gates j)
        let a := (ψ.gates.get j).inputs[0]'(by omega)
        let b := (ψ.gates.get j).inputs[1]'(by omega)
        have ha : a < w := by have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
        have hj_mem : j ∈ wireUsed m ψ h2 hacyc w hw := by
          rw [wireUsed, dif_neg hlt]; exact Finset.mem_insert_self j _
        have ha_sub : wireUsed m ψ h2 hacyc a (by omega) ⊆ wireUsed m ψ h2 hacyc w hw := by
          intro x hx; rw [wireUsed, dif_neg hlt]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
        have hb_sub : wireUsed m ψ h2 hacyc b (by omega) ⊆ wireUsed m ψ h2 hacyc w hw := by
          intro x hx; rw [wireUsed, dif_neg hlt]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
        rcases hk' with rfl | hka | hkb
        · dsimp [j] at hkw; omega
        · have hle := wireUsed_le m ψ h2 hacyc a (by omega) k hka
          by_cases heq : m + (k : ℕ) = a
          · refine ⟨j, hj_mem, by dsimp [j]; omega, ?_⟩; rw [heq]; exact List.getElem_mem _
          · rcases ih a ha (by omega) k hka (by omega) with ⟨p, hp, hkp, hpin⟩
            exact ⟨p, ha_sub hp, hkp, hpin⟩
        · have hle := wireUsed_le m ψ h2 hacyc b (by omega) k hkb
          by_cases heq : m + (k : ℕ) = b
          · refine ⟨j, hj_mem, by dsimp [j]; omega, ?_⟩; rw [heq]; exact List.getElem_mem _
          · rcases ih b hb (by omega) k hkb (by omega) with ⟨p, hp, hkp, hpin⟩
            exact ⟨p, hb_sub hp, hkp, hpin⟩

private lemma list_sum_count_ge_two {gs : List Gate} {v : ℕ}
    (p1 p2 : Fin gs.length) (hne : p1 ≠ p2)
    (h1 : v ∈ (gs.get p1).inputs) (h2 : v ∈ (gs.get p2).inputs) :
    2 ≤ (gs.map (fun g => g.inputs.count v)).sum := by
  have hsum : (gs.map (fun g => g.inputs.count v)).sum =
      ∑ i : Fin gs.length, (gs.get i).inputs.count v := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
  rw [hsum]
  have hc1 : 1 ≤ (gs.get p1).inputs.count v := List.count_pos_iff.mpr h1
  have hc2 : 1 ≤ (gs.get p2).inputs.count v := List.count_pos_iff.mpr h2
  have hpair : ∑ i ∈ ({p1, p2} : Finset (Fin gs.length)), (gs.get i).inputs.count v ≤
      ∑ i : Fin gs.length, (gs.get i).inputs.count v :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [Finset.sum_pair hne] at hpair; omega

private lemma wireTree_leaves_eq (m : ℕ) (ψ : Circuit)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ))
    (hfan : ∀ v : ℕ, m ≤ v → (ψ.gates.map (fun g => g.inputs.count v)).sum ≤ 1) :
    ∀ (w : ℕ) (hw : w < m + ψ.gates.length),
      (wireTree m ψ h2 hacyc w hw).numLeaves = (wireUsed m ψ h2 hacyc w hw).card + 1 := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw
      rw [wireTree, wireUsed]
      by_cases hlt : w < m
      · rw [dif_pos hlt, dif_pos hlt]; rfl
      · rw [dif_neg hlt, dif_neg hlt]
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        have hlen : (ψ.gates.get j).inputs.length = 2 := h2 _ (List.get_mem ψ.gates j)
        let a := (ψ.gates.get j).inputs[0]'(by omega)
        let b := (ψ.gates.get j).inputs[1]'(by omega)
        have ha : a < w := by have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
        let Ua := wireUsed m ψ h2 hacyc a (by omega)
        let Ub := wireUsed m ψ h2 hacyc b (by omega)
        have hj_not_mem : j ∉ Ua ∪ Ub := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2'
          · have := wireUsed_le m ψ h2 hacyc a (by omega) j h1; dsimp [j] at this; omega
          · have := wireUsed_le m ψ h2 hacyc b (by omega) j h2'; dsimp [j] at this; omega
        have hdisj : Disjoint Ua Ub := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          by_contra hne
          have hnon : (Ua ∩ Ub).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
          let k := (Ua ∩ Ub).max' hnon
          have hk_mem : k ∈ Ua ∩ Ub := Finset.max'_mem _ hnon
          have hka : k ∈ Ua := (Finset.mem_inter.mp hk_mem).1
          have hkb : k ∈ Ub := (Finset.mem_inter.mp hk_mem).2
          have hle_a := wireUsed_le m ψ h2 hacyc a (by omega) k hka
          have hle_b := wireUsed_le m ψ h2 hacyc b (by omega) k hkb
          have hfan_k := hfan (m + (k : ℕ)) (by omega)
          by_cases ha_eq : m + (k : ℕ) = a
          · by_cases hb_eq : m + (k : ℕ) = b
            · have hinputs : (ψ.gates.get j).inputs = [a, b] := by
                apply List.ext_getElem
                · simpa using hlen
                · intro idx hidx _
                  have hidx2 : idx < 2 := by omega
                  interval_cases idx <;> rfl
              have hcnt : (ψ.gates.get j).inputs.count (m + (k : ℕ)) = 2 := by
                rw [hinputs, ← ha_eq, ← hb_eq]; simp
              have hge : 2 ≤ (ψ.gates.map (fun g => g.inputs.count (m + (k : ℕ)))).sum := by
                have hmem : (ψ.gates.get j).inputs.count (m + (k : ℕ)) ∈
                    ψ.gates.map (fun g => g.inputs.count (m + (k : ℕ))) :=
                  List.mem_map.mpr ⟨ψ.gates.get j, List.get_mem ψ.gates j, rfl⟩
                have := List.le_sum_of_mem hmem; omega
              omega
            · rcases wireUsed_parent m ψ h2 hacyc b (by omega) k hkb (by omega) with ⟨p, hp, _, hpin⟩
              have hpne : p ≠ j := by
                intro heq; subst heq; have := wireUsed_le m ψ h2 hacyc b (by omega) j hp; dsimp [j] at this; omega
              have hj_in : m + (k : ℕ) ∈ (ψ.gates.get j).inputs := by rw [ha_eq]; exact List.getElem_mem _
              have := list_sum_count_ge_two p j hpne hpin hj_in; omega
          · by_cases hb_eq : m + (k : ℕ) = b
            · rcases wireUsed_parent m ψ h2 hacyc a (by omega) k hka (by omega) with ⟨p, hp, _, hpin⟩
              have hpne : p ≠ j := by
                intro heq; subst heq; have := wireUsed_le m ψ h2 hacyc a (by omega) j hp; dsimp [j] at this; omega
              have hj_in : m + (k : ℕ) ∈ (ψ.gates.get j).inputs := by rw [hb_eq]; exact List.getElem_mem _
              have := list_sum_count_ge_two p j hpne hpin hj_in; omega
            · rcases wireUsed_parent m ψ h2 hacyc a (by omega) k hka (by omega) with ⟨p1, hp1, hkp1, hp1in⟩
              rcases wireUsed_parent m ψ h2 hacyc b (by omega) k hkb (by omega) with ⟨p2, hp2, hkp2, hp2in⟩
              have hpne : p1 ≠ p2 := by
                intro heq; subst heq
                have hle := Finset.le_max' (Ua ∩ Ub) p1 (Finset.mem_inter.mpr ⟨hp1, hp2⟩)
                have : (p1 : ℕ) ≤ (k : ℕ) := hle; omega
              have := list_sum_count_ge_two p1 p2 hpne hp1in hp2in; omega
        simp only [FTree.numLeaves]
        rw [ih a ha (by omega), ih b hb (by omega),
          Finset.card_insert_of_notMem hj_not_mem, Finset.card_union_of_disjoint hdisj]
        change (Ua.card + 1) + (Ub.card + 1) = Ua.card + Ub.card + 1 + 1; omega

private lemma wireTree_eval (m : ℕ) (ψ : Circuit) (hM : Monotone2 ψ)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ))
    (x : Fin m → Bool) :
    ∀ (w : ℕ) (hw : w < m + ψ.gates.length),
      (wireTree m ψ h2 hacyc w hw).eval x = (ψ.wires (List.ofFn x)).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw
      rw [wireTree]
      by_cases hlt : w < m
      · rw [dif_pos hlt]; simp only [FTree.eval, Circuit.wires]
        rw [wires_getD_lt_foldl ψ.gates (List.ofFn x) w (by simp [hlt])]
        simp [List.getD_eq_getElem?_getD, hlt]
      · rw [dif_neg hlt]
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        have hlen : (ψ.gates.get j).inputs.length = 2 := h2 _ (List.get_mem ψ.gates j)
        let a := (ψ.gates.get j).inputs[0]'(by omega)
        let b := (ψ.gates.get j).inputs[1]'(by omega)
        have ha : a < w := by have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
        have hval := wires_gate_val ψ.gates (List.ofFn x) (w - m) (by omega) (by
          intro u hu; have := hacyc j u (by simpa [j] using hu); rw [List.length_ofFn]; dsimp [j] at this; exact this)
        have hw_eq : (List.ofFn x).length + (w - m) = w := by rw [List.length_ofFn]; omega
        rw [hw_eq] at hval; rw [Circuit.wires, hval]
        have hinputs : ψ.gates[w - m].inputs = [a, b] := by
          have hget : ψ.gates[w - m] = ψ.gates.get j := rfl; rw [hget]
          apply List.ext_getElem
          · simpa using hlen
          · intro idx hidx _
            have hidx2 : idx < 2 := by omega
            interval_cases idx <;> rfl
        rw [hinputs]
        have hop := (hM (ψ.gates.get j) (List.get_mem ψ.gates j)).1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
        have hget : ψ.gates[w - m] = ψ.gates.get j := rfl; rw [hget]
        change (FTree.node (match (ψ.gates.get j).op with | GateOp.and => true | _ => false)
          (wireTree m ψ h2 hacyc a (by omega)) (wireTree m ψ h2 hacyc b (by omega))).eval x = _
        rcases hop with hop_and | hop_or
        · simp only [hop_and, FTree.eval, List.map_cons, List.map_nil, GateOp.eval,
            List.all_cons, List.all_nil, id_eq, Bool.and_true]
          rw [ih a ha (by omega), ih b hb (by omega)]; rfl
        · simp only [hop_or, FTree.eval, List.map_cons, List.map_nil, GateOp.eval,
            List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [ih a ha (by omega), ih b hb (by omega)]; rfl

private lemma wireTree_depth (m : ℕ) (ψ : Circuit)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ)) :
    ∀ (w : ℕ) (hw : w < m + ψ.gates.length),
      (wireTree m ψ h2 hacyc w hw).depth = (ψ.depths m).getD w 0 := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw
      rw [wireTree]
      by_cases hlt : w < m
      · rw [dif_pos hlt]; simp only [FTree.depth, Circuit.depths]
        rw [depths_getD_lt_foldl ψ.gates (List.replicate m 0) w (by simp [hlt])]
        simp [List.getD_eq_getElem?_getD, hlt]
      · rw [dif_neg hlt]
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        have hlen : (ψ.gates.get j).inputs.length = 2 := h2 _ (List.get_mem ψ.gates j)
        let a := (ψ.gates.get j).inputs[0]'(by omega)
        let b := (ψ.gates.get j).inputs[1]'(by omega)
        have ha : a < w := by have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
        have hval := depths_gate_val ψ.gates (List.replicate m 0) (w - m) (by omega) (by
          intro u hu; have := hacyc j u (by simpa [j] using hu); rw [List.length_replicate]; dsimp [j] at this; exact this)
        have hw_eq : (List.replicate m 0).length + (w - m) = w := by rw [List.length_replicate]; omega
        rw [hw_eq] at hval; rw [Circuit.depths, hval]
        have hinputs : ψ.gates[w - m].inputs = [a, b] := by
          have hget : ψ.gates[w - m] = ψ.gates.get j := rfl; rw [hget]
          apply List.ext_getElem
          · simpa using hlen
          · intro idx hidx _
            have hidx2 : idx < 2 := by omega
            interval_cases idx <;> rfl
        rw [hinputs]
        change (FTree.node (match (ψ.gates.get j).op with | GateOp.and => true | _ => false)
          (wireTree m ψ h2 hacyc a (by omega)) (wireTree m ψ h2 hacyc b (by omega))).depth = _
        simp only [FTree.depth, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.max_zero]
        rw [ih a ha (by omega), ih b hb (by omega)]; rfl

private def IsProtocol {α β : Type*} {d : ℕ} (τ : α → β → Fin d → Bool) : Prop :=
  ∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y', (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) → τ x y t = τ x y' t) ∨
    (∀ x x' y, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) → τ x y t = τ x' y t)

private lemma isProtocol_alice {α β : Type*} {d : ℕ} (f : α → Fin d → Bool) :
    IsProtocol (fun x (_ : β) => f x) := fun _ _ => Or.inl (fun _ _ _ _ _ => rfl)

private lemma isProtocol_bob {α β : Type*} {d : ℕ} (g : β → Fin d → Bool) :
    IsProtocol (fun (_ : α) y => g y) := fun _ _ => Or.inr (fun _ _ _ _ _ => rfl)

private lemma isProtocol_swap {α β : Type*} {d : ℕ} {τ : α → β → Fin d → Bool}
    (h : IsProtocol τ) : IsProtocol (fun y x => τ x y) := by
  intro t w
  rcases h t w with hA | hB
  · exact Or.inr (fun x x' y h1 h2 => hA y x x' h1 h2)
  · exact Or.inl (fun x y y' h1 h2 => hB y y' x h1 h2)

private lemma isProtocol_pullback {α β α' β' : Type*} {d : ℕ}
    {τ : α' → β' → Fin d → Bool} (h : IsProtocol τ) (fa : α → α') (fb : β → β') :
    IsProtocol (fun x y => τ (fa x) (fb y)) := by
  intro t w
  rcases h t w with hA | hB
  · exact Or.inl (fun x y y' h1 h2 => hA (fa x) (fb y) (fb y') h1 h2)
  · exact Or.inr (fun x x' y h1 h2 => hB (fa x) (fa x') (fb y) h1 h2)

private def seqProt {α β : Type*} {d1 d2 : ℕ}
    (τ1 : α → β → Fin d1 → Bool)
    (τ2 : (Fin d1 → Bool) → α → β → Fin d2 → Bool) : α → β → Fin (d1 + d2) → Bool :=
  fun x y t =>
    if h : (t : ℕ) < d1 then τ1 x y ⟨(t : ℕ), h⟩
    else τ2 (τ1 x y) x y ⟨(t : ℕ) - d1, by omega⟩

private def fstBits {d1 d2 : ℕ} (s : Fin (d1 + d2) → Bool) : Fin d1 → Bool :=
  fun u => s ⟨(u : ℕ), by omega⟩

private def sndBits {d1 d2 : ℕ} (s : Fin (d1 + d2) → Bool) : Fin d2 → Bool :=
  fun u => s ⟨d1 + (u : ℕ), by omega⟩

private lemma fstBits_seqProt {α β : Type*} {d1 d2 : ℕ}
    (τ1 : α → β → Fin d1 → Bool) (τ2 : (Fin d1 → Bool) → α → β → Fin d2 → Bool) (x : α) (y : β) :
    fstBits (seqProt τ1 τ2 x y) = τ1 x y := by
  funext u; simp [fstBits, seqProt, u.isLt]

private lemma sndBits_seqProt {α β : Type*} {d1 d2 : ℕ}
    (τ1 : α → β → Fin d1 → Bool) (τ2 : (Fin d1 → Bool) → α → β → Fin d2 → Bool) (x : α) (y : β) :
    sndBits (seqProt τ1 τ2 x y) = τ2 (τ1 x y) x y := by
  funext u
  have hnot : ¬ (d1 + (u : ℕ) < d1) := by omega
  simp [sndBits, seqProt, dif_neg hnot]

private lemma isProtocol_seq {α β : Type*} {d1 d2 : ℕ}
    {τ1 : α → β → Fin d1 → Bool} {τ2 : (Fin d1 → Bool) → α → β → Fin d2 → Bool}
    (h1 : IsProtocol τ1) (h2 : ∀ s, IsProtocol (τ2 s)) :
    IsProtocol (seqProt τ1 τ2) := by
  intro t w
  by_cases ht : (t : ℕ) < d1
  · let t1 : Fin d1 := ⟨(t : ℕ), ht⟩
    let w1 : Fin d1 → Bool := fstBits w
    rcases h1 t1 w1 with hA | hB
    · left
      intro x y y' hp1 hp2
      simp only [seqProt, dif_pos ht]
      apply hA x y y'
      · intro u hu
        have := hp1 ⟨(u : ℕ), by omega⟩ (by show (u : ℕ) < (t : ℕ); exact hu)
        simpa [seqProt, u.isLt, w1, fstBits] using this
      · intro u hu
        have := hp2 ⟨(u : ℕ), by omega⟩ (by show (u : ℕ) < (t : ℕ); exact hu)
        simpa [seqProt, u.isLt, w1, fstBits] using this
    · right
      intro x x' y hp1 hp2
      simp only [seqProt, dif_pos ht]
      apply hB x x' y
      · intro u hu
        have := hp1 ⟨(u : ℕ), by omega⟩ (by show (u : ℕ) < (t : ℕ); exact hu)
        simpa [seqProt, u.isLt, w1, fstBits] using this
      · intro u hu
        have := hp2 ⟨(u : ℕ), by omega⟩ (by show (u : ℕ) < (t : ℕ); exact hu)
        simpa [seqProt, u.isLt, w1, fstBits] using this
  · let s : Fin d1 → Bool := fstBits w
    let t2 : Fin d2 := ⟨(t : ℕ) - d1, by omega⟩
    let w2 : Fin d2 → Bool := sndBits w
    have hpref : ∀ x y, (∀ u < t, seqProt τ1 τ2 x y u = w u) →
        τ1 x y = s ∧ ∀ u < t2, τ2 s x y u = w2 u := by
      intro x y hp
      have hs : τ1 x y = s := by
        funext u
        have hlt : (⟨(u : ℕ), by omega⟩ : Fin (d1 + d2)) < t := by
          show (u : ℕ) < (t : ℕ); omega
        have := hp ⟨(u : ℕ), by omega⟩ hlt
        simpa [seqProt, u.isLt, s, fstBits] using this
      refine ⟨hs, fun u hu => ?_⟩
      have hlt : (⟨d1 + (u : ℕ), by omega⟩ : Fin (d1 + d2)) < t := by
        show d1 + (u : ℕ) < (t : ℕ)
        have : (u : ℕ) < (t2 : ℕ) := hu; dsimp [t2] at this; omega
      have hnot : ¬ (d1 + (u : ℕ) < d1) := by omega
      have := hp ⟨d1 + (u : ℕ), by omega⟩ hlt
      simp only [seqProt, dif_neg hnot, Nat.add_sub_cancel_left, hs] at this
      exact this
    rcases h2 s t2 w2 with hA | hB
    · left
      intro x y y' hp1 hp2
      rcases hpref x y hp1 with ⟨hs1, hq1⟩
      rcases hpref x y' hp2 with ⟨hs2, hq2⟩
      simp only [seqProt, dif_neg ht, hs1, hs2]
      exact hA x y y' hq1 hq2
    · right
      intro x x' y hp1 hp2
      rcases hpref x y hp1 with ⟨hs1, hq1⟩
      rcases hpref x' y hp2 with ⟨hs2, hq2⟩
      simp only [seqProt, dif_neg ht, hs1, hs2]
      exact hB x x' y hq1 hq2

private lemma card_image_seqProt {α β : Type*} [DecidableEq α] [DecidableEq β]
    {d1 d2 : ℕ} (P : Finset (α × β))
    (τ1 : α → β → Fin d1 → Bool) (τ2 : (Fin d1 → Bool) → α → β → Fin d2 → Bool)
    (M : ℕ)
    (hM : ∀ s ∈ P.image (fun p => τ1 p.1 p.2),
      ((P.filter (fun p => τ1 p.1 p.2 = s)).image (fun p => τ2 s p.1 p.2)).card ≤ M) :
    (P.image (fun p => seqProt τ1 τ2 p.1 p.2)).card ≤
      (P.image (fun p => τ1 p.1 p.2)).card * M := by
  classical
  let S1 := P.image (fun p => τ1 p.1 p.2)
  let pairImg := S1.biUnion (fun s =>
    ((P.filter (fun p => τ1 p.1 p.2 = s)).image (fun p => τ2 s p.1 p.2)).image (fun s2 => (s, s2)))
  have hcard_le : (P.image (fun p => seqProt τ1 τ2 p.1 p.2)).card ≤ pairImg.card := by
    have hinj : Set.InjOn (fun t : Fin (d1 + d2) → Bool => (fstBits t, sndBits t))
        (P.image (fun p => seqProt τ1 τ2 p.1 p.2) : Set _) := by
      intro t1 _ t2 _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext i
      by_cases hi : (i : ℕ) < d1
      · have := congrFun h1 ⟨(i : ℕ), hi⟩; simpa [fstBits] using this
      · have := congrFun h2 ⟨(i : ℕ) - d1, by omega⟩
        have hidx : d1 + ((i : ℕ) - d1) = (i : ℕ) := by omega
        simpa [sndBits, hidx] using this
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card (fun pr hpr => ?_)
    rcases Finset.mem_image.mp hpr with ⟨t, ht, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
    rw [fstBits_seqProt, sndBits_seqProt]
    refine Finset.mem_biUnion.mpr ⟨τ1 p.1 p.2, Finset.mem_image_of_mem _ hp, ?_⟩
    exact Finset.mem_image.mpr ⟨τ2 (τ1 p.1 p.2) p.1 p.2,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, rfl⟩), rfl⟩
  have hbi : pairImg.card ≤ S1.card * M := by
    calc pairImg.card
        ≤ ∑ s ∈ S1, (((P.filter (fun p => τ1 p.1 p.2 = s)).image (fun p => τ2 s p.1 p.2)).image
            (fun s2 => (s, s2))).card := Finset.card_biUnion_le
      _ ≤ ∑ s ∈ S1, ((P.filter (fun p => τ1 p.1 p.2 = s)).image (fun p => τ2 s p.1 p.2)).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _s ∈ S1, M := Finset.sum_le_sum (fun s hs => hM s hs)
      _ = S1.card * M := by rw [Finset.sum_const, smul_eq_mul]
  exact hcard_le.trans hbi

private lemma card_image_seqProt_pow {α β : Type*} [DecidableEq α] [DecidableEq β]
    {d1 d2 : ℕ} (P : Finset (α × β))
    (τ1 : α → β → Fin d1 → Bool) (τ2 : (Fin d1 → Bool) → α → β → Fin d2 → Bool) :
    (P.image (fun p => seqProt τ1 τ2 p.1 p.2)).card ≤
      (P.image (fun p => τ1 p.1 p.2)).card * 2 ^ d2 := by
  apply card_image_seqProt
  intro s _
  calc ((P.filter (fun p => τ1 p.1 p.2 = s)).image (fun p => τ2 s p.1 p.2)).card
      ≤ (Finset.univ : Finset (Fin d2 → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ d2 := by simp [Fintype.card_pi, Fintype.card_bool]

private lemma ftree_to_protocol {m : ℕ} (t : FTree m) :
    ∃ (τ : (Fin m → Bool) → (Fin m → Bool) → Fin t.depth → Bool) (o : (Fin t.depth → Bool) → Fin m),
      IsProtocol τ ∧
      (∀ x y : Fin m → Bool, t.eval x = true → t.eval y = false →
        x (o (τ x y)) = true ∧ y (o (τ x y)) = false) ∧
      ∀ P : Finset ((Fin m → Bool) × (Fin m → Bool)),
        (∀ p ∈ P, t.eval p.1 = true ∧ t.eval p.2 = false) →
        (P.image (fun p => τ p.1 p.2)).card ≤ t.numLeaves := by
  classical
  induction t with
  | leaf i =>
      refine ⟨fun _ _ => Fin.elim0, fun _ => i, fun t0 => Fin.elim0 t0, ?_, ?_⟩
      · intro x y hx hy; exact ⟨hx, hy⟩
      · intro P _
        have hsub : P.image (fun _ => (Fin.elim0 : Fin 0 → Bool)) ⊆ {Fin.elim0} := by
          intro s hs; rcases Finset.mem_image.mp hs with ⟨_, _, rfl⟩; exact Finset.mem_singleton_self _
        exact (Finset.card_le_card hsub).trans (by simp [FTree.numLeaves])
  | node isAnd l r ihl ihr =>
      rcases ihl with ⟨τl, ol, hprotl, hcorrl, hcardl⟩
      rcases ihr with ⟨τr, or_, hprotr, hcorrr, hcardr⟩
      let dm := max l.depth r.depth
      let padL : (Fin l.depth → Bool) → Fin dm → Bool := fun s k =>
        if h : (k : ℕ) < l.depth then s ⟨(k : ℕ), h⟩ else false
      let padR : (Fin r.depth → Bool) → Fin dm → Bool := fun s k =>
        if h : (k : ℕ) < r.depth then s ⟨(k : ℕ), h⟩ else false
      let unpadL : (Fin dm → Bool) → Fin l.depth → Bool := fun s k => s ⟨(k : ℕ), by omega⟩
      let unpadR : (Fin dm → Bool) → Fin r.depth → Bool := fun s k => s ⟨(k : ℕ), by omega⟩
      have hunpadL : ∀ s, unpadL (padL s) = s := fun s => by funext k; simp [unpadL, padL, k.isLt]
      have hunpadR : ∀ s, unpadR (padR s) = s := fun s => by funext k; simp [unpadR, padR, k.isLt]
      let τ1 : (Fin m → Bool) → (Fin m → Bool) → Fin 1 → Bool :=
        if isAnd then fun _ y _ => l.eval y else fun x _ _ => !(l.eval x)
      let τ2 : (Fin 1 → Bool) → (Fin m → Bool) → (Fin m → Bool) → Fin dm → Bool := fun b x y =>
        if b 0 = false then padL (τl x y) else padR (τr x y)
      have hprot1 : IsProtocol τ1 := by
        cases isAnd
        · exact isProtocol_alice _
        · exact isProtocol_bob _
      have hprot2 : ∀ b, IsProtocol (τ2 b) := by
        intro b
        by_cases hb : b 0 = false
        · intro t0 w
          simp only [τ2, if_pos hb]
          by_cases ht : (t0 : ℕ) < l.depth
          · rcases hprotl ⟨(t0 : ℕ), ht⟩ (fun u => w ⟨(u : ℕ), by omega⟩) with hA | hB
            · left; intro x y y' h1 h2; simp only [padL, dif_pos ht]
              apply hA x y y'
              · intro u hu; have := h1 ⟨(u : ℕ), by omega⟩ (by show (u : ℕ) < (t0 : ℕ); exact hu)
                simpa [padL, u.isLt] using this
              · intro u hu; have := h2 ⟨(u : ℕ), by omega⟩ (by show (u : ℕ) < (t0 : ℕ); exact hu)
                simpa [padL, u.isLt] using this
            · right; intro x x' y h1 h2; simp only [padL, dif_pos ht]
              apply hB x x' y
              · intro u hu; have := h1 ⟨(u : ℕ), by omega⟩ (by show (u : ℕ) < (t0 : ℕ); exact hu)
                simpa [padL, u.isLt] using this
              · intro u hu; have := h2 ⟨(u : ℕ), by omega⟩ (by show (u : ℕ) < (t0 : ℕ); exact hu)
                simpa [padL, u.isLt] using this
          · left; intro _ _ _ _ _; simp [padL, dif_neg ht]
        · intro t0 w
          simp only [τ2, if_neg hb]
          by_cases ht : (t0 : ℕ) < r.depth
          · rcases hprotr ⟨(t0 : ℕ), ht⟩ (fun u => w ⟨(u : ℕ), by omega⟩) with hA | hB
            · left; intro x y y' h1 h2; simp only [padR, dif_pos ht]
              apply hA x y y'
              · intro u hu; have := h1 ⟨(u : ℕ), by omega⟩ (by show (u : ℕ) < (t0 : ℕ); exact hu)
                simpa [padR, u.isLt] using this
              · intro u hu; have := h2 ⟨(u : ℕ), by omega⟩ (by show (u : ℕ) < (t0 : ℕ); exact hu)
                simpa [padR, u.isLt] using this
            · right; intro x x' y h1 h2; simp only [padR, dif_pos ht]
              apply hB x x' y
              · intro u hu; have := h1 ⟨(u : ℕ), by omega⟩ (by show (u : ℕ) < (t0 : ℕ); exact hu)
                simpa [padR, u.isLt] using this
              · intro u hu; have := h2 ⟨(u : ℕ), by omega⟩ (by show (u : ℕ) < (t0 : ℕ); exact hu)
                simpa [padR, u.isLt] using this
          · left; intro _ _ _ _ _; simp [padR, dif_neg ht]
      let e : Fin (1 + dm) ≃ Fin (FTree.node isAnd l r).depth :=
        finCongr (by simp [FTree.depth, dm]; omega)
      let τ : (Fin m → Bool) → (Fin m → Bool) → Fin (FTree.node isAnd l r).depth → Bool :=
        fun x y t0 => seqProt τ1 τ2 x y (e.symm t0)
      let o : (Fin (FTree.node isAnd l r).depth → Bool) → Fin m := fun s =>
        let s' := fun u => s (e u)
        if fstBits s' 0 = false then ol (unpadL (sndBits s')) else or_ (unpadR (sndBits s'))
      refine ⟨τ, o, ?_, ?_, ?_⟩
      · intro t0 w
        have hseq := isProtocol_seq hprot1 hprot2 (e.symm t0) (fun u => w (e u))
        have hlt_iff : ∀ (u : Fin (1 + dm)), u < e.symm t0 ↔ e u < t0 := by
          intro u; simp [e, Fin.lt_def]
        rcases hseq with hA | hB
        · left; intro x y y' hp1 hp2
          exact hA x y y' (fun u hu => hp1 (e u) ((hlt_iff u).mp hu))
            (fun u hu => hp2 (e u) ((hlt_iff u).mp hu))
        · right; intro x x' y hp1 hp2
          exact hB x x' y (fun u hu => hp1 (e u) ((hlt_iff u).mp hu))
            (fun u hu => hp2 (e u) ((hlt_iff u).mp hu))
      · intro x y hx hy
        have hs' : (fun u => τ x y (e u)) = seqProt τ1 τ2 x y := by funext u; simp [τ]
        simp only [o, hs', fstBits_seqProt, sndBits_seqProt]
        cases isAnd
        · simp only [FTree.eval, Bool.or_eq_true, Bool.or_eq_false_iff] at hx hy
          simp only [τ1, Bool.false_eq_true, ↓reduceIte]
          by_cases hlx : l.eval x = true
          · simp only [hlx, Bool.not_true, ↓reduceIte, τ2, hunpadL]; exact hcorrl x y hlx hy.1
          · have hlxf : l.eval x = false := by cases h : l.eval x <;> simp_all
            have hrx : r.eval x = true := by rcases hx with h | h <;> simp_all
            simp only [hlxf, Bool.not_false, Bool.true_eq_false, ↓reduceIte, τ2, hunpadR]
            exact hcorrr x y hrx hy.2
        · simp only [FTree.eval, Bool.and_eq_true, Bool.and_eq_false_iff] at hx hy
          simp only [τ1, ↓reduceIte]
          by_cases hly : l.eval y = false
          · simp only [hly, ↓reduceIte, τ2, hunpadL]; exact hcorrl x y hx.1 hly
          · have hlyt : l.eval y = true := by cases h : l.eval y <;> simp_all
            have hry : r.eval y = false := by rcases hy with h | h <;> simp_all
            simp only [hlyt, Bool.true_eq_false, ↓reduceIte, τ2, hunpadR]
            exact hcorrr x y hx.2 hry
      · intro P hP
        let P0 := P.filter (fun p => τ1 p.1 p.2 0 = false)
        let P1 := P.filter (fun p => τ1 p.1 p.2 0 = true)
        have hP_sub : P.image (fun p => τ p.1 p.2) ⊆
            (P0.image (fun p => τl p.1 p.2)).image (fun sl t0 =>
              seqProt (fun (_ : Unit) (_ : Unit) _ => false) (fun _ _ _ => padL sl) () () (e.symm t0)) ∪
            (P1.image (fun p => τr p.1 p.2)).image (fun sr t0 =>
              seqProt (fun (_ : Unit) (_ : Unit) _ => true) (fun _ _ _ => padR sr) () () (e.symm t0)) := by
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
          cases hb : τ1 p.1 p.2 0
          · apply Finset.mem_union_left
            refine Finset.mem_image.mpr ⟨τl p.1 p.2, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hb⟩), ?_⟩
            funext t0; simp only [τ, seqProt]
            split_ifs with hlt
            · have : (⟨(e.symm t0 : ℕ), hlt⟩ : Fin 1) = 0 := Subsingleton.elim _ _
              rw [this, hb]
            · simp [τ2, hb]
          · apply Finset.mem_union_right
            refine Finset.mem_image.mpr ⟨τr p.1 p.2, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hb⟩), ?_⟩
            funext t0; simp only [τ, seqProt]
            split_ifs with hlt
            · have : (⟨(e.symm t0 : ℕ), hlt⟩ : Fin 1) = 0 := Subsingleton.elim _ _
              rw [this, hb]
            · simp [τ2, hb]
        have hP0 : ∀ p ∈ P0, l.eval p.1 = true ∧ l.eval p.2 = false := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpP, hb⟩
          rcases hP p hpP with ⟨h1, h2⟩
          cases isAnd
          · simp only [τ1, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false'] at hb
            simp only [FTree.eval, Bool.or_eq_false_iff] at h2
            exact ⟨hb, h2.1⟩
          · simp only [τ1, ↓reduceIte] at hb
            simp only [FTree.eval, Bool.and_eq_true] at h1
            exact ⟨h1.1, hb⟩
        have hP1 : ∀ p ∈ P1, r.eval p.1 = true ∧ r.eval p.2 = false := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpP, hb⟩
          rcases hP p hpP with ⟨h1, h2⟩
          cases isAnd
          · simp only [τ1, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hb
            simp only [FTree.eval, Bool.or_eq_true, Bool.or_eq_false_iff] at h1 h2
            exact ⟨by rcases h1 with h | h <;> simp_all, h2.2⟩
          · simp only [τ1, ↓reduceIte] at hb
            simp only [FTree.eval, Bool.and_eq_true, Bool.and_eq_false_iff] at h1 h2
            exact ⟨h1.2, by rcases h2 with h | h <;> simp_all⟩
        calc (P.image (fun p => τ p.1 p.2)).card
            ≤ _ := Finset.card_le_card hP_sub
          _ ≤ _ + _ := Finset.card_union_le _ _
          _ ≤ (P0.image (fun p => τl p.1 p.2)).card + (P1.image (fun p => τr p.1 p.2)).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ ≤ l.numLeaves + r.numLeaves := Nat.add_le_add (hcardl P0 hP0) (hcardr P1 hP1)
          _ = (FTree.node isAnd l r).numLeaves := rfl

private def toBits (m v : ℕ) : Fin m → Bool := fun j => v.testBit j.val

private def fromBits (m : ℕ) (s : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if s j then 2 ^ j.val else 0

private lemma fromBits_toBits : ∀ (m v : ℕ), v < 2 ^ m → fromBits m (toBits m v) = v := by
  intro m
  induction m with
  | zero => intro v hv; simp [fromBits]; omega
  | succ m ih =>
      intro v hv
      unfold fromBits toBits
      rw [Fin.sum_univ_succ]
      have hhalf : v / 2 < 2 ^ m := by rw [pow_succ'] at hv; omega
      have hih := ih (v / 2) hhalf
      have hsum : ∑ i : Fin m, (if v.testBit (i.succ : ℕ) = true then 2 ^ (i.succ : ℕ) else 0) =
          2 * fromBits m (toBits m (v / 2)) := by
        unfold fromBits toBits
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hbit : v.testBit (i.val + 1) = (v / 2).testBit i.val := by
          rw [Nat.testBit_succ]
        rw [Fin.val_succ, hbit, pow_succ']
        by_cases h : (v / 2).testBit i.val = true
        · simp [h]
        · simp [h]
      rw [hsum, hih]
      have h0 : v.testBit 0 = decide (v % 2 = 1) := by
        simp [Nat.testBit_zero]
      rw [Fin.val_zero, pow_zero, h0]
      by_cases hmod : v % 2 = 1
      · simp [hmod]; omega
      · simp [hmod]; omega

private def wtRange {n : ℕ} (x : Fin n → Bool) (lo hi : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < hi ∧ x i = true)).card

private lemma wtRange_split {n : ℕ} (x : Fin n → Bool) (lo mid hi : ℕ)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    wtRange x lo hi = wtRange x lo mid + wtRange x mid hi := by
  unfold wtRange
  have hun : Finset.univ.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < hi ∧ x i = true) =
      Finset.univ.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < mid ∧ x i = true) ∪
      Finset.univ.filter (fun i : Fin n => mid ≤ i.val ∧ i.val < hi ∧ x i = true) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x i = true
    · simp only [hx, and_true]; omega
    · simp [hx]
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < mid ∧ x i = true))
      (Finset.univ.filter (fun i : Fin n => mid ≤ i.val ∧ i.val < hi ∧ x i = true)) := by
    rw [Finset.disjoint_left]; intro i ha hb; simp only [Finset.mem_filter] at ha hb; omega
  rw [hun, Finset.card_union_of_disjoint hdisj]

private lemma wtRange_le_len {n : ℕ} (x : Fin n → Bool) (lo hi : ℕ) :
    wtRange x lo hi ≤ hi - lo := by
  unfold wtRange
  have hsub : (Finset.univ.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < hi ∧ x i = true)).image
      (fun i : Fin n => i.val - lo) ⊆ Finset.range (hi - lo) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi', rfl⟩
    simp only [Finset.mem_filter] at hi'
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun i : Fin n => i.val - lo)
      (Finset.univ.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < hi ∧ x i = true) : Set _) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    dsimp only at heq
    exact Fin.ext (by omega)
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma count_ofFn_eq_wtRange {n : ℕ} (x : Fin n → Bool) (M : ℕ) (hM : n ≤ M) :
    (List.ofFn x).count true = wtRange x 0 M := by
  have h1 : ∀ {m : ℕ} (z : Fin m → Bool),
      (List.ofFn z).count true = (Finset.univ.filter (fun i : Fin m => z i = true)).card := by
    intro m
    induction m with
    | zero => intro z; simp
    | succ m ih =>
        intro z
        rw [List.ofFn_succ, List.count_cons, ih (fun i => z i.succ),
          Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        cases z 0 <;> simp [add_comm]
  rw [h1]; unfold wtRange
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt : i.val < M := lt_of_lt_of_le i.isLt hM
  simp [hlt]

private lemma countSearch_exists (n : ℕ) (hn : 2 ≤ n) :
    let k := Nat.clog 2 n
    ∃ (τ : (Fin n → Bool) → (Fin n → Bool) → Fin (k * (k + 1)) → Bool)
      (o : (Fin (k * (k + 1)) → Bool) → Fin n),
      IsProtocol τ ∧
      ∀ x y : Fin n → Bool, wtRange x 0 (2 ^ k) > wtRange y 0 (2 ^ k) →
        x (o (τ x y)) = true ∧ y (o (τ x y)) = false := by
  intro k
  have hk1 : 1 ≤ k := by
    have := Nat.clog_mono_right 2 hn
    have h2 : Nat.clog 2 2 = 1 := by decide
    omega
  have hgen : ∀ (r : ℕ), r ≤ k →
      ∃ (τ : ℕ → (Fin n → Bool) → (Fin n → Bool) → Fin (r * (k + 1)) → Bool)
        (dec : ℕ → (Fin (r * (k + 1)) → Bool) → ℕ),
        (∀ lo, IsProtocol (τ lo)) ∧
        (∀ lo x y, wtRange x lo (lo + 2 ^ r) > wtRange y lo (lo + 2 ^ r) →
          ∃ hlt : dec lo (τ lo x y) < n,
            x ⟨dec lo (τ lo x y), hlt⟩ = true ∧ y ⟨dec lo (τ lo x y), hlt⟩ = false) := by
    intro r
    induction r with
    | zero =>
        intro _
        refine ⟨fun _ _ _ t => Fin.elim0 (finCongr (Nat.zero_mul (k + 1)) t),
          fun lo _ => lo, fun _ t0 => Fin.elim0 (finCongr (Nat.zero_mul (k + 1)) t0), ?_⟩
        intro lo x y hgt
        have hpos : 0 < wtRange x lo (lo + 1) := by simpa using Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
        rcases Finset.card_pos.mp hpos with ⟨i0, hi0⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0
        have hi_eq : i0.val = lo := by omega
        have hlo_lt : lo < n := by rw [← hi_eq]; exact i0.isLt
        have hfin : (⟨lo, hlo_lt⟩ : Fin n) = i0 := Fin.ext hi_eq.symm
        have hx1 : x ⟨lo, hlo_lt⟩ = true := by rw [hfin]; exact hi0.2.2
        have hy0 : y ⟨lo, hlo_lt⟩ = false := by
          by_contra hyne
          have hyt : y ⟨lo, hlo_lt⟩ = true := by cases h : y ⟨lo, hlo_lt⟩ <;> simp_all
          have hwy : 1 ≤ wtRange y lo (lo + 1) := by
            apply Finset.card_pos.mpr
            exact ⟨⟨lo, hlo_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, Nat.lt_succ_self lo, hyt⟩⟩
          have hwx : wtRange x lo (lo + 1) ≤ 1 := by
            have := wtRange_le_len x lo (lo + 1); omega
          simp only [pow_zero] at hgt; omega
        exact ⟨hlo_lt, hx1, hy0⟩
    | succ r ih =>
        intro hrk
        rcases ih (by omega) with ⟨τ_sub, dec_sub, hprot_sub, hcorr_sub⟩
        have h2r_lt : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
        let step1 : ℕ → (Fin n → Bool) → (Fin n → Bool) → Fin (k + 1) → Bool := fun lo =>
          seqProt
            (fun x (_ : Fin n → Bool) => toBits k (wtRange x lo (lo + 2 ^ r)))
            (fun sA _ y _ => decide (wtRange y lo (lo + 2 ^ r) ≥ fromBits k sA))
        have hprot_s1 : ∀ lo, IsProtocol (step1 lo) := fun lo =>
          isProtocol_seq (isProtocol_alice _) (fun _ => isProtocol_bob _)
        let nextLo : ℕ → (Fin (k + 1) → Bool) → ℕ := fun lo s1 =>
          if sndBits s1 0 = false then lo else lo + 2 ^ r
        let e : Fin ((k + 1) + r * (k + 1)) ≃ Fin ((r + 1) * (k + 1)) :=
          finCongr (by ring)
        let τ_full : ℕ → (Fin n → Bool) → (Fin n → Bool) → Fin ((r + 1) * (k + 1)) → Bool :=
          fun lo x y t => seqProt (step1 lo) (fun s1 => τ_sub (nextLo lo s1)) x y (e.symm t)
        let dec_full : ℕ → (Fin ((r + 1) * (k + 1)) → Bool) → ℕ := fun lo s =>
          let s' := fun u => s (e u)
          dec_sub (nextLo lo (fstBits s')) (sndBits s')
        refine ⟨τ_full, dec_full, ?_, ?_⟩
        · intro lo t w
          have hseq := isProtocol_seq (hprot_s1 lo) (fun s1 => hprot_sub (nextLo lo s1))
            (e.symm t) (fun u => w (e u))
          have hlt_iff : ∀ u : Fin ((k + 1) + r * (k + 1)), u < e.symm t ↔ e u < t := by
            intro u; simp [e, Fin.lt_def]
          rcases hseq with hA | hB
          · left; intro x y y' hp1 hp2
            exact hA x y y' (fun u hu => hp1 (e u) ((hlt_iff u).mp hu))
              (fun u hu => hp2 (e u) ((hlt_iff u).mp hu))
          · right; intro x x' y hp1 hp2
            exact hB x x' y (fun u hu => hp1 (e u) ((hlt_iff u).mp hu))
              (fun u hu => hp2 (e u) ((hlt_iff u).mp hu))
        · intro lo x y hgt
          have hwx_lt : wtRange x lo (lo + 2 ^ r) < 2 ^ k := by
            have h1 := wtRange_le_len x lo (lo + 2 ^ r)
            have h2 : lo + 2 ^ r - lo = 2 ^ r := Nat.add_sub_cancel_left lo (2 ^ r)
            omega
          have hdec_A : fromBits k (toBits k (wtRange x lo (lo + 2 ^ r))) = wtRange x lo (lo + 2 ^ r) :=
            fromBits_toBits k _ hwx_lt
          have hbit : sndBits (step1 lo x y) 0 =
              decide (wtRange y lo (lo + 2 ^ r) ≥ wtRange x lo (lo + 2 ^ r)) := by
            simp only [step1, sndBits_seqProt, hdec_A]
          have hs' : (fun u => τ_full lo x y (e u)) =
              seqProt (step1 lo) (fun s1 => τ_sub (nextLo lo s1)) x y := by
            funext u; simp [τ_full]
          have hdec_eq : dec_full lo (τ_full lo x y) =
              dec_sub (nextLo lo (step1 lo x y)) (τ_sub (nextLo lo (step1 lo x y)) x y) := by
            simp only [dec_full, hs', fstBits_seqProt, sndBits_seqProt]
          have hsplit_x : wtRange x lo (lo + 2 ^ (r + 1)) =
              wtRange x lo (lo + 2 ^ r) + wtRange x (lo + 2 ^ r) (lo + 2 ^ r + 2 ^ r) := by
            have hpow : lo + 2 ^ (r + 1) = lo + 2 ^ r + 2 ^ r := by rw [pow_succ]; omega
            rw [hpow]
            exact wtRange_split x lo (lo + 2 ^ r) (lo + 2 ^ r + 2 ^ r) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          have hsplit_y : wtRange y lo (lo + 2 ^ (r + 1)) =
              wtRange y lo (lo + 2 ^ r) + wtRange y (lo + 2 ^ r) (lo + 2 ^ r + 2 ^ r) := by
            have hpow : lo + 2 ^ (r + 1) = lo + 2 ^ r + 2 ^ r := by rw [pow_succ]; omega
            rw [hpow]
            exact wtRange_split y lo (lo + 2 ^ r) (lo + 2 ^ r + 2 ^ r) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          have hnext_gt : wtRange x (nextLo lo (step1 lo x y)) (nextLo lo (step1 lo x y) + 2 ^ r) >
              wtRange y (nextLo lo (step1 lo x y)) (nextLo lo (step1 lo x y) + 2 ^ r) := by
            simp only [nextLo, hbit]
            by_cases hcmp : wtRange y lo (lo + 2 ^ r) ≥ wtRange x lo (lo + 2 ^ r)
            · simp only [hcmp, decide_true, Bool.true_eq_false, ↓reduceIte]
              omega
            · simp only [hcmp, decide_false, ↓reduceIte]
              omega
          have hres := hcorr_sub (nextLo lo (step1 lo x y)) x y hnext_gt
          simpa [hdec_eq] using hres
  rcases hgen k le_rfl with ⟨τ_g, dec_g, hprot_g, hcorr_g⟩
  refine ⟨τ_g 0, fun s => if h : dec_g 0 s < n then ⟨dec_g 0 s, h⟩ else ⟨0, by omega⟩, hprot_g 0, ?_⟩
  intro x y hgt
  rcases hcorr_g 0 x y (by simpa using hgt) with ⟨hlt, hx, hy⟩
  simp only [dif_pos hlt]
  exact ⟨hx, hy⟩

private def dropDel {n : ℕ} (y : Fin n → Bool) (del : List (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ del then false else y i

private lemma dropDel_le {n : ℕ} (y : Fin n → Bool) (del : List (Fin n)) :
    ∀ i : Fin n, dropDel y del i = true → y i = true := by
  intro i hi
  simp only [dropDel] at hi
  split_ifs at hi
  exact hi

private lemma dropDel_cons_count {n : ℕ} (y : Fin n → Bool) (del : List (Fin n)) (j : Fin n)
    (hyj : dropDel y del j = true) :
    (List.ofFn (dropDel y (j :: del))).count true + 1 = (List.ofFn (dropDel y del)).count true := by
  rw [count_ofFn_eq_wtRange _ n le_rfl, count_ofFn_eq_wtRange _ n le_rfl]
  unfold wtRange
  have h1 : Finset.univ.filter (fun i : Fin n => 0 ≤ i.val ∧ i.val < n ∧ dropDel y del i = true) =
      insert j (Finset.univ.filter (fun i : Fin n => 0 ≤ i.val ∧ i.val < n ∧ dropDel y (j :: del) i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, dropDel, List.mem_cons]
    by_cases hij : i = j
    · subst hij; simp [dropDel] at hyj; simp [i.isLt, hyj]
    · simp [hij]
  have hnot : j ∉ Finset.univ.filter (fun i : Fin n => 0 ≤ i.val ∧ i.val < n ∧ dropDel y (j :: del) i = true) := by
    simp [dropDel]
  rw [h1, Finset.card_insert_of_notMem hnot]

end PEqualNP.Outside.L_clb_776

theorem PEqualNP.Outside.L_clb_776 :
∀ (n e top : ℕ) (f : (Fin n → Bool) → Bool) (φ : PEqualNP.CircuitLowerBounds.Circuit),
  2 ≤ n → e ≤ top → top ≤ n →
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) →
    e ≤ (List.ofFn x).count true → (List.ofFn y).count true ≤ top → f x = true → f y = true) →
  PEqualNP.MetaComplexity.Monotone2 φ →
  (∀ g ∈ φ.gates, g.inputs.length = 2) →
  (∀ j : Fin φ.gates.length, ∀ a ∈ (φ.gates.get j).inputs, a < 2 * n + (j : ℕ)) →
  (∀ v : ℕ, 2 * n ≤ v → (φ.gates.map (fun g => g.inputs.count v)).sum ≤ 1) →
  (φ.gates.length = 0 → φ.output < 2 * n) →
  (φ.gates.length ≠ 0 → φ.output + 1 = 2 * n + φ.gates.length) →
  (∀ x : Fin n → Bool, e ≤ (List.ofFn x).count true → (List.ofFn x).count true ≤ top →
    φ.eval (List.ofFn x ++ List.ofFn (fun i : Fin n => !x i)) = f x) →
  ∃ (d : ℕ) (τ : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ φ.depth (2 * n) + (top - e + 1) * (Nat.clog 2 n * (Nat.clog 2 n + 1)) +
      2 * Nat.clog 2 (top - e + 1) ∧
  (∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y' : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
      τ x y t = τ x y' t) ∨
    (∀ x x' y : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
      τ x y t = τ x' y t)) ∧
    (∀ x y : Fin n → Bool, e ≤ (List.ofFn x).count true → (List.ofFn x).count true ≤ top →
      e ≤ (List.ofFn y).count true → (List.ofFn y).count true ≤ top → f x = true → f y = false →
      x (o (τ x y)) = true ∧ y (o (τ x y)) = false) ∧
    (((Finset.univ.filter (fun x : Fin n → Bool => e ≤ (List.ofFn x).count true ∧
        (List.ofFn x).count true ≤ top ∧ f x = true)) ×ˢ
      (Finset.univ.filter (fun y : Fin n → Bool => e ≤ (List.ofFn y).count true ∧
        (List.ofFn y).count true ≤ top ∧ f y = false))).image (fun p => τ p.1 p.2)).card ≤
      (top - e + 1) ^ 2 * (φ.gates.length + 1) *
        2 ^ (Nat.clog 2 n * (Nat.clog 2 n + 1) * (top - e + 1)) := by
  classical
  intro n e top f φ hn hetop htopn hmono hM h2 hacyc hfan h0 hne hφ
  let w := top - e
  have hw_def : w = top - e := rfl
  let cW := Nat.clog 2 (w + 1)
  have hcW_pow : w + 1 ≤ 2 ^ cW := Nat.le_pow_clog (by norm_num : 1 < 2) (w + 1)
  let k := Nat.clog 2 n
  let lam := k * (k + 1)
  have hout_lt : φ.output < 2 * n + φ.gates.length := by
    by_cases h : φ.gates.length = 0
    · have := h0 h; omega
    · have := hne h; omega
  let tree := PEqualNP.Outside.L_clb_776.wireTree (2 * n) φ h2 hacyc φ.output hout_lt
  have htree_dep : tree.depth = φ.depth (2 * n) :=
    PEqualNP.Outside.L_clb_776.wireTree_depth (2 * n) φ h2 hacyc φ.output hout_lt
  have htree_lv : tree.numLeaves ≤ φ.gates.length + 1 := by
    rw [PEqualNP.Outside.L_clb_776.wireTree_leaves_eq (2 * n) φ h2 hacyc hfan φ.output hout_lt]
    have hle : (PEqualNP.Outside.L_clb_776.wireUsed (2 * n) φ h2 hacyc φ.output hout_lt).card ≤
        φ.gates.length := by
      simpa using Finset.card_le_univ (PEqualNP.Outside.L_clb_776.wireUsed (2 * n) φ h2 hacyc φ.output hout_lt)
    omega
  have htree_ev : ∀ z : Fin (2 * n) → Bool, tree.eval z = φ.eval (List.ofFn z) := fun z =>
    PEqualNP.Outside.L_clb_776.wireTree_eval (2 * n) φ hM h2 hacyc z φ.output hout_lt
  let dbl : (Fin n → Bool) → (Fin (2 * n) → Bool) := fun x i =>
    if h : (i : ℕ) < n then x ⟨(i : ℕ), h⟩ else !x ⟨(i : ℕ) - n, by omega⟩
  have hdbl_list : ∀ x : Fin n → Bool,
      List.ofFn (dbl x) = List.ofFn x ++ List.ofFn (fun i : Fin n => !x i) := by
    intro x
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, dbl]
      by_cases h : i < n
      · rw [dif_pos h, List.getElem_append_left (by simp [h]), List.getElem_ofFn]
      · rw [dif_neg h, List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        simp [List.length_ofFn]
  have htree_f : ∀ x : Fin n → Bool, e ≤ (List.ofFn x).count true → (List.ofFn x).count true ≤ top →
      tree.eval (dbl x) = f x := fun x h1 h2 => by
    rw [htree_ev, hdbl_list, hφ x h1 h2]
  rcases PEqualNP.Outside.L_clb_776.ftree_to_protocol tree with ⟨τT, oT, hprotT, hcorrT, hcardT⟩
  rcases PEqualNP.Outside.L_clb_776.countSearch_exists n hn with ⟨τCS, oCS, hprotCS, hcorrCS⟩
  have hn_le_2k : n ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) n
  have hwt_cnt : ∀ z : Fin n → Bool,
      PEqualNP.Outside.L_clb_776.wtRange z 0 (2 ^ k) = (List.ofFn z).count true := fun z =>
    (PEqualNP.Outside.L_clb_776.count_ofFn_eq_wtRange z (2 ^ k) hn_le_2k).symm

  let τ0 : (Fin n → Bool) → (Fin n → Bool) → Fin (cW + cW) → Bool :=
    PEqualNP.Outside.L_clb_776.seqProt
      (fun x _ => PEqualNP.Outside.L_clb_776.toBits cW ((List.ofFn x).count true - e))
      (fun _ _ y => PEqualNP.Outside.L_clb_776.toBits cW ((List.ofFn y).count true - e))
  have hprot0 : PEqualNP.Outside.L_clb_776.IsProtocol τ0 :=
    PEqualNP.Outside.L_clb_776.isProtocol_seq
      (PEqualNP.Outside.L_clb_776.isProtocol_alice _)
      (fun _ => PEqualNP.Outside.L_clb_776.isProtocol_bob _)
  let decA : (Fin (cW + cW) → Bool) → ℕ := fun s =>
    PEqualNP.Outside.L_clb_776.fromBits cW (PEqualNP.Outside.L_clb_776.fstBits s)
  let decB : (Fin (cW + cW) → Bool) → ℕ := fun s =>
    PEqualNP.Outside.L_clb_776.fromBits cW (PEqualNP.Outside.L_clb_776.sndBits s)

  have hStage1 : ∀ r : ℕ,
      ∃ (τ1 : (Fin (cW + cW) → Bool) → (Fin n → Bool) → (Fin n → Bool) → Fin (r * lam) → Bool)
        (delOf : (Fin (cW + cW) → Bool) → (Fin (r * lam) → Bool) → List (Fin n)),
        (∀ s0, PEqualNP.Outside.L_clb_776.IsProtocol (τ1 s0)) ∧
        (∀ s0 x y,
          (List.ofFn x).count true = e + decA s0 → (List.ofFn y).count true = e + decB s0 → decA s0 ≤ decB s0 →
          (∀ j ∈ delOf s0 (τ1 s0 x y), x j = false) ∧
          (List.ofFn (PEqualNP.Outside.L_clb_776.dropDel y (delOf s0 (τ1 s0 x y)))).count true =
            e + (if decB s0 - decA s0 ≤ r then decA s0 else decB s0 - r)) := by
    intro r
    induction r with
    | zero =>
        refine ⟨fun _ _ _ t => Fin.elim0 (finCongr (Nat.zero_mul lam) t),
          fun _ _ => [], fun _ t0 => Fin.elim0 (finCongr (Nat.zero_mul lam) t0), ?_⟩
        intro s0 x y hx hy hab
        refine ⟨fun _ h => (by cases h), ?_⟩
        have hdrop : PEqualNP.Outside.L_clb_776.dropDel y [] = y := by funext i; simp [PEqualNP.Outside.L_clb_776.dropDel]
        rw [hdrop, hy]
        split_ifs <;> omega
    | succ r ih =>
        rcases ih with ⟨τ1_prev, del_prev, hprot_prev, hinv_prev⟩
        let stepR : (Fin (cW + cW) → Bool) → (Fin (r * lam) → Bool) →
            (Fin n → Bool) → (Fin n → Bool) → Fin lam → Bool := fun s0 s1 x y =>
          if decA s0 + r < decB s0 then
            τCS (PEqualNP.Outside.L_clb_776.dropDel y (del_prev s0 s1)) x
          else fun _ => false
        have hprot_step : ∀ s0 s1, PEqualNP.Outside.L_clb_776.IsProtocol (stepR s0 s1) := by
          intro s0 s1
          simp only [stepR]
          split_ifs
          · exact PEqualNP.Outside.L_clb_776.isProtocol_pullback
              (PEqualNP.Outside.L_clb_776.isProtocol_swap hprotCS)
              id (fun y => PEqualNP.Outside.L_clb_776.dropDel y (del_prev s0 s1))
          · exact PEqualNP.Outside.L_clb_776.isProtocol_alice _
        let e1 : Fin (r * lam + lam) ≃ Fin ((r + 1) * lam) := finCongr (by ring)
        let τ1_new : (Fin (cW + cW) → Bool) → (Fin n → Bool) → (Fin n → Bool) → Fin ((r + 1) * lam) → Bool :=
          fun s0 x y t => PEqualNP.Outside.L_clb_776.seqProt (τ1_prev s0) (stepR s0) x y (e1.symm t)
        let del_new : (Fin (cW + cW) → Bool) → (Fin ((r + 1) * lam) → Bool) → List (Fin n) := fun s0 s =>
          let s' := fun u => s (e1 u)
          let prev := del_prev s0 (PEqualNP.Outside.L_clb_776.fstBits s')
          if decA s0 + r < decB s0 then
            oCS (PEqualNP.Outside.L_clb_776.sndBits s') :: prev
          else prev
        refine ⟨τ1_new, del_new, ?_, ?_⟩
        · intro s0 t w'
          have hseq := PEqualNP.Outside.L_clb_776.isProtocol_seq (hprot_prev s0) (hprot_step s0)
            (e1.symm t) (fun u => w' (e1 u))
          have hlt_iff : ∀ u : Fin (r * lam + lam), u < e1.symm t ↔ e1 u < t := by
            intro u; simp [e1, Fin.lt_def]
          rcases hseq with hA | hB
          · left; intro x y y' hp1 hp2
            exact hA x y y' (fun u hu => hp1 (e1 u) ((hlt_iff u).mp hu))
              (fun u hu => hp2 (e1 u) ((hlt_iff u).mp hu))
          · right; intro x x' y hp1 hp2
            exact hB x x' y (fun u hu => hp1 (e1 u) ((hlt_iff u).mp hu))
              (fun u hu => hp2 (e1 u) ((hlt_iff u).mp hu))
        · intro s0 x y hx hy hab
          have hs' : (fun u => τ1_new s0 x y (e1 u)) =
              PEqualNP.Outside.L_clb_776.seqProt (τ1_prev s0) (stepR s0) x y := by
            funext u; simp [τ1_new]
          rcases hinv_prev s0 x y hx hy hab with ⟨hdel_x, hcnt_prev⟩
          simp only [del_new, hs', PEqualNP.Outside.L_clb_776.fstBits_seqProt,
            PEqualNP.Outside.L_clb_776.sndBits_seqProt]
          by_cases hlt : decA s0 + r < decB s0
          · simp only [if_pos hlt]
            have hnot_le : ¬ (decB s0 - decA s0 ≤ r) := by omega
            rw [if_neg hnot_le] at hcnt_prev
            set prevDel := del_prev s0 (τ1_prev s0 x y)
            set y' := PEqualNP.Outside.L_clb_776.dropDel y prevDel
            have hgt : PEqualNP.Outside.L_clb_776.wtRange y' 0 (2 ^ k) >
                PEqualNP.Outside.L_clb_776.wtRange x 0 (2 ^ k) := by
              rw [hwt_cnt y', hwt_cnt x, hcnt_prev, hx]; omega
            have hcs := hcorrCS y' x hgt
            simp only [stepR, if_pos hlt]
            refine ⟨?_, ?_⟩
            · intro j hj
              simp only [List.mem_cons] at hj
              rcases hj with rfl | hmem
              · exact hcs.2
              · exact hdel_x j hmem
            · have hdec := PEqualNP.Outside.L_clb_776.dropDel_cons_count y prevDel (oCS (τCS y' x)) hcs.1
              change (List.ofFn (PEqualNP.Outside.L_clb_776.dropDel y (oCS (τCS y' x) :: prevDel))).count true + 1 =
                (List.ofFn y').count true at hdec
              change (List.ofFn (PEqualNP.Outside.L_clb_776.dropDel y (oCS (τCS y' x) :: prevDel))).count true = _
              split_ifs <;> omega
          · simp only [if_neg hlt]
            have hle1 : decB s0 - decA s0 ≤ r := by omega
            have hle2 : decB s0 - decA s0 ≤ r + 1 := by omega
            rw [if_pos hle1] at hcnt_prev
            rw [if_pos hle2]
            exact ⟨hdel_x, hcnt_prev⟩
  rcases hStage1 w with ⟨τ1, delOf, hprot1, hinv1⟩

  let τ01 := PEqualNP.Outside.L_clb_776.seqProt τ0 τ1
  have hprot01 : PEqualNP.Outside.L_clb_776.IsProtocol τ01 :=
    PEqualNP.Outside.L_clb_776.isProtocol_seq hprot0 hprot1

  let τ2 : (Fin (cW + cW + w * lam) → Bool) → (Fin n → Bool) → (Fin n → Bool) → Fin tree.depth → Bool :=
    fun s01 x y =>
      let s0 := PEqualNP.Outside.L_clb_776.fstBits s01
      let s1 := PEqualNP.Outside.L_clb_776.sndBits s01
      if decA s0 ≤ decB s0 then
        τT (dbl x) (dbl (PEqualNP.Outside.L_clb_776.dropDel y (delOf s0 s1)))
      else fun _ => false
  have hprot2 : ∀ s01, PEqualNP.Outside.L_clb_776.IsProtocol (τ2 s01) := by
    intro s01; simp only [τ2]; split_ifs
    · exact PEqualNP.Outside.L_clb_776.isProtocol_pullback hprotT dbl
        (fun y => dbl (PEqualNP.Outside.L_clb_776.dropDel y _))
    · exact PEqualNP.Outside.L_clb_776.isProtocol_alice _
  let τ012 := PEqualNP.Outside.L_clb_776.seqProt τ01 τ2
  have hprot012 : PEqualNP.Outside.L_clb_776.IsProtocol τ012 :=
    PEqualNP.Outside.L_clb_776.isProtocol_seq hprot01 hprot2

  let τ3 : (Fin (cW + cW + w * lam + tree.depth) → Bool) →
      (Fin n → Bool) → (Fin n → Bool) → Fin lam → Bool :=
    fun s012 x y =>
      let s01 := PEqualNP.Outside.L_clb_776.fstBits s012
      let s2 := PEqualNP.Outside.L_clb_776.sndBits s012
      let s0 := PEqualNP.Outside.L_clb_776.fstBits s01
      let s1 := PEqualNP.Outside.L_clb_776.sndBits s01
      if decA s0 ≤ decB s0 then
        let leaf := oT s2
        if (leaf : ℕ) < n then fun _ => false
        else
          let jNeg : Fin n := ⟨(leaf : ℕ) - n, by omega⟩
          τCS x (PEqualNP.Outside.L_clb_776.dropDel y (jNeg :: delOf s0 s1))
      else τCS x y
  have hprot3 : ∀ s012, PEqualNP.Outside.L_clb_776.IsProtocol (τ3 s012) := by
    intro s012; simp only [τ3]; split_ifs
    · exact PEqualNP.Outside.L_clb_776.isProtocol_alice _
    · exact PEqualNP.Outside.L_clb_776.isProtocol_pullback hprotCS id
        (fun y => PEqualNP.Outside.L_clb_776.dropDel y _)
    · exact hprotCS
  let τFull := PEqualNP.Outside.L_clb_776.seqProt τ012 τ3
  have hprotFull : PEqualNP.Outside.L_clb_776.IsProtocol τFull :=
    PEqualNP.Outside.L_clb_776.isProtocol_seq hprot012 hprot3
  let oFull : (Fin (cW + cW + w * lam + tree.depth + lam) → Bool) → Fin n := fun s =>
    let s012 := PEqualNP.Outside.L_clb_776.fstBits s
    let s3 := PEqualNP.Outside.L_clb_776.sndBits s
    let s01 := PEqualNP.Outside.L_clb_776.fstBits s012
    let s2 := PEqualNP.Outside.L_clb_776.sndBits s012
    let s0 := PEqualNP.Outside.L_clb_776.fstBits s01
    if decA s0 ≤ decB s0 then
      let leaf := oT s2
      if h : (leaf : ℕ) < n then ⟨(leaf : ℕ), h⟩ else oCS s3
    else oCS s3
  refine ⟨cW + cW + w * lam + tree.depth + lam, τFull, oFull, ?_, hprotFull, ?_, ?_⟩
  ·
    have hmul : (w + 1) * lam = w * lam + lam := by ring
    change cW + cW + w * lam + tree.depth + lam ≤ φ.depth (2 * n) + (w + 1) * lam + 2 * cW
    omega
  ·
    intro x y hxe hxt hye hyt hfx hfy
    have ha_lt : (List.ofFn x).count true - e < 2 ^ cW := by
      have := Nat.le_pow_clog (by norm_num : 1 < 2) (w + 1); omega
    have hb_lt : (List.ofFn y).count true - e < 2 ^ cW := by
      have := Nat.le_pow_clog (by norm_num : 1 < 2) (w + 1); omega
    have hdecA_eq : decA (τ0 x y) = (List.ofFn x).count true - e := by
      simp only [decA, τ0, PEqualNP.Outside.L_clb_776.fstBits_seqProt]
      exact PEqualNP.Outside.L_clb_776.fromBits_toBits cW _ ha_lt
    have hdecB_eq : decB (τ0 x y) = (List.ofFn y).count true - e := by
      simp only [decB, τ0, PEqualNP.Outside.L_clb_776.sndBits_seqProt]
      exact PEqualNP.Outside.L_clb_776.fromBits_toBits cW _ hb_lt
    simp only [oFull, τFull, τ012, τ01, PEqualNP.Outside.L_clb_776.fstBits_seqProt,
      PEqualNP.Outside.L_clb_776.sndBits_seqProt]
    by_cases hab : decA (τ0 x y) ≤ decB (τ0 x y)
    · simp only [if_pos hab]
      have hx_eq : (List.ofFn x).count true = e + decA (τ0 x y) := by omega
      have hy_eq : (List.ofFn y).count true = e + decB (τ0 x y) := by omega
      rcases hinv1 (τ0 x y) x y hx_eq hy_eq hab with ⟨hdel_x, hcnt_eq⟩
      have hbw : decB (τ0 x y) - decA (τ0 x y) ≤ w := by omega
      rw [if_pos hbw] at hcnt_eq
      set del := delOf (τ0 x y) (τ1 (τ0 x y) x y)
      set yEq := PEqualNP.Outside.L_clb_776.dropDel y del
      have hyEq_cnt : (List.ofFn yEq).count true = (List.ofFn x).count true := by omega
      have hfyEq : f yEq = false := by
        by_contra hne'
        have htrue : f yEq = true := by cases h : f yEq; exact absurd h hne'; rfl
        have hfy_t := hmono yEq y (PEqualNP.Outside.L_clb_776.dropDel_le y del)
          (by omega) hyt htrue
        rw [hfy] at hfy_t; cases hfy_t
      have htx : tree.eval (dbl x) = true := by rw [htree_f x hxe hxt, hfx]
      have hty : tree.eval (dbl yEq) = false := by rw [htree_f yEq (by omega) (by omega), hfyEq]
      have hleaf := hcorrT (dbl x) (dbl yEq) htx hty
      have hτ2_eq : τ2 (τ01 x y) x y = τT (dbl x) (dbl yEq) := by
        simp only [τ2, τ01, PEqualNP.Outside.L_clb_776.fstBits_seqProt,
          PEqualNP.Outside.L_clb_776.sndBits_seqProt, if_pos hab, del, yEq]
      have hτ2_simp : τ2 (PEqualNP.Outside.L_clb_776.seqProt τ0 τ1 x y) x y = τT (dbl x) (dbl yEq) := hτ2_eq
      simp only [hτ2_simp]
      set leaf := oT (τT (dbl x) (dbl yEq))
      by_cases hln : (leaf : ℕ) < n
      · rw [dif_pos hln]
        rcases hleaf with ⟨h1, h2⟩
        simp only [dbl, dif_pos hln] at h1 h2
        refine ⟨h1, ?_⟩

        have hnotdel : (⟨(leaf : ℕ), hln⟩ : Fin n) ∉ del := fun hmem => by
          have := hdel_x _ hmem; rw [h1] at this; cases this
        simpa [yEq, PEqualNP.Outside.L_clb_776.dropDel, hnotdel] using h2
      · rw [dif_neg hln]
        have hτ3_eq : τ3 (PEqualNP.Outside.L_clb_776.seqProt (PEqualNP.Outside.L_clb_776.seqProt τ0 τ1) τ2 x y) x y =
            τCS x (PEqualNP.Outside.L_clb_776.dropDel y (⟨(leaf : ℕ) - n, by omega⟩ :: del)) := by
          simp only [τ3, PEqualNP.Outside.L_clb_776.fstBits_seqProt,
            PEqualNP.Outside.L_clb_776.sndBits_seqProt, if_pos hab, hτ2_simp, leaf, if_neg hln, del]
        rw [hτ3_eq]
        rcases hleaf with ⟨h1, h2⟩
        simp only [dbl, dif_neg hln] at h1 h2
        let jNeg : Fin n := ⟨(leaf : ℕ) - n, by omega⟩
        have hx_neg : x jNeg = false := by cases h : x jNeg; rfl; rw [h] at h1; cases h1
        have hy_neg : yEq jNeg = true := by cases h : yEq jNeg; rw [h] at h2; cases h2; rfl
        have hcnt_drop := PEqualNP.Outside.L_clb_776.dropDel_cons_count y del jNeg hy_neg
        set yDrop := PEqualNP.Outside.L_clb_776.dropDel y (jNeg :: del)
        change (List.ofFn yDrop).count true + 1 = (List.ofFn yEq).count true at hcnt_drop
        have hgt : PEqualNP.Outside.L_clb_776.wtRange x 0 (2 ^ k) >
            PEqualNP.Outside.L_clb_776.wtRange yDrop 0 (2 ^ k) := by
          rw [hwt_cnt x, hwt_cnt yDrop]; omega
        rcases hcorrCS x yDrop hgt with ⟨hx_o, hy_o⟩
        refine ⟨hx_o, ?_⟩
        have hnotdel : oCS (τCS x yDrop) ∉ jNeg :: del := by
          intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with heq | hmem'
          · rw [heq] at hx_o; rw [hx_neg] at hx_o; cases hx_o
          · have := hdel_x _ hmem'; rw [hx_o] at this; cases this
        simpa [yDrop, PEqualNP.Outside.L_clb_776.dropDel, hnotdel] using hy_o
    · simp only [if_neg hab]
      have hτ3_eq : τ3 (τ012 x y) x y = τCS x y := by
        simp only [τ3, τ012, τ01, PEqualNP.Outside.L_clb_776.fstBits_seqProt, if_neg hab]
      rw [hτ3_eq]
      have hgt : PEqualNP.Outside.L_clb_776.wtRange x 0 (2 ^ k) >
          PEqualNP.Outside.L_clb_776.wtRange y 0 (2 ^ k) := by
        rw [hwt_cnt x, hwt_cnt y]; omega
      exact hcorrCS x y hgt
  ·
    set A := Finset.univ.filter (fun x : Fin n → Bool => e ≤ (List.ofFn x).count true ∧
      (List.ofFn x).count true ≤ top ∧ f x = true)
    set B := Finset.univ.filter (fun y : Fin n → Bool => e ≤ (List.ofFn y).count true ∧
      (List.ofFn y).count true ≤ top ∧ f y = false)
    set P := A ×ˢ B
    have h0_card : (P.image (fun p => τ0 p.1 p.2)).card ≤ (w + 1) ^ 2 := by
      have hsub : (P.image (fun p => τ0 p.1 p.2)).image (fun s => (decA s, decB s)) ⊆
          Finset.range (w + 1) ×ˢ Finset.range (w + 1) := by
        intro pr hpr
        rcases Finset.mem_image.mp hpr with ⟨s, hs, rfl⟩
        rcases Finset.mem_image.mp hs with ⟨⟨x, y⟩, hxy, rfl⟩
        rcases Finset.mem_product.mp hxy with ⟨hxA, hyB⟩
        rcases (Finset.mem_filter.mp hxA).2 with ⟨hxe, hxt, _⟩
        rcases (Finset.mem_filter.mp hyB).2 with ⟨hye, hyt, _⟩
        dsimp only at hxe hxt hye hyt
        have ha_lt : (List.ofFn x).count true - e < 2 ^ cW := by omega
        have hb_lt : (List.ofFn y).count true - e < 2 ^ cW := by omega
        have hA : decA (τ0 x y) = (List.ofFn x).count true - e := by
          simp only [decA, τ0, PEqualNP.Outside.L_clb_776.fstBits_seqProt]
          exact PEqualNP.Outside.L_clb_776.fromBits_toBits cW _ ha_lt
        have hB : decB (τ0 x y) = (List.ofFn y).count true - e := by
          simp only [decB, τ0, PEqualNP.Outside.L_clb_776.sndBits_seqProt]
          exact PEqualNP.Outside.L_clb_776.fromBits_toBits cW _ hb_lt
        rw [hA, hB]
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      have hinj : Set.InjOn (fun s => (decA s, decB s)) (P.image (fun p => τ0 p.1 p.2) : Set _) := by
        intro s1 hs1 s2 hs2 heq
        rcases Finset.mem_image.mp hs1 with ⟨⟨x1, y1⟩, hxy1, rfl⟩
        rcases Finset.mem_image.mp hs2 with ⟨⟨x2, y2⟩, hxy2, rfl⟩
        rcases Finset.mem_product.mp hxy1 with ⟨hx1, hy1⟩
        rcases Finset.mem_product.mp hxy2 with ⟨hx2, hy2⟩
        rcases (Finset.mem_filter.mp hx1).2 with ⟨h1a, h1b, _⟩
        rcases (Finset.mem_filter.mp hy1).2 with ⟨h1c, h1d, _⟩
        rcases (Finset.mem_filter.mp hx2).2 with ⟨h2a, h2b, _⟩
        rcases (Finset.mem_filter.mp hy2).2 with ⟨h2c, h2d, _⟩
        dsimp only at h1a h1b h1c h1d h2a h2b h2c h2d
        have hf1 := congrArg Prod.fst heq
        have hf2 := congrArg Prod.snd heq
        simp only [decA, decB, τ0, PEqualNP.Outside.L_clb_776.fstBits_seqProt,
          PEqualNP.Outside.L_clb_776.sndBits_seqProt] at hf1 hf2
        rw [PEqualNP.Outside.L_clb_776.fromBits_toBits cW _ (by omega),
          PEqualNP.Outside.L_clb_776.fromBits_toBits cW _ (by omega)] at hf1
        rw [PEqualNP.Outside.L_clb_776.fromBits_toBits cW _ (by omega),
          PEqualNP.Outside.L_clb_776.fromBits_toBits cW _ (by omega)] at hf2
        funext t
        simp only [τ0, PEqualNP.Outside.L_clb_776.seqProt, hf1, hf2]
      rw [← Finset.card_image_of_injOn hinj]
      calc ((P.image (fun p => τ0 p.1 p.2)).image (fun s => (decA s, decB s))).card
          ≤ (Finset.range (w + 1) ×ˢ Finset.range (w + 1)).card := Finset.card_le_card hsub
        _ = (w + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range]; ring
    have h01_card : (P.image (fun p => τ01 p.1 p.2)).card ≤ (w + 1) ^ 2 * 2 ^ (w * lam) := by
      have h := PEqualNP.Outside.L_clb_776.card_image_seqProt_pow P τ0 τ1
      exact h.trans (Nat.mul_le_mul_right _ h0_card)
    have h012_card : (P.image (fun p => τ012 p.1 p.2)).card ≤
        (P.image (fun p => τ01 p.1 p.2)).card * (φ.gates.length + 1) := by
      apply PEqualNP.Outside.L_clb_776.card_image_seqProt
      intro s01 _
      let s0 := PEqualNP.Outside.L_clb_776.fstBits s01
      let s1 := PEqualNP.Outside.L_clb_776.sndBits s01
      by_cases hab : decA s0 ≤ decB s0
      · let Q := (P.filter (fun p => τ01 p.1 p.2 = s01)).image
          (fun p => (dbl p.1, dbl (PEqualNP.Outside.L_clb_776.dropDel p.2 (delOf s0 s1))))
        have himg : (P.filter (fun p => τ01 p.1 p.2 = s01)).image (fun p => τ2 s01 p.1 p.2) =
            Q.image (fun q => τT q.1 q.2) := by
          have hτ2_ab : ∀ p : (Fin n → Bool) × (Fin n → Bool),
              τ2 s01 p.1 p.2 = τT (dbl p.1) (dbl (PEqualNP.Outside.L_clb_776.dropDel p.2 (delOf s0 s1))) := by
            intro p; simp only [τ2, s0, s1, if_pos hab]
          ext s2
          simp only [Q, Finset.mem_image]
          constructor
          · rintro ⟨p, hp, rfl⟩
            exact ⟨_, ⟨p, hp, rfl⟩, (hτ2_ab p).symm⟩
          · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
            exact ⟨p, hp, hτ2_ab p⟩
        rw [himg]
        have hQ : ∀ q ∈ Q, tree.eval q.1 = true ∧ tree.eval q.2 = false := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨⟨x, y⟩, hxy, rfl⟩
          rcases Finset.mem_filter.mp hxy with ⟨hxyP, hτeq⟩
          rcases Finset.mem_product.mp hxyP with ⟨hxA, hyB⟩
          rcases (Finset.mem_filter.mp hxA).2 with ⟨hxe, hxt, hfx⟩
          rcases (Finset.mem_filter.mp hyB).2 with ⟨hye, hyt, hfy⟩
          dsimp only at hxe hxt hfx hye hyt hfy
          have hs0_eq : s0 = τ0 x y := by
            have := congrArg PEqualNP.Outside.L_clb_776.fstBits hτeq
            simpa [s0, τ01, PEqualNP.Outside.L_clb_776.fstBits_seqProt] using this.symm
          have hs1_eq : s1 = τ1 (τ0 x y) x y := by
            have := congrArg PEqualNP.Outside.L_clb_776.sndBits hτeq
            simpa [s1, τ01, PEqualNP.Outside.L_clb_776.sndBits_seqProt] using this.symm
          have hA_eq : decA s0 = (List.ofFn x).count true - e := by
            rw [hs0_eq]; simp only [decA, τ0, PEqualNP.Outside.L_clb_776.fstBits_seqProt]
            exact PEqualNP.Outside.L_clb_776.fromBits_toBits cW _ (by omega)
          have hB_eq : decB s0 = (List.ofFn y).count true - e := by
            rw [hs0_eq]; simp only [decB, τ0, PEqualNP.Outside.L_clb_776.sndBits_seqProt]
            exact PEqualNP.Outside.L_clb_776.fromBits_toBits cW _ (by omega)
          rcases hinv1 s0 x y (by omega) (by omega) hab with ⟨_, hcnt_eq⟩
          have hbw : decB s0 - decA s0 ≤ w := by omega
          rw [if_pos hbw] at hcnt_eq
          have hcnt_yEq : (List.ofFn (PEqualNP.Outside.L_clb_776.dropDel y (delOf s0 s1))).count true =
              (List.ofFn x).count true := by
            rw [hs1_eq, ← hs0_eq]; omega
          have hfyEq : f (PEqualNP.Outside.L_clb_776.dropDel y (delOf s0 s1)) = false := by
            by_contra hne'
            have htrue : f (PEqualNP.Outside.L_clb_776.dropDel y (delOf s0 s1)) = true := by
              cases h : f (PEqualNP.Outside.L_clb_776.dropDel y (delOf s0 s1))
              · exact absurd h hne'
              · rfl
            have hfy_t := hmono _ y (PEqualNP.Outside.L_clb_776.dropDel_le y _) (by omega) hyt htrue
            rw [hfy] at hfy_t; cases hfy_t
          dsimp only
          exact ⟨by rw [htree_f x hxe hxt, hfx], by rw [htree_f _ (by omega) (by omega), hfyEq]⟩
        exact (hcardT Q hQ).trans htree_lv
      · have hsub : (P.filter (fun p => τ01 p.1 p.2 = s01)).image (fun p => τ2 s01 p.1 p.2) ⊆
            {fun _ => false} := by
          intro s2 hs2
          rcases Finset.mem_image.mp hs2 with ⟨p, _, rfl⟩
          simp [τ2, s0, if_neg hab]
        exact (Finset.card_le_card hsub).trans (by simp)
    have hfull_card := PEqualNP.Outside.L_clb_776.card_image_seqProt_pow P τ012 τ3
    have hpow_eq : 2 ^ (w * lam) * 2 ^ lam = 2 ^ (lam * (w + 1)) := by
      rw [← pow_add]; congr 1; ring
    calc (P.image (fun p => τFull p.1 p.2)).card
        ≤ (P.image (fun p => τ012 p.1 p.2)).card * 2 ^ lam := hfull_card
      _ ≤ ((P.image (fun p => τ01 p.1 p.2)).card * (φ.gates.length + 1)) * 2 ^ lam :=
          Nat.mul_le_mul_right _ h012_card
      _ ≤ (((w + 1) ^ 2 * 2 ^ (w * lam)) * (φ.gates.length + 1)) * 2 ^ lam :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h01_card)
      _ = (w + 1) ^ 2 * (φ.gates.length + 1) * (2 ^ (w * lam) * 2 ^ lam) := by ring
      _ = (w + 1) ^ 2 * (φ.gates.length + 1) * 2 ^ (lam * (w + 1)) := by rw [hpow_eq]
