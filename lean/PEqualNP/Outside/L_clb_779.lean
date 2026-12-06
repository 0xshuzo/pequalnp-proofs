import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_779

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

private lemma FTree.numLeaves_pos {m : ℕ} : ∀ t : FTree m, 1 ≤ t.numLeaves
  | .leaf _ => le_rfl
  | .node _ l r => by
      have hl := l.numLeaves_pos
      have hr := r.numLeaves_pos
      simp only [FTree.numLeaves]; omega

private def FTree.occ {m : ℕ} (v : Fin m) : FTree m → ℕ
  | .leaf i => if i = v then 1 else 0
  | .node _ l r => l.occ v + r.occ v

private lemma FTree.eval_update_eq_of_occ_zero {m : ℕ} (v : Fin m) (x : Fin m → Bool) (b : Bool) :
    ∀ t : FTree m, t.occ v = 0 → t.eval (Function.update x v b) = t.eval x
  | .leaf i, h => by
      have hne : i ≠ v := by simp only [FTree.occ] at h; split_ifs at h <;> omega
      simp [FTree.eval, Function.update, hne]
  | .node isAnd l r, h => by
      simp only [FTree.occ] at h
      have hl := FTree.eval_update_eq_of_occ_zero v x b l (by omega)
      have hr := FTree.eval_update_eq_of_occ_zero v x b r (by omega)
      cases isAnd <;> simp [FTree.eval, hl, hr]

private lemma FTree.eval_mono {m : ℕ} {x y : Fin m → Bool}
    (hxy : ∀ i, x i = true → y i = true) :
    ∀ t : FTree m, t.eval x = true → t.eval y = true
  | .leaf i, h => hxy i h
  | .node true l r, h => by
      simp only [FTree.eval, Bool.and_eq_true] at h ⊢
      exact ⟨FTree.eval_mono hxy l h.1, FTree.eval_mono hxy r h.2⟩
  | .node false l r, h => by
      simp only [FTree.eval, Bool.or_eq_true] at h ⊢
      rcases h with hl | hr
      · exact Or.inl (FTree.eval_mono hxy l hl)
      · exact Or.inr (FTree.eval_mono hxy r hr)

private lemma FTree.sum_occ {m : ℕ} (t : FTree m) :
    ∑ v : Fin m, t.occ v = t.numLeaves := by
  induction t with
  | leaf i =>
      simp only [FTree.occ, FTree.numLeaves]
      rw [Finset.sum_ite_eq Finset.univ i (fun _ => (1 : ℕ))]
      simp
  | node _ l r ihl ihr =>
      simp only [FTree.occ, FTree.numLeaves, Finset.sum_add_distrib, ihl, ihr]

private lemma wires_len_foldl (gs : List Gate) (acc : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) acc).length =
      acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton]
      simp only [List.length_cons]; omega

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
          rw [h2]
          dsimp only [v]
          congr 1
          refine List.map_congr_left (fun a ha => ?_)
          have ha_lt : a < acc.length := hlt a ha
          symm
          rw [wires_getD_lt_foldl gs (acc ++ [v]) a (by rw [List.length_append]; omega)]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ha_lt]
      | succ j =>
          simp only [List.foldl_cons, List.getElem_cons_succ]
          have hlen : (acc ++ [g0.op.eval (g0.inputs.map fun k => acc.getD k false)]).length + j =
              acc.length + (j + 1) := by
            rw [List.length_append, List.length_singleton]; omega
          rw [← hlen]
          exact ih (acc ++ [g0.op.eval (g0.inputs.map fun k => acc.getD k false)]) j
            (by simp only [List.length_cons] at hj; omega)
            (fun a ha => by rw [hlen]; exact hlt a ha)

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
          rw [h2]
          dsimp only [v]
          congr 2
          refine List.map_congr_left (fun a ha => ?_)
          have ha_lt : a < acc.length := hlt a ha
          symm
          rw [depths_getD_lt_foldl gs (acc ++ [v]) a (by rw [List.length_append]; omega)]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ha_lt]
      | succ j =>
          simp only [List.foldl_cons, List.getElem_cons_succ]
          have hlen : (acc ++ [(g0.inputs.map fun k => acc.getD k 0).foldr max 0 + 1]).length + j =
              acc.length + (j + 1) := by
            rw [List.length_append, List.length_singleton]; omega
          rw [← hlen]
          exact ih (acc ++ [(g0.inputs.map fun k => acc.getD k 0).foldr max 0 + 1]) j
            (by simp only [List.length_cons] at hj; omega)
            (fun a ha => by rw [hlen]; exact hlt a ha)

private def wireTree (m : ℕ) (ψ : Circuit)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ)) :
    (w : ℕ) → w < m + ψ.gates.length → FTree m
  | w, hw =>
      if h : w < m then
        .leaf ⟨w, h⟩
      else
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        let g := ψ.gates.get j
        have hlen : g.inputs.length = 2 := h2 g (List.get_mem ψ.gates j)
        let a := g.inputs[0]'(by omega)
        let b := g.inputs[1]'(by omega)
        have ha : a < w := by
          have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by
          have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
        let isAnd : Bool := match g.op with | GateOp.and => true | _ => false
        .node isAnd
          (wireTree m ψ h2 hacyc a (by omega))
          (wireTree m ψ h2 hacyc b (by omega))
termination_by w => w

private def wireUsed (m : ℕ) (ψ : Circuit)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ)) :
    (w : ℕ) → w < m + ψ.gates.length → Finset (Fin ψ.gates.length)
  | w, hw =>
      if h : w < m then
        ∅
      else
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        let g := ψ.gates.get j
        have hlen : g.inputs.length = 2 := h2 g (List.get_mem ψ.gates j)
        let a := g.inputs[0]'(by omega)
        let b := g.inputs[1]'(by omega)
        have ha : a < w := by
          have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by
          have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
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
        have ha : a < w := by
          have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by
          have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
        have hj_mem : j ∈ wireUsed m ψ h2 hacyc w hw := by
          rw [wireUsed, dif_neg hlt]; exact Finset.mem_insert_self j _
        have ha_sub : wireUsed m ψ h2 hacyc a (by omega) ⊆ wireUsed m ψ h2 hacyc w hw := by
          intro x hx; rw [wireUsed, dif_neg hlt]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
        have hb_sub : wireUsed m ψ h2 hacyc b (by omega) ⊆ wireUsed m ψ h2 hacyc w hw := by
          intro x hx; rw [wireUsed, dif_neg hlt]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
        rcases hk' with rfl | hka | hkb
        · dsimp [j] at hkw; omega
        · have hle := wireUsed_le m ψ h2 hacyc a (by omega) k hka
          by_cases heq : m + (k : ℕ) = a
          · refine ⟨j, hj_mem, by dsimp [j]; omega, ?_⟩
            rw [heq]; exact List.getElem_mem _
          · rcases ih a ha (by omega) k hka (by omega) with ⟨p, hp, hkp, hpin⟩
            exact ⟨p, ha_sub hp, hkp, hpin⟩
        · have hle := wireUsed_le m ψ h2 hacyc b (by omega) k hkb
          by_cases heq : m + (k : ℕ) = b
          · refine ⟨j, hj_mem, by dsimp [j]; omega, ?_⟩
            rw [heq]; exact List.getElem_mem _
          · rcases ih b hb (by omega) k hkb (by omega) with ⟨p, hp, hkp, hpin⟩
            exact ⟨p, hb_sub hp, hkp, hpin⟩

private lemma list_sum_count_ge_two {gs : List Gate} {v : ℕ}
    (p1 p2 : Fin gs.length) (hne : p1 ≠ p2)
    (h1 : v ∈ (gs.get p1).inputs) (h2 : v ∈ (gs.get p2).inputs) :
    2 ≤ (gs.map (fun g => g.inputs.count v)).sum := by
  have hsum : (gs.map (fun g => g.inputs.count v)).sum =
      ∑ i : Fin gs.length, (gs.get i).inputs.count v := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  rw [hsum]
  have hc1 : 1 ≤ (gs.get p1).inputs.count v := List.count_pos_iff.mpr h1
  have hc2 : 1 ≤ (gs.get p2).inputs.count v := List.count_pos_iff.mpr h2
  have hpair : ∑ i ∈ ({p1, p2} : Finset (Fin gs.length)), (gs.get i).inputs.count v ≤
      ∑ i : Fin gs.length, (gs.get i).inputs.count v :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [Finset.sum_pair hne] at hpair
  omega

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
        have ha : a < w := by
          have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by
          have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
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
                have hle_sum := List.le_sum_of_mem hmem
                omega
              omega
            · rcases wireUsed_parent m ψ h2 hacyc b (by omega) k hkb (by omega) with
                ⟨p, hp, _, hpin⟩
              have hpne : p ≠ j := by
                intro heq; subst heq
                have := wireUsed_le m ψ h2 hacyc b (by omega) j hp
                dsimp [j] at this; omega
              have hj_in : m + (k : ℕ) ∈ (ψ.gates.get j).inputs := by
                rw [ha_eq]; exact List.getElem_mem _
              have h2c := list_sum_count_ge_two p j hpne hpin hj_in
              omega
          · by_cases hb_eq : m + (k : ℕ) = b
            · rcases wireUsed_parent m ψ h2 hacyc a (by omega) k hka (by omega) with
                ⟨p, hp, _, hpin⟩
              have hpne : p ≠ j := by
                intro heq; subst heq
                have := wireUsed_le m ψ h2 hacyc a (by omega) j hp
                dsimp [j] at this; omega
              have hj_in : m + (k : ℕ) ∈ (ψ.gates.get j).inputs := by
                rw [hb_eq]; exact List.getElem_mem _
              have h2c := list_sum_count_ge_two p j hpne hpin hj_in
              omega
            · rcases wireUsed_parent m ψ h2 hacyc a (by omega) k hka (by omega) with
                ⟨p1, hp1, hkp1, hp1in⟩
              rcases wireUsed_parent m ψ h2 hacyc b (by omega) k hkb (by omega) with
                ⟨p2, hp2, hkp2, hp2in⟩
              have hpne : p1 ≠ p2 := by
                intro heq; subst heq
                have hmem : p1 ∈ Ua ∩ Ub := Finset.mem_inter.mpr ⟨hp1, hp2⟩
                have hle := Finset.le_max' (Ua ∩ Ub) p1 hmem
                have : (p1 : ℕ) ≤ (k : ℕ) := hle
                omega
              have h2c := list_sum_count_ge_two p1 p2 hpne hp1in hp2in
              omega
        simp only [FTree.numLeaves]
        rw [ih a ha (by omega), ih b hb (by omega),
          Finset.card_insert_of_notMem hj_not_mem, Finset.card_union_of_disjoint hdisj]
        change (Ua.card + 1) + (Ub.card + 1) = Ua.card + Ub.card + 1 + 1
        omega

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
      · rw [dif_pos hlt]
        simp only [FTree.eval, Circuit.wires]
        rw [wires_getD_lt_foldl ψ.gates (List.ofFn x) w (by simp [hlt])]
        simp [List.getD_eq_getElem?_getD, hlt]
      · rw [dif_neg hlt]
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        have hlen : (ψ.gates.get j).inputs.length = 2 := h2 _ (List.get_mem ψ.gates j)
        let a := (ψ.gates.get j).inputs[0]'(by omega)
        let b := (ψ.gates.get j).inputs[1]'(by omega)
        have ha : a < w := by
          have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by
          have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
        have hval := wires_gate_val ψ.gates (List.ofFn x) (w - m) (by omega) (by
          intro u hu
          have := hacyc j u (by simpa [j] using hu)
          rw [List.length_ofFn]; dsimp [j] at this; exact this)
        have hw_eq : (List.ofFn x).length + (w - m) = w := by rw [List.length_ofFn]; omega
        rw [hw_eq] at hval
        rw [Circuit.wires, hval]
        have hinputs : ψ.gates[w - m].inputs = [a, b] := by
          have hget : ψ.gates[w - m] = ψ.gates.get j := rfl
          rw [hget]
          apply List.ext_getElem
          · simpa using hlen
          · intro idx hidx _
            have hidx2 : idx < 2 := by omega
            interval_cases idx <;> rfl
        rw [hinputs]
        have hop := (hM (ψ.gates.get j) (List.get_mem ψ.gates j)).1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
        have hget : ψ.gates[w - m] = ψ.gates.get j := rfl
        rw [hget]
        change (FTree.node (match (ψ.gates.get j).op with | GateOp.and => true | _ => false)
          (wireTree m ψ h2 hacyc a (by omega)) (wireTree m ψ h2 hacyc b (by omega))).eval x = _
        rcases hop with hop_and | hop_or
        · simp only [hop_and, FTree.eval, List.map_cons, List.map_nil, GateOp.eval,
            List.all_cons, List.all_nil, id_eq, Bool.and_true]
          rw [ih a ha (by omega), ih b hb (by omega)]
          rfl
        · simp only [hop_or, FTree.eval, List.map_cons, List.map_nil, GateOp.eval,
            List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [ih a ha (by omega), ih b hb (by omega)]
          rfl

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
      · rw [dif_pos hlt]
        simp only [FTree.depth, Circuit.depths]
        rw [depths_getD_lt_foldl ψ.gates (List.replicate m 0) w (by simp [hlt])]
        simp [List.getD_eq_getElem?_getD, hlt]
      · rw [dif_neg hlt]
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        have hlen : (ψ.gates.get j).inputs.length = 2 := h2 _ (List.get_mem ψ.gates j)
        let a := (ψ.gates.get j).inputs[0]'(by omega)
        let b := (ψ.gates.get j).inputs[1]'(by omega)
        have ha : a < w := by
          have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by
          have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
        have hval := depths_gate_val ψ.gates (List.replicate m 0) (w - m) (by omega) (by
          intro u hu
          have := hacyc j u (by simpa [j] using hu)
          rw [List.length_replicate]; dsimp [j] at this; exact this)
        have hw_eq : (List.replicate m 0).length + (w - m) = w := by rw [List.length_replicate]; omega
        rw [hw_eq] at hval
        rw [Circuit.depths, hval]
        have hinputs : ψ.gates[w - m].inputs = [a, b] := by
          have hget : ψ.gates[w - m] = ψ.gates.get j := rfl
          rw [hget]
          apply List.ext_getElem
          · simpa using hlen
          · intro idx hidx _
            have hidx2 : idx < 2 := by omega
            interval_cases idx <;> rfl
        rw [hinputs]
        change (FTree.node (match (ψ.gates.get j).op with | GateOp.and => true | _ => false)
          (wireTree m ψ h2 hacyc a (by omega)) (wireTree m ψ h2 hacyc b (by omega))).depth = _
        simp only [FTree.depth, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          Nat.max_zero]
        rw [ih a ha (by omega), ih b hb (by omega)]
        rfl

private def subAt? {n : ℕ} (t : FTree n) : List Bool → Option (FTree n)
  | [] => some t
  | b :: q =>
      match subAt? t q with
      | some (.node _ l r) => some (if b then r else l)
      | _ => none

private lemma subAt?_drop {n : ℕ} (t : FTree n) :
    ∀ (p : List Bool) (u : FTree n), subAt? t p = some u →
      ∀ k : ℕ, ∃ v : FTree n, subAt? t (p.drop k) = some v := by
  intro p
  induction p with
  | nil =>
      intro u hu k
      simp only [List.drop_nil]; exact ⟨u, hu⟩
  | cons b q ih =>
      intro u hu k
      cases k with
      | zero => exact ⟨u, hu⟩
      | succ k =>
          simp only [List.drop_succ_cons]
          simp only [subAt?] at hu
          cases hq : subAt? t q with
          | none => rw [hq] at hu; cases hu
          | some w => exact ih w hq k

private lemma subAt?_len_le_depth {n : ℕ} :
    ∀ (t : FTree n) (p : List Bool) (u : FTree n),
      subAt? t p = some u → p.length + u.depth ≤ t.depth := by
  have hgen : ∀ (p : List Bool) (t u : FTree n),
      subAt? t p = some u → p.length + u.depth ≤ t.depth := by
    intro p
    induction p with
    | nil =>
        intro t u hu
        simp only [subAt?, Option.some.injEq] at hu
        subst hu; simp
    | cons b q ih =>
        intro t u hu
        simp only [subAt?] at hu
        cases hq : subAt? t q with
        | none => rw [hq] at hu; cases hu
        | some w =>
            rw [hq] at hu
            cases w with
            | leaf i => cases hu
            | node isAnd l r =>
                simp only [Option.some.injEq] at hu
                have h1 := ih t (.node isAnd l r) hq
                simp only [FTree.depth] at h1
                cases b
                · simp only [Bool.false_eq_true, ↓reduceIte] at hu
                  subst hu; simp only [List.length_cons]; omega
                · simp only [↓reduceIte] at hu
                  subst hu; simp only [List.length_cons]; omega
  intro t p u hu
  exact hgen p t u hu

private def stepVal {n : ℕ} (t : FTree n) (x : Fin n → Bool) : List Bool → Bool
  | [] => true
  | b :: q =>
      match subAt? t q with
      | some (.node true l r) => if b then l.eval x else r.eval x
      | _ => true

private def pathAnd {n : ℕ} (t : FTree n) (x : Fin n → Bool) (p : List Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => stepVal t x p && pathAnd t x p.tail k

private lemma pathAnd_add {n : ℕ} (t : FTree n) (x : Fin n → Bool) :
    ∀ (a b : ℕ) (p : List Bool),
      pathAnd t x p (a + b) = (pathAnd t x p a && pathAnd t x (p.drop a) b) := by
  intro a
  induction a with
  | zero => intro b p; simp [pathAnd]
  | succ a ih =>
      intro b p
      rw [Nat.succ_add, pathAnd, pathAnd, ih b p.tail]
      have hdrop : p.tail.drop a = p.drop (a + 1) := by
        cases p <;> simp
      rw [hdrop, Bool.and_assoc]

private lemma pathAnd_overlap {n : ℕ} (t : FTree n) (x : Fin n → Bool) (p : List Bool)
    {a b len : ℕ} (ha : a ≤ len) (hb : b ≤ len) (hsum : len ≤ a + b) :
    pathAnd t x p len = (pathAnd t x p a && pathAnd t x (p.drop (len - b)) b) := by
  let d1 := len - b
  let d2 := a + b - len
  let d3 := len - a
  have hd1 : len - b = d1 := rfl
  have h1 : len = d1 + (d2 + d3) := by omega
  have h2 : a = d1 + d2 := by omega
  have h3 : b = d2 + d3 := by omega
  rw [hd1, h1, pathAnd_add, pathAnd_add]
  have hL : pathAnd t x p a = (pathAnd t x p d1 && pathAnd t x (p.drop d1) d2) := by
    rw [h2, pathAnd_add]
  have hR : pathAnd t x (p.drop d1) b =
      (pathAnd t x (p.drop d1) d2 && pathAnd t x ((p.drop d1).drop d2) d3) := by
    rw [h3, pathAnd_add]
  rw [hL, hR]
  cases pathAnd t x p d1 <;> cases pathAnd t x (p.drop d1) d2 <;>
    cases pathAnd t x ((p.drop d1).drop d2) d3 <;> rfl

private lemma pathAnd_true_imp_eval_true {n : ℕ} (t : FTree n) (x : Fin n → Bool) :
    ∀ (len : ℕ) (p : List Bool) (u v : FTree n),
      len ≤ p.length →
      subAt? t p = some u →
      subAt? t (p.drop len) = some v →
      u.eval x = true →
      pathAnd t x p len = true →
      v.eval x = true := by
  intro len
  induction len with
  | zero =>
      intro p u v _ hp hv hu _
      simp only [List.drop_zero] at hv
      rw [hp] at hv; injection hv with huv; subst huv; exact hu
  | succ len ih =>
      intro p u v hlen hp hv hu hpa
      cases p with
      | nil => simp at hlen
      | cons b q =>
          simp only [List.drop_succ_cons] at hv
          simp only [pathAnd, List.tail_cons, Bool.and_eq_true] at hpa
          have hp' := hp
          simp only [subAt?] at hp'
          cases hq : subAt? t q with
          | none => rw [hq] at hp'; cases hp'
          | some w =>
              rw [hq] at hp'
              cases w with
              | leaf _ => cases hp'
              | node isAnd l r =>
                  simp only [Option.some.injEq] at hp'
                  have hstep := hpa.1
                  simp only [stepVal, hq] at hstep
                  have hw_true : (FTree.node isAnd l r).eval x = true := by
                    cases b
                    · simp only [Bool.false_eq_true, ↓reduceIte] at hp' hstep
                      subst hp'
                      cases isAnd
                      · simp [FTree.eval, hu]
                      · simp [FTree.eval, hu, hstep]
                    · simp only [↓reduceIte] at hp' hstep
                      subst hp'
                      cases isAnd
                      · simp [FTree.eval, hu]
                      · simp [FTree.eval, hu, hstep]
                  exact ih q (.node isAnd l r) v (by simp only [List.length_cons] at hlen; omega) hq hv hw_true hpa.2

private lemma raise_along_path {n : ℕ} (t : FTree n) (i : Fin n) (x : Fin n → Bool) :
    ∀ (len : ℕ) (p : List Bool) (u v : FTree n),
      len ≤ p.length →
      subAt? t p = some u →
      subAt? t (p.drop len) = some v →
      (∀ k < len, match p.drop k with
        | b :: q => match subAt? t q with
            | some (.node _ l r) => (if b then l.occ i else r.occ i) = 0
            | _ => True
        | [] => True) →
      v.eval (Function.update x i true) =
        (v.eval x || (u.eval (Function.update x i true) && pathAnd t x p len)) := by
  intro len
  induction len with
  | zero =>
      intro p u v _ hp hq _
      simp only [List.drop_zero] at hq
      rw [hp] at hq
      injection hq with huv
      subst huv
      simp only [pathAnd, Bool.and_true]
      have hmono : u.eval x = true → u.eval (Function.update x i true) = true :=
        FTree.eval_mono (fun j hj => by
          by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update, hji, hj]) u
      cases h1 : u.eval x <;> cases h2 : u.eval (Function.update x i true) <;> simp_all
  | succ len ih =>
      intro p u v hlen hp hv hnoocc
      cases p with
      | nil => simp at hlen
      | cons b q =>
          simp only [List.drop_succ_cons] at hv
          have hp' := hp
          simp only [subAt?] at hp'
          cases hq : subAt? t q with
          | none => rw [hq] at hp'; cases hp'
          | some w =>
              rw [hq] at hp'
              cases w with
              | leaf _ => cases hp'
              | node isAnd l r =>
                  simp only [Option.some.injEq] at hp'
                  have hstep_occ := hnoocc 0 (Nat.zero_lt_succ len)
                  simp only [List.drop_zero, hq] at hstep_occ
                  have hih := ih q (.node isAnd l r) v (by simp only [List.length_cons] at hlen; omega) hq hv (by
                    intro k hk
                    have := hnoocc (k + 1) (by omega)
                    simpa [List.drop_succ_cons] using this)
                  have hv_imp : (FTree.node isAnd l r).eval x = true → pathAnd t x q len = true → v.eval x = true :=
                    pathAnd_true_imp_eval_true t x len q (.node isAnd l r) v
                      (by simp only [List.length_cons] at hlen; omega) hq hv
                  rw [hih, pathAnd]
                  simp only [List.tail_cons, stepVal, hq]
                  cases b
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hp' hstep_occ ⊢
                    subst hp'
                    have hr_eq : r.eval (Function.update x i true) = r.eval x :=
                      FTree.eval_update_eq_of_occ_zero i x true r hstep_occ
                    cases isAnd
                    · simp only [FTree.eval, hr_eq, Bool.true_and]
                      cases hvx : v.eval x
                      · cases hP : pathAnd t x q len
                        · simp
                        · have hnotw : (l.eval x || r.eval x) = false := by
                            cases h : (l.eval x || r.eval x)
                            · rfl
                            · exfalso; have := hv_imp h hP; rw [hvx] at this; cases this
                          have hrf : r.eval x = false := by
                            cases hr : r.eval x
                            · rfl
                            · rw [hr, Bool.or_true] at hnotw; cases hnotw
                          simp [hrf]
                      · simp
                    · simp only [FTree.eval, hr_eq]
                      cases v.eval x <;> cases r.eval x <;>
                        cases l.eval (Function.update x i true) <;> cases pathAnd t x q len <;> rfl
                  · simp only [↓reduceIte] at hp' hstep_occ ⊢
                    subst hp'
                    have hl_eq : l.eval (Function.update x i true) = l.eval x :=
                      FTree.eval_update_eq_of_occ_zero i x true l hstep_occ
                    cases isAnd
                    · simp only [FTree.eval, hl_eq, Bool.true_and]
                      cases hvx : v.eval x
                      · cases hP : pathAnd t x q len
                        · simp
                        · have hnotw : (l.eval x || r.eval x) = false := by
                            cases h : (l.eval x || r.eval x)
                            · rfl
                            · exfalso; have := hv_imp h hP; rw [hvx] at this; cases this
                          have hlf : l.eval x = false := by
                            cases hl : l.eval x
                            · rfl
                            · rw [hl, Bool.true_or] at hnotw; cases hnotw
                          simp [hlf]
                      · simp
                    · simp only [FTree.eval, hl_eq]
                      cases v.eval x <;> cases l.eval x <;>
                        cases r.eval (Function.update x i true) <;> cases pathAnd t x q len <;> rfl

private def allPaths {n : ℕ} : FTree n → List Bool → List (List Bool)
  | .leaf _, p => [p]
  | .node _ l r, p => p :: (allPaths l (false :: p) ++ allPaths r (true :: p))

private lemma allPaths_len {n : ℕ} :
    ∀ (t : FTree n) (p : List Bool), (allPaths t p).length = 2 * t.numLeaves - 1
  | .leaf _, _ => rfl
  | .node _ l r, p => by
      simp only [allPaths, List.length_cons, List.length_append, FTree.numLeaves,
        allPaths_len l, allPaths_len r]
      have hl : 1 ≤ l.numLeaves := l.numLeaves_pos
      have hr : 1 ≤ r.numLeaves := r.numLeaves_pos
      omega

private lemma mem_allPaths_iff {n : ℕ} (t : FTree n) :
    ∀ (p : List Bool), p ∈ allPaths t [] ↔ (subAt? t p).isSome := by
  have hgen : ∀ (u : FTree n) (base p : List Bool),
      p ∈ allPaths u base ↔
        ∃ suffix : List Bool, p = suffix ++ base ∧ (subAt? u suffix).isSome := by
    intro u
    induction u with
    | leaf v =>
        intro base p
        simp only [allPaths, List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨[], rfl, by simp [subAt?]⟩
        · rintro ⟨suf, rfl, hs⟩
          cases suf with
          | nil => rfl
          | cons b q =>
              simp only [subAt?] at hs
              cases hq : subAt? (.leaf v) q with
              | none => rw [hq] at hs; simp at hs
              | some w =>
                  rw [hq] at hs
                  cases w with
                  | leaf _ => simp at hs
                  | node _ _ _ =>
                      exfalso

                      have hdep := subAt?_len_le_depth (.leaf v) q _ hq
                      simp [FTree.depth] at hdep
    | node isAnd l r ihl ihr =>
        intro base p
        simp only [allPaths, List.mem_cons, List.mem_append, ihl, ihr]
        constructor
        · rintro (rfl | ⟨suf, rfl, hs⟩ | ⟨suf, rfl, hs⟩)
          · exact ⟨[], rfl, by simp [subAt?]⟩
          · refine ⟨suf ++ [false], by simp [List.append_assoc], ?_⟩
            have hsub : ∀ (s : List Bool), subAt? (.node isAnd l r) (s ++ [false]) = subAt? l s := by
              intro s
              induction s with
              | nil => simp [subAt?]
              | cons c qs ihs => simp [List.cons_append, subAt?, ihs]
            rw [hsub suf]; exact hs
          · refine ⟨suf ++ [true], by simp [List.append_assoc], ?_⟩
            have hsub : ∀ (s : List Bool), subAt? (.node isAnd l r) (s ++ [true]) = subAt? r s := by
              intro s
              induction s with
              | nil => simp [subAt?]
              | cons c qs ihs => simp [List.cons_append, subAt?, ihs]
            rw [hsub suf]; exact hs
        · rintro ⟨suf, rfl, hs⟩
          cases hrev : suf.reverse with
          | nil =>
              have hsuf : suf = [] := List.reverse_eq_nil_iff.mp hrev
              subst hsuf; left; rfl
          | cons b rev_q =>
              have hsuf : suf = rev_q.reverse ++ [b] := by
                have := congrArg List.reverse hrev
                simpa using this
              rw [hsuf] at hs ⊢
              cases b
              · right; left
                have hsub : ∀ (s : List Bool), subAt? (.node isAnd l r) (s ++ [false]) = subAt? l s := by
                  intro s
                  induction s with
                  | nil => simp [subAt?]
                  | cons c qs ihs => simp [List.cons_append, subAt?, ihs]
                rw [hsub] at hs
                exact ⟨rev_q.reverse, by simp [List.append_assoc], hs⟩
              · right; right
                have hsub : ∀ (s : List Bool), subAt? (.node isAnd l r) (s ++ [true]) = subAt? r s := by
                  intro s
                  induction s with
                  | nil => simp [subAt?]
                  | cons c qs ihs => simp [List.cons_append, subAt?, ihs]
                rw [hsub] at hs
                exact ⟨rev_q.reverse, by simp [List.append_assoc], hs⟩
  intro p
  rw [hgen t [] p]
  simp

private def evalWire (n : ℕ) (gs : List Gate) (x : Fin n → Bool) (w : ℕ) : Bool :=
  (Circuit.mk gs w).eval (List.ofFn x)

private lemma evalWire_input (n : ℕ) (gs : List Gate) (x : Fin n → Bool) (i : Fin n) :
    evalWire n gs x i.val = x i := by
  simp only [evalWire, Circuit.eval, Circuit.wires]
  rw [wires_getD_lt_foldl gs (List.ofFn x) i.val (by simp [i.isLt])]
  simp [List.getD_eq_getElem?_getD, i.isLt]

private lemma evalWire_append (n : ℕ) (gs gs' : List Gate) (x : Fin n → Bool) (w : ℕ)
    (hw : w < n + gs.length) :
    evalWire n (gs ++ gs') x w = evalWire n gs x w := by
  simp only [evalWire, Circuit.eval, Circuit.wires, List.foldl_append]
  have hlen : (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (List.ofFn x)).length = n + gs.length := by
    rw [wires_len_foldl, List.length_ofFn]
  exact wires_getD_lt_foldl gs' _ w (by omega)

private lemma evalWire_addConstTrue (n : ℕ) (gs : List Gate) (x : Fin n → Bool) :
    evalWire n (gs ++ [{ op := GateOp.and, inputs := [] }]) x (n + gs.length) = true := by
  simp only [evalWire, Circuit.eval, Circuit.wires, List.foldl_append, List.foldl_cons,
    List.foldl_nil, List.map_nil, GateOp.eval, List.all_nil]
  set acc := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn x)
  have hlen : acc.length = n + gs.length := by rw [wires_len_foldl, List.length_ofFn]
  change (acc ++ [true]).getD (n + gs.length) false = true
  rw [← hlen]
  simp [List.getD_eq_getElem?_getD]

private lemma evalWire_addBin (n : ℕ) (gs : List Gate) (isAnd : Bool) (a b : ℕ) (x : Fin n → Bool) :
    evalWire n (gs ++ [{ op := if isAnd then GateOp.and else GateOp.or, inputs := [a, b] }])
      x (n + gs.length) =
      (if isAnd then evalWire n gs x a && evalWire n gs x b
       else evalWire n gs x a || evalWire n gs x b) := by
  simp only [evalWire, Circuit.eval, Circuit.wires, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  set acc := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn x)
  have hlen : acc.length = n + gs.length := by rw [wires_len_foldl, List.length_ofFn]
  rw [← hlen]
  have hlast : (acc ++ [(if isAnd then GateOp.and else GateOp.or).eval
      ([a, b].map fun i => acc.getD i false)]).getD acc.length false =
      (if isAnd then GateOp.and else GateOp.or).eval ([a, b].map fun i => acc.getD i false) := by
    simp [List.getD_eq_getElem?_getD]
  rw [hlast]
  cases isAnd <;> simp [GateOp.eval]

private lemma mono_append {gs1 gs2 : List Gate}
    (h1 : ∀ g ∈ gs1, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h2 : ∀ g ∈ gs2, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ gs1 ++ gs2, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact h1 g h
  · exact h2 g h

private def buildOrig {n : ℕ} (t : FTree n) (p : List Bool) (gs : List Gate) :
    List Gate × (List Bool → ℕ) :=
  match t with
  | .leaf i => (gs, fun q => if q = p then i.val else 0)
  | .node isAnd l r =>
      let (gs1, m1) := buildOrig l (false :: p) gs
      let (gs2, m2) := buildOrig r (true :: p) gs1
      let wl := m1 (false :: p)
      let wr := m2 (true :: p)
      let w := n + gs2.length
      let gs3 := gs2 ++ [{ op := if isAnd then GateOp.and else GateOp.or, inputs := [wl, wr] }]
      (gs3, fun q => if q = p then w else if q ∈ allPaths l (false :: p) then m1 q else m2 q)

private lemma buildOrig_props {n : ℕ} (t : FTree n) :
    ∀ (p : List Bool) (gs : List Gate)
      (hM : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2),
      let res := buildOrig t p gs
      (∃ ext, res.1 = gs ++ ext ∧ ext.length = t.numLeaves - 1) ∧
      (∀ g ∈ res.1, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
      (∀ q ∈ allPaths t p, res.2 q < n + res.1.length) ∧
      (∀ (x : Fin n → Bool) (suf : List Bool) (u : FTree n),
        subAt? t suf = some u → evalWire n res.1 x (res.2 (suf ++ p)) = u.eval x) := by
  induction t with
  | leaf i =>
      intro p gs hM
      refine ⟨⟨[], by simp [buildOrig], by simp [FTree.numLeaves]⟩, hM, ?_, ?_⟩
      · intro q hq
        simp only [allPaths, List.mem_singleton] at hq
        subst hq
        simp only [buildOrig, ↓reduceIte]
        have := i.isLt; omega
      · intro x suf u hu
        cases suf with
        | nil =>
            simp only [subAt?, Option.some.injEq] at hu
            subst hu
            simp only [List.nil_append, buildOrig, ↓reduceIte]
            exact evalWire_input n gs x i
        | cons b q =>
            exfalso
            have hdep := subAt?_len_le_depth (.leaf i) (b :: q) u hu
            simp [FTree.depth] at hdep
  | node isAnd l r ihl ihr =>
      intro p gs hM
      have h1 := ihl (false :: p) gs hM
      set res1 := buildOrig l (false :: p) gs
      rcases h1 with ⟨⟨ext1, hgs1, hlen1⟩, hM1, hlt1, hev1⟩
      have h2 := ihr (true :: p) res1.1 hM1
      set res2 := buildOrig r (true :: p) res1.1
      rcases h2 with ⟨⟨ext2, hgs2, hlen2⟩, hM2, hlt2, hev2⟩
      set wl := res1.2 (false :: p)
      set wr := res2.2 (true :: p)
      set w := n + res2.1.length
      let g_new : Gate := { op := if isAnd then GateOp.and else GateOp.or, inputs := [wl, wr] }
      have hg_mono : ∀ g ∈ [g_new], g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
        intro g hg; simp only [List.mem_singleton] at hg; subst hg
        cases isAnd <;> simp [g_new]
      have hres_eq : buildOrig (.node isAnd l r) p gs =
          (res2.1 ++ [g_new],
           fun q => if q = p then w else if q ∈ allPaths l (false :: p) then res1.2 q else res2.2 q) := rfl
      have hL_not_p : p ∉ allPaths l (false :: p) := by
        intro hmem
        have hlen_ge : ∀ (u : FTree n) (base q : List Bool), q ∈ allPaths u base → base.length ≤ q.length := by
          intro u
          induction u with
          | leaf _ => intro base q hq; simp only [allPaths, List.mem_singleton] at hq; subst hq; exact le_rfl
          | node _ l' r' ihl' ihr' =>
              intro base q hq
              simp only [allPaths, List.mem_cons, List.mem_append] at hq
              rcases hq with rfl | h | h
              · exact le_rfl
              · have := ihl' (false :: base) q h; simp only [List.length_cons] at this; omega
              · have := ihr' (true :: base) q h; simp only [List.length_cons] at this; omega
        have := hlen_ge l (false :: p) p hmem
        simp only [List.length_cons] at this; omega
      have hLR_disj : ∀ q, q ∈ allPaths l (false :: p) → q ∉ allPaths r (true :: p) := by
        have hlast : ∀ (u : FTree n) (b : Bool) (base q : List Bool),
            q ∈ allPaths u (b :: base) → ∃ pref, q = pref ++ b :: base := by
          intro u
          induction u with
          | leaf _ => intro b base q hq; simp only [allPaths, List.mem_singleton] at hq; exact ⟨[], by simp [hq]⟩
          | node _ l' r' ihl' ihr' =>
              intro b base q hq
              simp only [allPaths, List.mem_cons, List.mem_append] at hq
              rcases hq with rfl | h | h
              · exact ⟨[], rfl⟩
              · rcases ihl' false (b :: base) q h with ⟨pref, rfl⟩
                exact ⟨pref ++ [false], by simp [List.append_assoc]⟩
              · rcases ihr' true (b :: base) q h with ⟨pref, rfl⟩
                exact ⟨pref ++ [true], by simp [List.append_assoc]⟩
        intro q hql hqr
        rcases hlast l false p q hql with ⟨p1, heq1⟩
        rcases hlast r true p q hqr with ⟨p2, heq2⟩
        have heq := heq1.symm.trans heq2
        have h1' : (p1 ++ [false]) ++ p = (p2 ++ [true]) ++ p := by simpa [List.append_assoc] using heq
        have h2' : p1 ++ [false] = p2 ++ [true] := List.append_cancel_right h1'
        have h3' := congrArg List.getLast? h2'
        simp at h3'
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine ⟨ext1 ++ ext2 ++ [g_new], ?_, ?_⟩
        · rw [hres_eq, hgs2, hgs1]; simp [List.append_assoc]
        · simp only [List.length_append, List.length_singleton, hlen1, hlen2, FTree.numLeaves]
          have hl1 : 1 ≤ l.numLeaves := l.numLeaves_pos
          have hr1 : 1 ≤ r.numLeaves := r.numLeaves_pos
          omega
      · rw [hres_eq]; exact mono_append hM2 hg_mono
      · intro q hq
        rw [hres_eq]
        simp only [allPaths, List.mem_cons, List.mem_append] at hq
        rcases hq with rfl | hql | hqr
        · simp only [↓reduceIte, List.length_append, List.length_singleton, w]; omega
        · have hne : q ≠ p := fun h => hL_not_p (h ▸ hql)
          simp only [if_neg hne, if_pos hql, List.length_append, List.length_singleton]
          have := hlt1 q hql
          rw [hgs2, List.length_append]; omega
        · have hne : q ≠ p := by
            intro h; subst h
            have hlen_ge : ∀ (u : FTree n) (base q : List Bool), q ∈ allPaths u base → base.length ≤ q.length := by
              intro u
              induction u with
              | leaf _ => intro base q hq; simp only [allPaths, List.mem_singleton] at hq; subst hq; exact le_rfl
              | node _ l' r' ihl' ihr' =>
                  intro base q hq
                  simp only [allPaths, List.mem_cons, List.mem_append] at hq
                  rcases hq with rfl | h | h
                  · exact le_rfl
                  · have := ihl' (false :: base) q h; simp only [List.length_cons] at this; omega
                  · have := ihr' (true :: base) q h; simp only [List.length_cons] at this; omega
            have := hlen_ge r (true :: q) q hqr
            simp only [List.length_cons] at this; omega
          have hnotl : q ∉ allPaths l (false :: p) := fun hl => hLR_disj q hl hqr
          simp only [if_neg hne, if_neg hnotl, List.length_append, List.length_singleton]
          have := hlt2 q hqr; omega
      · intro x suf u hu
        rw [hres_eq]
        dsimp only
        cases hrev : suf.reverse with
        | nil =>
            have hsuf : suf = [] := List.reverse_eq_nil_iff.mp hrev
            subst hsuf
            simp only [subAt?, Option.some.injEq] at hu
            subst hu
            simp only [List.nil_append, ↓reduceIte, w]
            rw [evalWire_addBin]
            have hhead_mem : ∀ (u : FTree n) (q : List Bool), q ∈ allPaths u q := fun u q => by
              cases u <;> simp [allPaths]
            have hwl_lt : wl < n + res1.1.length := hlt1 (false :: p) (hhead_mem l (false :: p))
            have hwl_ev : evalWire n res2.1 x wl = l.eval x := by
              rw [hgs2, evalWire_append n res1.1 ext2 x wl hwl_lt]
              have := hev1 x [] l (by simp [subAt?])
              simpa [wl] using this
            have hwr_ev : evalWire n res2.1 x wr = r.eval x := by
              have := hev2 x [] r (by simp [subAt?])
              simpa [wr] using this
            rw [hwl_ev, hwr_ev]
            cases isAnd <;> rfl
        | cons b rev_q =>
            have hsuf : suf = rev_q.reverse ++ [b] := by
              have := congrArg List.reverse hrev; simpa using this
            rw [hsuf] at hu ⊢
            have hne : (rev_q.reverse ++ [b]) ++ p ≠ p := by
              intro h
              have hlen := congrArg List.length h
              simp only [List.length_append, List.length_singleton] at hlen
              omega
            rw [if_neg hne]
            have hsubL : ∀ (s : List Bool), subAt? (.node isAnd l r) (s ++ [false]) = subAt? l s := by
              intro s; induction s with | nil => simp [subAt?] | cons c qs ihs => simp [List.cons_append, subAt?, ihs]
            have hsubR : ∀ (s : List Bool), subAt? (.node isAnd l r) (s ++ [true]) = subAt? r s := by
              intro s; induction s with | nil => simp [subAt?] | cons c qs ihs => simp [List.cons_append, subAt?, ihs]
            have hmem_all : ∀ (u' : FTree n) (base s : List Bool) (w' : FTree n),
                subAt? u' s = some w' → s ++ base ∈ allPaths u' base := by
              intro u'
              induction u' with
              | leaf v =>
                  intro base s w' hsw
                  cases s with
                  | nil => simp [allPaths]
                  | cons c qs =>
                      exfalso; have := subAt?_len_le_depth (.leaf v) (c :: qs) w' hsw; simp [FTree.depth] at this
              | node b' l' r' ihl' ihr' =>
                  intro base s w' hsw
                  cases hr' : s.reverse with
                  | nil =>
                      have hs0 : s = [] := List.reverse_eq_nil_iff.mp hr'
                      subst hs0; simp [allPaths]
                  | cons c q' =>
                      have hs1 : s = q'.reverse ++ [c] := by have := congrArg List.reverse hr'; simpa using this
                      rw [hs1] at hsw ⊢
                      cases c
                      · have hsub1 : ∀ (s' : List Bool), subAt? (.node b' l' r') (s' ++ [false]) = subAt? l' s' := by
                          intro s'; induction s' with | nil => simp [subAt?] | cons d ds ihd => simp [List.cons_append, subAt?, ihd]
                        rw [hsub1] at hsw
                        simp only [allPaths, List.mem_cons, List.mem_append, List.append_assoc, List.singleton_append]
                        right; left; exact ihl' (false :: base) q'.reverse w' hsw
                      · have hsub1 : ∀ (s' : List Bool), subAt? (.node b' l' r') (s' ++ [true]) = subAt? r' s' := by
                          intro s'; induction s' with | nil => simp [subAt?] | cons d ds ihd => simp [List.cons_append, subAt?, ihd]
                        rw [hsub1] at hsw
                        simp only [allPaths, List.mem_cons, List.mem_append, List.append_assoc, List.singleton_append]
                        right; right; exact ihr' (true :: base) q'.reverse w' hsw
            cases b
            · rw [hsubL] at hu
              have hmemL : (rev_q.reverse ++ [false]) ++ p ∈ allPaths l (false :: p) := by
                simpa [List.append_assoc] using hmem_all l (false :: p) rev_q.reverse u hu
              rw [if_pos hmemL]
              have hlt_q : res1.2 ((rev_q.reverse ++ [false]) ++ p) < n + res1.1.length := hlt1 _ hmemL
              rw [evalWire_append n res2.1 [g_new] x _ (by rw [hgs2, List.length_append]; omega),
                hgs2, evalWire_append n res1.1 ext2 x _ hlt_q]
              simpa [List.append_assoc] using hev1 x rev_q.reverse u hu
            · rw [hsubR] at hu
              have hmemR : (rev_q.reverse ++ [true]) ++ p ∈ allPaths r (true :: p) := by
                simpa [List.append_assoc] using hmem_all r (true :: p) rev_q.reverse u hu
              have hnotL : (rev_q.reverse ++ [true]) ++ p ∉ allPaths l (false :: p) :=
                fun hl => hLR_disj _ hl hmemR
              rw [if_neg hnotL]
              have hlt_q : res2.2 ((rev_q.reverse ++ [true]) ++ p) < n + res2.1.length := hlt2 _ hmemR
              rw [evalWire_append n res2.1 [g_new] x _ hlt_q]
              simpa [List.append_assoc] using hev2 x rev_q.reverse u hu

private def buildJumpLevel (n : ℕ) (shift : ℕ) (prev : List Bool → ℕ)
    (paths : List (List Bool)) (gs : List Gate) : List Gate × (List Bool → ℕ) :=
  paths.foldl
    (fun (acc : List Gate × (List Bool → ℕ)) p =>
      let w := n + acc.1.length
      let g : Gate := { op := GateOp.and, inputs := [prev p, prev (p.drop shift)] }
      (acc.1 ++ [g], fun q => if q = p then w else acc.2 q))
    (gs, prev)

private lemma pathAnd_nil {n : ℕ} (t : FTree n) (x : Fin n → Bool) :
    ∀ m : ℕ, pathAnd t x [] m = true
  | 0 => rfl
  | m + 1 => by simp [pathAnd, stepVal, pathAnd_nil t x m]

private lemma drop_mem_allPaths {n : ℕ} (t : FTree n) (p : List Bool) (hp : p ∈ allPaths t []) (k : ℕ) :
    p.drop k ∈ allPaths t [] := by
  rw [mem_allPaths_iff] at hp ⊢
  rcases Option.isSome_iff_exists.mp hp with ⟨u, hu⟩
  rcases subAt?_drop t p u hu k with ⟨v, hv⟩
  simp [hv]

private lemma buildJumpLevel_props (n : ℕ) (shift : ℕ) (prev : List Bool → ℕ)
    (t : FTree n)
    (paths : List (List Bool)) (gs : List Gate)
    (hpaths_sub : ∀ p ∈ paths, p ∈ allPaths t [])
    (hM : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hprev_lt : ∀ p, prev p < n + gs.length)
    (hprev_ev : ∀ x p, p ∈ allPaths t [] → evalWire n gs x (prev p) = pathAnd t x p shift) :
    let res := buildJumpLevel n shift prev paths gs
    (∃ ext, res.1 = gs ++ ext ∧ ext.length = paths.length) ∧
    (∀ g ∈ res.1, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
    (∀ p, res.2 p < n + res.1.length) ∧
    (∀ x p, p ∈ paths → evalWire n res.1 x (res.2 p) = pathAnd t x p (shift + shift)) := by
  have hgen : ∀ (ps : List (List Bool)) (accG : List Gate) (accM : List Bool → ℕ),
      (∀ p ∈ ps, p ∈ allPaths t []) →
      (∃ e0, accG = gs ++ e0) →
      (∀ g ∈ accG, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      (∀ p, accM p < n + accG.length) →
      let res := ps.foldl
        (fun (acc : List Gate × (List Bool → ℕ)) p =>
          let w := n + acc.1.length
          let g : Gate := { op := GateOp.and, inputs := [prev p, prev (p.drop shift)] }
          (acc.1 ++ [g], fun q => if q = p then w else acc.2 q))
        (accG, accM)
      (∃ ext, res.1 = accG ++ ext ∧ ext.length = ps.length) ∧
      (∀ g ∈ res.1, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
      (∀ p, res.2 p < n + res.1.length) ∧
      (∀ x p, (p ∈ ps → evalWire n res.1 x (res.2 p) = pathAnd t x p (shift + shift)) ∧
        (p ∉ ps → res.2 p = accM p)) := by
    intro ps
    induction ps with
    | nil =>
        intro accG accM _ _ hMa hlt
        refine ⟨⟨[], by simp, rfl⟩, hMa, hlt,
          fun x p => ⟨fun h => False.elim (List.not_mem_nil h), fun _ => rfl⟩⟩
    | cons p0 ps ih =>
        intro accG accM hps_sub ⟨e0, he0⟩ hMa hlt
        simp only [List.foldl_cons]
        let g0 : Gate := { op := GateOp.and, inputs := [prev p0, prev (p0.drop shift)] }
        let w0 := n + accG.length
        have hg0_mono : ∀ g ∈ [g0], g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
          intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨Or.inl rfl, by simp [g0]⟩
        have hstep := ih (accG ++ [g0]) (fun q => if q = p0 then w0 else accM q)
          (fun p hp => hps_sub p (List.mem_cons_of_mem p0 hp))
          ⟨e0 ++ [g0], by rw [he0, List.append_assoc]⟩
          (mono_append hMa hg0_mono)
          (fun q => by
            split_ifs
            · simp only [w0, List.length_append, List.length_singleton]; omega
            · have := hlt q; simp only [List.length_append, List.length_singleton]; omega)
        rcases hstep with ⟨⟨ext, hext, hlen⟩, hMres, hltres, hevres⟩
        refine ⟨⟨g0 :: ext, by rw [hext]; simp, by simp [hlen]⟩, hMres, hltres, ?_⟩
        intro x p
        constructor
        · intro hp
          by_cases hpin : p ∈ ps
          · exact (hevres x p).1 hpin
          · have hp0 : p = p0 := by
              simp only [List.mem_cons] at hp; rcases hp with rfl | h
              · rfl
              · exact (hpin h).elim
            subst hp0
            have hp_all : p ∈ allPaths t [] := hps_sub p (List.mem_cons_self ..)
            have hdrop_all : p.drop shift ∈ allPaths t [] := drop_mem_allPaths t p hp_all shift
            rw [(hevres x p).2 hpin, if_pos rfl, hext,
              evalWire_append n (accG ++ [g0]) ext x w0 (by simp only [w0, List.length_append, List.length_singleton]; omega)]
            have hbin := evalWire_addBin n accG true (prev p) (prev (p.drop shift)) x
            simp only [↓reduceIte] at hbin
            change evalWire n (accG ++ [g0]) x (n + accG.length) = _
            rw [hbin, he0, evalWire_append n gs e0 x (prev p) (hprev_lt p),
              evalWire_append n gs e0 x (prev (p.drop shift)) (hprev_lt _),
              hprev_ev x p hp_all, hprev_ev x (p.drop shift) hdrop_all, pathAnd_add]
        · intro hnot
          have h1 : p ≠ p0 := fun h => hnot (by simp [h])
          have h2 : p ∉ ps := fun h => hnot (by simp [h])
          rw [(hevres x p).2 h2, if_neg h1]
  have h := hgen paths gs prev hpaths_sub ⟨[], by simp⟩ hM hprev_lt
  exact ⟨h.1, h.2.1, h.2.2.1, fun x p hp => (h.2.2.2 x p).1 hp⟩

private def buildSparseTable (n : ℕ) (t : FTree n) (tTrue : ℕ) (origM : List Bool → ℕ)
    (paths : List (List Bool)) (gs : List Gate) : ℕ → List Gate × (ℕ → List Bool → ℕ)
  | 0 =>
      let lvl0 : List Bool → ℕ := fun p =>
        match p with
        | [] => tTrue
        | b :: q =>
            match subAt? t q with
            | some (.node true _ _) => origM ((!b) :: q)
            | _ => tTrue
      (gs, fun _ => lvl0)
  | j + 1 =>
      let (gs1, tbl1) := buildSparseTable n t tTrue origM paths gs j
      let (gs2, lvlNew) := buildJumpLevel n (2 ^ j) (tbl1 j) paths gs1
      (gs2, fun k => if k = j + 1 then (fun p => if p ∈ paths then lvlNew p else tTrue) else tbl1 k)

private lemma buildSparseTable_props (n : ℕ) (t : FTree n) (tTrue : ℕ) (origM : List Bool → ℕ)
    (gs0 : List Gate)
    (hM0 : ∀ g ∈ gs0, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (htTrue_lt : tTrue < n + gs0.length)
    (htTrue_ev : ∀ x, evalWire n gs0 x tTrue = true)
    (horig_lt : ∀ p ∈ allPaths t [], origM p < n + gs0.length)
    (horig_ev : ∀ x p u, subAt? t p = some u → evalWire n gs0 x (origM p) = u.eval x) :
    let nonRoot := (allPaths t []).filter (fun p => !p.isEmpty)
    ∀ K : ℕ,
      let res := buildSparseTable n t tTrue origM nonRoot gs0 K
      (∃ ext, res.1 = gs0 ++ ext ∧ ext.length = K * nonRoot.length) ∧
      (∀ g ∈ res.1, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
      (∀ k ≤ K, ∀ p, res.2 k p < n + res.1.length) ∧
      (∀ k ≤ K, ∀ x p, p ∈ allPaths t [] → evalWire n res.1 x (res.2 k p) = pathAnd t x p (2 ^ k)) := by
  intro nonRoot K
  induction K with
  | zero =>
      refine ⟨⟨[], by simp [buildSparseTable], by simp⟩, hM0, ?_, ?_⟩
      · intro k _ p
        simp only [buildSparseTable]
        cases p with
        | nil => exact htTrue_lt
        | cons b q =>
            dsimp only
            cases hq : subAt? t q with
            | none => exact htTrue_lt
            | some w =>
                cases w with
                | leaf _ => exact htTrue_lt
                | node isAnd l r =>
                    cases isAnd
                    · exact htTrue_lt
                    · have hmem : (!b) :: q ∈ allPaths t [] := by
                        rw [mem_allPaths_iff]; simp [subAt?, hq]
                      exact horig_lt _ hmem
      · intro k hk x p _
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [buildSparseTable, pow_zero, pathAnd, Bool.and_true]
        cases p with
        | nil => simp [stepVal, htTrue_ev]
        | cons b q =>
            simp only [stepVal]
            cases hq : subAt? t q with
            | none => exact htTrue_ev x
            | some w =>
                cases w with
                | leaf _ => exact htTrue_ev x
                | node isAnd l r =>
                    cases isAnd
                    · exact htTrue_ev x
                    · have hsub : subAt? t ((!b) :: q) = some (if b then l else r) := by
                        cases b <;> simp [subAt?, hq]
                      have hev := horig_ev x ((!b) :: q) (if b then l else r) hsub
                      cases b <;> simpa using hev
  | succ K ih =>
      rcases ih with ⟨⟨ext1, hgs1, hlen1⟩, hM1, hlt1, hev1⟩
      set res1 := buildSparseTable n t tTrue origM nonRoot gs0 K
      have htTrue_lt1 : tTrue < n + res1.1.length := by rw [hgs1, List.length_append]; omega
      have htTrue_ev1 : ∀ x, evalWire n res1.1 x tTrue = true := fun x => by
        rw [hgs1, evalWire_append n gs0 ext1 x tTrue htTrue_lt, htTrue_ev x]
      have hlv := buildJumpLevel_props n (2 ^ K) (res1.2 K) t nonRoot res1.1
        (fun p hp => (List.mem_filter.mp hp).1) hM1
        (hlt1 K le_rfl) (hev1 K le_rfl)
      set res2 := buildJumpLevel n (2 ^ K) (res1.2 K) nonRoot res1.1
      rcases hlv with ⟨⟨ext2, hgs2, hlen2⟩, hM2, hlt2, hev2⟩
      have hres_eq : buildSparseTable n t tTrue origM nonRoot gs0 (K + 1) =
          (res2.1, fun k => if k = K + 1 then (fun p => if p ∈ nonRoot then res2.2 p else tTrue) else res1.2 k) := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine ⟨ext1 ++ ext2, ?_, ?_⟩
        · rw [hres_eq, hgs2, hgs1, List.append_assoc]
        · simp only [List.length_append, hlen1, hlen2]; ring
      · rw [hres_eq]; exact hM2
      · intro k hk p
        rw [hres_eq]; dsimp only
        by_cases hk1 : k = K + 1
        · rw [if_pos hk1]
          split_ifs
          · exact hlt2 p
          · rw [hgs2, List.length_append]; omega
        · rw [if_neg hk1, hgs2, List.length_append]
          have := hlt1 k (by omega) p; omega
      · intro k hk x p hp_all
        rw [hres_eq]; dsimp only
        by_cases hk1 : k = K + 1
        · subst hk1
          rw [if_pos rfl]
          have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ]; ring
          rw [hpow]
          by_cases hmem : p ∈ nonRoot
          · rw [if_pos hmem]
            exact hev2 x p hmem
          · rw [if_neg hmem]
            have hpnil : p = [] := by
              cases p with
              | nil => rfl
              | cons b q =>
                  exfalso
                  exact hmem (List.mem_filter.mpr ⟨hp_all, by simp⟩)
            subst hpnil
            rw [hgs2, evalWire_append n res1.1 ext2 x tTrue htTrue_lt1, htTrue_ev1 x, pathAnd_nil]
        · rw [if_neg hk1, hgs2, evalWire_append n res1.1 ext2 x _ (hlt1 k (by omega) p)]
          exact hev1 k (by omega) x p hp_all

private def queryPathAnd (n : ℕ) (tTrue : ℕ) (tbl : ℕ → List Bool → ℕ)
    (p : List Bool) (len : ℕ) (gs : List Gate) : List Gate × ℕ :=
  if len = 0 then (gs, tTrue)
  else if len = 1 then (gs, tbl 0 p)
  else
    let j := Nat.clog 2 len - 1
    let w := n + gs.length
    let g : Gate := { op := GateOp.and, inputs := [tbl j p, tbl j (p.drop (len - 2 ^ j))] }
    (gs ++ [g], w)

private lemma queryPathAnd_props (n : ℕ) (t : FTree n) (tTrue : ℕ) (tbl : ℕ → List Bool → ℕ)
    (K : ℕ) (gs : List Gate) (p : List Bool) (len : ℕ)
    (hM : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : p ∈ allPaths t [])
    (hlen_bound : len ≤ t.depth)
    (hK : Nat.clog 2 t.depth ≤ K + 1)
    (htTrue_lt : tTrue < n + gs.length)
    (htTrue_ev : ∀ x, evalWire n gs x tTrue = true)
    (htbl_lt : ∀ k ≤ K, ∀ q, tbl k q < n + gs.length)
    (htbl_ev : ∀ k ≤ K, ∀ x q, q ∈ allPaths t [] → evalWire n gs x (tbl k q) = pathAnd t x q (2 ^ k)) :
    let res := queryPathAnd n tTrue tbl p len gs
    (∃ ext, res.1 = gs ++ ext ∧ ext.length ≤ 1) ∧
    (∀ g ∈ res.1, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
    res.2 < n + res.1.length ∧
    (∀ x, evalWire n res.1 x res.2 = pathAnd t x p len) := by
  unfold queryPathAnd
  by_cases h0 : len = 0
  · subst h0
    simp only [↓reduceIte]
    exact ⟨⟨[], by simp, by simp⟩, hM, htTrue_lt, fun x => by rw [htTrue_ev x]; rfl⟩
  · simp only [if_neg h0]
    by_cases h1 : len = 1
    · subst h1
      simp only [↓reduceIte]
      exact ⟨⟨[], by simp, by simp⟩, hM, htbl_lt 0 (Nat.zero_le K) p,
        fun x => by simpa [pow_zero] using htbl_ev 0 (Nat.zero_le K) x p hp⟩
    · simp only [if_neg h1]
      have hlen2 : 2 ≤ len := by omega
      have hclog_pos : 1 ≤ Nat.clog 2 len := by
        have := Nat.clog_mono_right 2 hlen2
        have h2 : Nat.clog 2 2 = 1 := by decide
        omega
      have hclog_le : Nat.clog 2 len ≤ Nat.clog 2 t.depth := Nat.clog_mono_right 2 hlen_bound
      let j := Nat.clog 2 len - 1
      have hj_le : j ≤ K := by omega
      have hj_succ : j + 1 = Nat.clog 2 len := by omega
      have hpow_hi : len ≤ 2 ^ (j + 1) := by rw [hj_succ]; exact Nat.le_pow_clog (by norm_num) len
      have hpow_lo : 2 ^ j < len := by
        have hlt : j < Nat.clog 2 len := by omega
        exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hlt
      let g : Gate := { op := GateOp.and, inputs := [tbl j p, tbl j (p.drop (len - 2 ^ j))] }
      have hg_mono : ∀ g' ∈ [g], g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 := by
        intro g' hg'; simp only [List.mem_singleton] at hg'; subst hg'; exact ⟨Or.inl rfl, by simp [g]⟩
      refine ⟨⟨[g], rfl, by simp⟩, mono_append hM hg_mono,
        by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      intro x
      have hbin := evalWire_addBin n gs true (tbl j p) (tbl j (p.drop (len - 2 ^ j))) x
      simp only [↓reduceIte] at hbin
      change evalWire n (gs ++ [g]) x (n + gs.length) = pathAnd t x p len
      rw [hbin, htbl_ev j hj_le x p hp,
        htbl_ev j hj_le x (p.drop (len - 2 ^ j)) (drop_mem_allPaths t p hp _)]
      have hsum : len ≤ 2 ^ j + 2 ^ j := by rw [pow_succ] at hpow_hi; omega
      exact (pathAnd_overlap t x p (le_of_lt hpow_lo) (le_of_lt hpow_lo) hsum).symm

private def propagateWire (n : ℕ) (tTrue : ℕ) (origM : List Bool → ℕ)
    (tbl : ℕ → List Bool → ℕ) (p : List Bool) (len : ℕ) (wU : ℕ) (gs : List Gate) :
    List Gate × ℕ :=
  if len = 0 then (gs, wU)
  else
    let (gs1, wP) := queryPathAnd n tTrue tbl p len gs
    let wAnd := n + gs1.length
    let gs2 := gs1 ++ [{ op := GateOp.and, inputs := [wU, wP] }]
    let wOr := n + gs2.length
    let gs3 := gs2 ++ [{ op := GateOp.or, inputs := [origM (p.drop len), wAnd] }]
    (gs3, wOr)

private lemma propagateWire_props (n : ℕ) (t : FTree n) (i : Fin n) (tTrue : ℕ)
    (origM : List Bool → ℕ) (tbl : ℕ → List Bool → ℕ)
    (K : ℕ) (gs : List Gate) (p : List Bool) (len : ℕ) (wU : ℕ) (u v : FTree n)
    (hM : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hlen_le : len ≤ p.length)
    (hp_sub : subAt? t p = some u)
    (hq_sub : subAt? t (p.drop len) = some v)
    (hnoocc : ∀ k < len, match p.drop k with
      | b :: q => match subAt? t q with
          | some (.node _ l r) => (if b then l.occ i else r.occ i) = 0
          | _ => True
      | [] => True)
    (hK : Nat.clog 2 t.depth ≤ K + 1)
    (htTrue_lt : tTrue < n + gs.length)
    (htTrue_ev : ∀ x, evalWire n gs x tTrue = true)
    (horig_lt : ∀ q ∈ allPaths t [], origM q < n + gs.length)
    (horig_ev : ∀ x q w, subAt? t q = some w → evalWire n gs x (origM q) = w.eval x)
    (htbl_lt : ∀ k ≤ K, ∀ q, tbl k q < n + gs.length)
    (htbl_ev : ∀ k ≤ K, ∀ x q, q ∈ allPaths t [] → evalWire n gs x (tbl k q) = pathAnd t x q (2 ^ k))
    (hwU_lt : wU < n + gs.length)
    (hwU_ev : ∀ x, evalWire n gs x wU = u.eval (Function.update x i true)) :
    let res := propagateWire n tTrue origM tbl p len wU gs
    (∃ ext, res.1 = gs ++ ext ∧ ext.length ≤ 3) ∧
    (∀ g ∈ res.1, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
    res.2 < n + res.1.length ∧
    (∀ x, evalWire n res.1 x res.2 = v.eval (Function.update x i true)) := by
  unfold propagateWire
  by_cases h0 : len = 0
  · subst h0
    simp only [↓reduceIte]
    simp only [List.drop_zero] at hq_sub
    rw [hp_sub] at hq_sub
    injection hq_sub with huv
    subst huv
    exact ⟨⟨[], by simp, by simp⟩, hM, hwU_lt, hwU_ev⟩
  · simp only [if_neg h0]
    have hp_all : p ∈ allPaths t [] := (mem_allPaths_iff t p).mpr (by simp [hp_sub])
    have hq_all : p.drop len ∈ allPaths t [] := (mem_allPaths_iff t _).mpr (by simp [hq_sub])
    have hlen_dep : len ≤ t.depth := by
      have := subAt?_len_le_depth t p u hp_sub; omega
    have hq := queryPathAnd_props n t tTrue tbl K gs p len hM hp_all hlen_dep hK htTrue_lt
      htTrue_ev htbl_lt htbl_ev
    set res1 := queryPathAnd n tTrue tbl p len gs
    rcases hq with ⟨⟨ext1, hgs1, hlen1⟩, hM1, hlt1, hev1⟩
    let gAnd : Gate := { op := GateOp.and, inputs := [wU, res1.2] }
    let wAnd := n + res1.1.length
    let gs2 := res1.1 ++ [gAnd]
    let gOr : Gate := { op := GateOp.or, inputs := [origM (p.drop len), wAnd] }
    have hgAnd_m : ∀ g ∈ [gAnd], g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
      intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨Or.inl rfl, by simp [gAnd]⟩
    have hgOr_m : ∀ g ∈ [gOr], g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
      intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨Or.inr rfl, by simp [gOr]⟩
    refine ⟨⟨ext1 ++ [gAnd, gOr], ?_, ?_⟩, mono_append (mono_append hM1 hgAnd_m) hgOr_m, ?_, ?_⟩
    · change gs2 ++ [gOr] = gs ++ (ext1 ++ [gAnd, gOr])
      simp only [gs2, hgs1, List.append_assoc, List.cons_append, List.nil_append]
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [gs2, List.length_append, List.length_singleton]; omega
    · intro x
      have hOr := evalWire_addBin n gs2 false (origM (p.drop len)) wAnd x
      simp only [Bool.false_eq_true, ↓reduceIte] at hOr
      change evalWire n (gs2 ++ [gOr]) x (n + gs2.length) = v.eval (Function.update x i true)
      rw [hOr]
      have hAnd := evalWire_addBin n res1.1 true wU res1.2 x
      simp only [↓reduceIte] at hAnd
      have hAnd' : evalWire n gs2 x wAnd =
          (u.eval (Function.update x i true) && pathAnd t x p len) := by
        change evalWire n (res1.1 ++ [gAnd]) x (n + res1.1.length) = _
        rw [hAnd, hgs1, evalWire_append n gs ext1 x wU hwU_lt, hwU_ev x, ← hgs1, hev1 x]
      have horig' : evalWire n gs2 x (origM (p.drop len)) = v.eval x := by
        have hext : gs2 = gs ++ (ext1 ++ [gAnd]) := by simp [gs2, hgs1, List.append_assoc]
        rw [hext, evalWire_append n gs _ x _ (horig_lt _ hq_all), horig_ev x _ v hq_sub]
      rw [horig', hAnd']
      exact (raise_along_path t i x len p u v hlen_le hp_sub hq_sub hnoocc).symm

private def buildRaiseSub {n : ℕ} (tTrue : ℕ) (origM : List Bool → ℕ)
    (tbl : ℕ → List Bool → ℕ) (i : Fin n) :
    FTree n → List Bool → List Gate → List Gate × List Bool × ℕ
  | .leaf _, q, gs => (gs, q, tTrue)
  | .node isAnd l r, q, gs =>
      if l.occ i = 0 then
        buildRaiseSub tTrue origM tbl i r (true :: q) gs
      else if r.occ i = 0 then
        buildRaiseSub tTrue origM tbl i l (false :: q) gs
      else
        let (gs1, pL, wL) := buildRaiseSub tTrue origM tbl i l (false :: q) gs
        let (gs2, wL') := propagateWire n tTrue origM tbl pL (pL.length - (false :: q).length) wL gs1
        let (gs3, pR, wR) := buildRaiseSub tTrue origM tbl i r (true :: q) gs2
        let (gs4, wR') := propagateWire n tTrue origM tbl pR (pR.length - (true :: q).length) wR gs3
        let wOut := n + gs4.length
        let gs5 := gs4 ++ [{ op := if isAnd then GateOp.and else GateOp.or, inputs := [wL', wR'] }]
        (gs5, q, wOut)

private lemma buildRaiseSub_props {n : ℕ} (t : FTree n) (tTrue : ℕ)
    (origM : List Bool → ℕ) (tbl : ℕ → List Bool → ℕ) (K : ℕ) (i : Fin n)
    (hK : Nat.clog 2 t.depth ≤ K + 1) :
    ∀ (u : FTree n) (q : List Bool) (gs : List Gate),
      subAt? t q = some u →
      0 < u.occ i →
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      tTrue < n + gs.length →
      (∀ x, evalWire n gs x tTrue = true) →
      (∀ r ∈ allPaths t [], origM r < n + gs.length) →
      (∀ x r w, subAt? t r = some w → evalWire n gs x (origM r) = w.eval x) →
      (∀ k ≤ K, ∀ r, tbl k r < n + gs.length) →
      (∀ k ≤ K, ∀ x r, r ∈ allPaths t [] → evalWire n gs x (tbl k r) = pathAnd t x r (2 ^ k)) →
      let res := buildRaiseSub tTrue origM tbl i u q gs
      (∃ ext, res.1 = gs ++ ext ∧ ext.length ≤ 7 * (u.occ i - 1)) ∧
      (∀ g ∈ res.1, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
      q.length ≤ res.2.1.length ∧
      res.2.1.drop (res.2.1.length - q.length) = q ∧
      (∃ w : FTree n, subAt? t res.2.1 = some w ∧
        res.2.2 < n + res.1.length ∧
        (∀ x, evalWire n res.1 x res.2.2 = w.eval (Function.update x i true))) ∧
      (∀ k < res.2.1.length - q.length, match res.2.1.drop k with
        | b :: s => match subAt? t s with
            | some (.node _ l r) => (if b then l.occ i else r.occ i) = 0
            | _ => True
        | [] => True) := by
  intro u
  induction u with
  | leaf v =>
      intro q gs hq hocc hM htlt htev holt hoev htblt htbev
      have hvi : v = i := by
        simp only [FTree.occ] at hocc; split_ifs at hocc with h
        · exact h
        · omega
      subst hvi
      refine ⟨⟨[], by simp [buildRaiseSub], by simp [FTree.occ]⟩, hM, le_rfl,
        by simp [buildRaiseSub], ⟨.leaf v, hq, htlt, fun x => by simp [buildRaiseSub, htev x, FTree.eval]⟩,
        fun k hk => by simp [buildRaiseSub] at hk⟩
  | node isAnd l r ihl ihr =>
      intro q gs hq hocc hM htlt htev holt hoev htblt htbev
      have hsubL : subAt? t (false :: q) = some l := by simp [subAt?, hq]
      have hsubR : subAt? t (true :: q) = some r := by simp [subAt?, hq]
      by_cases hl0 : l.occ i = 0
      · have hrpos : 0 < r.occ i := by simp only [FTree.occ] at hocc; omega
        have hrec := ihr (true :: q) gs hsubR hrpos hM htlt htev holt hoev htblt htbev
        rcases hrec with ⟨⟨ext, hgs, hlen⟩, hM1, hqle, hdrop, hw, hno⟩
        have hres_eq : buildRaiseSub tTrue origM tbl i (.node isAnd l r) q gs =
            buildRaiseSub tTrue origM tbl i r (true :: q) gs := by
          simp [buildRaiseSub, hl0]
        rw [hres_eq]
        set p := (buildRaiseSub tTrue origM tbl i r (true :: q) gs).2.1
        have hp_len : q.length + 1 ≤ p.length := by simpa using hqle
        have hdrop_q : p.drop (p.length - q.length) = q := by
          have h1 : p.length - q.length = (p.length - (true :: q).length) + 1 := by
            simp only [List.length_cons]; omega
          rw [h1, ← List.drop_drop, hdrop]; rfl
        refine ⟨⟨ext, hgs, by simp only [FTree.occ]; omega⟩, hM1, ?_, hdrop_q, hw, ?_⟩
        · change q.length ≤ p.length; omega
        · intro k hk
          change k < p.length - q.length at hk
          by_cases hk_lt : k < p.length - (true :: q).length
          · exact hno k hk_lt
          · have hkeq : k = p.length - (true :: q).length := by simp only [List.length_cons] at hk_lt ⊢; omega
            change match p.drop k with | b :: s => _ | [] => True
            rw [hkeq, hdrop]
            simp [hq, hl0]
      · by_cases hr0 : r.occ i = 0
        · have hlpos : 0 < l.occ i := by simp only [FTree.occ] at hocc; omega
          have hrec := ihl (false :: q) gs hsubL hlpos hM htlt htev holt hoev htblt htbev
          rcases hrec with ⟨⟨ext, hgs, hlen⟩, hM1, hqle, hdrop, hw, hno⟩
          have hres_eq : buildRaiseSub tTrue origM tbl i (.node isAnd l r) q gs =
              buildRaiseSub tTrue origM tbl i l (false :: q) gs := by
            simp [buildRaiseSub, hl0, hr0]
          rw [hres_eq]
          set p := (buildRaiseSub tTrue origM tbl i l (false :: q) gs).2.1
          have hp_len : q.length + 1 ≤ p.length := by simpa using hqle
          have hdrop_q : p.drop (p.length - q.length) = q := by
            have h1 : p.length - q.length = (p.length - (false :: q).length) + 1 := by
              simp only [List.length_cons]; omega
            rw [h1, ← List.drop_drop, hdrop]; rfl
          refine ⟨⟨ext, hgs, by simp only [FTree.occ]; omega⟩, hM1, ?_, hdrop_q, hw, ?_⟩
          · change q.length ≤ p.length; omega
          · intro k hk
            change k < p.length - q.length at hk
            by_cases hk_lt : k < p.length - (false :: q).length
            · exact hno k hk_lt
            · have hkeq : k = p.length - (false :: q).length := by simp only [List.length_cons] at hk_lt ⊢; omega
              change match p.drop k with | b :: s => _ | [] => True
              rw [hkeq, hdrop]
              simp [hq, hr0]
        ·
          have hlpos : 0 < l.occ i := by omega
          have hrpos : 0 < r.occ i := by omega
          have hL := ihl (false :: q) gs hsubL hlpos hM htlt htev holt hoev htblt htbev
          set res1 := buildRaiseSub tTrue origM tbl i l (false :: q) gs
          rcases hL with ⟨⟨ext1, hgs1, hlen1⟩, hM1, hqle1, hdrop1, ⟨wL_tree, hwL_sub, hwL_lt, hwL_ev⟩, hno1⟩
          have lift_env : ∀ (gs' ext' : List Gate), gs' = gs ++ ext' →
              tTrue < n + gs'.length ∧
              (∀ x, evalWire n gs' x tTrue = true) ∧
              (∀ r ∈ allPaths t [], origM r < n + gs'.length) ∧
              (∀ x r w, subAt? t r = some w → evalWire n gs' x (origM r) = w.eval x) ∧
              (∀ k ≤ K, ∀ r, tbl k r < n + gs'.length) ∧
              (∀ k ≤ K, ∀ x r, r ∈ allPaths t [] → evalWire n gs' x (tbl k r) = pathAnd t x r (2 ^ k)) := by
            intro gs' ext' hgs'
            refine ⟨by rw [hgs', List.length_append]; omega,
              fun x => by rw [hgs', evalWire_append n gs ext' x tTrue htlt, htev x],
              fun r hr => by rw [hgs', List.length_append]; have := holt r hr; omega,
              fun x r w hrw => by
                have hr_all : r ∈ allPaths t [] := (mem_allPaths_iff t r).mpr (by simp [hrw])
                rw [hgs', evalWire_append n gs ext' x _ (holt r hr_all), hoev x r w hrw],
              fun k hk r => by rw [hgs', List.length_append]; have := htblt k hk r; omega,
              fun k hk x r hr => by rw [hgs', evalWire_append n gs ext' x _ (htblt k hk r), htbev k hk x r hr]⟩
          rcases lift_env res1.1 ext1 hgs1 with ⟨htlt1, htev1, holt1, hoev1, htblt1, htbev1⟩
          have hP1 := propagateWire_props n t i tTrue origM tbl K res1.1 res1.2.1
            (res1.2.1.length - (false :: q).length) res1.2.2 wL_tree l hM1 (by omega)
            hwL_sub (by rw [hdrop1]; exact hsubL) hno1 hK htlt1 htev1 holt1 hoev1 htblt1 htbev1
            hwL_lt hwL_ev
          set res2 := propagateWire n tTrue origM tbl res1.2.1 (res1.2.1.length - (false :: q).length) res1.2.2 res1.1
          rcases hP1 with ⟨⟨ext2, hgs2, hlen2⟩, hM2, hlt2, hev2⟩
          have hgs2_from_gs : res2.1 = gs ++ (ext1 ++ ext2) := by rw [hgs2, hgs1, List.append_assoc]
          rcases lift_env res2.1 (ext1 ++ ext2) hgs2_from_gs with ⟨htlt2, htev2, holt2, hoev2, htblt2, htbev2⟩
          have hR := ihr (true :: q) res2.1 hsubR hrpos hM2 htlt2 htev2 holt2 hoev2 htblt2 htbev2
          set res3 := buildRaiseSub tTrue origM tbl i r (true :: q) res2.1
          rcases hR with ⟨⟨ext3, hgs3, hlen3⟩, hM3, hqle3, hdrop3, ⟨wR_tree, hwR_sub, hwR_lt, hwR_ev⟩, hno3⟩
          have hgs3_from_gs : res3.1 = gs ++ (ext1 ++ ext2 ++ ext3) := by
            rw [hgs3, hgs2_from_gs]; simp [List.append_assoc]
          rcases lift_env res3.1 (ext1 ++ ext2 ++ ext3) hgs3_from_gs with ⟨htlt3, htev3, holt3, hoev3, htblt3, htbev3⟩
          have hP2 := propagateWire_props n t i tTrue origM tbl K res3.1 res3.2.1
            (res3.2.1.length - (true :: q).length) res3.2.2 wR_tree r hM3 (by omega)
            hwR_sub (by rw [hdrop3]; exact hsubR) hno3 hK htlt3 htev3 holt3 hoev3 htblt3 htbev3
            hwR_lt hwR_ev
          set res4 := propagateWire n tTrue origM tbl res3.2.1 (res3.2.1.length - (true :: q).length) res3.2.2 res3.1
          rcases hP2 with ⟨⟨ext4, hgs4, hlen4⟩, hM4, hlt4, hev4⟩
          let gComb : Gate := { op := if isAnd then GateOp.and else GateOp.or, inputs := [res2.2, res4.2] }
          have hgComb_m : ∀ g ∈ [gComb], g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
            intro g hg; simp only [List.mem_singleton] at hg; subst hg
            cases isAnd <;> simp [gComb]
          have hres_eq : buildRaiseSub tTrue origM tbl i (.node isAnd l r) q gs =
              (res4.1 ++ [gComb], q, n + res4.1.length) := by
            simp [buildRaiseSub, hl0, hr0, res1, res2, res3, res4, gComb]
          rw [hres_eq]
          refine ⟨⟨ext1 ++ ext2 ++ ext3 ++ ext4 ++ [gComb], ?_, ?_⟩,
            mono_append hM4 hgComb_m, le_rfl, by simp, ?_, fun k hk => by simp at hk⟩
          · rw [hgs4, hgs3, hgs2, hgs1]; simp [List.append_assoc]
          · simp only [List.length_append, List.length_singleton, FTree.occ]; omega
          · refine ⟨.node isAnd l r, hq, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
            intro x
            have hbin := evalWire_addBin n res4.1 isAnd res2.2 res4.2 x
            change evalWire n (res4.1 ++ [gComb]) x (n + res4.1.length) = _
            rw [hbin]
            have hL_still : evalWire n res4.1 x res2.2 = l.eval (Function.update x i true) := by
              have h42 : res4.1 = res2.1 ++ (ext3 ++ ext4) := by rw [hgs4, hgs3, List.append_assoc]
              rw [h42, evalWire_append n res2.1 _ x res2.2 hlt2, hev2 x]
            rw [hL_still, hev4 x]
            cases isAnd <;> rfl

private def buildForVar {n : ℕ} (t : FTree n) (tTrue : ℕ) (origM : List Bool → ℕ)
    (tbl : ℕ → List Bool → ℕ) (i : Fin n) (gs : List Gate) : List Gate × ℕ :=
  if t.occ i = 0 then (gs, origM [])
  else
    let (gs1, pTop, wTop) := buildRaiseSub tTrue origM tbl i t [] gs
    propagateWire n tTrue origM tbl pTop pTop.length wTop gs1

private def buildAllVars {n : ℕ} (t : FTree n) (tTrue : ℕ) (origM : List Bool → ℕ)
    (tbl : ℕ → List Bool → ℕ) (gs : List Gate) (vs : List (Fin n)) :
    List Gate × (Fin n → ℕ) :=
  vs.foldl
    (fun (acc : List Gate × (Fin n → ℕ)) i =>
      let (gs', wi) := buildForVar t tTrue origM tbl i acc.1
      (gs', fun j => if j = i then wi else acc.2 j))
    (gs, fun _ => origM [])

end PEqualNP.Outside.L_clb_779

theorem PEqualNP.Outside.L_clb_779 :
∀ (n : ℕ) (N : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.Monotone2 N →
  (∀ g ∈ N.gates, g.inputs.length = 2) →
  (∀ j : Fin N.gates.length, ∀ a ∈ (N.gates.get j).inputs, a < n + (j : ℕ)) →
  (∀ v : ℕ, n ≤ v → (N.gates.map (fun g => g.inputs.count v)).sum ≤ 1) →
  (N.gates.length = 0 → N.output < n) →
  (N.gates.length ≠ 0 → N.output + 1 = n + N.gates.length) →
  ∃ (R : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin n → ℕ),
    PEqualNP.MetaComplexity.Monotone2 R ∧
    R.size ≤ (N.gates.length + 1) * (9 + 2 * Nat.clog 2 (N.depth n)) ∧
    ∀ (i : Fin n) (x : Fin n → Bool),
      (R.wires (List.ofFn x)).getD (o i) false = N.eval (List.ofFn (Function.update x i true)) := by
  intro n N hM h2 hacyc hfan h0 hne
  have hout_lt : N.output < n + N.gates.length := by
    by_cases h : N.gates.length = 0
    · have := h0 h; omega
    · have := hne h; omega
  let t := PEqualNP.Outside.L_clb_779.wireTree n N h2 hacyc N.output hout_lt
  have ht_dep : t.depth = N.depth n :=
    PEqualNP.Outside.L_clb_779.wireTree_depth n N h2 hacyc N.output hout_lt
  have ht_lv : t.numLeaves ≤ N.gates.length + 1 := by
    rw [PEqualNP.Outside.L_clb_779.wireTree_leaves_eq n N h2 hacyc hfan N.output hout_lt]
    have hle : (PEqualNP.Outside.L_clb_779.wireUsed n N h2 hacyc N.output hout_lt).card ≤
        N.gates.length := by
      simpa using Finset.card_le_univ (PEqualNP.Outside.L_clb_779.wireUsed n N h2 hacyc N.output hout_lt)
    omega
  have ht_ev : ∀ x : Fin n → Bool, t.eval x = N.eval (List.ofFn x) := fun x =>
    PEqualNP.Outside.L_clb_779.wireTree_eval n N hM h2 hacyc x N.output hout_lt

  let gs0 : List PEqualNP.CircuitLowerBounds.Gate :=
    [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [] }]
  let tTrue : ℕ := n
  have hM0 : ∀ g ∈ gs0, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or} : Set _) ∧
      g.inputs.length ≤ 2 := by
    intro g hg; simp only [gs0, List.mem_singleton] at hg; subst hg; exact ⟨Or.inl rfl, by decide⟩
  have htTrue_lt0 : tTrue < n + gs0.length := by simp [tTrue, gs0]
  have htTrue_ev0 : ∀ x, PEqualNP.Outside.L_clb_779.evalWire n gs0 x tTrue = true := fun x => by
    have := PEqualNP.Outside.L_clb_779.evalWire_addConstTrue n [] x
    simpa [gs0, tTrue] using this

  have hOrig := PEqualNP.Outside.L_clb_779.buildOrig_props t [] gs0 hM0
  set resO := PEqualNP.Outside.L_clb_779.buildOrig t [] gs0
  rcases hOrig with ⟨⟨extO, hgsO, hlenO⟩, hMO, holtO, hoevO⟩
  have htTrue_ltO : tTrue < n + resO.1.length := by rw [hgsO, List.length_append]; omega
  have htTrue_evO : ∀ x, PEqualNP.Outside.L_clb_779.evalWire n resO.1 x tTrue = true := fun x => by
    rw [hgsO, PEqualNP.Outside.L_clb_779.evalWire_append n gs0 extO x tTrue htTrue_lt0, htTrue_ev0 x]
  have hoevO' : ∀ x p u, PEqualNP.Outside.L_clb_779.subAt? t p = some u →
      PEqualNP.Outside.L_clb_779.evalWire n resO.1 x (resO.2 p) = u.eval x := fun x p u hu => by
    simpa using hoevO x p u hu

  let K := Nat.clog 2 t.depth - 1
  have hK : Nat.clog 2 t.depth ≤ K + 1 := by omega
  let nonRoot := (PEqualNP.Outside.L_clb_779.allPaths t []).filter (fun p => !p.isEmpty)
  have hST := PEqualNP.Outside.L_clb_779.buildSparseTable_props n t tTrue resO.2 resO.1
    hMO htTrue_ltO htTrue_evO holtO hoevO' K
  set resS := PEqualNP.Outside.L_clb_779.buildSparseTable n t tTrue resO.2 nonRoot resO.1 K
  rcases hST with ⟨⟨extS, hgsS, hlenS⟩, hMS, htbl_ltS, htbl_evS⟩
  have htTrue_ltS : tTrue < n + resS.1.length := by rw [hgsS, List.length_append]; omega
  have htTrue_evS : ∀ x, PEqualNP.Outside.L_clb_779.evalWire n resS.1 x tTrue = true := fun x => by
    rw [hgsS, PEqualNP.Outside.L_clb_779.evalWire_append n resO.1 extS x tTrue htTrue_ltO, htTrue_evO x]
  have holtS : ∀ p ∈ PEqualNP.Outside.L_clb_779.allPaths t [], resO.2 p < n + resS.1.length := fun p hp => by
    rw [hgsS, List.length_append]; have := holtO p hp; omega
  have hoevS : ∀ x p u, PEqualNP.Outside.L_clb_779.subAt? t p = some u →
      PEqualNP.Outside.L_clb_779.evalWire n resS.1 x (resO.2 p) = u.eval x := fun x p u hu => by
    have hp_all : p ∈ PEqualNP.Outside.L_clb_779.allPaths t [] :=
      (PEqualNP.Outside.L_clb_779.mem_allPaths_iff t p).mpr (by simp [hu])
    rw [hgsS, PEqualNP.Outside.L_clb_779.evalWire_append n resO.1 extS x _ (holtO p hp_all), hoevO' x p u hu]

  have hAll : ∀ (vs : List (Fin n)) (accG : List PEqualNP.CircuitLowerBounds.Gate) (accO : Fin n → ℕ),
      (∃ e0, accG = resS.1 ++ e0) →
      (∀ g ∈ accG, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or} : Set _) ∧
        g.inputs.length ≤ 2) →
      (∀ j, accO j < n + accG.length) →
      let res := vs.foldl
        (fun (acc : List PEqualNP.CircuitLowerBounds.Gate × (Fin n → ℕ)) i =>
          let (gs', wi) := PEqualNP.Outside.L_clb_779.buildForVar t tTrue resO.2 resS.2 i acc.1
          (gs', fun j => if j = i then wi else acc.2 j))
        (accG, accO)
      (∃ ext, res.1 = accG ++ ext ∧ ext.length ≤ 7 * (vs.map (fun i => t.occ i)).sum) ∧
      (∀ g ∈ res.1, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or} : Set _) ∧
        g.inputs.length ≤ 2) ∧
      (∀ j, res.2 j < n + res.1.length) ∧
      (∀ i ∈ vs, ∀ x, PEqualNP.Outside.L_clb_779.evalWire n res.1 x (res.2 i) =
        t.eval (Function.update x i true)) ∧
      (∀ i, i ∉ vs → res.2 i = accO i) := by
    intro vs
    induction vs with
    | nil =>
        intro accG accO _ hMa hlt
        refine ⟨⟨[], by simp, by simp⟩, hMa, hlt,
          fun i hi => False.elim (List.not_mem_nil hi), fun _ _ => rfl⟩
    | cons i0 vs ih =>
        intro accG accO ⟨e0, he0⟩ hMa hlt
        simp only [List.foldl_cons]
        have lift_acc :
            tTrue < n + accG.length ∧
            (∀ x, PEqualNP.Outside.L_clb_779.evalWire n accG x tTrue = true) ∧
            (∀ r ∈ PEqualNP.Outside.L_clb_779.allPaths t [], resO.2 r < n + accG.length) ∧
            (∀ x r w, PEqualNP.Outside.L_clb_779.subAt? t r = some w →
              PEqualNP.Outside.L_clb_779.evalWire n accG x (resO.2 r) = w.eval x) ∧
            (∀ k ≤ K, ∀ r, resS.2 k r < n + accG.length) ∧
            (∀ k ≤ K, ∀ x r, r ∈ PEqualNP.Outside.L_clb_779.allPaths t [] →
              PEqualNP.Outside.L_clb_779.evalWire n accG x (resS.2 k r) =
                PEqualNP.Outside.L_clb_779.pathAnd t x r (2 ^ k)) := by
          refine ⟨by rw [he0, List.length_append]; omega,
            fun x => by rw [he0, PEqualNP.Outside.L_clb_779.evalWire_append n resS.1 e0 x tTrue htTrue_ltS, htTrue_evS x],
            fun r hr => by rw [he0, List.length_append]; have := holtS r hr; omega,
            fun x r w hrw => by
              have hr_all : r ∈ PEqualNP.Outside.L_clb_779.allPaths t [] :=
                (PEqualNP.Outside.L_clb_779.mem_allPaths_iff t r).mpr (by simp [hrw])
              rw [he0, PEqualNP.Outside.L_clb_779.evalWire_append n resS.1 e0 x _ (holtS r hr_all), hoevS x r w hrw],
            fun k hk r => by rw [he0, List.length_append]; have := htbl_ltS k hk r; omega,
            fun k hk x r hr => by
              rw [he0, PEqualNP.Outside.L_clb_779.evalWire_append n resS.1 e0 x _ (htbl_ltS k hk r), htbl_evS k hk x r hr]⟩
        rcases lift_acc with ⟨htltA, htevA, holtA, hoevA, htbltA, htbevA⟩
        have hSingle :
            let r0 := PEqualNP.Outside.L_clb_779.buildForVar t tTrue resO.2 resS.2 i0 accG
            (∃ ext0, r0.1 = accG ++ ext0 ∧ ext0.length ≤ 7 * t.occ i0) ∧
            (∀ g ∈ r0.1, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or} : Set _) ∧
              g.inputs.length ≤ 2) ∧
            r0.2 < n + r0.1.length ∧
            (∀ x, PEqualNP.Outside.L_clb_779.evalWire n r0.1 x r0.2 = t.eval (Function.update x i0 true)) := by
          unfold PEqualNP.Outside.L_clb_779.buildForVar
          by_cases hocc0 : t.occ i0 = 0
          · simp only [if_pos hocc0]
            have hnil_all : [] ∈ PEqualNP.Outside.L_clb_779.allPaths t [] :=
              (PEqualNP.Outside.L_clb_779.mem_allPaths_iff t []).mpr (by simp [PEqualNP.Outside.L_clb_779.subAt?])
            refine ⟨⟨[], by simp, by simp⟩, hMa, holtA [] hnil_all, fun x => ?_⟩
            rw [hoevA x [] t (by simp [PEqualNP.Outside.L_clb_779.subAt?]),
              PEqualNP.Outside.L_clb_779.FTree.eval_update_eq_of_occ_zero i0 x true t hocc0]
          · simp only [if_neg hocc0]
            have hSub := PEqualNP.Outside.L_clb_779.buildRaiseSub_props t tTrue resO.2 resS.2 K i0 hK
              t [] accG (by simp [PEqualNP.Outside.L_clb_779.subAt?]) (by omega)
              hMa htltA htevA holtA hoevA htbltA htbevA
            set rSub := PEqualNP.Outside.L_clb_779.buildRaiseSub tTrue resO.2 resS.2 i0 t [] accG
            rcases hSub with ⟨⟨extSub, hgsSub, hlenSub⟩, hMSub, _, hdropSub, ⟨wSub, hwSub, hwltSub, hwevSub⟩, hnoSub⟩
            have hProp := PEqualNP.Outside.L_clb_779.propagateWire_props n t i0 tTrue resO.2 resS.2 K
              rSub.1 rSub.2.1 rSub.2.1.length rSub.2.2 wSub t hMSub le_rfl hwSub
              (by simp [PEqualNP.Outside.L_clb_779.subAt?]) (by simpa using hnoSub) hK
              (by rw [hgsSub, List.length_append]; omega)
              (fun x => by rw [hgsSub, PEqualNP.Outside.L_clb_779.evalWire_append n accG extSub x tTrue htltA, htevA x])
              (fun r hr => by rw [hgsSub, List.length_append]; have := holtA r hr; omega)
              (fun x r w hrw => by
                have hr_all : r ∈ PEqualNP.Outside.L_clb_779.allPaths t [] :=
                  (PEqualNP.Outside.L_clb_779.mem_allPaths_iff t r).mpr (by simp [hrw])
                rw [hgsSub, PEqualNP.Outside.L_clb_779.evalWire_append n accG extSub x _ (holtA r hr_all), hoevA x r w hrw])
              (fun k hk r => by rw [hgsSub, List.length_append]; have := htbltA k hk r; omega)
              (fun k hk x r hr => by
                rw [hgsSub, PEqualNP.Outside.L_clb_779.evalWire_append n accG extSub x _ (htbltA k hk r), htbevA k hk x r hr])
              hwltSub hwevSub
            rcases hProp with ⟨⟨extP, hgsP, hlenP⟩, hMP, hltP, hevP⟩
            refine ⟨⟨extSub ++ extP, by rw [hgsP, hgsSub, List.append_assoc], ?_⟩, hMP, hltP, hevP⟩
            simp only [List.length_append]; omega
        set r0 := PEqualNP.Outside.L_clb_779.buildForVar t tTrue resO.2 resS.2 i0 accG
        rcases hSingle with ⟨⟨ext0, hgs0', hlen0'⟩, hMr0, hltr0, hevr0⟩
        have hstep := ih r0.1 (fun j => if j = i0 then r0.2 else accO j)
          ⟨e0 ++ ext0, by rw [hgs0', he0, List.append_assoc]⟩
          hMr0
          (fun j => by
            split_ifs
            · exact hltr0
            · rw [hgs0', List.length_append]; have := hlt j; omega)
        rcases hstep with ⟨⟨extRest, hgsRest, hlenRest⟩, hMRest, hltRest, hevRest, hnotRest⟩
        refine ⟨⟨ext0 ++ extRest, by rw [hgsRest, hgs0', List.append_assoc], ?_⟩,
          hMRest, hltRest, ?_, ?_⟩
        · simp only [List.length_append, List.map_cons, List.sum_cons]; omega
        · intro i hi x
          by_cases hin : i ∈ vs
          · exact hevRest i hin x
          · have hieq : i = i0 := by
              simp only [List.mem_cons] at hi; rcases hi with rfl | h
              · rfl
              · exact (hin h).elim
            subst hieq
            rw [hnotRest i hin, if_pos rfl, hgsRest,
              PEqualNP.Outside.L_clb_779.evalWire_append n r0.1 extRest x r0.2 hltr0, hevr0 x]
        · intro i hnot
          have h1 : i ≠ i0 := fun h => hnot (by simp [h])
          have h2 : i ∉ vs := fun h => hnot (by simp [h])
          rw [hnotRest i h2, if_neg h1]
  have hnil_all : [] ∈ PEqualNP.Outside.L_clb_779.allPaths t [] :=
    (PEqualNP.Outside.L_clb_779.mem_allPaths_iff t []).mpr (by simp [PEqualNP.Outside.L_clb_779.subAt?])
  have hFin := hAll (List.finRange n) resS.1 (fun _ => resO.2 []) ⟨[], by simp⟩ hMS
    (fun _ => holtS [] hnil_all)
  set resF := (List.finRange n).foldl
    (fun (acc : List PEqualNP.CircuitLowerBounds.Gate × (Fin n → ℕ)) i =>
      let (gs', wi) := PEqualNP.Outside.L_clb_779.buildForVar t tTrue resO.2 resS.2 i acc.1
      (gs', fun j => if j = i then wi else acc.2 j))
    (resS.1, fun _ => resO.2 [])
  rcases hFin with ⟨⟨extF, hgsF, hlenF⟩, hMF, _, hevF, _⟩
  refine ⟨⟨resF.1, 0⟩, resF.2, hMF, ?_, ?_⟩
  ·
    have hsum_occ : ((List.finRange n).map (fun i => t.occ i)).sum = t.numLeaves := by
      rw [← PEqualNP.Outside.L_clb_779.FTree.sum_occ t]
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp
    have hnonRoot_le : nonRoot.length ≤ 2 * t.numLeaves := by
      have h1 : nonRoot.length ≤ (PEqualNP.Outside.L_clb_779.allPaths t []).length :=
        List.length_filter_le _ _
      rw [PEqualNP.Outside.L_clb_779.allPaths_len t []] at h1
      omega
    have htot_len : resF.1.length = 1 + extO.length + extS.length + extF.length := by
      rw [hgsF, hgsS, hgsO]; simp [gs0]; omega
    have hL1 : 1 ≤ t.numLeaves := t.numLeaves_pos
    have hK_le : K ≤ Nat.clog 2 (N.depth n) := by rw [← ht_dep]; omega
    have hmul_S : extS.length ≤ 2 * t.numLeaves * Nat.clog 2 (N.depth n) := by
      rw [hlenS]
      calc K * nonRoot.length ≤ Nat.clog 2 (N.depth n) * (2 * t.numLeaves) :=
            Nat.mul_le_mul hK_le hnonRoot_le
        _ = 2 * t.numLeaves * Nat.clog 2 (N.depth n) := by ring
    change resF.1.length ≤ (N.gates.length + 1) * (9 + 2 * Nat.clog 2 (N.depth n))
    have hstep1 : resF.1.length ≤ t.numLeaves * (9 + 2 * Nat.clog 2 (N.depth n)) := by
      have hexp : t.numLeaves * (9 + 2 * Nat.clog 2 (N.depth n)) =
          9 * t.numLeaves + 2 * t.numLeaves * Nat.clog 2 (N.depth n) := by ring
      omega
    exact hstep1.trans (Nat.mul_le_mul_right _ ht_lv)
  · intro i x
    have hi_mem : i ∈ List.finRange n := List.mem_finRange i
    have h1 := hevF i hi_mem x
    rw [ht_ev (Function.update x i true)] at h1
    exact h1

