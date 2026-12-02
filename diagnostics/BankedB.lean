import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17681.Puncture

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.TopForm PEqualNP.EdgeOwnership

private def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma foldl_stepW_len (gs : List Gate) (inp : List Bool) :
    (gs.foldl stepW inp).length = inp.length + gs.length := by
  induction gs generalizing inp with
  | nil => simp
  | cons g rest ih =>
    simp [List.foldl, stepW, ih]
    omega

private lemma getD_append_left (l1 l2 : List Bool) (i : ℕ) (hi : i < l1.length) :
    (l1 ++ l2).getD i false = l1.getD i false := by
  simp [List.getD, List.getElem?_append_left hi]

private lemma getD_append_self (l1 : List Bool) (b : Bool) :
    (l1 ++ [b]).getD l1.length false = b := by
  simp [List.getD]

private lemma getD_of_ge (l : List Bool) (i : ℕ) (hi : l.length ≤ i) :
    l.getD i false = false := by
  simp [List.getD, List.getElem?_eq_none hi]

private lemma getD_ofFn {n : ℕ} (z : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (List.ofFn z).getD i false = z ⟨i, hi⟩ := by
  simp [List.getD, hi]

private def wireVal (n : ℕ) (gs : List Gate) (z : Fin n → Bool) (i : ℕ) : Bool :=
  (gs.foldl stepW (List.ofFn z)).getD i false

private lemma wireVal_append_gate_lt (n : ℕ) (gs : List Gate) (g : Gate) (z : Fin n → Bool)
    (i : ℕ) (hi : i < n + gs.length) :
    wireVal n (gs ++ [g]) z i = wireVal n gs z i := by
  unfold wireVal
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl stepW (List.ofFn z)).length = n + gs.length := by
    rw [foldl_stepW_len, List.length_ofFn]
  exact getD_append_left _ _ i (by omega)

private lemma wireVal_append_gate_self (n : ℕ) (gs : List Gate) (g : Gate) (z : Fin n → Bool) :
    wireVal n (gs ++ [g]) z (n + gs.length) =
      g.op.eval (g.inputs.map (fun i => wireVal n gs z i)) := by
  unfold wireVal
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl stepW (List.ofFn z)).length = n + gs.length := by
    rw [foldl_stepW_len, List.length_ofFn]
  rw [← hlen]
  exact getD_append_self (gs.foldl stepW (List.ofFn z)) _

private def gateAtL (gs : List Gate) (j : ℕ) : Gate :=
  gs.getD j ⟨GateOp.or, []⟩

private lemma gateAtL_append_lt (gs : List Gate) (g : Gate) (j : ℕ) (hj : j < gs.length) :
    gateAtL (gs ++ [g]) j = gateAtL gs j := by
  simp [gateAtL, List.getD, List.getElem?_append_left hj]

private lemma gateAtL_append_self (gs : List Gate) (g : Gate) :
    gateAtL (gs ++ [g]) gs.length = g := by
  simp [gateAtL, List.getD]

private def Good (x1 x2 : ℕ) (S : Bool → Finset ℕ) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
  (∀ j < gs.length, ∀ i ∈ (gateAtL gs j).inputs, i < x1 + x2 + j) ∧
  (∀ b : Bool, ∀ w ∈ S b, w < x1 + x2 + gs.length) ∧
  (∀ b : Bool, ∀ w ∈ S b,
    (w < x1 + x2 ∧ decide (x1 ≤ w) = b) ∨
    ∃ j < gs.length, w = x1 + x2 + j ∧ (gateAtL gs j).op = GateOp.or ∧
      ∀ u ∈ (gateAtL gs j).inputs, u ∈ S b) ∧
  (∀ j < gs.length, (gateAtL gs j).op = GateOp.and →
    ∃ a c : ℕ, ∃ b : Bool, (gateAtL gs j).inputs = [a, c] ∧ a ∈ S b ∧ c ∈ S (!b))

private def S0 (x1 x2 : ℕ) (b : Bool) : Finset ℕ :=
  if b then Finset.Ico x1 (x1 + x2) else Finset.range x1

private lemma good_init (x1 x2 : ℕ) : Good x1 x2 (S0 x1 x2) [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg; cases hg
  · intro j hj; simp at hj
  · intro b w hw
    cases b <;> simp [S0] at hw <;> omega
  · intro b w hw
    left
    cases b <;> simp [S0] at hw
    · exact ⟨by omega, by simp [show ¬(x1 ≤ w) by omega]⟩
    · exact ⟨hw.2, by simp [hw.1]⟩
  · intro j hj; simp at hj

private lemma mem_S0_false {x1 x2 : ℕ} (p : Fin x1) : p.1 ∈ S0 x1 x2 false := by
  simp [S0, p.2]

private lemma mem_S0_true {x1 x2 : ℕ} (l : Fin x2) : x1 + l.1 ∈ S0 x1 x2 true := by
  simp [S0]

private lemma good_append_or_side {x1 x2 : ℕ} {S : Bool → Finset ℕ} {gs : List Gate}
    (hG : Good x1 x2 S gs) (b : Bool) {u v : ℕ} (hu : u ∈ S b) (hv : v ∈ S b) :
    let w := x1 + x2 + gs.length
    let S' : Bool → Finset ℕ := fun b' => if b' = b then insert w (S b') else S b'
    Good x1 x2 S' (gs ++ [⟨GateOp.or, [u, v]⟩]) := by
  rcases hG with ⟨hAO, hRB, hLt, hSide, hAnd⟩
  have hu_lt : u < x1 + x2 + gs.length := hLt b u hu
  have hv_lt : v < x1 + x2 + gs.length := hLt b v hv
  dsimp only
  have hSub : ∀ b' : Bool, S b' ⊆ (if b' = b then insert (x1 + x2 + gs.length) (S b') else S b') := by
    intro b'
    by_cases hbb : b' = b
    · simp [hbb]
    · simp [hbb]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hAO g hg
    · exact ⟨Or.inr rfl, rfl⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hi
      exact hRB j hlt i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · intro b' w hw
    simp only [List.length_append, List.length_singleton]
    by_cases hbb : b' = b
    · simp only [hbb, ite_true, Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · omega
      · have := hLt b w hw; omega
    · simp only [hbb, ite_false] at hw
      have := hLt b' w hw; omega
  · intro b' w hw
    by_cases hbb : b' = b
    · subst hbb
      simp only [ite_true, Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · right
        refine ⟨gs.length, by simp, rfl, ?_, ?_⟩
        · rw [gateAtL_append_self]
        · rw [gateAtL_append_self]
          intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact hSub b' hu
          · exact hSub b' hv
      · rcases hSide b' w hw with h1 | ⟨j, hj, hweq, hop, hin⟩
        · exact Or.inl h1
        · right
          refine ⟨j, by simp; omega, hweq, ?_, ?_⟩
          · rw [gateAtL_append_lt _ _ _ hj]; exact hop
          · rw [gateAtL_append_lt _ _ _ hj]
            intro t ht
            exact hSub b' (hin t ht)
    · simp only [hbb, ite_false] at hw
      rcases hSide b' w hw with h1 | ⟨j, hj, hweq, hop, hin⟩
      · exact Or.inl h1
      · right
        refine ⟨j, by simp; omega, hweq, ?_, ?_⟩
        · rw [gateAtL_append_lt _ _ _ hj]; exact hop
        · rw [gateAtL_append_lt _ _ _ hj]
          intro t ht
          simp only [hbb, ite_false]
          exact hin t ht
  · intro j hj hop
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hop ⊢
      rcases hAnd j hlt hop with ⟨a, c, b0, hin, ha, hc⟩
      exact ⟨a, c, b0, hin, hSub b0 ha, hSub (!b0) hc⟩
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self] at hop
      cases hop

private lemma good_append_or_top {x1 x2 : ℕ} {S : Bool → Finset ℕ} {gs : List Gate}
    (hG : Good x1 x2 S gs) {u v : ℕ} (hu : u < x1 + x2 + gs.length) (hv : v < x1 + x2 + gs.length) :
    Good x1 x2 S (gs ++ [⟨GateOp.or, [u, v]⟩]) := by
  rcases hG with ⟨hAO, hRB, hLt, hSide, hAnd⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hAO g hg
    · exact ⟨Or.inr rfl, rfl⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hi
      exact hRB j hlt i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · intro b w hw
    simp only [List.length_append, List.length_singleton]
    have := hLt b w hw; omega
  · intro b w hw
    rcases hSide b w hw with h1 | ⟨j, hj, hweq, hop, hin⟩
    · exact Or.inl h1
    · right
      refine ⟨j, by simp; omega, hweq, ?_, ?_⟩
      · rw [gateAtL_append_lt _ _ _ hj]; exact hop
      · rw [gateAtL_append_lt _ _ _ hj]; exact hin
  · intro j hj hop
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hop ⊢
      exact hAnd j hlt hop
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self] at hop
      cases hop

private lemma good_append_and {x1 x2 : ℕ} {S : Bool → Finset ℕ} {gs : List Gate}
    (hG : Good x1 x2 S gs) (b : Bool) {a c : ℕ} (ha : a ∈ S b) (hc : c ∈ S (!b)) :
    Good x1 x2 S (gs ++ [⟨GateOp.and, [a, c]⟩]) := by
  rcases hG with ⟨hAO, hRB, hLt, hSide, hAnd⟩
  have ha_lt : a < x1 + x2 + gs.length := hLt b a ha
  have hc_lt : c < x1 + x2 + gs.length := hLt (!b) c hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hAO g hg
    · exact ⟨Or.inl rfl, rfl⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hi
      exact hRB j hlt i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · intro b' w hw
    simp only [List.length_append, List.length_singleton]
    have := hLt b' w hw; omega
  · intro b' w hw
    rcases hSide b' w hw with h1 | ⟨j, hj, hweq, hop, hin⟩
    · exact Or.inl h1
    · right
      refine ⟨j, by simp; omega, hweq, ?_, ?_⟩
      · rw [gateAtL_append_lt _ _ _ hj]; exact hop
      · rw [gateAtL_append_lt _ _ _ hj]; exact hin
  · intro j hj hop
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [gateAtL_append_lt _ _ _ hlt] at hop ⊢
      exact hAnd j hlt hop
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [gateAtL_append_self]
      exact ⟨a, c, b, rfl, ha, hc⟩

private lemma addOrInSide {x1 x2 : ℕ} (b : Bool) (ws : List ℕ) (hne : ws ≠ []) :
    ∀ (S : Bool → Finset ℕ) (gs : List Gate),
      Good x1 x2 S gs →
      (∀ u ∈ ws, u ∈ S b) →
      ∃ (S' : Bool → Finset ℕ) (gs' : List Gate) (w : ℕ),
        gs'.length = gs.length + (ws.length - 1) ∧
        Good x1 x2 S' gs' ∧
        (∀ b', S b' ⊆ S' b') ∧
        w ∈ S' b ∧
        (∀ z i, i < x1 + x2 + gs.length → wireVal (x1 + x2) gs' z i = wireVal (x1 + x2) gs z i) ∧
        (∀ z, wireVal (x1 + x2) gs' z w = ws.any (fun u => wireVal (x1 + x2) gs z u)) := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons u rest ih =>
    intro S gs hG hws
    cases rest with
    | nil =>
      refine ⟨S, gs, u, by simp, hG, fun _ => Finset.Subset.rfl, hws u (by simp), ?_, ?_⟩
      · intro z i _; rfl
      · intro z; simp
    | cons v rest' =>
      have hne' : v :: rest' ≠ [] := List.cons_ne_nil v rest'
      have hws' : ∀ t ∈ v :: rest', t ∈ S b := fun t ht => hws t (List.mem_cons_of_mem u ht)
      rcases ih hne' S gs hG hws' with ⟨S1, gs1, w1, hlen1, hG1, hSub1, hw1, hPres1, hVal1⟩
      have hu1 : u ∈ S1 b := hSub1 b (hws u (by simp))
      let w := x1 + x2 + gs1.length
      let gs2 := gs1 ++ [⟨GateOp.or, [u, w1]⟩]
      let S2 : Bool → Finset ℕ := fun b' => if b' = b then insert w (S1 b') else S1 b'
      have hG2 : Good x1 x2 S2 gs2 := good_append_or_side hG1 b hu1 hw1
      have hSub2 : ∀ b', S b' ⊆ S2 b' := by
        intro b'
        refine Finset.Subset.trans (hSub1 b') ?_
        by_cases hbb : b' = b
        · simp [S2, hbb]
        · simp [S2, hbb]
      have hw2 : w ∈ S2 b := by simp [S2]
      have hu_lt : u < x1 + x2 + gs.length := hG.2.2.1 b u (hws u (by simp))
      refine ⟨S2, gs2, w, ?_, hG2, hSub2, hw2, ?_, ?_⟩
      · simp [gs2, hlen1]; omega
      · intro z i hi
        have hi1 : i < x1 + x2 + gs1.length := by omega
        rw [wireVal_append_gate_lt _ _ _ _ _ hi1]
        exact hPres1 z i hi
      · intro z
        rw [wireVal_append_gate_self]
        simp only [List.map, GateOp.eval, List.any_cons]
        rw [hPres1 z u hu_lt, hVal1 z]
        simp

private lemma addOrTop {x1 x2 : ℕ} (ws : List ℕ) (hne : ws ≠ []) :
    ∀ (S : Bool → Finset ℕ) (gs : List Gate),
      Good x1 x2 S gs →
      (∀ u ∈ ws, u < x1 + x2 + gs.length) →
      ∃ (gs' : List Gate) (w : ℕ),
        gs'.length = gs.length + (ws.length - 1) ∧
        Good x1 x2 S gs' ∧
        w < x1 + x2 + gs'.length ∧
        (∀ z i, i < x1 + x2 + gs.length → wireVal (x1 + x2) gs' z i = wireVal (x1 + x2) gs z i) ∧
        (∀ z, wireVal (x1 + x2) gs' z w = ws.any (fun u => wireVal (x1 + x2) gs z u)) := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons u rest ih =>
    intro S gs hG hws
    cases rest with
    | nil =>
      refine ⟨gs, u, by simp, hG, hws u (by simp), ?_, ?_⟩
      · intro z i _; rfl
      · intro z; simp
    | cons v rest' =>
      have hne' : v :: rest' ≠ [] := List.cons_ne_nil v rest'
      have hws' : ∀ t ∈ v :: rest', t < x1 + x2 + gs.length :=
        fun t ht => hws t (List.mem_cons_of_mem u ht)
      rcases ih hne' S gs hG hws' with ⟨gs1, w1, hlen1, hG1, hw1, hPres1, hVal1⟩
      have hu_lt : u < x1 + x2 + gs.length := hws u (by simp)
      have hu1 : u < x1 + x2 + gs1.length := by omega
      let w := x1 + x2 + gs1.length
      let gs2 := gs1 ++ [⟨GateOp.or, [u, w1]⟩]
      have hG2 : Good x1 x2 S gs2 := good_append_or_top hG1 hu1 hw1
      refine ⟨gs2, w, ?_, hG2, ?_, ?_, ?_⟩
      · simp [gs2, hlen1]; omega
      · simp [gs2, w]
      · intro z i hi
        have hi1 : i < x1 + x2 + gs1.length := by omega
        rw [wireVal_append_gate_lt _ _ _ _ _ hi1]
        exact hPres1 z i hi
      · intro z
        rw [wireVal_append_gate_self]
        simp only [List.map, GateOp.eval, List.any_cons]
        rw [hPres1 z u hu_lt, hVal1 z]
        simp

private abbrev Star (x1 x2 : ℕ) := (Fin x1 × List (Fin x2)) ⊕ (Fin x2 × List (Fin x1))

private def starSize {x1 x2 : ℕ} : Star x1 x2 → ℕ
  | Sum.inl (_, ls) => ls.length
  | Sum.inr (_, ps) => ps.length

private def starEval {x1 x2 : ℕ} (z : Fin (x1 + x2) → Bool) : Star x1 x2 → Bool
  | Sum.inl (p, ls) => z (Fin.castAdd x2 p) && ls.any (fun l => z (Fin.natAdd x1 l))
  | Sum.inr (l, ps) => ps.any (fun p => z (Fin.castAdd x2 p)) && z (Fin.natAdd x1 l)

private lemma wireVal_input_left {x1 x2 : ℕ} (gs : List Gate) (z : Fin (x1 + x2) → Bool)
    (p : Fin x1) :
    wireVal (x1 + x2) gs z p.1 = z (Fin.castAdd x2 p) := by
  induction gs using List.reverseRecOn with
  | nil =>
    unfold wireVal
    simp only [List.foldl_nil]
    have hlt : p.1 < x1 + x2 := by omega
    rw [getD_ofFn z p.1 hlt]
    rfl
  | append_singleton gs g ih =>
    rw [wireVal_append_gate_lt _ _ _ _ _ (by omega)]
    exact ih

private lemma wireVal_input_right {x1 x2 : ℕ} (gs : List Gate) (z : Fin (x1 + x2) → Bool)
    (l : Fin x2) :
    wireVal (x1 + x2) gs z (x1 + l.1) = z (Fin.natAdd x1 l) := by
  induction gs using List.reverseRecOn with
  | nil =>
    unfold wireVal
    simp only [List.foldl_nil]
    have hlt : x1 + l.1 < x1 + x2 := by omega
    rw [getD_ofFn z (x1 + l.1) hlt]
    rfl
  | append_singleton gs g ih =>
    rw [wireVal_append_gate_lt _ _ _ _ _ (by omega)]
    exact ih

private lemma addStar {x1 x2 : ℕ} (st : Star x1 x2) (hpos : 0 < starSize st)
    (S : Bool → Finset ℕ) (gs : List Gate)
    (hG : Good x1 x2 S gs) (hBase : ∀ b, S0 x1 x2 b ⊆ S b) :
    ∃ (S' : Bool → Finset ℕ) (gs' : List Gate) (w : ℕ),
      gs'.length = gs.length + starSize st ∧
      Good x1 x2 S' gs' ∧
      (∀ b, S b ⊆ S' b) ∧
      w < x1 + x2 + gs'.length ∧
      (∀ z i, i < x1 + x2 + gs.length → wireVal (x1 + x2) gs' z i = wireVal (x1 + x2) gs z i) ∧
      (∀ z, wireVal (x1 + x2) gs' z w = starEval z st) := by
  cases st with
  | inl pl =>
    rcases pl with ⟨p, ls⟩
    have hne_ls : ls ≠ [] := by
      intro h; simp [starSize, h] at hpos
    let ws : List ℕ := ls.map (fun l => x1 + l.1)
    have hne_ws : ws ≠ [] := by
      simp [ws, hne_ls]
    have hws_mem : ∀ u ∈ ws, u ∈ S true := by
      intro u hu
      simp only [ws, List.mem_map] at hu
      rcases hu with ⟨l, _, rfl⟩
      exact hBase true (mem_S0_true l)
    rcases addOrInSide true ws hne_ws S gs hG hws_mem with
      ⟨S1, gs1, wL, hlen1, hG1, hSub1, hwL, hPres1, hVal1⟩
    have hp1 : p.1 ∈ S1 false := hSub1 false (hBase false (mem_S0_false p))
    let w := x1 + x2 + gs1.length
    let gs2 := gs1 ++ [⟨GateOp.and, [p.1, wL]⟩]
    have hG2 : Good x1 x2 S1 gs2 := good_append_and hG1 false hp1 hwL
    refine ⟨S1, gs2, w, ?_, hG2, hSub1, ?_, ?_, ?_⟩
    · simp only [gs2, List.length_append, List.length_singleton, hlen1, ws, List.length_map,
        starSize]
      have : 0 < ls.length := by simpa [starSize] using hpos
      omega
    · simp [gs2, w]
    · intro z i hi
      have hi1 : i < x1 + x2 + gs1.length := by omega
      rw [wireVal_append_gate_lt _ _ _ _ _ hi1]
      exact hPres1 z i hi
    · intro z
      rw [wireVal_append_gate_self]
      simp only [List.map, GateOp.eval, starEval]
      rw [wireVal_input_left, hVal1 z]
      simp only [ws, List.any_map]
      have hfn : (fun l : Fin x2 => wireVal (x1 + x2) gs z (x1 + l.1)) =
          (fun l : Fin x2 => z (Fin.natAdd x1 l)) := by
        funext l
        exact wireVal_input_right gs z l
      simp [Function.comp_def, hfn]
  | inr lp =>
    rcases lp with ⟨l, ps⟩
    have hne_ps : ps ≠ [] := by
      intro h; simp [starSize, h] at hpos
    let ws : List ℕ := ps.map (fun p => p.1)
    have hne_ws : ws ≠ [] := by
      simp [ws, hne_ps]
    have hws_mem : ∀ u ∈ ws, u ∈ S false := by
      intro u hu
      simp only [ws, List.mem_map] at hu
      rcases hu with ⟨p, _, rfl⟩
      exact hBase false (mem_S0_false p)
    rcases addOrInSide false ws hne_ws S gs hG hws_mem with
      ⟨S1, gs1, wP, hlen1, hG1, hSub1, hwP, hPres1, hVal1⟩
    have hl1 : x1 + l.1 ∈ S1 true := hSub1 true (hBase true (mem_S0_true l))
    let w := x1 + x2 + gs1.length
    let gs2 := gs1 ++ [⟨GateOp.and, [wP, x1 + l.1]⟩]
    have hG2 : Good x1 x2 S1 gs2 := good_append_and hG1 false hwP hl1
    refine ⟨S1, gs2, w, ?_, hG2, hSub1, ?_, ?_, ?_⟩
    · simp only [gs2, List.length_append, List.length_singleton, hlen1, ws, List.length_map,
        starSize]
      have : 0 < ps.length := by simpa [starSize] using hpos
      omega
    · simp [gs2, w]
    · intro z i hi
      have hi1 : i < x1 + x2 + gs1.length := by omega
      rw [wireVal_append_gate_lt _ _ _ _ _ hi1]
      exact hPres1 z i hi
    · intro z
      rw [wireVal_append_gate_self]
      simp only [List.map, GateOp.eval, starEval]
      rw [wireVal_input_right, hVal1 z]
      simp only [ws, List.any_map]
      have hfn : (fun p : Fin x1 => wireVal (x1 + x2) gs z p.1) =
          (fun p : Fin x1 => z (Fin.castAdd x2 p)) := by
        funext p
        exact wireVal_input_left gs z p
      simp [Function.comp_def, hfn]

private lemma addStars {x1 x2 : ℕ} (stars : List (Star x1 x2))
    (hpos : ∀ st ∈ stars, 0 < starSize st) :
    ∀ (S : Bool → Finset ℕ) (gs : List Gate),
      Good x1 x2 S gs →
      (∀ b, S0 x1 x2 b ⊆ S b) →
      ∃ (S' : Bool → Finset ℕ) (gs' : List Gate) (ws : List ℕ),
        gs'.length = gs.length + (stars.map starSize).sum ∧
        ws.length = stars.length ∧
        Good x1 x2 S' gs' ∧
        (∀ w ∈ ws, w < x1 + x2 + gs'.length) ∧
        (∀ z i, i < x1 + x2 + gs.length → wireVal (x1 + x2) gs' z i = wireVal (x1 + x2) gs z i) ∧
        (∀ z, ws.any (fun w => wireVal (x1 + x2) gs' z w) = stars.any (fun st => starEval z st)) := by
  induction stars with
  | nil =>
    intro S gs hG _
    refine ⟨S, gs, [], by simp, rfl, hG, by simp, ?_, ?_⟩
    · intro z i _; rfl
    · intro z; simp
  | cons st rest ih =>
    intro S gs hG hBase
    rcases addStar st (hpos st (by simp)) S gs hG hBase with
      ⟨S1, gs1, w1, hlen1, hG1, hSub1, hw1, hPres1, hVal1⟩
    have hBase1 : ∀ b, S0 x1 x2 b ⊆ S1 b := fun b => Finset.Subset.trans (hBase b) (hSub1 b)
    have hpos_rest : ∀ s ∈ rest, 0 < starSize s := fun s hs => hpos s (List.mem_cons_of_mem st hs)
    rcases ih hpos_rest S1 gs1 hG1 hBase1 with
      ⟨S2, gs2, ws2, hlen2, hwslen2, hG2, hws2_lt, hPres2, hVal2⟩
    refine ⟨S2, gs2, w1 :: ws2, ?_, ?_, hG2, ?_, ?_, ?_⟩
    · simp [hlen2, hlen1, Nat.add_assoc]
    · simp [hwslen2]
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · omega
      · exact hws2_lt w hw
    · intro z i hi
      have hi1 : i < x1 + x2 + gs1.length := by omega
      rw [hPres2 z i hi1]
      exact hPres1 z i hi
    · intro z
      simp only [List.any_cons]
      rw [hPres2 z w1 hw1, hVal1 z, hVal2 z]

private lemma circuit_from_good {x1 x2 : ℕ} (S : Bool → Finset ℕ) (gs : List Gate) (out : ℕ)
    (hG : Good x1 x2 S gs) :
    let C : Circuit := ⟨gs, out⟩
    IsAO2 (x1 + x2) C ∧
    (∀ b : Bool, ∀ w ∈ S b,
      (w < x1 + x2 ∧ decide (x1 ≤ w) = b) ∨
      ∃ j < C.size, w = x1 + x2 + j ∧ (gateAt C j).op = GateOp.or ∧
        ∀ u ∈ (gateAt C j).inputs, u ∈ S b) ∧
    (∀ j < C.size, (gateAt C j).op = GateOp.and →
      ∃ a c : ℕ, ∃ b : Bool, (gateAt C j).inputs = [a, c] ∧ a ∈ S b ∧ c ∈ S (!b)) := by
  rcases hG with ⟨hAO, hRB, _, hSide, hAnd⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro g hg; exact (hAO g hg).1
  · intro j hj i hi; exact hRB j hj i hi
  · intro g hg; exact (hAO g hg).2
  · intro b w hw; exact hSide b w hw
  · intro j hj hop; exact hAnd j hj hop

end PEqualNP.Outside.L_meta_17681.Puncture

open PEqualNP.Outside.L_meta_17681.Puncture in
theorem PEqualNP.Outside.L_meta_17681.Puncture.stars :
    ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : Finset (Fin x1)) (x5 : Finset (Fin x2)),
      (∀ x6 ∈ x3, x6.1 ∈ x4 ∨ x6.2 ∈ x5) →
        ∃ (x7 : PEqualNP.CircuitLowerBounds.Circuit) (x8 : Bool → Finset ℕ),
          PEqualNP.TopForm.IsAO2 (x1 + x2) x7 ∧
            x7.size ≤ x3.card + x4.card + x5.card - (1 : ℕ) ∧
              (∀ (x9 : Fin (x1 + x2) → Bool),
                PEqualNP.MetaComplexity.circuitFun (x1 + x2) x7 x9 =
                  Decidable.decide
                    (∃ (x10 : Fin x1) (x11 : Fin x2),
                      (x10, x11) ∈ x3 ∧
                        x9 (Fin.castAdd x2 x10) = Bool.true ∧
                          x9 (Fin.natAdd x1 x11) = Bool.true)) ∧
                have x9 : ℕ → PEqualNP.CircuitLowerBounds.Gate :=
                  PEqualNP.MetaComplexity.NestedCover.gateAt x7;
                (∀ (x10 : Bool), ∀ x11 ∈ x8 x10,
                  x11 < x1 + x2 ∧ Decidable.decide (x1 ≤ x11) = x10 ∨
                    ∃ x13 < x7.size,
                      x11 = x1 + x2 + x13 ∧
                        (x9 x13).op = PEqualNP.CircuitLowerBounds.GateOp.or ∧
                          ∀ x14 ∈ (x9 x13).inputs, x14 ∈ x8 x10) ∧
                  ∀ x10 < x7.size,
                    (x9 x10).op = PEqualNP.CircuitLowerBounds.GateOp.and →
                      ∃ (x13 : ℕ) (x14 : ℕ) (x15 : Bool),
                        (x9 x10).inputs = [x13, x14] ∧ x13 ∈ x8 x15 ∧ x14 ∈ x8 !x15 := by
  intro x1 x2 E A B hcov
  by_cases hE : E = ∅
  · subst hE
    refine ⟨⟨[], x1 + x2⟩, fun _ => ∅, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro g hg; cases hg
      · intro j hj; simp at hj
      · intro g hg; cases hg
    · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
    · intro z
      simp only [PEqualNP.MetaComplexity.circuitFun, PEqualNP.CircuitLowerBounds.Circuit.eval,
        PEqualNP.CircuitLowerBounds.Circuit.wires, List.foldl_nil, Finset.notMem_empty,
        false_and, exists_false, decide_false]
      exact getD_of_ge (List.ofFn z) (x1 + x2) (by simp)
    · intro b w hw; simp at hw
    · intro j hj; simp [PEqualNP.CircuitLowerBounds.Circuit.size] at hj
  · have hE_ne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
    let NA : Fin x1 → Finset (Fin x2) := fun p => Finset.univ.filter (fun l => (p, l) ∈ E)
    let NB : Fin x2 → Finset (Fin x1) := fun l => Finset.univ.filter (fun p => (p, l) ∈ E ∧ p ∉ A)
    let A' : Finset (Fin x1) := A.filter (fun p => (NA p).Nonempty)
    let B' : Finset (Fin x2) := B.filter (fun l => (NB l).Nonempty)
    let starsA : List (Star x1 x2) := A'.toList.map (fun p => Sum.inl (p, (NA p).toList))
    let starsB : List (Star x1 x2) := B'.toList.map (fun l => Sum.inr (l, (NB l).toList))
    let stars : List (Star x1 x2) := starsA ++ starsB
    have hpos : ∀ st ∈ stars, 0 < starSize st := by
      intro st hst
      simp only [stars, starsA, starsB, List.mem_append, List.mem_map, Finset.mem_toList] at hst
      rcases hst with ⟨p, hp, rfl⟩ | ⟨l, hl, rfl⟩
      · simp only [starSize, Finset.length_toList]
        exact Finset.card_pos.mpr (Finset.mem_filter.mp hp).2
      · simp only [starSize, Finset.length_toList]
        exact Finset.card_pos.mpr (Finset.mem_filter.mp hl).2
    have hsumA : (starsA.map starSize).sum = ∑ p ∈ A', (NA p).card := by
      have h1 : (starsA.map starSize) = A'.toList.map (fun p => (NA p).card) := by
        simp [starsA, starSize, Function.comp_def]
      rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hsumB : (starsB.map starSize).sum = ∑ l ∈ B', (NB l).card := by
      have h1 : (starsB.map starSize) = B'.toList.map (fun l => (NB l).card) := by
        simp [starsB, starSize, Function.comp_def]
      rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hcardE : (∑ p ∈ A', (NA p).card) + (∑ l ∈ B', (NB l).card) = E.card := by
      let EA : Finset (Fin x1 × Fin x2) := A'.biUnion (fun p => (NA p).image (fun l => (p, l)))
      let EB : Finset (Fin x1 × Fin x2) := B'.biUnion (fun l => (NB l).image (fun p => (p, l)))
      have hEA_card : EA.card = ∑ p ∈ A', (NA p).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl ?_
          intro p _
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        · intro p1 _ p2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e he1 he2
          simp only [Finset.mem_image] at he1 he2
          rcases he1 with ⟨l1, _, rfl⟩
          rcases he2 with ⟨l2, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      have hEB_card : EB.card = ∑ l ∈ B', (NB l).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl ?_
          intro l _
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
        · intro l1 _ l2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e he1 he2
          simp only [Finset.mem_image] at he1 he2
          rcases he1 with ⟨p1, _, rfl⟩
          rcases he2 with ⟨p2, _, heq⟩
          exact hne (Prod.mk.inj heq).2.symm
      have hdisj : Disjoint EA EB := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [EA, EB, Finset.mem_biUnion, Finset.mem_image] at he1 he2
        rcases he1 with ⟨p1, hp1, l1, _, rfl⟩
        rcases he2 with ⟨l2, _, p2, hp2, heq⟩
        have hp_eq : p2 = p1 := (Prod.mk.inj heq).1
        subst hp_eq
        have hp1A : p2 ∈ A := (Finset.mem_filter.mp hp1).1
        have hp2nA : p2 ∉ A := (Finset.mem_filter.mp hp2).2.2
        exact hp2nA hp1A
      have hunion : EA ∪ EB = E := by
        ext ⟨p, l⟩
        simp only [EA, EB, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro (⟨p1, _, l1, hl1, heq⟩ | ⟨l1, _, p1, hp1, heq⟩)
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact (Finset.mem_filter.mp hl1).2
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact (Finset.mem_filter.mp hp1).2.1
        · intro hpl
          by_cases hpA : p ∈ A
          · left
            refine ⟨p, Finset.mem_filter.mpr ⟨hpA, ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩⟩⟩,
              l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩, rfl⟩
          · right
            have hlB : l ∈ B := (hcov (p, l) hpl).resolve_left hpA
            refine ⟨l, Finset.mem_filter.mpr ⟨hlB, ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl, hpA⟩⟩⟩,
              p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl, hpA⟩, rfl⟩
      rw [← hEA_card, ← hEB_card, ← Finset.card_union_of_disjoint hdisj, hunion]
    have hsum_stars : (stars.map starSize).sum = E.card := by
      simp only [stars, List.map_append, List.sum_append, hsumA, hsumB, hcardE]
    have hstars_len : stars.length = A'.card + B'.card := by
      simp [stars, starsA, starsB]
    have hstars_ne : stars ≠ [] := by
      intro hnil
      have h0 : E.card = 0 := by
        rw [← hsum_stars, hnil]; rfl
      exact (Finset.card_pos.mpr hE_ne).ne' h0
    rcases addStars stars hpos (S0 x1 x2) [] (good_init x1 x2) (fun _ => Finset.Subset.rfl) with
      ⟨S1, gs1, ws1, hlen1, hwslen1, hG1, hws1_lt, _, hVal1⟩
    have hws1_ne : ws1 ≠ [] := by
      intro hnil
      apply hstars_ne
      apply List.eq_nil_of_length_eq_zero
      rw [← hwslen1, hnil]
      rfl
    rcases addOrTop ws1 hws1_ne S1 gs1 hG1 hws1_lt with
      ⟨gs2, wOut, hlen2, hG2, _, hPres2, hVal2⟩
    let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨gs2, wOut⟩
    have hC := circuit_from_good S1 gs2 wOut hG2
    refine ⟨C, S1, hC.1, ?_, ?_, hC.2.1, hC.2.2⟩
    · have hA' : A'.card ≤ A.card := Finset.card_filter_le _ _
      have hB' : B'.card ≤ B.card := Finset.card_filter_le _ _
      have hk_pos : 1 ≤ ws1.length := by
        cases ws1 with
        | nil => exact absurd rfl hws1_ne
        | cons _ _ => simp
      simp only [C, PEqualNP.CircuitLowerBounds.Circuit.size, hlen2, hlen1, List.length_nil,
        Nat.zero_add, hsum_stars, hwslen1, hstars_len]
      omega
    · intro z
      have hcf : PEqualNP.MetaComplexity.circuitFun (x1 + x2) C z = wireVal (x1 + x2) gs2 z wOut := rfl
      rw [hcf, hVal2 z, hVal1 z]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨st, hst, hst_eval⟩
        simp only [stars, starsA, starsB, List.mem_append, List.mem_map, Finset.mem_toList] at hst
        rcases hst with ⟨p, _, rfl⟩ | ⟨l, _, rfl⟩
        · simp only [starEval, Bool.and_eq_true, List.any_eq_true, Finset.mem_toList] at hst_eval
          rcases hst_eval with ⟨hzp, l, hl, hzl⟩
          exact ⟨p, l, (Finset.mem_filter.mp hl).2, hzp, hzl⟩
        · simp only [starEval, Bool.and_eq_true, List.any_eq_true, Finset.mem_toList] at hst_eval
          rcases hst_eval with ⟨⟨p, hp, hzp⟩, hzl⟩
          exact ⟨p, l, (Finset.mem_filter.mp hp).2.1, hzp, hzl⟩
      · rintro ⟨p, l, hpl, hzp, hzl⟩
        by_cases hpA : p ∈ A
        · refine ⟨Sum.inl (p, (NA p).toList), ?_, ?_⟩
          · simp only [stars, starsA, List.mem_append, List.mem_map, Finset.mem_toList]
            left
            exact ⟨p, Finset.mem_filter.mpr ⟨hpA, ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩⟩⟩, rfl⟩
          · simp only [starEval, Bool.and_eq_true, List.any_eq_true, Finset.mem_toList]
            exact ⟨hzp, l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩, hzl⟩
        · have hlB : l ∈ B := (hcov (p, l) hpl).resolve_left hpA
          refine ⟨Sum.inr (l, (NB l).toList), ?_, ?_⟩
          · simp only [stars, starsB, List.mem_append, List.mem_map, Finset.mem_toList]
            right
            exact ⟨l, Finset.mem_filter.mpr ⟨hlB, ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl, hpA⟩⟩⟩, rfl⟩
          · simp only [starEval, Bool.and_eq_true, List.any_eq_true, Finset.mem_toList]
            exact ⟨⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl, hpA⟩, hzp⟩, hzl⟩

/- The star construction above follows L-meta-2874. The matching and cover
   construction below follows the Hall argument of R-meta-2685-41. -/

namespace PEqualNP.Outside.L_meta_17681
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
abbrev inc {n m : ℕ} (u : Fin (n+m)) (e : Fin n × Fin m) :=
  Fin.castAdd m e.1 = u ∨ Fin.natAdd n e.2 = u
def board {n m : ℕ} (E : Finset (Fin n × Fin m)) (x : Fin (n+m) → Bool) :=
  decide (∃ e ∈ E, x (Fin.castAdd m e.1)=true ∧ x (Fin.natAdd n e.2)=true)
def paid {n m : ℕ} (E : Finset (Fin n × Fin m)) (C : Circuit) : Prop :=
  ∃ v : Fin (n+m), (E.filter (inc v)).Nonempty ∧ ∃ D : Circuit, Monotone2 D ∧
    circuitFun (n+m) D = board (E.filter (fun e => ¬ inc v e)) ∧
    D.size + (E.filter (inc v)).card + 1 ≤ C.size

theorem cover_peel {n m : ℕ} (E : Finset (Fin n × Fin m)) (C : Circuit)
    (A : Finset (Fin n)) (B : Finset (Fin m)) (covers : ∀ e ∈ E, e.1∈A ∨ e.2∈B)
    (budget : E.card+A.card+B.card ≤ C.size+1)
    (leaf : ∃ u, (E.filter (inc u)).card=1)
    (rem : ∀ v, (E.filter (fun e => ¬ inc v e)).Nonempty) : paid E C := by
  classical
  obtain ⟨u,hu⟩ := leaf
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hu
  have em : e ∈ E.filter (inc u) := he ▸ Finset.mem_singleton_self e
  obtain ⟨ein,touch⟩ := Finset.mem_filter.mp em
  have unique (f) (hf : f∈E) (uf : inc u f) : f=e := by
    have member := Finset.mem_filter.mpr ⟨hf,uf⟩
    exact Finset.mem_singleton.mp (he ▸ member)
  have hub : ∃ v : Fin (n+m), inc v e ∧ ∀ f∈E, ¬ inc v f → f.1≠e.1 ∧ f.2≠e.2 := by
    rcases touch with le|ri
    · refine ⟨Fin.natAdd n e.2,Or.inr rfl,?_⟩
      intro f hf away
      constructor
      · intro eq
        have ident := unique f hf (Or.inl ((congrArg (Fin.castAdd m) eq).trans le))
        exact away (Or.inr (congrArg (fun z : Fin n × Fin m => Fin.natAdd n z.2) ident))
      · exact fun eq => away (Or.inr (congrArg (Fin.natAdd n) eq))
    · refine ⟨Fin.castAdd m e.1,Or.inl rfl,?_⟩
      intro f hf away
      constructor
      · exact fun eq => away (Or.inl (congrArg (Fin.castAdd m) eq))
      · intro eq
        have ident := unique f hf (Or.inr ((congrArg (Fin.natAdd n) eq).trans ri))
        exact away (Or.inl (congrArg (fun z : Fin n × Fin m => Fin.castAdd m z.1) ident))
  obtain ⟨v,ev,iso⟩ := hub
  let R := E.filter (fun f => ¬ inc v f)
  have rcov : ∃ (P : Finset (Fin n)) (Q : Finset (Fin m)),
      (∀ f∈R, f.1∈P ∨ f.2∈Q) ∧ P.card+Q.card+1≤A.card+B.card := by
    rcases covers e ein with p|q
    · refine ⟨A.erase e.1,B,?_,?_⟩
      · intro f hf
        obtain ⟨mem,away⟩ := Finset.mem_filter.mp hf
        exact (covers f mem).imp (fun x => Finset.mem_erase.mpr ⟨(iso f mem away).1,x⟩) id
      · have := Finset.card_erase_add_one p
        omega
    · refine ⟨A,B.erase e.2,?_,?_⟩
      · intro f hf
        obtain ⟨mem,away⟩ := Finset.mem_filter.mp hf
        exact (covers f mem).imp id (fun x => Finset.mem_erase.mpr ⟨(iso f mem away).2,x⟩)
      · have := Finset.card_erase_add_one q
        omega
  obtain ⟨P,Q,cover,less⟩ := rcov
  obtain ⟨D,_,ao,size,sem,_⟩ := PEqualNP.Outside.L_meta_17681.Puncture.stars n m R P Q cover
  have partition : (E.filter (inc v)).card+R.card=E.card := by
    have disj : Disjoint (E.filter (inc v)) R := by
      rw [Finset.disjoint_left]
      exact fun f h k => (Finset.mem_filter.mp k).2 (Finset.mem_filter.mp h).2
    have uni : E.filter (inc v) ∪ R=E := by
      ext f
      simp only [R,Finset.mem_union,Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint disj,uni]
  have pos : 0<R.card := Finset.card_pos.mpr (rem v)
  refine ⟨v,⟨e,Finset.mem_filter.mpr ⟨ein,ev⟩⟩,D,fun g hg => ⟨ao.1 g hg,(ao.2.2 g hg).le⟩,?_,by omega⟩
  funext x
  rw [sem x]
  unfold board
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,mem,hi,hj⟩
    exact ⟨(i,j),mem,hi,hj⟩
  · rintro ⟨⟨i,j⟩,mem,hi,hj⟩
    exact ⟨i,j,mem,hi,hj⟩
end PEqualNP.Outside.L_meta_17681

namespace PEqualNP.Outside.L_meta_17681.Generation
open PEqualNP.CircuitLowerBounds
abbrev V (n m : ℕ) := Fin n ⊕ Fin m
abbrev Edge (n m : ℕ) := Fin n × Fin m
abbrev Flags {n m : ℕ} (E : Finset (Edge n m)) := {e : Edge n m // e∈E}

def rel {n m} (E : Finset (Edge n m)) : V n m → V n m → Prop
  | .inl p,.inr l => (p,l)∈E
  | .inr l,.inl p => (p,l)∈E
  | _,_ => False
instance {n m} (E : Finset (Edge n m)) (p q : V n m) : Decidable (rel E p q) := by
  cases p <;> cases q <;> unfold rel <;> infer_instance
def squareFree {n m} (E : Finset (Edge n m)) :=
  ∀a b : Fin n, ∀c d : Fin m, a≠b → c≠d → ¬((a,c)∈E ∧ (a,d)∈E ∧ (b,c)∈E ∧ (b,d)∈E)
def neighborhood {n m} (E : Finset (Edge n m)) (v : V n m) := Finset.univ.filter (rel E v)
theorem flipRel {n m} {E : Finset (Edge n m)} (a b : V n m) : rel E a b ↔ rel E b a := by
  cases a <;> cases b <;> rfl
theorem noLoop {n m} (E : Finset (Edge n m)) (a : V n m) : ¬rel E a a := by
  cases a <;> simp [rel]
theorem codegree {n m} {E : Finset (Edge n m)} (sq : squareFree E)
    (a b : V n m) (ab : a≠b) : (neighborhood E a ∩ neighborhood E b).card≤1 := by
  apply Finset.card_le_one.mpr
  intro c hc d hd
  obtain ⟨ac,bc⟩:=Finset.mem_inter.mp hc
  obtain ⟨ad,bd⟩:=Finset.mem_inter.mp hd
  have h₁:=(Finset.mem_filter.mp ac).2
  have h₂:=(Finset.mem_filter.mp ad).2
  have h₃:=(Finset.mem_filter.mp bc).2
  have h₄:=(Finset.mem_filter.mp bd).2
  by_contra cd
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all only [rel, ne_eq, Sum.inl.injEq,Sum.inr.injEq, not_false_eq_true]
  · exact sq _ _ _ _ ab cd ⟨h₁,h₂,h₃,h₄⟩
  · exact sq _ _ _ _ cd ab ⟨h₁,h₃,h₂,h₄⟩

def leftEnd {n m} (e : Edge n m) : V n m := .inl e.1
def rightEnd {n m} (e : Edge n m) : V n m := .inr e.2
def flag {n m} (e : Edge n m) (q : V n m) := decide (q=leftEnd e ∨ q=rightEnd e)
def pick {n m} : V n m →Bool | .inl _=>true | .inr _=>false
def key {n m} (b:Bool) (e:Edge n m) := if b then leftEnd e else rightEnd e
def value {n m} (b:Bool) (e:Edge n m) := if b then rightEnd e else leftEnd e
theorem recover {n m} (b:Bool) (e f:Edge n m) (hk:key b e=key b f) (hv:value b e=value b f) : e=f := by
  cases b <;> apply Prod.ext <;> simp_all [key,value,leftEnd,rightEnd]
theorem own {n m} {E : Finset (Edge n m)} {c j : V n m} {e : Edge n m}
    (cj : rel E c j) (ce : flag e c=true) (je : flag e j=true) :
    key (pick c) e=c ∧ value (pick c) e=j := by
  have ne : c≠j := fun h=>noLoop E j (h ▸ cj)
  simp only [flag,decide_eq_true_eq] at ce je
  rcases ce with rfl|rfl <;> rcases je with rfl|rfl <;> simp_all [pick,key,value,leftEnd,rightEnd]

theorem narrow {n m} {E : Finset (Edge n m)} (sq : squareFree E) (A B : Finset (V n m))
    (ok : ∀a∈A,∀b∈B,rel E a b) : A.card≤1 ∨ B.card≤1 := by
  by_cases small : A.card≤1
  · exact Or.inl small
  obtain ⟨a,ha,b,hb,ab⟩:=Finset.one_lt_card.mp (Nat.lt_of_not_ge small)
  right
  apply (Finset.card_le_card (t:=neighborhood E a ∩ neighborhood E b) _).trans (codegree sq a b ab)
  intro x hx
  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok a ha x hx⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok b hb x hx⟩⟩
end PEqualNP.Outside.L_meta_17681.Generation

namespace PEqualNP.Outside.L_meta_17681.Generation
inductive GateView (α : Type) (w : ℕ) where
  | zero
  | input (q : α)
  | meet (a b : ℕ) (ha:a<w) (hb:b<w)
  | join (a b : ℕ) (ha:a<w) (hb:b<w)
structure Tape (α : Type) where
  view : ∀w,GateView α w
  ors : Finset ℕ
  ands : Finset ℕ
  orMem : ∀w a b ha hb, view w=.join a b ha hb → w∈ors
  andMem : ∀w a b ha hb, view w=.meet a b ha hb → w∈ands
namespace Tape
variable {α : Type} [DecidableEq α]
def eval (D : Tape α) (x : α→Bool) (w : ℕ) : Bool :=
  match D.view w with
  | .zero => false
  | .input q => x q
  | .meet a b _ _ => D.eval x a && D.eval x b
  | .join a b _ _ => D.eval x a || D.eval x b
termination_by w
def raw (D : Tape α) (w : ℕ) : Finset α :=
  match D.view w with
  | .zero => ∅
  | .input q => {q}
  | .meet .. => ∅
  | .join a b _ _ => D.raw a ∪ D.raw b
termination_by w
def Meet (D : Tape α) (w : ℕ) := ∃a b, ∃ha:a<w,∃hb:b<w,D.view w=.meet a b ha hb
theorem firstRead (D : Tape α) (x : α→Bool) (k : ℕ) (quiet : ∀j,D.Meet j → j<k → D.eval x j=false) :
    ∀w,w<k → D.eval x w=true → ∃j∈D.raw w,x j=true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro wk hit
    rw [raw]
    cases h:D.view w with
    | zero => rw [eval,h] at hit; contradiction
    | input q => exact ⟨q,by simp,by simpa only [eval,h] using hit⟩
    | meet a b ha hb => exact (by have z:=quiet w ⟨a,b,ha,hb,h⟩ wk; simp_all : False).elim
    | join a b ha hb =>
      rw [eval,h,Bool.or_eq_true] at hit
      rcases hit with x|y
      · obtain ⟨j,hj,t⟩:=ih a ha (lt_trans ha wk) x
        exact ⟨j,Finset.mem_union_left _ hj,t⟩
      · obtain ⟨j,hj,t⟩:=ih b hb (lt_trans hb wk) y
        exact ⟨j,Finset.mem_union_right _ hj,t⟩
theorem fires (D : Tape α) (x:α→Bool) (w:ℕ) : ∀q∈D.raw w, x q=true → D.eval x w=true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rw [raw,eval]
    cases h:D.view w with
    | zero => simp
    | input q => simp
    | meet a b ha hb => simp
    | join a b ha hb =>
      intro q hq hqv
      rcases Finset.mem_union.mp hq with l|r
      · simp [ih a ha q l hqv]
      · simp [ih b hb q r hqv]
end Tape
end PEqualNP.Outside.L_meta_17681.Generation

namespace PEqualNP.Outside.L_meta_17681.Generation.Anchor
variable {α : Type} [DecidableEq α]
def Admission (F : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
  (F w).card ≤ 1 ∨ (∃ i<w, F w ⊆ F i) ∨
  (w∈O ∧ ∃ a<w, ∃ b<w, F w ⊆ F a ∪ F b)
theorem thinout (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α) (N : ℕ) :
    ∃ R : Finset α, R.card ≤ (O.filter (·<N)).card ∧ z∉R ∧ ∀ i<N, (F i \ R).card ≤ 1 := by
  classical
  induction N with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨R,hR,hz,prior⟩ := ih
    have sub : O.filter (·<n) ⊆ O.filter (·<n+1) :=
      fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,by have := (Finset.mem_filter.mp hi).2;omega⟩
    have keep (small : (F n \ R).card ≤ 1) :
        ∃ R' : Finset α, R'.card ≤ (O.filter (·<n+1)).card ∧ z∉R' ∧ ∀ i<n+1, (F i \ R').card ≤ 1 :=
      ⟨R,hR.trans (Finset.card_le_card sub),hz,fun i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact prior _ hi
        · exact small⟩
    by_cases tiny : (F n \ R).card ≤ 1
    · exact keep tiny
    obtain h0|⟨a,ha,hs⟩|⟨ho,a,ha,b,hb,hu⟩ := h n
    · exact keep ((Finset.card_le_card Finset.sdiff_subset).trans h0)
    · apply keep
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _))).trans (prior a ha)
    · have all : F n \ R ⊆ (F a \ R) ∪ (F b \ R) := by
        intro i hi
        obtain ⟨good,old⟩ := Finset.mem_sdiff.mp hi
        rcases Finset.mem_union.mp (hu good) with hx|hx
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
      have two : (F n \ R).card ≤ 2 :=
        (Finset.card_le_card all).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (prior a ha) (prior b hb)))
      have ex : ∃ x ∈ F n \ R, x ≠ z := by
        obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge tiny)
        by_cases h : x=z
        · exact ⟨y,hy,fun e => hxy (h.trans e.symm)⟩
        · exact ⟨x,hx,h⟩
      obtain ⟨x,hx,hne⟩ := ex
      have ns : O.filter (·<n+1) = insert n (O.filter (·<n)) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨hi,lt⟩
          by_cases eq : i=n
          · exact Or.inl eq
          · exact Or.inr ⟨hi,by omega⟩
        · rintro (rfl|⟨hi,lt⟩)
          · exact ⟨ho,by omega⟩
          · exact ⟨hi,by omega⟩
      have card : (O.filter (·<n+1)).card = (O.filter (·<n)).card+1 := by rw [ns];simp
      refine ⟨insert x R, (Finset.card_insert_le ..).trans (by omega), by simpa [hz] using Ne.symm hne, ?_⟩
      intro i hi
      have eq : F i \ insert x R = (F i \ R).erase x := by ext u; simp;tauto
      rw [eq]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact (Finset.card_le_card (Finset.erase_subset ..)).trans (prior _ hi)
      · rw [Finset.card_erase_of_mem hx];omega

theorem many (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α)
    (roots : Finset ℕ) (N : ℕ) (before : ∀ i∈roots, i<N) :
    (roots.biUnion F).card ≤ O.card + roots.card := by
  classical
  obtain ⟨R,size,_,tiny⟩:=thinout F O h z N
  have contain : roots.biUnion F ⊆ R ∪ roots.biUnion (fun i=>F i \ R) := by
    intro x hx
    by_cases inR : x∈R
    · exact Finset.mem_union_left _ inR
    · obtain ⟨i,hi,hx⟩:=Finset.mem_biUnion.mp hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_sdiff.mpr ⟨hx,inR⟩⟩)
  have past := size.trans (Finset.card_filter_le ..)
  have sum : (∑i∈roots,(F i \ R).card) ≤ ∑_i∈roots,1 :=
    Finset.sum_le_sum (fun i hi=>tiny i (before i hi))
  have small := (Finset.card_biUnion_le).trans sum
  simp at small
  exact (Finset.card_le_card contain).trans ((Finset.card_union_le ..).trans (Nat.add_le_add past small))

def primitiveGraph (P : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
    (P w).card ≤ 1 ∨ (∃ i < w, P w = P i) ∨
    (w ∈ O ∧ ∃ a < w, ∃ b < w, P w = P a ∪ P b)

def localSupport (P : ℕ → Finset α) (T : Finset α) (w : ℕ) := if P w ⊆ T then P w else ∅
def multi (P : ℕ → Finset α) (O : Finset ℕ) (T : Finset α) :=
  O.filter fun w=>P w ⊆ T ∧ 2≤(P w).card

theorem localRoots (P : ℕ → Finset α) (O : Finset ℕ) (graph : primitiveGraph P O)
    (T : Finset α) (roots : Finset ℕ) (N : ℕ) (z : α) (before : ∀ i∈roots, i<N)
    (inside : ∀ i∈roots, P i ⊆ T) :
    (roots.biUnion P).card ≤ (multi P O T).card + roots.card := by
  classical
  have ok : Admission (localSupport P T) (multi P O T) := by
    intro w
    by_cases here : P w ⊆ T
    · by_cases small : (P w).card≤1
      · exact Or.inl (by simpa [localSupport,here] using small)
      · rcases graph w with base|⟨a,ha,eq⟩|⟨pay,a,ha,b,hb,eq⟩
        · exact False.elim (small base)
        · exact Or.inr (Or.inl ⟨a,ha,by simp [localSupport,eq]⟩)
        · have ap : P a ⊆ T := fun _ h=>here (eq ▸ Finset.mem_union_left _ h)
          have bp : P b ⊆ T := fun _ h=>here (eq ▸ Finset.mem_union_right _ h)
          exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨pay,here,by omega⟩,a,ha,b,hb,
            by simp only [localSupport,if_pos here,if_pos ap,if_pos bp]; rw [eq]⟩)
    · exact Or.inl (by simp [localSupport,here])
  have same : roots.biUnion P = roots.biUnion (localSupport P T) := by
    ext x
    simp only [Finset.mem_biUnion]
    exact exists_congr fun i=> and_congr_right (fun hi=>by simp [localSupport,inside i hi])
  rw [same]
  exact many _ _ ok z roots N before

theorem separate (P : ℕ → Finset α) (O : Finset ℕ) (T U : Finset α)
    (codegree : (T ∩ U).card ≤ 1) : Disjoint (multi P O T) (multi P O U) := by
  rw [Finset.disjoint_left]
  intro w ht hu
  obtain ⟨_,t,k⟩:=Finset.mem_filter.mp ht
  obtain ⟨_,u,_⟩:=Finset.mem_filter.mp hu
  have sub : P w ⊆ T∩U := fun _ h=>Finset.mem_inter.mpr ⟨t h,u h⟩
  have bound:=(Finset.card_le_card sub).trans codegree
  omega
end PEqualNP.Outside.L_meta_17681.Generation.Anchor
namespace PEqualNP.Outside.L_meta_17681.Generation
theorem fibers {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype β] (s : Finset α) (f : α→β) :
    (∑b:β,(s.filter (fun a=>f a=b)).card)=s.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private theorem portImage {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (r : Finset ℕ) (label : α→β) (P : ℕ→Finset β) (port : α→ℕ)
    (used : ∀e∈s, port e∈r) (readVal : ∀e∈s, label e∈P (port e)) :
    s.image label ⊆ r.biUnion P := by
  intro x hx
  obtain ⟨e,he,eqx⟩ : ∃ e∈s, label e=x := Finset.mem_image.mp hx
  rw [←eqx]
  exact Finset.mem_biUnion.mpr ⟨port e,used e he,readVal e he⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem chargedRaw {Pin Flag : Type} [Fintype Pin] [Fintype Flag] [DecidableEq Pin] [DecidableEq Flag]
    (seed : Pin) (pick : Pin→Bool) (neighbor : Pin→Finset Pin)
    (codegree : ∀c d, c≠d → (neighbor c ∩ neighbor d).card≤1)
    (key val : Bool→Flag→Pin)
    (injectFlag : ∀ b e f, key b e=key b f → val b e=val b f → e=f)
    (P : ℕ→Finset Pin) (O A : Finset ℕ) (graph : Anchor.primitiveGraph P O) (owner : Flag→ℕ)
    (center : ℕ→Pin) (arm : ℕ→ℕ)
    (paid : ∀e, owner e∈A)
    (inside : ∀e, P (arm (owner e)) ⊆ neighbor (center (owner e)))
    (touch : ∀e, key (pick (center (owner e))) e=center (owner e) ∧
                  val (pick (center (owner e))) e ∈ P (arm (owner e))) :
    (Finset.univ : Finset Flag).card ≤ A.card + (O.filter fun w=>2≤(P w).card).card := by
  classical
  let jobs := (Finset.univ : Finset Flag).image owner
  let assigned := fun (c:Pin)=>(Finset.univ : Finset Flag).filter fun e=>center (owner e)=c
  let gs := fun (c:Pin)=>jobs.filter (fun g=>center g=c)
  let charge := fun (c:Pin)=>Anchor.multi P O (neighbor c)
  have byCenter (c : Pin) : (assigned c).card ≤ (charge c).card + (gs c).card := by
    let r := (gs c).image arm
    let b := pick c
    have inj : Set.InjOn (val b) (assigned c : Set Flag) := by
      intro e he f hf eq
      have ce:=(Finset.mem_filter.mp he).2
      have cf:=(Finset.mem_filter.mp hf).2
      have k1:=(touch e).1
      have k2:=(touch f).1
      rw [ce] at k1
      rw [cf] at k2
      exact injectFlag b e f (k1.trans k2.symm) eq
    have reach : (assigned c).image (val b) ⊆ r.biUnion P := by
      refine portImage (assigned c) r (val b) P (fun e=>arm (owner e)) ?_ ?_
      · intro e he
        have ce : center (owner e)=c := (Finset.mem_filter.mp he).2
        have j : owner e∈jobs := Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
        exact Finset.mem_image.mpr ⟨owner e,Finset.mem_filter.mpr ⟨j,ce⟩,rfl⟩
      · intro e he
        have ce : center (owner e)=c := (Finset.mem_filter.mp he).2
        have valHit:=(touch e).2
        rw [ce] at valHit
        exact valHit
    have enclosed : ∀w∈r,P w ⊆ neighbor c := by
      intro w hw
      obtain ⟨g,hg,eqw⟩:=Finset.mem_image.mp hw
      rw [←eqw]
      obtain ⟨j,ce⟩:=Finset.mem_filter.mp hg
      obtain ⟨e,_,eqg⟩:=Finset.mem_image.mp j
      rw [←eqg] at ce ⊢
      simpa only [ce] using inside e
    have bound:=Anchor.localRoots P O graph (neighbor c)
      r (r.sup id + 1) seed (fun i hi=>Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)) enclosed
    calc
      (assigned c).card = ((assigned c).image (val b)).card := (Finset.card_image_of_injOn inj).symm
      _ ≤ (r.biUnion P).card := Finset.card_le_card reach
      _ ≤ (charge c).card+r.card := bound
      _ ≤ (charge c).card+(gs c).card := Nat.add_le_add_left Finset.card_image_le _
  have split : (Finset.univ.biUnion charge).card=∑ c:Pin,(charge c).card := by
    rw [Finset.card_biUnion (by
      intro c _ d _ ne
      apply Anchor.separate
      exact codegree c d ne)]
  have sub : Finset.univ.biUnion charge ⊆ O.filter fun w=>2≤(P w).card := by
    intro w hw
    obtain ⟨c,_,wh⟩:=Finset.mem_biUnion.mp hw
    obtain ⟨pay,_,two⟩:=Finset.mem_filter.mp wh
    exact Finset.mem_filter.mpr ⟨pay,two⟩
  have jsub : jobs ⊆ A := by
    intro g hg
    obtain ⟨e,_,eqg⟩:=Finset.mem_image.mp hg
    exact eqg ▸ paid e
  have total:= Finset.sum_le_sum (s:=Finset.univ) (fun c _=>byCenter c)
  have flags : (∑ c:Pin,(assigned c).card)=(Finset.univ : Finset Flag).card := by
    exact fibers Finset.univ (fun e:Flag=>center (owner e))
  have gsSize : (∑ c:Pin,(gs c).card)=jobs.card := fibers jobs center
  rw [Finset.sum_add_distrib,flags,gsSize,←split] at total
  have jc:=Finset.card_le_card jsub
  have oc:=Finset.card_le_card sub
  omega
end PEqualNP.Outside.L_meta_17681.Generation

namespace PEqualNP.Outside.L_meta_17681.Generation
open Tape
variable {n m : ℕ} (E : Finset (Edge n m)) (D : Tape (V n m))
def onlyOne (w:ℕ) := ∀e∈E,∀f∈E,D.eval (flag e) w=true → D.eval (flag f) w=true → e=f
def banked (w:ℕ) := ∃c:V n m, ∃t:ℕ,D.raw t⊆neighborhood E c ∧
  ∀e∈E,D.eval (flag e) w=true → key (pick c) e=c ∧ value (pick c) e∈D.raw t

def relaxed := ∀w a b ha hb,D.view w=.meet a b ha hb →
    (∀i∈D.raw a,∀j∈D.raw b,rel E i j) ∨ (onlyOne E D w ∨ banked E D w)

theorem rawGraph : Anchor.primitiveGraph D.raw D.ors := by
  intro w
  rw [Tape.raw]
  cases h:D.view w with
  | zero => simp
  | input q => simp
  | meet a b ha hb => simp
  | join a b ha hb => exact Or.inr (Or.inr ⟨D.orMem _ _ _ _ _ h,a,ha,b,hb,rfl⟩)

theorem starCosts (sq : squareFree E) (good : relaxed E D) (v:ℕ) (empty:D.raw v=∅)
    (all : ∀e∈E,D.eval (flag e) v=true) (nonempty:E.Nonempty)
    (rawPins : ∀q:V n m,∃w,D.raw w={q}) :
    E.card ≤ D.ands.card+(D.ors.filter fun w=>2≤(D.raw w).card).card := by
  classical
  have event (e:Flags E) : ∃w,D.Meet w ∧ D.eval (flag e.val) w=true := by
    by_contra no
    have quiet : ∀j,D.Meet j → j<v+1 → D.eval (flag e.val) j=false :=
      fun j hj _ => Bool.eq_false_iff.mpr (fun h=>no ⟨j,hj,h⟩)
    obtain ⟨i,hi,_⟩:=D.firstRead (flag e.val) (v+1) quiet v (by omega) (all _ e.property)
    simp [empty] at hi
  let owner (e:Flags E):=Nat.find (event e)
  have learn (e:Flags E) : D.Meet (owner e) ∧ D.eval (flag e.val) (owner e)=true := Nat.find_spec (event e)
  obtain ⟨seed,seedMem⟩:=nonempty
  have select (k:ℕ) : ∃c:V n m, ∃t:ℕ, ∀e:Flags E,owner e=k →
      D.raw t⊆neighborhood E c ∧ key (pick c) e.val=c ∧ value (pick c) e.val∈D.raw t := by
    by_cases active:∃e:Flags E,owner e=k
    · obtain ⟨e,he⟩:=active
      obtain ⟨a,b,ha,hb,view⟩:D.Meet k:=he ▸ (learn e).1
      have reads (f:Flags E) (hf:owner f=k) :
          (∃i∈D.raw a, flag f.val i=true) ∧ (∃j∈D.raw b,flag f.val j=true) := by
        have quiet : ∀j,D.Meet j→j<k→D.eval (flag f.val) j=false := by
          intro j hj lt
          apply Bool.eq_false_iff.mpr
          intro yes
          have seen : owner f≤j := Nat.find_min' (event f) ⟨hj,yes⟩
          omega
        have hit : D.eval (flag f.val) k=true := hf ▸ (learn f).2
        rw [Tape.eval,view,Bool.and_eq_true] at hit
        exact ⟨D.firstRead _ _ quiet a ha hit.1,D.firstRead _ _ quiet b hb hit.2⟩
      rcases good _ _ _ _ _ view with clean|single
      · obtain ⟨⟨u,hu,_⟩,⟨z,hz,_⟩⟩:=reads e he
        have side (p q:ℕ) (c:V n m) (hc:c∈D.raw p) (few:(D.raw p).card≤1)
            (compat:∀i∈D.raw p,∀j∈D.raw q,rel E i j)
            (extract:∀f:Flags E,owner f=k→(∃i∈D.raw p,flag f.val i=true)∧(∃j∈D.raw q,flag f.val j=true)) :
            ∀f:Flags E,owner f=k→ D.raw q⊆neighborhood E c ∧ key (pick c) f.val=c ∧ value (pick c) f.val∈D.raw q := by
          intro f hf
          obtain ⟨⟨i,hi,onI⟩,⟨j,hj,onJ⟩⟩:=extract f hf
          have eq:=Finset.card_le_one.mp few i hi c hc
          subst i
          obtain ⟨h₁,h₂⟩:=own (compat c hc j hj) onI onJ
          exact ⟨fun y hy=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,compat c hc y hy⟩,h₁,h₂ ▸ hj⟩
        rcases narrow sq _ _ clean with l|r
        · exact ⟨u,b,side a b u hu l clean reads⟩
        · exact ⟨z,a,side b a z hz r (fun i hi j hj=>(flipRel _ _).mp (clean j hj i hi)) (fun f hf=>(reads f hf).symm)⟩
      · rcases single with single|⟨c,t,pure,cover⟩
        · obtain ⟨t,rawt⟩:=rawPins (rightEnd e.val)
          refine ⟨leftEnd e.val,t,?_⟩
          intro f hf
          have eq:f=e := Subtype.ext (single _ f.property _ e.property (hf ▸ (learn f).2) (he ▸ (learn e).2))
          subst f
          rw [rawt]
          refine ⟨?_,rfl,Finset.mem_singleton_self _⟩
          intro j hj
          have eq:=Finset.mem_singleton.mp hj
          subst j
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.property⟩
        · exact ⟨c,t,fun f hf=>⟨pure,cover _ f.property (hf ▸ (learn f).2)⟩⟩
    · exact ⟨leftEnd seed,0,fun e he=>False.elim (active ⟨e,he⟩)⟩
  choose c arm cert using select
  have paid (e:Flags E) : owner e∈D.ands := by
    obtain ⟨a,b,ha,hb,h⟩:=(learn e).1
    exact D.andMem _ _ _ _ _ h
  have price:=chargedRaw (leftEnd seed) pick (neighborhood E) (codegree sq)
    (fun b (e:Flags E)=>key b e.val) (fun b (e:Flags E)=>value b e.val)
    (fun b e f h₁ h₂=>Subtype.ext (recover b e.val f.val h₁ h₂))
    D.raw D.ors D.ands (rawGraph D) owner c arm paid
    (fun e=>(cert (owner e) e rfl).1) (fun e=>(cert (owner e) e rfl).2)
  simpa only [Finset.card_univ,Fintype.card_coe] using price
end PEqualNP.Outside.L_meta_17681.Generation

namespace PEqualNP.Outside.L_meta_17681.Generation
open Tape
variable {n m : ℕ} (E M:Finset (Edge n m)) (D:Tape (V n m))
def matched (w:ℕ) : Finset (Flags M) := Finset.univ.filter fun e=>D.eval (flag e.val) w=true
def chosen (w:ℕ) : Finset (Flags M) := if (D.raw w).card≤1 then matched M D w else ∅
theorem matchCosts (sq:squareFree E) (good:relaxed E D) (sub:M⊆E)
    (li:Set.InjOn Prod.fst (M:Set (Edge n m))) (ri:Set.InjOn Prod.snd (M:Set (Edge n m)))
    (v:ℕ) (empty:D.raw v=∅) (all:∀e∈E,D.eval (flag e) v=true) :
    M.card ≤ (D.ors.filter (fun w=>(D.raw w).card≤1)).card + 1 := by
  classical
  by_cases ne:M.Nonempty
  · obtain ⟨e,he⟩:=ne
    let seed:Flags M:=⟨e,he⟩
    have admission:Anchor.Admission (chosen M D) (D.ors.filter (fun w=>(D.raw w).card≤1)) := by
      intro w
      by_cases ok:(D.raw w).card≤1
      · cases view:D.view w with
        | zero =>
          left
          have z:matched M D w=∅ := by ext f; simp [matched,Tape.eval,view]
          simp [chosen,ok,z]
        | input q =>
          left
          rw [chosen,if_pos ok,Finset.card_le_one]
          intro f hf g hg
          have a:=(Finset.mem_filter.mp hf).2
          have b:=(Finset.mem_filter.mp hg).2
          rw [Tape.eval,view] at a b
          cases q with
          | inl p =>
            have eq₁:p=f.val.1 := by simpa [flag,leftEnd,rightEnd] using a
            have eq₂:p=g.val.1 := by simpa [flag,leftEnd,rightEnd] using b
            exact Subtype.ext (li f.property g.property (eq₁.symm.trans eq₂))
          | inr l =>
            have eq₁:l=f.val.2 := by simpa [flag,leftEnd,rightEnd] using a
            have eq₂:l=g.val.2 := by simpa [flag,leftEnd,rightEnd] using b
            exact Subtype.ext (ri f.property g.property (eq₁.symm.trans eq₂))
        | meet a b ha hb =>
          rcases good _ _ _ _ _ view with clean|single
          · have merge (f:Flags M) (hf:f∈matched M D w) : f∈matched M D a ∧ f∈matched M D b := by
              have val:=(Finset.mem_filter.mp hf).2
              rw [Tape.eval,view,Bool.and_eq_true] at val
              exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,val.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,val.2⟩⟩
            rcases narrow sq _ _ clean with l|r
            · exact Or.inr (Or.inl ⟨a,ha,by simpa [chosen,ok,l] using
                (show matched M D w⊆matched M D a from fun f hf=>(merge f hf).1)⟩)
            · exact Or.inr (Or.inl ⟨b,hb,by simpa [chosen,ok,r] using
                (show matched M D w⊆matched M D b from fun f hf=>(merge f hf).2)⟩)
          · left
            rw [chosen,if_pos ok,Finset.card_le_one]
            intro f hf g hg
            rcases single with single|⟨c,t,_,cover⟩
            · exact Subtype.ext (single _ (sub f.property) _ (sub g.property) (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2)
            · have kf:=(cover _ (sub f.property) (Finset.mem_filter.mp hf).2).1
              have kg:=(cover _ (sub g.property) (Finset.mem_filter.mp hg).2).1
              have eq:=kf.trans kg.symm
              cases c with
              | inl p =>
                apply Subtype.ext
                apply li f.property g.property
                simpa [pick,key,leftEnd] using eq
              | inr l =>
                apply Subtype.ext
                apply ri f.property g.property
                simpa [pick,key,rightEnd] using eq
        | join a b ha hb =>
          have eq : D.raw w=D.raw a∪D.raw b := by rw [Tape.raw,view]
          have aa:(D.raw a).card≤1 := (Finset.card_le_card (show D.raw a⊆D.raw a∪D.raw b from fun _ hx=>Finset.mem_union_left _ hx)).trans (eq ▸ ok)
          have bb:(D.raw b).card≤1 := (Finset.card_le_card (show D.raw b⊆D.raw a∪D.raw b from fun _ hx=>Finset.mem_union_right _ hx)).trans (eq ▸ ok)
          refine Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨D.orMem _ _ _ _ _ view,ok⟩,a,ha,b,hb,?_⟩)
          simp only [chosen,if_pos ok,if_pos aa,if_pos bb]
          intro f hf
          have t:=(Finset.mem_filter.mp hf).2
          rw [Tape.eval,view,Bool.or_eq_true] at t
          rcases t with l|r
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩)
      · left; simp [chosen,ok]
    have top:chosen M D v=Finset.univ := by
      ext f
      simp [chosen,empty,matched,all f.val (sub f.property)]
    have cost:=Anchor.many (chosen M D) _ admission seed {v} (v+1)
      (by intro i hi; obtain rfl:=Finset.mem_singleton.mp hi;omega)
    simpa [top] using cost
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne];simp

theorem sharp (sq:squareFree E) (good:relaxed E D) (sub:M⊆E)
    (li:Set.InjOn Prod.fst (M:Set (Edge n m))) (ri:Set.InjOn Prod.snd (M:Set (Edge n m)))
    (v:ℕ) (empty:D.raw v=∅) (all:∀e∈E,D.eval (flag e) v=true) (nonempty:E.Nonempty)
    (rawPins:∀q:V n m,∃w,D.raw w={q}) : E.card+M.card≤D.ands.card+D.ors.card+1 := by
  classical
  have large:=starCosts E D sq good v empty all nonempty rawPins
  have small:=matchCosts E M D sq good sub li ri v empty all
  let L:=D.ors.filter fun w=>2≤(D.raw w).card
  let S:=D.ors.filter fun w=>(D.raw w).card≤1
  have dis:Disjoint L S := by
    rw [Finset.disjoint_left]
    intro w hl hs
    have a:=(Finset.mem_filter.mp hl).2
    have b:=(Finset.mem_filter.mp hs).2
    omega
  have union:L∪S⊆D.ors := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  have size:=Finset.card_le_card union
  rw [Finset.card_union_of_disjoint dis] at size
  change E.card≤D.ands.card+L.card at large
  change M.card≤S.card+1 at small
  omega
end PEqualNP.Outside.L_meta_17681.Generation

namespace PEqualNP.Outside.L_meta_17681.Generation
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
private def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i Bool.false)]

private lemma foldl_step_len (gs : List Gate) (init : List Bool) :
    (gs.foldl stepWire init).length = init.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
    simp [ih]
    omega

private lemma foldl_step_getD_lt (gs : List Gate) (init : List Bool) (w : ℕ) (hw : w < init.length) :
    (gs.foldl stepWire init).getD w Bool.false = init.getD w Bool.false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
    have hlen : w < (gs.foldl stepWire init).length := by rw [foldl_step_len]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
    exact ih

private lemma wires_eq_foldl (C : Circuit) (inp : List Bool) :
    C.wires inp = C.gates.foldl stepWire inp := rfl

private lemma wires_len (C : Circuit) (inp : List Bool) :
    (C.wires inp).length = inp.length + C.gates.length :=
  foldl_step_len C.gates inp

private lemma wires_getD_input (C : Circuit) (inp : List Bool) (w : ℕ) (hw : w < inp.length) :
    (C.wires inp).getD w Bool.false = inp.getD w Bool.false :=
  foldl_step_getD_lt C.gates inp w hw

private lemma wires_getD_gate (C : Circuit) (inp : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires inp).getD (inp.length + j) Bool.false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i =>
        ((C.gates.take j).foldl stepWire inp).getD i Bool.false) := by
  have hsplit : C.gates = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by
    calc C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
      _ = C.gates.take j ++ (C.gates[j] :: C.gates.drop (j + 1)) := by rw [List.drop_eq_getElem_cons hj]
      _ = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by simp
  rw [wires_eq_foldl]
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  set pref := (C.gates.take j).foldl stepWire inp
  have hplen : pref.length = inp.length + j := by
    simp only [pref, foldl_step_len, List.length_take]
    omega
  have hlt : inp.length + j < (stepWire pref C.gates[j]).length := by
    simp only [stepWire, List.length_append, List.length_singleton, hplen]; omega
  rw [foldl_step_getD_lt _ _ _ hlt]
  simp only [stepWire, List.getD_eq_getElem?_getD]
  rw [← hplen, List.getElem?_append_right (le_refl _)]
  simp

private lemma wires_getD_take_eq (C : Circuit) (inp : List Bool) (j i : ℕ)
    (hj : j ≤ C.gates.length) (hi : i < inp.length + j) :
    ((C.gates.take j).foldl stepWire inp).getD i Bool.false =
      (C.wires inp).getD i Bool.false := by
  have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
  rw [wires_eq_foldl]
  conv_rhs => rw [hsplit]
  rw [List.foldl_append]
  have hplen : ((C.gates.take j).foldl stepWire inp).length = inp.length + j := by
    rw [foldl_step_len, List.length_take]; omega
  exact (foldl_step_getD_lt (C.gates.drop j) ((C.gates.take j).foldl stepWire inp) i (by omega)).symm

private lemma wires_getD_gate_full (C : Circuit) (inp : List Bool) (j : ℕ) (hj : j < C.gates.length)
    (hrb : ∀ i ∈ (C.gates[j]).inputs, i < inp.length + j) :
    (C.wires inp).getD (inp.length + j) Bool.false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i => (C.wires inp).getD i Bool.false) := by
  rw [wires_getD_gate C inp j hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact wires_getD_take_eq C inp j i (le_of_lt hj) (hrb i hi)

private lemma wires_getD_ge (C : Circuit) (inp : List Bool) (w : ℕ)
    (hw : inp.length + C.gates.length ≤ w) :
    (C.wires inp).getD w Bool.false = Bool.false := by
  rw [List.getD_eq_getElem?_getD]
  have hlen : (C.wires inp).length ≤ w := by rw [wires_len]; exact hw
  rw [List.getElem?_eq_none hlen]
  rfl

def decode {n m:ℕ} (i:Fin (n+m)) : V n m := Fin.addCases Sum.inl Sum.inr i
def word {n m:ℕ} (x:V n m→Bool) := List.ofFn (fun j:Fin (n+m)=>x (decode j))
def physical {n m} (C:Circuit) (x:V n m→Bool) (w:ℕ) := (C.wires (word x)).getD w false
def ports (n:ℕ) (C:Circuit) (b:Bool) := ((Finset.range C.size).filter fun j=>(gateAt C j).op.eval [false,true]=b).image (n+·)

theorem portSum (n:ℕ) (C:Circuit) : (ports n C false).card+(ports n C true).card=C.size := by
  classical
  have inj:Function.Injective ((n+·):ℕ→ℕ):=fun i j h=>Nat.add_left_cancel h
  unfold ports
  rw [Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ inj]
  have h:=Finset.card_filter_add_card_filter_not (s:=Finset.range C.size) (fun j=>(gateAt C j).op.eval [false,true]=false)
  simpa using h

def ViewOK {n m} (C:Circuit) (w:ℕ) : GateView (V n m) w → Prop
  | .zero => ∀x:V n m→Bool,physical C x w=false
  | .input q => ∀x:V n m→Bool,physical C x w=x q
  | .meet a b _ _ => w∈ports (n+m) C false ∧ ∀x:V n m→Bool,physical C x w=(physical C x a && physical C x b)
  | .join a b _ _ => w∈ports (n+m) C true ∧ ∀x:V n m→Bool,physical C x w=(physical C x a || physical C x b)

theorem classify {n m} (C:Circuit) (ao:IsAO2 (n+m) C) (w:ℕ) :
    ∃v:GateView (V n m) w, ViewOK C w v ∧ ∀h:w<n+m,v=.input (decode ⟨w,h⟩) := by
  by_cases raw:w<n+m
  · refine ⟨.input (decode ⟨w,raw⟩),?_,fun _=>rfl⟩
    intro x
    unfold physical
    rw [wires_getD_input _ _ _ (by simpa [word] using raw)]
    simp [word,List.getD_eq_getElem?_getD,raw]
  let j:=w-(n+m)
  have eqw : n+m+j=w := by dsimp [j];omega
  by_cases actual:j<C.gates.length
  · let g:=C.gates[j]
    have eqgate : gateAt C j=g := by simp [gateAt,g,List.getD_eq_getElem?_getD,actual]
    have hg:g∈C.gates := List.getElem_mem actual
    obtain ⟨a,b,hab⟩ : ∃a b,g.inputs=[a,b] := List.length_eq_two.mp (ao.2.2 g hg)
    have prior (i:ℕ) (hi:i∈g.inputs) : i<w := by
      rw [←eqw]
      exact ao.2.1 j actual i (eqgate ▸ hi)
    have ha:=prior a (by simp [hab])
    have hb:=prior b (by simp [hab])
    have atom (x:V n m→Bool) : physical C x w=g.op.eval [physical C x a,physical C x b] := by
      have step:=wires_getD_gate_full C (word x) j actual (fun i hi=>by
        have h:=prior i hi
        simpa only [word,List.length_ofFn,eqw] using h)
      change (C.wires (word x)).getD w false=_
      have ilen : (word x).length=n+m := by simp [word]
      have inp : (C.gates[j]).inputs=[a,b] := hab
      rw [ilen,eqw,inp,List.map_cons,List.map_cons,List.map_nil] at step
      exact step
    have pay (v:Bool) (s:g.op.eval [false,true]=v) : w∈ports (n+m) C v := by
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr actual,eqgate ▸ s⟩,eqw⟩
    rcases (show g.op=.and ∨ g.op=.or from ao.1 g hg) with hop|hop
    · exact ⟨.meet a b ha hb,⟨pay false (by simp [hop,GateOp.eval]),fun x=>by simpa [hop,GateOp.eval] using atom x⟩,fun hh=>(raw hh).elim⟩
    · exact ⟨.join a b ha hb,⟨pay true (by simp [hop,GateOp.eval]),fun x=>by simpa [hop,GateOp.eval] using atom x⟩,fun hh=>(raw hh).elim⟩
  · refine ⟨.zero,?_,fun hh=>(raw hh).elim⟩
    intro x
    apply wires_getD_ge
    simp only [word,List.length_ofFn]
    omega

theorem diagram {n m} (C:Circuit) (ao:IsAO2 (n+m) C) :
    ∃D:Tape (V n m), D.ands=ports (n+m) C false ∧ D.ors=ports (n+m) C true ∧
      (∀x w,D.eval x w=physical C x w) ∧ ∀q:V n m,∃w,D.raw w={q} := by
  classical
  choose v ok raw using classify (n:=n) (m:=m) C ao
  let D:Tape (V n m):=⟨v,ports (n+m) C true,ports (n+m) C false,
    fun w a b ha hb g=>by have h:=ok w;rw [g] at h;exact h.1,
    fun w a b ha hb g=>by have h:=ok w;rw [g] at h;exact h.1⟩
  refine ⟨D,rfl,rfl,?_,?_⟩
  · intro x w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      have h:=ok w
      rw [Tape.eval]
      cases view:D.view w with
      | zero => change v w=.zero at view;rw [view] at h;exact (h x).symm
      | input q => change v w=.input q at view;rw [view] at h;exact (h x).symm
      | meet a b ha hb =>
        change v w=.meet a b ha hb at view
        rw [view] at h
        change (D.eval x a && D.eval x b)=physical C x w
        rw [ih a ha,ih b hb]
        exact (h.2 x).symm
      | join a b ha hb =>
        change v w=.join a b ha hb at view
        rw [view] at h
        change (D.eval x a || D.eval x b)=physical C x w
        rw [ih a ha,ih b hb]
        exact (h.2 x).symm
  · intro q
    have get (i:Fin (n+m)) : D.raw i.val={decode i} := by
      rw [Tape.raw]
      have h:D.view i.val=.input (decode i):=raw i.val i.isLt
      rw [h]
    cases q with
    | inl p => exact ⟨_,by simpa [decode] using get (Fin.castAdd m p)⟩
    | inr l => exact ⟨_,by simpa [decode] using get (Fin.natAdd n l)⟩
end PEqualNP.Outside.L_meta_17681.Generation

namespace PEqualNP.Outside.L_meta_17681.Generation
set_option maxHeartbeats 900000 in
theorem konig {n m : ℕ} (F : Finset (Fin n × Fin m)) :
      ∃ (M : Finset (Fin n × Fin m)) (A : Finset (Fin n)) (B : Finset (Fin m)),
        M ⊆ F ∧ Set.InjOn Prod.fst (M : Set (Fin n × Fin m)) ∧
        Set.InjOn Prod.snd (M : Set (Fin n × Fin m)) ∧
        (∀ e ∈ F, e.1 ∈ A ∨ e.2 ∈ B) ∧ A.card+B.card ≤ M.card := by
  classical
  have saturate {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (r : α → β → Prop) (A : Finset α) (B : Finset β)
      (cov : ∀ a b, r a b → a ∈ A ∨ b ∈ B)
      (minimal : ∀ (X : Finset α) (Y : Finset β),
        (∀ a b, r a b → a ∈ X ∨ b ∈ Y) → A.card+B.card ≤ X.card+Y.card) :
      ∃ f : A → β, Function.Injective f ∧ ∀ a : A, r a (f a) ∧ f a ∉ B := by
    classical
    let adj (a : A) := Finset.univ.filter fun b => r a b ∧ b ∉ B
    have hall (s : Finset A) : s.card ≤ (s.biUnion adj).card := by
      let X : Finset α := s.map (Function.Embedding.subtype _)
      let Y := s.biUnion adj
      have Xsub : X ⊆ A := by
        intro a ha
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
        exact i.property
      have replacement : ∀ a b, r a b → a ∈ A \ X ∨ b ∈ B ∪ Y := by
        intro a b h
        by_cases hb : b ∈ B
        · exact Or.inr (Finset.mem_union_left _ hb)
        have ha := (cov a b h).resolve_right hb
        by_cases hx : a ∈ X
        · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
          exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hb⟩⟩))
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨ha,hx⟩)
      have bound := minimal _ _ replacement
      have card := Finset.card_sdiff_add_card_eq_card Xsub
      have union := Finset.card_union_le B Y
      have sizeX : X.card = s.card := Finset.card_map _
      change s.card ≤ Y.card
      omega
    obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
    exact ⟨f,inj,fun a => (Finset.mem_filter.mp (mem a)).2⟩

  have matchingCover (n m : ℕ) (E : Finset (Fin n × Fin m)) :
      ∃ (M : Finset (Fin n × Fin m)) (A : Finset (Fin n)) (B : Finset (Fin m)),
        M ⊆ E ∧ Set.InjOn Prod.fst (M : Set (Fin n × Fin m)) ∧
        Set.InjOn Prod.snd (M : Set (Fin n × Fin m)) ∧
        (∀ e ∈ E, e.1 ∈ A ∨ e.2 ∈ B) ∧ A.card+B.card ≤ M.card := by
    classical
    let cover (A : Finset (Fin n)) (B : Finset (Fin m)) :=
      ∀ a b, (a,b) ∈ E → a ∈ A ∨ b ∈ B
    have has : ∃ k, ∃ A B, cover A B ∧ A.card+B.card = k :=
      ⟨_,Finset.univ,∅,fun a _ _ => Or.inl (Finset.mem_univ a),rfl⟩
    obtain ⟨A,B,cov,least⟩ := Nat.find_spec has
    have minAB (X Y) (h : cover X Y) : A.card+B.card ≤ X.card+Y.card := by
      rw [least]
      exact Nat.find_min' has ⟨X,Y,h,rfl⟩
    obtain ⟨f,fi,hf⟩ := saturate (fun (a : Fin n) (b : Fin m) => (a,b) ∈ E) A B cov minAB
    obtain ⟨g,gi,hg⟩ := saturate (fun (b : Fin m) (a : Fin n) => (a,b) ∈ E) B A
      (fun b a h => (cov a b h).symm) (fun Y X h => by
        simpa only [Nat.add_comm] using minAB X Y (fun a b he => (h b a he).symm))
    let pair : A ⊕ B → Fin n × Fin m := Sum.elim (fun a => (a.val,f a)) (fun b => (g b,b.val))
    have first : Function.Injective (Prod.fst ∘ pair) := by
      intro i j eq
      cases i with
      | inl a =>
        cases j with
        | inl a' => exact congrArg Sum.inl (Subtype.ext eq)
        | inr b => exact False.elim ((hg b).2 ((show a.val = g b from eq) ▸ a.property))
      | inr b =>
        cases j with
        | inl a => exact False.elim ((hg b).2 ((show a.val = g b from eq.symm) ▸ a.property))
        | inr b' => exact congrArg Sum.inr (gi eq)
    have second : Function.Injective (Prod.snd ∘ pair) := by
      intro i j eq
      cases i with
      | inl a =>
        cases j with
        | inl a' => exact congrArg Sum.inl (fi eq)
        | inr b => exact False.elim ((hf a).2 ((show b.val = f a from eq.symm) ▸ b.property))
      | inr b =>
        cases j with
        | inl a => exact False.elim ((hf a).2 ((show b.val = f a from eq) ▸ b.property))
        | inr b' => exact congrArg Sum.inr (Subtype.ext eq)
    let M := Finset.univ.image pair
    refine ⟨M,A,B,?_,?_,?_,fun e he => cov _ _ he,?_⟩
    · intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      cases i with
      | inl a => exact (hf a).1
      | inr b => exact (hg b).1
    · intro e he e' he' eq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he'
      exact congrArg pair (first eq)
    · intro e he e' he' eq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he'
      exact congrArg pair (second eq)
    · simp [M,Finset.card_image_of_injective _ (Function.Injective.of_comp first)]

  exact matchingCover n m F
end PEqualNP.Outside.L_meta_17681.Generation

namespace PEqualNP.Outside.L_meta_17681.Generation
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
def pairTest {α:Type} [DecidableEq α] (a b x:α) := decide (x=a ∨ x=b)
def guard {n m} (E:Finset (Edge n m)) (C:Circuit) := ∀w∈ports (n+m) C false,
  (∀a b:V n m,¬rel E a b → physical C (pairTest a b) w=false) ∨
  ∀e∈E,∀f∈E,physical C (flag e) w=true → physical C (flag f) w=true → e=f

theorem graphPrice {n m} (E M:Finset (Edge n m)) (C:Circuit) (sq:squareFree E)
    (ao:IsAO2 (n+m) C) (rep:circuitFun (n+m) C=board E) (h:guard E C) (sub:M⊆E)
    (li:Set.InjOn Prod.fst (M:Set (Edge n m))) (ri:Set.InjOn Prod.snd (M:Set (Edge n m)))
    (nonempty:E.Nonempty) : E.card+M.card≤C.size+1 := by
  classical
  obtain ⟨D,A,O,ev,pins⟩:=diagram C ao
  have read (x:V n m→Bool) : D.eval x C.output=true ↔ ∃e∈E,x (leftEnd e)=true ∧ x (rightEnd e)=true := by
    rw [ev]
    have val:=congrFun rep (fun i=>x (decode i))
    change physical C x C.output=_ at val
    rw [val]
    simp [board,decode,leftEnd,rightEnd]
  have yes:∀e∈E,D.eval (flag e) C.output=true :=
    fun e he=>(read _).mpr ⟨e,he,by simp [flag],by simp [flag]⟩
  have empty:D.raw C.output=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    let x:=fun i:V n m=>decide (i=q)
    have fired:=D.fires x C.output q hq (by simp [x])
    obtain ⟨e,_,hl,hr⟩:=(read x).mp fired
    have ll:leftEnd e=q := by simpa [x] using hl
    have rr:rightEnd e=q := by simpa [x] using hr
    have contra:=ll.trans rr.symm
    contradiction
  have ok:relaxed E D := by
    intro w a b aa bb v
    have aw:=D.andMem _ _ _ _ _ v
    rw [A] at aw
    rcases h w aw with cold|unique
    · left
      intro i hi j hj
      by_contra no
      let x:V n m→Bool:=pairTest i j
      have fa:=D.fires x a i hi (by simp [x,pairTest])
      have fb:=D.fires x b j hj (by simp [x,pairTest])
      have fw:D.eval x w=true := by rw [Tape.eval,v,Bool.and_eq_true];exact ⟨fa,fb⟩
      rw [ev] at fw
      exact Bool.noConfusion (fw.symm.trans (cold i j no))
    · right;left
      intro e he f hf et ft
      rw [ev] at et ft
      exact unique e he f hf et ft
  have p:=sharp E M D sq ok sub li ri C.output empty yes nonempty pins
  rw [A,O,portSum] at p
  exact p

theorem delete {n m} (E:Finset (Edge n m)) (C:Circuit) (sq:squareFree E) (ao:IsAO2 (n+m) C)
    (rep:circuitFun (n+m) C=board E) (leaf:∃u,(E.filter (inc u)).card=1)
    (rem:∀u,(E.filter (fun e=>¬inc u e)).Nonempty) (h:guard E C) : paid E C := by
  classical
  obtain ⟨M,A,B,sub,li,ri,cover,low⟩:=konig E
  obtain ⟨u,hu⟩:=leaf
  have ne:E.Nonempty := by
    obtain ⟨e,he⟩:=(rem u)
    exact ⟨e,(Finset.mem_filter.mp he).1⟩
  have p:=graphPrice E M C sq ao rep h sub li ri ne
  exact cover_peel E C A B cover (by omega) ⟨u,hu⟩ rem

theorem obstruction {n m} (E:Finset (Edge n m)) (C:Circuit) (sq:squareFree E)
    (leaf:∃u,(E.filter (inc u)).card=1) (rem:∀u,(E.filter (fun e=>¬inc u e)).Nonempty)
    (unpaid:¬paid E C) (D:Circuit) (ao:IsAO2 (n+m) D)
    (rep:circuitFun (n+m) D=board E) (cheap:D.size≤C.size) :
    ∃w∈ports (n+m) D false, ∃i j:V n m, ¬rel E i j ∧ physical D (pairTest i j) w=true ∧
      ∃e∈E, ∃f∈E,e≠f ∧ physical D (flag e) w=true ∧ physical D (flag f) w=true := by
  classical
  have bad : ¬guard E D := by
    intro h
    obtain ⟨w,nonempty,Q,mono,sound,bound⟩ := delete E D sq ao rep leaf rem h
    exact unpaid ⟨w,nonempty,Q,mono,sound,bound.trans cheap⟩
  unfold guard at bad
  push_neg at bad
  obtain ⟨w,hw,⟨i,j,ind,hit⟩,e,he,f,hf,et,ft,ne⟩:=bad
  exact ⟨w,hw,i,j,ind,by simpa using hit,e,he,f,hf,ne,et,ft⟩

end PEqualNP.Outside.L_meta_17681.Generation

namespace PEqualNP.Outside.L_meta_17681.Generation
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
theorem guardedOfAllClean {n m} (E:Finset (Edge n m)) (C:Circuit) (ao:IsAO2 (n+m) C)
    (clean:∀j<C.gates.length,(gateAt C j).op=GateOp.and → ∀z:Fin (n+m)→Bool,
      PEqualNP.EdgeOwnership.gateVal (n+m) C j z=true →
      ∃e∈E,z (Fin.castAdd m e.1)=true ∧ z (Fin.natAdd n e.2)=true) : guard E C := by
  classical
  intro w hw
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hw
  obtain ⟨jmem,op⟩:=Finset.mem_filter.mp hj
  have lt:j<C.gates.length:=Finset.mem_range.mp jmem
  have eqg : gateAt C j=C.gates[j] := by simp [gateAt,List.getD_eq_getElem?_getD,lt]
  have hop : (gateAt C j).op=GateOp.and := by
    have choice:=ao.1 C.gates[j] (List.getElem_mem lt)
    rcases (show C.gates[j].op=GateOp.and ∨ C.gates[j].op=GateOp.or from choice) with isAnd | isOr
    · exact eqg ▸ isAnd
    · simp [eqg,isOr,GateOp.eval] at op
  left
  intro a b no
  apply Bool.eq_false_iff.mpr
  intro hit
  let x:Fin (n+m)→Bool:=fun i=>pairTest a b (decode i)
  have val:PEqualNP.EdgeOwnership.gateVal (n+m) C j x=true:=hit
  obtain ⟨e,he,hl,hr⟩:=clean j lt hop x val
  have l:leftEnd e=a ∨ leftEnd e=b:=by simpa [x,decode,pairTest,leftEnd] using hl
  have r:rightEnd e=a ∨ rightEnd e=b:=by simpa [x,decode,pairTest,rightEnd] using hr
  have edge : rel E (leftEnd e) (rightEnd e) := he
  rcases l with l|l <;> rcases r with r|r <;> rw [l,r] at edge
  · exact noLoop E a edge
  · exact no edge
  · exact no ((flipRel b a).mp edge)
  · exact noLoop E b edge

theorem cleanReductionPremise : ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit),
        let x5 : Fin (x1 + x2) → Fin x1 × Fin x2 → Prop := fun v e => Fin.castAdd x2 e.1 = v ∨ Fin.natAdd x1 e.2 = v;
        have x6 : Finset (Fin x1 × Fin x2) → (Fin (x1 + x2) → Bool) → Bool := fun E z => Decidable.decide (∃ e ∈ E, z (Fin.castAdd x2 e.1) = Bool.true ∧ z (Fin.natAdd x1 e.2) = Bool.true);
        (∀ (x7 x8 : Fin x1) (x9 x10 : Fin x2), x7 ≠ x8 → x9 ≠ x10 → ¬((x7, x9) ∈ x3 ∧ (x7, x10) ∈ x3 ∧ (x8, x9) ∈ x3 ∧ (x8, x10) ∈ x3)) →
        PEqualNP.TopForm.IsAO2 (x1 + x2) x4 →
        PEqualNP.MetaComplexity.circuitFun (x1 + x2) x4 = x6 x3 →
        (∀ j < x4.gates.length, (PEqualNP.MetaComplexity.NestedCover.gateAt x4 j).op = PEqualNP.CircuitLowerBounds.GateOp.and →
          ∀ (z : Fin (x1 + x2) → Bool), PEqualNP.EdgeOwnership.gateVal (x1 + x2) x4 j z = Bool.true →
            ∃ e ∈ x3, z (Fin.castAdd x2 e.1) = Bool.true ∧ z (Fin.natAdd x1 e.2) = Bool.true) →
        (∃ v : Fin (x1 + x2), (Finset.filter (x5 v) x3).card = (1 : ℕ)) →
        (∀ (u v : Fin (x1 + x2)), u ≠ v → (Finset.filter (x5 u) x3).card = (1 : ℕ) → (∃ e ∈ x3, x5 u e ∧ x5 v e) → (3 : ℕ) ≤ (Finset.filter (x5 v) x3).card) →
        (∀ v : Fin (x1 + x2), {e ∈ x3 | ¬x5 v e}.Nonempty) →
        ∃ v : Fin (x1 + x2), (Finset.filter (x5 v) x3).Nonempty ∧
          ∃ (D : PEqualNP.CircuitLowerBounds.Circuit),
            PEqualNP.MetaComplexity.Monotone2 D ∧
            PEqualNP.MetaComplexity.circuitFun (x1 + x2) D = x6 ({e ∈ x3 | ¬x5 v e}) ∧
            D.size + (Finset.filter (x5 v) x3).card + (1 : ℕ) ≤ x4.size := by
  intro n m E C incV fn sq ao rep clean leaf _ rem
  exact delete E C sq ao rep leaf rem (guardedOfAllClean E C ao clean)
end PEqualNP.Outside.L_meta_17681.Generation

namespace PEqualNP.Outside.L_meta_17681.Generation
theorem posted : ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit),   let x5 : Fin (x1 + x2) → Fin x1 × Fin x2 → Prop := fun (x5 : Fin (x1 + x2)) (x6 : Fin x1 × Fin x2) => Fin.castAdd x2 x6.1 = x5 ∨ Fin.natAdd x1 x6.2 = x5;   have x6 : Finset (Fin x1 × Fin x2) → (Fin (x1 + x2) → Bool) → Bool := fun (x6 : Finset (Fin x1 × Fin x2)) (x7 : Fin (x1 + x2) → Bool) => Decidable.decide (∃ x8 ∈ x6, x7 (Fin.castAdd x2 x8.1) = Bool.true ∧ x7 (Fin.natAdd x1 x8.2) = Bool.true);   (∀ (x7 x8 : Fin x1) (x9 x10 : Fin x2), x7 ≠ x8 → x9 ≠ x10 → ¬((x7, x9) ∈ x3 ∧ (x7, x10) ∈ x3 ∧ (x8, x9) ∈ x3 ∧ (x8, x10) ∈ x3)) → PEqualNP.TopForm.IsAO2 (x1 + x2) x4 → PEqualNP.MetaComplexity.circuitFun (x1 + x2) x4 = x6 x3 → (∃ (x10 : Fin (x1 + x2)), (Finset.filter (x5 x10) x3).card = (1 : ℕ)) → (∀ (x11 x12 : Fin (x1 + x2)), x11 ≠ x12 → (Finset.filter (x5 x11) x3).card = (1 : ℕ) → (∃ x15 ∈ x3, x5 x11 x15 ∧ x5 x12 x15) → (3 : ℕ) ≤ (Finset.filter (x5 x12) x3).card) → (∀ (x12 : Fin (x1 + x2)), {x13 ∈ x3 | ¬x5 x12 x13}.Nonempty) → ¬x1 % (2 : ℕ) = (0 : ℕ) → guard x3 x4 → ∃ (x14 : Fin (x1 + x2)), (Finset.filter (x5 x14) x3).Nonempty ∧ ∃ (x15 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x15 ∧ PEqualNP.MetaComplexity.circuitFun (x1 + x2) x15 = x6 ({x16 ∈ x3 | ¬x5 x14 x16}) ∧ x15.size + (Finset.filter (x5 x14) x3).card + (1 : ℕ) ≤ x4.size := by
  intro n m E C touch fn sq ao rep leaf _ rem _ guard
  exact delete E C sq ao rep leaf rem guard
end PEqualNP.Outside.L_meta_17681.Generation
