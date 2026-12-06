import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_7953_aux

open PEqualNP.CircuitLowerBounds

abbrev Fn (n : ℕ) := (Fin n → Bool) → Bool

def Av {n : ℕ} (M : List (Fn n)) (f : Fn n) : Prop :=
  (f = fun _ => false) ∨ (∃ i : Fin n, f = fun y => y i) ∨ f ∈ M

def Step {n : ℕ} (M : List (Fn n)) (f : Fn n) : Prop :=
  (∃ g, Av M g ∧ f = fun y => !g y) ∨
  ∃ g h, Av M g ∧ Av M h ∧ ((f = fun y => g y && h y) ∨ f = fun y => g y || h y)

theorem idx {n : ℕ} (L : List (Fn n)) (k : ℕ) (hk : k ≤ L.length)
    (g : Fn n) (hg : Av (L.take k) g) :
    ∃ i : ℕ, ∀ x : Fin n → Bool,
      ((List.ofFn x ++ (L.take k).map (fun f => f x)).getD i false) = g x := by
  rcases hg with rfl | ⟨i, rfl⟩ | hm
  · refine ⟨n + k, fun x => ?_⟩
    rw [List.getD_eq_default]
    simp [List.length_take, hk]
  · refine ⟨i, fun x => ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hm
    refine ⟨n + t, fun x => ?_⟩
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_eq_getElem ht, Option.map_some, Option.getD_some]

theorem key {n : ℕ} (L : List (Fn n)) (hL : ∀ k : Fin L.length, Step (L.take k) (L.get k)) :
    ∀ k, k ≤ L.length → ∃ Gs : List Gate, Gs.length = k ∧
      (∀ g ∈ Gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
        g.inputs.length ≤ 2) ∧
      ∀ x : Fin n → Bool, (Circuit.mk Gs 0).wires (List.ofFn x) =
        List.ofFn x ++ (L.take k).map (fun f => f x) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨[], rfl, by simp, by intro x; simp [Circuit.wires]⟩
  | succ k ih =>
    intro hk
    obtain ⟨Gs, hlen, hfan, hw⟩ := ih (by omega)
    have hk' : k < L.length := by omega
    have hex : ∃ G : Gate,
        (G.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ G.inputs.length ≤ 2) ∧
        ∀ x : Fin n → Bool, G.op.eval (G.inputs.map fun i =>
          (List.ofFn x ++ (L.take k).map (fun f => f x)).getD i false) = L[k] x := by
      rcases hL ⟨k, hk'⟩ with ⟨g, hg, hf⟩ | ⟨g, h, hg, hh, hf | hf⟩
      · obtain ⟨a, ha⟩ := idx L k (by omega) g hg
        have hf' : L[k] = fun y => !g y := hf
        refine ⟨⟨GateOp.not, [a]⟩, ⟨by simp, by simp⟩, fun x => ?_⟩
        simp only [List.map_cons, List.map_nil, GateOp.eval, List.headD_cons, ha x, hf']
      · obtain ⟨a, ha⟩ := idx L k (by omega) g hg
        obtain ⟨b, hb⟩ := idx L k (by omega) h hh
        have hf' : L[k] = fun y => g y && h y := hf
        refine ⟨⟨GateOp.and, [a, b]⟩, ⟨by simp, by simp⟩, fun x => ?_⟩
        simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, ha x, hb x, hf', Bool.and_true]
      · obtain ⟨a, ha⟩ := idx L k (by omega) g hg
        obtain ⟨b, hb⟩ := idx L k (by omega) h hh
        have hf' : L[k] = fun y => g y || h y := hf
        refine ⟨⟨GateOp.or, [a, b]⟩, ⟨by simp, by simp⟩, fun x => ?_⟩
        simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, ha x, hb x, hf', Bool.or_false]
    obtain ⟨G, hG, hGv⟩ := hex
    refine ⟨Gs ++ [G], by simp [hlen], ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with h | h
      · exact hfan g h
      · rw [List.mem_singleton.1 h]; exact hG
    · intro x
      have e : (Circuit.mk (Gs ++ [G]) 0).wires (List.ofFn x) =
          (Circuit.mk Gs 0).wires (List.ofFn x) ++
            [G.op.eval (G.inputs.map fun i => ((Circuit.mk Gs 0).wires (List.ofFn x)).getD i false)] := by
        simp [Circuit.wires, List.foldl_append]
      rw [e, hw x, hGv x]
      have ht : L.take (k + 1) = L.take k ++ [L[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk']; rfl
      rw [ht, List.map_append]
      simp

end PEqualNP.Outside.L_meta_7953_aux

open PEqualNP.Outside.L_meta_7953_aux PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_7953 : (∀ (x1 : ℕ) (x2 : List ((Fin x1 → Bool) → Bool)),   have x3 : List ((Fin x1 → Bool) → Bool) → ((Fin x1 → Bool) → Bool) → Prop := fun (x3 : List ((Fin x1 → Bool) → Bool)) (x4 : (Fin x1 → Bool) → Bool) => (x4 = fun (x5 : Fin x1 → Bool) => Bool.false) ∨ (∃ (x5 : Fin x1), x4 = fun (x6 : Fin x1 → Bool) => x6 x5) ∨ x4 ∈ x3;   (∀ (x4 : Fin x2.length),       have x5 : ((Fin x1 → Bool) → Bool) → Prop := x3 (List.take (↑x4) x2);       have x6 : (Fin x1 → Bool) → Bool := x2.get x4;       (∃ (x7 : (Fin x1 → Bool) → Bool), x5 x7 ∧ x6 = fun (x8 : Fin x1 → Bool) => !x7 x8) ∨ ∃ (x7 : (Fin x1 → Bool) → Bool) (x8 : (Fin x1 → Bool) → Bool), x5 x7 ∧ x5 x8 ∧ ((x6 = fun (x9 : Fin x1 → Bool) => x7 x9 && x8 x9) ∨ x6 = fun (x9 : Fin x1 → Bool) => x7 x9 || x8 x9)) →     ∀ (x5 : (Fin x1 → Bool) → Bool), x3 x2 x5 → PEqualNP.MetaComplexity.HasCircuitSize x1 x5 x2.length) := by
  intro n L
  dsimp only
  intro hL f hf
  have hL' : ∀ k : Fin L.length, Step (L.take k) (L.get k) := hL
  have hf' : Av L f := hf
  rcases hf' with rfl | ⟨i, rfl⟩ | hm
  · refine ⟨⟨[], n⟩, fun g hg => by simp at hg, by simp [Circuit.size], fun x => ?_⟩
    simp [Circuit.eval, Circuit.wires]
  · refine ⟨⟨[], i⟩, fun g hg => by simp at hg, by simp [Circuit.size], fun x => ?_⟩
    simp [Circuit.eval, Circuit.wires, List.getD_eq_getElem?_getD]
  · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hm
    obtain ⟨Gs, hlen, hfan, hw⟩ := key L hL' (t + 1) (by omega)
    refine ⟨⟨Gs, n + t⟩, hfan, by simp [Circuit.size, hlen]; omega, fun x => ?_⟩
    have hw' : (({ gates := Gs, output := n + t } : Circuit).wires (List.ofFn x)) =
        List.ofFn x ++ (L.take (t + 1)).map (fun f => f x) := hw x
    have ht2 : L.take (t + 1) = L.take t ++ [L[t]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht]; rfl
    simp only [Circuit.eval, hw', ht2, List.map_append, List.getD_eq_getElem?_getD]
    rw [← List.append_assoc, List.getElem?_append_right
      (by simp [List.length_take, Nat.min_eq_left ht.le])]
    simp [List.length_take, Nat.min_eq_left ht.le]
