import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_6478

open PEqualNP.CircuitLowerBounds

def relab (n m : ℕ) (σ : Fin n → Fin m) (r : ℕ) : ℕ :=
  if h : r < n then (σ ⟨r, h⟩ : ℕ) else r - n + m

def relabGate (n m : ℕ) (σ : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (relab n m σ)⟩

def relabCirc (n m : ℕ) (σ : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relabGate n m σ), relab n m σ C.output⟩

theorem getD_append_single_lt (w : List Bool) (b : Bool) (r : ℕ) (h : r < w.length) :
    (w ++ [b]).getD r false = w.getD r false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_single_eq (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ge (w : List Bool) (r : ℕ) (h : w.length ≤ r) :
    w.getD r false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem fold_inv (n m : ℕ) (σ : Fin n → Fin m) (gs : List Gate) :
    ∀ (k : ℕ) (w w' : List Bool), w.length = n + k → w'.length = m + k →
      (∀ r, w.getD r false = w'.getD (relab n m σ r) false) →
      ∀ r, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).getD
          r false =
        ((gs.map (relabGate n m σ)).foldl
          (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w').getD
          (relab n m σ r) false := by
  induction gs with
  | nil => intro k w w' _ _ h r; simpa using h r
  | cons g gs ih =>
    intro k w w' hw hw' h
    simp only [List.foldl_cons, List.map_cons]
    apply ih (k + 1)
    · simp [hw]; omega
    · simp [hw']; omega
    · intro r
      have hv : g.op.eval (g.inputs.map fun i => w.getD i false) =
          (relabGate n m σ g).op.eval
            ((relabGate n m σ g).inputs.map fun i => w'.getD i false) := by
        simp only [relabGate, List.map_map]
        congr 1
        apply List.map_congr_left
        intro i _
        exact h i
      rcases lt_trichotomy r (n + k) with hr | hr | hr
      · have h1 : relab n m σ r < w'.length := by
          unfold relab; split_ifs with hh
          · have := (σ ⟨r, hh⟩).2; omega
          · omega
        rw [getD_append_single_lt _ _ _ (by omega), getD_append_single_lt _ _ _ h1]
        exact h r
      · have h1 : relab n m σ r = w'.length := by
          unfold relab; split_ifs with hh
          · omega
          · omega
        rw [h1, hr, ← hw, getD_append_single_eq, getD_append_single_eq, hv]
      · have h1 : w'.length + 1 ≤ relab n m σ r := by
          unfold relab; split_ifs with hh
          · omega
          · omega
        rw [getD_ge _ _ (by simp; omega), getD_ge _ _ (by simp; omega)]

theorem relab_eval (n m : ℕ) (σ : Fin n → Fin m) (C : Circuit) (y : Fin m → Bool) :
    (relabCirc n m σ C).eval (List.ofFn y) = C.eval (List.ofFn (y ∘ σ)) := by
  unfold Circuit.eval Circuit.wires relabCirc
  symm
  apply fold_inv n m σ C.gates 0 _ _ (by simp) (by simp)
  intro r
  unfold relab
  split_ifs with hh
  · simp [List.getD_eq_getElem?_getD, hh, (σ ⟨r, hh⟩).2]
  · rw [getD_ge _ _ (by simp only [List.length_ofFn]; omega),
      getD_ge _ _ (by simp only [List.length_ofFn]; omega)]

theorem relab_fanin (n m : ℕ) (σ : Fin n → Fin m) (C : Circuit) (hC : PEqualNP.MetaComplexity.FanInTwo C) :
    PEqualNP.MetaComplexity.FanInTwo (relabCirc n m σ C) := by
  intro g hg
  simp only [relabCirc, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  obtain ⟨h1, h2⟩ := hC g0 hg0
  exact ⟨h1, by simpa [relabGate] using h2⟩

theorem relab_size (n m : ℕ) (σ : Fin n → Fin m) (C : Circuit) :
    (relabCirc n m σ C).size = C.size := by
  simp [relabCirc, Circuit.size]

end PEqualNP.Outside.L_meta_6478

theorem PEqualNP.Outside.L_meta_6478 :
∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)), (∀ x5 ∉ x4, (x2.neighborSet x5).ncard = (3 : ℕ)) → (∀ (x6 : Fin x1) (x7 : x2.Walk x6 x6), x7.IsCycle → (7 : ℕ) ≤ x7.length) → (∀ (x7 x8 : Fin x1), x2.Adj x7 x8 → x7 ∉ x4) → (∃ (x8 : Fin x1) (x9 : Fin x1), x2.Adj x8 x9) → ∃ (x9 : ℕ) (x10 : SimpleGraph (Fin x9)) (x11 : DecidableRel x10.Adj) (x12 : Fin x9 ↪ Fin x1), (∀ (x13 : Fin x9), (x10.neighborSet x13).ncard = (3 : ℕ)) ∧ (∀ (x13 : Fin x9) (x14 : x10.Walk x13 x13), x14.IsCycle → (7 : ℕ) ≤ x14.length) ∧ (∃ (x13 : Fin x9) (x14 : Fin x9), x10.Adj x13 x14) ∧ (∀ (x13 : Fin x1 → Bool), PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ x13 = PEqualNP.MetaComplexity.NestedCover.graphFun x10 ∅ (x13 ∘ ⇑x12)) ∧ ∀ (x13 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 (PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅) x13 → PEqualNP.MetaComplexity.HasCircuitSize x9 (PEqualNP.MetaComplexity.NestedCover.graphFun x10 ∅) x13 := by
  intro n G _ S hdeg hgirth hiso hedge
  classical
  let T : Finset (Fin n) := Sᶜ
  let f : Fin T.card ≃ T := T.equivFin.symm
  let e : Fin T.card ↪ Fin n := ⟨fun i => (f i).1, fun a b h => f.injective (Subtype.ext h)⟩
  have hrange : ∀ v : Fin n, v ∉ S → ∃ i, e i = v := by
    intro v hv
    refine ⟨f.symm ⟨v, by simpa [T] using hv⟩, ?_⟩
    show ((f (f.symm _)) : Fin n) = v
    simp
  have hadjL : ∀ u v, G.Adj u v → ∃ i, e i = u := fun u v h => hrange u (hiso u v h)
  have hadjR : ∀ u v, G.Adj u v → ∃ i, e i = v := fun u v h => hrange v (hiso v u h.symm)
  let H : SimpleGraph (Fin T.card) := G.comap e
  have hgf : ∀ x : Fin n → Bool, PEqualNP.MetaComplexity.NestedCover.graphFun G ∅ x =
      PEqualNP.MetaComplexity.NestedCover.graphFun H ∅ (x ∘ e) := by
    intro x
    simp only [PEqualNP.MetaComplexity.NestedCover.graphFun, Finset.notMem_empty, false_and,
      exists_false, decide_false, Bool.false_or, Function.comp_apply]
    congr 1
    apply propext
    constructor
    · rintro ⟨u, v, huv, hu, hv⟩
      obtain ⟨i, rfl⟩ := hadjL u v huv
      obtain ⟨j, rfl⟩ := hadjR _ v huv
      exact ⟨i, j, huv, hu, hv⟩
    · rintro ⟨i, j, hij, hi, hj⟩
      exact ⟨e i, e j, hij, hi, hj⟩
  refine ⟨T.card, H, inferInstance, e, ?_, ?_, ?_, hgf, ?_⟩
  · intro i
    have : H.neighborSet i = e ⁻¹' G.neighborSet (e i) := by
      ext j; simp [H]
    rw [this, Set.ncard_preimage_of_injective_subset_range e.injective]
    · have hm := (f i).2
      simp only [T, Finset.mem_compl] at hm
      exact hdeg _ hm
    · rintro v hv
      obtain ⟨j, hj⟩ := hadjR _ _ hv
      exact ⟨j, hj⟩
  · intro i p hp
    have := hgirth _ (p.map (SimpleGraph.Embedding.comap e G).toHom)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective
        (SimpleGraph.Embedding.comap e G).injective).2 hp)
    rwa [SimpleGraph.Walk.length_map] at this
  · obtain ⟨u, v, huv⟩ := hedge
    obtain ⟨i, rfl⟩ := hadjL u v huv
    obtain ⟨j, rfl⟩ := hadjR _ v huv
    exact ⟨i, j, huv⟩
  · intro s ⟨C, hC, hs, hev⟩
    have hne : Nonempty (Fin T.card) := by
      obtain ⟨u, v, huv⟩ := hedge
      obtain ⟨i, _⟩ := hadjL u v huv
      exact ⟨i⟩
    let σ : Fin n → Fin T.card := Function.invFun e
    have hσ : ∀ i, σ (e i) = i := Function.leftInverse_invFun e.injective
    refine ⟨PEqualNP.Outside.L_meta_6478.relabCirc n T.card σ C,
      PEqualNP.Outside.L_meta_6478.relab_fanin n T.card σ C hC,
      by rw [PEqualNP.Outside.L_meta_6478.relab_size]; exact hs, ?_⟩
    intro y
    rw [PEqualNP.Outside.L_meta_6478.relab_eval, hev, hgf]
    congr 1
    funext i
    simp [hσ]
