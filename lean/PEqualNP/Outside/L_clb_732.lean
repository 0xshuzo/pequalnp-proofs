import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_732_aux

open PEqualNP.CircuitLowerBounds

theorem count_reads_mono (is : List ℕ) (x y : List Bool)
    (h : ∀ i : ℕ, x.getD i false = true → y.getD i false = true) :
    (is.map (fun i => x.getD i false)).count true ≤
      (is.map (fun i => y.getD i false)).count true := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have hi := h i
    cases hx : x.getD i false <;> cases hy : y.getD i false <;>
      simp_all [List.count_cons] <;> omega

theorem maj_reads_mono (is : List ℕ) (x y : List Bool)
    (h : ∀ i : ℕ, x.getD i false = true → y.getD i false = true) :
    GateOp.maj.eval (is.map (fun i => x.getD i false)) = true →
      GateOp.maj.eval (is.map (fun i => y.getD i false)) = true := by
  have hc := count_reads_mono is x y h
  simp only [GateOp.eval, decide_eq_true_eq, List.length_map]
  omega

theorem append_mono (x y : List Bool) (a b : Bool)
    (hlen : x.length = y.length)
    (h : ∀ i : ℕ, x.getD i false = true → y.getD i false = true)
    (hab : a = true → b = true) :
    ∀ i : ℕ, (x ++ [a]).getD i false = true →
      (y ++ [b]).getD i false = true := by
  intro i hi
  by_cases hlt : i < x.length
  · rw [List.getD_append x [a] false i hlt] at hi
    rw [List.getD_append y [b] false i (by omega)]
    exact h i hi
  · rw [List.getD_append_right x [a] false i (by omega)] at hi
    rw [List.getD_append_right y [b] false i (by omega), ← hlen]
    cases hk : i - x.length <;> simp_all

theorem fold_mono (gs : List Gate)
    (hg : ∀ g ∈ gs, g.op = GateOp.maj) (x y : List Bool)
    (hlen : x.length = y.length)
    (h : ∀ i : ℕ, x.getD i false = true → y.getD i false = true) :
    ∀ i : ℕ,
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) x).getD i false = true →
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) y).getD i false = true := by
  induction gs generalizing x y with
  | nil => simpa using h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    apply ih (fun q hq => hg q (List.mem_cons_of_mem g hq))
    · simp [hlen]
    · apply append_mono x y _ _ hlen h
      rw [hg g (by simp)]
      exact maj_reads_mono g.inputs x y h

end PEqualNP.Outside.L_clb_732_aux

theorem PEqualNP.Outside.L_clb_732 :
    ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (x y : List Bool),
      (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.maj) →
      x.length = y.length →
      (∀ i : ℕ, x.getD i false = true → y.getD i false = true) →
      C.eval x = true → C.eval y = true := by
  intro C x y hg hlen hxy
  exact PEqualNP.Outside.L_clb_732_aux.fold_mono C.gates hg x y hlen hxy C.output
