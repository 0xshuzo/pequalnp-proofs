import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_59403

def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)

def addWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def agree (v w : List Bool) : Prop :=
  v.length = w.length ∧ ∀ i, i ≠ 7 → v.getD i false = w.getD i false

lemma agreeAppend {v w : List Bool} (h : agree v w) (b : Bool) : agree (v ++ [b]) (w ++ [b]) := by
  rcases h with ⟨hlen, eq⟩
  refine ⟨by simp [hlen], fun i hi => ?_⟩
  by_cases h : i < v.length
  · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (hlen ▸ h)]
    exact eq i hi
  · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_gt h),
        List.getD_append_right _ _ _ _ (hlen ▸ Nat.le_of_not_gt h), hlen]

lemma agreeFold (gs : List Gate) (free : ∀ g ∈ gs, 7 ∉ g.inputs)
    {v w : List Bool} (h : agree v w) : agree (gs.foldl addWire v) (gs.foldl addWire w) := by
  induction gs generalizing v w with
  | nil => exact h
  | cons g gs ih =>
    have he : g.inputs.map (fun i => v.getD i false) = g.inputs.map (fun i => w.getD i false) := by
      apply List.map_congr_left.mpr
      intro i hi
      exact h.2 i (fun e => free g (by simp) (e ▸ hi))
    change agree (gs.foldl addWire (addWire v g)) (gs.foldl addWire (addWire w g))
    apply ih (fun a ha => free a (List.mem_cons_of_mem _ ha))
    unfold addWire
    rw [he]
    exact agreeAppend h _

def firstGate (i : Fin 7) (disj rev : Bool) : Gate :=
  ⟨if disj then .or else .and, if rev then [i.val,7] else [7,i.val]⟩

def probe (i : Fin 7) (disj z : Bool) (v : Fin 8) : Bool :=
  if v.val = 7 then z else decide (v.val = if disj then i.val else (i.val+1)%7)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma probes : ∀ (i : Fin 7) (b r : Bool),
    (firstGate i b r).op.eval ((firstGate i b r).inputs.map fun k => (List.ofFn (probe i b false)).getD k false) =
    (firstGate i b r).op.eval ((firstGate i b r).inputs.map fun k => (List.ofFn (probe i b true)).getD k false) ∧
    target (probe i b false) = false ∧ target (probe i b true) = true := by decide +kernel

lemma probeAgree (i : Fin 7) (b : Bool) :
    agree (List.ofFn (probe i b false)) (List.ofFn (probe i b true)) := by
  refine ⟨by simp, fun j hj => ?_⟩
  by_cases h : j < 8
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, h, probe, hj]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none, h, Nat.le_of_not_gt h]

theorem universalFirstNeedsAnotherUse (i : Fin 7) (disj rev : Bool) (gs : List Gate) (o : ℕ)
    (hout : o ≠ 7)
    (hc : ∀ x : Fin 8 → Bool, (Circuit.mk (firstGate i disj rev :: gs) o).eval (List.ofFn x) = target x) :
    ∃ g ∈ gs, 7 ∈ g.inputs := by
  by_contra! hn
  obtain ⟨hfirst, hfalse, htrue⟩ := probes i disj rev
  let get (z : Bool) := List.ofFn (probe i disj z)
  have h : agree (addWire (get false) (firstGate i disj rev)) (addWire (get true) (firstGate i disj rev)) := by
    unfold addWire get
    rw [hfirst]
    exact agreeAppend (probeAgree i disj) _
  have same := (agreeFold gs hn h).2 o hout
  change ((Circuit.mk (firstGate i disj rev :: gs) o).eval (List.ofFn (probe i disj false))) =
    ((Circuit.mk (firstGate i disj rev :: gs) o).eval (List.ofFn (probe i disj true))) at same
  rw [hc, hc, hfalse, htrue] at same
  contradiction

end PEqualNP.Outside.L_meta_59403
