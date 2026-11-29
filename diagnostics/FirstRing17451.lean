import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_17451

def addWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def agree (vtx : ℕ) (v w : List Bool) : Prop :=
  v.length = w.length ∧ ∀ i, i ≠ vtx → v.getD i false = w.getD i false

lemma agreeAppend {vtx : ℕ} {v w : List Bool} (h : agree vtx v w) (b : Bool) : agree vtx (v ++ [b]) (w ++ [b]) := by
  rcases h with ⟨hlen, eq⟩
  refine ⟨by simp [hlen], fun i hi => ?_⟩
  by_cases h : i < v.length
  · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (hlen ▸ h)]
    exact eq i hi
  · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_gt h),
        List.getD_append_right _ _ _ _ (hlen ▸ Nat.le_of_not_gt h), hlen]

lemma agreeFold {vtx : ℕ} (gs : List Gate) (free : ∀ g ∈ gs, vtx ∉ g.inputs)
    {v w : List Bool} (h : agree vtx v w) : agree vtx (gs.foldl addWire v) (gs.foldl addWire w) := by
  induction gs generalizing v w with
  | nil => exact h
  | cons g gs ih =>
    have he : g.inputs.map (fun i => v.getD i false) = g.inputs.map (fun i => w.getD i false) := by
      apply List.map_congr_left
      intro i hi
      exact h.2 i (fun e => free g (by simp) (e ▸ hi))
    change agree vtx (gs.foldl addWire (addWire v g)) (gs.foldl addWire (addWire w g))
    apply ih (fun a ha => free a (List.mem_cons_of_mem _ ha))
    unfold addWire
    rw [he]
    exact agreeAppend h _


def ring (x : Fin 10 → Bool) : Bool :=
  (x 0 && x 1) || (x 1 && x 2) || (x 2 && x 3) || (x 3 && x 4) || (x 4 && x 5) || (x 5 && x 6) || (x 6 && x 7) || (x 7 && x 8) || (x 8 && x 9) || (x 9 && x 0)

def rawGate (i j : Fin 10) (disj rev : Bool) : Gate :=
  ⟨if disj then .or else .and, if rev then [j.val,i.val] else [i.val,j.val]⟩

def ctx : Array ℕ := #[0, 512, 2, 2, 2, 2, 2, 2, 2, 2, 4, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 8, 0, 2, 2, 2, 2, 2, 2, 2, 4, 4, 16, 0, 4, 4, 4, 4, 4, 4, 8, 8, 8, 32, 0, 8, 8, 8, 8, 8, 16, 16, 16, 16, 64, 0, 16, 16, 16, 16, 32, 32, 32, 32, 32, 128, 0, 32, 32, 32, 64, 64, 64, 64, 64, 64, 256, 0, 64, 64, 128, 128, 128, 128, 128, 128, 128, 512, 0, 128, 256, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 2, 516, 10, 18, 34, 66, 130, 258, 512, 1, 0, 4, 9, 17, 33, 65, 129, 257, 516, 9, 2, 0, 8, 18, 34, 66, 130, 258, 514, 5, 18, 4, 0, 16, 36, 68, 132, 260, 516, 9, 10, 36, 8, 0, 32, 72, 136, 264, 520, 17, 18, 20, 72, 16, 0, 64, 144, 272, 528, 33, 34, 36, 40, 144, 32, 0, 128, 288, 544, 65, 66, 68, 72, 80, 288, 64, 0, 256, 576, 129, 130, 132, 136, 144, 160, 576, 128, 0, 512, 1, 258, 5, 9, 17, 33, 65, 129, 256, 0]

def toggled (i j : Fin 10) (disj b : Bool) (k : Fin 10) : Bool :=
  if k=i then b else ((ctx[(if disj then 100 else 0)+10*i.val+j.val]!).testBit k.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma ring_tests : ∀ (i j : Fin 10), i ≠ j → ∀ (b rev : Bool),
    (rawGate i j b rev).op.eval ((rawGate i j b rev).inputs.map fun k =>
      (List.ofFn (toggled i j b false)).getD k false) =
    (rawGate i j b rev).op.eval ((rawGate i j b rev).inputs.map fun k =>
      (List.ofFn (toggled i j b true)).getD k false) ∧
    ring (toggled i j b false) = false ∧ ring (toggled i j b true) = true := by decide +kernel

lemma toggleAgree (i j : Fin 10) (b : Bool) :
    agree i.val (List.ofFn (toggled i j b false)) (List.ofFn (toggled i j b true)) := by
  refine ⟨by simp, fun k hk => ?_⟩
  by_cases h : k < 10
  · have ne : (⟨k,h⟩ : Fin 10) ≠ i := fun eq => hk (congrArg Fin.val eq)
    simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h, toggled, ne]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none, h, Nat.le_of_not_gt h]

theorem ringFirstReread (i j : Fin 10) (ij : i ≠ j) (disj rev : Bool) (gs : List Gate) (o : ℕ)
    (hout : o ≠ i.val)
    (hc : ∀ x : Fin 10 → Bool, (Circuit.mk (rawGate i j disj rev :: gs) o).eval (List.ofFn x) = ring x) :
    ∃ g ∈ gs, i.val ∈ g.inputs := by
  by_contra! hn
  obtain ⟨hfirst, hfalse, htrue⟩ := ring_tests i j ij disj rev
  let get (z : Bool) := List.ofFn (toggled i j disj z)
  have h : agree i.val (addWire (get false) (rawGate i j disj rev)) (addWire (get true) (rawGate i j disj rev)) := by
    unfold addWire get
    rw [hfirst]
    exact agreeAppend (toggleAgree i j disj) _
  have same := (agreeFold gs hn h).2 o hout
  change ((Circuit.mk (rawGate i j disj rev :: gs) o).eval (List.ofFn (toggled i j disj false))) =
    ((Circuit.mk (rawGate i j disj rev :: gs) o).eval (List.ofFn (toggled i j disj true))) at same
  rw [hc, hc, hfalse, htrue] at same
  contradiction

end PEqualNP.Outside.L_meta_17451
