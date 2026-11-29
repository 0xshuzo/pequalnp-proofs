import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_18187.D18189

open PEqualNP.CircuitLowerBounds

theorem getD_tb (W : List ℕ) (i k : ℕ) :
    (W.map (fun x => x.testBit k)).getD i false = (W.getD i 0).testBit k := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> simp

theorem inv (k : ℕ) (gs : List Gate)
    (h : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ a b : ℕ, g.inputs = [a, b])
    (W : List ℕ) :
    gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (W.map (fun x => x.testBit k))
      = (gs.foldl (fun W g => let u := W.getD (g.inputs.getD 0 0) 0; let v := W.getD (g.inputs.getD 1 0) 0;
          W ++ [bif g.op.eval [false, true] then u ||| v else u &&& v]) W).map (fun x => x.testBit k) := by
  induction gs generalizing W with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [← ih (fun g' hg' => h g' (by simp [hg']))]
    congr 1
    obtain ⟨hop, a, b, hab⟩ := h g (by simp)
    rw [List.map_append, hab]
    simp only [List.map_cons, List.map_nil, getD_tb, List.getD_cons_zero, List.getD_cons_succ]
    rcases hop with hop | hop <;> simp [hop, GateOp.eval, Nat.testBit_land, Nat.testBit_lor]

end PEqualNP.Outside.L_meta_18187.D18189

theorem PEqualNP.Outside.L_meta_18187.helper18189 : ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   (∀ x2 ∈ x1.gates, (x2.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x2.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x4 : ℕ) (x5 : ℕ), x2.inputs = [x4, x5]) →     ∀ (x3 : List ℕ) (x4 : ℕ),       x1.eval (List.map (fun (x5 : ℕ) => x5.testBit x4) x3) =         ((List.foldl                   (fun (x5 : List ℕ) (x6 : PEqualNP.CircuitLowerBounds.Gate) =>                     have x7 : ℕ := x5.getD (x6.inputs.getD (0 : ℕ) (0 : ℕ)) (0 : ℕ);                     have x8 : ℕ := x5.getD (x6.inputs.getD (1 : ℕ) (0 : ℕ)) (0 : ℕ);                     x5 ++ [bif x6.op.eval [Bool.false, Bool.true] then x7 ||| x8 else x7 &&& x8])                   x3 x1.gates).getD               x1.output (0 : ℕ)).testBit           x4 := by
  intro C h L k
  unfold PEqualNP.CircuitLowerBounds.Circuit.eval PEqualNP.CircuitLowerBounds.Circuit.wires
  rw [PEqualNP.Outside.L_meta_18187.D18189.inv k C.gates h L, PEqualNP.Outside.L_meta_18187.D18189.getD_tb]


namespace PEqualNP.Outside.L_meta_18187.D18191

open PEqualNP.CircuitLowerBounds

abbrev Count := Option ℕ

def least (a b : Count) : Count :=
  match a, b with
  | none, b => b
  | some a, none => some a
  | some a, some b => some (min a b)

def add (a b : Count) : Count :=
  match a, b with
  | some a, some b => some (a + b)
  | _, _ => none

def value (r : List Count) (g : Gate) : Count :=
  let xs := g.inputs.map fun i => r.getD i none
  match g.op with
  | .or => xs.foldl least none
  | .and => xs.foldl add (some 0)
  | _ => none

def step (r : List Count) (g : Gate) := r ++ [value r g]

theorem preserve (gs : List Gate) (r : List Count) (i : ℕ) (hi : i < r.length) :
    (gs.foldl step r).getD i none = r.getD i none := by
  induction gs generalizing r with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih (step r g) (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hi

theorem at_gate (gs : List Gate) (r : List Count) (i : ℕ) (g : Gate) (a b : ℕ)
    (h : gs[i]? = some g) (ins : g.inputs = [a,b])
    (ha : a < r.length+i) (hb : b < r.length+i) :
    let w := gs.foldl step r
    w.getD (r.length+i) none = value w g := by
  induction gs generalizing r i with
  | nil => simp at h
  | cons f fs ih =>
    cases i with
    | zero =>
      have eq : f = g := by simpa using h
      subst f
      simp only [Nat.add_zero] at ha hb ⊢
      rw [List.foldl_cons]
      have len : (step r g).length = r.length+1 := by simp [step]
      rw [preserve fs (step r g) _ (by omega)]
      have va : (fs.foldl step (step r g)).getD a none = r.getD a none :=
        (preserve fs _ _ (by omega)).trans (List.getD_append _ _ _ _ ha)
      have vb : (fs.foldl step (step r g)).getD b none = r.getD b none :=
        (preserve fs _ _ (by omega)).trans (List.getD_append _ _ _ _ hb)
      have last : (step r g).getD r.length none = value r g := by simp [step, List.getD_eq_getElem?_getD]
      rw [last]
      simp only [value, ins, List.map_cons, List.map_nil, va, vb]
    | succ i =>
      have h' : fs[i]? = some g := by simpa using h
      have len : (step r f).length + i = r.length + (i+1) := by simp [step]; omega
      simpa only [List.foldl_cons,len] using ih (step r f) i h' (len ▸ ha) (len ▸ hb)

def cap (a : Count) : ℕ := min 2 (a.getD 2)

theorem cap_and (a b : Count) : cap (add (add (some 0) a) b) ≤ cap a + cap b := by
  cases a <;> cases b <;> simp [cap,add] <;> omega

theorem cap_or (a b : Count) : cap (least (least none a) b) ≤ min (cap a) (cap b) := by
  cases a <;> cases b <;> simp [cap,least] <;> omega

def initial (v : ℕ) : List Count :=
  (List.range 25).map fun i => if i = v then some 1 else if i ∈ ([0,7] : List ℕ) then some 0 else none

theorem initial_read (v i : ℕ) (hi : i < 25) :
    (initial v).getD i none = (if i = v then some 1 else if i ∈ ([0,7] : List ℕ) then some 0 else none) := by
  simp [initial,List.getD_eq_getElem?_getD,hi]

end PEqualNP.Outside.L_meta_18187.D18191

open PEqualNP.Outside.L_meta_18187.D18191 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_18187.helper18191 : ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (25 : ℕ) + x2 ∧ x6 < (25 : ℕ) + x2) → (∀ x3 ∈ [(0 : ℕ), (7 : ℕ)], (2 : ℕ) ≤ ((PEqualNP.ReadK.scalarMults x1 (25 : ℕ) [(0 : ℕ), (7 : ℕ)] x3).getD x1.output Option.none).getD (2 : ℕ)) → ∀ (x4 : Bool), ∃ (x5 : ℕ → ℕ), x5 (if x4 = Bool.true then (0 : ℕ) else (7 : ℕ)) = (0 : ℕ) ∧ x5 (if x4 = Bool.true then (7 : ℕ) else (0 : ℕ)) ≤ (1 : ℕ) ∧ (∀ x6 < (25 : ℕ), x6 ≠ (0 : ℕ) → x6 ≠ (7 : ℕ) → x5 x6 = (2 : ℕ)) ∧ (2 : ℕ) ≤ x5 x1.output ∧ ∀ (x6 : ℕ) (x7 : PEqualNP.CircuitLowerBounds.Gate) (x8 x9 : ℕ), x1.gates[x6]? = Option.some x7 → x7.inputs = [x8, x9] → (x7.op = PEqualNP.CircuitLowerBounds.GateOp.and → x5 ((25 : ℕ) + x6) ≤ x5 x8 + x5 x9) ∧ (x7.op = PEqualNP.CircuitLowerBounds.GateOp.or → x5 ((25 : ℕ) + x6) ≤ Min.min (x5 x8) (x5 x9)) := by
  intro C hg hout side
  let v : ℕ := if side = true then 7 else 0
  let w := C.gates.foldl step (initial v)
  have calcEq : w = PEqualNP.ReadK.scalarMults C 25 [0,7] v := rfl
  have len : (initial v).length = 25 := by simp [initial]
  have inp (i : ℕ) (hi : i < 25) : w.getD i none =
      (if i = v then some 1 else if i ∈ ([0,7] : List ℕ) then some 0 else none) :=
    (preserve C.gates (initial v) i (len ▸ hi)).trans (initial_read v i hi)
  refine ⟨fun i => cap (w.getD i none), ?_, ?_, ?_, ?_, ?_⟩
  · change cap (w.getD (if side = true then 0 else 7) none) = 0
    rw [inp _ (by cases side <;> decide)]
    cases side <;> decide
  · change cap (w.getD (if side = true then 7 else 0) none) ≤ 1
    rw [inp _ (by cases side <;> decide)]
    cases side <;> decide
  · intro i hi h0 h7
    have hv : i ≠ v := by cases side <;> simp_all [v]
    change cap (w.getD i none) = 2
    rw [inp i hi]
    simp [hv, h0, h7, cap]
  · have hv : v ∈ ([0,7] : List ℕ) := by cases side <;> decide
    have hh := hout v hv
    change 2 ≤ cap (w.getD C.output none)
    rw [cap,calcEq]
    exact le_min (by decide) hh
  · intro i g a b hi ins
    obtain ⟨_, s, t, he, _, hs, ht⟩ := hg i g hi
    have pair : s = a ∧ t = b := by simpa using he.symm.trans ins
    obtain ⟨rfl,rfl⟩ := pair
    have hw := at_gate C.gates (initial v) i g s t hi ins (by simpa [len] using hs) (by simpa [len] using ht)
    change w.getD ((initial v).length+i) none = value w g at hw
    rw [len] at hw
    constructor
    · intro op
      simp only [hw, value, ins, List.map_cons, List.map_nil, op, List.foldl_cons, List.foldl_nil]
      exact cap_and _ _
    · intro op
      simp only [hw, value, ins, List.map_cons, List.map_nil, op, List.foldl_cons, List.foldl_nil]
      exact cap_or _ _

namespace PEqualNP.Outside.L_meta_18187

open PEqualNP.CircuitLowerBounds

def postedBank : List Nat := [(70689 : ℕ), (5263618 : ℕ), (1046528 : ℕ), (47534084 : ℕ), (28520456 : ℕ), (3158096 : ℕ), (62080 : ℕ), (86679559 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (105693240 : ℕ), (126812608 : ℕ), (133172736 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ)]
set_option maxRecDepth 4096 in
theorem physical_to_samples : (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   x1.size ≤ (15 : ℕ) ∧     (25 : ℕ) ≤ x1.output ∧       x1.output < (25 : ℕ) + x1.size ∧         (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (25 : ℕ) + x2 ∧ x6 < (25 : ℕ) + x2) ∧           (List.foldl                     (fun (x2 : List ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate) =>                       have x4 : ℕ := x2.getD (x3.inputs.getD (0 : ℕ) (0 : ℕ)) (0 : ℕ);                       have x5 : ℕ := x2.getD (x3.inputs.getD (1 : ℕ) (0 : ℕ)) (0 : ℕ);                       x2 ++ [bif x3.op.eval [Bool.false, Bool.true] then x4 ||| x5 else x4 &&& x5])                     [(70689 : ℕ), (5263618 : ℕ), (1046528 : ℕ), (47534084 : ℕ), (28520456 : ℕ), (3158096 : ℕ), (62080 : ℕ), (86679559 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (105693240 : ℕ), (126812608 : ℕ), (133172736 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ)] x1.gates).getD                 x1.output (0 : ℕ) =               (4095 : ℕ) ∧             ∀ x2 ∈ [(0 : ℕ), (7 : ℕ)], (2 : ℕ) ≤ ((PEqualNP.ReadK.scalarMults x1 (25 : ℕ) [(0 : ℕ), (7 : ℕ)] x2).getD x1.output Option.none).getD (2 : ℕ)) → (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit), x1.size ≤ (15 : ℕ) ∧ (25 : ℕ) ≤ x1.output ∧ x1.output < (25 : ℕ) + x1.size ∧ (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (25 : ℕ) + x2 ∧ x6 < (25 : ℕ) + x2) ∧ (∀ x2 ∈ [(129 : ℕ), (130 : ℕ), (136 : ℕ), (2064 : ℕ), (2080 : ℕ), (2049 : ℕ), (4128 : ℕ), (4160 : ℕ), (4098 : ℕ), (8256 : ℕ), (8193 : ℕ), (8196 : ℕ)], x1.eval ((List.ofFn fun (x4 : Fin (14 : ℕ)) => x2.testBit ↑x4) ++ List.replicate (11 : ℕ) Bool.false) = Bool.true) ∧ (∀ x2 ∈ [(1919 : ℕ), (2036 : ℕ), (3918 : ℕ), (4036 : ℕ), (5917 : ℕ), (6036 : ℕ), (7948 : ℕ), (8068 : ℕ), (10042 : ℕ), (10160 : ℕ), (12042 : ℕ), (14104 : ℕ), (14224 : ℕ), (16136 : ℕ), (16256 : ℕ)], x1.eval ((List.ofFn fun (x4 : Fin (14 : ℕ)) => x2.testBit ↑x4) ++ List.replicate (11 : ℕ) Bool.true) = Bool.false) ∧ ∀ (x2 : Bool), ∃ (x3 : ℕ → ℕ), x3 (if x2 = Bool.true then (0 : ℕ) else (7 : ℕ)) = (0 : ℕ) ∧ x3 (if x2 = Bool.true then (7 : ℕ) else (0 : ℕ)) ≤ (1 : ℕ) ∧ (∀ x4 < (25 : ℕ), x4 ≠ (0 : ℕ) → x4 ≠ (7 : ℕ) → x3 x4 = (2 : ℕ)) ∧ (2 : ℕ) ≤ x3 x1.output ∧ ∀ (x4 : ℕ) (x5 : PEqualNP.CircuitLowerBounds.Gate) (x6 x7 : ℕ), x1.gates[x4]? = Option.some x5 → x5.inputs = [x6, x7] → (x5.op = PEqualNP.CircuitLowerBounds.GateOp.and → x3 ((25 : ℕ) + x4) ≤ x3 x6 + x3 x7) ∧ (x5.op = PEqualNP.CircuitLowerBounds.GateOp.or → x3 ((25 : ℕ) + x4) ≤ Min.min (x3 x6) (x3 x7))) := by
  rintro ⟨C, hs, hlo, hhi, hg, hout, hmult⟩
  have simple : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ a b : Nat, g.inputs = [a,b] := by
    intro g h
    obtain ⟨i, hi, eq⟩ := List.getElem_of_mem h
    have hh : C.gates[i]? = some g := (List.getElem?_eq_getElem hi).trans (congrArg some eq)
    obtain ⟨hop,a,b,e,_⟩ := hg i g hh
    exact ⟨hop,a,b,e⟩
  have hb (k : Nat) : C.eval (postedBank.map (fun w => w.testBit k)) = (4095 : Nat).testBit k := by
    rw [helper18189 C simple postedBank k]
    exact congrArg (fun w : Nat => w.testBit k) hout
  refine ⟨C,hs,hlo,hhi,hg,?_,?_,helper18191 C hg hmult⟩
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have row : postedBank.map (fun w => w.testBit 0) = ((List.ofFn fun i : Fin 14 => (129 : Nat).testBit i.val) ++ List.replicate 11 false) := by decide
      have h := hb 0
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 1) = ((List.ofFn fun i : Fin 14 => (130 : Nat).testBit i.val) ++ List.replicate 11 false) := by decide
      have h := hb 1
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 2) = ((List.ofFn fun i : Fin 14 => (136 : Nat).testBit i.val) ++ List.replicate 11 false) := by decide
      have h := hb 2
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 3) = ((List.ofFn fun i : Fin 14 => (2064 : Nat).testBit i.val) ++ List.replicate 11 false) := by decide
      have h := hb 3
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 4) = ((List.ofFn fun i : Fin 14 => (2080 : Nat).testBit i.val) ++ List.replicate 11 false) := by decide
      have h := hb 4
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 5) = ((List.ofFn fun i : Fin 14 => (2049 : Nat).testBit i.val) ++ List.replicate 11 false) := by decide
      have h := hb 5
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 6) = ((List.ofFn fun i : Fin 14 => (4128 : Nat).testBit i.val) ++ List.replicate 11 false) := by decide
      have h := hb 6
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 7) = ((List.ofFn fun i : Fin 14 => (4160 : Nat).testBit i.val) ++ List.replicate 11 false) := by decide
      have h := hb 7
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 8) = ((List.ofFn fun i : Fin 14 => (4098 : Nat).testBit i.val) ++ List.replicate 11 false) := by decide
      have h := hb 8
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 9) = ((List.ofFn fun i : Fin 14 => (8256 : Nat).testBit i.val) ++ List.replicate 11 false) := by decide
      have h := hb 9
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 10) = ((List.ofFn fun i : Fin 14 => (8193 : Nat).testBit i.val) ++ List.replicate 11 false) := by decide
      have h := hb 10
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 11) = ((List.ofFn fun i : Fin 14 => (8196 : Nat).testBit i.val) ++ List.replicate 11 false) := by decide
      have h := hb 11
      rw [row] at h
      exact h
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have row : postedBank.map (fun w => w.testBit 12) = ((List.ofFn fun i : Fin 14 => (1919 : Nat).testBit i.val) ++ List.replicate 11 true) := by decide
      have h := hb 12
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 13) = ((List.ofFn fun i : Fin 14 => (2036 : Nat).testBit i.val) ++ List.replicate 11 true) := by decide
      have h := hb 13
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 14) = ((List.ofFn fun i : Fin 14 => (3918 : Nat).testBit i.val) ++ List.replicate 11 true) := by decide
      have h := hb 14
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 15) = ((List.ofFn fun i : Fin 14 => (4036 : Nat).testBit i.val) ++ List.replicate 11 true) := by decide
      have h := hb 15
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 16) = ((List.ofFn fun i : Fin 14 => (5917 : Nat).testBit i.val) ++ List.replicate 11 true) := by decide
      have h := hb 16
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 17) = ((List.ofFn fun i : Fin 14 => (6036 : Nat).testBit i.val) ++ List.replicate 11 true) := by decide
      have h := hb 17
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 18) = ((List.ofFn fun i : Fin 14 => (7948 : Nat).testBit i.val) ++ List.replicate 11 true) := by decide
      have h := hb 18
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 19) = ((List.ofFn fun i : Fin 14 => (8068 : Nat).testBit i.val) ++ List.replicate 11 true) := by decide
      have h := hb 19
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 20) = ((List.ofFn fun i : Fin 14 => (10042 : Nat).testBit i.val) ++ List.replicate 11 true) := by decide
      have h := hb 20
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 21) = ((List.ofFn fun i : Fin 14 => (10160 : Nat).testBit i.val) ++ List.replicate 11 true) := by decide
      have h := hb 21
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 22) = ((List.ofFn fun i : Fin 14 => (12042 : Nat).testBit i.val) ++ List.replicate 11 true) := by decide
      have h := hb 22
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 23) = ((List.ofFn fun i : Fin 14 => (14104 : Nat).testBit i.val) ++ List.replicate 11 true) := by decide
      have h := hb 23
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 24) = ((List.ofFn fun i : Fin 14 => (14224 : Nat).testBit i.val) ++ List.replicate 11 true) := by decide
      have h := hb 24
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 25) = ((List.ofFn fun i : Fin 14 => (16136 : Nat).testBit i.val) ++ List.replicate 11 true) := by decide
      have h := hb 25
      rw [row] at h
      exact h
    · have row : postedBank.map (fun w => w.testBit 26) = ((List.ofFn fun i : Fin 14 => (16256 : Nat).testBit i.val) ++ List.replicate 11 true) := by decide
      have h := hb 26
      rw [row] at h
      exact h

end PEqualNP.Outside.L_meta_18187

namespace PEqualNP.Outside.L_meta_18187

namespace Paid17719

inductive Reach {α : Type} (op : Bool → α → α → α) (goal : α) : Nat → Set α → Prop
  | out {k S} (h : goal ∈ S) : Reach op goal k S
  | gate {k S a b} (d : Bool) (ha : a ∈ S) (hb : b ∈ S)
      (h : Reach op goal k (insert (op d a b) S)) : Reach op goal (k+1) S

theorem Reach.mono {α : Type} {op : Bool → α → α → α} {goal : α} {k : Nat} {S : Set α}
    (p : Reach op goal k S) : ∀ {S' : Set α}, S ⊆ S' → Reach op goal k S' := by
  induction p with
  | out h => exact fun h' => .out (h' h)
  | gate d ha hb _ ih =>
    intro T h
    exact .gate d (h ha) (h hb) (ih (Set.insert_subset_insert h))

section
variable {α β : Type} {op : Bool → α → α → α} {ob : Bool → β → β → β}
variable (phi : α → β) (zero : β)
def image (S : Set α) : Set β := insert zero (phi '' S)

theorem map_mem {S : Set α} {w : α} (h : w ∈ S) : phi w ∈ image phi zero S :=
  Set.mem_insert_of_mem _ ⟨w,h,rfl⟩

theorem map_insert (S : Set α) (v : α) : image phi zero (insert v S) =
    insert (phi v) (image phi zero S) := by
  ext y
  simp only [image, Set.image_insert_eq, Set.mem_insert_iff]
  tauto

theorem simulate {goal : α} {k S} (h : Reach op goal k S)
    (hom : ∀ d a b, phi (op d a b) = ob d (phi a) (phi b)) :
    Reach ob (phi goal) k (image phi zero S) := by
  induction h with
  | out h => exact .out (map_mem _ _ h)
  | gate d ha hb _ ih =>
    apply Reach.gate d (map_mem phi zero ha) (map_mem phi zero hb)
    rw [map_insert,hom] at ih
    exact ih

theorem paid_projection {goal : α} {k S} (h : Reach op goal k S)
    (hom : ∀ d a b, phi (op d a b) = ob d (phi a) (phi b))
    (different : α → Prop)
    (unchanged : ∀ d a b, ¬different a → ¬different b → ¬different (op d a b))
    (erasable : ∀ d a b, phi a = zero ∨ phi b = zero →
      phi (op d a b) = zero ∨ phi (op d a b) = phi a ∨ phi (op d a b) = phi b)
    (target_changes : different goal) (survives : phi goal ≠ zero)
    (initial : ∀ w ∈ S, different w → phi w = zero) :
    ∃ l < k, Reach ob (phi goal) l (image phi zero S) := by
  classical
  induction h with
  | out h => exact False.elim (survives (initial _ h target_changes))
  | @gate k S a b d ha hb cont ih =>
    by_cases hits : different a ∨ different b
    · have hz : phi a = zero ∨ phi b = zero := hits.imp (initial a ha) (initial b hb)
      have ready : phi (op d a b) ∈ image phi zero S := by
        rcases erasable d a b hz with e | e | e
        · rw [e]; exact Set.mem_insert _ _
        · rw [e]; exact map_mem phi zero ha
        · rw [e]; exact map_mem phi zero hb
      have p := simulate phi zero cont hom
      rw [map_insert] at p
      exact ⟨k, by omega, p.mono (Set.insert_subset ready (Set.Subset.rfl))⟩
    · have next : ∀ w ∈ insert (op d a b) S, different w → phi w = zero := by
        intro w hw diff
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact False.elim ((unchanged d a b (fun hn => hits (Or.inl hn))
              (fun hn => hits (Or.inr hn))) diff)
        · exact initial _ hw diff
      obtain ⟨l,hl,p⟩ := ih next
      rw [map_insert,hom] at p
      exact ⟨l+1, by omega, .gate d (map_mem phi zero ha) (map_mem phi zero hb) p⟩

end
end Paid17719
namespace Theta17719

open Paid17719
structure W where
  bit : Fin 24 → Bool
  x : Fin 3
  y : Fin 3
deriving DecidableEq

def sat (a b : Fin 3) : Fin 3 := ⟨min 2 (a.val+b.val), by omega⟩
def bot : W := ⟨fun _ => false,2,2⟩
def meet (d : Bool) (a b : W) : W :=
  if d then ⟨fun i => a.bit i && b.bit i, sat a.x b.x, sat a.y b.y⟩
  else ⟨fun i => a.bit i || b.bit i, min a.x b.x,min a.y b.y⟩
def cut (t : Nat) (w : W) : W :=
  ⟨fun i => if i.val < t then w.bit i else false, w.x,w.y⟩

theorem weq (a b : W) : a = b ↔ (∀ i, a.bit i = b.bit i) ∧ a.x = b.x ∧ a.y = b.y := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl,rfl,rfl⟩
  · rintro ⟨h,x,y⟩
    cases a with
    | mk f ax ay =>
      cases b with
      | mk g bx by' =>
        have fg : f = g := funext h
        change ax = bx at x
        change ay = by' at y
        cases fg; cases x; cases y; rfl

theorem map_meet (t : Nat) (d : Bool) (a b : W) :
    cut t (meet d a b) = meet d (cut t a) (cut t b) := by
  cases d <;> apply (weq _ _).mpr <;> refine ⟨?_,rfl,rfl⟩
  all_goals
    intro i
    by_cases hi : i.val < t <;> simp [cut,meet,hi]

theorem zeros : (∀ g : Fin 3, sat 2 g = 2 ∧ sat g 2 = 2 ∧ min 2 g = g ∧ min g 2 = g) := by
  decide

theorem killL (d : Bool) (a : W) : meet d bot a = if d then bot else a := by
  rcases a with ⟨f,x,y⟩
  cases d <;> simp [meet,bot,zeros]

theorem killR (d : Bool) (a : W) : meet d a bot = if d then bot else a := by
  rcases a with ⟨f,x,y⟩
  cases d <;> simp [meet,bot,zeros]

def rows : List Nat := [129, 130, 2049, 2080, 4098, 4128, 4160, 8193, 8256, 99, 224, 2114, 2240, 4097, 8226, 8352, 10242, 14464, 2064, 2048, 136, 128, 8196, 8192]
def raw (t : Nat) (j : Fin 25) : W :=
  ⟨fun i => decide (i.val<t) && (rows.getD i.val 0).testBit j.val,
   if j.val=0 then 0 else if j.val=7 then 1 else 2,
   if j.val=7 then 0 else if j.val=0 then 1 else 2⟩
def target (t : Nat) : W :=
  ⟨fun i => decide (i.val<t ∧ (i.val<9 ∨ i.val=18 ∨ i.val=20 ∨ i.val=22)),2,2⟩
def bank (t : Nat) : Set W := {w | w = bot ∨ ∃ j : Fin 25, w = raw t j}
def diff (t : Nat) (w : W) : Prop := w.bit (Fin.ofNat 24 t) ≠ w.bit (Fin.ofNat 24 (t+1))

def stage (k : Fin 3) := 18+2*k.val

theorem facts : ∀ j : Fin 3, let t := stage j
    cut t (target (t+2)) = target t ∧ target t ≠ bot ∧ diff t (target (t+2)) ∧
    cut t bot = bot ∧ ¬ diff t bot ∧
    ∀ i : Fin 25, cut t (raw (t+2) i) = raw t i ∧
      (diff t (raw (t+2) i) → cut t (raw (t+2) i) = bot) := by
  simp only [weq,diff]
  decide +kernel

theorem step (j : Fin 3) (n : Nat)
    (p : Reach meet (target (stage j+2)) n (bank (stage j+2))) :
    ∃ l < n, Reach meet (target (stage j)) l (bank (stage j)) := by
  let t := stage j
  obtain ⟨hgoal,hnon,hd,hbot,hnod,hraw⟩ := facts j
  have e : ∀ d a b, cut t a = bot ∨ cut t b = bot →
      cut t (meet d a b) = bot ∨ cut t (meet d a b) = cut t a ∨ cut t (meet d a b) = cut t b := by
    intro d a b h
    rw [map_meet]
    rcases h with h | h
    · rw [h,killL]; cases d <;> simp
    · rw [h,killR]; cases d <;> simp
  have un : ∀ d a b, ¬ diff t a → ¬ diff t b → ¬ diff t (meet d a b) := by
    intro d a b ha hb
    simp only [diff,not_not] at ha hb ⊢
    cases d
    · change (a.bit (Fin.ofNat 24 t) || b.bit (Fin.ofNat 24 t)) = (a.bit (Fin.ofNat 24 (t+1)) || b.bit (Fin.ofNat 24 (t+1)))
      rw [ha,hb]
    · change (a.bit (Fin.ofNat 24 t) && b.bit (Fin.ofNat 24 t)) = (a.bit (Fin.ofNat 24 (t+1)) && b.bit (Fin.ofNat 24 (t+1)))
      rw [ha,hb]
  have init : ∀ w ∈ bank (t+2), diff t w → cut t w = bot := by
    rintro w (rfl | ⟨i,rfl⟩) h
    · exact hbot
    · exact (hraw i).2 h
  have hn : cut t (target (t+2)) ≠ bot := hgoal ▸ hnon
  obtain ⟨l,hl,h⟩ := paid_projection (cut t) bot p (map_meet t) (diff t) un e hd hn init
  rw [hgoal] at h
  refine ⟨l,hl,h.mono ?_⟩
  rintro w (h | ⟨v,hv,rfl⟩)
  · exact Or.inl h
  · rcases hv with rfl | ⟨i,rfl⟩
    · exact Or.inl hbot
    · exact Or.inr ⟨i,(hraw i).1⟩

theorem theta_of_source (s : Nat) (hs : s ≤ 15)
    (p : Reach meet (target 24) s (bank 24)) :
    ∃ l ≤ 12, Reach meet (target 18) l (bank 18) := by
  obtain ⟨u,hu,h₁⟩ := step 2 s p
  obtain ⟨v,hv,h₂⟩ := step 1 u h₁
  obtain ⟨l,hl,h₃⟩ := step 0 v h₂
  exact ⟨l,by omega,h₃⟩
end Theta17719

namespace Theta17719
open Paid17719 PEqualNP.CircuitLowerBounds
private def scan (step : List α → Gate → α) (gs : List Gate) (w : List α) : List α :=
  gs.foldl (fun w g => w ++ [step w g]) w

private theorem scan_cons (step : List α → Gate → α) (g : Gate) (gs : List Gate) (w : List α) :
    scan step (g :: gs) w = scan step gs (w ++ [step w g]) := rfl

private theorem scan_append (step : List α → Gate → α) (gs hs : List Gate) (w : List α) :
    scan step (gs ++ hs) w = scan step hs (scan step gs w) := by
  simp [scan, List.foldl_append]

private theorem scan_length (step : List α → Gate → α) (gs : List Gate) (w : List α) :
    (scan step gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => rw [scan_cons, ih]; simp; omega

private theorem scan_prefix (step : List α → Gate → α) (gs : List Gate) (w : List α)
    (d : α) (i : ℕ) (hi : i < w.length) :
    (scan step gs w).getD i d = w.getD i d := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [scan_cons, ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ hi

private theorem read_gate (step : List α → Gate → α) (gs : List Gate) (w : List α)
    (d : α) (j : ℕ) (hj : j < gs.length) (a b : ℕ)
    (ha : a < w.length + j) (hb : b < w.length + j) (op : α → α → α)
    (hstep : ∀ p, step p gs[j] = op (p.getD a d) (p.getD b d)) :
    (scan step gs w).getD (w.length + j) d =
      op ((scan step gs w).getD a d) ((scan step gs w).getD b d) := by
  let pre := scan step (gs.take j) w
  have hp : pre.length = w.length + j := by
    simp [pre, scan_length, Nat.min_eq_left hj.le]
  have hs : scan step gs w = scan step (gs[j] :: gs.drop (j+1)) pre := by
    have hsplit := List.take_append_drop j gs
    conv_lhs => rw [← hsplit, scan_append, List.drop_eq_getElem_cons hj]
  have hpre (i : ℕ) (hi : i < w.length + j) : (scan step gs w).getD i d = pre.getD i d := by
    rw [hs]
    exact scan_prefix _ _ _ _ _ (by omega)
  rw [hpre a ha, hpre b hb, hs, scan_cons, scan_prefix _ _ _ _ _ (by simp [hp]),
    List.getD_append_right _ _ _ _ (by omega)]
  simpa [hp] using hstep pre

private def gateValue (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

private theorem inputValue (C : Circuit) (x : Fin 25 → Bool) (i : Fin 25) :
    (C.wires (List.ofFn x)).getD i.val false = x i := by
  change (scan gateValue C.gates (List.ofFn x)).getD i.val false = _
  rw [scan_prefix _ _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem valueAt (C : Circuit) (x : Fin 25 → Bool) (j : ℕ) (hj : j < C.gates.length)
    (a b : ℕ) (ha : a < 25 + j) (hb : b < 25 + j)
    (op : Bool → Bool → Bool)
    (h : ∀ w, gateValue w C.gates[j] = op (w.getD a false) (w.getD b false)) :
    (C.wires (List.ofFn x)).getD (25+j) false =
      op ((C.wires (List.ofFn x)).getD a false) ((C.wires (List.ofFn x)).getD b false) := by
  change (scan gateValue C.gates (List.ofFn x)).getD (25+j) false =
    op ((scan gateValue C.gates (List.ofFn x)).getD a false)
      ((scan gateValue C.gates (List.ofFn x)).getD b false)
  simpa only [List.length_ofFn] using
    read_gate gateValue C.gates (List.ofFn x) false j hj a b
      (by simpa only [List.length_ofFn] using ha) (by simpa only [List.length_ofFn] using hb) op h

private theorem gateOr (C : Circuit) (x : Fin 25 → Bool) (j a b : Nat)
    (h : C.gates[j]?=some ⟨.or,[a,b]⟩) (ha : a<25+j) (hb : b<25+j) :
    (C.wires (List.ofFn x)).getD (25+j) false =
      ((C.wires (List.ofFn x)).getD a false || (C.wires (List.ofFn x)).getD b false) := by
  obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp h
  exact valueAt C x j hj a b ha hb (·||·) (by intro ds; simp [gateValue,eq,GateOp.eval])

private theorem gateAnd (C : Circuit) (x : Fin 25 → Bool) (j a b : Nat)
    (h : C.gates[j]?=some ⟨.and,[a,b]⟩) (ha : a<25+j) (hb : b<25+j) :
    (C.wires (List.ofFn x)).getD (25+j) false =
      ((C.wires (List.ofFn x)).getD a false && (C.wires (List.ofFn x)).getD b false) := by
  obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp h
  exact valueAt C x j hj a b ha hb (·&&·) (by intro ds; simp [gateValue,eq,GateOp.eval])


def positive : List Nat := [129, 130, 136, 2064, 2080, 2049, 4128, 4160, 4098, 8256, 8193, 8196]
def negative : List Nat := [1919, 2036, 3918, 4036, 5917, 6036, 7948, 8068, 10042, 10160, 12042, 14104, 14224, 16136, 16256]
def sourceMask : List Nat := [129, 130, 2049, 2080, 4098, 4128, 4160, 8193, 8256, 1919, 2036, 3918, 4036, 5917, 10042, 10160, 12042, 16256, 2064, 3918, 136, 2036, 8196, 10042]
def physicalMask : List Nat := [129, 130, 2049, 2080, 4098, 4128, 4160, 8193, 8256, 33539967, 33540084, 33541966, 33542084, 33543965, 33548090, 33548208, 33550090, 33554304, 2064, 33541966, 136, 33540084, 8196, 33548090]
def sample (r : Fin 24) (j : Fin 25) : Bool := (physicalMask.getD r.val 0).testBit j.val
def assigned (m : Nat) (b : Bool) := (List.ofFn fun j : Fin 14 => m.testBit j.val) ++ List.replicate 11 b

theorem mask_correct : ∀ r : Fin 24, if (target 24).bit r then
    sourceMask.getD r.val 0 ∈ positive ∧ List.ofFn (sample r) = assigned (sourceMask.getD r.val 0) false
  else sourceMask.getD r.val 0 ∈ negative ∧ List.ofFn (sample r) = assigned (sourceMask.getD r.val 0) true := by
  decide +kernel

def localbit (r : Fin 24) (a b : Bool) : Prop :=
  ((target 24).bit r = true → a=b) ∧ (a=true → b=true)

theorem local_and (r : Fin 24) (a b x y : Bool) (h : localbit r a x) (k : localbit r b y) :
    localbit r (a && b) (x && y) := by
  cases he : (target 24).bit r <;> cases a <;> cases b <;> cases x <;> cases y <;> simp_all [localbit]

theorem local_or (r : Fin 24) (a b x y : Bool) (h : localbit r a x) (k : localbit r b y) :
    localbit r (a || b) (x || y) := by
  cases he : (target 24).bit r <;> cases a <;> cases b <;> cases x <;> cases y <;> simp_all [localbit]

theorem input_local : ∀ i : Fin 25, ∀ r : Fin 24, localbit r ((raw 24 i).bit r) (sample r i) := by
  unfold localbit
  decide +kernel

theorem from_steps (n o : Nat) (ho : o<25+n) (predicate : Nat → W → Prop)
    (base : ∀ i : Fin 25, predicate i.val (raw 24 i))
    (advance : ∀ i < n, ∃ (d : Bool) (a b : Nat), a<25+i ∧ b<25+i ∧
      ∀ x y, predicate a x → predicate b y → predicate (25+i) (meet d x y))
    (last : ∀ w, predicate o w → w = target 24) :
    Reach meet (target 24) n (bank 24) := by
  have go : ∀ (l j : Nat) (S : Set W), j+l=n →
      (∀ i < 25+j, ∃ w ∈ S, predicate i w) → Reach meet (target 24) l S := by
    intro l
    induction l with
    | zero =>
      intro j S hj hav
      obtain ⟨w,hw,wp⟩ := hav o (by omega)
      exact .out (last w wp ▸ hw)
    | succ l ih =>
      intro j S hj hav
      obtain ⟨d,a,b,ha,hb,step⟩ := advance j (by omega)
      obtain ⟨x,hx,px⟩ := hav a ha
      obtain ⟨y,hy,py⟩ := hav b hb
      apply Reach.gate d hx hy
      apply ih (j+1) _ (by omega)
      intro i hi
      by_cases he : i=25+j
      · exact ⟨_,Set.mem_insert _ _,he ▸ step x y px py⟩
      · obtain ⟨v,hv,pp⟩ := hav i (by omega)
        exact ⟨v,Set.mem_insert_of_mem _ hv,pp⟩
  apply go n 0 _ (by omega)
  intro i hi
  let t : Fin 25 := ⟨i,by omega⟩
  exact ⟨raw 24 t, Or.inr ⟨t,rfl⟩,base t⟩

theorem sat_advance (p q t : Nat) (a b : Fin 3)
    (hp : min 2 p ≤ a.val) (hq : min 2 q ≤ b.val) (ht : t ≤ p+q) :
    min 2 t ≤ (sat a b).val := by
  change min 2 t ≤ min 2 (a.val+b.val)
  omega
theorem min_advance (p q t : Nat) (a b : Fin 3)
    (hp : min 2 p ≤ a.val) (hq : min 2 q ≤ b.val) (ht : t ≤ min p q) :
    min 2 t ≤ (min a b).val := by
  change min 2 t ≤ min a.val b.val
  omega

private theorem gate_eq_of_fields (g : Gate) (q : GateOp) (l : List Nat)
    (hq : g.op = q) (hl : g.inputs = l) : g = ⟨q,l⟩ := by
  cases g with
  | mk op inputs =>
    change op = q at hq
    change inputs = l at hl
    cases hq; cases hl; rfl

theorem posted_implies_core : (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit), x1.size ≤ (15 : ℕ) ∧ (25 : ℕ) ≤ x1.output ∧ x1.output < (25 : ℕ) + x1.size ∧ (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (25 : ℕ) + x2 ∧ x6 < (25 : ℕ) + x2) ∧ (∀ x2 ∈ [(129 : ℕ), (130 : ℕ), (136 : ℕ), (2064 : ℕ), (2080 : ℕ), (2049 : ℕ), (4128 : ℕ), (4160 : ℕ), (4098 : ℕ), (8256 : ℕ), (8193 : ℕ), (8196 : ℕ)], x1.eval ((List.ofFn fun (x4 : Fin (14 : ℕ)) => x2.testBit ↑x4) ++ List.replicate (11 : ℕ) Bool.false) = Bool.true) ∧ (∀ x2 ∈ [(1919 : ℕ), (2036 : ℕ), (3918 : ℕ), (4036 : ℕ), (5917 : ℕ), (6036 : ℕ), (7948 : ℕ), (8068 : ℕ), (10042 : ℕ), (10160 : ℕ), (12042 : ℕ), (14104 : ℕ), (14224 : ℕ), (16136 : ℕ), (16256 : ℕ)], x1.eval ((List.ofFn fun (x4 : Fin (14 : ℕ)) => x2.testBit ↑x4) ++ List.replicate (11 : ℕ) Bool.true) = Bool.false) ∧ ∀ (x2 : Bool), ∃ (x3 : ℕ → ℕ), x3 (if x2 = Bool.true then (0 : ℕ) else (7 : ℕ)) = (0 : ℕ) ∧ x3 (if x2 = Bool.true then (7 : ℕ) else (0 : ℕ)) ≤ (1 : ℕ) ∧ (∀ x4 < (25 : ℕ), x4 ≠ (0 : ℕ) → x4 ≠ (7 : ℕ) → x3 x4 = (2 : ℕ)) ∧ (2 : ℕ) ≤ x3 x1.output ∧ ∀ (x4 : ℕ) (x5 : PEqualNP.CircuitLowerBounds.Gate) (x6 x7 : ℕ), x1.gates[x4]? = Option.some x5 → x5.inputs = [x6, x7] → (x5.op = PEqualNP.CircuitLowerBounds.GateOp.and → x3 ((25 : ℕ) + x4) ≤ x3 x6 + x3 x7) ∧ (x5.op = PEqualNP.CircuitLowerBounds.GateOp.or → x3 ((25 : ℕ) + x4) ≤ Min.min (x3 x6) (x3 x7))) →
    ∃ l ≤ 12, Reach meet (target 18) l (bank 18) := by
  rintro ⟨C,hsize,_,ho,hs,hp,hn,hr⟩
  apply theta_of_source C.size hsize
  obtain ⟨u,hu0,hu7,hur,huo,hug⟩ := hr true
  obtain ⟨v,hv7,hv0,hvr,hvo,hvg⟩ := hr false
  simp only [if_true, Bool.false_eq_true, if_false] at hu0 hu7 hv7 hv0
  let val (i : Nat) (r : Fin 24) := (C.wires (List.ofFn (sample r))).getD i false
  let rel (i : Nat) (w : W) := (∀ r, localbit r (w.bit r) (val i r)) ∧
    min 2 (u i) ≤ w.x.val ∧ min 2 (v i) ≤ w.y.val
  have truth (r : Fin 24) : val C.output r = (target 24).bit r := by
    change C.eval (List.ofFn (sample r)) = _
    have h := mask_correct r
    cases e : (target 24).bit r with
    | true =>
      simp only [e,if_true] at h
      exact h.2 ▸ hp _ h.1
    | false =>
      simp only [e,Bool.false_eq_true,if_false] at h
      exact h.2 ▸ hn _ h.1
  apply from_steps C.gates.length C.output ho rel
  · intro i
    constructor
    · intro r
      change localbit r ((raw 24 i).bit r) ((C.wires (List.ofFn (sample r))).getD i.val false)
      rw [inputValue C (sample r) i]
      exact input_local i r
    · by_cases h0 : i.val=0
      · simp [raw,h0,hu0]; omega
      · by_cases h7 : i.val=7
        · simp [raw,h7, hv7]; omega
        · have a := hur i.val i.isLt h0 h7
          have b := hvr i.val i.isLt h0 h7
          simp [raw,h0,h7,a,b]
  · intro i hi
    let g := C.gates[i]
    have hg : C.gates[i]? = some g := List.getElem?_eq_getElem hi
    obtain ⟨hop,a,b,he,_,ha,hb⟩ := hs i g hg
    have hu := hug i g a b hg he
    have hv := hvg i g a b hg he
    rcases hop with e | e
    · refine ⟨true,a,b,ha,hb,fun x y px py => ?_⟩
      have eg : g = ⟨.and,[a,b]⟩ := gate_eq_of_fields _ _ _ e he
      have hvv (r : Fin 24) : val (25+i) r = (val a r && val b r) := gateAnd C _ i a b (hg.trans (congrArg some eg)) ha hb
      refine ⟨fun r => ?_,sat_advance _ _ _ _ _ px.2.1 py.2.1 (hu.1 e),sat_advance _ _ _ _ _ px.2.2 py.2.2 (hv.1 e)⟩
      rw [hvv]; exact local_and r _ _ _ _ (px.1 r) (py.1 r)
    · refine ⟨false,a,b,ha,hb,fun x y px py => ?_⟩
      have eg : g = ⟨.or,[a,b]⟩ := gate_eq_of_fields _ _ _ e he
      have hvv (r : Fin 24) : val (25+i) r = (val a r || val b r) := gateOr C _ i a b (hg.trans (congrArg some eg)) ha hb
      refine ⟨fun r => ?_,min_advance _ _ _ _ _ px.2.1 py.2.1 (hu.2 e),min_advance _ _ _ _ _ px.2.2 py.2.2 (hv.2 e)⟩
      rw [hvv]; exact local_or r _ _ _ _ (px.1 r) (py.1 r)
  · rintro ⟨bits,x,y⟩ hw
    have bEq : bits = (target 24).bit := by
      funext r
      have h := hw.1 r
      rw [truth] at h
      cases e : (target 24).bit r <;> cases eb : bits r <;> simp_all [localbit]
    have hx := hw.2.1
    have hy := hw.2.2
    have ex : x = 2 := by apply Fin.ext; change x.val=2; simp only at hx; omega
    have ey : y = 2 := by apply Fin.ext; change y.val=2; simp only at hy; omega
    cases ex; cases ey
    exact congrArg (fun f => W.mk f 2 2) bEq

end Theta17719


theorem physical_reduction : (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   x1.size ≤ (15 : ℕ) ∧     (25 : ℕ) ≤ x1.output ∧       x1.output < (25 : ℕ) + x1.size ∧         (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (25 : ℕ) + x2 ∧ x6 < (25 : ℕ) + x2) ∧           (List.foldl                     (fun (x2 : List ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate) =>                       have x4 : ℕ := x2.getD (x3.inputs.getD (0 : ℕ) (0 : ℕ)) (0 : ℕ);                       have x5 : ℕ := x2.getD (x3.inputs.getD (1 : ℕ) (0 : ℕ)) (0 : ℕ);                       x2 ++ [bif x3.op.eval [Bool.false, Bool.true] then x4 ||| x5 else x4 &&& x5])                     [(70689 : ℕ), (5263618 : ℕ), (1046528 : ℕ), (47534084 : ℕ), (28520456 : ℕ), (3158096 : ℕ), (62080 : ℕ), (86679559 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (105693240 : ℕ), (126812608 : ℕ), (133172736 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ)] x1.gates).getD                 x1.output (0 : ℕ) =               (4095 : ℕ) ∧             ∀ x2 ∈ [(0 : ℕ), (7 : ℕ)], (2 : ℕ) ≤ ((PEqualNP.ReadK.scalarMults x1 (25 : ℕ) [(0 : ℕ), (7 : ℕ)] x2).getD x1.output Option.none).getD (2 : ℕ)) →
  ∃ n ≤ 12, Paid17719.Reach Theta17719.meet (Theta17719.target 18) n (Theta17719.bank 18) := fun h => Theta17719.posted_implies_core (physical_to_samples h)

end PEqualNP.Outside.L_meta_18187

namespace PEqualNP.Outside.L_meta_18187.Graded

open PEqualNP.Outside.L_meta_18187 Paid17719 Theta17719
section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : Finset α) : ℕ → Finset α → Prop
  | 0, available => goal ⊆ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, 
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : Finset α) : ℕ → Finset α → Prop
  | 0, s => s = goal
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s,  ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨goal, h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + goal.card := by
  induction k generalizing s with
  | zero => change s = goal at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : Finset α} (D : α → Prop)
    (hd : ∃ w ∈ goal, D w) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = goal at h; simpa only [h] using hd
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = goal ∨
    ∃ a ∈ s, ∃ b ∈ s,  ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev V := Nat × Nat
def codes (d : Bool) (a b : V) : V :=
  if d then (a.1 &&& b.1, min 2 (a.2+b.2)) else (a.1 ||| b.1, min a.2 b.2)
def ops (a b : V) : Finset V := {codes true a b, codes false a b}

def pack (b : Fin 24 → Bool) : List (Fin 24) → Nat
  | [] => 0
  | i :: is => Nat.bit (b i) (pack b is)

theorem packbit (b : Fin 24 → Bool) : ∀ (l : List (Fin 24)) (j : Nat),
    (pack b l).testBit j = (l.map b).getD j false
  | [], j => by simp [pack]
  | i::is, 0 => by simp [pack]
  | i::is, j+1 => by simp [pack,Nat.testBit_bit_succ,packbit b is j]

theorem packop (d : Bool) (a b : Fin 24 → Bool) (l : List (Fin 24)) :
    pack (fun i => if d then a i && b i else a i || b i) l =
      if d then pack a l &&& pack b l else pack a l ||| pack b l := by
  cases d <;> simp only [Bool.false_eq_true, if_false, if_true]
  all_goals
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and,Nat.testBit_or,packbit]
    by_cases h : j<l.length
    · simp [h]
    · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]
      rfl

def project (l : List (Fin 24)) (w : W) : V := (pack w.bit l,w.x.val)
theorem project_meet (l : List (Fin 24)) (d : Bool) (a b : W) :
    project l (meet d a b) = codes d (project l a) (project l b) := by
  have h := packop d a.bit b.bit l
  cases d <;> apply Prod.ext <;> first | exact h | rfl

theorem toBuild {goal : W} {n : Nat} {S : Set W} (l : List (Fin 24))
    (run : Reach meet goal n S) (t : Finset V) (ht : ∀ w∈S, project l w ∈ t) :
    build ops {project l goal} n t := by
  induction run generalizing t with
  | @out k S hout =>
    have base : project l goal ∈ t := ht _ hout
    induction k with
    | zero => simpa only [build,Finset.singleton_subset_iff] using base
    | succ k ih => exact Or.inl ih
  | @gate k S a b d ha hb cont ih =>
    let z := codes d (project l a) (project l b)
    have hmem : z∈ops (project l a) (project l b) := by cases d <;> simp [z,ops]
    refine Or.inr ⟨_,ht a ha,_,ht b hb,z,hmem,ih (insert z t) ?_⟩
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl|old
    · rw [project_meet]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ht _ old)

def probes : List (Fin 24) := (List.finRange 24).take 18
def inputs : List V := [(0,2),(8837,0),(84498,2),(50728,2),(8000,2),(168963,1),(202764,2),(139376,2),(246144,2)]
def goal : V := (511,2)
theorem roots : ∀ j : Fin 25, project probes (raw 18 j) ∈ inputs := by decide +kernel
theorem root_live {n} (p : Reach meet (target 18) n (bank 18)) :
    ∃ t ⊆ inputs.toFinset, live ops {goal} n t := by
  have h := toBuild probes p inputs.toFinset (by
    intro w hw
    rcases hw with rfl|⟨j,rfl⟩
    · decide
    · exact List.mem_toFinset.mpr (roots j))
  have hg : project probes (target 18)=goal := by decide
  rw [hg] at h
  exact compress h

abbrev B := Nat × Bool
def view (w : W) : B := (pack w.bit probes,decide (w.x=0))
def ordinary (d : Bool) (a b : B) : B :=
  if d then (a.1 &&& b.1,a.2 && b.2) else (a.1 ||| b.1,a.2 || b.2)
def junction (d : Bool) (a b : B) : Bool :=
  d && a.1.testBit 0 && b.1.testBit 0 && !a.2 && !b.2
def high (w : W) := w.bit 0=true ∧ w.x=2
instance (w : W) : Decidable (high w) := by unfold high; infer_instance

theorem bit0 (w : W) : (view w).1.testBit 0 = w.bit 0 := by
  change (pack w.bit probes).testBit 0 = _
  rw [packbit]
  rfl

theorem view_meet (d : Bool) (a b : W) : view (meet d a b) = ordinary d (view a) (view b) := by
  have h := packop d a.bit b.bit probes
  have all : ∀ e : Bool, ∀ x y : Fin 3,
    decide ((if e then sat x y else min x y)=0) =
      if e then decide (x=0) && decide (y=0) else decide (x=0) || decide (y=0) := by decide
  cases d <;> apply Prod.ext
  · exact h
  · exact all false a.x b.x
  · exact h
  · exact all true a.x b.x

theorem first_high (d : Bool) (a b : W) (hz : high (meet d a b)) :
    high a ∨ high b ∨ junction d (view a) (view b)=true := by
  have all : ∀ e : Bool, ∀ x y : Fin 3, ∀ p q : Bool,
      (if e then p && q else p || q)=true → (if e then sat x y else min x y)=2 →
      (p=true ∧ x=2) ∨ (q=true ∧ y=2) ∨
      (e && p && q && !(decide (x=0)) && !(decide (y=0)))=true := by decide
  rw [junction,bit0,bit0]
  cases d <;> exact all _ a.x b.x _ _ hz.1 hz.2

inductive Event (goal : B) : Bool → Nat → Set B → Prop where
  | out {n S} (h : goal∈S) : Event goal true n S
  | gate {seen n S a b} (d : Bool) (ha : a∈S) (hb : b∈S)
      (tail : Event goal (seen || junction d a b) n (insert (ordinary d a b) S)) :
      Event goal seen (n+1) S

theorem detected {g n S} (hg : high g) (h : Paid17719.Reach meet g n S)
    {seen : Bool} {roots : Set B} (available : ∀ w∈S, view w∈roots)
    (marked : ∀ w∈S, high w → seen=true) : Event (view g) seen n roots := by
  induction h generalizing seen roots with
  | out hw =>
    have e := marked _ hw hg
    subst seen
    exact .out (available _ hw)
  | @gate n S a b d ha hb cont ih =>
    apply Event.gate d (available _ ha) (available _ hb)
    apply ih
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|old
      · rw [view_meet]; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (available _ old)
    · intro z hz hi
      rw [Bool.or_eq_true]
      rcases Set.mem_insert_iff.mp hz with rfl | old
      · rcases first_high d a b hi with x|y|j
        · exact Or.inl (marked _ ha x)
        · exact Or.inl (marked _ hb y)
        · exact Or.inr j
      · exact Or.inl (marked _ old hi)

def eventInputs : Set B := {w | w=view bot ∨ ∃ j : Fin 25, w=view (raw 18 j)}
theorem event_of_core {k} (h : Paid17719.Reach meet (target 18) k (bank 18)) :
    Event (511,false) false k eventInputs := by
  have hg : view (target 18)=(511,false) := by decide
  rw [← hg]
  apply detected (g:=target 18) (by decide) h
  · intro w hw
    rcases hw with rfl|⟨j,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j,rfl⟩
  · intro w hw hi
    rcases hw with rfl|⟨j,rfl⟩
    · exact False.elim ((by decide : ¬high bot) hi)
    · exact False.elim ((by decide : ∀ i : Fin 25, ¬high (raw 18 i)) j hi)
end PEqualNP.Outside.L_meta_18187.Graded

namespace PEqualNP.Outside.L_meta_18187.FullChart
open Theta17719 Paid17719 Graded
def wd (ds : List Nat) : Nat := ds.foldl (fun x y => (x <<< 60) ||| y) 0
def raws : List Nat := [(wd [43690,768614336404564650,768614336404564650,768614336404564650,768614336404564650]),(wd [52428,922337203685477580,922337203685477580,922337203685477580,922337203685477580]),(wd [61680,1085102592571150095,67818912035696880,1085102592571150095,67818912035696880]),(wd [65280,1148435428713435120,71777214294589695,4486075893411855,1081144290312257280]),(wd [65535,17591917613055,1080865010063769855,1148417973697904655,1152640033925038080]),(wd [65535,1152903912420806655,1152920405095219455,1152921435887370255,1152921500311879680]),(wd [65535,1152921504606842880,255,1152921504606846960,0]),(wd [65535,1152921504606846975,1152921504606846720,0,0])]
def goal : Nat := (wd [65534,1152903912152363007,1080858412725545727,1148417836258951119,1080576916272840704])
def full : Nat := (wd [65535,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975])
def positive : List Nat := [17,18,33,36,66,68,72,129,136]
def negative : List Nat := [15,28,42,56,65,134,148,162,240]
def edgeProbes : List (Nat × Nat × Nat) := [(17,1,16),(18,2,16),(33,1,32),(36,4,32),(66,2,64),(68,4,64),(72,8,64),(129,1,128),(136,8,128)]

def collision (a b : Nat) := edgeProbes.any fun (e,u,v) =>
  a.testBit e && b.testBit e && ((!a.testBit u && !b.testBit u) || (!a.testBit v && !b.testBit v))
def row18 : List Nat := [17,18,33,36,66,68,72,129,136,15,28,42,56,65,134,148,162,240]

def conj (d : Bool) (a b : Nat) := if d then a &&& b else a ||| b
def leBits (p q : Nat) := p &&& q=p
def relate (w : W) (v : Nat) : Prop :=
  (∀ j, 256≤j → v.testBit j=false) ∧
  (∀ p q : Fin 256, leBits p.val q.val → v.testBit p.val=true → v.testBit q.val=true) ∧
  (∀ i : Fin 18, v.testBit (row18.getD i.val 0)=w.bit ⟨i.val,by omega⟩) ∧
  v.testBit 1 = decide (w.x=0)

theorem relate_combine {a b : W} {u v : Nat} (d : Bool) (ha : relate a u) (hb : relate b v) :
    relate (meet d a b) (conj d u v) := by
  obtain ⟨uo,um,ur,us⟩ := ha
  obtain ⟨vo,vm,vr,vs⟩ := hb
  have zeros : ∀ e : Bool, ∀ x y : Fin 3,
      (if e then decide (x=0) && decide (y=0) else decide (x=0) || decide (y=0)) =
        decide ((if e then sat x y else min x y)=0) := by decide
  constructor
  · intro j h
    cases d <;> simp [conj,uo j h,vo j h]
  constructor
  · intro p q hp h
    cases d
    · simp only [conj,Bool.false_eq_true,if_false,Nat.testBit_or,Bool.or_eq_true] at h ⊢
      exact h.imp (um p q hp) (vm p q hp)
    · simp only [conj,if_true,Nat.testBit_and,Bool.and_eq_true] at h ⊢
      exact ⟨um p q hp h.1,vm p q hp h.2⟩
  constructor
  · intro i
    cases d <;> simp only [conj,meet,Bool.false_eq_true,if_false,if_true,Nat.testBit_or,Nat.testBit_and,ur i,vr i]
  · cases d
    · simpa only [conj,meet,Bool.false_eq_true,if_false,Nat.testBit_or,us,vs] using zeros false a.x b.x
    · simpa only [conj,meet,if_true,Nat.testBit_and,us,vs] using zeros true a.x b.x

def inputOf (i : Fin 25) := if i.val=0 then raws.getD 0 0 else if i.val=1 then raws.getD 1 0
  else if i.val=5 then raws.getD 2 0 else if i.val=6 then raws.getD 3 0 else if i.val=7 then raws.getD 4 0
  else if i.val=11 then raws.getD 5 0 else if i.val=12 then raws.getD 6 0 else if i.val=13 then raws.getD 7 0 else 0
def which : List Nat := [0,1,5,6,7,11,12,13]
def pattern (i : Fin 25) (p : Fin 256) : Bool :=
  let j := which.idxOf i.val
  decide (j<8) && p.val.testBit j
set_option maxRecDepth 4096 in
theorem raw_short : ∀ i : Fin 25, inputOf i < 2^256 ∧ (inputOf i=0 ∨ inputOf i∈raws) ∧
    (∀ p : Fin 256, (inputOf i).testBit p.val = pattern i p) ∧
    (∀ j : Fin 18, (inputOf i).testBit (row18.getD j.val 0)=(raw 18 i).bit ⟨j.val,by omega⟩) ∧
    (inputOf i).testBit 1=decide ((raw 18 i).x=0) := by decide +kernel

theorem beyond {v j : Nat} (h : v<2^256) (hj : 256≤j) : v.testBit j=false := by
  apply Nat.testBit_lt_two_pow
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hj)

theorem raw_related (i : Fin 25) : relate (raw 18 i) (inputOf i) := by
  obtain ⟨h,_,equ,rs,last⟩ := raw_short i
  refine ⟨fun _ => beyond h,?_,rs,last⟩
  intro p q hp ep
  rw [equ] at ep ⊢
  simp only [pattern,Bool.and_eq_true,decide_eq_true_eq] at ep ⊢
  refine ⟨ep.1,?_⟩
  have e := congrArg (fun v : Nat => v.testBit (which.idxOf i.val)) hp
  change (p.val &&& q.val).testBit _ = _ at e
  simpa only [Nat.testBit_and,ep.2,Bool.true_and] using e

theorem bot_related : relate bot 0 := by
  refine ⟨by simp,?_,?_,?_⟩
  · intro p q _ h; simp at h
  · decide
  · decide

set_option maxRecDepth 4096 in
theorem extremes : ∀ p : Fin 256, if goal.testBit p.val then
    ∃ i : Fin 18, (target 18).bit ⟨i.val,by omega⟩=true ∧ leBits (row18.getD i.val 0) p.val
  else ∃ i : Fin 18, (target 18).bit ⟨i.val,by omega⟩=false ∧ leBits p.val (row18.getD i.val 0) := by
  unfold leBits
  decide +kernel
theorem row_lt : ∀ i : Fin 18, row18.getD i.val 0 < 256 := by decide

theorem output_eq {v : Nat} (h : relate (target 18) v) : v=goal := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases small : j<256
  · let p : Fin 256 := ⟨j,small⟩
    have ex := extremes p
    change v.testBit p.val=goal.testBit p.val
    cases e : goal.testBit p.val
    · simp only [e,Bool.false_eq_true,if_false] at ex
      obtain ⟨i,hi,le⟩ := ex
      have zero : v.testBit (row18.getD i.val 0)=false := (h.2.2.1 i).trans hi
      cases z : v.testBit p.val
      · rfl
      · have one := h.2.1 p ⟨_,row_lt i⟩ le z
        exact one.symm.trans zero
    · simp only [e,if_true] at ex
      obtain ⟨i,hi,le⟩ := ex
      exact h.2.1 ⟨_,row_lt i⟩ p le ((h.2.2.1 i).trans hi)
  · rw [h.1 _ (by omega),beyond (v:=goal) (by decide) (by omega)]

theorem junction_real {u v : Nat} {a b : W} (ru : relate a u) (rv : relate b v)
    (d : Bool) (h : junction d (view a) (view b)=true) : d=true ∧ collision u v=true := by
  simp only [junction,bit0,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨op,p⟩,q⟩,x⟩,y⟩ := h
  refine ⟨op,?_⟩
  have h0 : u.testBit 17=true := (ru.2.2.1 0).trans p
  have h1 : v.testBit 17=true := (rv.2.2.1 0).trans q
  have xu : u.testBit 1=false := ru.2.2.2.trans x
  have xv : v.testBit 1=false := rv.2.2.2.trans y
  apply List.any_eq_true.mpr
  exact ⟨(17,1,16),by decide,by simp [h0,h1,xu,xv]⟩

inductive Flagged (g : Nat) : Bool → Nat → Set Nat → Prop
  | out {n S} (h : g∈S) : Flagged g true n S
  | gate {seen n S a b} (d : Bool) (ha : a∈S) (hb : b∈S)
      (tail : Flagged g (seen || (d && collision a b)) n (insert (conj d a b) S)) : Flagged g seen (n+1) S

theorem lift_flag {n S} (run : Paid17719.Reach meet (target 18) n S) {seen : Bool} {A : Set Nat}
    (avail : ∀ w∈S, ∃ v∈A, relate w v) (mark : ∀ w∈S, high w → seen=true) :
    Flagged goal seen n A := by
  induction run generalizing seen A with
  | out h =>
    obtain ⟨v,hv,rv⟩ := avail _ h
    obtain rfl := output_eq rv
    have e := mark _ h (by decide)
    subst seen
    exact .out hv
  | @gate n S a b d ha hb _ ih =>
    obtain ⟨u,hu,ru⟩ := avail _ ha
    obtain ⟨v,hv,rv⟩ := avail _ hb
    apply Flagged.gate d hu hv
    apply ih
    · intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl|old
      · exact ⟨_,Set.mem_insert _ _,relate_combine d ru rv⟩
      · obtain ⟨v,hm,hrel⟩ := avail _ old
        exact ⟨v,Set.mem_insert_of_mem _ hm,hrel⟩
    · intro w hw h
      rw [Bool.or_eq_true]
      rcases Set.mem_insert_iff.mp hw with rfl|old
      · rcases first_high d a b h with x|y|j
        · exact Or.inl (mark _ ha x)
        · exact Or.inl (mark _ hb y)
        · exact Or.inr (Bool.and_eq_true_iff.mpr (junction_real ru rv d j))
      · exact Or.inl (mark _ old h)

theorem flagged_core {n} (h : Paid17719.Reach meet (target 18) n (bank 18)) :
    Flagged goal false n {v | v=0 ∨ v∈raws} := by
  apply lift_flag h
  · intro w hw
    rcases hw with rfl|⟨j,rfl⟩
    · exact ⟨0,Or.inl rfl,bot_related⟩
    · exact ⟨inputOf j,(raw_short j).2.1,raw_related j⟩
  · intro w hw hi
    rcases hw with rfl|⟨j,rfl⟩
    · exact False.elim ((by decide : ¬high bot) hi)
    · exact False.elim ((by decide : ∀ i : Fin 25, ¬high (raw 18 i)) j hi)
end PEqualNP.Outside.L_meta_18187.FullChart
