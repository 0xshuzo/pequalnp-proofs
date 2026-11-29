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

end PEqualNP.Outside.L_meta_18187.Graded
namespace PEqualNP.Outside.L_meta_18187.Ordinary
namespace MonoRun
def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

end MonoRun
namespace MonoBar
open MonoRun

abbrev NatRun (y : Nat) := Run id (· &&& ·) (· ||| ·) y
def lo (k : Nat) := 2^k-1
def goal (k : Nat) := lo k <<< k
def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem bits_le {y t ws} (run : NatRun y t ws) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction run using Run.fold with
  | done => exact hw _ (by simp)
  | perm p _ ih => exact ih (fun a ha => hw a (p.mem_iff.mp ha))
  | @one s a r neg save _ ih =>
    apply ih
    intro w h
    have mem : w = a ∨ w ∈ r := by cases neg <;> cases save <;> simp_all [kept]
    exact hw w (List.mem_cons.mpr mem)
  | @two s a b r c ka kb _ ih =>
    apply ih
    intro w h
    rcases List.mem_cons.mp h with eq | tail
    · subst w
      have aa := hw a List.mem_cons_self
      have bb := hw b (List.mem_cons_of_mem _ List.mem_cons_self)
      cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.testBit_or,Nat.testBit_and] <;>
        first | exact Bool.or_le_or aa bb | exact Bool.and_le_and aa bb | grind
    · apply hw
      cases ka <;> cases kb <;> simp_all [kept] <;> tauto

theorem required_up {k s ws} (h : NatRun (goal k) s ws) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def nextAux (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && (f 0 (a::ra) || (slack ≥ 2 && f 0 (a::a::ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f 0 (w :: r) || (slack ≥ 1 && (f 0 (w :: a :: r) || f 0 (w :: b :: r))) ||
            (slack ≥ 2 && f 0 (w :: a :: b :: r)))
def next (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool := nextAux slack ws (fun _ => f)
theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (goal k) s ((if neg then id a else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (goal k) s ys → f t ys = true) :
    nextAux (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩

  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  simp only [id_eq,ite_self] at ht
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (goal k) s ys → f t ys = true) :
    nextAux (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (goal k) s ys → f t ys = true) :
    nextAux (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (goal k) s ys → f t ys = true) →
      nextAux (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat) : Nat → Nat → Bool
  | 0,i => !(S 0 i == [goal k])
  | s+1,i =>
    let ws := S (s+1) i
    !(next (s+2-ws.length) ws fun zs => (covUp k zs &&& lo k == lo k) && !(found S N idx s zs))

theorem bar_sound {k S N idx} {s i : Nat} (hb : bar k S N idx s i = true)
    (h : NatRun (goal k) s (S s i)) : ∃ q<s, ∃ j<N q, NatRun (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar,zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) := (covUp k zs &&& lo k == lo k) && !(found S N idx s zs)
    have hF (tag : Nat) (zs) (hz : NatRun (goal k) s zs) : F tag zs = true := by
      simp only [F,required_up hz,beq_self_eq_true,Bool.true_and,found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p hz)
    have hnxt := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(nextAux _ _ F) = true at hb
    rw [hnxt] at hb
    contradiction

theorem bar_all {k S N idx} {cap : Nat}
    (hc : ∀ s≤cap, ∀ i<N s, bar k S N idx s i = true) :
    ∀ s≤cap, ∀ i<N s, ¬NatRun (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi run
    obtain ⟨q,hq,j,hj,hr⟩ := bar_sound (hc _ hs _ hi) run
    exact ih q hq (by omega) j hj hr
end MonoBar

namespace MonoBar
open MonoRun
def symfound (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat) (orient : Nat → List Nat → List Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && (orient s zs).isPerm (S s (idx s zs))

def symbar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat) (orient : Nat → List Nat → List Nat) : Nat → Nat → Bool
  | 0,i => !(S 0 i == [goal k])
  | s+1,i =>
    let ws := S (s+1) i
    !(next (s+2-ws.length) ws fun zs => (covUp k zs &&& lo k == lo k) && !(symfound S N idx orient s zs))

theorem symbar_sound {k S N idx orient} {s i : Nat} (hr : ∀ q zs, NatRun (goal k) q zs → NatRun (goal k) q (orient q zs))
    (hb : symbar k S N idx orient s i = true)
    (h : NatRun (goal k) s (S s i)) : ∃ q<s, ∃ j<N q, NatRun (goal k) q (S q j) := by
  cases s with
  | zero => simp [symbar,zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) := (covUp k zs &&& lo k == lo k) && !(symfound S N idx orient s zs)
    have hF (tag : Nat) (zs) (hz : NatRun (goal k) s zs) : F tag zs = true := by
      simp only [F,required_up hz,beq_self_eq_true,Bool.true_and,symfound]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr s zs hz))
    have hnxt := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(nextAux _ _ F) = true at hb
    rw [hnxt] at hb
    contradiction

theorem symbar_all {k S N idx orient} {cap : Nat}
    (hr : ∀ q zs, NatRun (goal k) q zs → NatRun (goal k) q (orient q zs))
    (hc : ∀ s≤cap, ∀ i<N s, symbar k S N idx orient s i = true) :
    ∀ s≤cap, ∀ i<N s, ¬NatRun (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi run
    obtain ⟨q,hq,j,hj,hr⟩ := symbar_sound hr (hc _ hs _ hi) run
    exact ih q hq (by omega) j hj hr
end MonoBar
namespace MonoSymm

def blend (pairs : List (ℕ × ℕ)) (w : ℕ) := pairs.foldr
  (fun p rest => (if w.testBit p.1 then p.2 else 0) ||| rest) 0

theorem bit (pairs : List (ℕ × ℕ)) (w i : ℕ) :
    (blend pairs w).testBit i = true ↔
      ∃ p ∈ pairs, w.testBit p.1 = true ∧ p.2.testBit i = true := by
  induction pairs with
  | nil => simp [blend]
  | cons p tail ih =>
    change (((if w.testBit p.1 then p.2 else 0) ||| blend tail w).testBit i = true) ↔ _
    cases h : w.testBit p.1 <;> simp [ih,h]

theorem unique (pairs : List (ℕ × ℕ))
    (sep : pairs.Pairwise (fun a b => a.2 &&& b.2 = 0)) (i : ℕ) :
    ∀ a ∈ pairs, ∀ b ∈ pairs, a.2.testBit i = true → b.2.testBit i = true → a=b := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sep
    have dis (q) (hq : q∈ps) (hp : p.2.testBit i=true) (h : q.2.testBit i=true) : False := by
      have e := congrArg (fun w : ℕ => w.testBit i) (head q hq)
      simp [Nat.testBit_and,hp,h] at e
    intro a ha b hb h₁ h₂
    rcases List.mem_cons.mp ha with h|ha'
    · subst a
      rcases List.mem_cons.mp hb with h|hb'
      · exact h.symm
      · exact (dis _ hb' h₁ h₂).elim
    · rcases List.mem_cons.mp hb with h|hb'
      · subst b
        exact (dis _ ha' h₂ h₁).elim
      · exact ih tail _ ha' _ hb' h₁ h₂

theorem join (pairs : List (ℕ × ℕ)) (a b : ℕ) :
    blend pairs (a ||| b) = blend pairs a ||| blend pairs b := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_or,Bool.or_eq_true,bit]
  aesop

theorem meet (pairs : List (ℕ × ℕ)) (sep : pairs.Pairwise (fun a b => a.2 &&& b.2 = 0))
    (a b : ℕ) : blend pairs (a &&& b) = blend pairs a &&& blend pairs b := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_and,Bool.and_eq_true,bit]
  constructor
  · rintro ⟨p,mem,⟨ha,hb⟩,yes⟩
    exact ⟨⟨p,mem,ha,yes⟩,⟨p,mem,hb,yes⟩⟩
  · rintro ⟨⟨p,hp,ha,pm⟩,⟨q,hq,hb,qm⟩⟩
    obtain rfl := unique pairs sep i p hp q hq pm qm
    exact ⟨p,hp,⟨ha,hb⟩,pm⟩

theorem relabelOK {k s : ℕ} {ws : List ℕ} (pairs : List (ℕ × ℕ))
    (sep : pairs.Pairwise (fun a b => a.2 &&& b.2 = 0)) (fix : blend pairs (MonoBar.goal k) = MonoBar.goal k)
    (run : MonoBar.NatRun (MonoBar.goal k) s ws) : MonoBar.NatRun (MonoBar.goal k) s (ws.map (blend pairs)) := by
  have h := run.map (inv' := id) (blend pairs) (by intro a; rfl) (meet pairs sep) (join pairs)
  rw [fix] at h
  exact h
end MonoSymm
namespace OrbitTheta
def k : Nat := 81
def cap : Nat := 11
def rows : List Nat := [15,24,38,69,100,131,162,193,240,15,24,38,69,100,131,162,193,240,15,24,38,69,100,131,162,193,240,15,24,38,69,100,131,162,193,240,15,24,38,69,100,131,162,193,240,15,24,38,69,100,131,162,193,240,15,24,38,69,100,131,162,193,240,15,24,38,69,100,131,162,193,240,15,24,38,69,100,131,162,193,240,17,17,17,17,17,17,17,17,17,33,33,33,33,33,33,33,33,33,18,18,18,18,18,18,18,18,18,66,66,66,66,66,66,66,66,66,20,20,20,20,20,20,20,20,20,132,132,132,132,132,132,132,132,132,40,40,40,40,40,40,40,40,40,72,72,72,72,72,72,72,72,72,136,136,136,136,136,136,136,136,136]
def xs : List Nat := [((0x7fffea954 <<< 64) ||| 0xaa552a954aa552a9),((0x1ffff800006532 <<< 64) ||| 0x994ca6532994ca65),((((127 <<< 64) ||| 0xffe0000000001d0e) <<< 64) ||| 0x8743a1d0e8743a1d),((((0x3ffffff80 <<< 64) ||| 769) <<< 64) ||| 0x80c06030180c0603),((0x3fe00ff803ff0281 <<< 64) ||| 0x40a05028140a0502),((((0xff80 <<< 64) ||| 0x7fc0154aa) <<< 64) ||| 0x552a954aa552a954),((((0x1ff0000 <<< 64) ||| 0x1ff000000198cc) <<< 64) ||| 0x6633198cc6633198),((((0x3fe00007f <<< 64) ||| 0xc00000000001e0f0) <<< 64) ||| 0x783c1e0f0783c1e0)]
private def sigPackb0 (i : Nat) : List Nat := (if i < 80 then (if i < 40 then [0x400008000600,0x3840300016c1e0,0x245e0000501eed,0x243e018874641d,0x6a92bd582f02,0x3820398782c5f4,0x9d75f000c2fab,0x165773ab03,0x26be2e1aac8754,0x351f8f807c87fd,0xe01df800c2b02,0x3900364663c1e3,0x341e04ee680002,0x1139819af6601d,0x386034c6611598,0x3880392780661d,0x1199891fa48400,0x247e0b178251e0,0x3a0035c67751e0,0x39867e155cab02,0x15198235500000,0x351980180661fd,0x2600001a200609,0x409c46600a00,0x2a0005aa40ea9,0xe55d25550787d,0x171981e0740201,0x1701d010040288,0x209f0783919b,0x3b02060000414,0x117b939074af02,0x1601d4ec0919fd,0x3b6700c018554,0x117981c0746b02,0x3af57e000e4be0,0x681d061941000,0xafff21aa46a1d,0x259e065660e554,0x38a0398f8259e5,0x85541fbf40202] else [0xc5542fddc9ffd,0x241e46ff792b02,0x3d5fce001e6b02,0x6ab000540004,0x6b1f0ffbc1a65,0x11198295508000,0x241f4907c11b98,0x3b15528554,0x1d00070000d,0x80001af406ad,0x2b070ac0c1e65,0xfd7d0ac582b12,0x241e24400106a9,0x3aa03e005e6be0,0x6b9004400018,0x140001ee407a9,0x2800061101531,0x601f0e1942b82,0x607d18174603d,0x85552080066a9,0x85dc21750855c,0x986523d508600,0x139984ce610000,0x241e1655518000,0x26fe297fb641e5,0x2e5f4b1fd2c000,0x38000dc66359e0,0x3a203e7bbf9803,0x3e1e3f400faf03,0x11000240007,0x55000d40016,0x7800180005c,0xa000220007d,0x105004040100,0x1310045c0115,0x1fd00600015d,0x20b008200205,0x229008600214,0x2a800a240280,0x31000c0802a9]) else (if i < 120 then [0x38000c740319,0x40200e600388,0x408010140404,0x429010600415,0x488011500435,0x4a9012700489,0x608014640503,0x68901a000629,0x71001bf406a8,0x7f901ef407ab,0xa020280407fd,0xb0002b800a0d,0xe44034840c00,0xee903ab40eab,0x14cc03ea40eed,0x16e905ae416ad,0x17b905ea416ed,0x1eef071941875,0x1ffd07fb41efd,0x2b000a8082000,0x2b170ac3c2b06,0x2b520ac7c2b1e,0x2f030baa42b56,0x2f160bc482f0b,0x2fbb0bebc2f8a,0x3f020fbb42fbf,0x5185140003f67,0x600017bb45865,0x780019000601d,0x860220c047fff,0x875521af486ab,0x880021ffc875d,0x8d55224048846,0x8d75235d08d56,0x9c6525ff48ffd,0x9d7d275dc9d54,0x9f7527bb49dfd,0xab122ac0ca754,0xaf572b550ab16,0xafab2bd7caf5e] else [0xbb672bf78afd6,0xbfff2fd58bd75,0xf87d3bd7cdd75,0x1119a3fff4ff7f,0x13fbb44675119c,0x197dc5e0757000,0x1af566ac099ffd,0x1ffdf7dff5bfff,0x24400908022b02,0x25be5957824de0,0x262009800a5de5,0x265fd9978263fd,0x269e099ff667e9,0x2c7e0b0f826feb,0x2c9e0b1ff6c7e9,0x2ddf5b6796d1e0,0x2e5fdb87f6e1e0,0x35000bbfdaebe2,0x359f8d57e353f8,0x38103e008f71f8,0x38c03e1d5f8113,0x3959be500f939b,0x3a803e719f9a67,0x3afabeac5fab07,0x3bfdfefddfafff,0x3c5e3f0f8fc000,0x3d1e3f4783c7eb,0x3e01df8003d1f8,0xffbffebe3]))
private def sigPack (i : Nat) : Nat := (sigPackb0 i).getD (i % 40) 0
private def sig (i : Nat) := (sigPack (i/3) >>> (18*(i % 3))) &&& 262143

private def nibb0 (i : Nat) : List Nat := [0,511,0x3fe00,0x3ffff,0x7fc0000,0x7fc01ff,0x7fffe00,0x7ffffff,0xff8000000,0xff80001ff,0xff803fe00,0xff803ffff,0xffffc0000,0xffffc01ff,0xffffffe00,0xfffffffff]
private def nib (i : Nat) : Nat := (nibb0 i).getD (i % 40) 0

private def wire (j : Nat) : Nat :=
  let w := sig j
  let p := w >>> 9
  ((w &&& 511) * ((256 <<< 64) ||| 0x8040201008040201)) |||
    ((nib (p % 16) ||| (nib (p/16 % 16) <<< 36) ||| (nib (p/256 % 16) <<< 72)) <<< 81)
private def extras : Nat → Nat → List Nat
  | 0,_ => []
  | fuel+1,n => if n=0 then [] else
    let v := n % 64
    if v=0 then wire (62+((n/64) % 512)) :: extras fuel (n >>> 15)
    else wire (v-1) :: extras fuel (n/64)
private def primary : Nat → List Nat → List Nat
  | _,[] => []
  | n,x::t => if n % 2=1 then x :: primary (n/2) t else primary (n/2) t
private def wh (w : Nat) := (w % 2305843009213693951+317)^3 % 2305843009213693951+1
private def sumHash : List Nat → Nat
  | [] => 0
  | x::t => wh x + sumHash t
private def slot (h d n : Nat) := if d % 2=1 then d/2 else (h*((d/2)*12345+187) % 4294967291) % n
private def st5b0 (i : Nat) : List Nat := [0x5f0073,0x47800d01e31,0x360034079421,0x10801e39,0x37000301431,0x37005001451,0x8902033,0x1100044039,0x18800802013,0x3300440044019,0x2740220039,0x45801103731,0x8b01000044091,0x1103739,0x18800302013]
private def st5 (i : Nat) : Nat := (st5b0 i).getD (i % 40) 0

private def ds5Packb0 (i : Nat) : List Nat := [0x1270188310110f80,2824]
private def ds5Pack (i : Nat) : Nat := (ds5Packb0 i).getD (i % 40) 0
private def ds5 (i : Nat) := (ds5Pack (i/9) >>> (7*(i % 9))) &&& 127

private def os5Packb0 (i : Nat) : List Nat := [0x62c855925963b877,0x60eb8bc478e31269,0x729434a13643d216,0x102249981a035bb2,131]
private def os5Pack (i : Nat) : Nat := (os5Packb0 i).getD (i % 40) 0
private def os5 (i : Nat) := (os5Pack (i/8) >>> (8*(i % 8))) &&& 255

private def st6b0 (i : Nat) : List Nat := (if i < 40 then [0x3444f,0x1015e,0x81173,0x1807b,0x301437,0x150373b,0x200372f,0x12020b3,0x2fa005c073,0x1700d4f,0x5d4077,0x170015e,0x3502073,0x52807b,0xc014e3,0xc60184067,0x8a001d6,0x17902437,0x8f01e37,0x1440a53,0xa5440352,0x1440d47,0x1440156,0x2780250294b,0x1280080292b,0x81802601e39,0x94040a4b,0x80800d01e39,0xff0178f,0x6c05c18e,0x1400a5453,0xc0a5433,0x1070105b,0x81000d01e39,0x3881e33,0x1a001101e39,0x6805c19c,0x48081e33,0x19801101e39,0x8702073] else (if i < 80 then [0x48081033,0x2800400294b,0x2000030292b,0x540dc739,0xd4a5b,0xd4d4f,0x3809e417,0xd18447,0x232891b,0x2b3440f,0xd2844b,0x2334a8b,0xd1014e,0xb1035a,0x232c39a,0x200272f,0x1530015e,0x2d10156,0x9c01011e,0x2e1015a,0x2e8c19a,0x233440f,0x231011e,0x2000080282b,0x10001803b,0x1280080282b,0x213444b,0x2384d8b,0x211015a,0x238419a,0x3a1014e,0xc0a1433,0x19801103339,0x2000030282b,0x94081163,0x48081133,0x602073,0x112001803b,0x2c81133,0x602c3b] else [0x603973,0xb20b3,0x601473,0x3518256,0x3a841ca,0x24001803b,0xc000c03b,0xe801c002ca,0x740d425a,0x380de417,0x3528653,0xc8028693,0x2000de417,0x540de433,0x19001d00693,0x800de427,0x128012020a3,0x3534647,0x19001d0351b,0x19001c0350f,0x16200660044039,0x11b00660044059,0x1000150372b,0x32003a007008b,0x700d414e,0xd415e,0xb1801202033,0x18801202093,0xe801c001ca,0x57c03f,0x35b4156,0x4e40bb,0x302037]))
private def st6 (i : Nat) : Nat := (st6b0 i).getD (i % 40) 0

private def ds6Packb0 (i : Nat) : List Nat := [0x9c24008000a000,0x81e0300a0d402,0x80780401860,0xd895000600380e,0xb8280208c04016,0x83240200000,0x18220600e12000,0x6180c34c2e088cd,0xc802364000f008,0x28324944c01006,0x8061789422822,0x86b4400218b,0xd004062077bc02,0x20060b0000a800,0x83600020de18912,64]
private def ds6Pack (i : Nat) : Nat := (ds6Packb0 i).getD (i % 40) 0
private def ds6 (i : Nat) := (ds6Pack (i/6) >>> (10*(i % 6))) &&& 1023

private def os6Packb0 (i : Nat) : List Nat := (if i < 40 then [0x1b46c2cc2338a9,0x1a30e6de150af7,0x2b8ced06e80400,0x5312b2ec341390,0x340529b84135fa,0xa3ae265193642,0x4627ad816f3a70,0x6008051c08646,0x27204094c091eb,0x1733f258660236,0x5a676d35ad0310,0x636a0785f7abe6,0x100860702232e2,0x210a948880b0e0,0x4193439a175214,0x12270146605cd2,0x130b6db8350409,0xf19e6c1a5aab0,0x317987acd786a3,0x2662c7b2ae46da,0x1c6d20282b1a40,0x206482d8011b86,0x414e6d40f13a7,0x4669c78584c70b,0x150a8cdc968280,0x10a90509b13890,0x5348ae98a89e03,0x691ae0b1911a32,0x11662b5eec075,0x4f5287a1a1b0b0,0x34778cc800b933,0x7097a1608799f0,0x56978201e4d806,0x530165b1818697,0x696aab7e0e9692,0x413aa75c878515,0x3fba8e16404bf9,0x682eade8ea201,0x4c686f2cd6b072,0x5855332438652] else [0x3011b2e81c0c99,0x3969b0b02b59e9,0x420a4650025e87,0x59a72f79a2b252,0x6546013403bc7b,0x4420019dcd3043,0x45032d841a3124,0x5593a1898a0cf0,0x1515069563c962,0xe92a74a4a4833,0x5800922194c86a,0x1112f260c286c7,0x3369cb28ec95b1,0x29b5ecf8034989,0x210c3])
private def os6Pack (i : Nat) : Nat := (os6Packb0 i).getD (i % 40) 0
private def os6 (i : Nat) := (os6Pack (i/5) >>> (11*(i % 5))) &&& 2047

private def st7b0 (i : Nat) : List Nat := (if i < 240 then (if i < 120 then (if i < 40 then [255,1151,4479,3199,4855,2431,1783,510,0x5c07f,0xd407f,0xa007f,0xd80f7,0x300ef,0x51077,0x40adb,0xa54f3,0x5c1de,0x140fe,0x100fe,0x80fe,0x1035f,0x9e63f,0x8c43f,0x64bdb,0x30b7b,0xa8bbb,0x48bf3,0x641de,0xa1b7b,0xcef3f,0xe5177,0x182f6,0xb1dbb,0xa8c3f,0x48c77,0xc42de,0x24677,0xac93f,0x2897b,0xacabb] else (if i < 80 then [0x286f3,0x341ee,0x346e7,0xb81fa,0xd817e,0xb41f6,0x357f,0x367f,0x2df7,0xe2279d33,0x2489e37,0x2240a5b,0x2240d4f,0x224015e,0x2017de,0x31c0fe,0x3240fe,0x80273f,0x170233f,0x3500b7b,0x12100bdb,0x7d00bbb,0x8d00bf3,0x5c00300eb,0x170035f,0x1701d77,0x170263f,0x9800b80bb,0x5c00a007b,0x6c00b80f3,0x70116f,0x21407f,0x7024f5,0x7a001de,0x3501d7b,0x7e01dbb,0x2a001f803f,0x9800a003f,0x11a00d4077,0x7d01dbb] else [0x6c00a0077,0x6c001ee,0x16e00ee7,0x7f001de,0x8a003d7,0xc2003006f,0xc01deb,0xc600300e7,0x18407f,0x18c0f7,0x4201477,0x38014f3,0x3b40ef,0x42001de,0x3b00ef,0x3280fe,0x3f79437,0x102895b,0x103494f,0x5e8091e37,0x8501477,0x3879437,0x1440357,0x2951073,0x2979473,0x2679437,0x17182d6,0x3f51037,0x10286d3,0x17286d3,0x17346c7,0x2b40a9b,0x172895b,0x173494f,0x3240a5b,0x3240d4f,0x2c05c39e,0x1b40a5b,0xf00fe99b,0xf00a54d3])) else (if i < 160 then [0x690179f,0x2b0171c39c,0x6c05c38f,0x3fa54b3,0x210040d4f,0x17341ce,0x1b40d4f,0x6805c39d,0x231c39e,0x71035e,0x6800340e1e39,0x6a0179f,0x324015e,0x4010de,0x190045f,0x190239f,0x31029db,0xa60f3,0x1b4015e,0x364015e,0x13b001de,0x2d5c1d6,0x365c15e,0x2e401da,0x2e5c1da,0x81077,0xb90db,0x4e00140be,0xd600140fc,0x4d01477,0x7003fbb,0x70014f3,0x77001de,0x3200fe,0x6d001ee,0x5b039e7,0x164028f3,0x4100477,0x18006f6,0x18031de] else (if i < 200 then [0xc089d37,0x2275173,0x2c89db3,0x133844f,0x30223f,0x1400bfa,0x402efa,0x202df6,0x202efa,0xc00beb,0x9e33f,0xf8bdb,0xbcb7b,0xccbbb,0xc0bf3,0xd435f,0x610357,0x2b1031f,0xa1035b,0x232839b,0x3444f,0x3445f,0xd1034f,0x40c25e,0x18477,0xac43f,0x2c97b,0xacbbb,0x2c6f3,0x400bfa,0x2c1fa,0x8c00240fc,0xfe73f,0x50477,0xfc43f,0x3c00bdb,0xfcbbb,0x50bf3,0x2d001fa,0xae73f] else [0x55c07f,0x90477,0xe00bdb,0xd0b7b,0x90bf3,0x279962f,0x1015e,0xe1015e,0x1015f,0x1017e,0x22001de,0x1350273f,0x9c17e,0xce73f,0x54807f,0x48477,0xa843f,0x2c47b,0x8cbbb,0xb273f,0x56807f,0xe4477,0xb043f,0x4f00bdb,0x800bbb,0xaa73f,0x55807f,0xc0477,0xcc43f,0x9cb7b,0x4a00bdb,0x44b7b,0xb0bbb,0xe4bf3,0xa024f5,0x900bfa,0x8c1de,0x231031f,0x233841f,0x2780080289b]))) else (if i < 360 then (if i < 280 then [0x238443b,0x3a8c42f,0x192c1da,0x200a1b3b,0xbc01035e,0x1930b5b,0x2a64b9b,0x1948bd3,0x211035b,0x238439b,0x3a1034f,0xb182f2,0x8409e63b,0x2a30b3b,0x1230b73,0x2384e9b,0x2a48bb3,0xf409e62f,0x312c2da,0xcd13f,0xa913f,0x49177,0xbec3f,0xbea3f,0xe4c77,0xc0c77,0x2e641da,0x19341ce,0x366415e,0x81173,0x400287b,0x2d641d6,0xb99db,0xa14f3,0x330333f,0x81177,0x4019de,0x44a7b,0xa06f3,0xccabb] else (if i < 320 then [0x53007f,0xad13f,0x44677,0x4417e,0x5019de,0x1d59173,0x240075173,0x1807b,0x601b7b,0x60287b,0x1807f,0xa01fa,0x6f0117b,0x2019de,0xa117b,0x21033bb,0xe68f3,0x8517b,0xce8bb,0xa12f3,0xce1bb,0x64adb,0xd333f,0x51177,0x811f3,0x193015e,0x19481d6,0x2d642d6,0x2c7513b,0x2a64c1f,0x33c2f37,0x3975173,0x79002de,0x19483d6,0x19182d6,0x3017e,0x481f6,0xb42f6,0x281fa,0x2417e] else [0x181f6,0xd282ea,0xa2427a,0xa182f2,0xd182e6,0x3a843cb,0xc18276,0x918276,0x31182d6,0x74003de,0x30a7b,0xa8abb,0x48af3,0x846f3,0x48de7,0xa893f,0x30677,0x48977,0x4a00adb,0x854f3,0xf8adb,0xd2c3f,0xd2a3f,0x50c77,0xf81de,0x502abe,0xbc17e,0xb0abb,0xbca7b,0x921f3,0xbeb3f,0x51407f,0x90c77,0x2c756b3,0x21381da,0x841fa,0x6f02cbb,0x21001fa,0x84c7b,0x852f3])) else (if i < 440 then (if i < 400 then [0xaa1bb,0x2102cbb,0xe61f3,0xb21bb,0xbe17b,0xc21f3,0x1280b1d9b,0x2a48c37,0x39b1db3,0x313025e,0x5a00f7,0xe4af3,0xc0de7,0xc0af3,0xe4977,0xc0977,0xc01f6,0xe81ee,0x3d001ee,0x2012f6,0xe92e7,0xeb0e7,0x31482d6,0x79001de,0x740c42da,0x700c42ce,0x35c425e,0x50c07f,0x4081b73,0x101d6d663,0x292000407b,0x1020f3,0x400afa,0x7203fbb,0xff43f,0x50977,0xd2b3f,0x3c00adb,0xfcabb,0x50af3] else [0x1360343f,0x7103fbb,0x26001fa,0x51807f,0x90977,0xd0a7b,0x90af3,0x502bbe,0xe001de,0xd017e,0xd281ea,0x2b24637,0xa24673,0x2b286b3,0xd24667,0x2b2893b,0x2b3492f,0xd2416e,0x301437,0x5001477,0x2e341ea,0x363416e,0x2d341e6,0xd4677,0x1d006f3,0xb4de7,0x400dee,0x4e01477,0x72014f3,0x5a80f7,0x90de7,0x500dee,0x1b001ee,0x3f01477,0x71014f3,0x13006f6,0x901f6,0x200dee,0x2006f6,0x30143f]) else (if i < 480 then [0x10006f6,0x3518357,0xd181e6,0x51007f,0xe26756a3,0xe373f,0xf020f3,0x78001de,0x3180fe,0x76001de,0x1600b81f8,0x150373b,0x150373f,0x36b817a,0x9c0b81ba,0x200372f,0x200373f,0x2eb41f2,0xe600c40db,0x73020f3,0x2180d815e,0x9c0d813e,0x12020b3,0x4000540bb,0x36b4176,0x31020f3,0x1a001fc,0x31b41d6,0xc41de,0x13031de,0x5f001be,0x10031de,0xc075437,0x540f373b,0x800f372f,0x206d173,0x48081bb3,0x6b001fc,0xde63f,0x320353f] else [0xdae7b,0x2702ebb,0xbadf3,0x15026bb,0x270363f,0xdad77,0x1c001ee]))))
private def st7 (i : Nat) : Nat := (st7b0 i).getD (i % 40) 0

private def ds7Packb0 (i : Nat) : List Nat := (if i < 40 then [0x7305803304000c,0x201a016002000,0x20060eb00e00e,0x200020040cc000,0xa0ef000,0x3400a03600000a,0x401401800611f,0x200000e147000,0x3801a000000000,0xb000c000002000,0x600416d002,0xc0101bf01819f,0x22000014074,0x21d503e022004,0x1804608e042006,0x28b00602825b231,0x2bf056004002006,0x602c03c,0xbc00000e,0x620ce2f92c3004,0x40020060ec04a,0x200000a321002,0x35d35b00e01c359,0x3b300438d361000,0x8e00207841b004,0xa002008000002,0xc01c00600c0f6,0x2601400242b0a6,0x28076004006002,0x28024076014000,0x800182ea072497,0x444db072012002,0x1e002006002507,0x2200e006006000,0x3e000026567555,0x4200000006806a,0x7a000020056004,0x1e02e00800410c,0x5ef01e5a901059f,0x32000000028621] else [0x4c048002623018,0x63703e020000002,0x1202665f00205e,0xcc018673078004,0xb60fe004000,0x4024000004000,0x42000000008018,0x1000408067700e,0xba01c046066000,0x1c0001ae014,0x202002000000028,0x16c0046a702c032,0x20480ea6ad048,0x7c0066b5002,0x2202603a09006e,0x1200e22e000070,0x600a0ae022056,0xa200000004c006,0x212c06c6cd044,0x1500360000306d7,0x6db250000000064,0x7600c05a00a002,0xc0a407a0006e3,0x906ef000006006,0xde04a6fd0440fe,0x75d002028098372,0x7d700003c7ab4d4,0x4601e82e80f008,0x1082f22c0bc002,0x5600e0166180a4,0])
private def ds7Pack (i : Nat) : Nat := (ds7Packb0 i).getD (i % 40) 0
private def ds7 (i : Nat) := (ds7Pack (i/5) >>> (12*(i % 5))) &&& 4095

private def os7Packb0 (i : Nat) : List Nat := (if i < 120 then (if i < 40 then [0x95832c38c39c0,0x2dc9a48e882d0,0xad8ddc8902364,0x5086fd0787283,0xb59805f1f2bc0,0xe3c5c44ac7bc0,0x2d031c39c7c60,0x609ac1d90d2a2,0x51b80d796a2c1,0xe7c11df656223,0x822300ca8aa8,0x7b01d037b5171,0x790521b6ac670,0xa7897800a51b3,0x2319cde2cfa6,0x5614dc3aa0a09,0xa90a3825a02f0,0x5104069f901d5,0xda2156c272d1,0x593324a2a1a90,0x4f077144923a6,0x64111009a0940,0x2180c647e6b20,0x24473e9a50e83,0xa366800b0694,0x618e7d9990bc6,0xe809da7236072,0xa38cc43201863,0xbcb4712d01b02,0x8c0f802fc1720,0x84089c52616e3,0x998056962e352,0x8f9814dc12339,0x37badd80d4a70,0x3d33b181c6130,0x38254f8f4524,0x14b10095a2bf0,0x52801801eb893,0x7520fc2043d89,0xba030e75975e2] else (if i < 80 then [0xd9869815a5580,0x6ad728faac7c7,0x8801dd6d848a1,0xd84361e8002b0,0xb3b59dc3a8c62,0x57807c0a21278,0xc0b1d085ce4e1,0x6b85cf8000f1,0xf20480154c640,0x833c8502629,0x1209e83923b60,0x4c22aca7a0171,0xa2b1e9f260750,0x3120c3a60074,0xd4394c2762016,0x920388122b0e9,0xd7b6018323050,0x1486e9970e1b0,0x6e9bb59126e91,0x1f0b4e8440d40,0xc3808dd6076b,0xbd4270eaa85d4,0xe45091bbc4822,0x738098e3c1d98,0xae13600c0b645,0xf100958341c88,0x65c590c506026,0x40b01e2106a0b,0x5128c93ae0310,0x8d1bdc1c8f2e4,0x7fb0dc1e81800,0x7a303ccc2d4d6,0xe091882da5c20,0xdcb6780eca1e0,0xca034c99cccd0,0x86980df1e2583,0x850aa05e0cb36,0x489bf80c43aa7,0x763dd8d4c0f07,0xda169dab2260a] else [0x54b684348234b,0x5bbe182720011,0xab00486a854b1,0xf08c3c1d51ad0,0x498d18572e0b0,0x67b1fc80b3d40,0xc00b840ae13b0,0x67b8699f0c122,0x8490c1930cc59,0x8eb05c0bf4030,0xec5c30432c7f0,0x988e64040a1c6,0x34040006c1780,0x8f800e02b1457,0xce30a00089d60,0x3291cdc9c6116,0xa0cae6940850,0x27983e6513637,0xb005047244b80,0x4210960782580,0xa9ccf80140380,0xdf2bec628a0d9,0x4480cbbeda50,0x5332ec652cde3,0x5f0872428fdb3,0x3ed5854126551,0x9397946bc1610,0xa6b90caac40a3,0xd2894e2862033,0xc102254e4e240,0x373b418f670a0,0x3bd8548346dc9,0x2a52dc6030473,0x24a35c17820e7,0x9f0b580c060c0,0xa1039414074c0,0x286b5b6439f0,0x28a3d865e65c0,0x6998d2cc19b0,0x1894dcd9b4422])) else (if i < 200 then (if i < 160 then [0xee9498d200610,0xceba3431819f1,0xe801a82244180,0xa3075d97cdcb3,0xb132083680af7,0xd59b5213ee420,0x103bec1740973,0xc18e685acd001,0xdcbc742860426,0xb45a9d9c4463,0xde12859950c0a,0x6b084da2cdbc4,0x5258500aa18d1,0xd08cb8b560166,0x730c6c006c5d0,0xa8868a41abc14,0xcf39f83b507d1,0x3302d84243e3,0xb38004da48351,0xb6b16c04a0560,0x64b0154ec77f6,0x3e82d59a052c7,0x8201c81082051,0x1e8c60d6e0e42,0x9b16e01e42ae0,0xdbdac195c4a80,0x8605962fa5070,0xa1362cd2d6590,0x624d382c6dcd0,0x908626dc449e3,0x66c7940966450,0xacf0310c6e0,0x514e69abe06d0,0xce8acc4dcc0eb,0x3709a2c0c8200,0x25028c2983dd0,0xf10dbc3473345,0x25091832e35a0,0xad11b01e728d1,0x6dad48e3a727a] else [0xad88c37c6661,0x71b4048380210,0xaaaec4ef61b32,0x4d331074008c4,0xb13d7013ac885,0xe8370cd27902,0xba97296649982,0x4c825a6a02031,0x5db15227cc6b3,0x673a0d8d04382,0x77cb98dbe3843,0x51b27c1940959,0x3b5502e62a13,0x8c9e799680117,0x613954d8d0566,0x7734d92624a56,0x14364a1106019,0x5eb3b41f4f440,0x8298401846a43,0xe96818253a3b,0x378b41ea6ea51,0xc39a042e84fd1,0x5803fdea01239,0x9c00824e77350,0x342288de0800,0x3f8e290f45750,0xc6148801c2f97,0x911e8af5c0c17,0x880886ee0b46,0x6a94082452014,0x923c750c4b4,0x330015c414581,0x1cd03c100d705,0x6d09001b74861,0xbc84191c4cac0,0x178b01482cc78,0x490c0cb3c2dd7,0x7cb0080d83c38,0x904eb0e120a23,0x6bbe902686d38]) else (if i < 240 then [0xce82bdb3eefd0,0xcb469ddd02e93,0xe8ac8d8052d67,0x1702e1810fc90,0x48a927a41c48,0xb01f9ce2cec8,0xde91a0c9880d0,0xb4ac90dce68b1,0x3c853c3894540,0x75b6c476f3ba0,0x9f88102f813a0,0x9044cdb21511,0x3c05e0aae7119,0x64438c9ab0779,0x1a494032222b1,0x8d06042b08867,0xed50406087850,0xc5c881d3180,0xa583d406c2786,0x558744ebe5dea,0xee19040bf05f6,0xc70e6109e2034,0xd0b078e2d33f0,0x2a323c0cf3490,0x880a0ce4a8039,0x6e30c00b47de8,0xb99f302bad153,0x1300ea2ec2b60,0x3a335d8343303,0x15b5add74cde7,0x3522fe6682b47,0x89228c85403f1,0xbb26e6c54b67,0x5b33dc4f7204a,0xb0102033244d2,0x191860c0f48a4,0x1382727285172,0xddb9584cc6b50,0x2381a857c03d3,0x17371432c0926] else [0x66956cdb83582,0xab8dc0d2c6801,0xf1c194c084340,0x9613b80e0cb57,0x2d321dee203f6,0x4e83d1c043410,0x139cc832a1480,0xa862c4e01072,0x2402190e28c1,0xb51f394321853,0x628864d981470,0x700839a320d10,0x79d8383ccde10,0xf1d0b01366e18,0x25e4fc2056,0x714345f26c626,0x58857606607cb,0x4ebba89720633,0xc1304507622f7,0x68b42c3042756,0x11b044b1d2322,0x484a4ce611e6,0x38818640a8203])))
private def os7Pack (i : Nat) : Nat := (os7Packb0 i).getD (i % 40) 0
private def os7 (i : Nat) := (os7Pack (i/4) >>> (13*(i % 4))) &&& 8191

private def st8b0 (i : Nat) : List Nat := (if i < 320 then (if i < 160 then (if i < 80 then (if i < 40 then [255,4095,8191,2047,1535,5119,767,7423,1023,5631,2303,3839,6399,5887,9727,0x8907f,0x11c0ff,0x1c0ff,0xe00ff,0x1480ff,0x5c3df,0xc907f,0xe80ff,0x640ff,0x1740ff,0x14c0ff,0x6d07f,0xf80ff,0x1680ff,0x3dff,0x1540ff,0x1a00ff,0x19c0ff,0x10c0ff,0x16c0ff,0x600ff,0xedaf7,0xc00ff,0x500ff,0xec0ff] else [0x1100ff,0xa80ff,0x1440ff,1151,0x280ff,0x2c2fb,4479,0xbc0ff,0x642df,0xc2fe,3199,0x3eff,0x3027f,4855,0x3aff,0x482f7,0x682fe,0x101b7f,0x1500ff,0x8c0ff,2431,0x2c0ff,0x2437f,1783,3583,0x183f7,0xc9b7f,0x240ff,0x1580ff,0x1700ff,0x1980ff,510,0x381fe,511,0x4c0ff,0x696f7,0xdc0ff,0x1640ff,0x400ff,0x1140ff]) else (if i < 120 then [0x3c47f,0x84ffb,0xe8fef,0x2200fdf,0x9cf7f,0xa0ffb,0x2100ffb,0x3d00fef,0x3c97f,0x3c6f7,0x3cafb,0x3cdef,0x39001fe,0xe00fdf,0x90ff7,0xd0f7f,0x2600ffb,0x1b00fef,0x4b001fe,0x2c001fe,0x64fdf,0x3cc7f,0x48ff7,0x3cbfb,0xf8fdf,0x44f7f,0xc0ff7,0xbcf7f,0x2d00ffb,0x7c47f,0xa1ffb,0x85ffb,0x7c97f,0x7c6f7,0x7cafb,0x29001fe,0x7c1fe,0x7d17f,0x7cc7f,0x7d2f7] else [0x7cbfb,0x58089e3f,0x8847f,0x4047f,0x420227f,0x3889e3f,0x2275077,0x14017df,0x224035f,0x1780107f,0x2689e3f,0x17e0107f,0x2c7fb,0xcc7bf,0xa87bf,0x3077f,0x487f7,0x4240ff,0x2ac0ff,0x4bc0ff,0x3040ff,0x4cc0ff,0x5d00ff,0x8c001c0fd,0x5c07f,0x3d40ff,0x5c001c0fb,0x6c002ef,0x7f003df,0xd407f,0x1e80ff,0x98001c0bf,0xa007f,0x4940ff,0x50001c07f,0x701bef,0x703cfd,0xd80f7,0x4f40ff,0x6c001c0f7])) else (if i < 240 then (if i < 200 then [0x2e007fb,0x4c007bf,0x280077f,0x36007f7,0x300ef,0x7000300ef,0x300ff,0x42003df,0x4d00ff,0x2fc0ff,0x4201b7f,0x5fc0ff,0xc007ef,0x3bc0ff,0x33c0ff,0x3cc0ff,0x34c0ff,0x7847f,0x3f80ff,0xb07bf,0x4477f,0xe47f7,0x102435f,0x51077,0x5107f,0x17183d7,0x172435f,0x324035f,0x40adb,0xb017bf,0x10283db,0xac05c39f,0x171c3de,0x17283db,0x101c3de,0xa54f3,0x5cddf,0x17343cf,0x1b4035f,0x170c2de] else [0x4097f,0x347ef,0x287fb,0xac7bf,0x2477f,0x1c6f7,0x3c0a4edb,0x78009029fa,0xc897f,0xd00e1e3f,0x3c0a50db,0x9010df,0xd0099e3f,0x15e0327f,0x1510107f,0x9029fe,0x14f01b7f,0x3540ff,0x4f00ff,0x30c0ff,0x5000ff,0x15c01b7f,0x15501b7f,0x4fc0ff,0x1900afb,0x3e40ff,0x3800ff,0x3880ff,0x19010df,0x3840ff,0x19017df,0x3e80ff,0xc0002fe,0x1c1fe,0x3600ff,0x810107f,0x3a40ff,0x9007fe,0x2f80ff,0x3f01e7f]) else (if i < 280 then [0x3a00ff,0x3780ff,0x8201e7f,0x3a80ff,0x8301b7f,0x2f40ff,0x15901b7f,0x5040ff,0x3d00ff,0x32c0ff,0x3c40ff,0x3500ff,0xd001fe,0x2680ff,0x7897f,0x4100ff,0x25007ef,0xfc7bf,0x507f7,0x3080ff,0x2679b3f,0x29756f3,0x2989df3,0x5c1de,0x17381de,0x5c1df,0x5c1fe,0x8c016f7,0x3480ff,0x140fe,0x7c00140fe,0x140ff,0x2b80ff,0x5017fe,0x3440ff,0x600107f,0x39c0ff,0x781fe,0x14007fe,0x2ec0ff] else [0x4507f,0x40c7f,0x47c0ff,0xe87ef,0x847fb,0x8c7bf,0x1c47f,0x2580ff,0x78c7f,0x4c80ff,0x142007ef,0xa07fb,0x8007bf,0x3ec0ff,0x16601af7,0x4a00ff,0x4980ff,0x24c0ff,0x5bc0ff,0x2d005fb,0xa005fe,0x4457f,0xbc57f,0xf85df,0xc05f7,0x4d0227f,0x4d0327f,0x4740ff,0x77003df,0x2e00ff,0x4d01b7f,0x4a80ff,0x2980ff,0x2c5fb,0x3057f,0x645df,0x485f7,0x8201b7f,0x3f00ff,0x26005fb]))) else (if i < 480 then (if i < 400 then (if i < 360 then [0x1b005ef,0xb005fe,0xd057f,0xe005df,0x905f7,0x1a005fd,0x27c0ff,0x2540ff,0x2880ff,0x8101b7f,0x3b80ff,0x141fe,0x2e40ff,0x285fb,0x345ef,0x2457f,0x185f7,0x2800ff,0x41016f7,0x4101af7,0x8200580f7,0x6d002ef,0x2b00ff,0x5f005bf,0x2440ff,0xc45df,0x2c40ff,0xa05fb,0x21005fb,0x3d005ef,0x5e005fe,0x9c57f,0x22005df,0x2d00ff,0x845fb,0xe85ef,0x2f005fe,0x1447f,0x4cbfb,0x653df] else [0x4cc7f,0x4d2f7,0x2d013fb,0xf93df,0x4d17f,0xbd37f,0xc13f7,0x1800bfb,0x3680ff,0x45c0ff,0x43c0ff,0x18003fe,0x4500ff,0x48c0ff,0x1801afe,0x4089df3,0x4cafb,0xec6f7,0x4c97f,0x4c6f7,0x3c089df3,0x35c0ff,0x4e0227f,0x62022f7,0x3f40ff,0x13381ee,0x686f7,0x2a01af7,0x3b682f6,0x4c1fe,0x2bc0ff,0x5c80ff,0x2c00ff,0x38c0ff,0x14006f7,0x1400afb,0x3d80ff,0x14002fe,0x2cc0ff,0x8897f]) else (if i < 440 then [0x16006f7,0x4000ff,0x26013fb,0xe013df,0xd137f,0x913f7,0x24001fe,0x100fe,0x26200100fe,0x100ff,0x2b40ff,0x5cc0ff,0x9000100fe,0x3380ff,0x3c00ff,0x2c80ff,0x3f0227f,0xec1fe,0x2a00ff,0x16001fe,0x80fe,0x5400080fe,0x80ff,0x203bfe,0x3340ff,0x3100ff,0x8917f,0x853fb,0xed2f7,0x4a40ff,0x4c47f,0x2840ff,0x88c7f,0xa13fb,0x16012f7,0x4b00ff,0x21013fb,0x22013df,0x9d37f,0x1047f] else [0x17b0047f,0x2d002fb,0x7047f,0x1035f,0x1037f,0x1540047f,0x4f008df,0x6847f,0x6047f,0x9d57f,0x8008bf,0x8d5bf,0x2047f,0x15b0047f,0x22003df,0x7447f,0x8015bf,0x9c87f,0x5447f,0x8c8bf,0x1580047f,0x22008df,0xf047f,0x9dc7f,0x9c37f,0x9e63f,0x3847f,0x60bfb,0x15d0047f,0x5847f,0x9447f,0x9ce7f,0x1027f,0x22002df,0x9c27f,0xa002fe,0x8c3df,0xc847f,0x4800ff,0x10047f])) else (if i < 560 then (if i < 520 then [0x4600ff,0xca77f,0x4b40ff,0xa03cfd,0x6c47f,0x4f80ff,0x8c43f,0x5a00280fb,0x11802c2f9,0xf447f,0x64bdb,0x2f0047f,0x192c2db,0xb0c2fa,0x30b7b,0x7b023bf,0xc2c27b,0xa8bbb,0x7b0047f,0x2a2c2bb,0x48bf3,0xe847f,0x122c2f3,0x1a2c2fa,0xa033bf,0xa03edf,0xa02f7f,0xa030f7,0xf517f,0xf4c7f,0xf52f7,0x4427f,0xf82df,0xbc27f,0xc02f7,0x4517f,0x10117f,0x641de,0x641df,0x14e0117f] else [0x648df,0x6d17f,0x23019df,0xcd5bf,0x4487f,0x7117f,0x4437f,0x44e7f,0xa18fb,0x5517f,0xcc8bf,0x870117f,0xa1b7b,0x7517f,0x6117f,0x6917f,0x5917f,0x9517f,0x900117f,0x2f002fe,0xa02fb,0x643df,0xc917f,0x641fe,0xa1b7f,0x19081de,0xcef3f,0xfb3bf,0x193025f,0xe5177,0xe517f,0x19482d7,0x1a642de,0x190c2de,0x81fe,0x64c7f,0x652f7,0x70c7f,0x712f7,0xc1fe]) else (if i < 600 then [0xa0c2fa,0xd0c2ee,0xc0c27e,0x90c27e,0x120c2f6,0x182f6,0x182fe,0x60c2f6,0x12400c2de,0x282fb,0x342ef,0x3037f,0x2427f,0x483f7,0x182f7,0x9002fe,0xa95bf,0x54c7f,0x552f7,0x2a40ff,0x3087f,0xa88bf,0x488f7,0x38c7f,0x48ef7,0x858fb,0xe98ef,0x30c7f,0xc8c7f,0x1302abf,0x14b00c7f,0xf83df,0x6cc7f,0x2300c7f,0x14700c7f,0xf88df,0x8600c7f,0xbd57f,0xb08bf,0xb15bf] else [0xbc87f,0xbce7f,0xbdc7f,0xbc37f,0x16000c7f,0xb1dbb,0x68c7f,0x60c7f,0x74c7f,0x58c7f,0x94c7f,0xf0c7f,0x842fb,0x17600c7f,0x5e002fe,0x21002fb,0x4a008df,0x100c7f,0x3400c7f,0x5e026bf,0xa8c3f,0xfaf7f,0x2a3023f,0x48c77,0x48c7f,0x1230277,0x1a3027e,0xfb0f7,0xc15f7,0xe48f7,0xc1cf7,0x3580ff,0xb002fe,0x1b002ef,0x26002fb,0xe002df,0xd027f,0xc03f7,0x902f7,0x1a002fd]))))
private def st8b1 (i : Nat) : List Nat := (if i < 760 then (if i < 680 then [0xc0ef7,0xe55f7,0x2a80ff,0xc08f7,0x492f7,0x692f7,0x10012f7,0x16c012f7,0x612f7,0x592f7,0x37012f7,0x167012f7,0xe82ef,0x169012f7,0x3d002ef,0xf12f7,0x952f7,0x1a482f6,0x1a582f6,0xc42de,0x31682de,0xc42fe,0xc42df,0x5f002bf,0x45002fe,0x1d00ff,0x4440ff,0x7097f,0x706f7,0x1c381de,0x4075b7b,0x40756f3,0x2301afe,0x701fe,0x3c80ff,0x3400ff,0x3740ff,0x4880ff,0x2940ff,0x10097f] else (if i < 720 then [0x91cf7,0xd1c7f,0x4640ff,0x1f001fe,0x2d80ff,0x28c0ff,0x4280ff,0xc0000407f,0x4400ff,0x2497f,0x900afb,0x1770097f,0x1610097f,0x6897f,0x6097f,0xd157f,0xfc8bf,0xad5bf,0x2487f,0x14d0097f,0xe003df,0x7497f,0xfd5bf,0xd087f,0x5497f,0xac8bf,0x1480097f,0xe008df,0xf097f,0xd037f,0x3897f,0x60afb,0x840097f,0x5897f,0x9497f,0xd0e7f,0x3c008df,0x340097f,0x4c00ff,0x6c97f] else [0x4b80ff,0x24677,0x34afb,0x918377,0xf497f,0xac93f,0x4c002c0fb,0x2b2433f,0x2897b,0x1c002c0df,0xa2437b,0xacabb,0xb0347f,0x2b283bb,0x286f3,0x3497f,0xa183f3,0x36002c0ef,0xb024f7,0xf46f7,0x186f7,0x341ee,0x341ef,0x16b006f7,0x915f7,0x508f7,0x546f7,0x206f7,0x903f7,0x16d006f7,0x606f7,0x554f7,0x908f7,0x386f7,0x60def,0x90ef7,0x8e006f7,0x946f7,0x341fe,0xf06f7])) else (if i < 800 then [0x586f7,0x2380ff,0xd0c1ee,0x346e7,0x346f7,0xd183e7,0x78003df,0x1a40ff,0x13003fe,0x1a003fd,0x2f00ff,0x76003df,0x10003fe,0x2dc0ff,0x15381de,0x3899dbb,0x3c0756f3,0x541fe,0x3dc0ff,0x37c0ff,0x3900ff,0x3e00ff,0x1e00100fe,0x1a80ff,0x4e0327f,0x4780ff,0x1e001fe,0x3300ff,0x3140ff,0x3f0327f,0xe01fe,0x2d40ff,0x44c0ff,0x600327f,0x4700ff,0x4e01b7f,0x4ac0ff,0x29c0ff,0x6201af7,0x49c0ff] else (if i < 840 then [0x62016f7,0x5c00ff,0x2e80ff,0x3f01b7f,0x201fe,0x2640ff,0x105008fb,0x25c0ff,0x1a008fd,0x2500ff,0xc58df,0x30001fe,0x41fe,0xb81fa,0x58001fe,0xf41fe,0xd817e,0x27001fe,0x981fe,0xb41f6,0xb41fe,0xf01fe,0x601fe,0x581fe,0x941fe,0x2e381fa,0xe341ee,0x19381de,0x3b001fe,0x34004c0fd,0x363817e,0x3e001fe,0x2d381f6,0x16381ee,0x2a001fe,0x37031df,0x357f,0x1600ff,0xb81fb,0x367f] else [0x4680ff,0xd817f,0x2df7,0x700ff,0xb41f7,0x681fe,0xd5a7f,0xd8e7f,0xb4ef7,0x400efe,0x3700ff,0x36c0ff,0x4340ff,0x4580ff,0x4900ff,0x1301afe,0x500efe,0x5026fe,0x1a58ee7,0x42c0ff,0x16501af7,0x3c58ee7,0x4480ff,0x400696f6,0x1001afe,0x200efe,0x4300ff,0x4540ff,0x3640ff,0x2780ff,0x2016fe,0x1000bfb,0x4380ff])))
private def st8 (i : Nat) : Nat := ((if i < 640 then st8b0 i else st8b1 i)).getD (i % 40) 0

private def ds8Packb0 (i : Nat) : List Nat := (if i < 80 then (if i < 40 then [0x1b01200c074015,0x76000071000032,0xf30c100e0a7091,0x200400a10501c,0x12b000054006,0x4000000008000,0x13b02000c002028,0x5400a0d201a006,0x2002193042155,0x1f100400c0121a5,0x61f900c0281f7,0xa00400202a,0x402572510000ae,0x2014006030000,0x30100a0b8004000,0x8201001e072002,0x1c32701a00e000,0x24391000000000,0x3cd0320180040ce,0x600a0043e700c,0x602c018010016,0x48036000102000,0x6604600e00c046,0x201c00000e00a,0x41504207803c,0xc00000000200c,0x400200444d000,0x400805c000000,0x45d01200601c002,0x49d49b000000,0xa070010026014,0x44bd000030,0x68008076000000,0x8004000004,0x7c00451703e4cf,0xfa016002004002,0x2258f53b040,0x6800c01007a01a,0xa00002407805c,0x4a0220c200000a] else [0x400c01e5a1,0x940ac00a018018,0x202c0005a3012,0xa0145cf5bf002,0x3401200c004000,0x80044002000,0x62f01401400404c,0x2a00066d01a03c,0xa20240000040b6,0x80ac02e6ad01a,0x1200000200c000,0x6fd000000060002,0x6871970319e008,0xe749000002002,0x1402803c01401e,0x9600003609609c,0x203e032200010,0x200140020a4000,0x1e402e00c00a012,0x20dc000082002,0x6a0080b600601a,0xc00a7630a2,0xc803401879d102,0x5600400205801c,0x3200000608a000,0x20000000047b7,0x1c03e,0x7c500000a0ae004,0x2a34e00a00a02a,0x6a00c00a00801a,0x72164004006000,0x7601e3e67eb006,0x60a6012082,0x1ca01200e00001c,0x2c074052198837,0x83d00e01800c000,0x201dc002002006,0x14400602001a000,0x88d058000006066,0x5a02c00403a]) else (if i < 120 then [0xc8c11608b3020,0x8e30460488d7006,0x1603e09206c1d8,0x9010040000140dc,0x1c00006895f038,0x1a0b6000002012,0x24006000004022,0x1299500a198006,0x9c90a80a69c10d0,0x1dc0009d302409c,0x1a05c034006,0xa0480009db03c,0x1c806602a002000,0x20f40060341aa,0x3005a18a9f7,0x10c00401a000034,0xa000002006000,0x120a19152002a01,0xa3d02e000000018,0xa4900206c00618e,0xda04a01a006,0x1200405429202e,0xa4f1d401211600a,0x4a59a530060bc,0x5c22c00006800e,0xe00eaad0f0068,0x12e014ad7036008,0x603003c008,0x15c036010aff,0x33c004b2f13c008,0x72030456034036,0xb45000000004108,0x3801401a084000,0xb6196028008000,0xb8f06ab63232046,0x98c671841ea,0xc710000000b0002,0x200402cc7518a,0x126cfdcef0faceb,0x1f201405600cd51] else [0x321921b8da3,0xe3900ee07def000,0xe4f060094018004,0xe63002006388bd2,0x78000]))
private def ds8Pack (i : Nat) : Nat := (ds8Packb0 i).getD (i % 40) 0
private def ds8 (i : Nat) := (ds8Pack (i/5) >>> (12*(i % 5))) &&& 4095

private def os8Packb0 (i : Nat) : List Nat := (if i < 240 then (if i < 120 then (if i < 40 then [0x46440842e44db8,0x83cc5597e511a1,0xaf20710779d065,0xb026933008046,0x51e9b615610b0,0x6a5009b0d10f2,0xad0135049a6cc7,0x69c3346ed8366,0x7949c83afc87b0,0x746941a0540a50,0x12029a2d6003b2,0x414cdd235c59b0,0x208ef80bf40aea,0x2574465b01282,0x4f46e246b412e2,0x3c43284cb01690,0xb902f0023ddd36,0x1e49454b1da113,0x7801db20a495f2,0x680a7a8ac1a50,0x64c8e221189b90,0xc98dc23aac4186,0xc7ace919689be7,0xd48a906a7cc190,0x76887db3bee039,0x6c74510cc0018,0x64d0be121861eb,0xca98d252c59044,0xd185ba7524e621,0x3b059103843090,0x19c2499112c240,0x1d817a60c58881,0x3c83570c32a620,0x1821666bd5ac73,0x80900d02483199,0x75999114540df0,0x87c2f0b2a40173,0x2001d085880f6a,0x86413db6ce2e30,0x728214650007f1] else (if i < 80 then [0x9086bc6016aef5,0xaac97810a41452,0xd9c45e460d9ca6,0x5946cf1ac5e700,0x68e804114e772,0x63411372148390,0x8a6180b159922,0x13c0ff1cb44bb7,0x418d862a71b592,0xa09a8a71dddc8,0xba805d23203370,0xc8c48909f00c61,0xb160f007060a78,0x354c3204bd1408,0x1f01334aa89286,0x17c8101a559483,0x3816a84626710,0xa21a4960a60e58,0x9ed00fb04c1b70,0xc4068314140a,0x940d7760fc2641,0xcd623c07dc1e49,0x28c32655401786,0x9242b104b2a320,0x9082f026c80a12,0xc3c22b12b41826,0x824ddb00e9c517,0x131b6801388c21,0xaf030617582a0a,0x56d95a97bdb039,0x59c1dd786e9596,0x12e9e978349332,0x400c761cac2e9b,0xa703200d0c15da,0xc218e87d1c2a3a,0x9f086b23de69b7,0x321e82201881e0,0xe9ad418d41fb4,0x1522f605e59661,0xae2d7791300416] else [0x694d14ac651f4,0xe02920700461a,0xbfc0b218082c80,0x38e81480b408f0,0x116e087c0dc0f9,0x41593a1084a209,0x9e634912319d72,0x2803164838a7a0,0x940132bc450506,0x4b825345b49942,0xa9136428002070,0x56d6ca183ca8ea,0x1b232d0a2031a2,0xc600bf076025d5,0x1a4f6007f44810,0x1094f70cfc43c0,0x93069f9b25ec90,0xc192c6093466e0,0x3540807ba20b33,0xa8021736b586e9,0xac1a86b0ec781,0x2b002f049cb4f0,0x3900296be19991,0x55590943d0ccf0,0x92000721c80d1a,0x3fcc6f72d82401,0x2c8e3a06cc2eb0,0x800970219810d2,0xb149742860d2f0,0x65481413cc1640,0x5398c702e2c972,0x76633916586110,0x6b9a950854ee50,0x30824300180833,0x5780df17681898,0x66928603240d70,0x11424e09b487a9,0xa6408b134260e3,0x2a99f925e803e0,0xa3c0a1016d9d57])) else (if i < 160 then [0xbb442e31b0b3a0,0xd59442a1c4a76,0x5e9d0f03401590,0xbd40d21c840300,0x8d3547afad280,0x20e70b272c71c7,0x4b498b068c1be5,0x7e0841056e17eb,0x2d9570ca82df0,0xb32c1716c0e6ba,0x51129f6a25b5d0,0x7b074d01a48906,0x3a8007413d0dc2,0xac9a0604b444fa,0x4206ea1b0400ba,0x12d0fa081507c7,0x6a405d4ca40012,0x76422a0c9c62d0,0x8b469d4638d7c3,0x710020a8290d42,0x1a8886025183b0,0x10c47a60251bf6,0x2f04cd1c7dd337,0x99c0568bb193e0,0xe1b567761d422,0x46a1ae77b01229,0x85427f2b25ae22,0xd21a6814dd9e80,0x45c5530722de66,0x4801c66cf40538,0x2c84d00c41116,0xb1c5d27929b089,0x1ee43d89404341,0xac01183cb81d20,0x2652a779e50c33,0x24d0a1791ece3,0x431b161bdde610,0xabcc5783d8aae0,0x96ca4d01fa4a40,0xb6005a677198a0] else (if i < 200 then [0x6c06bfb7959249,0x50d00505ad2132,0xc04ae006e80496,0x19da680b1c1d30,0x7090e25858133,0xa813f0a3471f2,0x5701ed1c42c5b0,0x8040036cf53320,0x7c46846d3025d3,0x6b19140a319580,0x87216508fc28b0,0x5302d213b40d06,0x92c702252c11e0,0x6100cb0b345760,0x7d004e87448dd9,0x2aa53800800476,0x3ce7193a0563b1,0x9d08f6877dc167,0x381aa79ad5f282,0x5f404a0c8ecf50,0x4e44a709185960,0x85806187559218,0xa6c10e09f82d02,0x7fc3132325db77,0x80c2df1d001e72,0x92443c13741954,0x942d0426c0010,0x84814e0a241f84,0x9ccadd19c868f7,0x7766270d059319,0xc6c2b61834c5a0,0x8418c562ec52d0,0x581013606c2022,0x51026609f50507,0x39066f0d4d0a60,0x9140c7108419b1,0xcc02c46005b1a0,0x6a21d817651277,0x2741d1809c5013,0x11c043212c1a40] else [0x5007c98e45b36,0x15582324242ee0,0xb299bf74ac021a,0xa8819819a471a4,0x2f197c5a958159,0x18c8612bcd0c96,0x188505582c5473,0x2e0ec40af5db62,0x330174424c113b,0xd55154bbe41681,0xc582b9109d3197,0xa533e16d60be6,0x99998864586630,0x98016216f01e30,0x75e02862a52b56,0xc5453b0c0011e6,0x55503d072ee5e1,0x28823065cc3073,0xb8682721e9c160,0x242832d7802d6,0x18c63607fc8644,0x2dd64f200dee71,0x8ec13a05f1a203,0x3014d30e8c2d1,0x42004376e02d70,0xcec2370c384817,0x77e4bf604800b4,0xc2065f08210542,0x2e27360ab020a0,0xacc0630211a241,0x9903260bb09629,0x676e910d911cdb,0x42c5d869701ae0,0xf195f0abe46a4,0x5ac99128010a80,0xbbedea145064b0,0x6c608d470da1d0,0x6e9a9d09e483e1,0xcc86da02a80f8a,0x83c1b9203de840]))) else (if i < 360 then (if i < 280 then [0x5c520c0cd021c6,0x1498770339b5a0,0x4ad48309f48467,0x2ec3610535a6a1,0x20d41681b5db54,0x5ddda83745216,0x2c5f1c405c2cb2,0x3ac5830840f240,0x3cac7d21f4cf21,0xa501ac00a01ce6,0xbd011048e435d4,0x295f60b445e58,0xade2012cf05390,0x8f0482b9500014,0x6dd83990589393,0x59283210441800,0xe874907f43350,0x5cc75b0171a340,0x2d863e0898e440,0x7c0192847472f0,0x9e01773a0c2043,0xc5cc28bc181284,0x3b1990662c4da0,0xb4c21e9aa82de1,0x10cc9c7a78c3e6,0xba093746c66552,0xadc8e6614d07a0,0x13c90155500602,0x20046d02386cd9,0xaf8c951c100b67,0xb282e064f89971,0x88c9c12391c3f6,0x2f4315b3a41369,0x771e7f44a666c0,0x35451b7bf02400,0x19440b810e67e4,0x87d9e028343436,0x9d902089f88193,0x55ea9308f407f0,0x268304640c5de2] else (if i < 320 then [0x1501846ade210,0x1c99820ba11d40,0x59d2646099b19b,0x5040efa35156e2,0x5d5d39669826a3,0xb798030109cb43,0x6bcc640ba4e580,0x37811b60190581,0x97c44b6065aa71,0xd7483d400690a0,0x8485b3180cd070,0xa008e602581430,0xe80d809cd1c00,0x3f9c93439255c8,0x9e288a46191b16,0x81c81616c98750,0xbd8e0036097b0,0x620eb3c488442,0x73e36500a1e8e0,0xcc80910602b83,0x63dcd23178a8e2,0x9281a387301ed0,0xcb86601a782d92,0x894e1b60a0dab6,0x12402781184bd2,0x57a82b68381bc6,0x8bc3447480e8d0,0x8e01ef72600500,0x7c03045f27014,0x28696020df390,0x2201fc38c84c39,0x75428c033406f6,0x53c1d269480440,0xb86208025c0700,0xd1821707fc4080,0x8eea42358efb0,0x67d6149b044c60,0x1c849628d9a946,0xb5424104298f76,0x9d9ce009c02c2] else [0x27c0c102dcf3e0,0x54c7806d20420,0x23cb5c6b247511,0x6840afa7fcc822,0x3f02f20aec2511,0xb41a310bf9d7fb,0x359e4f02a094d0,0x13e35728193301,0xbdd9520cc8af04,0xcc40ca07352c61,0x818948b502d46,0xa15ac5022ca451,0x7b8104241c5a0a,0x4680d07aa49d67,0xb804ab6a6c42e0,0x4012a044e6ad2,0x14581315e84870,0x71a3660b588146,0xb9800443786112,0x4806e46279a2e0,0x364ce43b499f56,0x830a01641c50,0x27000c6888ae36,0x13831001f80f60,0x10c079a821aa60,0x9bc65e0014abf0,0x37010842a4a750,0x5e01d317d06650,0x7dcc356da01f9,0x6de5a23bcca611,0x882980492d450,0x5440048a140fc4,0x32265632452b90,0x5c815646fac235,0xd8d2a82c907311,0x63e4b359302978,0x6ec08d254ea224,0xa2831207d85a16,0xb0c2ed055e1816,0x6fc04e6c0cb227])) else (if i < 400 then [0x2a107f44698e77,0x73c86829ae0340,0x7892e95991e123,0x1a42130bb201b6,0x5d8e8e8a0d0ca6,0x69d8d83b393091,0x71c23011289600,0x288c86239a0b3,0xad42d948309aa3,0x8e58ab06f1c260,0x1e1b500d5db085,0x5b0c8c8d080650,0x9fc2de078c8d43,0x7da3f12e403c7,0x3706331c50a300,0x408dfa21d02ca7,0x3c00586041850,0x786228042d8197,0xcd46f26cfc0c41,0x139032323253c0,0x598024674cc1fb,0xaf115d03d00ce5,0x34c2ec0b0d9329,0x96481c08705304,0xb99b4a0b4c58c0,0xca01f71d7c33c0,0x254c6e692ce090,0x99e1de056c4684,0x56cc40000e4026,0x55c288786d193,0x2c01f302d4dfe0,0x379ea1015e9b27,0x7427559e404b8,0xd722c00b441a0b,0xd140fb00adecd6,0x5bda5603a016a2,0x238189a01a9236,0xaf093e95a01346,0x99ab1d249ae330,0x599c31b95a7a8] else (if i < 440 then [0x735a4f47c41ea0,0xba475354a9fb2,0x8b003d2ad80350,0xd39a72012c8c57,0x1684df686c0469,0xc82c256a5c297a,0xd89915a4758b40,0xc1d1c9b2708aa7,0xd21de23930e240,0x99a36061f1b1bb,0x82659c35e40d60,0x9ec13f56edf252,0x248dc478d004a,0xb3e5f578a42ab0,0x1104eb93fa5250,0x50802318682163,0x17011185266085,0x7249e96b51d3b4,0x712ed6891c74f1,0xa4004f633d8082,0xc1403c9ae83121,0x91c1120ccc2744,0x22c2f100100216,0x1cc08537adc7e5,0x490cd356aa43e7,0x740ac200b10ec0,0x7951f260a69e21,0x49d08cb5b916f0,0xc20d5cb7192966,0x28109118a2234,0xbb987361019c2b,0x41440005762e12,0x65886d63100701,0x87583b6d2d8423,0x19c43931290840,0x8140e6134487e3,0xf692c0bbcd18b,0x7798ebb305954a,0x5346b20b6c70d7,0x68c4d90a04e172] else [0x5280ee19d4e870,0x58c33d26f40042,0xb9c2040be980a3,0x66ca0499181160,0x8e4fe6419a1c9,0x11804eac0400b0,0x67825309c45302,0x95cc1c451a8421,0x641ea980ae42a6,0xaa234d62e81636,0x2c64182bb10ce1,0x4340070ce03632,0x19894053c6a84,0x5452399ad8360,0xa4db4e700cc7b7,0x61c0fd4960a1e3,0x8ce0b2864deb6,0x7cc74714c019a2,0x32c4f715b081e2,0xd9c062041d11c6,0x9e69b9808c12aa,0xdc35ca589a701,0x2342eb11600f9a,0xaf428f611acc00,0x9440851015a8e4,0x9d8ad20d0400a4,0x2dc2]))))
private def os8Pack (i : Nat) : Nat := (os8Packb0 i).getD (i % 40) 0
private def os8 (i : Nat) := (os8Pack (i/4) >>> (14*(i % 4))) &&& 16383

private def st9b0 (i : Nat) : List Nat := (if i < 200 then (if i < 80 then (if i < 40 then [255,4095,8191,2047,1535,5119,767,7423,1023,5631,2303,3839,6399,5887,9727,0x3cfff,0x2c00fff,0x3900fff,0x7cfff,0x4b00fff,0x2900fff,0x5cfff,0x4b005ff,0xecfff,0x39002ff,0x1600fff,0x4b002ff,0x78fff,0x39005ff,0x70fff,0x3c3ff,0x1e00fff,0x106008ff,0x68fff,0x60fff,0x54fff,0x3c8ff,0x1f00fff,0x2c003ff,0xf0fff] else [0xe0fff,0x2c008ff,0x3c7ff,0x2c005ff,0xd00fff,0x3c5ff,0x3ceff,0x39018ff,0x98fff,0x58fff,0x94fff,0x4cfff,0x3c2ff,0x2400fff,0x2c002ff,0x7dfff,0x2901fff,0x29007ff,0x29005ff,0xedfff,0x29002ff,0x7dcff,0x7c3ff,0x7d5ff,0x7c8ff,0x7daff,0x7d8ff,0x7c7ff,0x7c5ff,0x7ceff,0x29018ff,0x7d6ff,0x95fff,0x7d3ff,0x7c2ff,0x1c7ff,0xd005ff,0x8907f,0x4c7ff,0x1c2ff]) else (if i < 120 then [0x11c0ff,0x47007ff,0x1c0ff,0x7007ff,0xa47ff,0x1c5ff,0xe00ff,0x38007ff,0x1480ff,0x52007ff,0x48007ff,0xd002ff,0x707ff,0x5c3df,0x1c3ff,0xc907f,0x547ff,0xa48ff,0xe80ff,0x3a007ff,0x640ff,0x19029ff,0x387ff,0x617ff,0xf007ff,0x207ff,0x5c7ff,0x785ff,0xc87ff,0xd008ff,0x1740ff,0x83007ff,0x14c0ff,0x53017ff,0x6c7ff,0x1007ff,0xd003ff,0x407ff,0x5c5ff,0x6d07f] else (if i < 160 then [0x687ff,0x607ff,0xf80ff,0x8c007ff,0x587ff,0x947ff,0x747ff,0xec7ff,0x5c2ff,0x887ff,0x782ff,0x145ff,0x1680ff,0x5a005ff,0x3dff,0xf45ff,0x24005ff,0x57005ff,0x1540ff,0x55005ff,0x605ff,0x92005ff,0x4c5ff,0x142ff,0x1a00ff,0x137005ff,0x1f005ff,0x2b005ff,0xe05ff,0x64005ff,0x985ff,0x65018ff,0x1e005ff,0x9b005ff,0xa4005ff,0x19c0ff,0x75005ff,0x10c0ff,0x43005ff,0x545ff] else [0x205ff,0x385ff,0x705ff,0x143ff,0x65005ff,0x16c0ff,0x41005ff,0xf05ff,0x585ff,0x945ff,0x685ff,0x16005ff,0x7c005ff,0xec5ff,0x49005ff,0x4d3ff,0x4c2ff,0x24013ff,0x24002ff,0x47013ff,0x600ff,0x9000600ff,0x713ff,0x4c3ff,0x553ff,0x4c8ff,0xedaf7,0x4ceff,0xed8ff,0xc00ff,0x30013ff,0x500ff,0x1403bff,0x1e013ff,0x48008ff,0x1f013ff,0x24003ff,0x993ff,0xec0ff,0x138013ff]))) else (if i < 280 then (if i < 240 then [0x1100ff,0x4403bff,0xe13ff,0x24008ff,0x693ff,0x613ff,0xf13ff,0x593ff,0x953ff,0xa80ff,0x171013ff,0x1440ff,0x51013ff,0xed3ff,0xec2ff,0x16013ff,0x16002ff,0x82ff,1151,0x280ff,0x2c2fb,0x46002ff,0xf42ff,0x57002ff,4479,0xbc0ff,0x642df,0x642ff,0x702ff,0xc2fe,0xc2ff,0x542ff,0x202ff,0x382ff,0x49018ff,3199,0x3eff,0x3027f,0xa82ff,0x1e002ff] else [0xeb008ff,0x1f002ff,0x2b002ff,0x982ff,0xe02ff,0x57008ff,4855,0x3aff,0x482f7,0x482ff,0x682fe,0x682ff,0x602ff,0xf02ff,0x582ff,0x942ff,0x49002ff,0x7c002ff,0x71cff,0x703ff,0x715ff,0x708ff,0x101b7f,0x70eff,0x718ff,0x3a01cff,0x1500ff,0x5401cff,0x3001cff,0x8c0ff,0x2301cff,0x1f01cff,0x1f003ff,0x99cff,0xe1cff,0x1f008ff,0x716ff,0x95cff,0xc3ff,2431]) else (if i < 320 then [0x2c0ff,0x2437f,0xe6003ff,0xf43ff,1783,3583,0x183f7,0x343ff,0x543ff,0x203ff,0x383ff,0x603ff,0x2b003ff,0x983ff,0xe03ff,0x2b008ff,0x583ff,0x943ff,0x555ff,0xf008ff,0xc9b7f,0x54eff,0x615ff,0xf015ff,0x548ff,0x3a015ff,0x240ff,0x1e00240ff,0x3b015ff,0x4600780ff,0x5d015ff,0x44015ff,0x1e015ff,0xc88ff,0x995ff,0xe15ff,0x1e008ff,0x6d5ff,0x595ff,0x955ff] else (if i < 360 then [0x208ff,0x1580ff,0x56008ff,0xf48ff,0x1700ff,0x5c008ff,0x1980ff,0xe5008ff,0x43008ff,0x388ff,0x608ff,0x64008ff,0x9c008ff,0x6c8ff,0x98008ff,0x988ff,0x588ff,0x948ff,0x38eff,0x698ff,0x3000eff,510,0x381fe,511,0x381ff,0x3b00eff,0x4c0ff,0x13026ff,0x98eff,0x3e00eff,0x68eff,0x60eff,0xf0eff,0x696f7,0x58eff,0x94eff,0x2a00eff,0xdc0ff,0x3701aff,0x618ff] else [0x75018ff,0xf58ff,0x1640ff,0x59018ff,0x9d018ff,0x616ff,0x958ff,0x596ff,0x956ff,0x2a016ff,0x400ff,0x10016ff,0x965ff,0x1140ff,0x45025ff,0xf65ff]))))
private def st9 (i : Nat) : Nat := (st9b0 i).getD (i % 40) 0

private def ds9Packb0 (i : Nat) : List Nat := (if i < 40 then [0x1200000a03e00a,0xe000027019024,0x67006006000004,0xc300200400607d,0x40000000d9000,0x58000000000000,0x1730ef014000,0x12004012000034,0x1e17700801c,0x805604619b000,0x401001207400e,0x1c1b5018016002,0x1c012000056002,0x6e0341bd038020,0x2a01803a03803a,0x1e1ef00200e000,0x22b21900400804e,0x23d02801608a004,0x600000e245046,0x7003c000002096,0x5e249016004054,0x4a00e0000bc036,0xa27d00203e040,0x40001680dc0f8,0x2e00e00000028d,0x1200830b2db000,0x37d04633d000000,0x204601200e002,0xc43c338f016010,0x240283d100608e,0xe4273fb02a018,0x1401e026,0x5402600e435010,0xbe00043900c0f0,0x10004006084018,0x1b2006000010068,0x46d00e00000009c,0x4ab00a47d002012,0x1c01618a05a018,0xe400c03c004014] else [0x4e026014062028,0x1e03209a08a064,0x8a00401200200e,0x40980000004c5,0x5154e5006000076,0xae517020006016,0xe00001c000144,0x1453b00852f08e,0x202053d0bc15c,0x201c004002,0x3200009c06256d,0xe01657302e056,0x2e00001005e186,0x59b5995950021c2,0xe80140020005f5,0x660900a01a07a,0x209c11a01c625,0x7c06a034038,0x3e00a22a63562f,0x427003e09e042,0x14641014000006,0x20b2000008072,0x1ca0006af002657,0x408000a72f182,0x14008006745030,0x18275703200a0b4,0x801814e10276d,0x87a7060078004,0x621480207b9034,0x3487cb13415400e,0x3a038000008100,0x12685b078])
private def ds9Pack (i : Nat) : Nat := (ds9Packb0 i).getD (i % 40) 0
private def ds9 (i : Nat) := (ds9Pack (i/5) >>> (12*(i % 5))) &&& 4095

private def os9Packb0 (i : Nat) : List Nat := (if i < 120 then (if i < 40 then [0x7e23409b146d4,0xb904846a06037,0xc04e80c00ef6,0xa9b479abe1724,0x494401040bb0,0x7300e9a9e1080,0x37230eaeccdb2,0x5e85c62525511,0x82bd78198d440,0x29828404c0611,0x3d0b149de40e0,0xbb008e1270230,0x8482b80f8eff6,0x6883219560cf0,0x503cd2da1310,0x8b017840a43aa,0x1a00b824a4c71,0x99488c5101626,0x3c3a6e878d3e4,0x33b3401949220,0x2495a404a40b0,0x738d4552b3236,0x2d83a2ea20df0,0x5380905000d04,0xaf95c02ec89da,0x2c5300a20f2a,0x6234950a84690,0xbab41c24a08c2,0x54439c03e53d5,0x4605ca0de09f0,0x2903f02520610,0xa500c99956302,0x1028940f82150,0x62241586c8773,0xb2b33e28b6c50,0x4e03d6ea00951,0x9043cc51a3712,0x4a81f40f8cd81,0x961d692c29430,0x4f8bed80b4316] else (if i < 80 then [0x3854097845c6,0x8c8c640340643,0x78a3b40bef176,0x58817014f4d40,0x751189d5cc401,0x7ed028a1410b1,0x6201704601134,0x5bb3459240aa0,0x2b1f66104881,0x6502209a25420,0x3301d00a005e0,0x43846846290f1,0x20805a09c4f1a,0x3e0179c72c2f2,0x4e81f44350442,0x3e4c946956da7,0x541528e381210,0x4993f0a6e1530,0x68d4140f00ef0,0x930a6097c069b,0xb113ca2ed4403,0x5c4188218cfe4,0x880aa125d0c62,0xb501f4ee612e4,0x2433d4222ec2b,0x56b2d150c13f4,0xbb84d20740324,0x2e38f4a528151,0x1334801e88f10,0xc3a05e64a98,0xb0942de284eb1,0x9184c02a24990,0x9da4b14f0c970,0x4d010c03ad05b,0xa15984e2a4c61,0x6b8ad561c0251,0x75304004cf0d2,0xcd4629ac1257,0x3f4c5c6436744,0x591d86240819] else [0x7b03fe93716b0,0x1fa25c45372e2,0x798514146cf03,0x8f01582dccbc4,0x6c80f80f20d80,0xa821b0c661620,0x2456025b12e0,0xa792580e2d590,0x1880b41ff01f0,0x6303c49161339,0x14848d1480b80,0x26cb040a03091,0x5450292220bc6,0x618c991268328,0x5d31a813290b6,0x3d31682785112,0x9ab1de4720540,0x9e82a422ef086,0x7f9506dba206a,0xb0b22444f1710,0x6e00562040850,0x1b55000620d0,0x1e4538eb69241,0x2ec1fd94e3063,0x85301186e0490,0xa4582027a6964,0x8730ea16c0930,0x213e41d603f8,0x30da89a264220,0x2332a68568775,0x50018899c2026,0x78593c8c611a6,0x4a0c3027b0ec4,0x72b5294ca22c0,0x770135c794399,0xb121202281716,0x644380cfc1130,0x391b7825c7240,0x13d136c80a2a0,0x4c8d5c212d206])) else (if i < 200 then (if i < 160 then [0x221e4442c0f0,0xb1d3109964e40,0xb404f8608ed50,0x7909ae830c040,0x890b0ca34e039,0x5431140e0c033,0x5924899ea5041,0x48194dde2670,0x4151281686360,0x2f34e8a42c3b2,0x195164014aaca,0x9f03d51943000,0x1782485e44628,0x70b0f428c4c54,0x9502312ce1628,0x6da47c192ea96,0xa582b06e6d2b0,0x9c052459d4093,0x60b0985fd0720,0x6842c806a8402,0x3d04d025005f3,0x7d333cae343f0,0x6850ac65a0ce0,0xb845c2760cf4,0x4b9a4aa943182,0xad14b95c6149b,0xa903259eec2c4,0x3a85ce02607d6,0xa3dab4278d4a2,0x4782cc4d24420,0xae8a8c24ad1f6,0x18d39e17ac0c0,0x2092586c60a78,0x3044a0ad80980,0x638224aaa0064,0x98848a0d28d0,0x2eb080cce6e46,0xbad5001645390,0x3194fc67c7560,0x86b175c862cf6] else [0x1a95b80294f00,0x4db2aea14e6d5,0x2d189529a1097,0xb008f02a654db,0x75053d1a28cd4,0x530096028c012,0x3f805a9223272,0x984071a0ec2f4,0x251082c1232f0,0x6f885827ca030,0x24a3f40322840,0x7902c467e0c80,0xb42252de23352,0x990bf444e1360,0xb1a50403e2148,0x88b30469a73a4,0x3701540c834b9,0x4bcae42e4c4e1,0x868028c094c12,0xf031444483f1,0x4239986a15d0,0xb0001985ecf24,0x411a05524ea4,0x3fbc62188e470,0x31512e288b53,0x111258a901714,0xa34b8813c02b0,0x7fa2548e8c362,0xbac15449e2f4b,0x8282cd046e8,0x882905642156,0x8814be238cab8,0x1202241002294,0x9c987995005f9,0x1db3301128e90,0xa523081fc0351,0x611c212a266d0,0x31330c05004f0,0xb9505d9e80404,0x7612ac4ea54fb]) else (if i < 240 then [0x5985a0a3ac1c0,0x18c24c5d00c34,0x7281da1402909,0x9d45d01a0cac0,0x22049c0524c25,0x23006a8ce3217,0x5b34c0320580,0x770bd05ae1196,0x1cb93817365b4,0x643c284544094,0xb194f2e021514,0x3b046823608e0,0x1f24a1100c380,0x39848c9da36d6,0x3b306c04e3591,0x49d04048a9011,0x5fb02d0401378,0x669098ab82ce8,0x4fc0ed00d12e1,0x1f10c81302808,0x3601052b64c68,0xbb13f62ccc6b0,0x1b0a48a5a26c7,0x2600fc930cfa0,0xb0d0a04645040,0x108411ae753f5,0xb08005a9c0884,0x344b2ec0a1274,0x8c242c1a407d7,0x8cb91d9a31638,0x509ccc516fea,0x2003741e301d0,0x81812c0816da6,0x54a174482d3c0,0xb1b0490241490,0x180dcc95e1331,0x1f98585020680,0xb9a4f8a1e0793,0x6e09e098715f4,0x6c41985216ff0] else [0x5d4490028304,0x4504451600924,0x6b34c62ea9722,0x4880180ba1750,0x5c08501288452,0x3f94806c81150,0xa80ab21882000,0xb780fd5251048,0x2a94fc8eef3f3,0x67d32d07a9368,0x8821989960739,0x51058a9061111,0xa385700db6cd0,0x219d8600a84c4,0x3d806e9e0a3e6,0x95887daea42a1,0x52ccc2c50825a,0x7f318858c94d5,0x7c00ec0f87051,0xcc1b08565534,0x963c5506245c2,0xbb401c97805e2,0x8e80f5aa0ab91,0xd25004c824b,0x5531111fc40b8,0x3013ec018d260,0x90381d0948570,0x5b8008180c997,0x254342b66])))
private def os9Pack (i : Nat) : Nat := (os9Packb0 i).getD (i % 40) 0
private def os9 (i : Nat) := (os9Pack (i/4) >>> (13*(i % 4))) &&& 8191

private def st10b0 (i : Nat) : List Nat := [255,4095,8191,2047,1535,5119,767,7423,1023,5631,2303,3839,6399,5887,9727]
private def st10 (i : Nat) : Nat := (st10b0 i).getD (i % 40) 0

private def ds10Packb0 (i : Nat) : List Nat := [0x1100000000024,0x800400813000,0x4a01c0d403016,0x5fa09c04803010,130]
private def ds10Pack (i : Nat) : Nat := (ds10Packb0 i).getD (i % 40) 0
private def ds10 (i : Nat) := (ds10Pack (i/5) >>> (11*(i % 5))) &&& 2047

private def os10Packb0 (i : Nat) : List Nat := [0x10a2b8466082a366,0x91a4441a92ba7074,0x7248406a26331630,0xa162523656c6905a,0x95688039581218b4,0x205437b242315094,0xa04aa5c0d0b61493,0x64b08400e0]
private def os10Pack (i : Nat) : Nat := (os10Packb0 i).getD (i % 40) 0
private def os10 (i : Nat) := (os10Pack (i/8) >>> (8*(i % 8))) &&& 255

def nTable : Nat → Nat → Nat
  | 5 => fun _ => 15
  | 6 => fun _ => 113
  | 7 => fun _ => 487
  | 8 => fun _ => 873
  | 9 => fun _ => 376
  | 10 => fun _ => 15
  | 11 => fun _ => 1
  | _ => fun _ => 0

def N (s : Nat) := nTable s 0
def st : Nat → Nat → Nat
  | 5 => st5
  | 6 => st6
  | 7 => st7
  | 8 => st8
  | 9 => st9
  | 10 => st10
  | _ => fun _ => 0

def S (s i : Nat) : List Nat := if s=cap then xs else
  let w := st s i
  primary w xs ++ extras 5 (w >>> 8)
def hashed : Nat → Nat → Nat
  | 5 => fun h => os5 (slot h (ds5 (h % 11)) 33)
  | 6 => fun h => os6 (slot h (ds6 (h % 91)) 272)
  | 7 => fun h => os7 (slot h (ds7 (h % 351)) 1052)
  | 8 => fun h => os8 (slot h (ds8 (h % 622)) 1865)
  | 9 => fun h => os9 (slot h (ds9 (h % 359)) 1075)
  | 10 => fun h => os10 (slot h (ds10 (h % 21)) 61)
  | _ => fun _ => 0

def info (s : Nat) (ws : List Nat) := hashed s (sumHash ws % 2305843009213693951)
def idx (s : Nat) (ws : List Nat) := info s ws >>> 4
def code (s : Nat) (ws : List Nat) := info s ws % 16
def trans0 : List (Nat × Nat) := [(0,((256 <<< 64) ||| 0x8040201008040201)),(1,((513 <<< 64) ||| 0x80402010080402)),(2,((1026 <<< 64) ||| 0x100804020100804)),(3,((2052 <<< 64) ||| 0x201008040201008)),(4,((4104 <<< 64) ||| 0x402010080402010)),(5,((8208 <<< 64) ||| 0x804020100804020)),(6,((0x4020 <<< 64) ||| 0x1008040201008040)),(7,((0x8040 <<< 64) ||| 0x2010080402010080)),(8,((0x10080 <<< 64) ||| 0x4020100804020100)),(81,((0x3fe0000 <<< 64) ||| 0)),(90,((0x7fc000000 <<< 64) ||| 0)),(99,((0xff800000000 <<< 64) ||| 0)),(108,((0x1ff00000000000 <<< 64) ||| 0)),(117,((0x3fe0000000000000 <<< 64) ||| 0)),(126,((((127 <<< 64) ||| 0xc000000000000000) <<< 64) ||| 0)),(135,((((0xff80 <<< 64) ||| 0) <<< 64) ||| 0)),(144,((((0x1ff0000 <<< 64) ||| 0) <<< 64) ||| 0)),(153,((((0x3fe000000 <<< 64) ||| 0) <<< 64) ||| 0))]
def trans1 : List (Nat × Nat) := [(0,((256 <<< 64) ||| 0x8040201008040201)),(1,((513 <<< 64) ||| 0x80402010080402)),(2,((1026 <<< 64) ||| 0x100804020100804)),(5,((2052 <<< 64) ||| 0x201008040201008)),(6,((4104 <<< 64) ||| 0x402010080402010)),(3,((8208 <<< 64) ||| 0x804020100804020)),(4,((0x4020 <<< 64) ||| 0x1008040201008040)),(7,((0x8040 <<< 64) ||| 0x2010080402010080)),(8,((0x10080 <<< 64) ||| 0x4020100804020100)),(81,((0x3fe0000 <<< 64) ||| 0)),(90,((0x7fc000000 <<< 64) ||| 0)),(117,((0xff800000000 <<< 64) ||| 0)),(126,((0x1ff00000000000 <<< 64) ||| 0)),(99,((0x3fe0000000000000 <<< 64) ||| 0)),(108,((((127 <<< 64) ||| 0xc000000000000000) <<< 64) ||| 0)),(135,((((0xff80 <<< 64) ||| 0) <<< 64) ||| 0)),(153,((((0x1ff0000 <<< 64) ||| 0) <<< 64) ||| 0)),(144,((((0x3fe000000 <<< 64) ||| 0) <<< 64) ||| 0))]
def trans2 : List (Nat × Nat) := [(0,((256 <<< 64) ||| 0x8040201008040201)),(1,((513 <<< 64) ||| 0x80402010080402)),(3,((1026 <<< 64) ||| 0x100804020100804)),(2,((2052 <<< 64) ||| 0x201008040201008)),(4,((4104 <<< 64) ||| 0x402010080402010)),(5,((8208 <<< 64) ||| 0x804020100804020)),(7,((0x4020 <<< 64) ||| 0x1008040201008040)),(6,((0x8040 <<< 64) ||| 0x2010080402010080)),(8,((0x10080 <<< 64) ||| 0x4020100804020100)),(99,((0x3fe0000 <<< 64) ||| 0)),(108,((0x7fc000000 <<< 64) ||| 0)),(81,((0xff800000000 <<< 64) ||| 0)),(90,((0x1ff00000000000 <<< 64) ||| 0)),(117,((0x3fe0000000000000 <<< 64) ||| 0)),(126,((((127 <<< 64) ||| 0xc000000000000000) <<< 64) ||| 0)),(144,((((0xff80 <<< 64) ||| 0) <<< 64) ||| 0)),(135,((((0x1ff0000 <<< 64) ||| 0) <<< 64) ||| 0)),(153,((((0x3fe000000 <<< 64) ||| 0) <<< 64) ||| 0))]
def trans3 : List (Nat × Nat) := [(0,((256 <<< 64) ||| 0x8040201008040201)),(1,((513 <<< 64) ||| 0x80402010080402)),(3,((1026 <<< 64) ||| 0x100804020100804)),(5,((2052 <<< 64) ||| 0x201008040201008)),(7,((4104 <<< 64) ||| 0x402010080402010)),(2,((8208 <<< 64) ||| 0x804020100804020)),(4,((0x4020 <<< 64) ||| 0x1008040201008040)),(6,((0x8040 <<< 64) ||| 0x2010080402010080)),(8,((0x10080 <<< 64) ||| 0x4020100804020100)),(99,((0x3fe0000 <<< 64) ||| 0)),(108,((0x7fc000000 <<< 64) ||| 0)),(117,((0xff800000000 <<< 64) ||| 0)),(126,((0x1ff00000000000 <<< 64) ||| 0)),(81,((0x3fe0000000000000 <<< 64) ||| 0)),(90,((((127 <<< 64) ||| 0xc000000000000000) <<< 64) ||| 0)),(144,((((0xff80 <<< 64) ||| 0) <<< 64) ||| 0)),(153,((((0x1ff0000 <<< 64) ||| 0) <<< 64) ||| 0)),(135,((((0x3fe000000 <<< 64) ||| 0) <<< 64) ||| 0))]
def trans4 : List (Nat × Nat) := [(0,((256 <<< 64) ||| 0x8040201008040201)),(1,((513 <<< 64) ||| 0x80402010080402)),(5,((1026 <<< 64) ||| 0x100804020100804)),(2,((2052 <<< 64) ||| 0x201008040201008)),(6,((4104 <<< 64) ||| 0x402010080402010)),(3,((8208 <<< 64) ||| 0x804020100804020)),(7,((0x4020 <<< 64) ||| 0x1008040201008040)),(4,((0x8040 <<< 64) ||| 0x2010080402010080)),(8,((0x10080 <<< 64) ||| 0x4020100804020100)),(117,((0x3fe0000 <<< 64) ||| 0)),(126,((0x7fc000000 <<< 64) ||| 0)),(81,((0xff800000000 <<< 64) ||| 0)),(90,((0x1ff00000000000 <<< 64) ||| 0)),(99,((0x3fe0000000000000 <<< 64) ||| 0)),(108,((((127 <<< 64) ||| 0xc000000000000000) <<< 64) ||| 0)),(153,((((0xff80 <<< 64) ||| 0) <<< 64) ||| 0)),(135,((((0x1ff0000 <<< 64) ||| 0) <<< 64) ||| 0)),(144,((((0x3fe000000 <<< 64) ||| 0) <<< 64) ||| 0))]
def trans5 : List (Nat × Nat) := [(0,((256 <<< 64) ||| 0x8040201008040201)),(1,((513 <<< 64) ||| 0x80402010080402)),(5,((1026 <<< 64) ||| 0x100804020100804)),(3,((2052 <<< 64) ||| 0x201008040201008)),(7,((4104 <<< 64) ||| 0x402010080402010)),(2,((8208 <<< 64) ||| 0x804020100804020)),(6,((0x4020 <<< 64) ||| 0x1008040201008040)),(4,((0x8040 <<< 64) ||| 0x2010080402010080)),(8,((0x10080 <<< 64) ||| 0x4020100804020100)),(117,((0x3fe0000 <<< 64) ||| 0)),(126,((0x7fc000000 <<< 64) ||| 0)),(99,((0xff800000000 <<< 64) ||| 0)),(108,((0x1ff00000000000 <<< 64) ||| 0)),(81,((0x3fe0000000000000 <<< 64) ||| 0)),(90,((((127 <<< 64) ||| 0xc000000000000000) <<< 64) ||| 0)),(153,((((0xff80 <<< 64) ||| 0) <<< 64) ||| 0)),(144,((((0x1ff0000 <<< 64) ||| 0) <<< 64) ||| 0)),(135,((((0x3fe000000 <<< 64) ||| 0) <<< 64) ||| 0))]
def trans6 : List (Nat × Nat) := [(8,((256 <<< 64) ||| 0x8040201008040201)),(1,((513 <<< 64) ||| 0x80402010080402)),(7,((1026 <<< 64) ||| 0x100804020100804)),(6,((2052 <<< 64) ||| 0x201008040201008)),(5,((4104 <<< 64) ||| 0x402010080402010)),(4,((8208 <<< 64) ||| 0x804020100804020)),(3,((0x4020 <<< 64) ||| 0x1008040201008040)),(2,((0x8040 <<< 64) ||| 0x2010080402010080)),(0,((0x10080 <<< 64) ||| 0x4020100804020100)),(135,((0x3fe0000 <<< 64) ||| 0)),(90,((0x7fc000000 <<< 64) ||| 0)),(144,((0xff800000000 <<< 64) ||| 0)),(108,((0x1ff00000000000 <<< 64) ||| 0)),(153,((0x3fe0000000000000 <<< 64) ||| 0)),(126,((((127 <<< 64) ||| 0xc000000000000000) <<< 64) ||| 0)),(81,((((0xff80 <<< 64) ||| 0) <<< 64) ||| 0)),(99,((((0x1ff0000 <<< 64) ||| 0) <<< 64) ||| 0)),(117,((((0x3fe000000 <<< 64) ||| 0) <<< 64) ||| 0))]
def trans7 : List (Nat × Nat) := [(8,((256 <<< 64) ||| 0x8040201008040201)),(1,((513 <<< 64) ||| 0x80402010080402)),(7,((1026 <<< 64) ||| 0x100804020100804)),(4,((2052 <<< 64) ||| 0x201008040201008)),(3,((4104 <<< 64) ||| 0x402010080402010)),(6,((8208 <<< 64) ||| 0x804020100804020)),(5,((0x4020 <<< 64) ||| 0x1008040201008040)),(2,((0x8040 <<< 64) ||| 0x2010080402010080)),(0,((0x10080 <<< 64) ||| 0x4020100804020100)),(135,((0x3fe0000 <<< 64) ||| 0)),(90,((0x7fc000000 <<< 64) ||| 0)),(153,((0xff800000000 <<< 64) ||| 0)),(126,((0x1ff00000000000 <<< 64) ||| 0)),(144,((0x3fe0000000000000 <<< 64) ||| 0)),(108,((((127 <<< 64) ||| 0xc000000000000000) <<< 64) ||| 0)),(81,((((0xff80 <<< 64) ||| 0) <<< 64) ||| 0)),(117,((((0x1ff0000 <<< 64) ||| 0) <<< 64) ||| 0)),(99,((((0x3fe000000 <<< 64) ||| 0) <<< 64) ||| 0))]
def trans8 : List (Nat × Nat) := [(8,((256 <<< 64) ||| 0x8040201008040201)),(1,((513 <<< 64) ||| 0x80402010080402)),(6,((1026 <<< 64) ||| 0x100804020100804)),(7,((2052 <<< 64) ||| 0x201008040201008)),(5,((4104 <<< 64) ||| 0x402010080402010)),(4,((8208 <<< 64) ||| 0x804020100804020)),(2,((0x4020 <<< 64) ||| 0x1008040201008040)),(3,((0x8040 <<< 64) ||| 0x2010080402010080)),(0,((0x10080 <<< 64) ||| 0x4020100804020100)),(144,((0x3fe0000 <<< 64) ||| 0)),(108,((0x7fc000000 <<< 64) ||| 0)),(135,((0xff800000000 <<< 64) ||| 0)),(90,((0x1ff00000000000 <<< 64) ||| 0)),(153,((0x3fe0000000000000 <<< 64) ||| 0)),(126,((((127 <<< 64) ||| 0xc000000000000000) <<< 64) ||| 0)),(99,((((0xff80 <<< 64) ||| 0) <<< 64) ||| 0)),(81,((((0x1ff0000 <<< 64) ||| 0) <<< 64) ||| 0)),(117,((((0x3fe000000 <<< 64) ||| 0) <<< 64) ||| 0))]
def trans9 : List (Nat × Nat) := [(8,((256 <<< 64) ||| 0x8040201008040201)),(1,((513 <<< 64) ||| 0x80402010080402)),(6,((1026 <<< 64) ||| 0x100804020100804)),(4,((2052 <<< 64) ||| 0x201008040201008)),(2,((4104 <<< 64) ||| 0x402010080402010)),(7,((8208 <<< 64) ||| 0x804020100804020)),(5,((0x4020 <<< 64) ||| 0x1008040201008040)),(3,((0x8040 <<< 64) ||| 0x2010080402010080)),(0,((0x10080 <<< 64) ||| 0x4020100804020100)),(144,((0x3fe0000 <<< 64) ||| 0)),(108,((0x7fc000000 <<< 64) ||| 0)),(153,((0xff800000000 <<< 64) ||| 0)),(126,((0x1ff00000000000 <<< 64) ||| 0)),(135,((0x3fe0000000000000 <<< 64) ||| 0)),(90,((((127 <<< 64) ||| 0xc000000000000000) <<< 64) ||| 0)),(99,((((0xff80 <<< 64) ||| 0) <<< 64) ||| 0)),(117,((((0x1ff0000 <<< 64) ||| 0) <<< 64) ||| 0)),(81,((((0x3fe000000 <<< 64) ||| 0) <<< 64) ||| 0))]
def trans10 : List (Nat × Nat) := [(8,((256 <<< 64) ||| 0x8040201008040201)),(1,((513 <<< 64) ||| 0x80402010080402)),(4,((1026 <<< 64) ||| 0x100804020100804)),(7,((2052 <<< 64) ||| 0x201008040201008)),(3,((4104 <<< 64) ||| 0x402010080402010)),(6,((8208 <<< 64) ||| 0x804020100804020)),(2,((0x4020 <<< 64) ||| 0x1008040201008040)),(5,((0x8040 <<< 64) ||| 0x2010080402010080)),(0,((0x10080 <<< 64) ||| 0x4020100804020100)),(153,((0x3fe0000 <<< 64) ||| 0)),(126,((0x7fc000000 <<< 64) ||| 0)),(135,((0xff800000000 <<< 64) ||| 0)),(90,((0x1ff00000000000 <<< 64) ||| 0)),(144,((0x3fe0000000000000 <<< 64) ||| 0)),(108,((((127 <<< 64) ||| 0xc000000000000000) <<< 64) ||| 0)),(117,((((0xff80 <<< 64) ||| 0) <<< 64) ||| 0)),(81,((((0x1ff0000 <<< 64) ||| 0) <<< 64) ||| 0)),(99,((((0x3fe000000 <<< 64) ||| 0) <<< 64) ||| 0))]
def trans11 : List (Nat × Nat) := [(8,((256 <<< 64) ||| 0x8040201008040201)),(1,((513 <<< 64) ||| 0x80402010080402)),(4,((1026 <<< 64) ||| 0x100804020100804)),(6,((2052 <<< 64) ||| 0x201008040201008)),(2,((4104 <<< 64) ||| 0x402010080402010)),(7,((8208 <<< 64) ||| 0x804020100804020)),(3,((0x4020 <<< 64) ||| 0x1008040201008040)),(5,((0x8040 <<< 64) ||| 0x2010080402010080)),(0,((0x10080 <<< 64) ||| 0x4020100804020100)),(153,((0x3fe0000 <<< 64) ||| 0)),(126,((0x7fc000000 <<< 64) ||| 0)),(144,((0xff800000000 <<< 64) ||| 0)),(108,((0x1ff00000000000 <<< 64) ||| 0)),(135,((0x3fe0000000000000 <<< 64) ||| 0)),(90,((((127 <<< 64) ||| 0xc000000000000000) <<< 64) ||| 0)),(117,((((0xff80 <<< 64) ||| 0) <<< 64) ||| 0)),(99,((((0x1ff0000 <<< 64) ||| 0) <<< 64) ||| 0)),(81,((((0x3fe000000 <<< 64) ||| 0) <<< 64) ||| 0))]
def trans : Nat → List (Nat × Nat)
  | 1 => trans1
  | 2 => trans2
  | 3 => trans3
  | 4 => trans4
  | 5 => trans5
  | 6 => trans6
  | 7 => trans7
  | 8 => trans8
  | 9 => trans9
  | 10 => trans10
  | 11 => trans11
  | _ => trans0
end OrbitTheta

namespace OrbitTheta
def orient (s : Nat) (ws : List Nat) :=
  let d := code s ws
  if d=0 then ws else ws.map (MonoSymm.blend (trans d))
def verify : Nat → Nat → Bool
  | 0,i => !(S 0 i == [MonoBar.goal k])
  | s+1,i =>
    let ws := S (s+1) i
    !(MonoBar.next (s+2-ws.length) ws fun zs =>
      (MonoBar.covUp k zs &&& MonoBar.lo k == MonoBar.lo k) &&
      !(let t := idx s zs
        decide (t<N s) && (orient s zs).isPerm (S s t)))

private theorem masks (d : Nat) : (trans d).Pairwise (fun a b => a.2 &&& b.2=0) ∧ MonoSymm.blend (trans d) (MonoBar.goal k)=MonoBar.goal k := by
  by_cases h1 : d=1
  · subst d;decide +kernel
  by_cases h2 : d=2
  · subst d;decide +kernel
  by_cases h3 : d=3
  · subst d;decide +kernel
  by_cases h4 : d=4
  · subst d;decide +kernel
  by_cases h5 : d=5
  · subst d;decide +kernel
  by_cases h6 : d=6
  · subst d;decide +kernel
  by_cases h7 : d=7
  · subst d;decide +kernel
  by_cases h8 : d=8
  · subst d;decide +kernel
  by_cases h9 : d=9
  · subst d;decide +kernel
  by_cases h10 : d=10
  · subst d;decide +kernel
  by_cases h11 : d=11
  · subst d;decide +kernel
  have e : trans d=trans0 := by simp [trans,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  rw [e];decide +kernel
theorem orient_ok {s : Nat} {ws : List Nat} (h : MonoBar.NatRun (MonoBar.goal k) s ws) :
    MonoBar.NatRun (MonoBar.goal k) s (orient s ws) := by
  by_cases e : code s ws=0
  · simpa [orient,e] using h
  · simpa [orient,e] using MonoSymm.relabelOK _ (masks (code s ws)).1 (masks (code s ws)).2 h
end OrbitTheta

namespace OrbitTheta
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass5i0 : MonoBar.span (verify 5) 15 0 = true := by decide +kernel
theorem piece5i0 : MonoBar.span (verify 5) 15 0=true := pass5i0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass6i0 : MonoBar.span (verify 6) 32 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass6i32 : MonoBar.span (verify 6) 32 32 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass6i64 : MonoBar.span (verify 6) 32 64 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass6i96 : MonoBar.span (verify 6) 17 96 = true := by decide +kernel
theorem piece6i0 : MonoBar.span (verify 6) 113 0=true := (@MonoBar.span_join (verify 6) 64 0 49 (@MonoBar.span_join (verify 6) 32 0 32 pass6i0 pass6i32) (@MonoBar.span_join (verify 6) 32 64 17 pass6i64 pass6i96))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i0 : MonoBar.span (verify 7) 32 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i32 : MonoBar.span (verify 7) 32 32 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i64 : MonoBar.span (verify 7) 32 64 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i96 : MonoBar.span (verify 7) 32 96 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i128 : MonoBar.span (verify 7) 32 128 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i160 : MonoBar.span (verify 7) 32 160 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i192 : MonoBar.span (verify 7) 32 192 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i224 : MonoBar.span (verify 7) 32 224 = true := by decide +kernel
theorem piece7i0 : MonoBar.span (verify 7) 256 0=true := (@MonoBar.span_join (verify 7) 128 0 128 (@MonoBar.span_join (verify 7) 64 0 64 (@MonoBar.span_join (verify 7) 32 0 32 pass7i0 pass7i32) (@MonoBar.span_join (verify 7) 32 64 32 pass7i64 pass7i96)) (@MonoBar.span_join (verify 7) 64 128 64 (@MonoBar.span_join (verify 7) 32 128 32 pass7i128 pass7i160) (@MonoBar.span_join (verify 7) 32 192 32 pass7i192 pass7i224)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i256 : MonoBar.span (verify 7) 32 256 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i288 : MonoBar.span (verify 7) 32 288 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i320 : MonoBar.span (verify 7) 32 320 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i352 : MonoBar.span (verify 7) 32 352 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i384 : MonoBar.span (verify 7) 32 384 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i416 : MonoBar.span (verify 7) 32 416 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i448 : MonoBar.span (verify 7) 32 448 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass7i480 : MonoBar.span (verify 7) 7 480 = true := by decide +kernel
theorem piece7i256 : MonoBar.span (verify 7) 231 256=true := (@MonoBar.span_join (verify 7) 128 256 103 (@MonoBar.span_join (verify 7) 64 256 64 (@MonoBar.span_join (verify 7) 32 256 32 pass7i256 pass7i288) (@MonoBar.span_join (verify 7) 32 320 32 pass7i320 pass7i352)) (@MonoBar.span_join (verify 7) 64 384 39 (@MonoBar.span_join (verify 7) 32 384 32 pass7i384 pass7i416) (@MonoBar.span_join (verify 7) 32 448 7 pass7i448 pass7i480)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i0 : MonoBar.span (verify 8) 32 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i32 : MonoBar.span (verify 8) 32 32 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i64 : MonoBar.span (verify 8) 32 64 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i96 : MonoBar.span (verify 8) 32 96 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i128 : MonoBar.span (verify 8) 32 128 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i160 : MonoBar.span (verify 8) 32 160 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i192 : MonoBar.span (verify 8) 32 192 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i224 : MonoBar.span (verify 8) 32 224 = true := by decide +kernel
theorem piece8i0 : MonoBar.span (verify 8) 256 0=true := (@MonoBar.span_join (verify 8) 128 0 128 (@MonoBar.span_join (verify 8) 64 0 64 (@MonoBar.span_join (verify 8) 32 0 32 pass8i0 pass8i32) (@MonoBar.span_join (verify 8) 32 64 32 pass8i64 pass8i96)) (@MonoBar.span_join (verify 8) 64 128 64 (@MonoBar.span_join (verify 8) 32 128 32 pass8i128 pass8i160) (@MonoBar.span_join (verify 8) 32 192 32 pass8i192 pass8i224)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i256 : MonoBar.span (verify 8) 32 256 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i288 : MonoBar.span (verify 8) 32 288 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i320 : MonoBar.span (verify 8) 32 320 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i352 : MonoBar.span (verify 8) 32 352 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i384 : MonoBar.span (verify 8) 32 384 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i416 : MonoBar.span (verify 8) 32 416 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i448 : MonoBar.span (verify 8) 32 448 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i480 : MonoBar.span (verify 8) 32 480 = true := by decide +kernel
theorem piece8i256 : MonoBar.span (verify 8) 256 256=true := (@MonoBar.span_join (verify 8) 128 256 128 (@MonoBar.span_join (verify 8) 64 256 64 (@MonoBar.span_join (verify 8) 32 256 32 pass8i256 pass8i288) (@MonoBar.span_join (verify 8) 32 320 32 pass8i320 pass8i352)) (@MonoBar.span_join (verify 8) 64 384 64 (@MonoBar.span_join (verify 8) 32 384 32 pass8i384 pass8i416) (@MonoBar.span_join (verify 8) 32 448 32 pass8i448 pass8i480)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i512 : MonoBar.span (verify 8) 32 512 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i544 : MonoBar.span (verify 8) 32 544 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i576 : MonoBar.span (verify 8) 32 576 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i608 : MonoBar.span (verify 8) 32 608 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i640 : MonoBar.span (verify 8) 32 640 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i672 : MonoBar.span (verify 8) 32 672 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i704 : MonoBar.span (verify 8) 32 704 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i736 : MonoBar.span (verify 8) 32 736 = true := by decide +kernel
theorem piece8i512 : MonoBar.span (verify 8) 256 512=true := (@MonoBar.span_join (verify 8) 128 512 128 (@MonoBar.span_join (verify 8) 64 512 64 (@MonoBar.span_join (verify 8) 32 512 32 pass8i512 pass8i544) (@MonoBar.span_join (verify 8) 32 576 32 pass8i576 pass8i608)) (@MonoBar.span_join (verify 8) 64 640 64 (@MonoBar.span_join (verify 8) 32 640 32 pass8i640 pass8i672) (@MonoBar.span_join (verify 8) 32 704 32 pass8i704 pass8i736)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i768 : MonoBar.span (verify 8) 32 768 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i800 : MonoBar.span (verify 8) 32 800 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i832 : MonoBar.span (verify 8) 32 832 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass8i864 : MonoBar.span (verify 8) 9 864 = true := by decide +kernel
theorem piece8i768 : MonoBar.span (verify 8) 105 768=true := (@MonoBar.span_join (verify 8) 64 768 41 (@MonoBar.span_join (verify 8) 32 768 32 pass8i768 pass8i800) (@MonoBar.span_join (verify 8) 32 832 9 pass8i832 pass8i864))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass9i0 : MonoBar.span (verify 9) 32 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass9i32 : MonoBar.span (verify 9) 32 32 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass9i64 : MonoBar.span (verify 9) 32 64 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass9i96 : MonoBar.span (verify 9) 32 96 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass9i128 : MonoBar.span (verify 9) 32 128 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass9i160 : MonoBar.span (verify 9) 32 160 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass9i192 : MonoBar.span (verify 9) 32 192 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass9i224 : MonoBar.span (verify 9) 32 224 = true := by decide +kernel
theorem piece9i0 : MonoBar.span (verify 9) 256 0=true := (@MonoBar.span_join (verify 9) 128 0 128 (@MonoBar.span_join (verify 9) 64 0 64 (@MonoBar.span_join (verify 9) 32 0 32 pass9i0 pass9i32) (@MonoBar.span_join (verify 9) 32 64 32 pass9i64 pass9i96)) (@MonoBar.span_join (verify 9) 64 128 64 (@MonoBar.span_join (verify 9) 32 128 32 pass9i128 pass9i160) (@MonoBar.span_join (verify 9) 32 192 32 pass9i192 pass9i224)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass9i256 : MonoBar.span (verify 9) 32 256 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass9i288 : MonoBar.span (verify 9) 32 288 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass9i320 : MonoBar.span (verify 9) 32 320 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass9i352 : MonoBar.span (verify 9) 24 352 = true := by decide +kernel
theorem piece9i256 : MonoBar.span (verify 9) 120 256=true := (@MonoBar.span_join (verify 9) 64 256 56 (@MonoBar.span_join (verify 9) 32 256 32 pass9i256 pass9i288) (@MonoBar.span_join (verify 9) 32 320 24 pass9i320 pass9i352))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass10i0 : MonoBar.span (verify 10) 15 0 = true := by decide +kernel
theorem piece10i0 : MonoBar.span (verify 10) 15 0=true := pass10i0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pass11i0 : MonoBar.span (verify 11) 1 0 = true := by decide +kernel
theorem piece11i0 : MonoBar.span (verify 11) 1 0=true := pass11i0
theorem layer5 : MonoBar.span (verify 5) 15 0=true := piece5i0
theorem layer6 : MonoBar.span (verify 6) 113 0=true := piece6i0
theorem layer7 : MonoBar.span (verify 7) 487 0=true := (@MonoBar.span_join (verify 7) 256 0 231 piece7i0 piece7i256)
theorem layer8 : MonoBar.span (verify 8) 873 0=true := (@MonoBar.span_join (verify 8) 512 0 361 (@MonoBar.span_join (verify 8) 256 0 256 piece8i0 piece8i256) (@MonoBar.span_join (verify 8) 256 512 105 piece8i512 piece8i768))
theorem layer9 : MonoBar.span (verify 9) 376 0=true := (@MonoBar.span_join (verify 9) 256 0 120 piece9i0 piece9i256)
theorem layer10 : MonoBar.span (verify 10) 15 0=true := piece10i0
theorem layer11 : MonoBar.span (verify 11) 1 0=true := piece11i0
theorem checked : ∀ s ≤ cap, ∀ i < N s, verify s i=true := by
  intro s hs
  change s ≤ 11 at hs
  interval_cases s
  · intro j hj;exact False.elim (Nat.not_lt_zero _ hj)
  · intro j hj;exact False.elim (Nat.not_lt_zero _ hj)
  · intro j hj;exact False.elim (Nat.not_lt_zero _ hj)
  · intro j hj;exact False.elim (Nat.not_lt_zero _ hj)
  · intro j hj;exact False.elim (Nat.not_lt_zero _ hj)
  · exact fun j hj => @MonoBar.span_ok (verify 5) 15 0 layer5 j (Nat.zero_le j) hj
  · exact fun j hj => @MonoBar.span_ok (verify 6) 113 0 layer6 j (Nat.zero_le j) hj
  · exact fun j hj => @MonoBar.span_ok (verify 7) 487 0 layer7 j (Nat.zero_le j) hj
  · exact fun j hj => @MonoBar.span_ok (verify 8) 873 0 layer8 j (Nat.zero_le j) hj
  · exact fun j hj => @MonoBar.span_ok (verify 9) 376 0 layer9 j (Nat.zero_le j) hj
  · exact fun j hj => @MonoBar.span_ok (verify 10) 15 0 layer10 j (Nat.zero_le j) hj
  · exact fun j hj => @MonoBar.span_ok (verify 11) 1 0 layer11 j (Nat.zero_le j) hj
theorem sym_checked : ∀ s≤cap, ∀ i<N s, MonoBar.symbar k S N idx orient s i = true := by
  intro s hs i hi
  have z := checked s hs i hi
  cases s <;> exact z
end OrbitTheta
open Graded Paid17719 Theta17719 MonoRun
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

def keepChoices (a b : Nat) (r : List Nat) : List (List Nat) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List Nat} {a b : Nat} {needed : Finset Nat}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind


def obs : List (Fin 24) := [9,13,10,11,12,14,15,16,17,9,13,10,11,12,14,15,16,17,9,13,10,11,12,14,15,16,17,9,13,10,11,12,14,15,16,17,9,13,10,11,12,14,15,16,17,9,13,10,11,12,14,15,16,17,9,13,10,11,12,14,15,16,17,9,13,10,11,12,14,15,16,17,9,13,10,11,12,14,15,16,17,4,4,4,4,4,4,4,4,4,1,1,1,1,1,1,1,1,1,5,5,5,5,5,5,5,5,5,3,3,3,3,3,3,3,3,3,6,6,6,6,6,6,6,6,6,8,8,8,8,8,8,8,8,8,0,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,7,7,7,7,7,7,7,7,7]

def f (w : W) := pack w.bit obs
theorem fm (d : Bool) (a b : W) : f (meet d a b) = if d then f a &&& f b else f a ||| f b := by
  have h := packop d a.bit b.bit obs
  cases d <;> exact h
def ordinary (a b : Nat) : Finset Nat := {a &&& b,a ||| b}
theorem id_op (a b z : Nat) (hz : z∈ordinary a b) : z=a &&& b ∨ z=a ||| b := by simpa [ordinary] using hz

theorem construct {g : W} (ng : f g ≠ 0) {n S} (h : Paid17719.Reach meet g n S) (t : Finset Nat)
    (avail : ∀ w∈S, f w=0 ∨ f w∈t) : build ordinary {f g} n t := by
  induction h generalizing t with
  | @out k S hw =>
    have hbase := (avail _ hw).resolve_left ng
    induction k with
    | zero => simpa only [build,Finset.singleton_subset_iff] using hbase
    | succ k ih => exact Or.inl ih
  | @gate k S a b d ha hb cont ih =>
    by_cases cheap : f (meet d a b)=0 ∨ f (meet d a b)∈t
    · apply Or.inl
      apply ih t
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl|old
      · exact cheap
      · exact avail _ old
    · have work : f a∈t ∧ f b∈t := by
        rcases avail a ha with ea|ea <;> rcases avail b hb with eb|eb <;> cases d <;>
          simp_all [fm]
      have hop : f (meet d a b)∈ordinary (f a) (f b) := by cases d <;> simp [fm,ordinary]
      refine Or.inr ⟨_,work.1,_,work.2,_,hop,ih (insert (f (meet d a b)) t) ?_⟩

      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | old
      · exact Or.inr (Finset.mem_insert_self _ _)
      · exact (avail u old).imp_right (Finset.mem_insert_of_mem)

theorem run_of_live {y k} {ws : List Nat} (hn : ws.Nodup) (h : live ordinary {y} k ws.toFinset) :
    ∃ q≤k, MonoBar.NatRun y q ws := by
  induction k generalizing ws with
  | zero =>
    change ws.toFinset={y} at h
    have hc := List.toFinset_card_of_nodup hn
    rw [h] at hc
    obtain rfl : ws=[y] := by
      cases ws with
      | nil => simp at hc
      | cons w ws =>
        cases ws with
        | nil => simpa using h
        | cons => simp at hc
    exact ⟨0,by omega,Run.done⟩
  | succ k ih =>
    rcases h with sk|⟨a,ha,b,hb,z,hz,hout,r,hs,tail⟩
    · obtain ⟨q,hq,run⟩ := ih hn sk
      exact ⟨q,by omega,run⟩
    · have distinct : a≠b := by
        rintro rfl
        rcases id_op _ _ _ hz with eq|eq <;> simp_all
      obtain ⟨xs,_,perm⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) distinct
      obtain ⟨l,mem,nd,he⟩ := recover_kept perm hn hs
      have nz : z∉l := by
        intro m
        rw [hs] at hout
        exact hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (he ▸ List.mem_toFinset.mpr m)))
      obtain ⟨q,hq,run⟩ := ih (List.nodup_cons.mpr ⟨nz,nd⟩) (by simpa only [List.toFinset_cons,he] using tail)
      refine ⟨q+1,by omega,Run.perm perm.symm ?_⟩
      simp only [keepChoices,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases id_op _ _ _ hz with rfl | rfl <;> rcases mem with rfl|rfl|rfl|rfl
      · exact Run.two true false false run
      · exact Run.two true true false run
      · exact Run.two true false true run
      · exact Run.two true true true run
      · exact Run.two false false false run
      · exact Run.two false true false run
      · exact Run.two false false true run
      · exact Run.two false true true run

set_option maxRecDepth 8192 in
theorem raw_ok : ∀ i : Fin 25, f (raw 18 i)=0 ∨ f (raw 18 i)∈OrbitTheta.xs := by decide +kernel
set_option maxRecDepth 8192 in
theorem target_ok : f (target 18)=MonoBar.goal OrbitTheta.k := by decide +kernel

theorem unmarked_price {k : Nat} (run : Paid17719.Reach meet (target 18) k (bank 18)) : 12≤k := by
  have cons := construct (g:=target 18) (by rw [target_ok]; decide) run OrbitTheta.xs.toFinset (by
    intro w hw
    rcases hw with rfl|⟨j,rfl⟩
    · left; decide +kernel
    · exact (raw_ok j).imp_right List.mem_toFinset.mpr)
  obtain ⟨t,sub,hl⟩ := compress cons
  let ws := OrbitTheta.xs.filter (fun w => decide (w∈t))
  have ew : ws.toFinset=t := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  rw [target_ok,←ew] at hl
  have hn : OrbitTheta.xs.Nodup := by decide +kernel
  obtain ⟨q,hq,h⟩ := run_of_live (hn.filter _) hl
  have proper : ∀ zs∈OrbitTheta.xs.sublists, zs≠OrbitTheta.xs →
      MonoBar.covUp OrbitTheta.k zs &&& MonoBar.lo OrbitTheta.k ≠ MonoBar.lo OrbitTheta.k := by decide +kernel
  have eq : ws=OrbitTheta.xs := by
    by_contra no
    exact proper _ (List.mem_sublists.mpr List.filter_sublist) no (MonoBar.required_up h)
  change MonoBar.NatRun (MonoBar.goal OrbitTheta.k) q ws at h
  rw [eq] at h
  by_contra! small
  have bad : MonoBar.NatRun (MonoBar.goal OrbitTheta.k) OrbitTheta.cap OrbitTheta.xs := by
    exact MonoBar.extend_run h (by change q≤11; omega)
  exact MonoBar.symbar_all (fun _ _ hr => OrbitTheta.orient_ok hr) OrbitTheta.sym_checked
    OrbitTheta.cap le_rfl 0 (by decide) (show MonoBar.NatRun _ _ (OrbitTheta.S OrbitTheta.cap 0) from bad)
end PEqualNP.Outside.L_meta_18187.Ordinary
namespace PEqualNP.Outside.L_meta_18187
open PEqualNP.CircuitLowerBounds
set_option maxRecDepth 4096 in
theorem physical_to_samples14 : (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   x1.size ≤ (14 : ℕ) ∧     (25 : ℕ) ≤ x1.output ∧       x1.output < (25 : ℕ) + x1.size ∧         (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (25 : ℕ) + x2 ∧ x6 < (25 : ℕ) + x2) ∧           (List.foldl                     (fun (x2 : List ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate) =>                       have x4 : ℕ := x2.getD (x3.inputs.getD (0 : ℕ) (0 : ℕ)) (0 : ℕ);                       have x5 : ℕ := x2.getD (x3.inputs.getD (1 : ℕ) (0 : ℕ)) (0 : ℕ);                       x2 ++ [bif x3.op.eval [Bool.false, Bool.true] then x4 ||| x5 else x4 &&& x5])                     [(70689 : ℕ), (5263618 : ℕ), (1046528 : ℕ), (47534084 : ℕ), (28520456 : ℕ), (3158096 : ℕ), (62080 : ℕ), (86679559 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (105693240 : ℕ), (126812608 : ℕ), (133172736 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ)] x1.gates).getD                 x1.output (0 : ℕ) =               (4095 : ℕ) ∧             ∀ x2 ∈ [(0 : ℕ), (7 : ℕ)], (2 : ℕ) ≤ ((PEqualNP.ReadK.scalarMults x1 (25 : ℕ) [(0 : ℕ), (7 : ℕ)] x2).getD x1.output Option.none).getD (2 : ℕ)) → (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit), x1.size ≤ (14 : ℕ) ∧ (25 : ℕ) ≤ x1.output ∧ x1.output < (25 : ℕ) + x1.size ∧ (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (25 : ℕ) + x2 ∧ x6 < (25 : ℕ) + x2) ∧ (∀ x2 ∈ [(129 : ℕ), (130 : ℕ), (136 : ℕ), (2064 : ℕ), (2080 : ℕ), (2049 : ℕ), (4128 : ℕ), (4160 : ℕ), (4098 : ℕ), (8256 : ℕ), (8193 : ℕ), (8196 : ℕ)], x1.eval ((List.ofFn fun (x4 : Fin (14 : ℕ)) => x2.testBit ↑x4) ++ List.replicate (11 : ℕ) Bool.false) = Bool.true) ∧ (∀ x2 ∈ [(1919 : ℕ), (2036 : ℕ), (3918 : ℕ), (4036 : ℕ), (5917 : ℕ), (6036 : ℕ), (7948 : ℕ), (8068 : ℕ), (10042 : ℕ), (10160 : ℕ), (12042 : ℕ), (14104 : ℕ), (14224 : ℕ), (16136 : ℕ), (16256 : ℕ)], x1.eval ((List.ofFn fun (x4 : Fin (14 : ℕ)) => x2.testBit ↑x4) ++ List.replicate (11 : ℕ) Bool.true) = Bool.false) ∧ ∀ (x2 : Bool), ∃ (x3 : ℕ → ℕ), x3 (if x2 = Bool.true then (0 : ℕ) else (7 : ℕ)) = (0 : ℕ) ∧ x3 (if x2 = Bool.true then (7 : ℕ) else (0 : ℕ)) ≤ (1 : ℕ) ∧ (∀ x4 < (25 : ℕ), x4 ≠ (0 : ℕ) → x4 ≠ (7 : ℕ) → x3 x4 = (2 : ℕ)) ∧ (2 : ℕ) ≤ x3 x1.output ∧ ∀ (x4 : ℕ) (x5 : PEqualNP.CircuitLowerBounds.Gate) (x6 x7 : ℕ), x1.gates[x4]? = Option.some x5 → x5.inputs = [x6, x7] → (x5.op = PEqualNP.CircuitLowerBounds.GateOp.and → x3 ((25 : ℕ) + x4) ≤ x3 x6 + x3 x7) ∧ (x5.op = PEqualNP.CircuitLowerBounds.GateOp.or → x3 ((25 : ℕ) + x4) ≤ Min.min (x3 x6) (x3 x7))) := by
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

namespace Theta17719
open Paid17719
theorem theta_of_source14 (s : Nat) (hs : s ≤ 14)
    (p : Reach meet (target 24) s (bank 24)) :
    ∃ l ≤ 11, Reach meet (target 18) l (bank 18) := by
  obtain ⟨u,hu,h₁⟩ := step 2 s p
  obtain ⟨v,hv,h₂⟩ := step 1 u h₁
  obtain ⟨l,hl,h₃⟩ := step 0 v h₂
  exact ⟨l,by omega,h₃⟩
theorem cap14_core : (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit), x1.size ≤ (14 : ℕ) ∧ (25 : ℕ) ≤ x1.output ∧ x1.output < (25 : ℕ) + x1.size ∧ (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (25 : ℕ) + x2 ∧ x6 < (25 : ℕ) + x2) ∧ (∀ x2 ∈ [(129 : ℕ), (130 : ℕ), (136 : ℕ), (2064 : ℕ), (2080 : ℕ), (2049 : ℕ), (4128 : ℕ), (4160 : ℕ), (4098 : ℕ), (8256 : ℕ), (8193 : ℕ), (8196 : ℕ)], x1.eval ((List.ofFn fun (x4 : Fin (14 : ℕ)) => x2.testBit ↑x4) ++ List.replicate (11 : ℕ) Bool.false) = Bool.true) ∧ (∀ x2 ∈ [(1919 : ℕ), (2036 : ℕ), (3918 : ℕ), (4036 : ℕ), (5917 : ℕ), (6036 : ℕ), (7948 : ℕ), (8068 : ℕ), (10042 : ℕ), (10160 : ℕ), (12042 : ℕ), (14104 : ℕ), (14224 : ℕ), (16136 : ℕ), (16256 : ℕ)], x1.eval ((List.ofFn fun (x4 : Fin (14 : ℕ)) => x2.testBit ↑x4) ++ List.replicate (11 : ℕ) Bool.true) = Bool.false) ∧ ∀ (x2 : Bool), ∃ (x3 : ℕ → ℕ), x3 (if x2 = Bool.true then (0 : ℕ) else (7 : ℕ)) = (0 : ℕ) ∧ x3 (if x2 = Bool.true then (7 : ℕ) else (0 : ℕ)) ≤ (1 : ℕ) ∧ (∀ x4 < (25 : ℕ), x4 ≠ (0 : ℕ) → x4 ≠ (7 : ℕ) → x3 x4 = (2 : ℕ)) ∧ (2 : ℕ) ≤ x3 x1.output ∧ ∀ (x4 : ℕ) (x5 : PEqualNP.CircuitLowerBounds.Gate) (x6 x7 : ℕ), x1.gates[x4]? = Option.some x5 → x5.inputs = [x6, x7] → (x5.op = PEqualNP.CircuitLowerBounds.GateOp.and → x3 ((25 : ℕ) + x4) ≤ x3 x6 + x3 x7) ∧ (x5.op = PEqualNP.CircuitLowerBounds.GateOp.or → x3 ((25 : ℕ) + x4) ≤ Min.min (x3 x6) (x3 x7))) →
    ∃ l ≤ 11, Reach meet (target 18) l (bank 18) := by
  rintro ⟨C,hsize,_,ho,hs,hp,hn,hr⟩
  apply theta_of_source14 C.size hsize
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

theorem not_fourteen : ¬ (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   x1.size ≤ (14 : ℕ) ∧     (25 : ℕ) ≤ x1.output ∧       x1.output < (25 : ℕ) + x1.size ∧         (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (25 : ℕ) + x2 ∧ x6 < (25 : ℕ) + x2) ∧           (List.foldl                     (fun (x2 : List ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate) =>                       have x4 : ℕ := x2.getD (x3.inputs.getD (0 : ℕ) (0 : ℕ)) (0 : ℕ);                       have x5 : ℕ := x2.getD (x3.inputs.getD (1 : ℕ) (0 : ℕ)) (0 : ℕ);                       x2 ++ [bif x3.op.eval [Bool.false, Bool.true] then x4 ||| x5 else x4 &&& x5])                     [(70689 : ℕ), (5263618 : ℕ), (1046528 : ℕ), (47534084 : ℕ), (28520456 : ℕ), (3158096 : ℕ), (62080 : ℕ), (86679559 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (105693240 : ℕ), (126812608 : ℕ), (133172736 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ)] x1.gates).getD                 x1.output (0 : ℕ) =               (4095 : ℕ) ∧             ∀ x2 ∈ [(0 : ℕ), (7 : ℕ)], (2 : ℕ) ≤ ((PEqualNP.ReadK.scalarMults x1 (25 : ℕ) [(0 : ℕ), (7 : ℕ)] x2).getD x1.output Option.none).getD (2 : ℕ)) := by
  intro h
  obtain ⟨k,hk,p⟩ := Theta17719.cap14_core (physical_to_samples14 h)
  have := Ordinary.unmarked_price p
  omega
end PEqualNP.Outside.L_meta_18187
