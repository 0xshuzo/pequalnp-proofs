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

namespace PEqualNP.Outside.L_meta_18187
theorem helper18189 : ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   (∀ x2 ∈ x1.gates, (x2.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x2.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x4 : ℕ) (x5 : ℕ), x2.inputs = [x4, x5]) →     ∀ (x3 : List ℕ) (x4 : ℕ),       x1.eval (List.map (fun (x5 : ℕ) => x5.testBit x4) x3) =         ((List.foldl                   (fun (x5 : List ℕ) (x6 : PEqualNP.CircuitLowerBounds.Gate) =>                     have x7 : ℕ := x5.getD (x6.inputs.getD (0 : ℕ) (0 : ℕ)) (0 : ℕ);                     have x8 : ℕ := x5.getD (x6.inputs.getD (1 : ℕ) (0 : ℕ)) (0 : ℕ);                     x5 ++ [bif x6.op.eval [Bool.false, Bool.true] then x7 ||| x8 else x7 &&& x8])                   x3 x1.gates).getD               x1.output (0 : ℕ)).testBit           x4 := by
  intro C h L k
  unfold PEqualNP.CircuitLowerBounds.Circuit.eval PEqualNP.CircuitLowerBounds.Circuit.wires
  rw [PEqualNP.Outside.L_meta_18187.D18189.inv k C.gates h L, PEqualNP.Outside.L_meta_18187.D18189.getD_tb]


end PEqualNP.Outside.L_meta_18187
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

namespace PEqualNP.Outside.L_meta_18187
open PEqualNP.Outside.L_meta_18187.D18191 PEqualNP.CircuitLowerBounds in
theorem helper18191 : ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (25 : ℕ) + x2 ∧ x6 < (25 : ℕ) + x2) → (∀ x3 ∈ [(0 : ℕ), (7 : ℕ)], (2 : ℕ) ≤ ((PEqualNP.ReadK.scalarMults x1 (25 : ℕ) [(0 : ℕ), (7 : ℕ)] x3).getD x1.output Option.none).getD (2 : ℕ)) → ∀ (x4 : Bool), ∃ (x5 : ℕ → ℕ), x5 (if x4 = Bool.true then (0 : ℕ) else (7 : ℕ)) = (0 : ℕ) ∧ x5 (if x4 = Bool.true then (7 : ℕ) else (0 : ℕ)) ≤ (1 : ℕ) ∧ (∀ x6 < (25 : ℕ), x6 ≠ (0 : ℕ) → x6 ≠ (7 : ℕ) → x5 x6 = (2 : ℕ)) ∧ (2 : ℕ) ≤ x5 x1.output ∧ ∀ (x6 : ℕ) (x7 : PEqualNP.CircuitLowerBounds.Gate) (x8 x9 : ℕ), x1.gates[x6]? = Option.some x7 → x7.inputs = [x8, x9] → (x7.op = PEqualNP.CircuitLowerBounds.GateOp.and → x5 ((25 : ℕ) + x6) ≤ x5 x8 + x5 x9) ∧ (x7.op = PEqualNP.CircuitLowerBounds.GateOp.or → x5 ((25 : ℕ) + x6) ≤ Min.min (x5 x8) (x5 x9)) := by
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

end PEqualNP.Outside.L_meta_18187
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
namespace PEqualNP.Outside.L_meta_18187.Prices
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

def fit (p : Nat) : Nat → List Nat → Bool
  | 0, ws => ws == [goal p]
  | k+1, ws => decide (ws.length ≤ k+2) && (covUp p ws &&& lo p == lo p) &&
      nextAux (k+2-ws.length) ws (fun _ child => fit p k child)
theorem fit_true {p k ws} (h : NatRun (goal p) k ws) : fit p k ws=true := by
  induction k generalizing ws with
  | zero => simp [fit,zero_done h rfl]
  | succ k ih =>
    have l := MonoRun.run_len h
    simp only [fit,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨by omega,by simp [required_up h]⟩,
      next_complete h k rfl ws (List.Perm.refl _) _ (fun _ _ child => ih child)⟩
end MonoBar
def lowerTest (np cap : Nat) (ws : List Nat) :=
  ws.sublists.all fun s => (List.range cap).all fun k => !MonoBar.fit np k s
theorem not_run {np cap ws ds k} (h : lowerTest np cap ws=true) (hs : ds∈ws.sublists)
    (hk : k<cap) : ¬MonoBar.NatRun (MonoBar.goal np) k ds := by
  intro r
  have z := List.all_eq_true.mp (List.all_eq_true.mp h ds hs) k (List.mem_range.mpr hk)
  simp [MonoBar.fit_true r] at z
def wd (ds : List Nat) : Nat := ds.foldl (fun x y => (x <<< 60) ||| y) 0
private def columnChunk0 : List (Nat × Nat) := [((wd [13107,230584300921369395,230584300921369395,230584300921369395,230584300921369395]),9),((wd [3855,67818912035696880,1085102592571150095,67818912035696880,1085102592571150095]),9),((wd [255,4486075893411855,1081144290312257280,1148435428713435120,71777214294589695]),9),((wd [1152903912689233920,72056494543077120,4503530908942320,281470681808895]),9),((wd [17592186040320,1099511627520,68719476720,4294967295]),9),((wd [255,1152921504606846975,1152921504606846975]),9),((wd [21845,384307168202282325,384307168202282325,384307168202282325,384307168202282325]),8),((wd [230580782537846784,14411298908615424,900706181788464,56294136361779]),8),((wd [1034834472960,64677154560,4042322160,252645135]),8),((wd [4095,1152921504606846720,15,1152921504606846975]),8),((wd [1148435428713435120,71777214294589695]),8),((wd [52428,922337203685477580,922337203685477580,922337203685477580,922337203685477580]),7),((wd [61680,1085102592571150095,67818912035696880,1085102592571150095,67818912035696880]),7),((wd [65280,1148435428713435120,71777214294589695,4486075893411855,1081144290312257280]),7),((wd [65535,17591917613055,1080865010063769855,1148417973697904655,1152640033925038080]),7),((wd [65535,1152903912420806655,1152920405095219455,1152921435887370255,1152921500311879680]),7),((wd [65535,1152921504606846975,1152921504606846720,0,0]),7),((wd [384301304229744640,24018831514359040,1501176969647440,93823560602965]),7),((wd [67817877217013760,4238617326063360,264913582878960,16557098929935]),7),((wd [4486007442370560,280375465148160,17523466571760,1095216660735]),7),((wd [5864062013440,366503875840,22906492240,1431655765]),7),((wd [3518437208064,219902325504,13743895344,858993459]),7),((wd [68452085760,4278255360,267390960,16711935]),7),((wd [819,230584300921369344,3,230584300921369395]),7)]
private def columnChunk1 : List (Nat × Nat) := [((wd [240,1085102592571150080,0,1085102592571150095]),7),((wd [15,1081144290312257280,0,71777214294589695]),7),((wd [85,384307168202282325,384307168202282325]),7),((wd [51,230584300921369395,230584300921369395]),7),((wd [15,67818912035696880,1085102592571150095]),7),((wd [21845,5863972537685,360288336687923285,382805991232634885,384213344641679360]),6),((wd [21845,384301304140268885,384306801698406485,384307145295790085,384307166770626560]),6),((wd [21845,384307168202282325,384307168202282240,0,0]),6),((wd [12336,217020518514230019,13563782407139376,217020518514230019,13563782407139376]),6),((wd [13056,229687085742687024,14355442858917939,897215178682371,216228858062451456]),6),((wd [13107,3518383522611,216173002012753971,229683594739580931,230528006785007616]),6),((wd [3084,54255129628557504,868082074056920076,54255129628557504,868082074056920076]),6),((wd [3840,67555025218437360,4222189076152335,263886817259520,1080880403494997760]),6),((wd [3855,67817877201223920,1085102527893995535,67818907993374720,1085102592318504960]),6),((wd [771,13563782407139376,217020518514230019,13563782407139376,217020518514230019]),6),((wd [204,3588860714729484,864915432249805824,918748342970748096,57421771435671756]),6),((wd [240,4222189076152335,263886817259520,1080880403494997760,67555025218437360]),6),((wd [255,4486075893411855,1081144290312257280,0,0]),6),((wd [51,897215178682371,216228858062451456,229687085742687024,14355442858917939]),6),((wd [15,263886817259520,1080880403494997760,67555025218437360,4222189076152335]),6),((wd [922323130151387136,57645195634461696,3602824727153856,225176545447116]),6),((wd [1152903912420802560,72056494526300160,4503530907893760,281470681743360]),6),((wd [1152903912689233920,72056494543077120,0,0]),6),((wd [16557351567360,1034834472960,64677154560,4042322160]),6)]
private def columnChunk2 : List (Nat × Nat) := [((wd [17591917608960,1099494850560,68718428160,4294901760]),6),((wd [17592186040320,1099511627520,0,0]),6),((wd [268431360,16776960,1048560,65535]),6),((wd [3276,922337203685477376,12,922337203685477580]),6),((wd [3855,67818912035696640,15,67818912035696880]),6),((wd [4080,71777214294589440,15,1081144290312257280]),6),((wd [255,4486075893411855,1081144290312257280]),6),((wd [255,1148417973697904655,1152640033925038080]),6),((wd [255,1152921435887370255,1152921500311879680]),6),((wd [4503530908942320,281470681808895]),6),((wd [68719476720,4294967295]),6),((wd [4369,76861433640456465,76861433640456465,76861433640456465,76861433640456465]),5),((wd [4369,1172794507537,72057667337584657,76561198246526977,76842668928335872]),5),((wd [1285,22605959067074640,361700842631331845,22606302664458240,361700864106168320]),5),((wd [85,1495358631137285,360381430104085760,0,0]),5),((wd [384301304140267520,24018831508766720,1501176969297920,93823560581120]),5),((wd [384301304229744640,24018831514359040,0,0]),5),((wd [76860260845948928,4803766302871808,300235393929488,18764712120593]),5),((wd [54254301773611008,3390893860850688,211930866303168,13245679143948]),5),((wd [67817877201223680,4238617325076480,264913582817280,16557098926080]),5),((wd [13563575443402752,847723465212672,52982716575792,3311419785987]),5),((wd [3588805953896448,224300372118528,14018773257408,876173328588]),5),((wd [4486007442370560,280375465148160,0,0]),5),((wd [5863972536320,366498283520,22906142720,1431633920]),5)]
private def columnChunk3 : List (Nat × Nat) := [((wd [5864062013440,366503875840,0,0]),5),((wd [3311470313472,206966894592,12935430912,808464432]),5),((wd [3518383521792,219898970112,13743685632,858980352]),5),((wd [344944824320,21559051520,1347440720,84215045]),5),((wd [206966894592,12935430912,808464432,50529027]),5),((wd [64425492480,4026593280,251662080,15728880]),5),((wd [68452085760,4278255360,0,0]),5),((wd [89477120,5592320,349520,21845]),5),((wd [15790080,986880,61680,3855]),5),((wd [771,13563782407139328,3,13563782407139376]),5),((wd [816,14355442858917888,3,216228858062451456]),5),((wd [192,868082074056920064,0,868082074056920076]),5),((wd [240,4222189076152320,0,1080880403494997760]),5),((wd [48,217020518514230016,0,217020518514230019]),5),((wd [12,864915432249805824,0,57421771435671756]),5),((wd [15,263886817259520,0,67555025218437360]),5),((wd [3,216228858062451456,0,14355442858917939]),5),((wd [1080880403494997760,0,4222189076152335]),5),((wd [72056494543077120,0,281470681808895]),5),((wd [57645195634461696,0,225176545447116]),5),((wd [1034834472960,0,4042322160]),5),((wd [85,382805991232634885,384213344641679360]),5),((wd [85,384307145295790085,384307166770626560]),5),((wd [51,897215178682371,216228858062451456]),5)]
private def columnChunk4 : List (Nat × Nat) := [((wd [51,229683594739580931,230528006785007616]),5),((wd [15,263886817259520,1080880403494997760]),5),((wd [15,67818907993374720,1085102592318504960]),5),((wd [1501176969647440,93823560602965]),5),((wd [15,1081144290312257280]),5),((wd [22605959072337920,1412872442021120,88304527626320,5519032976645]),4),((wd [22605959067074560,1412872441692160,88304527605760,5519032975360]),4),((wd [1495335814123520,93458488382720,0,0]),4),((wd [1172812402688,73300775168,4581298448,286331153]),4),((wd [1172794507264,73299656704,4581228544,286326784]),4),((wd [3158016,197376,12336,771]),4),((wd [3390893860850688,0,13245679143948]),4),((wd [224300372118528,0,876173328588]),4),((wd [206966894592,0,808464432]),4),((wd [17,76861433640456465,76861433640456465]),4),((wd [17,76561198246526977,76842668928335872]),4),((wd [5,22606302664458240,361700864106168320]),4),((wd [1080880403494997760]),4)]
def column (i : Nat) : (Nat × Nat) := (if i < 48 then (if i < 24 then columnChunk0 else columnChunk1) else (if i < 72 then columnChunk2 else (if i < 96 then columnChunk3 else columnChunk4))).getD (i%24) (0,0)
def raws : List Nat := [(wd [43690,768614336404564650,768614336404564650,768614336404564650,768614336404564650]),(wd [52428,922337203685477580,922337203685477580,922337203685477580,922337203685477580]),(wd [61680,1085102592571150095,67818912035696880,1085102592571150095,67818912035696880]),(wd [65280,1148435428713435120,71777214294589695,4486075893411855,1081144290312257280]),(wd [65535,17591917613055,1080865010063769855,1148417973697904655,1152640033925038080]),(wd [65535,1152903912420806655,1152920405095219455,1152921435887370255,1152921500311879680]),(wd [65535,1152921504606842880,255,1152921504606846960,0]),(wd [65535,1152921504606846975,1152921504606846720,0,0])]
def goal : Nat := (wd [65534,1152903912152363007,1080858412725545727,1148417836258951119,1080576916272840704])
def full : Nat := (wd [65535,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975])
def pack (b : Nat → Bool) : List (Nat) → Nat
  | [] => 0
  | i :: is => Nat.bit (b i) (pack b is)

theorem packbit (b : Nat → Bool) : ∀ (l : List (Nat)) (j : Nat),
    (pack b l).testBit j = (l.map b).getD j false
  | [], j => by simp [pack]
  | i::is, 0 => by simp [pack]
  | i::is, j+1 => by simp [pack,Nat.testBit_bit_succ,packbit b is j]

theorem packop (d : Bool) (a b : Nat → Bool) (l : List (Nat)) :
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


def conj (d : Bool) (a b : Nat) := if d then a &&& b else a ||| b
def obs (rs : List Nat) (v : Nat) := pack (fun i => v.testBit i) rs
def top (rs : List Nat) := pack (fun _ => true) rs
theorem obs_gate (rs : List Nat) (d : Bool) (a b : Nat) :
    obs rs (conj d a b)=conj d (obs rs a) (obs rs b) := by
  cases d
  · simpa only [conj,obs,Bool.false_eq_true,if_false,Nat.testBit_or] using
      packop false (fun i => a.testBit i) (fun i => b.testBit i) rs
  · simpa only [conj,obs,if_true,Nat.testBit_and] using
      packop true (fun i => a.testBit i) (fun i => b.testBit i) rs
theorem top_rules (rs : List Nat) (a : Nat) :
    obs rs a &&& top rs = obs rs a ∧ obs rs a ||| top rs = top rs := by
  constructor
  · simpa only [obs,top,if_true,Bool.and_true] using
      (packop true (fun i => a.testBit i) (fun _ => true) rs).symm
  · simpa only [obs,top,Bool.false_eq_true,if_false,Bool.or_true] using
      (packop false (fun i => a.testBit i) (fun _ => true) rs).symm
structure Chart where
  pairs : Nat
  price : Nat
  inputs : List Nat
  samples : List Nat
deriving Inhabited
def xs0 : List Nat := [2094226,14709321,232301,1837933,14683574]
def xs1 : List Nat := [1099486732552,34085906060453,1090748823997539,1065176784631,34084888603482,1090715565061020]
def xs2 : List Nat := [(16777215 <<< 48 ||| 141289400074368),(4278190335 <<< 48 ||| 93824992236885),(1095216725760 <<< 48 ||| 56294995342131),(280375481794560 <<< 48 ||| 16557351571215),(4278190080 <<< 48 ||| 187649984473770),(1095216660480 <<< 48 ||| 225179981368524),(280375465082880 <<< 48 ||| 264917625139440)]
def xs3 : List Nat := [(4095 <<< 48 ||| 278473135441172),(258048 <<< 48 ||| 279450479110306),(16515135 <<< 48 ||| 2303738648673),(4032 <<< 48 ||| 3001841269483),(1057222656 <<< 48 ||| 907533407053),(67662249984 <<< 48 ||| 977343669134),(68702699520 <<< 48 ||| 3350892579888)]
def xs4 : List Nat := [4294268245,64440797320,252357290,4027230890,1095216870195,1030792989900]
def xs5 : List Nat := [32402,233033,29037,229814]
def xs6 : List Nat := [259218,1864265,232301,1838518,14680064]
def xs7 : List Nat := [2073746,14914121,1858413,14708150,117440512,939524096]
def xs8 : List Nat := [16746632,252663125,4042273587,251701930,4026584268]
def xs9 : List Nat := [267946120,4042610005,64676377395,4027230890,64425348300,1030792151040]
def xs10 : List Nat := [4287137928,64681760085,1034822038323,64435694250,1030805572812,16492674416640,263882790666240]
def xs11 : List Nat := [34337007946,1066213724820,34118151869605,1091780689890403,34084888603482,1090715565061020]
def xs12 : List Nat := [1098853527948,34118769920594,1091781275469361,34936982145766565,(3971 <<< 48 ||| 246290812442822),(4092 <<< 48 ||| 831283992)]
def chart : Nat → Chart
  | 0 => ⟨12,5,xs0,[14,17,28,14,17,28,14,17,28,14,17,28,3,3,3,5,5,5,9,9,9,18,18,18]⟩
  | 1 => ⟨25,7,xs1,[14,28,42,49,56,14,28,42,49,56,14,28,42,49,56,14,28,42,49,56,14,28,42,49,56,3,3,3,3,3,5,5,5,5,5,9,9,9,9,9,18,18,18,18,18,36,36,36,36,36]⟩
  | 2 => ⟨48,8,xs2,[14,28,42,56,70,84,98,113,14,28,42,56,70,84,98,113,14,28,42,56,70,84,98,113,14,28,42,56,70,84,98,113,14,28,42,56,70,84,98,113,14,28,42,56,70,84,98,113,3,3,3,3,3,3,3,3,5,5,5,5,5,5,5,5,9,9,9,9,9,9,9,9,18,18,18,18,18,18,18,18,36,36,36,36,36,36,36,36,72,72,72,72,72,72,72,72]⟩
  | 3 => ⟨42,9,xs3,[28,42,49,56,65,78,28,42,49,56,65,78,28,42,49,56,65,78,28,42,49,56,65,78,28,42,49,56,65,78,28,42,49,56,65,78,28,42,49,56,65,78,3,3,3,3,3,3,5,5,5,5,5,5,9,9,9,9,9,9,18,18,18,18,18,18,36,36,36,36,36,36,80,80,80,80,80,80,96,96,96,96,96,96]⟩
  | 4 => ⟨20,6,xs4,[17,28,33,46,17,28,33,46,17,28,33,46,17,28,33,46,17,28,33,46,3,3,3,3,5,5,5,5,9,9,9,9,18,18,18,18,48,48,48,48]⟩
  | 5 => ⟨9,4,xs5,[6,9,12,6,9,12,6,9,12,3,3,3,5,5,5,10,10,10]⟩
  | 6 => ⟨12,5,xs6,[6,9,12,6,9,12,6,9,12,6,9,12,3,3,3,5,5,5,10,10,10,16,16,16]⟩
  | 7 => ⟨15,6,xs7,[6,9,12,6,9,12,6,9,12,6,9,12,6,9,12,3,3,3,5,5,5,10,10,10,16,16,16,32,32,32]⟩
  | 8 => ⟨16,5,xs8,[6,12,18,25,6,12,18,25,6,12,18,25,6,12,18,25,3,3,3,3,5,5,5,5,10,10,10,10,20,20,20,20]⟩
  | 9 => ⟨20,6,xs9,[6,12,18,25,6,12,18,25,6,12,18,25,6,12,18,25,6,12,18,25,3,3,3,3,5,5,5,5,10,10,10,10,20,20,20,20,32,32,32,32]⟩
  | 10 => ⟨24,7,xs10,[6,12,18,25,6,12,18,25,6,12,18,25,6,12,18,25,6,12,18,25,6,12,18,25,3,3,3,3,5,5,5,5,10,10,10,10,20,20,20,20,32,32,32,32,64,64,64,64]⟩
  | 11 => ⟨25,7,xs11,[12,25,38,49,50,12,25,38,49,50,12,25,38,49,50,12,25,38,49,50,12,25,38,49,50,3,3,3,3,3,5,5,5,5,5,10,10,10,10,10,20,20,20,20,20,40,40,40,40,40]⟩
  | 12 => ⟨30,8,xs12,[12,18,25,33,38,12,18,25,33,38,12,18,25,33,38,12,18,25,33,38,12,18,25,33,38,12,18,25,33,38,3,3,3,3,3,5,5,5,5,5,10,10,10,10,10,20,20,20,20,20,40,40,40,40,40,48,48,48,48,48]⟩
  | _ => default
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape0 : lowerTest 12 5 xs0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape1 : lowerTest 25 7 xs1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape2 : lowerTest 48 8 xs2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape3 : lowerTest 42 9 xs3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape4 : lowerTest 20 6 xs4=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape5 : lowerTest 9 4 xs5=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape6 : lowerTest 12 5 xs6=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape7 : lowerTest 15 6 xs7=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape8 : lowerTest 16 5 xs8=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape9 : lowerTest 20 6 xs9=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape10 : lowerTest 24 7 xs10=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape11 : lowerTest 25 7 xs11=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape12 : lowerTest 30 8 xs12=true := by decide +kernel
def metadata : Nat → Nat × Nat × List Nat
  | 0 => (3,0,[1,32,128,16,4,8,64])
  | 1 => (3,0,[1,16,128,32,2,8,64])
  | 2 => (3,0,[1,16,32,128,2,4,64])
  | 3 => (3,0,[64,4,8,2,32,128,1])
  | 4 => (3,0,[64,2,8,4,16,128,1])
  | 5 => (3,0,[64,2,4,8,16,32,1])
  | 6 => (2,0,[64,2,4,8,16,32,128])
  | 7 => (12,0,[1,32,128,4,8,64])
  | 8 => (12,0,[1,16,128,2,8,64])
  | 9 => (2,0,[1,16,32,128,2,4,8])
  | 10 => (12,0,[1,16,32,2,4,64])
  | 11 => (10,2,[1,32,128,4,8,16,64])
  | 12 => (10,4,[1,16,128,2,8,32,64])
  | 13 => (10,8,[1,16,32,2,4,64,128])
  | 14 => (10,16,[64,4,8,32,128,1,2])
  | 15 => (10,32,[64,2,8,16,128,1,4])
  | 16 => (10,128,[64,2,4,16,32,1,8])
  | 17 => (1,0,[64,4,8,2,32,128])
  | 18 => (11,0,[8,128,64,1,2,32])
  | 19 => (11,0,[4,32,64,1,2,128])
  | 20 => (1,0,[64,2,8,4,16,128])
  | 21 => (11,0,[8,128,64,1,4,16])
  | 22 => (11,0,[2,16,64,1,4,128])
  | 23 => (1,0,[1,32,128,16,4,8])
  | 24 => (1,0,[1,16,128,32,2,8])
  | 25 => (1,0,[1,16,32,128,2,4])
  | 26 => (1,0,[64,2,4,8,16,32])
  | 27 => (11,0,[4,32,64,1,8,16])
  | 28 => (11,0,[2,16,64,1,8,32])
  | 29 => (9,16,[64,4,8,32,128,2])
  | 30 => (9,32,[64,2,8,16,128,4])
  | 31 => (9,128,[64,2,4,16,32,8])
  | 32 => (7,4,[1,128,16,8,32,64])
  | 33 => (7,8,[1,32,16,4,64,128])
  | 34 => (9,16,[64,4,8,32,128,1])
  | 35 => (7,2,[1,128,32,8,16,64])
  | 36 => (7,8,[1,16,32,2,64,128])
  | 37 => (9,32,[64,2,8,16,128,1])
  | 38 => (4,0,[1,128,16,32,8,64])
  | 39 => (7,2,[1,32,128,4,16,64])
  | 40 => (7,4,[1,16,128,2,32,64])
  | 41 => (9,128,[64,2,4,16,32,1])
  | 42 => (4,0,[1,32,16,128,4,64])
  | 43 => (4,0,[1,16,32,128,2,64])
  | 44 => (9,2,[1,32,128,4,8,64])
  | 45 => (7,32,[8,64,128,2,1,4])
  | 46 => (7,128,[4,64,32,2,1,8])
  | 47 => (9,4,[1,16,128,2,8,64])
  | 48 => (7,16,[8,64,128,4,1,2])
  | 49 => (7,128,[2,64,16,4,1,8])
  | 50 => (4,0,[64,8,2,4,128,1])
  | 51 => (9,2,[1,32,128,4,8,16])
  | 52 => (9,4,[1,16,128,2,8,32])
  | 53 => (9,8,[1,16,32,2,4,128])
  | 54 => (9,8,[1,16,32,2,4,64])
  | 55 => (7,16,[4,64,32,8,1,2])
  | 56 => (7,32,[2,64,16,8,1,4])
  | 57 => (4,0,[64,4,2,8,32,1])
  | 58 => (4,0,[64,2,4,8,16,1])
  | 59 => (8,0,[64,4,8,32,128])
  | 60 => (8,16,[64,4,8,32,128])
  | 61 => (8,32,[64,2,8,16,128])
  | 62 => (8,128,[64,2,4,16,32])
  | 63 => (6,32,[8,64,128,2,4])
  | 64 => (6,128,[4,64,32,2,8])
  | 65 => (8,0,[64,4,8,32,128])
  | 66 => (6,2,[1,128,32,8,64])
  | 67 => (6,32,[8,64,128,2,1])
  | 68 => (8,0,[128,1,8,32,64])
  | 69 => (6,2,[1,32,128,4,64])
  | 70 => (6,128,[4,64,32,2,1])
  | 71 => (6,16,[8,64,128,4,2])
  | 72 => (6,128,[2,64,16,4,8])
  | 73 => (6,4,[1,128,16,8,64])
  | 74 => (6,16,[8,64,128,4,1])
  | 75 => (8,0,[64,2,8,16,128])
  | 76 => (8,0,[128,1,8,16,64])
  | 77 => (6,4,[1,16,128,2,64])
  | 78 => (6,128,[2,64,16,4,1])
  | 79 => (0,0,[64,8,2,4,128])
  | 80 => (8,0,[8,64,128,2,1])
  | 81 => (6,4,[1,128,16,8,32])
  | 82 => (6,8,[1,32,16,4,128])
  | 83 => (6,2,[1,128,32,8,16])
  | 84 => (6,8,[1,16,32,2,128])
  | 85 => (0,0,[1,128,16,32,8])
  | 86 => (6,2,[1,32,128,4,16])
  | 87 => (6,4,[1,16,128,2,32])
  | 88 => (0,0,[1,32,16,128,4])
  | 89 => (0,0,[1,16,32,128,2])
  | 90 => (8,0,[1,32,128,4,8])
  | 91 => (8,2,[1,32,128,4,8])
  | 92 => (8,4,[1,16,128,2,8])
  | 93 => (6,16,[4,64,32,8,2])
  | 94 => (6,32,[2,64,16,8,4])
  | 95 => (6,8,[1,32,16,4,64])
  | 96 => (6,16,[4,64,32,8,1])
  | 97 => (6,8,[1,16,32,2,64])
  | 98 => (6,32,[2,64,16,8,1])
  | 99 => (0,0,[64,4,2,8,32])
  | 100 => (8,8,[1,16,32,2,4])
  | 101 => (5,0,[8,64,128,2])
  | 102 => (5,32,[8,64,128,2])
  | 103 => (5,128,[4,64,32,2])
  | 104 => (5,0,[8,64,128,4])
  | 105 => (5,16,[8,64,128,4])
  | 106 => (5,0,[8,128,64,1])
  | 107 => (5,2,[1,128,32,8])
  | 108 => (5,2,[1,32,128,4])
  | 109 => (5,4,[1,128,16,8])
  | 110 => (5,0,[4,64,32,8])
  | 111 => (5,16,[4,64,32,8])
  | 112 => (5,32,[2,64,16,8])
  | 113 => (5,8,[1,16,32,2])
  | _ => (0,0,[])

def embed (pins : List Nat) (v : Nat) : Nat :=
  pins.zipIdx.foldl (fun acc (item : Nat × Nat) => if v.testBit item.2 then acc ||| item.1 else acc) 0
def sample (j : Nat) :=
  let m := metadata j
  (chart m.1).samples.map (fun v => m.2.1 ||| embed m.2.2 v)
def supplied (j : Nat) := 0 :: (column j).1 :: raws.map (fun v => v &&& (column j).1)
def checked (j : Nat) : Bool :=
  let c := chart (metadata j).1
  let rs := sample j
  let y := obs rs (goal &&& (column j).1)
  (decide ((metadata j).1<13) && (column j).2==c.price) &&
    (y==((2^c.pairs-1)<<<c.pairs)) && y != 0 && y != top rs && decide c.inputs.Nodup &&
      (supplied j).all (fun w => let v:=obs rs w; v==0 || v==top rs || c.inputs.contains v)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps0 : (List.range 8).all (fun i => checked (0+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps8 : (List.range 8).all (fun i => checked (8+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps16 : (List.range 8).all (fun i => checked (16+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps24 : (List.range 8).all (fun i => checked (24+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps32 : (List.range 8).all (fun i => checked (32+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps40 : (List.range 8).all (fun i => checked (40+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps48 : (List.range 8).all (fun i => checked (48+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps56 : (List.range 8).all (fun i => checked (56+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps64 : (List.range 8).all (fun i => checked (64+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps72 : (List.range 8).all (fun i => checked (72+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps80 : (List.range 8).all (fun i => checked (80+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps88 : (List.range 8).all (fun i => checked (88+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps96 : (List.range 8).all (fun i => checked (96+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps104 : (List.range 8).all (fun i => checked (104+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps112 : (List.range 2).all (fun i => checked (112+i))=true := by decide +kernel
theorem maps (i : Fin 114) : checked i.val=true := by
  by_cases b0 : i.val < 8
  · have hh := List.all_eq_true.mp maps0 (i.val-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(i.val-0)=i.val by omega] using hh
  by_cases b8 : i.val < 16
  · have hh := List.all_eq_true.mp maps8 (i.val-8) (List.mem_range.mpr (by omega))
    simpa only [show 8+(i.val-8)=i.val by omega] using hh
  by_cases b16 : i.val < 24
  · have hh := List.all_eq_true.mp maps16 (i.val-16) (List.mem_range.mpr (by omega))
    simpa only [show 16+(i.val-16)=i.val by omega] using hh
  by_cases b24 : i.val < 32
  · have hh := List.all_eq_true.mp maps24 (i.val-24) (List.mem_range.mpr (by omega))
    simpa only [show 24+(i.val-24)=i.val by omega] using hh
  by_cases b32 : i.val < 40
  · have hh := List.all_eq_true.mp maps32 (i.val-32) (List.mem_range.mpr (by omega))
    simpa only [show 32+(i.val-32)=i.val by omega] using hh
  by_cases b40 : i.val < 48
  · have hh := List.all_eq_true.mp maps40 (i.val-40) (List.mem_range.mpr (by omega))
    simpa only [show 40+(i.val-40)=i.val by omega] using hh
  by_cases b48 : i.val < 56
  · have hh := List.all_eq_true.mp maps48 (i.val-48) (List.mem_range.mpr (by omega))
    simpa only [show 48+(i.val-48)=i.val by omega] using hh
  by_cases b56 : i.val < 64
  · have hh := List.all_eq_true.mp maps56 (i.val-56) (List.mem_range.mpr (by omega))
    simpa only [show 56+(i.val-56)=i.val by omega] using hh
  by_cases b64 : i.val < 72
  · have hh := List.all_eq_true.mp maps64 (i.val-64) (List.mem_range.mpr (by omega))
    simpa only [show 64+(i.val-64)=i.val by omega] using hh
  by_cases b72 : i.val < 80
  · have hh := List.all_eq_true.mp maps72 (i.val-72) (List.mem_range.mpr (by omega))
    simpa only [show 72+(i.val-72)=i.val by omega] using hh
  by_cases b80 : i.val < 88
  · have hh := List.all_eq_true.mp maps80 (i.val-80) (List.mem_range.mpr (by omega))
    simpa only [show 80+(i.val-80)=i.val by omega] using hh
  by_cases b88 : i.val < 96
  · have hh := List.all_eq_true.mp maps88 (i.val-88) (List.mem_range.mpr (by omega))
    simpa only [show 88+(i.val-88)=i.val by omega] using hh
  by_cases b96 : i.val < 104
  · have hh := List.all_eq_true.mp maps96 (i.val-96) (List.mem_range.mpr (by omega))
    simpa only [show 96+(i.val-96)=i.val by omega] using hh
  by_cases b104 : i.val < 112
  · have hh := List.all_eq_true.mp maps104 (i.val-104) (List.mem_range.mpr (by omega))
    simpa only [show 104+(i.val-104)=i.val by omega] using hh
  by_cases b112 : i.val < 114
  · have hh := List.all_eq_true.mp maps112 (i.val-112) (List.mem_range.mpr (by omega))
    simpa only [show 112+(i.val-112)=i.val by omega] using hh
  omega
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


def ordinary (a b : Nat) : Finset Nat := {a &&& b,a ||| b}
theorem id_op (a b z : Nat) (hz : z∈ordinary a b) : z=a &&& b ∨ z=a ||| b := by simpa [ordinary] using hz

open MonoRun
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

theorem cost_chart (j : Nat) (hj : j<13) : lowerTest (chart j).pairs (chart j).price (chart j).inputs = true := by
  by_cases h0 : j=0
  · subst j; exact shape0
  by_cases h1 : j=1
  · subst j; exact shape1
  by_cases h2 : j=2
  · subst j; exact shape2
  by_cases h3 : j=3
  · subst j; exact shape3
  by_cases h4 : j=4
  · subst j; exact shape4
  by_cases h5 : j=5
  · subst j; exact shape5
  by_cases h6 : j=6
  · subst j; exact shape6
  by_cases h7 : j=7
  · subst j; exact shape7
  by_cases h8 : j=8
  · subst j; exact shape8
  by_cases h9 : j=9
  · subst j; exact shape9
  by_cases h10 : j=10
  · subst j; exact shape10
  by_cases h11 : j=11
  · subst j; exact shape11
  by_cases h12 : j=12
  · subst j; exact shape12
  omega

theorem from_projected (rs : List Nat) {g : Nat} (nz : obs rs g ≠ 0) (nt : obs rs g ≠ top rs)
    {n S} (h : Paid17719.Reach conj g n S) {t : Finset Nat}
    (av : ∀ a∈S, obs rs a=0 ∨ obs rs a=top rs ∨ obs rs a∈t) :
    build ordinary {obs rs g} n t := by
  induction h generalizing t with
  | @out k S hg =>
    have m := ((av _ hg).resolve_left nz).resolve_left nt
    induction k with
    | zero => simpa only [build,Finset.singleton_subset_iff] using m
    | succ k ih => exact Or.inl ih
  | @gate k S a b d ha hb tail ih =>
    let z := conj d a b
    by_cases cheap : obs rs z=0 ∨ obs rs z=top rs ∨ obs rs z∈t
    · apply Or.inl
      apply ih
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl|old
      · exact cheap
      · exact av _ old
    · let A := obs rs a
      let B := obs rs b
      have trA := top_rules rs a
      have trB := top_rules rs b
      have va := av _ ha
      have vb := av _ hb
      have combine : obs rs z = conj d A B := obs_gate _ _ _ _
      have work : A∈t ∧ B∈t := by
        dsimp [A,B] at combine ⊢
        rcases va with a0|atop|ain <;> rcases vb with b0|btop|bin <;> cases d <;>
          simp_all [conj,Nat.and_comm,Nat.or_comm]
      have hop : obs rs z∈ordinary A B := by cases d <;> simp_all [ordinary,conj]
      refine Or.inr ⟨_, work.1,_,work.2,_,hop,ih ?_⟩
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl|old
      · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      · exact (av _ old).imp_right (Or.imp_right (Finset.mem_insert_of_mem))

theorem priced (j : Fin 114) {k : Nat}
    (run : Paid17719.Reach conj (goal &&& (column j.val).1) k {x | x∈supplied j.val}) :
    (column j.val).2 ≤ k := by
  let i := (metadata j.val).1
  let rs := sample j.val
  let c := chart i
  let y := obs rs (goal &&& (column j.val).1)
  have check := maps j
  change (decide (i<13) && ((column j.val).2==c.price) && (y==MonoBar.goal c.pairs) &&
    (y != 0) && (y != top rs) && decide c.inputs.Nodup &&
    (supplied j.val).all (fun w => (obs rs w==0 || obs rs w==top rs) || c.inputs.contains (obs rs w))) = true at check
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,List.all_eq_true,
    Bool.or_eq_true,List.contains_iff_mem] at check
  obtain ⟨⟨⟨⟨⟨⟨index,ep⟩,eg⟩,nz⟩,nt⟩,nd⟩,av⟩ := check
  have built := from_projected rs nz nt run (t:=c.inputs.toFinset) (by
    intro a ha
    rcases av _ ha with (zero|one)|wire
    · exact Or.inl zero
    · exact Or.inr (Or.inl one)
    · exact Or.inr (Or.inr (List.mem_toFinset.mpr wire)))
  change build ordinary {y} k c.inputs.toFinset at built
  rw [eg] at built
  obtain ⟨t,sub,live⟩ := compress built
  let xs := c.inputs.filter (fun v => decide (v∈t))
  have eq : xs.toFinset=t := by
    ext v
    simp only [xs,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  rw [← eq] at live
  obtain ⟨n,hn,lo⟩ := run_of_live (ws:=xs) (nd.filter _) live
  by_contra! small
  have hx : xs∈c.inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have cheaper : n<c.price := by omega
  exact not_run (cost_chart i index) hx cheaper lo
end PEqualNP.Outside.L_meta_18187.Prices
namespace PEqualNP.Outside.L_meta_18187.Flow
open Paid17719

variable {α : Type} [DecidableEq α]
variable (op : Bool → α → α → α) (fire : Bool → α → α → Bool) (g : α)

inductive Seen : Bool → Nat → Set α → Prop
  | done {k S} : g∈S → Seen true k S
  | gate {seen k S a b} (d : Bool) : a∈S → b∈S →
      Seen (seen || fire d a b) k (insert (op d a b) S) → Seen seen (k+1) S

inductive Uses : Bool → Nat → Finset α → Prop
  | done : Uses true 0 {g}
  | gate {seen k a b r} (d : Bool) (hn : op d a b ∉ insert a (insert b r)) :
      Uses (seen || fire d a b) k (insert (op d a b) r) →
      Uses seen (k+1) (insert a (insert b r))

variable {op fire g}

theorem unroll {seen k s} (h : Uses op fire g seen k s) {S : Set α} (hs : ∀ x∈s, x∈S) :
    Reach op g k S := by
  induction h generalizing S with
  | done => exact .out (hs g (by simp))
  | @gate seen k a b r d hn tail ih =>
    refine .gate d (hs a (by simp)) (hs b (by simp)) (ih ?_)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|old
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hs _ (by simp [old]))

theorem cardinal {seen k s} (h : Uses op fire g seen k s) : s.card≤k+1 := by
  induction h with
  | done => simp
  | @gate seen k a b r d hn tail ih =>
    have hn' : op d a b ∉ r := fun h => hn (by simp [h])
    rw [Finset.card_insert_of_notMem hn'] at ih
    have h1 := Finset.card_insert_le a (insert b r)
    have h2 := Finset.card_insert_le b r
    omega

theorem extract {seen k S} (h : Seen op fire g seen k S) :
    (∃ u<k, Reach op g u S) ∨ (∃ s : Finset α, (∀ x∈s, x∈S) ∧ Uses op fire g seen k s) := by
  classical
  induction h with
  | @done k S hg =>
    cases k with
    | zero => exact Or.inr ⟨{g},by simpa,.done⟩
    | succ k => exact Or.inl ⟨0,by omega,.out hg⟩
  | @gate seen k S a b d ha hb tail ih =>
    rcases ih with ⟨u,hu,run⟩|⟨t,ht,cont⟩
    · exact Or.inl ⟨u+1,by omega,.gate d ha hb run⟩
    · by_cases sub : ∀ x∈t, x∈S
      · exact Or.inl ⟨k,by omega,unroll cont sub⟩
      · let z := op d a b
        have hz : z∈t := by
          by_contra miss
          apply sub
          intro x hx
          rcases Set.mem_insert_iff.mp (ht x hx) with eq | old
          · change x=z at eq
            exact False.elim (miss (eq ▸ hx))
          · exact old
        have hout : z∉S := by
          intro x
          apply sub
          intro w hw
          exact (Set.mem_insert_iff.mp (ht _ hw)).elim (fun e => e.symm ▸ x) id
        let r := t.erase z
        have hr : ∀ x∈r, x∈S := by
          intro x hx
          obtain ⟨neq,hm⟩ := Finset.mem_erase.mp hx
          exact (Set.mem_insert_iff.mp (ht _ hm)).resolve_left neq
        have source : ∀ x∈insert a (insert b r), x∈S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl|hx
          · exact ha
          rcases Finset.mem_insert.mp hx with rfl|hx
          · exact hb
          · exact hr _ hx
        refine Or.inr ⟨_, source,Uses.gate d (fun h => hout (source _ h)) ?_⟩
        change Uses op fire g (seen || fire d a b) k (insert z (t.erase z))
        rw [Finset.insert_erase hz]
        exact cont

end PEqualNP.Outside.L_meta_18187.Flow
namespace PEqualNP.Outside.L_meta_18187.Flow
open Paid17719

section Contract

variable {α β : Type} [DecidableEq α]
variable {op : Bool → α → α → α} {mix : Bool → β → β → β}
variable {fire : Bool → α → α → Bool} {g : α}
variable (image : α → β) (cost : α → Nat) (consts : Set β)

theorem contract {seen k s} (h : Uses op fire g seen k s)
    (unit : ∀ a, cost a ≤ 1) (target : cost g=0)
    (closed : ∀ d a b, cost a=1 → cost b=1 → cost (op d a b)=1)
    (cheap : ∀ d a b, (cost a=1 ∨ cost b=1) →
      image (op d a b)=image a ∨ image (op d a b)=image b ∨ image (op d a b)∈consts)
    (hom : ∀ d a b, image (op d a b)=mix d (image a) (image b)) {T : Set β}
    (hc : consts ⊆ T) (av : ∀ a∈s, image a∈T) :
    ∃ n, Reach mix (image g) n T ∧ n + ∑ a∈s, cost a ≤ k := by
  classical
  induction h generalizing T with
  | done => exact ⟨0,.out (av g (by simp)),by simp [target]⟩
  | @gate seen k a b r d hn tail ih =>
    let z := op d a b
    have hz : z∉r := fun hm => hn (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    have ha : image a∈T := av _ (by simp)
    have hb : image b∈T := av _ (by simp)
    have hr : ∀ v∈r, image v∈T := fun v mem => av _ (by simp [mem])
    have si (x : α) (A : Finset α) :
        (∑ u∈insert x A,cost u) ≤ cost x+∑u∈A,cost u := by
      by_cases hm : x∈A
      · rw [Finset.insert_eq_of_mem hm]; omega
      · rw [Finset.sum_insert hm]
    have c₁ := si a (insert b r)
    have c₂ := si b r
    by_cases cut : cost a=1 ∨ cost b=1
    · have vz : image z∈T := by
        rcases cheap d a b cut with x|x|x
        · exact x.symm ▸ ha
        · exact x.symm ▸ hb
        · exact hc x
      obtain ⟨n,hnn,bd⟩ := ih hc (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl|old
        · exact vz
        · exact hr _ old)
      change n + ∑ u∈insert z r, cost u ≤ k at bd
      rw [Finset.sum_insert hz] at bd
      have dc : cost a + cost b ≤ 1+cost z := by
        have ba := unit a
        have bb := unit b
        by_cases oneA : cost a=1 <;> by_cases oneB : cost b=1
        · have both := closed d a b oneA oneB
          change cost z=1 at both
          omega
        all_goals omega
      exact ⟨n,hnn,by omega⟩
    · have ca : cost a = 0 := by have := unit a; omega
      have cb : cost b = 0 := by have := unit b; omega
      let Z := mix d (image a) (image b)
      have new : image z=Z := hom d a b
      obtain ⟨n,hnn,bd⟩ := ih (T:=insert Z T) (Set.Subset.trans hc (Set.subset_insert _ _)) (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl|old
        · exact new.symm ▸ Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hr _ old))
      change n + ∑ u∈insert z r, cost u ≤ k at bd
      rw [Finset.sum_insert hz] at bd
      exact ⟨n+1,.gate d ha hb hnn,by omega⟩
end Contract
end PEqualNP.Outside.L_meta_18187.Flow
namespace PEqualNP.Outside.L_meta_18187.Charge
open Flow Paid17719

def conj (d : Bool) (a b : Nat) := if d then a &&& b else a ||| b
def clip (d v : Nat) := v &&& d
def cost (d v : Nat) : Nat := if clip d v=0 ∨ clip d v=d then 1 else 0
theorem cost_one (d v : Nat) : cost d v=1 ↔ clip d v=0 ∨ clip d v=d := by
  unfold cost; split <;> simp_all
theorem clip_hom (d : Nat) (op : Bool) (a b : Nat) :
    clip d (conj op a b)=conj op (clip d a) (clip d b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases op <;> cases u : a.testBit i <;> cases v : b.testBit i <;> cases w : d.testBit i <;>
    simp [clip,conj,u,v,w]
theorem absorbed (d a : Nat) :
    (clip d a &&& d=clip d a) ∧ (d &&& clip d a=clip d a) ∧
    (clip d a ||| d=d) ∧ (d ||| clip d a=d) := by
  repeat' constructor
  all_goals
    apply Nat.eq_of_testBit_eq
    intro i
    cases x : a.testBit i <;> cases y : d.testBit i <;> simp [clip,x,y]
theorem cheap (d : Nat) (e : Bool) (a b : Nat) (h : cost d a=1 ∨ cost d b=1) :
    clip d (conj e a b)=clip d a ∨ clip d (conj e a b)=clip d b := by
  rw [clip_hom]
  have aa := absorbed d a
  have bb := absorbed d b
  rcases h with ha|hb
  · rcases (cost_one _ _).mp ha with h|h <;> cases e <;> simp_all [conj]
  · rcases (cost_one _ _).mp hb with h|h <;> cases e <;> simp_all [conj]
theorem nonconstant {n d : Nat} (h : clip d n≠0) (v : clip d n≠d) : cost d n=0 := by simp [cost,h,v]
theorem count_as_sum (d : Nat) (ws : List Nat) (hn : ws.Nodup) :
    ws.countP (fun v => (clip d v == 0) || (clip d v == d)) = ∑ v∈ws.toFinset, cost d v := by
  induction ws with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hn
    simp only [List.countP_cons,List.toFinset_cons,Finset.sum_insert (by simpa using fresh : a∉xs.toFinset),← ih nd]
    by_cases ha : clip d a=0 <;> by_cases hb : clip d a=d <;> simp_all [cost] <;> omega
theorem charged {g d k : Nat} {fire : Bool → Nat → Nat → Bool} {seen : Bool} {ws : List Nat}
    (h : Uses conj fire g seen k ws.toFinset) (nd : ws.Nodup) (nc : cost d g=0)
    (T : Set Nat) (av : ∀ w∈ws, clip d w∈T) :
    ∃ n, Reach conj (clip d g) n T ∧
      n + ws.countP (fun v => (clip d v == 0) || (clip d v == d)) ≤ k := by
  rw [count_as_sum d ws nd]
  apply Flow.contract (clip d) (cost d) (∅ : Set Nat) h (fun a => by unfold cost; split <;> omega) nc
  · intro op a b ca cb
    rcases cheap d op a b (Or.inl ca) with x|x
    · simpa only [cost,x] using ca
    · simpa only [cost,x] using cb
  · intro e a b hh
    exact (cheap d e a b hh).imp_right Or.inl
  · exact clip_hom d
  · exact Set.empty_subset _
  · exact fun v hm => av v (List.mem_toFinset.mp hm)
end PEqualNP.Outside.L_meta_18187.Charge
namespace PEqualNP.Outside.L_meta_18187.Prep
open Paid17719
def conj (d : Bool) (a b : Nat) := if d then a &&& b else a ||| b
def produce (d a b : Nat) := if d=0 then a &&& b else a ||| b
theorem prod_conj (d a b : Nat) : produce d a b=conj (decide (d=0)) a b := by
  by_cases h : d=0 <;> simp [produce,conj,h]
inductive Builds (roots : List Nat) : Nat → List Nat → Prop
  | start : Builds roots 0 roots
  | put {k B a b} (d : Bool) : Builds roots k B → a∈B → b∈B → Builds roots (k+1) (conj d a b :: B)

theorem append_run {raw m B} (prep : Builds raw m B) {g k} (tail : Reach conj g k {w | w∈B}) :
    Reach conj g (m+k) {w | w∈raw} := by
  induction prep generalizing k with
  | start => simpa using tail
  | @put m B a b d built ha hb ih =>
    have rr : Reach conj g k (insert (conj d a b) {w | w∈B}) := by
      convert tail using 1
      ext w; simp
    have c := ih (.gate d ha hb rr)
    simpa only [Nat.succ_add,Nat.add_succ] using c

def update (bank : List Nat) (mask d : Nat) (p : Bool × List Nat) (item : Nat × Nat) :=
  let (c,i) := item
  if mask.testBit i then
    let a := bank.getD (c%32) 0 &&& d
    let b := bank.getD (c/32%32) 0 &&& d
    (p.1 && p.2.contains a && p.2.contains b,produce (c/1024) a b :: p.2)
  else p
theorem ok_initial (bank : List Nat) (mask d : Nat) (cs : List (Nat × Nat)) (p : Bool × List Nat)
    (h : (cs.foldl (update bank mask d) p).1=true) : p.1=true := by
  induction cs generalizing p with
  | nil => exact h
  | cons a cs ih =>
    have e := ih (update bank mask d p a) h
    cases sel : mask.testBit a.2 <;> simp [update,sel] at e <;> tauto

theorem make (bank raw : List Nat) (mask d : Nat) (cs : List (Nat × Nat)) {p : Bool × List Nat} {k}
    (start : Builds raw k p.2) (h : (cs.foldl (update bank mask d) p).1=true) :
    Builds raw (k+cs.countP (fun (x : Nat × Nat) => mask.testBit x.2)) (cs.foldl (update bank mask d) p).2 := by
  induction cs generalizing k p with
  | nil => simpa using start
  | cons item cs ih =>
    rcases item with ⟨c,i⟩
    let next := update bank mask d p (c,i)
    have hn : next.1=true := ok_initial bank mask d cs next h
    cases sel : mask.testBit i with
    | false =>
      have eq : next=p := by simp [next,update,sel]
      have later := ih (p:=next) (k:=k) (eq.symm ▸ start) h
      simpa only [List.countP_cons,sel,Bool.false_eq_true,if_false,List.foldl_cons,Nat.add_zero,next] using later
    | true =>
      let a := bank.getD (c%32) 0 &&& d
      let b := bank.getD (c/32%32) 0 &&& d
      have m : (p.1 && p.2.contains a && p.2.contains b)=true := by simpa [a,b,next,update,sel] using hn
      have A : a∈p.2 := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp m).1).2
      have B : b∈p.2 := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp m).2
      have step : Builds raw (k+1) next.2 := by
        change Builds raw (k+1) (update bank mask d p (c,i)).2
        simp only [update,sel,if_true]
        rw [prod_conj]
        exact .put _ start A B
      have later := ih (p:=next) step h
      simpa [List.countP_cons,sel,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using later
end PEqualNP.Outside.L_meta_18187.Prep
namespace PEqualNP.Outside.L_meta_18187.Cut
open Paid17719 Flow

def small (k : Nat) (child rest : List Nat) (a b z : Nat) (rule : Bool × Nat × Nat × Nat × List Nat) :=
  let (valid,d,price,paid,B) := rule
  let extra := !(B.contains (z &&& d))
  let c := child.countP fun v => (v &&& d == 0) || (v &&& d == d)
  valid && decide (k+paid+extra.toNat < price+c) &&
    (rest.all fun v => B.contains (v &&& d)) &&
    (!extra || (B.contains (a &&& d) && B.contains (b &&& d)))
theorem reject {raw proj : List Nat} {k n g d price a b : Nat} {op : Bool} {seen fire}
    {rest : List Nat} (letZ : Nat) (ez : letZ=Charge.conj op a b)
    (built : Prep.Builds raw n proj) (nonconst : Charge.cost d g=0)
    (floor : ∀ m, Reach Charge.conj (Charge.clip d g) m {w | w∈raw} → price≤m)
    (nd : (letZ::rest).Nodup)
    (cut : small k (letZ::rest) rest a b letZ (true,d,price,n,proj)=true) :
    ¬ Uses Charge.conj fire g seen k (letZ::rest).toFinset := by
  intro tail
  let ex := !(proj.contains (letZ &&& d))
  let c := (letZ::rest).countP (fun v => v &&& d == 0 || v &&& d == d)
  change (((true && decide (k+n+ex.toNat < price+c)) &&
    rest.all (fun v => proj.contains (v &&& d))) &&
    (!ex || (proj.contains (a &&& d) && proj.contains (b &&& d))))=true at cut
  simp only [Bool.true_and,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
     Bool.or_eq_true,List.contains_iff_mem] at cut
  obtain ⟨⟨bound,sup⟩,buy⟩ := cut
  have conclude (P : List Nat) (hP : Prep.Builds raw (n+ex.toNat) P)
      (av : ∀ v∈letZ::rest, Charge.clip d v∈P) : False := by
    obtain ⟨q,hr,le⟩ := Charge.charged tail nd nonconst {x | x∈P} av
    have lo := floor _ (Prep.append_run hP hr)
    change q+c≤k at le
    omega
  cases hx : proj.contains (letZ &&& d) with
  | true =>
    have ee : ex=false := by simp only [ex,hx] <;> rfl
    apply conclude proj (by simpa [ee] using built)
    intro v hv
    rcases List.mem_cons.mp hv with rfl|old
    · exact List.contains_iff_mem.mp hx
    · exact sup _ old
  | false =>
    have ee : ex=true := by simp only [ex,hx] <;> rfl
    have ab : a &&& d∈proj ∧ b &&& d∈proj := by simpa [ee] using buy
    let w := Charge.clip d letZ
    have eq : w=Prep.conj op (Charge.clip d a) (Charge.clip d b) := by
      change Charge.clip d letZ = _
      rw [ez]
      exact Charge.clip_hom d op a b
    apply conclude (w::proj)
    · rw [ee]; change Prep.Builds raw (n+1) (w::proj)
      rw [eq]; exact .put op built ab.1 ab.2
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|old
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sup _ old)
end PEqualNP.Outside.L_meta_18187.Cut
namespace PEqualNP.Outside.L_meta_18187.Window
open Flow Paid17719
def wd (ds : List Nat) : Nat := ds.foldl (fun x y => (x <<< 60) ||| y) 0
def raws : List Nat := [(wd [43690,768614336404564650,768614336404564650,768614336404564650,768614336404564650]),(wd [52428,922337203685477580,922337203685477580,922337203685477580,922337203685477580]),(wd [61680,1085102592571150095,67818912035696880,1085102592571150095,67818912035696880]),(wd [65280,1148435428713435120,71777214294589695,4486075893411855,1081144290312257280]),(wd [65535,17591917613055,1080865010063769855,1148417973697904655,1152640033925038080]),(wd [65535,1152903912420806655,1152920405095219455,1152921435887370255,1152921500311879680]),(wd [65535,1152921504606842880,255,1152921504606846960,0]),(wd [65535,1152921504606846975,1152921504606846720,0,0])]
def goal : Nat := (wd [65534,1152903912152363007,1080858412725545727,1148417836258951119,1080576916272840704])
def full : Nat := (wd [65535,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975])
def positive : List Nat := [17,18,33,36,66,68,72,129,136]
def negative : List Nat := [15,28,42,56,65,134,148,162,240]
def edgeProbes : List (Nat × Nat × Nat) := [(17,1,16),(18,2,16),(33,1,32),(36,4,32),(66,2,64),(68,4,64),(72,8,64),(129,1,128),(136,8,128)]

def collision (a b : Nat) := edgeProbes.any fun (e,u,v) =>
  a.testBit e && b.testBit e && ((!a.testBit u && !b.testBit u) || (!a.testBit v && !b.testBit v))
def produce (d a b : Nat) := if d=0 then a &&& b else a ||| b
def execute (start : List Nat) (cs : List Nat) := cs.foldl (fun B c =>
  B ++ [produce (c/1024) (B.getD (c%32) 0) (B.getD (c/32%32) 0)]) start
def supply : List Nat → Nat → List Nat
  | [],_ => []
  | w::ws,m => if m%2=1 then w::supply ws (m/2) else supply ws (m/2)
def conj (d : Bool) (a b : Nat) := if d then a &&& b else a ||| b
def fire (d : Bool) (a b : Nat) := d && collision a b
theorem commute (d : Bool) (a b : Nat) : conj d a b=conj d b a := by cases d <;> simp [conj,Nat.and_comm,Nat.or_comm]
theorem event_swap (d : Bool) (a b : Nat) : fire d a b=fire d b a := by
  unfold fire collision
  congr 1
  apply congrArg (List.any edgeProbes)
  funext t
  rcases t with ⟨e,u,v⟩
  simp only [Bool.and_comm,Bool.and_left_comm,Bool.and_assoc]
theorem no_zero {g k seen s} (h : Uses conj fire g seen k s) (ng : g≠0) : 0∉s := by
  induction h with
  | done => simpa [eq_comm] using ng
  | @gate seen k a b r d fresh tail ih =>
    intro hm
    rcases Finset.mem_insert.mp hm with za|hm
    · subst a; cases d <;> simp [conj] at fresh
    rcases Finset.mem_insert.mp hm with zb|hm
    · subst b; cases d <;> simp [conj] at fresh
    · exact ih (Finset.mem_insert_of_mem hm)

theorem sep_gate (p n : Nat) {d : Bool} {a b : Nat}
    (h : (conj d a b).testBit p=true ∧ (conj d a b).testBit n=false) :
    (a.testBit p=true ∧ a.testBit n=false) ∨ (b.testBit p=true ∧ b.testBit n=false) := by
  cases d <;> cases ap : a.testBit p <;> cases an : a.testBit n <;>
    cases bp : b.testBit p <;> cases bn : b.testBit n <;> simp_all [conj]
theorem sep_necessary {g seen k s} (h : Uses conj fire g seen k s) (p n : Nat)
    (hp : g.testBit p=true) (hn : g.testBit n=false) :
    ∃ a∈s, a.testBit p=true ∧ a.testBit n=false := by
  induction h with
  | done => exact ⟨g,by simp,hp,hn⟩
  | @gate seen k a b r d fresh tail ih =>
    obtain ⟨z,hz,sep⟩ := ih
    rcases Finset.mem_insert.mp hz with rfl|already
    · rcases sep_gate p n sep with A|B
      · exact ⟨a,by simp,A⟩
      · exact ⟨b,by simp,B⟩
    · exact ⟨z,by simp [already],sep⟩

def sep (ws : List Nat) := positive.all (fun p => negative.all (fun n =>
    ws.any (fun w => w.testBit p && !w.testBit n)))
theorem goal_polarity : (∀ p∈positive,goal.testBit p=true) ∧ (∀ n∈negative,goal.testBit n=false) := by decide
theorem cover {seen k ws} (h : Uses conj fire goal seen k (List.toFinset ws)) : sep ws=true := by
  apply List.all_eq_true.mpr
  intro p hp
  apply List.all_eq_true.mpr
  intro n hn
  obtain ⟨a,ha,yes,no⟩ := sep_necessary h p n (goal_polarity.1 p hp) (goal_polarity.2 n hn)
  exact List.any_eq_true.mpr ⟨a,List.mem_toFinset.mp ha,by simp [yes,no]⟩
set_option maxRecDepth 8192 in
theorem root_unique : ∀ ws∈raws.sublists, sep ws=true → ws=raws := by decide +kernel
theorem root_live {k} (h : Seen conj fire goal false k {v | v=0 ∨ v∈raws})
    (minimal : ∀ n<k, ¬ Reach conj goal n {v | v=0 ∨ v∈raws}) : Uses conj fire goal false k raws.toFinset := by
  rcases Flow.extract h with ⟨n,small,bad⟩ | ⟨s,sub,live⟩
  · exact False.elim (minimal n small bad)
  have nz := no_zero live (by decide)
  let ws := raws.filter (fun w => decide (w∈s))
  have eq : ws.toFinset=s := by
    ext v
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    constructor
    · exact And.right
    · intro hv
      rcases sub _ hv with z|old
      · subst v; exact False.elim (nz hv)
      · exact ⟨old,hv⟩
  have live' : Uses conj fire goal false k ws.toFinset := eq.symm ▸ live
  have allw := root_unique ws (List.mem_sublists.mpr List.filter_sublist) (cover live')
  exact allw ▸ live'
end PEqualNP.Outside.L_meta_18187.Window
namespace PEqualNP.Outside.L_meta_18187.Window
open Flow
def kept (ws : List Nat) (a b dr : Nat) :=
  ws.filter fun w => !((dr.testBit 0 && w==a) || (dr.testBit 1 && w==b))
theorem mask_of {ws : List Nat} {a b : Nat} {r : Finset Nat}
    (hs : ws.toFinset=insert a (insert b r)) :
    ∃ dr∈([0,1,2,3] : List Nat), (kept ws a b dr).toFinset=r := by
  have mem (x : Nat) : x∈ws ↔ x=a ∨ x=b ∨ x∈r := by
    rw [← List.mem_toFinset,hs]
    simp
  have check (i : Nat) (im : i∈([0,1,2,3] : List Nat))
      (p : i.testBit 0= !decide (a∈r)) (q : i.testBit 1= !decide (b∈r)) :
      ∃ dr∈([0,1,2,3] : List Nat), (kept ws a b dr).toFinset=r := by
    refine ⟨i,im,?_⟩
    ext x
    by_cases xa : x=a <;> by_cases xb : x=b <;> by_cases ar : a∈r <;> by_cases br : b∈r <;>
      simp_all [kept,p,q,mem]
  by_cases ha : a∈r <;> by_cases hb : b∈r
  · exact check 0 (by decide) (by simp [ha]) (by simp [hb] <;> decide)
  · exact check 2 (by decide) (by simp [ha]) (by simp [hb] <;> decide)
  · exact check 1 (by decide) (by simp [ha]) (by simp [hb] <;> decide)
  · exact check 3 (by decide) (by simp [ha]) (by simp [hb] <;> decide)

theorem decompose {g k seen s} (h : Uses conj fire g seen (k+1) s) :
    ∃ a b d r, s=insert a (insert b r) ∧ conj d a b∉s ∧
      Uses conj fire g (seen || fire d a b) k (insert (conj d a b) r) := by
  cases h with
  | gate d hn h => exact ⟨_,_,d,_,rfl,hn,h⟩
theorem sorted_decompose {g k seen s} (h : Uses conj fire g seen (k+1) s) :
    ∃ a b d r, a≤b ∧ s=insert a (insert b r) ∧ conj d a b∉s ∧
      Uses conj fire g (seen || fire d a b) k (insert (conj d a b) r) := by
  obtain ⟨a,b,d,r,hs,hn,tail⟩ := decompose h
  rcases le_total a b with ab|ba
  · exact ⟨a,b,d,r,ab,hs,hn,tail⟩
  · refine ⟨b,a,d,r,ba,hs.trans (Finset.insert_comm _ _ _),?_,?_⟩
    · rwa [commute d b a]
    · rwa [commute d b a,event_swap d b a]
theorem advance {g k seen ws} (nd : List.Nodup ws) (h : Uses conj fire g seen (k+1) ws.toFinset) :
    ∃ a∈ws, ∃ b∈ws, a≤b ∧ ∃ d∈([0,1] : List Nat), ∃ drop∈([0,1,2,3] : List Nat),
      let z := produce d a b
      let child := z :: kept ws a b drop
      child.Nodup ∧ Uses conj fire g (seen || (d==0 && collision a b)) k child.toFinset := by
  obtain ⟨a,b,op,r,ab,hs,hn,tail⟩ := sorted_decompose h
  obtain ⟨drop,hd,eq⟩ := mask_of hs
  have nc : conj op a b∉kept ws a b drop := by
    intro hz
    apply hn
    rw [hs]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (eq ▸ List.mem_toFinset.mpr hz))
  have hmA : a∈ws := List.mem_toFinset.mp (hs.symm ▸ (by simp : a∈insert a (insert b r)))
  have hmB : b∈ws := List.mem_toFinset.mp (hs.symm ▸ (by simp : b∈insert a (insert b r)))
  have valid := List.nodup_cons.mpr ⟨nc,nd.filter _⟩
  have next : Uses conj fire g (seen || fire op a b) k ((conj op a b :: kept ws a b drop).toFinset) := by
    simpa only [List.toFinset_cons,eq] using tail
  refine ⟨a,hmA,b,hmB,ab,if op then 0 else 1,?_,drop,hd,?_⟩
  · cases op <;> decide
  · cases op <;> simpa [produce,conj,fire] using And.intro valid next
end PEqualNP.Outside.L_meta_18187.Window
namespace PEqualNP.Outside.L_meta_18187.Prefix
open Flow Paid17719
def produce (d a b : Nat) := if d=0 then a &&& b else a ||| b
def execute (start : List Nat) (cs : List Nat) := cs.foldl (fun B c =>
  B ++ [produce (c/1024) (B.getD (c%32) 0) (B.getD (c/32%32) 0)]) start
def supply : List Nat → Nat → List Nat
  | [],_ => []
  | w::ws,m => if m%2=1 then w::supply ws (m/2) else supply ws (m/2)

def conj (d : Bool) (a b : Nat) := if d then a &&& b else a ||| b
def stock (full : Nat) (bank : List Nat) : Set Nat := {w|w=0 ∨ w=full ∨ w∈bank}
theorem get_stock (full : Nat) (ws : List Nat) (j : Nat) : ws.getD j 0∈stock full ws := by
  by_cases hi : j<ws.length
  · exact Or.inr (Or.inr (by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] using List.getElem_mem hi))
  · exact Or.inl (List.getD_eq_default _ _ (by omega))
theorem stock_step (f : Nat) (w : List Nat) (z : Nat) : stock f (w++[z])=insert z (stock f w) := by
  ext x
  simp [stock]
  tauto
theorem produce_conj (d a b : Nat) : produce d a b=conj (decide (d=0)) a b := by
  by_cases e : d=0 <;> simp [produce,conj,e]
theorem prepend (full : Nat) {g} (codes : List Nat) (ws : List Nat) {k}
    (tail : Reach conj g k (stock full (execute ws codes))) :
    Reach conj g (codes.length+k) (stock full ws) := by
  induction codes generalizing ws with
  | nil => simpa [execute] using tail
  | cons c cs ih =>
    let a := ws.getD (c%32) 0
    let b := ws.getD (c/32%32) 0
    let z := produce (c/1024) a b
    have rr := ih (ws++[z]) tail
    rw [stock_step] at rr
    have zz : z=conj (decide (c/1024=0)) a b := produce_conj _ _ _
    rw [zz] at rr
    have more := Reach.gate (decide (c/1024=0)) (get_stock full ws (c%32)) (get_stock full ws (c/32%32)) rr
    simpa only [List.length_cons,Nat.succ_add] using more
theorem supplied_mem {ws : List Nat} {m x : Nat} (hx : x∈supply ws m) : x∈ws := by
  induction ws generalizing m with
  | nil => simp [supply] at hx
  | cons a tail ih =>
    by_cases e : m%2=1
    · simp only [supply,e,if_true,List.mem_cons] at hx
      exact hx.imp_right (fun h => List.mem_cons_of_mem a (ih h)) |> fun h => h.elim (fun eq => List.mem_cons.mpr (Or.inl eq)) id
    · exact List.mem_cons_of_mem _ (ih (by simpa [supply,e] using hx))

theorem old {full g budget n k : Nat} {code raws child : List Nat}
    (floor : ∀ u, Reach conj g u (stock full raws) → budget≤u)
    (len : n+code.length=budget) (left : k+1=n) {seen fire}
    (h : Uses conj fire g seen k child.toFinset)
    (all : ∀ v∈child, v∈stock full (execute raws code)) : False := by
  have rr := unroll h (S:=stock full (execute raws code)) (fun v hv => all _ (List.mem_toFinset.mp hv))
  have result := floor _ (prepend full code raws rr)
  omega

theorem get_map (img : Nat → Nat) (zero : img 0=0) (ws : List Nat) (i : Nat) :
    (ws.map img).getD i 0=img (ws.getD i 0) := by
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? <;> simp [zero]

theorem exec_map (img : Nat → Nat) (zero : img 0=0)
    (comm : ∀ d a b, img (produce d a b)=produce d (img a) (img b)) (cs xs : List Nat) :
    (execute xs cs).map img=execute (xs.map img) cs := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    change (execute (xs++[_]) cs).map img=execute ((xs.map img)++[_]) cs
    rw [ih]
    simp only [List.map_append,List.map_cons,List.map_nil,comm,get_map img zero]
theorem supply_map (img : Nat → Nat) (ws : List Nat) (m : Nat) :
    (supply ws m).map img=supply (ws.map img) m := by
  induction ws generalizing m with
  | nil => rfl
  | cons x xs ih => by_cases e : m%2=1 <;> simp [supply,e,ih]

theorem uses_map {α β : Type} [DecidableEq α] [DecidableEq β]
    {op : Bool → α → α → α} {mix : Bool → β → β → β}
    {fa : Bool → α → α → Bool} {fb : Bool → β → β → Bool}
    {g s k seen} (img : α → β) (inj : Function.Injective img)
    (opmap : ∀ d a b, img (op d a b)=mix d (img a) (img b))
    (event : ∀ d a b, fa d a b=fb d (img a) (img b))
    (h : Uses op fa g seen k s) : Uses mix fb (img g) seen k (s.image img) := by
  induction h with
  | done => simpa only [Finset.image_singleton] using (Uses.done (op:=mix) (fire:=fb) (g:=img g))
  | @gate v k a b r d fresh tail ih =>
    simp only [Finset.image_insert] at ih ⊢
    apply Uses.gate d
    · rw [← opmap]
      intro m
      rcases Finset.mem_insert.mp m with eq|m
      · exact fresh (Finset.mem_insert.mpr (Or.inl (inj eq)))
      rcases Finset.mem_insert.mp m with eq|m
      · exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (inj eq))))
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp m
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (inj eq ▸ hx)))
    · simpa only [opmap,event] using ih
end PEqualNP.Outside.L_meta_18187.Prefix
namespace PEqualNP.Outside.L_meta_18187.Sym
def wd (ds : List Nat) : Nat := ds.foldl (fun x y => (x <<< 60) ||| y) 0
def raws : List Nat := [(wd [43690,768614336404564650,768614336404564650,768614336404564650,768614336404564650]),(wd [52428,922337203685477580,922337203685477580,922337203685477580,922337203685477580]),(wd [61680,1085102592571150095,67818912035696880,1085102592571150095,67818912035696880]),(wd [65280,1148435428713435120,71777214294589695,4486075893411855,1081144290312257280]),(wd [65535,17591917613055,1080865010063769855,1148417973697904655,1152640033925038080]),(wd [65535,1152903912420806655,1152920405095219455,1152921435887370255,1152921500311879680]),(wd [65535,1152921504606842880,255,1152921504606846960,0]),(wd [65535,1152921504606846975,1152921504606846720,0,0])]
def goal : Nat := (wd [65534,1152903912152363007,1080858412725545727,1148417836258951119,1080576916272840704])
def full : Nat := (wd [65535,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975])
private def autChunk0 : List (List Nat) := [[0,1,2,3,4,5,6,7],[0,1,3,2,4,7,6,5],[0,2,1,3,5,4,6,7],[0,2,3,1,5,7,6,4],[0,3,1,2,7,4,6,5],[0,3,2,1,7,5,6,4],[6,4,5,7,1,2,0,3],[6,4,7,5,1,3,0,2],[6,5,4,7,2,1,0,3],[6,5,7,4,2,3,0,1],[6,7,4,5,3,1,0,2],[6,7,5,4,3,2,0,1]]
def aut (i : Nat) : (List Nat) := autChunk0.getD (i%24) []
def positive : List Nat := [17,18,33,36,66,68,72,129,136]
def negative : List Nat := [15,28,42,56,65,134,148,162,240]
def edgeProbes : List (Nat × Nat × Nat) := [(17,1,16),(18,2,16),(33,1,32),(36,4,32),(66,2,64),(68,4,64),(72,8,64),(129,1,128),(136,8,128)]

def collision (a b : Nat) := edgeProbes.any fun (e,u,v) =>
  a.testBit e && b.testBit e && ((!a.testBit u && !b.testBit u) || (!a.testBit v && !b.testBit v))
def pack (b : Nat → Bool) : List (Nat) → Nat
  | [] => 0
  | i :: is => Nat.bit (b i) (pack b is)

theorem packbit (b : Nat → Bool) : ∀ (l : List (Nat)) (j : Nat),
    (pack b l).testBit j = (l.map b).getD j false
  | [], j => by simp [pack]
  | i::is, 0 => by simp [pack]
  | i::is, j+1 => by simp [pack,Nat.testBit_bit_succ,packbit b is j]

theorem packop (d : Bool) (a b : Nat → Bool) (l : List (Nat)) :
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


def conj (d : Bool) (a b : Nat) := if d then a &&& b else a ||| b
def obs (rs : List Nat) (v : Nat) := pack (fun i => v.testBit i) rs
def backward (g : Nat) : Nat := [0,1,2,4,3,5,6,7,8,10,9,11].getD g 0
def row (g j : Nat) := (aut g).zipIdx.foldl (fun a (v : Nat × Nat) =>
  if j.testBit v.2 then a ||| (1<<<v.1) else a) 0
def low (g w : Nat) := pack (fun i => w.testBit (row g i)) (List.range 256)
def ren (g w : Nat) := low g w ||| ((w >>> 256) <<< 256)
theorem read_low (g w i : Nat) (h : i<256) : (low g w).testBit i=w.testBit (row g i) := by
  simp [low,packbit,h]
theorem after_low (g w i : Nat) (h : 256 ≤ i) : (low g w).testBit i=false := by
  rw [low,packbit,List.getD_eq_default _ _ (by simpa using h)]
theorem read_ren (g w i : Nat) : (ren g w).testBit i = if i<256 then w.testBit (row g i) else w.testBit i := by
  by_cases hi : i<256
  · simp [ren,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,hi,read_low g w i hi,show ¬ 256 ≤ i by omega]
  · have hh : 256 ≤ i := by omega
    simp [ren,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,hi,hh,after_low g w i hh]
set_option maxRecDepth 8192 in
theorem domain_facts : ∀ (g : Fin 12), backward g.val<12 ∧
    (∀ i : Fin 256, row g.val i.val<256 ∧ row (backward g.val) (row g.val i.val)=i.val ∧
      row g.val (row (backward g.val) i.val)=i.val) := by decide +kernel
theorem left_inverse {g : Nat} (hg : g<12) (w : Nat) : ren (backward g) (ren g w)=w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [read_ren]
  by_cases h : i<256
  · have iv := domain_facts ⟨g,hg⟩
    have rev := domain_facts ⟨_,iv.1⟩
    rw [if_pos h,read_ren,if_pos (rev.2 ⟨i,h⟩).1,(iv.2 ⟨i,h⟩).2.2]
  · rw [if_neg h,read_ren,if_neg h]
theorem inj {g : Nat} (hg : g<12) : Function.Injective (ren g) := by
  intro a b e
  simpa only [left_inverse hg] using congrArg (ren (backward g)) e
theorem hom (g : Nat) (d : Bool) (a b : Nat) : ren g (conj d a b)=conj d (ren g a) (ren g b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> by_cases hi : i<256 <;>
    simp only [conj,Bool.false_eq_true,if_false,if_true,Nat.testBit_and,Nat.testBit_or,read_ren,hi] <;> rfl
def orientEdge (g : Nat) (s t : Nat × Nat × Nat) : Bool :=
  (row g t.1==s.1) && ((row g t.2.1==s.2.1 && row g t.2.2==s.2.2) ||
  (row g t.2.1==s.2.2 && row g t.2.2==s.2.1))
set_option maxRecDepth 4096 in
theorem edgeImages : ∀ g : Fin 12, edgeProbes.all (fun s => edgeProbes.any (orientEdge g.val s)) = true := by decide +kernel
theorem edgeRange : ∀ x∈edgeProbes, x.1<256 ∧ x.2.1<256 ∧ x.2.2<256 := by decide
theorem event_image {g : Nat} (hg : g<12) {a b : Nat} (h : collision a b=true) :
    collision (ren g a) (ren g b)=true := by
  obtain ⟨⟨e,u,v⟩,em,ea⟩ := List.any_eq_true.mp h
  obtain ⟨⟨f,x,y⟩,fm,me⟩ := List.any_eq_true.mp (List.all_eq_true.mp (edgeImages ⟨g,hg⟩) _ em)
  obtain ⟨f0,x0,y0⟩ := edgeRange _ fm
  apply List.any_eq_true.mpr
  refine ⟨(f,x,y),fm,?_⟩
  simp only [Prod.mk.injEq,orientEdge,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at me
  obtain ⟨fe,side⟩ := me
  change ((ren g a).testBit f && (ren g b).testBit f && ((!(ren g a).testBit x && !(ren g b).testBit x) ||
    (!(ren g a).testBit y && !(ren g b).testBit y)))=true
  simp only [read_ren,if_pos f0,if_pos x0,if_pos y0,fe]
  rcases side with ⟨xx,yy⟩|⟨xx,yy⟩
  · simpa only [xx,yy] using ea
  · simp only [xx,yy,Bool.or_comm] at *
    exact ea
theorem event_eq {g : Nat} (hg : g<12) (a b : Nat) :
    collision (ren g a) (ren g b)=collision a b := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have v := event_image (domain_facts ⟨g,hg⟩).1 h
    simpa only [left_inverse hg] using v
  · exact event_image hg
set_option maxRecDepth 8192 in
theorem input_output : ∀ g : Fin 12, ren g.val goal=goal ∧
    (((aut g.val).map (fun j => raws.getD j 0)).map (ren g.val))=raws := by decide +kernel
end PEqualNP.Outside.L_meta_18187.Sym
namespace PEqualNP.Outside.L_meta_18187.Census
def wd (ds : List Nat) : Nat := ds.foldl (fun x y => (x <<< 60) ||| y) 0
structure Row where
  k : Nat
  flag : Bool
  code : List Nat
  mask : Nat
  rules : List (Nat × Nat)
  links : List (Nat × Nat)
deriving Inhabited
private def recordChunk0 : List Row := [⟨0,false,[1056,1088,1120,1089,1379,260,293,390,327,1485,1551,1617],524288,[],[]⟩,⟨1,false,[1056,1088,1120,1089,1379,260,293,390,327,1485,1551],393216,[],[(0,11)]⟩,⟨1,false,[1056,1088,1120,1089,1379,260,293,390,327,1485,1583],327680,[],[(0,11)]⟩,⟨1,false,[1056,1088,1120,1089,1379,260,293,390,327,1485,1584],294912,[],[(0,11)]⟩,⟨2,false,[1056,1088,1120,1089,1379,260,293,390,327,1485],229376,[],[(1,2),(2,2),(3,5)]⟩,⟨2,false,[1056,1088,1120,1089,1379,260,293,390,327,1517],212992,[],[(1,5),(2,2),(2,4)]⟩,⟨2,false,[1056,1088,1120,1089,1379,260,293,390,1485,1551],132224,[],[(2,2)]⟩,⟨2,false,[1056,1088,1120,1089,1379,260,293,327,1485,1551],135232,[],[(3,5)]⟩,⟨3,false,[1056,1088,1120,1089,1379,260,293,390,327],122880,[],[(4,2),(4,4),(4,5),(5,1),(5,3),(5,5)]⟩,⟨3,false,[1056,1088,1120,1089,1379,260,293,390,1485],99456,[],[(4,2),(6,2)]⟩,⟨3,false,[1056,1088,1120,1089,1379,260,293,390,1517],83072,[],[(5,1),(6,2)]⟩,⟨3,false,[1056,1088,1120,1089,1379,260,293,327,1485],102464,[],[(4,2),(7,5)]⟩,⟨3,false,[1056,1088,1120,1089,260,293,327,1452,1518],67656,[],[(7,5)]⟩,⟨3,false,[1056,1088,1089,1347,260,293,358,1452,1518],65673,[],[(6,2)]⟩,⟨4,false,[1056,1088,1120,1089,1379,260,293,390],58496,[],[(8,5),(9,2),(10,0),(10,2)]⟩,⟨4,false,[1056,1088,1120,1089,1379,260,293,327],61504,[],[(8,5),(11,2),(11,4),(11,5)]⟩,⟨4,false,[1056,1088,1120,1089,1379,260,293,1485],38080,[],[(9,2),(11,2)]⟩,⟨4,false,[1056,1088,1120,1089,1379,260,390,1485],34464,[],[(10,0),(10,1)]⟩,⟨4,false,[1056,1088,1120,1089,260,293,327,1452],51272,[],[(11,2),(12,2)]⟩,⟨4,false,[1056,1088,1120,1089,260,293,327,1484],43080,[],[(11,4),(12,2)]⟩,⟨4,false,[1056,1088,1120,260,293,327,1419,1485],32846,[],[(12,2),(12,4),(12,5)]⟩,⟨4,false,[1056,1088,1089,1347,260,293,358,1452],49289,[],[(9,2),(13,2)]⟩,⟨4,false,[1056,1088,1089,1347,260,293,358,1484],41097,[],[(10,0),(13,2)]⟩,⟨5,false,[1056,1088,1120,1089,1379,260,293],29888,[],[(14,2),(15,5),(16,2)]⟩]
private def recordChunk1 : List Row := [⟨5,false,[1056,1088,1120,1089,1379,260,390],26272,[],[(14,2),(14,4),(17,1)]⟩,⟨5,false,[1056,1088,1120,1089,260,293,327],30792,[],[(15,5),(18,2),(19,0),(19,2)]⟩,⟨5,false,[1056,1088,1120,1089,260,293,1452],19656,[],[(16,2),(18,2)]⟩,⟨5,false,[1056,1088,1120,1089,260,327,1452],19048,[],[(16,4),(19,0)]⟩,⟨5,false,[1056,1088,1120,260,293,327,1419],24654,[],[(18,2),(19,1),(19,3),(20,5)]⟩,⟨5,false,[1056,1088,1089,1347,260,293,358],28809,[],[(14,2),(21,2),(22,0),(22,2)]⟩,⟨5,false,[1056,1088,1089,1347,260,293,1452],18633,[],[(16,2),(21,2)]⟩,⟨5,false,[1056,1088,1089,1347,260,358,1452],17065,[],[(17,1),(22,0)]⟩,⟨6,false,[1056,1088,1120,1089,1379,260],14048,[],[(23,2),(23,4),(24,1)]⟩,⟨6,false,[1056,1088,1120,1089,1379,390],10160,[],[(24,1),(24,3),(24,5)]⟩,⟨6,false,[1056,1088,1120,1089,260,293],15560,[],[(23,2),(25,2),(26,2)]⟩,⟨6,false,[1056,1088,1120,1089,260,327],14952,[],[(23,4),(25,2),(27,0)]⟩,⟨6,false,[1056,1088,1120,260,293,327],14414,[],[(25,2),(25,4),(25,5),(28,2),(28,4),(28,5)]⟩,⟨6,false,[1056,1088,1120,260,293,1419],9422,[],[(26,2),(27,1),(27,3),(28,2)]⟩,⟨6,false,[1056,1088,1089,1347,260,293],14537,[],[(23,2),(29,2),(30,2)]⟩,⟨6,false,[1056,1088,1089,1347,260,358],12969,[],[(24,1),(29,2),(31,0)]⟩,⟨6,false,[1056,1088,1089,260,293,1419],9417,[(17,20),(18,16),(50,4),(106,0)],[(26,2),(30,2)]⟩,⟨6,false,[1056,1088,1089,260,326,1411],10977,[(106,0)],[]⟩,⟨6,false,[1056,1088,1089,260,326,1419],8937,[(106,0)],[]⟩,⟨6,false,[1056,1088,1121,260,293,1419],9421,[],[(27,1),(30,2)]⟩,⟨6,false,[1056,1089,1315,260,326,1419],8365,[(18,20),(19,18),(23,8),(90,0)],[(31,0),(31,1)]⟩,⟨6,false,[1056,1089,260,1254,294,1411],11429,[(19,18)],[]⟩,⟨6,false,[1056,1089,260,1254,294,1418],10413,[(19,18)],[]⟩,⟨6,false,[1056,1122,1313,260,326,1419],8877,[],[]⟩]
private def recordChunk2 : List Row := [⟨7,false,[1056,1088,1120,1089,1379],6128,[],[(32,1),(32,3),(32,5),(33,5)]⟩,⟨7,false,[1056,1088,1120,1089,260],7912,[],[(32,1),(34,2),(35,0)]⟩,⟨7,false,[1056,1088,1120,1089,327],7032,[],[(32,5),(35,0),(35,2)]⟩,⟨7,false,[1056,1088,1120,260,293],7374,[],[(34,2),(35,1),(35,3),(36,5),(37,2)]⟩,⟨7,false,[1056,1088,1216,1089,260],7912,[],[]⟩,⟨7,false,[1056,1088,224,1089,1347],7152,[(17,8),(20,8)],[]⟩,⟨7,false,[1056,1088,224,1089,1348],7144,[(17,8),(20,8)],[]⟩,⟨7,false,[1056,1088,224,1089,1350],7096,[(17,8),(20,8)],[]⟩,⟨7,false,[1056,1088,1089,1347,260],6889,[],[(32,1),(38,2),(39,0)]⟩,⟨7,false,[1056,1088,1089,1347,358],5049,[],[(33,5),(39,0),(39,2)]⟩,⟨7,false,[1056,1088,1089,260,293],7369,[(3,22),(4,13),(17,20),(106,0)],[(34,2),(38,2),(40,2)]⟩,⟨7,false,[1056,1088,1089,260,1318],7401,[(0,8),(4,13)],[]⟩,⟨7,false,[1056,1088,1089,260,326],6889,[(106,0)],[(41,0),(42,0)]⟩,⟨7,false,[1056,1088,1089,326,1379],5105,[],[(41,0),(41,2)]⟩,⟨7,false,[1056,1088,1121,260,293],7373,[],[(35,1),(38,2),(43,0)]⟩,⟨7,false,[1056,1088,260,293,1386],4303,[(7,10),(8,5),(17,8),(18,8),(20,4),(50,0)],[(37,2),(40,2),(43,0),(43,2)]⟩,⟨7,false,[1056,160,1216,1314,1221],7578,[],[]⟩,⟨7,false,[1056,160,1216,1315,1221],7574,[],[]⟩,⟨7,false,[1056,160,1216,1316,1221],7566,[],[]⟩,⟨7,false,[1056,160,1216,1221,1319],7454,[],[]⟩,⟨7,false,[1056,1216,1089,329,1379],4597,[(68,0)],[]⟩,⟨7,false,[1056,1216,1089,1314,357],6104,[],[]⟩,⟨7,false,[1056,1216,1089,329,1379],5108,[],[]⟩,⟨7,false,[1056,1216,1185,1221,329],7068,[],[]⟩]
private def recordChunk3 : List Row := [⟨7,false,[1056,1216,289,1346,1221],7096,[],[]⟩,⟨7,false,[1056,1216,289,1346,1254],7096,[],[]⟩,⟨7,false,[1056,1089,162,1344,1253],7128,[(18,16),(20,2)],[]⟩,⟨7,false,[1056,1089,162,1253,1350],7065,[(18,8),(20,2)],[]⟩,⟨7,false,[1056,1089,1315,260,326],6317,[(3,22),(9,9),(18,20),(19,18)],[(39,0),(39,1),(44,1)]⟩,⟨7,false,[1056,1089,260,1254,294],7341,[(19,18)],[(45,0),(46,0)]⟩,⟨7,false,[1056,1089,260,294,1379],5349,[(3,26),(9,5),(18,24)],[(41,0),(45,0)]⟩,⟨7,false,[1056,1089,260,294,1386],4333,[(3,10),(7,8),(9,5),(18,8),(23,4),(68,0)],[(42,0),(46,0)]⟩,⟨7,false,[1056,1089,1253,320,1380],5100,[(17,2),(20,2)],[]⟩,⟨7,false,[1056,1089,1253,320,1382],5052,[],[]⟩,⟨7,false,[1056,1089,1254,294,1379],5557,[(25,1)],[(45,0)]⟩,⟨7,true,[1056,1089,294,1348,360],4333,[(18,4),(23,16),(59,0)],[]⟩,⟨7,false,[1056,1122,1313,260,326],6829,[],[(47,1)]⟩,⟨7,false,[1152,1122,162,1344,1188],7114,[],[]⟩,⟨7,false,[1152,1122,162,1188,1350],7051,[(4,2)],[]⟩,⟨7,false,[1216,1089,1281,1282,324],6889,[(50,2)],[]⟩,⟨7,false,[1089,129,1312,1346,1252],7656,[(17,1),(21,16)],[]⟩,⟨7,false,[1089,129,1312,1252,1351],7532,[(3,1)],[]⟩,⟨8,false,[32,1282,1221,329],2299,[(6,12),(7,12),(20,8),(23,8),(30,0),(38,0)],[]⟩,⟨8,false,[32,1282,1254,323],2803,[(2,3),(6,12),(7,12),(31,0)],[]⟩,⟨8,false,[32,1221,290,1352],2299,[(1,1),(7,6),(30,0),(38,0)],[]⟩,⟨8,false,[1056,1088,1120,1089],4088,[],[(48,5),(49,0),(49,2),(50,2)]⟩,⟨8,false,[1056,1088,1120,260],3822,[(1,9)],[(49,0),(49,1),(50,5),(51,2),(51,4)]⟩,⟨8,false,[1056,1088,1152,1089],4088,[(0,2),(74,0)],[]⟩]
private def recordChunk4 : List Row := [⟨8,false,[1056,1088,1216,1089],4088,[],[(52,0),(52,2)]⟩,⟨8,false,[1056,1088,1216,260],3822,[(1,9)],[(52,0)]⟩,⟨8,false,[1056,1088,224,1089],4088,[(17,8),(20,8)],[(53,2),(54,0),(54,2),(55,2)]⟩,⟨8,false,[1056,1088,224,1347],3062,[(0,12),(17,0),(20,0)],[(53,2)]⟩,⟨8,false,[1056,1088,224,1348],3054,[(0,12),(17,0),(20,0)],[(54,0)]⟩,⟨8,false,[1056,1088,224,1350],3006,[(0,12),(17,0),(20,0)],[(55,2)]⟩,⟨8,false,[1056,1088,1089,1347],3065,[],[(48,5),(56,0),(56,2),(57,2)]⟩,⟨8,false,[1056,1088,1089,260],4073,[(104,0)],[]⟩,⟨8,false,[1056,1088,1089,260],3817,[(0,8),(3,6),(4,13),(17,4),(67,0),(101,0)],[(49,0),(52,0),(56,0),(58,2),(59,0),(60,0)]⟩,⟨8,false,[1056,1088,1089,1286],3833,[(1,0),(3,6)],[(59,2)]⟩,⟨8,false,[1056,1088,1089,326],3065,[(29,0),(30,0),(31,0)],[(60,0),(60,2),(61,2)]⟩,⟨8,false,[1056,1088,1121,260],3821,[],[(49,1),(56,0),(62,0)]⟩,⟨8,false,[1056,1088,1121,293],3549,[(2,10)],[(50,4),(56,2),(62,0)]⟩,⟨8,false,[1056,1088,193,1346],3065,[(7,2),(21,0)],[]⟩,⟨8,false,[1056,1088,193,1347],3061,[(7,2),(21,0)],[]⟩,⟨8,false,[1056,1088,193,1348],3053,[(7,2),(21,0)],[]⟩,⟨8,false,[1056,1088,193,1351],2941,[(21,0)],[]⟩,⟨8,false,[1056,1088,1283,293],3295,[(3,10),(5,10)],[]⟩,⟨8,false,[1056,1088,260,293],3279,[(3,10),(4,5),(7,10),(8,5),(17,8)],[(51,2),(58,2),(62,0),(62,2),(63,2)]⟩,⟨8,false,[1056,1088,260,1318],3311,[(0,4),(4,5)],[(59,0)]⟩,⟨8,false,[1056,1152,1089,1188],4076,[(0,8),(66,0)],[]⟩,⟨8,false,[1056,1152,1089,1252],4076,[(0,8)],[]⟩,⟨8,false,[1056,1152,1185,1188],4044,[(0,8),(34,0)],[]⟩,⟨8,false,[1056,1152,1188,1221],4046,[(0,12),(66,0)],[]⟩]
private def recordChunk5 : List Row := [⟨8,false,[1056,160,1216,1314],3578,[(0,10)],[(64,0)]⟩,⟨8,false,[1056,160,1216,1315],3574,[(0,10)],[(65,0)]⟩,⟨8,false,[1056,160,1216,1316],3566,[(0,10)],[(66,0)]⟩,⟨8,false,[1056,160,1216,1221],3998,[(51,0)],[(64,0),(65,0),(66,0),(67,0)]⟩,⟨8,false,[1056,160,1216,1318],3518,[(0,10)],[]⟩,⟨8,false,[1056,160,1216,1319],3454,[(0,10)],[(67,0)]⟩,⟨8,false,[1056,160,1121,1314],3577,[(2,10),(17,4)],[(53,4)]⟩,⟨8,false,[1056,160,1121,1315],3573,[(2,2),(17,4)],[]⟩,⟨8,false,[1056,160,1121,1316],3565,[(2,10),(17,4)],[(54,1)]⟩,⟨8,false,[1056,160,1121,1318],3517,[(2,10),(17,4)],[(55,4)]⟩,⟨8,false,[1056,160,1121,1319],3453,[(2,10),(17,4)],[(54,4)]⟩,⟨8,false,[1056,160,1314,1283],3323,[(3,6),(5,6)],[]⟩,⟨8,false,[1056,160,1314,1221],3547,[(8,1),(17,8)],[(64,0)]⟩,⟨8,false,[1056,160,1314,1286],3323,[(3,6)],[]⟩,⟨8,false,[1056,160,1283,1316],3311,[(3,2),(5,10)],[]⟩,⟨8,false,[1056,160,1283,1318],3263,[(3,10),(5,10)],[]⟩,⟨8,false,[1056,160,1315,1345],3573,[(6,0),(17,8)],[]⟩,⟨8,false,[1056,160,1315,1221],3543,[(17,8)],[(65,0)]⟩,⟨8,false,[1056,160,1315,1286],3319,[(3,6)],[]⟩,⟨8,false,[1056,160,1316,1221],3535,[(8,1),(17,8)],[(66,0)]⟩,⟨8,false,[1056,160,1316,1286],3311,[(3,2)],[]⟩,⟨8,false,[1056,160,1221,1319],3423,[(8,1),(17,4)],[(67,0)]⟩,⟨8,false,[1056,160,1286,1318],3263,[(3,10)],[]⟩,⟨8,false,[1056,160,1286,1319],3199,[(3,10)],[]⟩]
private def recordChunk6 : List Row := [⟨8,false,[1056,1184,1121,260],3821,[],[]⟩,⟨8,false,[1056,1216,1089,260],3821,[(68,0)],[(52,0),(59,0)]⟩,⟨8,false,[1056,1216,1089,329],2557,[(0,0),(68,0)],[(68,0)]⟩,⟨8,false,[1056,1216,193,1346],3065,[(7,2)],[]⟩,⟨8,false,[1056,1216,193,1348],3053,[(7,2)],[]⟩,⟨8,false,[1056,1216,193,1349],3037,[],[]⟩,⟨8,false,[1056,1216,289,1346],3065,[(7,2)],[]⟩,⟨8,false,[1056,1216,1089,1314],4088,[(0,2)],[(69,0)]⟩,⟨8,false,[1056,1216,1089,1221],4028,[(30,0)],[]⟩,⟨8,false,[1056,1216,1089,1254],4028,[(31,0)],[]⟩,⟨8,false,[1056,1216,1089,329],3068,[(0,2)],[(70,0)]⟩,⟨8,false,[1056,1216,1153,1220],4012,[(7,2),(29,0)],[]⟩,⟨8,false,[1056,1216,1153,1221],4028,[(30,0)],[]⟩,⟨8,false,[1056,1216,1185,1221],3996,[(30,0),(51,0)],[(71,8)]⟩,⟨8,false,[1056,1216,1185,1254],4028,[(31,0)],[]⟩,⟨8,false,[1056,1216,1185,329],3068,[],[(71,8)]⟩,⟨8,false,[1056,1216,193,1346],3064,[(0,0),(7,2)],[(66,8),(67,10)]⟩,⟨8,false,[1056,1216,193,1348],3052,[(0,0),(7,2)],[(64,8),(64,10)]⟩,⟨8,false,[1056,1216,193,1349],3068,[(30,0)],[]⟩,⟨8,false,[1056,1216,193,1349],3036,[(0,0),(7,2),(30,0)],[(65,10)]⟩,⟨8,false,[1056,1216,289,1346],3068,[],[]⟩,⟨8,false,[1056,1216,289,1346],3064,[(0,0),(7,2)],[(72,0),(73,0)]⟩,⟨8,false,[1056,1216,289,1221],4028,[(30,0)],[(72,0),(73,1)]⟩,⟨8,false,[1056,1216,289,1349],3068,[(30,0)],[]⟩]
private def recordChunk7 : List Row := [⟨8,false,[1056,1216,1282,1254],3774,[(9,0)],[]⟩,⟨8,false,[1056,1216,1314,325],3038,[(21,0)],[(69,0)]⟩,⟨8,false,[1056,1216,260,1221],4014,[(51,0)],[]⟩,⟨8,false,[1056,1216,1221,321],4028,[(30,0)],[]⟩,⟨8,true,[1056,1216,1221,296],3774,[(21,0)],[]⟩,⟨8,false,[1056,1216,229,1350],3006,[(0,12)],[]⟩,⟨8,false,[1056,1216,1253,329],2558,[(6,0),(34,0)],[]⟩,⟨8,false,[1056,1216,261,1350],3006,[],[]⟩,⟨8,false,[1056,1216,293,1348],3054,[(21,0)],[(72,8)]⟩,⟨8,false,[1056,1216,293,1351],2942,[(21,0)],[(73,9)]⟩,⟨8,true,[1056,1216,1317,296],3326,[(24,0)],[]⟩,⟨8,false,[1056,1089,288,1347],3061,[(1,12),(17,2)],[]⟩,⟨8,false,[1056,1089,162,1344],3064,[(1,0),(1,1),(3,14),(4,3),(18,0),(24,1),(34,0),(35,0),(66,0),(83,0)],[(74,0)]⟩,⟨8,false,[1056,1089,162,1348],3049,[(1,0),(4,3),(18,0),(34,0),(35,0),(83,0)],[]⟩,⟨8,false,[1056,1089,162,1253],4057,[(18,8),(20,2)],[(74,0),(75,0)]⟩,⟨8,false,[1056,1089,162,1350],3001,[(1,0),(3,14),(4,3),(18,0),(24,1),(35,0),(66,0),(83,0)],[(75,0)]⟩,⟨8,false,[1056,1089,1218,260],3817,[(0,8),(3,6),(4,11),(7,4),(51,0),(67,0)],[(59,0)]⟩,⟨8,false,[1056,1089,1251,260],3821,[],[]⟩,⟨8,false,[1056,1089,1315,260],3309,[(3,6),(9,9),(11,0),(18,4),(19,2),(51,0)],[(56,0),(56,1),(76,1)]⟩,⟨8,false,[1056,1089,1315,326],2493,[(3,14),(9,1),(11,0),(24,1),(25,1),(44,0)],[(57,2),(57,4),(76,1)]⟩,⟨8,false,[1056,1089,1252,328],2813,[(3,2)],[]⟩,⟨8,false,[1056,1089,260,263],3821,[(11,0)],[]⟩,⟨8,false,[1056,1089,260,1254],3821,[(19,2),(68,0)],[(77,0)]⟩,⟨8,false,[1056,1089,260,294],3309,[(0,4),(3,10),(7,8),(9,5),(18,8),(25,5)],[(60,0),(77,0),(78,0),(79,0)]⟩]
private def recordChunk8 : List Row := [⟨8,false,[1056,1089,1221,329],2557,[(9,1),(67,0)],[]⟩,⟨8,false,[1056,1089,1253,320],3068,[(17,2),(20,2)],[(80,0),(81,0)]⟩,⟨8,false,[1056,1089,1254,294],3517,[(25,1)],[(77,0),(82,0)]⟩,⟨8,false,[1056,1089,1254,329],2557,[(9,1),(68,0)],[]⟩,⟨8,false,[1056,1089,294,1347],2549,[(3,14),(9,1),(24,1),(51,0),(91,0)],[(61,2),(78,0),(82,0)]⟩,⟨8,false,[1056,1089,294,1348],2541,[(9,1),(14,1),(29,0),(51,0)],[(83,0)]⟩,⟨8,false,[1056,1089,294,1349],2525,[(9,1),(24,1),(30,0),(51,0),(63,0)],[]⟩,⟨8,false,[1056,1089,294,1351],2429,[(9,1),(31,0),(51,0),(64,0)],[]⟩,⟨8,false,[1056,1153,1220,328],2797,[(7,0),(7,8),(29,0)],[]⟩,⟨8,false,[1056,1185,294,1348],2541,[(9,1),(14,1),(29,0),(51,0)],[(83,6)]⟩,⟨8,false,[1056,1185,294,1351],2429,[(9,1),(51,0),(64,0)],[]⟩,⟨8,false,[1056,193,1122,1314],3577,[(7,4)],[]⟩,⟨8,false,[1056,193,1122,1316],3565,[(7,4),(9,1)],[]⟩,⟨8,false,[1056,193,1122,1317],3549,[],[]⟩,⟨8,false,[1056,193,1122,1353],2557,[(7,4),(9,1)],[]⟩,⟨8,false,[1056,193,1186,1314],3577,[(7,4)],[]⟩,⟨8,false,[1056,193,1186,1315],3573,[(7,4)],[]⟩,⟨8,false,[1056,193,1186,1316],3565,[(7,4)],[]⟩,⟨8,false,[1056,193,1186,1319],3453,[],[]⟩,⟨8,false,[1056,193,1250,1314],3577,[(7,4)],[]⟩,⟨8,false,[1056,193,1250,1315],3573,[(7,4)],[]⟩,⟨8,false,[1056,193,1250,1316],3565,[(7,4)],[]⟩,⟨8,false,[1056,193,1314,1344],3577,[(7,8),(21,0)],[]⟩,⟨8,false,[1056,193,1314,1347],3577,[(7,8),(9,1)],[]⟩]
private def recordChunk9 : List Row := [⟨8,false,[1056,193,1314,1253],3577,[(7,8),(60,0)],[]⟩,⟨8,false,[1056,193,1314,1349],3577,[(7,8)],[]⟩,⟨8,false,[1056,193,1314,1351],3577,[(7,8)],[]⟩,⟨8,false,[1056,193,1316,1253],3565,[(7,8),(29,0)],[]⟩,⟨8,false,[1056,1122,1313,260],3821,[],[(84,1)]⟩,⟨8,false,[1056,1122,1313,326],3005,[],[(84,1)]⟩,⟨8,false,[1056,1122,162,1344],3066,[(18,0),(35,0)],[]⟩,⟨8,false,[1056,1122,162,1350],3003,[(4,2),(18,0),(35,0)],[]⟩,⟨8,false,[1056,1122,162,1351],2939,[(18,0)],[]⟩,⟨8,false,[1056,1122,1218,260],3819,[(2,9),(51,0)],[]⟩,⟨8,false,[1056,1122,260,1318],3311,[(0,4)],[]⟩,⟨8,false,[1056,162,1312,1253],3550,[(18,8),(20,0)],[(74,0)]⟩,⟨8,false,[1056,162,1315,1253],3543,[(18,8)],[]⟩,⟨8,false,[1056,162,1253,1318],3487,[(18,4),(20,0),(58,0)],[(75,0)]⟩,⟨8,false,[1056,1282,260,293],3279,[(4,5),(7,10),(8,5),(11,0)],[]⟩,⟨8,false,[1056,1282,292,293],3279,[(7,10),(8,5)],[]⟩,⟨8,false,[1056,1188,296,1350],2303,[(0,0),(3,0)],[]⟩,⟨8,false,[1056,260,1221,261],3791,[(8,3),(17,4)],[]⟩,⟨8,false,[1056,260,261,1347],2799,[(11,0)],[]⟩,⟨8,false,[1056,260,261,1350],2799,[(0,2)],[]⟩,⟨8,false,[1056,260,229,1350],2799,[(0,2),(7,12)],[]⟩,⟨8,false,[1056,1253,288,1348],3054,[(30,0),(45,0)],[]⟩,⟨8,false,[1056,1253,288,1350],3006,[(30,0)],[]⟩,⟨8,false,[1056,1253,288,1348],2542,[(14,1),(17,0),(20,0),(26,0),(34,0)],[(80,0),(80,1),(82,9),(82,11)]⟩]
private def recordChunk10 : List Row := [⟨8,false,[1056,1253,288,1350],2558,[(60,0)],[]⟩,⟨8,false,[1056,1253,288,1350],2494,[(17,0),(20,0),(26,0),(60,0)],[(81,0),(81,1)]⟩,⟨8,false,[1056,1253,296,1350],2303,[],[]⟩,⟨8,false,[128,1281,1122,1218],3833,[(2,3)],[]⟩,⟨8,false,[128,1281,1122,1350],2813,[],[]⟩,⟨8,false,[128,1122,1218,1285],3803,[(2,9)],[]⟩,⟨8,false,[128,1122,1218,1286],3771,[(2,9)],[]⟩,⟨8,false,[128,1122,1218,1287],3707,[(2,9)],[]⟩,⟨8,false,[128,1122,1285,1318],3295,[],[]⟩,⟨8,false,[128,1122,1286,1318],3263,[(3,0)],[]⟩,⟨8,false,[128,1122,1286,1346],3771,[(2,5)],[]⟩,⟨8,false,[128,1122,1286,1353],3263,[],[]⟩,⟨8,false,[1152,1089,1315,326],2495,[(0,12),(44,0)],[]⟩,⟨8,false,[1152,1089,294,1344],2558,[(3,0)],[]⟩,⟨8,false,[1152,1089,294,1347],2551,[(0,12),(91,0)],[]⟩,⟨8,false,[1152,1122,162,1344],3066,[],[(85,0)]⟩,⟨8,false,[1152,1122,162,1188],4043,[(4,2)],[(85,0),(86,0)]⟩,⟨8,false,[1152,1122,162,1350],3003,[(4,2)],[(86,0)]⟩,⟨8,false,[1152,1122,294,1344],2558,[(3,0)],[]⟩,⟨8,false,[1152,1122,294,1345],2557,[],[]⟩,⟨8,false,[1152,162,1312,1188],3534,[(0,14),(1,9),(4,0),(44,0),(48,0),(74,0)],[(85,0)]⟩,⟨8,false,[1152,162,1313,1188],3533,[(1,9),(4,0),(21,0),(44,0),(48,0)],[]⟩,⟨8,false,[1152,162,1188,1318],3535,[(1,5),(4,0),(48,0)],[]⟩,⟨8,false,[1152,162,1188,1318],3471,[(0,14),(1,5),(4,0),(4,1),(48,0),(66,0),(74,0)],[(86,0)]⟩]
private def recordChunk11 : List Row := [⟨8,false,[1216,1089,129,1344],3068,[(32,0),(38,0)],[]⟩,⟨8,false,[1216,1089,129,1349],3037,[(32,0),(81,0)],[]⟩,⟨8,false,[1216,1089,129,1350],3005,[(3,2),(32,0),(81,0)],[]⟩,⟨8,false,[1216,1089,129,1352],2813,[(3,2),(38,0),(81,0)],[]⟩,⟨8,false,[1216,1089,1281,1282],3833,[],[(87,0),(87,2)]⟩,⟨8,false,[1216,1089,1281,324],3053,[],[(69,2),(87,0)]⟩,⟨8,false,[1216,1089,1315,328],2303,[(9,0),(11,0),(12,0),(13,0)],[]⟩,⟨8,false,[1216,1089,1319,328],2303,[(31,0)],[]⟩,⟨8,false,[1216,1089,296,1347],2551,[],[(70,0),(70,2)]⟩,⟨8,false,[1216,1089,296,1347],2295,[(13,0),(33,0),(36,0),(54,0)],[(68,0),(68,2)]⟩,⟨8,false,[1216,257,1314,1285],3323,[(38,0)],[]⟩,⟨8,false,[1216,257,1314,1287],3323,[(40,0)],[]⟩,⟨8,false,[1216,1281,1282,292],3311,[(50,0)],[(87,0)]⟩,⟨8,false,[1089,256,1280,1315],3319,[(7,10),(8,10)],[]⟩,⟨8,false,[1089,129,1312,1283],3325,[(3,9),(23,0),(32,0),(33,0)],[]⟩,⟨8,false,[1089,129,1312,1252],3565,[(17,1)],[(74,2),(85,4)]⟩,⟨8,false,[1089,129,1312,1346],3576,[(0,0),(3,9),(4,7),(21,0),(23,8),(32,0),(67,0),(73,0),(81,0)],[(88,0)]⟩,⟨8,false,[1089,129,1312,1251],3580,[],[]⟩,⟨8,false,[1089,129,1312,1283],3324,[(3,9),(9,6),(18,8),(19,1),(23,0),(32,0),(33,0),(73,0),(95,0)],[]⟩,⟨8,false,[1089,129,1312,1347],3580,[(3,1),(27,0),(33,0)],[]⟩,⟨8,false,[1089,129,1312,1188],3564,[(1,14),(4,7),(8,6),(17,1),(18,0),(23,8),(67,0),(73,0)],[]⟩,⟨8,false,[1089,129,1312,1252],3564,[(17,1),(18,0),(19,1),(23,8),(67,0),(95,0)],[(75,10),(86,8),(88,0),(89,0)]⟩,⟨8,false,[1089,129,1312,1350],3580,[(3,1),(32,0),(38,0),(81,0)],[]⟩,⟨8,false,[1089,129,1312,1351],3580,[(3,1)],[(89,0)]⟩]
private def recordChunk12 : List Row := [⟨8,false,[1089,129,1251,1317],3549,[],[]⟩,⟨8,false,[1089,129,1251,1318],3517,[],[]⟩,⟨8,false,[1089,129,1283,1318],3261,[(3,5),(18,4),(19,1),(23,0),(32,0),(33,0),(73,0),(95,0)],[]⟩,⟨8,false,[1089,129,1318,1344],3517,[(3,1),(32,0),(38,0),(81,0)],[]⟩,⟨8,false,[1089,129,1318,1346],3513,[(0,0),(0,8),(3,9),(4,7),(32,0),(67,0),(73,0)],[(89,7)]⟩,⟨8,false,[1089,129,1318,1351],3517,[(19,1),(23,0),(38,0)],[(88,7)]⟩,⟨8,false,[1089,1185,1154,1188],4041,[(0,8),(1,8),(3,1),(4,1),(18,0),(21,0),(34,0),(37,0),(44,0)],[]⟩,⟨8,false,[1089,1283,288,294],3263,[(11,0),(12,0),(13,0)],[]⟩,⟨8,false,[1089,1283,1188,294],3263,[(0,10),(1,10),(23,4),(24,4)],[]⟩,⟨8,false,[1089,1252,288,1347],2551,[],[]⟩,⟨8,false,[1089,1252,288,1349],2527,[(3,12),(17,1)],[(80,2)]⟩,⟨8,false,[1089,1252,288,1350],2495,[],[(81,2)]⟩,⟨8,false,[1089,262,1312,1348],3326,[(0,6)],[]⟩,⟨8,false,[1089,262,1312,1351],3326,[],[]⟩,⟨8,false,[1089,1287,288,1347],2551,[],[]⟩,⟨9,false,[32,1088,1282],1787,[(0,0),(0,2),(2,5),(3,5),(4,5),(5,5),(7,2),(9,2),(12,0),(20,0),(23,0),(52,0)],[]⟩,⟨9,false,[32,1088,1283],1791,[(2,1),(2,2),(12,0),(13,0),(20,0),(32,0)],[]⟩,⟨9,false,[32,1088,1283],1783,[(0,0),(0,2),(3,5),(4,5),(5,5),(7,2),(13,0),(20,0),(23,0),(23,2),(26,0),(32,0),(42,0),(81,0)],[]⟩,⟨9,false,[32,1216,1282],1791,[(1,1),(1,2),(12,0),(52,0)],[]⟩,⟨9,false,[32,1216,1282],1787,[(0,0),(0,2),(2,5),(3,5),(4,5),(5,5),(7,2),(12,0),(20,0),(26,0),(33,0),(38,0),(52,0),(82,0)],[]⟩,⟨9,false,[32,98,1282],1787,[(0,0),(0,2),(1,1),(7,2),(8,1),(10,5),(61,0),(85,0)],[]⟩,⟨9,false,[32,98,1320],1279,[(0,0),(0,2),(1,0),(1,1),(3,0),(4,0),(5,0),(7,2),(8,1),(9,0),(10,1),(85,0)],[]⟩,⟨9,false,[32,1122,1282],1787,[(0,0),(0,2),(1,0),(3,5),(4,2),(4,5),(5,5),(6,0),(7,2),(12,0),(23,0),(26,2),(33,0)],[]⟩,⟨9,false,[32,1122,1320],1279,[(0,0),(0,2),(3,0),(4,0),(5,0),(6,0),(7,2),(9,0),(12,0),(13,0),(20,2),(26,2)],[]⟩]
private def recordChunk13 : List Row := [⟨9,false,[32,1186,1282],1787,[(0,0),(0,2),(1,0),(2,5),(3,5),(5,5),(6,0),(7,2),(8,1),(12,0),(30,0)],[]⟩,⟨9,false,[32,1186,1283],1791,[(2,1),(8,0),(12,0),(13,0)],[]⟩,⟨9,false,[32,1186,1283],1783,[(0,0),(0,2),(3,5),(5,5),(6,0),(7,2),(8,5),(13,0),(20,0),(30,0)],[]⟩,⟨9,false,[32,1186,1320],1279,[(0,0),(0,2),(2,0),(3,0),(5,0),(6,0),(7,2),(8,0),(9,0),(12,0),(15,0)],[]⟩,⟨9,false,[32,1218,1282],1787,[(0,0),(0,2),(2,5),(3,5),(4,5),(5,5),(6,0),(7,2),(12,0),(47,0)],[]⟩,⟨9,false,[32,1218,1283],1783,[(0,0),(0,2),(3,5),(4,5),(5,5),(6,0),(7,2),(13,0),(30,0),(31,0),(32,0),(42,0),(61,0)],[]⟩,⟨9,false,[32,1218,1287],1791,[(12,0),(24,0)],[]⟩,⟨9,false,[32,1218,1320],1279,[(0,0),(0,2),(2,0),(3,0),(4,0),(5,0),(6,0),(7,2),(12,0),(47,0)],[]⟩,⟨9,false,[32,1250,1282],1787,[(0,0),(0,2),(1,0),(2,5),(3,5),(4,5),(6,0),(7,2),(12,0),(23,0),(31,0)],[]⟩,⟨9,false,[32,1250,1283],1783,[(0,0),(0,2),(3,5),(4,5),(6,0),(7,2),(13,0),(23,0),(26,0),(30,0),(31,0),(32,0),(42,0)],[]⟩,⟨9,false,[32,1250,1320],1279,[(0,0),(0,2),(2,0),(3,0),(4,0),(6,0),(7,2),(9,0),(12,0),(16,0)],[]⟩,⟨9,false,[32,1282,1254],1791,[(1,1),(12,0),(16,0),(31,0),(38,0),(40,0)],[]⟩,⟨9,false,[32,1282,291],1787,[(0,0),(0,4),(2,3),(7,4),(10,3),(30,0),(61,0),(85,0)],[]⟩,⟨9,false,[32,1282,1315],1787,[(0,0),(0,4),(3,3),(4,3),(5,3),(6,0),(7,4),(12,0),(20,4),(23,0),(26,4),(33,0)],[]⟩,⟨9,false,[32,1282,1221],1787,[(0,0),(0,4),(2,3),(3,3),(5,3),(6,0),(6,4),(7,4),(12,0),(20,0),(30,0),(38,0),(47,0)],[(90,0)]⟩,⟨9,false,[32,1282,1253],1787,[(0,0),(0,4),(2,3),(3,3),(6,0),(7,4),(12,0),(20,0),(23,0),(26,0),(30,0),(31,0),(38,0)],[]⟩,⟨9,false,[32,1282,1317],1787,[(0,0),(0,4),(2,3),(3,3),(5,3),(6,0),(7,4),(12,0),(23,0),(30,0)],[]⟩,⟨9,false,[32,1282,1254],1787,[(0,0),(0,4),(2,3),(3,3),(4,3),(6,0),(6,4),(7,4),(12,0),(26,0),(30,0),(31,0),(38,0),(62,0)],[(91,0)]⟩,⟨9,false,[32,1282,1318],1787,[(0,0),(0,4),(2,3),(3,3),(4,3),(5,3),(6,0),(7,4),(12,0),(47,0)],[]⟩,⟨9,false,[32,1282,1319],1787,[(0,0),(0,4),(2,3),(3,3),(4,3),(6,0),(7,4),(12,0),(23,0),(31,0)],[]⟩,⟨9,false,[32,1221,290],1531,[(0,6),(1,1),(6,6),(7,6),(8,1),(23,4),(30,0),(36,0),(94,0)],[(91,1),(92,0)]⟩,⟨9,false,[32,1221,1285],1759,[(0,0),(0,2),(6,2),(7,2),(15,0),(20,0),(37,0)],[]⟩,⟨9,false,[32,1221,1286],1727,[(0,0),(0,2),(6,2),(7,2),(20,0),(30,0),(47,0)],[]⟩,⟨9,false,[32,1221,1320],1279,[(0,0),(0,2),(1,0),(2,0),(3,0),(5,0),(6,0),(7,2),(12,0),(13,0),(15,0)],[]⟩]
private def recordChunk14 : List Row := [⟨9,false,[32,1253,1285],1759,[(0,0),(0,2),(1,2),(4,0),(7,2),(15,0),(20,0),(26,0),(31,0)],[]⟩,⟨9,false,[32,1253,1286],1791,[(15,0),(16,0),(23,0),(30,0),(31,0)],[]⟩,⟨9,false,[32,1253,1320],1279,[(0,0),(0,2),(1,0),(2,0),(3,0),(6,0),(7,2),(9,0),(12,0),(13,0),(15,0),(16,0)],[]⟩,⟨9,false,[32,1286,1312],1279,[(0,0),(0,4),(1,0),(2,0),(3,0),(4,0),(5,0),(7,4),(12,0),(13,0),(15,0),(16,0),(20,0),(24,0),(25,0),(26,0)],[]⟩,⟨9,false,[1056,1088,1120],2046,[(0,2),(0,4),(1,1)],[(93,2),(93,4),(93,5),(94,1),(94,3),(94,5)]⟩,⟨9,false,[1056,1088,1152],2046,[(0,2),(0,4),(1,1),(74,0)],[(95,0)]⟩,⟨9,false,[1056,1088,1216],2046,[(0,2),(0,4),(1,1),(51,0)],[(96,2),(97,0),(97,2)]⟩,⟨9,false,[1056,1088,224],2046,[(0,4),(17,0),(20,0)],[(98,2),(99,2),(100,0),(100,2),(101,2)]⟩,⟨9,false,[1056,1088,1089],2045,[(1,0),(8,1),(18,0)],[]⟩,⟨9,false,[1056,1088,1089],2041,[(0,0),(1,0),(3,6),(4,5),(29,0),(30,0),(31,0),(60,0),(61,0)],[(93,2),(95,0),(95,2),(96,2),(98,2),(102,2),(103,0),(103,2),(104,0),(104,2),(105,0),(105,2),(106,2)]⟩,⟨9,false,[1056,1088,1121],2045,[(2,2)],[(93,4),(102,2),(107,0),(108,0)]⟩,⟨9,false,[1056,1088,1153],2045,[(3,2),(29,0),(71,0)],[]⟩,⟨9,false,[1056,1088,193],2045,[(7,2),(21,0),(61,0)],[(109,0),(110,0),(111,0),(112,0)]⟩,⟨9,false,[1056,1088,1249],2045,[(5,2),(31,0),(72,0)],[]⟩,⟨9,false,[1056,1088,1283],1791,[(1,0),(3,2),(5,2),(11,0)],[(113,5)]⟩,⟨9,false,[1056,1088,260],2031,[(0,4),(7,2),(104,0)],[(103,0)]⟩,⟨9,false,[1056,1088,260],1775,[(0,4),(2,5),(3,2),(4,5),(5,5),(7,2),(17,0),(18,0),(23,4),(45,0),(46,0),(63,0),(64,0),(67,0),(101,0)],[(94,1),(97,0),(104,0),(107,0),(108,2),(113,4),(114,2),(115,0)]⟩,⟨9,false,[1056,1088,1284],1791,[(1,0),(7,2),(48,0)],[]⟩,⟨9,false,[1056,1088,1286],1791,[(1,0),(3,2),(11,0)],[(105,0),(115,2)]⟩,⟨9,false,[1056,1088,1287],1791,[(1,0),(3,2),(11,0),(49,0)],[]⟩,⟨9,false,[1056,1088,1320],1279,[(2,0),(3,0),(4,0),(5,0),(7,2),(8,1),(9,0),(11,0),(51,0)],[]⟩,⟨9,false,[1056,1152,1216],2046,[(0,2),(0,4),(3,1),(7,4)],[]⟩,⟨9,false,[1056,1152,1089],2045,[(0,0),(1,2),(3,4),(60,0)],[(95,0)]⟩,⟨9,false,[1056,1152,1282],1791,[(3,0),(4,2),(7,4)],[]⟩]
private def recordChunk15 : List Row := [⟨9,false,[1056,1152,1286],1791,[(3,0),(7,4)],[]⟩,⟨9,false,[1056,1152,1089],2044,[(0,0),(3,4),(7,0),(17,0),(34,0),(44,0),(66,0),(91,0)],[(116,0),(117,0)]⟩,⟨9,false,[1056,1152,1185],2044,[(0,0),(7,0),(17,0),(30,0),(44,0),(63,0),(74,0)],[(118,0)]⟩,⟨9,false,[1056,1152,1122],2046,[(0,4),(44,0)],[]⟩,⟨9,false,[1056,1152,1186],2046,[(0,4),(44,0)],[]⟩,⟨9,false,[1056,1152,1250],2046,[(0,4),(44,0)],[]⟩,⟨9,false,[1056,1152,1188],2030,[(0,4),(3,0),(7,0),(14,1),(17,0),(30,0),(34,0),(44,0),(60,0),(66,0),(96,0)],[(116,0),(117,1),(118,0),(119,0)]⟩,⟨9,false,[1056,1152,1221],2046,[(0,2),(0,4),(63,0),(66,0)],[(119,0)]⟩,⟨9,false,[1056,1152,1253],2046,[(0,4),(17,0),(34,0),(44,0)],[]⟩,⟨9,false,[1056,1152,1318],1534,[(0,0),(7,4),(34,0),(74,0),(91,0)],[]⟩,⟨9,false,[1056,160,1216],2046,[(0,2),(51,0)],[(120,0),(121,0),(122,0),(123,0),(124,0),(125,0)]⟩,⟨9,false,[1056,160,1121],2045,[(2,2),(11,0),(17,4)],[(98,4),(126,0),(127,0),(128,0),(129,0),(130,0)]⟩,⟨9,false,[1056,160,1313],1533,[(0,0),(1,6),(2,6),(3,6),(4,0),(4,1),(5,6),(8,1),(9,1),(11,0),(17,0),(51,0)],[]⟩,⟨9,false,[1056,160,1314],1531,[(2,6),(3,6),(4,0),(4,1),(5,6),(6,0),(8,0),(8,1),(17,0),(21,0),(26,0),(52,0)],[(99,4),(120,0),(126,0),(131,5),(132,0),(133,0)]⟩,⟨9,false,[1056,160,1283],1791,[(3,2),(5,2),(11,0),(13,0)],[(131,5),(134,0),(134,5),(135,5)]⟩,⟨9,false,[1056,160,1315],1535,[(2,1),(2,2),(11,0),(13,0),(17,0)],[(127,0)]⟩,⟨9,false,[1056,160,1315],1527,[(1,6),(3,6),(4,0),(4,1),(5,6),(8,1),(13,0),(17,0),(21,0),(22,0),(26,0),(53,0)],[(121,0),(136,0),(137,0),(138,0)]⟩,⟨9,false,[1056,160,1316],1519,[(1,6),(2,6),(4,0),(4,1),(5,6),(6,0),(8,1),(14,0),(17,0),(21,0),(26,0),(60,0)],[(100,1),(122,0),(128,0),(134,0),(139,0),(140,0)]⟩,⟨9,false,[1056,160,1221],2015,[(8,1),(17,4),(51,0)],[(123,0),(132,0),(137,0),(139,0),(141,0)]⟩,⟨9,false,[1056,160,1286],1791,[(3,2),(11,0)],[(133,0),(138,0),(140,0),(142,0),(143,0)]⟩,⟨9,false,[1056,160,1318],1535,[(0,0),(11,0),(17,0),(21,0),(23,0),(60,0)],[(124,0),(142,0)]⟩,⟨9,false,[1056,160,1318],1471,[(1,6),(2,6),(3,6),(4,0),(4,1),(5,6),(6,0),(8,1),(17,0),(21,0),(26,0),(60,0)],[(101,4),(124,0),(129,0),(135,5),(142,0)]⟩,⟨9,false,[1056,160,1319],1407,[(1,6),(2,6),(3,6),(4,0),(4,1),(6,0),(8,1),(16,0),(17,0),(21,0),(26,0),(60,0)],[(100,4),(125,0),(130,0),(134,5),(141,0),(143,0)]⟩,⟨9,false,[1056,1184,1216],2046,[(0,2),(0,4),(4,1)],[]⟩]
private def recordChunk16 : List Row := [⟨9,false,[1056,1184,1089],2045,[(1,1),(1,2),(8,1),(67,0)],[(95,2)]⟩,⟨9,false,[1056,1184,1121],2045,[(2,2)],[(144,0)]⟩,⟨9,false,[1056,1184,1283],1791,[(3,2),(4,0),(5,2),(11,0)],[]⟩,⟨9,false,[1056,1184,260],1775,[(0,4),(1,5),(2,5),(3,2),(5,5),(7,2),(20,4),(45,0),(67,0)],[(144,0)]⟩,⟨9,false,[1056,1184,1253],2015,[(5,1),(45,0)],[]⟩,⟨9,false,[1056,1184,1286],1791,[(3,2),(4,0),(11,0)],[]⟩,⟨9,false,[1056,1184,1318],1535,[(0,0),(1,1),(11,0),(45,0)],[]⟩,⟨9,false,[1056,1184,1319],1535,[(0,0),(11,0),(45,0)],[]⟩,⟨9,false,[1056,1184,1320],1279,[(1,0),(2,0),(3,0),(5,0),(7,2),(8,1),(9,0),(11,0)],[]⟩,⟨9,false,[1056,1216,1089],2045,[(1,2),(11,0)],[(96,2),(105,2),(145,0),(146,0)]⟩,⟨9,false,[1056,1216,1153],2045,[(3,2),(7,0),(29,0)],[]⟩,⟨9,false,[1056,1216,1185],2045,[(4,2),(21,0),(30,0)],[]⟩,⟨9,false,[1056,1216,193],2045,[(7,2)],[(147,0),(147,1),(148,1),(149,0),(149,1)]⟩,⟨9,false,[1056,1216,289],2045,[(7,2)],[(150,0),(150,1)]⟩,⟨9,false,[1056,1216,1282],1791,[(3,2),(4,2),(9,0),(11,0)],[]⟩,⟨9,false,[1056,1216,260],2031,[(0,4),(7,2)],[]⟩,⟨9,false,[1056,1216,260],1775,[(0,4),(1,5),(2,5),(3,2),(4,5),(5,5),(7,2),(45,0),(46,0),(63,0),(64,0)],[(97,0),(97,1),(115,0),(115,1),(145,0),(145,1)]⟩,⟨9,false,[1056,1216,1284],1791,[(7,0),(7,2)],[]⟩,⟨9,false,[1056,1216,1221],1983,[(4,1),(4,2),(30,0),(63,0)],[(123,0)]⟩,⟨9,false,[1056,1216,1285],1791,[(3,2),(9,0),(11,0)],[]⟩,⟨9,false,[1056,1216,1286],1791,[(3,2)],[]⟩,⟨9,true,[1056,1216,296],1791,[],[]⟩,⟨9,false,[1056,1216,1320],1279,[(1,0),(2,0),(3,0),(4,0),(5,0),(7,2),(11,0)],[]⟩,⟨9,false,[1056,1216,1089],2044,[(0,0),(9,1),(51,0),(83,0),(91,0)],[(151,0),(152,0),(153,0),(154,0)]⟩]
private def recordChunk17 : List Row := [⟨9,false,[1056,1216,1153],2044,[(0,0),(7,2),(51,0)],[(155,7),(156,0),(156,1)]⟩,⟨9,false,[1056,1216,1185],2044,[(0,0),(9,1),(30,0),(51,0),(74,0),(91,0)],[(157,8),(158,0),(159,0)]⟩,⟨9,false,[1056,1216,193],2044,[(0,0),(0,2),(7,2),(24,1),(25,1)],[(123,8),(123,10),(160,0),(160,1),(161,1),(162,0),(162,1),(163,0),(163,1)]⟩,⟨9,false,[1056,1216,289],2044,[(0,0),(0,2),(7,2)],[(164,0),(164,1),(165,0),(165,1),(166,0),(166,1),(167,0),(167,1)]⟩,⟨9,false,[1056,1216,1122],2046,[(0,4),(51,0)],[]⟩,⟨9,false,[1056,1216,1186],2046,[(0,4),(51,0)],[(156,8)]⟩,⟨9,false,[1056,1216,1250],2046,[(0,4),(51,0)],[(158,11)]⟩,⟨9,false,[1056,1216,1282],1790,[(9,0),(51,0),(52,0),(91,0),(92,0)],[(168,2)]⟩,⟨9,false,[1056,1216,1314],2046,[(0,2),(24,0)],[(151,0),(169,0)]⟩,⟨9,false,[1056,1216,1188],2046,[(0,4),(34,0),(51,0),(60,0),(91,0)],[(152,8)]⟩,⟨9,false,[1056,1216,1220],1982,[(7,2),(60,0),(91,0)],[(155,7)]⟩,⟨9,false,[1056,1216,260],2030,[(0,4),(7,2),(51,0)],[(170,0),(170,1)]⟩,⟨9,false,[1056,1216,1316],2046,[(0,2),(7,2)],[]⟩,⟨9,false,[1056,1216,1221],1982,[(30,0),(51,0),(60,0),(92,0)],[(152,0),(152,8),(153,1),(153,9),(156,0),(156,8),(157,8),(158,1),(158,9),(166,0),(166,8),(168,4),(168,11),(170,0),(170,8),(171,0),(171,8),(172,0),(172,8)]⟩,⟨9,false,[1056,1216,229],2046,[(0,4),(51,0)],[(173,1)]⟩,⟨9,false,[1056,1216,1253],2046,[(0,4),(51,0)],[(153,9),(153,11),(168,11),(174,1)]⟩,⟨9,false,[1056,1216,261],2046,[(0,4),(51,0)],[(171,8),(175,0)]⟩,⟨9,false,[1056,1216,293],2046,[(21,0),(51,0)],[(124,0),(166,8),(176,0),(177,0)]⟩,⟨9,false,[1056,1216,1317],2046,[(0,2),(83,0)],[(178,0)]⟩,⟨9,true,[1056,1216,296],2046,[(0,0),(0,2),(7,2)],[]⟩,⟨9,true,[1056,1216,296],1790,[(0,0),(0,2),(7,0),(7,2),(21,0),(24,0),(25,0),(27,0)],[(172,0),(172,1),(178,0),(178,1)]⟩,⟨9,false,[1056,1089,288],2045,[(0,0),(1,4),(17,2)],[(179,0)]⟩,⟨9,false,[1056,1089,1122],2045,[(1,0),(11,0),(18,0)],[]⟩,⟨9,false,[1056,1089,1154],2041,[(0,0),(1,0),(3,2),(4,3),(7,0),(18,0),(44,0),(60,0),(91,0)],[]⟩]
private def recordChunk18 : List Row := [⟨9,false,[1056,1089,162],2041,[(1,0),(1,1),(3,6),(4,3),(18,0),(20,2),(24,1),(35,0),(60,0),(66,0),(83,0)],[(180,0),(181,0),(182,0),(183,0)]⟩,⟨9,false,[1056,1089,1218],2041,[(0,0),(1,0),(3,6),(4,3),(24,1),(51,0),(60,0),(91,0)],[(105,2),(119,8),(184,0)]⟩,⟨9,false,[1056,1089,1250],2045,[(1,0),(11,0),(18,0)],[]⟩,⟨9,false,[1056,1089,1187],2045,[(1,1),(1,4),(11,0),(67,0)],[]⟩,⟨9,false,[1056,1089,1251],2045,[(1,4),(11,0)],[(185,0)]⟩,⟨9,false,[1056,1089,1315],1533,[(3,6),(6,0),(9,1),(11,0),(35,0),(39,0),(44,0),(51,0)],[(102,2),(102,4),(186,1),(187,1)]⟩,⟨9,false,[1056,1089,1188],2045,[(1,1),(1,4),(3,2),(11,0),(37,0),(60,0),(66,0),(80,0)],[(116,0)]⟩,⟨9,false,[1056,1089,1252],2045,[(1,4),(3,2),(11,0)],[(117,0),(188,0)]⟩,⟨9,false,[1056,1089,260],2029,[(1,5),(7,0),(8,5),(11,0),(17,0),(19,2),(35,0),(51,0)],[(103,0),(189,0)]⟩,⟨9,false,[1056,1089,260],1773,[(1,5),(3,2),(8,5),(11,0),(17,2),(18,0),(19,2),(51,0),(67,0),(68,0),(86,0)],[(104,0),(107,1),(144,1),(145,0),(184,0),(185,0),(186,1),(190,0),(191,0)]⟩,⟨9,false,[1056,1089,1316],1533,[(6,0),(7,0),(9,1),(11,0),(29,0),(51,0)],[]⟩,⟨9,false,[1056,1089,1221],2045,[(1,1),(1,4),(11,0),(30,0),(67,0)],[(119,8),(152,0),(192,0)]⟩,⟨9,false,[1056,1089,1253],2045,[(1,1),(1,4),(11,0),(67,0)],[(182,0),(193,0)]⟩,⟨9,false,[1056,1089,1285],1789,[(1,0),(3,2),(4,3),(8,1),(11,0),(37,0),(44,0),(51,0),(61,0)],[]⟩,⟨9,false,[1056,1089,1317],1533,[(6,0),(8,0),(9,1),(11,0),(30,0),(44,0),(51,0)],[]⟩,⟨9,false,[1056,1089,1254],2045,[(1,4),(31,0),(39,0)],[(153,0),(190,0),(194,0),(195,0)]⟩,⟨9,false,[1056,1089,1286],1789,[(1,0),(3,2),(11,0),(35,0),(44,0),(51,0)],[(105,0)]⟩,⟨9,false,[1056,1089,294],1533,[(0,0),(3,6),(9,1),(24,1),(25,1),(29,0),(30,0),(31,0),(51,0),(91,0)],[(106,2),(191,0),(194,0),(196,0),(197,0),(198,0),(199,0)]⟩,⟨9,false,[1056,1089,263],2045,[(11,0),(26,0)],[(189,0)]⟩,⟨9,false,[1056,1089,295],2045,[(1,4),(68,0)],[]⟩,⟨9,false,[1056,1089,1319],1533,[(6,0),(9,1),(11,0),(31,0),(44,0),(51,0)],[]⟩,⟨9,true,[1056,1089,296],1533,[(1,0),(1,1),(7,4),(8,0),(8,1),(9,1),(11,0),(17,0),(24,0),(26,0),(39,0),(51,0)],[]⟩,⟨9,false,[1056,1153,1122],2045,[(3,4),(11,0)],[]⟩,⟨9,false,[1056,1153,1186],2045,[(3,4),(11,0)],[]⟩]
private def recordChunk19 : List Row := [⟨9,false,[1056,1153,1250],2045,[(3,4),(11,0)],[]⟩,⟨9,false,[1056,1153,1220],2029,[(0,0),(3,0),(7,0),(11,4),(14,1),(29,0),(51,0)],[(155,7),(200,7)]⟩,⟨9,false,[1056,1153,1221],2045,[(3,4),(7,0),(30,0),(35,0)],[(156,0)]⟩,⟨9,false,[1056,1153,1253],2045,[(3,4),(11,0),(17,0)],[]⟩,⟨9,false,[1056,1153,1317],1533,[(6,0),(7,0),(9,1),(11,0),(29,0),(30,0),(51,0)],[]⟩,⟨9,false,[1056,1185,1122],2045,[(4,4),(11,0)],[]⟩,⟨9,false,[1056,1185,1282],1789,[(4,0),(8,1),(11,0),(44,0),(51,0)],[]⟩,⟨9,false,[1056,1185,1251],2045,[(4,4),(11,0)],[]⟩,⟨9,false,[1056,1185,1188],2013,[(0,0),(4,0),(7,0),(30,0),(44,0),(60,0),(91,0)],[(118,0)]⟩,⟨9,false,[1056,1185,260],2029,[(7,0),(11,0),(17,0),(51,0)],[]⟩,⟨9,false,[1056,1185,1221],2013,[(0,0),(4,0),(30,0),(51,0),(61,0),(63,0)],[(157,8)]⟩,⟨9,false,[1056,1185,1254],2045,[(4,4),(21,0),(31,0),(39,0)],[(158,0)]⟩,⟨9,false,[1056,1185,294],1533,[(0,0),(9,1),(24,1),(25,1),(29,0),(31,0),(51,0),(74,0)],[(201,0),(202,0)]⟩,⟨9,false,[1056,1185,1319],1533,[(6,0),(9,1),(11,0),(30,0),(31,0),(44,0),(51,0)],[]⟩,⟨9,true,[1056,1185,296],1533,[(4,0),(4,1),(7,4),(8,0),(8,1),(9,1),(11,0),(17,0),(22,0),(26,0),(51,0)],[]⟩,⟨9,false,[1056,193,1122],2045,[(7,4),(9,1)],[(203,0),(203,1),(204,1),(205,0),(205,1),(206,1)]⟩,⟨9,false,[1056,193,1186],2045,[(7,4),(30,0)],[(207,0),(208,0),(209,0),(210,0)]⟩,⟨9,false,[1056,193,1250],2045,[(7,4),(31,0),(112,0)],[(211,0),(212,0),(213,0)]⟩,⟨9,false,[1056,193,1314],1533,[(3,6),(7,0),(9,1),(21,0),(24,1),(30,0),(31,0),(51,0)],[(109,0),(203,0),(206,1),(207,0),(211,0)]⟩,⟨9,false,[1056,193,1314],1529,[(3,6),(7,0),(9,1),(21,0),(24,1),(25,1),(27,0),(51,0),(105,0),(111,0)],[(110,1),(139,8),(141,10),(147,0),(160,0),(208,1),(212,1),(214,0),(215,0),(216,0),(217,0),(218,0)]⟩,⟨9,false,[1056,193,1316],1517,[(7,0),(9,1),(21,0),(24,1),(25,1),(27,0),(51,0),(71,0),(93,0)],[(111,0),(111,1),(132,8),(132,10),(148,1),(161,1),(204,1),(209,0),(209,1),(213,0),(213,1),(219,1)]⟩,⟨9,false,[1056,193,1253],2045,[(7,4),(30,0),(31,0),(60,0)],[(216,0),(216,1),(219,1)]⟩,⟨9,false,[1056,193,1317],1533,[(7,0),(9,1),(21,0),(30,0)],[(162,0)]⟩,⟨9,false,[1056,193,1317],1501,[(7,0),(9,1),(21,0),(24,1),(25,1),(27,0),(30,0),(51,0),(61,0),(94,0),(112,0)],[(112,1),(137,10),(149,0),(163,0),(205,0),(210,1)]⟩]
private def recordChunk20 : List Row := [⟨9,false,[1056,98,1312],1535,[(0,0),(1,1),(18,0)],[]⟩,⟨9,false,[1056,98,1312],1534,[(0,0),(1,0),(1,1),(2,1),(3,6),(8,1),(10,1),(18,0),(24,1),(34,0),(35,0),(83,0)],[]⟩,⟨9,false,[1056,98,1313],1533,[(0,0),(1,0),(1,1),(3,6),(8,1),(9,1),(10,1),(11,0),(18,0),(44,0),(51,0)],[]⟩,⟨9,false,[1056,98,1320],1279,[(1,0),(1,1),(2,0),(2,1),(3,0),(4,0),(5,0),(8,1),(9,0),(10,1),(11,0),(51,0)],[]⟩,⟨9,false,[1056,1122,1313],2045,[(43,0)],[(220,1),(221,1)]⟩,⟨9,false,[1056,1122,162],2043,[(4,2),(18,0),(35,0)],[(222,0),(223,0),(224,0)]⟩,⟨9,false,[1056,1122,1218],2043,[(2,1),(51,0)],[(225,0)]⟩,⟨9,false,[1056,1122,1250],2043,[(2,1),(70,0)],[]⟩,⟨9,false,[1056,1122,260],2031,[(11,0),(59,0)],[]⟩,⟨9,false,[1056,1122,260],1775,[(0,4),(3,0),(3,2),(4,5),(5,5),(6,4),(7,2),(18,0),(19,0),(23,4),(45,0),(46,0),(67,0),(70,0)],[(108,2),(108,4),(113,4),(186,1),(220,1),(225,0),(225,1),(226,1)]⟩,⟨9,false,[1056,1122,1284],1791,[(11,0),(43,0)],[]⟩,⟨9,false,[1056,1122,1285],1791,[(1,0),(3,2),(11,0),(43,0)],[]⟩,⟨9,false,[1056,1122,1317],1535,[(11,0),(45,0),(60,0)],[]⟩,⟨9,false,[1056,1122,1286],1791,[(3,2),(11,0),(43,0)],[]⟩,⟨9,false,[1056,1122,1318],1535,[(0,0),(11,0),(60,0)],[(226,1)]⟩,⟨9,false,[1056,1122,296],1279,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(9,0),(14,0),(15,0),(16,0),(43,0),(89,0)],[]⟩,⟨9,false,[1056,1122,1320],1279,[(3,0),(4,0),(5,0),(9,0),(11,0),(51,0)],[]⟩,⟨9,false,[1056,1154,1320],1279,[(2,0),(4,0),(5,0),(9,0),(11,0)],[]⟩,⟨9,false,[1056,162,1312],1534,[(0,0),(1,0),(1,1),(2,6),(3,6),(4,0),(4,1),(5,6),(18,0),(21,0),(24,0),(34,0),(35,0),(66,0),(83,0)],[(180,0),(222,0),(227,0)]⟩,⟨9,false,[1056,162,1313],1533,[(0,0),(1,0),(1,1),(2,6),(3,6),(4,0),(4,1),(5,6),(9,1),(11,0),(18,0),(24,0),(44,0),(51,0)],[]⟩,⟨9,false,[1056,162,1315],1535,[(2,2),(11,0),(13,0),(18,0),(22,0),(35,0)],[]⟩,⟨9,false,[1056,162,1315],1527,[(1,0),(1,1),(3,6),(4,0),(4,1),(5,6),(13,0),(18,0),(21,0),(22,0),(24,0),(35,0),(66,0),(83,0)],[(228,0)]⟩,⟨9,false,[1056,162,1316],1519,[(1,0),(1,1),(2,6),(4,0),(4,1),(5,6),(14,0),(18,0),(21,0),(24,0),(29,0),(34,0),(35,0),(83,0)],[(181,0)]⟩,⟨9,false,[1056,162,1253],2015,[(18,4),(20,0),(58,0)],[(182,0),(227,0),(228,0),(229,0)]⟩]
private def recordChunk21 : List Row := [⟨9,false,[1056,162,1318],1471,[(1,0),(1,1),(2,6),(3,6),(4,0),(4,1),(5,6),(18,0),(21,0),(24,0),(35,0),(66,0),(83,0)],[(183,0),(223,0),(229,0)]⟩,⟨9,false,[1056,162,1319],1535,[(5,2),(11,0),(16,0),(18,0),(28,0),(31,0)],[]⟩,⟨9,false,[1056,162,1319],1407,[(1,0),(1,1),(2,6),(3,6),(4,0),(4,1),(16,0),(18,0),(21,0),(24,0),(28,0),(31,0),(35,0),(66,0),(83,0)],[(224,0)]⟩,⟨9,false,[1056,162,1320],1279,[(1,0),(1,1),(2,0),(3,0),(4,0),(4,1),(5,0),(9,0),(11,0),(21,0),(44,0),(51,0)],[]⟩,⟨9,false,[1056,1186,1283],1791,[(3,2),(5,2),(8,0),(11,0)],[]⟩,⟨9,false,[1056,1186,260],2031,[(8,5),(11,0)],[]⟩,⟨9,false,[1056,1186,260],1775,[(0,4),(2,5),(3,0),(3,2),(5,5),(6,4),(7,2),(8,5),(45,0),(63,0)],[(185,1)]⟩,⟨9,false,[1056,1186,1284],1791,[(8,0),(11,0)],[]⟩,⟨9,false,[1056,1186,1286],1791,[(3,2),(8,0),(11,0)],[]⟩,⟨9,false,[1056,1186,1318],1535,[(0,0),(11,0),(45,0),(60,0)],[]⟩,⟨9,false,[1056,1186,1287],1791,[(3,2),(8,0),(11,0)],[]⟩,⟨9,false,[1056,1186,1319],1535,[(6,0),(11,0),(45,0),(60,0)],[]⟩,⟨9,false,[1056,194,1312],1535,[(0,0),(1,1),(18,0)],[]⟩,⟨9,false,[1056,194,1312],1534,[(0,0),(1,0),(1,1),(2,6),(3,6),(4,6),(5,6),(8,1),(9,0),(9,1),(18,0),(23,0),(34,0),(35,0)],[]⟩,⟨9,false,[1056,194,1313],1533,[(0,0),(1,0),(1,1),(2,6),(3,6),(4,6),(5,6),(8,1),(9,0),(9,1),(11,0),(18,0),(23,0),(44,0)],[(109,2)]⟩,⟨9,false,[1056,194,1315],1527,[(1,0),(1,1),(3,6),(4,6),(5,6),(8,1),(9,0),(9,1),(13,0),(18,0),(23,0),(25,0),(35,0),(66,0)],[(110,2)]⟩,⟨9,false,[1056,194,1316],1519,[(1,0),(1,1),(2,6),(4,6),(5,6),(8,1),(9,0),(9,1),(14,0),(18,0),(23,0),(29,0),(34,0),(35,0),(60,0)],[]⟩,⟨9,false,[1056,194,1317],1503,[(1,0),(1,1),(2,6),(3,6),(5,6),(8,0),(8,1),(9,0),(9,1),(18,0),(23,0),(35,0),(66,0)],[(111,2)]⟩,⟨9,false,[1056,194,1319],1535,[(5,2),(11,0),(16,0),(18,0),(28,0),(31,0)],[]⟩,⟨9,false,[1056,194,1319],1407,[(1,0),(1,1),(2,6),(3,6),(4,6),(8,1),(9,0),(9,1),(16,0),(18,0),(23,0),(28,0),(31,0),(35,0),(66,0)],[(112,2)]⟩,⟨9,false,[1056,194,1320],1279,[(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(8,1),(9,0),(9,1),(11,0),(23,0),(44,0)],[]⟩,⟨9,false,[1056,1218,260],1775,[(0,4),(2,5),(3,0),(3,2),(4,5),(5,5),(6,4),(7,2),(18,0),(45,0),(46,0),(67,0),(83,0)],[(115,0),(184,0),(225,0),(226,1)]⟩,⟨9,false,[1056,1218,1319],1535,[(0,0),(2,1),(11,0),(46,0),(60,0)],[]⟩,⟨9,false,[1056,1218,1320],1279,[(2,0),(3,0),(4,0),(5,0),(11,0)],[]⟩]
private def recordChunk22 : List Row := [⟨9,false,[1056,226,1313],1533,[(0,0),(1,0),(1,1),(3,6),(8,1),(9,1),(10,1),(11,0),(18,0),(44,0),(51,0)],[]⟩,⟨9,false,[1056,226,1320],1279,[(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(5,1),(8,1),(9,0),(10,1),(11,0),(51,0)],[]⟩,⟨9,false,[1056,1250,260],2031,[(11,0),(59,0)],[]⟩,⟨9,false,[1056,1250,260],1775,[(0,4),(2,5),(3,0),(3,2),(4,5),(6,4),(7,2),(18,0),(23,4),(45,0),(46,0),(64,0),(70,0)],[]⟩,⟨9,false,[1056,1250,1284],1791,[(11,0),(28,0)],[]⟩,⟨9,false,[1056,1250,1253],1919,[(1,1),(46,0)],[]⟩,⟨9,false,[1056,1250,1286],1791,[(3,2),(11,0),(28,0)],[]⟩,⟨9,false,[1056,1250,1320],1279,[(2,0),(3,0),(4,0),(9,0),(11,0)],[]⟩,⟨9,false,[1056,258,1315],1535,[(2,1),(11,0),(18,0),(43,0)],[]⟩,⟨9,false,[1056,1282,260],1775,[(2,5),(4,5),(5,5),(7,2),(11,0),(23,4),(51,0)],[(230,0)]⟩,⟨9,false,[1056,1282,293],1503,[(1,5),(4,0),(4,1),(7,6),(8,1),(11,0),(21,0),(22,0),(44,0),(51,0),(58,0)],[(230,0)]⟩,⟨9,false,[1056,1282,263],1791,[(7,4),(11,0),(58,0)],[]⟩,⟨9,false,[1056,1282,1188],1791,[(3,0),(4,0),(11,0),(44,0),(47,0),(50,0)],[]⟩,⟨9,false,[1056,1282,1252],1791,[(3,0),(4,4),(11,0),(57,0)],[]⟩,⟨9,false,[1056,1282,292],1775,[(7,2),(8,5),(11,0),(19,0),(51,0),(57,0)],[(231,2)]⟩,⟨9,false,[1056,1282,1254],1791,[(3,4),(4,4),(5,0),(9,0),(11,0),(39,0),(100,0)],[(168,2)]⟩,⟨9,false,[1056,1282,295],1791,[(57,0),(58,0)],[]⟩,⟨9,false,[1056,1188,1285],1759,[(0,6),(1,2),(3,0),(7,4),(15,0),(30,0),(37,0),(60,0)],[]⟩,⟨9,false,[1056,1188,1286],1791,[(3,0),(11,0),(15,0),(50,0),(60,0)],[]⟩,⟨9,false,[1056,1188,296],1279,[(0,0),(0,6),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,4),(9,0),(12,0),(13,0),(16,0),(50,0),(60,0),(80,0)],[(188,1),(192,8),(232,0)]⟩,⟨9,false,[1056,1188,1320],1279,[(1,0),(2,0),(5,0),(9,0),(11,0)],[]⟩,⟨9,false,[1056,1220,296],1279,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,4),(12,0),(13,0),(15,0),(16,0),(60,0),(91,0)],[(200,7)]⟩,⟨9,false,[1056,1220,1320],1279,[(1,0),(2,0),(4,0),(5,0),(11,0)],[]⟩,⟨9,false,[1056,260,1221],2031,[(0,2),(11,0),(35,0),(51,0),(59,0)],[(170,0),(233,0)]⟩]
private def recordChunk23 : List Row := [⟨9,false,[1056,260,1253],2031,[(11,0),(17,0),(59,0)],[]⟩,⟨9,false,[1056,260,261],1775,[(0,2),(1,3),(2,3),(3,0),(4,3),(7,4),(8,3),(17,0),(46,0)],[(189,1),(233,0),(234,0),(235,0)]⟩,⟨9,false,[1056,260,1285],1775,[(1,3),(2,3),(5,3),(7,4),(11,0),(23,2)],[]⟩,⟨9,false,[1056,260,262],1775,[(0,2),(1,3),(2,3),(3,0),(4,3),(5,3),(6,2),(7,4),(45,0),(46,0),(51,0),(83,0),(86,0)],[]⟩,⟨9,false,[1056,260,1286],1775,[(1,3),(2,3),(4,3),(5,3),(7,4),(11,0)],[]⟩,⟨9,false,[1056,260,1221],1775,[(0,2),(1,3),(2,3),(3,0),(3,4),(5,3),(6,2),(7,4),(17,4),(18,0),(45,0),(63,0),(67,0)],[(190,1)]⟩,⟨9,false,[1056,260,229],1775,[(0,2),(1,3),(2,3),(3,0),(3,4),(4,3),(7,4),(8,3),(10,3),(20,2)],[(236,1)]⟩,⟨9,false,[1056,260,1253],1775,[(0,2),(1,3),(2,3),(3,0),(3,4),(6,2),(7,4),(17,0),(18,4),(19,4),(23,2),(45,0),(46,0),(67,0),(70,0)],[]⟩,⟨9,false,[1056,1284,1253],1791,[(11,0),(58,0)],[]⟩,⟨9,false,[1056,1221,289],2045,[(7,2),(30,0)],[(171,0),(233,8)]⟩,⟨9,false,[1056,1221,296],1279,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(9,0),(12,0),(13,0),(14,0),(16,0)],[]⟩,⟨9,false,[1056,1221,1320],1279,[(1,0),(2,0),(3,0),(5,0),(11,0),(15,0)],[]⟩,⟨9,false,[1056,229,1313],1533,[(0,0),(4,0),(4,1),(8,1),(9,1),(10,1),(11,0),(44,0),(51,0)],[]⟩,⟨9,false,[1056,229,1286],1791,[(3,2),(4,0),(11,0)],[]⟩,⟨9,false,[1056,229,1318],1535,[(0,0),(11,0),(21,0),(60,0),(92,0)],[(173,1),(236,1)]⟩,⟨9,false,[1056,229,1320],1279,[(1,0),(2,0),(3,0),(4,0),(4,1),(5,0),(5,1),(8,1),(9,0),(10,1),(11,0)],[]⟩,⟨9,false,[1056,1253,288],2046,[(30,0),(45,0)],[(237,1),(238,1)]⟩,⟨9,false,[1056,1253,288],1534,[(3,6),(6,0),(17,0),(20,0),(26,0),(60,0)],[(193,0),(193,1),(194,9),(194,11),(239,1),(240,1),(241,1)]⟩,⟨9,false,[1056,1253,262],1791,[(0,2),(9,0),(15,0),(16,0)],[]⟩,⟨9,false,[1056,1253,1286],1791,[(3,2),(11,0),(58,0)],[]⟩,⟨9,false,[1056,1253,296],1279,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(9,0),(12,0),(13,0),(14,0),(58,0)],[(195,9),(195,11),(242,1)]⟩,⟨9,false,[1056,1253,1320],1279,[(1,0),(2,0),(3,0),(9,0),(11,0)],[]⟩,⟨9,false,[1056,261,1315],1535,[(2,1),(11,0),(22,0)],[(234,0)]⟩,⟨9,false,[1056,261,1286],1791,[(7,2),(11,0)],[]⟩]
private def recordChunk24 : List Row := [⟨9,false,[1056,261,1318],1535,[(0,0),(11,0),(60,0)],[(175,0),(235,0)]⟩,⟨9,false,[1056,1285,292],1775,[(7,2),(8,5),(11,0),(19,0),(51,0),(56,0)],[]⟩,⟨9,false,[1056,262,1316],1279,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(7,2),(12,0),(13,0),(14,0)],[]⟩,⟨9,false,[1056,262,1317],1279,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(9,0),(11,0),(12,0),(13,0),(14,0),(15,0),(30,0)],[]⟩,⟨9,false,[1056,1286,292],1775,[(7,2),(11,0),(18,0),(19,0),(50,0),(57,0)],[]⟩,⟨9,false,[1056,1286,293],1791,[(50,0)],[]⟩,⟨9,false,[128,1216,1281],1789,[(1,5),(2,5),(3,0),(3,2),(4,5),(5,5),(7,0),(7,2),(20,0),(26,0)],[(120,2),(120,4),(133,2),(133,4),(148,7),(161,7)]⟩,⟨9,false,[128,1216,1282],1791,[(1,1),(1,2),(12,0),(52,0)],[(162,6)]⟩,⟨9,false,[128,1216,1282],1787,[(0,5),(2,5),(3,0),(3,2),(4,5),(5,5),(7,2),(12,0),(18,0),(20,0),(26,0),(52,0)],[(121,4),(138,4),(149,6),(163,6)]⟩,⟨9,false,[128,1216,1285],1759,[(0,5),(1,5),(2,5),(3,0),(3,2),(5,5),(7,2),(15,0),(20,0),(26,0)],[(122,2),(125,4),(140,2),(143,4),(147,6),(160,6)]⟩,⟨9,false,[128,1216,1286],1791,[],[]⟩,⟨9,false,[128,1216,1286],1727,[(0,5),(1,5),(2,5),(3,0),(3,2),(4,5),(5,5),(7,2),(20,0),(26,0)],[(124,2),(124,4),(142,2),(142,4)]⟩,⟨9,false,[128,1281,1122],1789,[(3,0),(3,4),(4,3),(5,3),(6,0),(7,0),(7,4),(18,0),(19,0),(30,0),(31,0),(51,0),(61,0),(62,0)],[(126,2),(126,4),(131,4),(219,7),(243,0),(243,1),(244,1)]⟩,⟨9,false,[128,1281,1186],1789,[(2,3),(3,0),(3,4),(5,3),(6,0),(7,0),(7,4),(8,3),(20,0),(30,0)],[(209,6)]⟩,⟨9,false,[128,1281,1218],1789,[(2,3),(3,0),(3,4),(4,3),(5,3),(6,0),(7,0),(7,4),(30,0),(31,0),(61,0),(83,0)],[(133,2),(243,0),(244,1)]⟩,⟨9,false,[128,1281,1250],1789,[(2,3),(3,0),(3,4),(4,3),(6,0),(7,0),(7,4),(26,0),(30,0),(31,0),(51,0),(62,0)],[(213,7)]⟩,⟨9,false,[128,1281,1253],1789,[(1,3),(2,3),(3,0),(3,4),(6,0),(7,0),(7,4),(18,4),(19,4),(20,0),(30,0),(31,0),(51,0)],[(204,7)]⟩,⟨9,false,[128,1122,1218],2043,[(2,1),(12,0),(53,0)],[(243,0),(245,0),(246,0),(247,0)]⟩,⟨9,false,[128,1122,1282],1787,[(0,5),(1,0),(2,0),(3,0),(3,2),(4,2),(4,5),(5,5),(6,0),(7,2),(12,0),(19,0),(47,0),(52,0)],[(127,4)]⟩,⟨9,false,[128,1122,1285],1791,[(1,0),(4,1),(12,0),(13,0),(15,0),(18,0),(20,0),(37,0)],[]⟩,⟨9,false,[128,1122,1285],1759,[(0,5),(3,0),(3,2),(5,5),(6,0),(7,2),(15,0),(18,0),(19,0),(20,0),(31,0),(37,0),(62,0),(91,0)],[(128,2),(130,4),(134,2),(216,6),(245,0),(247,1),(248,0)]⟩,⟨9,false,[128,1122,1286],1791,[(12,0),(13,0),(43,0),(91,0)],[(246,0),(246,1),(249,1)]⟩,⟨9,false,[128,1122,1286],1727,[(0,5),(3,0),(3,2),(4,5),(5,5),(6,0),(7,2),(18,0),(19,0),(30,0),(31,0),(61,0),(62,0),(91,0)],[(129,2),(129,4),(135,4),(250,0),(250,1),(251,1)]⟩,⟨9,false,[128,1122,1318],1535,[(3,0),(12,0),(13,0)],[(244,1),(248,0),(248,1),(249,1)]⟩]
private def recordChunk25 : List Row := [⟨9,false,[128,1122,1320],1279,[(0,0),(3,0),(3,2),(4,0),(5,0),(6,0),(7,2),(9,0),(12,0),(13,0),(18,0),(19,0),(52,0)],[]⟩,⟨9,false,[128,1186,1282],1787,[(0,5),(1,0),(2,5),(3,0),(3,2),(5,5),(6,0),(7,2),(8,1),(12,0),(30,0),(52,0)],[]⟩,⟨9,false,[128,1186,1283],1791,[(2,1),(8,0),(12,0),(13,0)],[]⟩,⟨9,false,[128,1186,1283],1783,[(0,5),(3,0),(3,2),(5,5),(6,0),(7,2),(8,5),(13,0),(20,0),(30,0)],[(210,6)]⟩,⟨9,false,[128,1186,1285],1759,[(0,5),(1,0),(2,5),(3,0),(3,2),(5,5),(6,0),(7,2),(8,1),(15,0),(20,0)],[(207,6)]⟩,⟨9,false,[128,1186,1286],1791,[(8,0),(8,5),(12,0),(15,0),(30,0)],[]⟩,⟨9,false,[128,1186,1286],1727,[(0,5),(2,5),(3,0),(3,2),(5,5),(6,0),(7,2),(8,5),(20,0),(30,0)],[]⟩,⟨9,false,[128,1186,1287],1663,[(0,5),(2,5),(3,0),(3,2),(6,0),(7,2),(8,5),(16,0),(20,0),(30,0)],[(208,6)]⟩,⟨9,false,[128,1186,1320],1279,[(0,0),(2,0),(3,0),(3,2),(5,0),(6,0),(7,2),(8,0),(9,0),(12,0),(15,0),(52,0)],[]⟩,⟨9,false,[128,1218,1282],1787,[(0,5),(2,5),(3,0),(3,2),(4,5),(5,5),(6,0),(7,2),(12,0),(47,0),(52,0)],[]⟩,⟨9,false,[128,1218,1283],1783,[(0,5),(3,0),(3,2),(4,5),(5,5),(6,0),(7,2),(13,0),(19,0),(30,0),(31,0),(53,0),(61,0),(84,0)],[(138,2)]⟩,⟨9,false,[128,1218,1285],1791,[(4,1),(12,0),(15,0),(20,0),(37,0)],[]⟩,⟨9,false,[128,1218,1285],1759,[(0,5),(2,5),(3,0),(3,2),(5,5),(6,0),(7,2),(15,0),(20,0),(31,0),(37,0),(107,0)],[(140,2),(245,0),(248,0)]⟩,⟨9,false,[128,1218,1286],1727,[(0,5),(1,0),(2,5),(3,0),(3,2),(4,5),(5,5),(6,0),(7,2),(30,0),(31,0),(37,0)],[(142,2),(246,0),(249,1)]⟩,⟨9,false,[128,1218,1287],1791,[(5,1),(12,0),(16,0),(24,0)],[]⟩,⟨9,false,[128,1218,1287],1663,[(0,5),(2,5),(3,0),(3,2),(4,5),(6,0),(7,2),(16,0),(26,0),(30,0),(61,0),(107,0)],[(143,2),(247,0),(248,1)]⟩,⟨9,false,[128,1218,1320],1279,[(0,0),(2,0),(3,0),(3,2),(4,0),(5,0),(6,0),(7,2),(12,0),(47,0)],[]⟩,⟨9,false,[128,1250,1282],1787,[(0,5),(1,0),(2,5),(3,0),(3,2),(4,5),(6,0),(7,2),(12,0),(31,0),(52,0)],[]⟩,⟨9,false,[128,1250,1283],1783,[(0,5),(3,0),(3,2),(4,5),(6,0),(7,2),(13,0),(19,0),(26,0),(30,0),(31,0),(53,0),(54,0),(113,0)],[]⟩,⟨9,false,[128,1250,1285],1759,[(0,5),(2,5),(3,0),(3,2),(6,0),(7,2),(15,0),(20,0),(26,0),(31,0),(62,0),(91,0)],[(212,7)]⟩,⟨9,false,[128,1250,1286],1791,[(12,0),(16,0),(28,0),(31,0),(91,0)],[]⟩,⟨9,false,[128,1250,1286],1727,[(0,5),(2,5),(3,0),(3,2),(4,5),(6,0),(7,2),(26,0),(30,0),(31,0),(62,0),(91,0)],[]⟩,⟨9,false,[128,1250,1287],1663,[(0,5),(1,0),(2,5),(3,0),(3,2),(4,5),(6,0),(7,2),(16,0),(26,0),(41,0),(91,0)],[(211,7)]⟩,⟨9,false,[128,1250,1320],1279,[(0,0),(2,0),(3,0),(3,2),(4,0),(6,0),(7,2),(9,0),(12,0),(16,0),(52,0)],[]⟩]
private def recordChunk26 : List Row := [⟨9,false,[128,1282,1315],1787,[(0,3),(3,0),(3,4),(4,3),(5,3),(6,0),(7,4),(12,0),(18,0),(19,0),(47,0),(52,0)],[(136,4)]⟩,⟨9,false,[128,1282,1253],1787,[(0,3),(2,3),(3,0),(3,4),(6,0),(7,4),(12,0),(18,0),(18,4),(19,4),(20,0),(30,0),(31,0),(52,0)],[(205,6)]⟩,⟨9,false,[128,1282,1317],1787,[(0,3),(2,3),(3,0),(3,4),(5,3),(6,0),(7,4),(12,0),(30,0),(52,0)],[]⟩,⟨9,false,[128,1282,1318],1787,[(0,3),(2,3),(3,0),(3,4),(4,3),(5,3),(6,0),(7,4),(12,0),(47,0),(52,0)],[]⟩,⟨9,false,[128,1282,1319],1787,[(0,3),(2,3),(3,0),(3,4),(4,3),(6,0),(7,4),(12,0),(31,0),(52,0)],[]⟩,⟨9,false,[128,1253,1285],1759,[(0,5),(1,2),(1,5),(2,5),(3,0),(3,2),(4,0),(6,0),(7,2),(15,0),(19,2),(20,0),(31,0),(91,0)],[(203,6)]⟩,⟨9,false,[128,1253,1286],1791,[(15,0),(16,0),(30,0),(31,0),(58,0),(91,0)],[]⟩,⟨9,false,[128,1253,1286],1727,[(0,5),(1,5),(2,5),(3,0),(3,2),(6,0),(7,2),(18,2),(19,2),(20,0),(30,0),(31,0),(91,0)],[]⟩,⟨9,false,[128,1253,1320],1279,[(0,0),(1,0),(2,0),(3,0),(3,2),(6,0),(7,2),(9,0),(12,0),(13,0),(15,0),(16,0),(18,2),(19,2)],[(206,7)]⟩,⟨9,false,[128,1285,1314],1759,[(0,3),(2,3),(3,0),(3,4),(5,3),(6,0),(7,4),(15,0),(20,0),(75,0)],[(217,6)]⟩,⟨9,false,[128,1285,1315],1759,[(0,3),(1,3),(3,0),(3,4),(5,3),(6,0),(7,4),(15,0),(20,0),(37,0),(91,0)],[(218,6)]⟩,⟨9,false,[128,1285,1318],1759,[(0,3),(1,3),(2,3),(3,0),(3,4),(5,3),(6,0),(6,4),(7,4),(15,0),(18,0),(20,0),(37,0)],[(214,6)]⟩,⟨9,false,[128,1285,1319],1759,[(0,3),(1,3),(2,3),(3,0),(3,4),(6,0),(7,4),(15,0),(18,4),(19,4),(20,0),(31,0),(91,0)],[(215,6)]⟩,⟨9,false,[128,1286,1317],1791,[(18,0)],[]⟩,⟨9,false,[128,1286,1314],1727,[(0,3),(2,3),(3,0),(3,4),(4,3),(5,3),(6,0),(7,4),(30,0),(31,0),(61,0)],[(142,2),(250,0),(251,1)]⟩,⟨9,false,[128,1286,1317],1727,[(0,3),(1,3),(2,3),(3,0),(3,4),(5,3),(6,0),(6,4),(7,4),(18,0),(20,0),(30,0),(61,0)],[]⟩,⟨9,false,[1152,1184,1188],1999,[(0,6),(1,5),(3,0),(4,0),(29,0),(30,0),(60,0),(61,0)],[]⟩,⟨9,false,[1152,1184,1320],1279,[(0,0),(1,0),(2,0),(5,0),(7,2),(8,1),(9,0),(13,0),(14,0)],[]⟩,⟨9,false,[1152,1216,1188],2031,[(4,2),(14,0),(30,0)],[]⟩,⟨9,false,[1152,1216,1285],1791,[(9,0),(14,0)],[]⟩,⟨9,false,[1152,1089,1217],2045,[(1,1),(17,2),(52,0)],[]⟩,⟨9,false,[1152,1089,1218],2043,[(0,1),(0,4),(12,0),(91,0)],[]⟩,⟨9,false,[1152,1089,1315],1535,[(0,4),(11,0),(17,0),(44,0)],[(252,1)]⟩,⟨9,false,[1152,1089,1188],2031,[(0,4),(4,1),(4,2),(17,0),(34,0),(61,0),(74,0)],[(116,0)]⟩]
private def recordChunk27 : List Row := [⟨9,false,[1152,1089,1252],2031,[(0,4),(5,2),(17,0)],[(117,0)]⟩,⟨9,false,[1152,1089,1285],1791,[(0,0),(1,0),(11,0),(38,0)],[]⟩,⟨9,false,[1152,1089,294],1535,[(0,1),(0,4),(1,1),(9,0),(14,0),(63,0),(64,0),(91,0)],[(253,0),(254,0)]⟩,⟨9,false,[1152,1089,1318],1535,[(11,0),(17,0)],[]⟩,⟨9,false,[1152,1089,1287],1791,[(0,0),(11,0),(38,0)],[]⟩,⟨9,false,[1152,1185,1188],1999,[(0,4),(1,5),(3,0),(4,0),(7,0),(21,0),(30,0),(34,0),(61,0)],[(118,0)]⟩,⟨9,false,[1152,98,1313],1535,[(0,2),(11,0),(17,0),(44,0)],[]⟩,⟨9,false,[1152,98,1318],1535,[(14,0),(17,0)],[]⟩,⟨9,false,[1152,98,1320],1279,[(0,0),(1,0),(1,1),(2,0),(2,1),(4,0),(5,0),(8,1),(9,0),(10,1),(11,0),(14,0),(34,0)],[]⟩,⟨9,false,[1152,1122,162],2043,[(4,2),(103,0)],[(255,0),(256,0),(257,0)]⟩,⟨9,false,[1152,1122,1218],2043,[(2,1)],[]⟩,⟨9,false,[1152,1122,1188],2031,[(4,1),(4,2)],[(256,0)]⟩,⟨9,false,[1152,1122,294],1535,[(1,1),(2,1),(9,0),(14,0),(63,0),(64,0)],[(258,1),(259,1)]⟩,⟨9,false,[1152,1122,1318],1535,[(12,0),(17,0)],[]⟩,⟨9,false,[1152,162,1312],1534,[(0,6),(1,0),(1,1),(2,6),(4,0),(4,1),(5,6),(18,0),(24,0),(35,0),(36,0),(44,0),(48,0),(74,0),(102,0)],[(255,0),(260,0)]⟩,⟨9,false,[1152,162,1313],1533,[(1,0),(1,1),(2,6),(4,0),(4,1),(5,6),(11,0),(18,0),(21,0),(24,0),(36,0),(44,0),(48,0)],[(261,0)]⟩,⟨9,false,[1152,162,1315],1535,[(2,2),(13,0),(17,0)],[]⟩,⟨9,false,[1152,162,1315],1527,[(0,6),(1,0),(1,1),(4,0),(4,1),(5,6),(13,0),(22,0),(24,0),(35,0),(48,0),(66,0),(102,0)],[]⟩,⟨9,false,[1152,162,1188],1999,[(0,6),(1,5),(4,0),(4,1),(20,0),(48,0),(66,0),(74,0)],[(256,0),(260,0),(261,0),(262,0),(263,0)]⟩,⟨9,false,[1152,162,1316],1519,[(0,6),(1,0),(1,1),(2,6),(3,0),(4,0),(4,1),(5,6),(14,0),(24,0),(34,0)],[]⟩,⟨9,false,[1152,162,1318],1535,[(1,1),(4,0),(14,0),(17,0),(24,0),(48,0)],[(262,0)]⟩,⟨9,false,[1152,162,1318],1471,[(0,6),(1,0),(1,1),(2,6),(4,0),(4,1),(5,6),(18,0),(24,0),(35,0),(36,0),(48,0),(66,0),(74,0),(102,0)],[(257,0),(263,0)]⟩,⟨9,false,[1152,162,1319],1407,[(0,6),(1,0),(1,1),(2,6),(4,0),(4,1),(16,0),(24,0),(28,0),(31,0),(35,0),(36,0),(48,0),(66,0),(103,0)],[]⟩,⟨9,false,[1152,162,1320],1279,[(0,0),(1,0),(1,1),(2,0),(4,0),(4,1),(5,0),(9,0),(11,0),(13,0),(14,0),(34,0)],[]⟩]
private def recordChunk28 : List Row := [⟨9,false,[1152,1186,1252],2031,[(5,2)],[]⟩,⟨9,false,[1152,1186,1287],1791,[(8,0),(12,0)],[]⟩,⟨9,false,[1152,226,1316],1519,[(0,6),(1,0),(1,1),(3,0),(8,1),(10,1),(14,0),(34,0)],[]⟩,⟨9,false,[1152,226,1318],1535,[(14,0),(17,0)],[]⟩,⟨9,false,[1152,226,1320],1279,[(0,0),(1,0),(1,1),(2,0),(4,0),(5,0),(5,1),(8,1),(9,0),(10,1),(11,0),(14,0)],[]⟩,⟨9,false,[1152,1250,294],1535,[(1,1),(9,0),(14,0),(63,0)],[]⟩,⟨9,false,[1152,1282,293],1503,[(1,5),(4,0),(4,1),(7,6),(14,0),(17,4),(34,0)],[]⟩,⟨9,false,[1152,1188,1319],1519,[(0,6),(6,0),(14,0),(29,0),(30,0),(31,0),(34,0),(48,0),(55,0)],[]⟩,⟨9,false,[1152,229,1316],1519,[(0,6),(3,0),(4,0),(4,1),(8,1),(10,1),(14,0),(34,0)],[]⟩,⟨9,false,[1152,229,1318],1535,[(14,0),(17,0),(48,0)],[]⟩,⟨9,false,[1152,229,1320],1279,[(0,0),(1,0),(2,0),(4,0),(4,1),(5,0),(5,1),(8,1),(9,0),(10,1),(11,0),(14,0)],[]⟩,⟨9,false,[1152,1253,294],1535,[(4,1),(5,1),(9,0),(14,0)],[]⟩,⟨9,false,[1152,1253,1320],1279,[(0,0),(1,0),(2,0),(9,0),(11,0),(12,0),(13,0),(14,0)],[]⟩,⟨9,false,[1152,262,1317],1279,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(9,0),(11,0),(12,0),(13,0),(14,0),(15,0),(17,0)],[]⟩,⟨9,false,[192,1089,1281],1789,[(0,0),(1,0),(3,2),(6,0),(9,0),(11,0),(20,2),(23,0),(44,0),(52,0)],[]⟩,⟨9,false,[192,1089,1287],1791,[(11,0),(16,0),(26,0)],[]⟩,⟨9,false,[192,1089,1320],1279,[(2,0),(3,0),(4,0),(5,0),(6,0),(9,0),(11,0),(12,0)],[]⟩,⟨9,false,[192,1153,1281],1789,[(0,0),(3,0),(6,0),(7,1),(11,0),(23,0)],[]⟩,⟨9,false,[192,1153,1320],1279,[(1,0),(2,0),(4,0),(5,0),(6,0),(7,0),(7,1),(11,0)],[]⟩,⟨9,false,[192,1185,1281],1789,[(0,0),(4,0),(6,0),(9,0),(11,0),(23,0),(30,0)],[]⟩,⟨9,false,[192,1185,1320],1279,[(1,0),(2,0),(3,0),(5,0),(6,0),(9,0),(11,0),(15,0)],[]⟩,⟨9,false,[1216,65,1312],1535,[(0,0),(0,1)],[]⟩,⟨9,false,[1216,65,1312],1534,[(0,0),(0,1),(1,1),(5,6),(7,1),(8,1),(33,0),(53,0)],[(173,11)]⟩,⟨9,false,[1216,65,1315],1535,[(13,0),(42,0),(53,0)],[]⟩]
private def recordChunk29 : List Row := [⟨9,false,[1216,65,1319],1535,[(16,0),(27,0),(31,0)],[]⟩,⟨9,false,[1216,65,1320],1535,[],[]⟩,⟨9,false,[1216,65,1320],1279,[(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(7,1),(8,1),(13,0),(16,0),(82,0)],[]⟩,⟨9,false,[1216,1089,129],2045,[(3,2),(32,0),(38,0),(81,0)],[(264,0),(265,0),(266,0),(267,0)]⟩,⟨9,false,[1216,1089,1185],2045,[(1,1),(11,0),(47,0),(51,0),(61,0),(92,0)],[]⟩,⟨9,false,[1216,1089,1281],2045,[(1,1)],[(151,2),(268,2),(269,0)]⟩,⟨9,false,[1216,1089,1315],1535,[(9,0),(11,0),(12,0),(13,0),(51,0),(52,0),(53,0)],[(270,5)]⟩,⟨9,false,[1216,1089,1316],1535,[(11,0),(29,0),(51,0),(52,0),(68,0)],[]⟩,⟨9,false,[1216,1089,1319],1535,[(11,0),(31,0),(51,0),(52,0)],[(271,2)]⟩,⟨9,false,[1216,1089,296],1535,[(0,1),(1,1),(9,0)],[(154,0),(154,2),(272,2)]⟩,⟨9,false,[1216,1089,296],1279,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(9,0),(13,0),(14,0),(15,0),(16,0),(38,0)],[(146,0),(146,2),(174,11),(273,2)]⟩,⟨9,false,[1216,1089,1320],1535,[(3,1),(4,1)],[]⟩,⟨9,false,[1216,129,1312],1534,[(0,0),(0,1),(1,6),(2,6),(3,0),(3,1),(4,6),(5,6),(32,0),(33,0),(45,0),(46,0),(52,0),(53,0),(63,0),(64,0)],[(264,0),(264,1),(266,6),(266,7)]⟩,⟨9,false,[1216,129,1314],1535,[(1,2),(12,0),(18,0),(52,0)],[]⟩,⟨9,false,[1216,129,1314],1531,[(0,0),(0,1),(2,6),(3,0),(3,1),(4,6),(5,6),(12,0),(18,0),(33,0),(45,0),(46,0),(52,0),(63,0),(64,0),(82,0)],[(265,6)]⟩,⟨9,false,[1216,129,1320],1535,[(0,1),(3,1)],[]⟩,⟨9,false,[1216,129,1320],1279,[(0,0),(0,1),(1,0),(2,0),(3,0),(3,1),(4,0),(5,0),(12,0),(13,0),(15,0),(16,0),(63,0),(64,0),(81,0),(82,0)],[(267,0),(267,1),(267,6),(267,7)]⟩,⟨9,false,[1216,1153,1320],1535,[],[]⟩,⟨9,false,[1216,161,1312],1534,[(0,0),(0,1),(4,1),(7,1),(8,1),(53,0),(72,0)],[]⟩,⟨9,false,[1216,161,1315],1535,[(13,0),(22,0),(53,0)],[]⟩,⟨9,false,[1216,161,1320],1535,[],[]⟩,⟨9,false,[1216,161,1320],1279,[(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(4,1),(5,0),(7,1),(8,1),(13,0),(16,0)],[]⟩,⟨9,false,[1216,1185,296],1535,[],[(159,0),(159,8)]⟩,⟨9,false,[1216,1185,1320],1535,[(1,1),(3,1)],[]⟩]
private def recordChunk30 : List Row := [⟨9,false,[1216,257,1314],1535,[(1,1),(12,0),(24,0),(38,0),(52,0)],[(164,0)]⟩,⟨9,false,[1216,257,1314],1531,[(0,1),(7,0),(7,1),(12,0),(21,0),(27,0),(33,0),(38,0),(40,0),(52,0),(82,0)],[(150,0),(165,0),(176,8),(177,10),(274,0),(275,0)]⟩,⟨9,false,[1216,257,1285],1791,[(38,0)],[(142,8),(274,0),(275,1)]⟩,⟨9,false,[1216,257,1317],1535,[(4,1),(21,0),(30,0)],[(167,0)]⟩,⟨9,false,[1216,1281,1282],1791,[(0,1),(11,0)],[(268,2),(276,0),(276,2)]⟩,⟨9,false,[1216,1281,1284],1791,[(0,1),(3,1),(7,1)],[]⟩,⟨9,false,[1216,1281,292],2031,[],[]⟩,⟨9,false,[1216,1281,292],1519,[(0,5),(3,0),(3,1),(7,1),(18,0),(19,0),(45,0),(46,0),(50,0),(57,0),(63,0),(64,0)],[(169,2),(169,4),(269,0),(269,1),(276,0),(276,1)]⟩,⟨9,false,[1216,1281,1285],1791,[(0,1),(11,0),(35,0),(45,0)],[]⟩,⟨9,false,[65,1280,1251],1791,[(10,0),(10,3),(13,0),(33,0)],[]⟩,⟨9,false,[65,1280,1315],1791,[(27,0)],[]⟩,⟨9,false,[65,1280,1318],1791,[],[]⟩,⟨9,false,[65,1251,1320],1279,[(0,0),(0,2),(1,0),(1,2),(3,0),(4,0),(6,0),(7,2),(8,2),(9,0),(13,0),(16,0)],[]⟩,⟨9,false,[1089,256,1280],1791,[(0,4),(1,4),(7,2),(8,2)],[(277,2)]⟩,⟨9,false,[1089,256,1283],1791,[(0,4),(1,4),(13,0),(85,0)],[]⟩,⟨9,false,[1089,256,1315],1535,[(2,1),(13,0),(38,0)],[]⟩,⟨9,false,[1089,256,1315],1527,[(7,6),(8,6),(13,0),(17,1),(20,1),(26,0),(29,0),(30,0),(31,0),(38,0),(60,0),(61,0),(85,0)],[(179,0),(179,2),(277,2)]⟩,⟨9,false,[1089,256,1319],1535,[(5,1),(26,0)],[]⟩,⟨9,false,[1089,256,1121],1791,[(0,0),(1,2),(1,4),(13,0)],[]⟩,⟨9,false,[1089,256,1315],1279,[(0,0),(0,6),(1,0),(1,6),(2,0),(3,0),(4,0),(5,0),(6,0),(7,6),(8,6),(9,0),(11,0),(12,0),(13,0),(26,0),(53,0)],[]⟩,⟨9,false,[1089,256,1315],1271,[(0,6),(1,6),(6,0),(7,6),(8,6),(13,0),(17,0),(20,0),(26,0),(53,0),(82,0),(84,0)],[]⟩,⟨9,false,[1089,256,1318],1279,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(17,0),(20,0),(26,0)],[]⟩,⟨9,false,[1089,1280,263],1791,[(7,4),(8,4)],[]⟩,⟨9,false,[1089,1121,1320],1279,[(0,4),(1,2),(2,1),(3,0),(4,0),(5,0),(6,0),(7,4),(8,2),(9,0),(10,1),(11,0),(12,0),(13,0)],[]⟩]
private def recordChunk31 : List Row := [⟨9,false,[1089,129,1312],1533,[(1,6),(3,1),(8,6),(17,1),(18,0),(23,0),(32,0),(37,0),(67,0),(102,0)],[(180,2),(222,4),(255,4),(262,8),(264,0),(267,0),(278,1),(279,0)]⟩,⟨9,false,[1089,129,1312],1532,[(1,6),(3,1),(8,6),(17,1),(18,0),(19,1),(23,0),(27,0),(32,0),(67,0),(108,0)],[(229,10),(263,8),(280,0),(281,0),(282,1),(283,0),(284,0),(285,0),(286,0),(287,0)]⟩,⟨9,false,[1089,129,1251],2045,[],[(281,0),(288,0),(289,0)]⟩,⟨9,false,[1089,129,1283],1789,[(0,4),(3,5),(9,2),(18,4),(19,1),(23,0),(32,0),(33,0),(73,0),(81,0),(95,0)],[(278,1),(282,1),(290,1)]⟩,⟨9,false,[1089,129,1188],2029,[(0,4),(1,6),(4,3),(8,2),(17,1),(18,0),(23,4),(67,0),(73,0),(102,0),(109,0)],[(284,0),(284,6)]⟩,⟨9,false,[1089,129,1252],2029,[(0,4),(17,1),(18,0),(19,1),(23,4),(67,0),(95,0)],[(182,2),(182,10),(256,4),(256,8),(279,0),(279,7),(285,0),(285,7)]⟩,⟨9,false,[1089,129,1317],1533,[(1,6),(3,1),(4,3),(8,2),(18,0),(32,0),(37,0),(61,0),(73,0)],[]⟩,⟨9,false,[1089,129,1317],1501,[(1,6),(3,1),(17,1),(18,0),(19,1),(21,0),(23,0),(27,0),(32,0),(37,0),(108,0),(112,0)],[(181,2),(224,4),(228,10),(261,8),(265,0),(288,0)]⟩,⟨9,false,[1089,129,1318],1533,[(1,6),(3,1),(8,6),(17,1),(18,0),(19,1),(23,0),(32,0),(37,0),(67,0),(81,0),(108,0),(109,0)],[(227,10),(260,8),(266,0),(267,0),(279,7)]⟩,⟨9,false,[1089,129,1318],1469,[(1,6),(3,1),(8,6),(17,1),(18,0),(19,1),(23,0),(27,0),(32,0),(67,0),(108,0)],[(183,2),(223,4),(257,4),(284,6),(285,7),(289,0),(290,1),(291,0),(292,0),(293,0)]⟩,⟨9,false,[1089,1185,1154],2041,[(0,0),(1,0),(3,1),(4,1),(7,0),(8,0),(18,0),(21,0),(44,0),(47,0),(67,0),(74,0)],[(294,8)]⟩,⟨9,false,[1089,1185,1251],2045,[(1,4)],[]⟩,⟨9,false,[1089,1185,1188],2013,[(0,0),(1,4),(3,1),(4,0),(7,0),(8,0),(37,0),(44,0),(61,0),(91,0)],[(294,8)]⟩,⟨9,false,[1089,1185,1252],2045,[(1,4),(3,1),(21,0)],[]⟩,⟨9,false,[1089,1249,1320],1279,[(2,0),(3,0),(4,0),(6,0),(7,4),(8,2),(9,0),(10,1),(11,0),(12,0),(16,0)],[]⟩,⟨9,false,[1089,1155,1317],1535,[(0,0),(1,0),(11,0),(38,0)],[]⟩,⟨9,false,[1089,1155,1319],1535,[(0,0),(11,0),(38,0)],[]⟩,⟨9,false,[1089,1155,1320],1279,[(4,0),(5,0),(6,0),(9,0),(11,0),(12,0),(13,0),(14,0)],[]⟩,⟨9,false,[1089,227,1312],1535,[(5,1),(11,0),(12,0),(26,0),(39,0),(40,0)],[(278,5)]⟩,⟨9,false,[1089,227,1312],1534,[(2,0),(2,1),(3,6),(4,6),(5,0),(5,1),(19,1),(22,1),(25,0),(26,0),(27,0),(28,0),(39,0),(40,0),(69,0),(77,0)],[(282,5)]⟩,⟨9,false,[1089,227,1313],1533,[(1,0),(2,0),(2,1),(3,1),(3,6),(4,6),(5,0),(5,1),(11,0),(22,1),(25,0),(26,0),(40,0),(44,0)],[]⟩,⟨9,false,[1089,227,1316],1519,[(2,0),(2,1),(4,6),(5,0),(5,1),(14,0),(19,0),(19,1),(22,1),(25,0),(26,0),(27,0),(34,0),(39,0),(40,0)],[]⟩,⟨9,false,[1089,227,1318],1471,[(2,0),(2,1),(3,6),(4,6),(5,0),(5,1),(19,1),(22,1),(25,0),(26,0),(27,0),(28,0),(39,0),(40,0),(69,0),(77,0)],[(290,5)]⟩,⟨9,false,[1089,227,1320],1279,[(2,0),(2,1),(3,0),(4,0),(5,0),(5,1),(6,0),(9,0),(11,0),(12,0),(19,1),(22,1)],[]⟩]
private def recordChunk32 : List Row := [⟨9,false,[1089,1251,1284],1791,[(10,0),(11,0)],[]⟩,⟨9,false,[1089,259,1312],1535,[(11,0),(38,0)],[]⟩,⟨9,false,[1089,1283,288],1535,[(2,1),(6,0),(11,0),(12,0),(38,0)],[]⟩,⟨9,false,[1089,1283,294],1471,[(2,5),(7,6),(8,6),(9,0),(10,5),(11,0),(12,0),(23,0),(24,0),(39,0),(85,0)],[(221,5)]⟩,⟨9,false,[1089,1283,288],1791,[(11,0),(12,0),(13,0)],[(295,5)]⟩,⟨9,false,[1089,1283,1188],1791,[(0,2),(1,2),(3,0),(4,0),(11,0),(50,0),(66,0),(73,0)],[(296,2)]⟩,⟨9,false,[1089,1283,294],1727,[(7,6),(8,6),(10,5),(11,0),(12,0),(13,0),(32,0),(35,0),(39,0),(51,0)],[(295,5)]⟩,⟨9,false,[1089,1283,294],1215,[(0,6),(1,6),(2,5),(7,6),(8,6),(9,0),(10,5),(11,0),(12,0),(13,0),(23,0),(24,0),(25,0)],[(187,1),(187,3),(187,5),(252,1),(252,3),(252,5),(296,2),(296,4),(296,5)]⟩,⟨9,false,[1089,1188,296],1279,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(9,0),(13,0),(16,0),(79,0),(85,0)],[]⟩,⟨9,false,[1089,1188,1320],1279,[(2,0),(5,0),(6,0),(9,0),(11,0),(12,0),(14,0),(15,0)],[]⟩,⟨9,false,[1089,1252,288],1535,[(3,1),(3,4),(5,1),(6,0),(11,0),(12,0),(17,1)],[(193,2),(297,0),(298,0),(299,0)]⟩,⟨9,false,[1089,1252,296],1279,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(9,0),(13,0),(15,0),(85,0),(99,0)],[]⟩,⟨9,false,[1089,1252,1320],1279,[(2,0),(4,0),(6,0),(9,0),(11,0),(12,0),(14,0),(16,0)],[]⟩,⟨9,false,[1089,262,1312],1535,[(11,0),(12,0),(38,0),(51,0),(52,0)],[]⟩,⟨9,false,[1089,262,1312],1534,[(7,6),(8,6),(23,0),(24,0),(25,0),(38,0),(51,0),(52,0)],[(238,11)]⟩,⟨9,false,[1089,262,1315],1527,[(7,6),(8,6),(13,0),(23,0),(24,0),(25,0),(38,0),(51,0),(52,0)],[(237,11)]⟩,⟨9,false,[1089,262,1316],1519,[(8,6),(14,0),(23,0),(24,0),(25,0),(29,0),(34,0),(38,0),(51,0),(52,0)],[]⟩,⟨9,false,[1089,262,1319],1535,[(5,1),(16,0),(38,0)],[]⟩,⟨9,false,[1089,262,1319],1407,[(7,6),(8,6),(16,0),(23,0),(24,0),(25,0),(31,0),(38,0),(51,0),(52,0)],[]⟩,⟨9,false,[1089,262,1312],1279,[(0,0),(0,6),(1,0),(1,6),(2,0),(3,0),(4,0),(5,0),(6,0),(7,6),(8,6),(9,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(23,0),(24,0),(25,0),(100,0)],[(240,11),(253,0),(253,2),(258,5)]⟩,⟨9,false,[1089,262,1312],1278,[(0,6),(1,6),(7,6),(8,6),(9,0),(23,0),(24,0),(25,0),(100,0),(106,0)],[(241,11),(299,7),(299,9),(300,0),(300,2),(301,2)]⟩,⟨9,false,[1089,262,1315],1271,[(0,6),(1,6),(7,6),(8,6),(9,0),(13,0),(23,0),(24,0),(25,0),(54,0),(106,0)],[(196,0),(196,2),(239,11),(254,0),(254,2),(259,5),(298,7),(298,9)]⟩,⟨9,false,[1089,262,1316],1279,[(0,0),(0,6),(1,0),(1,6),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(7,2),(9,0),(13,0),(14,0),(29,0)],[]⟩,⟨9,false,[1089,262,1316],1263,[(0,6),(1,6),(8,6),(9,0),(14,0),(23,0),(24,0),(25,0),(29,0),(55,0),(71,0),(93,0)],[(197,0),(198,2),(297,9)]⟩]
private def recordChunk33 : List Row := [⟨9,false,[1089,262,1319],1279,[(0,0),(0,6),(1,0),(1,6),(2,0),(3,0),(4,0),(5,0),(6,0),(7,6),(8,6),(9,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(25,0),(31,0)],[]⟩,⟨9,false,[1089,262,1319],1151,[(0,6),(1,6),(7,6),(8,6),(9,0),(16,0),(23,0),(24,0),(25,0),(31,0),(64,0),(72,0),(106,0)],[(199,0),(199,2)]⟩,⟨9,false,[1089,263,1312],1535,[(11,0),(26,0)],[]⟩,⟨9,false,[1089,1287,288],1535,[(5,1),(6,0),(11,0),(12,0)],[(302,2)]⟩,⟨9,false,[129,1280,1186],1790,[(0,0),(0,4),(2,3),(3,0),(3,4),(5,3),(8,3),(32,0),(45,0)],[(281,1),(289,7)]⟩,⟨9,false,[129,1280,1250],1790,[(0,0),(0,4),(2,3),(3,0),(3,4),(4,3),(17,0),(18,0),(23,0),(27,0),(32,0),(46,0),(70,0),(73,0)],[]⟩,⟨9,false,[129,1280,1314],1790,[(0,0),(0,4),(2,3),(3,0),(3,4),(4,3),(5,3),(18,0),(21,0),(23,0),(32,0),(67,0),(73,0),(81,0)],[(280,0),(283,1),(293,7)]⟩,⟨9,false,[129,1280,1317],1790,[(0,0),(0,4),(1,3),(2,3),(3,0),(3,4),(5,3),(21,0),(23,0),(32,0),(33,0),(45,0),(67,0),(105,0)],[(287,1),(292,6)]⟩,⟨9,false,[129,1280,1318],1790,[(0,0),(0,4),(1,3),(2,3),(3,0),(3,4),(4,3),(5,3),(32,0),(33,0),(45,0),(46,0),(63,0),(64,0),(81,0),(82,0)],[(286,0),(286,1),(291,6),(291,7)]⟩,⟨9,false,[129,1186,1282],1787,[(0,0),(0,2),(2,5),(3,0),(3,2),(5,5),(8,1),(12,0),(45,0)],[]⟩,⟨9,false,[129,1186,1283],1791,[(2,1),(8,0),(12,0),(13,0)],[]⟩,⟨9,false,[129,1186,1283],1783,[(0,0),(0,2),(3,0),(3,2),(5,5),(8,5),(13,0),(32,0),(45,0)],[(288,7)]⟩,⟨9,false,[129,1186,1320],1279,[(0,0),(0,2),(2,0),(3,0),(3,2),(5,0),(6,0),(9,0),(12,0),(15,0)],[]⟩,⟨9,false,[129,1250,1282],1787,[(0,0),(0,2),(2,5),(3,0),(3,2),(4,5),(12,0),(17,0),(23,0),(46,0),(47,0)],[]⟩,⟨9,false,[129,1250,1283],1783,[(0,0),(0,2),(3,0),(3,2),(4,5),(13,0),(17,0),(19,0),(23,0),(27,0),(32,0),(46,0)],[]⟩,⟨9,false,[129,1250,1320],1279,[(0,0),(0,2),(2,0),(3,0),(3,2),(4,0),(6,0),(9,0),(12,0),(16,0)],[]⟩,⟨9,false,[129,1282,1312],1787,[(0,0),(0,4),(2,3),(3,0),(3,4),(4,3),(5,3),(12,0),(18,0),(21,0),(23,0),(47,0),(52,0)],[]⟩,⟨9,false,[129,1282,1315],1787,[(0,0),(0,4),(3,0),(3,4),(4,3),(5,3),(12,0),(17,0),(18,0),(19,0),(23,0),(33,0),(47,0)],[]⟩,⟨9,false,[129,1282,1317],1787,[(0,0),(0,4),(2,3),(3,0),(3,4),(5,3),(12,0),(17,0),(21,0),(23,0),(45,0)],[]⟩,⟨9,false,[129,1282,1318],1787,[(0,0),(0,4),(2,3),(3,0),(3,4),(4,3),(5,3),(12,0),(17,0),(47,0)],[]⟩,⟨9,false,[129,1282,1319],1787,[(0,0),(0,4),(2,3),(3,0),(3,4),(4,3),(12,0),(17,0),(23,0),(46,0),(47,0)],[]⟩,⟨9,false,[1153,226,1320],1279,[(1,0),(1,1),(2,0),(4,0),(5,0),(5,1),(6,0),(8,1),(9,0),(10,1),(11,0),(14,0)],[]⟩,⟨9,false,[1185,256,1314],1279,[(0,0),(0,6),(1,0),(2,0),(3,0),(4,0),(4,6),(5,0),(6,0),(7,6),(8,0),(8,2),(9,0),(12,0),(52,0)],[]⟩,⟨9,false,[1185,256,1314],1275,[(0,6),(4,6),(6,0),(7,6),(12,0),(17,0),(20,0),(21,0),(26,0),(40,0),(52,0),(87,0)],[(201,8)]⟩]
private def recordChunk34 : List Row := [⟨9,false,[1185,256,1315],1279,[(0,0),(0,6),(1,0),(2,0),(3,0),(4,0),(4,6),(5,0),(6,0),(7,6),(8,6),(9,0),(11,0),(12,0),(13,0),(26,0),(53,0)],[]⟩,⟨9,false,[1185,256,1315],1271,[(0,6),(4,6),(6,0),(7,6),(8,6),(13,0),(17,0),(20,0),(21,0),(26,0),(53,0),(73,0)],[(202,8)]⟩,⟨9,false,[1185,256,1318],1279,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(17,0),(20,0),(26,0)],[]⟩,⟨10,false,[32,1088],1023,[(0,0),(0,2),(2,1),(3,1),(4,1),(5,1),(7,2),(12,0),(20,0),(23,0),(23,2),(26,0),(32,0),(81,0)],[(303,0),(304,0),(305,0)]⟩,⟨10,false,[32,1216],1023,[(0,0),(0,2),(1,1),(2,1),(3,1),(4,1),(5,1),(7,2),(20,0),(23,0),(26,0),(32,0),(33,0),(81,0),(82,0)],[(306,0),(306,1),(307,0),(307,1)]⟩,⟨10,false,[32,98],1023,[(0,0),(0,2),(1,1),(2,1),(7,2),(8,1),(10,1),(61,0),(85,0)],[(308,0),(308,1),(309,1)]⟩,⟨10,false,[32,1122],1023,[(0,0),(0,2),(3,1),(4,1),(5,1),(6,0),(7,2),(12,0),(13,0),(20,2),(23,0),(26,2),(30,0),(31,0),(32,0),(33,0),(73,0),(81,0),(95,0)],[(310,0),(310,1),(311,1)]⟩,⟨10,false,[32,1186],1023,[(0,0),(0,2),(2,1),(3,1),(5,1),(6,0),(7,2),(8,1),(20,0),(30,0),(81,0),(94,0)],[(312,0),(313,0),(314,0),(315,0)]⟩,⟨10,false,[32,1218],1023,[(0,0),(0,2),(2,1),(3,1),(4,1),(5,1),(6,0),(7,2),(12,0),(23,0),(30,0),(31,0),(32,0),(61,0),(73,0),(84,0)],[(316,0),(317,0),(318,0),(319,0)]⟩,⟨10,false,[32,1250],1023,[(0,0),(0,2),(2,1),(3,1),(4,1),(6,0),(7,2),(12,0),(16,0),(23,0),(26,0),(30,0),(31,0),(32,0),(62,0),(72,0),(81,0)],[(320,0),(321,0),(322,0)]⟩,⟨10,false,[32,1282],767,[(0,0),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,0),(12,0),(20,0),(23,0),(26,0),(38,0),(61,0),(87,0)],[(303,0),(304,1),(306,0),(308,0),(310,0),(311,1),(312,0),(313,1),(315,0),(316,0),(319,0),(320,0),(322,0),(323,0)]⟩,⟨10,false,[32,1282],763,[(0,0),(6,0),(7,0),(20,0),(23,0),(26,0)],[(303,0),(305,1),(307,0),(314,1),(317,1),(321,1),(324,0),(325,0),(326,0),(327,0),(328,0),(329,0),(330,0),(331,0)]⟩,⟨10,false,[32,1221],1023,[(0,0),(0,2),(1,1),(2,1),(3,1),(5,1),(6,0),(6,2),(7,2),(15,0),(20,0),(23,0),(30,0),(61,0),(94,0)],[(323,1),(326,0),(329,1),(332,0),(333,0),(334,0),(335,0)]⟩,⟨10,false,[32,1253],1023,[(0,0),(0,2),(1,1),(2,1),(3,1),(6,0),(7,2),(15,0),(16,0),(20,0),(23,0),(26,0),(30,0),(31,0),(61,0),(62,0)],[(327,0),(327,1),(336,0),(336,1),(337,1),(338,1)]⟩,⟨10,false,[32,1285],767,[(0,0),(1,0),(2,0),(3,0),(4,0),(4,1),(5,0),(6,0),(7,0),(8,1),(9,0),(15,0),(20,0),(23,0),(26,0),(72,0),(73,0)],[(315,0),(318,1),(322,1),(333,0),(335,0),(336,0),(338,1)]⟩,⟨10,false,[32,1286],767,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(20,0),(23,0),(26,0),(81,0),(82,0),(85,0)],[(319,0),(319,1),(334,0),(334,1),(335,0),(335,1),(337,1),(339,11)]⟩,⟨10,false,[1056,1088],1023,[(0,0),(1,0),(2,1),(2,2),(3,1),(3,2),(4,1),(4,2),(5,1),(5,2),(11,0),(12,0),(23,0),(24,0),(60,0),(61,0)],[(340,5),(341,0),(341,2),(342,2),(343,2),(344,0),(344,2),(345,2),(346,0),(346,2),(347,0),(347,2),(348,0),(348,2),(349,0),(349,2),(350,4),(350,5),(351,0),(351,2),(352,0),(352,2),(353,0),(353,2),(354,0),(354,2),(355,0),(355,2),(356,2)]⟩,⟨10,false,[1056,1152],1023,[(0,0),(0,2),(1,1),(1,2),(2,1),(2,2),(3,0),(3,1),(4,1),(4,2),(5,1),(5,2),(7,0),(17,0),(60,0),(63,0),(64,0),(105,0),(111,0)],[(341,0),(341,1),(357,1),(358,0),(358,1),(359,0),(359,1),(360,1)]⟩,⟨10,false,[1056,1152],1022,[(0,0),(0,2),(3,0),(3,1),(7,0),(17,0),(34,0),(44,0),(60,0),(66,0),(69,0),(74,0),(91,0),(107,0),(108,0)],[(361,0),(361,1),(362,0),(362,1),(363,1),(364,0),(364,1),(365,0),(365,1),(366,0),(366,1),(367,0),(367,1),(368,1),(369,1)]⟩,⟨10,false,[1056,160],1023,[(0,0),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,0),(4,1),(5,2),(6,0),(8,1),(11,0),(17,0),(21,0),(26,0),(60,0)],[(343,4),(370,0),(371,0),(372,0),(373,0),(374,5),(375,0),(376,0),(377,0),(378,0),(379,0),(380,0),(381,0),(382,0)]⟩,⟨10,false,[1056,1184],1023,[(0,0),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,0),(5,1),(5,2),(11,0),(15,0),(20,0),(60,0),(71,0),(72,0),(104,0),(105,0)],[(341,2),(353,2),(355,4),(359,2),(383,0),(384,0),(385,0),(386,5),(387,0),(388,0),(389,0),(390,0),(391,1),(392,0)]⟩,⟨10,false,[1056,192],1023,[(0,0),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,1),(4,2),(5,1),(5,2),(9,0),(9,1),(11,0),(17,0),(20,0),(23,0),(26,0),(51,0),(83,0),(86,0)],[]⟩,⟨10,false,[1056,1216],1023,[(0,0),(0,2),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,1),(4,2),(5,1),(5,2),(7,2),(9,0),(11,0),(23,0),(60,0),(83,0),(86,0)],[(342,2),(342,4),(354,2),(354,4),(357,1),(370,0),(370,1),(383,0),(383,1),(390,0),(390,1),(393,0),(393,1),(394,1),(395,0),(395,1),(396,1),(397,1),(398,2),(398,4),(399,1),(400,1),(401,1),(402,0),(402,1),(403,0),(403,1),(404,1),(405,1),(406,1)]⟩,⟨10,false,[1056,1216],1022,[(0,0),(0,2),(7,2),(23,0),(51,0),(83,0),(86,0),(91,0),(107,0),(108,0)],[(369,1),(402,8),(402,10),(407,0),(407,1),(408,1),(409,0),(409,1),(410,1),(411,1),(412,1),(413,0),(413,1),(414,0),(414,1),(415,2),(415,4),(416,0),(416,1),(417,0),(417,1),(418,7),(419,1),(420,1),(421,8),(421,10),(422,1),(423,1),(424,0),(424,1),(425,0),(425,1),(426,0),(426,1),(427,1),(428,1)]⟩]
private def recordChunk35 : List Row := [⟨10,false,[1056,1089],1023,[(0,0),(1,0),(2,1),(2,2),(3,1),(3,2),(4,1),(4,2),(5,1),(5,2),(6,0),(7,0),(11,0),(21,0),(23,0),(51,0)],[(344,2),(356,2)]⟩,⟨10,false,[1056,1089],1021,[(1,0),(1,1),(3,2),(7,0),(8,1),(11,0),(39,0),(51,0),(66,0),(69,0),(83,0),(86,0),(91,0)],[(344,0),(345,2),(346,1),(358,0),(361,0),(371,1),(384,0),(385,1),(393,0),(407,0),(429,0),(430,0),(431,0),(432,0),(433,0),(434,0),(435,0),(436,0),(437,1),(438,0),(439,0),(440,0),(441,0),(442,0),(443,0),(444,0),(445,0),(446,0),(447,0),(448,0),(449,0),(450,0),(451,0),(452,0),(453,0)]⟩,⟨10,false,[1056,1153],1021,[(3,0),(3,1),(7,0),(11,0),(17,0),(35,0),(39,0),(51,0),(60,0),(71,0),(83,0),(86,0),(93,0)],[(347,0),(347,1),(394,1),(408,1),(442,0),(442,1),(454,1),(455,0),(455,1),(456,0),(456,1),(457,7),(458,0),(458,1),(459,1),(460,0),(460,1)]⟩,⟨10,false,[1056,1185],1023,[(0,0),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,0),(5,1),(5,2),(6,0),(7,0),(11,0),(21,0),(23,0),(51,0)],[(392,0)]⟩,⟨10,false,[1056,1185],1021,[(4,0),(4,1),(7,0),(8,1),(11,0),(20,0),(21,0),(30,0),(39,0),(51,0),(61,0),(63,0),(66,0),(69,0),(83,0),(86,0),(91,0),(94,0),(105,0),(112,0)],[(349,1),(362,0),(395,0),(409,0),(446,0),(452,1),(460,0),(461,0),(462,0),(463,0),(464,0),(465,0),(466,8),(467,0),(468,0),(469,1),(470,0)]⟩,⟨10,false,[1056,193],1021,[(0,0),(3,2),(7,0),(9,1),(21,0),(24,1),(25,1),(27,0),(51,0),(105,0),(111,0)],[(348,0),(348,1),(378,8),(378,10),(396,1),(410,1),(471,1),(472,0),(472,1),(473,0),(473,1),(474,0),(474,1),(475,0),(475,1),(476,1),(477,1),(478,0),(478,1),(479,0),(479,1)]⟩,⟨10,false,[1056,1217],1023,[(0,0),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,1),(4,2),(5,1),(5,2),(6,0),(7,0),(9,0),(11,0),(23,0)],[(406,1)]⟩,⟨10,false,[1056,98],1023,[(0,0),(1,0),(1,1),(2,0),(2,1),(3,2),(4,2),(5,2),(8,1),(10,1),(11,0),(18,0),(24,0),(24,1),(35,0),(60,0),(66,0),(83,0)],[(480,1),(481,1),(482,1),(483,1)]⟩,⟨10,false,[1056,1122],1023,[(0,0),(1,0),(2,0),(3,1),(3,2),(4,1),(4,2),(5,1),(5,2),(6,0),(11,0),(12,0),(13,0),(23,0),(24,0),(43,0),(60,0)],[(346,2),(346,4),(350,4),(363,1),(412,1),(430,0),(430,1),(437,1),(454,1),(461,0),(461,1),(471,1),(484,1),(485,0),(485,1),(486,0),(486,1),(487,0),(487,1),(488,1),(489,1),(490,1),(491,0),(491,1),(492,0),(492,1),(493,1),(494,1),(495,1),(496,5)]⟩,⟨10,false,[1056,1154],1023,[(0,0),(1,0),(2,1),(2,2),(3,0),(4,1),(4,2),(5,1),(5,2),(6,0),(7,0),(11,0),(12,0),(18,0),(23,0),(24,0),(29,0),(44,0),(60,0),(66,0),(107,0)],[(431,0),(442,0),(462,2),(497,0)]⟩,⟨10,false,[1056,162],1023,[(0,0),(1,0),(1,1),(2,2),(3,2),(4,0),(4,1),(5,2),(11,0),(18,0),(20,0),(21,0),(24,0),(35,0),(60,0),(66,0),(83,0)],[(432,0),(485,0),(498,0),(499,0),(500,0),(501,0),(502,0),(503,0),(504,0),(505,0),(506,0),(507,0)]⟩,⟨10,false,[1056,1186],1023,[(0,0),(1,0),(2,1),(2,2),(3,1),(3,2),(4,0),(5,1),(5,2),(6,0),(8,0),(8,1),(11,0),(24,0),(60,0)],[(347,2),(353,2),(364,0),(413,0),(436,1),(446,0),(455,0),(458,8),(463,1),(472,0),(492,0),(497,2),(508,5),(509,0),(510,0),(511,0),(512,0),(513,0),(514,0),(515,0)]⟩,⟨10,false,[1056,194],1023,[(0,0),(1,0),(1,1),(2,2),(3,2),(4,2),(5,2),(8,1),(9,0),(9,1),(11,0),(18,0),(23,0),(35,0),(60,0),(66,0),(86,0)],[(348,2),(516,0),(517,0),(518,0),(519,0),(520,0),(521,0),(522,0),(523,0),(524,0)]⟩,⟨10,false,[1056,1218],1023,[(0,0),(1,0),(2,1),(2,2),(3,1),(3,2),(4,1),(4,2),(5,1),(5,2),(6,0),(9,0),(11,0),(12,0),(24,0),(24,1),(51,0),(60,0),(83,0),(107,0)],[(354,2),(367,8),(433,0),(486,0),(494,1),(513,0),(525,0),(526,0),(527,2)]⟩,⟨10,false,[1056,226],1023,[(0,0),(1,0),(1,1),(2,2),(3,2),(4,2),(5,0),(5,1),(8,1),(10,1),(11,0),(18,0),(24,0),(24,1),(26,0),(35,0),(60,0),(66,0),(83,0)],[(528,0),(529,0)]⟩,⟨10,false,[1056,1250],1023,[(0,0),(1,0),(2,1),(2,2),(3,1),(3,2),(4,1),(4,2),(5,0),(6,0),(11,0),(12,0),(16,0),(23,0),(24,0),(28,0),(31,0),(60,0),(97,0),(98,0),(112,0)],[(349,2),(355,2),(365,0),(414,0),(434,0),(435,1),(452,0),(456,0),(467,11),(473,0),(487,0),(492,1),(515,0),(526,0),(530,0),(531,0),(532,0),(533,0),(534,0),(535,2)]⟩,⟨10,false,[1056,258],1023,[(0,0),(1,1),(7,2),(8,0),(8,1),(11,0),(18,0),(24,0),(24,1),(28,0),(35,0),(43,0),(60,0),(83,0),(111,0)],[(303,2),(536,0)]⟩,⟨10,false,[1056,1282],1023,[(1,1),(2,1),(3,1),(4,1),(5,1),(7,0),(7,2),(8,1),(11,0),(23,0),(39,0),(44,0),(51,0)],[(537,0),(538,0),(539,0)]⟩,⟨10,false,[1056,1282],767,[(0,2),(1,1),(2,0),(3,0),(4,0),(5,0),(7,2),(8,1),(9,0),(11,0),(12,0),(39,0),(51,0),(69,0),(77,0),(86,0),(91,0),(92,0)],[(350,3),(359,0),(359,2),(374,3),(386,3),(398,2),(415,2),(462,0),(462,2),(496,5),(497,0),(497,2),(508,3),(527,2),(535,2),(540,2),(541,0),(541,2),(542,0),(542,2),(543,2),(544,2)]⟩,⟨10,false,[1056,1188],1023,[(0,0),(0,2),(1,1),(1,2),(2,1),(2,2),(3,0),(4,0),(5,1),(5,2),(6,0),(7,0),(11,0),(14,0),(15,0),(23,0),(29,0),(30,0),(44,0),(50,0),(60,0),(66,0),(111,0)],[(366,0),(417,0),(438,0),(439,1),(443,8),(460,0),(464,0),(540,2),(541,1),(545,0),(546,0),(547,0),(548,0)]⟩,⟨10,false,[1056,1220],1023,[(0,0),(1,1),(1,2),(2,1),(2,2),(3,0),(4,1),(4,2),(5,1),(5,2),(6,0),(7,0),(9,0),(11,0),(14,0),(34,0),(44,0),(60,0),(91,0)],[(369,1),(369,7),(418,7),(457,7),(549,7),(550,7)]⟩,⟨10,false,[1056,260],1007,[(0,2),(3,1),(7,0),(11,0),(17,0),(18,0),(19,0),(35,0),(39,0),(51,0),(59,0),(83,0),(86,0),(104,0),(110,0)],[(351,0),(351,1),(399,1),(419,1),(440,0),(440,1),(465,0),(465,1),(488,1),(509,0),(509,1),(530,0),(530,1),(537,0),(537,1),(551,0),(551,1),(552,1),(553,0),(553,1),(554,0),(554,1),(555,1),(556,1)]⟩,⟨10,false,[1056,260],751,[(0,2),(3,0),(7,0),(17,0),(18,0),(19,0)],[(332,8),(332,10),(352,0),(352,1),(387,0),(387,1),(400,1),(441,0),(441,1),(489,1),(510,0),(510,1),(525,0),(525,1),(531,0),(531,1),(557,0),(557,1),(558,1),(559,1)]⟩,⟨10,false,[1056,1284],1023,[(1,1),(2,1),(3,1),(4,1),(5,1),(7,0),(11,0),(23,0),(35,0),(39,0),(48,0),(51,0),(55,0)],[]⟩]
private def recordChunk36 : List Row := [⟨10,false,[1056,1284],767,[(0,2),(1,0),(2,0),(3,1),(4,0),(5,0),(7,0),(9,0),(11,0),(17,0),(35,0),(39,0),(48,0),(51,0),(55,0),(71,0),(83,0),(86,0),(93,0)],[(353,0),(353,1),(401,1),(490,1),(497,0),(497,1),(511,0),(511,1),(513,8),(513,10),(532,0),(532,1),(548,0),(548,1),(550,7),(560,1)]⟩,⟨10,false,[1056,1221],1023,[(0,0),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,0),(5,1),(5,2),(6,0),(9,0),(11,0),(15,0),(30,0),(51,0),(60,0),(92,0)],[(367,0),(367,8),(378,0),(378,8),(390,0),(390,8),(402,0),(402,8),(421,8),(443,0),(443,8),(447,1),(447,9),(458,0),(458,8),(466,8),(467,1),(467,9),(513,0),(513,8),(526,1),(526,9),(543,4),(543,11),(551,0),(551,8),(557,0),(557,8),(561,0),(561,8),(562,8),(563,8)]⟩,⟨10,false,[1056,229],1023,[(0,0),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,0),(4,1),(5,0),(5,1),(8,1),(10,1),(11,0),(20,0),(21,0),(48,0),(60,0),(71,0),(74,0),(92,0),(104,0)],[(422,1),(558,1),(564,1),(565,1),(566,1),(567,1)]⟩,⟨10,false,[1056,1253],1023,[(0,0),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,0),(5,0),(6,0),(11,0),(15,0),(16,0),(23,0),(30,0),(31,0),(58,0),(60,0)],[(368,1),(388,0),(388,1),(391,1),(423,1),(444,0),(444,1),(447,9),(447,11),(459,1),(469,1),(477,1),(503,0),(503,1),(515,0),(515,1),(533,0),(533,1),(541,2),(541,4),(543,11),(552,1),(559,1),(560,1),(568,1),(569,1),(570,1),(571,1),(572,1),(573,1)]⟩,⟨10,false,[1056,261],1023,[(0,0),(1,1),(2,1),(3,1),(4,1),(7,2),(8,0),(8,1),(11,0),(21,0),(22,0),(48,0),(49,0),(58,0),(59,0),(60,0),(72,0),(111,0)],[(372,0),(424,0),(450,1),(539,1),(553,0),(561,8),(574,0),(575,0),(576,0)]⟩,⟨10,false,[1056,1285],1023,[(1,1),(2,1),(3,1),(4,1),(5,1),(7,0),(7,2),(8,1),(11,0),(23,0),(39,0),(44,0),(51,0),(56,0)],[(554,0)]⟩,⟨10,false,[1056,1285],767,[(0,2),(1,0),(2,0),(3,0),(4,1),(5,0),(7,2),(8,1),(9,0),(11,0),(15,0),(20,0),(39,0),(51,0),(56,0),(61,0),(63,0),(66,0),(69,0),(83,0),(86,0),(91,0),(94,0),(98,0),(105,0)],[(355,1),(403,0),(445,0),(491,0),(497,2),(514,1),(526,11),(535,4),(545,0),(548,0),(563,8),(573,1),(577,0)]⟩,⟨10,false,[1056,262],1023,[(0,0),(1,1),(2,1),(3,1),(4,1),(5,1),(6,0),(7,2),(9,1),(11,0),(23,0),(24,0),(25,0),(51,0),(60,0),(83,0),(86,0),(105,0),(111,0)],[(555,1)]⟩,⟨10,false,[1056,262],767,[(0,0),(0,2),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,2),(9,0),(23,0),(24,0),(25,0),(60,0),(92,0),(105,0),(111,0)],[(570,1),(578,1),(579,0),(579,1)]⟩,⟨10,false,[1056,1286],1023,[(1,1),(2,1),(3,1),(4,1),(5,1),(7,0),(7,2),(11,0),(23,0),(35,0),(39,0),(44,0),(51,0)],[(556,1),(575,0),(575,1)]⟩,⟨10,false,[1056,1286],767,[(0,2),(1,0),(2,0),(3,0),(4,0),(5,0),(7,2),(11,0),(23,0),(35,0),(39,0),(66,0),(69,0),(83,0),(86,0),(91,0)],[(354,0),(354,1),(360,1),(369,7),(379,0),(379,1),(389,0),(389,1),(390,8),(390,10),(404,1),(448,0),(448,1),(493,1),(512,0),(512,1),(527,2),(527,4),(534,0),(534,1),(546,0),(546,1),(550,7),(563,8),(563,10),(565,1),(571,1),(580,1),(581,0),(581,1)]⟩,⟨10,false,[128,1216],1023,[(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,0),(3,2),(4,1),(5,1),(7,2),(20,0),(26,0)],[(370,2),(370,4),(379,2),(379,4),(396,7),(410,7),(582,1),(583,0),(583,1),(584,0),(584,1),(585,0),(585,1),(586,1),(587,1)]⟩,⟨10,false,[128,1281],765,[(3,0),(6,0),(7,0),(18,0),(19,0),(20,0),(26,0)],[(373,2),(373,4),(476,7),(521,8),(521,10),(582,1),(588,1),(589,0),(589,1),(590,0),(590,1),(591,0),(591,1),(592,1)]⟩,⟨10,false,[128,1122],1023,[(0,1),(0,2),(1,0),(2,0),(3,0),(3,2),(4,1),(5,1),(6,0),(7,2),(12,0),(13,0),(18,0),(19,0),(30,0),(31,0),(61,0),(62,0),(91,0)],[(371,2),(371,4),(374,4),(477,7),(588,1),(593,0),(593,1),(594,0),(594,1),(595,0),(595,1),(596,0),(596,1),(597,1),(598,1),(599,1),(600,1)]⟩,⟨10,false,[128,1186],1023,[(0,1),(0,2),(1,0),(2,1),(2,2),(3,0),(3,2),(5,1),(6,0),(7,2),(8,1),(20,0),(30,0),(94,0)],[(472,6),(589,0),(601,0),(602,0),(603,0),(604,0),(605,0),(606,0),(607,0),(608,0)]⟩,⟨10,false,[128,1218],1023,[(0,1),(0,2),(1,0),(2,1),(2,2),(3,0),(3,2),(4,1),(5,1),(6,0),(7,2),(12,0),(30,0),(31,0),(61,0),(84,0),(107,0)],[(379,2),(590,0),(593,0),(599,1),(609,0),(610,0),(611,0),(612,0),(613,0),(614,0),(615,0),(616,0)]⟩,⟨10,false,[128,1250],1023,[(0,1),(0,2),(1,0),(2,1),(2,2),(3,0),(3,2),(4,1),(6,0),(7,2),(12,0),(16,0),(26,0),(30,0),(31,0),(62,0),(72,0),(91,0)],[(473,7),(591,0),(617,0),(618,0),(619,0),(620,0),(621,0),(622,0),(623,0)]⟩,⟨10,false,[128,1282],767,[(0,0),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,0),(12,0),(18,0),(19,0),(20,0),(26,0),(61,0),(87,0)],[(372,2),(375,4),(478,6),(522,10),(583,0),(594,0),(600,1),(601,0),(602,1),(608,0),(609,0),(616,0),(617,0),(623,0)]⟩,⟨10,false,[128,1282],763,[(3,0),(6,0),(7,0),(18,0),(19,0),(20,0),(26,0)],[(372,2),(376,4),(479,6),(520,8),(523,10),(584,0),(603,1),(610,1),(618,1),(624,0),(625,0),(626,0),(627,0),(628,0)]⟩,⟨10,false,[128,1253],1023,[(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,0),(3,2),(6,0),(7,2),(15,0),(16,0),(18,2),(19,2),(20,0),(30,0),(31,0),(61,0),(62,0),(91,0)],[(471,7),(592,1),(625,0),(625,1),(629,0),(629,1),(630,1),(631,1),(632,1)]⟩,⟨10,false,[128,1285],767,[(0,0),(1,0),(2,0),(3,0),(4,0),(4,1),(5,0),(6,0),(7,0),(8,1),(9,0),(15,0),(18,0),(19,0),(20,0),(26,0),(72,0)],[(474,6),(518,8),(524,8),(595,0),(604,0),(608,0),(611,0),(614,1),(622,1),(623,1),(629,0),(632,1)]⟩,⟨10,false,[128,1285],735,[(3,0),(6,0),(7,0),(18,0),(19,0),(20,0),(26,0)],[(377,2),(382,4),(475,6),(519,10),(585,0),(596,0),(607,1),(612,0),(615,1),(619,0),(633,0),(634,0),(635,0),(636,0)]⟩,⟨10,false,[128,1286],767,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(18,0),(19,0),(20,0),(26,0),(107,0),(108,0)],[(339,11),(380,2),(380,4),(516,8),(516,10),(517,8),(517,10),(524,8),(524,10),(586,1),(587,1),(597,1),(605,0),(605,1),(613,0),(613,1),(616,0),(616,1),(620,0),(620,1),(630,1),(637,0),(637,1)]⟩,⟨10,false,[128,1286],703,[(3,0),(6,0),(7,0),(18,0),(19,0),(20,0),(26,0)],[(381,2),(381,4),(587,1),(598,1),(606,0),(606,1),(621,0),(621,1),(631,1),(638,0),(638,1),(639,0),(639,1)]⟩]
private def recordChunk37 : List Row := [⟨10,false,[1152,1184],1023,[(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,0),(4,0),(5,1),(5,2),(14,0),(15,0),(17,0),(20,0),(63,0),(71,0),(102,0),(105,0)],[(640,2),(641,2)]⟩,⟨10,false,[1152,1216],1023,[(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,0),(4,1),(4,2),(5,1),(5,2),(9,0),(14,0),(17,0),(63,0),(64,0)],[(357,1),(360,1),(383,2),(383,4),(389,2),(389,4),(401,1),(403,2),(403,4),(404,7),(406,7),(642,0),(642,1),(643,2),(643,4)]⟩,⟨10,false,[1152,1089],1023,[(0,0),(1,0),(2,1),(2,2),(3,0),(3,2),(4,1),(4,2),(5,1),(5,2),(6,0),(7,0),(11,0),(12,0),(14,0),(17,0),(23,0),(34,0),(38,0),(63,0),(64,0),(74,0),(102,0)],[(358,0),(359,0),(361,0),(384,2),(445,2),(491,4),(497,0),(546,6),(644,0),(645,0),(646,1),(647,0),(648,0),(649,2),(650,0),(651,0),(652,0)]⟩,⟨10,false,[1152,1185],1023,[(0,0),(1,1),(1,2),(2,1),(2,2),(3,0),(4,0),(5,1),(5,2),(6,0),(7,0),(11,0),(14,0),(15,0),(17,0),(21,0),(23,0),(30,0),(63,0),(73,0),(74,0),(102,0)],[(362,0),(548,0),(653,0)]⟩,⟨10,false,[1152,1217],1023,[(0,0),(1,1),(1,2),(2,1),(2,2),(3,0),(4,1),(4,2),(5,1),(5,2),(6,0),(7,0),(9,0),(11,0),(14,0),(17,0),(23,0),(63,0),(64,0),(81,0),(82,0)],[(360,1),(360,7),(550,7),(644,0),(644,1),(644,6),(644,7),(651,0),(651,1),(651,6),(651,7)]⟩,⟨10,false,[1152,1281],1023,[(0,1),(1,1),(2,1),(4,1),(5,1),(7,0),(14,0),(17,0),(65,0)],[]⟩,⟨10,false,[1152,98],1023,[(0,1),(0,2),(1,0),(1,1),(2,0),(2,1),(4,2),(5,2),(8,1),(10,1),(14,0),(24,0),(35,0),(66,0),(102,0)],[(565,7),(654,1),(655,1),(656,1)]⟩,⟨10,false,[1152,1122],1023,[(0,1),(0,2),(1,0),(2,0),(3,0),(4,1),(4,2),(5,1),(5,2),(6,0),(12,0),(13,0),(14,0),(17,0),(24,0),(43,0),(63,0),(64,0),(102,0),(103,0)],[(363,1),(385,2),(385,4),(386,4),(490,1),(535,5),(571,7),(646,1),(652,3),(652,5),(657,0),(657,1),(658,0),(658,1),(659,0),(659,1),(660,1),(661,1)]⟩,⟨10,false,[1152,1154],1023,[(0,1),(0,2),(1,0),(2,1),(2,2),(4,1),(4,2),(5,1),(5,2),(6,0),(7,0),(12,0),(14,0),(17,0),(18,0)],[(392,2)]⟩,⟨10,false,[1152,162],1023,[(0,1),(0,2),(1,0),(1,1),(2,2),(4,0),(4,1),(5,2),(14,0),(18,0),(20,0),(24,0),(35,0),(36,0),(48,0),(64,0),(66,0),(74,0),(102,0)],[(657,0),(662,0),(663,0),(664,0),(665,0),(666,0),(667,0),(668,0),(669,0),(670,0),(671,0)]⟩,⟨10,false,[1152,1186],1023,[(0,1),(0,2),(1,0),(2,1),(2,2),(3,0),(4,0),(5,1),(5,2),(6,0),(8,0),(8,1),(14,0),(24,0),(63,0)],[(364,0),(511,0),(512,6),(514,5),(548,2),(672,0),(673,5)]⟩,⟨10,false,[1152,1218],1023,[(0,1),(0,2),(1,0),(2,1),(2,2),(3,0),(4,1),(4,2),(5,1),(5,2),(6,0),(9,0),(12,0),(14,0),(17,0),(24,0),(63,0),(64,0),(83,0),(84,0),(102,0),(107,0)],[(389,2),(389,6),(563,6),(645,0),(645,8),(651,0),(651,8),(658,0),(658,8),(661,1),(661,9)]⟩,⟨10,false,[1152,226],1023,[(0,1),(0,2),(1,0),(1,1),(2,2),(4,2),(5,0),(5,1),(8,1),(10,1),(14,0),(24,0),(26,0),(35,0),(55,0),(66,0),(96,0)],[(674,0),(675,0),(676,0)]⟩,⟨10,false,[1152,1250],1023,[(0,1),(0,2),(1,0),(2,1),(2,2),(3,0),(4,1),(4,2),(5,0),(6,0),(12,0),(14,0),(16,0),(17,0),(24,0),(28,0),(31,0),(63,0),(64,0),(97,0),(98,0),(103,0),(112,0)],[(365,0),(532,0),(534,7),(573,3),(677,0)]⟩,⟨10,false,[1152,1282],1023,[(0,1),(1,1),(2,1),(4,1),(5,1),(7,2),(8,1),(14,0),(17,0),(34,0),(102,0)],[(678,0)]⟩,⟨10,false,[1152,1188],1023,[(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,0),(4,0),(5,1),(5,2),(6,0),(7,0),(14,0),(17,0),(18,0),(63,0),(79,0)],[(641,2)]⟩,⟨10,false,[1152,1188],1007,[(0,2),(4,0),(4,1),(7,0),(8,1),(14,0),(17,0),(20,0),(30,0),(55,0),(60,0),(61,0),(79,0),(93,0),(96,0),(112,0)],[(366,0),(388,4),(433,8),(448,6),(486,10),(545,2),(593,10),(640,2),(642,0),(644,6),(645,8),(647,0),(648,1),(653,0),(658,10),(659,0),(666,0),(672,1),(679,1)]⟩,⟨10,false,[1152,229],1023,[(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,0),(4,0),(4,1),(5,0),(5,1),(8,1),(10,1),(14,0),(20,0),(48,0),(74,0),(79,0)],[(680,1),(681,1),(682,1)]⟩,⟨10,false,[1152,1253],1023,[(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,0),(4,0),(5,0),(6,0),(14,0),(15,0),(16,0),(17,0),(30,0),(31,0),(58,0),(63,0),(64,0),(102,0),(103,0)],[(368,1),(493,7),(560,1),(679,1),(683,1),(684,5)]⟩,⟨10,false,[1152,1285],1023,[(0,1),(1,1),(2,1),(4,1),(5,1),(7,2),(8,1),(14,0),(17,0),(34,0),(79,0)],[]⟩,⟨10,false,[1152,1285],767,[(0,0),(1,0),(2,0),(3,2),(4,1),(5,0),(7,2),(8,1),(9,0),(14,0),(15,0),(17,0),(55,0),(60,0),(61,0),(79,0),(93,0),(96,0),(98,0)],[(391,5),(494,11),(527,8),(548,0),(548,2),(573,5),(599,11),(643,2),(649,2),(651,6),(651,8),(652,1),(652,3),(661,11),(673,3),(684,5)]⟩,⟨10,false,[1152,262],767,[(0,0),(1,0),(2,0),(3,0),(3,2),(4,0),(5,0),(6,0),(7,2),(9,0),(17,0),(23,0),(24,0),(25,0),(63,0),(79,0)],[(685,0),(685,1)]⟩,⟨10,false,[1152,1286],1023,[(0,1),(1,1),(2,1),(4,1),(5,1),(7,0),(7,2),(14,0),(17,0),(34,0)],[]⟩,⟨10,false,[192,1216],1023,[(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,1),(4,2),(5,1),(5,2),(17,0),(20,0),(23,0),(24,0),(25,0),(26,0)],[]⟩]
private def recordChunk38 : List Row := [⟨10,false,[192,1089],1023,[(0,0),(1,0),(2,1),(2,2),(3,1),(3,2),(4,1),(4,2),(5,1),(5,2),(6,0),(9,0),(11,0),(12,0),(17,2),(20,2),(23,0),(29,0),(30,0),(31,0),(51,0),(52,0),(86,0),(91,0),(92,0)],[(686,0),(686,2),(687,2),(688,2)]⟩,⟨10,false,[192,1153],1023,[(0,0),(1,1),(1,2),(2,1),(2,2),(3,0),(4,1),(4,2),(5,1),(5,2),(6,0),(7,0),(7,1),(17,0),(23,0),(29,0),(71,0),(83,0),(86,0),(93,0)],[(689,1),(689,7),(690,7)]⟩,⟨10,false,[192,1185],1023,[(0,0),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,0),(5,1),(5,2),(6,0),(9,0),(11,0),(15,0),(20,0),(23,0),(29,0),(30,0),(51,0),(61,0),(63,0),(86,0),(94,0)],[(691,0),(691,8),(692,8)]⟩,⟨10,false,[192,1281],767,[(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(9,0),(11,0),(17,0),(20,0),(23,0),(24,0),(25,0),(26,0),(60,0),(81,0),(82,0)],[(686,0),(686,1),(687,11),(688,2),(688,4),(689,1),(690,7),(691,0),(691,1),(692,8),(692,10)]⟩,⟨10,false,[1216,65],1023,[(0,0),(0,1),(1,0),(1,1),(2,2),(3,2),(4,2),(5,2),(7,1),(8,1),(23,0),(33,0),(82,0)],[(422,11),(565,11),(693,2),(694,2),(695,2),(696,2),(697,2),(698,2)]⟩,⟨10,false,[1216,1089],1023,[(0,0),(1,0),(2,1),(2,2),(3,1),(3,2),(4,1),(4,2),(5,1),(5,2),(6,0),(9,0),(11,0),(12,0),(38,0),(51,0),(52,0)],[(393,0),(393,2),(398,2),(407,0),(407,2),(412,5),(415,2),(417,6),(417,8),(423,11),(448,0),(448,2),(493,5),(527,2),(546,6),(546,8),(571,11),(642,6),(642,8),(643,8),(699,0),(699,2),(700,0),(700,2),(701,0),(701,2),(702,5),(703,0),(703,2),(704,2),(705,2),(706,2),(707,2)]⟩,⟨10,false,[1216,129],1023,[(0,0),(0,1),(1,2),(2,2),(3,0),(3,1),(4,2),(5,2),(17,0),(23,0),(32,0),(33,0),(45,0),(46,0),(63,0),(64,0),(81,0),(82,0)],[(699,0),(699,1),(699,6),(699,7),(708,1),(708,7),(709,0),(709,1),(709,6),(709,7),(710,0),(710,1),(710,6),(710,7),(711,7),(712,7)]⟩,⟨10,false,[1216,1153],1023,[(0,0),(1,1),(1,2),(2,1),(2,2),(3,0),(4,1),(4,2),(5,1),(5,2),(6,0),(7,0),(7,1)],[(394,1),(394,7),(401,1),(401,7),(408,1),(408,7),(413,2),(413,4),(413,8),(413,10),(512,2),(512,4),(512,8),(512,10),(550,7),(703,0),(703,1),(703,6),(703,7),(713,7)]⟩,⟨10,false,[1216,161],1023,[(0,0),(0,1),(1,2),(2,2),(3,2),(4,0),(4,1),(5,2),(7,1),(8,1),(20,0),(23,0),(33,0),(49,0),(72,0),(82,0)],[(714,0),(714,8),(715,0),(715,8),(716,8),(717,8)]⟩,⟨10,false,[1216,1185],1023,[(0,0),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,0),(5,1),(5,2),(6,0),(9,0),(11,0),(15,0),(21,0),(30,0),(51,0),(73,0),(74,0),(105,0),(109,0)],[(395,0),(395,8),(403,0),(403,8),(409,0),(409,8),(414,4),(414,11),(534,4),(534,11),(563,8),(700,0),(700,8),(703,2),(703,6),(704,4),(704,11),(718,8),(719,8)]⟩,⟨10,false,[1216,257],1023,[(0,1),(7,0),(7,1),(21,0),(23,0),(27,0),(32,0),(33,0),(38,0),(42,0),(81,0),(82,0)],[(397,1),(411,1),(425,8),(425,10),(586,7),(587,7),(720,0),(720,1),(721,0),(721,1),(722,0),(722,1),(723,0),(723,1)]⟩,⟨10,false,[1216,1281],1023,[(0,1),(1,1),(2,1),(3,1),(4,1),(5,1),(7,1),(35,0),(39,0),(51,0)],[(416,2),(416,4),(420,7),(426,8),(426,10),(701,0),(701,1),(707,2),(707,4),(713,7),(719,8),(719,10),(722,8),(722,10),(724,2),(724,4),(725,7),(726,1),(727,1),(728,8),(728,10)]⟩,⟨10,false,[65,1280],767,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(7,0),(8,0),(9,0),(23,0),(27,0),(60,0),(111,0)],[(480,5),(481,5),(483,5),(566,11),(656,5),(681,11),(693,2),(694,2),(698,2),(729,2),(730,2),(731,2)]⟩,⟨10,false,[65,1251],1023,[(0,0),(0,2),(1,0),(1,2),(3,1),(4,1),(7,2),(8,2),(10,1),(33,0),(82,0)],[(729,2),(732,2)]⟩,⟨10,false,[65,1283],767,[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,1),(13,0),(23,0),(27,0),(42,0),(100,0)],[(482,5),(483,5),(654,5),(680,11),(682,11),(695,2),(732,2)]⟩,⟨10,false,[65,1286],767,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(23,0),(27,0),(82,0),(88,0)],[(567,11),(655,5),(682,11),(698,2)]⟩,⟨10,false,[65,1287],767,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1),(6,0),(7,0),(8,0),(9,0),(10,1),(16,0),(23,0),(27,0),(62,0),(95,0)],[(564,11),(567,11),(656,5),(696,2),(732,2)]⟩,⟨10,false,[1089,256],1023,[(0,0),(1,0),(2,1),(3,1),(4,1),(5,1),(7,2),(8,2),(17,1),(20,1),(23,0),(26,0),(29,0),(30,0),(31,0),(38,0),(60,0),(61,0),(68,0),(76,0),(85,0)],[(429,0),(429,2),(733,2),(734,2),(735,2),(736,2),(737,2)]⟩,⟨10,false,[1089,256],767,[(0,0),(0,2),(1,0),(1,2),(2,0),(3,0),(4,0),(5,0),(6,0),(7,2),(8,2),(17,0),(20,0),(26,0),(62,0),(85,0)],[(683,11),(738,0),(738,2),(739,2),(740,2),(741,2)]⟩,⟨10,false,[1089,1280],1023,[(2,1),(3,1),(4,1),(5,1),(7,0),(7,2),(8,0),(8,2),(11,0),(12,0),(23,0),(32,0),(35,0),(39,0),(51,0)],[(733,2),(742,2)]⟩,⟨10,false,[1089,1121],1023,[(0,0),(1,0),(2,0),(3,1),(3,2),(4,1),(4,2),(5,1),(5,2),(7,0),(11,0),(21,0),(23,0),(27,0),(51,0)],[(430,2),(430,4),(738,0),(738,1),(743,5)]⟩,⟨10,false,[1089,129],1021,[(0,0),(1,2),(3,1),(8,2),(17,1),(18,0),(19,1),(23,0),(27,0),(32,0),(67,0),(108,0)],[(432,2),(485,4),(503,10),(657,4),(666,8),(699,0),(744,0),(745,0),(746,0),(747,1),(748,6),(749,7),(750,0),(751,0),(752,0),(753,0)]⟩,⟨10,false,[1089,1185],1023,[(0,0),(1,0),(2,1),(2,2),(3,1),(3,2),(4,0),(4,1),(5,1),(5,2),(7,0),(8,0),(11,0),(20,0),(21,0),(23,0),(51,0),(73,0)],[]⟩,⟨10,false,[1089,1185],1021,[(1,0),(1,2),(3,1),(4,0),(4,1),(7,0),(8,0),(11,0),(21,0),(39,0),(51,0),(61,0),(69,0),(76,0),(86,0),(91,0),(102,0),(112,0)],[(431,2),(445,0),(462,0),(464,8),(487,4),(533,11),(545,8),(653,8),(700,0),(754,2),(755,0),(756,8),(757,0)]⟩]
private def recordChunk39 : List Row := [⟨10,false,[1089,1249],1023,[(0,0),(1,0),(2,1),(2,2),(3,1),(3,2),(4,1),(4,2),(5,0),(7,0),(11,0),(21,0),(23,0),(26,0),(27,0),(51,0)],[(434,2),(758,2)]⟩,⟨10,false,[1089,1155],1023,[(0,0),(1,0),(2,0),(3,0),(3,1),(4,1),(4,2),(5,1),(5,2),(7,0),(11,0),(12,0),(13,0),(17,0),(19,0),(23,0),(25,0),(38,0),(69,0),(74,0),(108,0)],[(435,2),(461,4),(491,4),(757,7),(759,2),(760,0),(761,1)]⟩,⟨10,false,[1089,227],1023,[(0,0),(1,0),(2,0),(2,1),(3,2),(4,2),(5,0),(5,1),(11,0),(12,0),(19,1),(22,1),(25,0),(26,0),(27,0),(28,0),(39,0),(40,0),(69,0),(77,0),(86,0)],[(747,5),(762,2),(763,2),(764,0),(764,2),(765,0),(765,2),(766,2),(767,2)]⟩,⟨10,false,[1089,1251],1023,[(0,0),(1,0),(2,0),(3,1),(3,2),(4,1),(4,2),(5,0),(10,0),(10,1),(11,0),(12,0),(25,0),(26,0)],[(436,0),(436,2),(454,5),(459,11),(490,5),(508,3),(560,11),(672,7),(672,9),(673,9),(746,0),(746,2),(755,0),(755,2),(760,0),(760,2),(761,5),(768,0),(768,2)]⟩,⟨10,false,[1089,259],1023,[(0,0),(1,0),(2,1),(7,2),(8,2),(10,0),(10,1),(19,1),(22,1),(25,0),(38,0),(39,0),(40,0),(68,0),(76,0),(85,0)],[(769,2)]⟩,⟨10,false,[1089,1283],1023,[(2,1),(3,1),(4,1),(5,1),(7,2),(8,2),(10,1),(11,0),(12,0),(23,0),(32,0),(35,0),(39,0),(51,0)],[(484,5),(734,2),(770,2),(771,2)]⟩,⟨10,false,[1089,1283],767,[(0,2),(1,2),(2,1),(3,0),(4,0),(5,0),(6,0),(7,2),(8,2),(9,0),(10,1),(11,0),(12,0),(13,0),(51,0),(91,0),(92,0),(100,0)],[(437,1),(437,3),(437,5),(496,5),(646,1),(646,3),(646,5),(679,7),(679,9),(679,11),(684,11),(702,5),(747,1),(747,3),(747,5),(761,1),(761,3),(761,5),(772,5),(773,2),(773,4),(773,5),(774,5),(775,5)]⟩,⟨10,false,[1089,1188],1023,[(0,0),(0,2),(1,0),(1,2),(2,1),(2,2),(3,0),(3,1),(4,0),(4,1),(5,1),(5,2),(7,0),(8,0),(11,0),(14,0),(17,0),(23,0),(38,0),(50,0),(106,0)],[(438,0),(438,2),(438,6),(438,8),(540,2),(540,8),(647,0),(647,2),(647,6),(647,8),(649,2),(649,8),(748,6),(748,8),(756,6),(756,8),(759,2),(759,8),(773,2),(773,8),(776,8),(777,8)]⟩,⟨10,false,[1089,1252],1023,[(0,0),(0,2),(1,0),(2,1),(2,2),(3,0),(3,1),(4,1),(4,2),(5,0),(7,0),(11,0),(12,0),(14,0),(16,0),(17,0),(23,0),(38,0),(57,0),(69,0),(74,0)],[(439,0),(439,7),(444,2),(444,10),(541,0),(541,7),(648,0),(648,7),(652,0),(652,7),(659,4),(659,8),(749,7),(757,0),(757,7),(760,0),(760,7),(773,4),(773,8),(778,0),(778,7),(779,7),(780,7)]⟩,⟨10,false,[1089,1284],1023,[(2,1),(3,1),(4,1),(5,1),(7,0),(8,2),(11,0),(12,0),(23,0),(29,0),(35,0),(39,0),(51,0),(55,0),(68,0)],[]⟩,⟨10,false,[1089,1284],767,[(0,2),(1,2),(2,0),(3,1),(4,0),(5,0),(6,0),(7,0),(8,2),(9,0),(11,0),(12,0),(29,0),(39,0),(51,0),(55,0),(71,0),(77,0),(86,0),(92,0),(93,0)],[(442,0),(446,2),(460,6),(492,4),(497,0),(515,10),(548,6),(703,0),(760,9),(761,1),(768,0),(777,8),(780,7)]⟩,⟨10,false,[1089,262],1023,[(0,0),(1,0),(2,1),(3,1),(4,1),(5,1),(7,2),(8,2),(23,0),(24,0),(25,0),(38,0),(51,0),(52,0),(68,0),(76,0),(86,0)],[(568,11),(781,2),(782,2),(783,2),(784,0),(784,2),(785,2),(786,2)]⟩,⟨10,false,[1089,262],767,[(0,0),(0,2),(1,0),(1,2),(2,0),(3,0),(4,0),(5,0),(6,0),(7,2),(8,2),(9,0),(23,0),(24,0),(25,0),(100,0),(106,0)],[(449,0),(449,2),(569,11),(650,0),(650,2),(660,5),(778,7),(778,9),(787,2),(788,2),(789,2),(790,0),(790,2),(791,0),(791,2),(792,2),(793,2)]⟩,⟨10,false,[1089,1286],1023,[(2,1),(3,1),(4,1),(5,1),(7,2),(8,2),(11,0),(12,0),(23,0),(32,0),(35,0),(39,0),(85,0)],[]⟩,⟨10,false,[1089,263],1023,[(0,0),(1,0),(2,1),(3,1),(4,1),(5,1),(7,2),(8,2),(10,0),(10,1),(26,0),(27,0),(28,0),(38,0),(55,0),(56,0),(68,0),(76,0),(85,0)],[(451,0),(451,2),(742,2),(794,2)]⟩,⟨10,false,[1089,1287],1023,[(2,1),(3,1),(4,1),(5,1),(7,2),(8,2),(10,1),(11,0),(12,0),(23,0),(31,0),(32,0),(35,0),(51,0)],[(795,2)]⟩,⟨10,false,[1089,1287],767,[(0,2),(1,2),(2,0),(3,0),(4,0),(5,1),(6,0),(7,2),(8,2),(9,0),(10,1),(11,0),(12,0),(16,0),(31,0),(51,0),(62,0),(64,0),(69,0),(72,0),(77,0),(86,0),(91,0),(92,0)],[(452,0),(452,2),(469,11),(535,2),(573,11),(704,2),(759,8),(761,5),(780,7),(780,9)]⟩,⟨10,false,[129,1280],767,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(9,0),(17,0),(18,0),(19,0),(21,0),(23,0),(63,0),(64,0)],[(498,2),(498,4),(507,2),(507,4),(662,2),(662,4),(668,8),(668,10),(671,2),(671,4),(708,1),(712,7),(744,0),(744,1),(752,6),(752,7),(762,5)]⟩,⟨10,false,[129,1280],766,[(0,0),(3,0),(17,0),(18,0),(19,0),(21,0),(23,0)],[(504,8),(504,10),(669,8),(669,10),(745,0),(745,1),(753,6),(753,7),(763,5),(766,11),(796,0),(796,1),(797,0),(797,1),(798,0),(798,1),(799,0),(799,1),(800,1)]⟩,⟨10,false,[129,1186],1023,[(0,0),(0,2),(2,1),(3,0),(3,2),(5,1),(8,1),(32,0),(45,0),(63,0),(81,0)],[(746,1),(746,7),(796,0),(796,6),(801,0),(801,6),(802,0),(802,6),(803,0),(803,6),(804,6)]⟩,⟨10,false,[129,1250],1023,[(0,0),(0,2),(2,1),(3,0),(3,2),(4,1),(12,0),(16,0),(17,0),(18,0),(23,0),(27,0),(32,0),(46,0),(64,0),(70,0),(73,0),(81,0)],[(797,0),(797,7),(805,0),(805,7),(806,0),(806,7),(807,7)]⟩,⟨10,false,[129,1282],767,[(0,0),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0),(8,1),(9,0),(12,0),(17,0),(18,0),(19,0),(23,0),(67,0),(87,0)],[(499,2),(500,4),(505,10),(507,2),(664,4),(667,8),(671,8),(709,0),(750,6),(764,3),(767,5),(801,0),(802,1),(804,6),(805,0),(807,7)]⟩,⟨10,false,[129,1282],763,[(0,0),(3,0),(17,0),(18,0),(19,0),(21,0),(23,0)],[(501,4),(502,8),(506,10),(663,2),(665,4),(670,10),(710,0),(751,6),(765,9),(803,1),(806,1),(808,0),(809,0),(810,0),(811,0),(812,0)]⟩,⟨10,false,[1153,1186],1023,[(0,0),(1,0),(2,1),(2,2),(3,0),(4,0),(5,1),(5,2),(7,0),(7,2),(8,1)],[(455,0),(455,2),(455,6),(455,8),(511,0),(511,2),(511,6),(511,8),(768,1),(768,3),(768,7),(768,9),(777,8)]⟩]
private def recordChunk40 : List Row := [⟨10,false,[1153,226],1023,[(0,0),(1,0),(1,1),(2,2),(4,2),(5,0),(5,1),(7,2),(8,1),(10,1),(35,0),(55,0),(83,0),(93,0)],[(813,7)]⟩,⟨10,false,[1153,1250],1023,[(0,0),(1,0),(2,1),(2,2),(3,0),(4,1),(4,2),(5,0),(7,0),(7,2),(12,0),(16,0),(17,0),(23,0),(97,0),(98,0)],[(456,0),(456,7),(463,3),(463,11),(514,2),(514,10),(532,0),(532,7),(755,3),(755,11),(768,5),(768,9),(780,7)]⟩,⟨10,false,[161,1280],767,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(7,0),(8,0),(9,0),(20,0),(22,0),(23,0),(72,0)],[(529,4),(675,11),(676,4),(714,0),(717,8)]⟩,⟨10,false,[161,1283],767,[(0,0),(1,0),(2,0),(2,1),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,1),(13,0),(20,0),(22,0),(78,0)],[(528,4),(529,4),(674,11),(676,11),(715,0),(813,11)]⟩,⟨10,false,[1185,256],767,[(0,0),(0,2),(1,0),(2,0),(3,0),(4,0),(4,2),(5,0),(6,0),(7,2),(8,2),(17,0),(20,0),(21,0),(26,0),(62,0),(73,0)],[(468,8),(677,11),(814,0),(815,0),(816,0),(817,0),(818,0)]⟩,⟨10,false,[1185,1280],1023,[(1,1),(2,1),(3,1),(5,1),(7,0),(7,2),(8,2),(11,0),(15,0),(20,0),(21,0),(23,0)],[]⟩,⟨10,false,[1185,1249],1023,[(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,0),(5,0),(7,0),(11,0),(20,0),(21,0),(23,0),(51,0)],[(758,11)]⟩,⟨10,false,[1185,1154],1023,[(0,0),(1,0),(2,1),(2,2),(3,0),(4,0),(5,1),(5,2),(7,0),(8,0),(11,0),(12,0),(17,0),(18,0),(20,0),(21,0),(23,0),(24,0),(66,0),(67,0),(73,0),(74,0)],[(754,2),(754,8),(777,8)]⟩,⟨10,false,[1185,1250],1023,[(0,0),(1,0),(2,1),(2,2),(3,1),(3,2),(4,0),(5,0),(8,0),(11,0),(12,0),(16,0),(20,0),(21,0),(23,0),(24,0),(26,0),(28,0),(73,0),(97,0),(98,0),(109,0),(112,0)],[(780,9)]⟩,⟨10,false,[1185,1282],1023,[(1,1),(2,1),(3,1),(5,1),(7,2),(8,0),(11,0),(15,0),(20,0),(21,0),(23,0),(30,0)],[]⟩,⟨10,false,[1185,1283],1023,[(1,1),(2,1),(3,1),(5,1),(7,2),(8,2),(10,1),(11,0),(15,0),(20,0),(21,0),(23,0),(30,0)],[]⟩,⟨11,false,[32],511,[(0,0),(6,0),(7,0),(20,0),(23,0),(26,0)],[(819,0),(819,1),(820,1),(821,1),(822,1),(823,0),(823,1),(824,0),(824,1),(825,0),(825,1),(826,0),(826,1),(827,0),(827,1),(828,0),(828,1),(829,1),(830,0),(830,1),(831,1)]⟩,⟨11,false,[1056],511,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(7,0)],[(819,2),(819,4),(828,8),(828,10),(832,2),(832,4),(833,1),(834,1),(835,0),(835,1),(836,0),(836,1),(837,1),(838,1),(839,1),(840,0),(840,1),(841,0),(841,1),(842,1),(843,0),(843,1),(844,0),(844,1),(845,1),(846,1),(847,1),(848,1),(849,0),(849,1),(850,0),(850,1),(851,0),(851,1),(852,0),(852,1),(853,0),(853,1),(854,0),(854,1),(855,0),(855,1),(856,0),(856,1),(857,0),(857,1),(858,2),(858,4),(859,0),(859,1),(860,7),(861,1),(862,1),(863,1),(864,1),(865,8),(865,10),(866,1),(867,1),(868,0),(868,1),(869,0),(869,1),(870,0),(870,1),(871,1),(872,1),(873,1),(874,1)]⟩,⟨11,false,[128],511,[(0,0),(1,0),(2,0),(3,0),(6,0),(7,0),(18,0),(19,0),(20,0),(26,0)],[(835,2),(835,4),(845,7),(852,8),(852,10),(875,1),(876,1),(877,1),(878,0),(878,1),(879,0),(879,1),(880,0),(880,1),(881,0),(881,1),(882,0),(882,1),(883,1),(884,0),(884,1),(885,0),(885,1),(886,1),(887,1)]⟩,⟨11,false,[1152],511,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(7,0),(17,0)],[(824,8),(824,10),(833,1),(834,1),(836,2),(836,4),(846,7),(853,8),(853,10),(864,1),(870,2),(870,4),(874,7),(879,8),(879,10),(888,2),(888,4),(889,1),(890,0),(890,1),(891,0),(891,1),(892,7),(893,1),(894,1),(895,1),(896,0),(896,1),(897,0),(897,1),(898,0),(898,1),(899,8),(899,10),(900,0),(900,1),(901,0),(901,1),(902,0),(902,1),(903,0),(903,1),(904,0),(904,1),(905,1),(906,1),(907,0),(907,1),(908,2),(908,4),(909,1),(910,1)]⟩,⟨11,false,[192],511,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(9,0),(17,0),(20,0),(23,0),(24,0),(25,0),(26,0)],[(837,1),(837,3),(837,5),(837,7),(837,9),(837,11),(911,11),(912,2),(912,4),(912,5),(912,8),(912,10),(912,11),(913,7),(913,9),(913,11),(914,6),(914,7),(914,8),(914,9),(914,10),(914,11),(915,1),(915,3),(915,5),(915,7),(915,9),(915,11)]⟩,⟨11,false,[1216],511,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)],[(820,1),(820,3),(820,5),(820,7),(820,9),(820,11),(838,1),(838,3),(838,5),(838,7),(838,9),(838,11),(839,1),(839,3),(839,5),(839,7),(839,9),(839,11),(874,1),(874,3),(874,5),(874,7),(874,9),(874,11),(875,1),(875,3),(875,5),(875,7),(875,9),(875,11),(889,1),(889,3),(889,5),(889,7),(889,9),(889,11),(911,11),(916,2),(916,4),(916,5),(916,8),(916,10),(916,11),(917,2),(917,4),(917,5),(917,8),(917,10),(917,11),(918,7),(918,9),(918,11),(919,7),(919,9),(919,11),(920,6),(920,7),(920,8),(920,9),(920,10),(920,11),(921,6),(921,7),(921,8),(921,9),(921,10),(921,11),(922,1),(922,3),(922,5),(922,7),(922,9),(922,11),(923,1),(923,3),(923,5),(923,7),(923,9),(923,11)]⟩,⟨11,false,[65],511,[(0,0),(1,0),(7,0),(8,0),(23,0),(27,0)],[(821,5),(847,5),(866,11),(894,5),(905,11),(916,2),(924,2),(925,2),(926,2),(927,2),(928,2)]⟩,⟨11,false,[1089],511,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(7,0),(8,0)],[(822,5),(829,11),(840,0),(840,2),(841,0),(841,2),(848,5),(858,2),(859,6),(859,8),(867,11),(877,5),(883,11),(890,0),(890,2),(895,5),(903,6),(903,8),(904,6),(904,8),(906,11),(908,8),(912,2),(917,2),(929,2),(930,2),(931,2),(932,1),(932,3),(933,0),(933,2),(934,0),(934,2),(935,0),(935,2),(936,0),(936,2),(937,0),(937,2),(938,2),(939,2),(940,2),(941,2),(942,5),(943,8),(944,7),(944,9),(945,0),(945,2),(946,0),(946,2),(947,2),(948,2),(949,2),(950,2),(951,2),(952,2)]⟩,⟨11,false,[129],511,[(0,0),(3,0),(17,0),(18,0),(19,0),(21,0),(23,0)],[(850,2),(850,4),(850,8),(850,10),(897,2),(897,4),(897,8),(897,10),(918,7),(933,0),(933,1),(933,6),(933,7),(938,5),(938,11),(953,1),(953,7),(954,1),(954,7),(955,6),(955,7),(956,6),(956,7),(957,0),(957,1),(957,6),(957,7),(958,0),(958,1),(958,6),(958,7)]⟩,⟨11,false,[1153],511,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(7,0)],[(823,2),(823,4),(823,8),(823,10),(842,1),(842,7),(851,2),(851,4),(851,8),(851,10),(864,1),(864,7),(878,2),(878,4),(878,8),(878,10),(898,2),(898,4),(898,8),(898,10),(913,7),(919,7),(925,5),(925,11),(939,5),(939,11),(946,0),(946,1),(946,6),(946,7),(955,8),(955,10),(959,8),(959,10),(960,6),(960,7),(961,6),(961,7)]⟩,⟨11,false,[161],511,[(0,0),(4,0),(7,0),(8,0),(20,0),(22,0),(23,0)],[(854,4),(854,11),(900,4),(900,11),(920,8),(960,11),(962,0),(962,8),(963,0),(963,8)]⟩,⟨11,false,[1185],511,[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(7,0),(8,0),(21,0)],[(825,4),(825,11),(843,0),(843,8),(844,0),(844,8),(849,2),(849,6),(855,4),(855,11),(870,0),(870,8),(880,4),(880,11),(891,0),(891,8),(896,2),(896,6),(901,4),(901,11),(914,8),(921,8),(934,0),(934,8),(935,0),(935,8),(936,1),(936,9),(937,3),(937,7),(946,2),(946,6),(952,4),(952,11),(956,11),(961,11),(964,0),(964,8),(965,0),(965,8),(966,1),(966,9),(967,8),(968,8),(968,11),(969,0),(969,8),(970,0),(970,8)]⟩,⟨12,false,[],255,[],[(971,1),(971,3),(971,5),(971,7),(971,9),(971,11),(972,1),(972,3),(972,5),(972,7),(972,9),(972,11),(973,1),(973,3),(973,5),(973,7),(973,9),(973,11),(974,1),(974,3),(974,5),(974,7),(974,9),(974,11),(975,11),(976,11),(977,2),(977,4),(977,5),(977,8),(977,10),(977,11),(978,2),(978,4),(978,5),(978,8),(978,10),(978,11),(979,7),(979,9),(979,11),(980,7),(980,9),(980,11),(981,6),(981,7),(981,8),(981,9),(981,10),(981,11),(982,6),(982,7),(982,8),(982,9),(982,10),(982,11)]⟩]
def record (i : Nat) : Row := (if i < 480 then (if i < 240 then (if i < 120 then (if i < 48 then (if i < 24 then recordChunk0 else recordChunk1) else (if i < 72 then recordChunk2 else (if i < 96 then recordChunk3 else recordChunk4))) else (if i < 168 then (if i < 144 then recordChunk5 else recordChunk6) else (if i < 192 then recordChunk7 else (if i < 216 then recordChunk8 else recordChunk9)))) else (if i < 360 then (if i < 288 then (if i < 264 then recordChunk10 else recordChunk11) else (if i < 312 then recordChunk12 else (if i < 336 then recordChunk13 else recordChunk14))) else (if i < 408 then (if i < 384 then recordChunk15 else recordChunk16) else (if i < 432 then recordChunk17 else (if i < 456 then recordChunk18 else recordChunk19))))) else (if i < 720 then (if i < 600 then (if i < 528 then (if i < 504 then recordChunk20 else recordChunk21) else (if i < 552 then recordChunk22 else (if i < 576 then recordChunk23 else recordChunk24))) else (if i < 648 then (if i < 624 then recordChunk25 else recordChunk26) else (if i < 672 then recordChunk27 else (if i < 696 then recordChunk28 else recordChunk29)))) else (if i < 840 then (if i < 768 then (if i < 744 then recordChunk30 else recordChunk31) else (if i < 792 then recordChunk32 else (if i < 816 then recordChunk33 else recordChunk34))) else (if i < 912 then (if i < 864 then recordChunk35 else (if i < 888 then recordChunk36 else recordChunk37)) else (if i < 936 then recordChunk38 else (if i < 960 then recordChunk39 else recordChunk40)))))).getD (i%24) default
private def columnChunk0 : List (Nat × Nat) := [((wd [13107,230584300921369395,230584300921369395,230584300921369395,230584300921369395]),9),((wd [3855,67818912035696880,1085102592571150095,67818912035696880,1085102592571150095]),9),((wd [255,4486075893411855,1081144290312257280,1148435428713435120,71777214294589695]),9),((wd [1152903912689233920,72056494543077120,4503530908942320,281470681808895]),9),((wd [17592186040320,1099511627520,68719476720,4294967295]),9),((wd [255,1152921504606846975,1152921504606846975]),9),((wd [21845,384307168202282325,384307168202282325,384307168202282325,384307168202282325]),8),((wd [230580782537846784,14411298908615424,900706181788464,56294136361779]),8),((wd [1034834472960,64677154560,4042322160,252645135]),8),((wd [4095,1152921504606846720,15,1152921504606846975]),8),((wd [1148435428713435120,71777214294589695]),8),((wd [52428,922337203685477580,922337203685477580,922337203685477580,922337203685477580]),7),((wd [61680,1085102592571150095,67818912035696880,1085102592571150095,67818912035696880]),7),((wd [65280,1148435428713435120,71777214294589695,4486075893411855,1081144290312257280]),7),((wd [65535,17591917613055,1080865010063769855,1148417973697904655,1152640033925038080]),7),((wd [65535,1152903912420806655,1152920405095219455,1152921435887370255,1152921500311879680]),7),((wd [65535,1152921504606846975,1152921504606846720,0,0]),7),((wd [384301304229744640,24018831514359040,1501176969647440,93823560602965]),7),((wd [67817877217013760,4238617326063360,264913582878960,16557098929935]),7),((wd [4486007442370560,280375465148160,17523466571760,1095216660735]),7),((wd [5864062013440,366503875840,22906492240,1431655765]),7),((wd [3518437208064,219902325504,13743895344,858993459]),7),((wd [68452085760,4278255360,267390960,16711935]),7),((wd [819,230584300921369344,3,230584300921369395]),7)]
private def columnChunk1 : List (Nat × Nat) := [((wd [240,1085102592571150080,0,1085102592571150095]),7),((wd [15,1081144290312257280,0,71777214294589695]),7),((wd [85,384307168202282325,384307168202282325]),7),((wd [51,230584300921369395,230584300921369395]),7),((wd [15,67818912035696880,1085102592571150095]),7),((wd [21845,5863972537685,360288336687923285,382805991232634885,384213344641679360]),6),((wd [21845,384301304140268885,384306801698406485,384307145295790085,384307166770626560]),6),((wd [21845,384307168202282325,384307168202282240,0,0]),6),((wd [12336,217020518514230019,13563782407139376,217020518514230019,13563782407139376]),6),((wd [13056,229687085742687024,14355442858917939,897215178682371,216228858062451456]),6),((wd [13107,3518383522611,216173002012753971,229683594739580931,230528006785007616]),6),((wd [3084,54255129628557504,868082074056920076,54255129628557504,868082074056920076]),6),((wd [3840,67555025218437360,4222189076152335,263886817259520,1080880403494997760]),6),((wd [3855,67817877201223920,1085102527893995535,67818907993374720,1085102592318504960]),6),((wd [771,13563782407139376,217020518514230019,13563782407139376,217020518514230019]),6),((wd [204,3588860714729484,864915432249805824,918748342970748096,57421771435671756]),6),((wd [240,4222189076152335,263886817259520,1080880403494997760,67555025218437360]),6),((wd [255,4486075893411855,1081144290312257280,0,0]),6),((wd [51,897215178682371,216228858062451456,229687085742687024,14355442858917939]),6),((wd [15,263886817259520,1080880403494997760,67555025218437360,4222189076152335]),6),((wd [922323130151387136,57645195634461696,3602824727153856,225176545447116]),6),((wd [1152903912420802560,72056494526300160,4503530907893760,281470681743360]),6),((wd [1152903912689233920,72056494543077120,0,0]),6),((wd [16557351567360,1034834472960,64677154560,4042322160]),6)]
private def columnChunk2 : List (Nat × Nat) := [((wd [17591917608960,1099494850560,68718428160,4294901760]),6),((wd [17592186040320,1099511627520,0,0]),6),((wd [268431360,16776960,1048560,65535]),6),((wd [3276,922337203685477376,12,922337203685477580]),6),((wd [3855,67818912035696640,15,67818912035696880]),6),((wd [4080,71777214294589440,15,1081144290312257280]),6),((wd [255,4486075893411855,1081144290312257280]),6),((wd [255,1148417973697904655,1152640033925038080]),6),((wd [255,1152921435887370255,1152921500311879680]),6),((wd [4503530908942320,281470681808895]),6),((wd [68719476720,4294967295]),6),((wd [4369,76861433640456465,76861433640456465,76861433640456465,76861433640456465]),5),((wd [4369,1172794507537,72057667337584657,76561198246526977,76842668928335872]),5),((wd [1285,22605959067074640,361700842631331845,22606302664458240,361700864106168320]),5),((wd [85,1495358631137285,360381430104085760,0,0]),5),((wd [384301304140267520,24018831508766720,1501176969297920,93823560581120]),5),((wd [384301304229744640,24018831514359040,0,0]),5),((wd [76860260845948928,4803766302871808,300235393929488,18764712120593]),5),((wd [54254301773611008,3390893860850688,211930866303168,13245679143948]),5),((wd [67817877201223680,4238617325076480,264913582817280,16557098926080]),5),((wd [13563575443402752,847723465212672,52982716575792,3311419785987]),5),((wd [3588805953896448,224300372118528,14018773257408,876173328588]),5),((wd [4486007442370560,280375465148160,0,0]),5),((wd [5863972536320,366498283520,22906142720,1431633920]),5)]
private def columnChunk3 : List (Nat × Nat) := [((wd [5864062013440,366503875840,0,0]),5),((wd [3311470313472,206966894592,12935430912,808464432]),5),((wd [3518383521792,219898970112,13743685632,858980352]),5),((wd [344944824320,21559051520,1347440720,84215045]),5),((wd [206966894592,12935430912,808464432,50529027]),5),((wd [64425492480,4026593280,251662080,15728880]),5),((wd [68452085760,4278255360,0,0]),5),((wd [89477120,5592320,349520,21845]),5),((wd [15790080,986880,61680,3855]),5),((wd [771,13563782407139328,3,13563782407139376]),5),((wd [816,14355442858917888,3,216228858062451456]),5),((wd [192,868082074056920064,0,868082074056920076]),5),((wd [240,4222189076152320,0,1080880403494997760]),5),((wd [48,217020518514230016,0,217020518514230019]),5),((wd [12,864915432249805824,0,57421771435671756]),5),((wd [15,263886817259520,0,67555025218437360]),5),((wd [3,216228858062451456,0,14355442858917939]),5),((wd [1080880403494997760,0,4222189076152335]),5),((wd [72056494543077120,0,281470681808895]),5),((wd [57645195634461696,0,225176545447116]),5),((wd [1034834472960,0,4042322160]),5),((wd [85,382805991232634885,384213344641679360]),5),((wd [85,384307145295790085,384307166770626560]),5),((wd [51,897215178682371,216228858062451456]),5)]
private def columnChunk4 : List (Nat × Nat) := [((wd [51,229683594739580931,230528006785007616]),5),((wd [15,263886817259520,1080880403494997760]),5),((wd [15,67818907993374720,1085102592318504960]),5),((wd [1501176969647440,93823560602965]),5),((wd [15,1081144290312257280]),5),((wd [22605959072337920,1412872442021120,88304527626320,5519032976645]),4),((wd [22605959067074560,1412872441692160,88304527605760,5519032975360]),4),((wd [1495335814123520,93458488382720,0,0]),4),((wd [1172812402688,73300775168,4581298448,286331153]),4),((wd [1172794507264,73299656704,4581228544,286326784]),4),((wd [3158016,197376,12336,771]),4),((wd [3390893860850688,0,13245679143948]),4),((wd [224300372118528,0,876173328588]),4),((wd [206966894592,0,808464432]),4),((wd [17,76861433640456465,76861433640456465]),4),((wd [17,76561198246526977,76842668928335872]),4),((wd [5,22606302664458240,361700864106168320]),4),((wd [1080880403494997760]),4)]
def column (i : Nat) : (Nat × Nat) := (if i < 48 then (if i < 24 then columnChunk0 else columnChunk1) else (if i < 72 then columnChunk2 else (if i < 96 then columnChunk3 else columnChunk4))).getD (i%24) (0,0)
def raws : List Nat := [(wd [43690,768614336404564650,768614336404564650,768614336404564650,768614336404564650]),(wd [52428,922337203685477580,922337203685477580,922337203685477580,922337203685477580]),(wd [61680,1085102592571150095,67818912035696880,1085102592571150095,67818912035696880]),(wd [65280,1148435428713435120,71777214294589695,4486075893411855,1081144290312257280]),(wd [65535,17591917613055,1080865010063769855,1148417973697904655,1152640033925038080]),(wd [65535,1152903912420806655,1152920405095219455,1152921435887370255,1152921500311879680]),(wd [65535,1152921504606842880,255,1152921504606846960,0]),(wd [65535,1152921504606846975,1152921504606846720,0,0])]
def goal : Nat := (wd [65534,1152903912152363007,1080858412725545727,1148417836258951119,1080576916272840704])
def full : Nat := (wd [65535,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975])
private def autChunk0 : List (List Nat) := [[0,1,2,3,4,5,6,7],[0,1,3,2,4,7,6,5],[0,2,1,3,5,4,6,7],[0,2,3,1,5,7,6,4],[0,3,1,2,7,4,6,5],[0,3,2,1,7,5,6,4],[6,4,5,7,1,2,0,3],[6,4,7,5,1,3,0,2],[6,5,4,7,2,1,0,3],[6,5,7,4,2,3,0,1],[6,7,4,5,3,1,0,2],[6,7,5,4,3,2,0,1]]
def aut (i : Nat) : (List Nat) := autChunk0.getD (i%24) []
def positive : List Nat := [17,18,33,36,66,68,72,129,136]
def negative : List Nat := [15,28,42,56,65,134,148,162,240]
def edgeProbes : List (Nat × Nat × Nat) := [(17,1,16),(18,2,16),(33,1,32),(36,4,32),(66,2,64),(68,4,64),(72,8,64),(129,1,128),(136,8,128)]

def collision (a b : Nat) := edgeProbes.any fun (e,u,v) =>
  a.testBit e && b.testBit e && ((!a.testBit u && !b.testBit u) || (!a.testBit v && !b.testBit v))
def produce (d a b : Nat) := if d=0 then a &&& b else a ||| b
def execute (start : List Nat) (cs : List Nat) := cs.foldl (fun B c =>
  B ++ [produce (c/1024) (B.getD (c%32) 0) (B.getD (c/32%32) 0)]) start
def supply : List Nat → Nat → List Nat
  | [],_ => []
  | w::ws,m => if m%2=1 then w::supply ws (m/2) else supply ws (m/2)
def linkState (a : Nat × Nat) :=
  let r := record a.1
  let bank := execute ((aut a.2).map (fun j => raws.getD j 0)) r.code
  (r.k,r.flag,supply bank r.mask)
def makePool (bank cs : List Nat) (r : Nat × Nat) :=
  let (d,price) := column r.1
  let rawPool := 0 :: d :: raws.map (fun w => w &&& d)
  let work := (cs.zipIdx).foldl (fun (p : Bool × List Nat) item =>
    let (c,i) := item
    if r.2.testBit i then
      let a := bank.getD (c%32) 0 &&& d
      let b := bank.getD (c/32%32) 0 &&& d
      (p.1 && p.2.contains a && p.2.contains b,produce (c/1024) a b :: p.2)
    else p) (true,rawPool)
  (work.1, d,price,(cs.zipIdx.countP fun (x : Nat × Nat) => r.2.testBit x.2),work.2)
def small (remaining : Nat) (child rest : List Nat) (a b z : Nat)
    (rule : Bool × Nat × Nat × Nat × List Nat) :=
  let (valid,d,price,paid,B) := rule
  let extra := !(B.contains (z &&& d))
  let c := child.countP fun v => (v &&& d == 0) || (v &&& d == d)
  valid && decide (remaining+paid+extra.toNat < price+c) &&
    (rest.all fun v => B.contains (v &&& d)) &&
    (!extra || (B.contains (a &&& d) && B.contains (b &&& d)))
def sep (l : List Nat) := positive.all fun p =>
  negative.all fun n => l.any fun w => w.testBit p && !w.testBit n
def node (idx : Nat) :=
  let r := record idx
  let bank := execute raws r.code
  let ws := supply bank r.mask
  let L := r.links.map linkState
  let R := r.rules.map (makePool bank r.code)
  !(r.flag && ws.contains goal) && (r.k == 0 || ws.all fun a => ws.all fun b =>
    decide (a>b) || [0,1].all fun d =>
      let z := produce d a b
      let f := r.flag || (d == 0 && collision a b)
      z==0 || z==full || bank.contains z || ([0,1,2,3] : List Nat).all fun drop =>
        let rest := ws.filter fun w => !((drop.testBit 0 && w==a) || (drop.testBit 1 && w==b))
        let child := z::rest
        decide (r.k < child.length) || !sep child ||
          (L.any fun (k,t,l) => k+1==r.k && t==f && child.isPerm l) ||
          (R.any (small (r.k-1) child rest a b z)))

def legal (i : Nat) :=
  let r:=record i
  (r.k+r.code.length==12) && decide ((supply (execute raws r.code) r.mask).Nodup) &&
    r.links.all (fun (j,g) => decide (j<984 ∧ g<12)) && r.rules.all (fun (j,_) => decide (j<114))
theorem root_data : (record 983).k=12 ∧ (record 983).flag=false ∧
    (supply (execute raws (record 983).code) (record 983).mask)=raws := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid0 : (List.range 48).all (fun x => legal (0+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid48 : (List.range 48).all (fun x => legal (48+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid96 : (List.range 48).all (fun x => legal (96+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid144 : (List.range 48).all (fun x => legal (144+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid192 : (List.range 48).all (fun x => legal (192+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid240 : (List.range 48).all (fun x => legal (240+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid288 : (List.range 48).all (fun x => legal (288+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid336 : (List.range 48).all (fun x => legal (336+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid384 : (List.range 48).all (fun x => legal (384+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid432 : (List.range 48).all (fun x => legal (432+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid480 : (List.range 48).all (fun x => legal (480+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid528 : (List.range 48).all (fun x => legal (528+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid576 : (List.range 48).all (fun x => legal (576+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid624 : (List.range 48).all (fun x => legal (624+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid672 : (List.range 48).all (fun x => legal (672+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid720 : (List.range 48).all (fun x => legal (720+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid768 : (List.range 48).all (fun x => legal (768+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid816 : (List.range 48).all (fun x => legal (816+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid864 : (List.range 48).all (fun x => legal (864+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid912 : (List.range 48).all (fun x => legal (912+x)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid960 : (List.range 24).all (fun x => legal (960+x)) = true := by decide +kernel
theorem valid (i : Fin 984) : legal i.val=true := by
  by_cases b0 : i.val < 48
  · have h := List.all_eq_true.mp valid0 (i.val-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(i.val-0)=i.val by omega] using h
  by_cases b48 : i.val < 96
  · have h := List.all_eq_true.mp valid48 (i.val-48) (List.mem_range.mpr (by omega))
    simpa only [show 48+(i.val-48)=i.val by omega] using h
  by_cases b96 : i.val < 144
  · have h := List.all_eq_true.mp valid96 (i.val-96) (List.mem_range.mpr (by omega))
    simpa only [show 96+(i.val-96)=i.val by omega] using h
  by_cases b144 : i.val < 192
  · have h := List.all_eq_true.mp valid144 (i.val-144) (List.mem_range.mpr (by omega))
    simpa only [show 144+(i.val-144)=i.val by omega] using h
  by_cases b192 : i.val < 240
  · have h := List.all_eq_true.mp valid192 (i.val-192) (List.mem_range.mpr (by omega))
    simpa only [show 192+(i.val-192)=i.val by omega] using h
  by_cases b240 : i.val < 288
  · have h := List.all_eq_true.mp valid240 (i.val-240) (List.mem_range.mpr (by omega))
    simpa only [show 240+(i.val-240)=i.val by omega] using h
  by_cases b288 : i.val < 336
  · have h := List.all_eq_true.mp valid288 (i.val-288) (List.mem_range.mpr (by omega))
    simpa only [show 288+(i.val-288)=i.val by omega] using h
  by_cases b336 : i.val < 384
  · have h := List.all_eq_true.mp valid336 (i.val-336) (List.mem_range.mpr (by omega))
    simpa only [show 336+(i.val-336)=i.val by omega] using h
  by_cases b384 : i.val < 432
  · have h := List.all_eq_true.mp valid384 (i.val-384) (List.mem_range.mpr (by omega))
    simpa only [show 384+(i.val-384)=i.val by omega] using h
  by_cases b432 : i.val < 480
  · have h := List.all_eq_true.mp valid432 (i.val-432) (List.mem_range.mpr (by omega))
    simpa only [show 432+(i.val-432)=i.val by omega] using h
  by_cases b480 : i.val < 528
  · have h := List.all_eq_true.mp valid480 (i.val-480) (List.mem_range.mpr (by omega))
    simpa only [show 480+(i.val-480)=i.val by omega] using h
  by_cases b528 : i.val < 576
  · have h := List.all_eq_true.mp valid528 (i.val-528) (List.mem_range.mpr (by omega))
    simpa only [show 528+(i.val-528)=i.val by omega] using h
  by_cases b576 : i.val < 624
  · have h := List.all_eq_true.mp valid576 (i.val-576) (List.mem_range.mpr (by omega))
    simpa only [show 576+(i.val-576)=i.val by omega] using h
  by_cases b624 : i.val < 672
  · have h := List.all_eq_true.mp valid624 (i.val-624) (List.mem_range.mpr (by omega))
    simpa only [show 624+(i.val-624)=i.val by omega] using h
  by_cases b672 : i.val < 720
  · have h := List.all_eq_true.mp valid672 (i.val-672) (List.mem_range.mpr (by omega))
    simpa only [show 672+(i.val-672)=i.val by omega] using h
  by_cases b720 : i.val < 768
  · have h := List.all_eq_true.mp valid720 (i.val-720) (List.mem_range.mpr (by omega))
    simpa only [show 720+(i.val-720)=i.val by omega] using h
  by_cases b768 : i.val < 816
  · have h := List.all_eq_true.mp valid768 (i.val-768) (List.mem_range.mpr (by omega))
    simpa only [show 768+(i.val-768)=i.val by omega] using h
  by_cases b816 : i.val < 864
  · have h := List.all_eq_true.mp valid816 (i.val-816) (List.mem_range.mpr (by omega))
    simpa only [show 816+(i.val-816)=i.val by omega] using h
  by_cases b864 : i.val < 912
  · have h := List.all_eq_true.mp valid864 (i.val-864) (List.mem_range.mpr (by omega))
    simpa only [show 864+(i.val-864)=i.val by omega] using h
  by_cases b912 : i.val < 960
  · have h := List.all_eq_true.mp valid912 (i.val-912) (List.mem_range.mpr (by omega))
    simpa only [show 912+(i.val-912)=i.val by omega] using h
  by_cases b960 : i.val < 984
  · have h := List.all_eq_true.mp valid960 (i.val-960) (List.mem_range.mpr (by omega))
    simpa only [show 960+(i.val-960)=i.val by omega] using h
  omega
end PEqualNP.Outside.L_meta_18187.Census
namespace PEqualNP.Outside.L_meta_18187.Census
open Flow Paid17719
def bankOf (i : Nat) := execute raws (record i).code
def liveOf (i : Nat) := supply (bankOf i) (record i).mask
def possible (i : Nat) :=
  Uses Window.conj Window.fire goal (record i).flag (record i).k (liveOf i).toFinset

theorem supply_agrees (ws : List Nat) (m : Nat) : supply ws m=Prefix.supply ws m := by
  induction ws generalizing m with
  | nil => rfl
  | cons w t ih =>
    by_cases b : m%2=1 <;> simp only [supply,Prefix.supply,b,if_true,if_false,ih]
theorem execute_agrees (ws cs : List Nat) : execute ws cs=Prefix.execute ws cs := rfl

theorem link_back (j g : Nat) (hg : g<12) (ws : List Nat) {seen k}
    (h : Uses Window.conj Window.fire goal seen k ws.toFinset)
    (m : let (t,v,l) := linkState (j,g)
         t=k ∧ v=seen ∧ ws.Perm l) : possible j := by
  let raw := (aut g).map (fun i => raws.getD i 0)
  let stored := supply (execute raw (record j).code) (record j).mask
  change (record j).k=k ∧ (record j).flag=seen ∧ ws.Perm stored at m
  obtain ⟨len,flag,matchRows⟩ := m
  have z0 : Sym.ren g 0=0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<256 <;> simp [Sym.read_ren,hi]
  have prodMap (d a b : Nat) : Sym.ren g (produce d a b)=produce d (Sym.ren g a) (Sym.ren g b) := by
    rw [show produce d a b=Window.conj (decide (d=0)) a b from Prefix.produce_conj _ _ _]
    exact (Sym.hom _ _ _ _).trans (Prefix.produce_conj d _ _).symm
  have ml : stored.map (Sym.ren g)=liveOf j := by
    have r0 : raw.map (Sym.ren g)=raws := (Sym.input_output ⟨g,hg⟩).2
    change (supply (execute raw (record j).code) (record j).mask).map (Sym.ren g) =
      supply (execute raws (record j).code) (record j).mask
    simp only [supply_agrees,execute_agrees,Prefix.supply_map,Prefix.exec_map (Sym.ren g) z0 prodMap,r0]
  have live := Prefix.uses_map (img:=Sym.ren g) (Sym.inj hg) (mix:=Window.conj)
    (fb:=Window.fire) (fun d a b => Sym.hom g d a b) (fun d a b => by
      unfold Window.fire
      rw [show Window.collision (Sym.ren g a) (Sym.ren g b) = Window.collision a b from Sym.event_eq hg a b]) h
  have es : ws.toFinset.image (Sym.ren g)=(liveOf j).toFinset := by
    rw [← ml]
    ext v
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    exact exists_congr fun x => and_congr_left fun _ => matchRows.mem_iff
  change Uses Window.conj Window.fire goal (record j).flag (record j).k (liveOf j).toFinset
  rw [flag,len]
  have eg : Sym.ren g goal=goal := (Sym.input_output ⟨g,hg⟩).1
  rwa [eg,es] at live

theorem cell_price (u : Fin 114) {k} (hr : Reach Window.conj (goal &&& (column u.val).1) k
    {w | w∈0::(column u.val).1::raws.map (fun w => w &&& (column u.val).1)}) :
    (column u.val).2 ≤ k := Prices.priced u hr
set_option maxRecDepth 8192 in
theorem cell_nc : ∀ u : Fin 114, Charge.cost (column u.val).1 goal=0 := by decide +kernel

theorem useRule {i j paid k : Nat} {ws : List Nat} {a b op : Nat}
    (hj : j<114) {seen} (nd : (produce op a b :: ws).Nodup)
    (hit : small k (produce op a b :: ws) ws a b (produce op a b)
      (makePool (bankOf i) (record i).code (j,paid))=true)
    (tail : Uses Window.conj Window.fire goal seen k (produce op a b :: ws).toFinset) : False := by
  let ds := column j
  let rawPool := 0::ds.1::raws.map (fun v => v &&& ds.1)
  let codes := (record i).code.zipIdx
  let work := codes.foldl (Prep.update (bankOf i) paid ds.1) (true,rawPool)
  let charge := codes.countP (fun (v : Nat × Nat) => paid.testBit v.2)
  let z := produce op a b
  change Cut.small k (z::ws) ws a b z (work.1,ds.1,ds.2,charge,work.2)=true at hit
  have valid : work.1=true := by
    unfold Cut.small at hit
    simp only [Bool.and_eq_true] at hit
    exact hit.1.1.1
  have sb : Prep.Builds rawPool charge work.2 := by
    simpa only [Nat.zero_add] using
      (Prep.make (bankOf i) rawPool paid ds.1 codes (p:=(true,rawPool)) Prep.Builds.start valid)
  apply Cut.reject (op:=decide (op=0)) z (Prefix.produce_conj _ _ _) sb (cell_nc ⟨j,hj⟩)
      (fun _ hr => cell_price ⟨j,hj⟩ hr) nd _ tail
  rwa [valid] at hit

def Floor : Prop := ∀ k, Reach Window.conj goal k (Prefix.stock full raws) → 12≤k
theorem number_closed (too_few : Floor) (i : Fin 984) (recur : ∀ j : Fin 984, (record j.val).k < (record i.val).k →
    ¬ possible j.val) (checked : node i.val=true) : ¬ possible i.val := by
  intro live
  let r := record i.val
  let B := bankOf i.val
  let ws := liveOf i.val
  have laws := valid i
  change (((r.k+r.code.length==12) && decide ws.Nodup) &&
    r.links.all (fun (j,g) => decide (j<984 ∧ g<12))) &&
    r.rules.all (fun (j,_) => decide (j<114))=true at laws
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at laws
  obtain ⟨⟨⟨sum,nd⟩,links⟩,rules⟩ := laws
  change Uses Window.conj Window.fire goal r.flag r.k ws.toFinset at live
  have parts := Bool.and_eq_true_iff.mp checked
  cases hnum : r.k with
  | zero =>
    rw [hnum] at live
    have base : ∀ {f s}, Uses Window.conj Window.fire goal f 0 s → f=true ∧ s={goal} := by
      intro f s h; cases h; exact ⟨rfl,rfl⟩
    have hh := base live
    have mem : goal∈ws := List.mem_toFinset.mp (hh.2.symm ▸ Finset.mem_singleton_self goal)
    have failed := parts.1
    change !(r.flag && ws.contains goal)=true at failed
    simp [hh.1,mem] at failed
  | succ k =>
    rw [hnum] at live
    obtain ⟨a,ha,b,hb,ab,op,hop,dr,hd,cn,childRun⟩ := Window.advance nd live
    let z := produce op a b
    let kept := Window.kept ws a b dr
    let child := z::kept
    let flag := r.flag || (op==0 && collision a b)
    let L := r.links.map linkState
    let R := r.rules.map (makePool B r.code)
    have allAB := parts.2
    change (r.k==0 || ws.all fun x => ws.all fun y =>
      decide (x>y) || [0,1].all fun d =>
        let v:=produce d x y
        let f:=r.flag || (d==0 && collision x y)
        v==0 || v==full || B.contains v || ([0,1,2,3]:List Nat).all fun drop =>
          let rest:=Window.kept ws x y drop
          let cand:=v::rest
          decide (r.k<cand.length) || !sep cand ||
            (L.any fun (q,t,l) => q+1==r.k && t==f && cand.isPerm l) ||
            (R.any (small (r.k-1) cand rest x y v)))=true at allAB
    rw [Bool.or_eq_true] at allAB
    have goodAB := allAB.resolve_left (by simp [hnum])
    have forAB := List.all_eq_true.mp (List.all_eq_true.mp goodAB a ha) b hb
    rw [Bool.or_eq_true] at forAB
    have forOp := forAB.resolve_left (by simpa using (not_lt_of_ge ab))
    have step := List.all_eq_true.mp forOp op hop
    by_cases old : z=0 ∨ z=full ∨ z∈B
    · apply Prefix.old (full:=full) (raws:=raws) (code:=r.code) (budget:=12)
        (n:=r.k) (k:=k) too_few sum hnum.symm childRun
      intro w hw
      rcases List.mem_cons.mp hw with rfl|rest
      · exact old
      · have member : w∈supply B r.mask := (List.mem_filter.mp rest).1
        rw [supply_agrees] at member
        exact Or.inr (Or.inr (Prefix.supplied_mem member))
    · have zz : z≠0 := fun h => old (Or.inl h)
      have zf : z≠full := fun h => old (Or.inr (Or.inl h))
      have zb : z∉B := fun h => old (Or.inr (Or.inr h))
      rw [Bool.or_eq_true] at step
      have ready := step.resolve_left (by
        change ¬(z==0 || z==full || B.contains z)=true
        simp [zz,zf,zb])
      have chosen := List.all_eq_true.mp ready dr hd
      change (decide (r.k<child.length) || !sep child ||
        (L.any fun (q,t,l) => q+1==r.k && t==flag && child.isPerm l) ||
        (R.any (small (r.k-1) child kept a b z)))=true at chosen
      rw [hnum] at chosen
      simp only [Bool.or_eq_true,decide_eq_true_eq] at chosen
      have width : child.length≤k+1 := by
        have sz := Flow.cardinal childRun
        have ndChild : child.Nodup := cn
        change child.toFinset.card≤k+1 at sz
        rwa [List.toFinset_card_of_nodup ndChild] at sz
      have good : sep child=true := Window.cover childRun
      rcases chosen with ((wide|bad)|found)|cheap
      · omega
      · simp [good] at bad
      · obtain ⟨entry,en,ev⟩ := List.any_eq_true.mp found
        obtain ⟨⟨j,g⟩,mem,eq⟩ := List.mem_map.mp en
        subst entry
        change (((record j).k+1==k+1) && ((record j).flag==flag) &&
          child.isPerm (linkState (j,g)).2.2)=true at ev
        simp only [Bool.and_eq_true,beq_iff_eq,List.isPerm_iff] at ev
        obtain ⟨⟨le,ff⟩,perm⟩ := ev
        obtain ⟨jl,gl⟩ := links (j,g) mem
        apply recur ⟨j,jl⟩ (by change (record j).k < r.k; omega)
        apply link_back j g gl child childRun
        change (record j).k=k ∧ (record j).flag=flag ∧ child.Perm (linkState (j,g)).2.2
        exact ⟨Nat.succ.inj le,ff,perm⟩
      · obtain ⟨entry,en,ev⟩ := List.any_eq_true.mp cheap
        obtain ⟨⟨j,paid⟩,mem,eq⟩ := List.mem_map.mp en
        subst entry
        apply useRule (i:=i.val) (paid:=paid) (j:=j) (rules (j,paid) mem) cn _ childRun
        simpa only [Nat.add_one_sub_one] using ev

theorem no_nodes (too_few : Floor) (checked : ∀ i : Fin 984, node i.val=true) : ∀ i : Fin 984, ¬possible i.val := by
  have strong (n : Nat) : ∀ i : Fin 984, (record i.val).k=n → ¬possible i.val := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i en
      exact number_closed too_few i (fun j lt => ih _ (en ▸ lt) j rfl) (checked i)
  exact fun i => strong _ i rfl

theorem lift_seen {s n A} (h : FullChart.Flagged FullChart.goal s n A) :
    Flow.Seen Window.conj Window.fire goal s n A := by
  induction h with
  | out hg => exact .done hg
  | gate d ha hb _ ih => exact .gate d ha hb ih
theorem forget_seen {s n A} (h : Flow.Seen Window.conj Window.fire goal s n A) :
    Reach Window.conj goal n A := by
  induction h with
  | done hg => exact .out hg
  | gate d ha hb _ ih => exact .gate d ha hb ih

end PEqualNP.Outside.L_meta_18187.Census
open PEqualNP.Outside.L_meta_18187 in
theorem PEqualNP.Outside.L_meta_18187.assembly (too_few : Census.Floor) (all_numeric : ∀ i : Fin 984, Census.node i.val=true) : ¬ (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   x1.size ≤ (15 : ℕ) ∧     (25 : ℕ) ≤ x1.output ∧       x1.output < (25 : ℕ) + x1.size ∧         (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (25 : ℕ) + x2 ∧ x6 < (25 : ℕ) + x2) ∧           (List.foldl                     (fun (x2 : List ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate) =>                       have x4 : ℕ := x2.getD (x3.inputs.getD (0 : ℕ) (0 : ℕ)) (0 : ℕ);                       have x5 : ℕ := x2.getD (x3.inputs.getD (1 : ℕ) (0 : ℕ)) (0 : ℕ);                       x2 ++ [bif x3.op.eval [Bool.false, Bool.true] then x4 ||| x5 else x4 &&& x5])                     [(70689 : ℕ), (5263618 : ℕ), (1046528 : ℕ), (47534084 : ℕ), (28520456 : ℕ), (3158096 : ℕ), (62080 : ℕ), (86679559 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (105693240 : ℕ), (126812608 : ℕ), (133172736 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ)] x1.gates).getD                 x1.output (0 : ℕ) =               (4095 : ℕ) ∧             ∀ x2 ∈ [(0 : ℕ), (7 : ℕ)], (2 : ℕ) ≤ ((PEqualNP.ReadK.scalarMults x1 (25 : ℕ) [(0 : ℕ), (7 : ℕ)] x2).getD x1.output Option.none).getD (2 : ℕ)) := by
  intro posted
  obtain ⟨n,cn,theta⟩ := physical_reduction posted
  have ev := Census.lift_seen (FullChart.flagged_core theta)
  have projected : ∀ k, Paid17719.Reach Window.conj Census.goal k {v | v=0 ∨ v∈Census.raws} → 12≤k := by
    intro k hr
    apply too_few
    exact hr.mono (fun _ h => h.imp_right Or.inr)
  have costly := projected n (Census.forget_seen ev)
  have eq : n=12 := by omega
  subst n
  have root := Window.root_live ev (fun k lt rr => by have := projected k rr; omega)
  have impossible := Census.no_nodes too_few all_numeric ⟨983,by decide⟩
  apply impossible
  change Flow.Uses Window.conj Window.fire Census.goal (Census.record 983).flag
    (Census.record 983).k (Census.liveOf 983).toFinset
  have ⟨len,flag,data⟩ := Census.root_data
  change Census.liveOf 983=Census.raws at data
  rw [len,flag,data]
  exact root
