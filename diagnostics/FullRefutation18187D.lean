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
namespace FullPrice
def wd (ds : List Nat) : Nat := ds.foldl (fun x y => (x <<< 60) ||| y) 0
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

def projectionRows : List Nat := [15,65,28,42,56,134,148,162,240,15,65,28,42,56,134,148,162,240,15,65,28,42,56,134,148,162,240,15,65,28,42,56,134,148,162,240,15,65,28,42,56,134,148,162,240,15,65,28,42,56,134,148,162,240,15,65,28,42,56,134,148,162,240,15,65,28,42,56,134,148,162,240,15,65,28,42,56,134,148,162,240,66,66,66,66,66,66,66,66,66,18,18,18,18,18,18,18,18,18,68,68,68,68,68,68,68,68,68,36,36,36,36,36,36,36,36,36,72,72,72,72,72,72,72,72,72,136,136,136,136,136,136,136,136,136,17,17,17,17,17,17,17,17,17,33,33,33,33,33,33,33,33,33,129,129,129,129,129,129,129,129,129]

set_option maxRecDepth 8192 in
theorem geometry : obs projectionRows goal=MonoBar.goal OrbitTheta.k ∧
    obs projectionRows goal ≠ 0 ∧ obs projectionRows goal ≠ top projectionRows ∧
    ∀ a∈(0 :: full :: raws), obs projectionRows a=0 ∨ obs projectionRows a=top projectionRows ∨
      obs projectionRows a∈OrbitTheta.xs := by decide +kernel
theorem floor {k : Nat} (run : Paid17719.Reach conj goal k {v | v∈(0::full::raws)}) : 12≤k := by
  have cons := from_projected projectionRows geometry.2.1 geometry.2.2.1 run (t:=OrbitTheta.xs.toFinset) (by
    intro w hw
    exact (geometry.2.2.2 w hw).imp_right (Or.imp_right List.mem_toFinset.mpr))
  obtain ⟨t,sub,hl⟩ := compress cons
  let ws := OrbitTheta.xs.filter (fun w => decide (w∈t))
  have ew : ws.toFinset=t := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  rw [geometry.1,←ew] at hl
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
end FullPrice
end PEqualNP.Outside.L_meta_18187.Ordinary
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
  interval_cases j <;> first
  | exact shape0
  | exact shape1
  | exact shape2
  | exact shape3
  | exact shape4
  | exact shape5
  | exact shape6
  | exact shape7
  | exact shape8
  | exact shape9
  | exact shape10
  | exact shape11
  | exact shape12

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
  change (((((decide (i<13) && ((column j.val).2==c.price)) &&
    (y==MonoBar.goal c.pairs)) && (y != 0)) && (y != top rs)) && decide c.inputs.Nodup &&
    (supplied j.val).all (fun w => (obs rs w==0 || obs rs w==top rs) || c.inputs.contains (obs rs w)) = true at check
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
  exact not_run (cost_chart i index) hx (by omega) lo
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
    have ee : ex=false := by simp [ex,hx]
    apply conclude proj (by simpa [ee] using built)
    intro v hv
    rcases List.mem_cons.mp hv with rfl|old
    · exact List.contains_iff_mem.mp hx
    · exact sup _ old
  | false =>
    have ee : ex=true := by simp [ex,hx]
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass0 : (List.range 12).all (fun j => node (0+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass12 : (List.range 12).all (fun j => node (12+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass24 : (List.range 12).all (fun j => node (24+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass36 : (List.range 12).all (fun j => node (36+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass48 : (List.range 12).all (fun j => node (48+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass60 : (List.range 12).all (fun j => node (60+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass72 : (List.range 12).all (fun j => node (72+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass84 : (List.range 12).all (fun j => node (84+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass96 : (List.range 12).all (fun j => node (96+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass108 : (List.range 12).all (fun j => node (108+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass120 : (List.range 12).all (fun j => node (120+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass132 : (List.range 12).all (fun j => node (132+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass144 : (List.range 12).all (fun j => node (144+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass156 : (List.range 12).all (fun j => node (156+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass168 : (List.range 12).all (fun j => node (168+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass180 : (List.range 12).all (fun j => node (180+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass192 : (List.range 12).all (fun j => node (192+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass204 : (List.range 12).all (fun j => node (204+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass216 : (List.range 12).all (fun j => node (216+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass228 : (List.range 12).all (fun j => node (228+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass240 : (List.range 12).all (fun j => node (240+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass252 : (List.range 12).all (fun j => node (252+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass264 : (List.range 12).all (fun j => node (264+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass276 : (List.range 12).all (fun j => node (276+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass288 : (List.range 12).all (fun j => node (288+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass300 : (List.range 12).all (fun j => node (300+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass312 : (List.range 12).all (fun j => node (312+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass324 : (List.range 12).all (fun j => node (324+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass336 : (List.range 12).all (fun j => node (336+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass348 : (List.range 12).all (fun j => node (348+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass360 : (List.range 12).all (fun j => node (360+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass372 : (List.range 12).all (fun j => node (372+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass384 : (List.range 12).all (fun j => node (384+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass396 : (List.range 12).all (fun j => node (396+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass408 : (List.range 12).all (fun j => node (408+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass420 : (List.range 12).all (fun j => node (420+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass432 : (List.range 12).all (fun j => node (432+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass444 : (List.range 12).all (fun j => node (444+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass456 : (List.range 12).all (fun j => node (456+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass468 : (List.range 12).all (fun j => node (468+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass480 : (List.range 12).all (fun j => node (480+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass492 : (List.range 12).all (fun j => node (492+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass504 : (List.range 12).all (fun j => node (504+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass516 : (List.range 12).all (fun j => node (516+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass528 : (List.range 12).all (fun j => node (528+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass540 : (List.range 12).all (fun j => node (540+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass552 : (List.range 12).all (fun j => node (552+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass564 : (List.range 12).all (fun j => node (564+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass576 : (List.range 12).all (fun j => node (576+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass588 : (List.range 12).all (fun j => node (588+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass600 : (List.range 12).all (fun j => node (600+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass612 : (List.range 12).all (fun j => node (612+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass624 : (List.range 12).all (fun j => node (624+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass636 : (List.range 12).all (fun j => node (636+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass648 : (List.range 12).all (fun j => node (648+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass660 : (List.range 12).all (fun j => node (660+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass672 : (List.range 12).all (fun j => node (672+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass684 : (List.range 12).all (fun j => node (684+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass696 : (List.range 12).all (fun j => node (696+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass708 : (List.range 12).all (fun j => node (708+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass720 : (List.range 12).all (fun j => node (720+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass732 : (List.range 12).all (fun j => node (732+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass744 : (List.range 12).all (fun j => node (744+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass756 : (List.range 12).all (fun j => node (756+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass768 : (List.range 12).all (fun j => node (768+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass780 : (List.range 12).all (fun j => node (780+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass792 : (List.range 12).all (fun j => node (792+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass804 : (List.range 12).all (fun j => node (804+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass816 : (List.range 12).all (fun j => node (816+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass828 : (List.range 12).all (fun j => node (828+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass840 : (List.range 12).all (fun j => node (840+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass852 : (List.range 12).all (fun j => node (852+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass864 : (List.range 12).all (fun j => node (864+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass876 : (List.range 12).all (fun j => node (876+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass888 : (List.range 12).all (fun j => node (888+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass900 : (List.range 12).all (fun j => node (900+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass912 : (List.range 12).all (fun j => node (912+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass924 : (List.range 12).all (fun j => node (924+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass936 : (List.range 12).all (fun j => node (936+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass948 : (List.range 12).all (fun j => node (948+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass960 : (List.range 12).all (fun j => node (960+j)) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pass972 : (List.range 12).all (fun j => node (972+j)) = true := by decide +kernel

def allBlocks : Prop := (List.range 12).all (fun j => node (0+j)) = true ∧ (List.range 12).all (fun j => node (12+j)) = true ∧ (List.range 12).all (fun j => node (24+j)) = true ∧ (List.range 12).all (fun j => node (36+j)) = true ∧ (List.range 12).all (fun j => node (48+j)) = true ∧ (List.range 12).all (fun j => node (60+j)) = true ∧ (List.range 12).all (fun j => node (72+j)) = true ∧ (List.range 12).all (fun j => node (84+j)) = true ∧ (List.range 12).all (fun j => node (96+j)) = true ∧ (List.range 12).all (fun j => node (108+j)) = true ∧ (List.range 12).all (fun j => node (120+j)) = true ∧ (List.range 12).all (fun j => node (132+j)) = true ∧ (List.range 12).all (fun j => node (144+j)) = true ∧ (List.range 12).all (fun j => node (156+j)) = true ∧ (List.range 12).all (fun j => node (168+j)) = true ∧ (List.range 12).all (fun j => node (180+j)) = true ∧ (List.range 12).all (fun j => node (192+j)) = true ∧ (List.range 12).all (fun j => node (204+j)) = true ∧ (List.range 12).all (fun j => node (216+j)) = true ∧ (List.range 12).all (fun j => node (228+j)) = true ∧ (List.range 12).all (fun j => node (240+j)) = true ∧ (List.range 12).all (fun j => node (252+j)) = true ∧ (List.range 12).all (fun j => node (264+j)) = true ∧ (List.range 12).all (fun j => node (276+j)) = true ∧ (List.range 12).all (fun j => node (288+j)) = true ∧ (List.range 12).all (fun j => node (300+j)) = true ∧ (List.range 12).all (fun j => node (312+j)) = true ∧ (List.range 12).all (fun j => node (324+j)) = true ∧ (List.range 12).all (fun j => node (336+j)) = true ∧ (List.range 12).all (fun j => node (348+j)) = true ∧ (List.range 12).all (fun j => node (360+j)) = true ∧ (List.range 12).all (fun j => node (372+j)) = true ∧ (List.range 12).all (fun j => node (384+j)) = true ∧ (List.range 12).all (fun j => node (396+j)) = true ∧ (List.range 12).all (fun j => node (408+j)) = true ∧ (List.range 12).all (fun j => node (420+j)) = true ∧ (List.range 12).all (fun j => node (432+j)) = true ∧ (List.range 12).all (fun j => node (444+j)) = true ∧ (List.range 12).all (fun j => node (456+j)) = true ∧ (List.range 12).all (fun j => node (468+j)) = true ∧ (List.range 12).all (fun j => node (480+j)) = true ∧ (List.range 12).all (fun j => node (492+j)) = true ∧ (List.range 12).all (fun j => node (504+j)) = true ∧ (List.range 12).all (fun j => node (516+j)) = true ∧ (List.range 12).all (fun j => node (528+j)) = true ∧ (List.range 12).all (fun j => node (540+j)) = true ∧ (List.range 12).all (fun j => node (552+j)) = true ∧ (List.range 12).all (fun j => node (564+j)) = true ∧ (List.range 12).all (fun j => node (576+j)) = true ∧ (List.range 12).all (fun j => node (588+j)) = true ∧ (List.range 12).all (fun j => node (600+j)) = true ∧ (List.range 12).all (fun j => node (612+j)) = true ∧ (List.range 12).all (fun j => node (624+j)) = true ∧ (List.range 12).all (fun j => node (636+j)) = true ∧ (List.range 12).all (fun j => node (648+j)) = true ∧ (List.range 12).all (fun j => node (660+j)) = true ∧ (List.range 12).all (fun j => node (672+j)) = true ∧ (List.range 12).all (fun j => node (684+j)) = true ∧ (List.range 12).all (fun j => node (696+j)) = true ∧ (List.range 12).all (fun j => node (708+j)) = true ∧ (List.range 12).all (fun j => node (720+j)) = true ∧ (List.range 12).all (fun j => node (732+j)) = true ∧ (List.range 12).all (fun j => node (744+j)) = true ∧ (List.range 12).all (fun j => node (756+j)) = true ∧ (List.range 12).all (fun j => node (768+j)) = true ∧ (List.range 12).all (fun j => node (780+j)) = true ∧ (List.range 12).all (fun j => node (792+j)) = true ∧ (List.range 12).all (fun j => node (804+j)) = true ∧ (List.range 12).all (fun j => node (816+j)) = true ∧ (List.range 12).all (fun j => node (828+j)) = true ∧ (List.range 12).all (fun j => node (840+j)) = true ∧ (List.range 12).all (fun j => node (852+j)) = true ∧ (List.range 12).all (fun j => node (864+j)) = true ∧ (List.range 12).all (fun j => node (876+j)) = true ∧ (List.range 12).all (fun j => node (888+j)) = true ∧ (List.range 12).all (fun j => node (900+j)) = true ∧ (List.range 12).all (fun j => node (912+j)) = true ∧ (List.range 12).all (fun j => node (924+j)) = true ∧ (List.range 12).all (fun j => node (936+j)) = true ∧ (List.range 12).all (fun j => node (948+j)) = true ∧ (List.range 12).all (fun j => node (960+j)) = true ∧ (List.range 12).all (fun j => node (972+j)) = true
theorem verified : allBlocks := ⟨pass0,pass12,pass24,pass36,pass48,pass60,pass72,pass84,pass96,pass108,pass120,pass132,pass144,pass156,pass168,pass180,pass192,pass204,pass216,pass228,pass240,pass252,pass264,pass276,pass288,pass300,pass312,pass324,pass336,pass348,pass360,pass372,pass384,pass396,pass408,pass420,pass432,pass444,pass456,pass468,pass480,pass492,pass504,pass516,pass528,pass540,pass552,pass564,pass576,pass588,pass600,pass612,pass624,pass636,pass648,pass660,pass672,pass684,pass696,pass708,pass720,pass732,pass744,pass756,pass768,pass780,pass792,pass804,pass816,pass828,pass840,pass852,pass864,pass876,pass888,pass900,pass912,pass924,pass936,pass948,pass960,pass972⟩
end PEqualNP.Outside.L_meta_18187.Census
namespace PEqualNP.Outside.L_meta_18187.Census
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem all_numeric (i : Fin 984) : node i.val=true := by
  by_cases h41 : i.val < 492
  ·
    by_cases h20 : i.val < 240
    ·
      by_cases h10 : i.val < 120
      ·
        by_cases h5 : i.val < 60
        ·
          by_cases h2 : i.val < 24
          ·
            by_cases h1 : i.val < 12
            ·
              have h := List.all_eq_true.mp pass0 (i.val-0) (List.mem_range.mpr (by omega))
              simpa only [show 0+(i.val-0)=i.val by omega] using h
            ·
              have h := List.all_eq_true.mp pass12 (i.val-12) (List.mem_range.mpr (by omega))
              simpa only [show 12+(i.val-12)=i.val by omega] using h
          ·
            by_cases h3 : i.val < 36
            ·
              have h := List.all_eq_true.mp pass24 (i.val-24) (List.mem_range.mpr (by omega))
              simpa only [show 24+(i.val-24)=i.val by omega] using h
            ·
              by_cases h4 : i.val < 48
              ·
                have h := List.all_eq_true.mp pass36 (i.val-36) (List.mem_range.mpr (by omega))
                simpa only [show 36+(i.val-36)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass48 (i.val-48) (List.mem_range.mpr (by omega))
                simpa only [show 48+(i.val-48)=i.val by omega] using h
        ·
          by_cases h7 : i.val < 84
          ·
            by_cases h6 : i.val < 72
            ·
              have h := List.all_eq_true.mp pass60 (i.val-60) (List.mem_range.mpr (by omega))
              simpa only [show 60+(i.val-60)=i.val by omega] using h
            ·
              have h := List.all_eq_true.mp pass72 (i.val-72) (List.mem_range.mpr (by omega))
              simpa only [show 72+(i.val-72)=i.val by omega] using h
          ·
            by_cases h8 : i.val < 96
            ·
              have h := List.all_eq_true.mp pass84 (i.val-84) (List.mem_range.mpr (by omega))
              simpa only [show 84+(i.val-84)=i.val by omega] using h
            ·
              by_cases h9 : i.val < 108
              ·
                have h := List.all_eq_true.mp pass96 (i.val-96) (List.mem_range.mpr (by omega))
                simpa only [show 96+(i.val-96)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass108 (i.val-108) (List.mem_range.mpr (by omega))
                simpa only [show 108+(i.val-108)=i.val by omega] using h
      ·
        by_cases h15 : i.val < 180
        ·
          by_cases h12 : i.val < 144
          ·
            by_cases h11 : i.val < 132
            ·
              have h := List.all_eq_true.mp pass120 (i.val-120) (List.mem_range.mpr (by omega))
              simpa only [show 120+(i.val-120)=i.val by omega] using h
            ·
              have h := List.all_eq_true.mp pass132 (i.val-132) (List.mem_range.mpr (by omega))
              simpa only [show 132+(i.val-132)=i.val by omega] using h
          ·
            by_cases h13 : i.val < 156
            ·
              have h := List.all_eq_true.mp pass144 (i.val-144) (List.mem_range.mpr (by omega))
              simpa only [show 144+(i.val-144)=i.val by omega] using h
            ·
              by_cases h14 : i.val < 168
              ·
                have h := List.all_eq_true.mp pass156 (i.val-156) (List.mem_range.mpr (by omega))
                simpa only [show 156+(i.val-156)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass168 (i.val-168) (List.mem_range.mpr (by omega))
                simpa only [show 168+(i.val-168)=i.val by omega] using h
        ·
          by_cases h17 : i.val < 204
          ·
            by_cases h16 : i.val < 192
            ·
              have h := List.all_eq_true.mp pass180 (i.val-180) (List.mem_range.mpr (by omega))
              simpa only [show 180+(i.val-180)=i.val by omega] using h
            ·
              have h := List.all_eq_true.mp pass192 (i.val-192) (List.mem_range.mpr (by omega))
              simpa only [show 192+(i.val-192)=i.val by omega] using h
          ·
            by_cases h18 : i.val < 216
            ·
              have h := List.all_eq_true.mp pass204 (i.val-204) (List.mem_range.mpr (by omega))
              simpa only [show 204+(i.val-204)=i.val by omega] using h
            ·
              by_cases h19 : i.val < 228
              ·
                have h := List.all_eq_true.mp pass216 (i.val-216) (List.mem_range.mpr (by omega))
                simpa only [show 216+(i.val-216)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass228 (i.val-228) (List.mem_range.mpr (by omega))
                simpa only [show 228+(i.val-228)=i.val by omega] using h
    ·
      by_cases h30 : i.val < 360
      ·
        by_cases h25 : i.val < 300
        ·
          by_cases h22 : i.val < 264
          ·
            by_cases h21 : i.val < 252
            ·
              have h := List.all_eq_true.mp pass240 (i.val-240) (List.mem_range.mpr (by omega))
              simpa only [show 240+(i.val-240)=i.val by omega] using h
            ·
              have h := List.all_eq_true.mp pass252 (i.val-252) (List.mem_range.mpr (by omega))
              simpa only [show 252+(i.val-252)=i.val by omega] using h
          ·
            by_cases h23 : i.val < 276
            ·
              have h := List.all_eq_true.mp pass264 (i.val-264) (List.mem_range.mpr (by omega))
              simpa only [show 264+(i.val-264)=i.val by omega] using h
            ·
              by_cases h24 : i.val < 288
              ·
                have h := List.all_eq_true.mp pass276 (i.val-276) (List.mem_range.mpr (by omega))
                simpa only [show 276+(i.val-276)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass288 (i.val-288) (List.mem_range.mpr (by omega))
                simpa only [show 288+(i.val-288)=i.val by omega] using h
        ·
          by_cases h27 : i.val < 324
          ·
            by_cases h26 : i.val < 312
            ·
              have h := List.all_eq_true.mp pass300 (i.val-300) (List.mem_range.mpr (by omega))
              simpa only [show 300+(i.val-300)=i.val by omega] using h
            ·
              have h := List.all_eq_true.mp pass312 (i.val-312) (List.mem_range.mpr (by omega))
              simpa only [show 312+(i.val-312)=i.val by omega] using h
          ·
            by_cases h28 : i.val < 336
            ·
              have h := List.all_eq_true.mp pass324 (i.val-324) (List.mem_range.mpr (by omega))
              simpa only [show 324+(i.val-324)=i.val by omega] using h
            ·
              by_cases h29 : i.val < 348
              ·
                have h := List.all_eq_true.mp pass336 (i.val-336) (List.mem_range.mpr (by omega))
                simpa only [show 336+(i.val-336)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass348 (i.val-348) (List.mem_range.mpr (by omega))
                simpa only [show 348+(i.val-348)=i.val by omega] using h
      ·
        by_cases h35 : i.val < 420
        ·
          by_cases h32 : i.val < 384
          ·
            by_cases h31 : i.val < 372
            ·
              have h := List.all_eq_true.mp pass360 (i.val-360) (List.mem_range.mpr (by omega))
              simpa only [show 360+(i.val-360)=i.val by omega] using h
            ·
              have h := List.all_eq_true.mp pass372 (i.val-372) (List.mem_range.mpr (by omega))
              simpa only [show 372+(i.val-372)=i.val by omega] using h
          ·
            by_cases h33 : i.val < 396
            ·
              have h := List.all_eq_true.mp pass384 (i.val-384) (List.mem_range.mpr (by omega))
              simpa only [show 384+(i.val-384)=i.val by omega] using h
            ·
              by_cases h34 : i.val < 408
              ·
                have h := List.all_eq_true.mp pass396 (i.val-396) (List.mem_range.mpr (by omega))
                simpa only [show 396+(i.val-396)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass408 (i.val-408) (List.mem_range.mpr (by omega))
                simpa only [show 408+(i.val-408)=i.val by omega] using h
        ·
          by_cases h38 : i.val < 456
          ·
            by_cases h36 : i.val < 432
            ·
              have h := List.all_eq_true.mp pass420 (i.val-420) (List.mem_range.mpr (by omega))
              simpa only [show 420+(i.val-420)=i.val by omega] using h
            ·
              by_cases h37 : i.val < 444
              ·
                have h := List.all_eq_true.mp pass432 (i.val-432) (List.mem_range.mpr (by omega))
                simpa only [show 432+(i.val-432)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass444 (i.val-444) (List.mem_range.mpr (by omega))
                simpa only [show 444+(i.val-444)=i.val by omega] using h
          ·
            by_cases h39 : i.val < 468
            ·
              have h := List.all_eq_true.mp pass456 (i.val-456) (List.mem_range.mpr (by omega))
              simpa only [show 456+(i.val-456)=i.val by omega] using h
            ·
              by_cases h40 : i.val < 480
              ·
                have h := List.all_eq_true.mp pass468 (i.val-468) (List.mem_range.mpr (by omega))
                simpa only [show 468+(i.val-468)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass480 (i.val-480) (List.mem_range.mpr (by omega))
                simpa only [show 480+(i.val-480)=i.val by omega] using h
  ·
    by_cases h61 : i.val < 732
    ·
      by_cases h51 : i.val < 612
      ·
        by_cases h46 : i.val < 552
        ·
          by_cases h43 : i.val < 516
          ·
            by_cases h42 : i.val < 504
            ·
              have h := List.all_eq_true.mp pass492 (i.val-492) (List.mem_range.mpr (by omega))
              simpa only [show 492+(i.val-492)=i.val by omega] using h
            ·
              have h := List.all_eq_true.mp pass504 (i.val-504) (List.mem_range.mpr (by omega))
              simpa only [show 504+(i.val-504)=i.val by omega] using h
          ·
            by_cases h44 : i.val < 528
            ·
              have h := List.all_eq_true.mp pass516 (i.val-516) (List.mem_range.mpr (by omega))
              simpa only [show 516+(i.val-516)=i.val by omega] using h
            ·
              by_cases h45 : i.val < 540
              ·
                have h := List.all_eq_true.mp pass528 (i.val-528) (List.mem_range.mpr (by omega))
                simpa only [show 528+(i.val-528)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass540 (i.val-540) (List.mem_range.mpr (by omega))
                simpa only [show 540+(i.val-540)=i.val by omega] using h
        ·
          by_cases h48 : i.val < 576
          ·
            by_cases h47 : i.val < 564
            ·
              have h := List.all_eq_true.mp pass552 (i.val-552) (List.mem_range.mpr (by omega))
              simpa only [show 552+(i.val-552)=i.val by omega] using h
            ·
              have h := List.all_eq_true.mp pass564 (i.val-564) (List.mem_range.mpr (by omega))
              simpa only [show 564+(i.val-564)=i.val by omega] using h
          ·
            by_cases h49 : i.val < 588
            ·
              have h := List.all_eq_true.mp pass576 (i.val-576) (List.mem_range.mpr (by omega))
              simpa only [show 576+(i.val-576)=i.val by omega] using h
            ·
              by_cases h50 : i.val < 600
              ·
                have h := List.all_eq_true.mp pass588 (i.val-588) (List.mem_range.mpr (by omega))
                simpa only [show 588+(i.val-588)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass600 (i.val-600) (List.mem_range.mpr (by omega))
                simpa only [show 600+(i.val-600)=i.val by omega] using h
      ·
        by_cases h56 : i.val < 672
        ·
          by_cases h53 : i.val < 636
          ·
            by_cases h52 : i.val < 624
            ·
              have h := List.all_eq_true.mp pass612 (i.val-612) (List.mem_range.mpr (by omega))
              simpa only [show 612+(i.val-612)=i.val by omega] using h
            ·
              have h := List.all_eq_true.mp pass624 (i.val-624) (List.mem_range.mpr (by omega))
              simpa only [show 624+(i.val-624)=i.val by omega] using h
          ·
            by_cases h54 : i.val < 648
            ·
              have h := List.all_eq_true.mp pass636 (i.val-636) (List.mem_range.mpr (by omega))
              simpa only [show 636+(i.val-636)=i.val by omega] using h
            ·
              by_cases h55 : i.val < 660
              ·
                have h := List.all_eq_true.mp pass648 (i.val-648) (List.mem_range.mpr (by omega))
                simpa only [show 648+(i.val-648)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass660 (i.val-660) (List.mem_range.mpr (by omega))
                simpa only [show 660+(i.val-660)=i.val by omega] using h
        ·
          by_cases h58 : i.val < 696
          ·
            by_cases h57 : i.val < 684
            ·
              have h := List.all_eq_true.mp pass672 (i.val-672) (List.mem_range.mpr (by omega))
              simpa only [show 672+(i.val-672)=i.val by omega] using h
            ·
              have h := List.all_eq_true.mp pass684 (i.val-684) (List.mem_range.mpr (by omega))
              simpa only [show 684+(i.val-684)=i.val by omega] using h
          ·
            by_cases h59 : i.val < 708
            ·
              have h := List.all_eq_true.mp pass696 (i.val-696) (List.mem_range.mpr (by omega))
              simpa only [show 696+(i.val-696)=i.val by omega] using h
            ·
              by_cases h60 : i.val < 720
              ·
                have h := List.all_eq_true.mp pass708 (i.val-708) (List.mem_range.mpr (by omega))
                simpa only [show 708+(i.val-708)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass720 (i.val-720) (List.mem_range.mpr (by omega))
                simpa only [show 720+(i.val-720)=i.val by omega] using h
    ·
      by_cases h71 : i.val < 852
      ·
        by_cases h66 : i.val < 792
        ·
          by_cases h63 : i.val < 756
          ·
            by_cases h62 : i.val < 744
            ·
              have h := List.all_eq_true.mp pass732 (i.val-732) (List.mem_range.mpr (by omega))
              simpa only [show 732+(i.val-732)=i.val by omega] using h
            ·
              have h := List.all_eq_true.mp pass744 (i.val-744) (List.mem_range.mpr (by omega))
              simpa only [show 744+(i.val-744)=i.val by omega] using h
          ·
            by_cases h64 : i.val < 768
            ·
              have h := List.all_eq_true.mp pass756 (i.val-756) (List.mem_range.mpr (by omega))
              simpa only [show 756+(i.val-756)=i.val by omega] using h
            ·
              by_cases h65 : i.val < 780
              ·
                have h := List.all_eq_true.mp pass768 (i.val-768) (List.mem_range.mpr (by omega))
                simpa only [show 768+(i.val-768)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass780 (i.val-780) (List.mem_range.mpr (by omega))
                simpa only [show 780+(i.val-780)=i.val by omega] using h
        ·
          by_cases h68 : i.val < 816
          ·
            by_cases h67 : i.val < 804
            ·
              have h := List.all_eq_true.mp pass792 (i.val-792) (List.mem_range.mpr (by omega))
              simpa only [show 792+(i.val-792)=i.val by omega] using h
            ·
              have h := List.all_eq_true.mp pass804 (i.val-804) (List.mem_range.mpr (by omega))
              simpa only [show 804+(i.val-804)=i.val by omega] using h
          ·
            by_cases h69 : i.val < 828
            ·
              have h := List.all_eq_true.mp pass816 (i.val-816) (List.mem_range.mpr (by omega))
              simpa only [show 816+(i.val-816)=i.val by omega] using h
            ·
              by_cases h70 : i.val < 840
              ·
                have h := List.all_eq_true.mp pass828 (i.val-828) (List.mem_range.mpr (by omega))
                simpa only [show 828+(i.val-828)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass840 (i.val-840) (List.mem_range.mpr (by omega))
                simpa only [show 840+(i.val-840)=i.val by omega] using h
      ·
        by_cases h76 : i.val < 912
        ·
          by_cases h73 : i.val < 876
          ·
            by_cases h72 : i.val < 864
            ·
              have h := List.all_eq_true.mp pass852 (i.val-852) (List.mem_range.mpr (by omega))
              simpa only [show 852+(i.val-852)=i.val by omega] using h
            ·
              have h := List.all_eq_true.mp pass864 (i.val-864) (List.mem_range.mpr (by omega))
              simpa only [show 864+(i.val-864)=i.val by omega] using h
          ·
            by_cases h74 : i.val < 888
            ·
              have h := List.all_eq_true.mp pass876 (i.val-876) (List.mem_range.mpr (by omega))
              simpa only [show 876+(i.val-876)=i.val by omega] using h
            ·
              by_cases h75 : i.val < 900
              ·
                have h := List.all_eq_true.mp pass888 (i.val-888) (List.mem_range.mpr (by omega))
                simpa only [show 888+(i.val-888)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass900 (i.val-900) (List.mem_range.mpr (by omega))
                simpa only [show 900+(i.val-900)=i.val by omega] using h
        ·
          by_cases h79 : i.val < 948
          ·
            by_cases h77 : i.val < 924
            ·
              have h := List.all_eq_true.mp pass912 (i.val-912) (List.mem_range.mpr (by omega))
              simpa only [show 912+(i.val-912)=i.val by omega] using h
            ·
              by_cases h78 : i.val < 936
              ·
                have h := List.all_eq_true.mp pass924 (i.val-924) (List.mem_range.mpr (by omega))
                simpa only [show 924+(i.val-924)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass936 (i.val-936) (List.mem_range.mpr (by omega))
                simpa only [show 936+(i.val-936)=i.val by omega] using h
          ·
            by_cases h80 : i.val < 960
            ·
              have h := List.all_eq_true.mp pass948 (i.val-948) (List.mem_range.mpr (by omega))
              simpa only [show 948+(i.val-948)=i.val by omega] using h
            ·
              by_cases h81 : i.val < 972
              ·
                have h := List.all_eq_true.mp pass960 (i.val-960) (List.mem_range.mpr (by omega))
                simpa only [show 960+(i.val-960)=i.val by omega] using h
              ·
                have h := List.all_eq_true.mp pass972 (i.val-972) (List.mem_range.mpr (by omega))
                simpa only [show 972+(i.val-972)=i.val by omega] using h
end PEqualNP.Outside.L_meta_18187.Census
namespace PEqualNP.Outside.L_meta_18187.Census
open Flow Paid17719
def bankOf (i : Nat) := execute raws (record i).code
def liveOf (i : Nat) := supply (bankOf i) (record i).mask
def possible (i : Nat) :=
  Uses Window.conj Window.fire goal (record i).flag (record i).k (liveOf i).toFinset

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
    change (supply (execute raw (record j).code) (record j).mask).map (Sym.ren g)=_
    rw [Prefix.supply_map,Prefix.exec_map (Sym.ren g) z0 prodMap]
    have r0 : raw.map (Sym.ren g)=raws := (Sym.input_output ⟨g,hg⟩).2
    rw [r0]
    rfl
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

theorem too_few {k} (h : Reach Window.conj goal k (Prefix.stock full raws)) : 12≤k := by
  apply Ordinary.FullPrice.floor
  apply h.mono
  intro w hw
  change w∈0::full::raws
  simpa only [Prefix.stock,Set.mem_setOf_eq,List.mem_cons] using hw

theorem number_closed (i : Fin 984) (recur : ∀ j : Fin 984, (record j.val).k < (record i.val).k →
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
      · exact Or.inr (Or.inr (Prefix.supplied_mem (List.mem_filter.mp rest).1))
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
        simpa only [List.toFinset_card_of_nodup cn] using sz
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
        exact ⟨by omega,ff,perm⟩
      · obtain ⟨entry,en,ev⟩ := List.any_eq_true.mp cheap
        obtain ⟨⟨j,paid⟩,mem,eq⟩ := List.mem_map.mp en
        subst entry
        apply useRule (i:=i.val) (paid:=paid) (j:=j) (rules (j,paid) mem) cn _ childRun
        simpa only [Nat.add_one_sub_one] using ev

theorem no_nodes (checked : ∀ i : Fin 984, node i.val=true) : ∀ i : Fin 984, ¬possible i.val := by
  have strong (n : Nat) : ∀ i : Fin 984, (record i.val).k=n → ¬possible i.val := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i en
      exact number_closed i (fun j lt => ih _ (en ▸ lt) j rfl) (checked i)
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
theorem PEqualNP.Outside.L_meta_18187 : ¬ (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   x1.size ≤ (15 : ℕ) ∧     (25 : ℕ) ≤ x1.output ∧       x1.output < (25 : ℕ) + x1.size ∧         (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (25 : ℕ) + x2 ∧ x6 < (25 : ℕ) + x2) ∧           (List.foldl                     (fun (x2 : List ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate) =>                       have x4 : ℕ := x2.getD (x3.inputs.getD (0 : ℕ) (0 : ℕ)) (0 : ℕ);                       have x5 : ℕ := x2.getD (x3.inputs.getD (1 : ℕ) (0 : ℕ)) (0 : ℕ);                       x2 ++ [bif x3.op.eval [Bool.false, Bool.true] then x4 ||| x5 else x4 &&& x5])                     [(70689 : ℕ), (5263618 : ℕ), (1046528 : ℕ), (47534084 : ℕ), (28520456 : ℕ), (3158096 : ℕ), (62080 : ℕ), (86679559 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (105693240 : ℕ), (126812608 : ℕ), (133172736 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ)] x1.gates).getD                 x1.output (0 : ℕ) =               (4095 : ℕ) ∧             ∀ x2 ∈ [(0 : ℕ), (7 : ℕ)], (2 : ℕ) ≤ ((PEqualNP.ReadK.scalarMults x1 (25 : ℕ) [(0 : ℕ), (7 : ℕ)] x2).getD x1.output Option.none).getD (2 : ℕ)) := by
  intro posted
  obtain ⟨n,cn,theta⟩ := physical_reduction posted
  have ev := Census.lift_seen (FullChart.flagged_core theta)
  have projected : ∀ k, Paid17719.Reach Window.conj Census.goal k {v | v=0 ∨ v∈Census.raws} → 12≤k := by
    intro k hr
    apply Census.too_few
    exact hr.mono (fun _ h => h.imp_right Or.inr)
  have costly := projected n (Census.forget_seen ev)
  have eq : n=12 := by omega
  subst n
  have root := Window.root_live ev (fun k lt rr => by have := projected k rr; omega)
  have impossible := Census.no_nodes Census.all_numeric ⟨983,by decide⟩
  apply impossible
  change Flow.Uses Window.conj Window.fire Census.goal (Census.record 983).flag
    (Census.record 983).k (Census.liveOf 983).toFinset
  have ⟨len,flag,data⟩ := Census.root_data
  change Census.liveOf 983=Census.raws at data
  rw [len,flag,data]
  exact root
