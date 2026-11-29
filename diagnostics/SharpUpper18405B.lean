import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18405.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GenericRejection PEqualNP.HeptadCover
open PEqualNP.MetaComplexity.NestedCover
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs rest : List Gate) (w : List Bool) :
    wiresFrom (gs ++ rest) w = wiresFrom rest (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    change wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) = _
    rw [ht]; simp

theorem wiresFrom_length (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem prefix_val (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def val {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i : ℕ) : Bool :=
  (wiresFrom C.gates (List.ofFn x)).getD i false

theorem val_input {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i : Fin n) :
    val C x i.val = x i := by
  rw [val, prefix_val _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
  simp

theorem val_beyond {n : ℕ} (C : Circuit) (x : Fin n → Bool) {i : ℕ}
    (hi : n + C.gates.length ≤ i) : val C x i = false := by
  rw [val, List.getD_eq_default _ _ (by simpa [wiresFrom_length] using hi)]

def operand {n : ℕ} (C : Circuit) (x : Fin n → Bool) (j i : ℕ) : Bool :=
  if i < j then val C x i else false

theorem val_gate {n : ℕ} (C : Circuit) (x : Fin n → Bool) {p : ℕ} {g : Gate}
    (hp : C.gates[p]? = some g) :
    val C x (n+p) = g.op.eval (g.inputs.map (operand C x (n+p))) := by
  obtain ⟨hb, heq⟩ := List.getElem?_eq_some_iff.1 hp
  have hsplit : C.gates = (C.gates.take p ++ [g]) ++ C.gates.drop (p+1) := by
    conv_lhs => rw [← List.take_append_drop (p+1) C.gates]
    rw [List.take_succ_eq_append_getElem hb, heq]
  let w := wiresFrom (C.gates.take p) (List.ofFn x)
  have hw : w.length = n+p := by
    simp [w, wiresFrom_length, List.length_take, Nat.min_eq_left hb.le]
  have hread (i : ℕ) : w.getD i false = operand C x (n+p) i := by
    by_cases hi : i < n+p
    · have hv : val C x i = w.getD i false := by
        unfold val
        conv_lhs => rw [hsplit, List.append_assoc, wiresFrom_append]
        exact prefix_val _ w i (hw.symm ▸ hi)
      simp only [operand, ite_eq_left hi, hv]
    · rw [operand, ite_eq_right hi, List.getD_eq_default _ _ (by omega)]
  have he : (g.inputs.map fun i => w.getD i false) = g.inputs.map (operand C x (n+p)) :=
    List.map_congr_left fun i _ => hread i
  unfold val
  conv_lhs => rw [hsplit, List.append_assoc, wiresFrom_append]
  change (wiresFrom (C.gates.drop (p+1))
    (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD (n+p) false = _
  rw [prefix_val _ _ _ (by simp [hw]), ← hw, he]
  simp [hw]


abbrev I := Fin 13
def OR (a b : Bool) := GateOp.or.eval [a,b]
def AND (a b : Bool) := GateOp.and.eval [a,b]
theorem oeq (a b : Bool) : OR a b = (a || b) := by cases a <;> cases b <;> rfl
theorem aeq (a b : Bool) : AND a b = (a && b) := by cases a <;> cases b <;> rfl
def inp (P L : I → Bool) := List.ofFn P ++ List.ofFn L
def tailC : Circuit := ⟨[⟨.or,[26,27]⟩,⟨.and,[13,28]⟩,⟨.or,[4,10]⟩,⟨.or,[2,30]⟩,⟨.or,[1,31]⟩,⟨.and,[14,32]⟩,⟨.or,[5,11]⟩,⟨.or,[3,34]⟩,⟨.or,[2,35]⟩,⟨.and,[15,36]⟩,⟨.or,[6,12]⟩,⟨.or,[4,38]⟩,⟨.or,[3,39]⟩,⟨.and,[16,40]⟩,⟨.or,[5,7]⟩,⟨.or,[4,42]⟩,⟨.or,[0,43]⟩,⟨.and,[17,44]⟩,⟨.or,[6,8]⟩,⟨.or,[5,46]⟩,⟨.or,[1,47]⟩,⟨.and,[18,48]⟩,⟨.or,[7,9]⟩,⟨.or,[6,50]⟩,⟨.or,[2,51]⟩,⟨.and,[19,52]⟩,⟨.or,[8,10]⟩,⟨.or,[7,54]⟩,⟨.or,[3,55]⟩,⟨.and,[20,56]⟩,⟨.or,[9,11]⟩,⟨.or,[8,58]⟩,⟨.or,[4,59]⟩,⟨.and,[21,60]⟩,⟨.or,[10,12]⟩,⟨.or,[9,62]⟩,⟨.or,[5,63]⟩,⟨.and,[22,64]⟩,⟨.or,[10,11]⟩,⟨.or,[6,66]⟩,⟨.or,[0,67]⟩,⟨.and,[23,68]⟩,⟨.or,[11,12]⟩,⟨.or,[7,70]⟩,⟨.or,[1,71]⟩,⟨.and,[24,72]⟩,⟨.or,[8,12]⟩,⟨.or,[2,74]⟩,⟨.or,[0,75]⟩,⟨.and,[25,76]⟩,⟨.or,[73,77]⟩,⟨.or,[69,78]⟩,⟨.or,[65,79]⟩,⟨.or,[61,80]⟩,⟨.or,[57,81]⟩,⟨.or,[53,82]⟩,⟨.or,[49,83]⟩,⟨.or,[45,84]⟩,⟨.or,[41,85]⟩,⟨.or,[37,86]⟩,⟨.or,[33,87]⟩,⟨.or,[29,88]⟩], 89⟩
def C : Circuit := ⟨⟨.or,[0,1]⟩ :: ⟨.or,[3,9]⟩ :: tailC.gates,tailC.output⟩
def groups : List (I × List I) := [(0,[0, 1, 3, 9]),(1,[1, 2, 4, 10]),(2,[2, 3, 5, 11]),(3,[3, 4, 6, 12]),(4,[0, 4, 5, 7]),(5,[1, 5, 6, 8]),(6,[2, 6, 7, 9]),(7,[3, 7, 8, 10]),(8,[4, 8, 9, 11]),(9,[5, 9, 10, 12]),(10,[0, 6, 10, 11]),(11,[1, 7, 11, 12]),(12,[0, 2, 8, 12])]
def expanded (P L : I → Bool) := (OR (AND (L 0) (OR (OR (P 0) (P 1)) (OR (P 3) (P 9)))) (OR (AND (L 1) (OR (P 1) (OR (P 2) (OR (P 4) (P 10))))) (OR (AND (L 2) (OR (P 2) (OR (P 3) (OR (P 5) (P 11))))) (OR (AND (L 3) (OR (P 3) (OR (P 4) (OR (P 6) (P 12))))) (OR (AND (L 4) (OR (P 0) (OR (P 4) (OR (P 5) (P 7))))) (OR (AND (L 5) (OR (P 1) (OR (P 5) (OR (P 6) (P 8))))) (OR (AND (L 6) (OR (P 2) (OR (P 6) (OR (P 7) (P 9))))) (OR (AND (L 7) (OR (P 3) (OR (P 7) (OR (P 8) (P 10))))) (OR (AND (L 8) (OR (P 4) (OR (P 8) (OR (P 9) (P 11))))) (OR (AND (L 9) (OR (P 5) (OR (P 9) (OR (P 10) (P 12))))) (OR (AND (L 10) (OR (P 0) (OR (P 6) (OR (P 10) (P 11))))) (OR (AND (L 11) (OR (P 1) (OR (P 7) (OR (P 11) (P 12))))) (AND (L 12) (OR (P 0) (OR (P 2) (OR (P 8) (P 12)))))))))))))))))

def target (P L : I → Bool) := groups.any fun e => L e.1 && e.2.any P

theorem pointAt (P L : I → Bool) (p : I) : val C (Fin.append P L) p.val = P p := by
  exact (val_input C (Fin.append P L) (Fin.castAdd 13 p)).trans (Fin.addCases_left ..)

theorem lineAt (P L : I → Bool) (l : I) : val C (Fin.append P L) (13+l.val) = L l := by
  exact (val_input C (Fin.append P L) (Fin.natAdd 13 l)).trans (Fin.addCases_right ..)

theorem orAt (x : Fin 26 → Bool) (j a b : Nat)
    (e : C.gates[j]?=some ⟨.or,[a,b]⟩) (ha:a<26+j) (hb:b<26+j) :
    val C x (26+j) = (val C x a || val C x b) := by
  rw [val_gate C x e]
  simp [GateOp.eval,operand,ha,hb]

theorem andAt (x : Fin 26 → Bool) (j a b : Nat)
    (e : C.gates[j]?=some ⟨.and,[a,b]⟩) (ha:a<26+j) (hb:b<26+j) :
    val C x (26+j) = (val C x a && val C x b) := by
  rw [val_gate C x e]
  simp [GateOp.eval,operand,ha,hb]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem compute (P L : I → Bool) : C.eval (inp P L) = target P L := by
  have inputE : inp P L = List.ofFn (Fin.append P L) := (List.ofFn_fin_append P L).symm
  rw [inputE]
  change val C (Fin.append P L) 89 = target P L
  have w0 : val C (Fin.append P L) 0 = P 0 := pointAt P L 0
  have w1 : val C (Fin.append P L) 1 = P 1 := pointAt P L 1
  have w2 : val C (Fin.append P L) 2 = P 2 := pointAt P L 2
  have w3 : val C (Fin.append P L) 3 = P 3 := pointAt P L 3
  have w4 : val C (Fin.append P L) 4 = P 4 := pointAt P L 4
  have w5 : val C (Fin.append P L) 5 = P 5 := pointAt P L 5
  have w6 : val C (Fin.append P L) 6 = P 6 := pointAt P L 6
  have w7 : val C (Fin.append P L) 7 = P 7 := pointAt P L 7
  have w8 : val C (Fin.append P L) 8 = P 8 := pointAt P L 8
  have w9 : val C (Fin.append P L) 9 = P 9 := pointAt P L 9
  have w10 : val C (Fin.append P L) 10 = P 10 := pointAt P L 10
  have w11 : val C (Fin.append P L) 11 = P 11 := pointAt P L 11
  have w12 : val C (Fin.append P L) 12 = P 12 := pointAt P L 12
  have w13 : val C (Fin.append P L) 13 = L 0 := lineAt P L 0
  have w14 : val C (Fin.append P L) 14 = L 1 := lineAt P L 1
  have w15 : val C (Fin.append P L) 15 = L 2 := lineAt P L 2
  have w16 : val C (Fin.append P L) 16 = L 3 := lineAt P L 3
  have w17 : val C (Fin.append P L) 17 = L 4 := lineAt P L 4
  have w18 : val C (Fin.append P L) 18 = L 5 := lineAt P L 5
  have w19 : val C (Fin.append P L) 19 = L 6 := lineAt P L 6
  have w20 : val C (Fin.append P L) 20 = L 7 := lineAt P L 7
  have w21 : val C (Fin.append P L) 21 = L 8 := lineAt P L 8
  have w22 : val C (Fin.append P L) 22 = L 9 := lineAt P L 9
  have w23 : val C (Fin.append P L) 23 = L 10 := lineAt P L 10
  have w24 : val C (Fin.append P L) 24 = L 11 := lineAt P L 11
  have w25 : val C (Fin.append P L) 25 = L 12 := lineAt P L 12
  have w26 : val C (Fin.append P L) 26 = (val C (Fin.append P L) 0 || val C (Fin.append P L) 1) := orAt _ 0 0 1 rfl (by decide) (by decide)
  have w27 : val C (Fin.append P L) 27 = (val C (Fin.append P L) 3 || val C (Fin.append P L) 9) := orAt _ 1 3 9 rfl (by decide) (by decide)
  have w28 : val C (Fin.append P L) 28 = (val C (Fin.append P L) 26 || val C (Fin.append P L) 27) := orAt _ 2 26 27 rfl (by decide) (by decide)
  have w29 : val C (Fin.append P L) 29 = (val C (Fin.append P L) 13 && val C (Fin.append P L) 28) := andAt _ 3 13 28 rfl (by decide) (by decide)
  have w30 : val C (Fin.append P L) 30 = (val C (Fin.append P L) 4 || val C (Fin.append P L) 10) := orAt _ 4 4 10 rfl (by decide) (by decide)
  have w31 : val C (Fin.append P L) 31 = (val C (Fin.append P L) 2 || val C (Fin.append P L) 30) := orAt _ 5 2 30 rfl (by decide) (by decide)
  have w32 : val C (Fin.append P L) 32 = (val C (Fin.append P L) 1 || val C (Fin.append P L) 31) := orAt _ 6 1 31 rfl (by decide) (by decide)
  have w33 : val C (Fin.append P L) 33 = (val C (Fin.append P L) 14 && val C (Fin.append P L) 32) := andAt _ 7 14 32 rfl (by decide) (by decide)
  have w34 : val C (Fin.append P L) 34 = (val C (Fin.append P L) 5 || val C (Fin.append P L) 11) := orAt _ 8 5 11 rfl (by decide) (by decide)
  have w35 : val C (Fin.append P L) 35 = (val C (Fin.append P L) 3 || val C (Fin.append P L) 34) := orAt _ 9 3 34 rfl (by decide) (by decide)
  have w36 : val C (Fin.append P L) 36 = (val C (Fin.append P L) 2 || val C (Fin.append P L) 35) := orAt _ 10 2 35 rfl (by decide) (by decide)
  have w37 : val C (Fin.append P L) 37 = (val C (Fin.append P L) 15 && val C (Fin.append P L) 36) := andAt _ 11 15 36 rfl (by decide) (by decide)
  have w38 : val C (Fin.append P L) 38 = (val C (Fin.append P L) 6 || val C (Fin.append P L) 12) := orAt _ 12 6 12 rfl (by decide) (by decide)
  have w39 : val C (Fin.append P L) 39 = (val C (Fin.append P L) 4 || val C (Fin.append P L) 38) := orAt _ 13 4 38 rfl (by decide) (by decide)
  have w40 : val C (Fin.append P L) 40 = (val C (Fin.append P L) 3 || val C (Fin.append P L) 39) := orAt _ 14 3 39 rfl (by decide) (by decide)
  have w41 : val C (Fin.append P L) 41 = (val C (Fin.append P L) 16 && val C (Fin.append P L) 40) := andAt _ 15 16 40 rfl (by decide) (by decide)
  have w42 : val C (Fin.append P L) 42 = (val C (Fin.append P L) 5 || val C (Fin.append P L) 7) := orAt _ 16 5 7 rfl (by decide) (by decide)
  have w43 : val C (Fin.append P L) 43 = (val C (Fin.append P L) 4 || val C (Fin.append P L) 42) := orAt _ 17 4 42 rfl (by decide) (by decide)
  have w44 : val C (Fin.append P L) 44 = (val C (Fin.append P L) 0 || val C (Fin.append P L) 43) := orAt _ 18 0 43 rfl (by decide) (by decide)
  have w45 : val C (Fin.append P L) 45 = (val C (Fin.append P L) 17 && val C (Fin.append P L) 44) := andAt _ 19 17 44 rfl (by decide) (by decide)
  have w46 : val C (Fin.append P L) 46 = (val C (Fin.append P L) 6 || val C (Fin.append P L) 8) := orAt _ 20 6 8 rfl (by decide) (by decide)
  have w47 : val C (Fin.append P L) 47 = (val C (Fin.append P L) 5 || val C (Fin.append P L) 46) := orAt _ 21 5 46 rfl (by decide) (by decide)
  have w48 : val C (Fin.append P L) 48 = (val C (Fin.append P L) 1 || val C (Fin.append P L) 47) := orAt _ 22 1 47 rfl (by decide) (by decide)
  have w49 : val C (Fin.append P L) 49 = (val C (Fin.append P L) 18 && val C (Fin.append P L) 48) := andAt _ 23 18 48 rfl (by decide) (by decide)
  have w50 : val C (Fin.append P L) 50 = (val C (Fin.append P L) 7 || val C (Fin.append P L) 9) := orAt _ 24 7 9 rfl (by decide) (by decide)
  have w51 : val C (Fin.append P L) 51 = (val C (Fin.append P L) 6 || val C (Fin.append P L) 50) := orAt _ 25 6 50 rfl (by decide) (by decide)
  have w52 : val C (Fin.append P L) 52 = (val C (Fin.append P L) 2 || val C (Fin.append P L) 51) := orAt _ 26 2 51 rfl (by decide) (by decide)
  have w53 : val C (Fin.append P L) 53 = (val C (Fin.append P L) 19 && val C (Fin.append P L) 52) := andAt _ 27 19 52 rfl (by decide) (by decide)
  have w54 : val C (Fin.append P L) 54 = (val C (Fin.append P L) 8 || val C (Fin.append P L) 10) := orAt _ 28 8 10 rfl (by decide) (by decide)
  have w55 : val C (Fin.append P L) 55 = (val C (Fin.append P L) 7 || val C (Fin.append P L) 54) := orAt _ 29 7 54 rfl (by decide) (by decide)
  have w56 : val C (Fin.append P L) 56 = (val C (Fin.append P L) 3 || val C (Fin.append P L) 55) := orAt _ 30 3 55 rfl (by decide) (by decide)
  have w57 : val C (Fin.append P L) 57 = (val C (Fin.append P L) 20 && val C (Fin.append P L) 56) := andAt _ 31 20 56 rfl (by decide) (by decide)
  have w58 : val C (Fin.append P L) 58 = (val C (Fin.append P L) 9 || val C (Fin.append P L) 11) := orAt _ 32 9 11 rfl (by decide) (by decide)
  have w59 : val C (Fin.append P L) 59 = (val C (Fin.append P L) 8 || val C (Fin.append P L) 58) := orAt _ 33 8 58 rfl (by decide) (by decide)
  have w60 : val C (Fin.append P L) 60 = (val C (Fin.append P L) 4 || val C (Fin.append P L) 59) := orAt _ 34 4 59 rfl (by decide) (by decide)
  have w61 : val C (Fin.append P L) 61 = (val C (Fin.append P L) 21 && val C (Fin.append P L) 60) := andAt _ 35 21 60 rfl (by decide) (by decide)
  have w62 : val C (Fin.append P L) 62 = (val C (Fin.append P L) 10 || val C (Fin.append P L) 12) := orAt _ 36 10 12 rfl (by decide) (by decide)
  have w63 : val C (Fin.append P L) 63 = (val C (Fin.append P L) 9 || val C (Fin.append P L) 62) := orAt _ 37 9 62 rfl (by decide) (by decide)
  have w64 : val C (Fin.append P L) 64 = (val C (Fin.append P L) 5 || val C (Fin.append P L) 63) := orAt _ 38 5 63 rfl (by decide) (by decide)
  have w65 : val C (Fin.append P L) 65 = (val C (Fin.append P L) 22 && val C (Fin.append P L) 64) := andAt _ 39 22 64 rfl (by decide) (by decide)
  have w66 : val C (Fin.append P L) 66 = (val C (Fin.append P L) 10 || val C (Fin.append P L) 11) := orAt _ 40 10 11 rfl (by decide) (by decide)
  have w67 : val C (Fin.append P L) 67 = (val C (Fin.append P L) 6 || val C (Fin.append P L) 66) := orAt _ 41 6 66 rfl (by decide) (by decide)
  have w68 : val C (Fin.append P L) 68 = (val C (Fin.append P L) 0 || val C (Fin.append P L) 67) := orAt _ 42 0 67 rfl (by decide) (by decide)
  have w69 : val C (Fin.append P L) 69 = (val C (Fin.append P L) 23 && val C (Fin.append P L) 68) := andAt _ 43 23 68 rfl (by decide) (by decide)
  have w70 : val C (Fin.append P L) 70 = (val C (Fin.append P L) 11 || val C (Fin.append P L) 12) := orAt _ 44 11 12 rfl (by decide) (by decide)
  have w71 : val C (Fin.append P L) 71 = (val C (Fin.append P L) 7 || val C (Fin.append P L) 70) := orAt _ 45 7 70 rfl (by decide) (by decide)
  have w72 : val C (Fin.append P L) 72 = (val C (Fin.append P L) 1 || val C (Fin.append P L) 71) := orAt _ 46 1 71 rfl (by decide) (by decide)
  have w73 : val C (Fin.append P L) 73 = (val C (Fin.append P L) 24 && val C (Fin.append P L) 72) := andAt _ 47 24 72 rfl (by decide) (by decide)
  have w74 : val C (Fin.append P L) 74 = (val C (Fin.append P L) 8 || val C (Fin.append P L) 12) := orAt _ 48 8 12 rfl (by decide) (by decide)
  have w75 : val C (Fin.append P L) 75 = (val C (Fin.append P L) 2 || val C (Fin.append P L) 74) := orAt _ 49 2 74 rfl (by decide) (by decide)
  have w76 : val C (Fin.append P L) 76 = (val C (Fin.append P L) 0 || val C (Fin.append P L) 75) := orAt _ 50 0 75 rfl (by decide) (by decide)
  have w77 : val C (Fin.append P L) 77 = (val C (Fin.append P L) 25 && val C (Fin.append P L) 76) := andAt _ 51 25 76 rfl (by decide) (by decide)
  have w78 : val C (Fin.append P L) 78 = (val C (Fin.append P L) 73 || val C (Fin.append P L) 77) := orAt _ 52 73 77 rfl (by decide) (by decide)
  have w79 : val C (Fin.append P L) 79 = (val C (Fin.append P L) 69 || val C (Fin.append P L) 78) := orAt _ 53 69 78 rfl (by decide) (by decide)
  have w80 : val C (Fin.append P L) 80 = (val C (Fin.append P L) 65 || val C (Fin.append P L) 79) := orAt _ 54 65 79 rfl (by decide) (by decide)
  have w81 : val C (Fin.append P L) 81 = (val C (Fin.append P L) 61 || val C (Fin.append P L) 80) := orAt _ 55 61 80 rfl (by decide) (by decide)
  have w82 : val C (Fin.append P L) 82 = (val C (Fin.append P L) 57 || val C (Fin.append P L) 81) := orAt _ 56 57 81 rfl (by decide) (by decide)
  have w83 : val C (Fin.append P L) 83 = (val C (Fin.append P L) 53 || val C (Fin.append P L) 82) := orAt _ 57 53 82 rfl (by decide) (by decide)
  have w84 : val C (Fin.append P L) 84 = (val C (Fin.append P L) 49 || val C (Fin.append P L) 83) := orAt _ 58 49 83 rfl (by decide) (by decide)
  have w85 : val C (Fin.append P L) 85 = (val C (Fin.append P L) 45 || val C (Fin.append P L) 84) := orAt _ 59 45 84 rfl (by decide) (by decide)
  have w86 : val C (Fin.append P L) 86 = (val C (Fin.append P L) 41 || val C (Fin.append P L) 85) := orAt _ 60 41 85 rfl (by decide) (by decide)
  have w87 : val C (Fin.append P L) 87 = (val C (Fin.append P L) 37 || val C (Fin.append P L) 86) := orAt _ 61 37 86 rfl (by decide) (by decide)
  have w88 : val C (Fin.append P L) 88 = (val C (Fin.append P L) 33 || val C (Fin.append P L) 87) := orAt _ 62 33 87 rfl (by decide) (by decide)
  have w89 : val C (Fin.append P L) 89 = (val C (Fin.append P L) 29 || val C (Fin.append P L) 88) := orAt _ 63 29 88 rfl (by decide) (by decide)
  simp only [w89,w88,w87,w86,w85,w84,w83,w82,w81,w80,w79,w78,w77,w76,w75,w74,w73,w72,w71,w70,w69,w68,w67,w66,w65,w64,w63,w62,w61,w60,w59,w58,w57,w56,w55,w54,w53,w52,w51,w50,w49,w48,w47,w46,w45,w44,w43,w42,w41,w40,w39,w38,w37,w36,w35,w34,w33,w32,w31,w30,w29,w28,w27,w26,w25,w24,w23,w22,w21,w20,w19,w18,w17,w16,w15,w14,w13,w12,w11,w10,w9,w8,w7,w6,w5,w4,w3,w2,w1,w0,target,groups,List.any_cons,List.any_nil,Bool.or_false,Bool.or_assoc,Bool.and_self]

theorem yes : RightOnIncidentPairs singerLines3 C := by
  have checked : ∀ p l : I, p∈singerLines3 l → target (fun u => decide (u=p)) (fun v => decide (v=l))=true := by decide +kernel
  intro l p hp
  simpa only [incidenceInput,inp,Finset.mem_singleton] using
    (compute (fun u => decide (u=p)) (fun v => decide (v=l))).trans (checked p l hp)

theorem off (Q : Finset I) : C.eval (incidenceInput Q (missLines singerLines3 Q))=false := by
  have all : ∀ r∈groups, ∀ j∈r.2, j∈singerLines3 r.1 := by decide +kernel
  change C.eval (inp _ _) = false
  rw [compute]
  cases h : target (fun p => decide (p∈Q)) (fun l => decide (l∈missLines singerLines3 Q)) with
  | false => rfl
  | true =>
    simp only [target,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨r,hr,hc,j,hj,ha⟩ := h
    exact (Finset.disjoint_left.mp (Finset.mem_filter.mp hc).2 (all r hr j hj) ha).elim

def leg (g : Gate) : Bool := (match g.op with | .and | .or => true | _ => false) && decide (g.inputs.length ≤ 2)
theorem mono : Monotone2 C := by
  intro g hg
  have all : C.gates.all leg = true := by decide +kernel
  have t := List.all_eq_true.mp all g hg
  cases e : g.op <;> simp [leg,e] at t ⊢ <;> exact t
theorem back : ReadsBack 26 C := by
  have all : ∀ j : Fin C.gates.length, ∀ u∈(C.gates.get j).inputs, u < 26+j.val := by decide +kernel
  intro j hj u hu
  apply all ⟨j,hj⟩ u
  simpa [gateAt,List.getD_eq_getElem?_getD,hj] using hu
theorem andGate : ∃ j : Fin C.gates.length, (C.gates.get j).op=.and :=
  ⟨⟨3,by decide⟩,rfl⟩

theorem boundary : C.size=64 ∧ Monotone2 C ∧ ReadsBack 26 C ∧
    RightOnIncidentPairs singerLines3 C ∧
    (∀ Q, IsQuadrangle singerLines3 Q → C.eval (incidenceInput Q (missLines singerLines3 Q))=false) :=
  ⟨rfl,mono,back,yes,fun Q _ => off Q⟩
end PEqualNP.Outside.L_meta_18405.Control
