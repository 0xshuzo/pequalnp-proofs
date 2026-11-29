import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18053.Board
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm PEqualNP.EdgeOwnership

abbrev Row := Fin 26
abbrev Rel (x3 x4 : Row) : Prop := ∃ (x5 : Fin (13 : ℕ)) (x6 : Fin (13 : ℕ)), (x5 = x6 ∨ x5 = x6 + (1 : Fin (13 : ℕ)) ∨ x5 = x6 + (3 : Fin (13 : ℕ)) ∨ x5 = x6 + (9 : Fin (13 : ℕ))) ∧ (x3 = Fin.castAdd (13 : ℕ) x5 ∧ x4 = Fin.natAdd (13 : ℕ) x6 ∨ x4 = Fin.castAdd (13 : ℕ) x5 ∧ x3 = Fin.natAdd (13 : ℕ) x6)

open PEqualNP.EdgeOwnership in
lemma pairInput_true {n : ℕ} (u v w : Fin n) : pairInput u v w = true ↔ w = u ∨ w = v := by
  simp [pairInput]

open PEqualNP.EdgeOwnership in
lemma graphFun_pair {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    graphFun G ∅ (pairInput u v) = true ↔ G.Adj u v := by
  simp only [graphFun, Finset.notMem_empty, false_and, exists_false, decide_false,
    Bool.false_or, decide_eq_true_eq, pairInput_true]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (G.irrefl hab).elim
    · exact hab
    · exact hab.symm
    · exact (G.irrefl hab).elim
  · intro h
    exact ⟨u, v, h, Or.inl rfl, Or.inr rfl⟩


abbrev marked (v : Row) : Prop := v = 0 ∨ v = 1 ∨ v = 14
instance (p q : Row) : Decidable (Rel p q) := by unfold Rel; infer_instance
instance (v : Row) : Decidable (marked v) := by unfold marked; infer_instance

lemma representative_false : ∀ v : Row, marked v → ¬Rel 0 v := by decide +kernel

lemma noEdge (G : SimpleGraph Row) [DecidableRel G.Adj] (board : ∀ u v, G.Adj u v ↔ Rel u v)
    {v : Row} (hv : marked v) : graphFun G ∅ (pairInput 0 v) = false := by
  cases he : graphFun G ∅ (pairInput 0 v) with
  | false => rfl
  | true => exact (representative_false v hv ((board 0 v).mp ((graphFun_pair G 0 v).mp he))).elim

lemma marked_below (G : SimpleGraph Row) [DecidableRel G.Adj]
    (board : ∀ u v, G.Adj u v ↔ Rel u v) (C : Circuit) (j : Nat)
    (below : BelowF G C j) {v : Row} (hv : marked v) :
    gateVal 26 C j (pairInput 0 v) = false := by
  cases hh : gateVal 26 C j (pairInput 0 v) with
  | false => rfl
  | true =>
    have h := below (pairInput 0 v) hh
    rw [noEdge G board hv] at h
    contradiction


private def map0 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25]
private def map1 : List Nat := [12,0,1,2,3,4,5,6,7,8,9,10,11,25,13,14,15,16,17,18,19,20,21,22,23,24]
private def map2 : List Nat := [11,12,0,1,2,3,4,5,6,7,8,9,10,24,25,13,14,15,16,17,18,19,20,21,22,23]
private def map3 : List Nat := [10,11,12,0,1,2,3,4,5,6,7,8,9,23,24,25,13,14,15,16,17,18,19,20,21,22]
private def map4 : List Nat := [9,10,11,12,0,1,2,3,4,5,6,7,8,22,23,24,25,13,14,15,16,17,18,19,20,21]
private def map5 : List Nat := [8,9,10,11,12,0,1,2,3,4,5,6,7,21,22,23,24,25,13,14,15,16,17,18,19,20]
private def map6 : List Nat := [7,8,9,10,11,12,0,1,2,3,4,5,6,20,21,22,23,24,25,13,14,15,16,17,18,19]
private def map7 : List Nat := [6,7,8,9,10,11,12,0,1,2,3,4,5,19,20,21,22,23,24,25,13,14,15,16,17,18]
private def map8 : List Nat := [5,6,7,8,9,10,11,12,0,1,2,3,4,18,19,20,21,22,23,24,25,13,14,15,16,17]
private def map9 : List Nat := [4,5,6,7,8,9,10,11,12,0,1,2,3,17,18,19,20,21,22,23,24,25,13,14,15,16]
private def map10 : List Nat := [3,4,5,6,7,8,9,10,11,12,0,1,2,16,17,18,19,20,21,22,23,24,25,13,14,15]
private def map11 : List Nat := [2,3,4,5,6,7,8,9,10,11,12,0,1,15,16,17,18,19,20,21,22,23,24,25,13,14]
private def map12 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,0,14,15,16,17,18,19,20,21,22,23,24,25,13]
private def map13 : List Nat := [13,25,24,23,22,21,20,19,18,17,16,15,14,0,12,11,10,9,8,7,6,5,4,3,2,1]
private def map14 : List Nat := [14,13,25,24,23,22,21,20,19,18,17,16,15,1,0,12,11,10,9,8,7,6,5,4,3,2]
private def map15 : List Nat := [15,14,13,25,24,23,22,21,20,19,18,17,16,2,1,0,12,11,10,9,8,7,6,5,4,3]
private def map16 : List Nat := [16,15,14,13,25,24,23,22,21,20,19,18,17,3,2,1,0,12,11,10,9,8,7,6,5,4]
private def map17 : List Nat := [17,16,15,14,13,25,24,23,22,21,20,19,18,4,3,2,1,0,12,11,10,9,8,7,6,5]
private def map18 : List Nat := [18,17,16,15,14,13,25,24,23,22,21,20,19,5,4,3,2,1,0,12,11,10,9,8,7,6]
private def map19 : List Nat := [19,18,17,16,15,14,13,25,24,23,22,21,20,6,5,4,3,2,1,0,12,11,10,9,8,7]
private def map20 : List Nat := [20,19,18,17,16,15,14,13,25,24,23,22,21,7,6,5,4,3,2,1,0,12,11,10,9,8]
private def map21 : List Nat := [21,20,19,18,17,16,15,14,13,25,24,23,22,8,7,6,5,4,3,2,1,0,12,11,10,9]
private def map22 : List Nat := [22,21,20,19,18,17,16,15,14,13,25,24,23,9,8,7,6,5,4,3,2,1,0,12,11,10]
private def map23 : List Nat := [23,22,21,20,19,18,17,16,15,14,13,25,24,10,9,8,7,6,5,4,3,2,1,0,12,11]
private def map24 : List Nat := [24,23,22,21,20,19,18,17,16,15,14,13,25,11,10,9,8,7,6,5,4,3,2,1,0,12]
private def map25 : List Nat := [25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]
private def map26 : List Nat := [0,2,1,8,4,5,11,7,3,12,10,6,9,25,14,18,21,17,15,24,20,16,22,23,19,13]
private def map27 : List Nat := [0,3,2,1,5,4,6,7,12,9,11,10,8,13,15,14,18,17,16,19,24,22,21,23,20,25]
private def map28 : List Nat := [0,2,4,12,1,3,11,9,5,8,10,6,7,25,14,16,24,13,15,21,22,18,20,23,19,17]
private def map29 : List Nat := [0,2,5,8,3,1,10,9,4,12,11,6,7,25,15,18,20,13,14,22,21,16,24,23,19,17]
private def map30 : List Nat := [0,2,5,12,11,10,1,6,4,8,3,9,7,25,15,22,24,23,14,18,16,21,20,13,19,17]
private def map31 : List Nat := [0,2,5,12,3,9,6,1,7,8,11,10,4,25,15,22,16,13,19,18,24,20,21,23,14,17]
private def map32 : List Nat := [0,2,3,12,5,4,10,7,1,8,11,6,9,25,15,16,22,17,14,20,24,18,21,23,19,13]
private def map33 : List Nat := [0,3,2,9,11,6,4,10,12,1,5,7,8,13,15,19,21,23,16,14,22,24,18,17,20,25]
private def map34 : List Nat := [0,2,4,12,10,6,9,11,7,8,1,3,5,25,14,16,22,23,19,21,24,20,18,13,15,17]
private def map35 : List Nat := [0,2,5,8,11,6,9,10,7,12,3,1,4,25,15,18,21,23,19,22,20,24,16,13,14,17]
private def map36 : List Nat := [0,2,3,12,11,6,7,10,9,8,5,4,1,25,15,16,24,23,19,20,22,21,18,17,14,13]
private def map37 : List Nat := [0,3,5,1,2,8,10,12,7,9,11,6,4,13,15,18,14,25,20,22,24,19,21,23,16,17]
private def map38 : List Nat := [0,1,5,3,8,2,10,12,4,9,6,11,7,13,18,15,20,25,14,22,16,21,19,23,24,17]
private def map39 : List Nat := [0,3,5,1,11,6,12,10,4,9,2,8,7,13,15,18,24,23,16,22,14,21,19,25,20,17]
private def map40 : List Nat := [0,3,5,9,2,12,6,8,4,1,11,10,7,13,15,22,19,25,16,18,21,14,24,23,20,17]
private def map41 : List Nat := [0,3,5,9,11,10,8,6,7,1,2,12,4,13,15,22,21,23,20,18,19,24,14,25,16,17]
private def map42 : List Nat := [0,1,5,3,6,11,12,10,7,9,8,2,4,13,18,15,16,23,24,22,20,19,21,25,14,17]
private def map43 : List Nat := [0,4,1,5,2,8,11,12,9,7,10,6,3,17,14,18,15,25,21,24,22,19,20,23,16,13]
private def map44 : List Nat := [0,5,1,4,8,2,11,12,3,7,6,10,9,17,18,14,21,25,15,24,16,20,19,23,22,13]
private def map45 : List Nat := [0,6,1,10,8,2,7,12,9,11,5,4,3,23,18,14,20,25,19,24,22,21,15,17,16,13]
private def map46 : List Nat := [0,7,1,4,12,2,6,8,9,5,11,10,3,17,24,14,16,25,19,18,21,22,15,23,20,13]
private def map47 : List Nat := [0,8,1,2,5,4,11,7,9,12,6,10,3,25,18,14,15,17,21,24,19,22,16,23,20,13]
private def map48 : List Nat := [0,9,2,1,6,10,5,11,12,3,7,4,8,13,19,14,18,23,22,15,24,16,20,17,21,25]
private def map49 : List Nat := [0,10,1,11,2,12,5,8,9,6,4,7,3,23,14,24,15,25,22,18,21,19,16,17,20,13]
private def map50 : List Nat := [0,11,1,10,12,2,5,8,3,6,7,4,9,23,24,14,22,25,15,18,20,16,19,17,21,13]
private def map51 : List Nat := [0,12,1,2,11,10,5,6,9,8,7,4,3,25,24,14,15,23,22,18,19,21,20,17,16,13]
private def map52 : List Nat := [0,3,4,1,12,2,11,8,5,9,6,10,7,13,16,14,24,25,15,21,18,22,19,23,20,17]
private def map53 : List Nat := [0,3,10,1,8,2,5,12,11,9,7,4,6,13,20,14,18,25,15,22,24,21,19,17,16,23]
private def map54 : List Nat := [0,9,4,1,8,2,6,12,7,3,11,10,5,13,21,14,18,25,19,16,24,20,15,23,22,17]
private def map55 : List Nat := [0,9,10,1,12,2,7,8,6,3,5,4,11,13,22,14,24,25,19,20,18,16,15,17,21,23]
private def map56 : List Nat := [0,1,11,3,12,2,4,8,10,9,7,5,6,13,24,15,16,25,14,21,20,22,19,17,18,23]
private def maps : List (List Nat) := [map0,map1,map2,map3,map4,map5,map6,map7,map8,map9,map10,map11,map12,map13,map14,map15,map16,map17,map18,map19,map20,map21,map22,map23,map24,map25,map26,map27,map28,map29,map30,map31,map32,map33,map34,map35,map36,map37,map38,map39,map40,map41,map42,map43,map44,map45,map46,map47,map48,map49,map50,map51,map52,map53,map54,map55,map56]
private def forward : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,0,0,26,27,28,29,30,31,32,33,34,35,36,0,0,27,37,0,38,33,39,40,41,0,42,0]
private def backward : List Nat := [0,12,11,10,9,8,7,6,5,4,3,2,1,13,14,15,16,17,18,19,20,21,22,23,24,25,0,0,26,27,43,44,45,46,47,48,49,50,51,0,0,27,52,0,38,48,53,54,55,0,56,0]
private def cells : List Nat := [42082304,17063936,34127872,1155072,2310144,4620288,9240576,18481152,36962304,6823936,13647872,27295744,54591488,523,1046,2092,4184,177,354,708,1416,2832,5664,3137,6274,4357]

private def edge (u v : Row) : Bool := (cells.getD u.val 0).testBit v.val
private def move (ls : List Nat) (k : Fin 52) (v : Row) : Row :=
  Fin.ofNat 26 ((maps.getD (ls.getD k.val 0) []).getD v.val v.val)
private abbrev f := move forward
private abbrev g := move backward

set_option maxHeartbeats 2000000 in
private lemma edge_spec : ∀ p q : Row, Rel p q ↔ edge p q = true := by decide +kernel
private lemma leftI : ∀ (k : Fin 52) (u : Row), g k (f k u) = u := by decide +kernel
private lemma rightI : ∀ (k : Fin 52) (u : Row), f k (g k u) = u := by decide +kernel
set_option maxHeartbeats 3000000 in
private lemma preserved : ∀ (k : Fin 52) (u v : Row), edge (f k u) (f k v) = edge u v := by decide +kernel

private def action (G : SimpleGraph Row) (board : ∀ u v, G.Adj u v ↔ Rel u v)
    (k : Fin 52) : G ≃g G where
  toFun := f k
  invFun := g k
  left_inv := leftI k
  right_inv := rightI k
  map_rel_iff' := by
    intro u v
    change G.Adj (f k u) (f k v) ↔ G.Adj u v
    rw [board, board, edge_spec, edge_spec, preserved]

private def first (p : Row) : Fin 52 := ⟨p.val, by have := p.isLt; omega⟩
private def second (v : Row) : Fin 52 := ⟨26+v.val, by have := v.isLt; omega⟩
private lemma hit : ∀ p q : Row, edge p q = false →
    let y := f (first p) q
    f (second y) (f (first p) p) = 0 ∧ marked (f (second y) y) := by decide +kernel

theorem orbit_cover (G : SimpleGraph Row) (board : ∀ u v, G.Adj u v ↔ Rel u v)
    (p q : Row) (bad : ¬G.Adj p q) : ∃ a : G ≃g G, a p = 0 ∧ marked (a q) := by
  have he : edge p q = false := by
    cases hv : edge p q with
    | false => rfl
    | true => exact (bad ((board p q).mpr ((edge_spec p q).mpr hv))).elim
  let k := first p
  let l := second (f k q)
  exact ⟨(action G board k).trans (action G board l), hit p q he⟩
end PEqualNP.Outside.L_meta_18053.Board

namespace PEqualNP.Outside.L_meta_18053.Transport

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge PEqualNP.TopForm

def rg (ρ : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map ρ⟩

def rc (ρ : ℕ → ℕ) (C : Circuit) : Circuit := ⟨C.gates.map (rg ρ), ρ C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl step w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

theorem run_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    run (gs ++ [g]) w = step (run gs w) g := by
  simp [run, List.foldl_append]

theorem run_len (gs : List Gate) : ∀ w : List Bool, (run gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [run]
  | cons g gs ih =>
    intro w
    have h := ih (step w g)
    simp only [run, List.foldl_cons] at h ⊢
    rw [h]
    simp [step]
    omega

theorem step_getD (w : List Bool) (g : Gate) (i : ℕ) : (step w g).getD i false =
    if i < w.length then w.getD i false
    else if i = w.length then g.op.eval (g.inputs.map fun i => w.getD i false) else false := by
  unfold step
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · rw [List.getD_append_right _ _ _ _ (by omega), h2]
    simp
  · exact List.getD_eq_default _ _ (by simp; omega)

theorem ren (ρ : ℕ → ℕ) (gs : List Gate) : ∀ (w w' : List Bool) (m : ℕ), w.length = m →
    w'.length = m → (∀ i, i < m → ρ i < m) → (∀ i, m ≤ i → ρ i = i) →
    (∀ i, w'.getD (ρ i) false = w.getD i false) →
    ∀ i, ((gs.map (rg ρ)).foldl step w').getD (ρ i) false = (gs.foldl step w).getD i false := by
  induction gs with
  | nil => intro w w' m _ _ _ _ h i; simpa using h i
  | cons g gs ih =>
    intro w w' m hw hw' hlt hfix hrel
    simp only [List.map_cons, List.foldl_cons]
    apply ih (step w g) (step w' (rg ρ g)) (m + 1)
    · simp [step, hw]
    · simp [step, hw']
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact Nat.lt_succ_of_lt (hlt i h)
      · rw [h, hfix m le_rfl]; exact Nat.lt_succ_self m
    · intro i hi; exact hfix i (Nat.le_of_succ_le hi)
    · intro i
      have hv : (rg ρ g).op.eval ((rg ρ g).inputs.map fun i => w'.getD i false)
          = g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp only [rg, List.map_map]
        congr 1
        apply List.map_congr_left
        intro a _
        exact hrel a
      simp only [step, hv]
      rcases Nat.lt_or_ge i m with h | h
      · have h2 := hlt i h
        rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
        exact hrel i
      · rw [hfix i h]
        rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
          hw, hw']

theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (i : ℕ) (h : i < n) :
    (List.ofFn x).getD i false = x ⟨i, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]

def perm {n : ℕ} (f : Fin n → Fin n) (i : ℕ) : ℕ := if h : i < n then (f ⟨i, h⟩).val else i

theorem perm_lt {n : ℕ} (f : Fin n → Fin n) (i : ℕ) (h : i < n) : perm f i < n := by
  unfold perm
  rw [dif_pos h]
  exact (f ⟨i, h⟩).isLt

theorem perm_ge {n : ℕ} (f : Fin n → Fin n) (i : ℕ) (h : n ≤ i) : perm f i = i := by
  unfold perm
  rw [dif_neg (by omega)]

theorem tr {n : ℕ} (f : Fin n → Fin n) (C : Circuit) (x x' : Fin n → Bool)
    (h : ∀ i, x' (f i) = x i) (i : ℕ) :
    ((rc (perm f) C).wires (List.ofFn x')).getD (perm f i) false
      = (C.wires (List.ofFn x)).getD i false := by
  refine ren (perm f) C.gates (List.ofFn x) (List.ofFn x') n (by simp) (by simp) (perm_lt f)
    (perm_ge f) ?_ i
  intro k
  rcases Nat.lt_or_ge k n with h1 | h1
  · rw [getD_ofFn _ _ (perm_lt f k h1), getD_ofFn _ _ h1]
    have e : (⟨perm f k, perm_lt f k h1⟩ : Fin n) = f ⟨k, h1⟩ := by
      apply Fin.ext
      simp [perm, h1]
    rw [e, h]
  · rw [perm_ge f k h1, List.getD_eq_default _ _ (by simpa using h1),
      List.getD_eq_default _ _ (by simpa using h1)]

theorem gateAt_rc (ρ : ℕ → ℕ) (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    gateAt (rc ρ C) j = rg ρ (gateAt C j) := by
  unfold gateAt rc
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj, List.getElem_map]

theorem gf_aut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (φ : G ≃g G)
    (y : Fin n → Bool) : graphFun G ∅ (fun i => y (φ i)) = graphFun G ∅ y := by
  have e : (∃ u v, G.Adj u v ∧ y (φ u) = true ∧ y (φ v) = true)
      ↔ (∃ u v, G.Adj u v ∧ y u = true ∧ y v = true) := by
    constructor
    · rintro ⟨u, v, hadj, hu, hv⟩
      exact ⟨φ u, φ v, φ.map_rel_iff.mpr hadj, hu, hv⟩
    · rintro ⟨u, v, hadj, hu, hv⟩
      refine ⟨φ.symm u, φ.symm v, φ.symm.map_rel_iff.mpr hadj, ?_, ?_⟩
      · simpa using hu
      · simpa using hv
  unfold graphFun
  simp only [Finset.notMem_empty, false_and, exists_false, decide_false, Bool.false_or]
  exact decide_eq_decide.mpr e

theorem least_rc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (φ : G ≃g G)
    (C : Circuit) (hC : IsLeastAO G C) : IsLeastAO G (rc (perm φ) C) := by
  obtain ⟨⟨hao, hrb, h2⟩, hfun, hleast⟩ := hC
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro g hg
    simp only [rc, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    exact hao g0 hg0
  · intro j hj i hi
    have hj' : j < C.gates.length := by simpa [rc] using hj
    rw [gateAt_rc _ C j hj'] at hi
    simp only [rg, List.mem_map] at hi
    obtain ⟨a, ha, rfl⟩ := hi
    have h3 := hrb j hj' a ha
    rcases Nat.lt_or_ge a n with h4 | h4
    · have := perm_lt φ a h4; omega
    · rw [perm_ge φ a h4]; exact h3
  · intro g hg
    simp only [rc, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    simpa [rg] using h2 g0 hg0
  · funext y
    have h1 := tr φ C (fun i => y (φ i)) y (fun i => rfl) C.output
    have h2 : circuitFun n C (fun i => y (φ i)) = graphFun G ∅ (fun i => y (φ i)) := by rw [hfun]
    rw [gf_aut] at h2
    exact h1.trans h2
  · intro C' h1 h2
    have := hleast C' h1 h2
    simpa [rc, Circuit.size] using this


open PEqualNP.TopForm PEqualNP.EdgeOwnership
open PEqualNP.Outside.L_meta_18053.Board

abbrev RawClean (G : SimpleGraph Row) [DecidableRel G.Adj] : Prop :=
  ∀ (C : Circuit), IsLeastAO G C → ∀ j < C.gates.length,
    (gateAt C j).op = GateOp.and → ∀ p : Row, p.val ∈ (gateAt C j).inputs →
    ∀ q : Row, ¬G.Adj p q → gateVal 26 C j (pairInput p q) = false

abbrev MarkClean (G : SimpleGraph Row) [DecidableRel G.Adj] : Prop :=
  ∀ (C : Circuit), IsLeastAO G C → ∀ j < C.gates.length,
    (gateAt C j).op = GateOp.and → 0 ∈ (gateAt C j).inputs →
    ∀ q : Row, marked q → gateVal 26 C j (pairInput 0 q) = false

theorem exact_orbit (G : SimpleGraph Row) [DecidableRel G.Adj]
    (board : ∀ u v, G.Adj u v ↔ Rel u v) : MarkClean G ↔ RawClean G := by
  constructor
  · intro markedRule C least j hj hop p hp q hq
    obtain ⟨φ, h0, ht⟩ := orbit_cover G board p q hq
    have mapRaw : perm φ p.val = 0 := by simpa [perm,p.isLt] using congrArg Fin.val h0
    have dlen : j < (rc (perm φ) C).gates.length := by simpa [rc] using hj
    have dop : (gateAt (rc (perm φ) C) j).op = GateOp.and := by
      rw [gateAt_rc _ C j hj]
      exact hop
    have din : 0 ∈ (gateAt (rc (perm φ) C) j).inputs := by
      rw [gateAt_rc _ C j hj]
      change 0 ∈ (gateAt C j).inputs.map (perm φ)
      exact List.mem_map.mpr ⟨p.val, hp, mapRaw⟩
    have hm := markedRule _ (least_rc G φ C least) j dlen dop din (φ q) ht
    have h := tr φ C (pairInput p q) (pairInput (φ p) (φ q)) (by intro i; simp [pairInput]) (26 + j)
    rw [perm_ge φ (26+j) (by omega)] at h
    change gateVal 26 (rc (perm φ) C) j (pairInput (φ p) (φ q)) = gateVal 26 C j (pairInput p q) at h
    rw [h0] at h
    exact h.symm.trans hm
  · intro allG C least j hj hand hp q hq
    exact allG C least j hj hand 0 hp q (fun h => representative_false q hq ((board 0 q).mp h))

theorem posted_iff :
    (∀ (x1 : SimpleGraph (Fin (26 : ℕ))) [x2 : DecidableRel x1.Adj], (∀ (x3 x4 : Fin (26 : ℕ)), x1.Adj x3 x4 ↔ ∃ (x5 : Fin (13 : ℕ)) (x6 : Fin (13 : ℕ)), (x5 = x6 ∨ x5 = x6 + (1 : Fin (13 : ℕ)) ∨ x5 = x6 + (3 : Fin (13 : ℕ)) ∨ x5 = x6 + (9 : Fin (13 : ℕ))) ∧ (x3 = Fin.castAdd (13 : ℕ) x5 ∧ x4 = Fin.natAdd (13 : ℕ) x6 ∨ x4 = Fin.castAdd (13 : ℕ) x5 ∧ x3 = Fin.natAdd (13 : ℕ) x6)) → ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsLeastAO x1 x4 → ∀ x6 < x4.gates.length, (PEqualNP.MetaComplexity.NestedCover.gateAt x4 x6).op = PEqualNP.CircuitLowerBounds.GateOp.and → (0 : ℕ) ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt x4 x6).inputs → ∀ (x10 : Fin (26 : ℕ)), x10 = (0 : Fin (26 : ℕ)) ∨ x10 = (1 : Fin (26 : ℕ)) ∨ x10 = (14 : Fin (26 : ℕ)) → PEqualNP.EdgeOwnership.gateVal (26 : ℕ) x4 x6 (PEqualNP.EdgeOwnership.pairInput (0 : Fin (26 : ℕ)) x10) = Bool.false) ↔
    ∀ (G : SimpleGraph Row) [DecidableRel G.Adj], (∀ u v, G.Adj u v ↔ Rel u v) → RawClean G := by
  constructor
  · intro h G inst board
    exact (exact_orbit G board).mp (h G board)
  · intro h G inst board
    exact (exact_orbit G board).mpr (h G board)
end PEqualNP.Outside.L_meta_18053.Transport
