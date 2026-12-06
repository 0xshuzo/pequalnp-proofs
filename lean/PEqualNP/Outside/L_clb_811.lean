import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.CardEmbedding
import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_clb_811_aux.Halve

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

theorem len_foldl : ∀ (gs : List Gate) (w : List Bool), (gs.foldl stp w).length = w.length + gs.length
  | [], w => by simp
  | g :: gs, w => by
    rw [List.foldl_cons, len_foldl gs]; simp [stp]; omega

theorem getD_snoc_lt (w : List Bool) (v : Bool) (i : ℕ) (h : i < w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (w : List Bool) (v : Bool) :
    (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ge (w : List Bool) (i : ℕ) (h : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_foldl_lt : ∀ (gs : List Gate) (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl stp w).getD i false = w.getD i false
  | [], w, i, _ => rfl
  | g :: gs, w, i, h => by
    rw [List.foldl_cons, getD_foldl_lt gs (stp w g) i (by simp [stp]; omega)]
    exact getD_snoc_lt _ _ _ h

def MonoGate (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

def LeW (w1 w2 : List Bool) : Prop := ∀ i, w1.getD i false = true → w2.getD i false = true

theorem eval_mono (g : Gate) (hg : MonoGate g) (w1 w2 : List Bool) (h : LeW w1 w2) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) = true →
    g.op.eval (g.inputs.map fun i => w2.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval]
  · simp only [List.all_eq_true, List.mem_map]
    rintro H b ⟨i, hi, rfl⟩
    have := H _ ⟨i, hi, rfl⟩
    simpa using h i (by simpa using this)
  · simp only [List.any_eq_true, List.mem_map]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by simpa using h i (by simpa using hb)⟩

theorem foldl_mono : ∀ (gs : List Gate), (∀ g ∈ gs, MonoGate g) → ∀ (w1 w2 : List Bool),
    w1.length = w2.length → LeW w1 w2 → LeW (gs.foldl stp w1) (gs.foldl stp w2)
  | [], _, w1, w2, _, h => h
  | g :: gs, hm, w1, w2, hl, h => by
    simp only [List.foldl_cons]
    apply foldl_mono gs (fun g' hg' => hm g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [stp, hl])
    intro i hi
    simp only [stp] at hi ⊢
    rcases lt_trichotomy i w1.length with h1 | h1 | h1
    · rw [getD_snoc_lt _ _ _ h1] at hi; rw [getD_snoc_lt _ _ _ (hl ▸ h1)]; exact h i hi
    · subst h1; rw [getD_snoc_eq] at hi; rw [hl, getD_snoc_eq]
      exact eval_mono g (hm g (List.mem_cons_self ..)) w1 w2 h hi
    · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem leW_ofFn (n : ℕ) (x y : Fin n → Bool) (h : ∀ i : Fin n, x i = true → y i = true) :
    LeW (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases hin : i < n
  · simp [List.getD_eq_getElem?_getD, hin] at hi ⊢
    exact h ⟨i, hin⟩ hi
  · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem foldl_replace (pre post : List Gate) (g g' : Gate) (w : List Bool)
    (h : g'.op.eval (g'.inputs.map fun i => (pre.foldl stp w).getD i false) =
      g.op.eval (g.inputs.map fun i => (pre.foldl stp w).getD i false)) :
    (pre ++ g' :: post).foldl stp w = (pre ++ g :: post).foldl stp w := by
  simp only [List.foldl_append, List.foldl_cons, stp, h]

theorem exists_first {α : Type*} (p : α → Prop) [DecidablePred p] : ∀ (l : List α), (∃ a ∈ l, p a) →
    ∃ pre a post, l = pre ++ a :: post ∧ p a ∧ ∀ b ∈ pre, ¬ p b
  | [], ⟨a, ha, _⟩ => by simp at ha
  | c :: l, ⟨a, ha, hpa⟩ => by
    by_cases hc : p c
    · exact ⟨[], c, l, rfl, hc, by simp⟩
    · have : ∃ a ∈ l, p a := by
        rcases List.mem_cons.1 ha with rfl | h
        · exact absurd hpa hc
        · exact ⟨a, h, hpa⟩
      obtain ⟨pre, b, post, rfl, hb, hpre⟩ := exists_first p l this
      refine ⟨c :: pre, b, post, rfl, hb, ?_⟩
      intro d hd
      rcases List.mem_cons.1 hd with rfl | h
      · exact hc
      · exact hpre d h

def notCount (C : Circuit) : ℕ := (C.gates.filter (fun g => g.op.eval [true] = false)).length

def LeF {n : ℕ} (x y : Fin n → Bool) : Prop := ∀ i : Fin n, x i = true → y i = true

theorem not_val (g : Gate) (hg : g.op = GateOp.not) (W : List Bool) :
    g.op.eval (g.inputs.map fun i => W.getD i false) = !(W.getD (g.inputs.headD W.length) false) := by
  rw [hg]; simp only [GateOp.eval]
  cases g.inputs with
  | nil => simp
  | cons i l => simp

theorem split (n : ℕ) (C : Circuit) (hC : FanInTwo C) (hc : 0 < notCount C) :
    ∃ (Bv : (Fin n → Bool) → Bool) (C0 D : Circuit),
      (∀ x y : Fin n → Bool, LeF x y → Bv x = true → Bv y = true) ∧
      FanInTwo C0 ∧ C0.size = C.size ∧ notCount C0 + 1 = notCount C ∧
      (∀ x, Bv x = true → C0.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      FanInTwo D ∧ D.size = C.size + 1 ∧ notCount D + 1 = notCount C ∧
      (∀ x, Bv x = false → D.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      (∀ x, Bv x = true → D.eval (List.ofFn x) = true) := by
  classical
  have hex : ∃ g ∈ C.gates, g.op = GateOp.not := by
    unfold notCount at hc
    obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos hc
    rw [List.mem_filter] at hg
    refine ⟨g, hg.1, ?_⟩
    rcases hC g hg.1 with ⟨hop, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with h | h | h <;> simp [h, GateOp.eval] at hg ⊢
  obtain ⟨pre, g, post, hgs, hgn, hpre⟩ := exists_first (fun g : Gate => g.op = GateOp.not) _ hex
  have hpreM : ∀ b ∈ pre, MonoGate b := by
    intro b hb
    rcases hC b (by rw [hgs]; simp [hb]) with ⟨hop, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have := hpre b hb
    unfold MonoGate; tauto
  let m := n + pre.length
  let k := g.inputs.headD m
  let W : (Fin n → Bool) → List Bool := fun x => pre.foldl stp (List.ofFn x)
  have hWl : ∀ x, (W x).length = m := by intro x; simp [W, m, len_foldl]
  let Bv : (Fin n → Bool) → Bool := fun x => (W x).getD k false
  let g0 : Gate := ⟨GateOp.or, []⟩
  let g1 : Gate := ⟨GateOp.and, []⟩
  let C0 : Circuit := ⟨pre ++ g0 :: post, C.output⟩
  let C1 : Circuit := ⟨pre ++ g1 :: post, C.output⟩
  let gor : Gate := ⟨GateOp.or, (if k < m then [k] else []) ++ [C.output]⟩
  let D : Circuit := ⟨C1.gates ++ [gor], n + C.size⟩
  have hnv : ∀ x, g.op.eval (g.inputs.map fun i => (W x).getD i false) = !(Bv x) := by
    intro x; rw [not_val g hgn, hWl]
  have hcount : notCount C = notCount C0 + 1 := by
    simp [notCount, C0, g0, hgs, List.filter_append, List.filter_cons, hgn, GateOp.eval]; omega
  have hcount1 : notCount D = notCount C0 := by
    simp [notCount, C0, g0, D, C1, g1, gor, List.filter_append, List.filter_cons, GateOp.eval]
  have hC0w : ∀ x, Bv x = true → C0.wires (List.ofFn x) = C.wires (List.ofFn x) := by
    intro x hx
    rw [wires_eq, wires_eq, hgs]
    apply foldl_replace
    rw [hnv x, hx]; simp [g0, GateOp.eval]
  have hC1w : ∀ x, Bv x = false → C1.wires (List.ofFn x) = C.wires (List.ofFn x) := by
    intro x hx
    rw [wires_eq, wires_eq, hgs]
    apply foldl_replace
    rw [hnv x, hx]; simp [g1, GateOp.eval]
  have hC1l : ∀ x : Fin n → Bool, (C1.wires (List.ofFn x)).length = n + C.size := by
    intro x; rw [wires_eq, len_foldl]; simp [C1, Circuit.size, hgs]
  have hDe : ∀ x : Fin n → Bool, D.eval (List.ofFn x) = (Bv x || C1.eval (List.ofFn x)) := by
    intro x
    have hpref : k < m → (C1.wires (List.ofFn x)).getD k false = Bv x := by
      intro hk
      rw [wires_eq]
      simp only [C1, List.foldl_append]
      exact getD_foldl_lt _ _ _ (by rw [hWl]; exact hk)
    have hB : ¬ k < m → Bv x = false := fun hk => getD_ge _ _ (by rw [hWl]; omega)
    unfold Circuit.eval
    rw [wires_eq]
    simp only [D, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← wires_eq]
    have := getD_snoc_eq (C1.wires (List.ofFn x))
      (gor.op.eval (gor.inputs.map fun i => (C1.wires (List.ofFn x)).getD i false))
    rw [hC1l] at this
    simp only [stp]
    rw [this]
    simp only [gor, GateOp.eval]
    by_cases hk : k < m
    · simp only [hk, ite_true, List.singleton_append, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false]
      rw [hpref hk]
    · simp only [hk, ite_false, List.nil_append, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false]
      rw [hB hk]; rfl
  refine ⟨Bv, C0, D, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy hx
    exact foldl_mono pre hpreM _ _ (by simp) (leW_ofFn n x y hxy) k hx
  · intro b hb
    simp only [C0, List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · exact hC b (by rw [hgs]; simp [hb])
    · simp [g0]
    · exact hC b (by rw [hgs]; simp [hb])
  · simp [C0, Circuit.size, hgs]
  · omega
  · intro x hx; unfold Circuit.eval; rw [hC0w x hx]
  · intro b hb
    simp only [D, C1, List.mem_append, List.mem_cons, List.mem_singleton] at hb
    rcases hb with (hb | rfl | hb) | hb
    · exact hC b (by rw [hgs]; simp [hb])
    · simp [g1]
    · exact hC b (by rw [hgs]; simp [hb])
    · simp at hb; subst hb
      refine ⟨by simp [gor], ?_⟩
      simp only [gor, List.length_append]; split_ifs <;> simp
  · simp [D, C1, Circuit.size, hgs]; omega
  · omega
  · intro x hx; rw [hDe, hx]; unfold Circuit.eval; rw [hC1w x hx]; rfl
  · intro x hx; rw [hDe, hx]; rfl

theorem mono2_of (C : Circuit) (hC : FanInTwo C) (h0 : notCount C = 0) : Monotone2 C := by
  intro g hg
  refine ⟨?_, (hC g hg).2⟩
  have hop := (hC g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
  rcases hop with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    unfold notCount at h0
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
    exact h0 g hg (by simp [h, GateOp.eval])

end PEqualNP.Outside.L_clb_811_aux.Halve

namespace PEqualNP.Outside.L_clb_811_aux.Graph

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def row (n : ℕ) : ℕ := n * (n - 1) / 2

theorem row_mono : Monotone row := by
  intro a b h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem row_succ (n : ℕ) : row (n + 1) = row n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold row
    rw [show n.succ + 1 - 1 = n.succ by omega, Nat.succ_sub_one]
    change ((n + 1 + 1) * (n + 1)) / 2 = ((n + 1) * n) / 2 + (n + 1)
    rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring]
    omega

def edge {n : ℕ} (a b : Fin n) (hab : a < b) : Fin (row n) :=
  ⟨row b.val + a.val, by
    have h₁ : b.val + 1 ≤ n := b.isLt
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hab _) h₂⟩

theorem edge_inj {n : ℕ} {a b c d : Fin n} {hab : a < b} {hcd : c < d}
    (h : edge a b hab = edge c d hcd) : a = c ∧ b = d := by
  have e : row b.val + a.val = row d.val + c.val := congrArg Fin.val h
  have sep : ∀ {i j k : Fin n}, i < j → j < k → row j.val + i.val < row k.val := by
    intro i j k hij hjk
    have h₁ : j.val + 1 ≤ k.val := hjk
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hij _) h₂
  have hbd : b = d := by
    rcases lt_trichotomy b d with hb | hb | hb
    · have := sep hab hb
      omega
    · exact hb
    · have := sep hcd hb
      omega
  subst d
  exact ⟨Fin.ext (by omega), rfl⟩

def Clique (n k : ℕ) (x : Fin (row n) → Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ hab : a < b, x (edge a b hab) = true

theorem clique_iff {n k : ℕ} (x : Fin (row n) → Bool) :
    Clique n k x ↔ (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S,
      (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  constructor <;> rintro ⟨S, hS, h⟩ <;> refine ⟨S, hS, ?_⟩ <;> intro a ha b hb hab
  · change (List.ofFn x).getD (edge a b hab).val false = true
    simpa using h a ha b hb hab
  · have h' := h a ha b hb hab
    change (List.ofFn x).getD (edge a b hab).val false = true at h'
    simpa using h'

theorem clique_mono {n k : ℕ} {x y : Fin (row n) → Bool} (h : ∀ i, x i = true → y i = true) :
    Clique n k x → Clique n k y := by
  rintro ⟨S, hS, hed⟩
  exact ⟨S, hS, fun a ha b hb hab => h _ (hed a ha b hb hab)⟩

theorem clique_empty {n k : ℕ} (hk : 2 ≤ k) : ¬ Clique n k (fun _ => false) := by
  rintro ⟨S, hS, hed⟩
  have hcard : 1 < S.card := by omega
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hcard
  rcases lt_or_gt_of_ne hne with h | h
  · exact Bool.noConfusion (hed a ha b hb h)
  · exact Bool.noConfusion (hed b hb a ha h)

open PEqualNP.Outside.L_clb_811_aux.Halve in
theorem restrictCircuit {n m : ℕ} (C : Circuit) (hC : Monotone2 C)
    (f : Fin n → Sum Bool (Fin m)) :
    ∃ Q : Circuit, Monotone2 Q ∧ Q.size ≤ C.size + 2 ∧
      ∀ y : Fin m → Bool,
        Q.eval (List.ofFn y) = C.eval (List.ofFn (fun i => (f i).elim id y)) := by
  let ren (i : ℕ) : ℕ :=
    if h : i < n then
      (f ⟨i, h⟩).elim (fun b => if b then m else m + 1) Fin.val
    else m + 2 + (i - n)
  let gate (g : Gate) : Gate := ⟨g.op, g.inputs.map ren⟩
  let gt : Gate := ⟨GateOp.and, []⟩
  let gf : Gate := ⟨GateOp.or, []⟩
  refine ⟨⟨gt :: gf :: C.gates.map gate, ren C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ gt :: gf :: C.gates.map gate at hg
    simp only [List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | rfl | ⟨a, ha, rfl⟩
    · simp [gt]
    · simp [gf]
    · simpa [gate] using hC a ha
  · change (gt :: gf :: C.gates.map gate).length ≤ C.gates.length + 2
    simp
  · intro y
    have replay : ∀ (gs : List Gate) (u w : List Bool),
        n ≤ w.length → u.length + n = w.length + (m + 2) →
        (∀ i, u.getD (ren i) false = w.getD i false) →
        ∀ i, ((gs.map gate).foldl stp u).getD (ren i) false =
          (gs.foldl stp w).getD i false := by
      intro gs
      induction gs with
      | nil => intro u w _ _ h i; exact h i
      | cons g gs ih =>
        intro u w hw hlen h i
        let b := g.op.eval (g.inputs.map fun j => w.getD j false)
        have hmap : (gate g).inputs.map (fun j => u.getD j false) =
            g.inputs.map (fun j => w.getD j false) := by
          change (g.inputs.map ren).map (fun j => u.getD j false) = _
          rw [List.map_map]
          exact congrArg (fun k : ℕ → Bool => g.inputs.map k) (funext h)
        have hstep : stp u (gate g) = u ++ [b] := by
          change u ++ [g.op.eval ((gate g).inputs.map fun j => u.getD j false)] = _
          rw [hmap]
        simp only [List.map_cons, List.foldl_cons, hstep]
        change ((gs.map gate).foldl stp (u ++ [b])).getD (ren i) false =
          (gs.foldl stp (w ++ [b])).getD i false
        apply ih (u ++ [b]) (w ++ [b])
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton]; omega
        · intro j
          have hren : j < n → ren j < m + 2 := by
            intro hj
            simp only [ren, dif_pos hj]
            cases f ⟨j, hj⟩ with
            | inl a => cases a <;> simp <;> omega
            | inr a => exact Nat.lt_trans a.isLt (by omega)
          have hshift : n ≤ j → ren j + n = m + 2 + j := by
            intro hj
            simp only [ren, dif_neg (Nat.not_lt_of_ge hj)]
            omega
          by_cases hj : j < w.length
          · have hu : ren j < u.length := by
              by_cases hn : j < n
              · have := hren hn
                omega
              · have := hshift (by omega)
                omega
            rw [getD_snoc_lt _ _ _ hu, getD_snoc_lt _ _ _ hj, h]
          · have hs := hshift (by omega)
            by_cases he : j = w.length
            · have hu : ren j = u.length := by omega
              rw [hu, he, getD_snoc_eq, getD_snoc_eq]
            · have hu : (u ++ [b]).length ≤ ren j := by
                simp only [List.length_append, List.length_singleton]; omega
              have hw' : (w ++ [b]).length ≤ j := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [getD_ge _ _ hu, getD_ge _ _ hw']
    have base : ∀ i,
        (((List.ofFn y) ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y)).getD i false := by
      intro i
      let u := List.ofFn y
      let w := List.ofFn (fun j => (f j).elim id y)
      have hu : u.length = m := List.length_ofFn
      have hw : w.length = n := List.length_ofFn
      change ((u ++ [true]) ++ [false]).getD (ren i) false = w.getD i false
      by_cases hi : i < n
      · have hi' : i < w.length := by omega
        rw [List.getD_eq_getElem _ _ hi']
        change ((u ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y))[i]'hi'
        rw [List.getElem_ofFn]
        simp only [ren, dif_pos hi]
        cases hf : f ⟨i, hi⟩ with
        | inl a =>
          cases a with
          | false =>
            change ((u ++ [true]) ++ [false]).getD (m + 1) false = false
            have hl : (u ++ [true]).length = m + 1 := by simp [hu]
            rw [← hl, getD_snoc_eq]
          | true =>
            change ((u ++ [true]) ++ [false]).getD m false = true
            have hl : m < (u ++ [true]).length := by simp [hu]
            rw [getD_snoc_lt _ _ _ hl, ← hu, getD_snoc_eq]
        | inr a =>
          change ((u ++ [true]) ++ [false]).getD a.val false = y a
          have ha : a.val < u.length := by rw [hu]; exact a.isLt
          have ha' : a.val < (u ++ [true]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [getD_snoc_lt _ _ _ ha', getD_snoc_lt _ _ _ ha, List.getD_eq_getElem _ _ ha]
          change (List.ofFn y)[a.val]'ha = y a
          rw [List.getElem_ofFn]
      · simp only [ren, dif_neg hi]
        rw [getD_ge w i (by omega), getD_ge _ _ (by simp [hu] <;> omega)]
    change (((gt :: gf :: C.gates.map gate).foldl stp (List.ofFn y))).getD
      (ren C.output) false =
      (C.gates.foldl stp (List.ofFn (fun i => (f i).elim id y))).getD C.output false
    change ((C.gates.map gate).foldl stp ((List.ofFn y ++ [true]) ++ [false])).getD
      (ren C.output) false = _
    exact replay C.gates _ _ (by simp) (by simp <;> omega) base C.output

end PEqualNP.Outside.L_clb_811_aux.Graph

namespace PEqualNP.Outside.L_clb_811_aux.Count

private theorem castMod {a b n : ℕ} (h : a % n = b % n) :
    (a : ZMod n) = (b : ZMod n) := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).2
  exact h

private theorem finCastInj {n : ℕ} {a b : Fin n}
    (h : (a.val : ZMod n) = (b.val : ZMod n)) : a = b := by
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).1 h
  change a.val % n = b.val % n at hm
  apply Fin.ext
  simpa only [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hm

private theorem smallCoprime {d n : ℕ} (hd : 0 < d)
    (hlt : d < n.minFac) : Nat.Coprime d n := by
  change d.gcd n = 1
  have hpos : 0 < d.gcd n := by
    first
    | exact Nat.gcd_pos_of_pos_left n hd
    | exact?
  have hle : d.gcd n ≤ d :=
    Nat.le_of_dvd hd (Nat.gcd_dvd_left d n)
  by_contra h
  have htwo : 2 ≤ d.gcd n := by omega
  have hmin : n.minFac ≤ d.gcd n :=
    Nat.minFac_le_of_dvd htwo (Nat.gcd_dvd_right d n)
  omega

abbrev value {n : ℕ} (l : Fin n × Fin n) (x : ℕ) : ℕ :=
  (l.1.val + l.2.val * x) % n

private theorem orderedLines {n x y : ℕ} (hn : 2 ≤ n)
    (hxy : x < y) (hy : y < n.minFac)
    {a b : Fin n × Fin n}
    (hxv : value a x = value b x) (hyv : value a y = value b y) :
    a = b := by
  letI : NeZero n := ⟨by omega⟩
  have hd : 0 < y - x := by omega
  have hlt : y - x < n.minFac := by omega
  have hcop := smallCoprime hd hlt
  have hunit : IsUnit ((y - x : ℕ) : ZMod n) := by
    first
    | exact ⟨ZMod.unitOfCoprime (y - x) hcop, by simp⟩
    | exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  obtain ⟨u, hu⟩ := hunit
  have h₁ := castMod (n := n) (a := a.1.val + a.2.val * x)
    (b := b.1.val + b.2.val * x) hxv
  have h₂ := castMod (n := n) (a := a.1.val + a.2.val * y)
    (b := b.1.val + b.2.val * y) hyv
  push_cast at h₁ h₂
  have hsum : x + (y - x) = y := by omega
  have hz := congrArg (fun t : ℕ => (t : ZMod n)) hsum
  change ((x + (y - x) : ℕ) : ZMod n) = (y : ZMod n) at hz
  rw [Nat.cast_add] at hz
  rw [← hz] at h₂
  have hmul : (a.2.val : ZMod n) * (u : ZMod n) =
      (b.2.val : ZMod n) * (u : ZMod n) := by
    rw [hu]
    linear_combination h₂ - h₁
  have hs : (a.2.val : ZMod n) = (b.2.val : ZMod n) := by
    have he := congrArg (fun z : ZMod n => z * (↑u⁻¹ : ZMod n)) hmul
    simpa [mul_assoc] using he
  have hi : (a.1.val : ZMod n) = (b.1.val : ZMod n) := by
    rw [hs] at h₁
    exact add_right_cancel h₁
  exact Prod.ext (finCastInj hi) (finCastInj hs)

theorem linesEq {q n : ℕ} (hn : 2 ≤ n) (hq : q ≤ n.minFac)
    {x y : Fin q} (hne : x ≠ y) {a b : Fin n × Fin n}
    (hx : value a x.val = value b x.val)
    (hy : value a y.val = value b y.val) : a = b := by
  have hv : x.val ≠ y.val := fun he => hne (Fin.ext he)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · exact orderedLines hn hlt (lt_of_lt_of_le y.isLt hq) hx hy
  · exact orderedLines hn hgt (lt_of_lt_of_le x.isLt hq) hy hx

private theorem chooseStep (t : ℕ) :
    (t + 1).choose 2 = t.choose 2 + t := by
  simpa [Nat.add_comm] using (Nat.choose_succ_succ t 1)

private theorem oneFactor (c : ℕ) (hc : 1 ≤ c) (t : ℕ) :
    (c - t) * c ^ t ≤ c * (c - 1) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : t + 1 ≤ c
    · have hd : c - (t + 1) + 1 = c - t := by omega
      have he : c - 1 + 1 = c := by omega
      have hle : c - (t + 1) ≤ c - 1 := by omega
      have hm : (c - (t + 1)) * c ≤ (c - t) * (c - 1) := by
        have h₁ := congrArg (fun z : ℕ => (c - (t + 1)) * z) he
        have h₂ := congrArg (fun z : ℕ => z * (c - 1)) hd
        nlinarith only [h₁, h₂, hle]
      calc
        (c - (t + 1)) * c ^ (t + 1) =
            ((c - (t + 1)) * c) * c ^ t := by rw [pow_succ]; ring
        _ ≤ ((c - t) * (c - 1)) * c ^ t := Nat.mul_le_mul_right _ hm
        _ = ((c - t) * c ^ t) * (c - 1) := by ring
        _ ≤ c * (c - 1) ^ (t + 1) := by
          simpa only [pow_succ, Nat.mul_assoc] using
            (Nat.mul_le_mul_right (c - 1) ih)
    · have hz : c - (t + 1) = 0 := by omega
      simp only [Nat.succ_eq_add_one, hz, zero_mul, Nat.zero_le]

private theorem distinctBound (c : ℕ) (hc : 1 ≤ c) (t : ℕ) :
    c.descFactorial t * c ^ (t.choose 2) ≤
      (c - 1) ^ (t.choose 2) * c ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      c.descFactorial (t + 1) * c ^ ((t + 1).choose 2) =
          (c.descFactorial t * c ^ (t.choose 2)) * ((c - t) * c ^ t) := by
            rw [Nat.descFactorial_succ, chooseStep, pow_add]
            ring
      _ ≤ ((c - 1) ^ (t.choose 2) * c ^ t) * (c * (c - 1) ^ t) :=
        Nat.mul_le_mul ih (oneFactor c hc t)
      _ = (c - 1) ^ ((t + 1).choose 2) * c ^ (t + 1) := by
        rw [chooseStep, pow_add, pow_succ]
        ring

private theorem lineBound (c m s : ℕ) (hc : 1 ≤ c) (hs : s ≤ m) :
    (c.descFactorial s * c ^ (m - s)) * c ^ (s.choose 2) ≤
      (c - 1) ^ (s.choose 2) * c ^ m := by
  have he : s + (m - s) = m := by omega
  calc
    (c.descFactorial s * c ^ (m - s)) * c ^ (s.choose 2) =
        (c.descFactorial s * c ^ (s.choose 2)) * c ^ (m - s) := by ring
    _ ≤ ((c - 1) ^ (s.choose 2) * c ^ s) * c ^ (m - s) :=
      Nat.mul_le_mul_right _ (distinctBound c hc s)
    _ = (c - 1) ^ (s.choose 2) * c ^ m := by
      rw [Nat.mul_assoc, ← pow_add, he]

private theorem powerProduct {I : Type*} (T : Finset I) (a : ℕ)
    (e : I → ℕ) : (∏ i ∈ T, a ^ e i) = a ^ (∑ i ∈ T, e i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih => simp [hi, ih, pow_add]

private theorem pairMass {L X : Type*} [Fintype L] [DecidableEq X]
    (A : L → Finset X) (S : Finset X)
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃! l : L, x ∈ A l ∧ y ∈ A l) :
    (∑ l : L, ((S.filter (fun x => x ∈ A l)).card).choose 2) =
      S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hold := ih (fun y hy z hz hne =>
      hp y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz) hne)
    have hone (y : X) (hy : y ∈ S) :
        (∑ l : L, if x ∈ A l ∧ y ∈ A l then 1 else 0) = (1 : ℕ) := by
      have hne : x ≠ y := by
        intro he
        exact hx (he.symm ▸ hy)
      obtain ⟨l, hl, hu⟩ := hp x (Finset.mem_insert_self x S)
        y (Finset.mem_insert_of_mem hy) hne
      rw [Finset.sum_eq_single l]
      · simp [hl]
      · intro j hj hjl
        exact if_neg (fun h => hjl (hu j h))
      · intro hl'
        exact (hl' (Finset.mem_univ l)).elim
    have hcross :
        (∑ l : L, ∑ y ∈ S, if x ∈ A l ∧ y ∈ A l then 1 else 0) =
          S.card := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ _y ∈ S, (1 : ℕ) := Finset.sum_congr rfl hone
        _ = S.card := by simp
    have hstep (l : L) :
        (((insert x S).filter (fun y => y ∈ A l)).card).choose 2 =
          ((S.filter (fun y => y ∈ A l)).card).choose 2 +
          ∑ y ∈ S, (if x ∈ A l ∧ y ∈ A l then 1 else 0 : ℕ) := by
      by_cases hl : x ∈ A l
      · have hnot : x ∉ S.filter (fun y => y ∈ A l) := by simp [hx]
        have hcard : (S.filter (fun y => y ∈ A l)).card =
            ∑ y ∈ S, (if y ∈ A l then 1 else 0 : ℕ) := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        simp [Finset.filter_insert, hl, hnot, chooseStep, ← hcard]
      · simp [Finset.filter_insert, hl]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, hold, hcross]
    simp [hx, chooseStep]

set_option maxHeartbeats 1600000 in
private theorem fixedCount {L X : Type*} [Fintype L] [Fintype X]
    [DecidableEq X] (c : ℕ) (hc : 1 ≤ c)
    (S : Finset X) (A : L → Finset X)
    (hu : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ a b : L,
      x ∈ A a → y ∈ A a → x ∈ A b → y ∈ A b → a = b)
    (G : Finset (L → X → Fin c))
    (hg : ∀ g ∈ G, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ l : L, x ∈ A l ∧ y ∈ A l ∧ g l x ≠ g l y) :
    G.card * c ^ (S.card.choose 2) ≤
      (c - 1) ^ (S.card.choose 2) * (c ^ Fintype.card X) ^ Fintype.card L := by
  classical
  by_cases hG : G.Nonempty
  · obtain ⟨g₀, hg₀⟩ := hG
    let B (l : L) := S.filter (fun x => x ∈ A l)
    let C (l : L) := (Finset.univ : Finset X) \ B l
    let e (l : L) := (B l).card.choose 2
    let m (l : L) := c.descFactorial (B l).card * c ^ (Fintype.card X - (B l).card)
    have he : (∑ l : L, e l) = S.card.choose 2 := by
      apply pairMass A S
      intro x hx y hy hne
      obtain ⟨l, hlx, hly, hcol⟩ := hg g₀ hg₀ x hx y hy hne
      exact ⟨l, ⟨hlx, hly⟩, fun j hj =>
        hu x hx y hy hne j l hj.1 hj.2 hlx hly⟩
    have hinj {g : L → X → Fin c} (hmem : g ∈ G) (l : L) :
        Set.InjOn (g l) (↑(B l) : Set X) := by
      intro x hx y hy hsame
      obtain ⟨hxs, hxa⟩ := Finset.mem_filter.mp (show x ∈ B l from hx)
      obtain ⟨hys, hya⟩ := Finset.mem_filter.mp (show y ∈ B l from hy)
      by_contra hne
      obtain ⟨j, hjx, hjy, hjc⟩ := hg g hmem x hxs y hys hne
      have hj : j = l := hu x hxs y hys hne j l hjx hjy hxa hya
      subst j
      exact hjc hsame
    let Code := (l : L) → ((↥(B l) ↪ Fin c) × (↥(C l) → Fin c))
    let pack : ↥G → Code := fun g l =>
      (⟨fun x => g.val l x.val, fun x y h =>
        Subtype.ext (hinj g.property l x.property y.property h)⟩,
       fun x => g.val l x.val)
    have hpack : Function.Injective pack := by
      intro g f h
      apply Subtype.ext
      funext l x
      by_cases hx : x ∈ B l
      · exact congrArg (fun z : Code => (z l).1 ⟨x, hx⟩) h
      · have hc' : x ∈ C l := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        exact congrArg (fun z : Code => (z l).2 ⟨x, hc'⟩) h
    have hcount : G.card ≤ ∏ l : L, m l := by
      calc
        G.card = Fintype.card ↥G := (Fintype.card_coe G).symm
        _ ≤ Fintype.card Code := Fintype.card_le_of_injective pack hpack
        _ = ∏ l : L, m l := by
          dsimp only [Code]
          rw [Fintype.card_pi]
          apply Finset.prod_congr rfl
          intro l hl
          have hc' : (C l).card = Fintype.card X - (B l).card := by
            dsimp only [C]
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          have hem : Fintype.card (↥(B l) ↪ Fin c) =
              (Fintype.card (Fin c)).descFactorial (Fintype.card ↥(B l)) := by
            first
            | apply Fintype.card_embedding_eq
            | exact?
          simp only [Fintype.card_prod, hem, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe, hc', m]
    calc
      G.card * c ^ (S.card.choose 2) ≤ (∏ l : L, m l) * c ^ (S.card.choose 2) :=
        Nat.mul_le_mul_right _ hcount
      _ = ∏ l : L, (m l * c ^ e l) := by
        conv_rhs => rw [Finset.prod_mul_distrib]
        rw [powerProduct Finset.univ c e, he]
      _ ≤ ∏ l : L, ((c - 1) ^ e l * c ^ Fintype.card X) := by
        apply Finset.prod_le_prod'
        intro l hl
        exact lineBound c (Fintype.card X) (B l).card hc (Finset.card_le_univ _)
      _ = (c - 1) ^ (S.card.choose 2) * (c ^ Fintype.card X) ^ Fintype.card L := by
        rw [Finset.prod_mul_distrib, powerProduct Finset.univ (c - 1) e, he]
        simp
  · have hz : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG
    simp [hz]

set_option maxHeartbeats 2400000 in
theorem countAll (q n k c : ℕ) (hn : 2 ≤ n) (hq : q ≤ n.minFac)
    (hc : 1 ≤ c) (bad : Finset (Fin n × Fin n → Fin q → Fin c))
    (hb : ∀ g ∈ bad, ∃ K : Finset (Fin q × Fin n), K.card = k ∧
      ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ∃ l : Fin n × Fin n,
        u.2.val = value l u.1.val ∧ v.2.val = value l v.1.val ∧
        g l u.1 ≠ g l v.1) :
    bad.card * c ^ (k.choose 2) ≤
      q.choose k * n ^ k * (c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n) := by
  classical
  let D := (Finset.univ : Finset (Fin q)).powersetCard k
  let W := Σ s : ↥D, (↥s.val → Fin n)
  let row (w : W) (x : Fin q) : Fin n :=
    if hx : x ∈ w.1.val then w.2 ⟨x, hx⟩ else ⟨0, by omega⟩
  let A (w : W) (l : Fin n × Fin n) : Finset (Fin q) :=
    Finset.univ.filter (fun x => (row w x).val = value l x.val)
  let G (w : W) : Finset (Fin n × Fin n → Fin q → Fin c) :=
    Finset.univ.filter (fun g => ∀ x ∈ w.1.val, ∀ y ∈ w.1.val, x ≠ y →
      ∃ l : Fin n × Fin n, x ∈ A w l ∧ y ∈ A w l ∧ g l x ≠ g l y)
  have hsize (s : ↥D) : s.val.card = k :=
    (Finset.mem_powersetCard.mp s.property).2
  have hwcard : Fintype.card W = q.choose k * n ^ k := by
    dsimp only [W]
    rw [Fintype.card_sigma]
    calc
      _ = ∑ _s : ↥D, n ^ k := by
        apply Finset.sum_congr rfl
        intro s hs
        simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hsize]
      _ = q.choose k * n ^ k := by simp [D, Finset.card_powersetCard]
  have hfixed (w : W) :
      (G w).card * c ^ (k.choose 2) ≤
        (c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n) := by
    have hu : ∀ x ∈ w.1.val, ∀ y ∈ w.1.val, x ≠ y → ∀ a b : Fin n × Fin n,
        x ∈ A w a → y ∈ A w a → x ∈ A w b → y ∈ A w b → a = b := by
      intro x hx y hy hne a b hxa hya hxb hyb
      have ha₁ := (Finset.mem_filter.mp hxa).2
      have ha₂ := (Finset.mem_filter.mp hya).2
      have hb₁ := (Finset.mem_filter.mp hxb).2
      have hb₂ := (Finset.mem_filter.mp hyb).2
      exact linesEq hn hq hne (ha₁.symm.trans hb₁) (ha₂.symm.trans hb₂)
    have hh := fixedCount c hc w.1.val (A w) hu (G w)
      (fun g hg => (Finset.mem_filter.mp hg).2)
    simpa only [hsize, Fintype.card_prod, Fintype.card_fin] using hh
  have hcover : bad ⊆ Finset.univ.biUnion G := by
    intro g hgb
    obtain ⟨K, hk, hK⟩ := hb g hgb
    let S : Finset (Fin q) := K.image Prod.fst
    have hi : Set.InjOn Prod.fst (↑K : Set (Fin q × Fin n)) := by
      intro u hu v hv he
      by_contra hne
      obtain ⟨l, hlu, hlv, hcol⟩ := hK u hu v hv hne
      exact hcol (congrArg (g l) he)
    have hsc : S.card = k := (Finset.card_image_of_injOn hi).trans hk
    have hs : S ∈ D := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hsc⟩
    have hrow (i : ↥S) : ∃ v : Fin n, (i.val, v) ∈ K := by
      obtain ⟨p, hp, he⟩ := Finset.mem_image.mp i.property
      obtain ⟨x, v⟩ := p
      change x = i.val at he
      exact ⟨v, he ▸ hp⟩
    let r (i : ↥S) := Classical.choose (hrow i)
    have hr (i : ↥S) : (i.val, r i) ∈ K := Classical.choose_spec (hrow i)
    let w : W := ⟨⟨S, hs⟩, r⟩
    have hval (x : Fin q) (hx : x ∈ S) : row w x = r ⟨x, hx⟩ := by
      simp [row, w, hx]
    apply Finset.mem_biUnion.mpr
    refine ⟨w, Finset.mem_univ w, Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩⟩
    intro x hx y hy hne
    have hpne : (x, r ⟨x, hx⟩) ≠ (y, r ⟨y, hy⟩) :=
      fun he => hne (congrArg Prod.fst he)
    obtain ⟨l, hlx, hly, hlc⟩ := hK _ (hr ⟨x, hx⟩) _ (hr ⟨y, hy⟩) hpne
    refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, hlc⟩
    · change (row w x).val = value l x.val
      rw [hval x hx]
      exact hlx
    · change (row w y).val = value l y.val
      rw [hval y hy]
      exact hly
  have htotal : bad.card ≤ ∑ w : W, (G w).card := by
    apply (Finset.card_le_card hcover).trans
    apply Finset.card_biUnion_le
  calc
    bad.card * c ^ (k.choose 2) ≤ (∑ w : W, (G w).card) * c ^ (k.choose 2) :=
      Nat.mul_le_mul_right _ htotal
    _ = ∑ w : W, (G w).card * c ^ (k.choose 2) := by rw [Finset.sum_mul]
    _ ≤ ∑ _w : W, ((c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n)) :=
      Finset.sum_le_sum (fun w hw => hfixed w)
    _ = q.choose k * n ^ k * (c - 1) ^ (k.choose 2) * (c ^ q) ^ (n * n) := by
      simp [hwcard, Nat.mul_assoc]

end PEqualNP.Outside.L_clb_811_aux.Count

namespace PEqualNP.Outside.L_clb_811_aux

theorem Count :
∀ q q' k c : ℕ, 2 ≤ q' → q ≤ Nat.minFac q' → 1 ≤ c →
  (Finset.univ.filter (fun ω : Fin q' × Fin q' → Fin q → Fin c =>
    ∃ K : Finset (Fin q × Fin q'), K.card = k ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v →
      ∃ ab : Fin q' × Fin q',
        (u.2 : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (u.1 : ℕ)) % q' ∧
        (v.2 : ℕ) = ((ab.1 : ℕ) + (ab.2 : ℕ) * (v.1 : ℕ)) % q' ∧
        ω ab u.1 ≠ ω ab v.1)).card * c ^ (k * (k - 1) / 2) ≤
    q.choose k * q' ^ k * (c - 1) ^ (k * (k - 1) / 2) * (c ^ q) ^ (q' * q') := by
  classical
  intro q q' k c hn hq hc
  rw [← Nat.choose_two_right]
  apply PEqualNP.Outside.L_clb_811_aux.Count.countAll q q' k c hn hq hc
  intro g hg
  exact (Finset.mem_filter.mp hg).2

end PEqualNP.Outside.L_clb_811_aux

namespace PEqualNP.Outside.L_clb_811_aux.CountSmall_aux

private theorem binomFirst (b n : ℕ) :
    b ^ (n+1) + (n+1) * b ^ n ≤ (b+1) ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (b+1)]
    calc
      b ^ (n+1+1) + (n+1+1) * b ^ (n+1)
 ≤ (b ^ (n+1) + (n+1) * b ^ n) * (b+1) := by
            rw [pow_succ b (n+1), pow_succ b n]
            calc
              _ ≤ b ^ n * b * b + (n+1+1) * (b ^ n * b) + (n+1) * b ^ n := by omega
              _ = _ := by ring
      _ ≤ (b+1) ^ (n+1) * (b+1) := Nat.mul_le_mul_right _ ih

theorem strictStep (b : ℕ) (hb : 0 < b) : 2 * b ^ (b+1) < (b+1) ^ (b+1) := by
  have hh := binomFirst b b
  have hp : 0 < b ^ b := pow_pos hb _
  rw [pow_succ b b] at hh ⊢
  nlinarith

end PEqualNP.Outside.L_clb_811_aux.CountSmall_aux

namespace PEqualNP.Outside.L_clb_811_aux

theorem CountSmall :
    ∀ q q' k c : ℕ, 1 ≤ c →
  2 * c * (k * (Nat.log 2 (q * q') + 1) + 3) ≤ k * (k - 1) →
  8 * (q.choose k * q' ^ k * (c - 1) ^ (k * (k - 1) / 2)) < c ^ (k * (k - 1) / 2) := by
  intro q q' k c hc hs
  let a := k * (Nat.log 2 (q*q') + 1) + 3
  let e := k * (k - 1) / 2
  have he : c * a ≤ e := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    simpa [a, mul_assoc, mul_left_comm, mul_comm] using hs
  have ha : 0 < a := by dsimp [a]; omega
  have hep : 0 < e := lt_of_lt_of_le (Nat.mul_pos hc ha) he
  have hcount : 8 * (q.choose k * q' ^ k) ≤ 2 ^ a := by
    calc
      8 * (q.choose k * q' ^ k) ≤ 8 * (q ^ k * q' ^ k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))
      _ = 8 * (q * q') ^ k := by rw [mul_pow]
      _ ≤ 8 * (2 ^ (Nat.log 2 (q * q') + 1)) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _)
      _ = 2 ^ a := by rw [← pow_mul, mul_comm (Nat.log 2 (q*q') + 1), pow_add, mul_comm]; rfl
  change 8 * (q.choose k * q' ^ k * (c - 1) ^ e) < c ^ e
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
  change 8 * (q.choose k * q' ^ k * b ^ e) < (b+1) ^ e
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [Nat.zero_pow hep]
  change (b + 1) * a ≤ e at he
  let r := e - (b+1) * a
  have hsplit : e = (b+1) * a + r := by dsimp [r]; omega
  have hpow (x : ℕ) : x ^ e = (x ^ (b+1)) ^ a * x ^ r := by
    calc
      x ^ e = x ^ ((b+1)*a+r) := congrArg (x ^ ·) hsplit
      _ = _ := by rw [pow_add x ((b+1)*a) r, pow_mul x (b+1) a]
  have hstep := PEqualNP.Outside.L_clb_811_aux.CountSmall_aux.strictStep b hb
  calc
    8 * (q.choose k * q' ^ k * b ^ e) ≤ 2 ^ a * b ^ e := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hcount
    _ = (2 * b ^ (b+1)) ^ a * b ^ r := by
      rw [hpow b, mul_pow, mul_assoc]
    _ < ((b+1) ^ (b+1)) ^ a * b ^ r :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hstep ha.ne') (pow_pos hb _)
    _ ≤ ((b+1) ^ (b+1)) ^ a * (b+1) ^ r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    _ = (b+1) ^ e := (hpow (b+1)).symm

end PEqualNP.Outside.L_clb_811_aux

namespace PEqualNP.Outside.L_clb_811_aux.MonotoneBound

open PEqualNP.CircuitLowerBounds
open Finset
open scoped BigOperators

abbrev Term (q : ℕ) := Finset (Fin q)
abbrev Family (q : ℕ) := Finset (Term q)
abbrev Colour (q c : ℕ) := Fin q → Fin c

def Narrow {q : ℕ} (F : Family q) (l : ℕ) : Prop :=
  ∀ X ∈ F, X.card ≤ l

def Clean {q c : ℕ} (χ : Colour q c) (X : Term q) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, χ i = χ j → i = j

def Plus {q : ℕ} (F : Family q) (K : Term q) : Prop :=
  ∃ X ∈ F, X ⊆ K

def Minus {q c : ℕ} (F : Family q) (χ : Colour q c) : Prop :=
  ∃ X ∈ F, Clean χ X

def extensions {q : ℕ} (F : Family q) (A : Term q) : Family q :=
  F.filter fun X => A ⊆ X

theorem mem_exts {q : ℕ} {F : Family q} {A X : Term q} :
    X ∈ extensions F A ↔ X ∈ F ∧ A ⊆ X := by
  simp only [extensions, Finset.mem_filter]

def pool (q k : ℕ) : Family q :=
  (Finset.univ : Term q).powersetCard k

theorem mem_pool {q k : ℕ} {K : Term q} :
    K ∈ pool q k ↔ K.card = k := by
  simp [pool, Finset.mem_powersetCard]

theorem clean_sub {q c : ℕ} {χ : Colour q c} {A B : Term q}
    (hAB : A ⊆ B) (hB : Clean χ B) : Clean χ A := by
  intro i hi j hj he
  exact hB i (hAB hi) j (hAB hj) he

theorem clean_pair {q c : ℕ} (χ : Colour q c) {a b : Fin q}
    (hab : a ≠ b) : Clean χ {a,b} ↔ χ a ≠ χ b := by
  classical
  simp only [Clean, Finset.mem_insert, Finset.mem_singleton]
  grind

private theorem pair_subset {q : ℕ} {i j : Fin q} {X : Term q}
    (hi : i ∈ X) (hj : j ∈ X) : ({i,j} : Term q) ⊆ X := by
  intro z hz
  rcases Finset.mem_insert.mp hz with he | hs
  · exact he ▸ hi
  · exact (Finset.mem_singleton.mp hs) ▸ hj

private theorem countCover {α β : Type*} [DecidableEq α]
    (A : Finset α) (I : Finset β) (f : β → Finset α) (w u : ℕ)
    (hc : ∀ x ∈ A, ∃ i ∈ I, x ∈ f i)
    (hb : ∀ i ∈ I, w * (f i).card ≤ u) :
    w * A.card ≤ I.card * u := by
  classical
  have hs : A ⊆ I.biUnion f := by
    intro x hx
    exact Finset.mem_biUnion.mpr (hc x hx)
  have hu : (I.biUnion f).card ≤ ∑ i ∈ I, (f i).card := by
    first | exact Finset.card_biUnion_le | exact?
  calc
    w * A.card ≤ w * (I.biUnion f).card :=
      Nat.mul_le_mul_left w (Finset.card_le_card hs)
    _ ≤ w * ∑ i ∈ I, (f i).card := Nat.mul_le_mul_left w hu
    _ = ∑ i ∈ I, w * (f i).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _i ∈ I, u := Finset.sum_le_sum hb
    _ = _ := by simp

private theorem unionBound {α : Type*} [DecidableEq α]
    (a : ℕ) (X Y : Finset α) :
    a * (X ∪ Y).card ≤ a * X.card + a * Y.card := by
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left a (Finset.card_union_le X Y)

private theorem injCount {α β : Type*}
    (A : Finset α) (B : Finset β) (f : α → β)
    (hm : ∀ x ∈ A, f x ∈ B)
    (hi : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) :
    A.card ≤ B.card := by
  classical
  let g : ↥A → ↥B := fun x => ⟨f x.val, hm x.val x.property⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    exact hi x.val x.property y.val y.property (congrArg Subtype.val hxy)
  simpa using Fintype.card_le_of_injective g hg

private theorem freshSwapCount {q k : ℕ} (A : Term q) (u : Fin q)
    (huA : u ∉ A) :
    q * (extensions (pool q k) (insert u A)).card ≤
      k * (extensions (pool q k) A).card := by
  classical
  let E := extensions (pool q k) (insert u A)
  let H := extensions (pool q k) A
  let sw (v : Fin q) (K : Term q) := K.map (Equiv.swap u v).toEmbedding
  have smem (v z : Fin q) (K : Term q) :
      z ∈ sw v K ↔ Equiv.swap u v z ∈ K := by
    constructor
    · intro hz
      obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hz
      change Equiv.swap u v y = z at he
      subst z
      simpa using hy
    · intro hz
      exact Finset.mem_map.mpr ⟨Equiv.swap u v z, hz, by simp⟩
  let f : Term q × Fin q → Sigma (fun _ : Term q => Fin q) :=
    fun x => ⟨sw x.2 x.1, x.2⟩
  have h := injCount (E ×ˢ (Finset.univ : Term q))
      (H.sigma fun K => K) f (by
        rintro ⟨K,v⟩ hx
        have hK := mem_exts.mp (Finset.mem_product.mp hx).1
        have hu : u ∈ K := hK.2 (Finset.mem_insert_self u A)
        have hs : A ⊆ sw v K := by
          intro z hz
          apply (smem v z K).mpr
          have hzu : z ≠ u := by
            intro he
            exact huA (he ▸ hz)
          by_cases hzv : z = v
          · subst z
            simpa using hu
          · simpa [Equiv.swap_apply_def, hzu, hzv] using
              hK.2 (Finset.mem_insert_of_mem hz)
        apply Finset.mem_sigma.mpr
        refine ⟨mem_exts.mpr ⟨mem_pool.mpr ?_, hs⟩, (smem v v K).mpr ?_⟩
        · change (sw v K).card = k
          simpa [sw] using mem_pool.mp hK.1
        · simpa using hu) (by
        rintro ⟨K,v⟩ hx ⟨J,w⟩ hy he
        have hv : v = w := congrArg
          (fun s : Sigma (fun _ : Term q => Fin q) => s.2) he
        subst w
        have hK : sw v K = sw v J := congrArg Sigma.fst he
        have hKJ : K = J := by
          ext z
          have hh := Iff.of_eq (congrArg (fun T => Equiv.swap u v z ∈ T) hK)
          simpa [smem] using hh
        subst J
        rfl)
  have hSigma : (H.sigma fun K => K).card = H.card * k := by
    rw [Finset.card_sigma]
    calc
      ∑ K ∈ H, K.card = ∑ _K ∈ H, k := by
        apply Finset.sum_congr rfl
        intro K hK
        exact mem_pool.mp (mem_exts.mp hK).1
      _ = _ := by simp
  rw [hSigma] at h
  simpa [E, H, Nat.mul_comm] using h

private theorem plusCount {q k : ℕ} (hk : 0 < k) (U : Term q) :
    (q / k) ^ U.card * (extensions (pool q k) U).card ≤ (pool q k).card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [extensions]
  | @insert u U hu ih =>
    let z := (extensions (pool q k) (insert u U)).card
    let y := (extensions (pool q k) U).card
    have hs : q * z ≤ k * y := freshSwapCount U u hu
    have hd : (q / k) * k ≤ q := Nat.div_mul_le_self q k
    have hmul : k * ((q / k) * z) ≤ k * y := by
      calc
        k * ((q / k) * z) = ((q / k) * k) * z := by ring
        _ ≤ q * z := Nat.mul_le_mul_right z hd
        _ ≤ k * y := hs
    have hone : (q / k) * z ≤ y := by
      by_contra! hgt
      exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hgt hk)
    rw [Finset.card_insert_of_notMem hu, pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hone).trans ih

private def put {q c : ℕ} (χ : Colour q c) (i : Fin q) (v : Fin c) :
    Colour q c := fun j => if j = i then v else χ j

private theorem collisionCount {q c : ℕ} (B : Finset (Colour q c))
    (i j : Fin q) (hij : i ≠ j)
    (hs : ∀ χ ∈ B, ∀ v, put χ i v ∈ B) :
    c * (B.filter fun χ => χ i = χ j).card ≤ B.card := by
  classical
  let A := B.filter fun χ => χ i = χ j
  have hh := injCount (A ×ˢ (Finset.univ : Finset (Fin c))) B
    (fun x => put x.1 i x.2) (by
      rintro ⟨χ,v⟩ hx
      exact hs χ (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1 v) (by
      rintro ⟨χ,v⟩ hx ⟨ψ,w⟩ hy he
      have hx' := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
      have hy' := (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2
      have hoff (z : Fin q) (hz : z ≠ i) : χ z = ψ z := by
        simpa [put, hz] using congrFun he z
      have hχ : χ = ψ := by
        funext z
        by_cases hz : z = i
        · subst z
          exact hx'.trans ((hoff j hij.symm).trans hy'.symm)
        · exact hoff z hz
      have hv : v = w := by simpa [put] using congrFun he i
      exact Prod.ext hχ hv)
  simpa [A, Nat.mul_comm] using hh

section

open scoped Classical

private theorem halve {q c l : ℕ} (hc : 0 < c) (hcl : l * (l-1) ≤ c)
    (B : Finset (Colour q c)) (A X : Term q) (hx : X.card ≤ l)
    (ha : ∀ χ ∈ B, Clean χ A)
    (hs : ∀ χ ∈ B, ∀ i ∈ X, i ∉ A → ∀ v, put χ i v ∈ B) :
    2 * (B.filter fun χ => ¬ Clean χ X).card ≤ B.card := by
  classical
  let I := X.powersetCard 2
  let bad (R : Term q) := B.filter fun χ => ¬ Clean χ R
  have hcover : ∀ χ ∈ bad X, ∃ R ∈ I, χ ∈ bad R := by
    intro χ hχ
    obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hχ
    by_contra hnone
    apply hn
    intro i hi j hj he
    by_contra hne
    apply hnone
    refine ⟨{i,j}, Finset.mem_powersetCard.mpr ⟨pair_subset hi hj, by simp [hne]⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hb, fun hh => (clean_pair χ hne).mp hh he⟩
  have hpair : ∀ R ∈ I, c * (bad R).card ≤ B.card := by
    intro R hR
    obtain ⟨hr, hn⟩ := Finset.mem_powersetCard.mp hR
    obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp hn
    subst R
    have hi : i ∈ X := hr (by simp)
    have hj : j ∈ X := hr (by simp)
    by_cases hia : i ∈ A
    · by_cases hja : j ∈ A
      · have hempty : bad {i,j} = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro χ hχ
          obtain ⟨hb,hh⟩ := Finset.mem_filter.mp hχ
          apply hh
          exact clean_sub (pair_subset hia hja) (ha χ hb)
        simp [hempty]
      · have hh := collisionCount B j i hij.symm
            (fun χ hχ v => hs χ hχ j hj hja v)
        simpa [bad, clean_pair _ hij, eq_comm] using hh
    · have hh := collisionCount B i j hij
          (fun χ hχ v => hs χ hχ i hi hia v)
      simpa [bad, clean_pair _ hij] using hh
  have hcount := countCover (bad X) I bad c B.card hcover hpair
  have hI : 2 * I.card ≤ c := by
    have h1 := Nat.mul_le_mul hx (Nat.sub_le_sub_right hx 1)
    have h2 : I.card = X.card * (X.card - 1) / 2 := by
      simp [I, Nat.choose_two_right]
    omega
  have hmul : c * (2 * (bad X).card) ≤ c * B.card := by
    calc
      c * (2 * (bad X).card) = 2 * (c * (bad X).card) := by ring
      _ ≤ 2 * (I.card * B.card) := Nat.mul_le_mul_left 2 hcount
      _ = (2 * I.card) * B.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hI
  by_contra! hgt
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hgt hc)

private theorem quarter {q c l : ℕ} (hc : 0 < c) (hcl : 2 * (l * (l-1)) ≤ c)
    (B : Finset (Colour q c)) (A X : Term q) (hx : X.card ≤ l)
    (ha : ∀ χ ∈ B, Clean χ A)
    (hs : ∀ χ ∈ B, ∀ i ∈ X, i ∉ A → ∀ v, put χ i v ∈ B) :
    4 * (B.filter fun χ => ¬ Clean χ X).card ≤ B.card := by
  classical
  let I := X.powersetCard 2
  let bad (R : Term q) := B.filter fun χ => ¬ Clean χ R
  have hcover : ∀ χ ∈ bad X, ∃ R ∈ I, χ ∈ bad R := by
    intro χ hχ
    obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hχ
    by_contra hnone
    apply hn
    intro i hi j hj he
    by_contra hne
    apply hnone
    refine ⟨{i,j}, Finset.mem_powersetCard.mpr ⟨pair_subset hi hj, by simp [hne]⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hb, fun hh => (clean_pair χ hne).mp hh he⟩
  have hpair : ∀ R ∈ I, c * (bad R).card ≤ B.card := by
    intro R hR
    obtain ⟨hr, hn⟩ := Finset.mem_powersetCard.mp hR
    obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp hn
    subst R
    have hi : i ∈ X := hr (by simp)
    have hj : j ∈ X := hr (by simp)
    by_cases hia : i ∈ A
    · by_cases hja : j ∈ A
      · have hempty : bad {i,j} = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro χ hχ
          obtain ⟨hb,hh⟩ := Finset.mem_filter.mp hχ
          apply hh
          exact clean_sub (pair_subset hia hja) (ha χ hb)
        simp [hempty]
      · have hh := collisionCount B j i hij.symm
            (fun χ hχ v => hs χ hχ j hj hja v)
        simpa [bad, clean_pair _ hij, eq_comm] using hh
    · have hh := collisionCount B i j hij
          (fun χ hχ v => hs χ hχ i hi hia v)
      simpa [bad, clean_pair _ hij] using hh
  have hcount := countCover (bad X) I bad c B.card hcover hpair
  have hI : 4 * I.card ≤ c := by
    have h1 := Nat.mul_le_mul hx (Nat.sub_le_sub_right hx 1)
    have h2 : I.card = X.card * (X.card - 1) / 2 := by
      simp [I, Nat.choose_two_right]
    omega
  have hmul : c * (4 * (bad X).card) ≤ c * B.card := by
    calc
      c * (4 * (bad X).card) = 4 * (c * (bad X).card) := by ring
      _ ≤ 4 * (I.card * B.card) := Nat.mul_le_mul_left 4 hcount
      _ = (4 * I.card) * B.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hI
  by_contra! hgt
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hgt hc)

end

def Separated {q : ℕ} (A : Term q) (B : Family q) : Prop :=
  ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → ∀ i ∈ X, i ∈ Y → i ∈ A

private noncomputable def stain {q : ℕ} (c : ℕ) (A : Term q) (B : Family q) :
    Finset (Colour q c) := by
  classical
  exact Finset.univ.filter fun χ => Clean χ A ∧ ∀ X ∈ B, ¬ Clean χ X

private theorem mem_stain {q c : ℕ} {A : Term q} {B : Family q}
    {χ : Colour q c} :
    χ ∈ stain c A B ↔ Clean χ A ∧ ∀ X ∈ B, ¬ Clean χ X := by
  classical
  simp [stain]

private theorem stainCount {q c l : ℕ} (hc : 0 < c) (hcl : l * (l-1) ≤ c)
    (A : Term q) (B : Family q) (hw : Narrow B l) (hs : Separated A B) :
    2 ^ B.card * (stain c A B).card ≤ c ^ q := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have hh := Finset.card_le_univ (stain c A (∅ : Family q))
    simpa using hh
  | @insert X B hx ih =>
    have hsub : B ⊆ insert X B := Finset.subset_insert X B
    have hb := ih (fun Y hy => hw Y (hsub hy))
        (fun Y hy Z hz => hs Y (hsub hy) Z (hsub hz))
    let E := stain c A B
    have he : 2 * (E.filter fun χ => ¬ Clean χ X).card ≤ E.card := by
      apply halve hc hcl E A X (hw X (by simp))
      · intro χ hχ
        exact (mem_stain.mp hχ).1
      · intro χ hχ i hi hia v
        obtain ⟨ha,hf⟩ := mem_stain.mp hχ
        have same (Y : Term q) (hiy : i ∉ Y) (Z : Clean (put χ i v) Y) :
            Clean χ Y := by
          intro a hya b hyb hab
          have hai : a ≠ i := fun h => hiy (h ▸ hya)
          have hbi : b ≠ i := fun h => hiy (h ▸ hyb)
          exact Z a hya b hyb (by simpa [put, hai, hbi] using hab)
        apply mem_stain.mpr
        constructor
        · intro a hya b hyb hab
          have hai : a ≠ i := fun h => hia (h ▸ hya)
          have hbi : b ≠ i := fun h => hia (h ▸ hyb)
          exact ha a hya b hyb (by simpa [put, hai, hbi] using hab)
        · intro Y hY hclean
          have hxy : X ≠ Y := fun h => hx (h.symm ▸ hY)
          have hiy : i ∉ Y := fun h =>
            hia (hs X (by simp) Y (hsub hY) hxy i hi h)
          exact hf Y hY (same Y hiy hclean)
    have hE : stain c A (insert X B) = E.filter fun χ => ¬ Clean χ X := by
      ext χ
      simp only [E, Finset.mem_filter, mem_stain, Finset.forall_mem_insert]
      tauto
    rw [Finset.card_insert_of_notMem hx, pow_succ, Nat.mul_assoc, hE]
    exact (Nat.mul_le_mul_left _ he).trans hb

private theorem packCore {q l p r : ℕ} (hl : 0 < l) (hp : 0 < p)
    (F : Family q) (A : Term q) (hw : Narrow F l)
    (hd : (l*p)^(r+1) < (extensions F A).card)
    (hs : ∀ i ∉ A, (extensions F (insert i A)).card ≤ (l*p)^r) :
    ∃ B ⊆ extensions F A, B.card = p ∧ Separated A B := by
  classical
  suffices go : ∀ n ≤ p, ∃ B ⊆ extensions F A, B.card = n ∧ Separated A B by
    exact go p le_rfl
  intro n
  induction n with
  | zero =>
    intro hn
    exact ⟨∅, Finset.empty_subset _, rfl, by simp [Separated]⟩
  | succ n ih =>
    intro hn
    obtain ⟨B,hB,hcard,hsep⟩ := ih (by omega)
    let H := B.biUnion fun X => X \ A
    have hH : H.card ≤ n*l := by
      have hh := countCover H B (fun X => X \ A) 1 l
        (fun i hi => Finset.mem_biUnion.mp hi) (by
          intro X hX
          simpa using (Finset.card_le_card (Finset.sdiff_subset :
            X \ A ⊆ X)).trans (hw X (mem_exts.mp (hB hX)).1))
      simpa [hcard] using hh
    let G := H.biUnion fun i => extensions F (insert i A)
    have hG : G.card ≤ H.card * (l*p)^r := by
      have hh := countCover G H (fun i => extensions F (insert i A)) 1
        ((l*p)^r) (fun X hX => Finset.mem_biUnion.mp hX) (by
          intro i hi
          obtain ⟨Y,hY,hiY⟩ := Finset.mem_biUnion.mp hi
          simpa using hs i (Finset.mem_sdiff.mp hiY).2)
      simpa using hh
    have hn' : n*l+1 ≤ l*p := by
      have hh := Nat.mul_le_mul_right l hn
      rw [Nat.succ_mul, Nat.mul_comm p l] at hh
      omega
    have hmpos : 0 < (l*p)^r := pow_pos (Nat.mul_pos hl hp) r
    have hsmall : (insert A G).card ≤ (l*p)^(r+1) := by
      calc
        (insert A G).card ≤ G.card+1 := Finset.card_insert_le _ _
        _ ≤ (n*l)*(l*p)^r+1 := by
          have hh := Nat.mul_le_mul_right ((l*p)^r) hH
          omega
        _ ≤ (n*l+1)*(l*p)^r := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ (l*p)*(l*p)^r := Nat.mul_le_mul_right _ hn'
        _ = _ := by rw [pow_succ, Nat.mul_comm]
    have hnew : ∃ X ∈ extensions F A, X ∉ insert A G := by
      by_contra! hnone
      have hh := Finset.card_le_card (show extensions F A ⊆ insert A G from hnone)
      omega
    obtain ⟨X,hX,hfresh⟩ := hnew
    have hxa : X ≠ A := fun he => hfresh (he ▸ Finset.mem_insert_self A G)
    have hnotG : X ∉ G := fun h => hfresh (Finset.mem_insert_of_mem h)
    have havoid {i : Fin q} (hi : i ∈ X) (hH' : i ∈ H) : False := by
      apply hnotG
      apply Finset.mem_biUnion.mpr
      refine ⟨i,hH',mem_exts.mpr ⟨(mem_exts.mp hX).1, ?_⟩⟩
      exact Finset.insert_subset hi (mem_exts.mp hX).2
    have hxb : X ∉ B := by
      intro hmem
      apply hxa
      apply Finset.Subset.antisymm _ (mem_exts.mp hX).2
      intro i hi
      by_contra hia
      exact havoid hi (Finset.mem_biUnion.mpr ⟨X,hmem,Finset.mem_sdiff.mpr ⟨hi,hia⟩⟩)
    refine ⟨insert X B, Finset.insert_subset hX hB, by simp [hxb,hcard], ?_⟩
    intro Y hY Z hZ hyz i hiY hiZ
    rcases Finset.mem_insert.mp hY with heY | hy
    · subst Y
      rcases Finset.mem_insert.mp hZ with heZ | hz
      · exact False.elim (hyz heZ.symm)
      · by_contra hia
        exact havoid hiY (Finset.mem_biUnion.mpr ⟨Z,hz,Finset.mem_sdiff.mpr ⟨hiZ,hia⟩⟩)
    · rcases Finset.mem_insert.mp hZ with heZ | hz
      · subst Z
        by_contra hia
        exact havoid hiZ (Finset.mem_biUnion.mpr ⟨Y,hy,Finset.mem_sdiff.mpr ⟨hiY,hia⟩⟩)
      · exact hsep Y hy Z hz hyz i hiY hiZ

private theorem findFlower {q l p : ℕ} (hl : 0 < l) (hp : 0 < p)
    (F : Family q) (hw : Narrow F l) (hd : (l*p)^l < F.card) :
    ∃ A : Term q, ∃ B ⊆ extensions F A, B.card = p ∧ Separated A B := by
  classical
  have go : ∀ r (A : Term q), A.card+r = l →
      (l*p)^r < (extensions F A).card →
      ∃ C : Term q, ∃ B ⊆ extensions F C, B.card = p ∧ Separated C B := by
    intro r
    induction r with
    | zero =>
      intro A ha he
      have hsub : extensions F A ⊆ {A} := by
        intro X hX
        obtain ⟨hx,hax⟩ := mem_exts.mp hX
        have hle : X.card ≤ A.card := by simpa using (hw X hx).trans (by omega : l ≤ A.card)
        have heq : A = X := Finset.eq_of_subset_of_card_le hax hle
        simp [heq]
      have hh := Finset.card_le_card hsub
      simp at he hh
      omega
    | succ r ih =>
      intro A ha he
      by_cases hex : ∃ i ∉ A, (l*p)^r < (extensions F (insert i A)).card
      · obtain ⟨i,hi,hlarge⟩ := hex
        apply ih (insert i A) _ hlarge
        rw [Finset.card_insert_of_notMem hi]
        omega
      · have hs : ∀ i ∉ A, (extensions F (insert i A)).card ≤ (l*p)^r := by
          intro i hi
          exact le_of_not_gt (fun hh => hex ⟨i,hi,hh⟩)
        exact ⟨A, packCore hl hp F A hw he hs⟩
  apply go l ∅ (by simp)
  simpa [extensions] using hd

private def Reduced {q c : ℕ} (F G : Family q) (N : Finset (Colour q c))
    (l p : ℕ) : Prop :=
  Narrow G l ∧ G.card ≤ (l*p)^l ∧
  2^p * N.card ≤ F.card * c^q ∧
  (∀ K, Plus F K → Plus G K) ∧
  (∀ χ, χ ∉ N → Minus G χ → Minus F χ)

private theorem compress {q c l p : ℕ} (hl : 0 < l) (hp : 2 ≤ p)
    (hc : 0 < c) (hcl : l*(l-1) ≤ c) (F : Family q) (hw : Narrow F l) :
    ∃ G N, Reduced F G (N : Finset (Colour q c)) l p := by
  classical
  suffices go : ∀ n (H : Family q), H.card = n → Narrow H l →
      ∃ G N, Reduced H G (N : Finset (Colour q c)) l p by
    exact go F.card F rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hn hwidth
    by_cases hcard : H.card ≤ (l*p)^l
    · exact ⟨H,∅,hwidth,hcard,by simp,fun _ h => h,fun _ _ h => h⟩
    · obtain ⟨A,B,hB,hpB,hsep⟩ :=
        findFlower hl (by omega : 0 < p) H hwidth (lt_of_not_ge hcard)
      have hsub : B ⊆ H := by
        intro X hx
        exact (mem_exts.mp (hB hx)).1
      have hA (X) (hx : X ∈ B) : A ⊆ X := (mem_exts.mp (hB hx)).2
      have hbpos : 0 < B.card := by omega
      obtain ⟨X,hX⟩ := Finset.card_pos.mp hbpos
      let J := insert A (H \ B)
      have hjw : Narrow J l := by
        intro Y hy
        rcases Finset.mem_insert.mp hy with he | hrest
        · subst Y
          exact (Finset.card_le_card (hA X hX)).trans (hwidth X (hsub hX))
        · exact hwidth Y (Finset.mem_sdiff.mp hrest).1
      have hjlt : J.card < n := by
        have h1 := Finset.card_insert_le A (H \ B)
        have h2 := Finset.card_sdiff_of_subset hsub
        have h3 := Finset.card_le_card hsub
        change (insert A (H \ B)).card < n
        omega
      obtain ⟨G,N,hgw,hgm,hcost,hplus,hminus⟩ := ih J.card hjlt J rfl hjw
      let E := stain c A B
      have hE : 2^p * E.card ≤ c^q := by
        simpa only [hpB] using
          stainCount hc hcl A B (fun Y hy => hwidth Y (hsub hy)) hsep
      refine ⟨G,N ∪ E,hgw,hgm,?_,?_,?_⟩
      · calc
          2^p * (N ∪ E).card ≤ 2^p*N.card + 2^p*E.card := unionBound _ _ _
          _ ≤ J.card*c^q + c^q := Nat.add_le_add hcost hE
          _ = (J.card+1)*c^q := by ring
          _ ≤ H.card*c^q := Nat.mul_le_mul_right _ (by omega)
      · intro K hk
        obtain ⟨Y,hy,hyK⟩ := hk
        apply hplus
        by_cases hYB : Y ∈ B
        · exact ⟨A,Finset.mem_insert_self _ _,(hA Y hYB).trans hyK⟩
        · exact ⟨Y,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hy,hYB⟩),hyK⟩
      · intro χ hχ hg
        have hnχ : χ ∉ N := fun h => hχ (Finset.mem_union_left _ h)
        obtain ⟨Y,hy,hclean⟩ := hminus χ hnχ hg
        rcases Finset.mem_insert.mp hy with he | hrest
        · subst Y
          by_contra hfail
          apply hχ
          apply Finset.mem_union_right
          apply mem_stain.mpr
          exact ⟨hclean, fun Z hz hf => hfail ⟨Z,hsub hz,hf⟩⟩
        · exact ⟨Y,(Finset.mem_sdiff.mp hrest).1,hclean⟩

structure Params where
  q : ℕ
  k : ℕ
  l : ℕ
  c : ℕ
  p : ℕ

namespace Params

def M (d : Params) := (d.l*d.p)^d.l
def W (d : Params) := (d.q/d.k)^d.l

structure Regular (d : Params) : Prop where
  hk : 0 < d.k
  hkq : d.k ≤ d.q
  hl : 2 ≤ d.l
  hp : 2 ≤ d.p
  hc : 0 < d.c
  hcl : d.l*(d.l-1) ≤ d.c

private theorem Mtwo (d : Params) (h : Regular d) : 2 ≤ d.M := by
  have hl := h.hl
  have hp := h.hp
  have hb : 2 ≤ d.l*d.p := by nlinarith
  have hh : (d.l*d.p)^1 ≤ (d.l*d.p)^d.l :=
    Nat.pow_le_pow_right (by omega) (by omega)
  change 2 ≤ (d.l*d.p)^d.l
  exact hb.trans (by simpa only [pow_one] using hh)

structure Loss (d : Params) where
  pos : Family d.q
  neg : Finset (Colour d.q d.c)

def zeroLoss (d : Params) : Loss d := ⟨∅,∅⟩

noncomputable def merge {d : Params} (e u : Loss d) : Loss d := by
  classical
  exact ⟨e.pos ∪ u.pos, e.neg ∪ u.neg⟩

def Cost {d : Params} (e : Loss d) (t : ℕ) : Prop :=
  d.W*e.pos.card ≤ t*(pool d.q d.k).card ∧ 2^d.p*e.neg.card ≤ t*d.c^d.q

private theorem addCost {d : Params} {e u : Loss d} {s t : ℕ}
    (he : Cost e s) (hu : Cost u t) : Cost (merge e u) (s+t) := by
  classical
  constructor
  · exact (unionBound d.W e.pos u.pos).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add he.1 hu.1)
  · exact (unionBound (2^d.p) e.neg u.neg).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add he.2 hu.2)

structure Signal (d : Params) where
  fam : Family d.q
  pos : Term d.q → Bool
  neg : Colour d.q d.c → Bool

def Good {d : Params} (e : Loss d) (a : Signal d) : Prop :=
  Narrow a.fam d.l ∧ a.fam.card ≤ d.M ∧
  (∀ K ∈ pool d.q d.k, K ∉ e.pos → a.pos K = true → Plus a.fam K) ∧
  (∀ χ, χ ∉ e.neg → Minus a.fam χ → a.neg χ = true)

private theorem weaken {d : Params} {e : Loss d} (u : Loss d)
    {a : Signal d} (h : Good e a) : Good (merge e u) a := by
  classical
  exact ⟨h.1,h.2.1,
    fun K hK hn => h.2.2.1 K hK (fun he => hn (Finset.mem_union_left _ he)),
    fun χ hn => h.2.2.2 χ (fun he => hn (Finset.mem_union_left _ he))⟩

private def bop (a x y : Bool) : Bool :=
  if a then x && y else x || y

private def joinP (a : Bool) (P Q : Prop) : Prop :=
  if a then P ∧ Q else P ∨ Q

private theorem bop_true (a x y : Bool) :
    bop a x y = true ↔ joinP a (x = true) (y = true) := by
  cases a <;> cases x <;> cases y <;> simp [bop, joinP]

private theorem join_mono (a : Bool) {P Q R S : Prop}
    (hp : P → R) (hq : Q → S) : joinP a P Q → joinP a R S := by
  cases a <;> simp only [joinP, Bool.false_eq_true, if_false, if_true]
  · exact Or.imp hp hq
  · exact And.imp hp hq

private theorem rawGate (d : Params) (h : Regular d) (a : Bool)
    (F G : Family d.q) (hf : Narrow F d.l) (hg : Narrow G d.l)
    (hfM : F.card ≤ d.M) (hgM : G.card ≤ d.M) :
    ∃ R : Family d.q, ∃ E : Family d.q,
      Narrow R d.l ∧ R.card ≤ d.M^2 ∧
      d.W*E.card ≤ d.M^2*(pool d.q d.k).card ∧
      (∀ K ∈ pool d.q d.k, K ∉ E →
        joinP a (Plus F K) (Plus G K) → Plus R K) ∧
      (∀ χ : Colour d.q d.c, Minus R χ →
        joinP a (Minus F χ) (Minus G χ)) := by
  classical
  cases a with
  | false =>
    refine ⟨F ∪ G,∅,?_,?_,by simp,?_,?_⟩
    · intro X hX
      exact (Finset.mem_union.mp hX).elim (hf X) (hg X)
    · have htwo := Mtwo d h
      have hsum := Finset.card_union_le F G
      have hh := Nat.mul_le_mul_right d.M htwo
      nlinarith
    · intro K hK hE hpass
      rcases (show Plus F K ∨ Plus G K from hpass) with ⟨X,hX,hs⟩ | ⟨X,hX,hs⟩
      · exact ⟨X,Finset.mem_union_left _ hX,hs⟩
      · exact ⟨X,Finset.mem_union_right _ hX,hs⟩
    · intro χ hpass
      obtain ⟨X,hX,hc⟩ := hpass
      rcases Finset.mem_union.mp hX with hF | hG
      · exact Or.inl ⟨X,hF,hc⟩
      · exact Or.inr ⟨X,hG,hc⟩
  | true =>
    let T := (F ×ˢ G).image fun z => z.1 ∪ z.2
    let R := T.filter fun X => X.card ≤ d.l
    let H := T.filter fun X => d.l < X.card
    let E := H.biUnion fun X => extensions (pool d.q d.k) X
    have hT : T.card ≤ d.M^2 := by
      calc
        T.card ≤ (F ×ˢ G).card := Finset.card_image_le
        _ ≤ d.M^2 := by
          rw [Finset.card_product, pow_two]
          exact Nat.mul_le_mul hfM hgM
    have hH : H.card ≤ d.M^2 := (Finset.card_filter_le _ _).trans hT
    have hb : 0 < d.q / d.k := Nat.div_pos h.hkq h.hk
    refine ⟨R,E,(fun X hX => (Finset.mem_filter.mp hX).2),
      (Finset.card_filter_le _ _).trans hT,?_,?_,?_⟩
    · have hh := countCover E H (fun X => extensions (pool d.q d.k) X)
          d.W (pool d.q d.k).card (fun K hK => Finset.mem_biUnion.mp hK) (by
            intro X hX
            have hlarge := (Finset.mem_filter.mp hX).2
            have hpow : d.W ≤ (d.q/d.k)^X.card :=
              Nat.pow_le_pow_right hb (by omega)
            exact (Nat.mul_le_mul_right _ hpow).trans (plusCount h.hk X))
      exact hh.trans (Nat.mul_le_mul_right _ hH)
    · intro K hk hE hpass
      obtain ⟨⟨X,hX,hx⟩,⟨Y,hY,hy⟩⟩ :=
        (show Plus F K ∧ Plus G K from hpass)
      have ht : X ∪ Y ∈ T := Finset.mem_image.mpr
        ⟨(X,Y),Finset.mem_product.mpr ⟨hX,hY⟩,rfl⟩
      have hs : X ∪ Y ⊆ K := Finset.union_subset hx hy
      have hsize : (X ∪ Y).card ≤ d.l := by
        by_contra! hgt
        exact hE (Finset.mem_biUnion.mpr ⟨X ∪ Y,
          Finset.mem_filter.mpr ⟨ht,hgt⟩, mem_exts.mpr ⟨hk,hs⟩⟩)
      exact ⟨X ∪ Y,Finset.mem_filter.mpr ⟨ht,hsize⟩,hs⟩
    · intro χ hpass
      obtain ⟨U,hU,hc⟩ := hpass
      obtain ⟨⟨X,Y⟩,hxy,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hU).1
      change X ∪ Y = U at he
      subst U
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
      exact And.intro ⟨X,hx,clean_sub Finset.subset_union_left hc⟩
        ⟨Y,hy,clean_sub Finset.subset_union_right hc⟩

private def combined {d : Params} (a : Bool) (F : Family d.q)
    (x y : Signal d) : Signal d :=
  ⟨F,fun K => bop a (x.pos K) (y.pos K),
     fun χ => bop a (x.neg χ) (y.neg χ)⟩

private theorem combine {d : Params} (h : Regular d) (a : Bool)
    (e : Loss d) (x y : Signal d) (hx : Good e x) (hy : Good e y) :
    ∃ F u, Cost u (d.M^2) ∧ Good (merge e u) (combined a F x y) := by
  classical
  obtain ⟨R,E,hr,hrM,hE,hrp,hrn⟩ :=
    rawGate d h a x.fam y.fam hx.1 hy.1 hx.2.1 hy.2.1
  obtain ⟨F,N,hf,hM,hN,hp,hn⟩ :=
    compress (by have hh := h.hl; omega) h.hp h.hc h.hcl R hr
  let u : Loss d := ⟨E,N⟩
  refine ⟨F,u,⟨hE,hN.trans (Nat.mul_le_mul_right _ hrM)⟩,hf,hM,?_,?_⟩
  · intro K hK hnot hv
    have hne : K ∉ e.pos := fun hh => hnot (Finset.mem_union_left _ hh)
    have hnu : K ∉ E := fun hh => hnot (Finset.mem_union_right _ hh)
    apply hp
    apply hrp K hK hnu
    exact join_mono a (hx.2.2.1 K hK hne) (hy.2.2.1 K hK hne)
      ((bop_true _ _ _).mp hv)
  · intro χ hnot hpass
    have hne : χ ∉ e.neg := fun hh => hnot (Finset.mem_union_left _ hh)
    have hnu : χ ∉ N := fun hh => hnot (Finset.mem_union_right _ hh)
    apply (bop_true _ _ _).mpr
    exact join_mono a (hx.2.2.2 χ hne) (hy.2.2.2 χ hne)
      (hrn χ (hn χ hnu hpass))

private def constSig (d : Params) (a : Bool) : Signal d :=
  ⟨if a then {∅} else ∅,fun _ => a,fun _ => a⟩

private theorem constGood {d : Params} (h : Regular d) (e : Loss d) (a : Bool) :
    Good e (constSig d a) := by
  have htwo := Mtwo d h
  cases a <;>
    simp [Good, constSig, Narrow, Plus, Minus, Clean] <;> omega

private theorem readGood {α : Type*} {P : α → Prop} (xs : List α) (z : α)
    (hz : P z) (hx : ∀ x ∈ xs, P x) (i : ℕ) : P (xs.getD i z) := by
  induction xs generalizing i with
  | nil => simpa [List.getD] using hz
  | cons x xs ih =>
    cases i with
    | zero => simpa [List.getD] using hx x (by simp)
    | succ i =>
      simpa [List.getD] using ih (fun y hy => hx y (by simp [hy])) i

private theorem mapRead {α β : Type*} (f : α → β) (xs : List α) (i : ℕ) (z : α) :
    f (xs.getD i z) = (xs.map f).getD i (f z) := by
  induction xs generalizing i with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private def opOf : Bool → GateOp
  | true => GateOp.and
  | false => GateOp.or

private theorem padEval (a : Bool) (xs : List Bool) (hlen : xs.length ≤ 2) :
    bop a (xs.getD 0 a) (xs.getD 1 a) = (opOf a).eval xs := by
  cases xs with
  | nil => cases a <;> rfl
  | cons x xs =>
    cases xs with
    | nil => cases a <;> cases x <;> rfl
    | cons y xs =>
      cases xs with
      | nil => cases a <;> cases x <;> cases y <;> rfl
      | cons z zs => simp at hlen

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem simulation {d : Params} (h : Regular d) (o : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, (∃ a, g.op = opOf a) ∧ g.inputs.length ≤ 2)
    (w : List (Signal d)) (e : Loss d) (t : ℕ)
    (hw : ∀ x ∈ w, Good e x) (he : Cost e t) :
    ∃ z : Signal d, ∃ u : Loss d,
      Good u z ∧ Cost u (t + gs.length*d.M^2) ∧
      (∀ K, z.pos K = (gs.foldl step (w.map fun x => x.pos K)).getD o false) ∧
      (∀ χ, z.neg χ = (gs.foldl step (w.map fun x => x.neg χ)).getD o false) := by
  classical
  induction gs generalizing w e t with
  | nil =>
    let z := w.getD o (constSig d false)
    refine ⟨z,e,readGood w _ (constGood h e false) hw o,by simpa using he,?_,?_⟩
    · intro K
      exact mapRead (fun x : Signal d => x.pos K) w o _
    · intro χ
      exact mapRead (fun x : Signal d => x.neg χ) w o _
  | cons g gs ih =>
    obtain ⟨⟨a,ha⟩,hlen⟩ := hgs g (by simp)
    let args := g.inputs.map fun i => w.getD i (constSig d false)
    have hargs : ∀ x ∈ args, Good e x := by
      intro x hx
      obtain ⟨i,hi,heq⟩ := List.mem_map.mp hx
      subst x
      exact readGood w _ (constGood h e false) hw i
    let x := args.getD 0 (constSig d a)
    let y := args.getD 1 (constSig d a)
    obtain ⟨F,u,hu,hz⟩ := combine h a e x y
      (readGood args _ (constGood h e a) hargs 0)
      (readGood args _ (constGood h e a) hargs 1)
    let z := combined a F x y
    have hw' : ∀ s ∈ w ++ [z], Good (merge e u) s := by
      intro s hs
      rcases List.mem_append.mp hs with ho | hn
      · exact weaken u (hw s ho)
      · have hh : s = z := by simpa using hn
        exact hh ▸ hz
    have project (f : Signal d → Bool)
        (hf : ∀ b, f (constSig d b) = b)
        (hzf : f z = bop a (f x) (f y)) :
        (w ++ [z]).map f = step (w.map f) g := by
      have hmap : args.map f = g.inputs.map fun i => (w.map f).getD i false := by
        simp only [args, List.map_map]
        apply congrArg (fun v : ℕ → Bool => g.inputs.map v)
        funext i
        simpa [Function.comp_def, hf] using mapRead f w i (constSig d false)
      have hv : f z = g.op.eval (g.inputs.map fun i => (w.map f).getD i false) := by
        have hlen' : (args.map f).length ≤ 2 := by simpa [args] using hlen
        rw [hzf]
        dsimp only [x,y]
        rw [mapRead f args 0 (constSig d a), mapRead f args 1 (constSig d a),
          hf a, padEval a (args.map f) hlen', ← ha, hmap]
      simp [step,hv]
    obtain ⟨s,v,hs,hcost,hp,hn⟩ := ih
      (fun g' hg' => hgs g' (by simp [hg'])) (w ++ [z]) (merge e u)
      (t+d.M^2) hw' (addCost he hu)
    refine ⟨s,v,hs,?_,?_,?_⟩
    · have hh : t + (g::gs).length*d.M^2 = (t+d.M^2)+gs.length*d.M^2 := by
        simp only [List.length_cons, Nat.add_mul, one_mul]
        omega
      rwa [hh]
    · intro K
      simpa only [project (fun b => b.pos K) (fun _ => rfl) rfl,
        List.foldl_cons] using hp K
    · intro χ
      simpa only [project (fun b => b.neg χ) (fun _ => rfl) rfl,
        List.foldl_cons] using hn χ

end Params

def tri (n : ℕ) := n*(n-1)/2

private theorem tri_succ (n : ℕ) : tri (n+1) = tri n+n := by
  cases n with
  | zero => decide
  | succ n =>
    change ((n+1+1)*(n+1))/2 = ((n+1)*n)/2+(n+1)
    have he : (n+1+1)*(n+1) = (n+1)*n+2*(n+1) := by ring
    rw [he]
    omega

private theorem tri_mono {a b : ℕ} (hab : a ≤ b) : tri a ≤ tri b := by
  exact Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

private theorem row_lt {i j b : ℕ} (hij : i < j) (hjb : j < b) :
    tri j + i < tri b := by
  have hh := tri_mono (show j+1 ≤ b from hjb)
  rw [tri_succ] at hh
  omega

private def code {q : ℕ} (z : Fin q × Fin q) : ℕ := tri z.2.val + z.1.val

private theorem code_inj {q : ℕ} {z w : Fin q × Fin q}
    (hz : z.1 < z.2) (hw : w.1 < w.2) (he : code z = code w) : z = w := by
  have hz' : z.1.val < z.2.val := hz
  have hw' : w.1.val < w.2.val := hw
  dsimp only [code] at he
  have hj : z.2.val = w.2.val := by
    rcases lt_trichotomy z.2.val w.2.val with hlt | heq | hgt
    · have hh := row_lt hz' hlt
      omega
    · exact heq
    · have hh := row_lt hw' hgt
      omega
  rw [hj] at he
  exact Prod.ext (Fin.ext (Nat.add_left_cancel he)) (Fin.ext hj)

noncomputable def inputFam (q i : ℕ) : Family q := by
  classical
  exact if h : ∃ z : Fin q × Fin q, z.1 < z.2 ∧ code z = i
    then {{h.choose.1,h.choose.2}} else ∅

private theorem pairFam {q : ℕ} (i j : Fin q) (hij : i < j) :
    inputFam q (tri j.val+i.val) = {{i,j}} := by
  classical
  unfold inputFam
  split
  next h =>
    have he : h.choose = (i,j) :=
      code_inj h.choose_spec.1 hij h.choose_spec.2
    rw [he]
  next h => exact False.elim (h ⟨(i,j),hij,rfl⟩)

noncomputable def positiveBits {q : ℕ} (K : Term q) : Fin (tri q) → Bool := by
  classical
  exact fun i => decide (Plus (inputFam q i.val) K)

noncomputable def negativeBits {q c : ℕ} (χ : Colour q c) : Fin (tri q) → Bool := by
  classical
  exact fun i => decide (Minus (inputFam q i.val) χ)

private theorem readFn {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (List.ofFn f).getD i.val false = f i := by
  simp [List.getD, i.isLt]

theorem positiveEdge {q : ℕ} (K : Term q) (i j : Fin q)
    (hi : i ∈ K) (hj : j ∈ K) (hij : i.val < j.val) :
    (List.ofFn (positiveBits K)).getD (tri j.val+i.val) false = true := by
  classical
  let t : Fin (tri q) := ⟨tri j.val+i.val,row_lt hij j.isLt⟩
  rw [show tri j.val+i.val = t.val from rfl, readFn]
  simp [positiveBits,t,pairFam i j hij,Plus,pair_subset hi hj]

theorem negativeEdge {q c : ℕ} (χ : Colour q c) (i j : Fin q)
    (hij : i.val < j.val) :
    (List.ofFn (negativeBits χ)).getD (tri j.val+i.val) false = decide (χ i ≠ χ j) := by
  classical
  let t : Fin (tri q) := ⟨tri j.val+i.val,row_lt hij j.isLt⟩
  rw [show tri j.val+i.val = t.val from rfl, readFn]
  have hne : i ≠ j := ne_of_lt (show i < j from hij)
  simp [negativeBits,t,pairFam i j hij,Minus,clean_pair χ hne]

private noncomputable def leaf (d : Params) (i : Fin (tri d.q)) : Params.Signal d :=
  ⟨inputFam d.q i.val,fun K => positiveBits K i,fun χ => negativeBits χ i⟩

private theorem leafGood (d : Params) (h : Params.Regular d) (i : Fin (tri d.q)) :
    Params.Good (Params.zeroLoss d) (leaf d i) := by
  classical
  have htwo := Params.Mtwo d h
  refine ⟨?_,?_,?_,?_⟩
  · change Narrow (inputFam d.q i.val) d.l
    unfold inputFam
    split
    next he =>
      intro X hX
      have hh := Finset.mem_singleton.mp hX
      subst X
      have hc := Finset.card_insert_le he.choose.1 ({he.choose.2} : Term d.q)
      have hl := h.hl
      simp only [Finset.card_singleton] at hc
      omega
    next he => simp [Narrow]
  · change (inputFam d.q i.val).card ≤ d.M
    unfold inputFam
    split <;> simp <;> omega
  · intro K hK hnot hpass
    simpa [leaf,positiveBits] using hpass
  · intro χ hnot hpass
    simpa [leaf,negativeBits] using hpass

private theorem circuitRep (d : Params) (h : Params.Regular d) (D : Circuit)
    (hm : PEqualNP.MetaComplexity.Monotone2 D) :
    ∃ z : Params.Signal d, ∃ e : Params.Loss d,
      Params.Good e z ∧ Params.Cost e (D.size*d.M^2) ∧
      (∀ K, z.pos K = D.eval (List.ofFn (positiveBits K))) ∧
      (∀ χ, z.neg χ = D.eval (List.ofFn (negativeBits χ))) := by
  classical
  let w := List.ofFn (leaf d)
  have hw : ∀ x ∈ w, Params.Good (Params.zeroLoss d) x := by
    intro x hx
    obtain ⟨i,he⟩ := List.mem_ofFn.mp hx
    subst x
    exact leafGood d h i
  have hgs : ∀ g ∈ D.gates, (∃ a, g.op = Params.opOf a) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨hop,hlen⟩ := hm g hg
    have hor : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using hop
    exact ⟨hor.elim (fun he => ⟨true,he⟩) (fun he => ⟨false,he⟩),hlen⟩
  obtain ⟨z,e,hz,he,hp,hn⟩ := Params.simulation h D.output D.gates hgs w
    (Params.zeroLoss d) 0 hw (by simp [Params.Cost,Params.zeroLoss])
  have hstep : Params.step = fun (ws : List Bool) (g : Gate) =>
      ws ++ [g.op.eval (g.inputs.map fun i => ws[i]?.getD false)] := by
    funext ws g
    simp [Params.step, List.getD]
  refine ⟨z,e,hz,by simpa [Circuit.size] using he,?_,?_⟩
  · intro K
    simpa [w,leaf,List.map_ofFn,Circuit.eval,Circuit.wires,hstep,
      Function.comp_def] using hp K
  · intro χ
    simpa [w,leaf,List.map_ofFn,Circuit.eval,Circuit.wires,hstep,
      Function.comp_def] using hn χ

private theorem incompatible (d : Params) (h : Params.Regular d) (hstrong : 2*(d.l*(d.l-1)) ≤ d.c) (D : Circuit)
    (hm : PEqualNP.MetaComplexity.Monotone2 D) (S : Finset (Colour d.q d.c))
    (hS : 8*S.card ≤ 5*d.c^d.q)
    (hp : ∀ K ∈ pool d.q d.k, D.eval (List.ofFn (positiveBits K)) = true)
    (hn : ∀ χ ∉ S, D.eval (List.ofFn (negativeBits χ)) = false)
    (ht : D.size*d.M^2 < d.W) (ht' : 8*(D.size*d.M^2) < 2^d.p) : False := by
  classical
  obtain ⟨z,e,hz,he,hpos,hneg⟩ := circuitRep d h D hm
  let P := pool d.q d.k
  let T := d.c^d.q
  have hPc : 0 < P.card := by
    simpa [P,pool] using (Nat.choose_pos h.hkq)
  have hTc : 0 < T := pow_pos h.hc _
  have hE : e.pos.card < P.card := by
    by_contra! hbad
    have hh := Nat.mul_le_mul_left d.W hbad
    have hh' := Nat.mul_lt_mul_of_pos_right ht hPc
    have hcost := he.1
    change d.W*e.pos.card ≤ D.size*d.M^2*P.card at hcost
    omega
  have hex : ∃ K ∈ P, K ∉ e.pos := by
    by_contra! hsub
    exact (not_le_of_gt hE) (Finset.card_le_card (show P ⊆ e.pos from hsub))
  obtain ⟨K,hK,hok⟩ := hex
  obtain ⟨X,hX,hXK⟩ := hz.2.2.1 K hK hok ((hpos K).trans (hp K hK))
  let U : Finset (Colour d.q d.c) := Finset.univ
  let B := U.filter fun χ => ¬ Clean χ X
  have hU : U.card = T := by simp [U,T]
  have hB : 4*B.card ≤ T := by
    rw [← hU]
    apply quarter h.hc hstrong U ∅ X (hz.1 X hX)
    · intro χ hχ
      simp [Clean]
    · intro χ hχ i hi hiA v
      exact Finset.mem_univ _
  have hN : 8*e.neg.card < T := by
    have hh := Nat.mul_le_mul_left 8 he.2
    have hh' := Nat.mul_lt_mul_of_pos_right ht' hTc
    have hp2 : 0 < 2^d.p := by positivity
    by_contra! hbad
    have hh'' := Nat.mul_le_mul_left (2^d.p) hbad
    change 8*(2^d.p*e.neg.card) ≤ 8*(D.size*d.M^2*T) at hh
    nlinarith only [hh,hh',hh'']
  have hsub : U ⊆ B ∪ (S ∪ e.neg) := by
    intro χ hχ
    by_cases hclean : Clean χ X
    · by_cases hs : χ ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hs)
      · by_cases hne : χ ∈ e.neg
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hne)
        · have hv := hz.2.2.2 χ hne ⟨X,hX,hclean⟩
          have hf := (hneg χ).trans (hn χ hs)
          rw [hf] at hv
          contradiction
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hχ,hclean⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le B (S ∪ e.neg)
  have h3 := Finset.card_union_le S e.neg
  change 8*S.card ≤ 5*T at hS
  omega

theorem floorBound (q k l c : ℕ) (D : Circuit)
    (hl : 2 ≤ l) (hcl : 2*(l*(l-1)) ≤ c)
    (hm : PEqualNP.MetaComplexity.Monotone2 D) (S : Finset (Colour q c))
    (hS : 8*S.card ≤ 5*c^q)
    (hp : ∀ K ∈ pool q k, D.eval (List.ofFn (positiveBits K)) = true)
    (hn : ∀ χ ∉ S, D.eval (List.ofFn (negativeBits χ)) = false) :
    (q / (4*k*l^4*(Nat.log 2 q+1)^2))^l ≤ D.size := by
  classical
  have hlpos : 0 < l := by omega
  by_cases hk0 : k = 0
  · subst k
    simp [Nat.zero_pow hlpos]
  have hk : 0 < k := by omega
  let L := Nat.log 2 q+1
  let p := 2*l*L
  let m := l*p
  let a := q/(4*k*l^4*L^2)
  let d : Params := ⟨q,k,l,c,p⟩
  have hL : 0 < L := Nat.succ_pos _
  have hp2 : 2 ≤ p := by
    dsimp [p]
    have hh := Nat.mul_le_mul_left (2*l) (show 1 ≤ L by omega)
    omega
  have hm2 : 2 ≤ m := by dsimp [m]; nlinarith
  have hden : 4*k*l^4*L^2 = k*m^2 := by dsimp [m,p]; ring
  by_contra hfloor
  have hsmall : D.size < a^l := lt_of_not_ge hfloor
  have ha : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, Nat.zero_pow hlpos] at hsmall
    exact (Nat.not_lt_zero _) hsmall
  have hprod : a*(k*m^2) ≤ q := by
    have hh := Nat.div_mul_le_self q (4*k*l^4*L^2)
    change a*(4*k*l^4*L^2) ≤ q at hh
    rwa [hden] at hh
  have hbase : a*m^2 ≤ q/k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    calc
      a*m^2*k = a*(k*m^2) := by ring
      _ ≤ q := hprod
  have hmpos : 0 < m^2 := pow_pos (by omega) _
  have hkq : k ≤ q := by
    have h1 := Nat.mul_le_mul_left k (show 1 ≤ m^2 by omega)
    have h2 := Nat.mul_le_mul_right (k*m^2) (show 1 ≤ a by omega)
    omega
  have hcost : D.size*d.M^2 < d.W := by
    have hM : 0 < d.M^2 := by
      change 0 < (m^l)^2
      positivity
    calc
      D.size*d.M^2 < a^l*d.M^2 := Nat.mul_lt_mul_of_pos_right hsmall hM
      _ = (a*m^2)^l := by
        change a^l*(m^l)^2 = (a*m^2)^l
        rw [mul_pow a (m^2) l, ← pow_mul m l 2, ← pow_mul m 2 l,
          Nat.mul_comm l 2]
      _ ≤ _ := Nat.pow_le_pow_left hbase l
  have hq : q < 2^L := by
    dsimp [L]
    first | exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) q | exact?
  have hq2 : 2 ≤ q := by
    have hh := Nat.mul_le_mul_left m (show 1 ≤ m by omega)
    have h1 := Nat.mul_le_mul_right (m^2) (show 1 ≤ k by omega)
    have h2 := Nat.mul_le_mul_right (k*m^2) (show 1 ≤ a by omega)
    rw [← pow_two] at hh
    omega
  have hL2 : 2 ≤ L := by
    by_contra! hbad
    have he : L = 1 := by omega
    rw [he,pow_one] at hq
    omega
  have hlL : 3 ≤ L*l := by nlinarith
  have h8 : 8 ≤ 2^(L*l) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hlL
  have hW : d.W ≤ 2^(L*l) := by
    change (q/k)^l ≤ _
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((Nat.div_le_self q k).trans hq.le) l
  have hnegcost : 8*(D.size*d.M^2) < 2^p := by
    calc
      8*(D.size*d.M^2) < 8*d.W := Nat.mul_lt_mul_of_pos_left hcost (by decide)
      _ ≤ 2^(L*l)*2^(L*l) := Nat.mul_le_mul h8 hW
      _ = 2^p := by rw [← pow_add]; congr 1 <;> dsimp [p] <;> ring
  have hc : 0 < c := by
    have hh : 0 < l*(l-1) := Nat.mul_pos hlpos (by omega)
    omega
  have hr : Params.Regular d := ⟨hk,hkq,hl,hp2,hc,by change l*(l-1) ≤ c; omega⟩
  exact incompatible d hr hcl D hm S hS hp hn hcost hnegcost

end PEqualNP.Outside.L_clb_811_aux.MonotoneBound

namespace PEqualNP.Outside.L_clb_811_aux

theorem MonotoneBound :
∀ (q k l c : ℕ) (D : PEqualNP.CircuitLowerBounds.Circuit),
  2 ≤ l → 2 * (l * (l - 1)) ≤ c →
  PEqualNP.MetaComplexity.Monotone2 D →
  (∀ x : Fin (q * (q - 1) / 2) → Bool,
    (∃ K : Finset (Fin q), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
    D.eval (List.ofFn x) = true) →
  (∃ S : Finset (Fin q → Fin c), 8 * S.card ≤ 5 * c ^ q ∧
    ∀ χ : Fin q → Fin c, χ ∉ S → ∀ x : Fin (q * (q - 1) / 2) → Bool,
      (∀ i j : Fin q, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = decide (χ i ≠ χ j)) →
      D.eval (List.ofFn x) = false) →
  (q / (4 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l ≤ D.size := by
  intro q k l c D hl hcl hm hp hn
  obtain ⟨S,hS,hr⟩ := hn
  apply PEqualNP.Outside.L_clb_811_aux.MonotoneBound.floorBound q k l c D hl hcl hm S hS
  · intro K hK
    apply hp
    refine ⟨K,PEqualNP.Outside.L_clb_811_aux.MonotoneBound.mem_pool.mp hK,?_⟩
    intro i hi j hj hij
    exact PEqualNP.Outside.L_clb_811_aux.MonotoneBound.positiveEdge K i j hi hj hij
  · intro χ hχ
    apply hr χ hχ
    intro i j hij
    exact PEqualNP.Outside.L_clb_811_aux.MonotoneBound.negativeEdge χ i j hij

end PEqualNP.Outside.L_clb_811_aux

namespace PEqualNP.Outside.L_clb_811_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Halve Graph

def affine (q n : ℕ) (hn : 0 < n) (l : Fin n × Fin n) (i : Fin q) : Fin (q*n) :=
  ⟨i.val*n+Count.value l i.val,by
    have h := Nat.mod_lt (l.1.val+l.2.val*i.val) hn
    change Count.value l i.val < n at h
    have hh : (i.val+1)*n ≤ q*n := Nat.mul_le_mul_right n i.isLt
    rw [Nat.add_mul,one_mul] at hh
    omega⟩

theorem affineOrder {q n : ℕ} {hn : 0 < n} (l : Fin n × Fin n) :
    StrictMono (affine q n hn l) := by
  intro i j h
  change i.val*n+Count.value l i.val < j.val*n+Count.value l j.val
  have hi : Count.value l i.val < n := Nat.mod_lt _ hn
  have he : (i.val+1)*n ≤ j.val*n := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul,one_mul] at he
  omega

def coord {q n : ℕ} (hn : 0 < n) (i : Fin (q*n)) : Fin q × Fin n :=
  (⟨i.val/n,(Nat.div_lt_iff_lt_mul hn).mpr i.isLt⟩,⟨i.val % n,Nat.mod_lt _ hn⟩)

theorem coord_inj {q n : ℕ} (hn : 0 < n) : Function.Injective (@coord q n hn) := by
  intro i j h
  apply Fin.ext
  have hi : i.val/n=j.val/n := congrArg (fun p : Fin q × Fin n => p.1.val) h
  have hj : i.val % n=j.val % n := congrArg (fun p : Fin q × Fin n => p.2.val) h
  have h₁ := Nat.mod_add_div i.val n
  have h₂ := Nat.mod_add_div j.val n
  rw [hi,hj] at h₁
  omega

theorem coord_affine {q n : ℕ} (hn : 0 < n) (l : Fin n × Fin n) (i : Fin q) :
    coord hn (affine q n hn l i)=(i,⟨Count.value l i.val,Nat.mod_lt _ hn⟩) := by
  have hv : Count.value l i.val < n := Nat.mod_lt _ hn
  apply Prod.ext <;> apply Fin.ext
  · change (i.val*n+Count.value l i.val)/n=i.val
    rw [Nat.mul_comm, Nat.add_comm,Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt hv,zero_add]
  · change (i.val*n+Count.value l i.val) % n=Count.value l i.val
    rw [Nat.mul_comm, Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]

def Mark {q n c : ℕ} (ω : Fin n × Fin n → Fin q → Fin c)
    (hn : 0 < n) (L : Finset (Fin n × Fin n)) (e : Fin (row (q*n))) : Prop :=
  ∃ l∈L, ∃ i j : Fin q, ∃ hij : i < j,
    e=edge (affine q n hn l i) (affine q n hn l j) (affineOrder l hij) ∧ ω l i ≠ ω l j

noncomputable def vals {q n c : ℕ} (ω : Fin n × Fin n → Fin q → Fin c)
    (hn : 0 < n) (L : Finset (Fin n × Fin n)) : Fin (row (q*n))→Bool := by
  classical
  exact fun i => decide (Mark ω hn L i)

theorem val_spec {q n c : ℕ} (ω : Fin n × Fin n → Fin q → Fin c)
    (hn : 0 < n) (L : Finset (Fin n × Fin n)) (e : Fin (row (q*n))) :
    vals ω hn L e=true ↔ Mark ω hn L e := by
  classical
  simp [vals]

theorem val_mono {q n c : ℕ} (ω : Fin n × Fin n → Fin q → Fin c)
    (hn : 0 < n) {A B : Finset (Fin n × Fin n)} (h : A ⊆ B) :
    LeF (vals ω hn A) (vals ω hn B) := by
  intro e he
  obtain ⟨l,hl,i,j,hij,hp,hc⟩ := (val_spec _ _ _ _).mp he
  exact (val_spec _ _ _ _).mpr ⟨l,h hl,i,j,hij,hp,hc⟩

theorem distinct_line {q n : ℕ} {hn : 0 < n} (hn2 : 2 ≤ n) (hq : q ≤ n.minFac)
    {l l' : Fin n × Fin n} {a b i j : Fin q} (hab : a ≠ b)
    (ha : affine q n hn l a=affine q n hn l' i)
    (hb : affine q n hn l b=affine q n hn l' j) : l=l' := by
  have h₁ := congrArg (coord hn) ha
  have h₂ := congrArg (coord hn) hb
  rw [coord_affine,coord_affine] at h₁ h₂
  have ha' : a=i := congrArg Prod.fst h₁
  have hb' : b=j := congrArg Prod.fst h₂
  subst i; subst j
  exact Count.linesEq hn2 hq hab
    (congrArg (fun p : Fin q × Fin n => p.2.val) h₁)
    (congrArg (fun p : Fin q × Fin n => p.2.val) h₂)

theorem nonclique {q n c k : ℕ} (ω : Fin n × Fin n → Fin q → Fin c)
    (hn : 0 < n)
    (h : ¬ ∃ K : Finset (Fin q × Fin n), K.card=k ∧
      ∀ u∈K, ∀ v∈K, u ≠ v → ∃ l : Fin n × Fin n,
        u.2.val=Count.value l u.1.val ∧ v.2.val=Count.value l v.1.val ∧ ω l u.1 ≠ ω l v.1) :
    ¬ Clique (q*n) k (vals ω hn Finset.univ) := by
  rintro ⟨S,hS,hK⟩
  let e : Fin (q*n) ↪ Fin q × Fin n := ⟨coord hn,coord_inj hn⟩
  apply h
  refine ⟨S.map e,by rw [Finset.card_map,hS],?_⟩
  intro a ha b hb hab
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
  have hne : i ≠ j := fun he => hab (congrArg e he)
  have one (i j : Fin (q*n)) (hi : i∈S) (hj : j∈S) (hij : i < j) :
      ∃ l : Fin n × Fin n, (coord hn i).2.val=Count.value l (coord hn i).1.val ∧
        (coord hn j).2.val=Count.value l (coord hn j).1.val ∧
        ω l (coord hn i).1 ≠ ω l (coord hn j).1 := by
    obtain ⟨l,_,a,b,hab,he,hc⟩ := (val_spec _ _ _ _).mp (hK i hi j hj hij)
    obtain ⟨rfl,rfl⟩ := edge_inj he
    exact ⟨l,by rw [coord_affine],by rw [coord_affine],by simpa only [coord_affine] using hc⟩
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact one i j hi hj hij
  · obtain ⟨l,hl,hr,hc⟩ := one j i hj hi hji
    exact ⟨l,hr,hl,Ne.symm hc⟩

set_option maxHeartbeats 1000000 in
theorem prefix_plan (n T : ℕ) :
    ∀ C : Circuit,FanInTwo C → notCount C ≤ T →
      ∃ M : ℕ→Circuit,
        (∀ i,Monotone2 (M i) ∧ (M i).size ≤ C.size+T) ∧
        ∀ (P : (Fin n→Bool)→Prop) (G : ℕ→Fin n→Bool),
        (∀ i j,i ≤ j → LeF (G i) (G j)) →
        (∀ x,LeF (G 0) x → P x → C.eval (List.ofFn x)=true) →
        (∀ x,LeF (G 0) x → LeF x (G (2^T)) → ¬P x → C.eval (List.ofFn x)=false) →
        ∃ i, i < 2^T ∧
          (∀ x,LeF (G i) x → P x → (M i).eval (List.ofFn x)=true) ∧
          (∀ x,LeF (G i) x → LeF x (G (i+1)) → ¬P x → (M i).eval (List.ofFn x)=false) := by
  induction T with
  | zero =>
    intro C hC hT
    refine ⟨fun _=>C,fun _=>⟨mono2_of C hC (by omega),by simp⟩,?_⟩
    intro P G _ hY hN
    exact ⟨0,by decide,hY,by simpa using hN⟩
  | succ T ih =>
    intro C hC hT
    have ht : 2^T < 2^(T+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have double : 2^(T+1)=2^T+2^T := by rw [pow_succ,mul_two]
    by_cases hz : notCount C ≤ T
    · obtain ⟨M,hM,hP⟩ := ih C hC hz
      refine ⟨M,fun i=>⟨(hM i).1,(hM i).2.trans (by omega)⟩,?_⟩
      intro P G hG hY hN
      obtain ⟨i,hi,h₁,h₂⟩ := hP P G hG hY (fun x hx hg hp =>
        hN x hx (fun a ha=>hG _ _ ht.le a (hg a ha)) hp)
      exact ⟨i,hi.trans ht,h₁,h₂⟩
    · obtain ⟨test,C₀,C₁,htm,hC₀,hS₀,hT₀,hE₀,hC₁,hS₁,hT₁,hE₁,hE₂⟩ :=
        split n C hC (by omega)
      obtain ⟨M₀,hM₀,hA₀⟩ := ih C₀ hC₀ (by omega)
      obtain ⟨M₁,hM₁,hA₁⟩ := ih C₁ hC₁ (by omega)
      let M := fun i : ℕ=>if i < 2^T then M₁ i else M₀ (i-2^T)
      refine ⟨M,?_,?_⟩
      · intro i
        by_cases hi : i < 2^T
        · dsimp [M]
          rw [if_pos hi]
          exact ⟨(hM₁ _).1,(hM₁ _).2.trans (by omega)⟩
        · dsimp [M]
          rw [if_neg hi]
          exact ⟨(hM₀ _).1,(hM₀ _).2.trans (by omega)⟩
      · intro P G hG hY hN
        by_cases hs : test (G (2^T))=true
        · let K := fun i=>G (2^T+i)
          have hm : ∀ i j,i ≤ j → LeF (K i) (K j) := fun i j h=>hG _ _ (by omega)
          have hl : K 0=G (2^T) := by simp [K]
          have hr : K (2^T)=G (2^(T+1)) := by dsimp [K]; rw [double]
          obtain ⟨i,hi,hp,hn⟩ := hA₀ P K hm (by
            intro x hx hp
            rw [hl] at hx
            rw [hE₀ x (htm _ _ hx hs)]
            exact hY x (fun i hi=>hx i (hG 0 _ (Nat.zero_le _) i hi)) hp)
            (by
              intro x hx hxx hp
              rw [hl] at hx
              rw [hr] at hxx
              rw [hE₀ x (htm _ _ hx hs)]
              exact hN x (fun i hi=>hx i (hG 0 _ (Nat.zero_le _) i hi)) hxx hp)
          refine ⟨2^T+i,by rw [double]; omega,?_⟩
          have hM : M (2^T+i)=M₀ i := by
            dsimp [M]
            rw [if_neg (by omega : ¬2^T+i < 2^T),Nat.add_sub_cancel_left]
          rw [hM]
          constructor
          · exact hp
          · simpa only [K,←Nat.add_assoc] using hn
        · obtain ⟨i,hi,hp,hn⟩ := hA₁ P G hG (by
            intro x hx hp
            cases he : test x
            · rw [hE₁ x he]; exact hY x hx hp
            · exact hE₂ x he) (by
              intro x hx hxx hp
              have hh : test x=false := by
                cases he : test x
                · rfl
                · exact (hs (htm _ _ hxx he)).elim
              rw [hE₁ x hh]
              exact hN x hx (fun a ha=>hG _ _ ht.le a (hxx a ha)) hp)
          refine ⟨i,hi.trans ht,?_⟩
          simpa [M,hi] using And.intro hp hn

theorem bool_agree {b c : Bool} (h : b=true ↔ c=true) : b=c := by
  cases b <;> cases c <;> simp_all

theorem val_agree {q n c : ℕ} (ω ω' : Fin n×Fin n→Fin q→Fin c) (hn : 0 < n)
    (A : Finset (Fin n×Fin n)) (h : ∀ t ∈ A,ω t=ω' t) :
    vals ω hn A=vals ω' hn A := by
  funext e
  apply bool_agree
  constructor <;> intro hh
  · obtain ⟨l,hl,i,j,hij,he,hc⟩ := (val_spec _ _ _ _).mp hh
    exact (val_spec _ _ _ _).mpr ⟨l,hl,i,j,hij,he,by rwa [←h l hl]⟩
  · obtain ⟨l,hl,i,j,hij,he,hc⟩ := (val_spec _ _ _ _).mp hh
    exact (val_spec _ _ _ _).mpr ⟨l,hl,i,j,hij,he,by rwa [h l hl]⟩

def isPositive {v : ℕ} (k : ℕ) (C : Circuit) (h : Fin (row v)→Bool) : Prop :=
  ∀ x,LeF h x → Clique v k x → C.eval (List.ofFn x)=true

set_option maxHeartbeats 1000000 in
theorem restrict_all {q n c k : ℕ} (ω : Fin n×Fin n→Fin q→Fin c)
    (hn : 0 < n) (hn2 : 2 ≤ n) (hq : q ≤ n.minFac)
    (A : Finset (Fin n×Fin n)) (l : Fin n×Fin n) (hl : l ∉ A)
    (M : Circuit) (hm : Monotone2 M)
    (hp : isPositive k M (vals ω hn A)) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ M.size+2 ∧
      (∀ y,Clique q k y → D.eval (List.ofFn y)=true) ∧
      ∀ χ : Fin q→Fin c,∀ y,
        (∀ i j : Fin q, ∀ hij : i < j,y (edge i j hij)=decide (χ i≠χ j)) →
        D.eval (List.ofFn y)=M.eval (List.ofFn (vals (Function.update ω l χ) hn (insert l A)))
 := by
  classical
  let h := vals ω hn A
  have hh : LeF h (vals ω hn A) := fun _ ht => ht
  let corr (e : Fin (row (q*n))) (f : Fin (row q)) : Prop :=
    ∃ i j : Fin q, ∃ hij : i < j, f=edge i j hij ∧
      e=edge (affine q n hn l i) (affine q n hn l j) (affineOrder l hij)
  have corr_unique (e : Fin (row (q*n))) (f f' : Fin (row q))
      (hf : corr e f) (hf' : corr e f') : f=f' := by
    obtain ⟨i,j,hij,rfl,he⟩ := hf
    obtain ⟨i',j',hij',rfl,he'⟩ := hf'
    obtain ⟨ha,hb⟩ := edge_inj (he.symm.trans he')
    have hi := (affineOrder l).injective ha
    have hj := (affineOrder l).injective hb
    subst i'
    subst j'
    rfl
  have old_dis (e : Fin (row (q*n))) (f : Fin (row q)) (hf : corr e f) : h e=false := by
    cases he : h e
    · rfl
    · obtain ⟨u,hu,i,j,hij,he',hc⟩ := (val_spec _ _ _ _).mp (hh _ he)
      obtain ⟨a,b,hab,_,hf'⟩ := hf
      obtain ⟨h₁,h₂⟩ := edge_inj (hf'.symm.trans he')
      exact (hl ((distinct_line hn2 hq (Ne.symm (ne_of_gt hab)) h₁ h₂).symm ▸ hu)).elim
  let g (e : Fin (row (q*n))) : Sum Bool (Fin (row q)) :=
    if he : ∃ f, corr e f then Sum.inr (Classical.choose he) else Sum.inl (h e)
  have hg₁ (e : Fin (row (q*n))) (f : Fin (row q)) (hf : corr e f) : g e=Sum.inr f := by
    have he : ∃ a, corr e a := ⟨f,hf⟩
    dsimp only [g]
    rw [dif_pos he, corr_unique e _ _ (Classical.choose_spec he) hf]
  have hg₂ (e : Fin (row (q*n))) (hE : ¬∃ f, corr e f) : g e=Sum.inl (h e) := by simp [g,hE]
  obtain ⟨D,hD,hsize,hEval⟩ := restrictCircuit M hm g
  let Z (y : Fin (row q)→Bool) (e : Fin (row (q*n))) := (g e).elim id y
  have hZ (y : Fin (row q)→Bool) : LeF h (Z y) := by
    intro e he
    have hnot : ¬∃ f, corr e f := fun ⟨f,hf⟩ => by rw [old_dis e f hf] at he; contradiction
    exact (by dsimp [Z]; rw [hg₂ e hnot]; exact he)
  refine ⟨D,hD,hsize,?_,?_⟩
  · intro y hy
    rw [hEval]
    apply hp (Z y) (hZ y)
    obtain ⟨S,hS,hEd⟩ := hy
    let g₀ : Fin q ↪ Fin (q*n) := ⟨affine q n hn l,(affineOrder l).injective⟩
    refine ⟨S.map g₀,by rw [Finset.card_map,hS],?_⟩
    intro a ha b hb hab
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    have hm : StrictMono (affine q n hn l) := affineOrder l
    have hij : i < j := hm.lt_iff_lt.mp (show affine q n hn l i < affine q n hn l j from hab)
    have he : corr (edge (g₀ i) (g₀ j) hab) (edge i j hij) := ⟨i,j,hij,rfl,rfl⟩
    change (g (edge (g₀ i) (g₀ j) hab)).elim id y=true
    rw [hg₁ _ _ he]
    exact hEd i hi j hj hij
  · intro χ y hy
    have he : Z y = vals (Function.update ω l χ) hn (insert l A) := by
      funext e
      apply bool_agree
      constructor
      · intro he
        by_cases hC : ∃ f,corr e f
        · obtain ⟨f,hf⟩ := hC
          have hC' := hg₁ e f hf
          obtain ⟨i,j,hij,hf₁,hf₂⟩ := hf
          change (g e).elim id y=true at he
          rw [hC',hf₁] at he
          change y (edge i j hij)=true at he
          rw [hy i j hij] at he
          exact (val_spec _ _ _ _).mpr ⟨l,Finset.mem_insert_self _ _,i,j,hij,hf₂,by
            simpa using of_decide_eq_true he⟩
        · change (g e).elim id y=true at he
          rw [hg₂ e hC] at he
          obtain ⟨u,hu,i,j,hij,he₀,hne⟩ := (val_spec _ _ _ _).mp he
          have hne' : u≠l := fun h=>hl (h ▸ hu)
          exact (val_spec _ _ _ _).mpr ⟨u,Finset.mem_insert_of_mem hu,i,j,hij,he₀,by
            simpa [Function.update_of_ne hne'] using hne⟩
      · intro he
        obtain ⟨u,hu,i,j,hij,he₀,hne⟩ := (val_spec _ _ _ _).mp he
        by_cases hU : u=l
        · subst u
          change (g e).elim id y=true
          rw [hg₁ _ _ ⟨i,j,hij,rfl,he₀⟩]
          exact (hy i j hij).trans (decide_eq_true (by simpa using hne))
        · have hua : u ∈ A := (Finset.mem_insert.mp hu).resolve_left hU
          have hh : h e=true := (val_spec _ _ _ _).mpr ⟨u,hua,i,j,hij,he₀,by
            simpa [Function.update_of_ne hU] using hne⟩
          have hF : ¬∃ f,corr e f := fun ⟨f,hf⟩=>by rw [old_dis e f hf] at hh; contradiction
          change (g e).elim id y=true
          rw [hg₂ e hF]
          exact hh
    exact (hEval y).trans (congrArg (fun x=>M.eval (List.ofFn x)) he)

namespace Scan

open scoped Classical

variable {A B : Type} [DecidableEq A] [Fintype A]

def universeSize (A : Type) [Fintype A] := Fintype.card A

abbrev Key (A : Type) [Fintype A] := A ≃ Fin (universeSize A)

def localTest (ok : (A→B)→List A→A→Prop) : Prop :=
  ∀ σ τ (s : List A) a,(∀ x, x ∈ s ∨ x=a → σ x=τ x) → (ok σ s a ↔ ok τ s a)

noncomputable def record (e : Key A) (m : ℕ) (ok : (A→B)→List A→A→Prop) (σ : A→B) : ℕ→List A
  | 0 => []
  | j+1 =>
    let s := record e m ok σ j
    if h : j < universeSize A then
      let a := e.symm ⟨j,h⟩
      if s.length < m ∧ ok σ s a then s++[a] else s
    else s

def rankOf (e : Key A) (a : A) : ℕ := (e a).val

section

variable (e : Key A) (m : ℕ) (ok : (A→B)→List A→A→Prop)

theorem step_true {σ : A→B} {j : ℕ} (h : j < universeSize A)
    (hm : (record e m ok σ j).length < m) (hh : ok σ (record e m ok σ j) (e.symm ⟨j,h⟩)) :
    record e m ok σ (j+1)=record e m ok σ j++[e.symm ⟨j,h⟩] := by
  rw [record,dif_pos h]
  exact if_pos ⟨hm,hh⟩

theorem step_false {σ : A→B} {j : ℕ} (h : j < universeSize A)
    (hh : ¬((record e m ok σ j).length < m ∧ ok σ (record e m ok σ j) (e.symm ⟨j,h⟩))) :
    record e m ok σ (j+1)=record e m ok σ j := by
  rw [record,dif_pos h]
  exact if_neg hh

theorem record_length (σ : A→B) : ∀ j, (record e m ok σ j).length ≤ m := by
  intro j
  induction j with
  | zero => simp [record]
  | succ j ih =>
    by_cases hj : j < universeSize A
    · by_cases hp : (record e m ok σ j).length < m ∧ ok σ (record e m ok σ j) (e.symm ⟨j,hj⟩)
      · rw [step_true e m ok hj hp.1 hp.2,List.length_append,List.length_singleton]
        omega
      · rwa [step_false e m ok hj hp]
    · simpa [record,hj] using ih

theorem record_earlier (σ : A→B) : ∀ j a, a ∈ record e m ok σ j → rankOf e a < j := by
  intro j
  induction j with
  | zero => simp [record]
  | succ j ih =>
    intro a ha
    by_cases hj : j < universeSize A
    · by_cases hp : (record e m ok σ j).length < m ∧ ok σ (record e m ok σ j) (e.symm ⟨j,hj⟩)
      · rw [step_true e m ok hj hp.1 hp.2,List.mem_append,List.mem_singleton] at ha
        rcases ha with ha|rfl
        · exact (ih _ ha).trans (Nat.lt_succ_self _)
        · simp [rankOf]
      · rw [step_false e m ok hj hp] at ha
        exact (ih _ ha).trans (Nat.lt_succ_self _)
    · have ha' : a ∈ record e m ok σ j := by simpa [record,hj] using ha
      exact (ih _ ha').trans (Nat.lt_succ_self _)

theorem record_agree (hloc : localTest ok) (σ τ : A→B) :
    ∀ j, (∀ a,rankOf e a < j → σ a=τ a) → record e m ok σ j=record e m ok τ j := by
  intro j
  induction j with
  | zero => simp [record]
  | succ j ih =>
    intro ht
    have hs := ih (fun a ha=>ht a (ha.trans (Nat.lt_succ_self _)))
    by_cases hj : j < universeSize A
    · let a := e.symm ⟨j,hj⟩
      have h := hloc σ τ (record e m ok σ j) a (fun x hx=>ht x (by
        rcases hx with hx|rfl
        · exact (record_earlier e m ok σ j _ hx).trans (Nat.lt_succ_self _)
        · simp [a,rankOf]))
      simp only [record,dif_pos hj]
      rw [←hs]
      by_cases hh : (record e m ok σ j).length < m ∧ ok σ (record e m ok σ j) a
      · have hh' : (record e m ok σ j).length < m ∧ ok τ (record e m ok σ j) a := ⟨hh.1,h.mp hh.2⟩
        rw [if_pos hh,if_pos hh']
      · have hh' : ¬((record e m ok σ j).length < m ∧ ok τ (record e m ok σ j) a) :=
          fun hp=>hh ⟨hp.1,h.mpr hp.2⟩
        rw [if_neg hh,if_neg hh']
    · simp [record,hj,hs]

def succeeded (σ : A→B) (j : ℕ) : Prop :=
  if h : j < universeSize A then
    let s := record e m ok σ j
    m ≤ s.length ∨ ok σ s (e.symm ⟨j,h⟩)
  else False

theorem success_def (σ : A→B) (j : Fin (universeSize A)) :
    succeeded e m ok σ j.val ↔ m ≤ (record e m ok σ j.val).length ∨
      ok σ (record e m ok σ j.val) (e.symm j) := by
  simp [succeeded,j.isLt]

noncomputable def tall (σ : A→B) (j : ℕ) :=
  ∑ i ∈ Finset.range j,(if succeeded e m ok σ i then 1 else 0 : ℕ)

theorem tall_le (σ : A→B) (j : ℕ) : tall e m ok σ j ≤ j := by
  calc
    _ ≤ ∑ i ∈ Finset.range j,(1:ℕ) := Finset.sum_le_sum (fun _ _=>by split <;> omega)
    _ = _ := by simp

theorem not_done_tally (σ : A→B) : ∀ j ≤ universeSize A,
    (record e m ok σ j).length < m → tall e m ok σ j=(record e m ok σ j).length := by
  intro j
  induction j with
  | zero => simp [tall,record]
  | succ j ih =>
    intro hj hc
    have h : j < universeSize A := by omega
    let s := record e m ok σ j
    let a := e.symm (⟨j,h⟩ : Fin (universeSize A))
    have hb : s.length < m := by
      by_contra! ht
      have he := step_false e m ok (σ:=σ) h (by change ¬(s.length < m ∧ ok σ s a); omega)
      rw [he] at hc
      exact (not_lt_of_ge ht) hc
    have e₀ := ih (by omega) hb
    have hh : succeeded e m ok σ j ↔ ok σ s a := (success_def e m ok σ ⟨j,h⟩).trans
      (or_iff_right (not_le_of_gt hb))
    by_cases hh' : ok σ s a
    · rw [step_true e m ok h hb hh',tall,Finset.sum_range_succ,if_pos (hh.mpr hh'),List.length_append,
         List.length_singleton]
      exact congrArg (·+1) e₀
    · rw [step_false e m ok h (fun hp=>hh' hp.2),tall,Finset.sum_range_succ,if_neg (fun he=>hh' (hh.mp he)),add_zero]
      exact e₀

theorem get_history (σ : A→B) :
    ∀ j,∀ i : ℕ,∀ hi : i < (record e m ok σ j).length,
      ∃ t : Fin (universeSize A), t.val < j ∧
        record e m ok σ t.val=(record e m ok σ j).take i ∧
        (record e m ok σ j)[i]'hi=e.symm t ∧
        ok σ (record e m ok σ t.val) (e.symm t) := by
  intro j
  induction j with
  | zero => simp [record]
  | succ j ih =>
    intro i hi
    by_cases ht : j < universeSize A
    · by_cases hp : (record e m ok σ j).length < m ∧ ok σ (record e m ok σ j) (e.symm ⟨j,ht⟩)
      · let s := record e m ok σ j
        let a := e.symm (⟨j,ht⟩ : Fin (universeSize A))
        have hstep : record e m ok σ (j+1)=s++[a] := step_true e m ok ht hp.1 hp.2
        revert hi
        rw [hstep]
        intro hi
        by_cases hv : i < s.length
        · obtain ⟨t,htt,h₁,h₂,h₃⟩ := ih i hv
          refine ⟨t,htt.trans (Nat.lt_succ_self _),?_,?_,h₃⟩
          · rw [List.take_append_of_le_length hv.le]
            exact h₁
          · rw [List.getElem_append_left hv]
            exact h₂
        · have he : i=s.length := by simp only [List.length_append,List.length_singleton] at hi; omega
          subst i
          refine ⟨⟨j,ht⟩,Nat.lt_succ_self _,?_,?_,hp.2⟩
          · simp [s]
          · simp [a]
      · have he := step_false e m ok (σ:=σ) ht hp
        revert hi
        rw [he]
        intro hi
        obtain ⟨t,ht,h₁,h₂,h₃⟩ := ih i hi
        exact ⟨t,ht.trans (Nat.lt_succ_self _),h₁,h₂,h₃⟩
    · have he : record e m ok σ (j+1)=record e m ok σ j := by simp [record,ht]
      revert hi
      rw [he]
      intro hi
      obtain ⟨t,ht,h₁,h₂,h₃⟩ := ih i hi
      exact ⟨t,ht.trans (Nat.lt_succ_self _),h₁,h₂,h₃⟩

end

section Average

variable [Fintype B] [DecidableEq B]

noncomputable def act {α : Type} (S : Finset α) (p : α→Prop) := S.filter p

theorem mem_act {α : Type} {S : Finset α} {p : α→Prop} {a : α} :
    a ∈ act S p ↔ a ∈ S ∧ p a := Finset.mem_filter

noncomputable def yesCount {α : Type} [Fintype α] (p : α→Prop) : ℕ := (act Finset.univ p).card

theorem yes_sum {α : Type} [Fintype α] (p : α→Prop) :
    yesCount p=∑ x : α,(if p x then 1 else 0 : ℕ) := by
  unfold yesCount act
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

def flipAt (a : A) : Equiv.Perm ((A→B)×B) where
  toFun z := (Function.update z.1 a z.2,z.1 a)
  invFun z := (Function.update z.1 a z.2,z.1 a)
  left_inv z := by
    apply Prod.ext
    · funext x
      by_cases hx : x=a
      · subst x; simp
      · simp [Function.update_of_ne hx]
    · simp
  right_inv z := by
    apply Prod.ext
    · funext x
      by_cases hx : x=a
      · subst x; simp
      · simp [Function.update_of_ne hx]
    · simp

theorem one_coordinate (a : A) (P : (A→B)→Prop) (hB : 0 < Fintype.card B)
    (h : ∀ σ : A→B,5*Fintype.card B ≤ 8*yesCount (fun x=>P (Function.update σ a x))) :
    5*Fintype.card (A→B) ≤ 8*yesCount P := by
  classical
  have eq : ∑ σ : A→B,yesCount (fun x=>P (Function.update σ a x)) =
      yesCount P*Fintype.card B := by
    let f (z : (A→B)×B) : ℕ := if P z.1 then 1 else 0
    have hm := Equiv.sum_comp (flipAt a) f
    simp only [Fintype.sum_prod_type] at hm
    have hx (σ : A→B) : (∑ x : B,f (flipAt a (σ,x)))=yesCount (fun x=>P (Function.update σ a x)) := by
      rw [yes_sum]
      rfl
    have hy : (∑ σ : A→B,∑ x : B,f (σ,x)) = yesCount P*Fintype.card B := by
      have eq (σ : A→B) : (∑ x : B,f (σ,x))=(if P σ then 1 else 0)*Fintype.card B := by
        by_cases h : P σ <;> simp [f,h]
      simp_rw [eq,←Finset.sum_mul]
      rw [yes_sum]
    simpa only [hx,hy] using hm
  have he : 5*Fintype.card (A→B)*Fintype.card B ≤ (8*yesCount P)*Fintype.card B := by
    calc
      _ = ∑ _σ : A→B,5*Fintype.card B := by simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
      _ ≤ ∑ σ : A→B,8*yesCount (fun x=>P (Function.update σ a x)) := Finset.sum_le_sum fun σ _=>h σ
      _ = _ := by rw [←Finset.mul_sum,eq,Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right he hB

set_option maxHeartbeats 1000000 in
theorem success_average (e : Key A) (m : ℕ) (ok : (A→B)→List A→A→Prop)
    (hloc : localTest ok) (hB : 0 < Fintype.card B)
    (h : ∀ (σ : A→B) (s : List A) (a : A), a ∉ s → s.length < m →
        5*Fintype.card B ≤ 8*yesCount (fun χ=>ok (Function.update σ a χ) s a)) :
    ∀ i : Fin (universeSize A),5*Fintype.card (A→B) ≤ 8*yesCount (fun σ=>succeeded e m ok σ i.val) := by
  intro i
  let a := e.symm i
  apply one_coordinate a _ hB
  intro σ
  let s := record e m ok σ i.val
  have hsame (χ : B) : record e m ok (Function.update σ a χ) i.val=s := by
    apply record_agree e m ok hloc
    intro x hx
    have hne : x≠a := fun he=>by subst x; simp [rankOf,a] at hx
    exact Function.update_of_ne hne _ _
  have htest (χ : B) : succeeded e m ok (Function.update σ a χ) i.val ↔
      m ≤ s.length ∨ ok (Function.update σ a χ) s a := by
    rw [success_def,hsame]
  by_cases hp : m ≤ s.length
  · have he : (fun χ=>succeeded e m ok (Function.update σ a χ) i.val)=fun _=>True :=
      funext fun χ=>propext ⟨fun _=>trivial,fun _=>(htest _).2 (Or.inl hp)⟩
    rw [he]
    simp [yesCount,act]
    omega
  · have hs : a ∉ s := fun hh=>by
      have := record_earlier e m ok σ i.val a hh
      simp [rankOf,a] at this
    have eq : (fun χ=>succeeded e m ok (Function.update σ a χ) i.val)=
        fun χ=>ok (Function.update σ a χ) s a :=
      funext fun χ=>propext ((htest _).trans (or_iff_right hp))
    rw [eq]
    exact h σ s a hs (by omega)

set_option maxHeartbeats 1000000 in
theorem find_run (e : Key A) (m : ℕ) (ok : (A→B)→List A→A→Prop)
    (hloc : localTest ok) (hA : 0 < universeSize A) (hB : 0 < Fintype.card B)
    (hm : 2*m ≤ universeSize A) (bad : Finset (A→B))
    (hbad : 8*bad.card < Fintype.card (A→B))
    (h : ∀ (σ : A→B) (s : List A) (a : A), a ∉ s → s.length < m →
        5*Fintype.card B ≤ 8*yesCount (fun χ=>ok (Function.update σ a χ) s a)) :
    ∃ σ : A→B,σ ∉ bad ∧ (record e m ok σ (universeSize A)).length=m := by
  classical
  let L := universeSize A
  let f := fun σ=>tall e m ok σ L
  let N := Fintype.card (A→B)
  have hh (σ) : f σ=∑ i : Fin L,(if succeeded e m ok σ i.val then 1 else 0 : ℕ) :=
    (Fin.sum_univ_eq_sum_range (fun i=>if succeeded e m ok σ i then 1 else 0) L).symm
  have hlb : 5*L*N ≤ 8*∑ σ : A→B,f σ := by
    calc
      _ = ∑ _i : Fin L,5*N := by simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
      _ ≤ ∑ i : Fin L,8*yesCount (fun σ=>succeeded e m ok σ i.val) :=
        Finset.sum_le_sum (fun i _=>success_average e m ok hloc hB h i)
      _ = _ := by
        rw [←Finset.mul_sum]
        congr 1
        simp_rw [hh,yes_sum]
        exact Finset.sum_comm
  by_contra! hnone
  have hbnd (σ : A→B) : f σ ≤ m+(if σ ∈ bad then L else 0) := by
    by_cases hσ : σ ∈ bad
    · exact (tall_le e m ok σ L).trans (by simp [hσ])
    · have hn : (record e m ok σ L).length < m :=
        lt_of_le_of_ne (record_length e m ok σ L) (hnone σ hσ)
      simp only [if_neg hσ,add_zero,f]
      rw [not_done_tally e m ok σ L le_rfl hn]
      exact hn.le
  have hub : (∑ σ : A→B,f σ) ≤ N*m+bad.card*L := by
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun σ _=>hbnd σ)).trans_eq ?_
    rw [Finset.sum_add_distrib,←Finset.sum_filter]
    have hm : (Finset.univ : Finset (A→B)).filter (fun σ=>σ ∈ bad)=bad := by
      ext σ
      simp
    rw [hm,Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul]
    rfl
  have h₁ : 8*(N*m) ≤ 4*L*N := by
    have hh := Nat.mul_le_mul_right (4*N) hm
    exact (show 8*(N*m)=2*m*(4*N) by ring) ▸
      ((show L*(4*N)=4*L*N by ring) ▸ hh)
  have h₂ : 8*(bad.card*L) < L*N := by
    have hh := Nat.mul_lt_mul_of_pos_right hbad hA
    convert hh using 1 <;> ring
  have hx := (Nat.mul_le_mul_left 8 hub)
  rw [Nat.mul_add] at hx
  rw [Nat.mul_assoc 5 L N] at hlb
  rw [Nat.mul_assoc 4 L N] at h₁
  omega

end Average

end Scan

def goodScan {q n c k : ℕ} (hn : 0 < n) (M : ℕ→Circuit) (ω : Fin n×Fin n→Fin q→Fin c)
    (s : List (Fin n×Fin n)) (a : Fin n×Fin n) : Prop :=
  ¬isPositive k (M s.length) (vals ω hn s.toFinset) ∨
    (M s.length).eval (List.ofFn (vals ω hn (insert a s.toFinset)))=true

theorem getD_table {n : ℕ} (y : Fin n→Bool) (i : Fin n) :
    (List.ofFn y).getD i.val false=y i := by simp [List.getD,i.isLt]

theorem good_local {q n c k : ℕ} (hn : 0 < n) (M : ℕ→Circuit) :
    Scan.localTest (goodScan (k:=k) (q:=q) (c:=c) hn M) := by
  intro σ τ s a h
  unfold goodScan
  rw [val_agree σ τ hn s.toFinset (by intro x hx; exact h x (Or.inl (List.mem_toFinset.mp hx)))]
  rw [val_agree σ τ hn (insert a s.toFinset) (by
    intro x hx
    exact h x ((Finset.mem_insert.mp hx).elim Or.inr (fun h=>Or.inl (List.mem_toFinset.mp h))))]

set_option maxHeartbeats 1000000 in
theorem lot_steps {q n c k l : ℕ} (hn : Nat.Prime n) (hq : q ≤ n.minFac) (hl : 2 ≤ l) (hc : 2*(l*(l-1)) ≤ c)
    (M : Circuit) (hm : Monotone2 M)
    (hsmall : M.size+2 < (q/(4*k*l^4*(Nat.log 2 q+1)^2))^l)
    (ω : Fin n×Fin n→Fin q→Fin c) (s : List (Fin n×Fin n)) (a : Fin n×Fin n) (ha : a ∉ s) :
    5*Fintype.card (Fin q→Fin c) ≤ 8*Scan.yesCount
      (fun χ=>¬isPositive k M (vals (Function.update ω a χ) hn.pos s.toFinset) ∨
        M.eval (List.ofFn (vals (Function.update ω a χ) hn.pos (insert a s.toFinset)))=true) := by
  classical
  let W := s.toFinset
  have ha' : a ∉ W := by simpa [W] using ha
  have he (χ : Fin q→Fin c) : vals (Function.update ω a χ) hn.pos W=vals ω hn.pos W := by
    apply val_agree
    intro x hx
    have hn : x≠a := by intro he; subst x; exact ha' hx
    exact Function.update_of_ne hn χ ω
  let predicate := fun χ : Fin q→Fin c=>¬isPositive k M (vals (Function.update ω a χ) hn.pos W) ∨
        M.eval (List.ofFn (vals (Function.update ω a χ) hn.pos (insert a W)))=true
  change 5*Fintype.card (Fin q→Fin c) ≤ 8*Scan.yesCount predicate
  by_cases hp : isPositive k M (vals ω hn.pos W)
  · by_contra! h
    let S := Scan.act Finset.univ predicate
    have hS : 8*S.card ≤ 5*c^q := by
      rw [show c^q=Fintype.card (Fin q→Fin c) by simp [Fintype.card_fun]]
      exact h.le
    obtain ⟨D,hD,hDsz,hDp,hDn⟩ := restrict_all ω hn.pos hn.two_le hq W a ha' M hm hp
    have hBound := MonotoneBound q k l c D hl hc hD
      (fun y hy=>hDp y ((clique_iff y).2 hy)) ⟨S,hS,?_⟩
    · exact (not_lt_of_ge (hBound.trans hDsz)) hsmall
    · intro χ hχ y hy
      have hy' (i j : Fin q) (hij : i < j) : y (edge i j hij)=decide (χ i≠χ j) := by
        have h := hy i j hij
        change (List.ofFn y).getD (edge i j hij).val false=_ at h
        let e' : Fin (q*(q-1)/2) := ⟨(edge i j hij).val,(edge i j hij).isLt⟩
        exact (getD_table y e').symm.trans h
      apply (hDn χ y hy').trans
      cases hx : M.eval (List.ofFn (vals (Function.update ω a χ) hn.pos (insert a W)))
      · rfl
      · have hh : χ ∈ Scan.act Finset.univ predicate :=
          Scan.mem_act.mpr ⟨Finset.mem_univ _,Or.inr hx⟩
        exact (hχ hh).elim
  · have heq : predicate=(fun _=>True) := by
      funext χ
      exact propext ⟨fun _=>trivial,fun _=>Or.inl (fun h=>hp (he χ ▸ h))⟩
    rw [heq]
    simp [Scan.yesCount,Scan.act]
    omega

set_option maxHeartbeats 1400000 in

theorem main (q n k l c T : ℕ) (C : Circuit) (hn : Nat.Prime n) (hq : q ≤ n)
    (hl : 2 ≤ l) (hc : 2*(l*(l-1)) ≤ c)
    (hk : 2*c*(k*(Nat.log 2 (q*n)+1)+3) ≤ k*(k-1))
    (ht : 2^(T+1) ≤ n^2) (hm : FanInTwo C) (hN : notCount C ≤ T)
    (he : ∀ x, C.eval (List.ofFn x)=true ↔ Clique (q*n) k x) :
    (q/(4*k*l^4*(Nat.log 2 q+1)^2))^l ≤ C.size+2*T+3 := by
  classical
  let Ω := (Fin n × Fin n → Fin q → Fin c)
  let Λ := Fin n × Fin n
  let Χ := Fin q → Fin c
  have hcl : 1 ≤ c := by
    have hh := Nat.mul_le_mul (show 2 ≤ l by omega) (show 1 ≤ l-1 by omega)
    omega
  have hk2 : 2 ≤ k := by
    by_contra! h
    have hb : k*(k-1)=0 := by interval_cases k <;> decide
    rw [hb] at hk
    have hm : 0 < 2*c*(k*(Nat.log 2 (q*n)+1)+3) := by positivity
    omega
  have hq' : q ≤ n.minFac := by rwa [hn.minFac_eq]
  let b : Finset Ω := Finset.univ.filter (fun ω => Clique (q*n) k (vals ω hn.pos Finset.univ))
  have hClq (ω : Ω) (hω : ω ∈ b) :
      ∃ K : Finset (Fin q × Fin n), K.card=k ∧
        ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ∃ l : Fin n × Fin n,
          u.2.val=Count.value l u.1.val ∧ v.2.val=Count.value l v.1.val ∧ ω l u.1 ≠ ω l v.1 := by
    by_contra ha
    exact nonclique ω hn.pos ha ((Finset.mem_filter.mp hω).2)
  have hbc := Count.countAll q n k c hn.two_le hq' hcl b hClq
  have hsm := CountSmall q n k c hcl hk
  rw [Nat.choose_two_right] at hbc
  let N := Fintype.card Ω
  let L := Fintype.card Λ
  let K := Fintype.card Χ
  have hL : L=n*n := by simp [L,Λ,Fintype.card_prod]
  have hK : K=c^q := by simp [K,Χ,Fintype.card_fun]
  have hN' : N=K^L := by simp [N,K,L,Ω,Λ,Χ,Fintype.card_fun]
  have hNp : 0 < N := by rw [hN',hK]; positivity
  have hbad : 8*b.card < N := by
    rw [hL,hK] at hN'
    let e := k*(k-1)/2
    let D := q.choose k*n^k*(c-1)^e
    have hbc' : b.card*c^e ≤ D*N := by rw [hN']; exact hbc
    have hn' : 8*D < c^e := hsm
    have h := Nat.mul_le_mul_left 8 hbc'
    have hh := Nat.mul_lt_mul_of_pos_right hn' hNp
    by_contra! hc'
    have hm := Nat.mul_le_mul_right (c^e) hc'
    nlinarith only [h,hh,hm]
  by_contra! hsmall
  let B := (q/(4*k*l^4*(Nat.log 2 q+1)^2))^l
  let E : Λ ≃ Fin L := Fintype.equivFin Λ
  let steps := 2^T
  have hfit : 2*steps ≤ Scan.universeSize Λ := by
    change 2*2^T ≤ L
    rw [hL,←pow_two]
    have h := ht
    rw [pow_add] at h
    exact (by simpa [mul_comm] using h)
  obtain ⟨M,hM,hplan⟩ := prefix_plan (row (q*n)) T C hm hN
  let ok := goodScan (q:=q) (c:=c) (k:=k) hn.pos M
  have hxK : 0 < Fintype.card Χ := by change 0 < K; rw [hK]; exact pow_pos hcl _
  have hlN : 0 < Scan.universeSize Λ := by change 0 < L; rw [hL]; exact Nat.mul_pos hn.pos hn.pos
  have hMany (ω : Ω) (s : List Λ) (a : Λ) (ha : a ∉ s) (_hs : s.length < steps) :
      5*Fintype.card Χ ≤ 8*Scan.yesCount (fun χ=>ok (Function.update ω a χ) s a) := by
    exact lot_steps hn hq' hl hc (M s.length) (hM _).1
      (by have := (hM s.length).2; change C.size+2*T+3 < B at hsmall; omega)
      ω s a ha
  obtain ⟨ω,hω,hS⟩ := Scan.find_run E steps ok (good_local hn.pos M) hlN hxK hfit b hbad hMany
  let rs := Scan.record E steps ok ω L
  let G (i : ℕ) := vals ω hn.pos (rs.take i).toFinset
  have hSteps : rs.length=steps := hS
  have hG (i j : ℕ) (hi : i ≤ j) : LeF (G i) (G j) := by
    apply val_mono
    intro x hx
    have hm : x ∈ rs.take i := List.mem_toFinset.mp hx
    have eq : (rs.take j).take i=rs.take i := by rw [List.take_take,Nat.min_eq_left hi]
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (l:=rs.take j) (eq.symm ▸ hm))
  have hFree (i : ℕ) : ¬Clique (q*n) k (G i) := by
    intro hc
    have hbad' := clique_mono (val_mono ω hn.pos (Finset.subset_univ (rs.take i).toFinset)) hc
    exact hω (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbad'⟩)
  obtain ⟨i,hi,hY,hNo⟩ := hplan (Clique (q*n) k) G hG
    (fun x _ hx=>(he x).2 hx) (fun x _ _ hx=>by
      cases H : C.eval (List.ofFn x)
      · rfl
      · exact (hx ((he x).1 H)).elim)
  have hsi : i < rs.length := by rwa [hSteps]
  obtain ⟨j,hj,hprev,hcur,hstep⟩ := Scan.get_history E steps ok ω L i hsi
  change Scan.record E steps ok ω j.val=rs.take i at hprev
  have he' : (rs.take i).length=i := by
    rw [List.length_take,Nat.min_eq_left hsi.le]
  have hTake : (rs.take (i+1)).toFinset=insert (E.symm j) (rs.take i).toFinset := by
    rw [List.take_succ_eq_append_getElem hsi,hcur]
    ext a
    simp [List.mem_toFinset,or_comm] <;> rfl
  have hh : ok ω (rs.take i) (E.symm j) := hprev ▸ hstep
  change ¬isPositive k (M (rs.take i).length) (G i) ∨
    (M (rs.take i).length).eval (List.ofFn (vals ω hn.pos (insert (E.symm j) (rs.take i).toFinset)))=true at hh
  rw [he',←hTake] at hh
  have hx : (M i).eval (List.ofFn (G (i+1)))=true := hh.resolve_left (fun h=>h hY)
  have hy := hNo (G (i+1)) (hG i (i+1) (by omega)) (fun _ h=>h) (hFree _)
  rw [hy] at hx
  contradiction

end PEqualNP.Outside.L_clb_811_aux

theorem PEqualNP.Outside.L_clb_811 : ∀ (q q' k l c T : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  Nat.Prime q' → q ≤ q' → 2 ≤ l → 2 * (l * (l - 1)) ≤ c →
  2 * c * (k * (Nat.log 2 (q * q') + 1) + 3) ≤ k * (k - 1) →
  2 ^ (T + 1) ≤ q' ^ 2 →
  PEqualNP.MetaComplexity.FanInTwo C →
  (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
  (∀ x : Fin (q * q' * (q * q' - 1) / 2) → Bool,
    (C.eval (List.ofFn x) = true ↔
      (∃ K : Finset (Fin (q * q')), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) →
  (q / (4 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l ≤ C.size + 2 * T + 3 := by
  intro q n k l c T C hn hq hl hc hk ht hm hN he
  exact PEqualNP.Outside.L_clb_811_aux.main q n k l c T C hn hq hl hc hk ht hm hN
    (fun x => (he x).trans (PEqualNP.Outside.L_clb_811_aux.Graph.clique_iff x).symm)

