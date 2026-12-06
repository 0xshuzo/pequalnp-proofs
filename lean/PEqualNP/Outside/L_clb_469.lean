import PEqualNP.Defs
import Mathlib.Logic.Equiv.Fin.Basic

namespace PEqualNP.Outside.L_clb_469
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


def pack {m k : ℕ} (b : ℕ → Fin k → Bool) (p : Fin (m*k)) : Bool :=
  b (finProdFinEquiv.symm p).1.val (finProdFinEquiv.symm p).2

theorem pack_read {m k : ℕ} (b : ℕ → Fin k → Bool) (i : Fin m) (j : Fin k) :
    (List.ofFn (pack (m:=m) b)).getD (i.val*k+j.val) false = b i.val j := by
  let p := finProdFinEquiv (i,j)
  have hp : p.val = i.val*k+j.val := by
    change j.val+k*i.val = _
    ac_rfl
  rw [← hp, List.getD_eq_getElem _ _ (by simpa using p.isLt), List.getElem_ofFn]
  change b (finProdFinEquiv.symm p).1.val (finProdFinEquiv.symm p).2 = _
  simp [p]

theorem project {m k : ℕ} (b : ℕ → Fin k → Bool) (s : ℕ) (D : Circuit)
    (hd : Monotone2 D) :
    ∃ Q : Circuit, Monotone2 Q ∧ Q.size ≤ D.size + 2 ∧ ∀ z : Fin k → Bool,
      Q.eval (List.ofFn z) = D.eval (List.ofFn (pack (m:=m) (Function.update b s z))) := by
  let f (p : Fin (m*k)) : Sum Bool (Fin k) :=
    if (finProdFinEquiv.symm p).1.val = s then .inr (finProdFinEquiv.symm p).2
    else .inl (pack b p)
  obtain ⟨Q,hq,hs,he⟩ := restrictCircuit D hd f
  refine ⟨Q,hq,hs,fun z => (he z).trans ?_⟩
  congr 2
  funext p
  by_cases h : p.val / k = s <;> simp [f,pack,Function.update,h]

end PEqualNP.Outside.L_clb_469

open PEqualNP.Outside.L_clb_469 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_clb_469 : (∀ (k m T : ℕ) (g : (Fin k → Bool) → Bool) (w : (Fin k → Bool) → ℕ)
  (C : PEqualNP.CircuitLowerBounds.Circuit),
  1 ≤ m → g (fun _ => false) = false →
  (∀ z : Fin k → Bool, g z = true → w z = 0) →
  PEqualNP.MetaComplexity.FanInTwo C →
  (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
  (∀ x : Fin (m * k) → Bool,
    (C.eval (List.ofFn x) = true ↔
      ∃ i : Fin m, g (fun j : Fin k => (List.ofFn x).getD ((i : ℕ) * k + (j : ℕ)) false) = true)) →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧
    M.size ≤ C.size + 2 * T + 3 ∧
    (∀ z : Fin k → Bool, g z = true → M.eval (List.ofFn z) = true) ∧
    m * (Finset.univ.filter (fun z : Fin k → Bool => M.eval (List.ofFn z) = true)).sum w
      ≤ (2 ^ T - 1) * Finset.univ.sum w) := by
  classical
  intro k m T g w C _ hzero hw hC hT he
  by_cases hsmall : m ≤ 2^T-1
  · let Q : Circuit := ⟨[⟨.and,[]⟩],k⟩
    have hq (z : Fin k → Bool) : Q.eval (List.ofFn z) = true := by
      change ((List.ofFn z) ++ [true]).getD k false = true
      simpa only [List.length_ofFn] using getD_snoc_eq (List.ofFn z) true
    refine ⟨Q,?_,by simp [Q,Circuit.size],fun z _ => hq z,?_⟩
    · intro a ha
      simp [Q] at ha
      simp [ha]
    · simpa [hq] using Nat.mul_le_mul_right (Finset.univ.sum w) hsmall
  have hfits : 2^T ≤ m := by omega
  obtain ⟨D,hd,hplan⟩ := prefix_plan (m*k) T C hC hT
  let P (x : Fin (m*k) → Bool) := C.eval (List.ofFn x) = true
  have spec (b : ℕ → Fin k → Bool) : P (pack b) ↔ ∃ i : Fin m, g (b i.val) = true := by
    simpa only [pack_read] using he (pack b)
  let bad (s : ℕ) (b : ℕ → Fin k → Bool) (z : Fin k → Bool) :=
    g z = false ∧ (D s).eval (List.ofFn (pack (m:=m) (Function.update b s z))) = true
  let pick (s : ℕ) (b : ℕ → Fin k → Bool) :=
    if h : ∃ z, bad s b z then h.choose else fun _ => false
  have hneg (s b) : g (pick s b) = false := by
    unfold pick
    split
    next h => exact h.choose_spec.1
    next => exact hzero
  let B : ℕ → ℕ → Fin k → Bool := Nat.rec (fun _ _ => false)
    (fun s b => Function.update b s (pick s b))
  have step (s) : B (s+1) = Function.update (B s) s (pick s (B s)) := rfl
  have blank (s r : ℕ) (h : s ≤ r) : B s r = fun _ => false := by
    induction s with
    | zero => rfl
    | succ s ih => rw [step,Function.update_of_ne (by omega : r ≠ s)]; exact ih (by omega)
  have clean (s r : ℕ) : g (B s r) = false := by
    induction s with
    | zero => exact hzero
    | succ s ih =>
      rw [step]
      by_cases h : r = s
      · subst r; simpa using hneg s (B s)
      · rwa [Function.update_of_ne h]
  let G (s : ℕ) : Fin (m*k) → Bool := pack (B s)
  have grow (s : ℕ) (z : Fin k → Bool) :
      LeF (G s) (pack (Function.update (B s) s z)) := by
    intro p hp
    let r := (finProdFinEquiv.symm p).1.val
    let j := (finProdFinEquiv.symm p).2
    change B s r j = true at hp
    change Function.update (B s) s z r j = true
    by_cases h : r = s
    · rw [h,blank s s (by omega)] at hp; contradiction
    · rwa [Function.update_of_ne h]
  have chain (s t : ℕ) (hst : s ≤ t) : LeF (G s) (G t) := by
    induction t, hst using Nat.le_induction with
    | base => exact fun _ h => h
    | succ t _ ih => exact fun p hp => grow t (pick t (B t)) p (ih p hp)
  obtain ⟨s,hs,yes,no⟩ := hplan P G chain (fun _ _ h => h) (by
    intro x _ _ hx
    exact Bool.eq_false_iff.mpr hx)
  have hnone : ¬ ∃ z, bad s (B s) z := by
    intro h
    have hb : bad s (B s) (pick s (B s)) := by simpa [pick,h] using h.choose_spec
    have hn : ¬ P (G (s+1)) := by
      rintro hp
      obtain ⟨i,hi⟩ := (spec _).mp hp
      simp [clean] at hi
    have hf := no _ (chain s (s+1) (by omega)) (fun _ q => q) hn
    exact Bool.noConfusion (hf.symm.trans hb.2)
  obtain ⟨Q,hq,hsize,eval⟩ := project (m:=m) (B s) s (D s) (hd s).1
  refine ⟨Q,hq,by have := (hd s).2; omega,?_,?_⟩
  · intro z hz
    rw [eval]
    apply yes _ (grow s z)
    apply (spec _).mpr
    exact ⟨⟨s,by omega⟩,by simpa using hz⟩
  · have hz : (Finset.univ.filter (fun z : Fin k → Bool => Q.eval (List.ofFn z) = true)).sum w = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      apply hw
      cases hg : g z with
      | true => rfl
      | false =>
        exact (hnone ⟨z,hg,(eval z).symm ▸ (Finset.mem_filter.mp hz).2⟩).elim
    simp [hz]
