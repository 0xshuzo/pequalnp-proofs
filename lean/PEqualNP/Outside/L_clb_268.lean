import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_268

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

/-- The five by five table of the row. -/
abbrev tab : Fin 5 → Fin 5 → Bool := fun u v => (32441377 : ℕ).testBit (5 * u.val + v.val)

/-- The witness points of the lower bound, as (left vertex, right vertex). -/
def pts : List (Fin 5 × Fin 5) := [(1, 4), (2, 0), (2, 4), (3, 4), (4, 0), (4, 3), (4, 4)]

/-- A list of bits as a number, first bit least significant. -/
def enc : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (enc l)

/-- One gate step on a wire list. -/
def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

/-- All wires after running a gate list. -/
def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl stepW x

/-- The values of wire `i` at the witness points, as a number. -/
def vec (gs : List Gate) (i : ℕ) : ℕ :=
  enc (pts.map fun p => (run gs (oneEach p.1 p.2)).getD i false)

/-- All witness points on. -/
def M : ℕ := 127

/-- Every value one more gate can produce from the values in `S` (with repetitions). -/
def step (S : List ℕ) : List ℕ :=
  S.flatMap fun a => (a ^^^ M) :: S.flatMap fun b => [a &&& b, a ||| b]

/-- Remove repetitions, and values whose bit is set in `m`. -/
def dd : List ℕ → ℕ → List ℕ
  | [], _ => []
  | y :: l, m => bif m.testBit y then dd l m else y :: dd l (m ||| (1 <<< y))

/-- `chk t k S`: no `k` further gates starting from the values `S` produce `t`. -/
def chk (t : ℕ) : ℕ → List ℕ → Bool
  | 0, S => !(S.contains t)
  | k + 1, S => !(S.contains t) && (dd (step S) 0).all fun y => S.contains y || chk t k (y :: S)

/-- The input values at the witness points, and the missing wire. -/
def base : List ℕ := [0, 1, 6, 8, 18, 32, 77, 112]

/-- The table at the witness points. -/
def tgt : ℕ := 106

theorem enc_and {α : Type} (L : List α) (f g : α → Bool) :
    enc (L.map fun p => f p && g p) = enc (L.map f) &&& enc (L.map g) := by
  induction L with
  | nil => simp [enc]
  | cons a L ih => simp only [List.map_cons, enc, ih, Nat.land_bit]

theorem enc_or {α : Type} (L : List α) (f g : α → Bool) :
    enc (L.map fun p => f p || g p) = enc (L.map f) ||| enc (L.map g) := by
  induction L with
  | nil => simp [enc]
  | cons a L ih => simp only [List.map_cons, enc, ih, Nat.lor_bit]

theorem enc_not {α : Type} (L : List α) (f : α → Bool) :
    enc (L.map fun p => !f p) = enc (L.map f) ^^^ enc (L.map fun _ => true) := by
  induction L with
  | nil => simp [enc]
  | cons a L ih =>
    simp only [List.map_cons, enc, ih, Nat.xor_bit]
    cases f a <;> rfl

theorem enc_false {α : Type} (L : List α) : enc (L.map fun _ => false) = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, enc, ih]; rfl

theorem enc_true : enc (pts.map fun _ => true) = M := by decide

theorem run_append (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = stepW (run gs x) g := by
  simp [run, List.foldl_append]

theorem run_length (gs : List Gate) (x : List Bool) :
    (run gs x).length = x.length + gs.length := by
  unfold run
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [stepW, List.length_append, List.length_cons, List.length_nil]
    omega

theorem oneEach_length (u v : Fin 5) : (oneEach u v).length = 10 := by
  simp [oneEach]

theorem run_length_pt (gs : List Gate) (p : Fin 5 × Fin 5) :
    (run gs (oneEach p.1 p.2)).length = 10 + gs.length := by
  rw [run_length, oneEach_length]

theorem getD_snoc_lt (w : List Bool) (b : Bool) (i : ℕ) (h : i < w.length) :
    (w ++ [b]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (w : List Bool) (b : Bool) : (w ++ [b]).getD w.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ge (w : List Bool) (i : ℕ) (h : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem vec_ge (gs : List Gate) (i : ℕ) (h : 10 + gs.length ≤ i) : vec gs i = 0 := by
  unfold vec
  have hm : (pts.map fun p => (run gs (oneEach p.1 p.2)).getD i false) = pts.map fun _ => false :=
    List.map_congr_left fun p _ => getD_ge _ i (by rw [run_length_pt]; exact h)
  rw [hm, enc_false]

theorem vec_old (gs : List Gate) (g : Gate) (i : ℕ) (h : i < 10 + gs.length) :
    vec (gs ++ [g]) i = vec gs i := by
  unfold vec
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [run_append]
  exact getD_snoc_lt _ _ i (by rw [run_length_pt]; exact h)

theorem vec_new (gs : List Gate) (g : Gate) :
    vec (gs ++ [g]) (10 + gs.length) =
      enc (pts.map fun p => g.op.eval (g.inputs.map fun j => (run gs (oneEach p.1 p.2)).getD j false)) := by
  unfold vec
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [run_append, ← run_length_pt gs p]
  exact getD_snoc_eq _ _

theorem gate_form (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (N : ℕ) :
    (∃ a : ℕ, ∀ h : ℕ → Bool, h N = false → g.op.eval (g.inputs.map h) = !h a) ∨
    (∃ a b : ℕ, ∀ h : ℕ → Bool, h N = false → g.op.eval (g.inputs.map h) = (h a && h b)) ∨
    (∃ a b : ℕ, ∀ h : ℕ → Bool, h N = false → g.op.eval (g.inputs.map h) = (h a || h b)) := by
  rcases g with ⟨op, inps⟩
  rcases inps with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rcases hop with rfl | rfl | rfl
    · exact Or.inl ⟨N, fun h hN => by simp [GateOp.eval, hN]⟩
    · exact Or.inr (Or.inl ⟨N, N, fun h hN => by simp [GateOp.eval, hN]⟩)
    · exact Or.inl ⟨N, fun h hN => by simp [GateOp.eval, hN]⟩
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨a, a, fun h _ => by simp [GateOp.eval]⟩)
    · exact Or.inr (Or.inr ⟨a, a, fun h _ => by simp [GateOp.eval]⟩)
    · exact Or.inl ⟨a, fun h _ => by simp [GateOp.eval]⟩
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨a, b, fun h _ => by simp [GateOp.eval]⟩)
    · exact Or.inr (Or.inr ⟨a, b, fun h _ => by simp [GateOp.eval]⟩)
    · exact Or.inl ⟨a, fun h _ => by simp [GateOp.eval]⟩
  · simp at hlen

theorem mem_step_not {S : List ℕ} {a : ℕ} (ha : a ∈ S) : a ^^^ M ∈ step S :=
  List.mem_flatMap.2 ⟨a, ha, List.mem_cons_self⟩

theorem mem_step_and {S : List ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) : a &&& b ∈ step S :=
  List.mem_flatMap.2 ⟨a, ha, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨b, hb, List.mem_cons_self⟩)⟩

theorem mem_step_or {S : List ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) : a ||| b ∈ step S :=
  List.mem_flatMap.2 ⟨a, ha, List.mem_cons_of_mem _ (List.mem_flatMap.2
    ⟨b, hb, List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩

/-- Every wire value lies in `S`. -/
def Inv (gs : List Gate) (S : List ℕ) : Prop := ∀ i, vec gs i ∈ S

theorem new_mem (gs : List Gate) (g : Gate) (S : List ℕ) (hS : Inv gs S)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) :
    vec (gs ++ [g]) (10 + gs.length) ∈ step S := by
  rw [vec_new]
  have hN : ∀ p : Fin 5 × Fin 5, (run gs (oneEach p.1 p.2)).getD (10 + gs.length) false = false :=
    fun p => getD_ge _ _ (by rw [run_length_pt])
  rcases gate_form g hop hlen (10 + gs.length) with ⟨a, ha⟩ | ⟨a, b, hab⟩ | ⟨a, b, hab⟩
  · have hm : (pts.map fun p => g.op.eval (g.inputs.map fun j => (run gs (oneEach p.1 p.2)).getD j false)) =
        pts.map fun p => !(run gs (oneEach p.1 p.2)).getD a false :=
      List.map_congr_left fun p _ => ha _ (hN p)
    rw [hm, enc_not, enc_true]
    exact mem_step_not (hS a)
  · have hm : (pts.map fun p => g.op.eval (g.inputs.map fun j => (run gs (oneEach p.1 p.2)).getD j false)) =
        pts.map fun p => ((run gs (oneEach p.1 p.2)).getD a false && (run gs (oneEach p.1 p.2)).getD b false) :=
      List.map_congr_left fun p _ => hab _ (hN p)
    rw [hm, enc_and]
    exact mem_step_and (hS a) (hS b)
  · have hm : (pts.map fun p => g.op.eval (g.inputs.map fun j => (run gs (oneEach p.1 p.2)).getD j false)) =
        pts.map fun p => ((run gs (oneEach p.1 p.2)).getD a false || (run gs (oneEach p.1 p.2)).getD b false) :=
      List.map_congr_left fun p _ => hab _ (hN p)
    rw [hm, enc_or]
    exact mem_step_or (hS a) (hS b)

theorem inv_snoc (gs : List Gate) (g : Gate) (S : List ℕ) (hS : Inv gs S) :
    Inv (gs ++ [g]) (vec (gs ++ [g]) (10 + gs.length) :: S) := by
  intro i
  rcases Nat.lt_trichotomy i (10 + gs.length) with h | rfl | h
  · rw [vec_old gs g i h]
    exact List.mem_cons_of_mem _ (hS i)
  · exact List.mem_cons_self
  · rw [vec_ge (gs ++ [g]) i (by simp; omega), ← vec_ge gs (10 + gs.length) (Nat.le_refl _)]
    exact List.mem_cons_of_mem _ (hS _)

theorem dd_mem : ∀ (l : List ℕ) (m y : ℕ), y ∈ l → y ∈ dd l m ∨ m.testBit y = true
  | [], _, _, h => by simp at h
  | z :: l, m, y, h => by
    cases hz : m.testBit z with
    | true =>
      simp only [dd, hz, Bool.cond_true]
      rcases List.mem_cons.1 h with rfl | h'
      · exact Or.inr hz
      · exact dd_mem l m y h'
    | false =>
      simp only [dd, hz, Bool.cond_false]
      rcases List.mem_cons.1 h with rfl | h'
      · exact Or.inl List.mem_cons_self
      · rcases dd_mem l (m ||| (1 <<< z)) y h' with h1 | h1
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] at h1
          rcases Bool.or_eq_true_iff.1 h1 with h2 | h2
          · exact Or.inr h2
          · have hzy : z = y := of_decide_eq_true h2
            subst hzy
            exact Or.inl List.mem_cons_self

theorem chk_not_mem {t k : ℕ} {S : List ℕ} (h : chk t k S = true) : t ∉ S := by
  cases k with
  | zero =>
    have h' : (!(S.contains t)) = true := h
    simpa using h'
  | succ k =>
    have h' : (!(S.contains t) && (dd (step S) 0).all fun y => S.contains y || chk t k (y :: S)) = true := h
    simp only [Bool.and_eq_true] at h'
    simpa using h'.1

theorem chk_mono (t : ℕ) : ∀ (k : ℕ) (S : List ℕ), chk t (k + 1) S = true → chk t k S = true
  | 0, S, h => by
    have h' : (!(S.contains t) && (dd (step S) 0).all fun y => S.contains y || chk t 0 (y :: S)) = true := h
    simp only [Bool.and_eq_true] at h'
    exact h'.1
  | k + 1, S, h => by
    have h' : (!(S.contains t) && (dd (step S) 0).all fun y => S.contains y || chk t (k + 1) (y :: S)) = true := h
    show (!(S.contains t) && (dd (step S) 0).all fun y => S.contains y || chk t k (y :: S)) = true
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h' ⊢
    refine ⟨h'.1, fun y hy => ?_⟩
    rcases h'.2 y hy with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (chk_mono t k (y :: S) h1)

theorem main (t : ℕ) : ∀ (rs gs : List Gate) (k : ℕ) (S : List ℕ), chk t k S = true → Inv gs S →
    (∀ g ∈ rs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    rs.length ≤ k → ∀ i, vec (gs ++ rs) i ≠ t
  | [], gs, _, S, hc, hS, _, _, i => by
    rw [List.append_nil]
    intro he
    exact chk_not_mem hc (he ▸ hS i)
  | g :: rs, gs, k, S, hc, hS, hok, hlen, i => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hlen; omega⟩
    have hg := hok g List.mem_cons_self
    have hrs : ∀ g' ∈ rs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
        g'.inputs.length ≤ 2 := fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')
    have hlen' : rs.length ≤ k := by simp at hlen; omega
    have heq : gs ++ g :: rs = (gs ++ [g]) ++ rs := by simp
    rw [heq]
    have hy : vec (gs ++ [g]) (10 + gs.length) ∈ step S := new_mem gs g S hS hg.1 hg.2
    have hinv := inv_snoc gs g S hS
    have hc' : (!(S.contains t) && (dd (step S) 0).all fun z => S.contains z || chk t k (z :: S)) = true := hc
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hc'
    have hdd : vec (gs ++ [g]) (10 + gs.length) ∈ dd (step S) 0 := by
      rcases dd_mem (step S) 0 _ hy with h | h
      · exact h
      · simp at h
    rcases hc'.2 _ hdd with hmem | hchk
    · have hyS : vec (gs ++ [g]) (10 + gs.length) ∈ S := by simpa using hmem
      have hinv2 : Inv (gs ++ [g]) S := fun j => by
        rcases List.mem_cons.1 (hinv j) with h | h
        · rw [h]; exact hyS
        · exact h
      exact main t rs (gs ++ [g]) k S (chk_mono t k S hc) hinv2 hrs hlen' i
    · exact main t rs (gs ++ [g]) k _ hchk hinv hrs hlen' i

/-- Some value of `S`, or `y` alone, gives `t` with `y` in one gate. -/
def newHas (t y : ℕ) (S : List ℕ) : Bool :=
  (y ^^^ M == t) || S.any fun x => (y &&& x == t) || (y ||| x == t)

/-- The last two gates, checked through the new combinations only. -/
def chk2 (t : ℕ) (S : List ℕ) : Bool :=
  !(S.contains t) && !((step S).contains t) &&
    (dd (step S) 0).all fun y => S.contains y || !(newHas t y S)

/-- The checker that is run: `chk` with the last two levels done by `chk2`. -/
def chkF (t : ℕ) : ℕ → List ℕ → Bool
  | 0, S => chk t 0 S
  | 1, S => chk t 1 S
  | 2, S => chk2 t S
  | k + 3, S => !(S.contains t) && (dd (step S) 0).all fun y => S.contains y || chkF t (k + 2) (y :: S)

theorem dd_sub : ∀ (l : List ℕ) (m y : ℕ), y ∈ dd l m → y ∈ l
  | [], _, _, h => by simp [dd] at h
  | z :: l, m, y, h => by
    cases hz : m.testBit z with
    | true =>
      simp only [dd, hz, Bool.cond_true] at h
      exact List.mem_cons_of_mem _ (dd_sub l m y h)
    | false =>
      simp only [dd, hz, Bool.cond_false] at h
      rcases List.mem_cons.1 h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dd_sub l _ y h')

theorem step_cases {S : List ℕ} {z : ℕ} (hz : z ∈ step S) :
    ∃ a ∈ S, z = a ^^^ M ∨ ∃ b ∈ S, z = a &&& b ∨ z = a ||| b := by
  obtain ⟨a, ha, hz⟩ := List.mem_flatMap.1 hz
  refine ⟨a, ha, ?_⟩
  rcases List.mem_cons.1 hz with h | h
  · exact Or.inl h
  · obtain ⟨b, hb, h⟩ := List.mem_flatMap.1 h
    refine Or.inr ⟨b, hb, ?_⟩
    simpa using h

theorem contains_false {S : List ℕ} {t : ℕ} : S.contains t = false ↔ t ∉ S := by
  rw [← List.contains_iff_mem]
  simp

theorem chk2_sound (t : ℕ) (S : List ℕ) (h : chk2 t S = true) : chk t 2 S = true := by
  have h' : (!(S.contains t) && !((step S).contains t) &&
      (dd (step S) 0).all fun y => S.contains y || !(newHas t y S)) = true := h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  have htS : t ∉ S := contains_false.1 h1
  have hst : t ∉ step S := contains_false.1 h2
  show (!(S.contains t) && (dd (step S) 0).all fun y => S.contains y || chk t 1 (y :: S)) = true
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true]
  refine ⟨h1, fun y hy => ?_⟩
  rcases h3 y hy with hm | hn
  · exact Or.inl hm
  · right
    have hyst : y ∈ step S := dd_sub _ _ _ hy
    have hyt : y ≠ t := fun e => hst (e ▸ hyst)
    have hn' : y ^^^ M ≠ t ∧ ∀ x ∈ S, y &&& x ≠ t ∧ y ||| x ≠ t := by
      simpa [newHas] using hn
    have hzt : ∀ z ∈ step (y :: S), z ≠ t := by
      intro z hz
      obtain ⟨a, ha, hza⟩ := step_cases hz
      rcases List.mem_cons.1 ha with rfl | ha'
      · rcases hza with rfl | ⟨b, hb, rfl | rfl⟩
        · exact hn'.1
        · rcases List.mem_cons.1 hb with rfl | hb'
          · rw [Nat.and_self]; exact hyt
          · exact (hn'.2 b hb').1
        · rcases List.mem_cons.1 hb with rfl | hb'
          · rw [Nat.or_self]; exact hyt
          · exact (hn'.2 b hb').2
      · rcases hza with rfl | ⟨b, hb, rfl | rfl⟩
        · exact fun e => hst (e ▸ mem_step_not ha')
        · rcases List.mem_cons.1 hb with rfl | hb'
          · rw [Nat.and_comm]; exact (hn'.2 a ha').1
          · exact fun e => hst (e ▸ mem_step_and ha' hb')
        · rcases List.mem_cons.1 hb with rfl | hb'
          · rw [Nat.or_comm]; exact (hn'.2 a ha').2
          · exact fun e => hst (e ▸ mem_step_or ha' hb')
    have hty : t ∉ y :: S := by
      intro hm
      rcases List.mem_cons.1 hm with e | hm'
      · exact hyt e.symm
      · exact htS hm'
    show (!((y :: S).contains t) && (dd (step (y :: S)) 0).all fun z =>
      (y :: S).contains z || chk t 0 (z :: y :: S)) = true
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true]
    refine ⟨contains_false.2 hty, fun z hz => Or.inr ?_⟩
    show (!((z :: y :: S).contains t)) = true
    have hzt' := hzt z (dd_sub _ _ _ hz)
    have hz2 : t ∉ z :: y :: S := by
      intro hm
      rcases List.mem_cons.1 hm with e | hm'
      · exact hzt' e.symm
      · exact hty hm'
    simpa using contains_false.2 hz2

theorem chkF_sound (t : ℕ) : ∀ (k : ℕ) (S : List ℕ), chkF t k S = true → chk t k S = true
  | 0, _, h => h
  | 1, _, h => h
  | 2, S, h => chk2_sound t S h
  | k + 3, S, h => by
    have h' : (!(S.contains t) && (dd (step S) 0).all fun y =>
        S.contains y || chkF t (k + 2) (y :: S)) = true := h
    show (!(S.contains t) && (dd (step S) 0).all fun y => S.contains y || chk t (k + 2) (y :: S)) = true
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h' ⊢
    refine ⟨h'.1, fun y hy => ?_⟩
    rcases h'.2 y hy with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (chkF_sound t (k + 2) (y :: S) h1)

theorem base_lt : ∀ i : Fin 10, vec [] i.val ∈ base := by decide +kernel

theorem zero_mem_base : (0 : ℕ) ∈ base := by decide

theorem inv_base : Inv [] base := by
  intro i
  by_cases hi : i < 10
  · exact base_lt ⟨i, hi⟩
  · rw [vec_ge [] i (by simp; omega)]
    exact zero_mem_base

theorem top_dd : dd (step base) 0 = [127, 0, 1, 6, 8, 18, 32, 77, 112, 126, 7, 9, 19, 33, 113, 121, 14, 2, 22, 38, 4, 79, 118, 119, 26, 40, 120, 109, 50, 95, 16, 114, 64, 125, 15] := by decide +kernel

theorem top_tgt : base.contains tgt = false := by decide +kernel

theorem top_0 : chkF tgt 3 (127 :: base) = true := by decide +kernel

theorem top_1 : base.contains 0 = true := by decide +kernel

theorem top_2 : base.contains 1 = true := by decide +kernel

theorem top_3 : base.contains 6 = true := by decide +kernel

theorem top_4 : base.contains 8 = true := by decide +kernel

theorem top_5 : base.contains 18 = true := by decide +kernel

theorem top_6 : base.contains 32 = true := by decide +kernel

theorem top_7 : base.contains 77 = true := by decide +kernel

theorem top_8 : base.contains 112 = true := by decide +kernel

theorem top_9 : chkF tgt 3 (126 :: base) = true := by decide +kernel

theorem top_10 : chkF tgt 3 (7 :: base) = true := by decide +kernel

theorem top_11 : chkF tgt 3 (9 :: base) = true := by decide +kernel

theorem top_12 : chkF tgt 3 (19 :: base) = true := by decide +kernel

theorem top_13 : chkF tgt 3 (33 :: base) = true := by decide +kernel

theorem top_14 : chkF tgt 3 (113 :: base) = true := by decide +kernel

theorem top_15 : chkF tgt 3 (121 :: base) = true := by decide +kernel

theorem top_16 : chkF tgt 3 (14 :: base) = true := by decide +kernel

theorem top_17 : chkF tgt 3 (2 :: base) = true := by decide +kernel

theorem top_18 : chkF tgt 3 (22 :: base) = true := by decide +kernel

theorem top_19 : chkF tgt 3 (38 :: base) = true := by decide +kernel

theorem top_20 : chkF tgt 3 (4 :: base) = true := by decide +kernel

theorem top_21 : chkF tgt 3 (79 :: base) = true := by decide +kernel

theorem top_22 : chkF tgt 3 (118 :: base) = true := by decide +kernel

theorem top_23 : chkF tgt 3 (119 :: base) = true := by decide +kernel

theorem top_24 : chkF tgt 3 (26 :: base) = true := by decide +kernel

theorem top_25 : chkF tgt 3 (40 :: base) = true := by decide +kernel

theorem top_26 : chkF tgt 3 (120 :: base) = true := by decide +kernel

theorem top_27 : chkF tgt 3 (109 :: base) = true := by decide +kernel

theorem top_28 : chkF tgt 3 (50 :: base) = true := by decide +kernel

theorem top_29 : chkF tgt 3 (95 :: base) = true := by decide +kernel

theorem top_30 : chkF tgt 3 (16 :: base) = true := by decide +kernel

theorem top_31 : chkF tgt 3 (114 :: base) = true := by decide +kernel

theorem top_32 : chkF tgt 3 (64 :: base) = true := by decide +kernel

theorem top_33 : chkF tgt 3 (125 :: base) = true := by decide +kernel

theorem top_34 : chkF tgt 3 (15 :: base) = true := by decide +kernel

theorem chk_base : chk tgt 4 base = true := by
  refine chkF_sound tgt 4 base ?_
  show (!(base.contains tgt) && (dd (step base) 0).all fun y =>
    base.contains y || chkF tgt 3 (y :: base)) = true
  rw [top_dd]
  simp only [List.all_cons, List.all_nil, top_tgt, top_0, top_1, top_2, top_3, top_4, top_5, top_6, top_7, top_8, top_9, top_10, top_11, top_12, top_13, top_14, top_15, top_16, top_17, top_18, top_19, top_20, top_21, top_22, top_23, top_24, top_25, top_26, top_27, top_28, top_29, top_30, top_31, top_32, top_33, top_34,
    Bool.or_true, Bool.true_or, Bool.and_true, Bool.not_false]

theorem tgt_eq : enc (pts.map fun p => tab p.1 p.2) = tgt := by decide +kernel

theorem lower (C : Circuit) (hfan : FanInTwo C) (hrep : Represents tab C) : 5 ≤ C.size := by
  by_contra hlt
  have hle : C.gates.length ≤ 4 := by simp only [Circuit.size] at hlt; omega
  have hout : vec C.gates C.output = tgt := by
    have hm : (pts.map fun p => (run C.gates (oneEach p.1 p.2)).getD C.output false) =
        pts.map fun p => tab p.1 p.2 :=
      List.map_congr_left fun p _ => hrep p.1 p.2
    unfold vec
    rw [hm, tgt_eq]
  exact main tgt C.gates [] 4 base chk_base inv_base (fun g hg => hfan g hg) hle C.output hout

/-- A circuit of 5 gates for the table. -/
def wit : Circuit :=
  { gates :=
      [ { op := GateOp.or, inputs := [3, 4] },
        { op := GateOp.and, inputs := [5, 10] },
        { op := GateOp.not, inputs := [11] },
        { op := GateOp.or, inputs := [5, 10] },
        { op := GateOp.and, inputs := [12, 13] } ],
    output := 14 }

theorem wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem wit_represents : Represents tab wit := by decide

end PEqualNP.Outside.L_clb_268

theorem PEqualNP.Outside.L_clb_268 :
    let A : Fin 5 → Fin 5 → Bool := fun u v => (32441377 : ℕ).testBit (5 * u.val + v.val)
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size = 5 ∧ PEqualNP.Represents.Represents A C) ∧
      ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → 5 ≤ C.size := by
  refine ⟨⟨PEqualNP.Outside.L_clb_268.wit, PEqualNP.Outside.L_clb_268.wit_fanInTwo, rfl,
    PEqualNP.Outside.L_clb_268.wit_represents⟩, ?_⟩
  exact PEqualNP.Outside.L_clb_268.lower
