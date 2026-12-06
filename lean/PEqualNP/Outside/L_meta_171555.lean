import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171555.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def M : ℕ := 68719476735

def T : ℕ := 7774126079

def base : List ℕ :=
  [1090785407, 2181574594, 4363383044, 8740700680, 18241094672, 68191127584]

def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b

lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]

def Gen (X : Multiset ℕ) (m : ℕ) : Prop :=
  m = M ∨ m = 0 ∨ ∃ a ∈ X, m = a ∨ ∃ b ∈ X, ∃ d, m = op d a b

def Step (X Y : Multiset ℕ) : Prop :=
  (∃ d a b R, X = a ::ₘ b ::ₘ R ∧ Y = op d a b ::ₘ R) ∨
  (∃ d a b R, X = a ::ₘ b ::ₘ R ∧ Y = op d a b ::ₘ a ::ₘ R) ∨
  (∃ m, Gen X m ∧ Y = m ::ₘ X)

def Der : ℕ → Multiset ℕ → Multiset ℕ → Prop
  | 0, X, Z => X = Z
  | n + 1, X, Z => ∃ Y, Step X Y ∧ Der n Y Z

lemma der_snoc : ∀ (n : ℕ) (X Y Z : Multiset ℕ), Der n X Y → Step Y Z → Der (n + 1) X Z := by
  intro n
  induction n with
  | zero =>
    intro X Y Z h hs
    have hXY : X = Y := h
    subst hXY
    exact ⟨Z, hs, rfl⟩
  | succ n ih =>
    intro X Y Z h hs
    obtain ⟨W, hW, hd⟩ := h
    exact ⟨W, hW, ih W Y Z hd hs⟩

lemma step_card {X Y : Multiset ℕ} (h : Step X Y) : Multiset.card X ≤ Multiset.card Y + 1 := by
  rcases h with ⟨d, a, b, R, rfl, rfl⟩ | ⟨d, a, b, R, rfl, rfl⟩ | ⟨m, _, rfl⟩ <;>
    simp only [Multiset.card_cons] <;> omega

lemma der_card : ∀ (n : ℕ) (X Z : Multiset ℕ), Der n X Z →
    Multiset.card X ≤ Multiset.card Z + n := by
  intro n
  induction n with
  | zero =>
    intro X Z h
    have hXZ : X = Z := h
    subst hXZ
    simp
  | succ n ih =>
    intro X Z h
    obtain ⟨Y, hs, hd⟩ := h
    have h1 := step_card hs
    have h2 := ih Y Z hd
    omega

lemma M_bit : ∀ p, p < 36 → M.testBit p = true := by decide

def Le (p q x : ℕ) : Prop := x.testBit p = true → x.testBit q = true

lemma le_op {p q : ℕ} (d : Bool) {a b : ℕ} (ha : Le p q a) (hb : Le p q b) :
    Le p q (op d a b) := by
  unfold Le at *
  cases d
  · simp only [op, Bool.cond_false, Nat.testBit_and, Bool.and_eq_true]
    exact fun h => ⟨ha h.1, hb h.2⟩
  · simp only [op, Bool.cond_true, Nat.testBit_or, Bool.or_eq_true]
    exact fun h => h.elim (fun h => Or.inl (ha h)) (fun h => Or.inr (hb h))

lemma le_M {p q : ℕ} (hq : q < 36) : Le p q M := by
  intro _
  exact M_bit q hq

lemma le_zero (p q : ℕ) : Le p q 0 := by
  unfold Le
  simp

lemma der_le {p q : ℕ} (hq : q < 36) : ∀ (n : ℕ) (X Z : Multiset ℕ), Der n X Z →
    (∀ x ∈ X, Le p q x) → ∀ z ∈ Z, Le p q z := by
  intro n
  induction n with
  | zero =>
    intro X Z h hX
    have hXZ : X = Z := h
    subst hXZ
    exact hX
  | succ n ih =>
    intro X Z h hX
    obtain ⟨Y, hs, hd⟩ := h
    apply ih Y Z hd
    rcases hs with ⟨d, a, b, R, rfl, rfl⟩ | ⟨d, a, b, R, rfl, rfl⟩ | ⟨m, hm, rfl⟩
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact le_op d (hX a (by simp)) (hX b (by simp))
      · exact hX y (by simp [hy])
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact le_op d (hX a (by simp)) (hX b (by simp))
      · rcases Multiset.mem_cons.mp hy with rfl | hy
        · exact hX y (by simp)
        · exact hX y (by simp [hy])
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · rcases hm with rfl | rfl | ⟨a, ha, rfl | ⟨b, hb, d, rfl⟩⟩
        · exact le_M hq
        · exact le_zero p q
        · exact hX y ha
        · exact le_op d (hX a ha) (hX b hb)
      · exact hX y hy

def ones : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 30, 31, 32]

def Zm : ℕ := 60945350656

def sepm (X : List ℕ) : Bool :=
  ones.all (fun p =>
    Nat.beq (X.foldl (fun acc x => bif x.testBit p then acc &&& x else acc) Zm) 0)

lemma ones_ok : ∀ p ∈ ones, p < 36 ∧ T.testBit p = true := by decide

lemma Zm_ok : ∀ q, q < 36 → Zm.testBit q = true → T.testBit q = false := by decide

lemma Zm_lt : Zm < 2 ^ 36 := by decide

lemma exists_bit {x : ℕ} (h : Nat.beq x 0 ≠ true) : ∃ q, x.testBit q = true := by
  by_contra hno
  apply h
  have h0 : x = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    cases hb : x.testBit i
    · rfl
    · exact absurd ⟨i, hb⟩ hno
  rw [h0]
  rfl

lemma bit_lt {x q : ℕ} (hx : x < 2 ^ 36) (h : x.testBit q = true) : q < 36 := by
  by_contra hge
  have hz : x.testBit q = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [hz] at h
  exact Bool.false_ne_true h

lemma foldm_bit (p q : ℕ) : ∀ (X : List ℕ) (acc : ℕ),
    (X.foldl (fun acc x => bif x.testBit p then acc &&& x else acc) acc).testBit q =
      (acc.testBit q && X.all (fun x => !(x.testBit p) || x.testBit q)) := by
  intro X
  induction X with
  | nil =>
    intro acc
    simp
  | cons x X ih =>
    intro acc
    simp only [List.foldl_cons, List.all_cons]
    rw [ih]
    cases hx : x.testBit p
    · simp
    · simp [Nat.testBit_and, Bool.and_assoc]

def tb (x p : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight x p) 1) 1

lemma tb_eq (x p : ℕ) : tb x p = x.testBit p := by
  unfold tb
  show Nat.beq ((x >>> p) &&& 1) 1 = (1 &&& (x >>> p) != 0)
  rw [Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x >>> p) with h | h <;> rw [h] <;> rfl

def sepmF (X : List ℕ) : Bool :=
  ones.all (fun p =>
    Nat.beq (X.foldl (fun acc x => bif tb x p then Nat.land acc x else acc) Zm) 0)

lemma sepmF_eq (X : List ℕ) : sepmF X = sepm X := by
  unfold sepmF sepm
  simp only [tb_eq]
  rfl

lemma sepm_fail {Y : List ℕ} (h : sepm Y ≠ true) :
    ∃ p q, p < 36 ∧ q < 36 ∧ T.testBit p = true ∧ T.testBit q = false ∧ ∀ y ∈ Y, Le p q y := by
  by_contra hcon
  apply h
  unfold sepm
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨hp25, hTp⟩ := ones_ok p hp
  by_contra hne
  apply hcon
  obtain ⟨q, hq⟩ := exists_bit hne
  rw [foldm_bit, Bool.and_eq_true, List.all_eq_true] at hq
  obtain ⟨hZq, hall⟩ := hq
  have hq25 : q < 36 := bit_lt Zm_lt hZq
  refine ⟨p, q, hp25, hq25, hTp, Zm_ok q hq25 hZq, ?_⟩
  intro y hy hyp
  have h1 := hall y hy
  rw [hyp] at h1
  simpa using h1

lemma t_contra {t p q : ℕ} (ht : t &&& M = T) (hp : p < 36) (hq : q < 36)
    (hTp : T.testBit p = true) (hTq : T.testBit q = false) (h : Le p q t) : False := by
  have e1 : T.testBit p = t.testBit p := by
    rw [← ht, Nat.testBit_and, M_bit p hp, Bool.and_true]
  have e2 : T.testBit q = t.testBit q := by
    rw [← ht, Nat.testBit_and, M_bit q hq, Bool.and_true]
  rw [e1] at hTp
  have h3 := h hTp
  rw [← e2, hTq] at h3
  exact Bool.noConfusion h3

lemma sepm_of_der (n : ℕ) (X : List ℕ) (t : ℕ) (h : Der n (↑X) {t}) (ht : t &&& M = T) :
    sepm X = true := by
  by_contra hne
  obtain ⟨p, q, hp, hq, hTp, hTq, hall⟩ := sepm_fail hne
  have htt : Le p q t := der_le hq n _ _ h
    (fun x hx => hall x (Multiset.mem_coe.mp hx)) t (by simp)
  exact t_contra ht hp hq hTp hTq htt

def goal : List ℕ → Bool
  | [x] => Nat.beq (x &&& M) T
  | _ => false

lemma s_op {s : List ℕ → Bool} {d : Bool} {a b : ℕ} {L : List ℕ} (h : s (op d a b :: L) = true) :
    (s ((a &&& b) :: L) || s ((a ||| b) :: L)) = true := by
  cases d
  · simp only [op, Bool.cond_false] at h
    simp [h]
  · simp only [op, Bool.cond_true] at h
    simp [h]

lemma coe_erase_head {X : List ℕ} {a : ℕ} {R : Multiset ℕ} (h : (↑X : Multiset ℕ) = a ::ₘ R) :
    a ∈ X ∧ (↑(X.erase a) : Multiset ℕ) = R := by
  constructor
  · have : a ∈ (↑X : Multiset ℕ) := by rw [h]; simp
    exact Multiset.mem_coe.mp this
  · rw [← Multiset.coe_erase, h, Multiset.erase_cons_head]

def body (s : List ℕ → Bool) (lf lg : Bool) (X : List ℕ) : Bool :=
  X.any (fun a => (X.erase a).any (fun b =>
      (Nat.ble a b && (s ((a &&& b) :: (X.erase a).erase b) ||
        s ((a ||| b) :: (X.erase a).erase b)))
      || (lf && (s ((a &&& b) :: X.erase b) || s ((a ||| b) :: X.erase b)))))
  || (lg && (s (M :: X) || s (0 :: X) ||
      X.any (fun a => X.any (fun b => Nat.ble a b && (s ((a &&& b) :: X) || s ((a ||| b) :: X))))))

lemma body_merge (s : List ℕ → Bool) (lf lg : Bool) (X : List ℕ) (d : Bool) (R : Multiset ℕ)
    (a b : ℕ) (hab : a ≤ b) (hX : (↑X : Multiset ℕ) = a ::ₘ b ::ₘ R)
    (hs : ∀ L : List ℕ, (↑L : Multiset ℕ) = op d a b ::ₘ R → s L = true) :
    body s lf lg X = true := by
  obtain ⟨ha, hXa⟩ := coe_erase_head hX
  obtain ⟨hb, hXb⟩ := coe_erase_head hXa
  have h1 : s (op d a b :: (X.erase a).erase b) = true :=
    hs _ (by rw [← Multiset.cons_coe, hXb])
  unfold body
  rw [Bool.or_eq_true]
  left
  rw [List.any_eq_true]
  refine ⟨a, ha, ?_⟩
  rw [List.any_eq_true]
  refine ⟨b, hb, ?_⟩
  rw [Bool.or_eq_true]
  left
  rw [Bool.and_eq_true]
  exact ⟨Nat.ble_eq_true_of_le hab, s_op h1⟩

lemma body_grow (s : List ℕ → Bool) (lf : Bool) (X : List ℕ) (d : Bool)
    (a b : ℕ) (hab : a ≤ b) (ha : a ∈ X) (hb : b ∈ X) (h1 : s (op d a b :: X) = true) :
    body s lf true X = true := by
  unfold body
  rw [Bool.or_eq_true]
  right
  rw [Bool.true_and, Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  refine ⟨a, ha, ?_⟩
  rw [List.any_eq_true]
  refine ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]
  exact ⟨Nat.ble_eq_true_of_le hab, s_op h1⟩

lemma body_complete (s : List ℕ → Bool) (lf lg : Bool) (X : List ℕ) (Y : Multiset ℕ)
    (hstep : Step (↑X) Y) (hs : ∀ L : List ℕ, (↑L : Multiset ℕ) = Y → s L = true)
    (hlf : Multiset.card Y = X.length → lf = true)
    (hlg : Multiset.card Y = X.length + 1 → lg = true) : body s lf lg X = true := by
  rcases hstep with ⟨d, a, b, R, hX, rfl⟩ | ⟨d, a, b, R, hX, rfl⟩ | ⟨m, hm, rfl⟩
  · rcases le_total a b with hab | hab
    · exact body_merge s lf lg X d R a b hab hX hs
    · apply body_merge s lf lg X d R b a hab
      · rw [hX, Multiset.cons_swap]
      · intro L hL
        apply hs
        rw [hL, op_comm]
  · obtain ⟨ha, hXa⟩ := coe_erase_head hX
    obtain ⟨hb, _⟩ := coe_erase_head hXa
    have hXb : (↑(X.erase b) : Multiset ℕ) = a ::ₘ R := by
      rw [← Multiset.coe_erase, hX, Multiset.cons_swap, Multiset.erase_cons_head]
    have hl : lf = true := by
      apply hlf
      have h1 := congrArg Multiset.card hX
      simp only [Multiset.coe_card, Multiset.card_cons] at h1 ⊢
      omega
    have h1 : s (op d a b :: X.erase b) = true := hs _ (by rw [← Multiset.cons_coe, hXb])
    unfold body
    rw [Bool.or_eq_true]
    left
    rw [List.any_eq_true]
    refine ⟨a, ha, ?_⟩
    rw [List.any_eq_true]
    refine ⟨b, hb, ?_⟩
    rw [Bool.or_eq_true]
    right
    rw [Bool.and_eq_true]
    exact ⟨hl, s_op h1⟩
  · have hl : lg = true := hlg (by simp)
    subst hl
    have h1 : s (m :: X) = true := hs _ (Multiset.cons_coe m X).symm
    rcases hm with rfl | rfl | ⟨a, ha, hma | ⟨b, hb, d, rfl⟩⟩
    · unfold body
      simp [h1]
    · unfold body
      simp [h1]
    · have ha' : a ∈ X := Multiset.mem_coe.mp ha
      rw [hma] at h1
      apply body_grow s lf X false a a (le_refl a) ha' ha'
      simp only [op, Bool.cond_false, Nat.and_self]
      exact h1
    · have ha' : a ∈ X := Multiset.mem_coe.mp ha
      have hb' : b ∈ X := Multiset.mem_coe.mp hb
      rcases le_total a b with hab | hab
      · exact body_grow s lf X d a b hab ha' hb' h1
      · apply body_grow s lf X d b a hab hb' ha'
        rw [op_comm]
        exact h1

def search : ℕ → List ℕ → Bool
  | 0, X => goal X
  | f + 1, X =>
    goal X || (Nat.ble X.length (f + 2) && sepmF X &&
      body (search f) (Nat.ble X.length (f + 1)) (Nat.ble X.length f) X)

lemma search_succ (f : ℕ) (X : List ℕ) : search (f + 1) X =
    (goal X || (Nat.ble X.length (f + 2) && sepmF X &&
      body (search f) (Nat.ble X.length (f + 1)) (Nat.ble X.length f) X)) := by
  rw [search]

theorem search_complete : ∀ (n fuel : ℕ) (X : List ℕ) (t : ℕ), Der n (↑X) {t} → t &&& M = T →
    n ≤ fuel → search fuel X = true := by
  intro n
  induction n with
  | zero =>
    intro fuel X t h ht _
    have hX : X = [t] := Multiset.coe_eq_singleton.mp h
    subst hX
    cases fuel with
    | zero => simp [search, goal, ht]
    | succ f => simp [search_succ, goal, ht]
  | succ n ih =>
    intro fuel X t h ht hn
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hsz := der_card (n + 1) _ _ h
    simp only [Multiset.coe_card, Multiset.card_singleton] at hsz
    have hsep : sepmF X = true := by
      rw [sepmF_eq]
      exact sepm_of_der (n + 1) X t h ht
    obtain ⟨Y, hstep, hder⟩ := h
    have hszY := der_card n _ _ hder
    simp only [Multiset.card_singleton] at hszY
    have hguard : Nat.ble X.length (f + 2) = true := Nat.ble_eq_true_of_le (by omega)
    have key := body_complete (search f) (Nat.ble X.length (f + 1)) (Nat.ble X.length f) X Y hstep
      (fun L hL => ih f L t (by rw [hL]; exact hder) ht (by omega))
      (fun hc => Nat.ble_eq_true_of_le (by omega))
      (fun hc => Nat.ble_eq_true_of_le (by omega))
    rw [search_succ, key, hguard, hsep]
    simp

def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (fun s => a :: s)

lemma mem_subs : ∀ (l s : List ℕ), s.Sublist l → s ∈ subs l := by
  intro l
  induction l with
  | nil =>
    intro s h
    have : s = [] := List.sublist_nil.mp h
    subst this
    simp [subs]
  | cons a l ih =>
    intro s h
    rw [List.sublist_cons_iff] at h
    simp only [subs, List.mem_append, List.mem_map]
    rcases h with h | ⟨r, rfl, hr⟩
    · exact Or.inl (ih s h)
    · exact Or.inr ⟨r, ih r hr, rfl⟩

def chk : Bool :=
  (subs base).all (fun S => !(search 6 S))

theorem chk_true : chk = true := by decide +kernel

def gm (g : Gate) (w : List ℕ) : ℕ :=
  match g.op, g.inputs with
  | GateOp.and, [] => M
  | GateOp.and, [a] => w.getD a 0
  | GateOp.and, a :: b :: _ => w.getD a 0 &&& w.getD b 0
  | GateOp.or, [] => 0
  | GateOp.or, [a] => w.getD a 0
  | GateOp.or, a :: b :: _ => w.getD a 0 ||| w.getD b 0
  | GateOp.not, [] => M
  | GateOp.not, a :: _ => w.getD a 0 ^^^ M
  | _, _ => 0

def mw (gs : List Gate) : List ℕ := gs.foldl (fun w g => w ++ [gm g w]) base

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

lemma getD_tb (p : ℕ) (w : List ℕ) (i : ℕ) :
    (w.map (fun m => m.testBit p)).getD i false = (w.getD i 0).testBit p := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp

lemma gm_tb (p : ℕ) (hp : p < 36) (g : Gate) (hg : Ok g) (w : List ℕ) :
    (gm g w).testBit p =
      g.op.eval (g.inputs.map fun i => (w.map (fun m => m.testBit p)).getD i false) := by
  obtain ⟨o, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  dsimp only at hlen
  have hM := M_bit p hp
  rcases hop with rfl | rfl
  · match inputs, hlen with
    | [], _ => simp [gm, GateOp.eval, hM]
    | [a], _ =>
      simp [gm, GateOp.eval]
      cases w[a]? <;> simp
    | [a, b], _ =>
      simp [gm, GateOp.eval, Nat.testBit_and]
      cases w[a]? <;> cases w[b]? <;> simp
    | _ :: _ :: _ :: _, h => simp at h
  · match inputs, hlen with
    | [], _ => simp [gm, GateOp.eval]
    | [a], _ =>
      simp [gm, GateOp.eval]
      cases w[a]? <;> simp
    | [a, b], _ =>
      simp [gm, GateOp.eval, Nat.testBit_or]
      cases w[a]? <;> cases w[b]? <;> simp
    | _ :: _ :: _ :: _, h => simp at h

lemma fold_tb (p : ℕ) (hp : p < 36) : ∀ (gs : List Gate) (wm : List ℕ), (∀ g ∈ gs, Ok g) →
    (gs.foldl (fun w g => w ++ [gm g w]) wm).map (fun m => m.testBit p) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (wm.map (fun m => m.testBit p)) := by
  intro gs
  induction gs with
  | nil =>
    intro wm _
    rfl
  | cons g gs ih =>
    intro wm h
    simp only [List.foldl_cons]
    rw [ih (wm ++ [gm g wm]) (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    congr 1
    rw [List.map_append, List.map_singleton, gm_tb p hp g (h g (by simp)) wm]

lemma base_tb : ∀ (u : Fin 6) (v : Fin 6),
    base.map (fun m => m.testBit (6 * u.val + v.val)) = (List.ofFn (fun k : Fin 6 => decide (k = u ∨ k = v))) := by
  decide

lemma T_ok : ∀ (u : Fin 6) (v : Fin 6), T.testBit (6 * u.val + v.val) =
    (4427711 : ℕ).testBit (6 * min u.val v.val + max u.val v.val) := by
  decide

lemma wires_tb (C : Circuit) (hC : Monotone2 C) (u : Fin 6) (v : Fin 6) :
    (mw C.gates).map (fun m => m.testBit (6 * u.val + v.val)) = C.wires (List.ofFn (fun k : Fin 6 => decide (k = u ∨ k = v))) := by
  unfold mw Circuit.wires
  rw [fold_tb _ (by omega) C.gates base (fun g hg => hC g hg), base_tb u v]

lemma out_mask (C : Circuit) (hC : Monotone2 C)
    (hR : ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (4427711 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :
    (mw C.gates).getD C.output 0 &&& M = T := by
  have key : ∀ (u : Fin 6) (v : Fin 6), ((mw C.gates).getD C.output 0).testBit (6 * u.val + v.val) =
      T.testBit (6 * u.val + v.val) := by
    intro u v
    have h := hR u v
    unfold Circuit.eval at h
    rw [← wires_tb C hC u v, getD_tb] at h
    rw [T_ok u v]
    exact h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 36
  · have h := key ⟨i / 6, by omega⟩ ⟨i % 6, by omega⟩
    have e : 6 * (i / 6) + i % 6 = i := Nat.div_add_mod i 6
    simp only [e] at h
    rw [h, M_bit i hi, Bool.and_true]
  · have h1 : M.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : M < 2 ^ 36)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : T.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : T < 2 ^ 36)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2, Bool.and_false]

lemma mw_snoc (gs : List Gate) (g : Gate) : mw (gs ++ [g]) = mw gs ++ [gm g (mw gs)] := by
  simp [mw, List.foldl_append]

lemma mw_length (gs : List Gate) : (mw gs).length = 6 + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [mw_snoc]
    simp only [List.length_append, List.length_singleton, ih]
    omega

lemma gate_cases (g : Gate) (hg : Ok g) :
    ((∀ w : List ℕ, gm g w = M) ∨ (∀ w : List ℕ, gm g w = 0)) ∨
    (∃ a ∈ g.inputs, ∀ w : List ℕ, gm g w = w.getD a 0) ∨
    (∃ a ∈ g.inputs, ∃ b ∈ g.inputs, a ≠ b ∧ ∃ d, ∀ w : List ℕ,
      gm g w = op d (w.getD a 0) (w.getD b 0)) := by
  obtain ⟨o, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  dsimp only at hlen
  rcases hop with rfl | rfl
  · match inputs, hlen with
    | [], _ => exact Or.inl (Or.inl (fun w => rfl))
    | [a], _ => exact Or.inr (Or.inl ⟨a, by simp, fun w => rfl⟩)
    | [a, b], _ =>
      by_cases hab : a = b
      · subst hab
        exact Or.inr (Or.inl ⟨a, by simp, fun w => by simp [gm]⟩)
      · exact Or.inr (Or.inr ⟨a, by simp, b, by simp, hab, false, fun w => by simp [gm, op]⟩)
    | _ :: _ :: _ :: _, h => simp at h
  · match inputs, hlen with
    | [], _ => exact Or.inl (Or.inr (fun w => rfl))
    | [a], _ => exact Or.inr (Or.inl ⟨a, by simp, fun w => rfl⟩)
    | [a, b], _ =>
      by_cases hab : a = b
      · subst hab
        exact Or.inr (Or.inl ⟨a, by simp, fun w => by simp [gm]⟩)
      · exact Or.inr (Or.inr ⟨a, by simp, b, by simp, hab, true, fun w => by simp [gm, op]⟩)
    | _ :: _ :: _ :: _, h => simp at h

lemma gate_cases' (g : Gate) (hg : Ok g) (w : List ℕ) :
    (gm g w = M ∨ gm g w = 0) ∨
    (∃ a, a < w.length ∧ gm g w = w.getD a 0) ∨
    (∃ a, a < w.length ∧ ∃ b, b < w.length ∧ a ≠ b ∧ ∃ d, gm g w = op d (w.getD a 0) (w.getD b 0)) := by
  rcases gate_cases g hg with (hc | hc) | ⟨a, _, hu⟩ | ⟨a, _, b, _, hab, d, hbin⟩
  · exact Or.inl (Or.inl (hc w))
  · exact Or.inl (Or.inr (hc w))
  · by_cases ha : a < w.length
    · exact Or.inr (Or.inl ⟨a, ha, hu w⟩)
    · have h0 : w.getD a 0 = 0 := List.getD_eq_default _ _ (by omega)
      exact Or.inl (Or.inr (by rw [hu w, h0]))
  · by_cases ha : a < w.length
    · by_cases hb : b < w.length
      · exact Or.inr (Or.inr ⟨a, ha, b, hb, hab, d, hbin w⟩)
      · have h0 : w.getD b 0 = 0 := List.getD_eq_default _ _ (by omega)
        cases d
        · exact Or.inl (Or.inr (by rw [hbin w, h0]; simp [op]))
        · exact Or.inr (Or.inl ⟨a, ha, by rw [hbin w, h0]; simp [op]⟩)
    · have h0 : w.getD a 0 = 0 := List.getD_eq_default _ _ (by omega)
      by_cases hb : b < w.length
      · cases d
        · exact Or.inl (Or.inr (by rw [hbin w, h0]; simp [op]))
        · exact Or.inr (Or.inl ⟨b, hb, by rw [hbin w, h0]; simp [op]⟩)
      · have h0b : w.getD b 0 = 0 := List.getD_eq_default _ _ (by omega)
        exact Or.inl (Or.inr (by rw [hbin w, h0, h0b]; cases d <;> simp [op]))

theorem frontier : ∀ (gs : List Gate), (∀ g ∈ gs, Ok g) →
    ∀ W : Finset ℕ, (∀ w ∈ W, w < 6 + gs.length) →
    ∃ W0 : Finset ℕ, W0 ⊆ Finset.range 6 ∧ ∃ n, n ≤ gs.length ∧
      Der n (W0.val.map (fun i => base.getD i 0)) (W.val.map (fun i => (mw gs).getD i 0)) := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ W hW
    refine ⟨W, ?_, 0, le_refl _, rfl⟩
    intro w hw
    have := hW w hw
    simpa using this
  | append_singleton gs g ih =>
    intro hok W hW
    have hok' : ∀ g' ∈ gs, Ok g' := fun g' hg' => hok g' (by simp [hg'])
    have hg : Ok g := hok g (by simp)
    have hlen : (mw gs).length = 6 + gs.length := mw_length gs
    have h1 : ∀ i < 6 + gs.length, (mw (gs ++ [g])).getD i 0 = (mw gs).getD i 0 := by
      intro i hi
      rw [mw_snoc, List.getD_append _ _ _ _ (by omega)]
    have h2 : (mw (gs ++ [g])).getD (6 + gs.length) 0 = gm g (mw gs) := by
      rw [mw_snoc, List.getD_append_right _ _ _ _ (by omega)]
      simp [hlen]
    have hmap : ∀ A : Finset ℕ, (∀ w ∈ A, w < 6 + gs.length) →
        A.val.map (fun i => (mw (gs ++ [g])).getD i 0) =
          A.val.map (fun i => (mw gs).getD i 0) := by
      intro A hA
      apply Multiset.map_congr rfl
      intro w hw
      exact h1 w (hA w (Finset.mem_val.mp hw))
    have hlen2 : (gs ++ [g]).length = gs.length + 1 := by simp
    by_cases hNW : (6 + gs.length) ∈ W
    · have hAlt : ∀ w ∈ W.erase (6 + gs.length), w < 6 + gs.length := by
        intro w hw
        have hw' := Finset.mem_erase.mp hw
        have := hW w hw'.2
        rw [hlen2] at this
        have hne := hw'.1
        omega
      have hWval : W.val = (6 + gs.length) ::ₘ (W.erase (6 + gs.length)).val := by
        rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_val.mpr hNW)]
      have hWmap : W.val.map (fun i => (mw (gs ++ [g])).getD i 0) =
          gm g (mw gs) ::ₘ (W.erase (6 + gs.length)).val.map (fun i => (mw gs).getD i 0) := by
        rw [hWval, Multiset.map_cons, h2, hmap _ hAlt]
      rw [hWmap]
      generalize W.erase (6 + gs.length) = A at hAlt
      have ins : ∀ (a : ℕ) (B : Finset ℕ), a ∉ B →
          (insert a B).val.map (fun i => (mw gs).getD i 0) =
            (mw gs).getD a 0 ::ₘ B.val.map (fun i => (mw gs).getD i 0) := by
        intro a B ha
        rw [Finset.insert_val_of_notMem ha, Multiset.map_cons]
      have ers : ∀ (a : ℕ) (B : Finset ℕ), a ∈ B →
          B.val.map (fun i => (mw gs).getD i 0) =
            (mw gs).getD a 0 ::ₘ (B.erase a).val.map (fun i => (mw gs).getD i 0) := by
        intro a B ha
        rw [Finset.erase_val, ← Multiset.map_cons (fun i => (mw gs).getD i 0),
          Multiset.cons_erase (Finset.mem_val.mpr ha)]
      have finish : ∀ (W' : Finset ℕ), (∀ w ∈ W', w < 6 + gs.length) → ∀ Y : Multiset ℕ,
          Step (W'.val.map (fun i => (mw gs).getD i 0)) Y →
          ∃ W0 : Finset ℕ, W0 ⊆ Finset.range 6 ∧ ∃ n, n ≤ (gs ++ [g]).length ∧
            Der n (W0.val.map (fun i => base.getD i 0)) Y := by
        intro W' hW' Y hs
        obtain ⟨W0, hW0, n, hn, hD⟩ := ih hok' W' hW'
        exact ⟨W0, hW0, n + 1, by rw [hlen2]; omega, der_snoc n _ _ _ hD hs⟩
      have hinsLt : ∀ (a : ℕ) (B : Finset ℕ), a < 6 + gs.length →
          (∀ w ∈ B, w < 6 + gs.length) → ∀ w ∈ insert a B, w < 6 + gs.length := by
        intro a B ha hB w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact ha
        · exact hB w hw
      rcases gate_cases' g hg (mw gs) with (hc | hc) | ⟨a, ha, hu⟩ | ⟨a, ha, b, hb, hab, d, hbin⟩
      · rw [hc]
        exact finish A hAlt _ (Or.inr (Or.inr ⟨M, Or.inl rfl, rfl⟩))
      · rw [hc]
        exact finish A hAlt _ (Or.inr (Or.inr ⟨0, Or.inr (Or.inl rfl), rfl⟩))
      · have haN : a < 6 + gs.length := by rw [← hlen]; exact ha
        rw [hu]
        by_cases haA : a ∈ A
        · have hmem : (mw gs).getD a 0 ∈ A.val.map (fun i => (mw gs).getD i 0) :=
            Multiset.mem_map_of_mem _ (Finset.mem_val.mpr haA)
          exact finish A hAlt _ (Or.inr (Or.inr
            ⟨_, Or.inr (Or.inr ⟨_, hmem, Or.inl rfl⟩), rfl⟩))
        · have hW' := hinsLt a A haN hAlt
          obtain ⟨W0, hW0, n, hn, hD⟩ := ih hok' (insert a A) hW'
          refine ⟨W0, hW0, n, by rw [hlen2]; omega, ?_⟩
          rw [← ins a A haA]
          exact hD
      · have haN : a < 6 + gs.length := by rw [← hlen]; exact ha
        have hbN : b < 6 + gs.length := by rw [← hlen]; exact hb
        rw [hbin]
        by_cases haA : a ∈ A
        · by_cases hbA : b ∈ A
          · have hma : (mw gs).getD a 0 ∈ A.val.map (fun i => (mw gs).getD i 0) :=
              Multiset.mem_map_of_mem _ (Finset.mem_val.mpr haA)
            have hmb : (mw gs).getD b 0 ∈ A.val.map (fun i => (mw gs).getD i 0) :=
              Multiset.mem_map_of_mem _ (Finset.mem_val.mpr hbA)
            exact finish A hAlt _ (Or.inr (Or.inr
              ⟨_, Or.inr (Or.inr ⟨_, hma, Or.inr ⟨_, hmb, d, rfl⟩⟩), rfl⟩))
          · apply finish (insert b A) (hinsLt b A hbN hAlt)
            rw [ins b A hbA, ers a A haA]
            exact Or.inr (Or.inl ⟨d, _, _, _, Multiset.cons_swap _ _ _, rfl⟩)
        · by_cases hbA : b ∈ A
          · apply finish (insert a A) (hinsLt a A haN hAlt)
            rw [ins a A haA, ers b A hbA]
            refine Or.inr (Or.inl ⟨d, (mw gs).getD b 0, (mw gs).getD a 0, _,
              Multiset.cons_swap _ _ _, ?_⟩)
            rw [op_comm]
          · have haB : a ∉ insert b A := by
              intro h
              rcases Finset.mem_insert.mp h with h | h
              · exact hab h
              · exact haA h
            apply finish (insert a (insert b A)) (hinsLt a _ haN (hinsLt b A hbN hAlt))
            rw [ins a _ haB, ins b A hbA]
            exact Or.inl ⟨d, _, _, _, rfl, rfl⟩
    · have hW' : ∀ w ∈ W, w < 6 + gs.length := by
        intro w hw
        have := hW w hw
        rw [hlen2] at this
        have hne : w ≠ 6 + gs.length := fun h => hNW (h ▸ hw)
        omega
      obtain ⟨W0, hW0, n, hn, hD⟩ := ih hok' W hW'
      refine ⟨W0, hW0, n, by rw [hlen2]; omega, ?_⟩
      rw [hmap W hW']
      exact hD

lemma start_list (W0 : Finset ℕ) (h : W0 ⊆ Finset.range 6) :
    ∃ S ∈ subs base, W0.val.map (fun i => base.getD i 0) = (↑S : Multiset ℕ) := by
  have hb : (List.range 6).map (fun i => base.getD i 0) = base := by decide
  have hs : (((List.range 6).filter (fun i => decide (i ∈ W0))).map
      (fun i => base.getD i 0)).Sublist ((List.range 6).map (fun i => base.getD i 0)) :=
    List.Sublist.map _ List.filter_sublist
  rw [hb] at hs
  refine ⟨_, mem_subs _ _ hs, ?_⟩
  have e : W0.val = (↑((List.range 6).filter (fun i => decide (i ∈ W0))) : Multiset ℕ) := by
    apply (Multiset.Nodup.ext W0.nodup
      (Multiset.coe_nodup.mpr (List.nodup_range.filter _))).mpr
    intro x
    simp only [Finset.mem_val, Multiset.mem_coe, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    constructor
    · intro hx
      exact ⟨Finset.mem_range.mp (h hx), hx⟩
    · exact fun hx => hx.2
  rw [e, Multiset.map_coe]

theorem lower (C : Circuit) (h1 : Monotone2 C) (h3 : C.size ≤ 6)
    (h4 : ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (4427711 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) : False := by
  have hT := out_mask C h1 h4
  have h3' : C.gates.length ≤ 6 := h3
  by_cases hout : C.output < 6 + C.gates.length
  · obtain ⟨W0, hW0, n, hn, hD⟩ := frontier C.gates (fun g hg => h1 g hg)
      {C.output} (by simpa using hout)
    simp only [Finset.singleton_val, Multiset.map_singleton] at hD
    obtain ⟨S, hS, hSeq⟩ := start_list W0 hW0
    rw [hSeq] at hD
    have hc := List.all_eq_true.mp chk_true S hS
    simp only [Bool.not_eq_true'] at hc
    have hs := search_complete n 6 S _ hD hT (le_trans hn h3')
    rw [hc] at hs
    exact Bool.false_ne_true hs
  · have h0 : (mw C.gates).getD C.output 0 = 0 :=
      List.getD_eq_default _ _ (by rw [mw_length]; omega)
    rw [h0] at hT
    revert hT
    decide

end PEqualNP.Outside.L_meta_171555.Helpers

theorem PEqualNP.Outside.L_meta_171555 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 6 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4427711 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  intro h
  obtain ⟨C, h1, h3, h4⟩ := h
  exact PEqualNP.Outside.L_meta_171555.Helpers.lower C h1 h3 h4
