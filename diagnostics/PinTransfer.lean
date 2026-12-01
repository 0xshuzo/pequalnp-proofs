import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_121814
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {R : ℕ → ℕ}
private def word80 (xs : List Nat) : Nat := xs.foldl (fun a b => (a <<< 80) ||| b) 0
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
def Z0 : ℕ → ℕ := fun _ => 0
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
inductive SolE (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → SolE R m T q 0 S
  | un {q t : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → SolE R m T q t (insert (a ^^^ m) S) → SolE R m T (q + 1) (t + 1) S
  | bi {q t : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      SolE R m T q t (insert (op d a b) S) → SolE R m T (q + 1) t S
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
def NN : Nat := 501
def AA : Nat := (word80 [0xffffb,0xfffef7fffdffff7bfffe,0xeffffbfffeeffffbbfff,0xeef7ffb57ffb5aabffdb,0xffdbffdb56bffdabffdf,0xfed6bffd7ffbffdb6fff,0x6fff0000000000000000])
def rawP : List ℕ := [(word80 [0x7fffc0000007fffc1e00,0xa00010090009100,0xb00010090100a0058040,0x9201400b02c048404c0,0x4928,0x64a10449410a508224a,0x2088a9333a00889886ab,0x60f09280000002080000,0x1bffc010800028001f,0xfe0600010003ffc36000,0x6fffaaaeaaad55b56adb]), (word80 [0x7fffc0,0x0,0x1ffff07fffdc000,0x240601042033205320,0x60000203112071030012,0x5240e20610481cc8280,0x8252,0xd494000928014a100494,0x401150044c22357004cd,0xce002501000018200018,0x1800004000018bffc0,0x1080017ff800186fff,0x6000cccb333666d9b36e]), (word80 [0x3fffe0000001ffff,0x1ffff7000000000,0x809400100521056005,0x4020c0923409404a0810,0x96012809434029082b00,0x11088,0x18222090452d91004122,0x854668409203265b8810,0x6011088400004080001b,0xffc00003060001a00000,0xc0bffc0000001b0000,0x6ffff0f3c3c7871e3c73]), (word80 [0x7fffc1ffff,0x7fffdc00000000000000,0x38201103c0038003,0x8100503c0003801c1ac0,0x5800b00582681e001c00,0x22410,0x610441220846022199c4,0x66471991ce440601101,0x82024100000300abffc0,0x1806bffc000000,0xd600000000001b6fff,0xff03fc07f81fc07c]), (word80 [0x1ffff000000,0xffff8000007fffdc0000,0x0,0x609206a404a004a004a,0x34a0520005202901285,0x600ac056000150015000,0xbc0e0,0x8038043c70081c0111f8,0xe0078001e0000781001e,0x4200e3000035a000000,0x1b500000000000,0xd6bffd7ffbffc00000,0x3fff8001fff80]), (word80 [0xffffbfffef0000000000,0x0,0x281c000000c000c000c,0x26a81c0241c00e00001,0x80030018000060006000,0xc0703,0x1c0863f818fe07a1e00,0x878021e0048780021e0,0x84470357ff800000000,0x1b56bffdabffdf,0xfe000000000000000000,0x3ffffffe00000]), (word80 [0x1ffff7fffde,0x0,0x0,0x42e004b447002700270,0x600006003000006,0xc0060000180018000,0xff803,0xfe00f7c001f00043e000,0xf8003e0008f80023e00,0x8780357ffb5aabffdb,0xffdbffc0000000000000,0x0,0xfffc000000000000])]
def TG : ℕ := (word80 [0xffffb,0xfffef7fffdffff7bfffe,0xeffffbfffeeffffbbfff,0xeef7ffb57ffb5aabffdb,0xffdbffdb56bffdabffdf,0xfed6bffd7ffbffdb6fff,0x6fffffffffffffffffff])
def FPM : ℕ := 2 ^ 64 - 1
def FULL : ℕ := 2 ^ NN - 1
def kz (Z : ℕ) : ℕ := (List.range 7).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else
  (bif Nat.testBit Z (i + 7) then Nat.lor x (Nat.xor FULL (Nat.land (rawP.getD i 0) (Nat.lor (Nat.shiftRight (rawP.getD i 0) NN) FPM))) else x)) 0
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
def tw (e : Bool × ℕ × ℕ) : ℕ := op e.1 (rawP.getD e.2.1 0) (rawP.getD e.2.2 0)
def rawL (E : List (Bool × ℕ × ℕ)) : List ℕ := rawP ++ E.map tw
def WZ (E : List (Bool × ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (Bool × ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def ImpOne (E : List (Bool × ℕ × ℕ)) (L : ℕ) : Prop := ∀ q < L, ¬ SolE Z0 (mz 0) (tz 0) q 1 (C (mz 0) (WZ E 0))
section
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
end
lemma SolE.toSol {m T q t : ℕ} {S : Set ℕ} (h : SolE R m T q t S) : Sol R m T q S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 ha ih
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
section
variable (m : ℕ)
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
def isNotOp (g : Gate) : Bool := match g.op with | .not => true | _ => false
lemma isNotOp_eq_true (g : Gate) : isNotOp g = true ↔ g.op = GateOp.not := by
  cases g with | mk op ins => cases op <;> simp [isNotOp]
lemma ex_solE {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) →
    ∃ q t, q + (gs.countP isNotOp - t) ≤ gs.length ∧
      t ≤ gs.countP isNotOp ∧ SolE Z0 m T q t S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact ⟨0, 0, by simp, by simp, .done (getD_mem hw h0 i)⟩
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have hstay : gv m w ⟨o, l⟩ ∈ S → ∃ q t, q + (gs.countP isNotOp - t) ≤ gs.length ∧
        t ≤ gs.countP isNotOp ∧ SolE Z0 m T q t S := fun h =>
      ih (w ++ [gv m w ⟨o, l⟩]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT
    have hgo := ih (w ++ [gv m w ⟨o, l⟩]) (insert (gv m w ⟨o, l⟩) S) (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => obtain ⟨q, t, h1, h2, h3⟩ := hstay hm; exact ⟨q, t, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, h3⟩
      | [i] => obtain ⟨q, t, h1, h2, h3⟩ := hstay (rd i); exact ⟨q, t, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, h3⟩
      | i :: j :: _ =>
        obtain ⟨q, t, h1, h2, h3⟩ := hgo
        exact ⟨q + 1, t, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, .bi (d := false) (rd i) (rd j) (al0 _ _ _) h3⟩
    · match l with
      | [] => obtain ⟨q, t, h1, h2, h3⟩ := hstay h0; exact ⟨q, t, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, h3⟩
      | [i] => obtain ⟨q, t, h1, h2, h3⟩ := hstay (rd i); exact ⟨q, t, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, h3⟩
      | i :: j :: _ =>
        obtain ⟨q, t, h1, h2, h3⟩ := hgo
        exact ⟨q + 1, t, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, .bi (d := true) (rd i) (rd j) (al0 _ _ _) h3⟩
    · match l with
      | [] => obtain ⟨q, t, h1, h2, h3⟩ := hstay hm; exact ⟨q, t, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, h3⟩
      | i :: _ =>
        obtain ⟨q, t, h1, h2, h3⟩ := hgo
        exact ⟨q + 1, t + 1, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, .un (rd i) h3⟩
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev PinCell := ℕ × ℕ
def pinNext (m : ℕ) (w : List PinCell) (g : Gate) : PinCell :=
  (gv m (w.map Prod.fst) g, gv 3 (w.map Prod.snd) g)
def pinTrace (m : ℕ) (gs : List Gate) (w : List PinCell) :=
  gs.foldl (fun z g => z ++ [pinNext m z g]) w
def pinQuiet (m : ℕ) (w : PinCell) : Prop :=
  w.2.testBit 0 = w.2.testBit 1 ∨ w.1 = 0 ∨ w.1 = m

theorem pinRead {α : Type} (f : PinCell → α) (w : List PinCell) (i : ℕ) :
    (w.map f).getD i (f (0,0)) = f (w.getD i (0,0)) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[i]? <;> rfl

theorem pinAll (p : PinCell → Prop) (hz : p (0,0)) (w : List PinCell)
    (h : ∀ a ∈ w, p a) (i : ℕ) : p (w.getD i (0,0)) := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega)]
    exact hz

theorem pinTraceFirst (m) (gs : List Gate) (w : List PinCell) :
    (pinTrace m gs w).map Prod.fst = ex m gs (w.map Prod.fst) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (pinTrace m gs (w ++ [pinNext m w g])).map Prod.fst = ex m gs _
    rw [ih,List.map_append]
    rfl
theorem pinTraceSecond (m) (gs : List Gate) (w : List PinCell) :
    (pinTrace m gs w).map Prod.snd = ex 3 gs (w.map Prod.snd) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (pinTrace m gs (w ++ [pinNext m w g])).map Prod.snd = ex 3 gs _
    rw [ih,List.map_append]
    rfl

theorem pinAbsorb {a m : ℕ} (h : a &&& m = a) : a ||| m = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  have v := congrArg (fun z : ℕ => z.testBit i) h
  change (a &&& m).testBit i = a.testBit i at v
  simp only [Nat.testBit_and] at v
  rw [Nat.testBit_or]
  cases h1 : a.testBit i <;> cases h2 : m.testBit i <;> simp_all

theorem pinBin {m : ℕ} {S : Set ℕ} (d : Bool) (x y : PinCell) (hx : pinQuiet m x)
    (hy : pinQuiet m y) (mx : x.1 ∈ S) (my : y.1 ∈ S) (hnx : x.1 &&& m = x.1)
    (hny : y.1 &&& m = y.1) (hz : 0 ∈ S) (hm : m ∈ S)
    (bad : ¬pinQuiet m (op d x.1 y.1,op d x.2 y.2)) : op d x.1 y.1 ∈ S := by
  rcases hx with hx | hx | hx
  · rcases hy with hy | hy | hy
    · exfalso
      apply bad
      left
      change (op d x.2 y.2).testBit 0 = (op d x.2 y.2).testBit 1
      cases d
      · change (x.2 &&& y.2).testBit 0 = (x.2 &&& y.2).testBit 1
        rw [Nat.testBit_and,Nat.testBit_and,hx,hy]
      · change (x.2 ||| y.2).testBit 0 = (x.2 ||| y.2).testBit 1
        rw [Nat.testBit_or,Nat.testBit_or,hx,hy]
    · cases d <;> simp [op,hy,hz,mx]
    · cases d <;> simp [op,hy,hnx,pinAbsorb hnx,mx,hm]
  · cases d <;> simp [op,hx,hz,my]
  · cases d <;> simp [op,hx,Nat.and_comm m y.1,Nat.or_comm m y.1,hny,pinAbsorb hny,my,hm]

theorem pinNot (m : ℕ) (x : PinCell) (h : pinQuiet m x) : pinQuiet m (x.1 ^^^ m,x.2 ^^^ 3) := by
  rcases h with e | e | e
  · left
    simp only [Nat.testBit_xor]
    rw [e]
    rfl
  · right
    right
    simp [e]
  · right
    left
    simp [e]

theorem pinSkipped (m : ℕ) (w : List PinCell) (g : Gate) (S : Set ℕ)
    (legal : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp))
    (quiet : ∀ a ∈ w, pinQuiet m a)
    (mem : ∀ a ∈ w, a.1 ∈ S) (norm : ∀ a ∈ w, a.1 &&& m = a.1)
    (hz : 0 ∈ S) (hm : m ∈ S) (bad : ¬pinQuiet m (pinNext m w g)) :
    isNotOp g = false ∧ (pinNext m w g).1 ∈ S := by
  let rd := fun i => w.getD i (0,0)
  have readF (i) : (w.map Prod.fst).getD i 0 = (rd i).1 := pinRead Prod.fst w i
  have readS (i) : (w.map Prod.snd).getD i 0 = (rd i).2 := pinRead Prod.snd w i
  have qr := pinAll (pinQuiet m) (Or.inr (Or.inl rfl)) w quiet
  have mr := pinAll (fun a => a.1 ∈ S) hz w mem
  have nr := pinAll (fun a => a.1 &&& m = a.1) (by simp) w norm
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at legal
  rcases legal with rfl | rfl | rfl
  · refine ⟨rfl,?_⟩
    match l with
    | [] => exact hm
    | [i] => simpa only [pinNext,gv,readF] using mr i
    | i::j::_ =>
      simp only [pinNext,gv,readF,readS] at bad ⊢
      exact pinBin false _ _ (qr i) (qr j) (mr i) (mr j) (nr i) (nr j) hz hm bad
  · refine ⟨rfl,?_⟩
    match l with
    | [] => exact hz
    | [i] => simpa only [pinNext,gv,readF] using mr i
    | i::j::_ =>
      simp only [pinNext,gv,readF,readS] at bad ⊢
      exact pinBin true _ _ (qr i) (qr j) (mr i) (mr j) (nr i) (nr j) hz hm bad
  · exfalso
    apply bad
    match l with
    | [] => exact Or.inr (Or.inr rfl)
    | i::_ =>
      simp only [pinNext,gv,readF,readS]
      exact pinNot m _ (qr i)
theorem pinSnoc {α} {p : α → Prop} {ws : List α} {z : α}
    (h : ∀ a ∈ ws, p a) (hz : p z) : ∀ a ∈ ws ++ [z], p a := by
  intro a ha
  rcases List.mem_append.mp ha with h1 | h2
  · exact h a h1
  · have eq : a=z := by simpa only [List.mem_singleton] using h2
    exact eq ▸ hz

theorem pinBound (m : ℕ) {T : ℕ}
    (old : ∀ (gs : List Gate) (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      (∃ i, (ex m gs w).getD i 0 = T) →
      ∃ q t, q + (gs.countP isNotOp - t) ≤ gs.length ∧ t ≤ gs.countP isNotOp ∧ SolE Z0 m T q t S)
    (normStep : ∀ (w : List ℕ), (∀ v ∈ w, v &&& m = v) → ∀ g, gv m w g &&& m = gv m w g)
    (gs : List Gate) (out : ℕ) : ∀ (w : List PinCell) (S : Set ℕ),
      (∀ a ∈ w, a.1 ∈ S) → 0 ∈ S → m ∈ S → (∀ a ∈ w, a.1 &&& m = a.1) →
      (∀ a ∈ w, pinQuiet m a) →
      (∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      ((pinTrace m gs w).getD out (0,0)).1 = T → ¬pinQuiet m ((pinTrace m gs w).getD out (0,0)) →
      ∃ q t, q + (gs.countP isNotOp - t) + 1 ≤ gs.length ∧
        t ≤ gs.countP isNotOp ∧ SolE Z0 m T q t S := by
  induction gs with
  | nil =>
    intro w S mem hz hm hn quiet legal hv bad
    exact (bad (pinAll (pinQuiet m) (Or.inr (Or.inl rfl)) w quiet out)).elim
  | cons g gs ih =>
    intro w S mem hz hm hn quiet legal hv bad
    let nw := w ++ [pinNext m w g]
    have tail := fun h hh => legal h (List.mem_cons_of_mem _ hh)
    have mv : ∀ a ∈ w.map Prod.fst, a ∈ S := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact mem x hx
    have n0 : ∀ a ∈ w.map Prod.fst, a &&& m = a := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact hn x hx
    have n1 : ∀ x ∈ nw, x.1 &&& m = x.1 := pinSnoc hn (normStep _ n0 g)
    have tr : ((pinTrace m gs nw).getD out (0,0)).1 = T := hv
    have bd : ¬pinQuiet m ((pinTrace m gs nw).getD out (0,0)) := bad
    by_cases qg : pinQuiet m (pinNext m w g)
    · have hq : ∀ x ∈ nw, pinQuiet m x := pinSnoc quiet qg
      have hstay (h : (pinNext m w g).1 ∈ S) :=
        ih nw S (pinSnoc mem h) hz hm n1 hq tail tr bd
      have hgo := ih nw (insert (pinNext m w g).1 S)
        (pinSnoc (fun a ha => Or.inr (mem a ha)) (Or.inl rfl)) (Or.inr hz) (Or.inr hm) n1 hq tail tr bd
      have rd := fun i => getD_mem mv hz i
      obtain ⟨o,l⟩ := g
      have hop := (legal ⟨o,l⟩ List.mem_cons_self).1
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
      rcases hop with rfl | rfl | rfl
      · match l with
        | [] =>
          obtain ⟨q,t,hb,ht,hs⟩ := hstay hm
          exact ⟨q,t,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,hs⟩
        | [i] =>
          obtain ⟨q,t,hb,ht,hs⟩ := hstay (rd i)
          exact ⟨q,t,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,hs⟩
        | i::j::_ =>
          obtain ⟨q,t,hb,ht,hs⟩ := hgo
          exact ⟨q+1,t,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,.bi (d:=false) (rd i) (rd j) (al0 _ _ _) hs⟩
      · match l with
        | [] =>
          obtain ⟨q,t,hb,ht,hs⟩ := hstay hz
          exact ⟨q,t,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,hs⟩
        | [i] =>
          obtain ⟨q,t,hb,ht,hs⟩ := hstay (rd i)
          exact ⟨q,t,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,hs⟩
        | i::j::_ =>
          obtain ⟨q,t,hb,ht,hs⟩ := hgo
          exact ⟨q+1,t,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,.bi (d:=true) (rd i) (rd j) (al0 _ _ _) hs⟩
      · match l with
        | [] =>
          obtain ⟨q,t,hb,ht,hs⟩ := hstay hm
          exact ⟨q,t,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,hs⟩
        | i::_ =>
          obtain ⟨q,t,hb,ht,hs⟩ := hgo
          exact ⟨q+1,t+1,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,by simp only [List.countP_cons,isNotOp,List.length_cons,Bool.false_eq_true,ite_true,ite_false]; omega,.un (rd i) hs⟩
    · obtain ⟨bin,stay⟩ := pinSkipped m w g S (legal g List.mem_cons_self).1 quiet mem hn hz hm qg
      have sn : ∀ x ∈ nw, x.1 ∈ S := pinSnoc mem stay
      have snv : ∀ a ∈ nw.map Prod.fst, a ∈ S := by
        intro a ha
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
        exact sn x hx
      have reached : (ex m gs (nw.map Prod.fst)).getD out 0 = T := by
        rw [←pinTraceFirst m gs nw]
        exact (pinRead Prod.fst _ _).trans tr
      obtain ⟨q,t,hb,ht,hs⟩ := old gs _ S snv hz hm tail ⟨out,reached⟩
      have count : (g::gs).countP isNotOp = gs.countP isNotOp := by simp [List.countP_cons,bin]
      exact ⟨q,t,by rw [count,List.length_cons]; omega,by rw [count]; exact ht,hs⟩
def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[⟨.or,[1,2]⟩,⟨.or,[3,8]⟩,⟨.or,[0,4]⟩,⟨.or,[8,10]⟩,⟨.or,[3,5]⟩,⟨.or,[0,7]⟩,⟨.or,[7,8]⟩,⟨.or,[5,7]⟩,⟨.and,[13,12]⟩,⟨.and,[6,11]⟩,⟨.and,[15,9]⟩,⟨.and,[14,4]⟩,⟨.or,[16,17]⟩,⟨.or,[20,18]⟩,⟨.or,[21,19]⟩], 22⟩

theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 8 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 15 := rfl

theorem noNotReuse {gates : List Gate} (fit : ∀ g ∈ gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (h : ∀ g ∈ gates, g.op ≠ GateOp.not) :
    ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨ops,arity⟩ := fit g hg
  refine ⟨?_,arity⟩
  rcases ops with a | b | c
  · exact Or.inl a
  · exact Or.inr b
  · exact (h g hg c).elim



def pinF (x : Fin 8 → Bool) : Bool := (x 0 && x 3) || (x 1 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 4 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7)
theorem pinF_eq : ∀ x, target x = pinF x := by decide +kernel
def pinWord (w : List ℕ) : ℕ := (w.getD 0 0 &&& w.getD 3 0) ||| (w.getD 1 0 &&& w.getD 4 0) ||| (w.getD 2 0 &&& w.getD 4 0) ||| (w.getD 0 0 &&& w.getD 5 0) ||| (w.getD 1 0 &&& w.getD 5 0) ||| (w.getD 2 0 &&& w.getD 5 0) ||| (w.getD 3 0 &&& w.getD 5 0) ||| (w.getD 0 0 &&& w.getD 6 0) ||| (w.getD 1 0 &&& w.getD 6 0) ||| (w.getD 2 0 &&& w.getD 6 0) ||| (w.getD 4 0 &&& w.getD 6 0) ||| (w.getD 1 0 &&& w.getD 7 0) ||| (w.getD 2 0 &&& w.getD 7 0) ||| (w.getD 3 0 &&& w.getD 7 0) ||| (w.getD 4 0 &&& w.getD 7 0) ||| (w.getD 5 0 &&& w.getD 7 0)
theorem pinWord_bit (k : ℕ) (w : List ℕ) :
    (pinWord w).testBit k = pinF (fun v => (w.getD v.val 0).testBit k) := by
  simp only [pinWord,pinF,Nat.testBit_or,Nat.testBit_and,Bool.or_assoc] <;> rfl

theorem pinRowList (k : ℕ) (w : List ℕ) (len : w.length=8) :
    List.ofFn (fun v : Fin 8 => (w.getD v.val 0).testBit k) = w.map (fun x => x.testBit k) := by
  apply List.ext_getElem
  · simp [len]
  · intro i h1 h2
    have hi : i<w.length := by simpa using h2
    rw [List.getElem_ofFn,List.getElem_map,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    rfl

theorem pinComputed (m : ℕ) (gs : List Gate) (out : ℕ) (w : List ℕ) (len : w.length=8)
    (norm : ∀ a ∈ w, a &&& m = a) (legal : PEqualNP.MetaComplexity.FanInTwo ⟨gs,out⟩)
    (correct : ∀ x : Fin 8 → Bool, (Circuit.mk gs out).eval (List.ofFn x) = target x) :
    (ex m gs w).getD out 0 = pinWord w &&& m := by
  have sub := getD_mem (S:={x | x &&& m=x}) (ex_sub m (gs:=gs) norm) (by simp) out
  apply Nat.eq_of_testBit_eq
  intro k
  have e := congrArg (fun x : ℕ => x.testBit k) sub
  simp only [Nat.testBit_and] at e
  rw [←e,Nat.testBit_and]
  cases hk : m.testBit k with
  | false => simp
  | true =>
    simp only [Bool.and_true]
    rw [←getD_map,ex_bit m hk gs w legal,←pinRowList k w len]
    have h := (correct (fun v => (w.getD v.val 0).testBit k)).trans (pinF_eq _)
    change (gs.foldl (fun u g => u ++ [g.op.eval (g.inputs.map fun i => u.getD i false)])
      (List.ofFn (fun v : Fin 8 => (w.getD v.val 0).testBit k))).getD out false = _ at h
    exact h.trans (pinWord_bit k w).symm

def pinRaw := rawP.map (· &&& mz 0)
def pinInit : List PinCell := [(pinRaw.getD 1 0,0),(pinRaw.getD 0 0,0),(pinRaw.getD 7 0,2),(pinRaw.getD 3 0,0),(pinRaw.getD 2 0,3),(pinRaw.getD 5 0,0),(pinRaw.getD 4 0,0),(pinRaw.getD 6 0,0)]
theorem pinPhysical (gs : List Gate) (out : ℕ) (legal : PEqualNP.MetaComplexity.FanInTwo ⟨gs,out⟩)
    (correct : ∀ x : Fin 8 → Bool, (Circuit.mk gs out).eval (List.ofFn x) = target x) :
    ∃ q t, q + (gs.countP isNotOp-t)+1 ≤ gs.length ∧ t≤gs.countP isNotOp ∧
      SolE Z0 (mz 0) (tz 0) q t (C (mz 0) (WZ [] 0)) := by
  let m := mz 0
  let S := C m (WZ [] 0)
  have hz : 0 ∈ S := Or.inr (Set.mem_insert _ _)
  have hm : m ∈ S := Or.inr (Set.mem_insert_of_mem _ rfl)
  have initMem : ∀ x∈pinRaw, x∈S := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact Or.inl ⟨v,by simp [rawL,hv],rfl⟩
  have mem : ∀ a ∈ pinInit, a.1∈S := by
    intro a ha
    simp only [pinInit,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact getD_mem (S:=S) (w:=pinRaw) initMem hz 1
    · exact getD_mem (S:=S) (w:=pinRaw) initMem hz 0
    · exact getD_mem (S:=S) (w:=pinRaw) initMem hz 7
    · exact getD_mem (S:=S) (w:=pinRaw) initMem hz 3
    · exact getD_mem (S:=S) (w:=pinRaw) initMem hz 2
    · exact getD_mem (S:=S) (w:=pinRaw) initMem hz 5
    · exact getD_mem (S:=S) (w:=pinRaw) initMem hz 4
    · exact getD_mem (S:=S) (w:=pinRaw) initMem hz 6
  have norm : ∀ a ∈ pinInit, a.1 &&& m=a.1 := by
    have ok : pinInit.all (fun a => (a.1 &&& m)==a.1)=true := by decide +kernel
    exact fun a ha => beq_iff_eq.mp (List.all_eq_true.mp ok a ha)
  have quiet : ∀ a ∈ pinInit, pinQuiet m a := by
    have ok : pinInit.all (fun a => (a.2.testBit 0 == a.2.testBit 1) || (a.1 == 0) || (a.1 == m)) = true := by decide +kernel
    intro a ha
    have qa := List.all_eq_true.mp ok a ha
    simp only [Bool.or_eq_true,beq_iff_eq] at qa
    unfold pinQuiet
    tauto
  have wn : ∀ a ∈ pinInit.map Prod.fst, a &&& m=a := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact norm v hv
  have tn : ∀ a ∈ pinInit.map Prod.snd, a &&& 3=a := by
    have ok : (pinInit.map Prod.snd).all (fun a => (a &&& 3)==a) = true := by decide +kernel
    exact fun a ha => beq_iff_eq.mp (List.all_eq_true.mp ok a ha)
  have out1 : ((pinTrace m gs pinInit).getD out (0,0)).1 = tz 0 := by
    rw [←pinRead Prod.fst,pinTraceFirst,pinComputed m gs out _ (by decide) wn legal correct]
    decide +kernel
  have out2 : ((pinTrace m gs pinInit).getD out (0,0)).2 = 2 := by
    rw [←pinRead Prod.snd,pinTraceSecond,pinComputed 3 gs out _ (by decide) tn legal correct]
    decide +kernel
  apply pinBound m (fun gs w S h h0 hm hg ht => ex_solE m gs w S h h0 hm hg ht)
    (fun _ hw g => gv_sub m hw g) gs out pinInit S mem hz hm norm quiet legal out1
  unfold pinQuiet
  rw [out2,out1]
  decide +kernel
lemma countP_not_le_one (gs : List Gate)
    (huniq : ∀ i j : Fin gs.length, (gs.get i).op = GateOp.not → (gs.get j).op = GateOp.not → i = j) :
    gs.countP isNotOp ≤ 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.countP_cons]
    by_cases hgn : g.op = GateOp.not
    · have hrest : gs.countP isNotOp = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        obtain ⟨idx, rfl⟩ := List.mem_iff_get.1 hx
        intro hxn
        have heq := huniq ⟨0, by simp⟩ ⟨idx.val + 1, by simp [idx.isLt]⟩ hgn ((isNotOp_eq_true _).1 hxn)
        simp at heq
      simp [(isNotOp_eq_true g).2 hgn, hrest]
    · have hle := ih (fun i j hi hj => by
        have heq := huniq ⟨i.val + 1, by simp [i.isLt]⟩ ⟨j.val + 1, by simp [j.isLt]⟩ hi hj
        exact Fin.ext (by simpa using congrArg Fin.val heq))
      have hgnf : isNotOp g = false := Bool.eq_false_iff.2 fun h => hgn ((isNotOp_eq_true g).1 h)
      simp [hgnf, hle]
lemma countP_not_pos (gs : List Gate) (hnot : ∃ g ∈ gs, g.op = GateOp.not) :
    1 ≤ gs.countP isNotOp := by
  obtain ⟨g, hg, hgn⟩ := hnot
  have hpos : 0 < gs.countP isNotOp :=
    List.countP_pos_iff.2 ⟨g, hg, (isNotOp_eq_true g).2 hgn⟩
  omega

end PEqualNP.Outside.L_meta_121814

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_121814 in
theorem PEqualNP.Outside.L_meta_121814 (iroot : Imp [] 0 13) (iroot1 : ImpOne [] 14) : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gs out fit uniq correct
  by_cases big : 15 ≤ gs.length
  · exact ⟨smallCircuit.gates,smallCircuit.output,witnessMonotone,witnessSize.symm ▸ big,witnessCorrect⟩
  by_cases mon : ∀ a ∈ gs, a.op ≠ GateOp.not
  · exact ⟨gs,out,noNotReuse fit mon,Nat.le_refl _,correct⟩
  push Not at mon
  have hcnt : gs.countP isNotOp=1 := Nat.le_antisymm (countP_not_le_one gs uniq) (countP_not_pos gs mon)
  have legal : PEqualNP.MetaComplexity.FanInTwo (Circuit.mk gs out) := by
    intro a ha
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using fit a ha
  obtain ⟨q,t,hb,ht,hs⟩ := pinPhysical gs out legal correct
  rw [hcnt] at hb ht
  have tz : t=0 ∨ t=1 := by omega
  rcases tz with rfl | rfl
  · exact (iroot q (by omega) hs.toSol).elim
  · exact (iroot1 q (by omega) hs).elim
