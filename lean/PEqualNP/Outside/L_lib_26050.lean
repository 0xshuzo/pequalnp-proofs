import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26050_aux

open Classical

def Cls : List (List ℕ) := [[1, 3, 4], [6, 8, 10], [13, 14, 8], [13, 16, 19], [13, 21, 23], [16, 5, 24], [27, 11, 15], [4, 16, 7], [29, 18, 1], [24, 30, 22], [25, 15, 3], [31, 22, 24], [19, 15, 17], [8, 12, 5], [27, 9, 32], [1, 21, 28], [32, 11, 26], [20, 15, 13]]

def cmOf (cl : List ℕ) : ℕ × ℕ :=
  (cl.foldr (fun l acc => 2 ^ (l / 2) ||| acc) 0,
   cl.foldr (fun l acc => (if l % 2 == 1 then 2 ^ (l / 2) else 0) ||| acc) 0)

def CM : List (ℕ × ℕ) := [(7, 3), (56, 0), (208, 64), (832, 576), (3136, 3136), (4356, 4), (8352, 8352), (268, 8), (16897, 16385), (38912, 0), (4226, 4226), (38912, 32768), (896, 896), (84, 4), (73744, 8208), (17409, 1025), (73760, 32), (1216, 192)]

def clOk (F W : ℕ) (ms : ℕ × ℕ) : Bool :=
  !(F &&& ms.1 == ms.1) || (((W ^^^ ms.2) &&& ms.1 != 0) && ((W ^^^ ms.2) &&& ms.1 != ms.1))

def noMonoB (F W : ℕ) : Bool := CM.all fun ms => clOk F W ms

def wf (F W : ℕ) : Bool := decide (F < 131072) && (W &&& F == W)

def inl2 (F W : ℕ) : Bool := wf F W && noMonoB F W

def inl3 (F W : ℕ) : Bool :=
  inl2 F W && (List.range 17).all fun v =>
    F.testBit v || inl2 (F ||| 2 ^ v) W || inl2 (F ||| 2 ^ v) (W ||| 2 ^ v)

abbrev E := ℕ

def eF (e : E) : ℕ := e % 131072
def eW (e : E) : ℕ := e / 131072 % 131072
def eK (e : E) : ℕ := e / 17179869184 % 64
def eR (e : E) : ℕ := e / 1099511627776

def recAny (p : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, R => p (R % 32) (R / 32 % 8192) (R / 262144 % 8192) || recAny p f (R / 2147483648)

theorem recAny_sound {p : ℕ → ℕ → ℕ → Bool} : ∀ {f R : ℕ}, recAny p f R = true →
    ∃ a b c, p a b c = true
  | 0, _, h => by simp [recAny] at h
  | f + 1, R, h => by
    simp only [recAny, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨_, _, _, h⟩
    · exact recAny_sound h

inductive BT
  | nil
  | node (l : BT) (e : E) (r : BT)

def BT.look : BT → ℕ → Option E
  | .nil, _ => none
  | .node l e r, n => if n = 0 then some e else if n % 2 = 1 then l.look (n / 2) else r.look (n / 2 - 1)

def BT.all (p : E → Bool) : BT → Bool
  | .nil => true
  | .node l e r => p e && l.all p && r.all p

theorem BT.all_node (p : E → Bool) (l r : BT) (e : E) : (BT.node l e r).all p = (p e && l.all p && r.all p) := rfl

theorem BT.look_all {p : E → Bool} : ∀ {t : BT} {n : ℕ} {e : E}, t.look n = some e → t.all p = true →
    p e = true
  | .nil, _, _, h, _ => by simp [BT.look] at h
  | .node l e' r, n, e, h, ha => by
    simp only [BT.all, Bool.and_eq_true] at ha
    simp only [BT.look] at h
    split_ifs at h with h0 h1
    · cases h; exact ha.1.1
    · exact BT.look_all h ha.1.2
    · exact BT.look_all h ha.2

def flipv (e : E) (φ : Bool) : ℕ := if φ then eW e ^^^ eF e else eW e

def kP (t : BT) (p : ℕ) : ℕ :=
  if p = 0 then 1 else if p = 1 then 2 else if p = 2 then 3 else
    match t.look ((p - 3) / 2) with
    | some e => eK e
    | none => 0

def ext (G X F W : ℕ) : Bool := (G &&& F == G) && ((X ^^^ W) &&& G == 0)

def subOk (t : BT) (p G X : ℕ) : Bool :=
  if p = 0 then true else if p = 1 then inl2 G X else if p = 2 then inl3 G X else
    match t.look ((p - 3) / 2) with
    | some e => ext G X (eF e) (flipv e ((p - 3) % 2 == 1))
    | none => false

def tog (p : ℕ) : ℕ := if p < 3 then p else 3 + ((p - 3) ^^^ 1)

def entChk (t : BT) (e : E) (φ : Bool) : Bool :=
  decide (eK e ≤ 1) || (wf (eF e) (flipv e φ) && noMonoB (eF e) (flipv e φ) &&
    (List.range 17).all fun v => (eF e).testBit v || recAny (fun v' q0 q1 =>
      v' == v &&
        (let c0 := if φ then tog q1 else q0
         let c1 := if φ then tog q0 else q1
         decide (eK e ≤ kP t c0 + kP t c1) && subOk t c0 (eF e ||| 2 ^ v) (flipv e φ) &&
           subOk t c1 (eF e ||| 2 ^ v) (flipv e φ ||| 2 ^ v))) 17 (eR e))

def certOk (t : BT) : Bool := t.all fun e => entChk t e false && entChk t e true

def consFV (F W : ℕ) (A : ℕ → Bool) : Prop := ∀ v, F.testBit v = true → A v = W.testBit v

def Good (t : BT) (F W k : ℕ) : Prop :=
  k ≤ 1 ∨ (k ≤ 2 ∧ inl2 F W = true) ∨ (k ≤ 3 ∧ inl3 F W = true) ∨
    ∃ n e φ, t.look n = some e ∧ F = eF e ∧ W = flipv e φ ∧ k ≤ eK e

def Sub (t : BT) (G X k : ℕ) : Prop := ∃ F W, Good t F W k ∧ ext G X F W = true

theorem ext_sound {G X F W : ℕ} (h : ext G X F W = true) (A : ℕ → Bool) (hA : consFV F W A) :
    consFV G X A := by
  simp only [ext, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  intro v hv
  have e1 := congrArg (fun x => x.testBit v) h1
  have e2 := congrArg (fun x => x.testBit v) h2
  simp only [Nat.testBit_and, Nat.testBit_xor, hv, Nat.zero_testBit, Bool.true_and,
    Bool.and_true] at e1 e2
  rw [hA v e1]
  revert e2; cases X.testBit v <;> cases W.testBit v <;> simp

theorem ext_self (G X : ℕ) : ext G X G X = true := by
  simp [ext]

theorem subOk_sound {t : BT} {p G X : ℕ} (h : subOk t p G X = true) : Sub t G X (kP t p) := by
  unfold subOk at h
  unfold kP
  split_ifs at h ⊢ with h0 h1 h2
  · exact ⟨G, X, Or.inl le_rfl, ext_self G X⟩
  · exact ⟨G, X, Or.inr (Or.inl ⟨le_rfl, h⟩), ext_self G X⟩
  · exact ⟨G, X, Or.inr (Or.inr (Or.inl ⟨le_rfl, h⟩)), ext_self G X⟩
  · split at h
    · rename_i e he
      exact ⟨eF e, flipv e ((p - 3) % 2 == 1),
        Or.inr (Or.inr (Or.inr ⟨_, e, _, he, rfl, rfl, le_rfl⟩)), h⟩
    · exact absurd h (by simp)

theorem good_clo {t : BT} (hC : certOk t = true) {F W k : ℕ} (hG : Good t F W k) :
    k ≤ 1 ∨ (wf F W = true ∧ noMonoB F W = true ∧ ∀ v, v < 17 → F.testBit v = false →
      ∃ k0 k1, k ≤ k0 + k1 ∧ Sub t (F ||| 2 ^ v) W k0 ∧ Sub t (F ||| 2 ^ v) (W ||| 2 ^ v) k1) := by
  rcases hG with hk | ⟨hk, h2⟩ | ⟨hk, h3⟩ | ⟨n, e, φ, hl, rfl, rfl, hk⟩
  · exact Or.inl hk
  · by_cases hk1 : k ≤ 1
    · exact Or.inl hk1
    simp only [inl2, Bool.and_eq_true] at h2
    refine Or.inr ⟨h2.1, h2.2, fun v _ _ => ⟨1, 1, by omega, ⟨_, _, Or.inl le_rfl, ext_self _ _⟩,
      ⟨_, _, Or.inl le_rfl, ext_self _ _⟩⟩⟩
  · by_cases hk1 : k ≤ 1
    · exact Or.inl hk1
    simp only [inl3, inl2, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true] at h3
    obtain ⟨⟨hw, hn⟩, hall⟩ := h3
    refine Or.inr ⟨hw, hn, fun v hv hf => ?_⟩
    rcases hall v hv with (h | h) | h
    · rw [hf] at h; exact absurd h (by simp)
    · exact ⟨2, 1, by omega,
        ⟨_, _, Or.inr (Or.inl ⟨le_rfl, by simpa [inl2] using h⟩), ext_self _ _⟩,
        ⟨_, _, Or.inl le_rfl, ext_self _ _⟩⟩
    · exact ⟨1, 2, by omega, ⟨_, _, Or.inl le_rfl, ext_self _ _⟩,
        ⟨_, _, Or.inr (Or.inl ⟨le_rfl, by simpa [inl2] using h⟩), ext_self _ _⟩⟩
  · have hc := BT.look_all hl hC
    simp only [Bool.and_eq_true] at hc
    have hc' : entChk t e φ = true := by cases φ <;> simp [hc.1, hc.2]
    by_cases hk1 : eK e ≤ 1
    · exact Or.inl (hk.trans hk1)
    simp only [entChk, hk1, decide_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
      List.mem_range, Bool.or_eq_true] at hc'
    obtain ⟨⟨hw, hn⟩, hall⟩ := hc'
    refine Or.inr ⟨hw, hn, fun v hv hf => ?_⟩
    rcases hall v hv with h | h
    · rw [hf] at h; exact absurd h (by simp)
    · obtain ⟨v', q0, q1, h⟩ := recAny_sound h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨-, ⟨hks, h0⟩, h1⟩ := h
      exact ⟨_, _, hk.trans hks, subOk_sound h0, subOk_sound h1⟩

theorem bridge (u0 u1 u2 : ℕ) (s0 s1 s2 : Bool) (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h12 : u1 ≠ u2)
    (F W : ℕ) (b : Bool)
    (h : clOk F W (2 ^ u0 ||| (2 ^ u1 ||| (2 ^ u2 ||| 0)),
      (if s0 then 2 ^ u0 else 0) ||| ((if s1 then 2 ^ u1 else 0) ||| ((if s2 then 2 ^ u2 else 0) ||| 0))) = true) :
    (!F.testBit u0 || ((W.testBit u0 != s0) != b)) = true ∨
    (!F.testBit u1 || ((W.testBit u1 != s1) != b)) = true ∨
    (!F.testBit u2 || ((W.testBit u2 != s2) != b)) = true := by
  by_contra hne
  simp only [not_or, Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hne
  obtain ⟨⟨f0, w0⟩, ⟨f1, w1⟩, ⟨f2, w2⟩⟩ := hne
  set m := 2 ^ u0 ||| (2 ^ u1 ||| (2 ^ u2 ||| 0))
  set s := (if s0 then 2 ^ u0 else 0) ||| ((if s1 then 2 ^ u1 else 0) ||| ((if s2 then 2 ^ u2 else 0) ||| 0))
  have hmt : ∀ j, m.testBit j = (decide (u0 = j) || decide (u1 = j) || decide (u2 = j)) := by
    intro j; simp [m, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_assoc]
  have hst : ∀ j, s.testBit j = ((s0 && decide (u0 = j)) || (s1 && decide (u1 = j)) ||
      (s2 && decide (u2 = j))) := by
    intro j; simp only [s, Nat.testBit_or, Nat.zero_testBit, Bool.or_false]
    cases s0 <;> cases s1 <;> cases s2 <;> simp [Nat.testBit_two_pow, Bool.or_assoc]
  have hF : F &&& m = m := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, hmt]
    by_cases a0 : u0 = j
    · subst a0; simp [f0]
    by_cases a1 : u1 = j
    · subst a1; simp [f1]
    by_cases a2 : u2 = j
    · subst a2; simp [f2]
    simp [a0, a1, a2]
  have v0 : W.testBit u0 = (s0 != b) := by
    revert w0; cases W.testBit u0 <;> cases s0 <;> cases b <;> simp
  have v1 : W.testBit u1 = (s1 != b) := by
    revert w1; cases W.testBit u1 <;> cases s1 <;> cases b <;> simp
  have v2 : W.testBit u2 = (s2 != b) := by
    revert w2; cases W.testBit u2 <;> cases s2 <;> cases b <;> simp
  have hX : (W ^^^ s) &&& m = if b then m else 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    have hb : (if b then m else 0).testBit j = (b && m.testBit j) := by cases b <;> simp
    rw [hb, Nat.testBit_and, Nat.testBit_xor, hmt, hst]
    by_cases a0 : u0 = j
    · subst a0; rw [v0]; cases b <;> cases s0 <;> simp [h01, h02, h01.symm, h02.symm]
    by_cases a1 : u1 = j
    · subst a1; rw [v1]; cases b <;> cases s1 <;> simp [a0, h12, h12.symm, Ne.symm a0]
    by_cases a2 : u2 = j
    · subst a2; rw [v2]; cases b <;> cases s2 <;> simp [a0, a1, Ne.symm a0, Ne.symm a1]
    simp [a0, a1, a2]
  simp only [clOk, hF, hX, beq_self_eq_true, Bool.not_true, Bool.false_or] at h
  cases b <;> simp at h

theorem CM_eq : CM = Cls.map cmOf := by decide

theorem cls_shape : ∀ c, c < 18 → ∃ l0 l1 l2, Cls.getD c [] = [l0, l1, l2] ∧
    l0 / 2 ≠ l1 / 2 ∧ l0 / 2 ≠ l2 / 2 ∧ l1 / 2 ≠ l2 / 2 ∧ l0 / 2 < 17 ∧ l1 / 2 < 17 ∧ l2 / 2 < 17 := by
  intro c hc
  interval_cases c <;> exact ⟨_, _, _, rfl, by decide⟩

theorem noMono_lit {F W : ℕ} (h : noMonoB F W = true) (c : ℕ) (hc : c < 18) (b : Bool) :
    ∃ p, p < (Cls.getD c []).length ∧ (Cls.getD c []).getD p 0 / 2 < 17 ∧
      (!F.testBit ((Cls.getD c []).getD p 0 / 2) ||
        ((W.testBit ((Cls.getD c []).getD p 0 / 2) != ((Cls.getD c []).getD p 0 % 2 == 1)) != b))
        = true := by
  obtain ⟨l0, l1, l2, hcl, d01, d02, d12, b0, b1, b2⟩ := cls_shape c hc
  have hmem : Cls.getD c [] ∈ Cls := by
    rw [List.getD_eq_getElem _ _ (by simp [Cls]; omega)]; exact List.getElem_mem _
  simp only [noMonoB, CM_eq, List.all_map, List.all_eq_true, Function.comp] at h
  have h' := h _ hmem
  rw [hcl] at h' ⊢
  simp only [cmOf, List.foldr] at h'
  rcases bridge _ _ _ (l0 % 2 == 1) (l1 % 2 == 1) (l2 % 2 == 1) d01 d02 d12 F W b
    (by convert h' using 3) with h | h | h
  · exact ⟨0, by simp, b0, h⟩
  · exact ⟨1, by simp, b1, h⟩
  · exact ⟨2, by simp, b2, h⟩

section Tree
variable (T : List (List ℕ))

def nd (i : ℕ) : List ℕ := T.getD i []

def Ch (p j : ℕ) : Prop :=
  p < T.length ∧ (nd T p).length = 3 ∧ (j = (nd T p).getD 1 0 ∨ j = (nd T p).getD 2 0)

noncomputable def Lv (i : ℕ) : Finset ℕ :=
  (Finset.range T.length).filter (fun j => (nd T j).length = 2 ∧ Relation.ReflTransGen (Ch T) i j)

variable {T}

structure Tr : Prop where
  pos : 0 < T.length
  shape : ∀ i : ℕ, i < T.length → ((nd T i).length = 2 ∨ ((nd T i).length = 3 ∧
      i < (nd T i).getD 1 0 ∧ (nd T i).getD 1 0 < (nd T i).getD 2 0 ∧ (nd T i).getD 2 0 < T.length))
  dis : ∀ i j : ℕ, i < j → j < T.length → (nd T i).length = 3 → (nd T j).length = 3 →
      ((nd T i).getD 1 0 ≠ (nd T j).getD 1 0 ∧ (nd T i).getD 1 0 ≠ (nd T j).getD 2 0 ∧
        (nd T i).getD 2 0 ≠ (nd T j).getD 1 0 ∧ (nd T i).getD 2 0 ≠ (nd T j).getD 2 0)

theorem Ch.lt (hT : Tr (T := T)) {p j : ℕ} (h : Ch T p j) : p < j := by
  obtain ⟨hp, h3, hj⟩ := h
  rcases hT.shape p hp with h2 | ⟨_, a, b, _⟩
  · omega
  · omega

theorem desc_le (hT : Tr (T := T)) {x j : ℕ} (h : Relation.ReflTransGen (Ch T) x j) : x ≤ j := by
  induction h with
  | refl => exact le_rfl
  | tail _ hc ih => exact ih.trans (Ch.lt hT hc).le

theorem Ch.uniq (hT : Tr (T := T)) {p q j : ℕ} (hp : Ch T p j) (hq : Ch T q j) : p = q := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hT.dis p q h hq.1 hp.2.1 hq.2.1
    rcases hp.2.2 with a | a <;> rcases hq.2.2 with b | b <;> omega
  · have := hT.dis q p h hp.1 hq.2.1 hp.2.1
    rcases hp.2.2 with a | a <;> rcases hq.2.2 with b | b <;> omega

theorem desc_comparable (hT : Tr (T := T)) {x y j : ℕ} (hx : Relation.ReflTransGen (Ch T) x j)
    (hy : Relation.ReflTransGen (Ch T) y j) :
    Relation.ReflTransGen (Ch T) x y ∨ Relation.ReflTransGen (Ch T) y x := by
  induction hx with
  | refl => exact Or.inr hy
  | @tail q j hxq hqj ih =>
    rcases Relation.ReflTransGen.cases_tail hy with h | ⟨q', hyq', hq'j⟩
    · subst h; exact Or.inl (hxq.tail hqj)
    · have := Ch.uniq hT hq'j hqj
      subst this
      exact ih hyq'

theorem Lv_sub (i : ℕ) : Lv T i ⊆ (Finset.range T.length).filter (fun j => (nd T j).length = 2) := by
  intro j hj
  simp only [Lv, Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.1⟩

theorem Lv_split (hT : Tr (T := T)) {p : ℕ} (hp : p < T.length) (h3 : (nd T p).length = 3) :
    (Lv T p).card = (Lv T ((nd T p).getD 1 0)).card + (Lv T ((nd T p).getD 2 0)).card := by
  have hs := hT.shape p hp
  have hl : p < (nd T p).getD 1 0 ∧ (nd T p).getD 1 0 < (nd T p).getD 2 0 ∧
      (nd T p).getD 2 0 < T.length := by
    rcases hs with h | ⟨_, h⟩
    · omega
    · exact h
  set l := (nd T p).getD 1 0
  set r := (nd T p).getD 2 0
  have chl : Ch T p l := ⟨hp, h3, Or.inl rfl⟩
  have chr : Ch T p r := ⟨hp, h3, Or.inr rfl⟩
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Lv, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hj, h2, hd⟩
      rcases Relation.ReflTransGen.cases_head hd with h | ⟨m, hpm, hmj⟩
      · subst h; omega
      · rcases hpm.2.2 with h | h
        · subst h; exact Or.inl ⟨hj, h2, hmj⟩
        · subst h; exact Or.inr ⟨hj, h2, hmj⟩
    · rintro (⟨hj, h2, hd⟩ | ⟨hj, h2, hd⟩)
      · exact ⟨hj, h2, Relation.ReflTransGen.head chl hd⟩
      · exact ⟨hj, h2, Relation.ReflTransGen.head chr hd⟩
  · rw [Finset.disjoint_left]
    intro j hjl hjr
    simp only [Lv, Finset.mem_filter] at hjl hjr
    rcases desc_comparable hT hjl.2.2 hjr.2.2 with h | h
    · rcases Relation.ReflTransGen.cases_tail h with h | ⟨q, hlq, hqr⟩
      · omega
      · have := Ch.uniq hT hqr chr
        subst this
        have := desc_le hT hlq
        omega
    · have := desc_le hT h
      omega

theorem Lv_pos (hT : Tr (T := T)) : ∀ i, i < T.length → 1 ≤ (Lv T i).card := by
  intro i
  induction' h : T.length - i using Nat.strong_induction_on with m ih generalizing i
  intro hi
  rcases hT.shape i hi with h2 | ⟨h3, hl⟩
  · apply Finset.card_pos.mpr
    exact ⟨i, by simp [Lv, hi, h2, Relation.ReflTransGen.refl]⟩
  · rw [Lv_split hT hi h3]
    have := ih (T.length - (nd T i).getD 1 0) (by omega) _ rfl (by omega)
    omega

end Tree

section Main
variable {T : List (List ℕ)}

def nxt (T : List (List ℕ)) (A : ℕ → Bool) (i : ℕ) : ℕ :=
  if A ((nd T i).getD 0 0) then (nd T i).getD 2 0 else (nd T i).getD 1 0

def Reach (T : List (List ℕ)) (A : ℕ → Bool) (i : ℕ) : Prop :=
  ∀ R : ℕ → Prop, R 0 → (∀ j : ℕ, R j → (nd T j).length = 3 → R (nxt T A j)) → R i

def consR (H : ℕ → Option Bool) (A : ℕ → Bool) : Prop := ∀ v b, H v = some b → A v = b

def Finds (T : List (List ℕ)) : Prop :=
  ∀ (A : ℕ → Bool) (i : ℕ), i < T.length → (nd T i).length = 2 → Reach T A i →
    ((nd T i).getD 0 0 < Cls.length ∧
     ∀ p : ℕ, p < (Cls.getD ((nd T i).getD 0 0) []).length →
       (A ((Cls.getD ((nd T i).getD 0 0) []).getD p 0 / 2) !=
          ((Cls.getD ((nd T i).getD 0 0) []).getD p 0 % 2 == 1)) = ((nd T i).getD 1 0 == 1))

theorem reach_next {A : ℕ → Bool} {i : ℕ} (h : Reach T A i) (h3 : (nd T i).length = 3) :
    Reach T A (nxt T A i) := fun R h0 hs => hs i (h R h0 hs) h3

theorem main (t : BT) (hC : certOk t = true) (hT : Tr (T := T)) (hF : Finds T) :
    ∀ i, i < T.length → ∀ F W k, Good t F W k → ∀ H : ℕ → Option Bool, (∀ v, v < 17 → H v = none) →
      (∀ A, consFV F W A → consR H A → Reach T A i) → k ≤ (Lv T i).card := by
  intro i
  induction' hm : T.length - i using Nat.strong_induction_on with m ih generalizing i
  intro hi F W k hG H hH hR
  rcases good_clo hC hG with hk | ⟨hw, hnm, hsplit⟩
  · exact hk.trans (Lv_pos hT i hi)
  simp only [wf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  obtain ⟨hfix, hval⟩ := hw
  rcases hT.shape i hi with h2 | ⟨h3, hl, hlr, hr⟩
  ·
    exfalso
    let mk : ℕ → Bool → ℕ → Bool := fun u w x =>
      if F.testBit x then W.testBit x else if x = u then w else (H x).getD false
    have mkE : ∀ u w, consFV F W (mk u w) := by
      intro u w x hx; simp [mk, hx]
    have mkR : ∀ u w, u < 17 → consR H (mk u w) := by
      intro u w hu x b hx
      have hx17 : 17 ≤ x := by
        by_contra hlt; rw [hH x (by omega)] at hx; cases hx
      have hf : F.testBit x = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hfix (by calc (131072:ℕ) = 2^17 := by norm_num
          _ ≤ 2^x := Nat.pow_le_pow_right (by norm_num) hx17))
      simp [mk, hf, hx, show x ≠ u by omega]
    have hreach : ∀ u w, u < 17 → Reach T (mk u w) i := fun u w hu => hR _ (mkE u w) (mkR u w hu)
    obtain ⟨hc, -⟩ := hF (mk 0 false) i hi h2 (hreach 0 false (by norm_num))
    have hc18 : (nd T i).getD 0 0 < 18 := hc
    obtain ⟨p, hp, hu, hlit⟩ := noMono_lit hnm _ hc18 ((nd T i).getD 1 0 == 1)
    set l := (Cls.getD ((nd T i).getD 0 0) []).getD p 0
    set b := ((nd T i).getD 1 0 == 1)
    have key : (mk (l / 2) (!b != (l % 2 == 1)) (l / 2) != (l % 2 == 1)) = b :=
      (hF (mk (l / 2) (!b != (l % 2 == 1))) i hi h2 (hreach _ _ hu)).2 p hp
    have hmk : mk (l / 2) (!b != (l % 2 == 1)) (l / 2) =
        if F.testBit (l / 2) then W.testBit (l / 2) else (!b != (l % 2 == 1)) := by
      simp only [mk]; split_ifs <;> simp_all
    rw [hmk] at key
    clear_value l b
    revert key hlit
    generalize F.testBit (l / 2) = x1
    generalize W.testBit (l / 2) = x2
    generalize (l % 2 == 1) = x3
    cases x1 <;> cases x2 <;> cases x3 <;> cases b <;> simp
  ·
    rw [Lv_split hT hi h3]
    set v := (nd T i).getD 0 0 with hv
    set lc := (nd T i).getD 1 0
    set rc := (nd T i).getD 2 0
    have step : ∀ A, consFV F W A → consR H A → Reach T A (if A v then rc else lc) :=
      fun A hA hHA => reach_next (hR A hA hHA) h3
    have ihl := fun F W k hG H hH hR => ih (T.length - lc) (by omega) lc rfl (by omega) F W k hG H hH hR
    have ihr := fun F W k hG H hH hR => ih (T.length - rc) (by omega) rc rfl (by omega) F W k hG H hH hR
    by_cases hv17 : v < 17
    · by_cases hfv : F.testBit v = true
      · cases hb : W.testBit v
        · have := ihl F W k hG H hH (fun A hA hHA => by
            have := step A hA hHA; rwa [hA v hfv, hb] at this)
          omega
        · have := ihr F W k hG H hH (fun A hA hHA => by
            have := step A hA hHA; rwa [hA v hfv, hb] at this)
          omega
      · simp only [Bool.not_eq_true] at hfv
        obtain ⟨k0, k1, hks, ⟨F0, W0, hG0, he0⟩, ⟨F1, W1, hG1, he1⟩⟩ := hsplit v hv17 hfv
        have hWv : W.testBit v = false := by
          have := congrArg (fun x => x.testBit v) hval
          simp only [Nat.testBit_and, hfv, Bool.and_false] at this
          exact this.symm
        have k0l := ihl F0 W0 k0 hG0 H hH (fun A hA hHA => by
          have hs := ext_sound he0 A hA
          have hAe : consFV F W A := fun x hx => by
            rw [hs x (by simp [hx])]
          have hAv : A v = false := by rw [hs v (by simp [Nat.testBit_two_pow])]; exact hWv
          have := step A hAe hHA; rwa [hAv] at this)
        have k1r := ihr F1 W1 k1 hG1 H hH (fun A hA hHA => by
          have hs := ext_sound he1 A hA
          have hAe : consFV F W A := fun x hx => by
            have hxv : x ≠ v := by rintro rfl; rw [hfv] at hx; cases hx
            rw [hs x (by simp [hx])]; simp [Nat.testBit_two_pow, Ne.symm hxv]
          have hAv : A v = true := by rw [hs v (by simp [Nat.testBit_two_pow])]; simp [Nat.testBit_two_pow]
          have := step A hAe hHA; rwa [hAv] at this)
        omega
    · cases hHv : H v with
      | none =>
        have := ihl F W k hG (Function.update H v (some false))
          (fun x hx => by rw [Function.update_of_ne (by omega)]; exact hH x hx)
          (fun A hA hHA => by
            have hAv : A v = false := hHA v false (by simp)
            have hHA' : consR H A := by
              intro x b hx
              by_cases hxv : x = v
              · subst hxv; rw [hHv] at hx; cases hx
              · exact hHA x b (by rw [Function.update_of_ne hxv]; exact hx)
            have := step A hA hHA'; rwa [hAv] at this)
        have := Lv_pos hT rc (by omega)
        omega
      | some b =>
        cases b
        · have := ihl F W k hG H hH (fun A hA hHA => by
            have := step A hA hHA; rwa [hHA v false hHv] at this)
          omega
        · have := ihr F W k hG H hH (fun A hA hHA => by
            have := step A hA hHA; rwa [hHA v true hHv] at this)
          omega

theorem final (t : BT) (hC : certOk t = true) (h0 : Good t 0 0 52) (T : List (List ℕ))
    (hT : Tr (T := T)) (hF : Finds T) :
    52 ≤ ((Finset.range T.length).filter (fun i => (T.getD i []).length = 2)).card := by
  refine le_trans (main t hC hT hF 0 hT.pos 0 0 52 h0 (fun _ => none) (fun _ _ => rfl) ?_)
    (Finset.card_le_card (Lv_sub 0))
  intro A _ _ R h0 _; exact h0

end Main

set_option maxRecDepth 100000 in
noncomputable def cN0000 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x1000a0002001100080001125463fef9 .nil)
  0x200030004000380080001100899ef7d (.node .nil
  0x4dfd7000975e80005ffc60025d78bc8a0000dd3400201e1461bef0 .nil))
  0x4e8563a0c002b0003a05449d000240044f70b9fc00201c4041e1fc (.node (.node .nil
  0xd6c86af2c21185c002483b280a0005f22400291e38a8500023e98898aba90c87137a02e006124f8 .nil)
  0x13800400060004002b00000094001000a4002001400080003104001a0f7 (.node .nil
  0x8004e000790d400200120002bb11000800401a1465bafa .nil)))
  0x800a0ac7000380020026ab14000b00100054001001180020022ab0c000314062c9397 (.node (.node (.node .nil
  0xd3b2fdbc003107600058fe82fd948cebb9291940050851800218e12054036e55 .nil)
  0x8009c00100128004001480013ee6161265b9bf (.node .nil
  0x1b720016000340eb000b64d0d9d00011b360011000800411a09c1e6e9 .nil))
  0x2bc1417ec0047001445ca0022418c0030c90c41c00001c5401fe54 (.node (.node .nil
  0xeb3800160010012800400138003aca51502bdf35f .nil)
  0x347600263b7c004bd1c80012001d1b98004faf10009d1211e0063e5b9 (.node .nil
  0xf7a80012000bb090002002100080020145215fdea .nil))))
  0x10568197a0a504ec412a08d6821347a903e81d4206cd1e6408a064881940b8cfe62ef105e45de13c010162a1 (.node (.node (.node (.node .nil
  0x8004c7578005600075ea8000e7f38001d921184443e37d .nil)
  0x22e4005016522b5c4db727b6ffa0014cc06b6e8bfd8008abfabfc8d20b42d14b4c47a02c10249cd2 (.node .nil
  0x1000b4004000380080005109c05df5f .nil))
  0x407400290010009000075b889f2000080080040185041fcf8 (.node (.node .nil
  0x677b72df4e9773b39ea002580079d6a0005414c00266a88e7e29f0f3dc000026046163b8 .nil)
  0x5a1300010009ad050001f0fa001280030de3189402df57 (.node .nil
  0x8009d58b00030002002080040040140999affc .nil)))
  0x1b69005e361200b8004c6b61aec002b00031a54311000252e25c3094952e2024404121fc (.node (.node (.node .nil
  0xc16800a02ca978baed782d6f0540009c168008abfae088c595c0d14bc400402412249dd2 .nil)
  0x20002800400040004002710d415fa7f (.node .nil
  0x1051889b0003b055c124002a283c10d10410001ca0f0271000a0421204091e279 .nil))
  0x1000b400000228008000410aa9ddfcf (.node (.node .nil
  0x7acac00100097dc7000aadfe0003f71400011902b9e37d .nil)
  0x69c500020009c00400108001b1601628e9fe7c (.node .nil
  0x1000a0000002300080003101101feb7 .nil)))))
  0x3bd24ec093a3bd6926c932c24b92556000249a890643b4124491e70011234c3bd2109000248b092240000340440c22c (.node (.node (.node (.node (.node .nil
  0x80049000c2fd05270001c003087280080043185003fc57 .nil)
  0x37216dc7c000b000dc754002b859c00371b2dc6400031f02add357 (.node .nil
  0x388f80009a0ed0005c490002f329400188720006e2831c9502dec7 .nil))
  0x2001400040026bd3c000b001000940020011c8fa00030001e824180244d32f (.node (.node .nil
  0x8009c002000a80020024d1fc000614212bb9bf .nil)
  0x800a0001001357ee0003911c0005142880df5f (.node .nil
  0x80099c830002c002002400038fe317046fe6f7 .nil)))
  0x8004f4ba80056002001284fe001389ec0006184215733f (.node (.node (.node .nil
  0x1000a8004000300080000106119fbbe .nil)
  0x800a0000c7c98002002280040044141904ff8f (.node .nil
  0x6a640010d45800143d70009000400210005ade01821c0fbea .nil))
  0x8004e0004c155303000265f2000080053ee01a1261b9fc (.node (.node .nil
  0x2d9a0028000ad9adecd80011d9900117b160021d96400021c28a4ded3 .nil)
  0x5d0ac74180016ebf000240040020baec0020184041e5fc (.node .nil
  0x148f00005a7d200200098002002200040042145214fdab .nil))))
  0x826f012ea79dc1354c5b400417d525ed3da900105dce9d30b99935a135205f426a22c1214992b (.node (.node (.node (.node .nil
  0x6da4e00088b880040010edac0000145611ff78 .nil)
  0x8009c000c49a80040014a5cc0008145015b8ff (.node .nil
  0x4eaf7800a112ccc1800160015ef9e1060002800363e11c4403675d .nil))
  0x458778008afec0001615658300028afe00208004c1a01c439963fc (.node (.node .nil
  0x100055d2900018001d17080080020142129fbbc .nil)
  0x1b0a00280005b06d00035fd0d7d0009c00442330005af641c2840de2f (.node .nil
  0x100058000ec1ac004001475fc0003150981e6f7 .nil)))
  0x8009c0006a8a8004001480040048165045b8ff (.node (.node (.node .nil
  0x694a4ade8585efb800492b64e2c000be25800120006348a712bc90a160004024404125f8 .nil)
  0xb7d4bf4400282688008ca0700010000fcf1800938221e1045fca3 (.node .nil
  0x122530fbe0be00260000c36b306c10d121b0000c00432d10006196120498166f1 .nil))
  0x783a86baa5200150002a4e9a918000f51f0000800077709dd6a1a0202091b978 (.node (.node .nil
  0x1e3516b400178348003c0680f18008e00251694002b6b20008b123201005dc47 .nil)
  0x9400000120002001300080004122443faaf .nil)))))
  0x8e09f807d80e2f04f01c5c063023b4298161605844eab11485a5414c114a42ce273405c40c6703889c4a0470319026614c0853026603c0000004c (.node (.node (.node (.node (.node (.node .nil
  0x20a200260006096b82480015027001200050271000604211c4191e2f9 .nil)
  0x6c9985606153c7b6d1a00060c8e4525001185480026cf8c004c8f10006d161240980cfc1 (.node .nil
  0x3cbe84a38000e001c2c940010c9200070623185403fe47 .nil))
  0x710800a0002710b472e00250001de697788004ee2122391bde4431000872e02420c0d96a (.node (.node .nil
  0x1000a400000238004002612a86dfd3f .nil)
  0x61fd855e00161eb17d2bf358c757d2a000310d22f5000a0576be930bac000324010160b7 (.node .nil
  0x1000a0004000380080003105403fe77 .nil)))
  0xb3b80008002e00080094b3900024002002380040045141214b95f (.node (.node (.node .nil
  0x114002001180000042115901ffd3 .nil)
  0x14729c76800518eb0001c0038e93639c0003181005fc37 (.node .nil
  0x1f4eb00100092001d1da1be60013000800421a2063f4bb .nil))
  0x1000a8004000380080000106099fb7e (.node (.node .nil
  0x468f5000988a80009a3cc001b1e92c3e0021800104a21c1101faa3 .nil)
  0x8009200100120000e4b3000316e0161065fcbe (.node .nil
  0x200034002001200080002109617dfeb .nil))))
  0x24c7c000498f6851d312a001262500010a39800498f2a6342d63201104da97 (.node (.node (.node (.node .nil
  0x8009e002000b0004001080022860144b996ffc .nil)
  0x18518613c0028000e13ce0019a9900053511000b09a11c5412fe69 (.node .nil
  0x20002800200138008000510d405fb5f .nil))
  0x845bb25e64985fb217a00258002176a00114f4e00063c9a13200128000a6a32444036317 (.node (.node .nil
  0x8004e3db80019d0100028003589080080040180199abfc .nil)
  0x6784000ecef800540020011f3ba001280033b63195405bb57 (.node .nil
  0x1000b80000024800800001229e9bdfe .nil)))
  0x4cbb8241862af65c8d15acb7000b062a33948009966819e8004e33b18a99946caf2b2b593632888004c17 (.node (.node (.node .nil
  0x1343db4c12760026800a64e597aeda493250010a67a0000cf1c0000201610dfc8 .nil)
  0xb4b70007272900100090b4b0001d67e000180032662181005bc73 (.node .nil
  0x6226c0010009712f000ab686000444240007184091e27f .nil))
  0x298600080008e8ee0009f1541eb001240041933accc00241c1044b96f (.node (.node .nil
  0x800a172b0001c002002280040044141402ff4f .nil)
  0x200280008002dd5080016001001280040013bcfc0006140244d33f .nil))))
  0x63047c01d808d7813011ae03182a9a002337b01b200158000cdaa335800520c5023a008e2d3281300c641d3018c604c03188cd229f0999c2be044000000c0 (.node (.node (.node (.node (.node .nil
  0x8004f0006ccd80020012e18600151d58000618431163bf .nil)
  0xbcdc2f320014de5c00080010008e001bca94004002080080040181010fc5c (.node .nil
  0x200018000002180040022121265ffb3 .nil))
  0x7e680018429701a8004433491bdc5277e58008c41171389ca23d90b7bc85202e0061e938 (.node (.node .nil
  0x1000bc0020016000800021214676ffb .nil)
  0x12000000228004002310a901fed7 (.node .nil
  0x20003800200148008000612296bbdbf .nil)))
  0x8009e0005f7b000200258c9c000a14039163ff (.node (.node (.node .nil
  0x6fd4000a0006fd520020009c0040012800257a3156001f957 .nil)
  0x4ab370005562a001630520024fb98000abf1800540221e1265b9b3 (.node .nil
  0xde3757c0004f9568001f26c7bcbe3ce00220b90002f750bdac0000201440cf6c .nil))
  0x288ab800092f5307c0049000ce54c00060c927260000800545e0205211b9ac (.node (.node .nil
  0x8009e002000b2e52000100080021160bb16ff9 .nil)
  0x80050d3a8005a0020011c0039570bab40000181440df7c (.node .nil
  0x73b2cf61800160018469fd8a00028003d921194403e75d .nil))))
  0x1000c0000002680000044101944dfef (.node (.node (.node (.node .nil
  0x4b81855f1c3000b2282615400024ae5dbe80047141196880032490800238a02449816ed0 .nil)
  0x294d2002000a0002002362dc0004161045fcaf (.node .nil
  0x8009cd350002738e000080040040155041bdfc .nil))
  0x44f5794bc004c8d4800560008d3a800052510004b8611c444363f9 (.node (.node .nil
  0x1000b80000024800800001029a9bdfe .nil)
  0x3a1d4686c0047cfb8008cd9700011b179f51000b4321222841fe29 (.node .nil
  0x200180000004d00000098001000ac004000500080005110384c3df .nil)))
  0x37c5400100124000def4000400471620ebf87f (.node (.node (.node .nil
  0x1000bc00200158000004a12246f73ff .nil)
  0x10004e002000940010891800217e1145403ff55 (.node .nil
  0x8004fd78800580020012377e0001800065a21849816ef3 .nil))
  0x1453a8cbab2600050002b365acc800467b7001080015970800a8aa0202181bbd0 (.node (.node .nil
  0x800500010009a0013649d4d6000300013be518123cdf1f .nil)
  0x10001400000124002001380080004122041f96f .nil))))))
  0x6bc362e09b86b5a1b50d9a835e1b1484dc35e80d686ace1a90d39834a1a32068433e33810059827 (.node (.node (.node (.node (.node (.node (.node .nil
  0x8004c000ebad7ae90002a04e001400022122184191e2fb .nil)
  0x15ef40cbec476396587ec6eb427d42d16350011909e31d158cc63a128091166b9 (.node .nil
  0x8009d7f7000272f6000080040040145041bdfc .nil))
  0x275ec1d8600168005d82c24b8001600275f9c002eb90907c0000200440c77c (.node (.node .nil
  0x14000400030004002410ea1cffaf .nil)
  0x2a45700085b29c1280010001c4a98000b9b2000146201c5015bcae (.node .nil
  0x800480010008f3530000c001c3f10003cb21185403fe71 .nil)))
  0x4aa38000960ed0002c25000258394000b052000560631c9d04dec7 (.node (.node (.node .nil
  0x6ecd2002000a00012193000374a2145911fcbb .nil)
  0x1000a400400040008000710d815fc7f (.node .nil
  0x20003000200158000004612046be7bf .nil))
  0x24869000c905000091f9647a001180024762195901fcd3 (.node (.node .nil
  0xb0f80016002000a000200230003ae62140911f6bb .nil)
  0x8004a00068fd23d70009f47a000137bc00201a20e1f97a (.node .nil
  0x120000002280040023109503fed7 .nil))))
  0x248dc11f2245723a448ad3519a3d29193e8a0abe9193a45d22a4351a44c69114878848a67909a8c48a03410009c60 (.node (.node (.node (.node .nil
  0xda6800180010012c001b4b500009ee6144443e3bf .nil)
  0x10be602f93eab4001817480045e6800019c4c2f162d940022b1200085d23241100dc87 (.node .nil
  0x120004000180000042101905fef3 .nil))
  0x44f7794bc004c84280056000841a800052538000a7611c4443637d (.node (.node .nil
  0x550b75664000ca9280015541000080035750800aa1601c0191abf8 .nil)
  0xcd594c5c002695b1a5600258005a52a693800520001b69da2f0e5094c5a360254041a17c (.node .nil
  0x13800200150008000610212bbbbf .nil)))
  0x4c8d7b234004c000322d632700120000bf120c7400231c098166e7 (.node (.node (.node .nil
  0x2badc0004ce56cdac00077bcb3aca0015e59000331f1800384a2201402df43 .nil)
  0x110002001180000042101905ffe3 (.node .nil
  0x8004fd7d800560020012b66600044254002618411172bf .nil))
  0x51bc00070001c64a001a369000346b180028d2218a801ff43 (.node (.node .nil
  0x774540010011c0020022e6a800031712adfb57 .nil)
  0x1f4e00060008004900100090f1f00019f4e0002000800421a0043ecab .nil))))
  0x16ccad2c2d696c565af2d6a8b565a94969cb4a72d19684c5072b488b3e59d0966ca2e03c4211e138 (.node (.node (.node (.node (.node .nil
  0x5027780075fac00132556c950012a18200041d5800261c411162bf .nil)
  0x175b45d640007000226ca000ba59269e00218006e7a21c1403fe43 (.node .nil
  0x79f4000d00100092001f3d9c0040020800800401a1041dd7c .nil))
  0xbe8584ad0002dbd200248f1c86a80003c34e0027cd8898ae1d0b7a5c6a02a0061e478 (.node (.node .nil
  0xe698000e0010011000200218004004214ac03ff63 .nil)
  0x800a0002000b730e00050008002714a440db7f (.node .nil
  0x8009dcdd000240015b7100040040161065bdfa .nil)))
  0x4baf7800853ae0012ebd82a30002c004ba908a7400201e046127fc (.node (.node (.node .nil
  0x200024004000080040020115211fdfc .nil)
  0xc828001c997000340040015000400471414459b7f (.node .nil
  0x10001a00000128002001380080006101245db3f .nil))
  0x44c800a093f44cb4cfa00244d34004597ac04469050010a6960000a3fc0000241420ded0 (.node (.node .nil
  0x39278000b242d000648d0002c909400416b1800028e21c1904ded3 .nil)
  0x1c22b0003a5d400200124002e293800800461a206bf13f (.node .nil
  0x2000100020011000000401229c1ffea .nil))))
  0x4baa23728852faa10fa5d521370002000413d3800943e6245015b83f (.node (.node (.node (.node .nil
  0x50797c62c002cdbb8000f14100108005b79080036ea01c4a916f78 .nil)
  0x800a000100134004001280002d63141904dfd7 (.node .nil
  0xba9ef6c00057417800ae82cf448001772b5d49f3360022e66c0044200402674f .nil))
  0x116d616ac000900045ace0008b48800507d0c59c00201c5211ed78 (.node (.node .nil
  0xe9d800200003a3a4004001380080024141044fd6f .nil)
  0x36e4003000067fda0020011000232310001ada11829c0dfe9 (.node .nil
  0x56157800589ac0012fb576a9000a063a00235a8c00031c090166b7 .nil)))
  0x1b2e00060005b2a86c9b644ed8f0009873a0021361db1a1220861ee39 (.node (.node (.node .nil
  0x8009e0010012c0013a740004004616246b76bf .nil)
  0x554700010009ab9f0001d4ae0012800132a3189c04df57 (.node .nil
  0x8008fa75000140020020c2240000145401ff5c .nil))
  0xd6c54af1400a75c280152b234c00258006812a0001e2cc28002388e7e2800986033202a046123b8 (.node (.node .nil
  0x1e1b80003c3290011f350000bc798003e152f84400431c1100fc97 .nil)
  0x1bda00248fcc86e80003c3ce001d6389c9e0010b7b5c6a0221061fc78 .nil)))))
  0x2fc49af1a48255c0b30013468e24d6093468eb12b82cd40b11bfa44f237d40dec6f271578b6ca27904f8c49a3490825449a04000010054 (.node (.node (.node (.node (.node (.node .nil
  0x6c4519770001c002002280040043145001fe57 .nil)
  0x591b00005b2d0001646940016c920006d8e3182980fec7 (.node .nil
  0x110002001180000042105503ffe3 .nil))
  0xf0f63c8c00291e390d500027708898a0010b7ec0040221061ecf8 (.node (.node .nil
  0x72e40010a2f8000fcb300090004002100068ba118a8c0ff69 .nil)
  0x1000c0000002680080005111100dfdf (.node .nil
  0x8004f000dcfd8002001238ba000280078b631a142f6ed7 .nil)))
  0x131aa960a21124b444217148009612812f8000ea575b994002149228842e23249804dc47 (.node (.node (.node .nil
  0x124004000400000046105015fcbf .nil)
  0x31ea9000aba500005a5914ba001180031de2181105fce3 (.node .nil
  0x1240000024000000471220effc7f .nil))
  0x124002001400080003115901fcf7 (.node (.node .nil
  0x1663b33c2ccb6636d97c00280005974f685b3e96cb20012595c004320288cde47 .nil)
  0xd2f80018001001200020023b61c00021608e5ee7b (.node .nil
  0xf8a8000e001001140020021800217e2145403ff53 .nil))))
  0x57c2cf00b885bdc1670f5b42d61695050c2e2900104cd01710af9c2722712857c2664281004984f (.node (.node (.node (.node .nil
  0x200028004000100040020106391fbfa .nil)
  0x684965dc59700135782b634b1970427c4c8004a000c4b8cbcec650af056da02410019d54 (.node .nil
  0x20003800400060000004b00080054001000a0000002300080003104401a2b7 .nil))
  0x8004f0000a1d80020012c0010fd4c3dc0026184b1565bf (.node (.node .nil
  0x3565755f4000ce9280055d1b00018003d230f48400401c0129abbc .nil)
  0x8009c002000a400200240001aa20165045bcfe (.node .nil
  0x1000c00020016800000471112bcdf7f .nil)))
  0x4cfd7a7d0004c67d8005600067ca80049f40a22000201cc44163fc (.node (.node (.node .nil
  0x20002000400020004002312144ffee7 .nil)
  0x2d8d00020009c00200228000b1e3145005fe57 (.node .nil
  0x800920020009c00110f30003d6a1145213fd3d .nil))
  0x8004f000b8a56000a75aa9d2000480069ce61a206b71bf (.node (.node .nil
  0x200024000002100040020105215fdfa .nil)
  0x11c002001080080000125641ff7c .nil))))
  0x1d6c6ab01ad83dde09e1a6b869e0f7603dc69eb18b83cd405b1b9a46ae75d39d6c6aa53ad8c5c80003ac8c47634f08d3447603800002144 (.node (.node (.node (.node (.node .nil
  0x30c96438c000b00142fd05fb0011f4e60022800b4e631c4403e657 .nil)
  0x6f9a7be58000c00200116f9200025f1400031a120dff07 (.node .nil
  0x20001c000002300080004101005ff2f .nil))
  0x1b0a00280005b06d00035fd2d7d0009c0044233000884641c2840dd2f (.node (.node .nil
  0x42a578009756e0008a958000151a97620020aeac00401e14612bfc .nil)
  0x66b800a0cefad2bc0055a56668c000bb958a74ecd7001159ae002200033421240402674d (.node .nil
  0x7b9dc0010012b9ca00038008002616206bbb3f .nil)))
  0xa0001000bc00200170004002b000000940020002400200120000004310600031e7 (.node (.node (.node .nil
  0x88d8d3c0e2c67d79c5911ad0011b8d87050002ccfa29d4250cdb2519f0e0c86d77d88c67c29d10cf9752130040246c1 .nil)
  0x716b0000a675a0004c4a0004002280053863181104ded7 (.node .nil
  0x343600153b6c002679d80008e9100108000fc30800743601e2141fba8 .nil))
  0x9f2cfa613e79f2b40013e354f8400489ef8004d3d99ee9675200124f6e7b2324240ada87 (.node (.node .nil
  0x3b77000054bd0001edc9400400218002d922182980fed3 .nil)
  0x69e59a7d00024004001080080020161061edfc (.node .nil
  0x4b0000009000100098000002200040023106403f6a7 .nil))))
  0x3ca1ad8078c35ad0a385954000545a53161e94000438660dc86b4a00109f913061651800827e22c1104d883 (.node (.node (.node (.node .nil
  0x1000a4000002380000040105045fd7e .nil)
  0x53d300010009a0004239d3a200030008004418121cdf2f (.node .nil
  0xcef800140020009c00400128003d2e315d405fb57 .nil))
  0x6f0285bcba70d561bc2366b307c1654002836a4b4e5d34174446e62ef8000658129b88aaa53709bc0a16038410160b0 (.node (.node .nil
  0x200178000004d000800580000012000200138008000410101d4e6f .nil)
  0x5bcac6f1800560007d79c001a313000345a11a0463e73d (.node .nil
  0x114002001180000042101503ffd3 .nil)))
  0x1c6e9559800900014fe9c004e3530005c6621e1065fc3b (.node (.node (.node .nil
  0x800500010009a001e3a978b200024f6c000318268adfc7 .nil)
  0x3ac5c002000a4002002400017ba0145045bcfe (.node .nil
  0x3be367b34000b000ef3cfbe700014003ec90fb0400001d4401e75c .nil))
  0x8009c000ac5a40015d1080080020142999bdfc (.node (.node .nil
  0x9a1dfb608f949db9276002680091f25484f8dc93254848afca0000cf1c00202416109fc8 .nil)
  0x1ccf90b48009cbe8000b93cefdf00010003adf1000b5ba0221045fc6a .nil)))))))

set_option maxRecDepth 100000 in
noncomputable def cN0001 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x8009000100109fe60000c0040000165461fef8 .nil)
  0x8004f000a6ad8001af9ad0a20005582400011803b963fd (.node .nil
  0xf27c000584f7792c0009000df7c80025ed8bc920000dfac0040205210bde8 .nil))
  0xe9f00031d3ae0350009d36974cb8a4e42d00119cb6e110b84480602a0069e93c (.node (.node .nil
  0x1000c000200168000004510aabcdfdf .nil)
  0x103055af1728b8dc001615b0000c255304c002960a80050c0b0000d7320020948d302024500128f4 (.node .nil
  0x8009ded300024001c0d100040040161265bdfa .nil)))
  0x216cc05b200269ff400084d38004c00142394d9200221b2400421c1014de8b (.node (.node (.node .nil
  0x6eb5200100120001bab280080023145901fcd7 .nil)
  0xc6480020002000940040011a38c00021452a4ffd3 (.node .nil
  0x10001600100098004000200000042120941f7ab .nil))
  0x4894c3ef82fc83d922130dac00122b4985e452830dc89cc60f0000cc1b20f11586196130490164b1 (.node (.node .nil
  0x100058000eb6ac00400140003ad62140991e6fb .nil)
  0x380d40010012400200238008002616206bf93f (.node .nil
  0x124004000400000046101111fcbf .nil))))
  0x8810e7bd1123666a19501ac0e7a19563660e7a86cc8854221c39e7436a21ca3664429101a39d1a20c00013200894245 (.node (.node (.node (.node .nil
  0x88b80012000cb69c002002080080020145211fd7c .nil)
  0x14000400068008000410161edfef (.node .nil
  0x800a0b370001c002002280040044141004ff4f .nil))
  0x83580098001834ae0ce0005409cc2a8000415cb0410008c00456d10008a061244181e2d1 (.node (.node .nil
  0x8004eae880054000e7ea6a6e0003d43c0000182099b97e .nil)
  0x8004f001000999b70002c000d1338003362118c443677d (.node .nil
  0x1453a85bab2600060003a1e5a9280047d0100108003d3908006a6a0200981afd0 .nil)))
  0x53124ebc6c249d700098e6c638800560005e8a80045c309494004020444123fc (.node (.node (.node .nil
  0x120004000180000042101101fef3 .nil)
  0x2b2b80009496d0002c3d000252594000147200054fe31c1904dec7 (.node .nil
  0x20001c002001280000043105001ff57 .nil))
  0x14490014000144d4d12c002738d8008b4490011288f4451000a886120a880fd49 (.node (.node .nil
  0x800500010009a001b8b95a0c00025c4c0003192a8cdfc7 .nil)
  0x100018002000200040002000400221200c5eeeb (.node .nil
  0x8004ef8f8001a001f1d90004002170c400201816159fea .nil)))))
  0x7b24af60f84822b1d0820d445d1d0a494e073410c478671e9915cc06f24f880d60690819c7420460061e038 (.node (.node (.node (.node (.node .nil
  0x456d7800a12ac0008cb570cb00028eac0014423c00031c418162f7 .nil)
  0xb998001136100016e7e00020008002316140ffec7 (.node .nil
  0x8004d000623d0001f3294001e75200071163189503dec7 .nil))
  0x1000600007c1b4000f79300040044141542dfaf (.node (.node .nil
  0x399f0000523cc001a4e94004002180068e6218ad02ff93 .nil)
  0x1000b4002001280000043102981dfd7 (.node .nil
  0x8004f000becd60019d3a00040023000800421a246376bb .nil)))
  0x4b9d70001736a5c78009227d00020000b993000027a01c5015b8be (.node (.node (.node .nil
  0x124002001400080003115105fcf7 .nil)
  0x114000002200000043105105ffc7 (.node .nil
  0x8004900100090000d3599c820000800716e01a1061fcbc .nil))
  0x1a9663b0095844db31b98ca0d526e339a94d46547fcc5c86a398a8cd3331311a64d261441402de41 (.node (.node .nil
  0x800500010009a000ec69c003d8f2f67c0003182aacdf57 .nil)
  0x2000280000020800400201221e9fbfc (.node .nil
  0x1000b8000002500000040115445bbfe .nil))))
  0x1112002800093fed504800109ff00114d920021862400021c10a4ded3 (.node (.node (.node (.node .nil
  0x1000545870001c002002080040040146299fb7c .nil)
  0x800500de8001c997000b54ae0015000800471814449b7f (.node .nil
  0x40026b334000c00100092001cc5a000398d280080043188901ccd7 .nil))
  0x846965de0022cbb22960005bb0c0049000c524f1470001628abcd0c20c0040244001655c (.node (.node .nil
  0x8004eac78000758b00088001d37080068a60182981bff0 .nil)
  0x10001800200020004000300040022120865eebb (.node .nil
  0x200014004000200080003122a8dffc7 .nil)))
  0x72a00270001acaa6ac800520021c3a1ad60000800470201e5041b8fc (.node (.node (.node .nil
  0x8004e000608d40006398b8a2000080080040185441bbf8 .nil)
  0x138004000480000040105215bdfe (.node .nil
  0x42fd80020009c00400128003d7a3145403ef57 .nil))
  0x54fe144fa97baa7a00050002a769000d4e4b5130010ea6e79311dd689e0242180b9d2 (.node (.node .nil
  0x661f00001f55000198794001e0b20006b523181100fec7 .nil)
  0x69d580007c79c0020020babc0000145441ef7c .nil)))))
  0x8e3018017c1eef02e8a9dc301023b42980f7603dc2a4b0b883cd40550b8a460630138aac2a450238154800017f8c26614c0853026603c00000144 (.node (.node (.node (.node (.node (.node .nil
  0x1000a0002001100000041106991fef9 .nil)
  0x8009e001001300015f35dac40001140bb967fd (.node .nil
  0x6dac0028000f98ce0009a9900033511000709a1185413fe69 .nil))
  0x6e38ed60002783b4002f0543bd40047781911c8f0122188004eff08001dfa02828c0de68 (.node (.node .nil
  0x14000200128000004310a980ffd7 .nil)
  0x800500010009a000629a0004002280058963181900ded7 (.node .nil
  0x8009c000e26a800197d100040040145445bbfa .nil)))
  0x96c685af8008e0015b098004b5f28008a1231c5005fe17 (.node (.node (.node .nil
  0x37120005000636e80006f1cbb8b0008c0050971000605a01c6181fad2 .nil)
  0x200034000002400040027121045de7f (.node .nil
  0x1cb6b0007a7d4e71000a4000e6f3800800461a206ff13f .nil))
  0x32780094002323a4c9600239914c766001191ca6459398cc83271149bcc760286001f912 (.node (.node .nil
  0x80050000b5bda00200114002bf7200019062182980dfcb .nil)
  0x2000300000024800400271208eded7f (.node .nil
  0x576177c34000df8880012001f1a90004b91170c400401c12159dea .nil))))
  0x4004d00026cd40010011c002002226c400031612cddb67 (.node (.node (.node (.node .nil
  0x128000002480040026105313f9bf .nil)
  0x20002400200138000004110d213fd7d (.node .nil
  0x800500010009b9530009dd5a000280032aa1181402df5d .nil))
  0x2864b21c6001580021c2a0013b2505fb27b9dd9200228009d923204403e257 (.node (.node .nil
  0x1f960715a97b80007b948006baa5a94800867e13c98800153d08008e2a0242980bdd0 .nil)
  0x138002001480040028125045bcff (.node .nil
  0x20002400200130008000410a90bfdaf .nil)))
  0x353001406b61eb7827869ae66d87ad81eb66dac004ce1529c008e71a98008a353001103d6cd308d343d60300400234c (.node (.node (.node .nil
  0x200020002001380000041105413fe7d .nil)
  0x55d30000aba4a0005a190002b371800321e2181104ffc3 (.node .nil
  0x35fac001000960020012b6aa0004409c0026184111e2bf .nil))
  0x14db0004153274770004f8aa0f580092002a699e9b200120000e820201044b96e (.node (.node .nil
  0x6e868000b7f4eded00010003de31000800411a1443fe69 .nil)
  0x10005200020d9b54a000080040040145241fdbc .nil))))
  0x1cf001402ba4d169b3400082689b2ca19100010d924d11854c0022201084dec3 (.node (.node (.node (.node (.node .nil
  0x20de90010004e001001180040012800219e3146801fd17 .nil)
  0x1bd5c00047d545ecc0007000de44c002bd5940037a52000ab563201000fe07 (.node .nil
  0x200020002001380040026105015fe3f .nil))
  0x2000200040002000400221210c5feeb (.node (.node .nil
  0x5cbeee6e80052000e509c0014cd1000699601a1065bd7a .nil)
  0x8004d00066650ccd0001c0040022800732e318ac01de57 (.node .nil
  0x733c0009000f334c000e659799200118008004218a903fd93 .nil)))
  0x81813d78b945c6e0008b7d8001607a982600248b5c00280003044c2cf0000c5220020948c27a028500128b4 (.node (.node (.node .nil
  0x6ff4005019e19f5e71644cb40028ff619f57568dfe8008acacdfc8c67cbab10cf800412814224ed1 .nil)
  0x1340000025000400271012bddb7f (.node .nil
  0x100098004000200000042122941ffab .nil))
  0x9d6800a033c482bd95d3ab6800920ac19f0001633c9d7a275a0022b2b2756324042e46d7 (.node (.node .nil
  0xedb8000bdb5000100040011f6440002162a85ffc3 .nil)
  0x4ee763b8c002b00069dd40017be89baa0020bb3c00001e0461e3f8 (.node .nil
  0x2237bff01651a55c935446b65e3c4d44d7664e5482f134933d7338e5ce00214c8c00202814049ec2 .nil))))
  0x10005c001001294f6000480012e26145045b9bf (.node (.node (.node (.node .nil
  0x800490010009000027c98001b4f10004bb60185045fcba .nil)
  0x800a0002000b40006cb38008002414129cdf6f (.node .nil
  0x800a0001001368240003e74c0005151402df5f .nil))
  0x25c0adaf2e995fd80008d9ae36200051564ba682e78000658119688005023080060ae028418162f0 (.node (.node .nil
  0x1000b8000002480080000102999bdfe .nil)
  0x1b9eb000689d53d9000a4000e8b4000800461a206bf0bf (.node .nil
  0x11c0020012800800031312adff57 .nil)))
  0x100058002000ac000e1d50001c367160463e37f (.node (.node (.node .nil
  0x26860028000ae66d0012444c002488965e60012719400031c160edf87 .nil)
  0x4ebb78009772e00134d58c710002c004bc90af7c00201c444127fc (.node .nil
  0x130002001080080000115441effc .nil))
  0x20001c002001200000043101001ff67 (.node (.node .nil
  0x8004ebe9800120005ed9c004002080080040185211bd7c .nil)
  0x6a5d20020009956600020001e262161245fdab .nil))))))
  0x874363010d8865a21710aa03d210538344426610786c4a1971099042220f1855c3622401004de03 (.node (.node (.node (.node (.node (.node (.node .nil
  0x8000b000800540020001c002001280000043104085f357 .nil)
  0x144ce106f430b46560006000464a8b278004e44364694001669200086363240880ce47 (.node .nil
  0x20001c002001280000044105403ff4f .nil))
  0x3b6c000c76c8001440b000080023d708005b2601a01e1ebf8 (.node (.node .nil
  0xd781315e32e262b80037fb672ac00291f9d35d0000a178c65d42d16f0937a02a10652cf2 .nil)
  0x10005396d0002173a000080040040145011fcfc (.node .nil
  0x200034002001200080002101617dfeb .nil)))
  0x108be02370dab400084b4800564a800108bca00058c90456a7f1800044e2241904dcc3 (.node (.node (.node .nil
  0x8004f001000980008ccac004002100061861184b9167f9 .nil)
  0x148ae0008b65382700020003893300031b24185015bcaf (.node .nil
  0x80098de30002c001acd38001c3a1160463e77d .nil))
  0x300943d241b8fea0a4e501391ee2da561894046000303889f250f0949ca1e02c5001fc50 (.node (.node .nil
  0x8009e002000b0002002100040041140b916ff9 .nil)
  0x1000a00000023800800021220e3fe7b (.node .nil
  0x11c00200128008000412129dff4f .nil))))
  0x12de6a57136d20ed352a595293121ba000496d393cd1f6447da41c696b4b4892ce96509a952c603610419c60 (.node (.node (.node (.node .nil
  0x425c002c00041ed60020012000111d2c4bc0023184981e6d7 .nil)
  0x43f3760bc00090004c2460019828b05a0000cbdc00401e1261bdf0 (.node .nil
  0x9c001000a4004000400080007101015bc7f .nil))
  0x100058002000ac00108d500021161154443e3fd (.node (.node .nil
  0xe838001950b0000c004001100040041140981eff1 .nil)
  0xd3d69ac2dc141276754004da0934d4ed33000140059d10e73400202114009f5c (.node .nil
  0x960000012800200130008000410210bf3af .nil)))
  0x4c9d83274004d64d80014c770011c000c9930cdc00051ca400db1f (.node (.node (.node .nil
  0x26860028000ae66d0004eece00199797856000223ac00031c160edf47 .nil)
  0x140002001280000043101104ffd7 (.node .nil
  0x10a92b6bc003b0d66bec65ab196800950c1000a065a00234284000320410162b7 .nil))
  0x800a0001001380020025000295a90010004e001001140014ab200029523142082b947 (.node (.node .nil
  0x100051bff000140020021dcfc0002161427fed3 .nil)
  0xd00b740a00160001b4ab000b6950d9d00091b360021000b40611e09c1c6e9 .nil))))
  0xa6249d794bcc02c2ff800960002fea8004319417ecbf27290948ca5232908c0025f7097d400002c44016254 (.node (.node (.node (.node (.node .nil
  0x6c252002000a000197536cbc0003145101fcb7 .nil)
  0x52a979e05e759ab4002ae54a9a400477f28008a0022f39000177b18002ef20241004dd46 (.node .nil
  0x800500010009a000c57a5386001390540005181004dd5f .nil))
  0x10a40050000b6bda4df000300003a94b6ac00271cb908cc429211908064e1100089c21280840cd29 (.node (.node .nil
  0x1ccb0013a91a0015527693693baf334c000396969320011d25c0042202103b993 .nil)
  0x4c9d8000996adcc4800143150009d9420012800193231ca400db57 (.node .nil
  0x11000200118000004210ad01ffe3 .nil)))
  0x237b80008f9ad0000acd20015f5a0004be9280097ce31c1100dcd7 (.node (.node (.node .nil
  0x255ec0004abd20020009c004001280037d63155001ed57 .nil)
  0x2acdc001001240020023000320e2161265bdbb (.node .nil
  0x1f1200160008004b000bebd0001d6699f5e0002000356e11a0443e6ad .nil))
  0x800500009ea5a00200114001375200004ea3182900dfc7 (.node (.node .nil
  0x1000bc00000260000004b100bbd67ff .nil)
  0x1000a4002001400000040105045fcfe (.node .nil
  0x8009e002000ac004001542540007144291737f .nil))))
  0x5b2a2d6800947a851d8b64e00251698004a3920b6546e3201005de27 (.node (.node (.node (.node .nil
  0x4b8187dfb83001300012575960d2e088d780006583196880050cb08003702024498166f0 .nil)
  0x8005a000001280020013800000441212dddb6f (.node .nil
  0x8009e002000b3d1e00058002d80714c443677f .nil))
  0xb66000641e4002a8c78000f18d00088005161080060f201c4291eb78 (.node (.node .nil
  0x674e4b600027cab99ce7474acdeb7673e28008b5b500110f8b5a90d694f8a0241000bd4c .nil)
  0x100060000d07b4000d99300040044141940dfaf (.node .nil
  0x10ba00280009b06ded48000e00213a986460022800590241c2800df0f .nil)))
  0xdc100040002dbf436f400476db8008cd9700091b16d8310009b761242840fe29 (.node (.node (.node .nil
  0x8004f93f80058bb9000ac000bdf3000216a118444367bd .nil)
  0x1000b8000002500000040121465bbfe (.node .nil
  0x80090000dd698001ebf280080023145901fe97 .nil))
  0x1f8757185194f4ae00055e575770012aa767a933f0eae251ebd4ec9575ab98eae27a511ebe8ca0302100b382 (.node (.node .nil
  0x800a0000ad498002002280040044141100ff8f .nil)
  0x5bfac6fd8001600176fa00040021000800411a0463e6f9 .nil)))))
  0x44198109c002d1ff90958425211ac0044215107c83a920d9005000220c9c82a3ff0905c82a02c0040c07c (.node (.node (.node (.node (.node (.node .nil
  0x6c64000c9148000fb170000f62a001100080041184881ef71 .nil)
  0x5bb58002000ac004001530fc0007150291e37f (.node .nil
  0x1000c0000002680080005109502dfdf .nil))
  0xe8f773b1c0a00258005bfea0003b44e0021e88880e3d10bcf40000220461e378 (.node (.node .nil
  0x80050e5f8001547d0009c00400228008004418a402fb4f .nil)
  0x8004f0010009c00169ab00040020aee400201854412ffc (.node .nil
  0xa2a2265ecae44cb4003c73651597568dfe8004a002dfc8d960bab15e1400412614234ed1 .nil)))
  0x280004002e0010001a0000012800400048008000410100499ef (.node (.node (.node .nil
  0x200128004002480080047000964cd26f0009400127318004b260186001f916 .nil)
  0x100060001001151c6000229bc000314528cffc7 (.node .nil
  0x20001c0020010800000401228e9ff7c .nil))
  0x117cc00047d568000d1690008c0d000262d940002b120008ce63201100dcc7 (.node (.node .nil
  0xdb9b07c00048676d9bc0007191d83ca0026409000231b10002cd61202880df49 .nil)
  0x12c00000250000004612246ff3bf (.node .nil
  0x200034002001380000041109443df7d .nil))))
  0x800a0001001340040012800139e4149904dfcf (.node (.node (.node (.node .nil
  0x130000002100040021105613eff9 .nil)
  0x1000b8000002500080009105045b9ff (.node .nil
  0x80094000ebea5876000400040046141111f8bf .nil))
  0x118dd8c5983dae0f6c595000225698948009056d62c980011272c4940023244101e097 (.node (.node .nil
  0x3d1770003a46b001000955950009ba46000255ec0000182109b3ae .nil)
  0x100060000cf4b40001c1300040044141944dfaf (.node .nil
  0x200030002001100000041100b91eff9 .nil)))
  0x69eb4ee0002696b9a76d396b4dda6a76998004a0006988c004d2f0b4b400202514009f54 (.node (.node (.node .nil
  0x445c00280010008fc430000c003c410f0fc0000185401fe74 .nil)
  0x1000a400200140008000310d905fcf7 (.node .nil
  0x200030002001080000040104b99effc .nil))
  0x1bca00248005daa700010dcc000a8489cbe0020b79400401e1061fd38 (.node (.node .nil
  0x100052002000a0000b9d100040040145015fcfa .nil)
  0x93600060005f02b0006add4000d19a0002e1b368cc00041a0443e2af .nil))))
  0x7c33e0c0e3a7a570000f7eb3de800947b53d498f6a7b329eecf7243db9ed467b33d2880007b109ebce3a0342100b380 (.node (.node (.node (.node (.node .nil
  0x4a237a88c002b14380094000d9ea61f600042e2c00461c411570bf .nil)
  0x8009d7db00026fb2000080040040145251bdfc (.node .nil
  0x72770000acc5a002001140029c3180013122181104dfd3 .nil))
  0x4f36403c002900140250002804889b60010bffc0040225061ecf8 (.node (.node .nil
  0x1000b80000020800400201229e9bffc .nil)
  0x8009c000679b0004001080080020171461affc (.node .nil
  0xcef21abc004ed5653fc000be7c8001200214e89caa0020f3a4002022006165f8 .nil)))
  0x1000c0000002680000044101140dfef (.node (.node (.node .nil
  0x800500010009a002001165ea0011cbcc0002181626dfd3 .nil)
  0x2000200040002000400221250c5feeb (.node .nil
  0x120004000180000042106981fef3 .nil))
  0x800a0001001340020022d044000414aa9cdfcf (.node (.node .nil
  0x800500010009a000b779c003d612d7f400031912acdf57 .nil)
  0x1e6600180003502dd3f800143d70011000432310005ada01c21c0dbea (.node .nil
  0x20004000400038004002410ac42ff6f .nil))))
  0x2105c11c69bb6aabc000b000aab540024fa9c002aab287d400032002acd357 (.node (.node (.node (.node .nil
  0x31f5647cc000b80c8001200074089fd20020c05400201c4041e5f8 .nil)
  0x500008005e001000ac00400030004002410ca1c77af (.node .nil
  0x10001600100098004000200000042120945f7ab .nil))
  0x28fab23e6001580023e2a27d8001200020089fd24f7093d40020204041e1f8 (.node (.node .nil
  0x800500010009e001eafb70fc001600080047180abc4f7f .nil)
  0x1240000024000000471220ebfc7f (.node .nil
  0x1000a0000002180080002125467fef3 .nil)))
  0x72db97d8e5d72dadae6e555101dcb296b9b8e4ee5172a99c8a002138e5ae602a0065e13a (.node (.node (.node .nil
  0x1c81001428a5c7f680067eac9f98001633c001239020022b2b38fe321042ec6d7 .nil)
  0x8004f001000980005f9ac64e00140c74000318098166f7 (.node .nil
  0x258ecde880052000df99c004002080080040195041ed7c .nil))
  0x1cf0adc0e48153787342b6d40480658151417ad05e1535052c0048aec854ce1510a79429f0372052db0e330008c4247 (.node (.node .nil
  0x8009c002000a7c7200040002fde0165055bcfe .nil)
  0x1000a4002001400000040125065fcfe .nil)))))))

noncomputable def cN000 : BT :=
  .node cN0000 0xe5073c0144073782880e6e07c83dd80f7077ac1ea0f35016c1e2907783b4e0eb074981ca0e7283941ce4073839460e3070881be0dd083741b606800002100 cN0001

set_option maxRecDepth 100000 in
noncomputable def cN0010 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x402d9ae700024004001080080020165061edfc .nil)
  0x800a0001001340020022d7dc000414229cdfcf (.node .nil
  0x1371001262220024157d73a7000601498030008cabec5b0c21cabe0205001fc64 .nil))
  0x8004a0003a4d2e910009c002def0800800401a20e9f97c (.node (.node .nil
  0x35b5d7bcb0829d7000b93ece4e800160011508a97e0020c8c8002022046127f8 .nil)
  0xcaf8001d95f0003000195f58008002a0008009000100118001961200080023144401a2a7 (.node .nil
  0x9b64dd80b28d2ae26da235bed1000a5152fe94136eee6545693e488a926d8e5cebe114c8c47a03010049cc2 .nil)))
  0x2af44170508aaddaacd0002c002ac95000943270fd8000c0020fb943ea002187c40022280224d313 (.node (.node (.node .nil
  0x8004f000e9d580008a69c0030b30c21400001854416f7c .nil)
  0x800500010009a00200114d920011a7d400021812a4dfd3 (.node .nil
  0x680c0030000685da0020011800400220001afa2182940dfab .nil))
  0x507b7c25c004c000424d70c3001200010cb2c28c00231c498166d7 (.node (.node .nil
  0x8009e0004d5b00020025dac4000a1403bd63ff .nil)
  0x900010009c000002300000041121063fe3d (.node .nil
  0x1000b400200128008000312162fdfd7 .nil))))
  0x10ba51581454f1ed42d800188530001c63627530e5d03a5409945480021d48d002325100050b212c0800cf01 (.node (.node (.node (.node .nil
  0x800980010012e25e0005409c0008144191e2ff .nil)
  0x200180004002e0008005a000001140040000800400201016309fdc (.node .nil
  0x12800400038008000610123dfb3f .nil))
  0x800900010011c00058f340f40005145005fe1f (.node (.node .nil
  0x80049000e9e4e000772980040020800800401a1061fd3c .nil)
  0x20001c00200128000004310d403ff57 (.node .nil
  0x741ca0020008c00200210003a0a1142981ffd1 .nil)))
  0x8004f00031b580020012c64e00150b04000618031163bf (.node (.node (.node .nil
  0x47e6ee0c800120009828b8220000800800401a1261bdf8 .nil)
  0x554700010009a00200114000b9f200016063189d04dfc7 (.node .nil
  0x1000a0000002300080003105101feb7 .nil))
  0x1761827022719f5e2c619f38f205d8680065bec00050d5444e151a0c3844e28b1886442270a8c62c66098a86600209c1400403814000ac0 (.node (.node .nil
  0x14000400068008000411129cdfef .nil)
  0x1bfa9f948fcddaa8000b93cc001d4889fc6000080093fa0221061fcb8 (.node .nil
  0x7c1d000098794001eff200040043141101fec7 .nil)))))
  0x6ec9bb026d8f85a00226ca49ae4d5406e49a67268933cc3e121c900024cd100049960341044dc2a (.node (.node (.node (.node (.node .nil
  0x10009c004000280000041105403ff5d .nil)
  0x2000200040002800400231250adfed7 (.node .nil
  0x8004df398004fe7100094001e6f18003cda1189403df55 .nil))
  0x77ae7f839fc77ad24dbdb58f6b7b4ac000f6750009ec68248bd94e0027b19877a41f200009161300442c22d (.node (.node .nil
  0x20003800200148008000610291bbdbf .nil)
  0x2c9380008f26d000321502c70001c88e0022800590231c2880de57 (.node .nil
  0x1adb75de58414eb80057ff6724c000b0010a85000215089cae0020c870002026046126f8 .nil)))
  0x4bab937000850aa141a5d5200213e9c0042793000026e0245215b93e (.node (.node (.node .nil
  0x4b0010000e00100098002001280000043106001f717 .nil)
  0x49837a60c002b0bf80094000542a43b20004276c00461c011570bf (.node .nil
  0xd3d8000800200088001ea108001b7201629c1ffe8 .nil))
  0x24c4005016519f5c93f498b661a0004a4c40045484cc2462ca9828a602000099f400402812209dd0 (.node (.node .nil
  0x120a61025414b400366f40c8d0525000a1ac80026d08c003d8710002caa1242980dec1 .nil)
  0xd1d800180010012f44200048004004616006be5bf (.node .nil
  0x5ded8000ae56f000dd05972b0011ee720022e67400441c14026f4f .nil))))
  0x800500010009a9f50002000400229b2400231810acded7 (.node (.node (.node (.node .nil
  0x462c000cdb68000fb7100088004002080020f20184a91ef78 .nil)
  0x800a000100134004001280013863141104dfd7 (.node .nil
  0x731700010009a3150001f30e0012800330a318ac00df57 .nil))
  0x163d2001001200020023bb1c0005145005fc5f (.node (.node .nil
  0x138004000500080000102199bbfe .nil)
  0x2000300040003800800011208e9ef7d (.node .nil
  0x2c9380008f26d0008afd0002d7894004bf71800058e21c2980ded3 .nil)))
  0x1000b8000002500080009125245b9ff (.node (.node (.node .nil
  0x8009dc4d0002400197b100040040145045bdfa .nil)
  0x1000c0000002680080005102900dfdf (.node .nil
  0x604a80007ae4beb70008c0030971000205a0186981fed2 .nil))
  0xa968000e00100110002002180006aa2149c01ff63 (.node (.node .nil
  0x8009a002000940040011f8240002161627dfd3 .nil)
  0x9600000120002001300080004122443f6af .nil)))))
  0x816700010adde002059b81660026800856ec15a800162ab159a455a2ab40ac455e71558ab4a2ad1558c28a2a908a9c28a04000000454 (.node (.node (.node (.node (.node (.node .nil
  0x4144002c000412d6002001200040021000625e1184991e6f9 .nil)
  0xa790014142200269b340006001211caa0900090ffa00219b0c0042201204df83 (.node .nil
  0x10c002001100080001125663fff1 .nil))
  0xd8b225a8004e934800481281eb912ce445000080043c108f0489602220e1f878 (.node (.node .nil
  0x72cd20020009e88e00010008002116a8e1fd79 .nil)
  0x8004f61d8005600200128000c6d4afbc002618031171bf (.node .nil
  0x8009a00100114001ed92000388a3141503dfc7 .nil)))
  0x16af0001000920015aaa00029a3280080043189904fcd7 (.node (.node (.node .nil
  0x50257c0b4002c00140950000de09777e0011800212621c49816ed3 .nil)
  0x124002001400080003101905fcf7 (.node .nil
  0x12800400048004002612206ff9bf .nil))
  0x8009e0010012c00127f50000a5e614644373bf (.node (.node .nil
  0x5934002c000592d600200120001d81275fc0023190981e6e7 .nil)
  0x1c7ab000694d4e71000a4000e6f4000800461a206ff0bf (.node .nil
  0x1f0d8000aec2ef8580012001f1a90004b911709c00401c5214bdea .nil))))
  0x49a380008492d001269520014d2a00049a32800932631c9904dcd7 (.node (.node (.node (.node .nil
  0x4e8178009d0acdad8001720300024004bc90af7c00201c404165fc .nil)
  0x30b60023800b0c25000617c8001c218c00185d1000307211c5403ff41 (.node .nil
  0xc8d8000d8c100010001a97180040042161245ffa3 .nil))
  0x141edf0d3000b00006294800a1a288498004e32d0011800432d2b25619e32048016c17 (.node (.node .nil
  0x783a8cbabaa00050002b369a91800075430008800153909dd68a60202181b9f0 .nil)
  0x67e965dcb87000b400459752a7c004900131aced4b000142da002080082da0241001995c (.node .nil
  0x114000002200000043102981ffc7 .nil)))
  0x68e0026b344000a000333d0ccd0009d9960022800599231ca401da57 (.node (.node (.node .nil
  0x4bf70000aefda0005dda0004002280072a63181502ded7 .nil)
  0xc9fb800393d4800b27685a58004e0005a09567e0011800326e21c1005bc53 (.node .nil
  0x1000a4000002300000040105215fdbe .nil))
  0x10285d8bceaa73f74259762c8d200056000a64a8eaabb111cfc004022046523fa (.node (.node .nil
  0x77860001001140020021800177e2141502ffd3 .nil)
  0x800100008005400000124002001300040024101340f9af .nil))))
  0xd4a6ab804ac226d34e9a6d06a93539cd4a6a329a84d3e434e9a6c669934b88d2a69309a440000481400de40 (.node (.node (.node (.node (.node .nil
  0x42fd05fb0001c002002280040043145403fe57 .nil)
  0xbd6800200027cab99d274748008f8a8001240cf79300090f8a00208008f8a0241040bc6c (.node .nil
  0x2000140020011800800021252a5ffd3 .nil))
  0x10dc9bb020d933da89d263a47e642540bc49e6721b9094800121f8899e2f10a27487202c1040dc68 (.node (.node .nil
  0x5a2b7800a75ee00173759cdb0002e188002152fc00201e046527fa .nil)
  0x10005b997000280040013b32c000514a401db5f (.node .nil
  0x20002400200130008000210a913fdbb .nil)))
  0x800a000100134004001280017f23152980dfd7 (.node (.node (.node .nil
  0x200024004000080040020115041fdfc .nil)
  0xabd001411c77c968001432755c8000c0024ef953be0021a36c0022201224df13 (.node .nil
  0x12c00000240004002612246bf6bf .nil))
  0x1000c00020016800000451012bcdfdf (.node (.node .nil
  0x76ce00003c9a0002002280040043142980fed7 .nil)
  0x100058002000ac001a73500009ee7144443e37f (.node .nil
  0x80099ecb0002c0020023ecec0005154403e75f .nil))))
  0xe7a39e015d268b442e001400001a27268a744a191000911ce4d11854c0042241084de43 (.node (.node (.node (.node .nil
  0x11c3000280045d34000370a58ea8004658784b88001251080060d60206181fad0 .nil)
  0x200038002001500000047105645bb7f (.node .nil
  0x6592e00067059e950002738e001080080040195041adfc .nil))
  0x221ebc002501646b400290013a0d00002ca889f20020c6a400402050416cf8 (.node (.node .nil
  0x8004e000d5fd27e300018001d3d0f53c0020182929bdbc .nil)
  0x20003000200158000004a12046be3ff (.node .nil
  0x1340000023800000451312bddf5f .nil)))
  0x80048000b82ce00200118002e091000800411a1063fe39 (.node (.node (.node .nil
  0x4004f00080098002000a00005231000400411454136ef9 .nil)
  0x1000bc00400060008000b10444367ff (.node .nil
  0x231600150008c8288ea8000f191000880026450800760e01c6091fa78 .nil))
  0xad3800a0002ad4bc0015ad70006b56c000d6ad35a90011eb4e0022d69c00441c10002d4f (.node (.node .nil
  0x8008fe33000180020022f8bc000316122dff17 .nil)
  0xd6b80020ff900033416001510c400462378004840bcf988003ad5080074160240140eba8 .nil))))))
  0x3f09ec00041d5704f42c6d000874d4199082a42ee1d1403442be60b185dca01f09e9027a1631854c2c623410049883 (.node (.node (.node (.node (.node (.node (.node .nil
  0x205a00160002056b00140950000d76975d20011800226221c4981e6d3 .nil)
  0x6c1e8000d88c80020010c002c8d10002c861182981fee1 (.node .nil
  0x622aec15800520005ed9b296000080052ee0185211bdbc .nil))
  0x1d9a00060001b2a97658004e4030009880600210009b1a11e0861ed39 (.node (.node .nil
  0x1000b400200128008000312aaaddfd7 .nil)
  0x131abb0562d94a4bc0008000a57cc000cb391842000080054620205011bcac (.node .nil
  0x70b70000aefda00200114000bbb2000266e3181502dfc7 .nil)))
  0x800500010009aa7f0001c004002280042d64181804df4f (.node (.node (.node .nil
  0x8da800190430000c004001100040041144981eff1 .nil)
  0x31a6e000e345297d00020002977380071266185015bc3f (.node .nil
  0x1000b000400058000004812046fe6ff .nil))
  0x506f7c334002c00141bd10930001c00232d2b25400431c48816e57 (.node (.node .nil
  0x8008c0010011000200218002c562142901ffa3 .nil)
  0x12800400048004002612206bf9bf (.node .nil
  0xf838000e0003e89400200220003c463141001ff47 .nil))))
  0x931497c0d8e6c5706548fed3629b0d2376344988fe91929a251e2445491fc66c34978925a000099f432a03812009d80 (.node (.node (.node (.node .nil
  0x22bec8528005600200128001b554c09c0026184311e1bf .nil)
  0x86e5978253c84ae2cb90dda69b339a4ce692b39095226521b90948000c0f889aa6730a24cf8a02c10009d48 (.node .nil
  0x1000b4002001280000043101905dfd7 .nil))
  0x34eca4ef00114b5852b0002ca8a002480098fa8293af7cebcd5fe94a47083180020fe12840036455 (.node (.node .nil
  0x8004e000563d27e100008001517080080040182991bdf8 .nil)
  0x508d70007382cce4800179c50002738e0020c23400401d4041a5fc (.node .nil
  0x2000280000020800400201021a9fbfc .nil)))
  0x8c5301648afde32d430b46560016000864a81628004e32364594000c8722fb463632808804e47 (.node (.node (.node .nil
  0x24a3c0004ce56800384a89958000ef79675940013472000663e3201402de47 .nil)
  0x800a000100114001925200031f23141904ffc7 (.node .nil
  0x502778003d66cda2800970c300128eac0013ec9c00061c4211633f .nil))
  0x8004ea448005400200124eea00130008004418211bb9af (.node (.node .nil
  0x1000bc002001600080001120bb96ffd .nil)
  0x8002c0003a55600074aa000400108001b3601609e9e6fc .nil))))
  0x450379764afec000175d65d500028ab25d340000ba252e7800465812998800450308004a2202c418162d0 (.node (.node (.node (.node (.node .nil
  0x13000200158008000a114391e3ff .nil)
  0x1343bb0c2ec37456ccf400090014c9cb2f5bb09264a00214f140020201214ddca (.node .nil
  0x108004000080080000129661fff8 .nil))
  0x1f6adfd637edf66b1e3bebd00027d899f5afaf1375df5a1260463e6b9 (.node (.node .nil
  0x280004002e0010001400000124002001280000044102182b9cf .nil)
  0x800a0001001340040012800194e314a900dfd7 (.node .nil
  0x4dd978009bb2e000f90d8001a6fa192c00216f0000201e14652efa .nil)))
  0x5e7af3600025e5bd79abbf68009796c5d980016bbb5e49d78e0012800178a32404024757 (.node (.node (.node .nil
  0x5be566f44004b000ef3d400094b9c0030e50ef5400001d4441e37c .nil)
  0x200038002001500000047121665bb7f (.node .nil
  0x124000002380040026125245fd3f .nil))
  0x24a3c000488b680026d680014da4a0009b390005337180026562201502dec3 (.node (.node .nil
  0x8009e00062ab000200258c9c0006140b1167bf .nil)
  0x1000c0002001680080007101044df7f (.node .nil
  0x200034000002600040027101443cf7f .nil))))
  0x128002001380000044105295fb6f (.node (.node (.node (.node .nil
  0x8009e00100130000bb91000400411454436ff9 .nil)
  0x800500010009a0004d39c0026cb29b24002418129cdf4f (.node .nil
  0x20002800200138008000510e403fb5f .nil))
  0x2d995f580022d8acb5e002545bc00272d18000c5074ba8800510d08008a0e0244211e338 (.node (.node .nil
  0x140002001280000044101100ffcf .nil)
  0x4c0000009600200018004000200000042120a45e7ab (.node .nil
  0x80050000d565a00200118004002280057124182900df8f .nil)))
  0x6ca800a00006d7b5b5a000636ac00071cb908ccd9521190004d7f1000872e1240840cf29 (.node (.node (.node .nil
  0x38aa0028000b8aade2c800513a50001b8aa0022f15c00431c242ade97 .nil)
  0x1000bc00400060008000b12046367ff (.node .nil
  0x7afd2002000a0001bab36e940003145901fcb7 .nil))
  0x800a00010011400156b20002ad23142900ffc7 (.node (.node .nil
  0x3c3e9000b115000097698001e15200080043181101fca7 .nil)
  0x4e65800078c8800400108f1c0000161661eff8 .nil)))))
  0xf64004c0010f6563df1eea87a23db480087b281eb8f54e3d31e8987723d110ee479e0320061e03a (.node (.node (.node (.node (.node (.node .nil
  0x20d600060004c2a800048e4b04b0008c00307b1000205611c4981eed1 .nil)
  0x8008e00100116dbe00025b740001162a99ff4d (.node .nil
  0x1c46c00048d56e2140009000b405187f0001c0058752800b0de3209002dc57 .nil))
  0x1e5e000836f5b66c00111bd6d77527a800446f4368c00462338004846552789aeedb308009b460280140e2a8 (.node (.node .nil
  0xe5e8000e000a2c94002002200028d6314a801ff47 .nil)
  0xd29740bc004bdf7000b042c9c680016bd1000272f6bc90af7c004020404125fc (.node .nil
  0x280004002f00080058001000900000021800000411054026fe5 .nil)))
  0x44d16abfc000857e8004aafb000100044d11873c00221e1085dec3 (.node (.node (.node .nil
  0x36720005800b2eead7f80090002cbb98001b0d2ebf400231c4101f297 .nil)
  0x55230000acc5a002001140009892000138a3181104dfc7 (.node .nil
  0x34d6c78c8005200200121c960010800800401a1061ecfc .nil))
  0x117200280b2915ae26db93da000480aa5b6001499fc326896c8008a18d96b8d20b2d514b4c2be030102498d2 (.node (.node .nil
  0x1899c20de7936b224000c000b2151d850001c88f11f280099023200880ce57 .nil)
  0x1cb600060008004a00100092001d249c0040023000800401a006de93e (.node .nil
  0x1000a000400038008000310d403fe77 .nil))))
  0x4b1962600000b7b8b127c5680053969000a66509c54de9c37e9172800887242410049c4f (.node (.node (.node (.node .nil
  0x2222c8bf80012000cb49c00307d0c1f40020185211ed7c .nil)
  0x16285cd51481b59d29654800ab6a8001240ce4794b1912c6002080092c602610419c6c (.node .nil
  0x65b5996b00024004001080080020145211edfc .nil))
  0x111b0002c0051195445e06695adc454f113888997270a50c43e0660244211f13c (.node (.node .nil
  0x140002001280000044102900ffcf .nil)
  0x4d5b78009786e000b56d8d5f000273ca0020af0c00401e50412dfc (.node .nil
  0x1340000025000400271212bddb7f .nil)))
  0x20c1b6c03ec53173484004d0fb347583674d82c004d1f5347558893650db4e36b000146ce1f6087d86ce0310000815c (.node (.node (.node .nil
  0x70ed0000e1b90004001180040042141503fee3 .nil)
  0x5b3800140020009c00400128003282314d405fb57 (.node .nil
  0x108004000080080000105611fff8 .nil))
  0x6778f15e765703b29f2e035d3d40049000d3dce002a7a9881e29d152fc81e12a00636539 (.node (.node .nil
  0x200024000002100040020125065fdfa .nil)
  0xf8100041f0200060001f0ea000800900010011c004001300080024140442ea2f .nil))))
  0x1e1cf1302d20d65e09e238b869e35960d6469eb3c68d65478d3c59cf0e78929e1cf0a43898d44627c02d88e9234f09cbc69e03c04002340 (.node (.node (.node (.node (.node .nil
  0x30ed643ac000b001675d10e70011f6760022800b67631d4403e657 .nil)
  0x4b9d75f4c0029be8800100014af9d7220020a54400401c5011bc7c (.node .nil
  0x124002001400080003101105fcf7 .nil))
  0x20003000200158000004a124463e3ff (.node (.node .nil
  0x8009e0010012c0013a7500029ce616246b73bf .nil)
  0x8009c0005d79c004001080080020161461bf7c (.node .nil
  0x8004f00100099ced0002c00229d1000800411a046367f9 .nil)))
  0x800500010009a00033998004002280057ce4181100df8f (.node (.node (.node .nil
  0x4c45200100120cea000180017d22141101fcf3 .nil)
  0x110002001180000042101105ffe3 (.node .nil
  0x100058000d75ac0040014000225e2144991e6fb .nil))
  0x6b63ed795887dae912241d94057d3ae8069f94929cdda8225d004c562373887da562092a53f603e006124b8 (.node (.node .nil
  0x800900010011c000d8b1f6f400011628e9fe75 .nil)
  0x273fc220200168009d5ac20b8005600020fa8004e7f38001dd61200442c37d (.node .nil
  0x1000b80040001000400201229e1bffa .nil))))
  0x4a918000949ed00029a4c1b900114002989200002ca31c1104df87 (.node (.node (.node (.node .nil
  0x6e5c000c8f1800545e90001c0026410800762a0184099eb7c .nil)
  0x8009a000c5e9f17e00030004004414121ddf2f (.node .nil
  0x200040000002300040024101944ffaf .nil))
  0x8dc800191e300028002002080040040144199ebfc (.node (.node .nil
  0x5d5b8000acb6f000f56db870000b000587238002be251c0abc4f5f .nil)
  0x2ded637ac000b001378d00007d89c004de310009c3a11e0463e679 (.node .nil
  0x70eca000ef09000200218003bbe2141503ffc3 .nil)))
  0x2727b098a00158001c9aa1fb800523f36eaa1ba6e4b10eec0040260065e0fa (.node (.node (.node .nil
  0x1000b400000228008000410269bdfcf .nil)
  0x124002001400080003101101fcf7 (.node .nil
  0x12ad6000b7a27f678004a000f668c003bdf0ef6400001d5401ef54 .nil))
  0x1fac005054dbb95c002673a83d67474acdcfda73a08008a7eb001103d6ce30d6943d60281000b94c (.node (.node .nil
  0x14000400068008000410961edfef .nil)
  0x200024000002100040020105045fdfa .nil)))))))

set_option maxRecDepth 100000 in
noncomputable def cN0011 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x603ac80d8001600075f880040020c0540000184441e7f8 .nil)
  0x2c476216587ec3abb0dd42d16190011ac2f6151584ec221240911e6b9 (.node .nil
  0x8004d0006075000198794000d47200070363181101dec7 .nil))
  0x275bb1d6a00158001d66a24e80052002200a1d624f70b9fc0040204041e0fc (.node (.node .nil
  0x800500010009b41b000200040022d054002318acacded7 .nil)
  0x511570003052a60f800520009ca984fa000080052f201c5211b9bc (.node .nil
  0x8009c000e0b8bda6000080080020161661bff8 .nil)))
  0x2516c0000aef42bb4002700128b4a0024ce90004add180015d62201004fe43 (.node (.node (.node .nil
  0x124002001400000042105911fcfb .nil)
  0x157a0028000b182d5048000d8c100114d920021a7d400221c1224df93 (.node .nil
  0xd688000e00100119b1a000200033ea2162841ff2b .nil))
  0x4894c3ef30ec855922f30dacc2e61541824c3a600048acb21d0008cc1a609143f4c1213049016691 (.node (.node .nil
  0x588c002c000587560020012000400210006c221180991e6f9 .nil)
  0x4b00000092001000a0002001300000042122061f4bb (.node .nil
  0x3e0700009f350000f0598003f01280080043181100fe97 .nil))))
  0x23851cf00002395c8e3470b40028df48008d86746e8008c0020be951b600222364000328120c9d07 (.node (.node (.node (.node .nil
  0x80049000c454e00088898004002080080040185211fd3c .nil)
  0x604e08f9993bb0220006e03c00090015f7c89115ed8b01a0000a3e400402412109de8 (.node .nil
  0x20001400400020008000312528dffc7 .nil))
  0x28e8005800028dae0765154419c0007000987cb0490010c00457510008aea1244881e651 (.node (.node .nil
  0x200028004000100040020102191fbfa .nil)
  0x1000c0002001680080007119c44df7f (.node .nil
  0x558171f8c002a00055f53d1f00018001d130d20400201c2129b9bc .nil)))
  0x298978de52f5e0b18fe001580018faa0011494e52100094000c7b180018f212444036355 (.node (.node (.node .nil
  0x9ada52609493e3b66d60023bab59d650012ef480009998c001c1d100026421241402df41 .nil)
  0x158fc0004b1568002d429000e48d000258a9445616b1800161a2201904dcd3 (.node .nil
  0x8da8000feaf0000c004001100040041146881ff71 .nil))
  0xa2d8000e00100110002002180028b2214a801ff63 (.node (.node .nil
  0x7354dee580016001ee4a800400238002e3651b02bdd35f .nil)
  0x130002001080080000121661effc (.node .nil
  0x130002001380080004121443ef6f .nil)))))
  0x849ef000158d824f0012cac255f50000aba92ad8009055912b980005572955400232841056097 (.node (.node (.node (.node (.node .nil
  0x44f779924002c85980096000d8ea800053d38000a7661c4443633f .nil)
  0x80048ba68000a0016fe8ee7e00115cc400011a1423fed1 (.node .nil
  0x4e85779dc000d7cb80092001c109e3c20020be5c00401c10419d7c .nil))
  0xde57cbc0002f956924400470003e4cc00275690002f770bdb40000201440df2c (.node (.node .nil
  0x8004ea4480054001a4da4eea0013525c0002182113b9bb .nil)
  0x800500010009b985000298ee0013b284000518a400db5f (.node .nil
  0x726d2002000a000044b1f25400021620e5fcf3 .nil)))
  0x158fc046ea496800174e9000ae950b0d0001d62e237280096263201804dc57 (.node (.node (.node .nil
  0x329d64a6c000bde780052002846a252a0020c23400401d4041e4fc .nil)
  0x200040004000380040024109c44ff6f (.node .nil
  0xf50800143d7000100040011000400401621c1fbea .nil))
  0x8910014126a8916ccc400080004b9ce0029979665a000223ac002320140ede47 (.node (.node .nil
  0x432d99e1665432b6cbe00240006cba7436d9fca865001110d2d8b1d9840001242888de45 .nil)
  0x3a8c000c74a8005440b00018003a6d0800800401a0169ebbc (.node .nil
  0x686c000c6c98004cecb00010004002100075a211a0941efa9 .nil))))
  0x200038002001500000046121465bbbf (.node (.node (.node (.node .nil
  0x8009e002000b0002002100040041144b916ff9 .nil)
  0x514580003162e8a28009a001c57a53860023e2b400051c10049d5f (.node .nil
  0x8009b98b0001c0040012800332e314ac01df57 .nil))
  0x4004f000800960010012800052f394bc0000146441737e (.node (.node .nil
  0x6a32eac7800147b700008001575080080040182191bbf8 .nil)
  0x1000c0000002680000044101940dfef (.node .nil
  0x2000200000021800800021228e5fef3 .nil)))
  0xd79000c0000d7768001aeac6b8800560020e099ae600220005ae221c0944c7ab (.node (.node (.node .nil
  0x108004000080080000121661fff8 .nil)
  0x573ae00062554b8f000a571a000400013020185015b8fe (.node .nil
  0x6e1c002a8dd8000fb970000800064508007d5e0186091fb78 .nil))
  0x2a9f038a9e3dd54d00032a9600050006a8a5a90800875413c98800353b08008f1e0280180abd0 (.node (.node .nil
  0x500000008e00100094002001080080000101610ff5c .nil)
  0x12c000002500000046122463f3bf .nil)))))
  0x34b1a4c000433f78d1c68ad1a1800583410002862a3394800867e819e8008e33b19c9866e33528ccc66232c80004817 (.node (.node (.node (.node (.node (.node .nil
  0x8009000082a9a08e000180036122145101feb3 .nil)
  0x42ec9ae10253d2b6d6600038afc4ea6191d8a4a0026429000366b18002d862242800df03 (.node .nil
  0x120000002200040023105503fee7 .nil))
  0x112c000c0003c452002000a08960002000800221600c5eceb (.node (.node .nil
  0x20001c00200120000004310a801ff67 .nil)
  0x65dd200100120001975280080023145101fcd7 (.node .nil
  0x800a0001001340020022f15c00031426aadfd7 .nil)))
  0x2dcc000a0010009225d000a16e20013adbc000318d005f877 (.node (.node (.node .nil
  0x1b0b000a80045d346e140007de48000719100108003bc7080076160206081fa70 .nil)
  0x800500009d1da0007f5a149a0013800498e4181044de6f (.node .nil
  0x1000a400000238008000612206ffd3f .nil))
  0x4a85929f00024004001080080020155211edfc (.node (.node .nil
  0x800500010009bd8d000200040022f62c00231828acded7 .nil)
  0x1cc6c00080096d730001c004001300040042160865e73b (.node .nil
  0x80091f130001f09a000180038822145403fe73 .nil))))
  0xa8a39e01cd00134000157526dc0008000854ce1514d7943120022201c002324108cda47 (.node (.node (.node (.node .nil
  0x800980010012e2ba0005000204e2144391e3fb .nil)
  0x162260d09bdbb40043634621c00474aae1eca0024a78c0038850e20c0000249400de54 (.node .nil
  0x4eaf78009772e000e56d80006389c0050b30c21400201c54412f7c .nil))
  0x8009e0005c5b00020025c3dc000a14439563ff (.node (.node .nil
  0x800a000100118002002280040044142900ff8f .nil)
  0x8009c000cf3ab3c6000080040040165441bbfc (.node .nil
  0x1000bc00000260000004b100b9d67ff .nil)))
  0x674b3ae00023e3b99dabaf3b3a59d65674aefc80006738c004ce509f1c0020241400bf44 (.node (.node (.node .nil
  0x6dac002d000708ce001db590004002170c40021181613df69 .nil)
  0x8004a000289d2b5b000a00022373288c0003185105f8b7 (.node .nil
  0x4e8378005d8ac7c880052000dad9c0050b30aee400401c50416d7c .nil))
  0x1a9d1ae035b11fbc13c34d7336c47ec11fb36d60023e5a86a27474a9c0eba73ad8008a75b001103d67c908d343d60340000214c (.node (.node .nil
  0x3bd280004da4a000eea9000400218002e7a2181503fec3 .nil)
  0x4d0008005400000124002001300040024121341d9af .nil))))
  0x71e5c9803b018af1631a55c0ec230b400266f60000e16a384800520c51c7a071e44e283145c642270e3c62c61c788e0e00209c142be040100008c0 (.node (.node (.node (.node (.node .nil
  0x4c595000367298528009000162c98001b372ec8c00231c5101f897 .nil)
  0x539a39e0000be3b93cb7c568006f8690011ff4e9a90011800417d2df04004424121c9d0f (.node .nil
  0x4985c001001252ee000400031266145015bcbf .nil))
  0x1bb56fc15bee376bfbd5b680dcbc9ce4d152c99c6e4c72000041e2281044de2b (.node (.node .nil
  0x8004e00053354a97000a40014d33800166601a1065b97e .nil)
  0x8009e00100130000bab3800333a11614636f7d (.node .nil
  0x8009c000e6ea8000bb1100040040161465bbfa .nil)))
  0x200020002001300000044105015feaf (.node (.node (.node .nil
  0x18a7727b80017fb5700c00291f9d315000096b8c0052d516ffc2be0261065b8f2 .nil)
  0x8005081e8005a001754a00040023800098e6181044de3f (.node .nil
  0x3d5600063b64002a2188000e40d00008003a3f08009b1201e00e1eb78 .nil))
  0x4f360002993be7960006800667ec993800900029e49122252314c9c00412014124ee9 (.node (.node .nil
  0x20001c0040001000400211028a1ff79 .nil)
  0xd3d80018e950000800200208001b2601609e1eff8 (.node .nil
  0x1000b4002001280000043101503dfd7 .nil))))
  0x8004f4c580056002001280001794a76c002618031571bf (.node (.node (.node (.node .nil
  0x508966e54002b0006e4d400173f9e2020002800371a11c4403e35d .nil)
  0x2523b945e0006800704ea00162f520024b998002979200052f221c121599ab (.node .nil
  0x10009c004000280000041115403ff5d .nil))
  0x239e00050000ba658dd800471b9001080011cd0800639601c6181fbd0 (.node (.node .nil
  0x8009e0000a6b00020025f564000a14039d63ff .nil)
  0x130000002400080002121467eefb (.node .nil
  0x80091ddb0001c001dd7280080023141403fe57 .nil)))
  0x1c5ee0350009c5a9715b8a4ee2100119c22e2713845b1a0262061f93a (.node (.node (.node .nil
  0x12800000240004002612246bfabf .nil)
  0x8009c000c15b0004001080080020145611affc (.node .nil
  0x1a76c0010008fec700094001ec3180037be1195403ef55 .nil))
  0x33a566b06839f1dc3593a3a4fab5bb39f14fa25ada9f348000ad88cf8a7cd09f1cf8a0281000bd44 (.node (.node .nil
  0x138004000480000040105255bdfe .nil)
  0x8009200100120000eb138001d8e0145045fc7e .nil))))))
  0x49624580924432e117886541eb10ca43f223b4091c2be70f58914a15f1219048223f188f44762341004b843 (.node (.node (.node (.node (.node (.node (.node .nil
  0x800980010012e07600056be40001144399e3fd .nil)
  0x1cea04e16651ceb6cf60006596d02680015964e39db2d96cb639d1d9e400012408a8ce55 (.node .nil
  0x79740007000e184a000f309000383118003cbe2185403ff43 .nil))
  0x800507638005a000263a4000415400080047181044dc7f (.node (.node .nil
  0x20004000400038004002410ac40ff6f .nil)
  0x118d5c000614a983e2d949b040008000b0acc00016f9186e000080043560245011b8ac (.node .nil
  0x7bc30000aefda00200114003953180017762181502dfd3 .nil)))
  0x41b56800165e9000acad00010da94000b1f2000950631c1905dcc7 (.node (.node (.node .nil
  0x417c000c000c10d104b0000c00311f100035de1184981eef1 .nil)
  0x1000518df0001c002002363740003141005fe37 (.node .nil
  0x8004c76f80056000d1b98002faf1000800411a0463e7b9 .nil))
  0x8dcb9aa30089452f538fea049e63538008c0e623dc46cb11b2cb8c49f081094b449e0345001f814 (.node (.node .nil
  0x8004fb0f80056c55000a00040023000189a218091176bb .nil)
  0x39bc000c000e9256000d23ab48a00048005d1a61a006fe1bf (.node .nil
  0x138004000480000040125255bdfe .nil))))
  0x49718000882ae4bf8005a00120aa837a002480092e271c1044997f (.node (.node (.node (.node .nil
  0x36ae000600036ae9000c37511370001c003135280080043184801ec57 .nil)
  0x2844c00038434000a00278008008a002844900038431000b06211c5402fe49 (.node .nil
  0x120004000180000042101105fef3 .nil))
  0x1984adaf001429d90b1196ac65b0b15000215e9856800505370011cada661342ac00032840016037 (.node (.node .nil
  0x551977434000a000742d35130000ea6e00111dd400401c2181b9f2 .nil)
  0x140002001280000043111502ffd7 (.node .nil
  0x8004e00074dcbcff0008c0040021000796a0182981bfd2 .nil)))
  0x800500008d15a000654a00040022800594e318a900ded7 (.node (.node (.node .nil
  0x10005a0020009df2e0002800385a1141403df5d .nil)
  0x500010001c001000a8000002380040025101614bb5f (.node .nil
  0x8004a00100090001cbb98001ead2ebec0023185101fa97 .nil))
  0x295e00080002972b000800920010011c004001300080024142042f52f (.node (.node .nil
  0x200040004000380040024101442ff6f .nil)
  0x76d80098000d4faf53a0005000486287958000846500088005a990800740202201c1e2e8 .nil))))
  0x457978004c62c2ff943d243d2ffa0a4e5c9393fc5c652d09724600030288bce54b094aca1e03450016c50 (.node (.node (.node (.node (.node .nil
  0x85495b5e00286bb251e32d58cb651ea8608009053300118001b312c28400232441016297 .nil)
  0x4db727b6f160014de26ed28bb38004a00226d8ef0ee4b15e140040261025dcd2 (.node .nil
  0x182780003d02e000da7d200200118002977200052ee2185214bdab .nil))
  0x9400200024002001300080004122043f9af (.node (.node .nil
  0x80010000000920000011c004000300040024102042fd2f .nil)
  0x330c000c000800920010012000198d28008002314c901ecd7 (.node .nil
  0xe5b8000fcb30001000400110004004116a8c1ff69 .nil)))
  0x200180004002f0000009a001000ac00400050008000510018053df (.node (.node (.node .nil
  0x6592cdf980017bcf000240040020c2340020194041e5fc .nil)
  0x157a0028238c004d0002824e0024d6954d60011aab400021c12a4df53 (.node .nil
  0x7a9c0010000dce59ea50002c0040023b8740024180442e76f .nil))
  0x34a5256f42c3a05d27f495b27160015ce0c00090004e04c0016348a7130b50ce1c004028404125b8 (.node (.node .nil
  0x261d8000aad6d00076ad000291a94004b89180026ee21c2900ded3 .nil)
  0x80050d398005a001cabb1d56000580080047180442c77f (.node .nil
  0x80091eb70000c002002100035e20146981fef2 .nil))))
  0x100060000527b4000a4d300040044141144dfaf (.node (.node (.node (.node .nil
  0x200028000002080040020106199fbfc .nil)
  0x8009e002000ac004001526ac00071402bd737f (.node .nil
  0x800a0002000b5a32000500080027159444db7f .nil))
  0x42a4a0ef2d989ed80022d8acb5e0025465c00272db8000c09d13d884f70c108008a2e02842116338 (.node (.node .nil
  0x4baf78009756e000d6ed82a300026b6e0020aeac00401e10612dfc .nil)
  0x2000100020011000000411229c1ffe9 (.node .nil
  0x120004000180000042102981fef3 .nil)))
  0x1ba200060005b9eb00037354dcb000a400040540009b9261e006be0bf (.node (.node (.node .nil
  0x8009f3c1000300040015800275ea16046f63ff .nil)
  0x1000bc0020016000000411054436ffd (.node .nil
  0x120004000180000042105901fef3 .nil))
  0xac9c0e2a79370006b225ac78008758b3c98800158d08004e2a0202980bfd0 (.node (.node .nil
  0xf1080012001001200017b5280080023149103fcd7 .nil)
  0x400480008008efa500018004001100040041162061fe39 .nil)))))
  0x7f6463611848beb1d38fb5445d1d3a48b642b411648ae622a800083b91fe887d23b908f0c74e03e0041e0a8 (.node (.node (.node (.node (.node (.node .nil
  0xd8d8001917b0001c004001100040041144a91ef79 .nil)
  0x100060000b81b400200260004004bb828001400100112e0a0001dc0c00011503c8c3e5 (.node .nil
  0x20002400200140008000310d103fcf7 .nil))
  0x200024004000080040020121261fdfc (.node (.node .nil
  0x68eb0a3b8000e002001140034732000397e318ac02ff47 .nil)
  0x108b27bbca5f0bf642f4002b00065fd40022e19ca760012800213632044036357 (.node .nil
  0x2000200040002800400231224abfed7 .nil)))
  0x8004e0010009428300024002973380002e60185215b97e (.node (.node (.node .nil
  0x8004a9418000e6410009a4ee000149d40020186011fb3a .nil)
  0x8009a002000971ee000229cc000316128ddfc7 (.node .nil
  0x200024004000080040020121061fdfc .nil))
  0xd1e9000cbbd000097490cea001180025da2181101fce3 (.node (.node .nil
  0x16d300142ccad876f65c000cb2d80090001b2c9db0f65b2d96db0e32008acce57 .nil)
  0x2d35b34d2001580034cea7be80052002770a1c96e1b0e8bc0040220061e0fc (.node .nil
  0x124000002400000047125045fc7f .nil))))
  0x8009e002000ac0040015276c000614031573bf (.node (.node (.node (.node .nil
  0x5af56000a2f6b83b80055045000180050271000a04e11c4311e3b9 .nil)
  0x8009c0004bba8004001480012e66145215b9bf (.node .nil
  0x120000002200040023105101fee7 .nil))
  0x181d86015b0a487a5974149d85a721eb0b4ac2d2cb8cb13081094b4b1202c5001ec54 (.node (.node .nil
  0xf5eb2f065feb55d577000aaa767a9338afa1651ebd4ec949bab98f9c67a51520e8ca02c2100bb82 .nil)
  0x33e2dcf78001600100118004001200033de2160945d7ab (.node .nil
  0x2c5280010008c001ed69000400218003af62182901fea3 .nil)))
  0xdb4802f1b09005c52f5f2b0d760015800055ea1888005241b180a17c25c3094952e2028404120fc (.node (.node (.node .nil
  0x10001800000124002001400080003100901ecf7 .nil)
  0x8009c00100128004001480032866165255b9bf (.node .nil
  0x1000bc002001600000042104b916ffb .nil))
  0x783400baa3e00065474002a000546d27950001c00351109dd50020200099a97c (.node (.node .nil
  0x259ac0004b35680015ca95348004e415c0a940038b12000139a3201004dd47 .nil)
  0x1000c0000002680000044101542dfef .nil))))
  0x9c1cb6013606ebce5e76170004e7ab39d9d95472f39ba4e6a761385a0fde609c1cb4a1360cb10e52278184e0e4623c20023103 (.node (.node (.node (.node (.node .nil
  0x8004f00009fd80020012d72a00151564000618431563bf .nil)
  0x2fdb0bf58001a00200112fd200115f9c0001189612dfe9 (.node .nil
  0x140002001280000044101904ffcf .nil))
  0x10005200100120000eb1100040040145045fcfa (.node (.node .nil
  0x8004f000dd0d8000e769c002bab1000800411a14636f79 .nil)
  0x8004f00100098cfb0002c0036c00b44c000018c44167fc (.node .nil
  0x4edf78009dcece7a8001600114e8a75e0020f3a400001e046167f8 .nil)))
  0x18be9000b175000062d94000c59200080043185101fcc7 (.node (.node (.node .nil
  0x8009c000e06ab816000480013ee0161265b9fe .nil)
  0xc8c800119170001511200020008002316508dfec7 (.node .nil
  0x13000200158008000a10439de3ff .nil))
  0x20002800400048004002612a06df9bf (.node (.node .nil
  0x10001a000001280020013800000441112c5db6f .nil)
  0x3512dd3d8004800200108001a870800340a01a29c1dfe8 (.node .nil
  0x8009a00100114001f1d20003df63141105dfc7 .nil))))
  0x10005c00100129552000480013ee7161265b97f (.node (.node (.node (.node .nil
  0x2ec566e7c000b75e800520007409c005a730babc00401c4041e57c .nil)
  0x200020002001300000042121065febb (.node .nil
  0xcfd8000e0020009800200210001b1a1162861ff39 .nil))
  0x449d794bc004c8a680056000901a80025c30949400001c444163fc (.node (.node .nil
  0x80050000f595bd630002c003d615000800471902bcd37f .nil)
  0x1f4ea00100092001714a1be60013000800421a2063f8bb (.node .nil
  0x80048efa8000a0017f98f07e001177cc00001a5425fed2 .nil)))
  0xe6b000307d600250009b0e900039a5000171e9c7d6002300087d601e006de83e (.node (.node (.node .nil
  0x8009fc850003000400158001752616046367bf .nil)
  0x1000c0000002680080005112980dfdf (.node .nil
  0x8004f000b7f580015d5a00040021000800411a14636ef9 .nil))
  0x200180004002f0000009a001000ac0040005000000441003dc53ef (.node (.node .nil
  0x5c9eef2180052002adba000342d1000937a01e1065bcfa .nil)
  0x1ae100041b7a00153b6c004679d80048e91cf988001ad508005b7a0202140fba8 .nil)))))))

noncomputable def cN001 : BT :=
  .node cN0010 0x2a215b800082aef0ae856da159000ac0041575055400080a6854ce1510a79429e14d2052c00232c008c5247 cN0011

noncomputable def cN00 : BT :=
  .node cN000 0x24411f004681f5a08b044b010e08558194106a0408195207f03ea00f6079381dc0ea603981c4806f036880d60690819c0ca0680040c028 cN001

set_option maxRecDepth 100000 in
noncomputable def cN0100 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x8004cd7380056000d72a80024e90c00c00001a4461e3fc .nil)
  0x55f382558004f000d7d5a956000b2be60023d7c400011c0ab84f7d (.node .nil
  0x222e0024c44400280012e74f8030000c0050870c21c00401c5001fc74 .nil))
  0x3a2c000c000b8a56000744a9b9600048005b9261a006be1bf (.node (.node .nil
  0x67890d5ec9621ab80029076724c00291e38a8d00029fe8898a0020c88137a02a10612cf8 .nil)
  0x280008000a001000120010009800200120000004310e000f9a7 (.node .nil
  0x111b7ed80b28cfae49aa235a67d489a12868f9299f603a447cc04472e74848bda200009b8c00202c14009ec0 .nil)))
  0x400300008005a0020002c000002380040026108e3cd73f (.node (.node (.node .nil
  0x69d9805e001300b00045ff417ed85e7241b0bca5237c88c0030c70c80400002454016e54 .nil)
  0xa07700054069558800900024de980009fb180067ee21e1065bcb3 (.node .nil
  0x36e5a002000900020021000340611629c1dfe9 .nil))
  0x1994a5af000981d85ff32ea48365ff4149c5c672ca8b8ca6592ca8cb1254b094acb1203050016c54 (.node (.node .nil
  0x1340000023800000451212bddf5f .nil)
  0x5d0d800076f9c000de3100040041161463ef79 (.node .nil
  0x8004d0007bf51efb0009c00400228004b1e4181005de4f .nil))))
  0xe78b66015d268b5092000403440026268a11ca189001104224d11854c0042241004de83 (.node (.node (.node (.node .nil
  0x11076000578282fd8008e0029a894004eaf180021c611c5403ee55 .nil)
  0x800500010009b2f3000200040022cbd4002318142eded7 (.node .nil
  0x200034004000500040027109445db7f .nil))
  0x10350002d65a251540cd6c685ae8008f0315b09800502f2a5d4a123244005f217 (.node (.node .nil
  0xcef6e4bd75aee7673d4002b00073e5400214e88e7e29f0f3bc000022046163f8 .nil)
  0x800a000100134004001280030e23149502dfd7 (.node .nil
  0x114002001180000042102981ffd3 .nil)))
  0x4bf57800589ac0012fb5631d0012861200040aec00261c011162bf (.node (.node (.node .nil
  0x8009dc170002781a000080040040161261bdfc .nil)
  0x55470000ac2da0005cfa0004002280053263189d04ded7 (.node .nil
  0x6c1c000c0010009104b0001c004002100075d61184891ee79 .nil))
  0x111b1a980cf0cfaf38b2235a001371b0cfabab4250cdb2519f148c86d76fd8c67c52310cf800412c14024ec1 (.node (.node .nil
  0x200180000004d000800580000012c000002200080001110bd8c7ed .nil)
  0xdc300140000f076bbd40007d09911c800222188000eff0800075e02028c0df68 (.node .nil
  0x1f45130f0001c002002200040043141001fe67 .nil)))))
  0x411259c00044c16822c000c25892fd400225ea49764b93913c8466208908c84112218896e4b5092cc9620380040c928 (.node (.node (.node (.node (.node .nil
  0x8009e00100130000bb93800216611454436f7d .nil)
  0x8000d001000180020001c004000280080001120889cf5d (.node .nil
  0x4d0980009a0ed000340518870001c005e69280070de31c9402de57 .nil))
  0x1ea60006920c0049000bd44e00123d99e8a00208009e8a01c1241dd3c (.node (.node .nil
  0x398e00087314000ee61800520020011b982001200080042182942bdab .nil)
  0x592300010009a2bf0001c88e001280019023182880df57 (.node .nil
  0x1000bc00200158000004612246377bf .nil)))
  0x1726e001000920014bb9c002b91300012fa0185215bd3e (.node (.node (.node .nil
  0x49f4a0020008c0020021000204a0146981ffd2 .nil)
  0x8004f4c680056002001282f20004276c002618011572bf (.node .nil
  0x6a24000a76d80008e9100088001a9908005b7201a21c1fbe8 .nil))
  0x96f1f9b800093154c2c00090001a0c60013408a5fa0000cbdd3ee0221261b9f0 (.node (.node .nil
  0x2000200040002000400231228cdfee7 .nil)
  0x200024004000080040020105041fdfc (.node .nil
  0x62d52001001200018e9280080023141105fcd7 .nil))))
  0x8009e002000ac004001527cc00071602bd737f (.node (.node (.node (.node .nil
  0x6c6c002c00041e570770001c004002100080041184a91e779 .nil)
  0x8004a000263d298b000a0002a493260c0003181105f8b7 (.node .nil
  0x800a0001001358ee0003e61c000514ac00df5f .nil))
  0x8004f2c380059141000280040020800628601843996bfc (.node (.node .nil
  0x3a6a00080009adeee99800494f100108001d2d080068be01c29c0bfe8 .nil)
  0x134004000380000044122841df6f (.node .nil
  0x2c9380008f26d1638001800115fa000511f280097ee31c0980ced7 .nil)))
  0x8009ed53000300040015800179ea16444363ff (.node (.node (.node .nil
  0x4c7378009772e000b1cd8000638ab2fa0020aee400401c54412bfc .nil)
  0x1c3a5fe01bd20ab970e0016800884aa4c8800920021c39c272002080082720241040997c (.node .nil
  0x370600050008ba688ea8000658700108001bc7080060be01c6181faf0 .nil))
  0x54ae0001001140020021800062e2149d00ffd3 (.node (.node .nil
  0x8004dbc480051bff000940040021de1c00021a1427ded3 .nil)
  0x6f1baf600027cab4002f9366b04000b7bcbafce00220b90003ab30eab40000240440c76c .nil)))))
  0x9940770001005de149149b80761dd68a6c002b14c8a5d42950eda408613340a4c522713d8a3cc139021940861331800051a04800041016 (.node (.node (.node (.node (.node (.node .nil
  0x8004c000c5ed7077000280040021000604e1184391e3f9 .nil)
  0x371d077028e8435b695b4ea2d1283d3b71d0765b3dda6c96754198ed3232b120f6d2e1442880de41 (.node .nil
  0x800a000100114004001260ec0002145616ffcb .nil))
  0x1b1600250005d26900010250e910011c0023c108009b1601e20e9f87c (.node (.node .nil
  0x14000200128000004410a980ffcf .nil)
  0x118002001200000043101101ffa7 (.node .nil
  0x1000b4002001280000044101503dfcf .nil)))
  0xb4f4800569a85308000e0015a5914ba0021800545a21c1005fc63 (.node (.node (.node .nil
  0x900010009c002001300080005106801fe1f .nil)
  0xb652a4700020002002300024c24145015fcaf (.node .nil
  0x738800180010012c001e9d50001d1a616046fe3bf .nil))
  0x1000551e50001cc82000100080020146091fb7a (.node (.node .nil
  0x800980010012fafe000530fc0008150191e2ff .nil)
  0x34a200060005cb6b000693d4e7100124000e3938009d1a61e006fe13f (.node .nil
  0x8004e00100090000f218c00400216ffc00201a1465bef2 .nil))))
  0x4b1962600004cfb8abe99d680053369000a66509870011c82a55f2800887232410049c57 (.node (.node (.node (.node .nil
  0x124002001380080005105005fd5f .nil)
  0x943001412760024250f09e549f8008893b8008d26a0011615c0001205402fec1 (.node .nil
  0x138002001480000046125255bdbf .nil))
  0x2864bc0050c96431c000b000c2f505fb5e49d792c1b2800979a32044036657 (.node (.node .nil
  0x2a98bab360006743c000aa908000754100088003d0b0800aa620200181abf0 .nil)
  0x52c770003386acdd800520006959da3600108005a3601d5041b97c (.node .nil
  0x8004e0007bad3d4300013a820011000800401a29c1bdea .nil)))
  0x3306000065fa000200228004004314a900fed7 (.node (.node (.node .nil
  0x25e0c0bf6bbf6800577a89a48004eead9a894004ead1800268e1201402de55 .nil)
  0x327b00002d0d0001c9c940040021800133a2181104fed3 (.node .nil
  0x128004000380080006105211fb3f .nil))
  0x8143755e75539fb80054c561d3c002b000531d474900024eaa19311cfc326026006521fa (.node (.node .nil
  0x8006000200014002001200080002101616ffcb .nil)
  0x124000002380040026105245fd3f .nil))))
  0xd0a00280b28cfae0011a15a000344a8d0e00049a1400450c69a0c62ca34088cfe000099f431a02c122099d0 (.node (.node (.node (.node (.node .nil
  0x8004f8528005600200128001b334c254002618431171bf .nil)
  0x21f2b975ee09491e575e80004ffce000bc9987ca00208009c660221061bc3c (.node .nil
  0x200018000002180040022125265ffb3 .nil))
  0x1c9ec7328005200272ea0004e4b1376400401e1065ecfa (.node (.node .nil
  0x8004e00072855cd9000240014d31000432601a1065b9fa .nil)
  0xcca800140020009c0040012800193a314e401fb57 (.node .nil
  0x7b940010e61800120010011800400120004004214a942fdab .nil)))
  0x2196c05922bf780097e6d1638005800215fa000432d2afb57ee32009804ed7 (.node (.node (.node .nil
  0x80049000cb24f2c700014004002080080040195001fd5c .nil)
  0x400080008000e000800540010009800200128008000310562cbb97 (.node .nil
  0x8008fac3000100020020f78c0000161441ff6c .nil))
  0x139b0014127f2f76ce6c004597ace6472f30010a72e000099f40000201620dfd0 (.node (.node .nil
  0x1000b4002001280000044122901dfcf .nil)
  0x1000520007429c004001080040040145041fd7c (.node .nil
  0x80099ec70002c00108d380036761154443e77d .nil))))
  0x64c2db00b888a5c16d0f5b42d67c55050c2e29534864ce13951594004133200014ce32810049947 (.node (.node (.node (.node .nil
  0x13a030abe0d600160008c2a8000186cb21f0008c00432d1000605612049816ed1 .nil)
  0x800a000100134004001280013864141104dfcf (.node .nil
  0x8004e000b4d59e950002c0040020c2340020194441a7fc .nil))
  0x53124ebca5f01d646b4002b00046ad40002fc880045c309704000020444163f8 (.node (.node .nil
  0x1000b80000024800800001229a9bdfe .nil)
  0x1000b40040003800000441228c1df6f (.node .nil
  0x759580010012c0040015770c00071502bde37f .nil)))
  0xe03703b1c0ae035b7840049000b804e0026ff9881ede11000881e1260063e539 (.node (.node (.node .nil
  0x800500010009a001488965ea00124c940002181616dfcb .nil)
  0xbcf5e4c2824eab7af34004d0016555994d0002e824bc93af1c0005200402475f (.node .nil
  0x511f7fae4002c00149f51bc30000c00232d1000378201c49816ef2 .nil))
  0x568c00100005685c0013a3a40040023d32c0024181044bd6f (.node (.node .nil
  0x8008fe31000180020022f8bc000416121dff0f .nil)
  0x6b4c00070010008ce2f000100039f51000343201a2841ff2a .nil))))))
  0x15f0d3c007a035705b4072d01a851540330a3a42ce1c54070c2be709c869ca15f09d902e61611800827623810049843 (.node (.node (.node (.node (.node (.node (.node .nil
  0x114002001180000042106981ffd3 .nil)
  0x8004a000b11500019879800163d200080043181101faa7 (.node .nil
  0x548ee001000920015c89800194b2000304e0185215bdae .nil))
  0x4e8583b14002d756800920027429c82a0020800882a01c1040dd7c (.node (.node .nil
  0x1000a400200140000004312a8edfcf7 .nil)
  0x32c8ab5e002171b800295f6309c0029156800519630000f12a0020948f12602050012cf4 (.node .nil
  0x4ceb8000977ede148000e00267594000bcb2000263e31c1402df47 .nil)))
  0x12a9e0b0154db4446000500084b681108004e1bd5159400425b200084b63249404da47 (.node (.node (.node .nil
  0x100058000ddbac002002100040041154b91e7f9 .nil)
  0x4b200270008abea10f80092173000a00049733a87c00031c5005b877 (.node .nil
  0x1000a400000240008000612206bfcbf .nil))
  0x140adf251000b249e0005458636e80004934b24b0008c0050931000649202441816ad2 (.node (.node .nil
  0xaf7a0a5e8290013000162758c9ea6280012fc4831d40b8c00432110008642124098166e1 .nil)
  0xdf958003482a78d80092001745a1be60023373c00421e2063f0bb (.node .nil
  0x3e0a90009f4512ed0001c002be9200080043181001fc67 .nil))))
  0x924b017c99e5a000491a40042f340000186617899e4a00133b90cea2e9180012422281100dc83 (.node (.node (.node (.node .nil
  0x126564294004b89780094000da8a62520004409c00461c4111e0bf .nil)
  0x4be9680030329000e075000162d9400037b2000b03631c1101dcc7 (.node .nil
  0x140002001280000043101904ffd7 .nil))
  0x8004f29780058bb9000ac000bdf50000b86118444363fd (.node (.node .nil
  0x8004eac780019d0100008003cff08006a160180991aff8 .nil)
  0x4002e00100018001000ac000002500080009114041a1ff (.node .nil
  0x8009d57f000300020020800400401409a9affc .nil)))
  0x4c9180008f26d6478000e32300114000c852000063631c2880df47 (.node (.node (.node .nil
  0x800a0001001340009112cbd4000414161edfcf .nil)
  0x2b2b80009642d0012c84a000c9190002a7f1800161e21c1904dfc3 (.node .nil
  0x10a9813bc003b2166bed92ab85180095b2900020eac0023c23c0026204011623f .nil))
  0x9bdee001380d4002a3da4004e293b7bc00461e206bb93f (.node (.node .nil
  0x8009e0004f9b00020025dafc000a1603bd63ff .nil)
  0x4a53491e40048000e9acda9100011fae0000800538201e1041fcac .nil))))
  0x14c411ef297940585c9000ac0005c751714002920d900500002c6889f25c309704004028404160f8 (.node (.node (.node (.node (.node .nil
  0x1000a8000002480040026105311f9bf .nil)
  0x29443c700f1a90da001bafa40028b14078d73a720aa8b4a0024559000416f18002eba0281004dc46 (.node .nil
  0x96f6feb92debaf460040004000dffc73615d78b13e0000e28c0020221441bee0 .nil))
  0x739bc2584617d3ac9529f94929dc028225bc34cdcd7ce887dadcd092a479e0360061e4b8 (.node (.node .nil
  0x34a18528c000700151d4a001a479000547d180068ee21cac02ff43 .nil)
  0x20002800000238000004610e441fb3f (.node .nil
  0x8009e001001300014c14716c00021614676efb .nil)))
  0x8009c0005d7a9762000080040040161461bbfc (.node (.node (.node .nil
  0x59d766f7c002b0006f7540028459e1ca001280037b631d4403e357 .nil)
  0x8009aaa30001c004001280032023149c05df57 (.node .nil
  0x1000a4000002300000040105245fdbe .nil))
  0x9436f6b65ef35f4000928676f6cd9493636f68e6c335f14d766b61261443de61 (.node (.node .nil
  0x768e0373b0abc004c4f60dcd7e6bb548dcd031d1b998003da12da8c00432409006697 .nil)
  0x8004a7518000ee9100098003a6d0800800401a2069fb3c (.node .nil
  0xf8c80020000b9cb0004001380080024141442ef6f .nil))))
  0x9a00200028002001380000046109425db3f (.node (.node (.node (.node .nil
  0x45877c64c002cdbb80014585001080031a30800633201c43916bf8 .nil)
  0x800a0001001340040012800139e3149904dfd7 (.node .nil
  0x59a978618004c00166a56001cd7a80037263fa2c00051cc403635f .nil))
  0x1177645d4002900045acc00188a8a2e60010c5c400401c5211edb8 (.node (.node .nil
  0x80050b958004e0020011400400220002e821181402ff4d .nil)
  0x340edd0280018d93000900040021000740611a09c1cfe9 (.node .nil
  0x72e6c00100097d6f000a0004002358540003180901e6b7 .nil)))
  0x6d2800600006d1b5b4200160001b3eb00135b50d9d00111b3632310009ada12009c0c6e9 (.node (.node (.node .nil
  0x800500010009bc59000200040022f15c00231824aaded7 .nil)
  0x725300010009a9a10001d62e001280016263181804df57 (.node .nil
  0x124004000400000046105911fcbf .nil))
  0x800500010008c0020011400279320002ab23182900ff87 (.node (.node .nil
  0x1e1d80008f9a8f0c8000e001f0598003e172f84c00431c1000fe17 .nil)
  0x1000a00000023800800021220e5fe7b .nil)))))
  0x76e3b580ecc762d1d78eb581c11d4ac7563a940e9474e71d28e8cc3a11cf9073a39b10e6472e1340840c629 (.node (.node (.node (.node (.node (.node .nil
  0xd898000e00100114002002180036222145001ff53 .nil)
  0x80048000db54e002001140040021db4c00011a28a9fe55 (.node .nil
  0x162260d09bdbb4002cff4620400274aae1eca00167f90005863180030da1249402de45 .nil))
  0x1d2200160000816b79480014000205a000400208005b3601a01e9e2fc (.node (.node .nil
  0x346f8000997e6001516ca001a2790003443180028ce21ca900ff83 .nil)
  0x1000b4002001280000043101101dfd7 (.node .nil
  0x800500010009a002001180029112cbd4002418161edf8f .nil)))
  0x8004e0002ded4002001256f2000400016ee61a5055b8bf (.node (.node (.node .nil
  0x6c8c000b00100094000d7ea62be000400080046184111f0bf .nil)
  0x2549c000499d680014c6800163d4a000c79900049c5180054d22201104dec3 (.node .nil
  0x8009200100121cda000369340002162067fcbb .nil))
  0x1a760024800a59279638004a0009628e5660020800a55e01d5001fd54 (.node (.node .nil
  0x200040002001280080003106aacffd7 .nil)
  0x399d800100120004001137640000161465eefa (.node .nil
  0x120000002200040023109503fee7 .nil))))
  0x800500010009a0004e298004002280053864181104df8f (.node (.node (.node (.node .nil
  0x5ad8001600100128001af5480080026144315f1bf .nil)
  0x134004000380000044121041df6f (.node .nil
  0x311570003052c5ec800520001569b296001080092ee01c5211adbc .nil))
  0x1441d9105000ac00110350008bc682fdb9fcf1010011400510118000aa21244403e255 (.node (.node .nil
  0xe9480019d27000280020020800400401401a9ebfc .nil)
  0x8004ecf38005200200121ac200008005aa201a5041bcfc (.node .nil
  0x20002c0020015000800071102bdf37f .nil)))
  0x2685bc004d0b63454000b001344ced1100094000d0f18001a1a120c4036755 (.node (.node (.node .nil
  0xe1a8001a0010011c001c33100040041161443df79 .nil)
  0xca08001c002000a80020023a65c0005145405bb5f (.node .nil
  0x130000002380000041105613ef7d .nil))
  0x8004f000b80d6002001240014eb3800800461a206b753f (.node (.node .nil
  0xc1f800218470002000400128008002314542efed7 .nil)
  0x49b000b0004f8158003562a000b77d0001d1799bbe00020001ee211e0443e2ad .nil))))
  0x5180737904cee2c21a930564293b4a8ede433491bceda72169dacc06f1a6887e23d909da485204600616138 (.node (.node (.node (.node (.node .nil
  0x100058002000ac001b3b500021167154443e37f .nil)
  0x470a39e08e3470b40008df48004d86746e8004c0024f0951b600225f1c000324120cdd07 (.node .nil
  0x9a00000124002001380000046101025dd3f .nil))
  0x3b740050000bfe5a3af001289c600038e5c8466716908c8e9322188002ef30800875e0282040db28 (.node (.node .nil
  0x5d22ea78800554e30001c00347b0800800401a20e9bb7c .nil)
  0x59d706768000e00200114002bbf20002e823181402ff47 (.node .nil
  0x13800200150008000612216bbbbf .nil)))
  0x30d58000619a800400108008002014d611ebfc (.node (.node (.node .nil
  0x8b926ec273a6957136d2ced00070255c07000a4cfed574136eee653348e0488a926d8e5ceb9914c8c2be034100498c2 .nil)
  0x4a9180008e8ed5348000e002c6b940018b3200015ce31c1004df47 (.node .nil
  0x80099ae70002c0020020eb8c0000164461e7fc .nil))
  0x9f6800a00029f6b40053f564fcc002b0004fc5433c9f7a27da0022b2b27d6325042ec2d7 (.node (.node .nil
  0x7a0a80005b8cb6230008c003db310003b761182981fed1 .nil)
  0x100052000d3c9c004001080040040161061fd7c (.node .nil
  0x20002400200130008000412a94bfdaf .nil))))
  0x8009a00054a98002002280040044161105df8f (.node (.node (.node (.node .nil
  0x200028004000100040020106191fbfa .nil)
  0x14000000238004002410529cff6f (.node .nil
  0x138004000480000040125045bdfe .nil))
  0x32780094002323a4c9600239904c766001191ca6452c98cc830d110008c760246001f912 (.node (.node .nil
  0x6142b7040587d5f0370adb501214b61b26bd2baf39b2555d94049c00414f2853c29a428029c434f .nil)
  0x10009c000002300000041121463ff3d (.node .nil
  0x200014002001180080002121627ffd3 .nil)))
  0x5c869001000900007209c000e3f30001c6601a1065fc3e (.node (.node (.node .nil
  0xe3e80011c7b000178f200020008002316248bfec7 .nil)
  0x4836ebfb80052002001217c2000080057ba0185041bcfc (.node .nil
  0x11c002001080080000115441ff7c .nil))
  0x14550013800159348002baa5a94800467e1001080015d30800a8aa0202981bdd0 (.node (.node .nil
  0x1343e18c17f491176114004d0014c9cabfaf1d9264a00214f1400202016149fca .nil)
  0x800500009d1da0007f5a549a0013800482a4181044dd6f .nil)))))))

set_option maxRecDepth 100000 in
noncomputable def cN0101 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x800990170002c000ebb100040041144443e7f9 .nil)
  0x800a0001001340020022d7dc00031422acdfd7 (.node .nil
  0x4004d000635d20020009c00400120003ca63141005dd67 .nil))
  0x800a0002000b4000ea9480080027141044dd7f (.node (.node .nil
  0x1000c000200168000004510aebcdfdf .nil)
  0x5ca0027000272ac0000ab54c0d0002571a001080092e601c5211a9fc (.node .nil
  0x1789001405952f175daf14edf2a8008abfaf698c59400214bc400202016249fd2 .nil)))
  0xa55548c15227476a98c00073a3aba4a00057190002ae7180015ca2201004df43 (.node (.node (.node .nil
  0x5bad7eec4002bdd780090002dd698001ba72ee8c00231c49017697 .nil)
  0x319a0008000142695088004d8c7000940058c31a38c00421c5224fd93 (.node .nil
  0x6dc8000fa13000100040011000400411628c1ff69 .nil))
  0x472c000c00048a4b0430008c0040021000604a1184981efd1 (.node (.node .nil
  0x800980010012fade000400080026140911e6bf .nil)
  0x8000c0008005600000124002001400000046120061e4bf (.node .nil
  0x7c052002000a0000be9378440003141101fcb7 .nil))))
  0x11728b7822b499ed34aa2d528b3458a03866953933d15e5456a2ac88a94538cd328a511a651460481004dc42 (.node (.node (.node (.node .nil
  0x100052000cb69b692000080040040145211fdbc .nil)
  0x4a8b0c5d371001262da002400092be747680006000c058aee30550a54cabe0245001bc70 (.node .nil
  0xc6480011913000140020021a22400021650a5fed3 .nil))
  0x20e600061854000700041c4b0430010c00506f1000a04a11c4881ef51 (.node (.node .nil
  0x6a32ee7f800555750001f9fa000173ec0020182091bb7a .nil)
  0x4d0978005a16c0015ca8f9b7000940019b51800336611cd4036f55 (.node .nil
  0x8009d5c1000280015954d1fc00001421a9b9fe .nil)))
  0x800a000100134004001280018ee314ad00dfd7 (.node (.node (.node .nil
  0x6f6cce60939449b400489344cddbfa744e8008a002ca890003c1b1000a63e1241402de49 .nil)
  0x6485200100120456000180014922141905fcf3 (.node .nil
  0x200030004000380080001104899ef7d .nil))
  0x28ab0000d14ca0020010c0034511000289e118a980ffd1 (.node (.node .nil
  0x800500010009a002001170e40011b4180002192aa4dfd3 .nil)
  0x1e9ac78c8005200078b99fda0010800800401a1261edbc (.node .nil
  0x114002001180000042105503ffd3 .nil)))))
  0xa6252d794bca5ac29580056000294a86320024800863282939494e52129194a4652118000a3e12c40036055 (.node (.node (.node (.node (.node .nil
  0x1000bc00200158008000a10439173ff .nil)
  0x19a7c2e8a001400080047000cd3ca0019a790004002100080041181412fe49 (.node .nil
  0x2e75c002000a5722000400031260145015bcfe .nil))
  0x7c680020f8d00030002f8750005f1680010008e00200119f1600123da40000180440ea2e (.node (.node .nil
  0x39a20007733c00290017334c000a46969160011d22400421c2903bd93 .nil)
  0x1000bc0020016000800081049916eff (.node .nil
  0x1240020014000000431220edfcf7 .nil)))
  0x20f6c17460007094c004d5d080054b9f0011d3220012800028632014049b57 (.node (.node (.node .nil
  0x1000a4002001400000040115045fcfe .nil)
  0x1000b4002001280000044121105dfcf (.node .nil
  0x8009000100109cce0000b7f40000161461fef8 .nil))
  0x446bfd60935446b65e20024399e64e5482800893257338e5ce00114c8c0000241404dec2 (.node (.node .nil
  0x869b33c2cca86968006cbe700159fcb69100112cea0001f6740001202a88df45 .nil)
  0x2000300020010800000401209e9effc (.node .nil
  0x8009c00069ab0004001080080020155441affc .nil))))
  0xa1700040000a157000542695088008ca0f00094004a0d1a38d4162205224bd93 (.node (.node (.node (.node .nil
  0x502778008afec000c66572310002800455910008eac11c439163f9 .nil)
  0x800a0001001353260003a95c0005149c04df5f (.node .nil
  0x20001c00200128000004310ec01ff57 .nil))
  0x441b78005d6ec8a6800520025dca1d620020aee400401c50416cfc (.node (.node .nil
  0x1380040005000800001021a9bbfe .nil)
  0x67e4000c7658000ed890009800400210005b1a11a0861ef39 (.node .nil
  0x800500010009a000b2b9c00367d2f62c0024182a9cdf4f .nil)))
  0x12800400008004002012d441fbfc (.node (.node (.node .nil
  0x8004e0002f6d4c1f0002571a000080052e60185211b9fc .nil)
  0x1000bc002001580080006104b1577bf (.node .nil
  0x422580010011dd5e00028003d7a1145403ef5d .nil))
  0xf060027550c000ca8e80014000aa0a400353709dd400401c0199a9fc (.node (.node .nil
  0x1000a4004000400080007101013fc7f .nil)
  0x6b1400100010008fac3000900037390dd3c0000181440ff6c .nil)))))
  0xae07b601f20a1bc0ba2a770c6462ed0a8050d829518aac6262a750c4c62271878004a0001868c2861500854028603404000354 (.node (.node (.node (.node (.node (.node .nil
  0x120004000180000042105101fef3 .nil)
  0x230ec00047a968002d7a80015aeca000b5c9000427518000d662202900dec3 (.node .nil
  0x20002000400020004002312544ffee7 .nil))
  0xfede12c230b7e56002252a88ba9f94929c8568225915cc3b973b887d23b908f0c79e03a0061e0b8 (.node (.node .nil
  0x514ca0020008c0020021000396a114a981ffd1 .nil)
  0x1000bc002001580080006100b1177bf (.node .nil
  0x1000a000400030000004312246bfeb7 .nil)))
  0x251480096da82af976ce0015b598bb655f28008a123205005fc17 (.node (.node (.node .nil
  0xc5516c5fbc9000b234200151614bd288e38000e58564a880051a30800a43e02440916a78 .nil)
  0x134004000380000044121045df6f (.node .nil
  0x80099a5b0002c004001168ac0000160465e7fa .nil))
  0x4a4d200100120001291280080023155105fcd7 (.node (.node .nil
  0x2649c000486168002d168191b234a000ec49000365118003b0e2202980dec3 .nil)
  0x74aec72e80017a5500024004002168ac00201a0065e5fa (.node .nil
  0x8009c000f698c002002100080020161665bff2 .nil))))
  0x5442b703920545e7240adb536e001580091baa0a6a6d4e1510a79429e14d2052c000328028c5347 (.node (.node (.node (.node .nil
  0x36c2c001000920020011c001167300036ba1185213ed3d .nil)
  0x800a0002000b4004001380030fa1149442df7d (.node .nil
  0x800a0001001372a60003e55c0005141402df5f .nil))
  0x22cfbc0010f16288c004b14380094000877a4ab600041564004620411560bf (.node (.node .nil
  0x3c1f425c7e5000280007c148002a925a91800475430010800153f09dd68aa0242181b9d0 .nil)
  0x1000b8000002500080009125045b9ff (.node .nil
  0xf7980021ef10002800400138008002414a442fb6f .nil)))
  0x20001c002001200000043109c01ff67 (.node (.node (.node .nil
  0x1000c000200168000004710163edf7f .nil)
  0x140002001280000043109904ffd7 (.node .nil
  0x6bfd8002000ac0040015409c0006144311e3bf .nil))
  0x8009f0960003000400158002188a16846f63ff (.node (.node .nil
  0x97b8000a0010010c004001177940001161623ffd1 .nil)
  0x6aa4000d00080094000d53a4002002380080026161245d93f .nil))))
  0xdd60028052823ef05b1295c4ef05b345f011f6047c294b30d06452689376a029411f31bac00450b61ba462c4373883366cf082d832a04c00200490 (.node (.node (.node (.node (.node .nil
  0x661852bf66e00159986162a0006cd530c5000a212a6613429c000320410170b7 .nil)
  0x2f730bdb80012001683a00037b5280080043189102fcd7 (.node .nil
  0x20001c002001200000043109c05ff67 .nil))
  0xa557f4c0004e5f68009fd69526bfa4e00220a90000fe710005fca0201044dd6a (.node (.node .nil
  0x4bb17800a982e000f3658000e6da8004bb11530400401e14652bfa .nil)
  0x8004f5d680058bab000ac00029d5000053e11a046363fd (.node .nil
  0x940020001c002001300080004122043fb2f .nil)))
  0x280004002e0000009400200024002001200000043105004b9e7 (.node (.node (.node .nil
  0x5c96e00050b54bb1000a4004002400002be01a1065b8fe .nil)
  0x200170004002d000000940020002400200128008000312122d99d7 (.node .nil
  0x1f860008685c002a1eb8008ce2b000900059f31000742e01c2140fbaa .nil))
  0x276f3c380cf120af49aceb5b3c1973b277e0015800277aa9ddcee513b74889676a00024c9676632c040e42c7 (.node (.node .nil
  0x2000200040002800400231228adfed7 .nil)
  0x77380012000d3c8b4ae000080080020161061fdf8 (.node .nil
  0x800918590001c001c41200080023145403fe67 .nil))))
  0x73d48b00aea705a000082a50920014034400464e0a11ca1892ed904229c11854c5b22281004dc83 (.node (.node (.node (.node .nil
  0x6dfc000a0010009058700088001b8b080060a20186191faf8 .nil)
  0x1c13c00018bb762e4000d000a11d26cb00118004977200092ee21c12149dab (.node .nil
  0x8009c00069a9c004001080080020155441bf7c .nil))
  0x25c0c2af8e1800980008e0acb066154000236258d780046583304880046090800237e028498166d0 (.node (.node .nil
  0x5d0770002b229a94800067e100088001d0d0800a8a601c2981bdf0 .nil)
  0x100058002000ac001a2b53a340002160467e3fb (.node .nil
  0x77850000e1b9400400118003bb62141503fed3 .nil)))
  0xe2500030002df958001c46a6e580092001202a1be6dc930ee5c362220063e0bb (.node (.node (.node .nil
  0x38df000171b5fc6b000b0a460025800b8d28000aff4c0015fe90a46002180038ce11c440266a5 .nil)
  0x4f9780009d5aecad8005a002bfb9c00587d0a55400201c14409f7c (.node .nil
  0x8004cf6380056000f62a8000531380021ca1194443e37d .nil))
  0x800a0001001140007cd20002b523141100ffc7 (.node (.node .nil
  0x800a0001001340012f5380026aa514163edf5f .nil)
  0xa51758c0004add680054b29000bf950a4d7259c004415200014b60201044dc6e .nil))))))
  0x8473011b88bda00011aa4002233408c400070e088bca000116904562291800444e2281804dc43 (.node (.node (.node (.node (.node (.node (.node .nil
  0x4251525d56c685138008e0025b098004a272a5d4a123205005fa17 .nil)
  0x869b33c00048696d9d4000c001595ce002b2d96cb6002259cc0001200a98cf4d (.node .nil
  0x70c28f2d8000e000f2c9309a001180070b22185403fe63 .nil))
  0x1daac7718001200077089cba0010bb7c00201a1061edf8 (.node (.node .nil
  0x30e309e02c833ebc58c33e71c58c38d000f015867d151a05466d928b197b2436b8a8c62c61518a86600209c1400203414000ec0 .nil)
  0x12800400008004002010d611fbfc (.node .nil
  0x11c000002100040021125443ff79 .nil)))
  0x12cbe0b2d591b40002334212c00070e0ac8ca00058e90004229180056222241804de43 (.node (.node (.node .nil
  0x120004000180000042106901fef3 .nil)
  0xc6d8000e000c6a980040012000143a3149c05ff27 (.node .nil
  0x1ce200263b7c004b00068e5400076798004ddf10009b9211e0463e3b9 .nil))
  0x8004988a800100006189a4c6000080064c20185011fcbc (.node (.node .nil
  0x550b7d88c004c00058dd63270012000431d1000463a11c099166f9 .nil)
  0x124000002400000047121065fc7f (.node .nil
  0x8009de3b00024000b91100040040145215bdfa .nil))))
  0x92eae00125dd40024baa4004973380042e661c5215b93f (.node (.node (.node (.node .nil
  0x10001800000124002001400080003104901ecf7 .nil)
  0x60fc0030c1e8001000200116eca000260ec002318540efec7 (.node .nil
  0x3d0b000026752001598a00038e9280080043181104fcd7 .nil))
  0x108b27bbcc920026427c004b0004275400129e9c00109b342640005204403631f (.node (.node .nil
  0x7424000c00054c4b50b0008c00400210007a0a1180981efd1 .nil)
  0x1000b8004000080040020115441bffc (.node .nil
  0x8004ee99800094f100088001eeb08005b7201a29c1bfe8 .nil)))
  0x200278008002c64f80014002000a000400138ccc000314c4016a77 (.node (.node (.node .nil
  0x135b7cbc0004f956ccdc00477568008a0017609000331f0f06c0000201400df4c .nil)
  0xc978000e000c6b940020022000325a3141005ff47 (.node .nil
  0x5afb7fab4002bdd180095b33000a212a00236c8400031c410172b7 .nil))
  0x52c6149100138e560015523e93693bad23cc001396969320021d25e8e62242102b993 (.node (.node .nil
  0x373d800019ca8b9d8000e0026759400173720006e8231c1402fe47 .nil)
  0x6a75aef9000b0001a9b58005b4a879680048f2900108005a8708001e6202209c1c6e8 .nil))))
  0xc4261f79874c16c309986d600030ca4c2e61541824c2660001844a60f0008cc1a60b11584c1213449016491 (.node (.node (.node (.node (.node .nil
  0x8009f27f0003000400158001792614444367bf .nil)
  0x12d3e058f10cb40002154298c0027263a8b4a001109900029cb18002ebe2241004de43 (.node .nil
  0x120000002280040023101105fed7 .nil))
  0xfc5701a9f16e2d4bf0c9727710bf04c3d900011c22fbf112e5f7a02a2041f92a (.node (.node .nil
  0x39aa000800039aae000800954830001c002002300080024142042bb2f .nil)
  0x14000200128000004310ad00ffd7 (.node .nil
  0x11400200118000004210a981ffd3 .nil)))
  0x47d94ae02fb0a2bc6c62a7714ad182d0008add82a7159a455a2a740ac57c675e98b8ca2ad5e98c28a54b08a9c28a03c10000c54 (.node (.node (.node .nil
  0x1962b37de0005ef3c0049000cae4f2b7000177dbb3b0c2377d60214001e55c .nil)
  0x80050000e425a0004efa80040023a6bc000618123cdb3f (.node .nil
  0x800a0000b9cb5ef2000380032ae4141442df6f .nil))
  0xdb4802f1b09005c00235eb0d7600158002702a9bf800120001808a6fa5c3093d52e2028404121f8 (.node (.node .nil
  0x4c9180008f26d00109d4c002b15940022bf20003b5231c2900df87 .nil)
  0x1d6ec7778005200200121d62001080080040185041ecfc (.node .nil
  0x124004000380000046105213fd3f .nil))))
  0x292d200100120000a49200080023141905fce7 (.node (.node (.node (.node .nil
  0x20000c002001100000041106981fff1 .nil)
  0x800500010009a001365953ea0002269c000318128cdfc7 (.node .nil
  0x8004f000db818001b951f36e00028003d1a118d4036f5d .nil))
  0x854967de002862b16b719959584004a000465d319500098afe27f109fca86124431161b9 (.node (.node .nil
  0x5dcae5d780052000add9e9960010800699601a1061bd7c .nil)
  0x134000002300040024121941dfaf (.node .nil
  0x200014002001180080002122aa5ffd3 .nil)))
  0x10001a000001200020013800000441028c1de6f (.node (.node (.node .nil
  0x4edc005019e2415ecb06e9b678290560cf8002b0001b45433c9dca276e0022b2b2766328042e42d7 .nil)
  0xbc35dcc28244177c214004d000e54594125dc9d76e0002800329a12014024f5d (.node .nil
  0x8004fdd980057baf000a000400230003746218491176bb .nil))
  0x158700040004edb75614000aac1800494e3001080015730800a8be02021c0bbe8 (.node (.node .nil
  0x200024002001400080003109103fcf7 .nil)
  0x3ecd600100120004001300040042162463f6bb .nil)))))
  0x46823e008d1dfb47fe43f6021c846b001021d443b1d1a487a43b4070411a704681c48407038887d23ff08efc8720380040c068 (.node (.node (.node (.node (.node (.node .nil
  0x5113600060f2b83b800550450001c0050271000a04e11c4291e379 .nil)
  0x1000a0002001340016fb65be4002b001000956f70009edee00128002dea4190284c34f (.node .nil
  0xf3480012002000a30f20003f99c000314d003fc77 .nil))
  0x10001a00200024002001380000041101243dd7d (.node (.node .nil
  0x20001c00200120000004310ac03ff67 .nil)
  0x1000c0000002680080005109d00dfdf (.node .nil
  0x14000400068008000410269adfef .nil)))
  0x800a000100134004001280017124142900dfcf (.node (.node (.node .nil
  0x12800400038008000610601bfb3f .nil)
  0x8009b8f7000200040012800800231610added7 (.node .nil
  0x11c002001080080000105441ff7c .nil))
  0x124002001400000042101111fcfb (.node (.node .nil
  0x5667800090d2d000d95ce001b3f96dbe0022765400011c2a98df4d .nil)
  0x34caa00100092001d24a1cda001338f400021a2067f8bb (.node .nil
  0x8009a000f39a0002002280040043149503ded7 .nil))))
  0x2105c000420b795fc29ad4e9800560024e8a829a6cb3853c29a420029c536f (.node (.node (.node (.node .nil
  0x6da58000cb5880040010c5c40000145611eff8 .nil)
  0x128002001380080006105215fb3f (.node .nil
  0x124002001400080003105101fcf7 .nil))
  0x219a00160002266b00141bd11310001c00311d2c4bc00431c4881e657 (.node (.node .nil
  0x8009dcff0002ab12000100080020142191bbfa .nil)
  0x1af2001800033d6d6b8800160010e09800400220001ae22180944d7ab (.node .nil
  0x8004f00100098000b18ac0040021000464e1180b9167f9 .nil)))
  0x800a00010013400400128001a7e3152900dfd7 (.node (.node (.node .nil
  0x800a000100134004001280017123142900dfd7 .nil)
  0x80092001001200009a3200080023149905fce7 (.node .nil
  0x8004fd8d800591990001c004002100080041184a916f79 .nil))
  0x1000b800400050000004910219bb9ff (.node (.node .nil
  0x78630efe8001a0020011122200114c9c0000181614dfea .nil)
  0x80050000dce5a000d5ab1ef200138005d564181442cf6f .nil))))
  0xfce7e581c74f4ae3d59c7527b93d498fbe7dd29f8ce5643f09f7c67dd3d2880007db09cace3a0342900bd80 (.node (.node (.node (.node (.node .nil
  0x129111bbd6b2001588dcabea0006cfd30fb000a1716237343c4000320410570b7 .nil)
  0x2fc716d823e4d3ae49dde5da8f7000240008f33a3c52325477c5b488ebbe8891520020ccec00402c12109d48 (.node .nil
  0x2ba50000c9c90004001180014762141105fee3 .nil))
  0x8004c80b8005600080aa8000e7f100049ee1184443e3f9 (.node (.node .nil
  0x4de37800ae86ca7c80016000e749c00229d1000975211e04636779 .nil)
  0x16e0c39bc30d6e065b83352b000b43d40014441f34e0002800334a120c403635d (.node .nil
  0x8004f000bb9d80015d5880040020f3b400001a14616ff8 .nil)))
  0x4bf578001892c61d800963270012800030948b0400261c031161bf (.node (.node (.node .nil
  0x1000c000200168000004510163edfdf .nil)
  0x15f200182bdc00085788008aaf300010004af11857400221c5084fec3 (.node .nil
  0x20002c002001500080006104315f3bf .nil))
  0x800a14210003683e00030008002414aa1cdfaf (.node (.node .nil
  0x10014000200268003b7ec00100056002000abb820003f6fc0005150284c35f .nil)
  0x1df200180003506dd3d8008800219188001a7f08001b4201c29c0dfe8 (.node .nil
  0x110002001100080000105615ffea .nil))))
  0x420b80009376d53680016001535a80046c93800155651c02bcd35f (.node (.node (.node (.node .nil
  0x80e8001200074289fd2000080080020145041fdf8 .nil)
  0x800a00010013400200229b2400031412acdfd7 (.node .nil
  0x20001c000002300080004122841ff2f .nil))
  0x14c4aa2f297c41d9201000ac0011ff5000863282fd9494e5215fe9400452118000bee12844036255 (.node (.node .nil
  0x8009e002000b2be60003f57c0001140ab96f7d .nil)
  0xe6f00131dbee2958001c02ad1a800120017679880addf1375480a1220063e1b9 (.node .nil
  0x800900007f98c004001177c40000165465fef2 .nil)))
  0x4e6360005cc2b000b96500026c89dcc20013361c00421e0865e63b (.node (.node (.node .nil
  0x800500010009a33c000200040022b2b0002319142eded7 .nil)
  0x13000200158008000a100391e3ff (.node .nil
  0x20001c002001280000043116801ff57 .nil))
  0x80daf1c10161f57d1cabc6d404852d87fdaf4aebce7fd557940048af19ff4e14baf098ff35df2871e06e434001c420f (.node (.node .nil
  0x19e77cbc129eead7656c004dc38dfdcebd50001400586f0e18c00202014009f5c .nil)
  0x8005000000110002001100080000105445feea .nil)))))))

noncomputable def cN010 : BT :=
  .node cN0100 0x4c425f009680c5c12b089b4192031484a424e8092848ce0d1064981121212847c23a408d8224611908b8822a0c30844c06206810009c00 cN0101

set_option maxRecDepth 100000 in
noncomputable def cN0110 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x30116403c000b0016b8d0002d7189fe60020bff400001e4461e6f8 .nil)
  0x56057800430adb0380056002b02a93e600238002c0651e02bd535f (.node .nil
  0x1bbbc000532777924000df2380012002f1a91222b9114c9c00402012149dea .nil))
  0x3a4c000c6c48005440b0001c00400208005b1201a00e9eb7c (.node (.node .nil
  0x5daaee4f80012000add8b9420000800800401a1061bdf8 .nil)
  0x8004e000307d80005eca971e001080080040185611abfc (.node .nil
  0x138004000480000040121265bdfe .nil)))
  0x12b5dca0b500b4002a17500095ae955ea7dccac100094004abf1ab5540222612259993 (.node (.node (.node .nil
  0x8004fdd280056000dd1a642600040008004618491174bf .nil)
  0x630dc00100124002002300014162165265bdbb (.node .nil
  0x343a00067a6400076c48008cd95000100059f51000743211e0841ef29 .nil))
  0x8009e001001300011435c4fc0001144b9967fd (.node (.node .nil
  0x4004f0010005800100122c160001000800211409a16ef9 .nil)
  0x8009200100120000df33b7c400021620e3fc7b (.node .nil
  0x7bfd200100120000be9280080023141101fcd7 .nil))))
  0x431a0a60869433a10528633a1b50525432a1ac88694338d0ca8611218d0c21302880fe41 (.node (.node (.node (.node .nil
  0x368ecda2800560020012a04e0013ed0c0006184211e33f .nil)
  0x5e2c005016519f5c93f44cb4cfabaf460040045484dffc69054848affa0000a3fc00202814209ed0 (.node .nil
  0x566b0c878000e00200114002b31200032223181004ff47 .nil))
  0x417e0bac513c16d661f82ca8a2f0434142c004782bc154d0530000ca0e56d140bcada1304001e231 (.node (.node .nil
  0x20001c004000100040021102891ff79 .nil)
  0x4d0978009a12ccd980016002b601f3620012800335e31cc4036757 (.node .nil
  0x8004e00074dd35170000eba2001100080040182981bdf2 .nil)))
  0x15c188c03ec14378540726e6378009a1500a1b02869b058008556a3650c44e30f00014286150085402860300400035c (.node (.node (.node .nil
  0xc17800a02ca33eb927e96f6e0bc0045484f06462ca4848b82a000099f400202416209fd0 .nil)
  0x225780009492d000051d20014d0a0004237280082d631c1904dcd7 (.node .nil
  0x7ab4000b00100095aff000a000400236bf40003184101f2b7 .nil))
  0x2a1fc287a000550ec0027a1cb374a002a1b90002cdb1800069e220a400fb43 (.node (.node .nil
  0x100058000b87ac002002100040041150b91e7f9 .nil)
  0x1787b08c20005ea4c00291e390d50002d338898a0020bec40040260061e4f8 (.node .nil
  0x6ec2ef8f80012000f1a90002b91100080040185215bdea .nil)))))
  0x113cd84f1000ac0004ef513b4002900113ad0002275889b64e90939c00402a4061e0f8 (.node (.node (.node (.node (.node .nil
  0x1000b0004000580000041114443e7fd .nil)
  0x5ccc00289ae8000b731000100040021a24400021a1407fec3 (.node .nil
  0x8004df3a80012001f39a00037b5280080043189103dcd7 .nil))
  0xf4493b024eb775ae7d760b092e00258004842a7bc9274e3d120b90002f6f0bd8c0000280440c36c (.node (.node .nil
  0x732c000ea4e800520020011a9160001d2240022182903bdb3 .nil)
  0x120000002200040023102981fee7 (.node .nil
  0xcef1e3bc005a956723c000b0010a75000214e89bae0020efdc000022046166f8 .nil)))
  0x13280ee036700bbcda013f700ec3bad00b800562990a2a82861db489dc266814984f4e27b09d982721a32868426634400041017 (.node (.node (.node .nil
  0x124002001400080003115101fcf7 .nil)
  0x63ed20010012000055f280080023145105fcd7 (.node .nil
  0xd3d8000fa71000080020020800342601628e1ff78 .nil))
  0x2d4780008f9ad0004bad000282a94004be71800056621c1100ded3 (.node (.node .nil
  0x28e5c000552f68c8e36a5000d4cc80016d08c002c8f10002d161202980dfc1 .nil)
  0x20003000200158000004a12046fe3ff (.node .nil
  0x8009e001001300020023fa3c000514d4036f5f .nil))))
  0x200180004002e0008005a0000012800400048000004510123499df (.node (.node (.node (.node .nil
  0x2c380019b7100028002002080040040144399ebfc .nil)
  0x1000a8004000400040026101115fabf (.node .nil
  0x100018001000a400200140008000310c901ecf7 .nil))
  0x2989005e52f75bb0b2a00158000c06a2fc80052002200a1d625c309494004024404160fc (.node (.node .nil
  0x1d3980008f26e000f4dcbcff0010c0047931000689e01c2980bfd2 .nil)
  0x20001c002001300000042122861ff3b (.node .nil
  0x800a0001001340020022f62c0003142aacdfd7 .nil)))
  0x69eb56de8521c1b8004d656358c000b6ae800520026aea1ac2bcf08e0daa2026404124fc (.node (.node (.node .nil
  0x4e8378009772e000e0858c71000272f60020aee400401c50412dfc .nil)
  0x8009c0005c8a971e000480012e60145215b9fe (.node .nil
  0x8004cf5e80056000f5da80024f73bb240005184403e35f .nil))
  0x6a570000d4b4a0003c290002ce3180006ae2189d00ffc3 (.node (.node .nil
  0x2516c0000aeb4800721a84ce8008e7475169400499d20005fb63201004fc47 .nil)
  0x200250001f1680008008e00100119f1600023e040000162441fa2e .nil)))))
  0x5cf00010b3de2e5171b85c22df60b3c004b0008b7542db16ca45ae2d5400045a660008b4482cf0010c27a2cd08b2c27a030400020a4 (.node (.node (.node (.node (.node (.node .nil
  0x80094002000a0002002300035f62145111fabb .nil)
  0xad4f0b249e95e7a5627b06e76ab5daa4f4a81909ea4c002b53940036a525a8eab232c09006687 (.node .nil
  0x1000a0004000380000042105413fe7b .nil))
  0xef9000c0000ef76bbd4000a76d80088e9119188000ef108005b4202021c0dbe8 (.node (.node .nil
  0x39660028512c0007a2e8008bcb3001100054451000688611ca880ff49 .nil)
  0x8009e002000ad8aa00040008002614091176bf (.node .nil
  0x1000b8000002100040020105445bffa .nil)))
  0x25912bb84ae5895094cb1e90b385b502574c09c2ce259285cc2da3285005b857 (.node (.node (.node .nil
  0x18a888fbf78e00166f14000a8b0c6dd124b0000c00432d1000778202041816af2 .nil)
  0x1000c0000002680000044101144dfef (.node .nil
  0x1000a400000240008000612206ffcbf .nil))
  0x10013c0020025800251290010004e001001180040012800250e31460017517 (.node (.node .nil
  0x120000002200040023112981fee7 .nil)
  0x2e4f61314000b72b8005200272aa3452e4b1375c0040220065e4fa (.node .nil
  0x5b6977c3c000d000f8dc8002c158be220000dfb400201c16119fe8 .nil))))
  0x1000bc00200158008000a10039d73ff (.node (.node (.node (.node .nil
  0x8009e001001300020020aee400001454416ffc .nil)
  0x1256e0d0946ab70da00048009a0284ab8000f718c35940018692000b0ce3249002dc47 (.node .nil
  0x509f80009d56f84f8009a001caab28240023e53c00051c14024f5f .nil))
  0x32998ddf0d9000acc16653500021ae986280091095329980010d52c29c00232441017097 (.node (.node .nil
  0x1f060715a97b8f7200050006b365acc800867b73c98800153b08008e2a0242180bbd0 .nil)
  0x1000b4004000380080005101001df5f (.node .nil
  0x5d0570003dde5000f4dc9cff0010c005d4910007a8e01c2981bfc2 .nil)))
  0x43d17aeb4004c66c8005600066ba8000cd5380019a611e0463637d (.node (.node (.node .nil
  0x800480006a5460020010b85e0000dd3400001a1461fef0 .nil)
  0x5748000e00100110002002180031ae2141005ff63 (.node .nil
  0x12c000002500000046106443f3bf .nil))
  0x800100008005e001000b00040003800400241008446f6f (.node (.node .nil
  0x800900006fe8c00400116ffc0001161463fef1 .nil)
  0x10005200023c99fda000080040040161261fdbc .nil))))
  0x6da40178d84802e2979af586bb0012c0006b951adc00090001ad4c001180883a253d093d43a202c404121b8 (.node (.node (.node (.node (.node .nil
  0x41bd10970001c002002280040043146881fe57 .nil)
  0x123fb975ea53491e575e8000a40cd3ff00012f5e0000800537e0221041bcac (.node .nil
  0x31969c648004d8c7000140038c31800800421a5225fd93 .nil))
  0xddbf660fd91f2b400220f4935d5b680dcbf5ce0027ea987ca43920001fa602c1044dc2e (.node (.node .nil
  0x6975c002000a40015b7380029960161065bd7e .nil)
  0x8009a000cc5a000200228004004314ad01ded7 (.node .nil
  0x11400200118000004210ad03ffd3 .nil)))
  0xc0980008004e60380018001602ac004002500080049000b00d000160098002c01200080043184000a0a7 (.node (.node (.node .nil
  0x6778eedebadba6b37fa001580037f6a0011cfd00009658db9229d10eec53e126046362f1 .nil)
  0x55ea6ee08e3be4b4000ac950005432755d8000c00255a954da0021a36c0022241224db13 (.node .nil
  0x1000b0004000580000041120463e7fd .nil))
  0x14e60028238c004d0011b2caa0900010d920021a69c00221c1284dfc3 (.node (.node .nil
  0xeda80011d99000140020021db5400021628a5fed3 .nil)
  0x33f29cfd8004ee870009800400210005b1a11a2861fd39 (.node .nil
  0x37c6c000ef44fecf00014003ecb0fb0c0000195401ef5c .nil))))
  0x2224003053880010002001142ba000229bc002318508cfec7 (.node (.node (.node (.node .nil
  0x4a14000a00046dcb1e50008c0040021000604a0186181fbd2 .nil)
  0x514580008e8ed0002b9d29c50009c82a0022800482a41c1004dd4f (.node .nil
  0x800500010009b4120009f39e000280033a21191402df5d .nil))
  0x6012c7a40045974149d862720db0c4ab9d23d8cabe5270949cb120245001fc54 (.node (.node .nil
  0x8004e00074cd35cb00008001d430800800401a29e1bdf8 .nil)
  0x689c000c000e8956fad000a4000e894000800461a006be4bf (.node .nil
  0x1340000025000400271312bddb7f .nil)))
  0xe0f50009c269000b84500016e79c78200130f0400421e2063f83b (.node (.node (.node .nil
  0x28b8bf8c600068007846c8b8800900019e490004523170c400411c14134ee9 .nil)
  0x8009e002000b2166000580017927144443677f (.node .nil
  0x4002a000800500000011c000002300000042106041fa3b .nil))
  0x140002001280000043101100ffd7 (.node (.node .nil
  0x20001400400020008000312128dffc7 .nil)
  0xecd701a8004edd4bcedc527d6d8008c409713880043d90b7bdd9a02a2061f938 .nil))))))
  0x3ca1ed806bc2cae0b687ada1710f4a8286165487a43a270010714c1390cf94326133200003ce33010049907 (.node (.node (.node (.node (.node (.node (.node .nil
  0x40950000d78940040011800212e2146981fed3 .nil)
  0x140ae1025430b6caa0006000991e8191d90ca000b299000565118002c9e2240980cec3 (.node .nil
  0x47e6ef2a80012000e088c003c0d1000800401a1265bdf2 .nil))
  0x8120006100c004a0001035240b0009c004def0800880601e00e9e97c (.node (.node .nil
  0x392dc002000a40020024000137a0161065bcfe .nil)
  0x1862ccb5800539690002173a001080080040185011ecfc (.node .nil
  0x1000b4004000380080005101403df5f .nil)))
  0x12c7e023758ab4000b1d48005636858c8000eb1758a94456b13180005322241804dc53 (.node (.node (.node .nil
  0x114002001180000042105901ffd3 .nil)
  0x635d0a3b0001c002002200040043141005fe67 (.node .nil
  0x80098002000ac001acb38001c3a6160463e73f .nil))
  0x25c0b62f92c80059257000a8b0a5d3446cc000792a800065851968800524b08008c3602840816a70 (.node (.node .nil
  0x8004600100088001b078c00362b10002c521182901ffa1 .nil)
  0x8004a7158000e3d7000980040021000800401a2061fb3a (.node .nil
  0x588a80007c24c000f0f94001f03200080043181101fe87 .nil))))
  0x12ba95b8254d1aad4ac800520021b1a12ae0023a5552a650010d8c89514a78c00294d0a52c00002c9000dc44 (.node (.node (.node (.node .nil
  0x2762b1d06002580023f2a24e800520002009c004ec90b9fc0040204041e17c .nil)
  0x142f77780b29092e0ca935db33d361a46ec8a93283d3aa50cac5cc88a926b8cd8782510b2832a03412049d82 (.node .nil
  0x20001c000002280040024101005ff4f .nil))
  0xbf60024800978282938004e002843940050891800210211c5003fc55 (.node (.node .nil
  0x110002001180000042109d01ffe3 .nil)
  0x4d3b80009a72d69b8004f9cf000940019cd18001a5e11d1402df55 (.node .nil
  0x7bac00100010009dee90009000400210005ade01829c0bfea .nil)))
  0x8009e002000b00040014325400031449816ef7 (.node (.node (.node .nil
  0x2e7e0028000ae7ede15800100004829c0053552df5400231c142ede57 .nil)
  0x120000002280040023105905fed7 (.node .nil
  0x50a57ecac002b90980094000f59a618a0003fac400261c4211713f .nil))
  0x293a0027522c002a001526d27750011a9320001d25c00221c2103b9b3 (.node (.node .nil
  0x3bab00005d250001e1b9400400218003ba62181502fed3 .nil)
  0x34f600160001db2b0003b650f290000800400208001b3a01a09e1e6f8 .nil))))
  0x1144de5d92a6b049e5d7582d4a4ea001144d25a72eca015225730000bc252ef8004658104c8813253f0949c13203c41016090 (.node (.node (.node (.node (.node .nil
  0x10a9813bc001b2d66cac004b90980094000d94a4a860013ec9c0026204211613f .nil)
  0x176f00042eda0014ddaeed28bb38004a00226d8eecaff115d8c0040245024fcd2 (.node .nil
  0x800500001055de7f000b4002ea94800800471810449d7f .nil))
  0x7d0b1bd600248f1c86a80001184e0017cf8898a0020b7adc6a0261061ec78 (.node (.node .nil
  0x280000004e000800540020001c002001280000043102082bb57 .nil)
  0x1000bc0020016000800081089916eff (.node .nil
  0x11400200118000004210ad01ffd3 .nil)))
  0x8004e0002f6d8bd900025722001080080040185211adfc (.node (.node (.node .nil
  0x80047df28004a000df18c0039d70b4ec0000195401ff54 .nil)
  0x800500010009a0004fa9c0029ad2a9ac00031812acdf57 (.node .nil
  0xde3757c000574f6800755ec7b580016f7975d9c004417200035661200442c76d .nil))
  0x189bc226a0026cddc000c0004ddd20019baa00051352800971231c0900ccd7 (.node (.node .nil
  0x8009e000b57b00020025f5640006140b1d67bf .nil)
  0x800a0002000b4004001380032ae1141442df7d (.node .nil
  0x80094002000a000200236bec0003145101fab7 .nil))))
  0x36a0025000146694c5800900010da980009852260c00431c1105f8a7 (.node (.node (.node (.node .nil
  0x8004f000c07580008a6880040020c6a400001854416ff8 .nil)
  0x1000c00020016800000471012bcdf7f (.node .nil
  0x11c00200108008000010d441ff7c .nil))
  0x1183645fc00490014454e0018b49972707d0c5540040205211ed3c (.node (.node .nil
  0x400280002b56c00056ad35a90009c004002280080044181000ed4f .nil)
  0xdc300140000dbf6bfdc0007191908ccd8d21190002d7f1000472e1202840df29 (.node .nil
  0x120004000180000042102901fef3 .nil)))
  0x1b6a00180001b66d6d8800160016cc9800400220001b622180940d7ab (.node (.node (.node .nil
  0x8004f00100099c5d0002c0033af4000275631a046f66f7 .nil)
  0x1000bc00200158000004a12246373ff (.node .nil
  0x120000002280040023105901fed7 .nil))
  0x7c3aaac0e3aef7703d4002a3d59ef527913d498f6b54929eece6a43949c9c75633d2880007a309c9ce3a0382100b980 (.node (.node .nil
  0x271fb975f90b480099d28000a40cf79300011c7e0020800ab460221041bc6c .nil)
  0xd64800180010012c001a2140004004616046be6bf .nil)))))
  0x1fe900604011feb47fe07f6083c736b1cd883d40810dda40fe3bd406e47fa719181c4c3bd0389037639b08ef441e03c0040c02c (.node (.node (.node (.node (.node (.node .nil
  0x828c1758a2791cacc3eb5f54116452830fc154c50b0000e07256d1289cada12c4101e2b1 .nil)
  0x80048000da14f6e900010002d8b1db9c00011a28c9fe65 (.node .nil
  0x2c47c00057b768005a028c408000f718f3294001885200070ce3209402de47 .nil))
  0x110dd84350012c002ed3511c4002900010ace0026ee8880e3d10b7740040260061e178 (.node (.node .nil
  0x11400200118000004210a901ffd3 .nil)
  0x8009e002000ac00400152fbc000614031173bf (.node .nil
  0x800580020002c004000400000041104413e6fd .nil)))
  0x4dee506a6fda001135a542e0024073c47a65bf8004a9fb5bd916f69bf1873d37e22a10059c83 (.node (.node (.node .nil
  0x4004f00080096002000a400127f380040046146043753f .nil)
  0x80050000a6eda000535a80026c93800135e51812bcdb5f (.node .nil
  0x1000a8004000300080000122169fbbe .nil))
  0x6602af80e9823ef16213bdc2af230b40052e361c2c000b96e80052689150a055e3a62847c55e41d30abc62c415788e0eba90cb8447a040000004c0 (.node (.node .nil
  0x2db2d0005b6500020009fb260001000800211428a1de79 .nil)
  0x1000a40020014000800021220e7fcfb (.node .nil
  0x8009be730001c00400128003e2e3149403df57 .nil))))
  0x8004e00100094002001240029713a5fc0005185005b95f (.node (.node (.node (.node .nil
  0x460400090006d9ce000888880040020c43c0020185211fd78 .nil)
  0x4b7b93dd8a5000a5262ed54242c0004000a41c696b481892ce0000e28d2d602a1041bce0 (.node .nil
  0x200024004000080040020105211fdfc .nil))
  0x8004c000c47d711d0002a04e001444240003184181e2f7 (.node (.node .nil
  0x14000200128000004410ad00ffcf .nil)
  0x1000600006b7b40020022000064621429c0dfeb (.node .nil
  0x200030002001400000042100991eefb .nil)))
  0x2298b8002d2b634ac002b00034a54d2700025a2ed25094c5a2e0214041a1fc (.node (.node (.node .nil
  0x5fb675b400385d44dcc0027001707ca00188390005339180026de1201403de45 .nil)
  0x2d8d20020009c0040012800228a3145005fd57 (.node .nil
  0xdb78001800200088002002080022f60144b91eff8 .nil))
  0x33bc80af3b0bb558435714ac0034f755404000900053ecc40566a88e7e29f0b7d400202a006161b8 (.node (.node .nil
  0x3bf200085dac0048efa8004a0027f98eeca00115d8c00001c5424fed2 .nil)
  0x1bca00280006e9ed2488004e000d5798004ead20001eee11c1442df2d .nil))))
  0x6b640578a0080ae3b08a95874f37cac0026ed51e8400090009bb4c28002388a882800951032602e006121b8 (.node (.node (.node (.node (.node .nil
  0x675d10e70001c002002280040043155403fe57 .nil)
  0x9515ceba3020024c5b40028000a57ce000474897231d30a5463a60205011bc78 (.node .nil
  0x124004000380040026101215fd3f .nil))
  0x2808b201e0015800201aa001400d000280189fe64e90939c0000224461e2f8 (.node (.node .nil
  0x74dae00100095ce30001e8f60013738400001a2069bb3e .nil)
  0x800a000100114000bbf20002e563141502ffc7 (.node .nil
  0x8009e001001300020021000400411614636ff9 .nil)))
  0x117ec05f62b178cb457ad15f8bdd82b1162ac5862b15000060e917a8afd004b15898004c4128bac57233001004097 (.node (.node (.node .nil
  0x4c3d200100120000be9200080023141101fce7 .nil)
  0x54770000643d000151d9400099d2000566e3181104fec7 (.node .nil
  0x6bc4002c0006bbd6002001235d20001800223a2184981e6f3 .nil))
  0x1ad90d5e58414eb800540d6502c000ba048001200215089caa0020c8c8004026006125f8 (.node (.node .nil
  0x20002c002001500080007110291f37f .nil)
  0x5a7563abc004b0003b0d400024e9c002ec90c40400001c4441e37c (.node .nil
  0x110000002180000042102981ffe3 .nil))))
  0x154e0007094c004d55280054aa30011d5420012800153e31c14059b57 (.node (.node (.node (.node .nil
  0xba600066e6c000a2f6800065e9000880031b70800645201c4181ebf0 .nil)
  0x49e982794004d000278540014239d3a6000326b400441c121cdb2f (.node .nil
  0x33e2c0010005600200099ae6000200040042160945e7ab .nil))
  0x46ec000c8f3800145e9000080031e5080060860184191ebf8 (.node (.node .nil
  0x40027d7ac002b00100095d5d0002029a00130008004418011d72af .nil)
  0x800900006fe9c002002100080021161463fe79 (.node .nil
  0x20001c000002280040024101403ff4f .nil)))
  0x44b727b098a44b5b95d3f291f9b955000226299c76e411375d3fa02a0065e4ba (.node (.node (.node .nil
  0x8004ce4180056000e40a80033ef400027d631b046fe2f7 .nil)
  0x1000bc0020016000800081009916eff (.node .nil
  0x124002001380080005115005fd5f .nil))
  0x8004e00056ed42a5000269a60000800432601a1061b9fc (.node (.node .nil
  0xf1f8001a00100110004001179040001149613dfe9 .nil)
  0x1000a4000002300000040121265fdbe .nil)))))))

set_option maxRecDepth 100000 in
noncomputable def cN0111 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x108004000080080000105441fff8 .nil)
  0x2c5a0006542c0046001542c8002b078c00562b10006c5211c0901efa1 (.node .nil
  0x8009a00100114000c65200030363141101dfc7 .nil))
  0x1000c0002001680080007101040df7f (.node (.node .nil
  0x39460028000b946da0d800514190001b9460022d05400431cac2cde97 .nil)
  0x12f65e002291b80054f26309c000b5ec80050c270000c004c1b0aff400201c440126f4 (.node .nil
  0x25e0c00047c76f0a40027756b3aca0015de90001c1b1800384a1201402df45 .nil)))
  0x889268b55fe001400004d2757e8008aafb000914e64d11873c0042221085de43 (.node (.node (.node .nil
  0x1225824be0a3bb566ece43eb30bc10d121b00118c1b0a3143f6146128491166b9 .nil)
  0x20001c000002300080004109c05ff2f (.node .nil
  0x686c00070010008d9f9000100039f51000343211a2841ff29 .nil))
  0x48dd000091a94004001180024662146901fed3 (.node (.node .nil
  0xb11800180010012000200210003ada1140991eef9 .nil)
  0x1000b0004000580000047120463e77f (.node .nil
  0x80048f818000e001f7f98001e172f84c0023181001fe17 .nil))))
  0x8fb2e6c06c621371734486d1b1884d247b47ea0cee501390951d254749094600015b8828a2b1094b428a03810009c50 (.node (.node (.node (.node .nil
  0x10005800088fac004001444bc0003144981e6f7 .nil)
  0x26b610c273a105706549a6d34a8345292d9c4a01a26953134d3aa50cdae6c88a92698d23ec211223420a03c10049c82 (.node .nil
  0x140002001280000043109d04ffd7 .nil))
  0x3073441ac0007000c17cb0510010c00506f1000605a11c6881fe51 (.node (.node .nil
  0x8004e3f080018000e80a40035d1080080040180999adfc .nil)
  0xd3d69ac3372002766f4002d000b4cd4002cdd9f3720020800b37202114409b7c (.node .nil
  0x8004e3f180018000e92a40035c10800800401809a9adfc .nil)))
  0x8009e00100130000bed58c9c000814099166ff (.node (.node (.node .nil
  0x135144db66b2ceb44da78467001708493590010c005c1f100091361241403de61 .nil)
  0x2c93c165b921680016368b508000eb17c9094004b131800174e2201804de53 (.node .nil
  0x8004f93f800590b3000ac0010b53800179a6184443673f .nil))
  0x2a2ac0e2acbf351768a650011c548001a258c003467100028ca120a900ff81 (.node (.node .nil
  0x8009a000b859c0020022f72400031712addf57 .nil)
  0x1e36b0003ed540017cca00040023000800421a2463f2bb (.node .nil
  0x1000b4002001280000043101105dfd7 .nil)))))
  0x2283bcb0e57d60004b0ab2c1800545810001cafe57d08004a0e0204299637c (.node (.node (.node (.node (.node .nil
  0x5a737c9fc004c84f8005600185a9c001b1f36c7400051c4403671f .nil)
  0x2ea200080006e9e800137f4eded0009000374f1000ae7211c1442fe69 (.node .nil
  0xf3c8001a000528a4002002400040047161045dc7f .nil))
  0x8004c7c78005600075fa80024f70b9fc0000184441e3fc (.node (.node .nil
  0x11800400018004002210ad03ffb3 .nil)
  0x20002800200138008000510e401fb5f (.node .nil
  0x4baf78009756e000f27d80011518a9820020c66800201e14612ff8 .nil)))
  0x8009e002000b175600058001752116046367fd (.node (.node (.node .nil
  0x1000520010012252a000080040040155041fcfc .nil)
  0xc7f8001c002000a80020023aa5c0004161445bb6f (.node .nil
  0x1a89000b0001ea358005db2879680008f2900088005ea10800340201e09c1e6e8 .nil))
  0x9a1c606093b001340013413800a67e597ac60488eb88b8a67a0010ccec0000241610df48 (.node (.node .nil
  0x6dcc1ce1025433b6d1a00038c8f63250013214800218d8c0023251000464a1242880df41 .nil)
  0x3a9c000c00069bd2e950009dca20010800080601a08e9ed7c (.node .nil
  0x20003000200158000004612046fe7bf .nil))))
  0x503800a015d4feb40001974a85400280c48008ca0700114d929fd186240042241024dc93 (.node (.node (.node (.node .nil
  0x503b7ec6c004c0006dd572310001cc1a0021000a18611c4a916779 .nil)
  0x62d60000598a0002002280040043141104fed7 (.node .nil
  0x1000bc0020016000000471214636f7f .nil))
  0x8b0c57d914f0012e2bb15b5000a21a98948008f15983e9800510d141f621a0244211e13a (.node (.node .nil
  0x1380040005000800001221a9bbfe .nil)
  0x8002c000364d60006c9a1b360001000800211609e1e6f9 (.node .nil
  0x56678000adbad000597ce002b3e96d220012765400031c2a8cdf47 .nil)))
  0x6c5800180006c4a00040013b61c00011608e9ee7d (.node (.node (.node .nil
  0x800500010009a002001157f400118b280002189626dfd3 .nil)
  0x1000a4004000400000040105015fcfe (.node .nil
  0x59763abc0049000ba0cfb9f00014005ebd0800a28a01c5001ed5c .nil))
  0x2aab038ad4bdd5510002800154d48006a925a91800875433c98800079109dd4e2a0282180b9d0 (.node (.node .nil
  0x784d37a300023c22000380040046141011fc3f .nil)
  0x1d48b1e2a0015bebc00490013b850000d3399c82e150bebdc2a0220061e4bc .nil)))))
  0x15c1b0c03e425b78d9462ed0a8096d836318aac62636350c4c6c271af8004a0001ae8c37a1500854037a03084004354 (.node (.node (.node (.node (.node (.node .nil
  0x361e0005800a08ead7f8009000282a9a09e0001800361a21c4101f2b3 .nil)
  0x8009b6c50001c002002280040044162801df4f (.node .nil
  0x616c00270010008a0005e09000184318003cbe1185403ff45 .nil))
  0xf1d6feb1bf6f1b58000952a1e3b77d00026f399b96ddf10eedb9612a0463e2b9 (.node (.node .nil
  0x20004000200120000004210a9c0ffeb .nil)
  0x114000002200000043105101ffc7 (.node .nil
  0x8009e00100130002002400038b6316146f6ef7 .nil)))
  0x20002800400048004002710d215f97f (.node (.node (.node .nil
  0x8004ade58000fb9700018001277080080040186019fb3c .nil)
  0x124002001400000042101115fcfb (.node .nil
  0x1000a4000002380000040121065fd7e .nil))
  0x4abd128f0001c002002280040043155001fe57 (.node (.node .nil
  0x2cc60028000acc6db2f80010002b4196cb20002595c00231c288cdec7 .nil)
  0x695d9a5b00024002002100080020161065edfa (.node .nil
  0x6184a000f8a90002002180030b62145503ffc3 .nil))))
  0x444800208e3000200040012800800231450acfed7 (.node (.node (.node (.node .nil
  0x1000b0000002580000042104b91e7fb .nil)
  0x1000b4002001280000044129503dfcf (.node .nil
  0x14000400070000004b0008005400000118002001200000043106400b3a7 .nil))
  0x12d75e00087fb16ba0025c3f56bea87c80090559596980010f32c3bc00232441056297 (.node (.node .nil
  0x1567ab2bba3200065724002a0005585355f00018003d130d2040040200129a9bc .nil)
  0x59e778008706e00134f58d5f0002c004bcf08e0c00201e444127fc (.node .nil
  0x8009e002000ac00400150534000614031d73bf .nil)))
  0x2b8361807d84b6f67a8009a15012db04b69b058009008a3650d84e35f0001437a1500854037a02c8400435c (.node (.node (.node .nil
  0x100051bff000100020021cd840002161447fee3 .nil)
  0x8004a0010009000159698000a272e33c0023185105fa97 (.node .nil
  0x7ad5800100124004001380020fa6145213ed3f .nil))
  0x1ad8a95e58014eb80047ed65384002b0001f4d40470002432629f08a74326026006121fc (.node (.node .nil
  0x528878e01e34ceb400175f48002ef280f18008e41551694004439200042de3241004dc47 .nil)
  0x8005a000001280020013800000441212c5db6f .nil))))
  0x725396c0e5e73370000e7ab39d9ce5472f39ba4e6a73339cc4e5e63929cb4a72539590e5272719c94e462382002b103 (.node (.node (.node (.node (.node .nil
  0x20001c002001280000043106801ff57 .nil)
  0x48e78238c004d00026d4e002365953ea001226a400031c128cdf47 (.node .nil
  0x200020004000380040026101015fe3f .nil))
  0x3fd400290010009000027c90002eb1100080040185045fcea (.node (.node .nil
  0x8004f001000994df0002e75e001152fc00001a046567fa .nil)
  0x20001c00200120000004310ac01ff67 (.node .nil
  0x1000b8000002100040020121465bffa .nil)))
  0xcb22ad780085c6e000b0a58c2716ca525e0024000584a6000308c8c0f0008d8420020948d46202850012ca4 (.node (.node (.node .nil
  0xa857a301d319f5e2c419f386442a16800b80aca1a800166c5150a05423a628b110b041d30a8462c41508a77aba90cb84002038040006c0 .nil)
  0xc85800200003a3a0004001380080024141044fe6f (.node .nil
  0x642d2000e9da00020023b8d40004161045fc6f .nil))
  0x227e2e3049da27da0009e9b000467d30f1e67e533ec5c486d71e38e7a200214f3c0021281602cf81 (.node (.node .nil
  0x11c002001280080004122a9dff4f .nil)
  0x1b1a00253cec00077498004ce9100108000e2d08009b1a01e2061fb38 (.node .nil
  0x3dc200060004004b0008009000100118001f1b200080023144403e6a7 .nil))))
  0x24c1bd30a001585fc004a0002a1d21d9000a13b6a4932a24000320010570b7 (.node (.node (.node (.node .nil
  0x1782c0010008eeaf00094001b95180037221185403ef55 .nil)
  0x280004002f0010001a001000ac00400050008000410869c53ef (.node .nil
  0x200038002001500000047115445bb7f .nil))
  0x203a00248009d0a80001404c0008918a3a200008008bb601c5041fcb8 (.node (.node .nil
  0x1000bc002001600080001100b996ffd .nil)
  0x8004c6f180056000d18a8001a2f380007a211a0463e37d (.node .nil
  0x120000002200040023101503fee7 .nil)))
  0xe0d00130004e0d5b875c629001103d00007119dbe2e1d3103dc3a2220063e43b (.node (.node (.node .nil
  0x800a1c77000378ea00030008002414261adfaf .nil)
  0x138002001480040028105045bcff (.node .nil
  0x73aecdef800160020011f67600128003d923194403e757 .nil))
  0x2ace0027000aafe93f18004d5c9000100015bd0d71c00201c2909bdac (.node (.node .nil
  0x9a1ddde0bfa454bbbf60026df9400090015dccabfaf1a9264ab9114f1400402412149dca .nil)
  0x35be000800055ba9000d68500027259dc7e00120001fb601c1044fc6e .nil))))))
  0x98c4b3012c8925a2610002837a171489744b6812f8004e1bd12c94004149209744b63289004d847 (.node (.node (.node (.node (.node (.node (.node .nil
  0x1000a0000002380000046105045fe3f .nil)
  0x86300142cca8636da1c0008b42da0cb68100012cae0021d9640022202884dec3 (.node .nil
  0x1000600010011708e000260ec000314560effc7 .nil))
  0x106d8eef00024004001080080020145241edfc (.node (.node .nil
  0x343f850ec00070013374a001a1b9000399f180019be21cac00ff43 .nil)
  0x4c3b7e5c4002b62680094000cb7a589200042fbc00461c011170bf (.node .nil
  0x8004de248000e001675940030bf20003dae3181403df47 .nil)))
  0x4e000800520020002000400028004002312102dbcd7 (.node (.node (.node .nil
  0x124002001400000042115911fcfb .nil)
  0xc718000e000c6b98004001200031c23141005ff27 (.node .nil
  0x80094000f4da40040013b7bc00001620e9f97e .nil))
  0x4002780064deb00049b5452f000a400064938004a5e6186043713f (.node (.node .nil
  0x80094002000a0002002375f40003141101fab7 .nil)
  0x69354002000a4001a4940008002616206ff8bf (.node .nil
  0x14000200120008000210d616ffeb .nil))))
  0x8004e000a5dd4002001252f2000400013026185015b8bf (.node (.node (.node (.node .nil
  0x59358008002a000800920010011dcfa000280040040146001f15e .nil)
  0x2bc1417ec0047000cd4ca0028448c0011071000306611c5403fe51 (.node .nil
  0x64ed0000c9c940040011800316a2141105fed3 .nil))
  0x8004f324800180020012c0010b550000b86618444363bf (.node (.node .nil
  0xae9c289e79370002b1a9000f434b5170010eba27931000a89e0202980bdd2 .nil)
  0x1000b8004000080040020135441bffc (.node .nil
  0x10005c00100126b820003753c0000142929bdbe .nil)))
  0x2657c120c33b7800995ed4830005800219da0004caf2b2b595632089804ed7 (.node (.node (.node .nil
  0x2686002860ec004d000cc9cb2f50011264a00114f1400001c1614dfca .nil)
  0xc9bc00019357000533a90012cc5099d0011c0039332e4c400431c1004bc57 (.node .nil
  0x8004fc6780056002001284fe00042e2c002618411572bf .nil))
  0xe4a72d8529dc22e39db80d54a7a5aa4e6a4b939cc694e63929cb4a72539590e5272519c94e462342002b903 (.node (.node .nil
  0x777d0000eee94001ddb200040043141503fec7 .nil)
  0x574363814002b00037fd40007679c0023d1100087a211e0463e379 .nil))))
  0x45e578004ca2b32799354599323a4c9664939914a9e62cc991ca6453218cc8263f118f4c7603060017112 (.node (.node (.node (.node (.node .nil
  0x8004f000c2fd80020011e1660012800213e31854036f57 .nil)
  0x32ed80002f2290009f5500019769400178f2000ab5231c1100fcc7 (.node .nil
  0x20003400400030004002410121ddfaf .nil))
  0x86600280005f92d272800183a90012897600038ebc8466219908c840b6bf88004ef30800875202c0040cb28 (.node (.node .nil
  0x1e68c2976000480069466001732ca001a48900054871800a8ee220a902fd83 .nil)
  0x59870000b2d5a00018aa0004002280058ee318ad00ded7 (.node .nil
  0x11400000220000004310a901ffc7 .nil)))
  0x4bf5780097dec000afcd6bf10002858200140aec00031c018162f7 (.node (.node (.node .nil
  0x10001400000124002001380080005116001f95f .nil)
  0x8009a002000940040011e3dc00021612a5dfd3 (.node .nil
  0x80099a7d0002c0020020eb340000160461e7fc .nil))
  0x4e8570001256a9c8800120006358a71e000080092e201c5041b9f8 (.node (.node .nil
  0x523780008f52d00176bca000ed59000227518000d6221c2900dfc3 .nil)
  0x80098eaf0002c000ebb380034e61144443e77d (.node .nil
  0x130002001380080005105403ef5f .nil))))
  0x800a0002000b54ae000500080027149444db7f (.node (.node (.node (.node .nil
  0xdc3800060020008800127d0800236a0146981fff0 .nil)
  0x138002001480040028121065bcff (.node .nil
  0x8004e00067554000cdd9f3ba001080073ba0195441bb7c .nil))
  0x22d8bcb6600164624002a8d28000e585001080031a30800a0f202042916b78 (.node (.node .nil
  0x74fc002e001000935c10009ba7a0002571c0000182909bdae .nil)
  0x686c00100010008d9fb000900039f31000342e1182940ffa9 (.node .nil
  0x1000a00000023800000431228edfe77 .nil)))
  0x4de56378c004b000378540006ef9c000ddd30001bb611e0463e33d (.node (.node (.node .nil
  0x4eb78bf019e2245e935448b40052e764efc000b9ddcebd13ad48894da200024c96756328040e46c7 .nil)
  0x4bc18000977ed5dd8004eead000940019511800179611c1402df55 (.node .nil
  0x120004000180000042115901fef3 .nil))
  0x36e6b23038a9e95c7153d499b7b58f2d3c4e2a4001561474f13d28800157708004e3a0282900bf80 (.node (.node .nil
  0x1e2d4800988a8000789cc000bd494001e1b2784400431c1101fc87 .nil)
  0x4002500034329d688004e0017e09b59e00020001f7e21a2041f92b .nil)))))
  0x104c86ec21a904564291e2a88e2433491bc85e721691b4c06f1de887e23d908f148520420061e138 (.node (.node (.node (.node (.node (.node .nil
  0x130004000480040027105213ed7f .nil)
  0x8004c000dc3d770d00028004002100050de1190391e3f9 (.node .nil
  0x1000c0002001680080007109442df7f .nil))
  0x200280004004d7a5800160010012800400138001e7e41402c4d36f (.node (.node .nil
  0x14000200128000004410ad02ffcf .nil)
  0xd3b5e0bc004bc1631fc000b0012f7cf08300094001981180032fe12044036755 (.node .nil
  0x20001400400020008000312268bffc7 .nil)))
  0x8004e000a5dd4b8f000a4000b8d300012f20185215b9be (.node (.node (.node .nil
  0x20000c002001100000040106981fff2 .nil)
  0x80050000aa05a00053f98004002280042d64181904df8f (.node .nil
  0x130002001080080000121461effc .nil))
  0x25ee0028000a5eed97b8008b2f50010e5e600114bc400011c1622dfd1 (.node (.node .nil
  0x1000b4000002380040024102a9ddf6f .nil)
  0x96001000a8000002380080000106441f37e (.node .nil
  0x100052000f3d9c004001080040040165041fd7c .nil))))
  0x24f4c00009e7727953c6d000a78520024239d3a20023277c004420121c9d2f (.node (.node (.node (.node .nil
  0x6dad80008b89c001b65100040041145613ef79 .nil)
  0x62adc00100124002002380040046145215bd3f (.node .nil
  0x1000b8000002500000040105445bbfe .nil))
  0x100016001000a8004000380080000104299f37e (.node (.node .nil
  0x6b02eabf800547bb00018001d230f4840020182129bbbc .nil)
  0x100060000cf9b4002002300040044142940dfaf (.node .nil
  0x1000a8004000400040026101111fabf .nil)))
  0x2a94b2ee5c38009a0024b0a83dab634aa8d8d676a58004a0006a48c2dac650af042da02810019954 (.node (.node (.node .nil
  0x8009c000cbdab2fa000480012e20145045b9fe .nil)
  0x652400082688004ca0300010000f271800800421a1045fea3 (.node .nil
  0x50437edfc002c001410d000264a88003b7b0800243e01c49916ef8 .nil))
  0x23b9baa4e00065494002aa908000f51b0000800351508008ee60200091ab78 (.node (.node .nil
  0x5c318000ae66d0012444b2f10009264a0011ceec00021c1606dfc3 .nil)
  0x8004cd3e80056000d5ea8002e1b0e8bc00001a0461e3fc .nil))))
  0x4069ffe080b0fabca0e7ff6a024296c403a01568033fea8fee80141ffcffa73fb9fecc7f93fb9438e50721fd40001380018420d (.node (.node (.node (.node (.node .nil
  0x8009e0005cab00020025c3dc0006144b1567bf .nil)
  0x1482e03635ddb9782bbf6aeeefee75ea8004a000bfa8c004bcb0aef400202414009f54 (.node .nil
  0x120000002200040023105105fee7 .nil))
  0x1280b09fe0005c06400290013a050000759889f20020c0540040204041e4f8 (.node (.node .nil
  0x67790d5e00221bb39e60005d3d4002900073c4e00266b89caaba90b35c00402600616578 .nil)
  0x12800400008004002010d441fbfc (.node .nil
  0x8009c002000aab120003f3ec0000142099bb7e .nil)))
  0xca637b78cb4576d0011535837b196ac65e37b500018ce917ab19502bb1bd98002c4128bac00432c01014097 (.node (.node (.node .nil
  0x43f37000305aae098001200097d8c0032f9100093ee01e1265b9f2 .nil)
  0xc8d800109ff000100004d11800800221610c5fee3 (.node .nil
  0xd7d800160010012b5fe000400080026144111f2bf .nil))
  0x3819c0606ff8743682a6f149bec004837b8000d40f37a9683a00121bc681e324a80cdc87 (.node (.node .nil
  0x5d6580007b8ad000d7e58002c3f2f0fc0025770c00471d02bcc37f .nil)
  0xdc700140004db76800475e86d08008f9f722391b164431000872e12428c0de69 (.node .nil
  0x8009befb0001c002002280040044141005df4f .nil))))
  0x83400500012855c195500b40021955000943295048634cac10011431aabf1a7d540222812249993 (.node (.node (.node (.node .nil
  0x178200248009d0a77628004a0002cb8cbce002080096c601c5001fd54 .nil)
  0x27e52002000a00020023000316e2161065fcbb (.node .nil
  0x681c0010cff80018d930009000400210005ade11809c0efe9 .nil))
  0x34ecc02f001180592050002c0045ff417ee40675e6aff4a5237618c0025450c7fc00002844016654 (.node (.node .nil
  0x800a0001001340015fb38003ac251512bcdf5f .nil)
  0x1000a0002001100080001121463fef9 (.node .nil
  0x7bd60001001100040011709c0000145614ffea .nil)))
  0x126c8fec22d92e5600222da891ea534916dbbe8000b9e4ce77000109ae49b0926d38202a0041e0ac (.node (.node (.node .nil
  0xcf123cbc004ee170005206c15180052002151a285a0020aead37a02210612cfc .nil)
  0x200278008002c29180016002000a0a4600018001836114440366f5 (.node .nil
  0x43c778006e9ac0012ead0000dfc8c004bab1376400411e14636ef1 .nil))
  0x800500010009a9a7000180026cb29b24002418121cdf8f (.node (.node .nil
  0xbc2800a02ca482b9fe77316cbc40048f228008abfaf218d20a00214b4c00202414249ed2 .nil)
  0x6002c7ff80016002001200040021000800411a4463e6f9 .nil)))))))

noncomputable def cN011 : BT :=
  .node cN0110 0x18509bc00041817860c2eae09b85e5a181000ac2fe17d505ec2ea90bc85dce1750b99829e1372053c26a2340214112b cN0111

noncomputable def cN01 : BT :=
  .node cN010 0x550186005f012bc0500757029c072d00d032580c9065ac06a0c95032418e9062814500c30609c0ea078282a8092403c0104604c0248804a028080a004a06800000040 cN011

noncomputable def cN0 : BT :=
  .node cN00 0x7e0218000806ef01e80c5c03b01cb406e001580d4062a01980c5202f016a00560293809c04a60118084a01f00b9003a01b1806402e26800041003 cN01

set_option maxRecDepth 100000 in
noncomputable def cN1000 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x100058002000ac001ae3500009d21164463e3fd .nil)
  0xd12428c12ac00278005a24d4ab00098000402ad0a20023d79c0001200ab8477d (.node .nil
  0x445c0029888800100015ce9c004002080080040185011fc7c .nil))
  0x743800180006c4a40040013b94400011608e9ed7d (.node (.node .nil
  0x67792a5fc91d4ab391efb35bea69ba80017234cfadd5f89caefad0f22c00002e046166b8 .nil)
  0xa0001000b800400060004002b0000009400200024002001200000043104000a1e7 (.node .nil
  0x4e6770003c8aa0012ec50000e008c004bb116ffc00401e1465baf2 .nil)))
  0x285c00500002b2dc195558b4002ac94800432a755c8008ca0d4ef953bea0d1a36d41622812249d13 (.node (.node (.node .nil
  0x8004f0010009914d0002c002bc90af7c000018444167fc .nil)
  0xc6080010002000980009f9180040042161065feb3 (.node .nil
  0x1340020012000000421229c1dfeb .nil))
  0x108d20dbc004eb761654000b901800520025efa1d62bc90af7c004020404164fc (.node (.node .nil
  0x8004f0000615bd69000ac004002527cc00271a02bd537f .nil)
  0x12400000238008000612206bfd3f (.node .nil
  0x4b3568003c0e9f7c8004e002c0a94002b6d20003dee31c1005dd47 .nil))))
  0x76e83b8146c21ad42280018843420a107e83d38edd076541ca0dc88354198d05e831120bd05a1480880ce41 (.node (.node (.node (.node .nil
  0x1883b220a000580063b682fdbaeceeaf9a894004ebd180021c21204403e655 .nil)
  0x48f2e5d7800520020012285a0000800537a01a1061bcfc (.node .nil
  0x10005b901000280040013e4140005149405db5f .nil))
  0x102d0013000302b5c0a4000a813c0950000811960420011800203e2204181e2d3 (.node (.node .nil
  0xcef1e8bd75b743653e4002b00053d54000e779c00429d11cfc53e12204636379 .nil)
  0x80050cd68005a0020011c00387d0a5540000189440df7c (.node .nil
  0x8004eac5800547b70001c001cfd080080040182099bb7c .nil)))
  0x58bb00009f35a00200114000beb20000ce63181100dfc7 (.node (.node (.node .nil
  0x8009c000e0bab816000080040040161661bbfc .nil)
  0x800a000100134004001280013264149d04dfcf (.node .nil
  0x360e0016000360ab001410d10490001c00512f1000a25e11c4891e679 .nil))
  0x8004d00100093429000a284a0012800800431aa8addcd7 (.node (.node .nil
  0x400080000004c00080056002000280020012000800031103cce3e7 .nil)
  0x742680010008ef0100008004002080033ee01a28e1fe78 (.node .nil
  0x80090000f7f98001f01280080023141101fe97 .nil)))))
  0x12ac95ec25692ad64a91e4a494e3c54000494a72519284c40f24f887da3dd08f147c203e0061e438 (.node (.node (.node (.node (.node .nil
  0x8004f001000990850002c000bdf3800179a1184443677d .nil)
  0x11021cf7a225a1cd685203581cfb31ada1c1cf55c9c0048b92873ce151b019501b72322035b0e32e008d4247 (.node .nil
  0x2685c1a12d07680059fe8c438004e955c3d940049551800310a1209402de55 .nil))
  0x11c002001080080000105641ff7c (.node (.node .nil
  0x800100000009c001000a8002001300040024102142bbaf .nil)
  0x800a000100134004001280017ee4142980dfcf (.node .nil
  0x13000200140000004313146feef7 .nil)))
  0x10005c00100128000b8f380012f60145615bb7e (.node (.node (.node .nil
  0x1000540020009a502000100080020146111fbba .nil)
  0x1000b4002001280000044101905dfcf (.node .nil
  0x6a240010d3d8004800200108001a8b080033fe01829c0ffe8 .nil))
  0x43f370002612a983800120003408a5f6000080093ee01e1261b9f8 (.node (.node .nil
  0x140004000680080004102a9cdfef .nil)
  0x3a158f8f00024004001080080020145041edfc (.node .nil
  0x124004000400000046101115fcbf .nil))))
  0x1001400020027a7c4000d001000569f1000293de00030008002414821c53af (.node (.node (.node (.node .nil
  0x445c0049000c454e001888997260020800b15601c5211fd3c .nil)
  0x800940004c6a5316000400040046141115f8bf (.node .nil
  0x8004f000c22580015dc9e10a0002800213e11854036f5d .nil))
  0x8004f001000980008a0ae27e00108000c1a0184b9967fc (.node (.node .nil
  0x47aeee99800154e300008001d2b0800800401a21e1bbf8 .nil)
  0xcfa800219f30001c002002300080024142840ff2f (.node .nil
  0x200030002001400080003110981eef7 .nil)))
  0x8009e002000b17860005800179e116444367fd (.node (.node (.node .nil
  0x69abafde8585efba4ff8236713c002b000712cc0015e88b89b0b50ce1c002024444127b8 .nil)
  0x57cd6abfc0006ca48004aabd000914e60021a9cc00421e1205df83 (.node .nil
  0x636a8dbf8000600200108001eb9080020be0186981fef0 .nil))
  0x12400000208004002010a999fdfc (.node (.node .nil
  0x4a2d68003c0e85498004e00251694002b6120003c0a31c1005de47 .nil)
  0x200040000002300040024101542ffaf .nil)))))
  0x104dde28b140b851200158a1c50aa1418a05227f13e9c4f6279300004ee02c4215313e (.node (.node (.node (.node (.node (.node .nil
  0x200030004000100040021104991eff9 .nil)
  0x434d9fe1665434b6d2a0006000acbe7b49d96cb6910011106a0001da3c0001240a88cf45 (.node .nil
  0x10004e00200094001089200030621145403ff4d .nil))
  0x800a0001001346460003800088e41428c0df6f (.node (.node .nil
  0x800a0001001140020022000288a214a980ffcb .nil)
  0xc3f5fabc002c47658f57dab18e80094309000a057600230c14000320010162b7 (.node .nil
  0x88b800100010011c0020020cd440000145411fe7c .nil)))
  0x2d2600005a3b8002b454800968684ce8008e0015a09567e0021800167a2201004bc53 (.node (.node (.node .nil
  0x49050000dde94004001180037762155901fed3 .nil)
  0x145a9000e35d18ef0001c0038e9200080043181005fc67 (.node .nil
  0x200018002001100000040122961ffba .nil))
  0x1164de001939ac00526d514bc00490009924e0012cc98c7a000294bc00401c6001711e (.node (.node .nil
  0x80090001001100020021800191a2142981fee3 .nil)
  0x120000002380000046121065fe3f (.node .nil
  0x8009c00100120002002100080020161465befa .nil))))
  0x49978096c000e4cb8009a995000a93260023a64400051c14049b5f (.node (.node (.node (.node .nil
  0x1000bc002001600080001104b996ffd .nil)
  0x80048001000880020010f0aa0011614c00011a5443fee1 (.node .nil
  0x1000b8000002500080009125255b9ff .nil))
  0x50277800218ac852800970c3001280010c149d5800261c431161bf (.node (.node .nil
  0x8004e3f0800140003dba400153709dd40020182199b9fc .nil)
  0x16e0962b80032c5566ec0049000b4aced4500015a3600208009a360215001b95c (.node .nil
  0x8009c000f74a7a820001000800201629e1bdfa .nil)))
  0x10d1e034765ab596e0005000067e865e8008e0011a49866e00228004662324a400da17 (.node (.node (.node .nil
  0x1000b400200128008000412161fdfcf .nil)
  0x64ee000100114002002180016622141104ffd3 (.node .nil
  0x444d8002000ac0040015409c0007144291e37f .nil))
  0x456880ef2bf1cfdc57ea62b0e9e00258000e96a3a4800520003a29c80eb3311cfd66602a0065217a (.node (.node .nil
  0x11c000002100040021121463ff79 .nil)
  0x3d14000d00080094000d50a4002002380080026141245d93f .nil))))
  0x10be602f933cb40000c748004cf6800119e4a00033b90cea67318000ce22241100dcc3 (.node (.node (.node (.node (.node .nil
  0x1000bc00000260000004b104b9167ff .nil)
  0xbd3c00017a54de8cf9a8bd08000e001bc79800379f2de740043201000fc17 (.node .nil
  0x124002001300000042125265fdbb .nil))
  0x400500010005a00020eb000041d480080027141040cd7f (.node (.node .nil
  0x8004e000d32d4002001240021933accc00041a1045b96f .nil)
  0x12000000228004002310ed01fed7 (.node .nil
  0x20004000000230004002410ad42ffaf .nil)))
  0x8cbe02c915fbc65a31d68b1c004c0000b15632715fa0004bf128c757ee324098046d7 (.node (.node (.node .nil
  0x6fd512bf0001c002002280040043156801fe57 .nil)
  0x200180008000e0008005a0020002c0020015000000451006bc93df (.node .nil
  0x11c002001080080000121461ff7c .nil))
  0x14e60028238c004d4da8000c002365953ea00121ff400031c120cdf87 (.node (.node .nil
  0x85d648c00047a56dad4000715f89d4c323b1594002c8520003b623202800df07 .nil)
  0x74eac7c88001600075f9c003a730baf40000184441e77c (.node .nil
  0x676580010011fd8e00028003d961155403ef5d .nil))))
  0x1078e01e3123b4000a65480054c680012984a00052f914ba9c51800530e2241104dcc3 (.node (.node (.node (.node .nil
  0x31bd400037065dbf8004600284b88001b89080020d601c6981fed0 .nil)
  0x1000c0000002680080005101104dfdf (.node .nil
  0x658ee69a80052000ce09f38e001080080040195041bd7c .nil))
  0x8009e52f0003000400158001792a14444363ff (.node (.node .nil
  0x1cb5e82b8001d4d48003a965001545c9517ae08eb83d491000ba8e0202981bdc2 .nil)
  0x8009ba030001c00200220001b8a21628c1df6b (.node .nil
  0x13000200158008000a1103bde3ff .nil)))
  0x1fdb7f58dfb6fcac000df751174004900137d50df36f398772ddf10eec77212e0063e0b9 (.node (.node (.node .nil
  0x200178004002d000800560000012800200128008000410240f53cf .nil)
  0x1000bc0020016000000411254436ffd (.node .nil
  0x8004ff5b8005800200120002c951000377e01849916efa .nil))
  0x8009d59f0002800159d0800800201621a9bbfc (.node (.node .nil
  0x48e78000af8ad0001ff4e9a90001800284729b2400441c121cdf0f .nil)
  0x690c002a1eb8004ce2b00010004002100075a201a2141fbaa .nil))))))
  0x58c2cf00de86edc1670b1b43821bf506f437690b384e501b90b19c0041b73057c2724301044982f (.node (.node (.node (.node (.node (.node (.node .nil
  0x35e2002600075debd76800150270012204200018000ada21c4181e2f3 .nil)
  0x12075f63b000b000481d4205e6f66af9afcc8bed40b8c004c8b1000991612409016ea1 (.node .nil
  0x8009c000bfb8b89a000080080020145441bff8 .nil))
  0x1000c0002001680080007102840df7f (.node (.node .nil
  0xe060028000a1d0d0011bfd2d38000a284a0022d04400431ca8acdcd7 .nil)
  0x196455af0010b8dc001cb3b184e0024e59400280003094cc0f0000d7360020948f1b202450012cb4 (.node .nil
  0xf318001a00100110004001170c40001141613dfe9 .nil)))
  0x2552c0004b0b6800561281108000ea5758394002b052000932a3209c04de47 (.node (.node (.node .nil
  0x52197c884002b0006ed53213000a00052193000241a21c491174bb .nil)
  0x80094000c67a56b6000400040046145115f8bf (.node .nil
  0x12c00000250000004612246bf3bf .nil))
  0x8a2af9238005907928aa238a00139454c3a6001186cb21f9228e28662910008c5212848016e11 (.node (.node .nil
  0x1000a0002001100000041102991fef9 .nil)
  0x348200060005f4eb7d680092001744a1be60023373400421e0063e4bb (.node .nil
  0x20001c000002280040024101001ff4f .nil))))
  0x136977606c70eab832a46369a541a29094a44d00d108f988c69192847cbba4454918c691f4668923a000099f420a04010009c80 (.node (.node (.node (.node .nil
  0x800490010009000075b9b69e00008004bb60185041fcbc .nil)
  0x160660c5d347b40022f34000018e61789a3ca001346900042e91800302e2241100de83 (.node .nil
  0x724f0000e495a0020011400216b180013422181904dfd3 .nil))
  0x8005e001000b00040004000000411054136efd (.node (.node .nil
  0x5519754a4000a000566535430000800151309dd400401c2191b9f8 .nil)
  0xd3d69ac00052c77670c002d69980092002ce09f37e0020800b37e02110409d7c (.node .nil
  0x745dc002000aab2a000374840000142129bbbe .nil)))
  0x1000c00000026800000441029c0dfef (.node (.node (.node .nil
  0x88d0014126a88d6cbc400289aea444a9050009264a0021cb9c0002201406dec3 .nil)
  0x2c850000c9090004001180014962141905fee3 (.node .nil
  0x80094000d7da614a000400040046145111f8bf .nil))
  0x5475851e4000aa3b8004e002a3a94005473200028e231ca402fb47 (.node (.node .nil
  0x8000d00100016001000a800400038004002512029dd35f .nil)
  0x352ac0010009000178c89bb20010b7ec00001a1461eef8 .nil))))
  0x40a1796ccb7ec2d696f565bb2d6a8b565b9496d4b4a72db9684c09d2b488ab659d0966cb6a04042116138 (.node (.node (.node (.node (.node .nil
  0x8009e00100130000c955c30c000814499166ff .nil)
  0x29443c700f18865a00045aa40022154070c004720a8914a0021099000416f180042de2281004dc43 (.node .nil
  0x80048ba6800080016fe8e6c200114d7400011a1443fee1 .nil))
  0x3e9520010012000044b3be8c00021620e5fc7b (.node (.node .nil
  0x799b0000f34ca000a479000347d180028ee218ad02ffc3 .nil)
  0x800a0002000b40040013800330e614ac40df3f (.node .nil
  0x1000a000400030000004312ac6dfeb7 .nil)))
  0x8004f0010009c0015d7b00040020aeac00201a14612ffc (.node (.node (.node .nil
  0x269db37b2001580037aea00114c4fbd500094001bd31800254a1214403e355 .nil)
  0x1000b4002001280000043109d05dfd7 (.node .nil
  0x11c004000300000044105245ff2f .nil))
  0x29acc128334f6cd5c00280014cfcf3559a99265f35114c9e69e1241412de69 (.node (.node .nil
  0x8004f000313580015f6aed5200040c74002618091166bf .nil)
  0x100054e9100018001a6d080080020162169fbbc (.node .nil
  0x6a24000c76c80008e9500088003ea10800340e01a09c1efe8 .nil))))
  0x259511b846ea295087d44e909b80050a2309e9c004a25306840003285005b837 (.node (.node (.node (.node .nil
  0x8004f8b080059b7b00028004002100076f201843916bfa .nil)
  0x1000a4002001400080003109905fcf7 (.node .nil
  0xbabef6c00055a578006b4acb95aeacecd9001159b200220003d1212014026f4d .nil))
  0x5872beb00025b1596bc002a8b78000e5078138800515908004a0e0204291e378 (.node (.node .nil
  0x74edc001001240020023d32c0004161045bd6f .nil)
  0x1a01000433fe001600033fab000e7f50d9d00091b360021000875611c09c0e6e9 (.node .nil
  0x1d7fb0abc002c4f600097e6bb548009031d00118001da12da8c00232009016697 .nil)))
  0x800a000100135b32000380040044141840df6f (.node (.node (.node .nil
  0x8004f000f15560019d3a00040023000274231a246b76b7 .nil)
  0x4aa38000b23ad5d080014b9f0009c37a001280004b631c9404db57 (.node .nil
  0x8009e002000af75e00040008002614491176bf .nil))
  0x1c574b185194f4ae3ed800547aba9da4f227a933f0ce5a57159cac87293938eaae7a511c9cf4a0342100b982 (.node (.node .nil
  0x124004000380040026101211fd3f .nil)
  0x1240000024000000471220edfc7f .nil)))))
  0x8722f1ca8e4dc0021c8b071e0015800071aa1c5800523891c3a070238508e0c70202a404120fc (.node (.node (.node (.node (.node (.node .nil
  0x6c4d000082a94004001180032ee2145101fed3 .nil)
  0x5b440008b678000b6cd000100040021d98c00221a2885fec3 (.node .nil
  0x800500010009b8710009d2aa000280030de1189402df5d .nil))
  0xdfd793a48feed540009c9e678480008001792889a60000b7f53820261041fca8 (.node (.node .nil
  0x39729e5b8004f4490001288e0011000800411aa8c1fd69 .nil)
  0x124002001400080003111101fcf7 (.node .nil
  0x400278007970c001000900009e4900025231000800411854136ee9 .nil)))
  0x1000b4002001280000044129905dfcf (.node (.node (.node .nil
  0x80093b4900020000b9d300024c20145015fcbe .nil)
  0x4a91800095d2d0012ba4a000c78900029c5180014d221c1104dfc3 (.node .nil
  0x80092000d2ca0001a4d3e984000616206ffc3f .nil))
  0x25860005000258690004b0512bf0009c0040022800657a3196001f857 (.node (.node .nil
  0xec88001168500016daa00020008002316288dfec7 .nil)
  0x1000160020001c002001300000042120865f73b (.node .nil
  0x110002001100080001105613ffe9 .nil))))
  0x29c17000137ea0cc800920020c9a000215f3061c00041e1045b8af (.node (.node (.node (.node .nil
  0x13000200158008000a104395e3ff .nil)
  0x313aec4d8001a001528a400400240005aa271a10459c7f (.node .nil
  0x2c2d700012bec5ec800522ad0002312a0010800b12601c5011acfc .nil))
  0x32a893de24f000ac4ae55f500021fe987d80090b8b12b980010f52c3c400232441057097 (.node (.node .nil
  0x1567ac0b8fba00150006afa9e8f8004dd19000100015570d56c0020202109b9ac .nil)
  0xd3d6a8bebe8bc370005acac6af800520026ada1ac20020af0daa202250412cfc (.node .nil
  0x800a000100134001d615000400471512bcdb7f .nil)))
  0x2685c1a12d076b41400476818004a0004a78c002d010b3fc0000209400df54 (.node (.node (.node .nil
  0x110002001100080001125653ffe9 .nil)
  0x20001c002001280000043105005ff57 (.node .nil
  0x800580020002c000002380000042104613e77b .nil))
  0x2e93753c4004aa778000ee93000980014ed0d1ec00401e2069bb3c (.node (.node .nil
  0x77cc0010bb580051df1000940040021dd940002185426fed3 .nil)
  0x1e8b9fe00026eeb4005aaf63dac002b0006ab54f7973f9c00441720001ede1240442c36d .nil))))
  0x4d8812f13e104dc0013b3ac50c765509f0ec6913f1d84e75f13e18df2044084d8e1e0322069313c (.node (.node (.node (.node (.node .nil
  0x2192c000c2fd05fb0009c004002280080043185403ee57 .nil)
  0x2000400020012800800031052acffd7 (.node .nil
  0x118002001200000043101105ffa7 .nil))
  0x7fd800600007fcb5dea00151134004679d80088e916be88000fc708005fee0242140dba8 (.node (.node .nil
  0x8009d4f100028001cdf0800800201621e9bbfc .nil)
  0x140002001280000044109d00ffcf (.node .nil
  0x69b5c002000ab9be000373940000162169bbbe .nil)))
  0x25cebc002c31630bc002932c80050c2d0000d73a0020948c00401c50016cf4 (.node (.node (.node .nil
  0x4f326ec05946957136d20ede0280052689495a09b69192847c9f24454936c72e747d8b81200009b8c47a03410009cc0 .nil)
  0x4b6380009662dc788000eea9001140038af1800316621c1004df53 (.node .nil
  0x1000b0004000580000041124463e7fd .nil))
  0x446800a0935446b4cfa0024250e64e533e8008893b6fe8e5ce00114c8c0001241402dec1 (.node (.node .nil
  0x800916230000c00200210003b721142981fef1 .nil)
  0x3b9d8000d3e880040010bb7c0000161461eff8 (.node .nil
  0x400160008002b00100050000e369b8da00018003e361144403e6b5 .nil))))
  0x15269000aa45000054794000a8d200080043185105fcc7 (.node (.node (.node (.node .nil
  0x200030002001080000040104999effc .nil)
  0x920020001c00200130004002410121dfd2f (.node .nil
  0x1000b8000002500000040125445bbfe .nil))
  0x25e0b23ba001580023b6a00139fcf101000940011d9180023ae1204403e355 (.node (.node .nil
  0x20ffbc0015ed657ac004bb56800955d9000a2bb20013000829a41c011d62af .nil)
  0x130000002380000041121463ef7d (.node .nil
  0x10009c004000200000041121443ff6d .nil)))
  0x1c7a00160005c7ab00038ed4dd3000a4000e3940005ba661e006fe0bf (.node (.node (.node .nil
  0x13e59f4c27cf3e56cf8400289ef8000dc559ee9674a00124f6c004320240ade87 .nil)
  0xd3520dbc00443d700057cac63880052002638a17c20020aee57ba02050412cfc (.node .nil
  0x8008fbe5000140020020e7640000155401ff5c .nil))
  0x8009c000abfa40015c10800800201429a9bdfc (.node (.node .nil
  0x8009d7f300027c72000080040040165251bdfc .nil)
  0x93f29001695d000172798002e41100053fa01e1065fcba .nil)))))))

set_option maxRecDepth 100000 in
noncomputable def cN1001 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x10005200100121fe2000080040040165061fcfc .nil)
  0x2000300040003800800011008a9ef7d (.node .nil
  0x2bbbbbc9e0006f9340009000df7c80025ed8bca20000dfb400402012119de8 .nil))
  0x74fadd4ee97539c5d4a9751b9bce40974799cb6ea10ba85d0e02a2069f13c (.node (.node .nil
  0x20002800000240004002612a46dfabf .nil)
  0x2172bc0045237000583ec000309d4c0d0002171e0020948c00401c54112afc (.node .nil
  0x8004e00079554000e078c003c0b1000800401a1665bbf2 .nil)))
  0xa512c7c0b1e99d680015c685708004e4c7001140044c7180013362201004de53 (.node (.node (.node .nil
  0x8009e002000ac001baf480080026144b1175bf .nil)
  0x632c00105088000d8c5000940040021a38c0022185224ff93 (.node .nil
  0x20001c0040001000400211228e1ff79 .nil))
  0x245e9000c8b5000091396432001180024222185901fcd3 (.node (.node .nil
  0x130002001580080006100b15e7bf .nil)
  0x1280000024000400271220ebfa7f (.node .nil
  0x200020004000380040026101011fe3f .nil))))
  0x446a286089f3e3a111688d3a275136544ca25c88954498d12288f122351161341402fe41 (.node (.node (.node (.node .nil
  0x20002c002001500080007104291f37f .nil)
  0x280004002e0010001a002000100040000800400201014009fec (.node .nil
  0x2000200000021800800021250e5fef3 .nil))
  0x18760bac5ae9855661f82caa08a6154140cc3a600041b4a50b0008e07301f12d74a061304101e291 (.node (.node .nil
  0x8004ea8b80014000abaa6a6e00011dd40020182191b9fa .nil)
  0x8009e002000b2e5400058002d80114c44367fd (.node .nil
  0x8004eae080054000e91a7a2a000352040000182129b9be .nil)))
  0x800a000100134004001280018ea3149d00dfd7 (.node (.node (.node .nil
  0x124de05fb3e3b40027c744cac0027756b3aca0015de9000531f180026521241402de45 .nil)
  0x800a0001001342d60003ac5c0005141804df5f (.node .nil
  0x114002001180000042105101ffd3 .nil))
  0x8000a0008004e0000011400400020008000110a419fb4d (.node (.node .nil
  0x800a0001001340017172e1c80004152a9cdfcf .nil)
  0x124002001300080004121245fdaf (.node .nil
  0x120004000180000042105503fef3 .nil)))))
  0xa3a50560944a36b28c8945451728aa0a2600239444a1e60011434a50b2848ca0e50510944a0613c4001e211 (.node (.node (.node (.node (.node .nil
  0x8004f84b800580020012000032d2b25400231849816ed7 .nil)
  0x2e8600285cac0047b9c8008b743001100015a510006e8211c1402ff49 (.node .nil
  0x138002001480080008105015bcff .nil))
  0x1bc2ec383af5efed7c4926584997c3ac90642141245efe70013e14cde120f90002f730bd9c0000300440c62c (.node (.node .nil
  0x1cd1852440009000d23cc001e65979920021800a8e621ca902fd93 .nil)
  0x8009a000648a0002002280040043142981ded7 (.node .nil
  0xcf11e3bd92c3c770006ffec0010a8d000215189cca0020c88000202214612ef8 .nil)))
  0x25638195427ef1278765a13f000ac28e655500003b690eca62509db4c3980041dd2aa242d632c01045097 (.node (.node (.node .nil
  0x120000002280040023115105fed7 .nil)
  0x2a450000c7e940018fb200040043145105fec7 (.node .nil
  0x3a9563c8c000b0013b7d000278c89bae0020bec400001e0461e6f8 .nil))
  0x1226e05fb445b400132141aa400077bca26ca00144b9000531f180097962241402de43 (.node (.node .nil
  0x400300008005a00200030004000380080001100ad8cf7d .nil)
  0x100054e910001c0020020800400401620e9fb7c (.node .nil
  0x1000c0002001680080007111044df7f .nil))))
  0x1000b8000002500080009121065b9ff (.node (.node (.node (.node .nil
  0xdb78001458700008001161080040040146391fbf8 .nil)
  0x1000c0000002680080005109d04dfdf (.node .nil
  0x8009be870001c0040012800331e314a801df57 .nil))
  0x10001400000124002001380080005106001f95f (.node (.node .nil
  0x5d0570002b225ac78004758b00108001d39080068aa01c2981bfd0 .nil)
  0x2000300040001000400211209e1eff9 (.node .nil
  0x9a000001200020013800800011028a9de7d .nil)))
  0x8004f6a980058bc3000ac0003835000070a11a444363fd (.node (.node (.node .nil
  0x4a477000304aa5c7800920015c69800027d2000145e01c5215b9ae .nil)
  0x800920010011c002002300031560145215fd3e (.node .nil
  0x6112cdca8001600175d9dd7a00028003d761184403e75d .nil))
  0x140002001280000043102980ffd7 (.node (.node .nil
  0x2e3f72ebc00490012ebd00004819dc7e0010800937a01e1061bc7c .nil)
  0x4f9780005f2ad7bc8008e00175690003ab50eabc00001c1440df6c .nil)))))
  0x2177c06162f3780085ded13a8bdd82b3162ac5862b350c245e680258accc2f11779400230720c145d233401004287 (.node (.node (.node (.node (.node (.node .nil
  0xd83c13d904dd82af6070475145e08682858008fb0100118a0f10d140ce04212c4011e239 .nil)
  0x364cc2b030a9e3db6b70003057e275335b503a50011e3c80026cf8c0056b510006d661280900cf81 (.node .nil
  0x100050002000900020021e1540002165447fee3 .nil))
  0x1240020014000800021260e5fcfb (.node (.node .nil
  0x20000c00200110000004110a981fff1 .nil)
  0x800a000100134004001280018963141900dfd7 (.node .nil
  0x10c002001100080000121665fff2 .nil)))
  0x2da4000e5b3800540020011d32e001280016ca3185405bb57 (.node (.node (.node .nil
  0x8000c00080054001000a0000002380000046104041ea3f .nil)
  0x200020002001300080004121045feaf (.node .nil
  0x69356002000a4001a4b40008002616206ff4bf .nil))
  0x4a3d20010012000128d280080023155101fcd7 (.node (.node .nil
  0x1815c000552f6f624000c0010afd0002d77975d6bf718003b0a2200980ced3 .nil)
  0x1240000024000000471228edfc7f (.node .nil
  0x9a00000124002001380080004101005dd6f .nil))))
  0x39e00280574004d4da80010002365943120002269c00231c108cdec7 (.node (.node (.node (.node .nil
  0x128004000380080006105213fb3f .nil)
  0x61ec00094a8800518790009f0ee000180030ea118d003fc75 (.node .nil
  0x1000c0000002680080005101502dfdf .nil))
  0x2876b21d6001580021d2a001439510e78459e1ca0022800a1ca3214403e257 (.node (.node .nil
  0x3c1d4c5c7e500030001d1148002a8e53bf8004751d001080035d30800aa6a0240981add0 .nil)
  0x1000bc00200158000004a12644373ff (.node .nil
  0x8009e0010012c00200250000b00716a463737f .nil)))
  0x1ad8a95e09e14eb8afc2a560a8c004b0008a8540000239cafc29f08a7552e0260461237c (.node (.node (.node .nil
  0x1000500010011c0013511000309a1145413fe79 .nil)
  0x38f5800016a28000e3d4a0005a290004b37180015da21c1104fec3 (.node .nil
  0x3afd6000a23eb88e80095b55000a0ada00236d4400031c4101e2b7 .nil))
  0x4dd57cf04004ca6f80056000a6eaa77200111cfc00001e046563fa (.node (.node .nil
  0xef38000bde5000100040011dccc0002161607ffc3 .nil)
  0x800490003d44e00023d99e8a00108005e8a0185241fd3c .nil))))
  0x1174db703729175e6db22eb4d9e6e361b74dc2b0001b7d46dd36da067466731174db25333970486d722e8cdaa6d311b44d9e14804024281 (.node (.node (.node (.node (.node .nil
  0x10cd480021a2884b8004e002001180040022800619e3186801fc17 .nil)
  0x38fd45b03e39f5520023e3a117a4793ab7545a523ca30488c17ca8d33a7d509f1cfaa0281000fc44 (.node .nil
  0x634538ab00020002002380040046145015fc3f .nil))
  0x4f274935c0048001393ccfe300010002fd710005f9e0221045fcaa (.node (.node .nil
  0x8009c000adba9762000480003260161065b9fe .nil)
  0x8004f5d68005999d000ac00199b5000053e71a0463637f (.node .nil
  0x11000200118000004210ad03ffe3 .nil)))
  0x40c156bc5ca2cb72ffd2bec6058005600060ba85b60014b054004800030448c0b0008d302bfb08b2d302028400120e4 (.node (.node (.node .nil
  0x2e620028000ae62d97880051bff001165ea0021a41400021c1426ded3 .nil)
  0x20002c0020015000800071002bdf37f (.node .nil
  0x10004da4300010002002100035a20162941ffaa .nil))
  0x44f779924002c5dc800960009d8a800052530000a7a11c444363bd (.node (.node .nil
  0x100050000b6a9c0040012800400431628adfe57 .nil)
  0x2ed5610d4000bd3b8001200177089caa0020e8dc00201e0061e5f8 (.node .nil
  0x1000b8000002100040020121665bffa .nil))))
  0x39ea31800003aae0aea6fda001082a432a0024034447a64dfa754a1912ed904229bf1854d37e22c10049c83 (.node (.node (.node (.node .nil
  0x124002001400000042105111fcfb .nil)
  0x55a300010009a0004e8a80026cb38008004418129cdb6f (.node .nil
  0x1000c0002001680080007111442df7f .nil))
  0x46f4000a8dd800071b9000880011b70800636a0186181fbf0 (.node (.node .nil
  0x5d0570003a7290007434b5170008eba20021000b96a01c2981bdd2 .nil)
  0x100058002000ac001a2950001d1a816046fe2ff (.node .nil
  0x776e00005dfa0002002280040043141502fed7 .nil)))
  0x2e0d500087ae9000388500026f99dc3e00010f0400201e20e1f87a (.node (.node (.node .nil
  0x44ff08e093b44fb400467d34bde64e533e8008893b0010e7a200114f3c0001241602df81 .nil)
  0x5e1b1c60d3320bbd00c41776564002d000af5580026389c0055f20a01800202414400f7c (.node .nil
  0x59d967b0c002b0007b0540012989f7aa000280037b611d4403e35d .nil))
  0x35b5d7bc00429d7000ab76cadc800162a100026b6eba908a74004022006125fc (.node (.node .nil
  0x8009c000c159c004001080080020145611bf7c .nil)
  0x1bb2edc0bb6fdb6800041e9789ab6d01b94e09c004a5b338cc8724281044dc2f .nil))))))
  0x83db01128001c21f0f5b44460015000828681108008e1bd10f940041432000828632814049a47 (.node (.node (.node (.node (.node (.node (.node .nil
  0x4ba80016001001280040013ebdc0006144215f33f .nil)
  0x6e1d9b60002433b4003671459bc00471cbd83cb66d64091b1631b1000acd61282880de49 (.node .nil
  0x617e8f2b8000e001c2694004002180021922185403fe53 .nil))
  0xedd00031b2a002511bc00072068004c40b00108002e2d08009b2a0220061eb38 (.node (.node .nil
  0x24a000280b0120af1600cf9cbf4816340037fd64bc69be8e558008abf8e548c58c002150ac00202c14240ed2 .nil)
  0x13000200108008000010d611effc (.node .nil
  0x200034002001380000041121443df7d .nil)))
  0x2595c0004b296ac9400070e0ac84a00058d900022291800164e2201804df43 (.node (.node (.node .nil
  0x120000002280040023106901fed7 .nil)
  0x8004a0010009000151d9800098f200080043181105faa7 (.node .nil
  0x7cc800180010012c001acb50001c366160463e3bf .nil))
  0x8000b000800540020001c002001280000043104081f357 (.node (.node .nil
  0x8009e0004f5b00020025f5dc0006140b1567bf .nil)
  0x390d2001001200018b738001c6a6161065fc3f (.node .nil
  0x11c0020012800800031212adff57 .nil))))
  0x20b6c037a16b705b4004d001105541430b5a42d6971384e40005201004995f (.node (.node (.node (.node .nil
  0x4334000c000c1bd107b0001c00311f280080043184881ee57 .nil)
  0x1839460dc000700060d4a000c19900058311800528e21c5403fe43 (.node .nil
  0x31d2e00080092002000a31d20003e4c40003141005bc77 .nil))
  0x22b6be12f09560006126b30480014756001200010912c23c002320418162d7 (.node (.node .nil
  0x3a130000f41ca0020010c00279310002a5e1182980ffd1 .nil)
  0x4d358000b39eecea8005a00269a9c0059d30e73c00201d14409f7c (.node .nil
  0x8009d4f100008001ee90800400401629e1bff8 .nil)))
  0x4002f000800580020002800400040004002710c4116a7f (.node (.node (.node .nil
  0x135b7cbc00048936ccdc00477568008a001ca890001c1b1000663e1201402df49 .nil)
  0x8009c000a65a8004001480003267161065b97f (.node .nil
  0x8009e002000ac00400154254000614431173bf .nil))
  0x972b00052bd4f990002400200233e640004162043f1af (.node (.node .nil
  0x20001400400020008000312160fffc7 .nil)
  0x3532dd43800143d7000900040021000740601a21c1dbea .nil))))
  0x456b78008c0ec302800165fd2c7a48365914149cc0672ca8b8ca5232c88cb12545094a4b1203440016454 (.node (.node (.node (.node (.node .nil
  0x1000bc0020016000000471054436f7f .nil)
  0x1f9ddde1761ba9b6efe00048fce64e5978800888a90010e77600215df40020241204ddc2 (.node .nil
  0x56c700010009a9890001dd520012800315e3181004df57 .nil))
  0x8000d00000094000001240020013800000441020c3d96f (.node (.node .nil
  0x960020001c002001300080004102003f72f .nil)
  0x598b8000996ad18a8004e000cc4999460012800193631cac00df17 (.node .nil
  0x20001c00400010004002112a8e1ff79 .nil)))
  0x800500009f35a0005f5a0004002280057ce3181100ded7 (.node (.node (.node .nil
  0x20001c002001280000043115005ff57 .nil)
  0x124002001300000042121265fdbb (.node .nil
  0x5a7380007572d000ead58f750002def200238005d5641c0442c76f .nil))
  0x523380008f52d0001ac500029bd94001377200044ea31c2900dec7 (.node (.node .nil
  0x2b14c00047a568afc4ea6191d8a4a00215f9000365118002d6a2202900df83 .nil)
  0x2eb763ad4000b75f80052002740a1d620020baec00401c4041e4fc (.node .nil
  0x8004fda2800560020012b6660003fac40006184211733f .nil))))
  0x2d9516b40001b14a91d47a82afa914e00252198004a4120b6547e3241005dc27 (.node (.node (.node (.node .nil
  0x4b8174dfb85000b24ae00051614ba688e3800065851968800324b08004c3602441816af0 .nil)
  0x11c0020012000800031252cdff67 (.node .nil
  0x8004f000b42580020011fd1e00128003d1a318d4036f57 .nil))
  0x462c002a8c98000f19100008003161080080040186291fb78 (.node (.node .nil
  0xcf15d7bc004cd970006b6ac15180052000adc9e9975a70aeae99602210612d7c .nil)
  0x68440010d0780016001001180040012000341e2140940f7ab (.node .nil
  0x120000002280040023102981fed7 .nil)))
  0x100018002000200040002000400221248c5eeeb (.node (.node (.node .nil
  0x8004f9e080059c5b000ac0013ab5000277281a046f62ff .nil)
  0x284fc1a5ebbb7c27d77ed000af2d8bbb0011f29e0012800329a32014024f57 (.node .nil
  0x1000a0000002300000042105911febb .nil))
  0x1ac0b800157d5d5fc004a3dd8004d57d000100015710d5ec00201c2109b3ac (.node (.node .nil
  0x3e1f80004faa80005e44c00262294001e1920006f6231c1100fe87 .nil)
  0x1000a0004000300040022122463febb .nil)))))
  0xf6486ec21a8f6564291e2a877a433490c485e721690acc06f1de887e23d908f1485203e0061e138 (.node (.node (.node (.node (.node (.node .nil
  0x472c00070006c64a0020010c00306f1000604a1186881ff51 .nil)
  0x881b00c00056016dbcc000b000dbc54002b779c0035f92a02c00032102acd357 (.node .nil
  0x10009c00400028000004110d403ff5d .nil))
  0x200141e8a0016bd0c000b001000940007a0a40040023bcfc0026180244d13f (.node (.node .nil
  0x14000200128000004310ad02ffd7 .nil)
  0x8009c000bfbab2fa000080040040145441bbfc (.node .nil
  0x48996cbdc0048ba68004a0026fe8ef0e00115e1400011e1423ded1 .nil)))
  0xe1c2db00de9055cb87001340044255050c2d690b58e1ceb850001426641d0a5542660281000995c (.node (.node (.node .nil
  0x20025000400490008008e0010011a4de000280040040146001f91e .nil)
  0x1000b400200128008000412129ddfcf (.node .nil
  0x1000b0004000580000047104443e77f .nil))
  0x800a000100134004001280017ce4141100dfcf (.node (.node .nil
  0x56678000adbadeca80018001b2b9c00365b2d96c00441c0a9ccf4f .nil)
  0x34cab00100092001d25a1cda0013694c00021a2067f4bb (.node .nil
  0x1000b4002001280000043109503dfd7 .nil))))
  0x10005c001001292f6000480012e67145215b97f (.node (.node (.node (.node .nil
  0x100052000bb098001b49100040040145215fdba .nil)
  0x1000b8000002500080009105215b9ff (.node .nil
  0x1000a0000002300080003101901feb7 .nil))
  0x15ecb2ec2cb964d60022f9a893ab634800880278968004a0002f58cbce57b0978cb260284001e154 (.node (.node .nil
  0x3a5e000800087aeee9680015d2b000939be00210009ade01c21c0bbea .nil)
  0x98001000ac004000300040022120965e7bb (.node .nil
  0x20002c004000400040026100911f6bf .nil)))
  0x140002001280000043111900ffd7 (.node (.node (.node .nil
  0x8004d00071250001c2c94001c472000788a3181503dec7 .nil)
  0x80092002000a16e20003a884000314d805fc77 (.node .nil
  0x20001c002001080000040106a99ff7c .nil))
  0xa868001950b0001d002000100080021140891ef79 (.node (.node .nil
  0x1777877ec000dbba80012002bb09122200214c9c00201c1214ddea .nil)
  0xd16eaee1a73d5cb5f12f7763dd5f0eb0016acd0491d5b9c005ab333875d724280442c62f .nil))))
  0x3e79f46035b1acbcb087c770008fb2c3eb800163593eaa4faa7d339f3cfa253e79f3480003e58cf8a7c909f1cf8a03400002544 (.node (.node (.node (.node (.node .nil
  0x2513bc001b3f6289c004b87e800950f9000a0ab2002343bc000320410562b7 .nil)
  0x4d0eeef047ca2a5c93bba2b6fc20004a3c51f25484df7c93254788afba0000cf1c00402812109dc8 (.node .nil
  0x393d8000933ad00063c50002c9c940049c3180015c221c1104ded3 .nil))
  0x40440029001402d0001809889b60000c00400401e5061fcf8 (.node (.node .nil
  0x8004e000739d32a20009c00400208005d0e01a28e9bd7c .nil)
  0x1000b8004000080040020131461bffc (.node .nil
  0x221abc002437653e4002900053fce00266c89cba0020b36400402210616d78 .nil)))
  0x4c4580008f9ad0000c0cc00262294002beb200005d231c1100df87 (.node (.node (.node .nil
  0x800a0001001340020022cbd4000314162edfd7 .nil)
  0x6454001050880011913000940040021857400021850a4fed3 (.node .nil
  0xc67800160010012b5ea000400080026144115f2bf .nil))
  0x1417001400054176d074000aa0d800914190009a82e0022d056826320a42cda97 (.node (.node .nil
  0x5d678000ae42d0005bc54001b779c003d632d7fc00031d12acdb57 .nil)
  0xdc300140003a8168e5c002a7788000e3d7223900044431000472e02020c0db6a (.node .nil
  0x20002800200138008000412a443fb6f .nil))))
  0x4ab370005562a554800920015009c0021f9300003de21e1265b93b (.node (.node (.node (.node .nil
  0x23eac80d8001200074189fd20010c05c0020185041edf8 .nil)
  0x1000bc00200158008000a1203bd73ff (.node .nil
  0x200040002001300040024102940ffaf .nil))
  0xc7f591fb0002dd8600248009d0278fc8004a0008fb8cbcf0bf0af056c60244001e554 (.node (.node .nil
  0x1000bc002001600080001100bb96ffd .nil)
  0x1000a40020014000800021220e3fcfb (.node .nil
  0x100051df1000140020021e0fc0002165427fed3 .nil)))
  0x200024000002100040020121265fdfa (.node (.node (.node .nil
  0x39060028000b906d0004fd5833c000a39060022b2b000431d142eced7 .nil)
  0x8009e002000b000400142fb400031409816ef7 (.node .nil
  0x4b259bd100024004001080080020155041edfc .nil))
  0x8004f00085358001aeeaebb600055764000118039963fd (.node (.node .nil
  0x1000b8004000080040020125651bffc .nil)
  0x1000a0002001100080000125465fefa .nil)))))))

noncomputable def cN100 : BT :=
  .node cN1000 0x2220938043c062f0498405a10d018b00621035840c062a085842501070829c2060c730194202507f824c80fd0328c1f6053100c40a616800004201 cN1001

set_option maxRecDepth 100000 in
noncomputable def cN1010 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x200024004000080040020125061fdfc .nil)
  0x560180006c02daff80016001afea80055fb38002bf251d02bcd35f (.node .nil
  0x9512afba6e20024df440028001257ce8e90000cabf0870a544abe0205001bc74 .nil))
  0x74880018e95000280020020800400401601e9ebfc (.node (.node .nil
  0xcf121abc0044357000681ace4e8001200115189cba0020c66800402210612df8 .nil)
  0x2616b8000c2b600032c6a60680052c1500021732001080093020205011a8fc (.node .nil
  0x1000b8000002500000040121665bbfe .nil)))
  0x2b4daad10002c0020025000800271402bdd37f (.node (.node (.node .nil
  0x80047d3a8004a000dd08c0030bf0af040000185401ff54 .nil)
  0x138002001480000046125265bdbf (.node .nil
  0x3d32000836f4000c6b78008cecb000900059f31000742e11c0940efa9 .nil))
  0x661908be42e0015800242a9909800900029089800120f2c83400232049017497 (.node (.node .nil
  0x8005e001000b00000024000800011009a96efd .nil)
  0x10001000100098002001100080001121063feb9 (.node .nil
  0x7bfe00003e6a0002002280040043141100fed7 .nil))))
  0xd98a2f008787c5e5171b3350121556085d086b1b3085d46174249d0be00031204fee50e3945c814b2408c2962811052c61213c02004301 (.node (.node (.node (.node .nil
  0x51136000a23eb88e80055b43000a0ada0003ed0400031c4081e277 .nil)
  0x2727bb00200148fcddaa8000241c60024818aff60000dd3537a0261061bcf0 (.node .nil
  0x120002001380080004121045fe6f .nil))
  0x1051827b209b04b5c12608ea822c10d10410011a07303f140fe0421284111e2b9 (.node (.node .nil
  0x200030004000100040021100991eff9 .nil)
  0x10004e0020009400187318001a12114d403ff55 (.node .nil
  0x6a32ee9b800155750000eb12001100080040182181bbf2 .nil)))
  0x800500010009a0001b7a0004002280058c23191100ded7 (.node (.node (.node .nil
  0x52f77000305ea0004c1c60019818b8260000cbdc00401e1661bbf0 .nil)
  0x647e0000c8ea0002002280040043149d04fed7 (.node .nil
  0x636a882f8000fb070000c004002100075e21186881fe71 .nil))
  0x11845c703c0047de2c634ab85c6461680065c6ca1a80052689151a08c26d92847c55a436b918462c65f188e0e00209c1447a03c10000cc0 (.node (.node .nil
  0x1000b40020012800800031312addfd7 .nil)
  0x2d4ab1e4600158003526a001375500027be887760020b79c0000220461e2f8 (.node .nil
  0x3e3f00010009c001f1d900040021709c0020185614bfea .nil)))))
  0x7b24b38000896ad26f92fd4002272a49c64b93910484661ec908c8409270880044b5092cc9be0342040d928 (.node (.node (.node (.node (.node .nil
  0x20003000200158000004a114443e3ff .nil)
  0x336980002e5e8000cda4a000b969000572b180059da21c1502fec3 (.node .nil
  0x1000b4002001280000044109503dfcf .nil))
  0x376dd930764b76da49b7bbb1eeaf6958001ee6a0013dbd04917b89c004f6f30f45dd642c0442c22f (.node (.node .nil
  0xe648001c002000a4004001352240002142913bdbb .nil)
  0x8004f6468005800200120000bf322fb400231809816ee7 (.node .nil
  0xcef254bf922dfd66fe5f66b00173ad0002dfb99f5a29d1375df5a12a046366b9 .nil)))
  0x100054b9700024002002380004ba014d215f97e (.node (.node (.node .nil
  0x126b4c09400270010008c002001140030cf180021a22186801fd13 .nil)
  0x7954670513a8cda1470b2a80041e94000509660dca8cca0010a09131a165180082822281104da83 (.node .nil
  0xf50800200020009000200210001ade01429c0ffea .nil))
  0x2c5f80008f9ad0000c0d02f1001140002b320004ce631c1100dec7 (.node (.node .nil
  0x4c9180008f26d1918008a00115f900016511800191e21c2980dfc3 .nil)
  0x38a56000d1dab44600048004004616206bf1bf (.node .nil
  0x8004f0c3000580020012c0019b150002e4c718c443637f .nil))))
  0x49fd700053f6a0cca7e529f70c9a000415f3000430e2221065b8bb (.node (.node (.node (.node .nil
  0xdb78000fb7300008002002080036360146a91ff78 .nil)
  0x1000a8000002480040026101315f9bf (.node .nil
  0x1000b400200128000004310ad01dfd7 .nil))
  0x14c4802f2cc91ed85950012c00260351484004920d900500002c69dd6253b09485d8e0284041607c (.node (.node .nil
  0x1000b8000002080040020102999bffc .nil)
  0x1200020013800800011228e9fe7d (.node .nil
  0x1000c0002001680000045102abcdfdf .nil)))
  0xd3d1cabc72a38370009ab2c6af800560006aea800438508e0c004022444123fc (.node (.node (.node .nil
  0xd35495bc004e8370005256ce27800120009c68a7120020c6a400402050412df8 .nil)
  0x1000bc00200158008000a10439573ff (.node .nil
  0xf5b8001400100120004001100040040146191fafa .nil))
  0x1ad8a95e55a14eb8b002a564698002b0005025400202388e7e29f09cfc004026046123f8 (.node (.node .nil
  0x4e676de240048e178004a0027338ef0e00115e1400001e1425ded2 .nil)
  0x800540000011c000002300080000122461fb3e .nil)))))
  0x857b01648afde00215eb458e2b96000458ab161800142c115fa00042bd28aec572328018042d7 (.node (.node (.node (.node (.node (.node .nil
  0x8288001800100120002002100035d61144991eef9 .nil)
  0x1597c0004b236800164a80012c8ca000b5090004a7f180016222201904dec3 (.node .nil
  0xc248000a0010010c004001177dc0001165623ffd1 .nil))
  0x1240020014000800021220e5fcfb (.node (.node .nil
  0x800500010008a0020011000344510002886118a980ffc9 .nil)
  0x1000c0000002680080005101900dfdf (.node .nil
  0xd3575dbd0b0bb97000b046ce27800160005e88b89abc90a160002020444127f8 .nil)))
  0x8004e000a6f5400200124004002400002be71a1065b87f (.node (.node (.node .nil
  0x51617ee2c002cde18001516100120004c951000777e01c41916afa .nil)
  0x120000002200040023101905fee7 (.node .nil
  0x12c00400048004002612206ff5bf .nil))
  0x250a00154094004600049ecb2830008e5020021000a04a01c6101fb92 (.node (.node .nil
  0xb268001800100120001d83200080023150981eee7 .nil)
  0x1000a4002001400000040121065fcfe (.node .nil
  0x1f0f8000b09ee000f8dc8002c158be160000dfac00201c5610bfe8 .nil))))
  0xc2856e080b0fabcafe15b6a01c002b00126a5414d4d39c00414f2853c29a424029c534f (.node (.node (.node (.node .nil
  0x12c52cbbc00259763e440049000ed6cfb590001628b09f0aee628a02050016d5c .nil)
  0x25752a704a8a355b86500024004cff4255c00274aaa54ca00267f912a38631800129a1289002dc45 (.node .nil
  0x6d25c002000a4000b91300012ee0145215bdbe .nil))
  0x2293bc0030816427c0049001427d05270011e16707d2c1f613e32050036c57 (.node (.node .nil
  0x744607153c7b8f7200060007a1e5a9280087d013c98800358d08004f1e0240980afd0 .nil)
  0xcfd742b970e00068007132a550800920016359d2fe002080092fe0201041997c (.node .nil
  0x5eed70003dde9001545c8002ae08eb820021000bdda01c2981bde2 .nil)))
  0x20003400400050004002712a441db7f (.node (.node (.node .nil
  0x173100141fe6e676cbc40048e178008b2f57338d20a00114b4c0000201424ded2 .nil)
  0x64e52001001214ba000180031d22141105fcf3 (.node .nil
  0x200030002001580000046104443e7bf .nil))
  0x8af3955e00272ab80054d16533c000ba6480052000a639e1894cd152fe9960260065257a (.node (.node .nil
  0x7bc28eea8000e000ba39669e00118003bb22181403fe53 .nil)
  0x10001a000001280020013800000441012c5db6f .nil))))
  0x11abe0002357b4d6600060000d6690009ac50002357940006ad200084ea3200900ccc7 (.node (.node (.node (.node (.node .nil
  0x8004f00100098000196ae1860014428c000318498166f7 .nil)
  0x2f26a438235511ee1acabad24791aca117a9033a3254865481acf488c145f8d1768bd09f1d1760341000bc44 (.node .nil
  0xc648000d8c500014002002180080022165225ff93 .nil))
  0xdd976e05db1f0b40004d94bf455b680dcbf3ce4d152d987c24392000441e22c1044dc2b (.node (.node .nil
  0x138002001480000047121065bd7f .nil)
  0x20003400400050004002710a441db7f (.node .nil
  0xa4e800120010011b99200018008002214a903fdb3 .nil)))
  0x10009ebff000b0a46001580017faa001000900005fe90a46001180017f6118440362e5 (.node (.node (.node .nil
  0xcef1ddbd75adfd66fe4002b0006fdd400139fa1b9229d10eec53e122046362f9 .nil)
  0x56b800a08e3be4b4000ac94800542a755c8004cab34ef953beab31a36c0042241224dd13 (.node .nil
  0x200030002001580000046120463e7bf .nil))
  0x14000400068008000410129cdfef (.node (.node .nil
  0x752600010011400079320002d8e3142980ffc7 .nil)
  0xcfd80018d9300018004001100040041160961efb9 (.node .nil
  0x130002001380080005115403ef5f .nil))))
  0x73c35300e69345a0000e4a842e002400041a270a8a6bca1910011100e4d11854c3522281084da43 (.node (.node (.node (.node .nil
  0x46d4a0020008c0020021000204a1146981ffd1 .nil)
  0x458f80008e8ed0002b9d09c50009c98e0022800498e41c1004de4f (.node .nil
  0x8009c000ce3abd2200048001a2e0155045b9fe .nil))
  0xbf200bca9e5cd614acaeeb11b82cd40b132ea48365734095cb1a72008b8ca65904f8c4ae51f082544ae03840016054 (.node (.node .nil
  0x8009c000a78a4001d410800800201629e9bdfc .nil)
  0xd11800180010012c001a2150001b92616046be3bf (.node .nil
  0x66a9a000ee4a800200238003b9a51712bddb5f .nil)))
  0x7078f2583c9707ac9523c948f1c78a8000b7dcee0d6f49881ede11375c7ba1320063e439 (.node (.node (.node .nil
  0xe31c0005171780068c0c8b8800900019e4900045231517800411c54126ee9 .nil)
  0x617f00010009abbb0001f2ae001280032aa3181402df57 (.node .nil
  0x1000551b900018001281080080020146119fbbc .nil))
  0x7cf001406b67c5796119c2e00156c595af0002d9c27474acdcfa673e78008a7cf00110f8a7c90b35cf8a0300000254c (.node (.node .nil
  0x5f34e00200097c66000278c4000316128dff47 .nil)
  0x1adb00030806002500035b292188004e42d00008004e210800880602200e1e978 .nil))))))
  0xf2877600020f0bc3c61ad68784002b0eb859540000efa43b21d74053438660dc8774a0020ed903b21d71853427e23401045083 (.node (.node (.node (.node (.node (.node (.node .nil
  0x40b4000c000c0950000d77975d6001180020f62184981eed3 .nil)
  0x2c9a00260006c96bb2480014c3f001200016472591400231d0181e2e7 (.node .nil
  0x1000b8004000080040020105611bffc .nil))
  0x276ab086a00158001da6a76880012dc970d89baa0020bb3c0020220061e1f8 (.node (.node .nil
  0xbc2800a033c482bd95d731680065a6c19e53051ca700115959ca518cf800022414264ed3 .nil)
  0x4b9d700012bea60f80053395000217320000800530201c5011b8fc (.node .nil
  0x800500010009a0009799c0033552df54000318162edf57 .nil)))
  0x124002001400000042101915fcfb (.node (.node (.node .nil
  0x912987df05fdd3b376661b5985e452830dc8d4d21d0000cc1b0cb143f619612c490166b1 .nil)
  0x4004dc6a800140020009c004001200014363149405db67 (.node .nil
  0x1000b0004000580080002120467e7fb .nil))
  0x248a00060004004a000800900010011c0020023494c0005144001ea1f (.node (.node .nil
  0x100098002001200000043102901ffa7 .nil)
  0x1000543d700018004001100040040162161fbba (.node .nil
  0x3c528f848000e000f8294003eff20007c463181001fe47 .nil))))
  0x4a1a4ce093b4a4a128e9453a50d282549fa4f4893b49c8d26a937124d52661345402fe41 (.node (.node (.node (.node .nil
  0x1934b32ef07b5c1ef2eeadaa8009056d00118001b532ed440023204101e297 .nil)
  0x5d0aec1180012000c108a712000080080040185041bdf8 (.node .nil
  0x8009a000c94a0002002280040043141905ded7 .nil))
  0x69d949de001296b18fe002480098fe8293948cf08529194a4708518000a9612450036c55 (.node (.node .nil
  0x114002001180000042109d01ffd3 .nil)
  0x8004e000670559bb0002739600008005a2e0195041b9fc (.node .nil
  0x8009dee90002b9be0001000800201621e1bbfa .nil)))
  0x2649c00048616800064a81638004e32364694000c89200046363202880de47 (.node (.node (.node .nil
  0x29478000977ed00070a50002c2c940013492000666e31c1502dec7 .nil)
  0x8009a00100114001929200015063141905dfc7 (.node .nil
  0x80094000da2a614a000380080026145211f93f .nil))
  0xa4ac2926000752440029001523cc001a46969160021d2268e62202902bd93 (.node (.node .nil
  0x140002001280000044101502ffcf .nil)
  0x3d7001300004315bcb4000a00010c50465000080043d708005b3a01e01e1e2f8 .nil))))
  0xa6208f794bcbbac2e4800960012e3a8b8a0024906c80280000294c0012b7889f253d09704bb602c404160b8 (.node (.node (.node (.node (.node .nil
  0x854c425e001853b3646c955c834004a0006c9530ad00020a6e0023c23c0046244011603f .nil)
  0x5289626055f4ceb400299b48008bce84c3ae74e4152af940044391800133e0241004dc56 (.node .nil
  0x124002001380040026105215fd3f .nil))
  0xfb948005f6e8000912ce4a300019f460011000800411a2061fc39 (.node (.node .nil
  0x280004002e0010001400000124002001280000043102182b9d7 .nil)
  0x1000c000000268008000510a980dfdf (.node .nil
  0x11206ecbc65cdd970007c8ac001537d0000e548c65c00216f0800202214652ef2 .nil)))
  0xe0d79b0001107de8041c1b97ae001680097aac5e9800160025e89c004bc70a0100020280440077c (.node (.node (.node .nil
  0x1956b37d20005800b79e7df38004a000df08c003bdd0ef5c0000214401e754 .nil)
  0x80050000ab4da9af0002c0029ad5000800471802bcd37f (.node .nil
  0x200024004000080040020125241fdfc .nil))
  0x300b3ada002905a26e60023800a6e250011804911799c8c00336f0cdb40000241401de44 (.node (.node .nil
  0x1da780008f26fb64800580023c9a0002bf32afb400431c09806ed7 .nil)
  0x800a0002000b4001957600080027141442cf7f (.node .nil
  0x684c002a76d8000ee9300008001a3f0800742601a20e1fb78 .nil))))
  0x42d970001462a0010b652a2f000200029813000027a41c5015b8af (.node (.node (.node (.node .nil
  0x4ebb7800a03ac8d68001600090188004bc90c69c00001c444167f8 .nil)
  0x1000bc00200158008000a1003bd73ff (.node .nil
  0x12800400008004002011d441fbfc .nil))
  0x2302c00045d4e0008bf880040020c5f40000185611ef78 (.node (.node .nil
  0x800a15a90001c002002280040044141000ff4f .nil)
  0xda5000c0001a0b6bfdc000c6b68008cecb00110004d7d100074121200940cfa9 (.node .nil
  0x646f0000d5ada00200114002b89180026ea2182900dfd3 .nil)))
  0x80010000800580000012c002001200000042100bc0e7eb (.node (.node (.node .nil
  0x8009e002000b38b60005800275e816046f66ff .nil)
  0x1000bc0020016000000411214636ffd (.node .nil
  0x124002001400080003105901fcf7 .nil))
  0x800a000100114000cb520002ada314ad00ffc7 (.node (.node .nil
  0x4fa28f0f8000e0013e898003e13200080043181001fe27 .nil)
  0x9cc8001200023c887e6000080080020161261fdf8 .nil)))))
  0xfec7c2c1f08fe563eb1f6a87ee3f548fcc7e281f78fb4e3eb1f4987ce3e510f8c7c203a0065e03a (.node (.node (.node (.node (.node (.node .nil
  0x604a8000417cb0510008c0030971000205a1186981fed1 .nil)
  0x16e580006a5e8000db8cb6230010c0036c910002dc211c2980fed1 (.node .nil
  0xf3280012001001200017b5200080023149103fce7 .nil))
  0x1e72d77c8009800079bade6a0005000886287958004846500108004f3308005e6202601c1c2e8 (.node (.node .nil
  0x20001c00000228004002410a801ff4f .nil)
  0x8004e00060854c73000266fa000080052e20185041b9fc (.node .nil
  0xf70c000200278004004b0007b7d00010011800200220004004314640276a7 .nil)))
  0x889268b57060004073c00265be8004aa03001114e64d11873c0042221005de83 (.node (.node (.node .nil
  0x91b8000e00100114002002180021ba2146801ff53 .nil)
  0x800a0001001340006c93800135a51412bcdf5f (.node .nil
  0x10005200100121c96000080040040161061fcfc .nil))
  0x8e2db80e989daf0260cf9c2be023b40052df61c24002b0004b75444e023a008e2db281305b641d3011c604c02388daa14e0999c00403c040002c0 (.node (.node .nil
  0x1b8600280009adedb288000e32300114002c812000063621c2880df4b .nil)
  0x34c6a0010009200072da0000e3d3e98400261a206ff83f (.node .nil
  0x20002000200138000004110d413fe7d .nil))))
  0x1000c0000002680080005101904dfdf (.node (.node (.node (.node .nil
  0x36cec8ba80012000cb48aec20010c5c40020185211edf8 .nil)
  0x4e000800520020002000400020004002312104dbce7 (.node .nil
  0x130002001080080000105611effc .nil))
  0x4c0ec2bc800166015b0a48365f34149dd667740b0b4ac2d7598cb130e1094b4b120304001e454 (.node (.node .nil
  0x140002001280000043102900ffd7 .nil)
  0x8004e000358559e3000a40040024000070201a5045b8fe (.node .nil
  0x1000b0000002580080008100991e6ff .nil)))
  0x41836d82ab0a62e6908005a20c1b3b06ce9ae58009a46a68e800920021b69c6ceaac088306ce02d0040817c (.node (.node (.node .nil
  0x585b8000977ed0016184a000e1c900033371800385221c1502dfc3 .nil)
  0x16c290002db500020011c00400228004b123185005fc57 (.node .nil
  0x11c000002100040021105613ff79 .nil))
  0x33bc856f5d690dd94ff0012c0014fd511c4002900053ece4071a688e7e29f08d3400402a00616178 (.node (.node .nil
  0xefb80020002000940040011e11c0002145626ffd3 .nil)
  0x4eaf80006e9ed0006abd8f790011c00241720001eea11c1442cf6d .nil))))
  0x79f81c54f1ee3ce8001879b0002800079948004f2e53bd800867953c98800279109dd4f1e02c0180a9d0 (.node (.node (.node (.node (.node .nil
  0x21dac000e75d10e70009c004002280080043195403ee57 .nil)
  0x800500010009a0009929c00132f2df54000418161edf4f (.node .nil
  0x637d2002000a00018e937a0c0003141105fcb7 .nil))
  0x500b64024002b000401d5005000240044e90c00c00201e4061e1fc (.node (.node .nil
  0x8009e0010012e74e00048004004616206b75bf .nil)
  0x20001c002001200000043101403ff67 (.node .nil
  0x4edf7ce9c004ce7680056000e749800429d1000975211e046367b9 .nil)))
  0xc3f5fabc000c3d630ed7dab18e80094000182a45ea00040aec004620011160bf (.node (.node (.node .nil
  0x58cb00009f35a00200114002be7180017d62181100dfd3 .nil)
  0x2a2d8000321a84ce8004e0025169400299d200055ba31c1004fe47 (.node .nil
  0x200030002001400000042104991eefb .nil))
  0x6201f6bcc203ed74841216ca02d01d722c501a52626ed448a280260001ba47210373887dae23098413f6042006124b0 (.node (.node .nil
  0x1000b0000002580000042110b91e7fb .nil)
  0x44f783b24002d001655d8eab000ac000eb9500089ee71c0442c37f (.node .nil
  0x8009dee9000100040011000400401629c1bfea .nil))))
  0x2a74001054d8001ca99000a80040023aa5c0024181444bb6f (.node (.node (.node (.node .nil
  0x37320006479c002a2f68000f1e9000080026450800762e01c4091eb78 .nil)
  0x1000bc002001580080006100b1577bf (.node .nil
  0x67c40010cf48001600100118004001200033d22140944f7ab .nil))
  0x2c9965d85972c9ac0045975127400490009004f12d0001628aec90b9fcb260244001e15c (.node (.node .nil
  0x800540020002000200130004002410111dfaaf .nil)
  0x1bdac001000900006fd9c002de31000800411a1463ee79 (.node .nil
  0xeef8000e0006759400200220003bda3141403ff47 .nil)))
  0x729800180006c3a4000e514000400471608edec7f (.node (.node (.node .nil
  0x100058002000ac001c7f500027de817046fe2ff .nil)
  0x800a000100134004001280017ce3141100dfd7 (.node .nil
  0x9800000124002001380080005115001ed5f .nil))
  0x4ee570002b6aa152800520003f69d6660010800566601e1061b97c (.node (.node .nil
  0x78fe000100110004001178f4000114d612ffe9 .nil)
  0x800a00003a3b549a00038001d524141044df6f .nil)))))))

set_option maxRecDepth 100000 in
noncomputable def cN1011 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x407580007c7880040010c05c0000145441eff8 .nil)
  0x20ad052f41485358001b13aec4a00050b06a6284088aec82bb40b8c29a2bb1000857a128018162e1 (.node .nil
  0x1000b4002001280000044101101dfcf .nil))
  0x200024004000080040020105241fdfc (.node (.node .nil
  0x800a0001001340020022d054000314aeacdfd7 .nil)
  0x4002f001000180020002c00200140008000310440366f7 (.node .nil
  0x4f978000ab4ad99b8004eead00114002ead2000263e11c1402df4d .nil)))
  0xaf9001415ee001400015ea74d9a794aaf3000913caaf1185740042205084fe43 (.node (.node (.node .nil
  0x503b7c144004c000487d660d00120004c951000614611c499166f9 .nil)
  0x9a00200028002001380080004109405db6f (.node .nil
  0x10004d9fb00010002002100035a21162941ffa9 .nil))
  0x50437c17c002c001410d121f0000c00432d1000465a11c49816ef1 (.node (.node .nil
  0x100058000eb8ac002002100040041140b91e7f9 .nil)
  0x20003000200158000004a120463e3ff (.node .nil
  0x3e06900100090000f0698001e152f8440023181101fc97 .nil))))
  0x8fb474c11f269d723a512ad47b800928f5000a00048f33a3c4d465477a3b488eb4748915e67509a8ccea03410109c48 (.node (.node (.node (.node .nil
  0x31195445d2ea90014454e002888992eb0a50c43d2ea0205211f93c .nil)
  0x547a8b5b371516a622381542a3d86270016014980351b8d45ac5b0b3ad4860281001dc64 (.node .nil
  0x2000100000021800400221212c5ffe3 .nil))
  0x51d00030004515441a40007000416cb04b0010c00507b100060561204881ee51 (.node (.node .nil
  0x48017740c000ce80800555410001c003cfd0800900201c0099ab7c .nil)
  0x8009c0010012800400148001a2e7155045b97f (.node .nil
  0x6acae3dd80019d25000280035950800800401801a9abfc .nil)))
  0x800500010009ac830001c646001280019024182880df4f (.node (.node (.node .nil
  0x89f0014127689f6800a64e533e8008893b0010e77600115df40001201602dfc1 .nil)
  0x39278000b24adc918000eb1700114002b131800174a21c1804df53 (.node .nil
  0x20001c004000100040021106a91ff79 .nil))
  0x28c6000800028c29a2f8004f4490009288e0021000a8ba11ca8c0fd69 (.node (.node .nil
  0x773dbdcd0002c0020025000800271702bdd37f .nil)
  0x3ecd400100120004001300040042162463fabb (.node .nil
  0x8000c00080056001000a0000002300080003104403e6b7 .nil)))))
  0x57b05db0af2577595d4ad6a2b2941525692b9a0ae256f395b4ad6621395a4a5692138c4aa56709594a0a0484001e014 (.node (.node (.node (.node (.node .nil
  0x44f7794bc004c84f80056000d8fa80025c3394ec00051c4403635f .nil)
  0x59d689b48000e000ba390004002180059d62181403fe63 (.node .nil
  0x79e5c0010012400200240001aa27165045bc7f .nil))
  0x1f02b0003e2540007cca000200233e640004162443f2af (.node (.node .nil
  0x13800200150008000610211bbbbf .nil)
  0x800500010009ac770009c0019853328c000518ac00df1f (.node .nil
  0x2000200000021800800021220e5fef3 .nil)))
  0x26501dc029213f700ed67ad0a38a5d42950a0a426e133404fc52270010a3cc1390d09426e1331800002e04010049816 (.node (.node (.node .nil
  0x253acde8800520020012252a001080080040195041ecfc .nil)
  0xc7f80020a9900028004001380080024149444fb6f (.node .nil
  0x1ea36bbe4000c76c80048e9500108003a8708001b4a01e09c1cfe8 .nil))
  0x773cce6101d449b666eee73bb0400450013b04800099a8800531f0cccc0000241400df48 (.node (.node .nil
  0x11476051d435b4004c85459dc00070016c2cb0516408c002c89100059121242880de51 .nil)
  0x1d4a00063624004a74c8000e40b00098005a6d08009b1201e0069eb3c (.node .nil
  0x1000a80040003800800001220e9fb7e .nil))))
  0x281400500000675c15d4fdb40021974865400480c488f4ca0500114d929fb1862537a22810249c93 (.node (.node (.node (.node .nil
  0x10a92c3bcb0e57f6000234ab8cf8001457f2ac880047560800232a020439163f8 .nil)
  0x458f8000933ad00062cd09890009c98e0022800498e31c1004de57 (.node .nil
  0x8009e002000b333a000580017527160463677f .nil))
  0x1157600022aaa001454d31510011c00507d3000229e11c5213e93d (.node (.node .nil
  0x551975644000aacc800067b700088001d0b0800a8a601c2181bbf0 .nil)
  0x800580000012c0000024000800011209e9e6fd (.node .nil
  0x800500010009a00200117b160011f6340002182aa4dfd3 .nil)))
  0xd851dac0004d836b604000c000b5fd0d7d0011c64642330009af64200840ce2f (.node (.node (.node .nil
  0x4e6460010010b8a60000cbdc0000161661fff0 .nil)
  0x24c6e0010009394b00020001895300031b20185015bcbe (.node .nil
  0x46f4000c8f3800071e30008800327d080024520184981eff0 .nil))
  0x2aa7038a9e3dd5510003000154b48006a8e53bf8008751d3c98800353d08008f1e0280980add0 (.node (.node .nil
  0x80029f07800100020009c00179528002f2a1141013fc5d .nil)
  0x1d63b1f3e0005e8c400490013b850000d339dc6ae1d0b78dc6a0220061e47c .nil)))))
  0x1a98d56035b1a7bc13c34d70d3c6b2c1ac8d3d63171aca86ae04738d4c6aa51a98c5c80001a88c3d634f08d343d603404002344 (.node (.node (.node (.node (.node (.node .nil
  0x36160006000a086891c8000fb050000c00511f100075de11c4881ee71 .nil)
  0x21760e708129e95b6b70001c57e27530e5ec5256c6b21480021d78c0036c3100010b21282800df01 (.node .nil
  0x114000002200000043105503ffc7 .nil))
  0x47f63c640049000bc5ccf15000109ae00108009e2601e1241edac (.node (.node .nil
  0x11000200118000004210a901ffe3 .nil)
  0x65e5200100120001975200080023145101fce7 (.node .nil
  0x1000bc00200160000004812146f6eff .nil)))
  0x800500010009a99500029326001386f40005189404db5f (.node (.node (.node .nil
  0x1b89000a8004645449440007000ef1ca6450010c0050cd1000a05a0206081fa52 .nil)
  0x4ec7800055bad000296520007f2a149a0023800482a41c1044dc6f (.node .nil
  0x130002001100080000121465effa .nil))
  0x14ab592ad0012c0012ab5000a52e79548004a0009538c0032a50ca8c0000254401e354 (.node (.node .nil
  0x800a000100137b1e000600040047140abccf7f .nil)
  0x69654002000a4001a4938008002616206ff93f (.node .nil
  0x61850000f8990004001180030b22145503fee3 .nil))))
  0x8004f4dd80056002001293560013800137251802bd735f (.node (.node (.node (.node .nil
  0x4004c83e80017b6300024002002380020fa2144213e57b .nil)
  0x57b56e2440009000e23d0001c359400188d2000b11631c9103dcc7 (.node .nil
  0x8009c000bfb9c004001080080020145441bf7c .nil))
  0x459f780021f6c5ad80096287001280010f94956400261c431561bf (.node (.node .nil
  0x8004eae380054002001268fe00135204000418210bb9af .nil)
  0x8009d9e7000273ca000080040040165041bdfc (.node .nil
  0x8009e002000b000400138003abe5140abd6f5f .nil)))
  0x8004e000b3cd8cf10002c0040020b3bc00201b0461a7fc (.node (.node (.node .nil
  0x134004000380000044121443df6f .nil)
  0x1000a8000002480040026105315f9bf (.node .nil
  0x8004f000ba15914d000240040020aee400201850416dfc .nil))
  0xd6c54af04f0d35c57e3f5b0fd600258000f9ea023800520003ae9d66629f08a7566602a0061217c (.node (.node .nil
  0x77a4000700077bca001ef090003ded18003bd62181403ff43 .nil)
  0x7b080012000d559c004001080080020165241fd7c .nil))))
  0xe2e72181c7c000a1a79c55271d37c9ce2234f31c6ce32538b9c5487133888ce1e34f11be4e1a130a000f901 (.node (.node (.node (.node (.node .nil
  0x20013c00259358008004a001000920012979cb32000280080040186001715e .nil)
  0x2c0a0028238c004d000a7d4eaad000180029df2df0400031c122cdf17 (.node .nil
  0x118002001200000043109d05ffa7 .nil))
  0x7f98005200200120002ff11000800401a5065fcfa (.node (.node .nil
  0x5a5d7000699aa54b80092001a699e9b20002000298601e1045b96e .nil)
  0x80050ccf8001556d0009c00400228008004418a400fb4f (.node .nil
  0x8004f0010009c001e6eb00040021530400201a14652ffa .nil)))
  0x10305caf172948dc00260fb181a0015800183aa60680050c130000d71ec1b0aff4004020440122f4 (.node (.node (.node .nil
  0x5e2c00501652415d763b98b40017fd54bc57628e018008abfae008d20abb114b4c00402814249ad2 .nil)
  0x800500009d1da1b90001c000feb30005d524181044df2f (.node .nil
  0x1d0e00250003d56976d8004e40900008002e2108009d0e01e20e1f978 .nil))
  0x53127abcc92002646a4004b0004e1d40002e0980006d310004a7a120444363b9 (.node (.node .nil
  0x6c1f00010008a002001100036c710002dae1182980ffc9 .nil)
  0xd3d80014e91000080003d70800400401621e1fbf8 (.node .nil
  0x280004002f001000180020002c00200120000004310440267e7 .nil))))
  0x950f00010505e27f542b42820015851d312a0bca62509db0a398004a872aa142d632801045297 (.node (.node (.node (.node .nil
  0x2bc164774000b0013aeceebd00094001b931800371e11c4403e755 .nil)
  0x1000bc00200158008000a10039573ff (.node .nil
  0xf4b8001c002000a80020023e7740005155405bb5f .nil))
  0x124002001400000046105045fcbf (.node (.node .nil
  0x8009e001001300015dd5f5640001140b9967fd .nil)
  0x8004c00100096000d16a8002e1b380007a261a0463e33f (.node .nil
  0x120000002280040023101503fed7 .nil)))
  0x1b1a00250001c5a81eb8008e3d700119c2600210009b1a01e2061fa3a (.node (.node (.node .nil
  0x800a0001001340020022f15c000414269adfcf .nil)
  0x8009d82b00025722000080040040145211bdfc (.node .nil
  0x8004cf6580056000f64a800308b3c3940005194403e35f .nil))
  0x5716b870a1d9e95c7aba32a6a7a7a93521691a5ae09cac948badf8eb7a7a511cacf4a0302900bd82 (.node (.node .nil
  0x1000b8004000080040020105651bffc .nil)
  0x6b7400100002b752000ad0a00040023b8d40024181044fc6f .nil))))))
  0x12c893dc25712aa84a6251484d42da812784f4e002126982ce137284d42da3345005b817 (.node (.node (.node (.node (.node (.node (.node .nil
  0x1000b0000002580080001104b99e7fd .nil)
  0x1051414b6cff1b5420a40047b36c17c9051b368ecfec8d159f6c861242881de61 (.node .nil
  0x1000c000000228008000410561effcf .nil))
  0x112760eed000b4004ec16105c004b0001085400224e9c002eeb0bba40000240440c37c (.node (.node .nil
  0x287f00010008a000a1b9000356d18000f56218ad00ffc3 .nil)
  0x1000a8000002480040026101311f9bf (.node .nil
  0x110002001180000042101503ffe3 .nil)))
  0xc9acd60a99594b80047c5507ace8e9594864ce1eb00115666b312000047e3241004b947 (.node (.node (.node .nil
  0x6eed200100120000661280080023155901fcd7 .nil)
  0x120000002200040023101105fee7 (.node .nil
  0x12c00400048004002612206bf5bf .nil))
  0x24d6000500024d6991b8004e00200114002593180021be2186001f953 (.node (.node .nil
  0x36294000a6f66001588c8002b078c003d7b10003af211c2901fea1 .nil)
  0x692c002c00100097a29000a4001a474000745261a006fe4bf (.node .nil
  0x1000b8000002100040020105615bffa .nil))))
  0xe043db00a4851dc24d120b428e1455050c28e90b384cd01491c09c272259285cc26633010049857 (.node (.node (.node (.node .nil
  0x36ae000500036ae9000437d12330009c00400228004b263186001f857 .nil)
  0x800500010008a00200113076001161140001185612ffc9 (.node .nil
  0x114002001180000042101105ffd3 .nil))
  0x8004f297800590b3000ac000bcd50000b867184443637f (.node (.node .nil
  0xacbc000552f75634000a000f42cb5750010eb127931000a89e0202180bbd2 .nil)
  0x10004e002000940019d9180033ae1155403ff55 (.node .nil
  0x124002001380080004121045fd6f .nil)))
  0x800a00010013400400128001956314a980dfd7 (.node (.node (.node .nil
  0x13439acc12777456800278e70014c9cb2f5db5911d6002123ac0021201612df49 .nil)
  0x10001400200024002001380000045109215f95f (.node .nil
  0x1000b0004000580000047114443e77f .nil))
  0x1523614bd0003a9760014800a9466a42d22ca002395929134851d2268ee2242902bd83 (.node (.node .nil
  0x2e7b000033b5000200114001dd320006e563181502fec7 .nil)
  0x67ec002a76d8000ce9100088000e2b080073f601a2161fbb8 .nil))))
  0xc720005895cb9aa300941525692cba0c6e635398ccc0e623d95a4a5692cb8ca0a527094b44aa0384001f014 (.node (.node (.node (.node (.node .nil
  0x19d785fbe4ff0bf642f4002b00142d4e000cbf9b63a0012800213a32044036717 .nil)
  0x4dea8b60000bc6b8002aeb48008f8a84cea6f4e74751694004b3d20008f8a3241004bc47 (.node .nil
  0x2a4787a04000d000211d26cb00098004002200080042181214ddab .nil))
  0x3cdc00300003f25a4e300031b560015113400462378008840b6be88002fc708005b560280140cba8 (.node (.node .nil
  0x3ccf8000294660015274a000a489000547d180068ee21cad02ff83 .nil)
  0x2660b59a2000600099829000e64d19910001c004c9f2800b31e31c8801cc57 (.node .nil
  0x800a00010011800200228004004414a900ff8f .nil)))
  0x8004f000afbd80015f6ac63a00050b04000818019162ff (.node (.node (.node .nil
  0x332b1a760024800b7e67df88004a000df78e5672af0b4ee55e0215001ed54 .nil)
  0xabd4ddc11c69bb68001572a000a824e0024d7954da0011aabc00022012a4db53 (.node .nil
  0xd398001a00100133d52000580040047140443c77f .nil))
  0xd174b8bd9f6bb9700058d6c0004e355385000266fa0020aee52e2020504129fc (.node (.node .nil
  0x76bd0000ed690004001180026f62142901fee3 .nil)
  0x1000b0004000580000041104443e7fd (.node .nil
  0x80099ebd0002c0020023e9cc0005144403e75f .nil))))
  0x94a6d001295500025299c004a51300094a241e1045de2f (.node (.node (.node (.node .nil
  0xdc3800151b9000080011e5080040040146191fbf8 .nil)
  0x1280020013800000451012bdfb5f (.node .nil
  0x8009c00069aabd22000080040040155441bbfc .nil))
  0x22d7be31600260002342b8cf8000e5830010a1ef0c30800233a0204a916778 (.node (.node .nil
  0x8009cbaf00026b6e000080040040161061bdfc .nil)
  0x68640010d0b8000e00200119b1a00120001b062182840ff2b (.node .nil
  0x74150000edc9400400118003b662142981fed3 .nil)))
  0x8004c6ec800560006eba8000dd54374c00021a0467e2fb (.node (.node (.node .nil
  0x800500010009a001488965e600024c94000318160edfc7 .nil)
  0x800a000100134004001280032a63141502dfd7 (.node .nil
  0x120000002280040023115901fed7 .nil))
  0x8009d57f000280015950800800201421a9bbfc (.node (.node .nil
  0x1e2b48007c528f138000e000f1294003e0d2000bc4631c1001fc47 .nil)
  0x4e0948009bca80006a44e000d63987ca00208009c6601e1061fc3c .nil)))))
  0x46b000c000046969134372c0dc913563990dca875639940e943826233800884650dc883723ad0800874a02c0140c2a8 (.node (.node (.node (.node (.node (.node .nil
  0x84b800180010012000111f280080023144981eed7 .nil)
  0x2e16002851d0004d0015c24b707000128fc0021d1e000221d1284dfc3 (.node .nil
  0x1000500020009fcd600018003cd2114d403fe75 .nil))
  0x2418001200020d9c004001080080020145241fd7c (.node (.node .nil
  0x1380020015000800071220ebbb7f .nil)
  0x53127bbca5f0896660c002b000660540012929ca42000280021361204403635d (.node .nil
  0x2000200040002000400231224cbfee7 .nil)))
  0x8009e002000ac00400152e2c0007144295737f (.node (.node (.node .nil
  0x49f4002a0010008d2830000e502001100080040186101fbb2 .nil)
  0x200038002001500000046105445bbbf (.node .nil
  0x2000080000020800000401229e1fff8 .nil))
  0x4c5d80008f9ad0014bbca000975900026731800060621c1100dfc3 (.node (.node .nil
  0x865ec9c2cca8656da440048000d964ed8bec796dbed8b1f65c00012028a8de55 .nil)
  0x400500010005a42300028000423480080027142040d97f (.node .nil
  0x200024004000080040020125041fdfc .nil))))
  0x800a00010013d3ba00070008002d00100056002000a80009dd38008002414069c136f (.node (.node (.node (.node .nil
  0x200030002001100000041104b91eff9 .nil)
  0x200038002001500000047105615bb7f (.node .nil
  0x138004000480000040105045bdfe .nil))
  0x86fae1ba0015000800490010008ee7d0009400113d18004b260186001f156 (.node (.node .nil
  0x3a62e000748560010012800400137484000414210bb3af .nil)
  0x400500010005a000211a0004001380040046142840de3f (.node .nil
  0x58ad000100118002002200040043142901fea7 .nil)))
  0x8004d000351d2001632a0002be9280080043181101dcd7 (.node (.node (.node .nil
  0x120000002200040023102901fee7 .nil)
  0x651dc0010012728a00040002fde6165055bcbf (.node .nil
  0x8009e002000b0002002100036f20144b916ffa .nil))
  0x783a85baa4600061dfc000a000548527950000800351309dd6a160200191a9f8 (.node (.node .nil
  0xa558a2c00055a1680055ce94e28008e415001140038b12000139a0201004dd4e .nil)
  0x1f32002669f4004b000bebd40007be98003a330b77c00001e0461e3bc .nil))))
  0x88856e07240a9bc39a36668008032c0ab8e7563660a9a82aa00241fcc2a670a885d4a0ff2839029639d19fc400013400884245 (.node (.node (.node (.node (.node .nil
  0x8004f5ad800560020012800027f4ae2c002618431571bf .nil)
  0x8004ebf9800537e300022fe200008006fde01a5051bcfc (.node .nil
  0x120000002280040023105105fed7 .nil))
  0x501d6406c002b0004065400024e880044f7093d400001c4441e3f8 (.node (.node .nil
  0x67790adebad76ab29fe001580039e2aa828001200266a88e7e29f0f3bc002026006161f8 .nil)
  0x8009e001001300020020dca8000014d4416ffc (.node .nil
  0x13800200150008000710209bbb7f .nil)))
  0x2653800098c6d0000c2d20011b7a0004c63280098c231d1100dcd7 (.node (.node (.node .nil
  0x8004e00070455c0f000240012f9100053ee01a1265b9fa .nil)
  0x8004d55e800109ff000940040021a9d400021a10a5ded3 (.node .nil
  0x1000a8004000400040026105111fabf .nil))
  0x800500010009a001a0f95a7000021bc4000318aa8cdfc7 (.node (.node .nil
  0x200280004004db7c800160010012800400138003b7e41502c4d36f .nil)
  0x77c800a000177bb475e001511340007749911c8e9122188000ef30800475e02420c0db68 (.node .nil
  0x1000b4002001280000044101105dfcf .nil))))
  0x55e882e0a114ddb557600058005572a0012824e002555943ea001187c400022402a4d353 (.node (.node (.node (.node .nil
  0x8feb178200248009d067dcf8004a000dce8cbcf0bf0af056c60205001ed54 .nil)
  0x13fae000a7e52002001200029bd300027ee21a1065bcbb (.node .nil
  0x200018002001100000041122961ffb9 .nil))
  0x120000002280040023105503fed7 (.node (.node .nil
  0x1000c00020016800000451112bcdfdf .nil)
  0x37f5800100120002002100080021161463eef9 (.node .nil
  0x3c030efe80012001bb0900040021709c0020185214fdea .nil)))
  0xe7558001ce6a73880092001737a1cda0023392400021e2067f0bb (.node (.node (.node .nil
  0x1ada40de002d33b800490364ff4000b15080052002150a285aba908a7537a026006124fc .nil)
  0x10013d7fe00060008002b000306d400100120000c1b20008002314440362e7 (.node .nil
  0xcef1e3bc00574d66ff4000b0010a750000dfb8e75629d1375c004122046366f1 .nil))
  0x268008000a000000900010009c004000200080001102019da6d (.node (.node .nil
  0x4e4f7791400291f9d6dd0000bfc8c00542d16ffd37a0221065bcf2 .nil)
  0x1a856bbe4000a76d80048e9100108000f330800740a01e21c1dbe8 .nil)))))))

noncomputable def cN101 : BT :=
  .node cN1010 0x2c616d805c42dee0b6858da16b0b4a82861654859c26680b2858ce0020b0980460022857c2664341004980f cN1011

noncomputable def cN10 : BT :=
  .node cN100 0x2fc126f05e82ed80b905bac16a0b3502c4126905082bd00ad0559c1520a7302941465050827c609d04d881320970825412606840016010 cN101

set_option maxRecDepth 100000 in
noncomputable def cN1100 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x6016c80480017ae5000240040020eb8c00201a4061e5fc .nil)
  0x48e780009376d00026a540014d39c0029af29b2400441c129cdb4f (.node .nil
  0x2800080009000800480000010c004000080040020105000fde4 .nil))
  0x3a3c000c0008009600100128000e8d3ba34000016046de37e (.node (.node .nil
  0x1c9970007936900100091c9900018001c971f25400221a2065bcb3 .nil)
  0x657e195f0003800195f58008002a0006575000100118002002200040043146400b2a7 (.node .nil
  0x111bc5180b28d2ae49aa235a000f68aa5febb144d76eea5969ae3c933de008e5ceb8f14c8c00402c14049ac2 .nil)))
  0x41a9bb8000959ee0ca87cda002101a9552acd480083fa755d87e4c1f355a954da1f31a36c3de23412249913 (.node (.node (.node .nil
  0x4eaf78007742c000c534f2090001400309f0e60c00001c54016f5c .nil)
  0x1406955980050002001180009fd1800716e21a1065fcb3 (.node .nil
  0x6dc80018d93000100040011000400411609c1efe9 .nil))
  0x6015b0a48365974149d862723db0c4ab9d2cb8cb125270949cb120285001fc54 (.node (.node .nil
  0x8009a000b02a800200238003ad251612bddb5f .nil)
  0x8008e000ba198000de5100040041161463ff39 (.node .nil
  0x8004df7c8000e001c6b94002b6320003dfa3181005df47 .nil))))
  0x42b986606c841fbcc128216a1545eec425a0fd6617429a107e6b330e650425428986488191d28d09e84d1212c58614409004681 (.node (.node (.node (.node .nil
  0x578282fd8004e0019a894004002180021921185403fe55 .nil)
  0x4e4f75ffc00291f9aebd00014818aff20000b7f537a0221061bcf8 (.node .nil
  0x138002001480000046121265bdbf .nil))
  0x8004c0010009703b000aa0720003c0dc0001184299e37d (.node (.node .nil
  0x3b9ce000d61880040010dd0c0000161461ff78 .nil)
  0x140002001280000043109502ffd7 (.node .nil
  0x20000c002001100000041102981fff1 .nil)))
  0x2c6780b24566f1968aeda2bf17bb05662c558b0c566a1848afd004b15998004c4328c1457232c01004297 (.node (.node (.node .nil
  0x8004e000706540009818b81e0000800800401a1661bbf8 .nil)
  0x120000002200040023109d05fee7 (.node .nil
  0x800910510001c004001100040041146891fe79 .nil))
  0x1431001405904c578b0067ce26d9315a001480b28660014cc05cba8a188008abf8a178c58d42d150ac47a03410240cd2 (.node (.node .nil
  0x800500010009a00200116bf60011dbbc00021912a4dfd3 .nil)
  0x351e00086a0c0007d4680049a7100108003a8b08001b6e01c28c0ff68 (.node .nil
  0x114000002200000043101101ffc7 .nil)))))
  0x8c243d810f48c2d00013258497263a487a42540bc48c2721a9094800221f8898a4c30905c8720301040cc68 (.node (.node (.node (.node (.node .nil
  0x1000a4002001400080003105103fcf7 .nil)
  0x8004f000a7cd8001b94ada2800055c9400011a03b963fd (.node .nil
  0x7c430000b41da000682a0004002280070e23189502ded7 .nil))
  0x7ad91fda00223fa9ec2f5f480088fe77aebd6cc4797aa909aef590bd5deaa0261241d92c (.node (.node .nil
  0x800a0000a3e9800200228004004414ad02ff8f .nil)
  0x118a602c915fbc65abf36b224002c001321502c50001c88e32d2afb590232408804e57 (.node .nil
  0x1c82e001000920020012000142d300027ee01a1065bcbe .nil)))
  0x8009e002000ac000b95480080026144b1575bf (.node (.node (.node .nil
  0x4b000000920010009c002001300080005106001f51f .nil)
  0x498d7a63c002b4f580094179000a13b600232a1400031c010572b7 (.node .nil
  0x7a85a002000900020021000340601629c1dfea .nil))
  0x4c2c005016519f5c93f4b7b400130d54c2c0045484cc1c62ca9818a5fe000099f400402816209bd0 (.node (.node .nil
  0x2da20028000ada2d0015a0cbd9b00012cae0011d97c00021c2a84dfc3 .nil)
  0x1240020013800800011228e9fd7d (.node .nil
  0x1000b400200128000004310a901dfd7 .nil))))
  0x8004e000a6f5400200124004002400002be61a1065b8bf (.node (.node (.node (.node .nil
  0x6dbc002c0006db560020010800315d080020ee0184b91e7f8 .nil)
  0x2a8d8000933ad0002b8520014c4a000455f2800938631c1104dcd7 (.node .nil
  0x1000c000200168008000710ac40df7f .nil))
  0x200028000002080040020106399fbfc (.node (.node .nil
  0x43d7774d4000aac1800094e300088001d2f08009b7201e21c1bbe8 .nil)
  0x2000300000024000400271208edee7f (.node .nil
  0x2c9380008f26d000323d0002646940002c72000590631c2980dec7 .nil)))
  0x8004e000356d4d5900025aae00008005aaa01a5041b9fc (.node (.node (.node .nil
  0x4ebb7c9fc004c8d4800560008d3980013b11000616a11c444367b9 .nil)
  0x4e8570005d8aa639800520006359d2fe001080052fe01c5041b97c (.node .nil
  0x200008000002080000040106991fff8 .nil))
  0xd6c54af04f0a75c27c2da30b6400258004b78a0001e2ce27c02388e7e27c08d3552e02a04612378 (.node (.node .nil
  0x8009be090002000400128008002316142fded7 .nil)
  0x400080008000c000800500000011c004000300040024100442ee2f .nil)))))
  0x2152bc00429d7000854ac15180056000150a800429f08a74004022046123fc (.node (.node (.node (.node (.node (.node .nil
  0x1000a0000002300000042105111febb .nil)
  0x800a169f00034d9600030008002414121cdfaf (.node .nil
  0x20004000200128008000310562effd7 .nil))
  0x1000c00020016800800071028c0df7f (.node (.node .nil
  0x12400200138008000112a8e9fd7d .nil)
  0x563d7d8f4002b62680094c6d000a17de002365bc00031c010172b7 (.node .nil
  0x8009a000f6ca0002002280040043141503ded7 .nil)))
  0x1530c0000b53480056a28000a984a0005a3914bab37180055da2201104fcc3 (.node (.node (.node .nil
  0x2839a20d600139474c3a6000ec2cb0519228c0050cd10008c3a1206801fe11 .nil)
  0x124002001300000044105215fdaf (.node .nil
  0xd25800180010012fd3a00048004004616006fe5bf .nil))
  0x24fa002549ec00073208008d2790000e4ee001149d400401c6001fb32 (.node (.node .nil
  0x8004c000f60d7d810002987e001459140003190181e2f7 .nil)
  0x34a60016000b49abd1480092000d27a0000e3b3800b45261e006fe43f (.node .nil
  0x3dff80009222ef858001a002f1d9122200214c9c00201c16149fea .nil))))
  0x800500010009a0004d0a0004002280042d63181904ded7 (.node (.node (.node (.node .nil
  0x108d740bc004ec566d64000b761800520008a49c004bcd0af340040204041657c .nil)
  0x616d0000c2c940005fb200040043145503fec7 (.node .nil
  0x124004000400000046125055fcbf .nil))
  0x22babe19a00260000c52b861c1bd06090001c0030cb2c28c00432048816657 (.node (.node .nil
  0x783a85babaa00060003a1e93bf8000751d00088003d0d0800aa620200981adf0 .nil)
  0x8009a000632a0002002280040043141101ded7 (.node .nil
  0x7bb4a000e829000200218003a922142981ffc3 .nil)))
  0x331c000a00033150cc30009c0040022800593a318e401fa57 (.node (.node (.node .nil
  0x30c98000977ed0002f2d13490001f2ae002280072aa31c1402de57 .nil)
  0x193f8000168a9000ad0d00015a5954ba0021800326a21c1104fcd3 (.node .nil
  0xda2800160010012b5fe0003c44c0006144211f33f .nil))
  0x200040004000380040024101044ff6f (.node (.node .nil
  0x80091c370001e69e00018003bae2141403fe73 .nil)
  0x8001000100016001000a8004000300040024100340f3af .nil))))
  0x2347c000468f68000cf680011a3ca0003469000467318000d162201100dec3 (.node (.node (.node (.node (.node .nil
  0x45fb78006192c000c27d05fb0011e1660022800a13e31c54036e57 .nil)
  0x17ab48008fa28bd48000e0019769800379d25e7400431c1001fc27 (.node .nil
  0x63152002000980018c3180040042165265fdb3 .nil))
  0x800a0002000b4000ea9400080027141044de7f (.node (.node .nil
  0x115e72abc004e557000b942ca6b800174c9000261895b7152fc004022006525fa .nil)
  0x66550cc30001c00200228004004314ec01fe57 (.node .nil
  0xf728001c002000a400400137304000416294bbdaf .nil)))
  0x800500009e4da00015fa0004002280057ee3182980ded7 (.node (.node (.node .nil
  0x1000520009649c004001080040040155041fd7c .nil)
  0x400080008000b001000140010009800200128008000310c62cf397 (.node .nil
  0x8004900100090000d359dc6a00108005c6a01a1061fc7c .nil))
  0x273e0028000a73ed9cf8008abfa0010c59400114e7400011c9622dfd1 (.node (.node .nil
  0x140002001280000044102980ffcf .nil)
  0x124000002400000047105045fc7f (.node .nil
  0x130000002380000041115443ef7d .nil))))
  0x1850adc10161f5780042b6d53680056002535a93566c93800029e52002bc535f (.node (.node (.node (.node .nil
  0x18aa2c3be3aa00166df4000a2c297a5058564a880031a30800643e02041916af8 .nil)
  0x1000b8000002500080009105245b9ff (.node .nil
  0x138004000480000040115045bdfe .nil))
  0x84690f5e002280b0b920005c6ac00290013a050000301889f2bc90c69c004024404164f8 (.node (.node .nil
  0xea88001c002000a40040013753c000414290bbdaf .nil)
  0x59f76800743e8d028008f9f700111b16dc510009b8612228c1de69 (.node .nil
  0x1000b0000002580080001110bb9e7fd .nil)))
  0x130000002100040021121663eff9 (.node (.node (.node .nil
  0x5c23824ec004d000cc9cb2f50011264a00114f1400011c1612dfc9 .nil)
  0x4bc980009d56f5e68005a002cabb329e0005800979271c0442477f (.node .nil
  0x7ae4000a000c6dd1b8b0000c004002100075e20186181faf2 .nil))
  0x4ceb833b4002700133aca0025df900015a5180019ca11c1402ff45 (.node (.node .nil
  0xa73473c13ca9e368002f8690009ff4e9a9000980029e12a77c004420121cdd0f .nil)
  0xf33000c0001ad56e824002a6b68008ce2b00110004d7d100074120202140dbaa .nil))))))
  0x1cf0adc0004159787342b6d0e5800560020e4a8296002405341a270a8853ca1c70a6902960021806435223000845243 (.node (.node (.node (.node (.node (.node (.node .nil
  0x13000200158008000a104391e3ff .nil)
  0x12095f641000ad89a68f531b588a85f79a3cc00162392c7200218002c7e224010172a3 (.node .nil
  0x291dc00100124002002300012ee4145215bdaf .nil))
  0x73e91ed8eb50012c002eb35127400490011005000020c9dd62ec90b9fdd8e0244041e07c (.node (.node .nil
  0x20002000400028004002312e8adfed7 .nil)
  0x400278008004e000d3c98bd9000200040020948c00201854112efc (.node .nil
  0x140002001200080002105616ffeb .nil)))
  0x111cc00041b5680016229000ac3d00020da94000b0d200094fe3201904dcc7 (.node (.node (.node .nil
  0x6ee5200100122432000180037562145901fcf3 .nil)
  0x80094002000a00020023633c0003145105fab7 (.node .nil
  0x68956002000a4001a3b40008002616206bf4bf .nil))
  0x4002f000800580020001c0020012800000431048056f57 (.node (.node .nil
  0x164b414bd0520016000aa6280012fcc8bed40b8c004bf31000591612009816ee1 .nil)
  0x8005400000124002001380000046122061f93f (.node .nil
  0x3e129000fc1d000097694001e0d200080043181101fcc7 .nil))))
  0x4372cbc06c62157165c6b2d1ac885523034959c9aa7d1290dc6c6400024a460004938842a30309f1c42a03010009d40 (.node (.node (.node (.node .nil
  0x1932b214b11f5c476162a0006d4d3129000a0adb135344940003204101e0b7 .nil)
  0x19d259780d8c606e2cb8d65a359181a4606d5b3909702a548b8d8c8000c0f8cbce30309f1c60602c10009d44 (.node .nil
  0x8009a00100114002002180032522141905dfd3 .nil))
  0x8009200100120001087280080023145103fcd7 (.node (.node .nil
  0x550d7563c002aacc8000fd03000080015150800aa1a01c2091bb78 .nil)
  0x453170007376ccdd80056000ce2a800508b094c400401d4441a3fc (.node .nil
  0x2000300020010800000401009a9effc .nil)))
  0x1000bc00000260000004b100b9167ff (.node (.node (.node .nil
  0x800a1c2700034004001224440002141616dfeb .nil)
  0x4a8380009652d5878000e1c100114000ba52000045231c1804df47 (.node .nil
  0x8004f0007ac580020012e18600151d580007184291637f .nil))
  0x1520614870013a90a001551f69069a3fd1f4c002a4096902002251fe8fa2202102b98b (.node (.node .nil
  0x881b02bc0041856dc7c002b0015c7549f3b859c0036032a03400032202ad5357 .nil)
  0xd4b80010002000993f2000200014a62161045feab .nil))))
  0x5f823de54f2e6b01725775895c166a058943d243d2b9a04ae0a53823c5c652d0823c60002e5884ae51f08254a1e03c40016050 (.node (.node (.node (.node (.node .nil
  0x50a57ec8c002b90680094000d90a618a0004425400461c411170bf .nil)
  0x26d937604db267b5ccea59480089aa8526936ce3f321c90002fd5100094b60281044dc6a (.node .nil
  0x10c002001100080000129665fff2 .nil))
  0x1f56c7d48001200078b887e600108f1c00201a1261edf8 (.node (.node .nil
  0x2a50c294a0005528c00270015284a002a479000547118004e46220a402fb43 .nil)
  0x1000c000000268008000510a900dfdf (.node .nil
  0x8004f000effd8001a60a0001ca51f17400021a14676ef3 .nil)))
  0x5e1af06000220bbd782bbf6800577ac5ddaee4ebb700094000bb51800176612414024f55 (.node (.node (.node .nil
  0x2df1b37c6002580037c2a000ca5cf2a900014003bdb0ef4c0000214401e35c .nil)
  0x8004d55280014aa30009f20a001280032063189405db57 (.node .nil
  0x10001a00000128002001380080006121245db3f .nil))
  0x2235feb049aa235a67d773a1287327299f603a449db7f472e700108d2a00009b8c0000281400dec0 (.node (.node .nil
  0x191b9736000baf6beb7d8ad0c8d9bd98003da5258540043200901e6a7 .nil)
  0x69c520020009c00400108001d0e01628e9fd7c (.node .nil
  0x80099f190002c0020023b8740004160443e76f .nil))))
  0x12c86d5c1730dab436aa2d5087d45a90b9a8ad01b54c09c004a252287d43632810059867 (.node (.node (.node (.node .nil
  0x8004f001000991a90002c000bdf10005792118444367f9 .nil)
  0x800a0001001340006cb29b24000414129cdfcf (.node .nil
  0x5dd078618004cb9500096000688a800088838003d1611cc443637d .nil))
  0x28afb16b717b5c1dc004a00045e530450009a07259f1000a2521204311e1b9 (.node (.node .nil
  0x4002f0000009c001000b00020014800000471210612d7f .nil)
  0x100018002000200040002000400221208c5eeeb (.node .nil
  0x8004fed98005800200120000bf32afb400231809816ed7 .nil)))
  0x200260001b22b6d480010da700019b22000200040042160845e6ab (.node (.node (.node .nil
  0x1000bc00200158000004612246b77bf .nil)
  0x392b8000b24ad0002e9501470001d62e0022800562631c1804de57 (.node .nil
  0x8004ff5f80057baf000a000400236e8c000318490176b7 .nil))
  0xab3d595d56300030fba00150006ac29aaf8004d55d000100035570d56c0040240109a9ac (.node (.node .nil
  0x1e1d4de8c0048f0d8000e001f069800179f2de7400231c1001fc17 .nil)
  0x8009200100121be6000300080022162063fcbb .nil)))))
  0xf34792c1e48f3560001e5a877a3c948f1c78a80008f0ce3c11df987723bd10eec7721360063e039 (.node (.node (.node (.node (.node (.node .nil
  0x106b000b000106958008c2a8000187cb0490008c00507b100060521204981e6d1 .nil)
  0x560f85b6c0007001583cb6d9001100056c710006dae11c2880ff49 (.node .nil
  0x800500010009b7140001c004002280030de4189402df4f .nil))
  0x71580098001218ade5a0015000486287958000c465000887de3d708009b3a0220161e2b8 (.node (.node .nil
  0x800500010008c00200114002cbf20003976318a900ff87 .nil)
  0x5914adaf1968aeda002623b1a8e32d58cbd8caa184b19502bb63298002c4328c1400432801014297 (.node .nil
  0x7b7600020013f8d600060008004b000fb6d000160d98002c1b20008004318440266a7 .nil)))
  0x12e05c0015bfa8332b7d4aafc326857e857cc18f0001000218b180082c622a1045b8a3 (.node (.node (.node .nil
  0x366e0005800a162a0006c35315f000a00059753499400031c4101f0b7 .nil)
  0xc985b60171114b82da1eb68008f8aa0a185ad21710c99c272271280082664241004994f (.node .nil
  0x3a6b669a4000bd5e80052002770a1c960020eb3400401e0061e4fc .nil))
  0x12cd00140dca3bb7939c776d5d6a3fd92d1000ac0012cf519f4e7e89668008acac9658c67c29d10cf853e130042242d1 (.node (.node .nil
  0x1000b4000002280080004102a9ddfcf .nil)
  0x1000a0002001100080000121465fefa (.node .nil
  0x20002400400040008000710d013fc7f .nil))))
  0x10005c001001293920004800138e7145245b97f (.node (.node (.node (.node .nil
  0x443d9b6500024002002380020fa1145213ed7d .nil)
  0x2727bb13e0014e0b6b6e8bfd80008001bfc8d2d742d14d752d60261045bce2 (.node .nil
  0x2635760ac0049c14800100004af99736000080071b201c5011bcbc .nil))
  0x866c1859061315acaeb06154434c66880f8008e56d8309800510b2c424c563284001e217 (.node (.node .nil
  0x12400000208004002010a9a9fdfc .nil)
  0x439578009786e000b56580006afab3c60020af0c00401e54412bfc (.node .nil
  0x1280020013800000451112bdfb5f .nil)))
  0x4d1783464004e68d8005ad1900129a3200248009a2e71d1044997f (.node (.node (.node .nil
  0x45fb8000977ed00070e50002e1b940059531800269221c1502ded3 .nil)
  0x20001c00200128000004310dc05ff57 (.node .nil
  0xdb480012000cb68aec2000080080020145211fdf8 .nil))
  0x6f9204ba9e6e0350008ec69a779be4e75f0011800472509c94e1e02a2069b93c (.node (.node .nil
  0x77d400290015da5000026d8c004ff1177c400401e5065fcf2 .nil)
  0x3785d7b075eb785af897b6b1ed6f875800b55a8248eac4e002d5699bc241f20001ee612c0442c62d .nil))))
  0x3c19dcdc78100030efe00150000efa93bd8000e7790000800277709dd4ee60240091a978 (.node (.node (.node (.node (.node .nil
  0x120000002280040023115503fed7 .nil)
  0x8009a000be79c00200228008002414129ddf4f (.node .nil
  0x637538ed00023d06000380040046141015fc3f .nil))
  0x500163ffc002b0003ff54002274a00044e9100089d211e4463e2f9 (.node (.node .nil
  0x1000bc00200158000004a12246b73ff .nil)
  0xce900140004f9575cad75e76748008ace9001100057410d6940020201400bf4c (.node .nil
  0x8009d4f10001c0020020800400401628e9bf7c .nil)))
  0x40c09ebc5ca2e370005872c0000b754c1316ca45ae0024000582260000b4482cf0008d86e0020948c35602c500128a4 (.node (.node (.node .nil
  0x112200280009122d9dd800100024889520a00024c9400231c140edec7 .nil)
  0x800500009d1da9c50001c0040022800315e4181004df4f (.node .nil
  0x130002001080080000125461effc .nil))
  0xd6d206f2c23c55c0029ffb27fa00158a84004923c8a8500009fd99c833f908a767ee02a006124bc (.node (.node .nil
  0x100050000b429fb7a0002000400431628cdfe67 .nil)
  0x108004000080080000121461fff8 (.node .nil
  0x12800400038004002612206bfb3f .nil))))
  0x7942db00b88595c16d0f5b42d69995050c2ca90b28744e0020999827219f2864c26642c1004990f (.node (.node (.node (.node .nil
  0xdc3800191e300008002002080020860144991eff8 .nil)
  0x49e3800093c6d000278520014239d3a2001326b400441c121cdd2f (.node .nil
  0x1000b8004000080040020125441bffc .nil))
  0x56c690010008f1e1000940011df180016da0185005fd56 (.node (.node .nil
  0x56b18000acb6f000e6c9b87e001300015f15dac400471c0abc477f .nil)
  0x4dfd637ec002b0003ec540016eaa0004e1b10eec00411e0463e2f9 (.node .nil
  0x200010002001180080002121647ffe3 .nil)))
  0xe49000b0004e3d58001c8ea6e980092000722a00023e338009ba6622006fe03f (.node (.node (.node .nil
  0x2000400020012800800031066aaffd7 .nil)
  0x1000c0000002680080005101100dfdf (.node .nil
  0x77cacf6780016000de79c003b3b0fb140000194441e77c .nil))
  0x8009c000acfa40015c50800800201629a9bdfc (.node (.node .nil
  0x800a1e3d0003400400125fa40002149616dfeb .nil)
  0x51e180006b42d000bfad2a4d0011c00241520001fca01c1044dd6e .nil)))))))

set_option maxRecDepth 100000 in
noncomputable def cN1101 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x130000002100040021105443eff9 .nil)
  0x40027d83c002c0010009160d00012c160011000800411809816ee9 (.node .nil
  0x262fc00047d5680005e680001a2cc2f1622940022b3200045d23201100de87 .nil))
  0x800507578005a000756b000400238001d561181442cf7d (.node (.node .nil
  0xe51800140010012000400130002826316a46dfab7 .nil)
  0xcb22ad780085c6e001257d8c250002d83a00148ab40048000309499630008f12ac1b0aff7126024400124e4 (.node .nil
  0x1000b8004000080040020121661bffc .nil)))
  0x9b3473c142200268000d9a74d99b2caa09000911ce0021a3740042201284df43 (.node (.node (.node .nil
  0x376290010009000090898001ba92ee940023185901fc97 .nil)
  0x18cd700071969c648008ca0f00014002a0d1800941621e5225bd93 (.node .nil
  0xd688002000100118004001200033e62142940ffab .nil))
  0x503b7800972ac000c665723100018004b951000a18611c4b1167b9 (.node (.node .nil
  0x1000b0000002580080001100b99e7fd .nil)
  0x8000c0000009600200020002001300000042120061e6bb (.node .nil
  0x100051f010001c0020023784c0003141001fe37 .nil))))
  0x8c546bc11aa8d370d651a2923f9f6508cf4669c0048cb3232518e5462a30c88c145f8d1768bd09f1d1760401000bc04 (.node (.node (.node (.node .nil
  0x11c002001080080000105611ff7c .nil)
  0x400300000009c001000b40020014800000471010249d7f (.node .nil
  0x2000200040002000400231250cdfee7 .nil))
  0x2819b00050795c1dc004a8228004f07500018a0e975125d604e1204211e339 (.node (.node .nil
  0x8009c000e7fa6ba2000100080020142991bdfa .nil)
  0x1000b8000002500080009115045b9ff (.node .nil
  0x1000a8004000300080000102129fbbe .nil)))
  0x140002001280000043109d00ffd7 (.node (.node (.node .nil
  0x124f605fb44bb4004bbd44d240047756cd4ca002ca88c0013451000512e1241402de51 .nil)
  0x1000c0002001680080007101844df7f (.node .nil
  0xf57800190430001f62a000100080021144891ef79 .nil))
  0x1c3c000a0010009200137c9c0040023515c00011aa069f93d (.node (.node .nil
  0x140004000680080004112a9cdfef .nil)
  0x11e58f1900024004001080080020161261edfc (.node .nil
  0x1000b4004000380080005109403df5f .nil)))))
  0x5532a8bca9e54d6152ca92b2a395154535299a4a86541414fca7a7299947cc53b29c94a6e5351947ca6604040016016 (.node (.node (.node (.node (.node .nil
  0x120000002280040023106981fed7 .nil)
  0x174b80006e928b968000e001ba39669e00218002e6e21c1402fe53 (.node .nil
  0x22cbb8b2e0016cce400490016084f899000163be0020be5da9a02010019d5c .nil))
  0x4eaf83e44002d0003b0580027c79c002eab0905c00001c1440cf7c (.node (.node .nil
  0x8009c002000a800149b49dd4000614211bb9bf .nil)
  0x4c91780097dad64980058002648a000232d2afb400431c09814ed7 (.node .nil
  0x896e0008009200100120896000300080022162065bcbb .nil)))
  0x258cbcf000022adc5894ceb400499b4800933284c3ae44e4392af940049991800028a02810049c56 (.node (.node (.node .nil
  0x8004cde880056000de7a800308b094c40000194441e3fc .nil)
  0x200038002001500000047121465bb7f (.node .nil
  0x200018004000200000042121245ffab .nil))
  0x3d84c0302419f1da0023e3a26560023bb059d65001180480027c98c0033290cc4c0000281400de44 (.node (.node .nil
  0x6e1b24e1025430b400232540b1c0047191d90ca0016449000366b180006562242880de43 .nil)
  0x380d600100124001a3b38008002616206bf53f (.node .nil
  0x20002800200138008000511d405fb5f .nil))))
  0xa03001402ba9f96a86400080c48004ca0300114d929f9185740042201024de93 (.node (.node (.node (.node .nil
  0x10a9813bc00427f6000a332b30b8005519500018afe27f10008eac120431163b9 .nil)
  0x200038002001500000047105445bb7f (.node .nil
  0x1000b400400038008000510ac01df5f .nil))
  0x80049000ba14eec500014004002080080040185001fd5c (.node (.node .nil
  0x5519774e4000a000742cb5750008eb120021000b96a01c2181bbd2 .nil)
  0x73f28cfd8008f9f700099b1600210009b1a11e2861fe39 (.node .nil
  0x2da60028000ada6db4880050000b2c9c005d8f2f62c00431c28acde57 .nil)))
  0x80050000b5bdad6d0001c0024472000088621828c0df6b (.node (.node (.node .nil
  0x2f120028000b8a6de298008b2f50010e5e600114bc400001c1624dfd2 .nil)
  0x1000a800000238000004010d615fb7e (.node .nil
  0x1000551b90001c000641080040040146099fb7c .nil))
  0x3c1d4c5d54900032a8e00050002a8a93bd800067950008800353909dd6a620240181a9f0 (.node (.node .nil
  0x1e0f85e6400090008008e00100114002002080080020141210fd5c .nil)
  0x200034002001380000041101443df7d .nil)))))
  0x432f80b2458ef1968c85a32b0013000032958c9c64a81618004e3231909400031f20c7463632c08804647 (.node (.node (.node (.node (.node (.node .nil
  0x105f001300032395987c000a813c10d10410000c00456d10004ada1204181e2f1 .nil)
  0x8004f00100098000b60ada2800015afc00211a0bb167f9 (.node .nil
  0x307e00285dac0028001709cb763000930760021a4d400021c5406fec3 .nil))
  0x13c3d8461000ac000f0d53c2c00291e390ad000273c88776dc90b79c00402a0061e0f8 (.node (.node .nil
  0xa2080014002000a40006f938004004616a06df93f .nil)
  0x59738000b2e6d000b14d0000628980059732800989631c1900de97 (.node .nil
  0x1000c00020016800000451026badfdf .nil)))
  0x2cb5200100120000237280080023145905fcd7 (.node (.node (.node .nil
  0x970821bf706001645052e08dbe8000714119688003bc108000c3602049816ef0 .nil)
  0x1000c0002001680080007109c44df7f (.node .nil
  0x200024000002100040020121065fdfa .nil))
  0x294eb253600158002532a94b80052002298a252b08b094c40040214041e0fc (.node (.node .nil
  0x800a0001001340016832f62c0004142a9cdfcf .nil)
  0x5ccec73280016001d15a34520011375c00001a0465e6fa (.node .nil
  0x7c550000f899400400118000bf62145503fed3 .nil))))
  0x1cf473c02ba0026a3740008000054ce9b336594312001226a4002320108cde47 (.node (.node (.node (.node .nil
  0x36c2a000c54d31510009c00310f300036be1185213f93d .nil)
  0x14adc00048d56e2040009000dc490002c359400187f2000ae283209102dcc7 (.node .nil
  0x1000c0002001680080007101442df7f .nil))
  0x1167de00087ab16b200258a1cabea00043cd255b000a0ab223731554000324410560b7 (.node (.node .nil
  0x5d17756f4002a00156553d150009ba260002556c00001c2109b9ae .nil)
  0x8009c000cf2ab3c600048001aaa0165045b9fe (.node .nil
  0x8004f000fbcd6002001280025803f54c00041aa443736f .nil)))
  0x800a000100114000317200019c63149d00ffc7 (.node (.node (.node .nil
  0x33598613c002d0004cfce002db59122200214c9c00211c1612df69 .nil)
  0x80092001001200009a3280080023149905fcd7 (.node .nil
  0x437512330001c002002280040043146801fe57 .nil))
  0x22b4e5579d54e7ee2bf536d874f0012c00274b51d2400490009d14e7430001080f4c311cfe98602e0045216a (.node (.node .nil
  0x97b800080010010c0040011779c0001161643ffe1 .nil)
  0x10001a00200024002001380000041121243dd7d .nil))))
  0x1c0ce03037f9bbda6fd00028de66f149becdf2837b8004c6ef37a94de600121bc4dde328a00cd887 (.node (.node (.node (.node (.node .nil
  0x128f934bf6720015c85651ead998009109594798001b352ec8400232041017297 .nil)
  0xbdfa6f467d145ef400070005eecc0004639400379f25e740043201001fc07 (.node .nil
  0x20001c002001200000043101005ff67 .nil))
  0x8009200100119fda00020001e260161245fdae (.node (.node .nil
  0x4e5d78009cbae000f2859cdb000240055b71530400401e10652dfa .nil)
  0x8004f00100098cd90002c00029d3800333611a0463677d (.node .nil
  0x960020001c002001300080004122043f72f .nil)))
  0x2e500138000c196000455aa6068005200060a984fa001080092f20205211a9bc (.node (.node (.node .nil
  0x4e4f70002ff2ae00800523f30c9a00032d5100082be0221065b8fa .nil)
  0x8004d55e8000d8c1000940040021e3dc00221a1225df93 (.node .nil
  0x1ae100033d32001510c400262378000840b00108002fc308007d320220141eba8 .nil))
  0x13438b8c12760026800278ec0014c9cb2f58b89264a00214f140021201612cfc9 (.node (.node .nil
  0x800a00010011400200220002d8e2142980ffcb .nil)
  0xe71773b1dc600258007472a0003b44c0026ef89baadc90e8d40000220461e3b8 (.node .nil
  0x8009bc450001c0020022800385a4141403df4f .nil))))
  0x2541c0002a816a9f4000b000a9fcc1c10011400416b200014fa21c0904d78b (.node (.node (.node (.node .nil
  0x50bf66e44002b0006e3d400227b9dd920012800371a31c4403e357 .nil)
  0x517c0004a4770003172a0015a7d20024b998002979200052f221c5214b9ab (.node .nil
  0x20001c002001280000043115403ff57 .nil))
  0x25c0ba6f8e4800591c100028b0a5d34000236658e380046585196880026250800638a02841816ad0 (.node (.node .nil
  0x3aae0008000a93ef000f55569e6001280045803f54c00241ca442736f .nil)
  0x80098dd90002c001a2b468a40002160467e6fb (.node .nil
  0x1000a0004000380080003101403fe77 .nil)))
  0x2000280040001000400201221e1fbfa (.node (.node (.node .nil
  0x5159132f6580a75a002e39b38e20005d15853a8dfd8004a002dfb8e75a29d14eb575212a042346d1 .nil)
  0xd35757bd9f2bb97000b2b6ccac800160005e89c004bcd0b4440020204441277c (.node .nil
  0x2d3b66f64000b0014234fec500094001ec1180037ba11d4403e755 .nil))
  0x15b359ac19e23597c508f8ee0009f6583593eaa4fab5b93d6ccfa25ad99f348000ad78cf8a7c909f1cf8a03010002d44 (.node (.node .nil
  0x400300008005a0000011c002001080080000101630df7c .nil)
  0x54a690010009000172599c820002000138201a1045fcae .nil))))))
  0x1f8086003d018b8076039680d4062a01980c52207016a03c20293872c04a60118084a01f00b9030201b1846402e26010049803 (.node (.node (.node (.node (.node (.node (.node .nil
  0x800980010012c00400156be4000714429de37f .nil)
  0xc1a606153c7b6cee00060008c2a800148e4b04b5fb8c0042c710002ca61240980ced1 (.node .nil
  0x3cba8000796ca000f2b900040021800128e2185503fec3 .nil))
  0x3b9c00290003b54e00077289cbe0010800800401a1061fd78 (.node (.node .nil
  0x72b60001001140020021800196a214ad00ffd3 .nil)
  0x2522b8000c2152e3c5b299c9800100015cc98000291200003560205015b8ae (.node .nil
  0x120004000180000042101503fef3 .nil)))
  0x124002001400080003105905fcf7 (.node (.node (.node .nil
  0x114002001180000042106901ffd3 .nil)
  0x9a00000120002001380080004101005de6f (.node .nil
  0x80098edf0002c002002100040041160463e7f9 .nil))
  0x10d90002e422c59500024d298af8009000262c980012672c9940023204101f097 (.node (.node .nil
  0x8004fb118005800200120004002100057da11809916ef9 .nil)
  0x1000900014fc9c00400230005c8621a1065fe3b (.node .nil
  0x8009c000c158bc76000080080020145611bff8 .nil))))
  0x9752eae00125f5497b4baa4004979380082e66205215b93f (.node (.node (.node (.node .nil
  0x48cc000c00048cd200100120001135280080023144901ecd7 .nil)
  0x2bc14251c00270014d44a000883900050891800308211c5403fe45 (.node .nil
  0x1e857000716a9001000918b50009c0019332e4c40023181005bc57 .nil))
  0x10a9813bc0010a76429592ab85180094000850a4a8600041d58004620411160bf (.node (.node .nil
  0x8009d5d10002800158949dd40000142199b9fe .nil)
  0x800a000100134004001280028243151502dfd7 (.node .nil
  0x8009dcff0000c004001100040040142981bff2 .nil)))
  0x800506528005aca30002800400238001942618a440db3f (.node (.node (.node .nil
  0x800a000100134004001280032a64141502dfcf .nil)
  0x140002001280000044101104ffcf (.node .nil
  0x8004a0007ab530a5000a000397536c8c0003185101f8b7 .nil))
  0xd2ce0000a5bb80014b558006966a3d78000e00200118004002280080044182002b30f (.node (.node .nil
  0x3bb30000aefd1dd30001c003dd7280080043181402fe57 .nil)
  0xd4fb5ff600066a6c000a2188004840b00108002f3308005b4a02201c1cbe8 .nil))))
  0x2317bcc5e0016188c004a2c2945505d70011ca3661d30008c5a52de98ac658531488c4e62508008c4603440016a10 (.node (.node (.node (.node (.node .nil
  0x33095b5e001853b0cc232d58cb6162a0006cc52543000a065a661314dc000324410160b7 .nil)
  0xf1a8b5a001bc1a40045e74078d73a7758a8b4a0022f39173a58918002f020241005dc46 (.node .nil
  0x124002001400000046121065fcbf .nil))
  0x8000d0010001800200028000002480040027100045c97f (.node (.node .nil
  0x39aa000800039aab000735d556f0001c002002300080024142042f32f .nil)
  0x2663c1986cb568001966865e8004e00165e9994600228005936320ac00de17 (.node .nil
  0x20001000200110000004112a9c1ffe9 .nil)))
  0x11f65cd80d8cb9ae296a305a363159a48368fd40ac51f67212a3a4a8c12128c28a2b1094b428a03410009c54 (.node (.node (.node .nil
  0x32c766fc4000bde78005200095c9c005b3b0c23400401d4041e57c .nil)
  0xc8480016001001283fe0003ab4c000614023df33f (.node .nil
  0x3e24000c00080096000d65a000200236b2c0004160443e6af .nil))
  0x14c493af1b09275c649639b270a00258002706a0004dfcc001188894f653d093d54f6028444123b8 (.node (.node .nil
  0x6dcc72e10253d2b457e27530c8ec52500154cc80017fb8c0036b510002d661242900df81 .nil)
  0x10005200100121d62000080040040145041fcfc (.node .nil
  0x1000a0002001100000040106991fefa .nil))))
  0xaf859e01bd20ab80041eb6800837ea0de931d200209ca038215f380082724241044986f (.node (.node (.node (.node .nil
  0x93e800151e50000c004001100040040146181fbf2 .nil)
  0x151473c11c69bb680011baa000a6d4e0024d79535e0022201c000320128cdb47 (.node .nil
  0x8009e0010013000172a38003d1e114d4436f7d .nil))
  0x854941de58713db00025b1596bc002a8cd8000e09d13d884f6756080060ea02442916378 (.node (.node .nil
  0x138004000480000040121065bdfe .nil)
  0x68540010cff8000fa130009000400210005ade11828c0ff69 (.node .nil
  0x200010002001180080002122ac5ffe3 .nil)))
  0x26c7b5b8e00060009b4a86d28ecced8f0011073adc510ecdb8612608c1ce69 (.node (.node (.node .nil
  0x4dd37cf04004ce2e800560009d6a80033b94000276631e046f62f7 .nil)
  0x4bb98000882ef8428005a001756b0004bb93800329e11c14424f7d (.node .nil
  0x200030002001100000041114b91eff9 .nil))
  0x8009d58b00028001589080080020142199bbfc (.node (.node .nil
  0x78860000683a0002002280040043149502fed7 .nil)
  0x920010009c004000300080001122069fd3d .nil)))))
  0x8923b58114c892d228912d4001228a400244f411348967224911c84452218800444108f0475e03020c0d868 (.node (.node (.node (.node (.node (.node .nil
  0x1000580008bdac002002100040041144b91e7f9 .nil)
  0x2b7fc00037016800abf2c001255969560012adfe0023dbf400012102b8c37d (.node .nil
  0xf35800129510002000400138003cce114d013fc7d .nil))
  0x2000c0000f476bd24000b000800940007a3a4004001300040044140340d1af (.node (.node .nil
  0x800a000100114001473200028fa314ad02ffc7 .nil)
  0x1000c000000268008000510ad00dfdf (.node .nil
  0x14000400030004002410661affaf .nil)))
  0x72609abcec427b704dc002b143a5f5497b140a44fe979389ec2e66284215313f (.node (.node (.node .nil
  0x800952810001cc82000349d40000146019fb3e .nil)
  0x2000200040002000400231210cdfee7 (.node .nil
  0x5dcec77180016001d3e880040020e8dc00001a0461e7f8 .nil))
  0x11bdc00052e968000d1a9000cbad000297494ceabe7180005622201100dcd3 (.node (.node .nil
  0x1835c000486b68006a668001417cb0515fb8c0022c710003b121202980ded1 .nil)
  0x7ccb9058f150012c000f9d5377c0049001377d000073c99c83a330b77dc2a0260061e0bc (.node .nil
  0x5d0aebfb80052000c109e3c200108007cfe0185041bd7c .nil))))
  0x27660002423b93ae000680013aaa001211d26cb4b998004979200092f2220121499ab (.node (.node (.node (.node .nil
  0x6da400290006d9cc00088a8a2e6000080080040185211fdb8 .nil)
  0x138002001480000046105215bdbf (.node .nil
  0x120000002280040023105101fed7 .nil))
  0x89d80019139000280050dd480061be889b8004e00289a94004593180061be01c4001e856 (.node (.node .nil
  0xd21d1be0cbf3d2ba8867a9335bec52500156348002e968c0047a5100068ca0242900bf82 .nil)
  0x33da000800033d6ccf48005600200119ae6001200073d22180944e7ab (.node .nil
  0x1000bc00000260000004b100b9567ff .nil)))
  0x11995c002332a9a8200248009a5676a28004a0006a18da820020b4eda360255001b954 (.node (.node (.node .nil
  0x64670000d5ada0009baa0004002280057123182900ded7 .nil)
  0x8009c000bf7a80040014e50c0008165055b8ff (.node .nil
  0x8004fdb78005800200108003b79080023320184b916ff8 .nil))
  0x55197545c002a000545535130001ea220001543c00201c2091b97a (.node (.node .nil
  0x7804000deff80012001bb090004002170c40020181215ddea .nil)
  0x80050000be0da4910001c001ab5300072ae4181442df2f .nil))))
  0xfd635580d5cf8ee18b8d6541eb3eaa46ae7ed39d046aa53f58c5c80003f48c3d635709f1c47602c1000b944 (.node (.node (.node (.node (.node .nil
  0x1000bc00000260000004b104b9567ff .nil)
  0x4d0e6b3047c9a75c93bba2b40017e13cd8d1f25477c60488eb4778afca0010ccec00202816109f48 (.node .nil
  0x1000b40020012800800031212addfd7 .nil))
  0x20003000200158000004a104443e3ff (.node (.node .nil
  0xcef700be9d6002673b4004be7580012001e7499d1229d14ebd752122006365b9 .nil)
  0x19ab67ebc30ccfd633ec004b000b3e540001b09c00418608618004020c441637c (.node .nil
  0xcef6e4be9d2002673b4004b00073ad4000e779800429d11cfc53e122046363b9 .nil)))
  0x1313e0373628bc004c4f6b15c002b62ab14d000262898004c4f2b13589632409005697 (.node (.node (.node .nil
  0x10c002001100080001121663fff1 .nil)
  0x632400300010008aa11000100040021a38c0022185284ffc3 (.node .nil
  0x20002c002001500080007104295f37f .nil))
  0x70300140dff0e86d054de2937d80051425a0f9684600021bc4004320a88cdcc7 (.node (.node .nil
  0x200180000004d00000098001000ac0040005000000441103c4c3ef .nil)
  0x350a00086a0c000a76d80048e9100108001a81080073fe01c21c0fbe8 (.node .nil
  0x8004d0007bf53efb0009c0040022800628a4181005dd4f .nil))))
  0x41ff8000556ed55a800160014efa83fe0023aaac00061c023cd33f (.node (.node (.node (.node .nil
  0x12cbb373a0005baf40049000ba04f1f90001628ba730babe28a0204001e55c .nil)
  0x1000b8000002500080009121265b9ff (.node .nil
  0x684d00010011db160001000800211628e1fe79 .nil))
  0x2a99545e52f864b218e00158000a8aa000b1e505fb2e19ca76c1b28008a7632444036257 (.node (.node .nil
  0x1000c00020016800000451022bcdfdf .nil)
  0xe736feb1bf6fa7592a5c16900138050df37d899b9afaf1375db9a12a0063e4b9 (.node .nil
  0x200014002001180080002125627ffd3 .nil)))
  0x4e6763994002b000395d40016eaa1ba600110eec00001e0465e2fa (.node (.node (.node .nil
  0x62ddc001001240020024000137a6161065bcbf .nil)
  0x1000c0000002680080005102980dfdf (.node .nil
  0x43c778009bfacdfc8001600114ea000429d1375c00411e046366f9 .nil))
  0x614a0f043b882de5070c2b52ac14f61b2d00ab4019b2d47f33659c29e5072577c0001280298436d (.node (.node .nil
  0x1000b8004000080040020105441bffc .nil)
  0x340a00180001b7ad1918008d9fb00110002d7d1000341211c2940dfa9 .nil)))))))

noncomputable def cN110 : BT :=
  .node cN1100 0x403b8052427ee01d8009a1470a2a8286141484d4266809f84f4e00209d98272137284d426633c10049817 cN1101

set_option maxRecDepth 100000 in
noncomputable def cN1110 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x2022c00100090001d7389fe60010bffc00001a5461eef8 .nil)
  0x101a15b8202c312f0aeb439a8150a7b02bad025b4082baa0e3800916090c49db0e14f2853db0e32c00ac4257 (.node .nil
  0xf26c11f29117792c000d00178dc8911c158bc8e0000a3e400202016109fe8 .nil))
  0x3a5c000c000b80d600200124000e893800800461a006be53f (.node (.node .nil
  0x1000a400000240008000612a86dfcbf .nil)
  0x131ab800196762f640049cb280010000cb1997360010800b1b20205011acbc (.node .nil
  0x8009c000f69a8001c0b100040040161665bbfa .nil)))
  0x376adf82b7d5bad0012b6d01b95299c004a59300095b24241044de2f (.node (.node (.node .nil
  0x5ba57eea4002b0006e9d3213000a00046613483400031c490174b7 .nil)
  0x318ee000e315200200118000a0d1800541621a5265bdb3 (.node .nil
  0x200040000002300040024101940ffaf .nil))
  0x912c125f051911b244321f5800243a930bc10d121b90c98c1a56110a1e41a12c491164b9 (.node (.node .nil
  0x200010002001100000041102981ffe9 .nil)
  0x5c629000b80d00007d39dc1a000337c400221a2063fc3b (.node .nil
  0x1000120010009c000002280000041101213fd5d .nil))))
  0x88143ec0e4887d6a1fce48c39221fd687f43da90fa87b3a1e50ee5439a1bc880b43a8d0e687111cc10de1350280c341 (.node (.node (.node (.node .nil
  0x200024002001380000041105213fd7d .nil)
  0x60261371001262238074157d8627000e01498030010cabec5b0c21d51e0245000fc64 (.node .nil
  0x64be000100114000b312000166e3141104ffc7 .nil))
  0x20ca88318000e00182a94004002180020c22185001fe53 (.node (.node .nil
  0x8009c002000a8001cfb49dd4000714209bb97f .nil)
  0x58737800adc0ccda800160016899da220002800335e11cc403675d (.node .nil
  0x550b75644000ca9280007d0100088003d3708006a6201c0981aff0 .nil)))
  0x4183118083082ef0a80e4dcc6f000b42a09916125c696b0010aad40021889c37a1500854037a02c0440037c (.node (.node (.node .nil
  0x120000002200040023101101fee7 .nil)
  0x55070000aca5a002001140009a1200014fe3181904dfc7 (.node .nil
  0x8004a0010009000182a9a09a00018003d5a2185101fab3 .nil))
  0x800920010011c00400135104000116a869fd3d (.node (.node .nil
  0x200030002001100000041110b91eff9 .nil)
  0x6a5400290013b550001d3589c9e0000b7f400401e1061fcf8 (.node .nil
  0x8004e00078dc8001c158be3e0000f8fc0020185611bfe8 .nil)))))
  0x1140584ff000ac0004fd513ec00290011005000020c889f24f7093d40040244041e0f8 (.node (.node (.node (.node (.node .nil
  0x8004f000c255800164aae14600051d58000818419162ff .nil)
  0x2b9ec00027c745cec0027b9cb3aca001b9b900055a518002e6a1201402fe45 (.node .nil
  0x8009a00100114001e73200031163149503dfc7 .nil))
  0x24d80098f197c0ac000f7f50005bbe8000bdf4cf7b00010002f710bd940000220441e2ac (.node (.node .nil
  0x7336000100114002002180028e6214ad02ffd3 .nil)
  0x592300009e4da002001140002bf200019063182980dfc7 (.node .nil
  0x43c77800752ac0012ead00025d589bb20020efe400001e14616ef8 .nil)))
  0x70224d80524532e1268925a1470a2a82861474859c26680a4ae64e139512942e61331800027603410049856 (.node (.node (.node .nil
  0x120000002280040023115101fed7 .nil)
  0x63f520010012000055f200080023145105fce7 (.node .nil
  0x6a240007d4680009a7100088003ea10800342a01a28c1ff68 .nil))
  0x4bbd0000988900040011800261e2141101fee3 (.node (.node .nil
  0x16ddb33c2ccb6dd6f674000c000d97ce002b2d96cb6002259cc0003200a8ccf47 .nil)
  0x96001000a800000238008000012246df37e (.node .nil
  0x1000bc00200160000004710d4436f7f .nil))))
  0x2503b8002a05506654069500864d09ff0af9800018b1800830e2261065b8b3 (.node (.node (.node (.node .nil
  0x464c000cdb68001458700088003161080062f60184391ebf8 .nil)
  0x80094002000a0002002326340003141105fab7 (.node .nil
  0x1000b400400038008000510a801df5f .nil))
  0x120002001380080005105005fe5f (.node (.node .nil
  0x8009d58b00008001cff080040040142991bff8 .nil)
  0x67dc000c000b62500020011c73a0001361c00211a08e1ee79 (.node .nil
  0x1000c0002001680000047102abcdf7f .nil)))
  0xd3d1c3bc72abc37000470ec00035a54d6700025aae0020af0daaa022504129fc (.node (.node (.node .nil
  0x8004e0004e255c510002400137d100052e20185045b9fa .nil)
  0x1000b8000002500000040105615bbfe (.node .nil
  0x617ecdc8800160020011f4e600128003d763184403e757 .nil))
  0x1535854cc000c000d4c4b50b0010c00479310006a5e11c0980efd1 (.node (.node .nil
  0x3c1b0000782d20013e6a0002be9280080043181100fcd7 .nil)
  0x130002001080080000105441effc .nil)))))
  0x10bf602fb065bc5f22eb689d45eec158832d60cb158a800005348bd45e68025832cc2f1177940022ed20bac5d233801004087 (.node (.node (.node (.node (.node (.node .nil
  0x4134000b00100095aff000a0004002300035fa2184111f2bb .nil)
  0x8004f000dabd8001aeeaebb600035ab40001180b1967bd (.node .nil
  0x798e0001001100040011709c0001145612ffe9 .nil))
  0x102496700013bdda3af00128000efb491340027204911c8409221880024410800875e02820c0d968 (.node (.node .nil
  0x72d6000100114002002180028a2214a980ffd3 .nil)
  0x8004fcb980056c55000a000400233134000318090176b7 (.node .nil
  0x4f8f78009772e000e08d80006388b89a0020c6a400201c54412ff8 .nil)))
  0x455f500016ba95ad8009000112b98000b592a88c00231c5105f897 (.node (.node (.node .nil
  0x18a8812bf71200166de604a80006f14bbc30008c0030931000249202049816ed2 .nil)
  0x200040000002300040024101144ffaf (.node .nil
  0x7a7c000c000e965600200124001a473800800461a006fe53f .nil))
  0x1935a650a0013800a1ba600149f4a0028678c0030d11000251601c6801fd12 (.node (.node .nil
  0x2649c00048616f61c000c000b23d032364694001d85200099063200980cec7 .nil)
  0x7338005200200120002e4b1000800401a1065fcfa (.node .nil
  0x576177c3c00090005f7c80015ed8be1a0000f8fc00401c5211bde8 .nil))))
  0x420b80008416f0008615a9af000ac0049ad526ac00471c02bc537f (.node (.node (.node (.node .nil
  0x36bec0006d7540018a9a62a2001380060fa6185213e93f .nil)
  0x5873861cc004dc388008ed030001400386f0e18c00001c9400df5c (.node .nil
  0x800500010009f0b3000b40039576000800471814424f7f .nil))
  0x115ede00186fae1ba002514bc004900114bce599000940010db18008b2601c60017156 (.node (.node .nil
  0xa29d4c5c7c100033a2200050002a8a5a9080047541001080035970800aa6a0240181abd0 .nil)
  0x8009ac650001c00400128001a9a3141001df57 (.node .nil
  0x20003800200148008000610292bbdbf .nil)))
  0x4cdd8337c000a3d58004e00266e94004cb5200019b631ca400fb47 (.node (.node (.node .nil
  0x1000a0004000380000042101413fe7b .nil)
  0x169a8c7a8000e001c9c900040021800145a2181005fe63 (.node .nil
  0x8009200100120000eb130000bb60145045fcbe .nil))
  0x11620c9be2c4e5d7000698ac000535d54d5000240054d315304326022106529fa (.node (.node .nil
  0xef1800200020009c00400120002e721141442ff6d .nil)
  0x6a8c000d000800940010011de96000300035424141245db2f .nil))))
  0x1069b0606c7362b832a68368000252a3439b0d237606298d06177283144fa40bb9a0c66c336088d7e000099f43fa03c12009980 (.node (.node (.node (.node (.node .nil
  0x920010009c002001300080005106801fd1f .nil)
  0x1bd4c00017b348008faa800022f4c002976940017a12000af623201100fc87 (.node .nil
  0x1000a8004000400040026105115fabf .nil))
  0xfe100041cceadd48fcdcbe8001393cefdf00090002fdd10009fb60241044fc6a (.node (.node .nil
  0x272ebc004e5d700069a2ce6d80052000a6b9c0054cd1530699602210652d7a .nil)
  0x8004dccc8001598b0009d99600128001992318a401db57 (.node .nil
  0x7334c000a4e9400400118004004214ad03ff93 .nil)))
  0x17298d5c00016fb0000c0f53034004916b80010000605985220010800827a0245011a8bc (.node (.node (.node .nil
  0x27ae00280cf0cfaf38b2265a00247fb25a2000599f453a8dfd8008acacdfb8c67c29d10cf975212c042246d1 .nil)
  0x2b5d3770508df25a001564a8000acd4800942a755d8004cab355a954daab31a36c0042281224d913 (.node .nil
  0x4004a000363520020009c00200230001c4e2162061f93b .nil))
  0x9d1800a09a69d2bd6ad3a168006752b4d34e9d13a50011a7460022a742742324242a5697 (.node (.node .nil
  0xedb80011d99000100020021800800221628c5fee3 .nil)
  0x8004c76f80056000d1ba8002e1b1000800411a0463e3f9 (.node .nil
  0x6f958000de89c0020020fb1c0000155441ef7c .nil))))
  0x8004d53c80010a77000954ea000229cc00231a108ddec7 (.node (.node (.node (.node .nil
  0x237a5dc38004600200108001285080023960186981ffd0 .nil)
  0x1000c0000002680080005109904dfdf (.node .nil
  0x800a0002000b4004001380033a61151442df7d .nil))
  0x85497a5f1932bfb00031a55c6bc000a2ac97a5057f2ac8800502108006082024419162f8 (.node (.node .nil
  0x4db970003a6a9ae6800095cb00088001d4508009b7201e29c1bde8 .nil)
  0x68954002000a4000e2940008002616206bf8bf (.node .nil
  0x20002c0020015000800071302bdf37f .nil)))
  0x1c3200060004004b000385d2002000a000200230001c2a2160061e4bb (.node (.node (.node .nil
  0x1343e18c2ed77336800a5e260014c9cb2f10011278a0011cf440002201606df83 .nil)
  0x1000bc00400060008000b12444367ff (.node .nil
  0x80099bd10002c0020020c2340000154441e7fc .nil))
  0x1adb3a5e58414eb80055b5656cc000b150800520003e99e99aba908a769960260061257c (.node (.node .nil
  0x1000b400000228008000410129ddfcf .nil)
  0x1e4e955980050002001193fa0002000138221a1045fcab .nil))))))
  0x20d105c040a209706543e6d10380016205101a84021fb487fc3fa70fd87e4c1f30fb943ea1f3187c43de23802249113 (.node (.node (.node (.node (.node (.node (.node .nil
  0x289c000b00100095af5000a000400236bcc0003184105f2b7 .nil)
  0xb31d99e1665b31b6cc20006597c0048000d974ed87b2d96cb20022595db0e324088cce47 (.node .nil
  0x8004e00070646001e0b8bcaa0000cbdc00201a1661bff0 .nil))
  0x714bb558435714ac002e0153b5c000900010acc0026ef89baa4050b7d40020260061e1b8 (.node (.node .nil
  0x1aec262bc0044c570006ff2ce5480052002a6ba192d42d16f0137a02610652cfa .nil)
  0x4004f0008009929f000200020020948c00001454116efc (.node .nil
  0x800900007338c00400116ffc0000161465fef2 .nil)))
  0x16469000ac85000058a904560011800036a2181905fce3 (.node (.node (.node .nil
  0x48b50000ddc940040011800375a2145901fed3 .nil)
  0x548ee000609d400200124002973300012f24185215b9af (.node .nil
  0x100058002000ac001acd50001c361160463e3fd .nil))
  0x491c004a2c3976511c90011ca3a61d3000a4b252d9c97c725d8668800525b0800a48e02c6001fa10 (.node (.node .nil
  0x4bf57800829ac000d8c57d75000280042c11000858211c039163f9 .nil)
  0xd218000e0020009800200210001b1a0162861ff3a (.node .nil
  0x10009c00400030000004512123dff1f .nil))))
  0x12a65cd71734fa2d3008dfd241b4b0a124a95f391ed2365001181c88e92cb8d16e2f9094b524a03410019c44 (.node (.node (.node (.node .nil
  0x1000b0000002580080008104991e6ff .nil)
  0x3115760ac0049000af6cc000c149304a0000800704e01c5211bdac (.node .nil
  0x114000002200000043101105ffc7 .nil))
  0x1000bc00200158000004a10644373ff (.node (.node .nil
  0x741600010011400200218000f262142980ffd3 .nil)
  0x685500010009ad370001f3a6001280033a23191402df57 (.node .nil
  0x47aeef7580015d2b000139be0011000800401a21c1bbea .nil)))
  0x2649bc65a31d6b24c004c000325d6327648a0002bf128c74004320098146d7 (.node (.node (.node .nil
  0x800a0002000b40009113cd54000414161edf6f .nil)
  0x8004d0002cad00015259400192b200055063181905dec7 (.node .nil
  0x124004000400000046105111fcbf .nil))
  0xa4fd2860000a53ae94a0015528c0047a4fd284b49fa479000547118008e46224a402f343 (.node (.node .nil
  0x78770000f0eca000ba49000372b180019da2181502ffc3 .nil)
  0x38af3e2c00110c56f2d0012800443143cac002623380008465001087dee2b0800b4020260141e2a8 .nil))))
  0x5e52cbb0b2e5e559454be6a27d97bd25d92f89ca2a57331004bde52f697ac65e92b988bce5e50978ca2a03c4001e110 (.node (.node (.node (.node (.node .nil
  0x85495b5e002d86b35f632d58cb7612ad948005056d0011cada00236c9400032440016237 .nil)
  0x15dde177152eb6eea0024ddcc002852ecc9cf355bb89265eb9d14c9d4ba0241014dc6a (.node .nil
  0x800a0001001353860003baa40005141004df5f .nil))
  0xde51e4a47e643740001e127000bc3cc0017dd887c200208f247c20261061fc38 (.node (.node .nil
  0x9600200024002001300080004122043f5af .nil)
  0x8009e002000b0004001432b400031489816ef7 (.node .nil
  0x11400000220000004310ad01ffc7 .nil)))
  0x12f95e0022cab8004be562f8c000b5e8800520025e8a17c2bc90af7d7ba024404124fc (.node (.node (.node .nil
  0x20001c002001280000043115001ff57 .nil)
  0x49bb80009376d0002ab540014fa9c0029af2a9b400031c12acdb57 (.node .nil
  0x80050000dce5af790009c002ead2000356a1181442df6d .nil))
  0x4dec000c0004ded200100120001379200080023140901ece7 (.node (.node .nil
  0x1000bc002001580080006100b1d77bf .nil)
  0x130000002380000041105443ef7d (.node .nil
  0x20001c004000100040021106891ff79 .nil))))
  0x2a1d6a8d4000a0010008e0005159834a0012000033e3189405db27 (.node (.node (.node (.node .nil
  0x122581dbf6fe002600036fab2c1c10d058364a880050a308002436020499166f8 .nil)
  0x800a0001001340009ad5000400471412bcdb7f (.node .nil
  0x8004f00100099e8d0002c0036c03e6c4000518c403675f .nil))
  0x231600160002312b8c38000f03b0010800515d0800230a01c4a91e778 (.node (.node .nil
  0x2b6792d833c4f8af8a13e55c001ad8b19ce7474acdeb727ad98008b5b300110f8a7c90b364f8a02c10002d4c .nil)
  0x1a0d00041b7e0006682c00076db8008cd9500090004d8310005b761200840ef29 (.node .nil
  0x110002001180000042102901ffe3 .nil)))
  0x1b7200280001b6ed6d08000e002223900024431000072e11c28c0df69 (.node (.node (.node .nil
  0x1000bc00400060008000b12046f67ff .nil)
  0x1000b8004000080040020121461bffc (.node .nil
  0x1000bc002001580080006104b1177bf .nil))
  0x10014000156f70002906b0008009400100118002002280040044142102b38f (.node (.node .nil
  0xfd7700094a6926b80090001a169b90e0002000137e01e1045bcae .nil)
  0x100058002000ac001acd300035961160463e7bd .nil)))))
  0x20980018000208ac80640f5101c81a92059014e4092039880e4050901480602e0069e13c (.node (.node (.node (.node (.node (.node .nil
  0x20001c002001280000043106881ff57 .nil)
  0x800980010012edd60005000187e2150391e3fb (.node .nil
  0x800a0001001370e20003e1f40005149402df5f .nil))
  0x1e7600063b2c002a2188000c40b00088002e2b08005d9601e0161ebb8 (.node (.node .nil
  0x516ca000a36900020021800397a214a901ffc3 .nil)
  0x2989275e18624eb830cc73631c4004b0002f5d40001889d32e1860861932e0244441237c (.node .nil
  0x1ee1000b0004002580080048000f1b4c000f71938da00118003dba1184403e6a5 .nil)))
  0x444a705a000135a57060014073c00465c08004aa07001114e69c11873d3822261005dc83 (.node (.node (.node .nil
  0x94001000a4000002380040026106043f93f .nil)
  0x1000c000000228008000410529cffcf (.node .nil
  0xd3880018e950001c00400108001b1201608e9ef7c .nil))
  0x1c89af606c734ab8722683680025c6a96f800520c51c3a07229192831470e44548e1c72e71c88a5ca00009b8c2be038100098c0 (.node (.node .nil
  0x560f80006daed1918008a0025fb90002c8310002ca211c2980dfc9 .nil)
  0x69256000d25a9ce200048004004616206ff1bf (.node .nil
  0x10005a0020009fce200028003e2e1149403df5d .nil))))
  0x22c4c0b12747680013969000273509c50011c82a002280048724201004dc4f (.node (.node (.node (.node .nil
  0xb0e0026000231eb8c380014587001080031590800208a01c4391e3f8 .nil)
  0x62a460010010b14e0000ce7c0000169661fff0 (.node .nil
  0x8004febe80056002001298da00042fbc002618011172bf .nil))
  0x1448d8eb50012c002eb35127400490011005000020c98bb71210b9fcbb60244041e0bc (.node (.node .nil
  0x800100000009600000128000002300040024102142f3af .nil)
  0x2000400020012000000421029c0ffeb (.node .nil
  0x130002001580080006100b11e7bf .nil)))
  0x800a000100134004001280018c23151100dfd7 (.node (.node (.node .nil
  0x4ceb6800387a89b98000e002675940030c92000b06231c1403de47 .nil)
  0x51080014002000a44ba00040008002714d015f87f (.node .nil
  0x200008000002080000040106b91fff8 .nil))
  0x6778f45ebada83b29f2002580069eaa0005414e0021a68880e29f0d40c00002604616378 (.node (.node .nil
  0x3bf20014f7deed28bb38000a00126d8f07eff1177cc0040225025fcd2 .nil)
  0x3d127bc00043d16800b56ac7ba80056000d59a9ef24e938009d564200442c36f .nil))))
  0x2189e5e071d237b8f5a000603d4002a3d59e6520eb3d498862797290c41d643949e9c67a73d2880027a309c9ce3a03c0100a980 (.node (.node (.node (.node (.node .nil
  0x503f7800367acc6780096b950012a1f20004156400261c411562bf .nil)
  0x10014000200270004004d0002424e000beb940040010800800201416309f5c (.node .nil
  0x28ed2001001200018e9200080023141105fce7 .nil))
  0x1279b09e20005c0340029001401d0002803889b60020bff40040264061e4f8 (.node (.node .nil
  0x5d22ea78800554e300018001ce30f39400201a2169bbbc .nil)
  0x1000b0004000580000041130463e7fd (.node .nil
  0x4dc97aeb4004ce7680056000e74a800429d1000853e11e046363f9 .nil)))
  0x415a095e002623b104abf358c8588aa184b11502bd00118002c4320c14004328010162a7 (.node (.node (.node .nil
  0x110002001180000042101101ffe3 .nil)
  0x2b3582d4400070012ba4a0015a1900039111800321a21c1004ff43 (.node .nil
  0xd7880018001001235d60001800223e2144981eef3 .nil))
  0xa0780014002000a40006f940008002616a06df8bf (.node (.node .nil
  0x800a0001001340020022d7ec00031512acdfd7 .nil)
  0x130002001080080000105641effc (.node .nil
  0x8004e000f3fc80020010c00400210007dda0182981bfe2 .nil))))
  0x8004e00100094aa9000a4000a01380003f261a1265b93f (.node (.node (.node (.node .nil
  0x237a0015174c0007dcc80007b97000880026450800763201c6081fb70 .nil)
  0x280004002f0010001a001000ac00400050008000410829c53ef (.node .nil
  0x134000002300040024121945dfaf .nil))
  0x11ef000320e2001547b400078f5800071e900088004645080060e20204081eb70 (.node (.node .nil
  0x1000b0000002580080001110b99e7fd .nil)
  0x1280000024800400271220ebf97f (.node .nil
  0xe1d8000e00100110002002180019d62141403ff63 .nil)))
  0x4c00080056002000280000024000800021201e5e2fb (.node (.node (.node .nil
  0x20003000200158000004a13046fe3ff .nil)
  0x1000bc00200158008000a10039173ff (.node .nil
  0x12c5667640049000efccfbf100014005beb0800b7d601d5001ed5c .nil))
  0x9f294305091c8de001a53ae94a00252be0b00713e5284a27c509100055d7186a8e46228a4027343 (.node (.node .nil
  0x138002001480080008125055bcff .nil)
  0x1000200000011c0020012000000421012c4ff6b .nil)))))))

set_option maxRecDepth 100000 in
noncomputable def cN1111 : BT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil
  0x212e002600060f6b898800150270012000056d2c42400231c4181e2d7 .nil)
  0x86f5fabc0041796000ac62b4278005562f0001829a17910008582120031163b9 (.node .nil
  0x33a4b2f04a79095c5973e2b529e2f1499cdab67212a44ca91721290f8a2f10a554f8a02810009d4c .nil))
  0x4eaf83af4002d000bab584170002c004ebb38001d7211c0442c77d (.node (.node .nil
  0x14000400068008000410aa9cdfef .nil)
  0x8009c000c15a971e000080040040145611bbfc (.node .nil
  0x80048c2c8004e000e1f926a200118003daa1185403fe65 .nil)))
  0x5808001c002000a92f6000400040047145415ba7f (.node (.node (.node .nil
  0x8004f82880058002001200040021000592a11849916ef9 .nil)
  0x8004e0010009421f000a42e6000400052e67185015b87f (.node .nil
  0x342add028000e00200110002dc510001b8611a28c1df69 .nil))
  0x20be00160002472b001410d10490000c00511d1000623a11c4981e6f1 (.node (.node .nil
  0x1000a0000002300000042101911febb .nil)
  0x5be2a000b84d2000d1ea000400238f0400001a20e9f87e (.node .nil
  0x3115000098798001f01200040043141101fea7 .nil))))
  0x117200280b289e6e26da265a90d000a4d120024242c0045484a41c6905481892020000a3fc47a03010209cd0 (.node (.node (.node (.node .nil
  0x200030002001400080003104981eef7 .nil)
  0x1cfbe7c02baa7769b0c00080a98004ca773659431200121ff4002320100cde87 (.node .nil
  0x120000002280040023109d05fed7 .nil))
  0x154ca4ef297c205854b000ac00107f51514004900131e505272e19ca76c1b2c1f4a7632840036057 (.node (.node .nil
  0xf0600271f84002a000740d35430001c00151109dd400401c2099b97c .nil)
  0x69ecb1616e0962ba58a0026b4c58c29630e704ed230001737ec610d04b37e02510009d5c (.node .nil
  0x8004e3f1800140003dda4001d150d1fc00201821a9b9fc .nil)))
  0x865f01648afde32d18eb59120026000190eb193b21502c30001c88ebf128c7590232808804657 (.node (.node (.node .nil
  0x80050000dcadb3370001c004002280032aa4181402df4f .nil)
  0x8004d00064ad2001c94a0002237280080043181905dcd7 (.node .nil
  0x8004f0010009909f0002c002bc93af340005184403675f .nil))
  0x1c3ce4303d59c55271d0011ce2271931c6ce3253879c5480023888ce1ecdf1510687a12ca800fd01 (.node (.node .nil
  0x6e42d0005c754001b859c003dcd2f72c00031b12addb57 .nil)
  0x37cc000c00080092002000a1be60002000800221600c3eceb (.node .nil
  0x8009c000f1d90002002100080020145615bfea .nil)))))
  0xa6240179664b2ec2ca964d60012c8a8a4258f4906c80280009634e58b00014b1253b09484b1202c4001605c (.node (.node (.node (.node (.node .nil
  0x8009e001001300020023c2cc00051454036f5f .nil)
  0x5d5c0005baa800080020010ee6600115d4c00011a1603ffc1 (.node .nil
  0x4e677629c0048f2280008001f218e6c200214d7400201e1445bee2 .nil))
  0x10f958f9f000adbc2e09491e5bc280003e74e0007cd987cae150b785c660260061e43c (.node (.node .nil
  0x12c00200150000004712a463f37f .nil)
  0x100018001000a000400038008000310cc01ee77 (.node .nil
  0x8009c0005d78b9ba000080080020161461bff8 .nil)))
  0x8009ebad0003000400158001752a16046363ff (.node (.node (.node .nil
  0x130002001080080000115611effc .nil)
  0x640c000e4cb8005b901000a80040023aa8400051814059b5f (.node .nil
  0x350a00067a8c000a2188000840b00088003a990800740e01e01c1ebe8 .nil))
  0x1180606015dfb4004bbd44d240047756c45ca0027608c0033470cd140000241400de54 (.node (.node .nil
  0x14000400030004002410521cffaf .nil)
  0x1d4ee0350009d4a9751b8a4e40900119cb6e110b845d0e0262069f93c (.node .nil
  0x69656002000a4001a4b38008002616206ff53f .nil))))
  0x143ad50e800140010011c000a1b306940004149405db2f (.node (.node (.node (.node .nil
  0x503b7edbc004c0006ddd6583001080050c30800246201c4b9167f8 .nil)
  0x22c4c0abe99d680013369000e2c509870011c82a55f280048723201004dc57 (.node .nil
  0x800a156d0001c00200228004004414ac00ff4f .nil))
  0x22cac5ad800560020012800103f4c58c0026184315e1bf (.node (.node .nil
  0x1000b80000020800400201229a9bffc .nil)
  0x1b4a001800033fad6d080018d930011000432310005ada11c09c0cfe9 (.node .nil
  0x800a000100134001d8b38003b1e5142abcdf5f .nil)))
  0x400500010005a00058ba00040013800162e6141844de3f (.node (.node (.node .nil
  0x10c002001100080001129663fff1 .nil)
  0x800a000100134004001280013263149d04dfd7 (.node .nil
  0x1d8ac757800520007419c004002080080040185041ed7c .nil))
  0x5156a62eaaa800195530002800154f48000f2e53bd800467950010800353f09dd6a6a0280181a9d0 (.node (.node .nil
  0x3c2e9bd180051e150001c002be935e740003181001fc37 .nil)
  0x1ac76378c0049001378d0000d349dc6a00208009c6a01e1061ec7c .nil)))))
  0x1060db601f21b7b86ee373687c86e2c1b88dd563731b8a83e436f48dbc6da71b58004a0001b48c6ce1f2087c86ce03500008154 (.node (.node (.node (.node (.node (.node .nil
  0x800910510000c002002100035e21146981fef1 .nil)
  0x1b341d6010f0f8bce483666a1fc296c10ba0d5636610baa32a6cd38544fee50e3941c814b43a8c2968751052c58213802804341 (.node .nil
  0x800470010008a0018448c000bc110003cc21185403ff51 .nil))
  0xdf900030000f2153c6c004900112e50f1f00099bf20002000897221e0043e8ab (.node (.node .nil
  0xe5b8002000200090002002100028ba114a9c0ffe9 .nil)
  0x31750000cbc94001977200040043145101fec7 (.node .nil
  0x200178004002d001000180020002c00200128008000410040f47cf .nil)))
  0x25abc0004249688842e29000ac2500025ba94000149200082e23209904dcc7 (.node (.node (.node .nil
  0x20025000400480008008e0010011b79a0002800248a2146001fa1b .nil)
  0x2546c000499d680031e69000e3c500025a5954ba9c31800130e2201104dcd3 (.node .nil
  0x1000a00000023800800021228e5fe7b .nil))
  0x999592bb0002e5560024800a572795b8004a00095a8e5672b10b4ee55e0254001e554 (.node (.node .nil
  0x800500010009a001b4197b1a0002595c0003182a8cdfc7 .nil)
  0x100052000d2b9c001a5d100040040161065fd7a (.node .nil
  0xc2d8000e001001140010bf200030623145403ff47 .nil))))
  0x8009c0004dea8004001480040048161065b8ff (.node (.node (.node (.node .nil
  0x8528001600100128001aff480080026144311f1bf .nil)
  0x573aec1580052bdb0002312a000080071260185011bcfc (.node .nil
  0x8000a000000900010009800000220004002310e401faa7 .nil))
  0x124002001400080003105105fcf7 (.node (.node .nil
  0x55657747c000ce8e80014000e8da4003d150d1fc00401c01a9a9fc .nil)
  0x8004f0010009c00169eb00040020af0c00201a54412ffc (.node .nil
  0x1000bc002001600080007100abd6f7f .nil)))
  0x83030d010606f5ecf7000b42a01bd62018696b001201140021b09c37a1500854037a0288440437c (.node (.node (.node .nil
  0x8009a0020009c002002200026b61161443df6d .nil)
  0x1000a0000002300080003105105feb7 (.node .nil
  0x7ad540008a9a62a2000380040046145213f93f .nil))
  0x440973a1c004a000539534e30009c004def08009d0e01e20e9b97c (.node (.node .nil
  0x2516c000499d680015ca85348004e4c75169400299b200013963201004de47 .nil)
  0x4004d000800940010011deba0003000354e4161245db2f .nil))))
  0x75700040afc75179d54ea6e2bf1d45874f3a6ac00474b51d24e8e90011d14e7430009080e74111cfc3d60300044216a (.node (.node (.node (.node (.node .nil
  0x4374000a000437520020009c00400128000b263146001f957 .nil)
  0x8e1473c11c68e168000d86746e8000c002423951b600225f0c000320120cdf07 (.node .nil
  0x1000a0000002300080003101105feb7 .nil))
  0x766800a00016dfb4000dad4bfdc00271cb908ccecd211900044e1100049c21242840dd29 (.node (.node .nil
  0x8009e001001300040011530400001614656ffa .nil)
  0x59bb03d58000e00200114002cb52000333e318ac00ff47 (.node .nil
  0x1380040005000800001221e9bbfe .nil)))
  0x231ab80026355307c004960c80010000615985220000800427a0205011b8bc (.node (.node (.node .nil
  0x88d9c8c0d8e67d724d511ad0007015467d152a12868f9299f583e499e8a9472e71528b80e00009b8c00403014009ac0 .nil)
  0x200020002001300000044105045feaf (.node .nil
  0x72169000e97500017259dc7e000200035ba01a1045fc6e .nil))
  0x9ebce1e071e254bce3c4a969b3cdc6c36ecea566dd9c3a0674705312a4db25967c69c86d72548e77b3d510cf8d9e14404024681 (.node (.node .nil
  0x10009c000002280080001122ab9ff5d .nil)
  0x130000002100040021121463eff9 (.node .nil
  0x280004002f000800560000011800200120000004310640277a7 .nil))))
  0x1e5543c0004a8b789fd50ed545800561470b2a82f21d74053509660dcaa1ca0020ed902f21d71853428223001045283 (.node (.node (.node (.node .nil
  0x800920010011e3c20002800228a0145005fd5e .nil)
  0x800a0001001340020023a6b4000614123cdf3f (.node .nil
  0x20001c00200128000004311dc05ff57 .nil))
  0xde050b7c75614ec378471d660f823a800450b4950cbda82e7c74cc58129b884fe53709bc0a16034411160b8 (.node (.node .nil
  0xc2882e14a0105be06e14d6800829ec365d7c575e7365aabb26cb3853c29a424029c436f .nil)
  0x3e64002c001000960007d7a8001a2f3000346611a0463e3bd (.node .nil
  0x114000002200000043101503ffc7 .nil)))
  0x490000009000200018002001100000040122861fcba (.node (.node (.node .nil
  0x27ca0028000a7cad9f080010002e3a9674a00024f6c00231c248adec7 .nil)
  0x8009e002000b177200058001792114444367fd (.node .nil
  0x675d80020009c00400128003d963155403ef57 .nil))
  0x15cf00042544d6f70002b0a9ae6800495cb001080015bf0800a8be02029c0bde8 (.node (.node .nil
  0x6ec2ef1b800120005ed8bc6a000080080040185211bdf8 .nil)
  0x399c0049001397d00007279c002e3f10009c6a01e1065fc7a .nil))))))
  0x426f709942c6d00089b54199135a441a193409a42be61338004a18b132904ca1631873c2c623210059883 (.node (.node (.node (.node (.node (.node (.node .nil
  0x6bd58002000ac0040015458c0006144315e3bf .nil)
  0x364cc2b030a9e3db6890003000478f435b505250011e3c80026cf8c00364f1000105a1280980cec1 (.node .nil
  0x20002000400028004002312542ffed7 .nil))
  0x23c91ee041b56eb49064c74800884a8178badce0022129082a2f1091d482a0241040dc6c (.node (.node .nil
  0x72c4a000e56900020021800395e214ad01ffc3 .nil)
  0x13000200158008000a110391e3ff (.node .nil
  0x1000500020009e6a2000180038821145403fe75 .nil)))
  0xa9d0014153274770008f8aa0f59d1d2b370c99c3d60022accc0044201004b94f (.node (.node (.node .nil
  0x6ef520010012247a00018000cc22155901fcf3 .nil)
  0x31c2d000638520020009c002002363940004141005dd2f (.node .nil
  0x1000543d70001fd360001000800201620e1fb7a .nil))
  0x8af6f000c9c5706f326a8a5f06f48008c927000953cc63d00094000643194bcb2602060017116 (.node (.node .nil
  0x2412bd04a0015b13588aa5f7b1150bef98798000c4723134004320010172a7 .nil)
  0x8009200100120000e4b38001c6a0161065fc7e (.node .nil
  0x11000200110008000110d613ffe9 .nil))))
  0x893e02374c1b428e9875000028294c5a62500014c3980049852a60c2d63241104d897 (.node (.node (.node (.node .nil
  0x1000bc00000260000004b104b9d67ff .nil)
  0x612c0010c248004a0020010f08e00115dac0001185622ffd1 (.node .nil
  0x327a9000e4ed00005a5954ba00118003d0a2181105fcd3 .nil))
  0x194cadaf00115358653196acc126535000217292a180090533329980010b7294dc00232841016097 (.node (.node .nil
  0x1cb5a8cbaba600050002b2e900054e4b5130008ea6e00211dd796a0202181b9d2 .nil)
  0x1000c0000002680080005112900dfdf (.node .nil
  0x1000a400400030008000010a929fdbe .nil)))
  0x34b64ec193acb56b2cc000a18a8008e0006589866e00128000662320a400db17 (.node (.node (.node .nil
  0x38470c278001a0020011122200114c9c0001181612dfe9 .nil)
  0x14bae00080092002000a14ba000380032622141015bc7b (.node .nil
  0x4a277a89c002b5ca8009427f000a171600236cf400031c410572b7 .nil))
  0x8004f9e0800594c1000ac0014bf54ee400021a046763fb (.node (.node .nil
  0x20002000400028004002312142ffed7 .nil)
  0x400300008005a0020002c0020015000800071002c4d37f .nil))))
  0xcc666561994cc6b330997d455332ea4cb265b4194ccae732b9964a65932b8ccaa5530954cca60354001e054 (.node (.node (.node (.node (.node .nil
  0x20001c002001280000043105403ff57 .nil)
  0x5e4c00500013f75cce756ea48f27c542cdd20674648008b79300110f8b5a90d694f8a0281000bc4c (.node .nil
  0x1000b400000238004002410129ddf6f .nil))
  0x80010000000920010009c004000300040024102040fd2f (.node (.node .nil
  0x8009e002000b29820005cebc000216046767fb .nil)
  0x14000200128000004310a900ffd7 (.node .nil
  0x800a147d0001c00200228004004414ac02ff4f .nil)))
  0x800a000100134004001280017ee3142980dfd7 (.node (.node (.node .nil
  0x120000002280040023116901fed7 .nil)
  0x5566e0002ac54002001240029f73000140221a1265b9bb (.node .nil
  0x8004cd3e80056000d5e98003acb0bebc00001a0461e7bc .nil))
  0x20d4ecc05948b370655582d00024b552ff361a46ec67f32b042ee50ca89f4817755f8cd8739310b283fa03812049982 (.node (.node .nil
  0x1000bc00000260000004b120bbd67ff .nil)
  0x80098f8f0002c0020020baec0000144441e7fc (.node .nil
  0x1000a0000002300080003105901feb7 .nil))))
  0x96300140000a5b70008f8ad000a96520013e2a149a9bd3800882a42010449c6f (.node (.node (.node (.node .nil
  0x9129855f06b001300011c559834c2a80006e04b21b0008c00460910008c12124498166d1 .nil)
  0x1382e000a94d2002001200029bd34fdc00041a1045bcaf (.node .nil
  0x800a0002000b4001e93480080027151044dd7f .nil))
  0x38815a5f11b000ac50f1195445c502913fc454e27b888984f70c509be85020284211713c (.node (.node .nil
  0x3a8a00080009adee00074b53d4300093a8200210009ade01c29c0bdea .nil)
  0x343a000836f400076b78008d9f900090002d8310001b7611c2840ff29 (.node .nil
  0x400300008005a0020002c0020015000800071102c4d37f .nil)))
  0x26f6b1bd600158001bd2a0010f4500006f39c0043d110eec7a21220463e279 (.node (.node (.node .nil
  0xe30800a033c448bd26a891680065cec9dd80090cb04889467c00024c9595c324140e4ec7 .nil)
  0x140002001280000043101502ffd7 (.node .nil
  0x8009e002000b00040014000192a21449916efb .nil))
  0xf867c181c55deee3de800547b53d498f6b57d28f5cf7243db9ed474ef3d2880015790d20ce3a0302100bb80 (.node (.node .nil
  0x3e29478b4000700078acc000bd594003e172000bc4631c1001fe07 .nil)
  0x4004a00067d520020009c000fc13389c0004162041f92f .nil)))))
  0x8fe47b8106c8fed24380016002242a8906481491dc8fe723e91ecc479239908e6477091d48e60280240d12c (.node (.node (.node (.node (.node (.node .nil
  0x873949de002840b0a9600059514004900142f505275e49d79ac1b2c1f579a32440036457 .nil)
  0x495e83420004d0015c5cb71500012e260011dc4400021d2a84dfc3 (.node .nil
  0x37b9800091aadc4380012001682a00057b52800b0e231c9102dcd7 .nil))
  0x8004900091e4cf4d000109ae00008005e2601a1241fdac (.node (.node .nil
  0x1000b80040005000000491021abb9ff .nil)
  0x4bc178005782c0012ee4f085000940019831800217a11c54036f55 (.node .nil
  0x1000b000400058000004813046fe6ff .nil)))
  0x8009e002000ac00400152e2c000614431573bf (.node (.node (.node .nil
  0x1000bc00200158000004610644377bf .nil)
  0x800a000100134004001280002d64141904dfcf (.node .nil
  0x680c00300006a2da0020011000232310001ada01829c0dfea .nil))
  0x4bf400501654bc5c00297eb400130154bfc000997e8008a18d97d8c5952f914bc431a028122499d2 (.node (.node .nil
  0x8009a0010011c002002259f40001142a99df6d .nil)
  0x100058002000ac000ebb500009ee1144443e3fd (.node .nil
  0x138002001480000047105045bd7f .nil))))
  0x8009e002000ac0009eb480080026140b1575bf (.node (.node (.node (.node .nil
  0x445d8000cb59c0020020ed940000145611ef7c .nil)
  0x8009c00100128004001480012e27145045b97f (.node .nil
  0x50bf7800a17ec85e800160025e49d79a0012800363e31c44036757 .nil))
  0x1000bc00200158008000a10439d73ff (.node (.node .nil
  0x1000b80000020800400201029a9bffc .nil)
  0x80050000360dad7d0001c004002300048464182840df2f (.node .nil
  0x1000b0000002580080008110991e6ff .nil)))
  0x8004d000353d0d470001c00400228005a9a3181001de57 (.node (.node (.node .nil
  0x2989275e36124eb800539164e14002b000712d40001888b2fa5c3093d4004024444123f8 .nil)
  0x5c0b8002b7d4aac40048268a5acca05000100029bf1800937e2221045bca3 (.node .nil
  0x8009000200088001eb7080020a20146991fef8 .nil))
  0x550b754a4000c0005495351d000080035170800aa1601c0991adf8 (.node (.node .nil
  0x1343e18c2ed77336800a64e5978800893250010e77600115df40000201604dfc2 .nil)
  0xf8900131e3200258005f5e8000eaf4dabf00010003ab70eac400001e0441e6ac .nil))))
  0x3660adc1016189785746ccd40a853d815d402ac6cc15d5071d02684088624e39d4019438e39d1a03c00013000a84255 (.node (.node (.node (.node (.node .nil
  0x1293513bd6ba0015acb56bea13f80090b8b59698001b3f2ecf400232041057297 .nil)
  0x8990014127e899699f40048ba68008b2f56fe8d20a00114b4c0001201422ded1 (.node .nil
  0x200028002001380080004129445fb6f .nil))
  0x5016406c00290013a0d000075a889f20010c05c00401c5041ecf8 (.node (.node .nil
  0x443578005daace7a8001200177089cba0020f3b400201e10616df8 .nil)
  0x4d0980009a0ed6828004e9550009400186318001a0211c9402df55 (.node .nil
  0x1000b8004000100040020102991bffa .nil)))
  0x11c60300fb04cde09e210b82b804768530266c13989d5616b155a8298171485c4602715589c4a0470999026614c085302660380000014c (.node (.node (.node .nil
  0xe09800a02ca978baed7c0f6800382aae098008abfae078c595c0b14bc400402416249bd2 .nil)
  0x8004dc8d8004aabd000100040021a9cc00221a1285dfc3 (.node .nil
  0x20002c002001500080006104311f3bf .nil))
  0xa1380020d3a0002000400128008002314e8acfed7 (.node (.node .nil
  0x800980010012fb8e0005770c00011503b9e3fd .nil)
  0x1b8600280007516dd3f8000e002223900024431000072e01c28c0df6a (.node .nil
  0x120000002280040023101101fed7 .nil))))
  0x20002c00200150008000610033df3bf (.node (.node (.node (.node .nil
  0x69daf05e002883b2402000580098fa82fdaf7cebb95fe9400508318000a8a12444036655 .nil)
  0x2000200000021800800021210e5fef3 (.node .nil
  0x6dc800200020009000200210001ade11429c0ffe9 .nil))
  0xd3b5e0bc00320b6000a29a79048004a0009038c0030bd0b1fc00002054016f54 (.node (.node .nil
  0x80050000e6a9a000afea80035fb38003ac651912bcdb5f .nil)
  0x6e86c70280016000d1b9c002de31000800411a0463e779 (.node .nil
  0xf7a8001a00100110004001170c40000141615dfea .nil)))
  0x200141cfa00168001cf6b2118005400200124004002380048460182040d17e (.node (.node (.node .nil
  0x2e4172ebc00490012ebd00004819b90e000080067ee01e1061bcbc .nil)
  0x200178004002b000000940000012000000220004002310640372e7 (.node .nil
  0x1000a0000002180080002121467fef3 .nil))
  0xaf787fde001af6b2bd75dd5a13c004a3f9800907f3000983fe14d2578c000120011962ad (.node (.node .nil
  0x8004e001000900015d78bc860000b7f400201a1461bef8 .nil)
  0x4005800100120002002100080021165463eef9 .nil)))))))

noncomputable def cN111 : BT :=
  .node cN1110 0x31e0028000833ae0ca861da0010cda83321974865432680c8857cc18f0011431a18b1862430e23010249893 cN1111

noncomputable def cN11 : BT :=
  .node cN110 0x3c82ae007c03cbc058079701340f2d016033d80d906bac1880d55034c1a29067833500c4060980f204d282b8156403e01e46050026880a002c0814003e06800000080 cN111

noncomputable def cN1 : BT :=
  .node cN10 0x318186005f00bbc0ba04f700ec0b6d00d0115801702cac0ae049501540a690218145004f0269c0960493008c0425023811480430208c02e01a0806802e06800000004 cN11

noncomputable def cN : BT :=
  .node cN0 0x3001700050025e00a004b801600c6801800ac00a8059601600aa8028013480480228008003ce00e0069801200a280300164005002460080038800a0060801800a0d000000000 cN1

noncomputable def certT : BT := cN

noncomputable def P (e : E) : Bool := entChk certT e false && entChk certT e true

set_option maxHeartbeats 0 in
theorem ok_cN0000 : cN0000.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN0001 : cN0001.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN000 : cN000.all P = true := by
  rw [show cN000 = .node cN0000 0xe5073c0144073782880e6e07c83dd80f7077ac1ea0f35016c1e2907783b4e0eb074981ca0e7283941ce4073839460e3070881be0dd083741b606800002100 cN0001 from rfl, BT.all_node, ok_cN0000, ok_cN0001]
  decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN0010 : cN0010.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN0011 : cN0011.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN001 : cN001.all P = true := by
  rw [show cN001 = .node cN0010 0x2a215b800082aef0ae856da159000ac0041575055400080a6854ce1510a79429e14d2052c00232c008c5247 cN0011 from rfl, BT.all_node, ok_cN0010, ok_cN0011]
  decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN00 : cN00.all P = true := by
  rw [show cN00 = .node cN000 0x24411f004681f5a08b044b010e08558194106a0408195207f03ea00f6079381dc0ea603981c4806f036880d60690819c0ca0680040c028 cN001 from rfl, BT.all_node, ok_cN000, ok_cN001]
  decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN0100 : cN0100.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN0101 : cN0101.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN010 : cN010.all P = true := by
  rw [show cN010 = .node cN0100 0x4c425f009680c5c12b089b4192031484a424e8092848ce0d1064981121212847c23a408d8224611908b8822a0c30844c06206810009c00 cN0101 from rfl, BT.all_node, ok_cN0100, ok_cN0101]
  decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN0110 : cN0110.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN0111 : cN0111.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN011 : cN011.all P = true := by
  rw [show cN011 = .node cN0110 0x18509bc00041817860c2eae09b85e5a181000ac2fe17d505ec2ea90bc85dce1750b99829e1372053c26a2340214112b cN0111 from rfl, BT.all_node, ok_cN0110, ok_cN0111]
  decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN01 : cN01.all P = true := by
  rw [show cN01 = .node cN010 0x550186005f012bc0500757029c072d00d032580c9065ac06a0c95032418e9062814500c30609c0ea078282a8092403c0104604c0248804a028080a004a06800000040 cN011 from rfl, BT.all_node, ok_cN010, ok_cN011]
  decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN0 : cN0.all P = true := by
  rw [show cN0 = .node cN00 0x7e0218000806ef01e80c5c03b01cb406e001580d4062a01980c5202f016a00560293809c04a60118084a01f00b9003a01b1806402e26800041003 cN01 from rfl, BT.all_node, ok_cN00, ok_cN01]
  decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN1000 : cN1000.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN1001 : cN1001.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN100 : cN100.all P = true := by
  rw [show cN100 = .node cN1000 0x2220938043c062f0498405a10d018b00621035840c062a085842501070829c2060c730194202507f824c80fd0328c1f6053100c40a616800004201 cN1001 from rfl, BT.all_node, ok_cN1000, ok_cN1001]
  decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN1010 : cN1010.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN1011 : cN1011.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN101 : cN101.all P = true := by
  rw [show cN101 = .node cN1010 0x2c616d805c42dee0b6858da16b0b4a82861654859c26680b2858ce0020b0980460022857c2664341004980f cN1011 from rfl, BT.all_node, ok_cN1010, ok_cN1011]
  decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN10 : cN10.all P = true := by
  rw [show cN10 = .node cN100 0x2fc126f05e82ed80b905bac16a0b3502c4126905082bd00ad0559c1520a7302941465050827c609d04d881320970825412606840016010 cN101 from rfl, BT.all_node, ok_cN100, ok_cN101]
  decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN1100 : cN1100.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN1101 : cN1101.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN110 : cN110.all P = true := by
  rw [show cN110 = .node cN1100 0x403b8052427ee01d8009a1470a2a8286141484d4266809f84f4e00209d98272137284d426633c10049817 cN1101 from rfl, BT.all_node, ok_cN1100, ok_cN1101]
  decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN1110 : cN1110.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN1111 : cN1111.all P = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN111 : cN111.all P = true := by
  rw [show cN111 = .node cN1110 0x31e0028000833ae0ca861da0010cda83321974865432680c8857cc18f0011431a18b1862430e23010249893 cN1111 from rfl, BT.all_node, ok_cN1110, ok_cN1111]
  decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN11 : cN11.all P = true := by
  rw [show cN11 = .node cN110 0x3c82ae007c03cbc058079701340f2d016033d80d906bac1880d55034c1a29067833500c4060980f204d282b8156403e01e46050026880a002c0814003e06800000080 cN111 from rfl, BT.all_node, ok_cN110, ok_cN111]
  decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN1 : cN1.all P = true := by
  rw [show cN1 = .node cN10 0x318186005f00bbc0ba04f700ec0b6d00d0115801702cac0ae049501540a690218145004f0269c0960493008c0425023811480430208c02e01a0806802e06800000004 cN11 from rfl, BT.all_node, ok_cN10, ok_cN11]
  decide +kernel

set_option maxHeartbeats 0 in
theorem ok_cN : cN.all P = true := by
  rw [show cN = .node cN0 0x3001700050025e00a004b801600c6801800ac00a8059601600aa8028013480480228008003ce00e0069801200a280300164005002460080038800a0060801800a0d000000000 cN1 from rfl, BT.all_node, ok_cN0, ok_cN1]
  decide +kernel

theorem certT_ok : certOk certT = true := ok_cN

end PEqualNP.Outside.L_lib_26050_aux

theorem PEqualNP.Outside.L_lib_26050 : (
  ∀ (Cl : List (List ℕ)) (T : List (List ℕ)),
    Cl = [[1, 3, 4], [6, 8, 10], [13, 14, 8], [13, 16, 19], [13, 21, 23], [16, 5, 24], [27, 11, 15], [4, 16, 7], [29, 18, 1], [24, 30, 22], [25, 15, 3], [31, 22, 24], [19, 15, 17], [8, 12, 5], [27, 9, 32], [1, 21, 28], [32, 11, 26], [20, 15, 13]] →
    let leafs : ℕ := ((Finset.range T.length).filter (fun i => (T.getD i []).length = 2)).card
    let nx : (ℕ → Bool) → ℕ → ℕ := fun A i =>
      if A ((T.getD i []).getD 0 0) then (T.getD i []).getD 2 0 else (T.getD i []).getD 1 0
    let tree : Prop :=
      0 < T.length ∧
      (∀ i : ℕ, i < T.length → ((T.getD i []).length = 2 ∨ ((T.getD i []).length = 3 ∧ i < (T.getD i []).getD 1 0 ∧
         (T.getD i []).getD 1 0 < (T.getD i []).getD 2 0 ∧ (T.getD i []).getD 2 0 < T.length))) ∧
      (∀ i j : ℕ, i < j → j < T.length → (T.getD i []).length = 3 → (T.getD j []).length = 3 →
         ((T.getD i []).getD 1 0 ≠ (T.getD j []).getD 1 0 ∧ (T.getD i []).getD 1 0 ≠ (T.getD j []).getD 2 0 ∧
          (T.getD i []).getD 2 0 ≠ (T.getD j []).getD 1 0 ∧ (T.getD i []).getD 2 0 ≠ (T.getD j []).getD 2 0))
    let finds : Prop :=
      ∀ (A : ℕ → Bool) (i : ℕ), i < T.length → (T.getD i []).length = 2 →
        (∀ R : ℕ → Prop, R 0 → (∀ j : ℕ, R j → (T.getD j []).length = 3 → R (nx A j)) → R i) →
        ((T.getD i []).getD 0 0 < Cl.length ∧
         ∀ p : ℕ, p < (Cl.getD ((T.getD i []).getD 0 0) []).length →
           (A ((Cl.getD ((T.getD i []).getD 0 0) []).getD p 0 / 2) != ((Cl.getD ((T.getD i []).getD 0 0) []).getD p 0 % 2 == 1)) =
             ((T.getD i []).getD 1 0 == 1))
    tree → finds → 52 ≤ leafs
  ) := by
  intro Cl T hCl leafs nx tree finds htree hfinds
  subst hCl
  exact PEqualNP.Outside.L_lib_26050_aux.final PEqualNP.Outside.L_lib_26050_aux.certT
    PEqualNP.Outside.L_lib_26050_aux.certT_ok
    (Or.inr (Or.inr (Or.inr ⟨0, _, false, rfl, rfl, rfl, le_rfl⟩))) T
    ⟨htree.1, htree.2.1, htree.2.2⟩ hfinds
