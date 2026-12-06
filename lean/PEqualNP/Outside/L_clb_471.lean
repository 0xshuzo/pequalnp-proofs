import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_clb_471_aux

open PEqualNP.CircuitLowerBounds

/-- One wire step, as in `Circuit.wires`. -/
def wstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def isNot : GateOp → Bool
  | .not => true
  | _ => false

/-- The value read by a NOT gate with inputs `ins` on wires `w`. -/
def nb (w : List Bool) (ins : List ℕ) : Bool := (ins.map fun i => w.getD i false).headD false

/-- Trace of `C`: wires, the number formed by the NOT inputs, the count of NOT gates. -/
def ctr : List Gate → List Bool → ℕ → ℕ → List Bool × ℕ × ℕ
  | [], w, B, k => (w, B, k)
  | g :: gs, w, B, k =>
    ctr gs (wstep w g)
      (if isNot g.op then 2 * B + (if nb w g.inputs then 1 else 0) else B)
      (if isNot g.op then k + 1 else k)

structure CS where
  idx : List ℕ
  lm : ℕ
  ge : ℕ
  gt : ℕ
  k : ℕ

def jbit (T j k : ℕ) : ℕ := (j / 2 ^ (T - (k + 1))) % 2

def J (T j k : ℕ) : ℕ := j / 2 ^ (T - k)

def copyG (op : GateOp) (ins : List ℕ) (s : CS) : List Gate × CS :=
  ([⟨op, ins.map fun i => s.idx.getD i s.lm⟩], ⟨s.idx ++ [s.lm], s.lm + 1, s.ge, s.gt, s.k⟩)

def notG (T j : ℕ) (ins : List ℕ) (s : CS) : List Gate × CS :=
  if jbit T j s.k = 0 then
    ([⟨.and, [s.ge, (ins.map fun i => s.idx.getD i s.lm).headD s.lm]⟩, ⟨.or, [s.gt, s.lm]⟩],
      ⟨s.idx ++ [s.ge], s.lm + 2, s.ge, s.lm + 1, s.k + 1⟩)
  else
    ([⟨.and, [s.ge, (ins.map fun i => s.idx.getD i s.lm).headD s.lm]⟩, ⟨.or, [s.gt, s.lm]⟩],
      ⟨s.idx ++ [s.gt], s.lm + 2, s.lm + 1, s.gt, s.k + 1⟩)

def cg (T j : ℕ) : GateOp → List ℕ → CS → List Gate × CS
  | .not, ins, s => notG T j ins s
  | .and, ins, s => copyG .and ins s
  | .or, ins, s => copyG .or ins s
  | .mod m, ins, s => copyG (.mod m) ins s
  | .maj, ins, s => copyG .maj ins s

def comp (T j : ℕ) : List Gate → CS → List Gate × CS
  | [], s => ([], s)
  | g :: gs, s =>
    ((cg T j g.op g.inputs s).1 ++ (comp T j gs (cg T j g.op g.inputs s).2).1,
     (comp T j gs (cg T j g.op g.inputs s).2).2)

def R : Bool → Bool → Bool → Prop
  | true, a, b => a ≤ b
  | false, a, b => b ≤ a

def Cnd : Bool → ℕ → ℕ → Prop
  | true, Jv, B => Jv ≤ B
  | false, Jv, B => B ≤ Jv

structure Inv (up : Bool) (T j : ℕ) (w : List Bool) (B k : ℕ) (s : CS) (v : List Bool) :
    Prop where
  len : s.idx.length = w.length
  lm : v.length = s.lm
  idxlt : ∀ m ∈ s.idx, m < s.lm
  gelt : s.ge < s.lm
  gtlt : s.gt < s.lm
  kk : s.k = k
  rel : Cnd up (J T j k) B →
    (∀ i < w.length, R up (w.getD i false) (v.getD (s.idx.getD i 0) false)) ∧
    R up (decide (J T j k ≤ B)) (v.getD s.ge false) ∧
    R up (decide (J T j k < B)) (v.getD s.gt false)

theorem getD_snoc {α : Type} (l : List α) (a d : α) (i : ℕ) :
    (l ++ [a]).getD i d = if i < l.length then l.getD i d else if i = l.length then a else d := by
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · subst h2; rw [List.getD_append_right _ _ _ _ le_rfl]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem getD_irr {α : Type} {l : List α} {i : ℕ} (d d' : α) (h : i < l.length) :
    l.getD i d = l.getD i d' := by
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]

theorem getD_mem {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem R_refl (up a : Bool) : R up a a := by cases up <;> exact le_refl a

theorem R_and {up a b a' b' : Bool} (h1 : R up a a') (h2 : R up b b') :
    R up (a && b) (a' && b') := by
  cases up <;> cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all [R]

theorem R_or {up a b a' b' : Bool} (h1 : R up a a') (h2 : R up b b') :
    R up (a || b) (a' || b') := by
  cases up <;> cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all [R]

theorem eval_R (op : GateOp) (hop : op = .and ∨ op = .or) (up : Bool) :
    ∀ (ins : List ℕ) (p q : ℕ → Bool), (∀ i ∈ ins, R up (p i) (q i)) →
      R up (op.eval (ins.map p)) (op.eval (ins.map q))
  | [], p, q, _ => by rcases hop with rfl | rfl <;> exact R_refl _ _
  | i :: ins, p, q, h => by
    have h1 := h i (by simp)
    have h2 := eval_R op hop up ins p q (fun i hi => h i (by simp [hi]))
    rcases hop with rfl | rfl
    · simp only [GateOp.eval, List.map_cons, List.all_cons, id_eq] at h2 ⊢
      exact R_and h1 h2
    · simp only [GateOp.eval, List.map_cons, List.any_cons, id_eq] at h2 ⊢
      exact R_or h1 h2

theorem rel_all {up : Bool} {T j : ℕ} {w : List Bool} {B k : ℕ} {s : CS} {v : List Bool}
    (I : Inv up T j w B k s v) (hc : Cnd up (J T j k) B) (i : ℕ) :
    R up (w.getD i false) (v.getD (s.idx.getD i s.lm) false) := by
  by_cases hi : i < w.length
  · have := (I.rel hc).1 i hi
    rwa [getD_irr s.lm 0 (by rw [I.len]; exact hi)]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default s.idx _ (by rw [I.len]; omega),
      List.getD_eq_default v _ (by rw [I.lm])]
    exact R_refl _ _

/-! ### The trace -/

theorem ctr_fst : ∀ (gs : List Gate) (w : List Bool) (B k : ℕ),
    (ctr gs w B k).1 = gs.foldl wstep w
  | [], w, B, k => rfl
  | g :: gs, w, B, k => by simp only [ctr, List.foldl_cons]; exact ctr_fst gs _ _ _

theorem ctr_k : ∀ (gs : List Gate) (w : List Bool) (B k : ℕ),
    (ctr gs w B k).2.2 = k + gs.countP (fun g => isNot g.op)
  | [], w, B, k => by simp [ctr]
  | g :: gs, w, B, k => by
    simp only [ctr, List.countP_cons]
    rw [ctr_k]
    cases isNot g.op <;> simp <;> omega

theorem ctr_bound : ∀ (gs : List Gate) (w : List Bool) (B k : ℕ), B < 2 ^ k →
    (ctr gs w B k).2.1 < 2 ^ (ctr gs w B k).2.2
  | [], w, B, k, h => h
  | g :: gs, w, B, k, h => by
    simp only [ctr]
    apply ctr_bound
    cases isNot g.op
    · simpa using h
    · simp only [if_true, pow_succ]
      split_ifs <;> omega

theorem count_le : ∀ gs : List Gate,
    gs.countP (fun g => isNot g.op) ≤ (gs.filter (fun g => g.op.eval [true] = false)).length
  | [] => by simp
  | g :: gs => by
    have ih := count_le gs
    rw [List.countP_cons, List.filter_cons]
    by_cases h1 : isNot g.op = true
    · have h2 : g.op.eval [true] = false := by
        revert h1; rcases g with ⟨op, ins⟩; cases op <;> simp [isNot, GateOp.eval]
      rw [if_pos h1, if_pos (by simpa using h2), List.length_cons]; omega
    · rw [if_neg h1]
      split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem ctr_mono : ∀ (gs : List Gate) (w1 w2 : List Bool) (B1 B2 k : ℕ),
    (∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not) → w1.length = w2.length →
    (B1 < B2 ∨ (B1 = B2 ∧ ∀ i, w1.getD i false ≤ w2.getD i false)) →
    (ctr gs w1 B1 k).2.1 ≤ (ctr gs w2 B2 k).2.1
  | [], w1, w2, B1, B2, k, _, _, h => by
    simp only [ctr]; rcases h with h | ⟨h, _⟩ <;> omega
  | g :: gs, w1, w2, B1, B2, k, hg, hl, h => by
    simp only [ctr]
    have hop := hg g (by simp)
    apply ctr_mono gs _ _ _ _ _ (fun g' hg' => hg g' (by simp [hg'])) (by simp [wstep, hl])
    have hw : ∀ (a b : Bool), (∀ i, w1.getD i false ≤ w2.getD i false) → a ≤ b →
        ∀ i, (w1 ++ [a]).getD i false ≤ (w2 ++ [b]).getD i false := by
      intro a b hw hab i
      rw [getD_snoc, getD_snoc, hl]
      split_ifs
      · exact hw i
      · exact hab
      · exact le_refl _
    rcases hop with hop | hop | hop
    · have e1 : isNot g.op = false := by rw [hop]; rfl
      simp only [e1, Bool.false_eq_true, if_false]
      rcases h with h | ⟨rfl, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨rfl, ?_⟩
        apply hw _ _ h
        rw [hop]
        exact eval_R .and (Or.inl rfl) true g.inputs _ _ (fun i _ => h i)
    · have e1 : isNot g.op = false := by rw [hop]; rfl
      simp only [e1, Bool.false_eq_true, if_false]
      rcases h with h | ⟨rfl, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨rfl, ?_⟩
        apply hw _ _ h
        rw [hop]
        exact eval_R .or (Or.inr rfl) true g.inputs _ _ (fun i _ => h i)
    · have e1 : isNot g.op = true := by rw [hop]; rfl
      simp only [e1, if_true]
      rcases h with h | ⟨rfl, h⟩
      · left; split_ifs <;> omega
      · have hle : nb w1 g.inputs ≤ nb w2 g.inputs := by
          unfold nb
          cases g.inputs with
          | nil => exact le_refl _
          | cons i rest => exact h i
        have hv : ∀ w : List Bool, g.op.eval (g.inputs.map fun i => w.getD i false) =
            !(nb w g.inputs) := by intro w; rw [hop]; rfl
        simp only [wstep, hv]
        revert hle
        cases nb w1 g.inputs <;> cases nb w2 g.inputs <;> intro hle
        · exact Or.inr ⟨rfl, hw _ _ h (le_refl _)⟩
        · left; simp
        · exact absurd hle (by decide)
        · exact Or.inr ⟨rfl, hw _ _ h (le_refl _)⟩

/-! ### The simulation -/

theorem notG_fst (T j : ℕ) (ins : List ℕ) (s : CS) :
    (notG T j ins s).1 =
      [⟨.and, [s.ge, (ins.map fun i => s.idx.getD i s.lm).headD s.lm]⟩, ⟨.or, [s.gt, s.lm]⟩] := by
  unfold notG; split_ifs <;> rfl

theorem fold_not (v : List Bool) (ge gt u : ℕ) (hge : ge < v.length) (hgt : gt < v.length) :
    ([⟨.and, [ge, u]⟩, ⟨.or, [gt, v.length]⟩] : List Gate).foldl wstep v =
      v ++ [v.getD ge false && v.getD u false] ++
        [v.getD gt false || (v.getD ge false && v.getD u false)] := by
  simp only [List.foldl_cons, List.foldl_nil, wstep, List.map_cons, List.map_nil, GateOp.eval,
    List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq, Bool.and_true,
    Bool.or_false]
  rw [List.getD_append _ _ _ _ hgt, getD_snoc]
  simp

theorem core0 (up : Bool) (Jv B : ℕ) (b ue e t : Bool)
    (hc : Cnd up (2 * Jv) (2 * B + (if b then 1 else 0)))
    (hb : R up b ue) (he : R up (decide (Jv ≤ B)) e) (ht : R up (decide (Jv < B)) t) :
    R up (!b) e ∧ R up (decide (2 * Jv ≤ 2 * B + (if b then 1 else 0))) e ∧
      R up (decide (2 * Jv < 2 * B + (if b then 1 else 0))) (t || (e && ue)) := by
  cases up <;> cases b <;> cases ue <;> cases e <;> cases t <;>
    simp only [R, Cnd, Bool.le_iff_imp] at * <;> simp at * <;> omega

theorem core1 (up : Bool) (Jv B : ℕ) (b ue e t : Bool)
    (hc : Cnd up (2 * Jv + 1) (2 * B + (if b then 1 else 0)))
    (hb : R up b ue) (he : R up (decide (Jv ≤ B)) e) (ht : R up (decide (Jv < B)) t) :
    R up (!b) t ∧ R up (decide (2 * Jv + 1 ≤ 2 * B + (if b then 1 else 0))) (t || (e && ue)) ∧
      R up (decide (2 * Jv + 1 < 2 * B + (if b then 1 else 0))) t := by
  cases up <;> cases b <;> cases ue <;> cases e <;> cases t <;>
    simp only [R, Cnd, Bool.le_iff_imp] at * <;> simp at * <;> omega


theorem getD_app2_lt {α : Type} (l : List α) (a b d : α) (i : ℕ) (h : i < l.length) :
    (l ++ [a] ++ [b]).getD i d = l.getD i d := by
  rw [List.getD_append _ _ _ _ (by simp <;> omega), List.getD_append _ _ _ _ h]

theorem getD_app2_last {α : Type} (l : List α) (a b d : α) (m : ℕ) (hm : l.length = m) :
    (l ++ [a] ++ [b]).getD (m + 1) d = b := by
  subst hm
  rw [List.getD_append_right _ _ _ _ (by simp)]; simp

theorem getD_app2_mid {α : Type} (l : List α) (a b d : α) (m : ℕ) (hm : l.length = m) :
    (l ++ [a] ++ [b]).getD m d = a := by
  subst hm
  rw [List.getD_append _ _ _ _ (by simp), List.getD_append_right _ _ _ _ le_rfl]; simp

theorem nb_rel {up : Bool} {w v : List Bool} {idx : List ℕ} {lm : ℕ} (hv : v.length = lm)
    (h : ∀ i, R up (w.getD i false) (v.getD (idx.getD i lm) false)) (ins : List ℕ) :
    R up (nb w ins) (v.getD ((ins.map fun i => idx.getD i lm).headD lm) false) := by
  cases ins with
  | nil =>
    show R up false (v.getD lm false)
    rw [List.getD_eq_default _ _ (by omega)]; exact R_refl _ _
  | cons i rest =>
    show R up (w.getD i false) (v.getD (idx.getD i lm) false)
    exact h i

theorem step_copy {up : Bool} {T j : ℕ} {w : List Bool} {B k : ℕ} {s : CS} {v : List Bool}
    (g : Gate) (hop : g.op = .and ∨ g.op = .or) (I : Inv up T j w B k s v) :
    Inv up T j (wstep w g) B k (cg T j g.op g.inputs s).2
      ((cg T j g.op g.inputs s).1.foldl wstep v) := by
  have hcg : cg T j g.op g.inputs s = copyG g.op g.inputs s := by
    rcases hop with h | h <;> rw [h] <;> rfl
  rw [hcg]
  have hlen := I.len; have hlm := I.lm; have hidx := I.idxlt
  have hge := I.gelt; have hgt := I.gtlt
  refine ⟨?_, ?_, ?_, ?_, ?_, I.kk, ?_⟩
  · simp [copyG, wstep, hlen]
  · simp [copyG, wstep, hlm]
  · intro m hm
    simp only [copyG, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact Nat.lt_succ_of_lt (hidx m hm)
    · exact Nat.lt_succ_self _
  · simp only [copyG]; omega
  · simp only [copyG]; omega
  · intro hc
    obtain ⟨hw, hg1, ht1⟩ := I.rel hc
    simp only [copyG, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp only [wstep, List.length_append, List.length_singleton] at hi
      simp only [wstep]
      rw [getD_snoc w, getD_snoc s.idx, hlen]
      split_ifs with h1 h2
      · have hm : s.idx.getD i 0 < v.length := by
          rw [hlm]; exact hidx _ (getD_mem (by rw [hlen]; exact h1))
        rw [getD_snoc v, if_pos hm]
        exact hw i h1
      · rw [getD_snoc v, if_neg (by omega), if_pos hlm.symm]
        simp only [List.map_map]
        exact eval_R g.op hop up g.inputs _ _ (fun i _ => rel_all I hc i)
      · omega
    · simp only [wstep]; rw [getD_snoc v, if_pos (by omega)]; exact hg1
    · simp only [wstep]; rw [getD_snoc v, if_pos (by omega)]; exact ht1

theorem J_succ (T j k : ℕ) (hkT : k + 1 ≤ T) : J T j (k + 1) = 2 * J T j k + jbit T j k := by
  unfold J jbit
  have e : T - k = (T - (k + 1)) + 1 := by omega
  rw [e, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

theorem step_not {up : Bool} {T j : ℕ} {w : List Bool} {B k : ℕ} {s : CS} {v : List Bool}
    (g : Gate) (hop : g.op = .not) (hkT : k + 1 ≤ T) (I : Inv up T j w B k s v) :
    Inv up T j (wstep w g) (2 * B + (if nb w g.inputs then 1 else 0)) (k + 1)
      (cg T j g.op g.inputs s).2 ((cg T j g.op g.inputs s).1.foldl wstep v) := by
  have hcg : cg T j g.op g.inputs s = notG T j g.inputs s := by rw [hop]; rfl
  rw [hcg, notG_fst]
  have hlen := I.len; have hlm := I.lm; have hidx := I.idxlt
  have hge := I.gelt; have hgt := I.gtlt; have hk := I.kk
  subst hk
  have hfold := fold_not v s.ge s.gt ((g.inputs.map fun i => s.idx.getD i s.lm).headD s.lm)
    (by omega) (by omega)
  rw [hlm] at hfold
  rw [hfold]
  have hval : wstep w g = w ++ [!(nb w g.inputs)] := by
    simp only [wstep, hop]; rfl
  rw [hval]
  have hjb : jbit T j s.k < 2 := Nat.mod_lt _ (by norm_num)
  have hJ := J_succ T j s.k hkT
  by_cases hb0 : jbit T j s.k = 0
  · have h2 : (notG T j g.inputs s).2 =
        ⟨s.idx ++ [s.ge], s.lm + 2, s.ge, s.lm + 1, s.k + 1⟩ := by
      unfold notG; rw [if_pos hb0]
    rw [h2]
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · simp [hlen]
    · simp; omega
    · intro m hm
      simp only [List.mem_append, List.mem_singleton] at hm
      show m < s.lm + 2
      rcases hm with hm | rfl
      · have := hidx m hm; omega
      · omega
    · show s.ge < s.lm + 2; omega
    · show s.lm + 1 < s.lm + 2; omega
    · intro hc
      rw [hJ, hb0, Nat.add_zero] at hc
      have hc0 : Cnd up (J T j s.k) B := by
        cases up <;> simp only [Cnd] at hc ⊢ <;> split_ifs at hc <;> omega
      obtain ⟨hw, he, ht⟩ := I.rel hc0
      have hbu := nb_rel hlm (rel_all I hc0) g.inputs
      obtain ⟨c1, c2, c3⟩ := core0 up (J T j s.k) B _ _ _ _ hc hbu he ht
      rw [hJ, hb0, Nat.add_zero]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        show R up ((w ++ [!nb w g.inputs]).getD i false) _
        rw [getD_snoc w, getD_snoc s.idx, hlen]
        split_ifs with h1 h2
        · have hm : s.idx.getD i 0 < v.length := by
            rw [hlm]; exact hidx _ (getD_mem (by rw [hlen]; exact h1))
          rw [getD_app2_lt v _ _ false _ hm]
          exact hw i h1
        · rw [getD_app2_lt v _ _ false _ (by omega)]
          exact c1
        · omega
      · dsimp only
        rw [getD_app2_lt v _ _ false _ (by omega)]
        exact c2
      · rw [getD_app2_last v _ _ false s.lm hlm]
        exact c3
  · have hb1 : jbit T j s.k = 1 := by omega
    have h2 : (notG T j g.inputs s).2 =
        ⟨s.idx ++ [s.gt], s.lm + 2, s.lm + 1, s.gt, s.k + 1⟩ := by
      unfold notG; rw [if_neg hb0]
    rw [h2]
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · simp [hlen]
    · simp; omega
    · intro m hm
      simp only [List.mem_append, List.mem_singleton] at hm
      show m < s.lm + 2
      rcases hm with hm | rfl
      · have := hidx m hm; omega
      · omega
    · show s.lm + 1 < s.lm + 2; omega
    · show s.gt < s.lm + 2; omega
    · intro hc
      rw [hJ, hb1] at hc
      have hc0 : Cnd up (J T j s.k) B := by
        cases up <;> simp only [Cnd] at hc ⊢ <;> split_ifs at hc <;> omega
      obtain ⟨hw, he, ht⟩ := I.rel hc0
      have hbu := nb_rel hlm (rel_all I hc0) g.inputs
      obtain ⟨c1, c2, c3⟩ := core1 up (J T j s.k) B _ _ _ _ hc hbu he ht
      rw [hJ, hb1]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        show R up ((w ++ [!nb w g.inputs]).getD i false) _
        rw [getD_snoc w, getD_snoc s.idx, hlen]
        split_ifs with h1 h2
        · have hm : s.idx.getD i 0 < v.length := by
            rw [hlm]; exact hidx _ (getD_mem (by rw [hlen]; exact h1))
          rw [getD_app2_lt v _ _ false _ hm]
          exact hw i h1
        · rw [getD_app2_lt v _ _ false _ (by omega)]
          exact c1
        · omega
      · rw [getD_app2_last v _ _ false s.lm hlm]
        exact c2
      · dsimp only
        rw [getD_app2_lt v _ _ false _ (by omega)]
        exact c3

theorem sim (up : Bool) (T j : ℕ) : ∀ (gs : List Gate) (w : List Bool) (B k : ℕ) (s : CS)
    (v : List Bool), (∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not) →
    k + gs.countP (fun g => isNot g.op) ≤ T → Inv up T j w B k s v →
    Inv up T j (ctr gs w B k).1 (ctr gs w B k).2.1 (ctr gs w B k).2.2 (comp T j gs s).2
      ((comp T j gs s).1.foldl wstep v)
  | [], w, B, k, s, v, _, _, I => I
  | g :: gs, w, B, k, s, v, hg, hT, I => by
    simp only [ctr, comp, List.foldl_append]
    have hg' : ∀ g' ∈ gs, g'.op = .and ∨ g'.op = .or ∨ g'.op = .not :=
      fun g' h' => hg g' (by simp [h'])
    rw [List.countP_cons] at hT
    rcases hg g (by simp) with hop | hop | hop
    · have e1 : isNot g.op = false := by rw [hop]; rfl
      simp only [e1, Bool.false_eq_true, ite_false] at hT ⊢
      exact sim up T j gs _ _ _ _ _ hg' (by omega) (step_copy g (Or.inl hop) I)
    · have e1 : isNot g.op = false := by rw [hop]; rfl
      simp only [e1, Bool.false_eq_true, ite_false] at hT ⊢
      exact sim up T j gs _ _ _ _ _ hg' (by omega) (step_copy g (Or.inr hop) I)
    · have e1 : isNot g.op = true := by rw [hop]; rfl
      simp only [e1, ite_true] at hT ⊢
      exact sim up T j gs _ _ _ _ _ hg' (by omega) (step_not g hop (by omega) I)

/-! ### The circuit `M` -/

def s0 (n : ℕ) : CS := ⟨List.range n, n + 2, n, n + 1, 0⟩

def mkM (n T j : ℕ) (C : Circuit) : Circuit :=
  ⟨⟨.and, []⟩ :: ⟨.or, []⟩ :: (comp T j C.gates (s0 n)).1,
   (comp T j C.gates (s0 n)).2.idx.getD C.output (comp T j C.gates (s0 n)).2.lm⟩

theorem comp_len (T j : ℕ) : ∀ (gs : List Gate) (s : CS),
    (comp T j gs s).1.length = gs.length + gs.countP (fun g => isNot g.op)
  | [], s => by simp [comp]
  | g :: gs, s => by
    simp only [comp, List.length_append, List.countP_cons, List.length_cons]
    rw [comp_len T j gs]
    rcases g with ⟨op, ins⟩
    cases op <;> simp only [cg, copyG, notG_fst, isNot] <;> simp <;> omega

theorem comp_m2 (T j : ℕ) : ∀ (gs : List Gate) (s : CS),
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) →
    ∀ g ∈ (comp T j gs s).1, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2
  | [], s, _ => by simp [comp]
  | g :: gs, s, h => by
    intro g' hg'
    simp only [comp, List.mem_append] at hg'
    rcases hg' with hg' | hg'
    · obtain ⟨hop, hl⟩ := h g (by simp)
      rcases g with ⟨op, ins⟩
      simp only at hop hl
      rcases hop with rfl | rfl | rfl
      · simp only [cg, copyG, List.mem_singleton] at hg'; subst hg'; simp [hl]
      · simp only [cg, copyG, List.mem_singleton] at hg'; subst hg'; simp [hl]
      · simp only [cg, notG_fst, List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl <;> simp
    · exact comp_m2 T j gs _ (fun g h' => h g (by simp [h'])) g' hg'

theorem R_tt {m : Bool} (h : R true true m) : m = true := by
  cases m <;> simp_all [R, Bool.le_iff_imp]

theorem R_ff {m : Bool} (h : R false false m) : m = false := by
  cases m <;> simp_all [R, Bool.le_iff_imp]

theorem main (n T : ℕ) (C : Circuit) (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hcnt : (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T) :
    ∃ r : (Fin n → Bool) → Fin (2 ^ T),
    (∀ x y : Fin n → Bool, (∀ i : Fin n, x i ≤ y i) → r x ≤ r y) ∧
    ∀ j : Fin (2 ^ T), ∃ M : Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ C.size + 2 * T + 2 ∧
      ∀ x : Fin n → Bool,
        (C.eval (List.ofFn x) = true → j ≤ r x → M.eval (List.ofFn x) = true) ∧
        (C.eval (List.ofFn x) = false → r x ≤ j → M.eval (List.ofFn x) = false) := by
  have hops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or ∨ g.op = .not := by
    intro g hg; have := (hfan g hg).1; simpa using this
  obtain ⟨K, hK⟩ : ∃ K, K = C.gates.countP (fun g => isNot g.op) := ⟨_, rfl⟩
  have hKT : K ≤ T := hK ▸ le_trans (count_le _) hcnt
  have hkf : ∀ x : List Bool, (ctr C.gates x 0 0).2.2 = K := by
    intro x; rw [ctr_k]; omega
  have hBf : ∀ x : List Bool, (ctr C.gates x 0 0).2.1 < 2 ^ K := by
    intro x; have := ctr_bound C.gates x 0 0 (by simp); rwa [hkf] at this
  have hr : ∀ x : Fin n → Bool,
      (ctr C.gates (List.ofFn x) 0 0).2.1 * 2 ^ (T - K) < 2 ^ T := by
    intro x
    calc (ctr C.gates (List.ofFn x) 0 0).2.1 * 2 ^ (T - K) < 2 ^ K * 2 ^ (T - K) :=
          Nat.mul_lt_mul_of_pos_right (hBf _) (by positivity)
      _ = 2 ^ T := by rw [← pow_add]; congr 1; omega
  refine ⟨fun x => ⟨(ctr C.gates (List.ofFn x) 0 0).2.1 * 2 ^ (T - K), hr x⟩, ?_, ?_⟩
  · intro x y hxy
    rw [Fin.mk_le_mk]
    apply Nat.mul_le_mul_right
    apply ctr_mono C.gates _ _ 0 0 0 hops (by simp)
    refine Or.inr ⟨rfl, ?_⟩
    intro i
    by_cases hi : i < n
    · rw [List.getD_eq_getElem _ _ (by simpa using hi),
        List.getD_eq_getElem _ _ (by simpa using hi)]
      simp only [List.getElem_ofFn]
      exact hxy ⟨i, hi⟩
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      exact Bool.false_le _
  · intro j
    refine ⟨mkM n T j C, ?_, ?_, ?_⟩
    · intro g hg
      simp only [mkM, List.mem_cons] at hg
      rcases hg with rfl | rfl | hg
      · simp
      · simp
      · have := comp_m2 T j C.gates (s0 n) (fun g hg => ⟨hops g hg, (hfan g hg).2⟩) g hg
        simpa using this
    · simp only [Circuit.size, mkM, List.length_cons, comp_len]
      omega
    · intro x
      have hX : (List.ofFn x).length = n := List.length_ofFn
      have hv0 : wstep (wstep (List.ofFn x) ⟨.and, []⟩) ⟨.or, []⟩ =
          List.ofFn x ++ [true] ++ [false] := by
        simp [wstep, GateOp.eval]
      have hMw : (mkM n T j C).wires (List.ofFn x) =
          (comp T j C.gates (s0 n)).1.foldl wstep (List.ofFn x ++ [true] ++ [false]) := by
        rw [← hv0]; rfl
      have hMo : (mkM n T j C).output =
          (comp T j C.gates (s0 n)).2.idx.getD C.output (comp T j C.gates (s0 n)).2.lm := rfl
      have hJ0 : J T j 0 = 0 := by
        unfold J; rw [Nat.sub_zero]; exact Nat.div_eq_of_lt j.isLt
      have hI0 : ∀ up, Inv up T j (List.ofFn x) 0 0 (s0 n) (List.ofFn x ++ [true] ++ [false]) := by
        intro up
        refine ⟨by simp [s0], by simp [s0], ?_, by simp [s0], by simp [s0], rfl, ?_⟩
        · intro m hm; simp only [s0, List.mem_range] at hm ⊢; omega
        · intro _
          refine ⟨?_, ?_, ?_⟩
          · intro i hi
            have e1 : (s0 n).idx.getD i 0 = i := by
              simp only [s0]; rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
            rw [e1, getD_app2_lt _ _ _ _ _ hi]
            exact R_refl _ _
          · rw [hJ0]; simp only [s0]
            rw [getD_app2_mid _ _ _ _ _ hX]
            exact R_refl _ _
          · rw [hJ0]; simp only [s0]
            rw [getD_app2_last _ _ _ _ _ hX]
            exact R_refl _ _
      have hfin := fun up => sim up T j C.gates (List.ofFn x) 0 0 (s0 n) _ hops
        (by omega) (hI0 up)
      have hw : (ctr C.gates (List.ofFn x) 0 0).1 = C.wires (List.ofFn x) := by
        rw [ctr_fst]; rfl
      generalize comp T (j : ℕ) C.gates (s0 n) = cc at hMw hMo hfin
      generalize List.foldl wstep (List.ofFn x ++ [true] ++ [false]) cc.1 = vf at hMw hfin
      refine ⟨fun hC hj => ?_, fun hC hj => ?_⟩
      · change (j : ℕ) ≤ (ctr C.gates (List.ofFn x) 0 0).2.1 * 2 ^ (T - K) at hj
        have I := hfin true
        have hc : Cnd true (J T j (ctr C.gates (List.ofFn x) 0 0).2.2)
            (ctr C.gates (List.ofFn x) 0 0).2.1 := by
          show J T j _ ≤ _
          rw [hkf]; unfold J
          exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact hj)
        have hC' : (ctr C.gates (List.ofFn x) 0 0).1.getD C.output false = true := by
          rw [hw]; exact hC
        have hout : C.output < (ctr C.gates (List.ofFn x) 0 0).1.length := by
          by_contra hcon
          rw [List.getD_eq_default _ _ (by omega)] at hC'
          exact absurd hC' (by simp)
        have h3 := (I.rel hc).1 C.output hout
        rw [hC'] at h3
        unfold Circuit.eval
        rw [hMw, hMo, getD_irr (l := cc.2.idx) _ 0 (by rw [I.len]; exact hout)]
        exact R_tt h3
      · change (ctr C.gates (List.ofFn x) 0 0).2.1 * 2 ^ (T - K) ≤ (j : ℕ) at hj
        have I := hfin false
        have hc : Cnd false (J T j (ctr C.gates (List.ofFn x) 0 0).2.2)
            (ctr C.gates (List.ofFn x) 0 0).2.1 := by
          show _ ≤ J T j _
          rw [hkf]; unfold J
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr hj
        have hC' : (ctr C.gates (List.ofFn x) 0 0).1.getD C.output false = false := by
          rw [hw]; exact hC
        unfold Circuit.eval
        rw [hMw, hMo]
        by_cases hout : C.output < (ctr C.gates (List.ofFn x) 0 0).1.length
        · have h3 := (I.rel hc).1 C.output hout
          rw [hC'] at h3
          rw [getD_irr (l := cc.2.idx) _ 0 (by rw [I.len]; exact hout)]
          exact R_ff h3
        · rw [List.getD_eq_default cc.2.idx _ (by rw [I.len]; omega),
            List.getD_eq_default vf _ (by rw [I.lm])]

end PEqualNP.Outside.L_clb_471_aux

theorem PEqualNP.Outside.L_clb_471 : ∀ (n T : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C →
  (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
  ∃ r : (Fin n → Bool) → Fin (2 ^ T),
    (∀ x y : Fin n → Bool, (∀ i : Fin n, x i ≤ y i) → r x ≤ r y) ∧
    ∀ j : Fin (2 ^ T), ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ C.size + 2 * T + 2 ∧
      ∀ x : Fin n → Bool,
        (C.eval (List.ofFn x) = true → j ≤ r x → M.eval (List.ofFn x) = true) ∧
        (C.eval (List.ofFn x) = false → r x ≤ j → M.eval (List.ofFn x) = false) :=
  fun n T C hfan hcnt => PEqualNP.Outside.L_clb_471_aux.main n T C hfan hcnt
