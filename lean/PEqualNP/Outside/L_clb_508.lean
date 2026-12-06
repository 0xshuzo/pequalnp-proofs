import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_508_aux

open PEqualNP.CircuitLowerBounds

private def evalGates (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private lemma evalGates_length (gs : List Gate) (x : List Bool) :
    (evalGates gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalGates]
  | cons g gs ih =>
    simp only [evalGates, List.foldl_cons, List.length_cons]
    change (evalGates gs _).length = _
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma evalGates_append (gs1 gs2 : List Gate) (x : List Bool) :
    evalGates (gs1 ++ gs2) x = evalGates gs2 (evalGates gs1 x) := by
  simp [evalGates, List.foldl_append]

private lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private lemma getD_snoc_eq {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  simp [List.getD_eq_getElem?_getD]

private lemma evalGates_getD_of_lt (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (evalGates gs x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalGates, List.foldl_cons]
    have hlt : i < (x ++ [g.op.eval (g.inputs.map fun k => x.getD k false)]).length := by
      rw [List.length_append, List.length_singleton]; omega
    change (evalGates gs _).getD i false = _
    rw [ih _ hlt, getD_append_left _ _ _ _ hi]

private lemma evalGates_snoc_lt (gs : List Gate) (g : Gate) (x : List Bool) (i : ℕ)
    (hi : i < x.length + gs.length) :
    (evalGates (gs ++ [g]) x).getD i false = (evalGates gs x).getD i false := by
  rw [evalGates_append]
  have hlt : i < (evalGates gs x).length := by rw [evalGates_length]; exact hi
  exact evalGates_getD_of_lt [g] (evalGates gs x) i hlt

private lemma evalGates_snoc_eq (gs : List Gate) (g : Gate) (x : List Bool) :
    (evalGates (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun k => (evalGates gs x).getD k false) := by
  rw [evalGates_append]
  simp only [evalGates, List.foldl_cons, List.foldl_nil]
  have hlen : (evalGates gs x).length = x.length + gs.length := evalGates_length gs x
  rw [← hlen]
  exact getD_snoc_eq _ _ _

private structure MonoBuild (r : ℕ) where
  gates : List Gate
  hmono : ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

private def wval {r : ℕ} (b : MonoBuild r) (x : Fin r → Bool) (w : ℕ) : Bool :=
  (evalGates b.gates (List.ofFn x)).getD w false

private def bExtends {r : ℕ} (b1 b2 : MonoBuild r) : Prop :=
  ∃ suf : List Gate, b2.gates = b1.gates ++ suf

private lemma bExtends_refl {r : ℕ} (b : MonoBuild r) : bExtends b b :=
  ⟨[], (List.append_nil _).symm⟩

private lemma bExtends_trans {r : ℕ} {b1 b2 b3 : MonoBuild r}
    (h12 : bExtends b1 b2) (h23 : bExtends b2 b3) : bExtends b1 b3 := by
  rcases h12 with ⟨s1, h1⟩
  rcases h23 with ⟨s2, h2⟩
  exact ⟨s1 ++ s2, by rw [h2, h1, List.append_assoc]⟩

private lemma wval_of_extends {r : ℕ} {b1 b2 : MonoBuild r} (hext : bExtends b1 b2)
    (x : Fin r → Bool) (w : ℕ) (hw : w < r + b1.gates.length) :
    wval b2 x w = wval b1 x w := by
  rcases hext with ⟨suf, hsuf⟩
  simp only [wval, hsuf, evalGates_append]
  have hlen : (evalGates b1.gates (List.ofFn x)).length = r + b1.gates.length := by
    rw [evalGates_length, List.length_ofFn]
  exact evalGates_getD_of_lt suf _ w (by omega)

private lemma wval_input {r : ℕ} (b : MonoBuild r) (x : Fin r → Bool) (j : Fin r) :
    wval b x j.val = x j := by
  simp only [wval]
  rw [evalGates_getD_of_lt b.gates (List.ofFn x) j.val (by rw [List.length_ofFn]; exact j.isLt)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt]

private def addGate {r : ℕ} (b : MonoBuild r) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    MonoBuild r × ℕ :=
  (⟨b.gates ++ [g], by
    intro g' hg'
    rw [List.mem_append, List.mem_singleton] at hg'
    rcases hg' with h | rfl
    · exact b.hmono g' h
    · exact hg⟩, r + b.gates.length)

private lemma addGate_extends {r : ℕ} (b : MonoBuild r) (g : Gate) (hg) :
    bExtends b (addGate b g hg).1 := ⟨[g], rfl⟩

private lemma addGate_len {r : ℕ} (b : MonoBuild r) (g : Gate) (hg) :
    (addGate b g hg).1.gates.length = b.gates.length + 1 := by
  simp [addGate]

private lemma addGate_wire_lt {r : ℕ} (b : MonoBuild r) (g : Gate) (hg) :
    (addGate b g hg).2 < r + (addGate b g hg).1.gates.length := by
  simp [addGate]

private lemma addGate_wval {r : ℕ} (b : MonoBuild r) (g : Gate) (hg) (x : Fin r → Bool) :
    wval (addGate b g hg).1 x (addGate b g hg).2 =
      g.op.eval (g.inputs.map fun k => wval b x k) := by
  simp only [wval, addGate]
  have h := evalGates_snoc_eq b.gates g (List.ofFn x)
  rwa [List.length_ofFn] at h

private def addOr {r : ℕ} (b : MonoBuild r) (w1 w2 : ℕ) : MonoBuild r × ℕ :=
  addGate b ⟨GateOp.or, [w1, w2]⟩ ⟨Or.inr rfl, by simp⟩

private def addAnd {r : ℕ} (b : MonoBuild r) (w1 w2 : ℕ) : MonoBuild r × ℕ :=
  addGate b ⟨GateOp.and, [w1, w2]⟩ ⟨Or.inl rfl, by simp⟩

private def addFalse {r : ℕ} (b : MonoBuild r) : MonoBuild r × ℕ :=
  addGate b ⟨GateOp.or, []⟩ ⟨Or.inr rfl, by decide⟩

private def addTrue {r : ℕ} (b : MonoBuild r) : MonoBuild r × ℕ :=
  addGate b ⟨GateOp.and, []⟩ ⟨Or.inl rfl, by decide⟩

private lemma addOr_wval {r : ℕ} (b : MonoBuild r) (w1 w2 : ℕ) (x : Fin r → Bool) :
    wval (addOr b w1 w2).1 x (addOr b w1 w2).2 = (wval b x w1 || wval b x w2) := by
  simp [addOr, addGate_wval, GateOp.eval]

private lemma addAnd_wval {r : ℕ} (b : MonoBuild r) (w1 w2 : ℕ) (x : Fin r → Bool) :
    wval (addAnd b w1 w2).1 x (addAnd b w1 w2).2 = (wval b x w1 && wval b x w2) := by
  simp [addAnd, addGate_wval, GateOp.eval]

private lemma addFalse_wval {r : ℕ} (b : MonoBuild r) (x : Fin r → Bool) :
    wval (addFalse b).1 x (addFalse b).2 = false := by
  simp [addFalse, addGate_wval, GateOp.eval]

private lemma addTrue_wval {r : ℕ} (b : MonoBuild r) (x : Fin r → Bool) :
    wval (addTrue b).1 x (addTrue b).2 = true := by
  simp [addTrue, addGate_wval, GateOp.eval]

private def vIdx {d : ℕ} (u : Fin (d + 1)) (p : Bool) : Fin (2 * d + 2) :=
  ⟨2 * u.val + (if p then 1 else 0), by have := u.isLt; cases p <;> simp <;> omega⟩

private def vFlip {d : ℕ} (v : Fin (2 * d + 2)) : Fin (2 * d + 2) :=
  ⟨if v.val % 2 = 0 then v.val + 1 else v.val - 1, by
    have := v.isLt; split_ifs <;> omega⟩

private lemma vFlip_vIdx {d : ℕ} (u : Fin (d + 1)) (p : Bool) :
    vFlip (vIdx u p) = vIdx u (!p) := by
  apply Fin.ext
  cases p <;> simp [vFlip, vIdx] <;> omega

private lemma vFlip_invol {d : ℕ} (v : Fin (2 * d + 2)) : vFlip (vFlip v) = v := by
  apply Fin.ext
  simp only [vFlip]
  split_ifs <;> omega

private def varNode {d : ℕ} (i : Fin d) : Fin (d + 1) :=
  ⟨i.val + 1, by omega⟩

private def zeroNode (d : ℕ) : Fin (d + 1) := ⟨0, by omega⟩

private def eqSupp {d : ℕ} (row : Fin d → ZMod 2) : List (Fin d) :=
  (List.finRange d).filter (fun i => decide (row i ≠ 0))

private lemma eqSupp_nodup {d : ℕ} (row : Fin d → ZMod 2) : (eqSupp row).Nodup :=
  (List.nodup_finRange d).filter _

private lemma mem_eqSupp {d : ℕ} (row : Fin d → ZMod 2) (i : Fin d) :
    i ∈ eqSupp row ↔ row i ≠ 0 := by
  simp [eqSupp, List.mem_finRange]

private lemma eqSupp_length {d : ℕ} (row : Fin d → ZMod 2) :
    (eqSupp row).length = (Finset.univ.filter (fun i : Fin d => row i ≠ 0)).card := by
  have h1 : (eqSupp row).toFinset = Finset.univ.filter (fun i : Fin d => row i ≠ 0) := by
    ext i
    simp [mem_eqSupp]
  rw [← h1, List.toFinset_card_of_nodup (eqSupp_nodup row)]

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma list_any_congr {α : Type*} (l : List α) (f g : α → Bool)
    (h : ∀ a ∈ l, f a = g a) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a (List.mem_cons_self ..)]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private lemma sum_eq_supp {d : ℕ} (row : Fin d → ZMod 2) (y : Fin d → ZMod 2) :
    ∑ i : Fin d, row i * y i = ((eqSupp row).map (fun i => y i)).sum := by
  have h1 : ∑ i : Fin d, row i * y i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => row i ≠ 0), y i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases zmod2_eq_zero_or_one (row i) with h | h <;> simp [h]
  rw [h1]
  have h2 : (eqSupp row).toFinset = Finset.univ.filter (fun i : Fin d => row i ≠ 0) := by
    ext i; simp [mem_eqSupp]
  rw [← h2, List.sum_toFinset _ (eqSupp_nodup row)]

private def eqEdges {d : ℕ} (row : Fin d → ZMod 2) (rhs : ZMod 2) :
    List (Fin (2 * d + 2) × Fin (2 * d + 2)) :=
  let β : Bool := decide (rhs = 1)
  match eqSupp row with
  | [] =>
    if β then [(vIdx (zeroNode d) false, vIdx (zeroNode d) true),
               (vIdx (zeroNode d) true, vIdx (zeroNode d) false)]
    else []
  | [i] =>
    [(vIdx (varNode i) false, vIdx (zeroNode d) β),
     (vIdx (zeroNode d) β, vIdx (varNode i) false),
     (vIdx (varNode i) true, vIdx (zeroNode d) (!β)),
     (vIdx (zeroNode d) (!β), vIdx (varNode i) true)]
  | [i1, i2] =>
    [(vIdx (varNode i1) false, vIdx (varNode i2) β),
     (vIdx (varNode i2) β, vIdx (varNode i1) false),
     (vIdx (varNode i1) true, vIdx (varNode i2) (!β)),
     (vIdx (varNode i2) (!β), vIdx (varNode i1) true)]
  | _ => []

private lemma eqEdges_length_le {d : ℕ} (row : Fin d → ZMod 2) (rhs : ZMod 2) :
    (eqEdges row rhs).length ≤ 4 := by
  unfold eqEdges
  cases eqSupp row with
  | nil => dsimp only; split_ifs <;> simp
  | cons i1 l1 =>
    cases l1 with
    | nil => simp
    | cons i2 l2 =>
      cases l2 with
      | nil => simp
      | cons _ _ => simp

private lemma eqEdges_symm {d : ℕ} (row : Fin d → ZMod 2) (rhs : ZMod 2)
    (u v : Fin (2 * d + 2)) :
    (u, v) ∈ eqEdges row rhs ↔ (v, u) ∈ eqEdges row rhs := by
  unfold eqEdges
  cases eqSupp row with
  | nil =>
    dsimp only; split_ifs
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]; tauto
    · simp
  | cons i1 l1 =>
    cases l1 with
    | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      tauto
    | cons i2 l2 =>
      cases l2 with
      | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        tauto
      | cons _ _ => simp

private lemma eqEdges_flip {d : ℕ} (row : Fin d → ZMod 2) (rhs : ZMod 2)
    (u v : Fin (2 * d + 2)) :
    (u, v) ∈ eqEdges row rhs → (vFlip u, vFlip v) ∈ eqEdges row rhs := by
  unfold eqEdges
  cases eqSupp row with
  | nil =>
    dsimp only; split_ifs
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [vFlip_vIdx]
    · simp
  | cons i1 l1 =>
    cases l1 with
    | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [vFlip_vIdx]
    | cons i2 l2 =>
      cases l2 with
      | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [vFlip_vIdx]
      | cons _ _ => simp

private def baseAdj {r d : ℕ} (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2)
    (x : Fin r → Bool) (u v : Fin (2 * d + 2)) : Bool :=
  decide (u = v) || (List.finRange r).any (fun j => x j && decide ((u, v) ∈ eqEdges (a j) (b j)))

private lemma baseAdj_refl {r d : ℕ} (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2)
    (x : Fin r → Bool) (u : Fin (2 * d + 2)) : baseAdj a b x u u = true := by
  simp [baseAdj]

private lemma baseAdj_symm {r d : ℕ} (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2)
    (x : Fin r → Bool) (u v : Fin (2 * d + 2)) :
    baseAdj a b x u v = baseAdj a b x v u := by
  simp only [baseAdj]
  have h1 : decide (u = v) = decide (v = u) := by
    by_cases h : u = v <;> simp [h, eq_comm]
  rw [h1]
  congr 1
  apply list_any_congr
  intro j _
  simp [eqEdges_symm]

private lemma baseAdj_flip {r d : ℕ} (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2)
    (x : Fin r → Bool) (u v : Fin (2 * d + 2)) :
    baseAdj a b x u v = true → baseAdj a b x (vFlip u) (vFlip v) = true := by
  simp only [baseAdj, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
  rintro (rfl | ⟨j, hj, hxj, he⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨j, hj, hxj, eqEdges_flip (a j) (b j) u v he⟩

private def matSq {N : ℕ} (A : Fin N → Fin N → Bool) (u v : Fin N) : Bool :=
  (List.finRange N).any (fun k => A u k && A k v)

private def matPow {N : ℕ} (A : Fin N → Fin N → Bool) : ℕ → Fin N → Fin N → Bool
  | 0 => A
  | t + 1 => matSq (matPow A t)

private def ReachLen {N : ℕ} (A : Fin N → Fin N → Bool) : ℕ → Fin N → Fin N → Prop
  | 0, u, v => u = v
  | m + 1, u, v => ∃ w : Fin N, ReachLen A m u w ∧ A w v = true

private lemma reachLen_add {N : ℕ} (A : Fin N → Fin N → Bool) (m k : ℕ) (u v : Fin N) :
    ReachLen A (m + k) u v ↔ ∃ w : Fin N, ReachLen A m u w ∧ ReachLen A k w v := by
  induction k generalizing v with
  | zero =>
    simp [ReachLen]
  | succ k ih =>
    constructor
    · rintro ⟨z, hz, hzv⟩
      obtain ⟨w, huw, hwz⟩ := (ih z).mp hz
      exact ⟨w, huw, ⟨z, hwz, hzv⟩⟩
    · rintro ⟨w, huw, z, hwz, hzv⟩
      exact ⟨z, (ih z).mpr ⟨w, huw, hwz⟩, hzv⟩

private lemma matPow_iff_reachLen {N : ℕ} (A : Fin N → Fin N → Bool) (t : ℕ) (u v : Fin N) :
    matPow A t u v = true ↔ ReachLen A (2 ^ t) u v := by
  induction t generalizing u v with
  | zero =>
    simp [matPow, ReachLen]
  | succ t ih =>
    have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
    rw [hpow, reachLen_add]
    simp only [matPow, matSq, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
    constructor
    · rintro ⟨w, h1, h2⟩; exact ⟨w, (ih u w).mp h1, (ih w v).mp h2⟩
    · rintro ⟨w, h1, h2⟩; exact ⟨w, (ih u w).mpr h1, (ih w v).mpr h2⟩

private lemma reachLen_mono {N : ℕ} (A : Fin N → Fin N → Bool)
    (hrefl : ∀ w, A w w = true) {m n : ℕ} (hmn : m ≤ n) {u v : Fin N}
    (h : ReachLen A m u v) : ReachLen A n u v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simpa using h
  | succ k ih => exact ⟨v, ih (by omega), hrefl v⟩

private lemma reach_iff_reachLen_N {N : ℕ} (A : Fin N → Fin N → Bool)
    (hrefl : ∀ w, A w w = true) (u v : Fin N) :
    Relation.ReflTransGen (fun a b => A a b = true) u v ↔ ReachLen A N u v := by
  classical
  constructor
  · intro h

    have hex : ∃ m : ℕ, ReachLen A m u v := by
      induction h with
      | refl => exact ⟨0, rfl⟩
      | tail _ hstep ih =>
        rcases ih with ⟨m, hm⟩
        exact ⟨m + 1, _, hm, hstep⟩

    let m := Nat.find hex
    have hm : ReachLen A m u v := Nat.find_spec hex
    have hmin : ∀ k < m, ¬ ReachLen A k u v := fun k hk => Nat.find_min hex hk
    have hmlt : m ≤ N := by
      by_contra hgt

      have hpath : ∀ k, ∀ z, ReachLen A k u z →
          ∃ f : Fin (k + 1) → Fin N, f ⟨0, by omega⟩ = u ∧ f ⟨k, by omega⟩ = z ∧
            ∀ i : Fin k, A (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) = true := by
        intro k
        induction k with
        | zero =>
          intro z hz
          cases hz
          exact ⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩
        | succ k ihk =>
          rintro z ⟨w, hkw, hwz⟩
          obtain ⟨f, hf0, hfk, hfstep⟩ := ihk w hkw
          let f' : Fin (k + 2) → Fin N := fun i =>
            if h : i.val ≤ k then f ⟨i.val, by omega⟩ else z
          refine ⟨f', ?_, ?_, ?_⟩
          · simp only [f', Nat.zero_le, ↓reduceDIte]; exact hf0
          · simp [f']
          · intro i
            by_cases hi : i.val < k
            · have hi1 : i.val ≤ k := by omega
              have hi2 : i.val + 1 ≤ k := by omega
              simp only [f', hi1, hi2, ↓reduceDIte]
              exact hfstep ⟨i.val, hi⟩
            · have hieq : i.val = k := by omega
              have hi1 : i.val ≤ k := by omega
              have hi2 : ¬ (i.val + 1 ≤ k) := by omega
              simp only [f', hi1, hi2, ↓reduceDIte]
              have hfeq : f ⟨i.val, by omega⟩ = w := by
                have : (⟨i.val, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hieq
                rw [this, hfk]
              rw [hfeq]; exact hwz
      obtain ⟨f, hf0, hfm, hfstep⟩ := hpath m v hm

      have hnotinj : ¬ Function.Injective f := by
        intro hinj
        have hle := Fintype.card_le_of_injective f hinj
        simp only [Fintype.card_fin] at hle
        omega
      rw [Function.Injective] at hnotinj
      push_neg at hnotinj
      obtain ⟨i, j, hfij, hij⟩ := hnotinj
      have hlt_or : i.val < j.val ∨ j.val < i.val := by
        rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h <;> [left; right] <;> exact h

      have hshort : ∀ (a b : Fin (m + 1)), a.val < b.val → f a = f b → ReachLen A (m - (b.val - a.val)) u v := by
        intro a b hab hfab
        have hseg : ∀ (p q : ℕ) (hp : p ≤ q) (hq : q ≤ m), ReachLen A (q - p) (f ⟨p, by omega⟩) (f ⟨q, by omega⟩) := by
          intro p q hp hq
          induction q with
          | zero =>
            have hp0 : p = 0 := by omega
            subst hp0; simp [ReachLen]
          | succ q ihq =>
            by_cases hpq : p = q + 1
            · subst hpq; simp [ReachLen]
            · have hle : p ≤ q := by omega
              have hsub : q + 1 - p = (q - p) + 1 := by omega
              rw [hsub]
              exact ⟨f ⟨q, by omega⟩, ihq hle (by omega), hfstep ⟨q, by omega⟩⟩
        have h1 : ReachLen A a.val u (f a) := by
          have h0 := hseg 0 a.val (by omega) (by omega)
          rw [Nat.sub_zero, hf0] at h0
          exact h0
        have h2 : ReachLen A (m - b.val) (f b) v := by
          have h0 := hseg b.val m (by omega) (le_refl m)
          rw [hfm] at h0
          exact h0
        rw [← hfab] at h2
        have hsum : a.val + (m - b.val) = m - (b.val - a.val) := by omega
        rw [← hsum, reachLen_add]
        exact ⟨f a, h1, h2⟩
      rcases hlt_or with hlt | hlt
      · exact hmin _ (by omega) (hshort i j hlt hfij)
      · exact hmin _ (by omega) (hshort j i hlt hfij.symm)
    exact reachLen_mono A hrefl hmlt hm
  · intro h
    have hgen : ∀ k z, ReachLen A k u z → Relation.ReflTransGen (fun a b => A a b = true) u z := by
      intro k
      induction k with
      | zero => rintro z rfl; exact Relation.ReflTransGen.refl
      | succ k ih => rintro z ⟨w, hw, hwz⟩; exact Relation.ReflTransGen.tail (ih w hw) hwz
    exact hgen N v h

private lemma unsat_iff_reach_flip {r d : ℕ} (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2)
    (h2 : ∀ j : Fin r, (Finset.univ.filter (fun i : Fin d => a j i ≠ 0)).card ≤ 2)
    (x : Fin r → Bool) :
    (¬ ∃ y : Fin d → ZMod 2, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j) ↔
      ∃ u : Fin (d + 1),
        Relation.ReflTransGen (fun p q => baseAdj a b x p q = true)
          (vIdx u false) (vIdx u true) := by
  classical
  let R := Relation.ReflTransGen (fun p q => baseAdj a b x p q = true)
  constructor
  · intro hnosol
    by_contra hnoreach
    push_neg at hnoreach
    have hR_symm : ∀ p q, R p q → R q p := by
      intro p q h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rw [baseAdj_symm] at hstep
        exact Relation.ReflTransGen.head hstep ih
    have hR_flip : ∀ p q, R p q → R (vFlip p) (vFlip q) := by
      intro p q h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.tail ih (baseAdj_flip a b x _ _ hstep)
    let comp (p : Fin (2 * d + 2)) : Finset (Fin (2 * d + 2)) :=
      Finset.univ.filter (fun q => R p q)
    have hcomp_ne : ∀ p, (comp p).Nonempty := fun p =>
      ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
    let minC (p : Fin (2 * d + 2)) : Fin (2 * d + 2) := (comp p).min' (hcomp_ne p)
    have hminC_eq : ∀ p q, R p q → minC p = minC q := by
      intro p q hpq
      have hset : comp p = comp q := by
        ext z
        simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hpz => Relation.ReflTransGen.trans (hR_symm p q hpq) hpz,
               fun hqz => Relation.ReflTransGen.trans hpq hqz⟩
      simp [minC, hset]
    have hminC_ne_flip : ∀ u : Fin (d + 1), minC (vIdx u false) ≠ minC (vIdx u true) := by
      intro u heq
      have h1 : R (vIdx u false) (minC (vIdx u false)) :=
        (Finset.mem_filter.mp (Finset.min'_mem (comp (vIdx u false)) (hcomp_ne _))).2
      have h2 : R (vIdx u true) (minC (vIdx u true)) :=
        (Finset.mem_filter.mp (Finset.min'_mem (comp (vIdx u true)) (hcomp_ne _))).2
      rw [← heq] at h2
      exact hnoreach u (Relation.ReflTransGen.trans h1 (hR_symm _ _ h2))
    let Y : Fin (d + 1) → Bool := fun u => decide (minC (vIdx u true) < minC (vIdx u false))
    have hY0 : Y (zeroNode d) = false := by
      simp only [Y, decide_eq_false_iff_not, not_lt]
      have h0mem : vIdx (zeroNode d) false ∈ comp (vIdx (zeroNode d) false) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hle0 : minC (vIdx (zeroNode d) false) ≤ vIdx (zeroNode d) false :=
        Finset.min'_le _ _ h0mem
      have hval0 : (vIdx (zeroNode d) false).val = 0 := by simp [vIdx, zeroNode]
      exact Fin.le_iff_val_le_val.mpr (by omega)
    have hY_edge : ∀ (u1 u2 : Fin (d + 1)) (β : Bool),
        R (vIdx u1 false) (vIdx u2 β) → Y u1 = xor (Y u2) β := by
      intro u1 u2 β h12
      have h12' : R (vIdx u1 true) (vIdx u2 (!β)) := by
        simpa [vFlip_vIdx] using hR_flip _ _ h12
      have hm1 := hminC_eq _ _ h12
      have hm2 := hminC_eq _ _ h12'
      cases β
      · simp only [Y, Bool.not_false, Bool.bne_false] at hm1 hm2 ⊢
        rw [hm1, hm2]
      · simp only [Y, Bool.not_true, Bool.bne_true] at hm1 hm2 ⊢
        rw [hm1, hm2]
        have hne := hminC_ne_flip u2
        by_cases hlt : minC (vIdx u2 false) < minC (vIdx u2 true)
        · have hnot : ¬ (minC (vIdx u2 true) < minC (vIdx u2 false)) := not_lt_of_gt hlt
          simp [hlt, hnot]
        · have hgt : minC (vIdx u2 true) < minC (vIdx u2 false) :=
            lt_of_le_of_ne (not_lt.mp hlt) hne.symm
          simp [hlt, hgt]
    let y : Fin d → ZMod 2 := fun i => if Y (varNode i) then 1 else 0
    apply hnosol
    refine ⟨y, fun j hxj => ?_⟩
    rw [sum_eq_supp]
    have hlen : (eqSupp (a j)).length ≤ 2 := by rw [eqSupp_length]; exact h2 j
    have hadj_of_mem : ∀ p q, (p, q) ∈ eqEdges (a j) (b j) → R p q := by
      intro p q hpq
      apply Relation.ReflTransGen.single
      simp only [baseAdj, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨j, hxj, hpq⟩
    have hbj : b j = 0 ∨ b j = 1 := zmod2_eq_zero_or_one (b j)
    cases hsupp : eqSupp (a j) with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      rcases hbj with hb0 | hb1
      · exact hb0.symm
      · exfalso
        have hedge : (vIdx (zeroNode d) false, vIdx (zeroNode d) true) ∈ eqEdges (a j) (b j) := by
          simp [eqEdges, hsupp, hb1]
        exact hnoreach (zeroNode d) (hadj_of_mem _ _ hedge)
    | cons i1 l1 =>
      cases l1 with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hedge : (vIdx (varNode i1) false, vIdx (zeroNode d) (decide (b j = 1))) ∈ eqEdges (a j) (b j) := by
          simp [eqEdges, hsupp]
        have hYeq := hY_edge (varNode i1) (zeroNode d) (decide (b j = 1)) (hadj_of_mem _ _ hedge)
        rw [hY0] at hYeq
        rcases hbj with hb0 | hb1
        · simp [y, hYeq, hb0]
        · simp [y, hYeq, hb1]
      | cons i2 l2 =>
        cases l2 with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hedge : (vIdx (varNode i1) false, vIdx (varNode i2) (decide (b j = 1))) ∈ eqEdges (a j) (b j) := by
            simp [eqEdges, hsupp]
          have hYeq := hY_edge (varNode i1) (varNode i2) (decide (b j = 1)) (hadj_of_mem _ _ hedge)
          rcases hbj with hb0 | hb1
          · simp only [hb0, show ((0 : ZMod 2) = 1) ↔ False by decide, decide_false, Bool.bne_false] at hYeq
            simp only [y, hYeq, hb0]
            cases Y (varNode i2) <;> decide
          · simp only [hb1, decide_true, Bool.bne_true] at hYeq
            simp only [y, hYeq, hb1]
            cases Y (varNode i2) <;> decide
        | cons i3 l3 =>
          rw [hsupp] at hlen; simp at hlen
  ·
    rintro ⟨u0, hreach⟩ ⟨y, hy⟩
    let Y : Fin (d + 1) → Bool := fun u =>
      if h : u.val = 0 then false else decide (y ⟨u.val - 1, by omega⟩ = 1)
    let label (v : Fin (2 * d + 2)) : Bool :=
      (Y ⟨v.val / 2, by have := v.isLt; omega⟩ == decide (v.val % 2 = 1))
    have hlabel_vIdx : ∀ (u : Fin (d + 1)) (p : Bool), label (vIdx u p) = (Y u == p) := by
      intro u p
      have hdiv : (⟨(vIdx u p).val / 2, by have := (vIdx u p).isLt; omega⟩ : Fin (d + 1)) = u :=
        Fin.ext (by cases p <;> simp [vIdx] <;> omega)
      have hmod : decide ((vIdx u p).val % 2 = 1) = p := by
        cases p <;> simp [vIdx] <;> omega
      simp only [label, hdiv, hmod]
    have hY_zero : Y (zeroNode d) = false := by simp [Y, zeroNode]
    have hY_var : ∀ i : Fin d, Y (varNode i) = decide (y i = 1) := by
      intro i
      simp only [Y, varNode, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      have : (⟨i.val + 1 - 1, by omega⟩ : Fin d) = i := Fin.ext (Nat.add_sub_cancel i.val 1)
      rw [this]
    have hinv_edge : ∀ p q, baseAdj a b x p q = true → label p = label q := by
      intro p q hadj
      simp only [baseAdj, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_finRange, true_and, Bool.and_eq_true] at hadj
      rcases hadj with rfl | ⟨j, hxj, hpq⟩
      · rfl
      · have hsum := hy j hxj
        rw [sum_eq_supp] at hsum
        have hbj : b j = 0 ∨ b j = 1 := zmod2_eq_zero_or_one (b j)
        unfold eqEdges at hpq
        cases hsupp : eqSupp (a j) with
        | nil =>
          rw [hsupp] at hsum hpq
          simp only [List.map_nil, List.sum_nil] at hsum
          rcases hbj with hb0 | hb1
          · simp [hb0] at hpq
          · rw [hb1] at hsum; exact absurd hsum (by decide)
        | cons i1 l1 =>
          cases l1 with
          | nil =>
            rw [hsupp] at hsum hpq
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq
            rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (simp only [hlabel_vIdx, hY_var, hY_zero, hsum];
               rcases hbj with hb0 | hb1
               · simp [hb0]
               · simp [hb1])
          | cons i2 l2 =>
            cases l2 with
            | nil =>
              rw [hsupp] at hsum hpq
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq
              have hy1 : y i1 = 0 ∨ y i1 = 1 := zmod2_eq_zero_or_one (y i1)
              have hy2 : y i2 = 0 ∨ y i2 = 1 := zmod2_eq_zero_or_one (y i2)
              rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                (simp only [hlabel_vIdx, hY_var];
                 rcases hy1 with h1 | h1 <;> rcases hy2 with h2' | h2' <;>
                   rw [h1, h2'] at hsum ⊢ <;> rw [← hsum] <;> decide)
            | cons i3 l3 =>
              rw [hsupp] at hpq; simp at hpq
    have hinv_reach : ∀ p q, R p q → label p = label q := by
      intro p q h
      induction h with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (hinv_edge _ _ hstep)
    have hbad := hinv_reach _ _ hreach
    rw [hlabel_vIdx, hlabel_vIdx] at hbad
    cases Y u0 <;> simp at hbad

private def addEdgeList {r N : ℕ} (jwire : ℕ) :
    List (Fin N × Fin N) → MonoBuild r → (Fin N → Fin N → ℕ) → MonoBuild r × (Fin N → Fin N → ℕ)
  | [], b, M => (b, M)
  | (u, v) :: rest, b, M =>
    let p := addOr b (M u v) jwire
    let M' : Fin N → Fin N → ℕ := fun u' v' => if u' = u ∧ v' = v then p.2 else M u' v'
    addEdgeList jwire rest p.1 M'

private lemma addEdgeList_spec {r N : ℕ} (jwire : ℕ) (es : List (Fin N × Fin N))
    (b : MonoBuild r) (M : Fin N → Fin N → ℕ)
    (hj : jwire < r + b.gates.length)
    (hM : ∀ u v, M u v < r + b.gates.length) :
    let res := addEdgeList jwire es b M
    bExtends b res.1 ∧
    res.1.gates.length = b.gates.length + es.length ∧
    (∀ u v, res.2 u v < r + res.1.gates.length) ∧
    (∀ x : Fin r → Bool, ∀ u v,
      wval res.1 x (res.2 u v) = (wval b x (M u v) || (wval b x jwire && decide ((u, v) ∈ es)))) := by
  induction es generalizing b M with
  | nil =>
    refine ⟨bExtends_refl b, by simp [addEdgeList], hM, ?_⟩
    intro x u v; simp [addEdgeList]
  | cons e rest ih =>
    rcases e with ⟨u0, v0⟩
    simp only [addEdgeList]
    let p := addOr b (M u0 v0) jwire
    let M' : Fin N → Fin N → ℕ := fun u' v' => if u' = u0 ∧ v' = v0 then p.2 else M u' v'
    have hplen : p.1.gates.length = b.gates.length + 1 := addGate_len b _ _
    have hpext : bExtends b p.1 := addGate_extends b _ _
    have hj' : jwire < r + p.1.gates.length := by omega
    have hM' : ∀ u v, M' u v < r + p.1.gates.length := by
      intro u v
      by_cases h : u = u0 ∧ v = v0
      · simp only [M', h, and_self, ↓reduceIte]; exact addGate_wire_lt b _ _
      · simp only [M', h, ↓reduceIte]; have := hM u v; omega
    obtain ⟨hext2, hlen2, hM2, hval2⟩ := ih p.1 M' hj' hM'
    refine ⟨bExtends_trans hpext hext2, by rw [hlen2, hplen, List.length_cons]; omega, hM2, ?_⟩
    intro x u v
    rw [hval2 x u v]
    have hjval : wval p.1 x jwire = wval b x jwire := wval_of_extends hpext x jwire hj
    rw [hjval]
    by_cases h : u = u0 ∧ v = v0
    · rcases h with ⟨rfl, rfl⟩
      simp only [M', and_self, ↓reduceIte, p, addOr_wval, List.mem_cons, true_or, decide_true,
        Bool.and_true]
      cases wval b x (M u v) <;> cases wval b x jwire <;> cases decide ((u, v) ∈ rest) <;> rfl
    · simp only [M', h, ↓reduceIte]
      rw [wval_of_extends hpext x (M u v) (hM u v)]
      have hne : (u, v) ≠ (u0, v0) := fun heq => h (Prod.mk.inj heq)
      simp [List.mem_cons, hne]

private def addAllEqs {r d : ℕ} (a : Fin r → Fin d → ZMod 2) (b_rhs : Fin r → ZMod 2) :
    List (Fin r) → MonoBuild r → (Fin (2 * d + 2) → Fin (2 * d + 2) → ℕ) →
      MonoBuild r × (Fin (2 * d + 2) → Fin (2 * d + 2) → ℕ)
  | [], b, M => (b, M)
  | j :: rest, b, M =>
    let res1 := addEdgeList j.val (eqEdges (a j) (b_rhs j)) b M
    addAllEqs a b_rhs rest res1.1 res1.2

private lemma addAllEqs_spec {r d : ℕ} (a : Fin r → Fin d → ZMod 2) (b_rhs : Fin r → ZMod 2)
    (js : List (Fin r)) (b : MonoBuild r) (M : Fin (2 * d + 2) → Fin (2 * d + 2) → ℕ)
    (hM : ∀ u v, M u v < r + b.gates.length) :
    let res := addAllEqs a b_rhs js b M
    bExtends b res.1 ∧
    res.1.gates.length ≤ b.gates.length + 4 * js.length ∧
    (∀ u v, res.2 u v < r + res.1.gates.length) ∧
    (∀ x : Fin r → Bool, ∀ u v,
      wval res.1 x (res.2 u v) =
        (wval b x (M u v) || js.any (fun j => x j && decide ((u, v) ∈ eqEdges (a j) (b_rhs j))))) := by
  induction js generalizing b M with
  | nil =>
    refine ⟨bExtends_refl b, by simp [addAllEqs], hM, ?_⟩
    intro x u v; simp [addAllEqs]
  | cons j rest ih =>
    simp only [addAllEqs]
    have hj : j.val < r + b.gates.length := by have := j.isLt; omega
    obtain ⟨hext1, hlen1, hM1, hval1⟩ := addEdgeList_spec j.val (eqEdges (a j) (b_rhs j)) b M hj hM
    let res1 := addEdgeList j.val (eqEdges (a j) (b_rhs j)) b M
    obtain ⟨hext2, hlen2, hM2, hval2⟩ := ih res1.1 res1.2 hM1
    have helen := eqEdges_length_le (a j) (b_rhs j)
    refine ⟨bExtends_trans hext1 hext2, ?_, hM2, ?_⟩
    · simp only [List.length_cons]
      have hlen1' : res1.1.gates.length = b.gates.length + (eqEdges (a j) (b_rhs j)).length := hlen1
      change (addAllEqs a b_rhs rest res1.1 res1.2).1.gates.length ≤ _
      omega
    · intro x u v
      rw [hval2 x u v, hval1 x u v, wval_input b x j]
      simp only [List.any_cons, Bool.or_assoc]

private def dotBuild {r N : ℕ} (W : Fin N → Fin N → ℕ) (u v : Fin N) :
    List (Fin N) → MonoBuild r → ℕ → MonoBuild r × ℕ
  | [], b, acc => (b, acc)
  | k :: rest, b, acc =>
    let p := addAnd b (W u k) (W k v)
    let q := addOr p.1 acc p.2
    dotBuild W u v rest q.1 q.2

private lemma dotBuild_spec {r N : ℕ} (W : Fin N → Fin N → ℕ) (u v : Fin N)
    (ks : List (Fin N)) (b : MonoBuild r) (acc : ℕ)
    (hW : ∀ a c, W a c < r + b.gates.length) (hacc : acc < r + b.gates.length) :
    let res := dotBuild W u v ks b acc
    bExtends b res.1 ∧
    res.1.gates.length = b.gates.length + 2 * ks.length ∧
    res.2 < r + res.1.gates.length ∧
    (∀ x : Fin r → Bool,
      wval res.1 x res.2 = (wval b x acc || ks.any (fun k => wval b x (W u k) && wval b x (W k v)))) := by
  induction ks generalizing b acc with
  | nil =>
    refine ⟨bExtends_refl b, by simp [dotBuild], hacc, ?_⟩
    intro x; simp [dotBuild]
  | cons k rest ih =>
    simp only [dotBuild]
    let p := addAnd b (W u k) (W k v)
    let q := addOr p.1 acc p.2
    have hpe : bExtends b p.1 := addGate_extends b _ _
    have hqe : bExtends p.1 q.1 := addGate_extends p.1 _ _
    have hbe : bExtends b q.1 := bExtends_trans hpe hqe
    have hplen : p.1.gates.length = b.gates.length + 1 := addGate_len b _ _
    have hqlen : q.1.gates.length = b.gates.length + 2 := by
      have h1 : q.1.gates.length = p.1.gates.length + 1 := addGate_len p.1 _ _
      omega
    have hW' : ∀ a c, W a c < r + q.1.gates.length := fun a c => by have := hW a c; omega
    have hacc' : q.2 < r + q.1.gates.length := addGate_wire_lt p.1 _ _
    obtain ⟨hext2, hlen2, hlt2, hval2⟩ := ih q.1 q.2 hW' hacc'
    refine ⟨bExtends_trans hbe hext2, by rw [hlen2, hqlen, List.length_cons]; omega, hlt2, ?_⟩
    intro x
    rw [hval2 x]
    have hqval : wval q.1 x q.2 = (wval b x acc || (wval b x (W u k) && wval b x (W k v))) := by
      rw [addOr_wval, wval_of_extends hpe x acc hacc, addAnd_wval]
    have hrest : rest.any (fun k' => wval q.1 x (W u k') && wval q.1 x (W k' v)) =
        rest.any (fun k' => wval b x (W u k') && wval b x (W k' v)) := by
      apply list_any_congr
      intro k' _
      rw [wval_of_extends hbe x (W u k') (hW u k'), wval_of_extends hbe x (W k' v) (hW k' v)]
    rw [hqval, hrest, List.any_cons, Bool.or_assoc]

private def sqPairs {r N : ℕ} (wFalse : ℕ) (W : Fin N → Fin N → ℕ) :
    List (Fin N × Fin N) → MonoBuild r → (Fin N → Fin N → ℕ) → MonoBuild r × (Fin N → Fin N → ℕ)
  | [], b, M => (b, M)
  | (u, v) :: rest, b, M =>
    let d1 := dotBuild W u v (List.finRange N) b wFalse
    let M' : Fin N → Fin N → ℕ := fun u' v' => if u' = u ∧ v' = v then d1.2 else M u' v'
    sqPairs wFalse W rest d1.1 M'

private lemma sqPairs_spec {r N : ℕ} (wFalse : ℕ) (W : Fin N → Fin N → ℕ)
    (ps : List (Fin N × Fin N)) (b : MonoBuild r) (M : Fin N → Fin N → ℕ)
    (hwF : wFalse < r + b.gates.length)
    (hwF_val : ∀ x, wval b x wFalse = false)
    (hW : ∀ a c, W a c < r + b.gates.length)
    (hM : ∀ a c, M a c < r + b.gates.length) :
    let res := sqPairs wFalse W ps b M
    bExtends b res.1 ∧
    res.1.gates.length = b.gates.length + 2 * N * ps.length ∧
    (∀ a c, res.2 a c < r + res.1.gates.length) ∧
    (∀ x : Fin r → Bool, ∀ u v, (u, v) ∈ ps →
      wval res.1 x (res.2 u v) = matSq (fun a c => wval b x (W a c)) u v) := by
  induction ps generalizing b M with
  | nil =>
    refine ⟨bExtends_refl b, by simp [sqPairs], hM, ?_⟩
    intro x u v h; simp at h
  | cons p rest ih =>
    rcases p with ⟨u0, v0⟩
    simp only [sqPairs]
    obtain ⟨hext1, hlen1, hlt1, hval1⟩ := dotBuild_spec W u0 v0 (List.finRange N) b wFalse hW hwF
    let d1 := dotBuild W u0 v0 (List.finRange N) b wFalse
    let M' : Fin N → Fin N → ℕ := fun u' v' => if u' = u0 ∧ v' = v0 then d1.2 else M u' v'
    have hlen1' : d1.1.gates.length = b.gates.length + 2 * N := by
      simpa [List.length_finRange] using hlen1
    have hwF' : wFalse < r + d1.1.gates.length := by omega
    have hwF_val' : ∀ x, wval d1.1 x wFalse = false := fun x => by
      rw [wval_of_extends hext1 x wFalse hwF, hwF_val x]
    have hW' : ∀ a c, W a c < r + d1.1.gates.length := fun a c => by have := hW a c; omega
    have hM' : ∀ a c, M' a c < r + d1.1.gates.length := by
      intro a c
      by_cases h : a = u0 ∧ c = v0
      · simp only [M', h, and_self, ↓reduceIte]; exact hlt1
      · simp only [M', h, ↓reduceIte]; have := hM a c; omega
    obtain ⟨hext2, hlen2, hM2, hval2⟩ := ih d1.1 M' hwF' hwF_val' hW' hM'
    refine ⟨bExtends_trans hext1 hext2, ?_, hM2, ?_⟩
    · rw [hlen2, hlen1', List.length_cons]; ring
    · intro x u v huv
      by_cases hrest : (u, v) ∈ rest
      · rw [hval2 x u v hrest]
        unfold matSq
        apply list_any_congr
        intro k _
        have hext1' : bExtends b d1.1 := hext1
        dsimp only
        rw [wval_of_extends hext1' x (W u k) (hW u k), wval_of_extends hext1' x (W k v) (hW k v)]
      · have heq : (u, v) = (u0, v0) := by
          rw [List.mem_cons] at huv
          exact huv.resolve_right hrest
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩

        have hnot_over : ∀ (ps' : List (Fin N × Fin N)) (b' : MonoBuild r) (M0 : Fin N → Fin N → ℕ),
            (u, v) ∉ ps' → (sqPairs wFalse W ps' b' M0).2 u v = M0 u v := by
          intro ps'
          induction ps' with
          | nil => intro _ _ _; rfl
          | cons q qs ihqs =>
            intro b' M0 hnotin
            rcases q with ⟨qu, qv⟩
            simp only [sqPairs]
            have hne : ¬ (u = qu ∧ v = qv) := fun h => hnotin (List.mem_cons.mpr (Or.inl (Prod.ext h.1 h.2)))
            have hnotin' : (u, v) ∉ qs := fun h => hnotin (List.mem_cons.mpr (Or.inr h))
            rw [ihqs _ _ hnotin']
            simp [hne]
        rw [hnot_over rest d1.1 M' hrest]
        simp only [M', and_self, ↓reduceIte]
        rw [wval_of_extends hext2 x d1.2 hlt1, hval1 x, hwF_val x, Bool.false_or]
        rfl

private def sqIter {r N : ℕ} (wFalse : ℕ) :
    ℕ → MonoBuild r → (Fin N → Fin N → ℕ) → MonoBuild r × (Fin N → Fin N → ℕ)
  | 0, b, W => (b, W)
  | t + 1, b, W =>
    let allPairs : List (Fin N × Fin N) := (List.finRange N).flatMap (fun u => (List.finRange N).map (fun v => (u, v)))
    let res1 := sqPairs wFalse W allPairs b W
    sqIter wFalse t res1.1 res1.2

private lemma sqIter_spec {r N : ℕ} (wFalse : ℕ) (t : ℕ) (b : MonoBuild r) (W : Fin N → Fin N → ℕ)
    (hwF : wFalse < r + b.gates.length)
    (hwF_val : ∀ x, wval b x wFalse = false)
    (hW : ∀ a c, W a c < r + b.gates.length) :
    let res := sqIter wFalse t b W
    bExtends b res.1 ∧
    res.1.gates.length = b.gates.length + 2 * N ^ 3 * t ∧
    (∀ a c, res.2 a c < r + res.1.gates.length) ∧
    (∀ x : Fin r → Bool, ∀ u v,
      wval res.1 x (res.2 u v) = matPow (fun a c => wval b x (W a c)) t u v) := by
  induction t generalizing b W with
  | zero =>
    refine ⟨bExtends_refl b, by simp [sqIter], hW, ?_⟩
    intro x u v; simp [sqIter, matPow]
  | succ t ih =>
    simp only [sqIter]
    let allPairs : List (Fin N × Fin N) :=
      (List.finRange N).flatMap (fun u => (List.finRange N).map (fun v => (u, v)))
    have hplen : allPairs.length = N * N := by
      simp [allPairs, List.length_flatMap, List.map_const', List.sum_replicate, List.length_finRange]
    have hpmem : ∀ u v : Fin N, (u, v) ∈ allPairs := by
      intro u v
      simp [allPairs, List.mem_flatMap, List.mem_finRange]
    obtain ⟨hext1, hlen1, hW1, hval1⟩ := sqPairs_spec wFalse W allPairs b W hwF hwF_val hW hW
    let res1 := sqPairs wFalse W allPairs b W
    have hlen1' : res1.1.gates.length = b.gates.length + 2 * N ^ 3 := by
      rw [hlen1, hplen]; ring
    have hwF' : wFalse < r + res1.1.gates.length := by omega
    have hwF_val' : ∀ x, wval res1.1 x wFalse = false := fun x => by
      rw [wval_of_extends hext1 x wFalse hwF, hwF_val x]
    obtain ⟨hext2, hlen2, hW2, hval2⟩ := ih res1.1 res1.2 hwF' hwF_val' hW1
    refine ⟨bExtends_trans hext1 hext2, ?_, hW2, ?_⟩
    · rw [hlen2, hlen1']; ring
    · intro x u v
      rw [hval2 x u v]
      have hfn : (fun a c => wval res1.1 x (res1.2 a c)) = matSq (fun a c => wval b x (W a c)) := by
        funext a c; exact hval1 x a c (hpmem a c)
      rw [hfn]

      have hpow_shift : ∀ (A : Fin N → Fin N → Bool) (k : ℕ), matPow (matSq A) k = matPow A (k + 1) := by
        intro A k
        induction k with
        | zero => rfl
        | succ k ihk => simp only [matPow, ihk]
      exact congrFun (congrFun (hpow_shift _ t) u) v

private def orList {r : ℕ} : List ℕ → MonoBuild r → ℕ → MonoBuild r × ℕ
  | [], b, acc => (b, acc)
  | w :: rest, b, acc =>
    let p := addOr b acc w
    orList rest p.1 p.2

private lemma orList_spec {r : ℕ} (ws : List ℕ) (b : MonoBuild r) (acc : ℕ)
    (hws : ∀ w ∈ ws, w < r + b.gates.length) (hacc : acc < r + b.gates.length) :
    let res := orList ws b acc
    bExtends b res.1 ∧
    res.1.gates.length = b.gates.length + ws.length ∧
    res.2 < r + res.1.gates.length ∧
    (∀ x : Fin r → Bool, wval res.1 x res.2 = (wval b x acc || ws.any (fun w => wval b x w))) := by
  induction ws generalizing b acc with
  | nil =>
    refine ⟨bExtends_refl b, by simp [orList], hacc, ?_⟩
    intro x; simp [orList]
  | cons w rest ih =>
    simp only [orList]
    let p := addOr b acc w
    have hpe : bExtends b p.1 := addGate_extends b _ _
    have hplen : p.1.gates.length = b.gates.length + 1 := addGate_len b _ _
    have hws' : ∀ w' ∈ rest, w' < r + p.1.gates.length := fun w' hw' => by
      have := hws w' (List.mem_cons_of_mem w hw'); omega
    have hacc' : p.2 < r + p.1.gates.length := addGate_wire_lt b _ _
    obtain ⟨hext2, hlen2, hlt2, hval2⟩ := ih p.1 p.2 hws' hacc'
    refine ⟨bExtends_trans hpe hext2, by rw [hlen2, hplen, List.length_cons]; omega, hlt2, ?_⟩
    intro x
    rw [hval2 x, addOr_wval]
    have hrest : rest.any (fun w' => wval p.1 x w') = rest.any (fun w' => wval b x w') := by
      apply list_any_congr
      intro w' hw'
      exact wval_of_extends hpe x w' (hws w' (List.mem_cons_of_mem w hw'))
    rw [hrest, List.any_cons, Bool.or_assoc]

end PEqualNP.Outside.L_clb_508_aux

theorem PEqualNP.Outside.L_clb_508 : ∀ (r d : ℕ) (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2),
  (∀ j : Fin r, (Finset.univ.filter (fun i : Fin d => a j i ≠ 0)).card ≤ 2) →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧
    M.size ≤ 4 * r + 2 * (2 * d + 2) ^ 3 * Nat.clog 2 (2 * d + 2) + d + 2 ∧
    ∀ x : Fin r → Bool,
      M.eval (List.ofFn x) =
        decide (¬ ∃ y : Fin d → ZMod 2, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j) := by
  intro r d a b h2
  let N := 2 * d + 2
  let K := Nat.clog 2 N

  let b0 : PEqualNP.Outside.L_clb_508_aux.MonoBuild r := ⟨[], by intro g hg; simp at hg⟩
  let pF := PEqualNP.Outside.L_clb_508_aux.addFalse b0
  let pT := PEqualNP.Outside.L_clb_508_aux.addTrue pF.1
  let b1 := pT.1
  let wF := pF.2
  let wT := pT.2
  have hb1_len : b1.gates.length = 2 := by simp [b1, pT, pF, b0, PEqualNP.Outside.L_clb_508_aux.addTrue,
    PEqualNP.Outside.L_clb_508_aux.addFalse, PEqualNP.Outside.L_clb_508_aux.addGate]
  have hwF_eq : wF = r := by simp [wF, pF, b0, PEqualNP.Outside.L_clb_508_aux.addFalse,
    PEqualNP.Outside.L_clb_508_aux.addGate]
  have hwF_lt : wF < r + b1.gates.length := by rw [hwF_eq, hb1_len]; omega
  have hwT_lt : wT < r + b1.gates.length := PEqualNP.Outside.L_clb_508_aux.addGate_wire_lt pF.1 _ _
  have hwF_val : ∀ x, PEqualNP.Outside.L_clb_508_aux.wval b1 x wF = false := fun x => by
    have hext1 : PEqualNP.Outside.L_clb_508_aux.bExtends pF.1 b1 :=
      PEqualNP.Outside.L_clb_508_aux.addGate_extends pF.1 _ _
    have hltF : wF < r + pF.1.gates.length := PEqualNP.Outside.L_clb_508_aux.addGate_wire_lt b0 _ _
    rw [PEqualNP.Outside.L_clb_508_aux.wval_of_extends hext1 x wF hltF]
    exact PEqualNP.Outside.L_clb_508_aux.addFalse_wval b0 x
  have hwT_val : ∀ x, PEqualNP.Outside.L_clb_508_aux.wval b1 x wT = true := fun x =>
    PEqualNP.Outside.L_clb_508_aux.addTrue_wval pF.1 x

  let M0 : Fin N → Fin N → ℕ := fun u v => if u = v then wT else wF
  have hM0_lt : ∀ u v, M0 u v < r + b1.gates.length := by
    intro u v; by_cases h : u = v <;> simp [M0, h, hwT_lt, hwF_lt]
  have hM0_val : ∀ x u v, PEqualNP.Outside.L_clb_508_aux.wval b1 x (M0 u v) = decide (u = v) := by
    intro x u v; by_cases h : u = v <;> simp [M0, h, hwT_val, hwF_val]

  let res2 := PEqualNP.Outside.L_clb_508_aux.addAllEqs a b (List.finRange r) b1 M0
  obtain ⟨hext2, hlen2, hM2_lt, hval2⟩ :=
    PEqualNP.Outside.L_clb_508_aux.addAllEqs_spec a b (List.finRange r) b1 M0 hM0_lt
  have hwF_lt2 : wF < r + res2.1.gates.length := by
    rcases hext2 with ⟨suf, hsuf⟩; rw [hsuf, List.length_append]; omega
  have hwF_val2 : ∀ x, PEqualNP.Outside.L_clb_508_aux.wval res2.1 x wF = false := fun x => by
    rw [PEqualNP.Outside.L_clb_508_aux.wval_of_extends hext2 x wF hwF_lt, hwF_val x]

  let res3 := PEqualNP.Outside.L_clb_508_aux.sqIter wF K res2.1 res2.2
  obtain ⟨hext3, hlen3, hM3_lt, hval3⟩ :=
    PEqualNP.Outside.L_clb_508_aux.sqIter_spec wF K res2.1 res2.2 hwF_lt2 hwF_val2 hM2_lt

  let w0 : ℕ := res3.2 (PEqualNP.Outside.L_clb_508_aux.vIdx ⟨0, by omega⟩ false)
                       (PEqualNP.Outside.L_clb_508_aux.vIdx ⟨0, by omega⟩ true)
  let tailWs : List ℕ := (List.finRange d).map fun i =>
    res3.2 (PEqualNP.Outside.L_clb_508_aux.vIdx ⟨i.val + 1, by omega⟩ false)
           (PEqualNP.Outside.L_clb_508_aux.vIdx ⟨i.val + 1, by omega⟩ true)
  have hw0_lt : w0 < r + res3.1.gates.length := hM3_lt _ _
  have htail_lt : ∀ w ∈ tailWs, w < r + res3.1.gates.length := by
    intro w hw
    simp only [tailWs, List.mem_map] at hw
    rcases hw with ⟨i, _, rfl⟩
    exact hM3_lt _ _
  let res4 := PEqualNP.Outside.L_clb_508_aux.orList tailWs res3.1 w0
  obtain ⟨hext4, hlen4, _, hval4⟩ :=
    PEqualNP.Outside.L_clb_508_aux.orList_spec tailWs res3.1 w0 htail_lt hw0_lt
  refine ⟨⟨res4.1.gates, res4.2⟩, res4.1.hmono, ?_, ?_⟩
  ·
    change res4.1.gates.length ≤ 4 * r + 2 * N ^ 3 * K + d + 2
    have htail_len : tailWs.length = d := by simp [tailWs, List.length_finRange]
    have hfr_len : (List.finRange r).length = r := List.length_finRange
    have hlen2' : res2.1.gates.length ≤ 2 + 4 * r := by
      simpa [res2, hfr_len, hb1_len] using hlen2
    have hlen3' : res3.1.gates.length = res2.1.gates.length + 2 * N ^ 3 * K := hlen3
    have hlen4' : res4.1.gates.length = res3.1.gates.length + d := by
      simpa [res4, htail_len] using hlen4
    omega
  ·
    intro x
    change PEqualNP.Outside.L_clb_508_aux.wval res4.1 x res4.2 = _
    rw [hval4 x]
    have hbase : ∀ u v, PEqualNP.Outside.L_clb_508_aux.wval res2.1 x (res2.2 u v) =
        PEqualNP.Outside.L_clb_508_aux.baseAdj a b x u v := by
      intro u v
      rw [hval2 x u v, hM0_val x u v]
      rfl
    have hpow_eq : ∀ u v, PEqualNP.Outside.L_clb_508_aux.wval res3.1 x (res3.2 u v) = true ↔
        Relation.ReflTransGen (fun p q => PEqualNP.Outside.L_clb_508_aux.baseAdj a b x p q = true) u v := by
      intro u v
      rw [hval3 x u v]
      have hfn : (fun p q => PEqualNP.Outside.L_clb_508_aux.wval res2.1 x (res2.2 p q)) =
          PEqualNP.Outside.L_clb_508_aux.baseAdj a b x := by
        funext p q; exact hbase p q
      rw [hfn, PEqualNP.Outside.L_clb_508_aux.matPow_iff_reachLen,
          PEqualNP.Outside.L_clb_508_aux.reach_iff_reachLen_N _
            (PEqualNP.Outside.L_clb_508_aux.baseAdj_refl a b x)]
      have hleK : N ≤ 2 ^ K := Nat.le_pow_clog (by omega) N
      constructor
      · intro h
        have htr : Relation.ReflTransGen (fun p q => PEqualNP.Outside.L_clb_508_aux.baseAdj a b x p q = true) u v := by
          have hgen : ∀ m z, PEqualNP.Outside.L_clb_508_aux.ReachLen (PEqualNP.Outside.L_clb_508_aux.baseAdj a b x) m u z →
              Relation.ReflTransGen (fun p q => PEqualNP.Outside.L_clb_508_aux.baseAdj a b x p q = true) u z := by
            intro m
            induction m with
            | zero => rintro z rfl; exact Relation.ReflTransGen.refl
            | succ m ihm => rintro z ⟨w, hw, hwz⟩; exact Relation.ReflTransGen.tail (ihm w hw) hwz
          exact hgen (2 ^ K) v h
        exact (PEqualNP.Outside.L_clb_508_aux.reach_iff_reachLen_N _
          (PEqualNP.Outside.L_clb_508_aux.baseAdj_refl a b x) u v).mp htr
      · intro h
        exact PEqualNP.Outside.L_clb_508_aux.reachLen_mono _
          (PEqualNP.Outside.L_clb_508_aux.baseAdj_refl a b x) hleK h
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, PEqualNP.Outside.L_clb_508_aux.unsat_iff_reach_flip a b h2 x]
    simp only [Bool.or_eq_true, List.any_eq_true, tailWs, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro (h0 | ⟨w, ⟨i, rfl⟩, hi⟩)
      · exact ⟨⟨0, by omega⟩, (hpow_eq _ _).mp h0⟩
      · exact ⟨⟨i.val + 1, by omega⟩, (hpow_eq _ _).mp hi⟩
    · rintro ⟨u, hu⟩
      by_cases hu0 : u.val = 0
      · left
        have heq : u = ⟨0, by omega⟩ := Fin.ext hu0
        rw [heq] at hu
        exact (hpow_eq _ _).mpr hu
      · right
        refine ⟨res3.2 (PEqualNP.Outside.L_clb_508_aux.vIdx ⟨(u.val - 1) + 1, by omega⟩ false)
                       (PEqualNP.Outside.L_clb_508_aux.vIdx ⟨(u.val - 1) + 1, by omega⟩ true),
          ⟨⟨u.val - 1, by omega⟩, rfl⟩, ?_⟩
        have heq : (⟨u.val - 1 + 1, by omega⟩ : Fin (d + 1)) = u := Fin.ext (by dsimp; omega)
        rw [heq]
        exact (hpow_eq _ _).mpr hu
