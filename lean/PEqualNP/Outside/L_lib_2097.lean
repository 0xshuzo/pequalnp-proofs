import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2097_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)

def good (n : ℕ) (gs : List Gate) : Prop :=
  FanInTwo ⟨gs, 0⟩ ∧ ReadsBack n ⟨gs, 0⟩

def wire (gs : List Gate) (x : List Bool) (w : ℕ) : Bool :=
  ((Circuit.mk gs 0).wires x).getD w false

lemma wires_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    (Circuit.mk (gs ++ [g]) 0).wires x = (Circuit.mk gs 0).wires x ++
      [g.op.eval (g.inputs.map fun i => wire gs x i)] := by
  simp [Circuit.wires, wire, List.foldl_append]

lemma wires_len (gs : List Gate) (x : List Bool) :
    ((Circuit.mk gs 0).wires x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih => rw [wires_snoc]; simp [ih]; omega

lemma wire_stable (gs e : List Gate) (x : List Bool) (w : ℕ)
    (hw : w < x.length + gs.length) : wire (gs ++ e) x w = wire gs x w := by
  induction e using List.reverseRecOn with
  | nil => simp
  | append_singleton e g ih =>
    unfold wire at ih ⊢
    rw [← List.append_assoc, wires_snoc,
      List.getD_append _ _ _ _ (by rw [wires_len]; simp; omega), ih]

lemma wire_new (gs : List Gate) (g : Gate) (x : List Bool) :
    wire (gs ++ [g]) x (x.length + gs.length) =
      g.op.eval (g.inputs.map fun i => wire gs x i) := by
  unfold wire
  rw [wires_snoc, List.getD_append_right _ _ _ _ (by rw [wires_len])]
  simp [wires_len, wire]

lemma good_push {n : ℕ} {gs : List Gate} (hg : good n gs)
    (op : GateOp) (hop : op = .and ∨ op = .or ∨ op = .not)
    (ins : List ℕ) (hl : ins.length ≤ 2) (hb : ∀ i ∈ ins, i < n + gs.length) :
    good n (gs ++ [⟨op, ins⟩]) := by
  rcases hg with ⟨hf,hr⟩
  constructor
  · intro g hm
    change g ∈ gs ++ [⟨op, ins⟩] at hm
    rcases List.mem_append.mp hm with hh | hh
    · exact hf g hh
    · rw [List.mem_singleton.mp hh]
      exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hop, hl⟩
  · intro j hj w hw
    change j < (gs ++ [Gate.mk op ins]).length at hj
    change w ∈ ((gs ++ [Gate.mk op ins]).getD j ⟨.or, []⟩).inputs at hw
    by_cases low : j < gs.length
    · rw [List.getD_append _ _ _ _ low] at hw
      exact hr j low w hw
    · have h : j = gs.length := by simp at hj; omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hw
      exact hb w (by simpa using hw)

def cost {m : ℕ} : DMFormula m → ℕ
  | .lit _ b => if b then 0 else 1
  | .and f g => cost f + cost g + 1
  | .or f g => cost f + cost g + 1

def Builds {m : ℕ} (φ : DMFormula m) : Prop :=
  ∀ n (gs : List Gate) (p : Fin m → ℕ), good n gs →
    (∀ i, p i < n + gs.length) →
    ∃ e : List Gate, e.length ≤ cost φ ∧ good n (gs ++ e) ∧
      ∃ w < n + (gs ++ e).length, ∀ x : List Bool, x.length = n →
        wire (gs ++ e) x w = φ.eval (fun i => wire gs x (p i))

lemma compile_pair {m : ℕ} {f g : DMFormula m} (hf : Builds f) (hg : Builds g)
    (op : GateOp) (hop : op = .and ∨ op = .or) :
    ∀ n (gs : List Gate) (p : Fin m → ℕ), good n gs →
      (∀ i, p i < n + gs.length) →
      ∃ e : List Gate, e.length ≤ cost f + cost g + 1 ∧ good n (gs ++ e) ∧
        ∃ w < n + (gs ++ e).length, ∀ x : List Bool, x.length = n →
          wire (gs ++ e) x w = op.eval [f.eval (fun i => wire gs x (p i)), g.eval (fun i => wire gs x (p i))] := by
  intro n gs p H hp
  obtain ⟨e₁, he₁, G₁, w₁, hw₁, v₁⟩ := hf n gs p H hp
  obtain ⟨e₂, he₂, G₂, w₂, hw₂, v₂⟩ := hg n (gs ++ e₁) p G₁ (by
    intro i
    have := hp i
    simp
    omega)
  let base := (gs ++ e₁) ++ e₂
  let out : Gate := ⟨op,[w₁,w₂]⟩
  have hw₁' : w₁ < n + base.length := by simp [base]; simp at hw₁; omega
  have hw₂' : w₂ < n + base.length := hw₂
  have G₃ : good n (base ++ [out]) := good_push G₂ op (hop.imp id Or.inl) out.inputs
    (by simp [out]) (by
      intro w hw
      simp only [out, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hw₁'
      · exact hw₂')
  refine ⟨e₁ ++ e₂ ++ [out], by simp; omega, by simpa [base, List.append_assoc] using G₃,
    n + base.length, by simp [base], ?_⟩
  intro x hx
  rw [show gs ++ (e₁ ++ e₂ ++ [out]) = base ++ [out] by simp [base, List.append_assoc]]
  rw [← hx, wire_new]
  have er₁ : wire base x w₁ = wire (gs ++ e₁) x w₁ :=
    wire_stable (gs ++ e₁) e₂ x w₁ (by rw [hx]; exact hw₁)
  have ep : (fun i => wire (gs ++ e₁) x (p i)) = (fun i => wire gs x (p i)) := by
    funext i
    exact wire_stable gs e₁ x (p i) (by rw [hx]; exact hp i)
  simp only [out, List.map_cons, List.map_nil, er₁, v₁ x hx]
  rw [v₂ x hx, ep]

lemma build_formula {m : ℕ} (φ : DMFormula m) : Builds φ := by
  induction φ with
  | lit i b =>
    intro n gs p G hp
    cases b
    · let g : Gate := ⟨.not,[p i]⟩
      have G' : good n (gs ++ [g]) := good_push G .not (Or.inr (Or.inr rfl)) _ (by simp) (by
        intro w hw
        simp at hw
        rw [hw]
        exact hp i)
      refine ⟨[g], by simp [cost], G', n + gs.length, by simp, ?_⟩
      intro x hx
      rw [← hx, wire_new]
      simp [g, DMFormula.eval, GateOp.eval]
    · exact ⟨[], by simp [cost], by simpa using G, p i, by simpa using hp i, by simp [DMFormula.eval]⟩
  | and f g hf hg =>
    intro n gs p G hp
    simpa [cost, DMFormula.eval, GateOp.eval] using compile_pair hf hg .and (Or.inl rfl) n gs p G hp
  | or f g hf hg =>
    intro n gs p G hp
    simpa [cost, DMFormula.eval, GateOp.eval] using compile_pair hf hg .or (Or.inr rfl) n gs p G hp

lemma build_bank_list {α : Type*} [DecidableEq α] {m : ℕ}
    (F : α → DMFormula m) (c : ℕ) (hc : ∀ j, cost (F j) ≤ c) (L : List α) :
    ∀ n (gs : List Gate) (p : Fin m → ℕ), good n gs →
      (∀ i, p i < n + gs.length) →
      ∃ e : List Gate, e.length ≤ c * L.length ∧ good n (gs ++ e) ∧
        ∃ w : α → ℕ, ∀ j ∈ L, w j < n + (gs ++ e).length ∧
          ∀ x : List Bool, x.length = n →
            wire (gs ++ e) x (w j) = (F j).eval (fun i => wire gs x (p i)) := by
  induction L with
  | nil =>
    intro n gs p G hp
    exact ⟨[], by simp, by simpa using G, fun _ => 0, by simp⟩
  | cons a L ih =>
    intro n gs p G hp
    obtain ⟨e₁, he₁, G₁, w₁, hw₁, v₁⟩ := build_formula (F a) n gs p G hp
    obtain ⟨e₂, he₂, G₂, w₂, v₂⟩ := ih n (gs ++ e₁) p G₁ (by
      intro i
      have := hp i
      simp
      omega)
    have he₁' := he₁.trans (hc a)
    refine ⟨e₁ ++ e₂, by simp only [List.length_append, List.length_cons, Nat.mul_succ]; omega,
      by simpa [List.append_assoc] using G₂, fun j => if j = a then w₁ else w₂ j, ?_⟩
    intro j hj
    by_cases hja : j = a
    · subst j
      refine ⟨by simp; simp at hw₁; omega, ?_⟩
      intro x hx
      simp only [ite_true, ← List.append_assoc]
      rw [wire_stable (gs ++ e₁) e₂ x w₁ (by rwa [hx]), v₁ x hx]
    · have hj' : j ∈ L := by simpa [hja] using hj
      refine ⟨by simpa [hja, List.append_assoc] using (v₂ j hj').1, ?_⟩
      intro x hx
      simp only [ite_eq_right hja, ← List.append_assoc]
      rw [(v₂ j hj').2 x hx]
      congr 1
      funext i
      exact wire_stable gs e₁ x (p i) (by rw [hx]; exact hp i)

lemma build_bank {α : Type*} [Fintype α] {m : ℕ}
    (F : α → DMFormula m) (c : ℕ) (hc : ∀ j, cost (F j) ≤ c)
    (n : ℕ) (gs : List Gate) (p : Fin m → ℕ) (G : good n gs)
    (hp : ∀ i, p i < n + gs.length) :
    ∃ e : List Gate, e.length ≤ c * Fintype.card α ∧ good n (gs ++ e) ∧
      ∃ w : α → ℕ, ∀ j, w j < n + (gs ++ e).length ∧
        ∀ x : List Bool, x.length = n →
          wire (gs ++ e) x (w j) = (F j).eval (fun i => wire gs x (p i)) := by
  classical
  obtain ⟨e, he, Ge, w, hw⟩ := build_bank_list F c hc (Finset.univ : Finset α).toList n gs p G hp
  exact ⟨e, by simpa using he, Ge, w, fun j => hw j (by simp)⟩

end PEqualNP.Outside.L_lib_2097_aux

namespace PEqualNP.Outside.L_lib_2097_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def input (t : ℕ) (bs : ℕ → Bool) : List Bool :=
  List.ofFn (fun i : Fin t => bs i.val) ++ [false, true]

lemma input_length (t : ℕ) (bs : ℕ → Bool) : (input t bs).length = t + 2 := by
  simp [input]

lemma input_agree (t : ℕ) {xs ys : ℕ → Bool} (i : ℕ)
    (h : i < t → xs i = ys i) :
    (input t xs).getD i false = (input t ys).getD i false := by
  unfold input
  by_cases hi : i < t
  · have hx : i < (List.ofFn (fun j : Fin t => xs j.val)).length := by simpa only [List.length_ofFn] using hi
    have hy : i < (List.ofFn (fun j : Fin t => ys j.val)).length := by simpa only [List.length_ofFn] using hi
    rw [List.getD_append _ _ _ _ hx, List.getD_append _ _ _ _ hy]
    simp [List.getD_eq_getElem?_getD, hi, h hi]
  · have hge : t ≤ i := Nat.le_of_not_gt hi
    rw [List.getD_append_right _ _ _ _ (by simpa using hge),
      List.getD_append_right _ _ _ _ (by simpa using hge)]
    simp only [List.length_ofFn]

def evalStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma evalStep_length (w : List Bool) (g : Gate) :
    (evalStep w g).length = w.length + 1 := by simp [evalStep]

lemma appended_bit_agree {a b : List Bool} (h : a.length = b.length)
    {v : Bool} (i : ℕ) (hi : a.getD i false = b.getD i false) :
    (a ++ [v]).getD i false = (b ++ [v]).getD i false := by
  by_cases hi' : i < a.length
  · rw [List.getD_append _ _ _ _ hi', List.getD_append _ _ _ _ (by omega)]
    exact hi
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), h]

lemma run_agree (gs : List Gate) (J : List ℕ) {a b : List Bool}
    (hlen : a.length = b.length)
    (hag : ∀ i ∈ gs.flatMap Gate.inputs ++ J, a.getD i false = b.getD i false) :
    ∀ i ∈ J, (gs.foldl evalStep a).getD i false = (gs.foldl evalStep b).getD i false := by
  induction gs generalizing a b with
  | nil =>
    simpa using hag
  | cons g gs ih =>
    simp only [List.foldl_cons]
    apply ih (by simpa only [evalStep_length] using congrArg (fun n : ℕ => n + 1) hlen)
    have hv : g.inputs.map (fun j => a.getD j false) =
        g.inputs.map (fun j => b.getD j false) := by
      apply List.map_congr_left
      intro i hi
      exact hag i (by simp [hi])
    intro i hi
    dsimp only [evalStep]
    rw [hv]
    apply appended_bit_agree hlen i
    apply hag i
    rw [List.flatMap_cons, List.append_assoc]
    exact List.mem_append.mpr (Or.inr hi)

def support (t : ℕ) (C : Circuit) (p q : ℕ) : Finset ℕ :=
  ((C.gates.flatMap Gate.inputs ++ [p,q]).filter (· < t)).toFinset

lemma readEntries_bound (gs : List Gate) (hgs : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    (gs.flatMap Gate.inputs).length ≤ 2 * gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hg := hgs g (by simp)
    have hg' := ih (fun a ha => hgs a (by simp [ha]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

lemma support_size (t : ℕ) (C : Circuit) (p q : ℕ) (hC : FanInTwo C) :
    (support t C p q).card ≤ 2 * C.size + 2 := by
  unfold support
  refine (List.toFinset_card_le _).trans ((List.length_filter_le _ _).trans ?_)
  simpa [Circuit.size] using Nat.add_le_add_right (readEntries_bound C.gates (fun g hg => (hC g hg).2)) 2

lemma support_correct (t : ℕ) (C : Circuit) (p q : ℕ) {xs ys : ℕ → Bool}
    (hag : ∀ i ∈ support t C p q, xs i = ys i) :
    (C.wires (input t xs)).getD p false = (C.wires (input t ys)).getD p false ∧
    (C.wires (input t xs)).getD q false = (C.wires (input t ys)).getD q false := by
  have h := run_agree C.gates [p,q] (a := input t xs) (b := input t ys) (by simp [input_length]) (by
    intro i hi
    apply input_agree
    intro ht
    apply hag i
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hi, decide_eq_true ht⟩))
  exact ⟨h p (by simp), h q (by simp)⟩

end PEqualNP.Outside.L_lib_2097_aux

namespace PEqualNP.Outside.L_lib_2097_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)

abbrev GateCode (u : ℕ) := Fin 3 × Fin 3 × Fin u × Fin u
abbrev ProgramCode (t s : ℕ) :=
  Fin (s + 1) × (Fin s → GateCode (t + 2 + s)) × Fin (t + 2 + s) × Fin (t + 2 + s)

def unpackOp (i : Fin 3) : GateOp :=
  if i.val = 0 then .and else if i.val = 1 then .or else .not

def unpackGate {u : ℕ} (p : GateCode u) : Gate :=
  ⟨unpackOp p.1, if p.2.1.val = 0 then [] else if p.2.1.val = 1 then [p.2.2.1.val]
    else [p.2.2.1.val, p.2.2.2.val]⟩

lemma unpackOp_surj (g : GateOp) (hg : g = .and ∨ g = .or ∨ g = .not) :
    ∃ i : Fin 3, unpackOp i = g := by
  rcases hg with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

lemma unpackGate_surj {u : ℕ} (hu : 0 < u)
    (g : Gate) (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hlen : g.inputs.length ≤ 2) (hbound : ∀ i ∈ g.inputs, i < u) :
    ∃ p : GateCode u, unpackGate p = g := by
  rcases g with ⟨op, ins⟩
  obtain ⟨a, ha⟩ := unpackOp_surj op hop
  let z : Fin u := ⟨0, hu⟩
  cases ins with
  | nil =>
      refine ⟨⟨a, 0, z, z⟩, ?_⟩
      simp [unpackGate, ha]
  | cons x rest =>
      let X : Fin u := ⟨x, hbound x (by change x ∈ x :: rest; simp)⟩
      cases rest with
      | nil =>
          refine ⟨⟨a, 1, X, z⟩, ?_⟩
          simp [unpackGate, ha, X]
      | cons y rest =>
          let Y : Fin u := ⟨y, hbound y (by change y ∈ x :: y :: rest; simp)⟩
          cases rest with
          | nil =>
              refine ⟨⟨a, 2, X, Y⟩, ?_⟩
              simp [unpackGate, ha, X, Y]
          | cons w rest =>
              change (x :: y :: w :: rest).length ≤ 2 at hlen
              simp at hlen

def unpackProgram {t s : ℕ} (c : ProgramCode t s) : Circuit :=
  ⟨(List.ofFn (fun i => unpackGate (c.2.1 i))).take c.1.val, 0⟩

lemma unpackProgram_covers (t s : ℕ) (C : Circuit) (hp hq : Fin (t + 2 + C.size))
    (hfan : FanInTwo C) (hread : ReadsBack (t + 2) C) (hs : C.size ≤ s) :
    ∃ c : ProgramCode t s, (unpackProgram c).gates = C.gates ∧
      c.2.2.1.val = hp.val ∧ c.2.2.2.val = hq.val := by
  classical
  let u := t + 2 + s
  have enc (j : Fin C.size) : ∃ p : GateCode u, unpackGate p = C.gates[j.val] := by
    have hj : j.val < C.gates.length := j.isLt
    have hmem : C.gates[j.val] ∈ C.gates := List.getElem_mem hj
    have hg := hfan _ hmem
    refine unpackGate_surj (by dsimp [u]; omega) _ ?_ hg.2 ?_
    · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hg.1
    · intro i hi
      have heq : gateAt C j.val = C.gates[j.val] := by
        exact List.getD_eq_getElem _ _ hj
      have hil := hread j.val hj i (by rwa [heq])
      dsimp [u]
      exact lt_of_lt_of_le hil (Nat.add_le_add_left (j.isLt.le.trans hs) _)
  let z : Fin u := ⟨0, by dsimp [u]; omega⟩
  let choose (j : Fin s) : GateCode u :=
    if hj : j.val < C.size then Classical.choose (enc ⟨j.val, hj⟩) else (0, 0, z, z)
  let c : ProgramCode t s := (⟨C.size, by omega⟩, choose,
    ⟨hp.val, hp.isLt.trans_le (by omega)⟩, ⟨hq.val, hq.isLt.trans_le (by omega)⟩)
  refine ⟨c, ?_, rfl, rfl⟩
  apply List.ext_getElem
  · simp [unpackProgram, c, Circuit.size, Nat.min_eq_left (show C.gates.length ≤ s from hs)]
  · intro i hiA hiB
    simpa only [unpackProgram, c, List.getElem_take, List.getElem_ofFn, choose, dite_eq_left (show i < C.size from hiB)] using
      Classical.choose_spec (enc ⟨i, hiB⟩)

lemma program_count (t s h : ℕ)
    (hu : t + 2 + s ≤ 2 ^ (h+1)) (hs : s + 1 ≤ 2 ^ h) (hh : 3 ≤ h) :
    Fintype.card (ProgramCode t s) ≤ 2 ^ (4 * (s + 2) * h) := by
  let u := t + 2 + s
  have hu2 : u*u ≤ 2 ^ (2*h+2) := calc
    u * u ≤ 2 ^ (h+1) * 2 ^ (h+1) := Nat.mul_le_mul hu hu
    _ = 2 ^ (2*h+2) := by rw [← pow_add]; congr 1; omega
  have hg : 3 * (3 * (u * u)) ≤ 2 ^ (2*h+6) := calc
    3 * (3 * (u * u)) = 9 * (u*u) := by ring
    _ ≤ 2 ^ 4 * 2 ^ (2*h+2) := Nat.mul_le_mul (by decide) hu2
    _ = 2 ^ (2*h+6) := by rw [← pow_add]; congr 1; omega
  have he : h + (2*h+6)*s + (2*h+2) ≤ 4*(s+2)*h := by
    have hh' : 3*s ≤ h*s := Nat.mul_le_mul_right s hh
    nlinarith
  calc
    Fintype.card (ProgramCode t s) = (s+1) * ((3*(3*(u*u)))^s * (u*u)) := by
      simp [ProgramCode, GateCode, u]
    _ ≤ 2^h * ((2^(2*h+6))^s * 2^(2*h+2)) :=
      Nat.mul_le_mul hs (Nat.mul_le_mul (Nat.pow_le_pow_left hg s) hu2)
    _ = 2^(h + (2*h+6)*s + (2*h+2)) := by
      rw [← pow_mul, ← pow_add, ← pow_add, Nat.add_assoc]
    _ ≤ 2^(4*(s+2)*h) := Nat.pow_le_pow_right (by decide) he

end PEqualNP.Outside.L_lib_2097_aux

namespace PEqualNP.Outside.L_lib_2097_aux

def pack (ws : List (Bool × Bool)) : List Bool :=
  ws.filterMap fun p => if p.1 then some p.2 else none

def bitCode : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitCode bs

lemma boolNum_bound (b : Bool) : b.toNat < 2 := by cases b <;> decide

lemma bitCode_bound (bs : List Bool) : bitCode bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have h := boolNum_bound b
    simp only [bitCode, List.length_cons, pow_succ]
    omega

lemma bitCode_append (bs cs : List Bool) :
    bitCode (bs ++ cs) = bitCode bs + 2 ^ bs.length * bitCode cs := by
  induction bs with
  | nil => simp [bitCode]
  | cons b bs ih =>
    simp only [List.cons_append, bitCode, ih, List.length_cons, pow_succ]
    ring

lemma bitCode_inj (bs cs : List Bool) (hl : bs.length = cs.length)
    (hc : bitCode bs = bitCode cs) : bs = cs := by
  induction bs generalizing cs with
  | nil => cases cs <;> simp_all
  | cons b bs ih =>
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      have hb := boolNum_bound b
      have hcb := boolNum_bound c
      simp only [bitCode] at hc
      have he : b.toNat = c.toNat := by omega
      have hbc : b = c := by cases b <;> cases c <;> simp_all
      subst c
      congr 1
      apply ih cs (by cases cs <;> simp_all)
      omega

def deleteBit (i j : ℕ) : ℕ := j % 2 ^ i + 2 ^ i * (j / 2 ^ (i+1))

lemma deleteBit_code (pre tail : List Bool) (b : Bool) :
    deleteBit pre.length (bitCode (pre ++ b :: tail)) = bitCode (pre ++ tail) := by
  have hpre := bitCode_bound pre
  let p := 2 ^ pre.length
  have hp : 0 < p := by dsimp [p]; positivity
  simp only [deleteBit, bitCode_append, bitCode, pow_succ, ← show p = 2 ^ pre.length from rfl]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpre]
  have hsmall : bitCode pre + p * b.toNat < p * 2 := by
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero] <;> omega
  have hrearrange : bitCode pre + p * (b.toNat + 2 * bitCode tail) =
      (bitCode pre + p * b.toNat) + (p * 2) * bitCode tail := by ring
  rw [hrearrange, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hsmall, zero_add]

def stageWord (ws : List (Bool × Bool)) (i : ℕ) : List Bool :=
  ((ws.take i).map Prod.snd) ++ pack (ws.drop i)

def width (t a i : ℕ) : ℕ := 2 ^ min t (a + i)

lemma pack_length_le (ws : List (Bool × Bool)) : (pack ws).length ≤ ws.length :=
  List.length_filterMap_le _ _

lemma pack_drop_length (ws : List (Bool × Bool)) (i : ℕ) : (pack (ws.drop i)).length ≤ (pack ws).length := by
  have he : pack (ws.take i) ++ pack (ws.drop i) = pack ws := by
    rw [pack, pack, ← List.filterMap_append, List.take_append_drop]
    rfl
  have hl := congrArg List.length he
  simp only [List.length_append] at hl
  omega

lemma stageWord_size (ws : List (Bool × Bool)) (a i : ℕ) (hp : (pack ws).length ≤ a) :
    (stageWord ws i).length ≤ min ws.length (a + i) := by
  have h₁ := pack_length_le (ws.drop i)
  have h₂ := (pack_drop_length ws i).trans hp
  have h₃ := congrArg List.length (List.take_append_drop i ws)
  simp only [List.length_append] at h₃
  simp only [stageWord, List.length_append, List.length_map]
  refine le_min ?_ ?_
  · omega
  · rw [List.length_take]
    omega

lemma stageCode_bound (ws : List (Bool × Bool)) (a i : ℕ) (hp : (pack ws).length ≤ a) :
    bitCode (stageWord ws i) < width ws.length a i :=
  (bitCode_bound _).trans_le (Nat.pow_le_pow_right (by decide) (stageWord_size ws a i hp))

lemma stageWord_next (ws : List (Bool × Bool)) (i : ℕ) (hi : i < ws.length) :
    stageWord ws (i+1) = ((ws.take i).map Prod.snd) ++ ws[i].2 :: pack (ws.drop (i+1)) := by
  simp only [stageWord, List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton,
    List.append_assoc, List.singleton_append]

lemma stageCode_step (ws : List (Bool × Bool)) (i : ℕ) (hi : i < ws.length) :
    (if ws[i].1 then bitCode (stageWord ws (i+1))
     else deleteBit i (bitCode (stageWord ws (i+1)))) = bitCode (stageWord ws i) := by
  rw [stageWord_next ws i hi]
  have he : stageWord ws i = ((ws.take i).map Prod.snd) ++
      (if ws[i].1 then ws[i].2 :: pack (ws.drop (i+1)) else pack (ws.drop (i+1))) := by
    unfold stageWord
    rw [List.drop_eq_getElem_cons hi]
    by_cases hs : ws[i].1 = true
    · simp only [pack, List.filterMap_cons, hs, ite_true]
    · simp only [pack, List.filterMap_cons, hs, Bool.false_eq_true, ite_false]
  rw [he]
  cases hs : ws[i].1
  · simp only [Bool.false_eq_true, ite_false]
    have hlen : ((ws.take i).map Prod.snd).length = i := by
      simp [Nat.min_eq_left hi.le]
    simpa only [hlen] using
      deleteBit_code ((ws.take i).map Prod.snd) (pack (ws.drop (i+1))) ws[i].2
  · rfl

lemma geometric_le (a : ℕ) : ∀ m : ℕ,
    ∑ i ∈ Finset.range m, 2 ^ (a+i) ≤ 2 ^ (a+m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_succ, pow_succ]
    omega

lemma widths_bound (t a : ℕ) :
    ∑ i ∈ Finset.range t, width t a (i+1) ≤ (a+2)*2^t := by
  let m := t - (a+1)
  let n := t - m
  have hm : m ≤ t := Nat.sub_le _ _
  have hsum : m+n = t := by dsimp [n]; omega
  have hpref : ∑ i ∈ Finset.range m, width t a (i+1) ≤ 2^t := by
    by_cases hz : m = 0
    · simp [hz]
    · have hcap : a+1+m ≤ t := by dsimp [m] at *; omega
      have he : ∑ i ∈ Finset.range m, width t a (i+1) =
          ∑ i ∈ Finset.range m, 2^(a+1+i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp [width, show a+(i+1) = a+1+i by omega, Nat.min_eq_right (show a+1+i ≤ t by omega)]
      rw [he]
      exact (geometric_le (a+1) m).trans (Nat.pow_le_pow_right (by decide) hcap)
  have htail : ∑ i ∈ Finset.range n, width t a (m+i+1) ≤ n*2^t := calc
    _ ≤ ∑ _i ∈ Finset.range n, 2^t := Finset.sum_le_sum fun i _ =>
      Nat.pow_le_pow_right (by decide) (min_le_left _ _)
    _ = _ := by simp
  have hbound : n ≤ a+1 := by dsimp [n,m]; omega
  rw [← hsum, Finset.sum_range_add, hsum]
  calc
    _ ≤ 2^t + n*2^t := Nat.add_le_add hpref htail
    _ = (n+1)*2^t := by ring
    _ ≤ (a+2)*2^t := Nat.mul_le_mul_right _ (by omega)

end PEqualNP.Outside.L_lib_2097_aux

namespace PEqualNP.Outside.L_lib_2097_aux

def taggedOn (L : List ℕ) (m bs : ℕ → Bool) : List (Bool × Bool) :=
  L.map fun i => (m i, bs i)

def tagged (t : ℕ) (m bs : ℕ → Bool) : List (Bool × Bool) :=
  taggedOn (List.range t) m bs

lemma tagged_len (t : ℕ) (m bs : ℕ → Bool) : (tagged t m bs).length = t := by
  simp [tagged, taggedOn]

lemma tagged_mask (t : ℕ) (m bs : ℕ → Bool) {i : ℕ} (hi : i < (tagged t m bs).length) :
    (tagged t m bs)[i].1 = m i := by simp [tagged, taggedOn]

lemma tagged_values (t : ℕ) (m bs : ℕ → Bool) :
    (tagged t m bs).map Prod.snd = List.ofFn (fun i : Fin t => bs i.val) := by
  apply List.ext_getElem
  · simp [tagged, taggedOn]
  · intro i hi hj
    simp [tagged, taggedOn]

lemma pack_tagged_cons (a : ℕ) (L : List ℕ) (m bs : ℕ → Bool) :
    pack (taggedOn (a::L) m bs) =
      (if m a then bs a :: pack (taggedOn L m bs) else pack (taggedOn L m bs)) := by
  cases h : m a <;> simp [taggedOn, pack, h]

lemma pack_tagged_len (L : List ℕ) (m bs : ℕ → Bool) :
    (pack (taggedOn L m bs)).length = (L.filter m).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h : m a <;> simp [pack_tagged_cons, h, ih]

lemma pack_tagged_agree (L : List ℕ) (m x y : ℕ → Bool)
    (h : pack (taggedOn L m x) = pack (taggedOn L m y)) :
    ∀ i ∈ L, m i = true → x i = y i := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [pack_tagged_cons] at h
    by_cases ha : m a = true
    · simp only [ha, ite_true, List.cons.injEq] at h
      intro i hi hm
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h.1
      · exact ih h.2 i hi hm
    · intro i hi hm
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (ha hm).elim
      · exact ih (by simpa only [ha, Bool.false_eq_true, ite_false] using h) i hi hm

def supportMask (S : Finset ℕ) (i : ℕ) : Bool := decide (i ∈ S)

lemma pack_support_bound (t : ℕ) (S : Finset ℕ) (b : ℕ → Bool) :
    (pack (tagged t (supportMask S) b)).length ≤ S.card := by
  let L := (List.range t).filter (supportMask S)
  have hn : L.Nodup := List.Nodup.filter _ List.nodup_range
  have hs : L.toFinset ⊆ S := by
    intro i hi
    have hi' : i ∈ List.range t ∧ i ∈ S := by
      simpa only [L, List.mem_filter, supportMask, decide_eq_true_eq] using
        (show i ∈ L from List.mem_toFinset.mp hi)
    exact hi'.2
  have hle := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hn] at hle
  exact (pack_tagged_len (List.range t) (supportMask S) b).trans_le hle

noncomputable def payload (t : ℕ) (S : Finset ℕ) (F : (ℕ → Bool) → Bool) (j : ℕ) : Bool :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  if h : ∃ b : ℕ → Bool, bitCode (pack (tagged t (supportMask S) b)) = j
    then F (Classical.choose h) else false

lemma payload_ok (t : ℕ) (S : Finset ℕ) (F : (ℕ → Bool) → Bool)
    (hs : ∀ i ∈ S, i < t)
    (hF : ∀ b c : ℕ → Bool, (∀ i ∈ S, b i = c i) → F b = F c)
    (b : ℕ → Bool) :
    payload t S F (bitCode (pack (tagged t (supportMask S) b))) = F b := by
  classical
  have h : ∃ c : ℕ → Bool, bitCode (pack (tagged t (supportMask S) c)) =
      bitCode (pack (tagged t (supportMask S) b)) := ⟨b, rfl⟩
  unfold payload
  rw [dite_eq_left h]
  apply hF
  have hlen : (pack (tagged t (supportMask S) (Classical.choose h))).length =
      (pack (tagged t (supportMask S) b)).length := by simp [tagged, pack_tagged_len]
  have hv := bitCode_inj _ _ hlen (Classical.choose_spec h)
  intro i hi
  exact pack_tagged_agree (List.range t) (supportMask S) _ _ hv i (List.mem_range.mpr (hs i hi))
    (decide_eq_true hi)

lemma stageWord_start (ws : List (Bool × Bool)) :
    stageWord ws 0 = pack ws := by simp [stageWord]

lemma stageWord_end (ws : List (Bool × Bool)) :
    stageWord ws ws.length = ws.map Prod.snd := by simp [stageWord, pack]

end PEqualNP.Outside.L_lib_2097_aux

namespace PEqualNP.Outside.L_lib_2097_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

noncomputable def literal {α : Type*} [Fintype α] (i : α) (b : Bool) :
    DMFormula (Fintype.card α) := .lit (Fintype.equivFin α i) b

lemma literal_eval {α : Type*} [Fintype α] (i : α) (b : Bool) (x : α → Bool) :
    (literal i b).eval (fun j => x ((Fintype.equivFin α).symm j)) =
      (if b then x i else !x i) := by simp [literal, DMFormula.eval]

lemma literal_cost {α : Type*} [Fintype α] (i : α) (b : Bool) :
    cost (literal i b) = if b then 0 else 1 := rfl

def foldF {m : ℕ} (all : Bool) (z : DMFormula m) : List (DMFormula m) → DMFormula m
  | [] => z
  | f :: L => if all then .and f (foldF all z L) else .or f (foldF all z L)

lemma foldF_cost {m : ℕ} (all : Bool) (z : DMFormula m) (L : List (DMFormula m)) (c : ℕ)
    (hc : ∀ f ∈ L, cost f ≤ c) :
    cost (foldF all z L) ≤ (c+1)*L.length + cost z := by
  induction L with
  | nil => simp [foldF]
  | cons f L ih =>
    have h₀ : cost f ≤ c := hc f (by simp)
    have h₁ := ih (fun g hg => hc g (by simp [hg]))
    cases all <;> simp only [foldF, cost, Bool.false_eq_true, ite_false, ite_true,
      List.length_cons, Nat.mul_succ] <;> omega

lemma foldF_all_eval {m : ℕ} (z : DMFormula m) (L : List (DMFormula m)) (x : Fin m → Bool)
    (hz : z.eval x = true) : (foldF true z L).eval x = L.all (fun f => f.eval x) := by
  induction L with
  | nil => exact hz
  | cons f L ih => simp [foldF, DMFormula.eval, ih]

lemma foldF_any_eval {m : ℕ} (z : DMFormula m) (L : List (DMFormula m)) (x : Fin m → Bool)
    (hz : z.eval x = false) : (foldF false z L).eval x = L.any (fun f => f.eval x) := by
  induction L with
  | nil => exact hz
  | cons f L ih => simp [foldF, DMFormula.eval, ih]

lemma general_bank {α β : Type*} [Fintype α] [Fintype β]
    (F : α → DMFormula (Fintype.card β)) (c : ℕ) (hc : ∀ j, cost (F j) ≤ c)
    (n : ℕ) (gs : List Gate) (p : β → ℕ) (G : good n gs)
    (hp : ∀ i, p i < n + gs.length) :
    ∃ e : List Gate, e.length ≤ c * Fintype.card α ∧ good n (gs ++ e) ∧
      ∃ w : α → ℕ, ∀ j, w j < n + (gs ++ e).length ∧
        ∀ x : Fin n → Bool,
          wire (gs ++ e) (List.ofFn x) (w j) =
            (F j).eval (fun i => wire gs (List.ofFn x) (p ((Fintype.equivFin β).symm i))) := by
  obtain ⟨e, he, Ge, w, hw⟩ := build_bank F c hc n gs (fun i => p ((Fintype.equivFin β).symm i)) G
    (fun i => hp _)
  exact ⟨e, he, Ge, w, fun j => ⟨(hw j).1, fun x => (hw j).2 (List.ofFn x) (by simp)⟩⟩

noncomputable def sample {α : Type*} {n : ℕ} (hn : 0 < n)
    (A : α → Fin n → Bool) (p : α × α) : Fin n :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if h : ∃ j, A p.1 j ≠ A p.2 j then Classical.choose h else ⟨0, hn⟩

def keyAgrees {α : Type*} {n : ℕ} (hn : 0 < n)
    (A : α → Fin n → Bool) (a : α) (x : Fin n → Bool) : Prop :=
  ∀ p : α × α, x (sample hn A p) = A a (sample hn A p)

lemma match_unique {α : Type*} {n : ℕ} {hn : 0 < n} {A : α → Fin n → Bool}
    (hA : Function.Injective A) {a b : α} {x : Fin n → Bool}
    (ha : keyAgrees hn A a x) (hb : keyAgrees hn A b x) : a = b := by
  classical
  apply hA
  by_contra hh
  have h : ∃ j, A a j ≠ A b j := by
    by_contra hn'
    exact hh (funext (fun j => not_not.mp (fun hj => hn' ⟨j, hj⟩)))
  have key := (ha (a,b)).symm.trans (hb (a,b))
  exact (Classical.choose_spec h) (by simpa [sample, dite_eq_left h] using key)

lemma input_wire {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    wire [] (List.ofFn x) i.val = x i := by simp [wire, Circuit.wires]

lemma read_lit {α : Type*} [Fintype α] (a : α) (b : Bool) (x : α → Bool) :
    (literal a b).eval (fun j => x ((Fintype.equivFin α).symm j)) = true ↔ x a = b := by
  rw [literal_eval]
  cases b <;> cases x a <;> decide

def zeroGate : Gate := ⟨.or, []⟩

lemma good_empty (n : ℕ) : good n [] := by
  simp [good, FanInTwo, NestedCover.ReadsBack]

lemma zero_good (n : ℕ) : good n [zeroGate] := by
  simpa [zeroGate] using good_push (good_empty n) .or (Or.inr (Or.inl rfl)) [] (by simp) (by simp)

lemma zeroWire {n : ℕ} (x : Fin n → Bool) : wire [zeroGate] (List.ofFn x) n = false := by
  simpa [zeroGate, GateOp.eval] using wire_new [] zeroGate (List.ofFn x)

noncomputable def lookupBit {α β : Type*} [Fintype α]
    (emit : α → β → Bool) (key : Option β) :
    DMFormula (Fintype.card (Option α)) :=
  let as := (Finset.univ : Finset α).toList.filter fun a => key.elim true (emit a)
  foldF false (literal none true) (as.map fun a => literal (some a) true)

lemma lookup_cost {α β : Type*} [Fintype α]
    (emit : α → β → Bool) (key : Option β) :
    cost (lookupBit emit key) ≤ Fintype.card α := by
  unfold lookupBit
  refine (foldF_cost false _ _ 0 ?_).trans ?_
  · intro f hf
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    simp [literal_cost]
  · simpa [literal_cost] using
      List.length_filter_le (fun a : α => key.elim true (emit a)) (Finset.univ : Finset α).toList

lemma lookup_eval {α β : Type*} [Fintype α]
    (emit : α → β → Bool) (key : Option β) (x : Option α → Bool)
    (hx : x none = false) :
    (lookupBit emit key).eval (fun j => x ((Fintype.equivFin (Option α)).symm j)) = true ↔
      ∃ a, x (some a) = true ∧ key.elim true (emit a) = true := by
  classical
  unfold lookupBit
  dsimp only
  rw [foldF_any_eval _ _ _ (by simp [literal_eval, hx]), List.any_eq_true]
  simp only [List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hb⟩
    exact ⟨a, by simpa [literal_eval] using hb, ha⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨_, ⟨a, hb, rfl⟩, by simpa [literal_eval] using ha⟩

end PEqualNP.Outside.L_lib_2097_aux

namespace PEqualNP.Outside.L_lib_2097_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

noncomputable def keyFormula {α : Type*} {n : ℕ} [Fintype α] (A : α → Fin n → Bool)
    (hn : 0 < n) (a : α) : DMFormula (Fintype.card (Option (Fin n))) :=
  foldF true (literal none false) ((Finset.univ : Finset (α × α)).toList.map
    fun p => literal (some (sample hn A p)) (A a (sample hn A p)))

lemma keyFormula_cost {α : Type*} {n : ℕ} [Fintype α] (A : α → Fin n → Bool)
    (hn : 0 < n) (a : α) :
    cost (keyFormula A hn a) ≤ 2 * (Fintype.card α * Fintype.card α) + 1 := by
  unfold keyFormula
  refine (foldF_cost true _ _ 1 ?_).trans ?_
  · intro f hf
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf
    rw [literal_cost]
    cases A a (sample hn A p) <;> decide
  · simp [literal_cost, Fintype.card_prod]

lemma keyFormula_eval {α : Type*} {n : ℕ} [Fintype α] (A : α → Fin n → Bool)
    (hn : 0 < n) (a : α) (x : Fin n → Bool) :
    (keyFormula A hn a).eval (fun j => ((Fintype.equivFin (Option (Fin n))).symm j).elim false x) = true ↔
      keyAgrees hn A a x := by
  unfold keyFormula
  let xf : Option (Fin n) → Bool := fun o => o.elim false x
  change (foldF true (literal none false) _).eval
    (fun j => xf ((Fintype.equivFin (Option (Fin n))).symm j)) = true ↔ _
  have hz : (literal (none : Option (Fin n)) false).eval
      (fun j => xf ((Fintype.equivFin (Option (Fin n))).symm j)) = true :=
    (read_lit _ _ xf).mpr rfl
  rw [foldF_all_eval _ _ _ hz, List.all_map, List.all_eq_true]
  constructor
  · intro h p
    exact (read_lit _ _ xf).mp (h p (by simp))
  · intro h p _
    exact (read_lit _ _ xf).mpr (h p)

lemma build_lookup {α β : Type*} {n : ℕ} [Fintype α] [Fintype β]
    (A : α → Fin n → Bool) (hn : 0 < n) (emit : α → β → Bool) :
    ∃ gs : List Gate,
      gs.length ≤ 1 + (2 * (Fintype.card α * Fintype.card α) + 1) * Fintype.card α +
        Fintype.card α * (Fintype.card β + 1) ∧
      good n gs ∧ n < n + gs.length ∧ (∀ x : Fin n → Bool, wire gs (List.ofFn x) n = false) ∧
      ∃ out : Option β → ℕ, ∀ j, out j < n + gs.length ∧
        ∀ x : Fin n → Bool, wire gs (List.ofFn x) (out j) = true ↔
          ∃ c, keyAgrees hn A c x ∧ j.elim true (emit c) = true := by
  let pin : Option (Fin n) → ℕ := fun j => j.elim n Fin.val
  have hpin (j : Option (Fin n)) : pin j < n + [zeroGate].length := by
    cases j with
    | none => simp [pin]
    | some i => exact i.isLt.trans_le (Nat.le_add_right _ _)
  let costKeys := 2 * (Fintype.card α * Fintype.card α) + 1
  obtain ⟨e, he, Ge, w, hw⟩ := general_bank (keyFormula A hn) costKeys
    (fun a => keyFormula_cost A hn a) n [zeroGate] pin (zero_good n) hpin
  have hv (x : Fin n → Bool) (j : Option (Fin n)) :
      wire [zeroGate] (List.ofFn x) (pin j) = j.elim false x := by
    cases j with
    | none => exact zeroWire x
    | some j =>
      change wire ([] ++ [zeroGate]) (List.ofFn x) j.val = x j
      rw [wire_stable [] _ _ j.val (by simp)]
      exact input_wire x j
  have hkey (a : α) (x : Fin n → Bool) :
      wire ([zeroGate] ++ e) (List.ofFn x) (w a) = true ↔ keyAgrees hn A a x := by
    rw [(hw a).2 x]
    simp only [hv]
    exact keyFormula_eval A hn a x
  let flags : Option α → ℕ := fun j => j.elim n w
  have hf (j : Option α) : flags j < n + ([zeroGate] ++ e).length := by
    cases j with
    | none => simp [flags]
    | some a => exact (hw a).1
  obtain ⟨e', he', Ge', w', hw'⟩ := general_bank (lookupBit emit) (Fintype.card α)
    (lookup_cost emit) n ([zeroGate] ++ e) flags Ge hf
  have vz (x : Fin n → Bool) : wire ([zeroGate] ++ e) (List.ofFn x) n = false := by
    rw [wire_stable [zeroGate] e _ n (by simp), zeroWire]
  refine ⟨([zeroGate] ++ e) ++ e', ?_, Ge', by simp, ?_, w', ?_⟩
  · simp only [List.length_append, List.length_singleton, Fintype.card_option] at he' ⊢
    exact Nat.add_le_add (Nat.add_le_add_left he 1) he'
  · intro x
    rw [wire_stable ([zeroGate] ++ e) e' _ n (by simp), vz]
  · intro j
    refine ⟨(hw' j).1, fun x => ?_⟩
    rw [(hw' j).2 x]
    let vx : Option α → Bool := fun a => wire ([zeroGate] ++ e) (List.ofFn x) (flags a)
    rw [lookup_eval emit j vx (vz x)]
    simp only [vx, flags, Option.elim_some, hkey]

end PEqualNP.Outside.L_lib_2097_aux

namespace PEqualNP.Outside.L_lib_2097_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

noncomputable def muxF {α : Type*} [Fintype α] (z u v : α) :
    DMFormula (Fintype.card α) :=
  .or (.and (literal z true) (literal u true)) (.and (literal z false) (literal v true))

lemma muxF_cost {α : Type*} [Fintype α] (z u v : α) :
    cost (muxF z u v) = 4 := by simp [muxF, cost, literal_cost]

lemma muxF_eval {α : Type*} [Fintype α] (z u v : α) (x : α → Bool) :
    (muxF z u v).eval (fun j => x ((Fintype.equivFin α).symm j)) =
      if x z then x u else x v := by
  simp only [muxF, DMFormula.eval, literal_eval, ite_true, Bool.false_eq_true, ite_false]
  cases x z <;> simp

def routeAt (t a i : ℕ) (m b : ℕ → Bool) (hp : (pack (tagged t m b)).length ≤ a) :
    Fin (width t a i) :=
  ⟨bitCode (stageWord (tagged t m b) i),
    by simpa only [tagged_len] using stageCode_bound (tagged t m b) a i hp⟩

lemma routeAt_step (t a i : ℕ) (m b : ℕ → Bool) (hi : i < t)
    (hp : (pack (tagged t m b)).length ≤ a) :
    (if m i then (routeAt t a (i+1) m b hp).val
      else deleteBit i (routeAt t a (i+1) m b hp).val) =
      (routeAt t a i m b hp).val := by
  have hi' : i < (tagged t m b).length := by simpa only [tagged_len] using hi
  simpa only [routeAt, tagged_mask t m b hi'] using stageCode_step (tagged t m b) i hi'

lemma expand_tables {α σ : Type*} (n t a : ℕ) (ok : α → (Fin n → Bool) → Prop)
    (mask : α → ℕ → Bool) (row : σ → ℕ → Bool) (data : α → Bool → ℕ → Bool)
    (hrows : ∀ c r, (pack (tagged t (mask c) (row r))).length ≤ a)
    (gs : List Gate) (G : good n gs) (z : ℕ) (hz : z < n + gs.length)
    (mw : Fin t → ℕ) (hmw : ∀ j, mw j < n + gs.length)
    (mask_sem : ∀ c x, ok c x → ∀ j, wire gs (List.ofFn x) (mw j) = mask c j.val)
    (dw : Bool × Fin (width t a 0) → ℕ) (hdw : ∀ j, dw j < n + gs.length)
    (data_sem : ∀ c x, ok c x → ∀ j : Bool × Fin (width t a 0),
      wire gs (List.ofFn x) (dw j) = data c j.1 j.2.val) :
    ∀ i ≤ t, ∃ e : List Gate, e.length ≤ 8 * (∑ j ∈ Finset.range i, width t a (j+1)) ∧
      good n (gs ++ e) ∧ ∃ w : Bool × Fin (width t a i) → ℕ,
        (∀ j, w j < n + (gs ++ e).length) ∧
        ∀ c x, ok c x → ∀ b : Bool, ∀ r : σ,
          wire (gs ++ e) (List.ofFn x) (w (b, routeAt t a i (mask c) (row r) (hrows c r))) =
            data c b (routeAt t a 0 (mask c) (row r) (hrows c r)).val := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨[], by simp, by simpa using G, dw, by simpa using hdw,
      fun c x hc b r => by simpa using data_sem c x hc (b, routeAt t a 0 (mask c) (row r) (hrows c r))⟩
  | succ i ih =>
    intro hit
    have hi : i < t := by omega
    obtain ⟨e, he, Ge, w, hw, sem⟩ := ih (by omega)
    let β := Bool ⊕ (Bool × Fin (width t a i))
    let pins : β → ℕ := fun j => j.elim (fun b => if b then mw ⟨i,hi⟩ else z) w
    have hpins : ∀ j, pins j < n + (gs ++ e).length := by
      intro j
      rcases j with b | o
      · cases b
        · have := hz
          simp [pins]
          omega
        · have := hmw ⟨i,hi⟩
          simp [pins]
          omega
      · exact hw o
    let pick (b : Bool) (j : ℕ) : β :=
      if hj : j < width t a i then .inr (b,⟨j,hj⟩) else .inl false
    let F (j : Bool × Fin (width t a (i+1))) : DMFormula (Fintype.card β) :=
      muxF (.inl true) (pick j.1 j.2.val) (pick j.1 (deleteBit i j.2.val))
    obtain ⟨e', he', Ge', w', hw'⟩ := general_bank F 4 (by intro j; exact (muxF_cost _ _ _).le) n (gs ++ e) pins Ge hpins
    have he'' : e'.length ≤ 8 * width t a (i+1) := by
      simpa [Fintype.card_prod, ← Nat.mul_assoc] using he'
    refine ⟨e ++ e', ?_, by simpa [List.append_assoc] using Ge', w',
      fun j => by simpa [List.append_assoc] using (hw' j).1, ?_⟩
    · rw [List.length_append, Finset.sum_range_succ, Nat.mul_add]
      exact Nat.add_le_add he he''
    · intro c x hc b r
      let j := routeAt t a (i+1) (mask c) (row r) (hrows c r)
      let j0 := routeAt t a i (mask c) (row r) (hrows c r)
      have hj : (if mask c i then j.val else deleteBit i j.val) = j0.val :=
        routeAt_step t a i (mask c) (row r) hi (hrows c r)
      have hp : wire (gs ++ e) (List.ofFn x) (pins (.inl true)) = mask c i := by
        simp only [pins, Sum.elim_inl, ite_true]
        rw [wire_stable gs e _ _ (by simp only [List.length_ofFn]; exact hmw ⟨i,hi⟩)]
        exact mask_sem c x hc ⟨i,hi⟩
      have hchoice : (if mask c i then pick b j.val else pick b (deleteBit i j.val)) = .inr (b,j0) := by
        by_cases h : mask c i = true
        · simp only [h, ite_true] at hj ⊢
          rw [hj]
          simp [pick, j0.isLt]
        · simp only [h, Bool.false_eq_true, ite_false] at hj ⊢
          rw [hj]
          simp [pick, j0.isLt]
      change wire (gs ++ (e ++ e')) (List.ofFn x) (w' (b,j)) = _
      rw [← List.append_assoc, (hw' (b,j)).2 x]
      change (muxF (.inl true) (pick b j.val) (pick b (deleteBit i j.val))).eval
        (fun j => wire (gs ++ e) (List.ofFn x) (pins ((Fintype.equivFin β).symm j))) = _
      rw [muxF_eval _ _ _ (fun q : β => wire (gs ++ e) (List.ofFn x) (pins q)), hp]
      have hc' : (if mask c i then wire (gs ++ e) (List.ofFn x) (pins (pick b j.val))
          else wire (gs ++ e) (List.ofFn x) (pins (pick b (deleteBit i j.val)))) =
            wire (gs ++ e) (List.ofFn x) (pins (.inr (b,j0))) := by
        rw [← hchoice]
        cases mask c i <;> simp
      rw [hc']
      exact sem c x hc b r

end PEqualNP.Outside.L_lib_2097_aux

namespace PEqualNP.Outside.L_lib_2097_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

noncomputable def equalF {α : Type*} [Fintype α] (u v : α) :
    DMFormula (Fintype.card α) :=
  .or (.and (literal u true) (literal v true)) (.and (literal u false) (literal v false))

lemma equalF_cost {α : Type*} [Fintype α] (u v : α) :
    cost (equalF u v) = 5 := by simp [equalF, cost, literal_cost]

lemma equalF_eval {α : Type*} [Fintype α] (u v : α) (x : α → Bool) :
    (equalF u v).eval (fun j => x ((Fintype.equivFin α).symm j)) = true ↔ x u = x v := by
  simp only [equalF, DMFormula.eval, literal_eval, ite_true, Bool.false_eq_true, ite_false]
  cases x u <;> cases x v <;> decide

lemma foldF_all_with_base {m : ℕ} (z : DMFormula m) (L : List (DMFormula m)) (x : Fin m → Bool) :
    (foldF true z L).eval x = (z.eval x && L.all (fun f => f.eval x)) := by
  induction L with
  | nil => simp [foldF]
  | cons f L ih => simp [foldF, DMFormula.eval, ih, Bool.and_left_comm]

lemma sparse_recognizer {α σ : Type*} [Fintype α] (n t a : ℕ) (hn : 0 < n)
    (A : α → Fin n → Bool) (hinj : Function.Injective A)
    (axis : Fin n → Bool × σ) (mask : α → ℕ → Bool) (row : σ → ℕ → Bool)
    (data : α → Bool → ℕ → Bool)
    (hrows : ∀ c r, (pack (tagged t (mask c) (row r))).length ≤ a)
    (hA : ∀ c j, A c j =
      data c (axis j).1 (bitCode (pack (tagged t (mask c) (row (axis j).2))))) :
    ∃ gs : List Gate, ∃ out : ℕ, good n gs ∧ out < n + gs.length ∧
      gs.length ≤ 1 + (2 * (Fintype.card α * Fintype.card α) + 1) * Fintype.card α +
        Fintype.card α * (t + 2 * width t a 0 + 1) + 8 * (a + 2) * 2^t + 6*n ∧
      ∀ x : Fin n → Bool, wire gs (List.ofFn x) out = true ↔ ∃ c, A c = x := by
  classical
  let β := Fin t ⊕ (Bool × Fin (width t a 0))
  let emit (c : α) (u : β) : Bool :=
    u.elim (fun j => mask c j.val) (fun j => data c j.1 j.2.val)
  obtain ⟨gs, hs, G, hz, zsem, w, hw⟩ := build_lookup A hn emit
  let dw (j : Bool × Fin (width t a 0)) := w (some (Sum.inr j))
  let mw (j : Fin t) := w (some (Sum.inl j))
  have selected (c : α) (x : Fin n → Bool) (hc : keyAgrees hn A c x) (j : β) :
      wire gs (List.ofFn x) (w (some j)) = emit c j := by
    apply Bool.eq_iff_iff.mpr
    rw [(hw (some j)).2 x]
    constructor
    · rintro ⟨d, hd, he⟩
      have hcd := match_unique hinj hc hd
      simpa [← hcd] using he
    · exact fun he => ⟨c, hc, he⟩
  obtain ⟨e, he, Ge, R, hR, RS⟩ := expand_tables n t a (keyAgrees hn A) mask row data hrows gs G n hz
    mw (fun j => (hw (some (Sum.inl j))).1) (fun c x hc j => selected c x hc (Sum.inl j))
    dw (fun j => (hw (some (Sum.inr j))).1) (fun c x hc j => selected c x hc (Sum.inr j))
    t le_rfl
  let addr (r : σ) : Fin (width t a t) :=
    ⟨bitCode (List.ofFn (fun i : Fin t => row r i.val)), by
      simpa [width, Nat.min_eq_left (Nat.le_add_left t a)] using
        (bitCode_bound (List.ofFn (fun i : Fin t => row r i.val)))⟩
  have ha (c : α) (r : σ) : routeAt t a t (mask c) (row r) (hrows c r) = addr r := by
    apply Fin.ext
    simp only [routeAt, addr]
    have ht := stageWord_end (tagged t (mask c) (row r))
    rw [tagged_len] at ht
    rw [ht, tagged_values]
  let expected (j : Fin n) : ℕ := R ((axis j).1, addr (axis j).2)
  have exp_value (c : α) (x : Fin n → Bool) (hc : keyAgrees hn A c x) (j : Fin n) :
      wire (gs ++ e) (List.ofFn x) (expected j) = A c j := by
    rw [hA c j]
    have h := RS c x hc (axis j).1 (axis j).2
    rw [ha c (axis j).2] at h
    simpa only [expected, routeAt, stageWord_start] using h
  let vars := Fin n ⊕ Option (Fin n)
  let pins (u : vars) : ℕ := u.elim Fin.val (fun j => j.elim (w none) expected)
  have pins_bound (u : vars) : pins u < n + (gs ++ e).length := by
    rcases u with i | j
    · exact i.isLt.trans_le (Nat.le_add_right _ _)
    · cases j with
      | none =>
        have := (hw none).1
        simp [pins]
        omega
      | some j => exact hR _
  let fflags : DMFormula (Fintype.card vars) := literal (Sum.inr none) true
  let tests : List (DMFormula (Fintype.card vars)) :=
    List.ofFn (fun j : Fin n => equalF (Sum.inl j) (Sum.inr (some j)))
  let F := foldF true fflags tests
  have hF : cost F ≤ 6*n := by
    unfold F
    have hc := foldF_cost true fflags tests 5 (by
      intro f hf
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hf
      rw [equalF_cost])
    simpa [fflags, tests, literal_cost] using hc
  obtain ⟨e', he', Ge', out, hout, hv⟩ := build_formula F n (gs ++ e)
    (fun j => pins ((Fintype.equivFin vars).symm j)) Ge
    (fun j => pins_bound _)
  have hecap : e.length ≤ 8 * (a+2) * 2^t := by
    exact he.trans (by have := Nat.mul_le_mul_left 8 (widths_bound t a); simpa [Nat.mul_assoc] using this)
  have hsg : gs.length ≤ 1 + (2 * (Fintype.card α * Fintype.card α) + 1) * Fintype.card α +
        Fintype.card α * (t + 2 * width t a 0 + 1) := by
    simpa [β, Fintype.card_sum, Fintype.card_prod] using hs
  refine ⟨(gs ++ e) ++ e', out, Ge', hout, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro x
    let vx (j : vars) := wire (gs ++ e) (List.ofFn x) (pins j)
    have heval := hv (List.ofFn x) (by simp)
    change wire ((gs ++ e) ++ e') (List.ofFn x) out =
      F.eval (fun j => vx ((Fintype.equivFin vars).symm j)) at heval
    rw [heval]
    unfold F
    rw [foldF_all_with_base, Bool.and_eq_true_iff]
    have hf0 : fflags.eval (fun j => vx ((Fintype.equivFin vars).symm j)) = true ↔
        ∃ c, keyAgrees hn A c x := by
      rw [show fflags.eval (fun j => vx ((Fintype.equivFin vars).symm j)) = vx (Sum.inr none) from
        literal_eval (Sum.inr none) true vx]
      change wire (gs ++ e) (List.ofFn x) (w none) = true ↔ _
      rw [wire_stable gs e _ _ (by simp only [List.length_ofFn]; exact (hw none).1)]
      simpa using (hw none).2 x
    have hxval (i : Fin n) : vx (.inl i) = x i := by
      change wire ([] ++ ((gs ++ e))) (List.ofFn x) i.val = x i
      rw [wire_stable [] _ _ i.val (by simp)]
      exact input_wire x i
    have houtvals (c : α) (hc : keyAgrees hn A c x) :
        tests.all (fun f => f.eval (fun j => vx ((Fintype.equivFin vars).symm j))) = true ↔ A c = x := by
      rw [List.all_eq_true]
      constructor
      · intro h
        funext i
        have hh := h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
        have hxy := (equalF_eval (.inl i) (.inr (some i)) vx).mp hh
        exact (exp_value c x hc i).symm.trans (hxy.symm.trans (hxval i))
      · intro hh f hf
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
        rw [equalF_eval, hxval, show vx (.inr (some i)) = A c i from exp_value c x hc i, hh]
    rw [hf0]
    constructor
    · rintro ⟨⟨c,hc⟩, hy⟩
      exact ⟨c, (houtvals c hc).mp hy⟩
    · rintro ⟨c,hc⟩
      have hm : keyAgrees hn A c x := fun j => (congrFun hc _).symm
      exact ⟨⟨c,hm⟩, (houtvals c hm).mpr hc⟩

end PEqualNP.Outside.L_lib_2097_aux

namespace PEqualNP.Outside.L_lib_2097_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)

lemma unpack_size {t s : ℕ} (c : ProgramCode t s) : (unpackProgram c).size ≤ s := by
  simp [unpackProgram, Circuit.size]

lemma unpack_fan {t s : ℕ} (c : ProgramCode t s) : FanInTwo (unpackProgram c) := by
  intro g hg
  have hm := List.mem_of_mem_take hg
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
  subst g
  constructor
  · change unpackOp (c.2.1 i).1 ∈ _
    unfold unpackOp
    split_ifs <;> simp
  · unfold unpackGate
    split_ifs <;> simp

def validCode {t s : ℕ} (c : ProgramCode t s) : Prop :=
  ReadsBack (t+2) (unpackProgram c) ∧
  c.2.2.1.val < t+2+(unpackProgram c).size ∧ c.2.2.2.val < t+2+(unpackProgram c).size

def outputAt {t s : ℕ} (c : ProgramCode t s) (b : Bool) (inp : ℕ → Bool) : Bool :=
  ((unpackProgram c).wires (input t inp)).getD (if b then c.2.2.2.val else c.2.2.1.val) false

def rowBits {k : ℕ} (r : Fin k) : ℕ → Bool := r.val.testBit

def codeTable {t s : ℕ} (k : ℕ) (c : ProgramCode t s) : Fin (k+k) → Bool :=
  Fin.addCases (fun r : Fin k => outputAt c false (rowBits r))
    (fun r : Fin k => outputAt c true (rowBits r))

def sideRow {k : ℕ} : Fin (k+k) → Bool × Fin k :=
  Fin.addCases (fun r => (false,r)) (fun r => (true,r))

lemma codeTable_at {t s k : ℕ} (c : ProgramCode t s) (j : Fin (k+k)) :
    codeTable k c j = outputAt c (sideRow j).1 (rowBits (sideRow j).2) := by
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp only [codeTable, sideRow, Fin.addCases_left]
  · intro i
    simp only [codeTable, sideRow, Fin.addCases_right]

def Joined (t k s : ℕ) (x y : Fin k → Bool) : Prop :=
  ∃ C : Circuit, FanInTwo C ∧ ReadsBack (t+2) C ∧ C.size ≤ s ∧
    ∃ p q : Fin (t+2+C.size), ∀ r : Fin k,
      let w := C.wires (input t (rowBits r))
      w.getD p.val false = x r ∧ w.getD q.val false = y r

lemma joined_code (t k s : ℕ) (x y : Fin k → Bool) :
    Joined t k s x y ↔ ∃ c : ProgramCode t s, validCode c ∧ codeTable k c = Fin.addCases x y := by
  constructor
  · rintro ⟨C, hfan, hread, hs, p, q, heval⟩
    obtain ⟨c, hg, hp, hq⟩ := unpackProgram_covers t s C p q hfan hread hs
    have hsize : (unpackProgram c).size = C.size := congrArg List.length hg
    have hw (r : Fin k) : (unpackProgram c).wires (input t (rowBits r)) =
        C.wires (input t (rowBits r)) := by simp only [Circuit.wires, hg]
    refine ⟨c, ⟨?_, by simpa only [hsize, hp] using p.isLt, by simpa only [hsize, hq] using q.isLt⟩, ?_⟩
    · simpa only [ReadsBack, gateAt, hg] using hread
    · funext j
      refine Fin.addCases ?_ ?_ j
      · intro r
        simpa only [codeTable, Fin.addCases_left, outputAt, Bool.false_eq_true, ite_false, hw, hp] using (heval r).1
      · intro r
        simpa only [codeTable, Fin.addCases_right, outputAt, ite_true, hw, hq] using (heval r).2
  · rintro ⟨c, hc, hEq⟩
    refine ⟨unpackProgram c, unpack_fan c, hc.1, unpack_size c,
      ⟨c.2.2.1.val, hc.2.1⟩, ⟨c.2.2.2.val, hc.2.2⟩, fun r => ⟨?_, ?_⟩⟩
    · simpa only [codeTable, Fin.addCases_left, outputAt, Bool.false_eq_true, ite_false] using congrFun hEq (r.castAdd k)
    · simpa only [codeTable, Fin.addCases_right, outputAt, ite_true] using congrFun hEq (r.natAdd k)

lemma pair_input {k : ℕ} (x y : Fin k → Bool) :
    List.ofFn (Fin.addCases x y) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add]
  congr 1
  · congr 1
    funext i
    change Fin.addCases x y (i.castAdd k) = x i
    simp
  · simp only [Fin.addCases_right]

lemma support_lt (t : ℕ) (C : Circuit) (p q : ℕ) :
    ∀ i ∈ support t C p q, i < t := by
  intro i hi
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2

lemma total_budget (t k s h N : ℕ)
    (ht : 0 < t) (hk : 2^(t-1) < k) (hh : 1 ≤ h)
    (hbig : t+2 < 2^h) (hs : 16*(s+2)*h ≤ t) (hN : N ≤ 2^(4*(s+2)*h)) :
    1 + (2*(N*N)+1)*N + N*(t + 2*width t (2*s+2) 0 + 1) +
      8 * (2*s+4) * 2^t + 6*(k+k) ≤ 100*(s+2)*k := by
  let E := 4*(s+2)*h
  let B := 2^E
  have hhE : h ≤ E := by
    dsimp [E]
    nlinarith
  have haE : 2*s+2 ≤ E := by
    have hb := Nat.mul_le_mul_left (s+2) hh
    dsimp [E]
    nlinarith
  have hEt : E ≤ t := by dsimp [E]; nlinarith
  have hEEt : E+E ≤ t := by dsimp [E]; nlinarith
  have hEEEt : E+E+E ≤ t := by dsimp [E]; nlinarith
  have hTB : t ≤ B := (Nat.le_of_lt (show t < 2^h by omega)).trans
    (Nat.pow_le_pow_right (by decide) hhE)
  have hWB : width t (2*s+2) 0 ≤ B := by
    apply Nat.pow_le_pow_right (by decide)
    exact (min_le_right _ _).trans (by simpa using haE)
  have hBt : B ≤ 2^t := Nat.pow_le_pow_right (by decide) hEt
  have hB2 : B*B ≤ 2^t := by
    dsimp [B]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hEEt
  have hB3 : B*B*B ≤ 2^t := by
    dsimp [B]
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hEEEt
  have hN' : N ≤ B := hN
  have hWn := (Nat.mul_le_mul hN' hWB).trans hB2
  have htn := (Nat.mul_le_mul hN' hTB).trans hB2
  have hnn := (Nat.mul_le_mul (Nat.mul_le_mul hN' hN') hN').trans hB3
  have hnt := hN'.trans hBt
  have h1 : 1 ≤ 2^t := Nat.one_le_two_pow
  have hscale : 2^t ≤ 2*k := by
    have htwice : 2^t = 2^(t-1)*2 := by
      conv_lhs => rw [show t = (t-1)+1 by omega]
      rw [pow_succ]
    omega
  have hk' : 0 < k := by omega
  calc
    _ ≤ (8 + 8*(2*s+4)) * 2^t + 6*(k+k) := by nlinarith
    _ ≤ (8 + 8*(2*s+4)) * (2*k) + 6*(k+k) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hscale) _
    _ ≤ _ := by nlinarith

end PEqualNP.Outside.L_lib_2097_aux

open PEqualNP.Outside.L_lib_2097_aux

set_option maxHeartbeats 3000000 in
theorem PEqualNP.Outside.L_lib_2097 :
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ t k s : Nat, 0 < t → 2^(t-1) < k → k ≤ 2^t →
    16*(s+2)*(Nat.log2 (t+2)+1) ≤ t →
    let raw := fun r : Fin k => List.ofFn (fun i : Fin t => r.val.testBit i.val) ++ [false,true]
    let joined := fun (x y : Fin k → Bool) =>
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧ C.size ≤ s ∧
        ∃ p q : Fin (t+2+C.size), ∀ r : Fin k,
          let w := C.wires (raw r)
          w.getD p.val false = x r ∧ w.getD q.val false = y r
    ∃ T : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo T ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k) T ∧ T.output < 2*k+T.size ∧
      T.size ≤ 100*(s+2)*k ∧ ∀ x y : Fin k → Bool,
        T.eval (List.ofFn x ++ List.ofFn y) = decide (joined x y) := by
  classical
  intro t k s ht hk hkt hbudget
  change ∃ T : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo T ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k) T ∧ T.output < 2*k+T.size ∧
    T.size ≤ 100*(s+2)*k ∧ ∀ x y : Fin k → Bool,
      T.eval (List.ofFn x ++ List.ofFn y) = decide (Joined t k s x y)
  let valid := (Finset.univ : Finset (ProgramCode t s)).filter validCode
  let tables := valid.image (codeTable k)
  let α := {f // f ∈ tables}
  let A (c : α) : Fin (k+k) → Bool := c.val
  have hAinj : Function.Injective A := fun _ _ h => Subtype.ext h
  have enc (c : α) : ∃ p : ProgramCode t s, validCode p ∧ codeTable k p = c.val := by
    obtain ⟨p, hp, htab⟩ := Finset.mem_image.mp c.property
    exact ⟨p, (Finset.mem_filter.mp hp).2, htab⟩
  let code (c : α) := Classical.choose (enc c)
  have henc (c : α) : codeTable k (code c) = c.val := (Classical.choose_spec (enc c)).2
  let a := 2*s+2
  let S (c : α) := support t (unpackProgram (code c)) (code c).2.2.1.val (code c).2.2.2.val
  let data (c : α) (b : Bool) (i : ℕ) := payload t (S c) (outputAt (code c) b) i
  have hrows (c : α) (r : Fin k) : (pack (tagged t (supportMask (S c)) (rowBits r))).length ≤ a := by
    apply (pack_support_bound _ _ _).trans
    apply (support_size _ _ _ _ (unpack_fan (code c))).trans
    have hs := unpack_size (code c)
    dsimp [a]
    omega
  have htable (c : α) (j : Fin (k+k)) :
      A c j = data c (sideRow j).1 (bitCode (pack (tagged t (supportMask (S c)) (rowBits (sideRow j).2)))) := by
    change c.val j = _
    rw [← henc c, codeTable_at]
    symm
    exact payload_ok t (S c) (outputAt (code c) (sideRow j).1) (support_lt _ _ _ _)
      (fun b d hd => by
        have h := support_correct t (unpackProgram (code c)) _ _ hd
        cases (sideRow j).1
        · exact h.1
        · exact h.2) _
  obtain ⟨gs, out, G, hout, hcap, heval⟩ :=
    sparse_recognizer (k+k) t a (by have hkp := (Nat.zero_le _).trans_lt hk; omega) A hAinj sideRow
      (fun c => supportMask (S c)) (@rowBits k) data hrows htable
  let h := Nat.log2 (t+2)+1
  have hpos : 1 ≤ h := by dsimp [h]; omega
  have htlog : t+2 < 2^h := Nat.lt_log2_self
  have hst : s+2 ≤ t := by
    have hb := Nat.mul_le_mul_left (s+2) hpos
    change 16*(s+2)*h ≤ t at hbudget
    nlinarith
  have hgt : 3 ≤ h := by
    by_contra hh
    have hp : 2^h ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    have hb := Nat.mul_le_mul_left (s+2) hpos
    change 16*(s+2)*h ≤ t at hbudget
    nlinarith
  have hu : t+2+s ≤ 2^(h+1) := by rw [pow_succ]; omega
  have hN : Fintype.card α ≤ 2^(4*(s+2)*h) := calc
    _ = tables.card := Fintype.card_coe _
    _ ≤ valid.card := Finset.card_image_le
    _ ≤ Fintype.card (ProgramCode t s) := Finset.card_le_univ _
    _ ≤ _ := program_count t s h hu (by omega) hgt
  refine ⟨⟨gs,out⟩, G.1, by simpa only [two_mul, PEqualNP.MetaComplexity.NestedCover.ReadsBack,
      PEqualNP.MetaComplexity.NestedCover.gateAt] using G.2,
    by simpa only [two_mul, PEqualNP.CircuitLowerBounds.Circuit.size] using hout, ?_, ?_⟩
  · apply hcap.trans
    simpa [a, Nat.add_assoc] using total_budget t k s h (Fintype.card α) ht hk hpos htlog hbudget hN
  · intro x y
    rw [← pair_input x y]
    apply Bool.eq_iff_iff.mpr
    change wire gs (List.ofFn (Fin.addCases x y)) out = true ↔ decide (Joined t k s x y) = true
    rw [heval, decide_eq_true_eq, joined_code]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨code c, (Classical.choose_spec (enc c)).1, (henc c).trans hc⟩
    · rintro ⟨c, hc, heq⟩
      let q : α := ⟨codeTable k c, Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩⟩
      exact ⟨q, heq⟩
