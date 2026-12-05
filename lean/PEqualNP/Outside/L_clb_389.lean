import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_389

open PEqualNP.ComparatorBank

def step (vals : List Bool) (g : Gate) : List Bool := vals ++ [gateVal vals g]

theorem foldl_length (G : List Gate) : ∀ vals : List Bool,
    (G.foldl step vals).length = vals.length + G.length := by
  induction G with
  | nil => intro vals; simp
  | cons g G ih => intro vals; rw [List.foldl_cons, ih]; simp [step]; omega

theorem foldl_prefix (G : List Gate) : ∀ (vals : List Bool) (w : Nat), w < vals.length →
    (G.foldl step vals).getD w false = vals.getD w false := by
  induction G with
  | nil => intro vals w _; rfl
  | cons g G ih =>
    intro vals w hw
    simp only [List.foldl_cons]
    rw [ih _ w (by simp [step]; omega)]
    simp only [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

theorem wireVals_eq {n : Nat} (B : List ((Fin n → Bool) → Bool)) (G : List Gate) (x : Fin n → Bool) :
    wireVals B G x = G.foldl step (B.map (fun f => f x)) := rfl

theorem wireVals_length {n : Nat} (B : List ((Fin n → Bool) → Bool)) (G : List Gate)
    (x : Fin n → Bool) : (wireVals B G x).length = B.length + G.length := by
  rw [wireVals_eq, foldl_length]; simp

theorem eval_append {n : Nat} (B : List ((Fin n → Bool) → Bool)) (G G' : List Gate)
    (x : Fin n → Bool) (w : Nat) (hw : w < B.length + G.length) :
    evalWire B (G ++ G') x w = evalWire B G x w := by
  unfold evalWire
  rw [wireVals_eq, List.foldl_append, ← wireVals_eq]
  exact foldl_prefix G' _ w (by rw [wireVals_length]; exact hw)

theorem eval_last {n : Nat} (B : List ((Fin n → Bool) → Bool)) (G : List Gate) (g : Gate)
    (x : Fin n → Bool) :
    evalWire B (G ++ [g]) x (B.length + G.length) = gateVal (wireVals B G x) g := by
  unfold evalWire
  rw [wireVals_eq, List.foldl_append, ← wireVals_eq]
  simp only [List.foldl_cons, List.foldl_nil, step, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [wireVals_length])]
  simp [wireVals_length]

theorem eval_base {n : Nat} (B : List ((Fin n → Bool) → Bool)) (G : List Gate)
    (x : Fin n → Bool) (w : Nat) (f : (Fin n → Bool) → Bool) (h : B[w]? = some f) :
    evalWire B G x w = f x := by
  have hw : w < B.length := by
    rcases List.getElem?_eq_some_iff.mp h with ⟨hw, _⟩; exact hw
  unfold evalWire
  rw [wireVals_eq, foldl_prefix G _ w (by simpa using hw)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, h]

theorem fm_pair {β : Type} : ∀ (m : Nat) (F G : Fin m → β) (t : Nat) (ht : t < m),
    ((List.finRange m).flatMap (fun s => [F s, G s]))[2 * t]? = some (F ⟨t, ht⟩) ∧
    ((List.finRange m).flatMap (fun s => [F s, G s]))[2 * t + 1]? = some (G ⟨t, ht⟩)
  | 0, _, _, t, ht => absurd ht (Nat.not_lt_zero _)
  | m + 1, F, G, t, ht => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    cases t with
    | zero => simp
    | succ t =>
      have ih := fm_pair m (fun s => F s.succ) (fun s => G s.succ) t (by omega)
      have e1 : 2 * (t + 1) = 2 * t + 1 + 1 := by ring
      rw [e1]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
      exact ih

theorem bank_length {n : Nat} (N : Network n) : (bank N).length = n + 2 * N.length := by
  unfold bank
  rw [List.length_append, List.length_map, List.length_finRange, List.length_flatMap]
  simp [compOut, List.map_const', List.sum_replicate]
  ring

theorem bank_raw {n : Nat} (N : Network n) (l : Fin n) :
    (bank N)[l.val]? = some (fun x => x l) := by
  unfold bank
  rw [List.getElem?_append_left (by simp)]
  simp

theorem bank_comp {n : Nat} (N : Network n) (t : Nat) (ht : t < N.length) :
    (bank N)[n + 2 * t]? =
        some (fun x => run (N.take t) x N[t].1 && run (N.take t) x N[t].2) ∧
    (bank N)[n + 2 * t + 1]? =
        some (fun x => run (N.take t) x N[t].1 || run (N.take t) x N[t].2) := by
  unfold bank
  have hm : ((List.finRange n).map (fun i x => x i) : List ((Fin n → Bool) → Bool)).length = n := by simp
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hm]
  have e1 : n + 2 * t - n = 2 * t := by omega
  have e2 : n + 2 * t + 1 - n = 2 * t + 1 := by omega
  rw [e1, e2]
  exact fm_pair N.length (fun s => fun x => run (N.take s.val) x N[s].1 && run (N.take s.val) x N[s].2)
    (fun s => fun x => run (N.take s.val) x N[s].1 || run (N.take s.val) x N[s].2) t ht

theorem run_take_succ {n : Nat} (N : Network n) (t : Nat) (ht : t < N.length) (x : Fin n → Bool) :
    run (N.take (t + 1)) x = applyComp (run (N.take t) x) N[t] := by
  unfold run
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.foldl_append]
  rfl

theorem applyComp_same {n : Nat} (v : Fin n → Bool) (c : Fin n × Fin n) (h : c.1 = c.2) :
    applyComp v c = v := by
  funext l
  unfold applyComp
  by_cases h1 : l = c.1
  · subst h1; simp [← h]
  · by_cases h2 : l = c.2
    · exact absurd (h2.trans h.symm) h1
    · simp [h1, h2]

theorem applyComp_fst {n : Nat} (v : Fin n → Bool) (c : Fin n × Fin n) :
    applyComp v c c.1 = (v c.1 && v c.2) := by
  unfold applyComp; simp

theorem applyComp_snd {n : Nat} (v : Fin n → Bool) (c : Fin n × Fin n) (h : c.1 ≠ c.2) :
    applyComp v c c.2 = (v c.1 || v c.2) := by
  unfold applyComp; simp [Ne.symm h]

theorem applyComp_other {n : Nat} (v : Fin n → Bool) (c : Fin n × Fin n) (l : Fin n)
    (h1 : l ≠ c.1) (h2 : l ≠ c.2) : applyComp v c l = v l := by
  unfold applyComp; simp [h1, h2]

def lw {n : Nat} (N : Network n) : Nat → Fin n → Nat
  | 0, l => l.val
  | t + 1, l => if h : t < N.length then
      (if l = N[t].1 then n + 2 * t else if l = N[t].2 then n + 2 * t + 1 else lw N t l)
    else lw N t l

theorem lw_spec {n : Nat} (N : Network n) : ∀ t, t ≤ N.length → ∀ (l : Fin n),
    lw N t l < n + 2 * N.length ∧
    ∀ (G : List Gate) (x : Fin n → Bool), evalWire (bank N) G x (lw N t l) = run (N.take t) x l := by
  intro t
  induction t with
  | zero =>
    intro _ l
    refine ⟨by simp [lw]; omega, fun G x => ?_⟩
    simp only [lw]
    rw [eval_base (bank N) G x l.val _ (bank_raw N l)]
    simp [run]
  | succ t ih =>
    intro ht l
    have htl : t < N.length := by omega
    obtain ⟨hb, he⟩ := ih (by omega) l
    obtain ⟨hand, hor⟩ := bank_comp N t htl
    simp only [lw, dif_pos htl]
    by_cases h1 : l = N[t].1
    · rw [if_pos h1]
      refine ⟨by omega, fun G x => ?_⟩
      rw [eval_base _ G x _ _ hand, run_take_succ N t htl, h1, applyComp_fst]
    · rw [if_neg h1]
      by_cases h2 : l = N[t].2
      · rw [if_pos h2]
        refine ⟨by omega, fun G x => ?_⟩
        have hne : N[t].1 ≠ N[t].2 := fun h => h1 (h2.trans h.symm)
        rw [eval_base _ G x _ _ hor, run_take_succ N t htl, h2, applyComp_snd _ _ hne]
      · rw [if_neg h2]
        refine ⟨hb, fun G x => ?_⟩
        rw [he G x, run_take_succ N t htl, applyComp_other _ _ _ h1 h2]

def ones {n : Nat} (v : Fin n → Bool) : Nat := (Finset.univ.filter (fun j => v j = true)).card

theorem ones_applyComp {n : Nat} (v : Fin n → Bool) (c : Fin n × Fin n) :
    ones (applyComp v c) = ones v := by
  by_cases h : c.1 = c.2
  · rw [applyComp_same v c h]
  · unfold ones
    rw [Finset.card_filter, Finset.card_filter]
    have ha : c.1 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hb : c.2 ∈ (Finset.univ : Finset (Fin n)).erase c.1 :=
      Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb,
      ← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb]
    have hrest : ∑ j ∈ ((Finset.univ : Finset (Fin n)).erase c.1).erase c.2,
        (if applyComp v c j = true then 1 else 0) =
        ∑ j ∈ ((Finset.univ : Finset (Fin n)).erase c.1).erase c.2, (if v j = true then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj2 : j ≠ c.2 := (Finset.mem_erase.mp hj).1
      have hj1 : j ≠ c.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rw [applyComp_other v c j hj1 hj2]
    rw [hrest, applyComp_fst, applyComp_snd v c h]
    cases v c.1 <;> cases v c.2 <;> simp <;> omega

theorem ones_foldl {n : Nat} (L : List (Fin n × Fin n)) : ∀ v : Fin n → Bool,
    ones (L.foldl applyComp v) = ones v := by
  induction L with
  | nil => intro v; rfl
  | cons c L ih => intro v; rw [List.foldl_cons, ih, ones_applyComp]

theorem sorted_slice {n : Nat} (N : Network n) (hN : Sorts N) (k : Nat) (x : Fin n → Bool)
    (hx : ones x = k) (l : Fin n) : run N x l = decide (n - k ≤ l.val) := by
  set y := run N x with hy
  have hk : ones y = k := by rw [hy]; unfold run; rw [ones_foldl]; exact hx
  have mono : ∀ a b : Fin n, a ≤ b → y a = true → y b = true := by
    intro a b hab ha
    have := hN x a b hab
    rw [← hy] at this
    rw [ha] at this
    revert this; cases y b <;> simp
  by_cases hl : n - k ≤ l.val
  · rw [decide_eq_true hl]
    by_contra hf
    have hf' : y l = false := by simpa using hf
    have sub : Finset.univ.filter (fun j => y j = true) ⊆ Finset.Ioi l := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Ioi]
      by_contra hjl
      push_neg at hjl
      have := mono j l hjl hj.2
      rw [hf'] at this; exact absurd this (by simp)
    have := Finset.card_le_card sub
    rw [Fin.card_Ioi] at this
    unfold ones at hk
    omega
  · rw [decide_eq_false hl]
    by_contra ht
    have ht' : y l = true := by simpa using ht
    have sub : Finset.Ici l ⊆ Finset.univ.filter (fun j => y j = true) := by
      intro j hj
      rw [Finset.mem_Ici] at hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, mono l j hj ht'⟩
    have := Finset.card_le_card sub
    rw [Fin.card_Ici] at this
    unfold ones at hk
    omega

theorem wf_snoc {n : Nat} (B : List ((Fin n → Bool) → Bool)) (G : List Gate) (g : Gate)
    (hG : WellFormed B G) (ha : g.a < B.length + G.length) (hb : g.b < B.length + G.length) :
    WellFormed B (G ++ [g]) := by
  intro i
  have hil : i.val < G.length + 1 := by have := i.isLt; simpa using this
  by_cases hi : i.val < G.length
  · have h := hG ⟨i.val, hi⟩
    simp only [Fin.getElem_fin] at h ⊢
    rw [List.getElem_append_left hi]
    exact h
  · have hi' : i.val = G.length := by omega
    simp only [Fin.getElem_fin]
    rw [List.getElem_append_right (by omega)]
    simp only [hi', Nat.sub_self, List.getElem_cons_zero]
    exact ⟨ha, hb⟩

theorem block4 {n : Nat} (B : List ((Fin n → Bool) → Bool)) (G : List Gate) (x : Fin n → Bool)
    (p q r s : Nat) (hp : p < B.length + G.length) (hq : q < B.length + G.length)
    (hr : r < B.length + G.length) (hs : s < B.length + G.length) :
    evalWire B (G ++ [⟨Op.and, p, r⟩, ⟨Op.or, q, B.length + G.length⟩, ⟨Op.and, p, s⟩,
        ⟨Op.or, q, B.length + G.length + 2⟩]) x (B.length + G.length + 1) =
      (evalWire B G x q || (evalWire B G x p && evalWire B G x r)) ∧
    evalWire B (G ++ [⟨Op.and, p, r⟩, ⟨Op.or, q, B.length + G.length⟩, ⟨Op.and, p, s⟩,
        ⟨Op.or, q, B.length + G.length + 2⟩]) x (B.length + G.length + 3) =
      (evalWire B G x q || (evalWire B G x p && evalWire B G x s)) := by
  set L := B.length + G.length with hL
  set g1 : Gate := ⟨Op.and, p, r⟩
  set g2 : Gate := ⟨Op.or, q, L⟩
  set g3 : Gate := ⟨Op.and, p, s⟩
  set g4 : Gate := ⟨Op.or, q, L + 2⟩
  have e : G ++ [g1, g2, g3, g4] = (((G ++ [g1]) ++ [g2]) ++ [g3]) ++ [g4] := by simp
  rw [e]
  have l1 : B.length + (G ++ [g1]).length = L + 1 := by simp; omega
  have l2 : B.length + (G ++ [g1] ++ [g2]).length = L + 2 := by simp; omega
  have l3 : B.length + (G ++ [g1] ++ [g2] ++ [g3]).length = L + 3 := by simp; omega

  have w1 : evalWire B (G ++ [g1]) x L = (evalWire B G x p && evalWire B G x r) := by
    rw [hL, eval_last]; rfl

  have w2 : evalWire B (G ++ [g1] ++ [g2]) x (L + 1) =
      (evalWire B G x q || (evalWire B G x p && evalWire B G x r)) := by
    rw [← l1, eval_last]
    show (evalWire B (G ++ [g1]) x q || evalWire B (G ++ [g1]) x L) = _
    rw [eval_append B G [g1] x q hq, w1]

  have w3 : evalWire B (G ++ [g1] ++ [g2] ++ [g3]) x (L + 2) =
      (evalWire B G x p && evalWire B G x s) := by
    rw [← l2, eval_last]
    show (evalWire B (G ++ [g1] ++ [g2]) x p && evalWire B (G ++ [g1] ++ [g2]) x s) = _
    rw [List.append_assoc, eval_append B G _ x p hp, eval_append B G _ x s hs]

  have w4 : evalWire B (G ++ [g1] ++ [g2] ++ [g3] ++ [g4]) x (L + 3) =
      (evalWire B G x q || (evalWire B G x p && evalWire B G x s)) := by
    rw [← l3, eval_last]
    show (evalWire B (G ++ [g1] ++ [g2] ++ [g3]) x q ||
      evalWire B (G ++ [g1] ++ [g2] ++ [g3]) x (L + 2)) = _
    rw [w3, List.append_assoc, List.append_assoc, eval_append B G _ x q hq]
  refine ⟨?_, w4⟩
  rw [List.append_assoc, eval_append B (G ++ [g1] ++ [g2]) _ x (L + 1) (by rw [l2]; omega), w2]

theorem main_ind {n : Nat} (N : Network n) (hN : Sorts N) (k : Nat) (hk1 : 1 ≤ k)
    (hkn : k + 1 ≤ n) : ∀ d t, t + d = N.length → ∃ (G : List Gate) (neg : Fin n → Nat),
      WellFormed (bank N) G ∧ Positive G ∧ G.length ≤ 4 * d ∧
      (∀ l, neg l < (bank N).length + G.length) ∧
      ∀ x : Fin n → Bool, ones x = k → ∀ l,
        evalWire (bank N) G x (neg l) = !(run (N.take t) x l) := by
  intro d
  induction d with
  | zero =>
    intro t ht
    have htN : t = N.length := by omega
    subst htN
    refine ⟨[], fun l => lw N N.length (if l.val < n - k then ⟨n - 1, by omega⟩ else ⟨0, by omega⟩),
      ?_, ?_, by simp, ?_, ?_⟩
    · intro g; exact absurd g.isLt (by simp)
    · intro g hg; simp at hg
    · intro l
      have := (lw_spec N N.length le_rfl (if l.val < n - k then ⟨n - 1, by omega⟩ else ⟨0, by omega⟩)).1
      rw [bank_length]; simpa using this
    · intro x hx l
      rw [(lw_spec N N.length le_rfl _).2, List.take_length, sorted_slice N hN k x hx,
        sorted_slice N hN k x hx]
      by_cases hl : l.val < n - k
      · rw [if_pos hl]; simp only; rw [decide_eq_true (by omega), decide_eq_false (by omega)]; rfl
      · rw [if_neg hl]; simp only; rw [decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
  | succ d ih =>
    intro t ht
    have htl : t < N.length := by omega
    obtain ⟨G, neg, hWF, hPos, hlen, hbd, hval⟩ := ih (t + 1) (by omega)
    by_cases hc : N[t].1 = N[t].2
    · refine ⟨G, neg, hWF, hPos, by omega, hbd, fun x hx l => ?_⟩
      rw [hval x hx l, run_take_succ N t htl, applyComp_same _ _ hc]
    · have hBl : (bank N).length = n + 2 * N.length := bank_length N
      obtain ⟨hua, eua⟩ := lw_spec N t (by omega) N[t].1
      obtain ⟨hub, eub⟩ := lw_spec N t (by omega) N[t].2
      have hna := hbd N[t].1
      have hnb := hbd N[t].2
      refine ⟨G ++ [⟨Op.and, neg N[t].1, lw N t N[t].2⟩, ⟨Op.or, neg N[t].2, (bank N).length + G.length⟩,
          ⟨Op.and, neg N[t].1, lw N t N[t].1⟩, ⟨Op.or, neg N[t].2, (bank N).length + G.length + 2⟩],
        fun l => if l = N[t].1 then (bank N).length + G.length + 1
          else if l = N[t].2 then (bank N).length + G.length + 3 else neg l, ?_, ?_, ?_, ?_, ?_⟩
      ·
        have e : G ++ [(⟨Op.and, neg N[t].1, lw N t N[t].2⟩ : Gate),
            ⟨Op.or, neg N[t].2, (bank N).length + G.length⟩,
            ⟨Op.and, neg N[t].1, lw N t N[t].1⟩, ⟨Op.or, neg N[t].2, (bank N).length + G.length + 2⟩] =
            (((G ++ [⟨Op.and, neg N[t].1, lw N t N[t].2⟩]) ++
              [⟨Op.or, neg N[t].2, (bank N).length + G.length⟩]) ++
              [⟨Op.and, neg N[t].1, lw N t N[t].1⟩]) ++
              [⟨Op.or, neg N[t].2, (bank N).length + G.length + 2⟩] := by simp
        rw [e]
        refine wf_snoc _ _ _ (wf_snoc _ _ _ (wf_snoc _ _ _ (wf_snoc _ _ _ hWF ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;>
          simp only [List.length_append, List.length_singleton] <;> omega
      ·
        intro g hg
        rw [List.mem_append] at hg
        rcases hg with hg | hg
        · exact hPos g hg
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl <;> simp
      · simp; omega
      · intro l
        simp only [List.length_append, List.length_cons, List.length_nil]
        have := hbd l
        split_ifs <;> omega
      · intro x hx l
        beta_reduce
        obtain ⟨b1, b3⟩ := block4 (bank N) G x (neg N[t].1) (neg N[t].2) (lw N t N[t].2)
          (lw N t N[t].1) hna hnb (by omega) (by omega)
        have va := hval x hx N[t].1
        have vb := hval x hx N[t].2
        rw [run_take_succ N t htl, applyComp_fst] at va
        rw [run_take_succ N t htl, applyComp_snd _ _ hc] at vb
        have ua := eua G x
        have ub := eub G x
        by_cases hla : l = N[t].1
        · rw [if_pos hla, b1, va, vb, ub, hla]
          cases run (List.take t N) x (N[t]).1 <;> cases run (List.take t N) x (N[t]).2 <;> rfl
        · by_cases hlb : l = N[t].2
          · rw [if_neg hla, if_pos hlb, b3, va, vb, ua, hlb]
            cases run (List.take t N) x (N[t]).1 <;> cases run (List.take t N) x (N[t]).2 <;> rfl
          · rw [if_neg hla, if_neg hlb, eval_append (bank N) G _ x (neg l) (hbd l), hval x hx l,
              run_take_succ N t htl, applyComp_other _ _ _ hla hlb]

end PEqualNP.Outside.L_clb_389

theorem PEqualNP.Outside.L_clb_389 : (∀ (n : Nat) (N : PEqualNP.ComparatorBank.Network n), PEqualNP.ComparatorBank.Sorts N →
  ∀ (k : Nat), 1 ≤ k → k + 1 ≤ n →
    ∃ gates : List PEqualNP.ComparatorBank.Gate,
      PEqualNP.ComparatorBank.WellFormed (PEqualNP.ComparatorBank.bank N) gates ∧
      PEqualNP.ComparatorBank.Positive gates ∧
      gates.length ≤ 4 * N.length ∧
      ∀ i : Fin n, ∃ w : Nat, w < (PEqualNP.ComparatorBank.bank N).length + gates.length ∧
        ∀ x : Fin n → Bool, (Finset.univ.filter (fun j => x j = true)).card = k →
          PEqualNP.ComparatorBank.evalWire (PEqualNP.ComparatorBank.bank N) gates x w = !(x i)) := by
  intro n N hN k hk1 hkn
  obtain ⟨G, neg, hWF, hPos, hlen, hbd, hval⟩ :=
    PEqualNP.Outside.L_clb_389.main_ind N hN k hk1 hkn N.length 0 (by simp)
  refine ⟨G, hWF, hPos, hlen, fun i => ⟨neg i, hbd i, fun x hx => ?_⟩⟩
  have := hval x hx i
  simpa [PEqualNP.ComparatorBank.run] using this
