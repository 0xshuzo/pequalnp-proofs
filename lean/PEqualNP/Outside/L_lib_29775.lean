import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose

namespace PEqualNP.Outside.L_lib_29775

def graph : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 14], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 6], [0, 1]]

inductive Cert where
  | leaf (mask : Nat)
  | split (v : Fin 15) (side : Nat) (yes no : Cert)

abbrev Domain := Fin 15 → Fin 15 → Bool

def narrow (d : Domain) (v : Fin 15) (side : Nat) (b : Bool) : Domain :=
  fun i j => d i j && (i != v || (side.testBit j.val == b))

def covers (d : Domain) (s : Nat) : Bool :=
  s.testBit 4 && !s.testBit 6 && decide (∀ v : Fin 15,
    (graph.getD v.val []).any (fun w => s.testBit w == s.testBit v.val) = true ∨
    ∀ w : Fin 15, d v w = true → s.testBit w.val = s.testBit v.val)

def verify : Cert → Domain → Bool
  | .leaf s, d => covers d s
  | .split v side yes no, d =>
    verify yes (narrow d v side true) && verify no (narrow d v side false)

def initial : Domain := fun v w => decide (w ≠ v ∧ (if 3 ≤ (graph.getD v.val []).toFinset.card then w.val ∈ graph.getD v.val [] else w.val ∉ graph.getD v.val []))

def Supports (f : Fin 15 → Fin 15) (s : Nat) : Prop :=
  s.testBit 4 = true ∧ s.testBit 6 = false ∧ ∀ v : Fin 15,
    (graph.getD v.val []).any (fun w => s.testBit w == s.testBit v.val) = true ∨
    s.testBit (f v).val = s.testBit v.val

theorem sound (t : Cert) (d : Domain) (f : Fin 15 → Fin 15)
    (hd : ∀ v, d v (f v) = true) (h : verify t d = true) : ∃ s, Supports f s := by
  induction t generalizing d with
  | leaf s =>
    change covers d s = true at h
    simp only [covers, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    refine ⟨s, h.1.1, h.1.2, ?_⟩
    intro v
    exact (h.2 v).imp_right (fun hp => hp (f v) (hd v))
  | split v side yes no hy hn =>
    change (_ && _) = true at h
    obtain ⟨hyes, hno⟩ := Bool.and_eq_true_iff.mp h
    cases hv : side.testBit (f v).val with
    | true =>
      apply hy (narrow d v side true) _ hyes
      intro i
      by_cases hi : i = v
      · subst i
        simp [narrow, hd, hv]
      · simp [narrow, hd, hi]
    | false =>
      apply hn (narrow d v side false) _ hno
      intro i
      by_cases hi : i = v
      · subst i
        simp [narrow, hd, hv]
      · simp [narrow, hd, hi]

def t0 : Cert := .leaf 8501

def t1 : Cert := .leaf 10549

def t2 : Cert := .leaf 6160

def t3 : Cert := .leaf 10557

def t4 : Cert := .leaf 11581

def t5 : Cert := .leaf 11965

def t6 : Cert := .leaf 13205

def t7 : Cert := .leaf 21530

def t8 : Cert := .leaf 309

def t9 : Cert := .leaf 12336

def t10 : Cert := .leaf 4120

def t11 : Cert := .leaf 15161

def t12 : Cert := .leaf 23570

def t13 : Cert := .leaf 4789

def t14 : Cert := .leaf 5150

def t15 : Cert := .leaf 11582

def t16 : Cert := .leaf 20502

def t17 : Cert := .leaf 7358

def t18 : Cert := .leaf 11454

def t19 : Cert := .leaf 11455

def t20 : Cert := .leaf 22546

def t21 : Cert := .leaf 22164

def t22 : Cert := .leaf 26162

def t23 : Cert := .leaf 27324

def t24 : Cert := .split 10 26162 t22 t23

def t25 : Cert := .split 14 22164 t21 t24

def t26 : Cert := .split 1 22546 t20 t25

def t27 : Cert := .split 14 21312 t19 t26

def t28 : Cert := .split 13 11454 t18 t27

def t29 : Cert := .split 5 7358 t17 t28

def t30 : Cert := .split 9 12265 t16 t29

def t31 : Cert := .split 13 11582 t15 t30

def t32 : Cert := .split 12 5150 t14 t31

def t33 : Cert := .leaf 10161

def t34 : Cert := .leaf 8756

def t35 : Cert := .leaf 12089

def t36 : Cert := .leaf 5396

def t37 : Cert := .leaf 6842

def t38 : Cert := .leaf 10810

def t39 : Cert := .leaf 14225

def t40 : Cert := .leaf 14650

def t41 : Cert := .leaf 15034

def t42 : Cert := .split 13 15034 t41 t22

def t43 : Cert := .split 13 14650 t40 t42

def t44 : Cert := .split 10 14225 t39 t43

def t45 : Cert := .split 13 10810 t38 t44

def t46 : Cert := .split 5 6842 t37 t45

def t47 : Cert := .split 1 27371 t36 t46

def t48 : Cert := .split 12 20502 t16 t47

def t49 : Cert := .split 2 20678 t35 t48

def t50 : Cert := .split 13 8756 t34 t49

def t51 : Cert := .split 11 22606 t33 t50

def t52 : Cert := .split 9 27617 t32 t51

def t53 : Cert := .split 11 27978 t13 t52

def t54 : Cert := .split 9 12265 t16 t28

def t55 : Cert := .split 13 11582 t15 t54

def t56 : Cert := .split 12 5150 t14 t55

def t57 : Cert := .split 1 27371 t36 t45

def t58 : Cert := .split 12 20502 t16 t57

def t59 : Cert := .split 2 20678 t35 t58

def t60 : Cert := .split 13 8756 t34 t59

def t61 : Cert := .split 11 22606 t33 t60

def t62 : Cert := .split 9 27617 t56 t61

def t63 : Cert := .split 5 4789 t53 t62

def t64 : Cert := .split 10 23570 t12 t63

def t65 : Cert := .split 9 15161 t11 t64

def t66 : Cert := .split 12 4120 t10 t65

def t67 : Cert := .leaf 19642

def t68 : Cert := .leaf 27834

def t69 : Cert := .leaf 16060

def t70 : Cert := .split 1 10810 t38 t69

def t71 : Cert := .split 11 24011 t34 t70

def t72 : Cert := .split 13 27834 t68 t71

def t73 : Cert := .split 5 19642 t67 t72

def t74 : Cert := .split 13 11582 t15 t73

def t75 : Cert := .split 9 12089 t35 t74

def t76 : Cert := .split 2 28647 t66 t75

def t77 : Cert := .split 13 12336 t9 t76

def t78 : Cert := .split 11 32458 t8 t77

def t79 : Cert := .leaf 22194

def t80 : Cert := .leaf 19132

def t81 : Cert := .leaf 29332

def t82 : Cert := .split 14 22164 t21 t81

def t83 : Cert := .split 1 22546 t20 t82

def t84 : Cert := .split 14 19132 t80 t83

def t85 : Cert := .split 14 21312 t19 t84

def t86 : Cert := .split 13 11454 t18 t85

def t87 : Cert := .split 5 7358 t17 t86

def t88 : Cert := .split 9 12265 t16 t87

def t89 : Cert := .split 13 11582 t15 t88

def t90 : Cert := .split 12 5150 t14 t89

def t91 : Cert := .split 12 5396 t36 t16

def t92 : Cert := .split 1 6842 t37 t91

def t93 : Cert := .split 2 20678 t35 t92

def t94 : Cert := .split 13 8756 t34 t93

def t95 : Cert := .split 11 22606 t33 t94

def t96 : Cert := .split 9 27617 t90 t95

def t97 : Cert := .split 10 22194 t79 t96

def t98 : Cert := .split 13 12336 t9 t97

def t99 : Cert := .split 11 27978 t13 t98

def t100 : Cert := .split 10 22194 t79 t84

def t101 : Cert := .split 14 21312 t19 t100

def t102 : Cert := .split 13 11454 t18 t101

def t103 : Cert := .split 5 7358 t17 t102

def t104 : Cert := .split 9 12265 t16 t103

def t105 : Cert := .split 13 11582 t15 t104

def t106 : Cert := .split 12 5150 t14 t105

def t107 : Cert := .split 10 14225 t39 t79

def t108 : Cert := .split 13 10810 t38 t107

def t109 : Cert := .split 5 6842 t37 t108

def t110 : Cert := .split 1 27371 t36 t109

def t111 : Cert := .split 12 20502 t16 t110

def t112 : Cert := .split 2 20678 t35 t111

def t113 : Cert := .split 11 22606 t33 t112

def t114 : Cert := .split 9 27617 t106 t113

def t115 : Cert := .split 5 4789 t99 t114

def t116 : Cert := .split 10 23570 t12 t115

def t117 : Cert := .split 9 15161 t11 t116

def t118 : Cert := .split 12 4120 t10 t117

def t119 : Cert := .split 10 22194 t79 t72

def t120 : Cert := .split 13 12336 t9 t119

def t121 : Cert := .split 11 27978 t13 t120

def t122 : Cert := .split 5 19642 t67 t121

def t123 : Cert := .split 13 11582 t15 t122

def t124 : Cert := .split 9 12089 t35 t123

def t125 : Cert := .split 2 28647 t118 t124

def t126 : Cert := .split 5 309 t78 t125

def t127 : Cert := .split 2 11237 t7 t126

def t128 : Cert := .split 12 13205 t6 t127

def t129 : Cert := .split 1 20802 t5 t128

def t130 : Cert := .split 1 21186 t4 t129

def t131 : Cert := .split 10 22210 t3 t130

def t132 : Cert := .split 12 6160 t2 t131

def t133 : Cert := .split 3 22218 t1 t132

def t134 : Cert := .split 11 24266 t0 t133

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked : verify t134 initial = true := by decide +kernel

end PEqualNP.Outside.L_lib_29775

theorem PEqualNP.Outside.L_lib_29775 : (
  let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [6, 13], [0, 14], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  have hx (v : Fin 15) : ∃ w : Fin 15, w.val ∈ M.getD v.val [] ∧
      PEqualNP.Outside.L_lib_29775.initial v w = true := by
    let row := PEqualNP.Outside.L_lib_29775.graph.getD v.val []
    obtain ⟨incl, valid, three⟩ := hM v.val v.isLt
    by_cases hc : 3 ≤ row.toFinset.card
    · obtain ⟨w,hw⟩ := Finset.card_pos.mp (by omega : 0 < row.toFinset.card)
      have hr : w ∈ row := List.mem_toFinset.mp hw
      have hm := incl w hr
      obtain ⟨hwlt,hwne⟩ := valid w hm
      refine ⟨⟨w,hwlt⟩,hm,decide_eq_true ⟨fun e => hwne (congrArg Fin.val e),?_⟩⟩
      change (if 3 ≤ row.toFinset.card then w ∈ row else w ∉ row)
      simpa [hc] using hr
    · have pick : ∃ w ∈ M.getD v.val [], w ∉ row := by
        by_contra! h
        have sub : (M.getD v.val []).toFinset ⊆ row.toFinset := by
          intro w hw
          exact List.mem_toFinset.mpr (h w (List.mem_toFinset.mp hw))
        exact hc (three.trans (Finset.card_le_card sub))
      obtain ⟨w,hm,hr⟩ := pick
      obtain ⟨hwlt,hwne⟩ := valid w hm
      refine ⟨⟨w,hwlt⟩,hm,decide_eq_true ⟨fun e => hwne (congrArg Fin.val e),?_⟩⟩
      change (if 3 ≤ row.toFinset.card then w ∈ row else w ∉ row)
      simpa [hc] using hr
  choose f hf using hx
  have hd : ∀ v, PEqualNP.Outside.L_lib_29775.initial v (f v) = true := fun v => (hf v).2
  obtain ⟨s, h5, h10, hs⟩ := PEqualNP.Outside.L_lib_29775.sound _ _ f hd
    PEqualNP.Outside.L_lib_29775.checked
  have step (v : Fin 15) : ∃ w : Fin 15, w.val ∈ M.getD v.val [] ∧ s.testBit w.val = s.testBit v.val := by
    rcases hs v with h | h
    · obtain ⟨w, hw, hcol⟩ := List.any_eq_true.mp h
      have hmem := (hM v.val v.isLt).1 w hw
      exact ⟨⟨w, ((hM v.val v.isLt).2.1 w hmem).1⟩, hmem, beq_iff_eq.mp hcol⟩
    · exact ⟨f v, (hf v).1, h⟩
  choose nxt hmem hcolor using step
  have inv (v : Fin 15) (i : ℕ) : s.testBit ((nxt^[i]) v).val = s.testBit v.val := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hcolor, ih]
  refine ⟨fun i => ((nxt^[i]) (4 : Fin 15)).val, fun i => ((nxt^[i]) (6 : Fin 15)).val,
    rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact ⟨hmem _, hmem _⟩
  · intro i j heq
    have he := congrArg s.testBit heq
    change s.testBit ((nxt^[i]) (4 : Fin 15)).val = s.testBit ((nxt^[j]) (6 : Fin 15)).val at he
    rw [inv, inv] at he
    change s.testBit 4 = s.testBit 6 at he
    simp [h5, h10] at he
