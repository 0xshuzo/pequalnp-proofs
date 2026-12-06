import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose

namespace PEqualNP.Outside.L_lib_30055

def graph : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [6, 14], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 13], [5, 6], [0, 6]]

inductive Cert where
  | leaf (mask : Nat)
  | split (v : Fin 15) (side : Nat) (yes no : Cert)

abbrev Domain := Fin 15 → Fin 15 → Bool

def narrow (d : Domain) (v : Fin 15) (side : Nat) (b : Bool) : Domain :=
  fun i j => d i j && (i != v || (side.testBit j.val == b))

def covers (d : Domain) (s : Nat) : Bool :=
  s.testBit 6 && !s.testBit 12 && decide (∀ v : Fin 15,
    (graph.getD v.val []).any (fun w => s.testBit w == s.testBit v.val) = true ∨
    ∀ w : Fin 15, d v w = true → s.testBit w.val = s.testBit v.val)

def verify : Cert → Domain → Bool
  | .leaf s, d => covers d s
  | .split v side yes no, d =>
    verify yes (narrow d v side true) && verify no (narrow d v side false)

def initial : Domain := fun v w => decide (w ≠ v ∧ (if 3 ≤ (graph.getD v.val []).toFinset.card then w.val ∈ graph.getD v.val [] else w.val ∉ graph.getD v.val []))

def Supports (f : Fin 15 → Fin 15) (s : Nat) : Prop :=
  s.testBit 6 = true ∧ s.testBit 12 = false ∧ ∀ v : Fin 15,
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

def t0 : Cert := .leaf 65

def t1 : Cert := .leaf 1642

def t2 : Cert := .leaf 9794

def t3 : Cert := .leaf 16865

def t4 : Cert := .leaf 16869

def t5 : Cert := .leaf 18917

def t6 : Cert := .leaf 18933

def t7 : Cert := .leaf 78

def t8 : Cert := .leaf 3670

def t9 : Cert := .leaf 11846

def t10 : Cert := .leaf 1626

def t11 : Cert := .leaf 9818

def t12 : Cert := .leaf 18409

def t13 : Cert := .leaf 18921

def t14 : Cert := .leaf 18403

def t15 : Cert := .leaf 334

def t16 : Cert := .leaf 461

def t17 : Cert := .leaf 462

def t18 : Cert := .leaf 16845

def t19 : Cert := .leaf 18407

def t20 : Cert := .leaf 3658

def t21 : Cert := .leaf 16625

def t22 : Cert := .leaf 27093

def t23 : Cert := .leaf 18010

def t24 : Cert := .leaf 10709

def t25 : Cert := .leaf 1627

def t26 : Cert := .leaf 11222

def t27 : Cert := .leaf 1754

def t28 : Cert := .leaf 1882

def t29 : Cert := .leaf 3926

def t30 : Cert := .split 7 30885 t28 t29

def t31 : Cert := .split 4 1754 t27 t30

def t32 : Cert := .split 0 21545 t26 t31

def t33 : Cert := .split 4 1627 t25 t32

def t34 : Cert := .split 14 22058 t24 t33

def t35 : Cert := .split 4 18010 t23 t34

def t36 : Cert := .split 5 5674 t22 t35

def t37 : Cert := .split 7 16625 t21 t36

def t38 : Cert := .split 3 3658 t20 t37

def t39 : Cert := .split 2 18407 t19 t38

def t40 : Cert := .split 5 15922 t18 t39

def t41 : Cert := .split 0 32305 t17 t40

def t42 : Cert := .split 14 32306 t16 t41

def t43 : Cert := .split 7 32433 t15 t42

def t44 : Cert := .split 10 18403 t14 t43

def t45 : Cert := .split 13 13846 t13 t44

def t46 : Cert := .split 13 14358 t12 t45

def t47 : Cert := .split 4 9818 t11 t46

def t48 : Cert := .split 4 1626 t10 t47

def t49 : Cert := .split 11 11846 t9 t48

def t50 : Cert := .split 4 3670 t8 t49

def t51 : Cert := .split 8 32689 t7 t50

def t52 : Cert := .leaf 1611

def t53 : Cert := .leaf 8641

def t54 : Cert := .leaf 17995

def t55 : Cert := .leaf 3678

def t56 : Cert := .leaf 20455

def t57 : Cert := .leaf 2166

def t58 : Cert := .split 13 30601 t57 t12

def t59 : Cert := .split 8 18921 t13 t58

def t60 : Cert := .split 13 12312 t56 t59

def t61 : Cert := .split 8 20921 t9 t60

def t62 : Cert := .split 8 29089 t55 t61

def t63 : Cert := .split 11 31141 t10 t62

def t64 : Cert := .split 11 14757 t23 t61

def t65 : Cert := .split 5 5674 t22 t64

def t66 : Cert := .split 4 1626 t63 t65

def t67 : Cert := .split 14 32306 t16 t66

def t68 : Cert := .leaf 110

def t69 : Cert := .leaf 18025

def t70 : Cert := .leaf 18153

def t71 : Cert := .split 5 14757 t23 t22

def t72 : Cert := .split 4 1626 t10 t71

def t73 : Cert := .split 11 11846 t9 t72

def t74 : Cert := .split 8 18409 t12 t73

def t75 : Cert := .split 7 18153 t70 t74

def t76 : Cert := .split 0 18025 t69 t75

def t77 : Cert := .split 13 32657 t68 t76

def t78 : Cert := .split 8 18921 t13 t77

def t79 : Cert := .split 13 14364 t14 t78

def t80 : Cert := .split 10 32306 t67 t79

def t81 : Cert := .split 5 14772 t54 t80

def t82 : Cert := .split 4 10709 t24 t81

def t83 : Cert := .split 8 8641 t53 t82

def t84 : Cert := .split 14 31156 t52 t83

def t85 : Cert := .leaf 2126

def t86 : Cert := .split 3 2126 t85 t57

def t87 : Cert := .split 10 32657 t68 t86

def t88 : Cert := .split 13 14358 t12 t87

def t89 : Cert := .split 8 18921 t13 t88

def t90 : Cert := .split 13 12312 t56 t89

def t91 : Cert := .split 8 20921 t9 t90

def t92 : Cert := .split 8 29089 t55 t91

def t93 : Cert := .split 11 31141 t10 t92

def t94 : Cert := .leaf 1738

def t95 : Cert := .leaf 1866

def t96 : Cert := .leaf 10566

def t97 : Cert := .split 14 31140 t25 t24

def t98 : Cert := .split 4 18010 t23 t97

def t99 : Cert := .split 4 9818 t11 t98

def t100 : Cert := .split 4 1754 t27 t99

def t101 : Cert := .split 11 20455 t56 t100

def t102 : Cert := .split 2 18407 t19 t101

def t103 : Cert := .split 5 15922 t18 t102

def t104 : Cert := .split 4 3926 t29 t103

def t105 : Cert := .split 0 32305 t17 t104

def t106 : Cert := .split 14 32306 t16 t105

def t107 : Cert := .split 7 32433 t15 t106

def t108 : Cert := .split 10 18403 t14 t107

def t109 : Cert := .split 13 32657 t68 t108

def t110 : Cert := .split 11 11846 t9 t100

def t111 : Cert := .split 8 18921 t13 t110

def t112 : Cert := .split 13 14364 t14 t111

def t113 : Cert := .split 5 15922 t18 t112

def t114 : Cert := .split 4 3926 t29 t113

def t115 : Cert := .split 0 32305 t17 t114

def t116 : Cert := .split 14 32306 t16 t115

def t117 : Cert := .split 7 32433 t15 t116

def t118 : Cert := .split 10 32657 t109 t117

def t119 : Cert := .split 8 30601 t57 t118

def t120 : Cert := .split 13 14614 t70 t119

def t121 : Cert := .split 11 10566 t96 t120

def t122 : Cert := .split 7 16625 t21 t121

def t123 : Cert := .split 7 30901 t95 t122

def t124 : Cert := .leaf 26186

def t125 : Cert := .split 5 14772 t54 t124

def t126 : Cert := .split 3 3658 t20 t125

def t127 : Cert := .leaf 3662

def t128 : Cert := .split 3 3662 t127 t125

def t129 : Cert := .split 8 18409 t12 t128

def t130 : Cert := .split 7 18153 t70 t129

def t131 : Cert := .split 0 18025 t69 t130

def t132 : Cert := .split 13 32657 t68 t131

def t133 : Cert := .split 5 15922 t18 t124

def t134 : Cert := .split 3 2126 t85 t133

def t135 : Cert := .split 10 32657 t132 t134

def t136 : Cert := .split 8 18921 t13 t135

def t137 : Cert := .split 13 14360 t19 t136

def t138 : Cert := .split 2 29109 t126 t137

def t139 : Cert := .split 3 1866 t123 t138

def t140 : Cert := .split 3 1738 t94 t139

def t141 : Cert := .split 11 20455 t56 t98

def t142 : Cert := .split 2 18407 t19 t141

def t143 : Cert := .split 5 15922 t18 t142

def t144 : Cert := .split 4 11222 t26 t143

def t145 : Cert := .split 4 3926 t29 t144

def t146 : Cert := .split 0 32305 t17 t145

def t147 : Cert := .split 14 32306 t16 t146

def t148 : Cert := .split 7 32433 t15 t147

def t149 : Cert := .split 10 18403 t14 t148

def t150 : Cert := .split 13 32657 t68 t149

def t151 : Cert := .split 11 11846 t9 t98

def t152 : Cert := .split 8 18921 t13 t151

def t153 : Cert := .split 13 14364 t14 t152

def t154 : Cert := .split 5 15922 t18 t153

def t155 : Cert := .split 4 11222 t26 t154

def t156 : Cert := .split 4 3926 t29 t155

def t157 : Cert := .split 0 32305 t17 t156

def t158 : Cert := .split 14 32306 t16 t157

def t159 : Cert := .split 7 32433 t15 t158

def t160 : Cert := .split 10 32657 t150 t159

def t161 : Cert := .split 11 10566 t96 t160

def t162 : Cert := .split 7 16625 t21 t161

def t163 : Cert := .split 8 30601 t57 t162

def t164 : Cert := .split 7 30901 t95 t163

def t165 : Cert := .split 4 1627 t25 t26

def t166 : Cert := .split 0 32305 t17 t165

def t167 : Cert := .split 14 32306 t16 t166

def t168 : Cert := .split 3 26186 t124 t167

def t169 : Cert := .split 14 22058 t24 t168

def t170 : Cert := .split 4 18010 t23 t169

def t171 : Cert := .split 11 20455 t56 t170

def t172 : Cert := .split 2 18407 t19 t171

def t173 : Cert := .split 5 15922 t18 t172

def t174 : Cert := .split 10 18403 t14 t173

def t175 : Cert := .split 13 32657 t68 t174

def t176 : Cert := .split 4 9818 t11 t170

def t177 : Cert := .split 11 11846 t9 t176

def t178 : Cert := .split 8 18921 t13 t177

def t179 : Cert := .split 13 14364 t14 t178

def t180 : Cert := .split 5 15922 t18 t179

def t181 : Cert := .split 10 32657 t175 t180

def t182 : Cert := .split 8 30601 t57 t181

def t183 : Cert := .split 10 32657 t68 t85

def t184 : Cert := .split 8 18921 t13 t183

def t185 : Cert := .split 13 14360 t19 t184

def t186 : Cert := .split 7 16625 t21 t185

def t187 : Cert := .split 8 29105 t127 t186

def t188 : Cert := .split 2 29109 t20 t187

def t189 : Cert := .split 3 30601 t182 t188

def t190 : Cert := .split 3 1866 t164 t189

def t191 : Cert := .split 13 14742 t69 t190

def t192 : Cert := .split 0 31029 t140 t191

def t193 : Cert := .split 5 5674 t22 t192

def t194 : Cert := .split 4 1626 t93 t193

def t195 : Cert := .split 3 1611 t84 t194

def t196 : Cert := .split 3 78 t51 t195

def t197 : Cert := .split 3 13834 t6 t196

def t198 : Cert := .split 11 18917 t5 t197

def t199 : Cert := .split 2 16869 t4 t198

def t200 : Cert := .split 8 16865 t3 t199

def t201 : Cert := .split 10 9794 t2 t200

def t202 : Cert := .split 13 31125 t1 t201

def t203 : Cert := .split 0 65 t0 t202

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked : verify t203 initial = true := by decide +kernel

end PEqualNP.Outside.L_lib_30055

theorem PEqualNP.Outside.L_lib_30055 : (
  let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [6, 14], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 13], [5, 6], [0, 6]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 12 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  have hx (v : Fin 15) : ∃ w : Fin 15, w.val ∈ M.getD v.val [] ∧
      PEqualNP.Outside.L_lib_30055.initial v w = true := by
    let row := PEqualNP.Outside.L_lib_30055.graph.getD v.val []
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
  have hd : ∀ v, PEqualNP.Outside.L_lib_30055.initial v (f v) = true := fun v => (hf v).2
  obtain ⟨s, h5, h10, hs⟩ := PEqualNP.Outside.L_lib_30055.sound _ _ f hd
    PEqualNP.Outside.L_lib_30055.checked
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
  refine ⟨fun i => ((nxt^[i]) (6 : Fin 15)).val, fun i => ((nxt^[i]) (12 : Fin 15)).val,
    rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact ⟨hmem _, hmem _⟩
  · intro i j heq
    have he := congrArg s.testBit heq
    change s.testBit ((nxt^[i]) (6 : Fin 15)).val = s.testBit ((nxt^[j]) (12 : Fin 15)).val at he
    rw [inv, inv] at he
    change s.testBit 6 = s.testBit 12 at he
    simp [h5, h10] at he
