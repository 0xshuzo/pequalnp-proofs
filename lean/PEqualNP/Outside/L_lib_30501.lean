import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose

namespace PEqualNP.Outside.L_lib_30501

def graph : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 15], [5, 6], [6, 7], [7, 8], [8, 16], [0, 18], [1, 10], [1, 2], [2, 12], [2, 3], [3, 14], [3, 4], [4, 5], [8, 17], [0, 8], [0, 1]]

inductive Cert where
  | leaf (mask : Nat)
  | split (v : Fin 19) (side : Nat) (yes no : Cert)

abbrev Domain := Fin 19 → Fin 19 → Bool

def narrow (d : Domain) (v : Fin 19) (side : Nat) (b : Bool) : Domain :=
  fun i j => d i j && (i != v || (side.testBit j.val == b))

def covers (d : Domain) (s : Nat) : Bool :=
  s.testBit 5 && !s.testBit 10 && decide (∀ v : Fin 19,
    (graph.getD v.val []).any (fun w => s.testBit w == s.testBit v.val) = true ∨
    ∀ w : Fin 19, d v w = true → s.testBit w.val = s.testBit v.val)

def verify : Cert → Domain → Bool
  | .leaf s, d => covers d s
  | .split v side yes no, d =>
    verify yes (narrow d v side true) && verify no (narrow d v side false)

def initial : Domain := fun v w => decide (w ≠ v ∧ w.val ∉ graph.getD v.val [])

def Supports (f : Fin 19 → Fin 19) (s : Nat) : Prop :=
  s.testBit 5 = true ∧ s.testBit 10 = false ∧ ∀ v : Fin 19,
    (graph.getD v.val []).any (fun w => s.testBit w == s.testBit v.val) = true ∨
    s.testBit (f v).val = s.testBit v.val

theorem sound (t : Cert) (d : Domain) (f : Fin 19 → Fin 19)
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

def t0 : Cert := .leaf 497835

def t1 : Cert := .leaf 301482

def t2 : Cert := .leaf 236201

def t3 : Cert := .leaf 235691

def t4 : Cert := .leaf 498088

def t5 : Cert := .leaf 96

def t6 : Cert := .leaf 494587

def t7 : Cert := .leaf 492002

def t8 : Cert := .leaf 465899

def t9 : Cert := .leaf 39016

def t10 : Cert := .leaf 233896

def t11 : Cert := .leaf 39338

def t12 : Cert := .split 8 233896 t10 t11

def t13 : Cert := .split 6 39016 t9 t12

def t14 : Cert := .split 4 58388 t8 t13

def t15 : Cert := .leaf 301554

def t16 : Cert := .leaf 465891

def t17 : Cert := .leaf 230061

def t18 : Cert := .leaf 197601

def t19 : Cert := .leaf 459681

def t20 : Cert := .leaf 254653

def t21 : Cert := .leaf 293234

def t22 : Cert := .leaf 254641

def t23 : Cert := .leaf 63612

def t24 : Cert := .leaf 39032

def t25 : Cert := .leaf 289138

def t26 : Cert := .leaf 287090

def t27 : Cert := .leaf 254629

def t28 : Cert := .leaf 228001

def t29 : Cert := .leaf 221925

def t30 : Cert := .split 14 228001 t28 t29

def t31 : Cert := .split 14 254629 t27 t30

def t32 : Cert := .leaf 213681

def t33 : Cert := .leaf 197617

def t34 : Cert := .split 15 310606 t32 t33

def t35 : Cert := .split 9 254629 t31 t34

def t36 : Cert := .split 15 237197 t26 t35

def t37 : Cert := .split 1 287090 t36 t35

def t38 : Cert := .split 15 235149 t25 t37

def t39 : Cert := .split 11 289138 t38 t37

def t40 : Cert := .split 14 485255 t24 t39

def t41 : Cert := .split 1 460675 t23 t40

def t42 : Cert := .split 3 269646 t22 t41

def t43 : Cert := .split 15 231053 t21 t42

def t44 : Cert := .split 12 269634 t20 t43

def t45 : Cert := .split 9 459681 t19 t44

def t46 : Cert := .split 6 64606 t45 t12

def t47 : Cert := .split 9 197601 t18 t46

def t48 : Cert := .split 9 230061 t17 t47

def t49 : Cert := .split 12 465891 t16 t48

def t50 : Cert := .split 4 58396 t49 t13

def t51 : Cert := .split 12 301554 t15 t50

def t52 : Cert := .split 3 465899 t14 t51

def t53 : Cert := .split 4 32285 t7 t52

def t54 : Cert := .leaf 301410

def t55 : Cert := .split 12 301554 t15 t39

def t56 : Cert := .leaf 221869

def t57 : Cert := .split 12 228001 t28 t56

def t58 : Cert := .split 14 221925 t29 t57

def t59 : Cert := .split 14 254629 t27 t58

def t60 : Cert := .split 9 254629 t59 t34

def t61 : Cert := .split 15 237197 t26 t60

def t62 : Cert := .leaf 223909

def t63 : Cert := .split 14 223909 t62 t29

def t64 : Cert := .split 14 254629 t27 t63

def t65 : Cert := .split 9 254629 t64 t34

def t66 : Cert := .split 1 287090 t61 t65

def t67 : Cert := .split 15 235149 t25 t66

def t68 : Cert := .split 11 289138 t67 t66

def t69 : Cert := .split 3 222733 t55 t68

def t70 : Cert := .split 14 485255 t24 t69

def t71 : Cert := .split 1 460675 t23 t70

def t72 : Cert := .split 3 269646 t22 t71

def t73 : Cert := .split 15 231053 t21 t72

def t74 : Cert := .split 12 269634 t20 t73

def t75 : Cert := .split 9 459681 t19 t74

def t76 : Cert := .split 6 64606 t75 t12

def t77 : Cert := .split 9 197601 t18 t76

def t78 : Cert := .split 9 230061 t17 t77

def t79 : Cert := .split 12 301410 t54 t78

def t80 : Cert := .split 12 465891 t16 t79

def t81 : Cert := .leaf 32872

def t82 : Cert := .split 9 230061 t17 t39

def t83 : Cert := .split 15 231053 t21 t82

def t84 : Cert := .leaf 236205

def t85 : Cert := .split 9 236205 t84 t35

def t86 : Cert := .split 15 237197 t26 t85

def t87 : Cert := .split 1 287090 t86 t65

def t88 : Cert := .split 15 235149 t25 t87

def t89 : Cert := .leaf 28788

def t90 : Cert := .leaf 26740

def t91 : Cert := .split 6 28788 t89 t90

def t92 : Cert := .split 15 326670 t33 t91

def t93 : Cert := .split 15 310606 t32 t92

def t94 : Cert := .split 9 254629 t64 t93

def t95 : Cert := .split 1 287090 t86 t94

def t96 : Cert := .split 11 289138 t88 t95

def t97 : Cert := .split 12 293234 t83 t96

def t98 : Cert := .split 12 301554 t15 t97

def t99 : Cert := .split 3 269646 t22 t60

def t100 : Cert := .split 9 236205 t84 t99

def t101 : Cert := .split 15 237197 t26 t100

def t102 : Cert := .leaf 234157

def t103 : Cert := .split 12 294226 t17 t63

def t104 : Cert := .split 11 290130 t102 t103

def t105 : Cert := .split 14 254629 t27 t104

def t106 : Cert := .split 9 254641 t22 t105

def t107 : Cert := .split 3 269646 t106 t65

def t108 : Cert := .split 1 287090 t101 t107

def t109 : Cert := .split 15 235149 t25 t108

def t110 : Cert := .split 14 254629 t27 t103

def t111 : Cert := .split 9 254641 t22 t110

def t112 : Cert := .split 3 269646 t111 t65

def t113 : Cert := .split 1 287090 t101 t112

def t114 : Cert := .split 11 289138 t109 t113

def t115 : Cert := .split 15 231053 t21 t114

def t116 : Cert := .split 11 290130 t102 t63

def t117 : Cert := .split 14 254629 t27 t116

def t118 : Cert := .split 9 254641 t22 t117

def t119 : Cert := .split 3 269646 t118 t65

def t120 : Cert := .split 1 287090 t101 t119

def t121 : Cert := .split 15 235149 t25 t120

def t122 : Cert := .split 9 254641 t22 t64

def t123 : Cert := .split 3 269646 t122 t94

def t124 : Cert := .split 1 287090 t101 t123

def t125 : Cert := .split 11 289138 t121 t124

def t126 : Cert := .split 12 293234 t115 t125

def t127 : Cert := .split 3 222733 t98 t126

def t128 : Cert := .split 12 269634 t20 t127

def t129 : Cert := .split 9 197601 t18 t128

def t130 : Cert := .split 4 485271 t9 t129

def t131 : Cert := .split 14 485255 t24 t130

def t132 : Cert := .split 1 460675 t23 t131

def t133 : Cert := .split 9 459681 t19 t132

def t134 : Cert := .split 6 64606 t133 t12

def t135 : Cert := .split 6 32872 t81 t134

def t136 : Cert := .split 4 58396 t80 t135

def t137 : Cert := .split 4 58388 t8 t136

def t138 : Cert := .split 4 485271 t9 t39

def t139 : Cert := .split 14 485255 t24 t138

def t140 : Cert := .split 1 460675 t23 t139

def t141 : Cert := .split 3 269646 t22 t140

def t142 : Cert := .split 15 231053 t21 t141

def t143 : Cert := .split 12 269634 t20 t142

def t144 : Cert := .split 9 459681 t19 t143

def t145 : Cert := .split 6 64606 t144 t12

def t146 : Cert := .split 9 197601 t18 t145

def t147 : Cert := .split 9 230061 t17 t146

def t148 : Cert := .split 12 465891 t16 t147

def t149 : Cert := .split 3 269646 t22 t39

def t150 : Cert := .split 9 230061 t17 t149

def t151 : Cert := .split 15 231053 t21 t150

def t152 : Cert := .split 3 269646 t22 t35

def t153 : Cert := .split 9 236205 t84 t152

def t154 : Cert := .split 15 237197 t26 t153

def t155 : Cert := .split 1 287090 t154 t119

def t156 : Cert := .split 15 235149 t25 t155

def t157 : Cert := .split 1 287090 t154 t123

def t158 : Cert := .split 11 289138 t156 t157

def t159 : Cert := .split 12 293234 t151 t158

def t160 : Cert := .split 12 269634 t20 t159

def t161 : Cert := .split 9 197601 t18 t160

def t162 : Cert := .split 4 485271 t9 t161

def t163 : Cert := .split 14 485255 t24 t162

def t164 : Cert := .split 1 460675 t23 t163

def t165 : Cert := .split 9 459681 t19 t164

def t166 : Cert := .split 6 64606 t165 t12

def t167 : Cert := .split 6 32872 t81 t166

def t168 : Cert := .split 4 58396 t148 t167

def t169 : Cert := .split 12 301554 t15 t168

def t170 : Cert := .split 3 465899 t137 t169

def t171 : Cert := .split 1 492002 t53 t170

def t172 : Cert := .split 14 29700 t6 t171

def t173 : Cert := .split 12 465891 t16 t47

def t174 : Cert := .split 4 58396 t173 t13

def t175 : Cert := .split 12 301554 t15 t174

def t176 : Cert := .split 3 465899 t14 t175

def t177 : Cert := .split 4 32285 t7 t176

def t178 : Cert := .split 14 223909 t62 t58

def t179 : Cert := .split 14 254629 t27 t178

def t180 : Cert := .split 9 254629 t179 t34

def t181 : Cert := .split 1 287090 t61 t180

def t182 : Cert := .split 15 235149 t25 t181

def t183 : Cert := .split 11 289138 t182 t181

def t184 : Cert := .split 3 222733 t55 t183

def t185 : Cert := .split 14 485255 t24 t184

def t186 : Cert := .split 1 460675 t23 t185

def t187 : Cert := .split 3 269646 t22 t186

def t188 : Cert := .split 15 231053 t21 t187

def t189 : Cert := .split 12 269634 t20 t188

def t190 : Cert := .split 9 459681 t19 t189

def t191 : Cert := .split 6 64606 t190 t12

def t192 : Cert := .split 9 197601 t18 t191

def t193 : Cert := .split 12 301410 t54 t192

def t194 : Cert := .split 12 465891 t16 t193

def t195 : Cert := .split 15 231053 t21 t39

def t196 : Cert := .split 9 254629 t31 t93

def t197 : Cert := .split 1 287090 t36 t196

def t198 : Cert := .split 11 289138 t38 t197

def t199 : Cert := .split 12 293234 t195 t198

def t200 : Cert := .split 12 301554 t15 t199

def t201 : Cert := .split 15 231053 t21 t183

def t202 : Cert := .split 9 254629 t179 t93

def t203 : Cert := .split 1 287090 t61 t202

def t204 : Cert := .split 11 289138 t182 t203

def t205 : Cert := .split 12 293234 t201 t204

def t206 : Cert := .split 3 222733 t200 t205

def t207 : Cert := .split 3 269646 t22 t206

def t208 : Cert := .split 12 269634 t20 t207

def t209 : Cert := .split 9 197601 t18 t208

def t210 : Cert := .split 4 485271 t9 t209

def t211 : Cert := .split 14 485255 t24 t210

def t212 : Cert := .split 1 460675 t23 t211

def t213 : Cert := .split 9 459681 t19 t212

def t214 : Cert := .split 6 64606 t213 t12

def t215 : Cert := .split 6 32872 t81 t214

def t216 : Cert := .split 4 58396 t194 t215

def t217 : Cert := .split 4 58388 t8 t216

def t218 : Cert := .split 12 465891 t16 t146

def t219 : Cert := .split 3 269646 t22 t199

def t220 : Cert := .split 12 269634 t20 t219

def t221 : Cert := .split 9 197601 t18 t220

def t222 : Cert := .split 4 485271 t9 t221

def t223 : Cert := .split 14 485255 t24 t222

def t224 : Cert := .split 1 460675 t23 t223

def t225 : Cert := .split 9 459681 t19 t224

def t226 : Cert := .split 6 64606 t225 t12

def t227 : Cert := .split 6 32872 t81 t226

def t228 : Cert := .split 4 58396 t218 t227

def t229 : Cert := .split 12 301554 t15 t228

def t230 : Cert := .split 3 465899 t217 t229

def t231 : Cert := .split 1 492002 t177 t230

def t232 : Cert := .split 9 234157 t102 t231

def t233 : Cert := .split 11 494587 t172 t232

def t234 : Cert := .split 6 96 t5 t233

def t235 : Cert := .split 6 26199 t4 t234

def t236 : Cert := .split 18 288596 t3 t235

def t237 : Cert := .split 9 236201 t2 t236

def t238 : Cert := .split 6 222805 t1 t237

def t239 : Cert := .split 8 26452 t0 t238

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked : verify t239 initial = true := by decide +kernel

end PEqualNP.Outside.L_lib_30501

theorem PEqualNP.Outside.L_lib_30501 : (
  let N : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 15], [5, 6], [6, 7], [7, 8], [8, 16], [0, 18], [1, 10], [1, 2], [2, 12], [2, 3], [3, 14], [3, 4], [4, 5], [8, 17], [0, 8], [0, 1]]
  ∀ M : List (List ℕ), M.length = 19 →
    (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  have hx (v : Fin 19) : ∃ w : Fin 19, w.val ∈ M.getD v.val [] ∧
      w ≠ v ∧ w.val ∉ PEqualNP.Outside.L_lib_30501.graph.getD v.val [] := by
    obtain ⟨_, valid, three⟩ := hM v.val v.isLt
    by_contra! h
    have hh : (M.getD v.val []).toFinset ⊆
        (PEqualNP.Outside.L_lib_30501.graph.getD v.val []).toFinset := by
      intro w hw
      have hmem := List.mem_toFinset.mp hw
      obtain ⟨hwlt, hwne⟩ := valid w hmem
      exact List.mem_toFinset.mpr (h ⟨w, hwlt⟩ hmem (fun e => hwne (congrArg Fin.val e)))
    have hc : ∀ i : Fin 19, (PEqualNP.Outside.L_lib_30501.graph.getD i.val []).toFinset.card = 2 := by decide
    have hc' := Finset.card_le_card hh
    rw [hc v] at hc'
    omega
  choose f hf using hx
  have hd : ∀ v, PEqualNP.Outside.L_lib_30501.initial v (f v) = true := by
    intro v
    exact decide_eq_true (hf v).2
  obtain ⟨s, h5, h10, hs⟩ := PEqualNP.Outside.L_lib_30501.sound _ _ f hd
    PEqualNP.Outside.L_lib_30501.checked
  have step (v : Fin 19) : ∃ w : Fin 19, w.val ∈ M.getD v.val [] ∧ s.testBit w.val = s.testBit v.val := by
    rcases hs v with h | h
    · obtain ⟨w, hw, hcol⟩ := List.any_eq_true.mp h
      have hmem := (hM v.val v.isLt).1 w hw
      exact ⟨⟨w, ((hM v.val v.isLt).2.1 w hmem).1⟩, hmem, beq_iff_eq.mp hcol⟩
    · exact ⟨f v, (hf v).1, h⟩
  choose nxt hmem hcolor using step
  have inv (v : Fin 19) (i : ℕ) : s.testBit ((nxt^[i]) v).val = s.testBit v.val := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hcolor, ih]
  refine ⟨fun i => ((nxt^[i]) (5 : Fin 19)).val, fun i => ((nxt^[i]) (10 : Fin 19)).val,
    rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact ⟨hmem _, hmem _⟩
  · intro i j heq
    have he := congrArg s.testBit heq
    change s.testBit ((nxt^[i]) (5 : Fin 19)).val = s.testBit ((nxt^[j]) (10 : Fin 19)).val at he
    rw [inv, inv] at he
    change s.testBit 5 = s.testBit 10 at he
    simp [h5, h10] at he
