import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30475

private def base : List (List ℕ) :=
  [[1,8],[2,3],[3,10],[4,5],[5,12],[6,7],[7,14],[0,9],[9,16],[1,10],[11,18],[3,12],
   [13,20],[5,14],[15,22],[7,8],[17,18],[9,18],[19,20],[11,20],[21,22],[13,22],[8,23],[15,16]]

private def Apart (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 20 ∧
    (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧ ∀ i j, p i ≠ q j

private def opp (a v : ℕ) := if a.testBit v then 16777215 ^^^ a else a

private theorem opp_bit {a v w : ℕ} (hw : w < 24) :
    (opp a v).testBit w = true ↔ a.testBit v ≠ a.testBit w := by
  have full : ∀ i < 24, (16777215 : ℕ).testBit i = true := by decide +kernel
  cases h : a.testBit v <;> cases h' : a.testBit w <;>
    simp [opp, h, h', Nat.testBit_xor, full w hw]

private def defects (a : ℕ) := (List.range 24).filter fun v =>
  !((base.getD v []).any fun w => a.testBit v == a.testBit w)

private theorem walk {M : List (List ℕ)} {a : ℕ}
    (step : ∀ v < 24, ∃ w ∈ M.getD v [], w < 24 ∧ a.testBit w = a.testBit v)
    (s : ℕ) (hs : s < 24) :
    ∃ p : ℕ → ℕ, p 0 = s ∧ (∀ i, p (i+1) ∈ M.getD (p i) []) ∧
      ∀ i, a.testBit (p i) = a.testBit s := by
  let f (v : Fin 24) : Fin 24 := ⟨(step v v.isLt).choose, (step v v.isLt).choose_spec.2.1⟩
  let seq : ℕ → Fin 24 := Nat.rec ⟨s,hs⟩ (fun _ v => f v)
  refine ⟨fun i => (seq i).val, rfl, ?_, ?_⟩
  · intro i
    change (f (seq i)).val ∈ M.getD (seq i).val []
    exact (step (seq i).val (seq i).isLt).choose_spec.1
  intro i
  induction i with
  | zero => rfl
  | succ i ih => exact (step (seq i).val (seq i).isLt).choose_spec.2.2.trans ih

private theorem crossing {M : List (List ℕ)} {f : ℕ → ℕ}
    (sub : ∀ v < 24, ∀ w ∈ base.getD v [], w ∈ M.getD v [])
    (bound : ∀ v < 24, ∀ w ∈ M.getD v [], w < 24)
    (hf : ∀ v < 24, f v ∈ M.getD v []) (hn : ¬ Apart M) (a : ℕ)
    (sep : a.testBit 16 ≠ a.testBit 20) :
    ∃ v ∈ defects a, (opp a v).testBit (f v) = true := by
  by_contra! h
  have step (v : ℕ) (hv : v < 24) :
      ∃ w ∈ M.getD v [], w < 24 ∧ a.testBit w = a.testBit v := by
    by_cases e : ∃ w ∈ base.getD v [], a.testBit v = a.testBit w
    · obtain ⟨w, hw, he⟩ := e
      exact ⟨w, sub v hv w hw, bound v hv w (sub v hv w hw), he.symm⟩
    · have hd : v ∈ defects a := by
        simpa [defects, hv, List.any_eq_true] using e
      have hb := bound v hv _ (hf v hv)
      refine ⟨f v, hf v hv, hb, ?_⟩
      by_contra ne
      have t := (opp_bit hb).2 (Ne.symm ne)
      simp [h v hd] at t
  obtain ⟨p, hp, ep, cp⟩ := walk step 16 (by decide)
  obtain ⟨q, hq, eq, cq⟩ := walk step 20 (by decide)
  apply hn
  refine ⟨p,q,hp,hq,fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j he
  exact sep ((cp i).symm.trans ((congrArg a.testBit he).trans (cq j)))

private inductive Tree where
  | close (a : ℕ)
  | prune (a x m : ℕ) (t : Tree)
  | split (x l r : ℕ) (t u : Tree)

private def upd (d : ℕ → ℕ) (x m v : ℕ) := if v = x then m else d v

private def blocked (d : ℕ → ℕ) (a skip : ℕ) :=
  (a.testBit 16 != a.testBit 20) && (defects a).all fun v =>
    v == skip || (d v &&& opp a v) == 0

private def check : Tree → (ℕ → ℕ) → Bool
  | .close a, d => blocked d a 24
  | .prune a x m t, d =>
    blocked d a x && (d x &&& opp a x == m) && check t (upd d x m)
  | .split x l r t u, d =>
    ((d x &&& (l ||| r)) == d x) && check t (upd d x l) && check u (upd d x r)

private theorem blocked_sound {f d : ℕ → ℕ}
    (cross : ∀ a : ℕ, a.testBit 16 ≠ a.testBit 20 →
      ∃ v ∈ defects a, (opp a v).testBit (f v) = true)
    (hd : ∀ v < 24, (d v).testBit (f v) = true)
    {a x : ℕ} (h : blocked d a x = true) : x < 24 ∧ (opp a x).testBit (f x) = true := by
  simp only [blocked, Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at h
  obtain ⟨v,hv,hb⟩ := cross a h.1
  have hlt := List.mem_range.mp (List.mem_filter.mp hv).1
  have hx := h.2 v hv
  simp only [Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with rfl | hz
  · exact ⟨hlt,hb⟩
  · have := congrArg (fun z : ℕ => z.testBit (f v)) hz
    simp [hd v hlt, hb] at this

private theorem update_ok {f d : ℕ → ℕ} {x m : ℕ}
    (hd : ∀ v < 24, (d v).testBit (f v) = true)
    (hm : x < 24 → m.testBit (f x) = true) :
    ∀ v < 24, (upd d x m v).testBit (f v) = true := by
  intro v hv
  by_cases e : v = x
  · subst v; simpa [upd] using hm hv
  · simpa [upd,e] using hd v hv

private theorem sound {f : ℕ → ℕ}
    (cross : ∀ a : ℕ, a.testBit 16 ≠ a.testBit 20 →
      ∃ v ∈ defects a, (opp a v).testBit (f v) = true) (t : Tree) (d : ℕ → ℕ)
    (hd : ∀ v < 24, (d v).testBit (f v) = true) (hc : check t d = true) : False := by
  induction t generalizing d with
  | close a => exact (Nat.lt_irrefl 24) (blocked_sound cross hd hc).1
  | prune a x m t ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
    have hx := blocked_sound cross hd hc.1.1
    apply ih _ (update_ok hd ?_) hc.2
    intro hlt
    rw [← hc.1.2, Nat.testBit_and, hd x hlt, hx.2]
    rfl
  | split x l r t u ih jh =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
    by_cases hl : x < 24 → l.testBit (f x) = true
    · exact ih _ (update_ok hd hl) hc.1.2
    · apply jh _ (update_ok hd ?_) hc.2
      intro hlt
      have he := congrArg (fun z : ℕ => z.testBit (f x)) hc.1.1
      have hn : l.testBit (f x) = false := by cases h : l.testBit (f x) <;> simp_all
      simpa [hd x hlt, hn] using he

private def initial (v : ℕ) : ℕ :=
  [16776956, 16777201, 16776179, 16777159, 16773071, 16776991, 16760639, 16776574, 16710911, 16775677, 16511999, 16771063, 15716351, 16752607, 12533759, 16744063, 16318463, 16383487, 14942207, 15202303, 9437183, 10477567, 4194047, 8290303].getD v 0

private theorem initial_ok : ∀ v < 24, ∀ w < 24, w ≠ v → w ∉ base.getD v [] →
    (initial v).testBit w = true := by
  have h : ∀ v w : Fin 24, w.val ≠ v.val → w.val ∉ base.getD v.val [] →
      (initial v.val).testBit w.val = true := by decide +kernel
  intro v hv w hw
  exact h ⟨v,hv⟩ ⟨w,hw⟩

private def t0 := Tree.close 228992
private def t1 := Tree.prune 81728 6 15761431 t0
private def t2 := Tree.prune 13470121 14 128 t1
private def t3 := Tree.prune 5065064 13 64 t2
private def t4 := Tree.prune 985192 6 15775511 t3
private def t5 := Tree.prune 878696 14 130 t4
private def t6 := Tree.prune 866328 13 66 t5
private def t7 := Tree.prune 198150 8 2 t6
private def t8 := Tree.close 198312
private def t9 := Tree.prune 197284 2 16578899 t8
private def t10 := Tree.prune 867334 9 4 t9
private def t11 := Tree.prune 723624 9 5 t10
private def t12 := Tree.prune 212486 8 2 t11
private def t13 := Tree.prune 211482 8 10 t12
private def t14 := Tree.close 864689
private def t15 := Tree.prune 343152 3 2048 t14
private def t16 := Tree.prune 228992 6 6144 t15
private def t17 := Tree.prune 227846 14 128 t16
private def t18 := Tree.prune 223080 14 130 t17
private def t19 := Tree.prune 206696 6 16554007 t18
private def t20 := Tree.prune 200368 3 2176 t19
private def t21 := Tree.prune 198408 3 16578759 t20
private def t22 := Tree.prune 197548 15 8 t21
private def t23 := Tree.prune 197292 8 8 t22
private def t24 := Tree.prune 12832743 11 16 t23
private def t25 := Tree.prune 12829667 1 3947536 t24
private def t26 := Tree.prune 4391684 2 2048 t25
private def t27 := Tree.prune 986283 2 67584 t26
private def t28 := Tree.prune 867358 9 4 t27
private def t29 := Tree.prune 867352 2 79888 t28
private def t30 := Tree.prune 732832 11 18 t29
private def t31 := Tree.prune 212760 2 211728 t30
private def t32 := Tree.prune 211867 15 11 t31
private def t33 := Tree.prune 211736 9 37 t32
private def t34 := Tree.prune 211482 8 10 t33
private def t35 := Tree.close 12828480
private def t36 := Tree.prune 786048 6 32768 t35
private def t37 := Tree.prune 487022 8 42 t36
private def t38 := Tree.prune 229248 14 42 t37
private def t39 := Tree.prune 12829611 6 4227115 t38
private def t40 := Tree.prune 9256000 6 5275711 t39
private def t41 := Tree.prune 2309952 6 14450751 t40
private def t42 := Tree.split 13 8 64 t34 t41
private def t43 := Tree.split 13 2 72 t13 t42
private def t44 := Tree.close 227994
private def t45 := Tree.prune 9256000 6 32768 t44
private def t46 := Tree.prune 8650368 6 8435712 t45
private def t47 := Tree.prune 8643178 8 32 t46
private def t48 := Tree.prune 4392800 6 12367903 t47
private def t49 := Tree.prune 223072 14 138 t48
private def t50 := Tree.prune 211482 13 64 t49
private def t51 := Tree.prune 198560 15 32 t50
private def t52 := Tree.prune 198304 8 160 t51
private def t53 := Tree.split 10 8 32 t43 t52
private def t54 := Tree.split 10 2 40 t7 t53
private def t55 := Tree.prune 81792 13 74 t54
private def t56 := Tree.prune 9301103 9 45 t55
private def t57 := Tree.prune 9300075 10 42 t56
private def t58 := Tree.prune 8650240 15 43 t57
private def t59 := Tree.prune 66218 8 170 t58
private def t60 := Tree.prune 69294 8 170 t58
private def t61 := Tree.close 474944
private def t62 := Tree.prune 229248 6 212736 t61
private def t63 := Tree.prune 13470121 14 128 t62
private def t64 := Tree.prune 5065064 13 64 t63
private def t65 := Tree.prune 999296 13 66 t64
private def t66 := Tree.prune 878696 14 130 t65
private def t67 := Tree.prune 866328 13 194 t66
private def t68 := Tree.prune 854441 15 1 t67
private def t69 := Tree.prune 198535 15 515 t68
private def t70 := Tree.close 854183
private def t71 := Tree.prune 199851 2 2211 t70
private def t72 := Tree.prune 4391684 2 12384499 t71
private def t73 := Tree.prune 855046 9 4 t72
private def t74 := Tree.close 2981249
private def t75 := Tree.prune 2320232 14 128 t74
private def t76 := Tree.prune 2305449 2 2048 t75
private def t77 := Tree.prune 2303912 15 512 t76
private def t78 := Tree.prune 2303864 6 2 t77
private def t79 := Tree.prune 882694 14 136 t78
private def t80 := Tree.prune 855195 2 2050 t79
private def t81 := Tree.prune 855162 2 2082 t80
private def t82 := Tree.prune 200599 15 515 t81
private def t83 := Tree.prune 199851 2 2211 t82
private def t84 := Tree.prune 198424 4 130 t83
private def t85 := Tree.prune 855211 2 788643 t84
private def t86 := Tree.prune 197380 2 16578803 t85
private def t87 := Tree.close 855191
private def t88 := Tree.prune 867745 4 128 t87
private def t89 := Tree.prune 197544 15 520 t88
private def t90 := Tree.prune 197400 4 130 t89
private def t91 := Tree.split 9 4 8 t86 t90
private def t92 := Tree.prune 15010942 9 12 t91
private def t93 := Tree.prune 14927775 6 26 t92
private def t94 := Tree.prune 12828512 6 1572890 t93
private def t95 := Tree.prune 8586399 9 141 t94
private def t96 := Tree.prune 4406628 6 9994778 t95
private def t97 := Tree.prune 2570336 6 14190110 t96
private def t98 := Tree.prune 2455648 14 138 t97
private def t99 := Tree.prune 2439521 6 14321182 t98
private def t100 := Tree.prune 913504 15 523 t99
private def t101 := Tree.prune 856235 4 138 t100
private def t102 := Tree.prune 12832528 4 3154126 t101
private def t103 := Tree.prune 9243664 4 7529166 t102
private def t104 := Tree.prune 855313 4 15917774 t103
private def t105 := Tree.close 9301088
private def t106 := Tree.prune 855457 15 32 t105
private def t107 := Tree.prune 200608 15 544 t106
private def t108 := Tree.close 855425
private def t109 := Tree.prune 200576 15 512 t108
private def t110 := Tree.split 11 32 128 t107 t109
private def t111 := Tree.split 11 16 160 t104 t110
private def t112 := Tree.split 11 2 176 t73 t111
private def t113 := Tree.close 229248
private def t114 := Tree.prune 228251 6 27 t113
private def t115 := Tree.prune 198049 15 32 t114
private def t116 := Tree.prune 9304219 6 32795 t115
private def t117 := Tree.prune 9256000 6 7504703 t116
private def t118 := Tree.prune 882714 14 128 t117
private def t119 := Tree.prune 866459 13 64 t118
private def t120 := Tree.prune 223072 14 138 t119
private def t121 := Tree.prune 198560 15 544 t120
private def t122 := Tree.close 198017
private def t123 := Tree.prune 198528 15 512 t122
private def t124 := Tree.split 10 32 128 t121 t123
private def t125 := Tree.split 10 8 160 t112 t124
private def t126 := Tree.split 10 2 168 t69 t125
private def t127 := Tree.prune 856251 11 178 t126
private def t128 := Tree.prune 6496000 12 170 t127
private def t129 := Tree.prune 12829595 6 26 t91
private def t130 := Tree.prune 12829569 9 12 t129
private def t131 := Tree.prune 12828512 6 1572894 t130
private def t132 := Tree.prune 8586399 9 141 t131
private def t133 := Tree.prune 2455648 14 138 t132
private def t134 := Tree.prune 2439521 6 14321182 t133
private def t135 := Tree.prune 913504 15 523 t134
private def t136 := Tree.prune 856235 4 138 t135
private def t137 := Tree.prune 12832528 4 3154126 t136
private def t138 := Tree.prune 9243664 4 7529166 t137
private def t139 := Tree.prune 855313 4 15917774 t138
private def t140 := Tree.split 11 16 160 t139 t110
private def t141 := Tree.split 11 2 176 t73 t140
private def t142 := Tree.split 10 8 160 t141 t124
private def t143 := Tree.split 10 2 168 t69 t142
private def t144 := Tree.prune 856251 11 178 t143
private def t145 := Tree.prune 6496000 12 170 t144
private def t146 := Tree.close 867354
private def t147 := Tree.prune 866310 2 4342624 t146
private def t148 := Tree.prune 4411240 2 4410208 t147
private def t149 := Tree.prune 867334 9 4 t148
private def t150 := Tree.close 4411248
private def t151 := Tree.prune 986481 3 1 t150
private def t152 := Tree.prune 884097 6 1281 t151
private def t153 := Tree.prune 882694 14 128 t152
private def t154 := Tree.prune 866416 6 15894287 t153
private def t155 := Tree.prune 864689 3 129 t154
private def t156 := Tree.prune 855473 3 2177 t155
private def t157 := Tree.prune 223080 14 130 t156
private def t158 := Tree.prune 212401 3 14465 t157
private def t159 := Tree.prune 208289 11 16 t158
private def t160 := Tree.prune 198408 3 16578759 t159
private def t161 := Tree.prune 197548 15 520 t160
private def t162 := Tree.prune 12832743 11 8208 t161
private def t163 := Tree.prune 12829667 1 3947536 t162
private def t164 := Tree.prune 4391684 2 788480 t163
private def t165 := Tree.prune 986283 2 854016 t164
private def t166 := Tree.prune 867358 9 4 t165
private def t167 := Tree.prune 867352 2 866320 t166
private def t168 := Tree.prune 211867 15 523 t167
private def t169 := Tree.prune 211736 9 165 t168
private def t170 := Tree.close 854199
private def t171 := Tree.prune 355440 3 24640 t170
private def t172 := Tree.prune 330762 3 16314948 t171
private def t173 := Tree.prune 229272 14 32 t172
private def t174 := Tree.prune 228378 14 160 t173
private def t175 := Tree.prune 200113 15 33 t174
private def t176 := Tree.prune 199819 3 16577092 t175
private def t177 := Tree.prune 197897 3 16579270 t176
private def t178 := Tree.prune 197803 2 32 t177
private def t179 := Tree.prune 12832680 2 2080 t178
private def t180 := Tree.prune 8585988 2 788514 t179
private def t181 := Tree.prune 993447 11 16 t180
private def t182 := Tree.prune 887979 2 854050 t181
private def t183 := Tree.prune 879851 2 862306 t182
private def t184 := Tree.prune 867450 2 866418 t183
private def t185 := Tree.prune 867398 9 4 t184
private def t186 := Tree.close 212824
private def t187 := Tree.prune 198504 2 32 t186
private def t188 := Tree.prune 4391684 2 788643 t187
private def t189 := Tree.prune 855211 2 854179 t188
private def t190 := Tree.prune 197480 9 4 t189
private def t191 := Tree.close 198504
private def t192 := Tree.prune 197476 2 16578707 t191
private def t193 := Tree.prune 197480 9 4 t192
private def t194 := Tree.split 6 8 32 t190 t193
private def t195 := Tree.split 6 2 40 t185 t194
private def t196 := Tree.prune 12962177 11 8242 t195
private def t197 := Tree.prune 12921966 9 44 t196
private def t198 := Tree.prune 12828480 6 42 t197
private def t199 := Tree.prune 12829611 6 12747306 t198
private def t200 := Tree.prune 867649 6 15893054 t199
private def t201 := Tree.close 867713
private def t202 := Tree.prune 212864 15 512 t201
private def t203 := Tree.prune 211867 15 523 t202
private def t204 := Tree.split 13 64 128 t200 t203
private def t205 := Tree.split 13 8 192 t169 t204
private def t206 := Tree.split 13 2 200 t149 t205
private def t207 := Tree.split 10 8 160 t206 t124
private def t208 := Tree.split 10 2 168 t69 t207
private def t209 := Tree.split 20 16384 65536 t145 t208
private def t210 := Tree.split 20 8192 81920 t128 t209
private def t211 := Tree.split 16 1024 1048576 t60 t210
private def t212 := Tree.split 16 512 1049600 t59 t211
private def t213 := Tree.prune 4406628 6 9994778 t94
private def t214 := Tree.prune 4394143 9 141 t213
private def t215 := Tree.prune 2570336 6 14190110 t214
private def t216 := Tree.prune 2455648 14 138 t215
private def t217 := Tree.prune 2439521 6 14321182 t216
private def t218 := Tree.prune 913504 15 523 t217
private def t219 := Tree.prune 856235 4 138 t218
private def t220 := Tree.prune 12832528 4 3154126 t219
private def t221 := Tree.prune 9243664 4 7529166 t220
private def t222 := Tree.prune 855313 4 15917774 t221
private def t223 := Tree.split 11 16 160 t222 t110
private def t224 := Tree.split 11 2 176 t73 t223
private def t225 := Tree.split 10 8 160 t224 t124
private def t226 := Tree.split 10 2 168 t69 t225
private def t227 := Tree.prune 856251 11 178 t226
private def t228 := Tree.prune 6496000 12 170 t227
private def t229 := Tree.prune 4394143 9 141 t131
private def t230 := Tree.prune 2455648 14 138 t229
private def t231 := Tree.prune 2439521 6 14321182 t230
private def t232 := Tree.prune 913504 15 523 t231
private def t233 := Tree.prune 856235 4 138 t232
private def t234 := Tree.prune 12832528 4 3154126 t233
private def t235 := Tree.prune 9243664 4 7529166 t234
private def t236 := Tree.prune 855313 4 15917774 t235
private def t237 := Tree.split 11 16 160 t236 t110
private def t238 := Tree.split 11 2 176 t73 t237
private def t239 := Tree.split 10 8 160 t238 t124
private def t240 := Tree.split 10 2 168 t69 t239
private def t241 := Tree.prune 856251 11 178 t240
private def t242 := Tree.prune 6496000 12 170 t241
private def t243 := Tree.prune 12813060 2 788514 t179
private def t244 := Tree.prune 993447 11 16 t243
private def t245 := Tree.prune 887979 2 854050 t244
private def t246 := Tree.prune 879851 2 862306 t245
private def t247 := Tree.prune 867450 2 866418 t246
private def t248 := Tree.prune 867398 9 4 t247
private def t249 := Tree.split 6 2 40 t248 t194
private def t250 := Tree.prune 12962177 11 8242 t249
private def t251 := Tree.prune 12921966 9 44 t250
private def t252 := Tree.prune 12828480 6 42 t251
private def t253 := Tree.prune 12829611 6 12747306 t252
private def t254 := Tree.prune 867649 6 15893054 t253
private def t255 := Tree.split 13 64 128 t254 t203
private def t256 := Tree.split 13 8 192 t169 t255
private def t257 := Tree.split 13 2 200 t149 t256
private def t258 := Tree.split 10 8 160 t257 t124
private def t259 := Tree.split 10 2 168 t69 t258
private def t260 := Tree.split 20 16384 65536 t242 t259
private def t261 := Tree.split 20 8192 81920 t228 t260
private def t262 := Tree.split 16 1024 1048576 t60 t261
private def t263 := Tree.split 16 512 1049600 t59 t262
private def t264 := Tree.split 22 32768 65536 t212 t263
private def t265 := Tree.prune 12828416 13 202 t264
private def t266 := Tree.close 197803
private def t267 := Tree.prune 197284 2 2048 t266
private def t268 := Tree.prune 197249 9 4 t267
private def t269 := Tree.prune 69288 2 68256 t268
private def t270 := Tree.prune 2302890 0 512 t269
private def t271 := Tree.prune 985257 0 1540 t270
private def t272 := Tree.prune 854441 15 1 t271
private def t273 := Tree.prune 199336 9 5 t272
private def t274 := Tree.prune 198535 15 3 t273
private def t275 := Tree.prune 198406 0 198148 t274
private def t276 := Tree.prune 198150 8 2 t275
private def t277 := Tree.prune 855046 9 4 t9
private def t278 := Tree.prune 200198 8 2 t277
private def t279 := Tree.close 2163226
private def t280 := Tree.prune 1029792 8 160 t279
private def t281 := Tree.prune 856235 4 10 t280
private def t282 := Tree.prune 200592 4 7397454 t281
private def t283 := Tree.prune 9243664 4 7529166 t282
private def t284 := Tree.prune 855313 4 15917774 t283
private def t285 := Tree.prune 200608 15 32 t105
private def t286 := Tree.split 11 16 32 t284 t285
private def t287 := Tree.split 11 2 48 t278 t286
private def t288 := Tree.prune 204640 6 8421376 t44
private def t289 := Tree.prune 200560 6 8425472 t288
private def t290 := Tree.prune 9305200 3 12288 t289
private def t291 := Tree.prune 9305184 4 8192 t290
private def t292 := Tree.prune 9301088 11 16 t291
private def t293 := Tree.prune 9144986 4 3153921 t292
private def t294 := Tree.prune 9144970 3 3158017 t293
private def t295 := Tree.prune 8650368 6 8427520 t294
private def t296 := Tree.prune 8643178 8 32 t295
private def t297 := Tree.prune 5065048 4 11575425 t296
private def t298 := Tree.prune 5065032 3 11579521 t297
private def t299 := Tree.prune 2303840 6 14456863 t298
private def t300 := Tree.prune 223072 14 138 t299
private def t301 := Tree.prune 203290 12 32 t300
private def t302 := Tree.prune 200222 4 16572865 t301
private def t303 := Tree.prune 200206 3 16576961 t302
private def t304 := Tree.prune 200198 11 48 t303
private def t305 := Tree.prune 198560 15 32 t304
private def t306 := Tree.prune 198304 8 160 t305
private def t307 := Tree.split 10 8 32 t287 t306
private def t308 := Tree.split 10 2 40 t276 t307
private def t309 := Tree.prune 12787584 12 42 t308
private def t310 := Tree.prune 12783488 11 50 t309
private def t311 := Tree.prune 9301103 9 45 t310
private def t312 := Tree.prune 9300075 10 42 t311
private def t313 := Tree.prune 8650240 15 43 t312
private def t314 := Tree.prune 66218 8 170 t313
private def t315 := Tree.close 66731
private def t316 := Tree.prune 197284 2 2048 t315
private def t317 := Tree.prune 66566 9 4 t316
private def t318 := Tree.prune 200360 2 199328 t317
private def t319 := Tree.prune 199336 9 5 t318
private def t320 := Tree.prune 198150 8 2 t319
private def t321 := Tree.close 2165790
private def t322 := Tree.prune 1047579 9 1 t321
private def t323 := Tree.prune 1046535 2 15729632 t322
private def t324 := Tree.prune 1045511 9 5 t323
private def t325 := Tree.prune 1044503 2 15731680 t324
private def t326 := Tree.prune 1035806 15 1 t325
private def t327 := Tree.prune 1029792 8 160 t326
private def t328 := Tree.prune 996256 9 13 t327
private def t329 := Tree.prune 913504 15 11 t328
private def t330 := Tree.prune 856235 4 10 t329
private def t331 := Tree.prune 200592 4 7397454 t330
private def t332 := Tree.prune 9243664 4 7529166 t331
private def t333 := Tree.prune 855313 4 15917774 t332
private def t334 := Tree.split 11 16 32 t333 t285
private def t335 := Tree.split 11 2 48 t278 t334
private def t336 := Tree.split 10 8 32 t335 t306
private def t337 := Tree.split 10 2 40 t320 t336
private def t338 := Tree.prune 12787584 12 42 t337
private def t339 := Tree.prune 12783488 11 50 t338
private def t340 := Tree.prune 9300075 10 42 t339
private def t341 := Tree.prune 8650240 15 43 t340
private def t342 := Tree.prune 69294 8 170 t341
private def t343 := Tree.prune 205732 2 2099200 t266
private def t344 := Tree.prune 197638 9 4 t343
private def t345 := Tree.prune 2305960 2 2304928 t344
private def t346 := Tree.prune 2302888 9 5 t345
private def t347 := Tree.prune 854441 15 1 t346
private def t348 := Tree.prune 198535 15 515 t347
private def t349 := Tree.close 867745
private def t350 := Tree.prune 212896 15 512 t349
private def t351 := Tree.close 855441
private def t352 := Tree.prune 200592 15 512 t351
private def t353 := Tree.split 4 8 128 t350 t352
private def t354 := Tree.split 4 2 136 t350 t353
private def t355 := Tree.prune 913504 15 523 t354
private def t356 := Tree.prune 856235 4 138 t355
private def t357 := Tree.prune 12832528 4 3154126 t356
private def t358 := Tree.prune 9243664 4 7529166 t357
private def t359 := Tree.prune 855313 4 15917774 t358
private def t360 := Tree.split 11 16 160 t359 t110
private def t361 := Tree.split 11 2 176 t73 t360
private def t362 := Tree.close 728928
private def t363 := Tree.prune 724848 6 4096 t362
private def t364 := Tree.prune 462751 4 8192 t363
private def t365 := Tree.prune 462735 3 12288 t364
private def t366 := Tree.prune 462727 11 48 t365
private def t367 := Tree.prune 343152 3 13312 t366
private def t368 := Tree.prune 343136 4 9216 t367
private def t369 := Tree.prune 229248 6 6144 t368
private def t370 := Tree.prune 198049 15 32 t369
private def t371 := Tree.prune 197985 6 1873950 t370
private def t372 := Tree.prune 12781408 6 1873951 t371
private def t373 := Tree.prune 5065048 4 11708039 t372
private def t374 := Tree.prune 5065032 3 11712135 t373
private def t375 := Tree.prune 2303840 6 14456863 t374
private def t376 := Tree.prune 882714 14 128 t375
private def t377 := Tree.prune 858267 12 32 t376
private def t378 := Tree.prune 223072 14 138 t377
private def t379 := Tree.prune 198560 15 544 t378
private def t380 := Tree.split 10 32 128 t379 t123
private def t381 := Tree.split 10 8 160 t361 t380
private def t382 := Tree.split 10 2 168 t348 t381
private def t383 := Tree.prune 14925664 6 1572894 t130
private def t384 := Tree.prune 2455648 14 138 t383
private def t385 := Tree.prune 2439521 6 14321182 t384
private def t386 := Tree.prune 2296991 9 141 t385
private def t387 := Tree.prune 913504 15 523 t386
private def t388 := Tree.prune 856235 4 138 t387
private def t389 := Tree.prune 12832528 4 3154126 t388
private def t390 := Tree.prune 9243664 4 7529166 t389
private def t391 := Tree.prune 855313 4 15917774 t390
private def t392 := Tree.split 11 16 160 t391 t110
private def t393 := Tree.split 11 2 176 t73 t392
private def t394 := Tree.split 10 8 160 t393 t124
private def t395 := Tree.split 10 2 168 t69 t394
private def t396 := Tree.prune 14925568 13 202 t395
private def t397 := Tree.split 20 16384 65536 t396 t382
private def t398 := Tree.split 20 8192 81920 t382 t397
private def t399 := Tree.split 16 1024 1048576 t342 t398
private def t400 := Tree.split 16 512 1049600 t314 t399
private def t401 := Tree.split 22 32768 65536 t400 t400
private def t402 := Tree.prune 856251 11 178 t401
private def t403 := Tree.prune 2301696 12 170 t402
private def t404 := Tree.split 21 16384 65536 t265 t403
private def t405 := Tree.close 343152
private def t406 := Tree.prune 340401 3 128 t405
private def t407 := Tree.prune 228992 6 6144 t406
private def t408 := Tree.prune 227846 14 128 t407
private def t409 := Tree.prune 223080 14 130 t408
private def t410 := Tree.prune 206696 6 16554007 t409
private def t411 := Tree.prune 200368 3 2176 t410
private def t412 := Tree.prune 198408 3 16578759 t411
private def t413 := Tree.prune 197548 15 8 t412
private def t414 := Tree.prune 197292 8 8 t413
private def t415 := Tree.prune 12832743 11 16 t414
private def t416 := Tree.prune 12829667 1 3947536 t415
private def t417 := Tree.prune 4391684 2 2048 t416
private def t418 := Tree.prune 986283 2 67584 t417
private def t419 := Tree.prune 867358 9 4 t418
private def t420 := Tree.prune 867352 2 79888 t419
private def t421 := Tree.prune 732832 11 18 t420
private def t422 := Tree.prune 212760 2 211728 t421
private def t423 := Tree.prune 211867 15 11 t422
private def t424 := Tree.prune 211736 9 37 t423
private def t425 := Tree.prune 211482 8 10 t424
private def t426 := Tree.prune 491134 8 42 t36
private def t427 := Tree.prune 229248 14 42 t426
private def t428 := Tree.prune 12829611 6 4227115 t427
private def t429 := Tree.prune 9256000 6 5275711 t428
private def t430 := Tree.prune 2309952 6 14450751 t429
private def t431 := Tree.split 13 8 64 t425 t430
private def t432 := Tree.split 13 2 72 t13 t431
private def t433 := Tree.split 10 8 32 t432 t52
private def t434 := Tree.split 10 2 40 t7 t433
private def t435 := Tree.prune 81792 13 74 t434
private def t436 := Tree.prune 9301103 9 45 t435
private def t437 := Tree.prune 9300075 10 42 t436
private def t438 := Tree.prune 8650240 15 43 t437
private def t439 := Tree.prune 66218 8 170 t438
private def t440 := Tree.prune 69294 8 170 t438
private def t441 := Tree.close 472896
private def t442 := Tree.prune 229248 6 197376 t441
private def t443 := Tree.prune 13470121 14 128 t442
private def t444 := Tree.prune 12829611 6 12813099 t443
private def t445 := Tree.prune 5065064 13 64 t444
private def t446 := Tree.prune 999296 13 66 t445
private def t447 := Tree.prune 878696 14 130 t446
private def t448 := Tree.prune 866328 13 194 t447
private def t449 := Tree.prune 854441 15 1 t448
private def t450 := Tree.prune 198535 15 515 t449
private def t451 := Tree.prune 475064 2 2208 t70
private def t452 := Tree.prune 340409 15 1 t451
private def t453 := Tree.prune 199851 2 2211 t452
private def t454 := Tree.prune 4391684 2 12384499 t453
private def t455 := Tree.prune 855046 9 4 t454
private def t456 := Tree.prune 200583 15 515 t455
private def t457 := Tree.prune 15404158 9 12 t91
private def t458 := Tree.prune 14927775 6 26 t457
private def t459 := Tree.prune 12828512 6 1572890 t458
private def t460 := Tree.prune 4406628 6 9994778 t459
private def t461 := Tree.prune 2439264 6 14321182 t460
private def t462 := Tree.prune 756895 9 141 t461
private def t463 := Tree.prune 389216 15 523 t462
private def t464 := Tree.prune 358496 14 138 t463
private def t465 := Tree.prune 342369 6 16418334 t464
private def t466 := Tree.prune 331947 4 138 t465
private def t467 := Tree.prune 12832528 4 3154126 t466
private def t468 := Tree.prune 9243664 4 7529166 t467
private def t469 := Tree.prune 855313 4 15917774 t468
private def t470 := Tree.split 11 16 160 t469 t110
private def t471 := Tree.split 11 2 176 t456 t470
private def t472 := Tree.split 10 8 160 t471 t124
private def t473 := Tree.split 10 2 168 t450 t472
private def t474 := Tree.prune 331963 11 178 t473
private def t475 := Tree.prune 6496000 12 170 t474
private def t476 := Tree.prune 12828512 6 3670046 t130
private def t477 := Tree.prune 756895 9 141 t476
private def t478 := Tree.prune 389216 15 523 t477
private def t479 := Tree.prune 358496 14 138 t478
private def t480 := Tree.prune 342369 6 16418334 t479
private def t481 := Tree.prune 331947 4 138 t480
private def t482 := Tree.prune 12832528 4 3154126 t481
private def t483 := Tree.prune 9243664 4 7529166 t482
private def t484 := Tree.prune 855313 4 15917774 t483
private def t485 := Tree.split 11 16 160 t484 t110
private def t486 := Tree.split 11 2 176 t456 t485
private def t487 := Tree.split 10 8 160 t486 t124
private def t488 := Tree.split 10 2 168 t450 t487
private def t489 := Tree.prune 331963 11 178 t488
private def t490 := Tree.prune 6496000 12 170 t489
private def t491 := Tree.prune 884097 6 3329 t151
private def t492 := Tree.prune 882694 14 128 t491
private def t493 := Tree.prune 864368 6 15896335 t492
private def t494 := Tree.prune 855473 3 129 t493
private def t495 := Tree.prune 340401 3 12417 t494
private def t496 := Tree.prune 223080 14 130 t495
private def t497 := Tree.prune 212401 3 14465 t496
private def t498 := Tree.prune 208289 11 16 t497
private def t499 := Tree.prune 198408 3 16578759 t498
private def t500 := Tree.prune 197548 15 520 t499
private def t501 := Tree.prune 12832743 11 8208 t500
private def t502 := Tree.prune 12829667 1 3947536 t501
private def t503 := Tree.prune 4391684 2 788480 t502
private def t504 := Tree.prune 986283 2 854016 t503
private def t505 := Tree.prune 867358 9 4 t504
private def t506 := Tree.prune 867352 2 866320 t505
private def t507 := Tree.prune 211867 15 523 t506
private def t508 := Tree.prune 211736 9 165 t507
private def t509 := Tree.prune 748656 3 8256 t170
private def t510 := Tree.prune 358512 3 274496 t509
private def t511 := Tree.prune 340086 3 274500 t510
private def t512 := Tree.prune 229272 14 32 t511
private def t513 := Tree.prune 228378 14 160 t512
private def t514 := Tree.prune 200113 15 33 t513
private def t515 := Tree.prune 199819 3 16577092 t514
private def t516 := Tree.prune 197897 3 16579270 t515
private def t517 := Tree.prune 197803 2 32 t516
private def t518 := Tree.prune 12832680 2 2080 t517
private def t519 := Tree.prune 8585988 2 788514 t518
private def t520 := Tree.prune 993447 11 16 t519
private def t521 := Tree.prune 887979 2 854050 t520
private def t522 := Tree.prune 879851 2 862306 t521
private def t523 := Tree.prune 867450 2 866418 t522
private def t524 := Tree.prune 867398 9 4 t523
private def t525 := Tree.split 6 2 40 t524 t194
private def t526 := Tree.prune 12926078 9 44 t525
private def t527 := Tree.prune 12923002 11 8242 t526
private def t528 := Tree.prune 12828480 6 42 t527
private def t529 := Tree.prune 12829611 6 12747306 t528
private def t530 := Tree.prune 867649 6 15893054 t529
private def t531 := Tree.split 13 64 128 t530 t203
private def t532 := Tree.split 13 8 192 t508 t531
private def t533 := Tree.split 13 2 200 t149 t532
private def t534 := Tree.split 10 8 160 t533 t124
private def t535 := Tree.split 10 2 168 t450 t534
private def t536 := Tree.split 20 16384 65536 t490 t535
private def t537 := Tree.split 20 8192 81920 t475 t536
private def t538 := Tree.split 16 1024 1048576 t440 t537
private def t539 := Tree.split 16 512 1049600 t439 t538
private def t540 := Tree.prune 12813060 2 788514 t518
private def t541 := Tree.prune 993447 11 16 t540
private def t542 := Tree.prune 887979 2 854050 t541
private def t543 := Tree.prune 879851 2 862306 t542
private def t544 := Tree.prune 867450 2 866418 t543
private def t545 := Tree.prune 867398 9 4 t544
private def t546 := Tree.split 6 2 40 t545 t194
private def t547 := Tree.prune 12926078 9 44 t546
private def t548 := Tree.prune 12923002 11 8242 t547
private def t549 := Tree.prune 12828480 6 42 t548
private def t550 := Tree.prune 12829611 6 12747306 t549
private def t551 := Tree.prune 867649 6 15893054 t550
private def t552 := Tree.split 13 64 128 t551 t203
private def t553 := Tree.split 13 8 192 t508 t552
private def t554 := Tree.split 13 2 200 t149 t553
private def t555 := Tree.split 10 8 160 t554 t124
private def t556 := Tree.split 10 2 168 t450 t555
private def t557 := Tree.split 20 16384 65536 t490 t556
private def t558 := Tree.split 20 8192 81920 t475 t557
private def t559 := Tree.split 16 1024 1048576 t440 t558
private def t560 := Tree.split 16 512 1049600 t439 t559
private def t561 := Tree.split 22 32768 65536 t539 t560
private def t562 := Tree.prune 12828416 13 202 t561
private def t563 := Tree.close 608794
private def t564 := Tree.prune 593430 4 8 t563
private def t565 := Tree.prune 505504 8 160 t564
private def t566 := Tree.prune 489494 14 8 t565
private def t567 := Tree.prune 489344 14 10 t566
private def t568 := Tree.prune 472933 6 16287770 t567
private def t569 := Tree.prune 471456 7 16255002 t568
private def t570 := Tree.prune 465946 2 464914 t569
private def t571 := Tree.prune 464800 12 10 t570
private def t572 := Tree.prune 390151 9 5 t571
private def t573 := Tree.prune 389344 7 16386330 t572
private def t574 := Tree.prune 389216 15 1 t573
private def t575 := Tree.prune 373924 7 16402778 t574
private def t576 := Tree.prune 358496 14 138 t575
private def t577 := Tree.prune 342433 15 33 t576
private def t578 := Tree.prune 331947 4 10 t577
private def t579 := Tree.prune 200592 4 7397454 t578
private def t580 := Tree.prune 9243664 4 7529166 t579
private def t581 := Tree.prune 855313 4 15917774 t580
private def t582 := Tree.split 11 16 32 t581 t285
private def t583 := Tree.split 11 2 48 t278 t582
private def t584 := Tree.split 10 8 32 t583 t306
private def t585 := Tree.split 10 2 40 t276 t584
private def t586 := Tree.prune 12787584 12 42 t585
private def t587 := Tree.prune 12783488 11 50 t586
private def t588 := Tree.prune 9301103 9 45 t587
private def t589 := Tree.prune 9300075 10 42 t588
private def t590 := Tree.prune 8650240 15 43 t589
private def t591 := Tree.prune 66218 8 170 t590
private def t592 := Tree.close 609308
private def t593 := Tree.prune 605347 1 512 t592
private def t594 := Tree.prune 597150 9 4 t593
private def t595 := Tree.prune 593439 7 526362 t594
private def t596 := Tree.prune 593436 1 527872 t595
private def t597 := Tree.prune 593430 4 8 t596
private def t598 := Tree.prune 520211 1 16256992 t597
private def t599 := Tree.prune 505504 8 160 t598
private def t600 := Tree.prune 489494 14 8 t599
private def t601 := Tree.prune 489344 14 10 t600
private def t602 := Tree.prune 472933 6 16287770 t601
private def t603 := Tree.prune 471456 7 16255002 t602
private def t604 := Tree.prune 465946 2 464914 t603
private def t605 := Tree.prune 464800 12 10 t604
private def t606 := Tree.prune 390151 9 5 t605
private def t607 := Tree.prune 389344 7 16386330 t606
private def t608 := Tree.prune 389216 15 1 t607
private def t609 := Tree.prune 373924 7 16402778 t608
private def t610 := Tree.prune 358496 14 138 t609
private def t611 := Tree.prune 342433 15 33 t610
private def t612 := Tree.prune 331947 4 10 t611
private def t613 := Tree.prune 200592 4 7397454 t612
private def t614 := Tree.prune 9243664 4 7529166 t613
private def t615 := Tree.prune 855313 4 15917774 t614
private def t616 := Tree.split 11 16 32 t615 t285
private def t617 := Tree.split 11 2 48 t278 t616
private def t618 := Tree.split 10 8 32 t617 t306
private def t619 := Tree.split 10 2 40 t320 t618
private def t620 := Tree.prune 12787584 12 42 t619
private def t621 := Tree.prune 12783488 11 50 t620
private def t622 := Tree.prune 9301103 9 45 t621
private def t623 := Tree.prune 9300075 10 42 t622
private def t624 := Tree.prune 8650240 15 43 t623
private def t625 := Tree.prune 69294 8 170 t624
private def t626 := Tree.prune 389216 15 523 t354
private def t627 := Tree.prune 331947 4 138 t626
private def t628 := Tree.prune 12832528 4 3154126 t627
private def t629 := Tree.prune 9243664 4 7529166 t628
private def t630 := Tree.prune 855313 4 15917774 t629
private def t631 := Tree.split 11 16 160 t630 t110
private def t632 := Tree.split 11 2 176 t456 t631
private def t633 := Tree.close 912492
private def t634 := Tree.prune 863395 1 272 t633
private def t635 := Tree.prune 855453 1 855441 t634
private def t636 := Tree.prune 855441 11 34 t635
private def t637 := Tree.prune 728928 4 1024 t636
private def t638 := Tree.prune 727928 9 4 t637
private def t639 := Tree.prune 343166 9 36 t638
private def t640 := Tree.prune 343136 4 9216 t639
private def t641 := Tree.prune 229248 6 6144 t640
private def t642 := Tree.prune 228251 6 6170 t641
private def t643 := Tree.prune 198049 15 32 t642
private def t644 := Tree.prune 197985 6 1873950 t643
private def t645 := Tree.prune 197799 9 165 t644
private def t646 := Tree.prune 12781408 6 1873951 t645
private def t647 := Tree.prune 5065048 4 11708039 t646
private def t648 := Tree.prune 2303840 6 14456863 t647
private def t649 := Tree.prune 882714 14 128 t648
private def t650 := Tree.prune 858267 12 32 t649
private def t651 := Tree.prune 223072 14 138 t650
private def t652 := Tree.prune 198560 15 544 t651
private def t653 := Tree.split 10 32 128 t652 t123
private def t654 := Tree.split 10 8 160 t632 t653
private def t655 := Tree.split 10 2 168 t348 t654
private def t656 := Tree.prune 756895 9 141 t383
private def t657 := Tree.prune 389216 15 523 t656
private def t658 := Tree.prune 358496 14 138 t657
private def t659 := Tree.prune 342369 6 16418334 t658
private def t660 := Tree.prune 331947 4 138 t659
private def t661 := Tree.prune 12832528 4 3154126 t660
private def t662 := Tree.prune 9243664 4 7529166 t661
private def t663 := Tree.prune 855313 4 15917774 t662
private def t664 := Tree.split 11 16 160 t663 t110
private def t665 := Tree.split 11 2 176 t456 t664
private def t666 := Tree.split 10 8 160 t665 t124
private def t667 := Tree.split 10 2 168 t450 t666
private def t668 := Tree.prune 14925568 13 202 t667
private def t669 := Tree.split 20 16384 65536 t668 t655
private def t670 := Tree.split 20 8192 81920 t655 t669
private def t671 := Tree.split 16 1024 1048576 t625 t670
private def t672 := Tree.split 16 512 1049600 t591 t671
private def t673 := Tree.split 22 32768 65536 t672 t672
private def t674 := Tree.prune 331963 11 178 t673
private def t675 := Tree.prune 2301696 12 170 t674
private def t676 := Tree.split 21 16384 65536 t562 t675
private def t677 := Tree.split 18 2048 4096 t404 t676
private def t678 := Tree.prune 197807 9 173 t677
private def t679 := Tree.prune 197889 10 170 t678
private def t680 := Tree.close 986800
private def t681 := Tree.prune 986760 3 15790407 t680
private def t682 := Tree.prune 864262 2 32 t681
private def t683 := Tree.prune 854183 11 16 t682
private def t684 := Tree.prune 198312 2 65568 t683
private def t685 := Tree.prune 5066088 2 5065056 t684
private def t686 := Tree.prune 5065064 10 8 t685
private def t687 := Tree.prune 866330 10 10 t686
private def t688 := Tree.prune 732832 11 18 t687
private def t689 := Tree.prune 212486 8 2 t688
private def t690 := Tree.prune 211482 8 10 t689
private def t691 := Tree.close 2320232
private def t692 := Tree.prune 912488 2 2048 t691
private def t693 := Tree.prune 884097 14 8 t692
private def t694 := Tree.prune 879728 14 136 t693
private def t695 := Tree.prune 866416 6 32768 t694
private def t696 := Tree.prune 864689 3 128 t695
private def t697 := Tree.prune 261760 6 47104 t696
private def t698 := Tree.prune 238246 2 2064 t697
private def t699 := Tree.prune 227862 14 168 t698
private def t700 := Tree.prune 208664 2 10256 t699
private def t701 := Tree.prune 200368 3 2176 t700
private def t702 := Tree.prune 200336 4 8192 t701
private def t703 := Tree.prune 198568 15 8 t702
private def t704 := Tree.prune 198504 6 16562199 t703
private def t705 := Tree.prune 198408 3 16578759 t704
private def t706 := Tree.prune 198312 8 8 t705
private def t707 := Tree.prune 13307664 4 8320 t706
private def t708 := Tree.prune 12832743 11 16 t707
private def t709 := Tree.prune 12829671 2 3946512 t708
private def t710 := Tree.prune 866328 10 8 t709
private def t711 := Tree.prune 732832 11 18 t710
private def t712 := Tree.prune 212640 4 208512 t711
private def t713 := Tree.prune 211867 15 11 t712
private def t714 := Tree.prune 211482 8 10 t713
private def t715 := Tree.split 13 8 64 t714 t41
private def t716 := Tree.split 13 2 72 t690 t715
private def t717 := Tree.split 22 32768 65536 t716 t716
private def t718 := Tree.prune 12828416 13 74 t717
private def t719 := Tree.close 1023648
private def t720 := Tree.prune 1023131 12 32 t719
private def t721 := Tree.prune 1019544 4 15753543 t720
private def t722 := Tree.prune 1019050 2 32 t721
private def t723 := Tree.prune 1015292 7 2 t722
private def t724 := Tree.prune 1015066 14 128 t723
private def t725 := Tree.prune 1010915 1 512 t724
private def t726 := Tree.prune 997052 1 198176 t725
private def t727 := Tree.prune 997048 2 544 t726
private def t728 := Tree.prune 996024 9 4 t727
private def t729 := Tree.prune 12816236 1 12816224 t728
private def t730 := Tree.prune 12816232 2 2592 t729
private def t731 := Tree.prune 9434752 6 8422912 t730
private def t732 := Tree.prune 9302023 2 2720 t731
private def t733 := Tree.prune 995448 6 15765255 t732
private def t734 := Tree.prune 916485 0 512 t733
private def t735 := Tree.prune 864697 15 1 t734
private def t736 := Tree.prune 864441 0 3588 t735
private def t737 := Tree.prune 855815 7 855302 t736
private def t738 := Tree.prune 855814 0 855556 t737
private def t739 := Tree.prune 855720 2 854688 t738
private def t740 := Tree.prune 12816263 14 130 t739
private def t741 := Tree.prune 855046 9 262148 t740
private def t742 := Tree.prune 207528 9 266261 t741
private def t743 := Tree.prune 200583 15 3 t742
private def t744 := Tree.prune 200198 8 2 t743
private def t745 := Tree.close 900192
private def t746 := Tree.prune 884608 6 2048 t745
private def t747 := Tree.prune 882528 14 128 t746
private def t748 := Tree.prune 871966 14 160 t747
private def t749 := Tree.prune 866208 15 32 t748
private def t750 := Tree.prune 866148 6 15894555 t749
private def t751 := Tree.prune 865952 8 160 t750
private def t752 := Tree.prune 856235 4 10 t751
private def t753 := Tree.prune 200592 4 7397454 t752
private def t754 := Tree.prune 9243664 4 7529166 t753
private def t755 := Tree.prune 855313 4 15917774 t754
private def t756 := Tree.split 11 16 32 t755 t285
private def t757 := Tree.split 11 2 48 t744 t756
private def t758 := Tree.split 22 32768 65536 t757 t757
private def t759 := Tree.prune 856251 11 50 t758
private def t760 := Tree.prune 2301696 12 42 t759
private def t761 := Tree.split 21 16384 65536 t718 t760
private def t762 := Tree.prune 724656 11 2 t70
private def t763 := Tree.prune 724616 3 16052551 t762
private def t764 := Tree.prune 339974 2 32 t763
private def t765 := Tree.prune 198312 2 65568 t764
private def t766 := Tree.prune 5066088 2 5065056 t765
private def t767 := Tree.prune 5065064 10 8 t766
private def t768 := Tree.prune 866330 10 10 t767
private def t769 := Tree.prune 732832 11 18 t768
private def t770 := Tree.prune 212486 8 2 t769
private def t771 := Tree.prune 211482 8 10 t770
private def t772 := Tree.prune 880488 2 2048 t691
private def t773 := Tree.prune 753280 14 8 t772
private def t774 := Tree.prune 356464 14 136 t773
private def t775 := Tree.prune 343152 6 32768 t774
private def t776 := Tree.prune 340401 3 128 t775
private def t777 := Tree.prune 261760 6 47104 t776
private def t778 := Tree.prune 238246 2 2064 t777
private def t779 := Tree.prune 227862 14 168 t778
private def t780 := Tree.prune 208664 2 10256 t779
private def t781 := Tree.prune 200368 3 2176 t780
private def t782 := Tree.prune 200336 4 8192 t781
private def t783 := Tree.prune 198568 15 8 t782
private def t784 := Tree.prune 198504 6 16562199 t783
private def t785 := Tree.prune 198408 3 16578759 t784
private def t786 := Tree.prune 198312 8 8 t785
private def t787 := Tree.prune 13307664 4 8320 t786
private def t788 := Tree.prune 12832743 11 16 t787
private def t789 := Tree.prune 12829671 2 3946512 t788
private def t790 := Tree.prune 866328 10 8 t789
private def t791 := Tree.prune 732832 11 18 t790
private def t792 := Tree.prune 212640 4 208512 t791
private def t793 := Tree.prune 211867 15 11 t792
private def t794 := Tree.prune 211482 8 10 t793
private def t795 := Tree.split 13 8 64 t794 t430
private def t796 := Tree.split 13 2 72 t771 t795
private def t797 := Tree.split 22 32768 65536 t796 t796
private def t798 := Tree.prune 12828416 13 74 t797
private def t799 := Tree.close 856231
private def t800 := Tree.prune 728672 12 2 t799
private def t801 := Tree.prune 724633 4 8192 t800
private def t802 := Tree.prune 724568 4 8320 t801
private def t803 := Tree.prune 491136 6 1536 t802
private def t804 := Tree.prune 490747 2 32 t803
private def t805 := Tree.prune 490522 14 128 t804
private def t806 := Tree.prune 472760 2 544 t805
private def t807 := Tree.prune 471736 9 4 t806
private def t808 := Tree.prune 12816232 2 2592 t807
private def t809 := Tree.prune 8910464 6 8422912 t808
private def t810 := Tree.prune 8777735 2 527008 t809
private def t811 := Tree.prune 916481 0 512 t810
private def t812 := Tree.prune 868000 4 77440 t811
private def t813 := Tree.prune 855720 2 854688 t812
private def t814 := Tree.prune 727994 0 526848 t813
private def t815 := Tree.prune 471225 0 16305732 t814
private def t816 := Tree.prune 471160 6 16289543 t815
private def t817 := Tree.prune 340409 15 1 t816
private def t818 := Tree.prune 331800 12 34 t817
private def t819 := Tree.prune 12816263 14 130 t818
private def t820 := Tree.prune 855046 9 262148 t819
private def t821 := Tree.prune 212640 4 208512 t820
private def t822 := Tree.prune 207528 9 266261 t821
private def t823 := Tree.prune 200583 15 3 t822
private def t824 := Tree.prune 200198 8 2 t823
private def t825 := Tree.close 389216
private def t826 := Tree.prune 341920 15 32 t825
private def t827 := Tree.prune 331947 4 11 t826
private def t828 := Tree.prune 200592 4 7397455 t827
private def t829 := Tree.prune 9243664 4 7529423 t828
private def t830 := Tree.split 11 16 32 t829 t285
private def t831 := Tree.split 11 2 48 t824 t830
private def t832 := Tree.split 22 32768 65536 t831 t831
private def t833 := Tree.prune 331963 11 50 t832
private def t834 := Tree.prune 2301696 12 42 t833
private def t835 := Tree.split 21 16384 65536 t798 t834
private def t836 := Tree.split 18 2048 4096 t761 t835
private def t837 := Tree.prune 475008 13 12615754 t836
private def t838 := Tree.prune 12787584 12 2097194 t837
private def t839 := Tree.prune 12783488 11 8242 t838
private def t840 := Tree.prune 9300075 10 43 t839
private def t841 := Tree.prune 8650240 15 43 t840
private def t842 := Tree.prune 855726 8 170 t841
private def t843 := Tree.split 17 1024 1048576 t679 t842
private def t844 := Tree.prune 864443 11 8370 t843
private def t845 := Tree.prune 343231 9 276669 t844
private def t846 := Tree.prune 342203 10 171 t845
private def t847 := Tree.prune 15563776 20 90112 t846
private def t848 := Tree.prune 14935019 20 90368 t847
private def t849 := Tree.prune 13466624 21 81920 t848
private def t850 := Tree.prune 12837867 21 82176 t849
private def t851 := Tree.prune 12836608 12 2097322 t850
private def t852 := Tree.prune 12832512 11 3154166 t851
private def t853 := Tree.prune 12829675 13 12747466 t852
private def t854 := Tree.prune 12813227 14 170 t853
private def t855 := Tree.prune 9436160 15 555 t854
private def t856 := Tree.prune 9305344 22 98304 t855
private def t857 := Tree.prune 9273515 19 4096 t856
private def t858 := Tree.prune 9272320 14 1048830 t857
private def t859 := Tree.prune 9247744 12 2130090 t858
private def t860 := Tree.prune 9243648 11 7529206 t859
private def t861 := Tree.prune 8749227 18 6144 t860
private def t862 := Tree.prune 8650496 22 229888 t861
private def t863 := Tree.prune 8618923 22 230059 t862
private def t864 := Tree.prune 8618155 17 1049600 t863
private def t865 := Tree.prune 8487083 16 1050112 t864
private def t866 := Tree.prune 7175424 20 883968 t865
private def t867 := Tree.prune 5078272 21 875776 t866
private def t868 := Tree.prune 5062912 19 8425472 t867
private def t869 := Tree.prune 4538624 18 8427520 t868
private def t870 := Tree.prune 4415296 12 10518698 t869
private def t871 := Tree.prune 4407552 17 9470976 t870
private def t872 := Tree.prune 4276480 16 9471488 t871
private def t873 := Tree.prune 2957483 19 12636160 t872
private def t874 := Tree.prune 2433195 18 12638208 t873
private def t875 := Tree.prune 2326272 14 9437438 t874
private def t876 := Tree.prune 2302123 17 13681920 t875
private def t877 := Tree.prune 2171051 16 13682432 t876
private def t878 := Tree.prune 984832 19 14741504 t877
private def t879 := Tree.prune 916736 23 256 t878
private def t880 := Tree.prune 883969 14 11666174 t879
private def t881 := Tree.prune 867585 13 15893214 t880
private def t882 := Tree.prune 859393 12 14729450 t881
private def t883 := Tree.prune 855297 11 15917814 t882
private def t884 := Tree.prune 854187 10 524459 t883
private def t885 := Tree.prune 852203 19 14874368 t884
private def t886 := Tree.prune 852155 19 14874432 t885
private def t887 := Tree.prune 852143 19 14874448 t886
private def t888 := Tree.prune 723115 17 15779072 t887
private def t889 := Tree.prune 592043 16 15779584 t888
private def t890 := Tree.prune 460544 18 14743552 t889
private def t891 := Tree.prune 327915 18 14876416 t890
private def t892 := Tree.prune 327867 18 14876480 t891
private def t893 := Tree.prune 327855 18 14876496 t892
private def t894 := Tree.prune 261888 23 131840 t893
private def t895 := Tree.prune 230315 23 132011 t894
private def t896 := Tree.prune 211131 17 16303360 t895
private def t897 := Tree.prune 204560 12 15515883 t896
private def t898 := Tree.prune 204548 12 15515899 t897
private def t899 := Tree.prune 198404 10 16314619 t898
private def t900 := Tree.prune 197547 15 197163 t899
private def t901 := Tree.prune 197376 9 16578813 t900
private def t902 := Tree.prune 197290 8 131242 t901
private def t903 := Tree.prune 196843 17 16317712 t902
private def t904 := Tree.prune 196783 17 16317776 t903
private def t905 := Tree.prune 80059 16 16303872 t904
private def t906 := Tree.prune 65771 16 16318224 t905
private def t907 := Tree.prune 65711 16 16318288 t906

private def cert := t907

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem cert_ok : check cert initial = true := by decide +kernel


end PEqualNP.Outside.L_lib_30475

open PEqualNP.Outside.L_lib_30475

theorem PEqualNP.Outside.L_lib_30475 : (let N : List (List ℕ) := [[1, 8], [2, 3], [3, 10], [4, 5], [5, 12], [6, 7], [7, 14], [0, 9], [9, 16], [1, 10], [11, 18], [3, 12], [13, 20], [5, 14], [15, 22], [7, 8], [17, 18], [9, 18], [19, 20], [11, 20], [21, 22], [13, 22], [8, 23], [15, 16]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  classical
  intro _ M _ hM
  change Apart M
  by_contra hn
  have len : ∀ v < 24, (base.getD v []).length = 2 := by decide +kernel
  have extra (v : ℕ) (hv : v < 24) : ∃ w ∈ M.getD v [], w ∉ base.getD v [] := by
    by_contra! h
    have sub : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset :=
      fun w hw => List.mem_toFinset.mpr (h w (List.mem_toFinset.mp hw))
    have := Finset.card_le_card sub
    have := List.toFinset_card_le (base.getD v [])
    have := len v hv
    have := (hM v hv).2.2
    omega
  let f (v : ℕ) := if hv : v < 24 then (extra v hv).choose else 0
  have spec (v : ℕ) (hv : v < 24) : f v ∈ M.getD v [] ∧ f v ∉ base.getD v [] := by
    simpa [f,hv] using (extra v hv).choose_spec
  apply sound (f := f) (crossing (fun v hv => (hM v hv).1)
    (fun v hv w hw => ((hM v hv).2.1 w hw).1) (fun v hv => (spec v hv).1) hn) cert initial _ cert_ok
  intro v hv
  obtain ⟨hw, hnbase⟩ := spec v hv
  obtain ⟨hlt,hne⟩ := (hM v hv).2.1 _ hw
  exact initial_ok v hv _ hlt hne hnbase
