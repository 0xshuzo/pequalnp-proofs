import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29063

def base : List (List ℕ) := [[1,7],[2,10],[3,11],[4,12],[5,13],[0,6],[0,14],[1,8],[2,9],[1,2],[2,3],[3,4],[4,5],[5,6],[0,15],[0,1]]

def Goal (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
    (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧
    (∀ i j, p i ≠ q j)

def arc (M : List (List ℕ)) (e : ℕ) : Prop := e % 16 ∈ M.getD (e / 16) []

theorem pack (M : List (List ℕ)) (v w : ℕ) (hw : w < 16) :
    arc M (16*v+w) ↔ w ∈ M.getD v [] := by
  unfold arc
  rw [Nat.mul_comm 16 v]
  simp [Nat.add_comm (v*16) w, Nat.mod_eq_of_lt hw,
    Nat.add_mul_div_right w v (by decide : 0 < 16), Nat.div_eq_of_lt hw]

def Good (M : List (List ℕ)) (k : List ℕ) : Prop := (∀ e ∈ k, arc M e) → Goal M

def inside (k s : List ℕ) : Bool :=
  s.all fun v => v < 16 && s.any fun w => w < 16 &&
    ((base.getD v []).contains w || k.contains (16*v+w))

def witness (k a b : List ℕ) : Bool :=
  a.contains 3 && b.contains 10 && inside k a && inside k b && a.all (fun v => !b.contains v)

theorem trajectory (M : List (List ℕ)) (s : List ℕ) (x : ℕ) (hx : x ∈ s)
    (hc : ∀ v ∈ s, ∃ w ∈ s, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p i ∈ s) ∧ ∀ i, p (i+1) ∈ M.getD (p i) [] := by
  let f (v : {v // v ∈ s}) : {v // v ∈ s} :=
    ⟨(hc v v.property).choose, (hc v v.property).choose_spec.1⟩
  let t : ℕ → {v // v ∈ s} := Nat.rec ⟨x,hx⟩ (fun _ y => f y)
  exact ⟨fun i => (t i).val, rfl, fun i => (t i).property,
    fun i => (hc (t i).val (t i).property).choose_spec.2⟩

theorem witness_good (M : List (List ℕ))
    (hb : ∀ v, v < 16 → ∀ w ∈ base.getD v [], w ∈ M.getD v [])
    (k a b : List ℕ) (h : witness k a b) : Good M k := by
  intro hk
  simp only [witness, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨ha,hb'⟩,ia⟩,ib⟩,hd⟩ := h
  have close (s : List ℕ) (hs : inside k s) : ∀ v ∈ s, ∃ w ∈ s, w ∈ M.getD v [] := by
    simp only [inside, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hs
    intro v hv
    obtain ⟨hv',w,hw,hw',he|he⟩ := hs v hv
    · exact ⟨w,hw,hb v hv' w he⟩
    · exact ⟨w,hw,(pack M v w hw').mp (hk _ he)⟩
  obtain ⟨p,hp,pa,pe⟩ := trajectory M a 3 ha (close a ia)
  obtain ⟨q,hq,qb,qe⟩ := trajectory M b 10 hb' (close b ib)
  refine ⟨p,q,hp,hq,fun i => ⟨pe i,qe i⟩,fun i j hij => ?_⟩
  have hn := hd _ (pa i)
  simp at hn
  exact hn (hij ▸ qb j)

def choices (v : ℕ) := (List.range 16).filter fun w => w != v && !(base.getD v []).contains w

def Claim (k : List ℕ) : Prop := ∀ M : List (List ℕ),
  (∀ v, v < 16 → ∀ w ∈ base.getD v [], w ∈ M.getD v []) →
  (∀ v, v < 16 → ∃ w ∈ choices v, arc M (16*v+w)) → Good M k

theorem leaf {k : List ℕ} (a b : List ℕ) (h : witness k a b) : Claim k :=
  fun M hb _ => witness_good M hb k a b h

inductive Known : List (List ℕ) → Prop where
  | nil : Known []
  | cons {k ks} : Claim k → Known ks → Known (k :: ks)

theorem Known.get {ks} (hs : Known ks) : ∀ t ∈ ks, Claim t := by
  induction hs with
  | nil => simp
  | cons h _ ih => simpa only [List.forall_mem_cons] using And.intro h ih

def covers (v : ℕ) (ks : List (List ℕ)) (k : List ℕ) : Bool :=
  v < 16 && (choices v).all fun w => (ks[w]?).any fun t =>
    t.all fun e => e == 16*v+w || k.contains e

theorem branch {ks k} (v : ℕ) (hs : Known ks) (h : covers v ks k) : Claim k := by
  intro M hb hc hk
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨w,hw,he⟩ := hc v h.1
  have hr := h.2 w hw
  cases hh : ks[w]? with
  | none => simp only [hh, Option.any_none, Bool.false_eq_true] at hr
  | some t =>
    simp only [hh, Option.any_some, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.contains_iff_mem] at hr
    apply hs.get t (List.mem_of_getElem? hh) M hb hc
    intro e hem
    rcases hr e hem with rfl | hek
    · exact he
    · exact hk e hek

theorem node0 : Claim [160,242] :=
  leaf [2,3,4,5,6,14,15] [0,1,10] (by decide +kernel)

theorem node1 : Claim [160,243] :=
  leaf [3,4,5,6,14,15] [0,1,10] (by decide +kernel)

theorem node2 : Claim [160,244] :=
  leaf [3,4,5,6,14,15] [0,1,10] (by decide +kernel)

theorem node3 : Claim [160,245] :=
  leaf [3,4,5,6,14,15] [0,1,10] (by decide +kernel)

theorem node4 : Claim [160,246] :=
  leaf [3,4,5,6,14,15] [0,1,10] (by decide +kernel)

theorem node5 : Claim [160,247] :=
  leaf [2,3,4,5,6,7,8,14,15] [0,1,10] (by decide +kernel)

theorem node6 : Claim [160,248] :=
  leaf [2,3,4,5,6,8,14,15] [0,1,10] (by decide +kernel)

theorem node7 : Claim [160,249] :=
  leaf [2,3,4,5,6,9,14,15] [0,1,10] (by decide +kernel)

theorem node8 : Claim [144,160] :=
  leaf [1,2,3,4,5,6,14,15] [0,7,8,9,10] (by decide +kernel)

theorem node9 : Claim [147] :=
  leaf [0,3,5,7,8,9,12] [1,2,4,6,10,11,13,14,15] (by decide +kernel)

theorem node10 : Claim [81,148,160] :=
  leaf [1,2,3,5,12] [0,4,6,7,8,9,10,13] (by decide +kernel)

theorem node11 : Claim [97,149,160] :=
  leaf [1,2,3,4,6,13] [0,5,7,8,9,10] (by decide +kernel)

theorem node12 : Claim [81,150,160] :=
  leaf [1,2,3,4,5] [0,6,7,8,9,10] (by decide +kernel)

theorem node13 : Claim [151,160] :=
  leaf [1,2,3,4,5,6,14,15] [0,7,8,9,10] (by decide +kernel)

theorem node14 : Claim [152,160] :=
  leaf [1,2,3,4,5,6,14,15] [0,7,8,9,10] (by decide +kernel)

theorem node15 : Claim [154,160] :=
  leaf [1,2,3,4,5,6,14,15] [0,7,8,9,10] (by decide +kernel)

theorem node16 : Claim [81,155,160] :=
  leaf [1,2,3,5,12] [0,4,6,7,8,9,10,11,13] (by decide +kernel)

theorem node17 : Claim [97,156,160] :=
  leaf [1,2,3,4,6,13] [0,5,7,8,9,10,12] (by decide +kernel)

theorem node18 : Claim [81,157,160] :=
  leaf [1,2,3,4,5] [0,6,7,8,9,10,13] (by decide +kernel)

theorem node19 : Claim [81,158,160] :=
  leaf [1,2,3,4,5] [0,7,8,9,10,14] (by decide +kernel)

theorem node20 : Claim [81,159,160] :=
  leaf [1,2,3,4,5] [0,7,8,9,10,15] (by decide +kernel)

theorem node21 : Claim [81,97,160] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node10 (.cons node11 (.cons node12 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node16 (.cons node17 (.cons node18 (.cons node19 (.cons node20 .nil)))))))))))))))) (by decide +kernel)

theorem node22 : Claim [82,160] :=
  leaf [2,3,4,5] [0,1,10] (by decide +kernel)

theorem node23 : Claim [83,160] :=
  leaf [3,4,5] [0,1,10] (by decide +kernel)

theorem node24 : Claim [84,160] :=
  leaf [3,4,5] [0,1,10] (by decide +kernel)

theorem node25 : Claim [87,160] :=
  leaf [2,3,4,5,7,8] [0,1,10] (by decide +kernel)

theorem node26 : Claim [88,160] :=
  leaf [2,3,4,5,8] [0,1,10] (by decide +kernel)

theorem node27 : Claim [89,160] :=
  leaf [2,3,4,5,9] [0,1,10] (by decide +kernel)

theorem node28 : Claim [97,148,160,208] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10,13] (by decide +kernel)

theorem node29 : Claim [64,97,148,160] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10] (by decide +kernel)

theorem node30 : Claim [16,250] :=
  leaf [0,1,3,5,12] [2,4,6,10,11,13,14,15] (by decide +kernel)

theorem node31 : Claim [19,250] :=
  leaf [0,1,3,5,12] [2,4,6,10,11,13,14,15] (by decide +kernel)

theorem node32 : Claim [20,176] :=
  leaf [1,3,4,5,6,14,15] [0,2,7,8,10,11] (by decide +kernel)

theorem node33 : Claim [148,177] :=
  leaf [0,3,4,5,7,8,9] [1,2,10,11] (by decide +kernel)

theorem node34 : Claim [148,178] :=
  leaf [0,3,4,5,7,8,9] [2,10,11] (by decide +kernel)

theorem node35 : Claim [20,181] :=
  leaf [1,3,4,6,13,14,15] [0,2,5,7,8,10,11] (by decide +kernel)

theorem node36 : Claim [97,148,182] :=
  leaf [0,3,4,5,7,8,9] [1,2,6,10,11] (by decide +kernel)

theorem node37 : Claim [20,183] :=
  leaf [0,1,3,4,5] [2,7,8,10,11] (by decide +kernel)

theorem node38 : Claim [20,184] :=
  leaf [0,1,3,4,5] [2,8,10,11] (by decide +kernel)

theorem node39 : Claim [20,185] :=
  leaf [0,1,3,4,5] [2,9,10,11] (by decide +kernel)

theorem node40 : Claim [148,186] :=
  leaf [0,3,4,5,7,8,9] [2,10,11] (by decide +kernel)

theorem node41 : Claim [20,188] :=
  leaf [1,3,4,6,13,14,15] [0,2,5,7,8,10,11,12] (by decide +kernel)

theorem node42 : Claim [148,189,209] :=
  leaf [0,3,4,5,7,8,9] [1,2,10,11,13] (by decide +kernel)

theorem node43 : Claim [148,190,225] :=
  leaf [0,3,4,5,7,8,9] [1,2,10,11,14] (by decide +kernel)

theorem node44 : Claim [148,191] :=
  leaf [0,3,4,5,7,8,9] [1,2,10,11,15] (by decide +kernel)

theorem node45 : Claim [20,97,148,209,225] :=
  branch 11 (.cons node32 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node35 (.cons node36 (.cons node37 (.cons node38 (.cons node39 (.cons node40 (.cons node0 (.cons node41 (.cons node42 (.cons node43 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node46 : Claim [21,250] :=
  leaf [0,1,3,5,12] [2,4,6,10,11,13,14,15] (by decide +kernel)

theorem node47 : Claim [22,160,176] :=
  leaf [1,3,4,5,6,14,15] [0,2,7,8,10,11] (by decide +kernel)

theorem node48 : Claim [90,148,181] :=
  leaf [0,3,4,6,7,8,9,13] [2,5,10,11] (by decide +kernel)

theorem node49 : Claim [22,183] :=
  leaf [0,1,3,4,5,6] [2,7,8,10,11] (by decide +kernel)

theorem node50 : Claim [22,184] :=
  leaf [0,1,3,4,5,6] [2,8,10,11] (by decide +kernel)

theorem node51 : Claim [22,185] :=
  leaf [0,1,3,4,5,6] [2,9,10,11] (by decide +kernel)

theorem node52 : Claim [22,188] :=
  leaf [1,3,4,6,13,14,15] [0,2,5,7,8,10,11,12] (by decide +kernel)

theorem node53 : Claim [22,90,97,148,160,209,225] :=
  branch 11 (.cons node47 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node48 (.cons node36 (.cons node49 (.cons node50 (.cons node51 (.cons node40 (.cons node0 (.cons node52 (.cons node42 (.cons node43 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node54 : Claim [23,250] :=
  leaf [0,1,3,5,7,12] [2,4,6,10,11,13,14,15] (by decide +kernel)

theorem node55 : Claim [24,250] :=
  leaf [0,1,3,5,8,9,12] [2,4,6,10,11,13,14,15] (by decide +kernel)

theorem node56 : Claim [25,250] :=
  leaf [0,1,3,5,9,12] [2,4,6,10,11,13,14,15] (by decide +kernel)

theorem node57 : Claim [27,32] :=
  leaf [1,3,4,5,6,11,14,15] [0,2,7,8,10] (by decide +kernel)

theorem node58 : Claim [33,148] :=
  leaf [0,3,4,5,7,8,9] [1,2,10] (by decide +kernel)

theorem node59 : Claim [27,36,250] :=
  leaf [0,1,3,5,11,12] [2,4,6,10,13,14,15] (by decide +kernel)

theorem node60 : Claim [27,37] :=
  leaf [1,3,4,6,11,13,14,15] [0,2,5,7,8,10] (by decide +kernel)

theorem node61 : Claim [38,97,148] :=
  leaf [0,3,4,5,7,8,9] [1,2,6,10] (by decide +kernel)

theorem node62 : Claim [27,39] :=
  leaf [0,1,3,4,5,11] [2,7,8,10] (by decide +kernel)

theorem node63 : Claim [27,40] :=
  leaf [0,1,3,4,5,11] [2,8,10] (by decide +kernel)

theorem node64 : Claim [27,41] :=
  leaf [0,1,3,4,5,11] [2,9,10] (by decide +kernel)

theorem node65 : Claim [42,148] :=
  leaf [0,3,4,5,7,8,9] [2,10] (by decide +kernel)

theorem node66 : Claim [27,44] :=
  leaf [1,3,4,6,11,13,14,15] [0,2,5,7,8,10,12] (by decide +kernel)

theorem node67 : Claim [45,148,209] :=
  leaf [0,3,4,5,7,8,9] [1,2,10,13] (by decide +kernel)

theorem node68 : Claim [46,148,225] :=
  leaf [0,3,4,5,7,8,9] [1,2,10,14] (by decide +kernel)

theorem node69 : Claim [47,148] :=
  leaf [0,3,4,5,7,8,9] [1,2,10,15] (by decide +kernel)

theorem node70 : Claim [27,97,148,209,225,250] :=
  branch 2 (.cons node57 (.cons node58 (.cons node0 (.cons node0 (.cons node59 (.cons node60 (.cons node61 (.cons node62 (.cons node63 (.cons node64 (.cons node65 (.cons node0 (.cons node66 (.cons node67 (.cons node68 (.cons node69 .nil)))))))))))))))) (by decide +kernel)

theorem node71 : Claim [28,250] :=
  leaf [0,1,3,5,12] [2,4,6,10,11,13,14,15] (by decide +kernel)

theorem node72 : Claim [29,176] :=
  leaf [1,3,4,5,6,13,14,15] [0,2,7,8,10,11] (by decide +kernel)

theorem node73 : Claim [29,183] :=
  leaf [0,1,3,4,5,13] [2,7,8,10,11] (by decide +kernel)

theorem node74 : Claim [29,184] :=
  leaf [0,1,3,4,5,13] [2,8,10,11] (by decide +kernel)

theorem node75 : Claim [29,185] :=
  leaf [0,1,3,4,5,13] [2,9,10,11] (by decide +kernel)

theorem node76 : Claim [29,188] :=
  leaf [1,3,4,6,13,14,15] [0,2,5,7,8,10,11,12] (by decide +kernel)

theorem node77 : Claim [29,90,97,148,209,225] :=
  branch 11 (.cons node72 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node48 (.cons node36 (.cons node73 (.cons node74 (.cons node75 (.cons node40 (.cons node0 (.cons node76 (.cons node42 (.cons node43 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node78 : Claim [30,160,176,225] :=
  leaf [1,3,4,5,6,14] [0,2,7,8,10,11] (by decide +kernel)

theorem node79 : Claim [30,183] :=
  leaf [0,1,3,4,5,14] [2,7,8,10,11] (by decide +kernel)

theorem node80 : Claim [30,184] :=
  leaf [0,1,3,4,5,14] [2,8,10,11] (by decide +kernel)

theorem node81 : Claim [30,185] :=
  leaf [0,1,3,4,5,14] [2,9,10,11] (by decide +kernel)

theorem node82 : Claim [30,188] :=
  leaf [1,3,4,6,13,14,15] [0,2,5,7,8,10,11,12] (by decide +kernel)

theorem node83 : Claim [30,90,97,148,160,209,225] :=
  branch 11 (.cons node78 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node48 (.cons node36 (.cons node79 (.cons node80 (.cons node81 (.cons node40 (.cons node0 (.cons node82 (.cons node42 (.cons node43 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node84 : Claim [31,65,160,176] :=
  leaf [1,3,4,15] [0,2,7,8,10,11] (by decide +kernel)

theorem node85 : Claim [31,183] :=
  leaf [0,1,3,4,5,15] [2,7,8,10,11] (by decide +kernel)

theorem node86 : Claim [31,184] :=
  leaf [0,1,3,4,5,15] [2,8,10,11] (by decide +kernel)

theorem node87 : Claim [31,185] :=
  leaf [0,1,3,4,5,15] [2,9,10,11] (by decide +kernel)

theorem node88 : Claim [31,188] :=
  leaf [1,3,4,6,13,14,15] [0,2,5,7,8,10,11,12] (by decide +kernel)

theorem node89 : Claim [31,65,90,97,148,160,209,225] :=
  branch 11 (.cons node84 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node48 (.cons node36 (.cons node85 (.cons node86 (.cons node87 (.cons node40 (.cons node0 (.cons node88 (.cons node42 (.cons node43 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node90 : Claim [65,90,97,148,160,209,225,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node45 (.cons node46 (.cons node53 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node70 (.cons node71 (.cons node77 (.cons node83 (.cons node89 .nil)))))))))))))))) (by decide +kernel)

theorem node91 : Claim [66,160] :=
  leaf [2,3,4] [0,1,10] (by decide +kernel)

theorem node92 : Claim [67,160] :=
  leaf [3,4] [0,1,10] (by decide +kernel)

theorem node93 : Claim [29,70,250] :=
  leaf [0,1,3,5,12,13] [2,4,6,10,11,14,15] (by decide +kernel)

theorem node94 : Claim [31,97,160,176] :=
  leaf [1,3,4,5,6,15] [0,2,7,8,10,11] (by decide +kernel)

theorem node95 : Claim [31,90,97,148,160,209,225] :=
  branch 11 (.cons node94 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node48 (.cons node36 (.cons node85 (.cons node86 (.cons node87 (.cons node40 (.cons node0 (.cons node88 (.cons node42 (.cons node43 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node96 : Claim [70,90,97,148,160,209,225,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node45 (.cons node46 (.cons node53 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node70 (.cons node71 (.cons node93 (.cons node83 (.cons node95 .nil)))))))))))))))) (by decide +kernel)

theorem node97 : Claim [71,160] :=
  leaf [2,3,4,7,8] [0,1,10] (by decide +kernel)

theorem node98 : Claim [72,160] :=
  leaf [2,3,4,8] [0,1,10] (by decide +kernel)

theorem node99 : Claim [73,160] :=
  leaf [2,3,4,9] [0,1,10] (by decide +kernel)

theorem node100 : Claim [74,97,148,160] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10] (by decide +kernel)

theorem node101 : Claim [75,160] :=
  leaf [3,4,11] [0,1,10] (by decide +kernel)

theorem node102 : Claim [76,160] :=
  leaf [3,4,12] [0,1,10] (by decide +kernel)

theorem node103 : Claim [78,97,148,160] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10,14] (by decide +kernel)

theorem node104 : Claim [79,97,148,160] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10,15] (by decide +kernel)

theorem node105 : Claim [90,97,148,160,209,225,250] :=
  branch 4 (.cons node29 (.cons node90 (.cons node91 (.cons node92 (.cons node0 (.cons node0 (.cons node96 (.cons node97 (.cons node98 (.cons node99 (.cons node100 (.cons node101 (.cons node102 (.cons node0 (.cons node103 (.cons node104 .nil)))))))))))))))) (by decide +kernel)

theorem node106 : Claim [160,210] :=
  leaf [2,3,4,13] [0,1,10] (by decide +kernel)

theorem node107 : Claim [160,211] :=
  leaf [3,4,13] [0,1,10] (by decide +kernel)

theorem node108 : Claim [160,212] :=
  leaf [3,4,13] [0,1,10] (by decide +kernel)

theorem node109 : Claim [160,215] :=
  leaf [2,3,4,7,8,13] [0,1,10] (by decide +kernel)

theorem node110 : Claim [160,216] :=
  leaf [2,3,4,8,13] [0,1,10] (by decide +kernel)

theorem node111 : Claim [160,217] :=
  leaf [2,3,4,9,13] [0,1,10] (by decide +kernel)

theorem node112 : Claim [97,148,160,218] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10,13] (by decide +kernel)

theorem node113 : Claim [160,219] :=
  leaf [3,4,11,13] [0,1,10] (by decide +kernel)

theorem node114 : Claim [160,220] :=
  leaf [3,4,12,13] [0,1,10] (by decide +kernel)

theorem node115 : Claim [97,148,160,222] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10,13,14] (by decide +kernel)

theorem node116 : Claim [97,148,160,223] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10,13,15] (by decide +kernel)

theorem node117 : Claim [90,97,148,160,225,250] :=
  branch 13 (.cons node28 (.cons node105 (.cons node106 (.cons node107 (.cons node108 (.cons node0 (.cons node0 (.cons node109 (.cons node110 (.cons node111 (.cons node112 (.cons node113 (.cons node114 (.cons node0 (.cons node115 (.cons node116 .nil)))))))))))))))) (by decide +kernel)

theorem node118 : Claim [150,177] :=
  leaf [0,3,4,5,6,7,8,9] [1,2,10,11] (by decide +kernel)

theorem node119 : Claim [20,178] :=
  leaf [0,1,3,4,5] [2,10,11] (by decide +kernel)

theorem node120 : Claim [20,182,250] :=
  leaf [0,1,3,4,5] [2,6,10,11,14,15] (by decide +kernel)

theorem node121 : Claim [20,186] :=
  leaf [0,1,3,4,5] [2,10,11] (by decide +kernel)

theorem node122 : Claim [20,189,250] :=
  leaf [0,1,3,4,5] [2,6,10,11,13,14,15] (by decide +kernel)

theorem node123 : Claim [20,190,250] :=
  leaf [0,1,3,4,5] [2,10,11,14,15] (by decide +kernel)

theorem node124 : Claim [20,191,250] :=
  leaf [0,1,3,4,5] [2,10,11,15] (by decide +kernel)

theorem node125 : Claim [20,150,250] :=
  branch 11 (.cons node32 (.cons node118 (.cons node119 (.cons node0 (.cons node0 (.cons node35 (.cons node120 (.cons node37 (.cons node38 (.cons node39 (.cons node121 (.cons node0 (.cons node41 (.cons node122 (.cons node123 (.cons node124 .nil)))))))))))))))) (by decide +kernel)

theorem node126 : Claim [22,160,208] :=
  leaf [1,3,5,6,12,14,15] [0,2,4,7,8,10,11,13] (by decide +kernel)

theorem node127 : Claim [33,150] :=
  leaf [0,3,4,5,6,7,8,9] [1,2,10] (by decide +kernel)

theorem node128 : Claim [27,38,250] :=
  leaf [0,1,3,4,5,11] [2,6,10,14,15] (by decide +kernel)

theorem node129 : Claim [27,42] :=
  leaf [0,1,3,4,5,11] [2,10] (by decide +kernel)

theorem node130 : Claim [27,45,250] :=
  leaf [0,1,3,4,5,11] [2,6,10,13,14,15] (by decide +kernel)

theorem node131 : Claim [27,46,250] :=
  leaf [0,1,3,4,5,11] [2,10,14,15] (by decide +kernel)

theorem node132 : Claim [27,47,250] :=
  leaf [0,1,3,4,5,11] [2,10,15] (by decide +kernel)

theorem node133 : Claim [27,150,250] :=
  branch 2 (.cons node57 (.cons node127 (.cons node0 (.cons node0 (.cons node59 (.cons node60 (.cons node128 (.cons node62 (.cons node63 (.cons node64 (.cons node129 (.cons node0 (.cons node66 (.cons node130 (.cons node131 (.cons node132 .nil)))))))))))))))) (by decide +kernel)

theorem node134 : Claim [29,64,160] :=
  leaf [1,3,5,6,12,13,14,15] [0,2,4,7,8,10,11] (by decide +kernel)

theorem node135 : Claim [30,64,97,160] :=
  leaf [1,3,5,6,12,14,15] [0,2,4,7,8,10,11] (by decide +kernel)

theorem node136 : Claim [31,64,97,160] :=
  leaf [1,3,5,6,12,15] [0,2,4,7,8,10,11] (by decide +kernel)

theorem node137 : Claim [64,97,150,160,208,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node125 (.cons node46 (.cons node126 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node133 (.cons node71 (.cons node134 (.cons node135 (.cons node136 .nil)))))))))))))))) (by decide +kernel)

theorem node138 : Claim [65,150,160] :=
  leaf [1,2,3,4] [0,6,7,8,9,10] (by decide +kernel)

theorem node139 : Claim [30,97,160,208] :=
  leaf [1,3,5,6,12,14,15] [0,2,4,7,8,10,11,13] (by decide +kernel)

theorem node140 : Claim [31,97,160,208] :=
  leaf [1,3,5,6,12,15] [0,2,4,7,8,10,11,13] (by decide +kernel)

theorem node141 : Claim [70,97,150,160,208,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node125 (.cons node46 (.cons node126 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node133 (.cons node71 (.cons node93 (.cons node139 (.cons node140 .nil)))))))))))))))) (by decide +kernel)

theorem node142 : Claim [74,150] :=
  leaf [0,3,5,6,7,8,9,12] [2,4,10,11] (by decide +kernel)

theorem node143 : Claim [78,150,160] :=
  leaf [1,2,3,4,14,15] [0,6,7,8,9,10] (by decide +kernel)

theorem node144 : Claim [79,150,160] :=
  leaf [1,2,3,4,15] [0,6,7,8,9,10] (by decide +kernel)

theorem node145 : Claim [97,150,160,208,250] :=
  branch 4 (.cons node137 (.cons node138 (.cons node91 (.cons node92 (.cons node0 (.cons node0 (.cons node141 (.cons node97 (.cons node98 (.cons node99 (.cons node142 (.cons node101 (.cons node102 (.cons node0 (.cons node143 (.cons node144 .nil)))))))))))))))) (by decide +kernel)

theorem node146 : Claim [150,160,209] :=
  leaf [1,2,3,4,13] [0,6,7,8,9,10] (by decide +kernel)

theorem node147 : Claim [150,218] :=
  leaf [0,3,5,6,7,8,9,12] [2,4,10,11,13] (by decide +kernel)

theorem node148 : Claim [150,160,222] :=
  leaf [1,2,3,4,13,14,15] [0,6,7,8,9,10] (by decide +kernel)

theorem node149 : Claim [150,160,223] :=
  leaf [1,2,3,4,13,15] [0,6,7,8,9,10] (by decide +kernel)

theorem node150 : Claim [97,150,160,250] :=
  branch 13 (.cons node145 (.cons node146 (.cons node106 (.cons node107 (.cons node108 (.cons node0 (.cons node0 (.cons node109 (.cons node110 (.cons node111 (.cons node147 (.cons node113 (.cons node114 (.cons node0 (.cons node148 (.cons node149 .nil)))))))))))))))) (by decide +kernel)

theorem node151 : Claim [97,155,160,208] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10,11,13] (by decide +kernel)

theorem node152 : Claim [64,97,155,160] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10,11] (by decide +kernel)

theorem node153 : Claim [20,32] :=
  leaf [1,3,4,5,6,14,15] [0,2,7,8,10] (by decide +kernel)

theorem node154 : Claim [33,155] :=
  leaf [0,3,4,5,7,8,9,11] [1,2,10] (by decide +kernel)

theorem node155 : Claim [36,65,155] :=
  leaf [0,3,5,7,8,9,11,12] [1,2,4,10] (by decide +kernel)

theorem node156 : Claim [20,37] :=
  leaf [1,3,4,6,13,14,15] [0,2,5,7,8,10] (by decide +kernel)

theorem node157 : Claim [38,97,155] :=
  leaf [0,3,4,5,7,8,9,11] [1,2,6,10] (by decide +kernel)

theorem node158 : Claim [20,39] :=
  leaf [0,1,3,4,5] [2,7,8,10] (by decide +kernel)

theorem node159 : Claim [20,40] :=
  leaf [0,1,3,4,5] [2,8,10] (by decide +kernel)

theorem node160 : Claim [20,41] :=
  leaf [0,1,3,4,5] [2,9,10] (by decide +kernel)

theorem node161 : Claim [42,155] :=
  leaf [0,3,4,5,7,8,9,11] [2,10] (by decide +kernel)

theorem node162 : Claim [20,44] :=
  leaf [1,3,4,6,13,14,15] [0,2,5,7,8,10,12] (by decide +kernel)

theorem node163 : Claim [45,155,209] :=
  leaf [0,3,4,5,7,8,9,11] [1,2,10,13] (by decide +kernel)

theorem node164 : Claim [46,155,225] :=
  leaf [0,3,4,5,7,8,9,11] [1,2,10,14] (by decide +kernel)

theorem node165 : Claim [47,155] :=
  leaf [0,3,4,5,7,8,9,11] [1,2,10,15] (by decide +kernel)

theorem node166 : Claim [20,65,97,155,209,225] :=
  branch 2 (.cons node153 (.cons node154 (.cons node0 (.cons node0 (.cons node155 (.cons node156 (.cons node157 (.cons node158 (.cons node159 (.cons node160 (.cons node161 (.cons node0 (.cons node162 (.cons node163 (.cons node164 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node167 : Claim [22,32,160] :=
  leaf [1,3,4,5,6,14,15] [0,2,7,8,10] (by decide +kernel)

theorem node168 : Claim [37,90,155] :=
  leaf [0,3,4,6,7,8,9,11,13] [2,5,10] (by decide +kernel)

theorem node169 : Claim [22,39] :=
  leaf [0,1,3,4,5,6] [2,7,8,10] (by decide +kernel)

theorem node170 : Claim [22,40] :=
  leaf [0,1,3,4,5,6] [2,8,10] (by decide +kernel)

theorem node171 : Claim [22,41] :=
  leaf [0,1,3,4,5,6] [2,9,10] (by decide +kernel)

theorem node172 : Claim [22,44] :=
  leaf [1,3,4,6,13,14,15] [0,2,5,7,8,10,12] (by decide +kernel)

theorem node173 : Claim [22,65,90,97,155,160,209,225] :=
  branch 2 (.cons node167 (.cons node154 (.cons node0 (.cons node0 (.cons node155 (.cons node168 (.cons node157 (.cons node169 (.cons node170 (.cons node171 (.cons node161 (.cons node0 (.cons node172 (.cons node163 (.cons node164 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node174 : Claim [27,155,250] :=
  branch 2 (.cons node57 (.cons node154 (.cons node0 (.cons node0 (.cons node59 (.cons node60 (.cons node128 (.cons node62 (.cons node63 (.cons node64 (.cons node129 (.cons node0 (.cons node66 (.cons node130 (.cons node131 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node175 : Claim [29,32,65,160] :=
  leaf [1,3,4,5,6,13,14,15] [0,2,7,8,10] (by decide +kernel)

theorem node176 : Claim [29,39,209] :=
  leaf [0,1,3,4,5,13] [2,7,8,10] (by decide +kernel)

theorem node177 : Claim [29,40,209] :=
  leaf [0,1,3,4,5,13] [2,8,10] (by decide +kernel)

theorem node178 : Claim [29,41,209] :=
  leaf [0,1,3,4,5,13] [2,9,10] (by decide +kernel)

theorem node179 : Claim [29,44] :=
  leaf [1,3,4,6,13,14,15] [0,2,5,7,8,10,12] (by decide +kernel)

theorem node180 : Claim [29,65,90,97,155,160,209,225] :=
  branch 2 (.cons node175 (.cons node154 (.cons node0 (.cons node0 (.cons node155 (.cons node168 (.cons node157 (.cons node176 (.cons node177 (.cons node178 (.cons node161 (.cons node0 (.cons node179 (.cons node163 (.cons node164 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node181 : Claim [30,32,160,225] :=
  leaf [1,3,4,5,6,14] [0,2,7,8,10] (by decide +kernel)

theorem node182 : Claim [30,39] :=
  leaf [0,1,3,4,5,14] [2,7,8,10] (by decide +kernel)

theorem node183 : Claim [30,40] :=
  leaf [0,1,3,4,5,14] [2,8,10] (by decide +kernel)

theorem node184 : Claim [30,41] :=
  leaf [0,1,3,4,5,14] [2,9,10] (by decide +kernel)

theorem node185 : Claim [30,44] :=
  leaf [1,3,4,6,13,14,15] [0,2,5,7,8,10,12] (by decide +kernel)

theorem node186 : Claim [30,65,90,97,155,160,209,225] :=
  branch 2 (.cons node181 (.cons node154 (.cons node0 (.cons node0 (.cons node155 (.cons node168 (.cons node157 (.cons node182 (.cons node183 (.cons node184 (.cons node161 (.cons node0 (.cons node185 (.cons node163 (.cons node164 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node187 : Claim [31,32,65,160] :=
  leaf [1,3,4,15] [0,2,7,8,10] (by decide +kernel)

theorem node188 : Claim [31,39] :=
  leaf [0,1,3,4,5,15] [2,7,8,10] (by decide +kernel)

theorem node189 : Claim [31,40] :=
  leaf [0,1,3,4,5,15] [2,8,10] (by decide +kernel)

theorem node190 : Claim [31,41] :=
  leaf [0,1,3,4,5,15] [2,9,10] (by decide +kernel)

theorem node191 : Claim [31,44] :=
  leaf [1,3,4,6,13,14,15] [0,2,5,7,8,10,12] (by decide +kernel)

theorem node192 : Claim [31,65,90,97,155,160,209,225] :=
  branch 2 (.cons node187 (.cons node154 (.cons node0 (.cons node0 (.cons node155 (.cons node168 (.cons node157 (.cons node188 (.cons node189 (.cons node190 (.cons node161 (.cons node0 (.cons node191 (.cons node163 (.cons node164 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node193 : Claim [65,90,97,155,160,209,225,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node166 (.cons node46 (.cons node173 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node174 (.cons node71 (.cons node180 (.cons node186 (.cons node192 .nil)))))))))))))))) (by decide +kernel)

theorem node194 : Claim [36,155,225] :=
  leaf [0,3,5,7,8,9,11,12] [1,2,4,6,10,13,14] (by decide +kernel)

theorem node195 : Claim [20,97,155,209,225] :=
  branch 2 (.cons node153 (.cons node154 (.cons node0 (.cons node0 (.cons node194 (.cons node156 (.cons node157 (.cons node158 (.cons node159 (.cons node160 (.cons node161 (.cons node0 (.cons node162 (.cons node163 (.cons node164 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node196 : Claim [22,90,97,155,160,209,225] :=
  branch 2 (.cons node167 (.cons node154 (.cons node0 (.cons node0 (.cons node194 (.cons node168 (.cons node157 (.cons node169 (.cons node170 (.cons node171 (.cons node161 (.cons node0 (.cons node172 (.cons node163 (.cons node164 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node197 : Claim [30,90,97,155,160,209,225] :=
  branch 2 (.cons node181 (.cons node154 (.cons node0 (.cons node0 (.cons node194 (.cons node168 (.cons node157 (.cons node182 (.cons node183 (.cons node184 (.cons node161 (.cons node0 (.cons node185 (.cons node163 (.cons node164 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node198 : Claim [31,32,97,160] :=
  leaf [1,3,4,5,6,15] [0,2,7,8,10] (by decide +kernel)

theorem node199 : Claim [31,90,97,155,160,209,225] :=
  branch 2 (.cons node198 (.cons node154 (.cons node0 (.cons node0 (.cons node194 (.cons node168 (.cons node157 (.cons node188 (.cons node189 (.cons node190 (.cons node161 (.cons node0 (.cons node191 (.cons node163 (.cons node164 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node200 : Claim [70,90,97,155,160,209,225,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node195 (.cons node46 (.cons node196 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node174 (.cons node71 (.cons node93 (.cons node197 (.cons node199 .nil)))))))))))))))) (by decide +kernel)

theorem node201 : Claim [74,97,155,160] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10,11] (by decide +kernel)

theorem node202 : Claim [78,97,155,160] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10,11,14] (by decide +kernel)

theorem node203 : Claim [79,97,155,160] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10,11,15] (by decide +kernel)

theorem node204 : Claim [90,97,155,160,209,225,250] :=
  branch 4 (.cons node152 (.cons node193 (.cons node91 (.cons node92 (.cons node0 (.cons node0 (.cons node200 (.cons node97 (.cons node98 (.cons node99 (.cons node201 (.cons node101 (.cons node102 (.cons node0 (.cons node202 (.cons node203 .nil)))))))))))))))) (by decide +kernel)

theorem node205 : Claim [97,155,160,218] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10,11,13] (by decide +kernel)

theorem node206 : Claim [97,155,160,222] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10,11,13,14] (by decide +kernel)

theorem node207 : Claim [97,155,160,223] :=
  leaf [1,2,3,5,6,12] [0,4,7,8,9,10,11,13,15] (by decide +kernel)

theorem node208 : Claim [90,97,155,160,225,250] :=
  branch 13 (.cons node151 (.cons node204 (.cons node106 (.cons node107 (.cons node108 (.cons node0 (.cons node0 (.cons node109 (.cons node110 (.cons node111 (.cons node205 (.cons node113 (.cons node114 (.cons node0 (.cons node206 (.cons node207 .nil)))))))))))))))) (by decide +kernel)

theorem node209 : Claim [157,177] :=
  leaf [0,3,4,5,7,8,9,13] [1,2,10,11] (by decide +kernel)

theorem node210 : Claim [20,157,250] :=
  branch 11 (.cons node32 (.cons node209 (.cons node119 (.cons node0 (.cons node0 (.cons node35 (.cons node120 (.cons node37 (.cons node38 (.cons node39 (.cons node121 (.cons node0 (.cons node41 (.cons node122 (.cons node123 (.cons node124 .nil)))))))))))))))) (by decide +kernel)

theorem node211 : Claim [22,64,160] :=
  leaf [1,3,5,6,12,14,15] [0,2,4,7,8,10,11] (by decide +kernel)

theorem node212 : Claim [33,157] :=
  leaf [0,3,4,5,7,8,9,13] [1,2,10] (by decide +kernel)

theorem node213 : Claim [27,157,250] :=
  branch 2 (.cons node57 (.cons node212 (.cons node0 (.cons node0 (.cons node59 (.cons node60 (.cons node128 (.cons node62 (.cons node63 (.cons node64 (.cons node129 (.cons node0 (.cons node66 (.cons node130 (.cons node131 (.cons node132 .nil)))))))))))))))) (by decide +kernel)

theorem node214 : Claim [64,97,157,160,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node210 (.cons node46 (.cons node211 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node213 (.cons node71 (.cons node134 (.cons node135 (.cons node136 .nil)))))))))))))))) (by decide +kernel)

theorem node215 : Claim [65,157,160] :=
  leaf [1,2,3,4] [0,5,7,8,9,10,13] (by decide +kernel)

theorem node216 : Claim [70,157,160] :=
  leaf [1,2,3,4,6,14,15] [0,5,7,8,9,10,13] (by decide +kernel)

theorem node217 : Claim [74,157] :=
  leaf [0,3,5,7,8,9,12,13] [2,4,10,11] (by decide +kernel)

theorem node218 : Claim [78,157,160] :=
  leaf [1,2,3,4,14,15] [0,5,7,8,9,10,13] (by decide +kernel)

theorem node219 : Claim [79,157,160] :=
  leaf [1,2,3,4,15] [0,5,7,8,9,10,13] (by decide +kernel)

theorem node220 : Claim [97,157,160,250] :=
  branch 4 (.cons node214 (.cons node215 (.cons node91 (.cons node92 (.cons node0 (.cons node0 (.cons node216 (.cons node97 (.cons node98 (.cons node99 (.cons node217 (.cons node101 (.cons node102 (.cons node0 (.cons node218 (.cons node219 .nil)))))))))))))))) (by decide +kernel)

theorem node221 : Claim [97,158,160] :=
  leaf [1,2,3,4,5,6] [0,7,8,9,10,14] (by decide +kernel)

theorem node222 : Claim [97,159,160] :=
  leaf [1,2,3,4,5,6] [0,7,8,9,10,15] (by decide +kernel)

theorem node223 : Claim [90,97,160,225,250] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node117 (.cons node11 (.cons node150 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node208 (.cons node17 (.cons node220 (.cons node221 (.cons node222 .nil)))))))))))))))) (by decide +kernel)

theorem node224 : Claim [91,160] :=
  leaf [3,4,5,11] [0,1,10] (by decide +kernel)

theorem node225 : Claim [92,160] :=
  leaf [3,4,5,12] [0,1,10] (by decide +kernel)

theorem node226 : Claim [93,160] :=
  leaf [3,4,5,13] [0,1,10] (by decide +kernel)

theorem node227 : Claim [94,148,160] :=
  leaf [1,2,3,5,12,14,15] [0,4,6,7,8,9,10,13] (by decide +kernel)

theorem node228 : Claim [94,150,160] :=
  leaf [1,2,3,4,5,14,15] [0,6,7,8,9,10] (by decide +kernel)

theorem node229 : Claim [94,155,160] :=
  leaf [1,2,3,5,12,14,15] [0,4,6,7,8,9,10,11,13] (by decide +kernel)

theorem node230 : Claim [94,157,160] :=
  leaf [1,2,3,4,5,14,15] [0,6,7,8,9,10,13] (by decide +kernel)

theorem node231 : Claim [94,97,160] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node227 (.cons node11 (.cons node228 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node229 (.cons node17 (.cons node230 (.cons node221 (.cons node222 .nil)))))))))))))))) (by decide +kernel)

theorem node232 : Claim [95,148,160] :=
  leaf [1,2,3,5,12,15] [0,4,6,7,8,9,10,13] (by decide +kernel)

theorem node233 : Claim [95,150,160] :=
  leaf [1,2,3,4,5,15] [0,6,7,8,9,10] (by decide +kernel)

theorem node234 : Claim [95,155,160] :=
  leaf [1,2,3,5,12,15] [0,4,6,7,8,9,10,11,13] (by decide +kernel)

theorem node235 : Claim [95,157,160] :=
  leaf [1,2,3,4,5,15] [0,6,7,8,9,10,13] (by decide +kernel)

theorem node236 : Claim [95,97,160] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node232 (.cons node11 (.cons node233 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node234 (.cons node17 (.cons node235 (.cons node221 (.cons node222 .nil)))))))))))))))) (by decide +kernel)

theorem node237 : Claim [97,160,225,250] :=
  branch 5 (.cons node0 (.cons node21 (.cons node22 (.cons node23 (.cons node24 (.cons node0 (.cons node0 (.cons node25 (.cons node26 (.cons node27 (.cons node223 (.cons node224 (.cons node225 (.cons node226 (.cons node231 (.cons node236 .nil)))))))))))))))) (by decide +kernel)

theorem node238 : Claim [98,160] :=
  leaf [2,3,4,5,6] [0,1,10] (by decide +kernel)

theorem node239 : Claim [99,160] :=
  leaf [3,4,5,6] [0,1,10] (by decide +kernel)

theorem node240 : Claim [100,160] :=
  leaf [3,4,5,6] [0,1,10] (by decide +kernel)

theorem node241 : Claim [101,160] :=
  leaf [3,4,5,6] [0,1,10] (by decide +kernel)

theorem node242 : Claim [103,160] :=
  leaf [2,3,4,5,6,7,8] [0,1,10] (by decide +kernel)

theorem node243 : Claim [104,160] :=
  leaf [2,3,4,5,6,8] [0,1,10] (by decide +kernel)

theorem node244 : Claim [105,160] :=
  leaf [2,3,4,5,6,9] [0,1,10] (by decide +kernel)

theorem node245 : Claim [144,177] :=
  leaf [0,3,4,5,7,8,9] [1,2,10,11] (by decide +kernel)

theorem node246 : Claim [149,177] :=
  leaf [0,3,4,5,7,8,9] [1,2,10,11] (by decide +kernel)

theorem node247 : Claim [151,177] :=
  leaf [0,3,4,5,7,8,9] [1,2,10,11] (by decide +kernel)

theorem node248 : Claim [152,177] :=
  leaf [0,3,4,5,7,8,9] [1,2,10,11] (by decide +kernel)

theorem node249 : Claim [36,106,155] :=
  leaf [0,3,5,7,8,9,11,12] [2,4,6,10,13] (by decide +kernel)

theorem node250 : Claim [20,38,250] :=
  leaf [0,1,3,4,5] [2,6,10,14,15] (by decide +kernel)

theorem node251 : Claim [20,45,250] :=
  leaf [0,1,3,4,5] [2,6,10,13,14,15] (by decide +kernel)

theorem node252 : Claim [20,106,155,225,250] :=
  branch 2 (.cons node153 (.cons node154 (.cons node0 (.cons node0 (.cons node249 (.cons node156 (.cons node250 (.cons node158 (.cons node159 (.cons node160 (.cons node161 (.cons node0 (.cons node162 (.cons node251 (.cons node164 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node253 : Claim [156,177] :=
  leaf [0,3,4,5,7,8,9,12] [1,2,10,11] (by decide +kernel)

theorem node254 : Claim [158,177] :=
  leaf [0,3,4,5,7,8,9,14] [1,2,10,11] (by decide +kernel)

theorem node255 : Claim [159,177] :=
  leaf [0,3,4,5,7,8,9,15] [1,2,10,11] (by decide +kernel)

theorem node256 : Claim [20,106,160,177,225,250] :=
  branch 9 (.cons node245 (.cons node0 (.cons node0 (.cons node9 (.cons node33 (.cons node246 (.cons node118 (.cons node247 (.cons node248 (.cons node0 (.cons node15 (.cons node252 (.cons node253 (.cons node209 (.cons node254 (.cons node255 .nil)))))))))))))))) (by decide +kernel)

theorem node257 : Claim [20,106,160,225,250] :=
  branch 11 (.cons node32 (.cons node256 (.cons node119 (.cons node0 (.cons node0 (.cons node35 (.cons node120 (.cons node37 (.cons node38 (.cons node39 (.cons node121 (.cons node0 (.cons node41 (.cons node122 (.cons node123 (.cons node124 .nil)))))))))))))))) (by decide +kernel)

theorem node258 : Claim [22,65,160,181] :=
  leaf [1,3,4,6,14,15] [0,2,5,7,8,10,11] (by decide +kernel)

theorem node259 : Claim [106,148,182] :=
  leaf [0,3,4,5,7,8,9] [2,6,10,11] (by decide +kernel)

theorem node260 : Claim [22,65,106,148,160,209,225] :=
  branch 11 (.cons node47 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node258 (.cons node259 (.cons node49 (.cons node50 (.cons node51 (.cons node40 (.cons node0 (.cons node52 (.cons node42 (.cons node43 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node261 : Claim [65,149,160] :=
  leaf [1,2,3,4] [0,5,7,8,9,10] (by decide +kernel)

theorem node262 : Claim [22,37,65,160] :=
  leaf [1,3,4,6,14,15] [0,2,5,7,8,10] (by decide +kernel)

theorem node263 : Claim [38,106,155] :=
  leaf [0,3,4,5,7,8,9,11] [2,6,10] (by decide +kernel)

theorem node264 : Claim [22,65,106,155,160,209,225] :=
  branch 2 (.cons node167 (.cons node154 (.cons node0 (.cons node0 (.cons node155 (.cons node262 (.cons node263 (.cons node169 (.cons node170 (.cons node171 (.cons node161 (.cons node0 (.cons node172 (.cons node163 (.cons node164 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node265 : Claim [65,156,160] :=
  leaf [1,2,3,4] [0,5,7,8,9,10,12] (by decide +kernel)

theorem node266 : Claim [65,158,160] :=
  leaf [1,2,3,4] [0,7,8,9,10,14] (by decide +kernel)

theorem node267 : Claim [65,159,160] :=
  leaf [1,2,3,4] [0,7,8,9,10,15] (by decide +kernel)

theorem node268 : Claim [22,65,106,160,209,225] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node260 (.cons node261 (.cons node138 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node264 (.cons node265 (.cons node215 (.cons node266 (.cons node267 .nil)))))))))))))))) (by decide +kernel)

theorem node269 : Claim [22,70,160,181] :=
  leaf [1,3,4,6,14,15] [0,2,5,7,8,10,11] (by decide +kernel)

theorem node270 : Claim [22,70,106,148,160,209,225] :=
  branch 11 (.cons node47 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node269 (.cons node259 (.cons node49 (.cons node50 (.cons node51 (.cons node40 (.cons node0 (.cons node52 (.cons node42 (.cons node43 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node271 : Claim [149,160,225] :=
  leaf [1,2,3,4,6,13,14] [0,5,7,8,9,10] (by decide +kernel)

theorem node272 : Claim [22,37,70,160] :=
  leaf [1,3,4,6,14,15] [0,2,5,7,8,10] (by decide +kernel)

theorem node273 : Claim [22,70,106,155,160,209,225] :=
  branch 2 (.cons node167 (.cons node154 (.cons node0 (.cons node0 (.cons node249 (.cons node272 (.cons node263 (.cons node169 (.cons node170 (.cons node171 (.cons node161 (.cons node0 (.cons node172 (.cons node163 (.cons node164 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node274 : Claim [156,160,225] :=
  leaf [1,2,3,4,6,13,14] [0,5,7,8,9,10,12] (by decide +kernel)

theorem node275 : Claim [158,160,209] :=
  leaf [1,2,3,4,13] [0,7,8,9,10,14] (by decide +kernel)

theorem node276 : Claim [159,160,225] :=
  leaf [1,2,3,4,5,6,14] [0,7,8,9,10,15] (by decide +kernel)

theorem node277 : Claim [22,70,106,160,209,225] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node270 (.cons node271 (.cons node146 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node273 (.cons node274 (.cons node216 (.cons node275 (.cons node276 .nil)))))))))))))))) (by decide +kernel)

theorem node278 : Claim [22,74] :=
  leaf [0,1,3,5,6,12] [2,4,10,11] (by decide +kernel)

theorem node279 : Claim [22,78,250] :=
  leaf [0,1,3,5,6,12] [2,4,10,11,14,15] (by decide +kernel)

theorem node280 : Claim [22,79,250] :=
  leaf [0,1,3,5,6,12] [2,4,10,11,15] (by decide +kernel)

theorem node281 : Claim [22,106,160,209,225,250] :=
  branch 4 (.cons node211 (.cons node268 (.cons node91 (.cons node92 (.cons node0 (.cons node0 (.cons node277 (.cons node97 (.cons node98 (.cons node99 (.cons node278 (.cons node101 (.cons node102 (.cons node0 (.cons node279 (.cons node280 .nil)))))))))))))))) (by decide +kernel)

theorem node282 : Claim [22,218] :=
  leaf [0,1,3,5,6,12] [2,4,10,11,13] (by decide +kernel)

theorem node283 : Claim [22,222,250] :=
  leaf [0,1,3,5,6,12] [2,4,10,11,13,14,15] (by decide +kernel)

theorem node284 : Claim [22,223,250] :=
  leaf [0,1,3,5,6,12] [2,4,10,11,13,15] (by decide +kernel)

theorem node285 : Claim [22,106,160,225,250] :=
  branch 13 (.cons node126 (.cons node281 (.cons node106 (.cons node107 (.cons node108 (.cons node0 (.cons node0 (.cons node109 (.cons node110 (.cons node111 (.cons node282 (.cons node113 (.cons node114 (.cons node0 (.cons node283 (.cons node284 .nil)))))))))))))))) (by decide +kernel)

theorem node286 : Claim [33,144] :=
  leaf [0,3,4,5,7,8,9] [1,2,10] (by decide +kernel)

theorem node287 : Claim [33,149] :=
  leaf [0,3,4,5,7,8,9] [1,2,10] (by decide +kernel)

theorem node288 : Claim [33,151] :=
  leaf [0,3,4,5,7,8,9] [1,2,10] (by decide +kernel)

theorem node289 : Claim [33,152] :=
  leaf [0,3,4,5,7,8,9] [1,2,10] (by decide +kernel)

theorem node290 : Claim [33,156] :=
  leaf [0,3,4,5,7,8,9,12] [1,2,10] (by decide +kernel)

theorem node291 : Claim [33,158] :=
  leaf [0,3,4,5,7,8,9,14] [1,2,10] (by decide +kernel)

theorem node292 : Claim [33,159] :=
  leaf [0,3,4,5,7,8,9,15] [1,2,10] (by decide +kernel)

theorem node293 : Claim [33,160] :=
  branch 9 (.cons node286 (.cons node0 (.cons node0 (.cons node9 (.cons node58 (.cons node287 (.cons node127 (.cons node288 (.cons node289 (.cons node0 (.cons node15 (.cons node154 (.cons node290 (.cons node212 (.cons node291 (.cons node292 .nil)))))))))))))))) (by decide +kernel)

theorem node294 : Claim [27,160,250] :=
  branch 2 (.cons node57 (.cons node293 (.cons node0 (.cons node0 (.cons node59 (.cons node60 (.cons node128 (.cons node62 (.cons node63 (.cons node64 (.cons node129 (.cons node0 (.cons node66 (.cons node130 (.cons node131 (.cons node132 .nil)))))))))))))))) (by decide +kernel)

theorem node295 : Claim [29,65,160,181] :=
  leaf [1,3,4,6,13,14,15] [0,2,5,7,8,10,11] (by decide +kernel)

theorem node296 : Claim [106,148,189] :=
  leaf [0,3,4,5,7,8,9] [2,6,10,11,13] (by decide +kernel)

theorem node297 : Claim [29,65,106,148,160,225] :=
  branch 11 (.cons node72 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node295 (.cons node259 (.cons node73 (.cons node74 (.cons node75 (.cons node40 (.cons node0 (.cons node76 (.cons node296 (.cons node43 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node298 : Claim [29,36,65,106,160,225] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node297 (.cons node261 (.cons node138 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node155 (.cons node265 (.cons node215 (.cons node266 (.cons node267 .nil)))))))))))))))) (by decide +kernel)

theorem node299 : Claim [29,37,65,160] :=
  leaf [1,3,4,6,13,14,15] [0,2,5,7,8,10] (by decide +kernel)

theorem node300 : Claim [29,38,65,106] :=
  leaf [0,1,3,4,5,13] [2,6,10] (by decide +kernel)

theorem node301 : Claim [29,39,65] :=
  leaf [0,1,3,4,5,13] [2,7,8,10] (by decide +kernel)

theorem node302 : Claim [29,40,65] :=
  leaf [0,1,3,4,5,13] [2,8,10] (by decide +kernel)

theorem node303 : Claim [29,41,65] :=
  leaf [0,1,3,4,5,13] [2,9,10] (by decide +kernel)

theorem node304 : Claim [29,42,65] :=
  leaf [0,1,3,4,5,13] [2,10] (by decide +kernel)

theorem node305 : Claim [45,106,155] :=
  leaf [0,3,4,5,7,8,9,11] [2,6,10,13] (by decide +kernel)

theorem node306 : Claim [29,45,65,106,160,225] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node297 (.cons node261 (.cons node138 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node305 (.cons node265 (.cons node215 (.cons node266 (.cons node267 .nil)))))))))))))))) (by decide +kernel)

theorem node307 : Claim [29,46,65,250] :=
  leaf [0,1,3,4,5,13] [2,10,14,15] (by decide +kernel)

theorem node308 : Claim [29,47,65,250] :=
  leaf [0,1,3,4,5,13] [2,10,15] (by decide +kernel)

theorem node309 : Claim [29,65,106,160,225,250] :=
  branch 2 (.cons node175 (.cons node293 (.cons node0 (.cons node0 (.cons node298 (.cons node299 (.cons node300 (.cons node301 (.cons node302 (.cons node303 (.cons node304 (.cons node0 (.cons node179 (.cons node306 (.cons node307 (.cons node308 .nil)))))))))))))))) (by decide +kernel)

theorem node310 : Claim [29,70,106] :=
  leaf [0,1,3,5,12,13] [2,4,6,10,11] (by decide +kernel)

theorem node311 : Claim [29,74] :=
  leaf [0,1,3,5,12,13] [2,4,10,11] (by decide +kernel)

theorem node312 : Claim [29,78,250] :=
  leaf [0,1,3,5,12,13] [2,4,10,11,14,15] (by decide +kernel)

theorem node313 : Claim [29,79,250] :=
  leaf [0,1,3,5,12,13] [2,4,10,11,15] (by decide +kernel)

theorem node314 : Claim [29,106,160,225,250] :=
  branch 4 (.cons node134 (.cons node309 (.cons node91 (.cons node92 (.cons node0 (.cons node0 (.cons node310 (.cons node97 (.cons node98 (.cons node99 (.cons node311 (.cons node101 (.cons node102 (.cons node0 (.cons node312 (.cons node313 .nil)))))))))))))))) (by decide +kernel)

theorem node315 : Claim [30,106] :=
  leaf [0,1,3,5,12,14] [2,4,6,10,11,13] (by decide +kernel)

theorem node316 : Claim [31,106] :=
  leaf [0,1,3,5,12,15] [2,4,6,10,11,13] (by decide +kernel)

theorem node317 : Claim [106,160,225,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node257 (.cons node46 (.cons node285 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node294 (.cons node71 (.cons node314 (.cons node315 (.cons node316 .nil)))))))))))))))) (by decide +kernel)

theorem node318 : Claim [107,160] :=
  leaf [3,4,5,6,11] [0,1,10] (by decide +kernel)

theorem node319 : Claim [108,160] :=
  leaf [3,4,5,6,12] [0,1,10] (by decide +kernel)

theorem node320 : Claim [109,160] :=
  leaf [3,4,5,6,13] [0,1,10] (by decide +kernel)

theorem node321 : Claim [20,148,225,250] :=
  branch 11 (.cons node32 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node35 (.cons node120 (.cons node37 (.cons node38 (.cons node39 (.cons node40 (.cons node0 (.cons node41 (.cons node122 (.cons node43 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node322 : Claim [111,158,160] :=
  leaf [1,2,3,4,5,6,15] [0,7,8,9,10,14] (by decide +kernel)

theorem node323 : Claim [20,36,111,160,225,250] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node321 (.cons node271 (.cons node125 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node194 (.cons node274 (.cons node210 (.cons node322 (.cons node276 .nil)))))))))))))))) (by decide +kernel)

theorem node324 : Claim [20,42] :=
  leaf [0,1,3,4,5] [2,10] (by decide +kernel)

theorem node325 : Claim [20,46,250] :=
  leaf [0,1,3,4,5] [2,10,14,15] (by decide +kernel)

theorem node326 : Claim [20,47,250] :=
  leaf [0,1,3,4,5] [2,10,15] (by decide +kernel)

theorem node327 : Claim [20,111,160,225,250] :=
  branch 2 (.cons node153 (.cons node293 (.cons node0 (.cons node0 (.cons node323 (.cons node156 (.cons node250 (.cons node158 (.cons node159 (.cons node160 (.cons node324 (.cons node0 (.cons node162 (.cons node251 (.cons node325 (.cons node326 .nil)))))))))))))))) (by decide +kernel)

theorem node328 : Claim [148,182,225] :=
  leaf [0,3,4,5,7,8,9] [1,2,6,10,11,14] (by decide +kernel)

theorem node329 : Claim [22,65,148,160,209,225] :=
  branch 11 (.cons node47 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node258 (.cons node328 (.cons node49 (.cons node50 (.cons node51 (.cons node40 (.cons node0 (.cons node52 (.cons node42 (.cons node43 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node330 : Claim [22,36,65,160,209,225] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node329 (.cons node261 (.cons node138 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node155 (.cons node265 (.cons node215 (.cons node266 (.cons node267 .nil)))))))))))))))) (by decide +kernel)

theorem node331 : Claim [38,148,225] :=
  leaf [0,3,4,5,7,8,9] [1,2,6,10,14] (by decide +kernel)

theorem node332 : Claim [38,155,225] :=
  leaf [0,3,4,5,7,8,9,11] [1,2,6,10,14] (by decide +kernel)

theorem node333 : Claim [38,65,160,225] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node331 (.cons node261 (.cons node138 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node332 (.cons node265 (.cons node215 (.cons node266 (.cons node267 .nil)))))))))))))))) (by decide +kernel)

theorem node334 : Claim [22,42] :=
  leaf [0,1,3,4,5,6] [2,10] (by decide +kernel)

theorem node335 : Claim [22,45,65,160] :=
  leaf [1,3,4,6,14,15] [0,2,5,7,8,10,13] (by decide +kernel)

theorem node336 : Claim [22,46,250] :=
  leaf [0,1,3,4,5,6] [2,10,14,15] (by decide +kernel)

theorem node337 : Claim [22,47,250] :=
  leaf [0,1,3,4,5,6] [2,10,15] (by decide +kernel)

theorem node338 : Claim [22,65,160,209,225,250] :=
  branch 2 (.cons node167 (.cons node293 (.cons node0 (.cons node0 (.cons node330 (.cons node262 (.cons node333 (.cons node169 (.cons node170 (.cons node171 (.cons node334 (.cons node0 (.cons node172 (.cons node335 (.cons node336 (.cons node337 .nil)))))))))))))))) (by decide +kernel)

theorem node339 : Claim [22,70,148,160,209,225] :=
  branch 11 (.cons node47 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node269 (.cons node328 (.cons node49 (.cons node50 (.cons node51 (.cons node40 (.cons node0 (.cons node52 (.cons node42 (.cons node43 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node340 : Claim [22,70,155,160,209,225] :=
  branch 2 (.cons node167 (.cons node154 (.cons node0 (.cons node0 (.cons node194 (.cons node272 (.cons node332 (.cons node169 (.cons node170 (.cons node171 (.cons node161 (.cons node0 (.cons node172 (.cons node163 (.cons node164 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node341 : Claim [22,70,160,209,225] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node339 (.cons node271 (.cons node146 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node340 (.cons node274 (.cons node216 (.cons node275 (.cons node276 .nil)))))))))))))))) (by decide +kernel)

theorem node342 : Claim [22,160,209,225,250] :=
  branch 4 (.cons node211 (.cons node338 (.cons node91 (.cons node92 (.cons node0 (.cons node0 (.cons node341 (.cons node97 (.cons node98 (.cons node99 (.cons node278 (.cons node101 (.cons node102 (.cons node0 (.cons node279 (.cons node280 .nil)))))))))))))))) (by decide +kernel)

theorem node343 : Claim [22,160,225,250] :=
  branch 13 (.cons node126 (.cons node342 (.cons node106 (.cons node107 (.cons node108 (.cons node0 (.cons node0 (.cons node109 (.cons node110 (.cons node111 (.cons node282 (.cons node113 (.cons node114 (.cons node0 (.cons node283 (.cons node284 .nil)))))))))))))))) (by decide +kernel)

theorem node344 : Claim [148,160,208,225] :=
  leaf [1,2,3,5,6,12,14] [0,4,7,8,9,10,13] (by decide +kernel)

theorem node345 : Claim [148,160,218,225] :=
  leaf [1,2,3,5,6,12,14] [0,4,7,8,9,10,13] (by decide +kernel)

theorem node346 : Claim [111,148,160,222] :=
  leaf [1,2,3,5,6,12,15] [0,4,7,8,9,10,13,14] (by decide +kernel)

theorem node347 : Claim [148,160,223,225] :=
  leaf [1,2,3,5,6,12,14] [0,4,7,8,9,10,13,15] (by decide +kernel)

theorem node348 : Claim [111,148,160,189,225] :=
  branch 13 (.cons node344 (.cons node42 (.cons node106 (.cons node107 (.cons node108 (.cons node0 (.cons node0 (.cons node109 (.cons node110 (.cons node111 (.cons node345 (.cons node113 (.cons node114 (.cons node0 (.cons node346 (.cons node347 .nil)))))))))))))))) (by decide +kernel)

theorem node349 : Claim [29,90,111,148,160,225] :=
  branch 11 (.cons node72 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node48 (.cons node328 (.cons node73 (.cons node74 (.cons node75 (.cons node40 (.cons node0 (.cons node76 (.cons node348 (.cons node43 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node350 : Claim [29,111,148,160,225] :=
  branch 5 (.cons node0 (.cons node10 (.cons node22 (.cons node23 (.cons node24 (.cons node0 (.cons node0 (.cons node25 (.cons node26 (.cons node27 (.cons node349 (.cons node224 (.cons node225 (.cons node226 (.cons node227 (.cons node232 .nil)))))))))))))))) (by decide +kernel)

theorem node351 : Claim [29,36,65,111,160,225] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node350 (.cons node261 (.cons node138 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node155 (.cons node265 (.cons node215 (.cons node266 (.cons node267 .nil)))))))))))))))) (by decide +kernel)

theorem node352 : Claim [155,160,208,225] :=
  leaf [1,2,3,5,6,12,14] [0,4,7,8,9,10,11,13] (by decide +kernel)

theorem node353 : Claim [155,160,218,225] :=
  leaf [1,2,3,5,6,12,14] [0,4,7,8,9,10,11,13] (by decide +kernel)

theorem node354 : Claim [111,155,160,222] :=
  leaf [1,2,3,5,6,12,15] [0,4,7,8,9,10,11,13,14] (by decide +kernel)

theorem node355 : Claim [155,160,223,225] :=
  leaf [1,2,3,5,6,12,14] [0,4,7,8,9,10,11,13,15] (by decide +kernel)

theorem node356 : Claim [45,111,155,160,225] :=
  branch 13 (.cons node352 (.cons node163 (.cons node106 (.cons node107 (.cons node108 (.cons node0 (.cons node0 (.cons node109 (.cons node110 (.cons node111 (.cons node353 (.cons node113 (.cons node114 (.cons node0 (.cons node354 (.cons node355 .nil)))))))))))))))) (by decide +kernel)

theorem node357 : Claim [29,45,65,111,160,225] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node350 (.cons node261 (.cons node138 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node356 (.cons node265 (.cons node215 (.cons node266 (.cons node267 .nil)))))))))))))))) (by decide +kernel)

theorem node358 : Claim [29,65,111,160,225,250] :=
  branch 2 (.cons node175 (.cons node293 (.cons node0 (.cons node0 (.cons node351 (.cons node299 (.cons node333 (.cons node301 (.cons node302 (.cons node303 (.cons node304 (.cons node0 (.cons node179 (.cons node357 (.cons node307 (.cons node308 .nil)))))))))))))))) (by decide +kernel)

theorem node359 : Claim [29,111,160,225,250] :=
  branch 4 (.cons node134 (.cons node358 (.cons node91 (.cons node92 (.cons node0 (.cons node0 (.cons node93 (.cons node97 (.cons node98 (.cons node99 (.cons node311 (.cons node101 (.cons node102 (.cons node0 (.cons node312 (.cons node313 .nil)))))))))))))))) (by decide +kernel)

theorem node360 : Claim [30,111,250] :=
  leaf [0,1,3,5,12,14] [2,4,6,10,11,13,15] (by decide +kernel)

theorem node361 : Claim [31,160,208,225] :=
  leaf [1,3,5,6,12,14,15] [0,2,4,7,8,10,11,13] (by decide +kernel)

theorem node362 : Claim [31,160,176,225] :=
  leaf [1,3,4,5,6,14,15] [0,2,7,8,10,11] (by decide +kernel)

theorem node363 : Claim [31,90,148,160,209,225] :=
  branch 11 (.cons node362 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node48 (.cons node328 (.cons node85 (.cons node86 (.cons node87 (.cons node40 (.cons node0 (.cons node88 (.cons node42 (.cons node43 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node364 : Claim [31,148,160,209,225] :=
  branch 5 (.cons node0 (.cons node10 (.cons node22 (.cons node23 (.cons node24 (.cons node0 (.cons node0 (.cons node25 (.cons node26 (.cons node27 (.cons node363 (.cons node224 (.cons node225 (.cons node226 (.cons node227 (.cons node232 .nil)))))))))))))))) (by decide +kernel)

theorem node365 : Claim [31,32,160,225] :=
  leaf [1,3,4,5,6,14,15] [0,2,7,8,10] (by decide +kernel)

theorem node366 : Claim [37,155,160] :=
  branch 5 (.cons node0 (.cons node16 (.cons node22 (.cons node23 (.cons node24 (.cons node0 (.cons node0 (.cons node25 (.cons node26 (.cons node27 (.cons node168 (.cons node224 (.cons node225 (.cons node226 (.cons node229 (.cons node234 .nil)))))))))))))))) (by decide +kernel)

theorem node367 : Claim [31,155,160,209,225] :=
  branch 2 (.cons node365 (.cons node154 (.cons node0 (.cons node0 (.cons node194 (.cons node366 (.cons node332 (.cons node188 (.cons node189 (.cons node190 (.cons node161 (.cons node0 (.cons node191 (.cons node163 (.cons node164 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node368 : Claim [31,64,160,225] :=
  leaf [1,3,5,6,12,14,15] [0,2,4,7,8,10,11] (by decide +kernel)

theorem node369 : Claim [31,157,160,225] :=
  branch 4 (.cons node368 (.cons node215 (.cons node91 (.cons node92 (.cons node0 (.cons node0 (.cons node216 (.cons node97 (.cons node98 (.cons node99 (.cons node217 (.cons node101 (.cons node102 (.cons node0 (.cons node218 (.cons node219 .nil)))))))))))))))) (by decide +kernel)

theorem node370 : Claim [31,160,209,225] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node364 (.cons node271 (.cons node146 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node367 (.cons node274 (.cons node369 (.cons node275 (.cons node276 .nil)))))))))))))))) (by decide +kernel)

theorem node371 : Claim [31,218] :=
  leaf [0,1,3,5,12,15] [2,4,10,11,13] (by decide +kernel)

theorem node372 : Claim [111,157,160,222] :=
  leaf [1,2,3,4,5,6,15] [0,7,8,9,10,13,14] (by decide +kernel)

theorem node373 : Claim [111,160,222,225] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node346 (.cons node271 (.cons node148 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node354 (.cons node274 (.cons node372 (.cons node322 (.cons node276 .nil)))))))))))))))) (by decide +kernel)

theorem node374 : Claim [157,160,223,225] :=
  leaf [1,2,3,4,5,6,14] [0,7,8,9,10,13,15] (by decide +kernel)

theorem node375 : Claim [111,160,223,225] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node347 (.cons node271 (.cons node149 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node355 (.cons node274 (.cons node374 (.cons node322 (.cons node276 .nil)))))))))))))))) (by decide +kernel)

theorem node376 : Claim [31,111,160,225] :=
  branch 13 (.cons node361 (.cons node370 (.cons node106 (.cons node107 (.cons node108 (.cons node0 (.cons node0 (.cons node109 (.cons node110 (.cons node111 (.cons node371 (.cons node113 (.cons node114 (.cons node0 (.cons node373 (.cons node375 .nil)))))))))))))))) (by decide +kernel)

theorem node377 : Claim [111,160,225,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node327 (.cons node46 (.cons node343 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node294 (.cons node71 (.cons node359 (.cons node360 (.cons node376 .nil)))))))))))))))) (by decide +kernel)

theorem node378 : Claim [160,225,250] :=
  branch 6 (.cons node0 (.cons node237 (.cons node238 (.cons node239 (.cons node240 (.cons node241 (.cons node0 (.cons node242 (.cons node243 (.cons node244 (.cons node317 (.cons node318 (.cons node319 (.cons node320 (.cons node0 (.cons node377 .nil)))))))))))))))) (by decide +kernel)

theorem node379 : Claim [160,226] :=
  leaf [2,3,4,5,6,14] [0,1,10] (by decide +kernel)

theorem node380 : Claim [160,227] :=
  leaf [3,4,5,6,14] [0,1,10] (by decide +kernel)

theorem node381 : Claim [160,228] :=
  leaf [3,4,5,6,14] [0,1,10] (by decide +kernel)

theorem node382 : Claim [160,229] :=
  leaf [3,4,5,6,14] [0,1,10] (by decide +kernel)

theorem node383 : Claim [160,230] :=
  leaf [3,4,5,6,14] [0,1,10] (by decide +kernel)

theorem node384 : Claim [160,231] :=
  leaf [2,3,4,5,6,7,8,14] [0,1,10] (by decide +kernel)

theorem node385 : Claim [160,232] :=
  leaf [2,3,4,5,6,8,14] [0,1,10] (by decide +kernel)

theorem node386 : Claim [160,233] :=
  leaf [2,3,4,5,6,9,14] [0,1,10] (by decide +kernel)

theorem node387 : Claim [20,97,148,209,250] :=
  branch 11 (.cons node32 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node35 (.cons node36 (.cons node37 (.cons node38 (.cons node39 (.cons node40 (.cons node0 (.cons node41 (.cons node42 (.cons node123 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node388 : Claim [22,190,250] :=
  leaf [0,1,3,4,5,6] [2,10,11,14,15] (by decide +kernel)

theorem node389 : Claim [22,90,97,148,160,209,250] :=
  branch 11 (.cons node47 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node48 (.cons node36 (.cons node49 (.cons node50 (.cons node51 (.cons node40 (.cons node0 (.cons node52 (.cons node42 (.cons node388 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node390 : Claim [148,190,234] :=
  leaf [0,3,4,5,7,8,9] [2,10,11,14] (by decide +kernel)

theorem node391 : Claim [29,90,97,148,209,234] :=
  branch 11 (.cons node72 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node48 (.cons node36 (.cons node73 (.cons node74 (.cons node75 (.cons node40 (.cons node0 (.cons node76 (.cons node42 (.cons node390 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node392 : Claim [30,65,160,176] :=
  leaf [1,3,4,14,15] [0,2,7,8,10,11] (by decide +kernel)

theorem node393 : Claim [30,65,90,97,148,160,209,234] :=
  branch 11 (.cons node392 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node48 (.cons node36 (.cons node79 (.cons node80 (.cons node81 (.cons node40 (.cons node0 (.cons node82 (.cons node42 (.cons node390 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node394 : Claim [31,234] :=
  leaf [0,1,3,5,12,15] [2,4,6,10,11,13,14] (by decide +kernel)

theorem node395 : Claim [65,90,97,148,160,209,234,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node387 (.cons node46 (.cons node389 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node294 (.cons node71 (.cons node391 (.cons node393 (.cons node394 .nil)))))))))))))))) (by decide +kernel)

theorem node396 : Claim [29,70,234] :=
  leaf [0,1,3,5,12,13] [2,4,6,10,11,14] (by decide +kernel)

theorem node397 : Claim [30,97,160,176] :=
  leaf [1,3,4,5,6,14,15] [0,2,7,8,10,11] (by decide +kernel)

theorem node398 : Claim [30,90,97,148,160,209,234] :=
  branch 11 (.cons node397 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node48 (.cons node36 (.cons node79 (.cons node80 (.cons node81 (.cons node40 (.cons node0 (.cons node82 (.cons node42 (.cons node390 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node399 : Claim [70,90,97,148,160,209,234,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node387 (.cons node46 (.cons node389 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node294 (.cons node71 (.cons node396 (.cons node398 (.cons node394 .nil)))))))))))))))) (by decide +kernel)

theorem node400 : Claim [90,97,148,160,209,234,250] :=
  branch 4 (.cons node29 (.cons node395 (.cons node91 (.cons node92 (.cons node0 (.cons node0 (.cons node399 (.cons node97 (.cons node98 (.cons node99 (.cons node100 (.cons node101 (.cons node102 (.cons node0 (.cons node103 (.cons node104 .nil)))))))))))))))) (by decide +kernel)

theorem node401 : Claim [90,97,148,160,234,250] :=
  branch 13 (.cons node28 (.cons node400 (.cons node106 (.cons node107 (.cons node108 (.cons node0 (.cons node0 (.cons node109 (.cons node110 (.cons node111 (.cons node112 (.cons node113 (.cons node114 (.cons node0 (.cons node115 (.cons node116 .nil)))))))))))))))) (by decide +kernel)

theorem node402 : Claim [20,65,97,155,209,250] :=
  branch 2 (.cons node153 (.cons node154 (.cons node0 (.cons node0 (.cons node155 (.cons node156 (.cons node157 (.cons node158 (.cons node159 (.cons node160 (.cons node161 (.cons node0 (.cons node162 (.cons node163 (.cons node325 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node403 : Claim [22,65,90,97,155,160,209,250] :=
  branch 2 (.cons node167 (.cons node154 (.cons node0 (.cons node0 (.cons node155 (.cons node168 (.cons node157 (.cons node169 (.cons node170 (.cons node171 (.cons node161 (.cons node0 (.cons node172 (.cons node163 (.cons node336 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node404 : Claim [46,155,234] :=
  leaf [0,3,4,5,7,8,9,11] [2,10,14] (by decide +kernel)

theorem node405 : Claim [29,65,90,97,155,160,209,234] :=
  branch 2 (.cons node175 (.cons node154 (.cons node0 (.cons node0 (.cons node155 (.cons node168 (.cons node157 (.cons node176 (.cons node177 (.cons node178 (.cons node161 (.cons node0 (.cons node179 (.cons node163 (.cons node404 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node406 : Claim [30,32,65,160] :=
  leaf [1,3,4,14,15] [0,2,7,8,10] (by decide +kernel)

theorem node407 : Claim [30,65,90,97,155,160,209,234] :=
  branch 2 (.cons node406 (.cons node154 (.cons node0 (.cons node0 (.cons node155 (.cons node168 (.cons node157 (.cons node182 (.cons node183 (.cons node184 (.cons node161 (.cons node0 (.cons node185 (.cons node163 (.cons node404 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node408 : Claim [65,90,97,155,160,209,234,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node402 (.cons node46 (.cons node403 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node174 (.cons node71 (.cons node405 (.cons node407 (.cons node394 .nil)))))))))))))))) (by decide +kernel)

theorem node409 : Claim [36,155,234] :=
  leaf [0,3,5,7,8,9,11,12] [2,4,6,10,13,14] (by decide +kernel)

theorem node410 : Claim [20,97,155,209,234,250] :=
  branch 2 (.cons node153 (.cons node154 (.cons node0 (.cons node0 (.cons node409 (.cons node156 (.cons node157 (.cons node158 (.cons node159 (.cons node160 (.cons node161 (.cons node0 (.cons node162 (.cons node163 (.cons node325 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node411 : Claim [22,90,97,155,160,209,234,250] :=
  branch 2 (.cons node167 (.cons node154 (.cons node0 (.cons node0 (.cons node409 (.cons node168 (.cons node157 (.cons node169 (.cons node170 (.cons node171 (.cons node161 (.cons node0 (.cons node172 (.cons node163 (.cons node336 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node412 : Claim [30,32,97,160] :=
  leaf [1,3,4,5,6,14,15] [0,2,7,8,10] (by decide +kernel)

theorem node413 : Claim [30,90,97,155,160,209,234] :=
  branch 2 (.cons node412 (.cons node154 (.cons node0 (.cons node0 (.cons node409 (.cons node168 (.cons node157 (.cons node182 (.cons node183 (.cons node184 (.cons node161 (.cons node0 (.cons node185 (.cons node163 (.cons node404 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node414 : Claim [70,90,97,155,160,209,234,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node410 (.cons node46 (.cons node411 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node174 (.cons node71 (.cons node396 (.cons node413 (.cons node394 .nil)))))))))))))))) (by decide +kernel)

theorem node415 : Claim [90,97,155,160,209,234,250] :=
  branch 4 (.cons node152 (.cons node408 (.cons node91 (.cons node92 (.cons node0 (.cons node0 (.cons node414 (.cons node97 (.cons node98 (.cons node99 (.cons node201 (.cons node101 (.cons node102 (.cons node0 (.cons node202 (.cons node203 .nil)))))))))))))))) (by decide +kernel)

theorem node416 : Claim [90,97,155,160,234,250] :=
  branch 13 (.cons node151 (.cons node415 (.cons node106 (.cons node107 (.cons node108 (.cons node0 (.cons node0 (.cons node109 (.cons node110 (.cons node111 (.cons node205 (.cons node113 (.cons node114 (.cons node0 (.cons node206 (.cons node207 .nil)))))))))))))))) (by decide +kernel)

theorem node417 : Claim [90,97,160,234,250] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node401 (.cons node11 (.cons node150 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node416 (.cons node17 (.cons node220 (.cons node221 (.cons node222 .nil)))))))))))))))) (by decide +kernel)

theorem node418 : Claim [97,160,234,250] :=
  branch 5 (.cons node0 (.cons node21 (.cons node22 (.cons node23 (.cons node24 (.cons node0 (.cons node0 (.cons node25 (.cons node26 (.cons node27 (.cons node417 (.cons node224 (.cons node225 (.cons node226 (.cons node231 (.cons node236 .nil)))))))))))))))) (by decide +kernel)

theorem node419 : Claim [36,106,160,177] :=
  branch 9 (.cons node245 (.cons node0 (.cons node0 (.cons node9 (.cons node33 (.cons node246 (.cons node118 (.cons node247 (.cons node248 (.cons node0 (.cons node15 (.cons node249 (.cons node253 (.cons node209 (.cons node254 (.cons node255 .nil)))))))))))))))) (by decide +kernel)

theorem node420 : Claim [20,36,106,160,250] :=
  branch 11 (.cons node32 (.cons node419 (.cons node119 (.cons node0 (.cons node0 (.cons node35 (.cons node120 (.cons node37 (.cons node38 (.cons node39 (.cons node121 (.cons node0 (.cons node41 (.cons node122 (.cons node123 (.cons node124 .nil)))))))))))))))) (by decide +kernel)

theorem node421 : Claim [20,106,160,250] :=
  branch 2 (.cons node153 (.cons node293 (.cons node0 (.cons node0 (.cons node420 (.cons node156 (.cons node250 (.cons node158 (.cons node159 (.cons node160 (.cons node324 (.cons node0 (.cons node162 (.cons node251 (.cons node325 (.cons node326 .nil)))))))))))))))) (by decide +kernel)

theorem node422 : Claim [22,65,106,148,160,209,250] :=
  branch 11 (.cons node47 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node258 (.cons node259 (.cons node49 (.cons node50 (.cons node51 (.cons node40 (.cons node0 (.cons node52 (.cons node42 (.cons node388 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node423 : Claim [22,36,65,106,160,209,250] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node422 (.cons node261 (.cons node138 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node155 (.cons node265 (.cons node215 (.cons node266 (.cons node267 .nil)))))))))))))))) (by decide +kernel)

theorem node424 : Claim [22,38,65,106,160,209,250] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node422 (.cons node261 (.cons node138 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node263 (.cons node265 (.cons node215 (.cons node266 (.cons node267 .nil)))))))))))))))) (by decide +kernel)

theorem node425 : Claim [22,65,106,160,209,250] :=
  branch 2 (.cons node167 (.cons node293 (.cons node0 (.cons node0 (.cons node423 (.cons node262 (.cons node424 (.cons node169 (.cons node170 (.cons node171 (.cons node334 (.cons node0 (.cons node172 (.cons node335 (.cons node336 (.cons node337 .nil)))))))))))))))) (by decide +kernel)

theorem node426 : Claim [22,70,106,148,160,209,250] :=
  branch 11 (.cons node47 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node269 (.cons node259 (.cons node49 (.cons node50 (.cons node51 (.cons node40 (.cons node0 (.cons node52 (.cons node42 (.cons node388 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node427 : Claim [70,149,160] :=
  leaf [1,2,3,4,6,14,15] [0,5,7,8,9,10] (by decide +kernel)

theorem node428 : Claim [22,106,155,160,209,250] :=
  branch 2 (.cons node167 (.cons node154 (.cons node0 (.cons node0 (.cons node249 (.cons node366 (.cons node263 (.cons node169 (.cons node170 (.cons node171 (.cons node161 (.cons node0 (.cons node172 (.cons node163 (.cons node336 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node429 : Claim [70,156,160] :=
  leaf [1,2,3,4,6,14,15] [0,5,7,8,9,10,12] (by decide +kernel)

theorem node430 : Claim [159,160,209] :=
  leaf [1,2,3,4,13] [0,7,8,9,10,15] (by decide +kernel)

theorem node431 : Claim [22,70,106,160,209,250] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node426 (.cons node427 (.cons node146 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node428 (.cons node429 (.cons node216 (.cons node275 (.cons node430 .nil)))))))))))))))) (by decide +kernel)

theorem node432 : Claim [22,106,160,209,250] :=
  branch 4 (.cons node211 (.cons node425 (.cons node91 (.cons node92 (.cons node0 (.cons node0 (.cons node431 (.cons node97 (.cons node98 (.cons node99 (.cons node278 (.cons node101 (.cons node102 (.cons node0 (.cons node279 (.cons node280 .nil)))))))))))))))) (by decide +kernel)

theorem node433 : Claim [22,106,160,250] :=
  branch 13 (.cons node126 (.cons node432 (.cons node106 (.cons node107 (.cons node108 (.cons node0 (.cons node0 (.cons node109 (.cons node110 (.cons node111 (.cons node282 (.cons node113 (.cons node114 (.cons node0 (.cons node283 (.cons node284 .nil)))))))))))))))) (by decide +kernel)

theorem node434 : Claim [29,65,106,148,160,234] :=
  branch 11 (.cons node72 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node295 (.cons node259 (.cons node73 (.cons node74 (.cons node75 (.cons node40 (.cons node0 (.cons node76 (.cons node296 (.cons node390 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node435 : Claim [29,36,65,106,160,234] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node434 (.cons node261 (.cons node138 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node155 (.cons node265 (.cons node215 (.cons node266 (.cons node267 .nil)))))))))))))))) (by decide +kernel)

theorem node436 : Claim [29,45,65,106,160,234] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node434 (.cons node261 (.cons node138 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node305 (.cons node265 (.cons node215 (.cons node266 (.cons node267 .nil)))))))))))))))) (by decide +kernel)

theorem node437 : Claim [29,65,106,160,234,250] :=
  branch 2 (.cons node175 (.cons node293 (.cons node0 (.cons node0 (.cons node435 (.cons node299 (.cons node300 (.cons node301 (.cons node302 (.cons node303 (.cons node304 (.cons node0 (.cons node179 (.cons node436 (.cons node307 (.cons node308 .nil)))))))))))))))) (by decide +kernel)

theorem node438 : Claim [29,106,160,234,250] :=
  branch 4 (.cons node134 (.cons node437 (.cons node91 (.cons node92 (.cons node0 (.cons node0 (.cons node310 (.cons node97 (.cons node98 (.cons node99 (.cons node311 (.cons node101 (.cons node102 (.cons node0 (.cons node312 (.cons node313 .nil)))))))))))))))) (by decide +kernel)

theorem node439 : Claim [106,160,234,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node421 (.cons node46 (.cons node433 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node294 (.cons node71 (.cons node438 (.cons node315 (.cons node316 .nil)))))))))))))))) (by decide +kernel)

theorem node440 : Claim [36,160,177,234] :=
  branch 9 (.cons node245 (.cons node0 (.cons node0 (.cons node9 (.cons node33 (.cons node246 (.cons node118 (.cons node247 (.cons node248 (.cons node0 (.cons node15 (.cons node409 (.cons node253 (.cons node209 (.cons node254 (.cons node255 .nil)))))))))))))))) (by decide +kernel)

theorem node441 : Claim [20,36,160,234,250] :=
  branch 11 (.cons node32 (.cons node440 (.cons node119 (.cons node0 (.cons node0 (.cons node35 (.cons node120 (.cons node37 (.cons node38 (.cons node39 (.cons node121 (.cons node0 (.cons node41 (.cons node122 (.cons node123 (.cons node124 .nil)))))))))))))))) (by decide +kernel)

theorem node442 : Claim [20,160,234,250] :=
  branch 2 (.cons node153 (.cons node293 (.cons node0 (.cons node0 (.cons node441 (.cons node156 (.cons node250 (.cons node158 (.cons node159 (.cons node160 (.cons node324 (.cons node0 (.cons node162 (.cons node251 (.cons node325 (.cons node326 .nil)))))))))))))))) (by decide +kernel)

theorem node443 : Claim [148,182,234] :=
  leaf [0,3,4,5,7,8,9] [2,6,10,11,14] (by decide +kernel)

theorem node444 : Claim [22,65,148,160,209,234,250] :=
  branch 11 (.cons node47 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node258 (.cons node443 (.cons node49 (.cons node50 (.cons node51 (.cons node40 (.cons node0 (.cons node52 (.cons node42 (.cons node388 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node445 : Claim [22,36,65,160,209,234,250] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node444 (.cons node261 (.cons node138 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node155 (.cons node265 (.cons node215 (.cons node266 (.cons node267 .nil)))))))))))))))) (by decide +kernel)

theorem node446 : Claim [38,155,234] :=
  leaf [0,3,4,5,7,8,9,11] [2,6,10,14] (by decide +kernel)

theorem node447 : Claim [22,38,65,160,209,234,250] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node444 (.cons node261 (.cons node138 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node446 (.cons node265 (.cons node215 (.cons node266 (.cons node267 .nil)))))))))))))))) (by decide +kernel)

theorem node448 : Claim [22,65,160,209,234,250] :=
  branch 2 (.cons node167 (.cons node293 (.cons node0 (.cons node0 (.cons node445 (.cons node262 (.cons node447 (.cons node169 (.cons node170 (.cons node171 (.cons node334 (.cons node0 (.cons node172 (.cons node335 (.cons node336 (.cons node337 .nil)))))))))))))))) (by decide +kernel)

theorem node449 : Claim [22,70,148,160,209,234,250] :=
  branch 11 (.cons node47 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node269 (.cons node443 (.cons node49 (.cons node50 (.cons node51 (.cons node40 (.cons node0 (.cons node52 (.cons node42 (.cons node388 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node450 : Claim [22,155,160,209,234,250] :=
  branch 2 (.cons node167 (.cons node154 (.cons node0 (.cons node0 (.cons node409 (.cons node366 (.cons node446 (.cons node169 (.cons node170 (.cons node171 (.cons node161 (.cons node0 (.cons node172 (.cons node163 (.cons node336 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node451 : Claim [22,70,160,209,234,250] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node449 (.cons node427 (.cons node146 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node450 (.cons node429 (.cons node216 (.cons node275 (.cons node430 .nil)))))))))))))))) (by decide +kernel)

theorem node452 : Claim [22,160,209,234,250] :=
  branch 4 (.cons node211 (.cons node448 (.cons node91 (.cons node92 (.cons node0 (.cons node0 (.cons node451 (.cons node97 (.cons node98 (.cons node99 (.cons node278 (.cons node101 (.cons node102 (.cons node0 (.cons node279 (.cons node280 .nil)))))))))))))))) (by decide +kernel)

theorem node453 : Claim [22,160,234,250] :=
  branch 13 (.cons node126 (.cons node452 (.cons node106 (.cons node107 (.cons node108 (.cons node0 (.cons node0 (.cons node109 (.cons node110 (.cons node111 (.cons node282 (.cons node113 (.cons node114 (.cons node0 (.cons node283 (.cons node284 .nil)))))))))))))))) (by decide +kernel)

theorem node454 : Claim [148,189,234] :=
  leaf [0,3,4,5,7,8,9] [2,6,10,11,13,14] (by decide +kernel)

theorem node455 : Claim [29,65,148,160,234] :=
  branch 11 (.cons node72 (.cons node33 (.cons node34 (.cons node0 (.cons node0 (.cons node295 (.cons node443 (.cons node73 (.cons node74 (.cons node75 (.cons node40 (.cons node0 (.cons node76 (.cons node454 (.cons node390 (.cons node44 .nil)))))))))))))))) (by decide +kernel)

theorem node456 : Claim [29,36,65,160,234] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node455 (.cons node261 (.cons node138 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node155 (.cons node265 (.cons node215 (.cons node266 (.cons node267 .nil)))))))))))))))) (by decide +kernel)

theorem node457 : Claim [29,38,65,234] :=
  leaf [0,1,3,4,5,13] [2,6,10,14] (by decide +kernel)

theorem node458 : Claim [45,155,234] :=
  leaf [0,3,4,5,7,8,9,11] [2,6,10,13,14] (by decide +kernel)

theorem node459 : Claim [29,45,65,160,234] :=
  branch 9 (.cons node8 (.cons node0 (.cons node0 (.cons node9 (.cons node455 (.cons node261 (.cons node138 (.cons node13 (.cons node14 (.cons node0 (.cons node15 (.cons node458 (.cons node265 (.cons node215 (.cons node266 (.cons node267 .nil)))))))))))))))) (by decide +kernel)

theorem node460 : Claim [29,65,160,234,250] :=
  branch 2 (.cons node175 (.cons node293 (.cons node0 (.cons node0 (.cons node456 (.cons node299 (.cons node457 (.cons node301 (.cons node302 (.cons node303 (.cons node304 (.cons node0 (.cons node179 (.cons node459 (.cons node307 (.cons node308 .nil)))))))))))))))) (by decide +kernel)

theorem node461 : Claim [29,160,234,250] :=
  branch 4 (.cons node134 (.cons node460 (.cons node91 (.cons node92 (.cons node0 (.cons node0 (.cons node396 (.cons node97 (.cons node98 (.cons node99 (.cons node311 (.cons node101 (.cons node102 (.cons node0 (.cons node312 (.cons node313 .nil)))))))))))))))) (by decide +kernel)

theorem node462 : Claim [111,160,234,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node442 (.cons node46 (.cons node453 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node294 (.cons node71 (.cons node461 (.cons node360 (.cons node394 .nil)))))))))))))))) (by decide +kernel)

theorem node463 : Claim [160,234,250] :=
  branch 6 (.cons node0 (.cons node418 (.cons node238 (.cons node239 (.cons node240 (.cons node241 (.cons node0 (.cons node242 (.cons node243 (.cons node244 (.cons node439 (.cons node318 (.cons node319 (.cons node320 (.cons node0 (.cons node462 .nil)))))))))))))))) (by decide +kernel)

theorem node464 : Claim [160,235] :=
  leaf [3,4,5,6,11,14] [0,1,10] (by decide +kernel)

theorem node465 : Claim [160,236] :=
  leaf [3,4,5,6,12,14] [0,1,10] (by decide +kernel)

theorem node466 : Claim [160,237] :=
  leaf [3,4,5,6,13,14] [0,1,10] (by decide +kernel)

theorem node467 : Claim [160,250] :=
  branch 14 (.cons node0 (.cons node378 (.cons node379 (.cons node380 (.cons node381 (.cons node382 (.cons node383 (.cons node384 (.cons node385 (.cons node386 (.cons node463 (.cons node464 (.cons node465 (.cons node466 (.cons node0 (.cons node0 .nil)))))))))))))))) (by decide +kernel)

theorem node468 : Claim [160,251] :=
  leaf [3,4,5,6,11,14,15] [0,1,10] (by decide +kernel)

theorem node469 : Claim [160,252] :=
  leaf [3,4,5,6,12,14,15] [0,1,10] (by decide +kernel)

theorem node470 : Claim [160,253] :=
  leaf [3,4,5,6,13,14,15] [0,1,10] (by decide +kernel)

theorem node471 : Claim [160,254] :=
  leaf [3,4,5,6,14,15] [0,1,10] (by decide +kernel)

theorem node472 : Claim [160] :=
  branch 15 (.cons node0 (.cons node0 (.cons node0 (.cons node1 (.cons node2 (.cons node3 (.cons node4 (.cons node5 (.cons node6 (.cons node7 (.cons node467 (.cons node468 (.cons node469 (.cons node470 (.cons node471 (.cons node0 .nil)))))))))))))))) (by decide +kernel)

theorem node473 : Claim [161] :=
  leaf [0,2,3,4,5,7,8] [1,10] (by decide +kernel)

theorem node474 : Claim [164] :=
  leaf [0,2,3,5,7,8,12] [1,4,6,10,13,14,15] (by decide +kernel)

theorem node475 : Claim [165,242] :=
  leaf [2,3,4,6,13,14,15] [0,1,5,10] (by decide +kernel)

theorem node476 : Claim [165,243] :=
  leaf [3,4,6,13,14,15] [0,1,5,10] (by decide +kernel)

theorem node477 : Claim [165,244] :=
  leaf [3,4,6,13,14,15] [0,1,5,10] (by decide +kernel)

theorem node478 : Claim [165,208,245] :=
  leaf [0,1,2,3,4,13] [5,6,10,14,15] (by decide +kernel)

theorem node479 : Claim [165,209,245] :=
  leaf [1,2,3,4,13] [5,6,10,14,15] (by decide +kernel)

theorem node480 : Claim [165,210] :=
  leaf [2,3,4,13] [0,1,5,10] (by decide +kernel)

theorem node481 : Claim [165,211] :=
  leaf [3,4,13] [0,1,5,10] (by decide +kernel)

theorem node482 : Claim [165,212] :=
  leaf [3,4,13] [0,1,5,10] (by decide +kernel)

theorem node483 : Claim [165,215,245] :=
  leaf [1,2,3,4,7,13] [5,6,10,14,15] (by decide +kernel)

theorem node484 : Claim [165,216] :=
  leaf [2,3,4,8,13] [0,1,5,10] (by decide +kernel)

theorem node485 : Claim [165,217,245] :=
  leaf [1,2,3,4,9,13] [5,6,10,14,15] (by decide +kernel)

theorem node486 : Claim [218,245] :=
  leaf [3,5,6,12,14,15] [2,4,10,11,13] (by decide +kernel)

theorem node487 : Claim [165,219] :=
  leaf [3,4,11,13] [0,1,5,10] (by decide +kernel)

theorem node488 : Claim [165,220] :=
  leaf [3,4,12,13] [0,1,5,10] (by decide +kernel)

theorem node489 : Claim [97,165,222] :=
  leaf [0,2,3,4,7,8,13,14] [1,5,6,10] (by decide +kernel)

theorem node490 : Claim [98,165] :=
  leaf [2,3,4,6,13] [0,1,5,10] (by decide +kernel)

theorem node491 : Claim [99,165] :=
  leaf [3,4,6,13] [0,1,5,10] (by decide +kernel)

theorem node492 : Claim [100,165] :=
  leaf [3,4,6,13] [0,1,5,10] (by decide +kernel)

theorem node493 : Claim [101,165,222] :=
  leaf [0,1,2,3,4,13,14] [5,6,10] (by decide +kernel)

theorem node494 : Claim [103,165] :=
  leaf [2,3,4,6,7,8,13] [0,1,5,10] (by decide +kernel)

theorem node495 : Claim [104,165] :=
  leaf [2,3,4,6,8,13] [0,1,5,10] (by decide +kernel)

theorem node496 : Claim [105,165] :=
  leaf [2,3,4,6,9,13] [0,1,5,10] (by decide +kernel)

theorem node497 : Claim [106,165,222] :=
  leaf [0,1,2,3,4,13,14] [5,6,10] (by decide +kernel)

theorem node498 : Claim [107,165] :=
  leaf [3,4,6,11,13] [0,1,5,10] (by decide +kernel)

theorem node499 : Claim [108,165] :=
  leaf [3,4,6,12,13] [0,1,5,10] (by decide +kernel)

theorem node500 : Claim [109,165] :=
  leaf [3,4,6,13] [0,1,5,10] (by decide +kernel)

theorem node501 : Claim [111,165,222,245] :=
  leaf [0,1,2,3,4,13,14] [5,6,10,15] (by decide +kernel)

theorem node502 : Claim [165,222,245] :=
  branch 6 (.cons node0 (.cons node489 (.cons node490 (.cons node491 (.cons node492 (.cons node493 (.cons node0 (.cons node494 (.cons node495 (.cons node496 (.cons node497 (.cons node498 (.cons node499 (.cons node500 (.cons node0 (.cons node501 .nil)))))))))))))))) (by decide +kernel)

theorem node503 : Claim [165,223,225] :=
  leaf [0,2,3,4,7,8,13,15] [1,5,6,10,14] (by decide +kernel)

theorem node504 : Claim [165,226] :=
  leaf [2,3,4,6,13,14] [0,1,5,10] (by decide +kernel)

theorem node505 : Claim [165,227] :=
  leaf [3,4,6,13,14] [0,1,5,10] (by decide +kernel)

theorem node506 : Claim [165,228] :=
  leaf [3,4,6,13,14] [0,1,5,10] (by decide +kernel)

theorem node507 : Claim [165,223,229] :=
  leaf [0,1,2,3,4,13,15] [5,6,10,14] (by decide +kernel)

theorem node508 : Claim [165,230] :=
  leaf [3,4,6,13,14] [0,1,5,10] (by decide +kernel)

theorem node509 : Claim [165,231] :=
  leaf [2,3,4,6,7,8,13,14] [0,1,5,10] (by decide +kernel)

theorem node510 : Claim [165,232] :=
  leaf [2,3,4,6,8,13,14] [0,1,5,10] (by decide +kernel)

theorem node511 : Claim [165,233] :=
  leaf [2,3,4,6,9,13,14] [0,1,5,10] (by decide +kernel)

theorem node512 : Claim [165,223,234] :=
  leaf [0,1,2,3,4,13,15] [5,6,10,14] (by decide +kernel)

theorem node513 : Claim [165,235] :=
  leaf [3,4,6,11,13,14] [0,1,5,10] (by decide +kernel)

theorem node514 : Claim [165,236] :=
  leaf [3,4,6,12,13,14] [0,1,5,10] (by decide +kernel)

theorem node515 : Claim [165,237] :=
  leaf [3,4,6,13,14] [0,1,5,10] (by decide +kernel)

theorem node516 : Claim [165,223] :=
  branch 14 (.cons node0 (.cons node503 (.cons node504 (.cons node505 (.cons node506 (.cons node507 (.cons node508 (.cons node509 (.cons node510 (.cons node511 (.cons node512 (.cons node513 (.cons node514 (.cons node515 (.cons node0 (.cons node0 .nil)))))))))))))))) (by decide +kernel)

theorem node517 : Claim [165,245] :=
  branch 13 (.cons node478 (.cons node479 (.cons node480 (.cons node481 (.cons node482 (.cons node0 (.cons node0 (.cons node483 (.cons node484 (.cons node485 (.cons node486 (.cons node487 (.cons node488 (.cons node0 (.cons node502 (.cons node516 .nil)))))))))))))))) (by decide +kernel)

theorem node518 : Claim [165,246] :=
  leaf [3,4,6,13,14,15] [0,1,5,10] (by decide +kernel)

theorem node519 : Claim [165,247] :=
  leaf [2,3,4,6,7,8,13,14,15] [0,1,5,10] (by decide +kernel)

theorem node520 : Claim [165,248] :=
  leaf [2,3,4,6,8,13,14,15] [0,1,5,10] (by decide +kernel)

theorem node521 : Claim [165,249] :=
  leaf [2,3,4,6,9,13,14,15] [0,1,5,10] (by decide +kernel)

theorem node522 : Claim [165,208,250] :=
  leaf [0,1,2,3,4,13] [5,6,10,14,15] (by decide +kernel)

theorem node523 : Claim [165,209,250] :=
  leaf [1,2,3,4,13] [5,6,10,14,15] (by decide +kernel)

theorem node524 : Claim [165,215,250] :=
  leaf [1,2,3,4,7,13] [5,6,10,14,15] (by decide +kernel)

theorem node525 : Claim [165,217,250] :=
  leaf [1,2,3,4,9,13] [5,6,10,14,15] (by decide +kernel)

theorem node526 : Claim [154,165] :=
  leaf [1,2,3,4,6,13,14,15] [0,5,7,8,9,10] (by decide +kernel)

theorem node527 : Claim [20,155,225,250] :=
  branch 2 (.cons node153 (.cons node154 (.cons node0 (.cons node0 (.cons node194 (.cons node156 (.cons node250 (.cons node158 (.cons node159 (.cons node160 (.cons node161 (.cons node0 (.cons node162 (.cons node251 (.cons node164 (.cons node165 .nil)))))))))))))))) (by decide +kernel)

theorem node528 : Claim [20,165,177,225,250] :=
  branch 9 (.cons node245 (.cons node0 (.cons node0 (.cons node9 (.cons node33 (.cons node246 (.cons node118 (.cons node247 (.cons node248 (.cons node0 (.cons node526 (.cons node527 (.cons node253 (.cons node209 (.cons node254 (.cons node255 .nil)))))))))))))))) (by decide +kernel)

theorem node529 : Claim [20,165,225,250] :=
  branch 11 (.cons node32 (.cons node528 (.cons node119 (.cons node0 (.cons node0 (.cons node35 (.cons node120 (.cons node37 (.cons node38 (.cons node39 (.cons node121 (.cons node0 (.cons node41 (.cons node122 (.cons node123 (.cons node124 .nil)))))))))))))))) (by decide +kernel)

theorem node530 : Claim [33,165] :=
  branch 9 (.cons node286 (.cons node0 (.cons node0 (.cons node9 (.cons node58 (.cons node287 (.cons node127 (.cons node288 (.cons node289 (.cons node0 (.cons node526 (.cons node154 (.cons node290 (.cons node212 (.cons node291 (.cons node292 .nil)))))))))))))))) (by decide +kernel)

theorem node531 : Claim [27,165,250] :=
  branch 2 (.cons node57 (.cons node530 (.cons node0 (.cons node0 (.cons node59 (.cons node60 (.cons node128 (.cons node62 (.cons node63 (.cons node64 (.cons node129 (.cons node0 (.cons node66 (.cons node130 (.cons node131 (.cons node132 .nil)))))))))))))))) (by decide +kernel)

theorem node532 : Claim [64,165,250] :=
  leaf [0,1,2,3,4] [5,6,10,14,15] (by decide +kernel)

theorem node533 : Claim [65,165,250] :=
  leaf [1,2,3,4] [5,6,10,14,15] (by decide +kernel)

theorem node534 : Claim [66,165] :=
  leaf [2,3,4] [0,1,5,10] (by decide +kernel)

theorem node535 : Claim [67,165] :=
  leaf [3,4] [0,1,5,10] (by decide +kernel)

theorem node536 : Claim [71,165,250] :=
  leaf [1,2,3,4,7] [5,6,10,14,15] (by decide +kernel)

theorem node537 : Claim [72,165] :=
  leaf [2,3,4,8] [0,1,5,10] (by decide +kernel)

theorem node538 : Claim [73,165,250] :=
  leaf [1,2,3,4,9] [5,6,10,14,15] (by decide +kernel)

theorem node539 : Claim [75,165] :=
  leaf [3,4,11] [0,1,5,10] (by decide +kernel)

theorem node540 : Claim [76,165] :=
  leaf [3,4,12] [0,1,5,10] (by decide +kernel)

theorem node541 : Claim [29,165,250] :=
  branch 4 (.cons node532 (.cons node533 (.cons node534 (.cons node535 (.cons node0 (.cons node0 (.cons node93 (.cons node536 (.cons node537 (.cons node538 (.cons node311 (.cons node539 (.cons node540 (.cons node0 (.cons node312 (.cons node313 .nil)))))))))))))))) (by decide +kernel)

theorem node542 : Claim [30,218] :=
  leaf [0,1,3,5,12,14] [2,4,10,11,13] (by decide +kernel)

theorem node543 : Claim [165,218,225,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node529 (.cons node46 (.cons node282 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node531 (.cons node71 (.cons node541 (.cons node542 (.cons node371 .nil)))))))))))))))) (by decide +kernel)

theorem node544 : Claim [218,229] :=
  leaf [3,5,6,12,14] [2,4,10,11,13] (by decide +kernel)

theorem node545 : Claim [36,165,177,234] :=
  branch 9 (.cons node245 (.cons node0 (.cons node0 (.cons node9 (.cons node33 (.cons node246 (.cons node118 (.cons node247 (.cons node248 (.cons node0 (.cons node526 (.cons node409 (.cons node253 (.cons node209 (.cons node254 (.cons node255 .nil)))))))))))))))) (by decide +kernel)

theorem node546 : Claim [20,36,165,234,250] :=
  branch 11 (.cons node32 (.cons node545 (.cons node119 (.cons node0 (.cons node0 (.cons node35 (.cons node120 (.cons node37 (.cons node38 (.cons node39 (.cons node121 (.cons node0 (.cons node41 (.cons node122 (.cons node123 (.cons node124 .nil)))))))))))))))) (by decide +kernel)

theorem node547 : Claim [20,165,234,250] :=
  branch 2 (.cons node153 (.cons node530 (.cons node0 (.cons node0 (.cons node546 (.cons node156 (.cons node250 (.cons node158 (.cons node159 (.cons node160 (.cons node324 (.cons node0 (.cons node162 (.cons node251 (.cons node325 (.cons node326 .nil)))))))))))))))) (by decide +kernel)

theorem node548 : Claim [165,218,234,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node547 (.cons node46 (.cons node282 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node531 (.cons node71 (.cons node541 (.cons node542 (.cons node394 .nil)))))))))))))))) (by decide +kernel)

theorem node549 : Claim [165,218,250] :=
  branch 14 (.cons node0 (.cons node543 (.cons node504 (.cons node505 (.cons node506 (.cons node544 (.cons node508 (.cons node509 (.cons node510 (.cons node511 (.cons node548 (.cons node513 (.cons node514 (.cons node515 (.cons node0 (.cons node0 .nil)))))))))))))))) (by decide +kernel)

theorem node550 : Claim [111,165,222,250] :=
  leaf [0,1,2,3,4,13,14] [5,6,10,15] (by decide +kernel)

theorem node551 : Claim [165,222,250] :=
  branch 6 (.cons node0 (.cons node489 (.cons node490 (.cons node491 (.cons node492 (.cons node493 (.cons node0 (.cons node494 (.cons node495 (.cons node496 (.cons node497 (.cons node498 (.cons node499 (.cons node500 (.cons node0 (.cons node550 .nil)))))))))))))))) (by decide +kernel)

theorem node552 : Claim [165,250] :=
  branch 13 (.cons node522 (.cons node523 (.cons node480 (.cons node481 (.cons node482 (.cons node0 (.cons node0 (.cons node524 (.cons node484 (.cons node525 (.cons node549 (.cons node487 (.cons node488 (.cons node0 (.cons node551 (.cons node516 .nil)))))))))))))))) (by decide +kernel)

theorem node553 : Claim [165,251] :=
  leaf [3,4,6,11,13,14,15] [0,1,5,10] (by decide +kernel)

theorem node554 : Claim [165,252] :=
  leaf [3,4,6,12,13,14,15] [0,1,5,10] (by decide +kernel)

theorem node555 : Claim [165,253] :=
  leaf [3,4,6,13,14,15] [0,1,5,10] (by decide +kernel)

theorem node556 : Claim [165,254] :=
  leaf [3,4,6,13,14,15] [0,1,5,10] (by decide +kernel)

theorem node557 : Claim [165] :=
  branch 15 (.cons node0 (.cons node0 (.cons node475 (.cons node476 (.cons node477 (.cons node517 (.cons node518 (.cons node519 (.cons node520 (.cons node521 (.cons node552 (.cons node553 (.cons node554 (.cons node555 (.cons node556 (.cons node0 .nil)))))))))))))))) (by decide +kernel)

theorem node558 : Claim [166] :=
  leaf [0,2,3,4,5,7,8] [1,6,10,14,15] (by decide +kernel)

theorem node559 : Claim [167,242] :=
  leaf [2,3,4,5,6,14,15] [1,7,10] (by decide +kernel)

theorem node560 : Claim [167,243] :=
  leaf [3,4,5,6,14,15] [1,7,10] (by decide +kernel)

theorem node561 : Claim [167,244] :=
  leaf [3,4,5,6,14,15] [1,7,10] (by decide +kernel)

theorem node562 : Claim [167,245] :=
  leaf [3,4,5,6,14,15] [1,7,10] (by decide +kernel)

theorem node563 : Claim [167,246] :=
  leaf [3,4,5,6,14,15] [1,7,10] (by decide +kernel)

theorem node564 : Claim [144,167] :=
  leaf [1,2,3,4,5,6,14,15] [0,7,8,9,10] (by decide +kernel)

theorem node565 : Claim [148,167,247] :=
  leaf [0,1,2,3,5,12] [4,6,7,8,9,10,13,14,15] (by decide +kernel)

theorem node566 : Claim [149,167] :=
  leaf [1,2,3,4,6,13,14,15] [0,5,7,8,9,10] (by decide +kernel)

theorem node567 : Claim [150,167,247] :=
  leaf [0,1,2,3,4,5] [6,7,8,9,10,14,15] (by decide +kernel)

theorem node568 : Claim [151,167] :=
  leaf [0,1,2,3,4,5] [7,8,9,10] (by decide +kernel)

theorem node569 : Claim [152,167] :=
  leaf [0,1,2,3,4,5] [7,8,9,10] (by decide +kernel)

theorem node570 : Claim [154,167] :=
  leaf [0,1,2,3,4,5] [7,8,9,10] (by decide +kernel)

theorem node571 : Claim [155,167,247] :=
  leaf [0,1,2,3,5,12] [4,6,7,8,9,10,11,13,14,15] (by decide +kernel)

theorem node572 : Claim [156,167] :=
  leaf [1,2,3,4,6,13,14,15] [0,5,7,8,9,10,12] (by decide +kernel)

theorem node573 : Claim [157,167,247] :=
  leaf [0,1,2,3,4,5] [6,7,8,9,10,13,14,15] (by decide +kernel)

theorem node574 : Claim [158,167,247] :=
  leaf [0,1,2,3,4,5] [7,8,9,10,14,15] (by decide +kernel)

theorem node575 : Claim [159,167,247] :=
  leaf [0,1,2,3,4,5] [7,8,9,10,15] (by decide +kernel)

theorem node576 : Claim [167,247] :=
  branch 9 (.cons node564 (.cons node0 (.cons node0 (.cons node9 (.cons node565 (.cons node566 (.cons node567 (.cons node568 (.cons node569 (.cons node0 (.cons node570 (.cons node571 (.cons node572 (.cons node573 (.cons node574 (.cons node575 .nil)))))))))))))))) (by decide +kernel)

theorem node577 : Claim [167,248] :=
  leaf [2,3,4,5,6,8,14,15] [1,7,10] (by decide +kernel)

theorem node578 : Claim [167,249] :=
  leaf [2,3,4,5,6,9,14,15] [1,7,10] (by decide +kernel)

theorem node579 : Claim [148,167,250] :=
  leaf [0,1,2,3,5,12] [4,6,7,8,9,10,13,14,15] (by decide +kernel)

theorem node580 : Claim [150,167,250] :=
  leaf [0,1,2,3,4,5] [6,7,8,9,10,14,15] (by decide +kernel)

theorem node581 : Claim [155,167,250] :=
  leaf [0,1,2,3,5,12] [4,6,7,8,9,10,11,13,14,15] (by decide +kernel)

theorem node582 : Claim [157,167,250] :=
  leaf [0,1,2,3,4,5] [6,7,8,9,10,13,14,15] (by decide +kernel)

theorem node583 : Claim [158,167,250] :=
  leaf [0,1,2,3,4,5] [7,8,9,10,14,15] (by decide +kernel)

theorem node584 : Claim [159,167,250] :=
  leaf [0,1,2,3,4,5] [7,8,9,10,15] (by decide +kernel)

theorem node585 : Claim [167,250] :=
  branch 9 (.cons node564 (.cons node0 (.cons node0 (.cons node9 (.cons node579 (.cons node566 (.cons node580 (.cons node568 (.cons node569 (.cons node0 (.cons node570 (.cons node581 (.cons node572 (.cons node582 (.cons node583 (.cons node584 .nil)))))))))))))))) (by decide +kernel)

theorem node586 : Claim [167,251] :=
  leaf [3,4,5,6,11,14,15] [1,7,10] (by decide +kernel)

theorem node587 : Claim [167,252] :=
  leaf [3,4,5,6,12,14,15] [1,7,10] (by decide +kernel)

theorem node588 : Claim [167,253] :=
  leaf [3,4,5,6,13,14,15] [1,7,10] (by decide +kernel)

theorem node589 : Claim [167,254] :=
  leaf [3,4,5,6,14,15] [1,7,10] (by decide +kernel)

theorem node590 : Claim [167] :=
  branch 15 (.cons node0 (.cons node0 (.cons node559 (.cons node560 (.cons node561 (.cons node562 (.cons node563 (.cons node576 (.cons node577 (.cons node578 (.cons node585 (.cons node586 (.cons node587 (.cons node588 (.cons node589 (.cons node0 .nil)))))))))))))))) (by decide +kernel)

theorem node591 : Claim [168,242] :=
  leaf [2,3,4,5,6,14,15] [1,8,9,10] (by decide +kernel)

theorem node592 : Claim [168,243] :=
  leaf [3,4,5,6,14,15] [1,8,9,10] (by decide +kernel)

theorem node593 : Claim [168,244] :=
  leaf [3,4,5,6,14,15] [1,8,9,10] (by decide +kernel)

theorem node594 : Claim [168,245] :=
  leaf [3,4,5,6,14,15] [1,8,9,10] (by decide +kernel)

theorem node595 : Claim [168,246] :=
  leaf [3,4,5,6,14,15] [1,8,9,10] (by decide +kernel)

theorem node596 : Claim [144,168] :=
  leaf [1,2,3,4,5,6,14,15] [0,7,8,9,10] (by decide +kernel)

theorem node597 : Claim [148,168,247] :=
  leaf [0,1,2,3,5,12] [4,6,7,8,9,10,13,14,15] (by decide +kernel)

theorem node598 : Claim [149,168] :=
  leaf [1,2,3,4,6,13,14,15] [0,5,7,8,9,10] (by decide +kernel)

theorem node599 : Claim [150,168,247] :=
  leaf [0,1,2,3,4,5] [6,7,8,9,10,14,15] (by decide +kernel)

theorem node600 : Claim [151,168] :=
  leaf [0,1,2,3,4,5] [7,8,9,10] (by decide +kernel)

theorem node601 : Claim [152,168] :=
  leaf [0,1,2,3,4,5] [8,9,10] (by decide +kernel)

theorem node602 : Claim [154,168] :=
  leaf [0,1,2,3,4,5] [8,9,10] (by decide +kernel)

theorem node603 : Claim [155,168,247] :=
  leaf [0,1,2,3,5,12] [4,6,7,8,9,10,11,13,14,15] (by decide +kernel)

theorem node604 : Claim [156,168] :=
  leaf [1,2,3,4,6,13,14,15] [0,5,7,8,9,10,12] (by decide +kernel)

theorem node605 : Claim [157,168,247] :=
  leaf [0,1,2,3,4,5] [6,7,8,9,10,13,14,15] (by decide +kernel)

theorem node606 : Claim [158,168,247] :=
  leaf [0,1,2,3,4,5] [7,8,9,10,14,15] (by decide +kernel)

theorem node607 : Claim [159,168,247] :=
  leaf [0,1,2,3,4,5] [7,8,9,10,15] (by decide +kernel)

theorem node608 : Claim [168,247] :=
  branch 9 (.cons node596 (.cons node0 (.cons node0 (.cons node9 (.cons node597 (.cons node598 (.cons node599 (.cons node600 (.cons node601 (.cons node0 (.cons node602 (.cons node603 (.cons node604 (.cons node605 (.cons node606 (.cons node607 .nil)))))))))))))))) (by decide +kernel)

theorem node609 : Claim [148,168,248] :=
  leaf [0,1,2,3,5,12] [4,6,8,9,10,13,14,15] (by decide +kernel)

theorem node610 : Claim [150,168,248] :=
  leaf [0,1,2,3,4,5] [6,8,9,10,14,15] (by decide +kernel)

theorem node611 : Claim [155,168,248] :=
  leaf [0,1,2,3,5,12] [4,6,8,9,10,11,13,14,15] (by decide +kernel)

theorem node612 : Claim [157,168,248] :=
  leaf [0,1,2,3,4,5] [6,8,9,10,13,14,15] (by decide +kernel)

theorem node613 : Claim [158,168,248] :=
  leaf [0,1,2,3,4,5] [8,9,10,14,15] (by decide +kernel)

theorem node614 : Claim [159,168,248] :=
  leaf [0,1,2,3,4,5] [8,9,10,15] (by decide +kernel)

theorem node615 : Claim [168,248] :=
  branch 9 (.cons node596 (.cons node0 (.cons node0 (.cons node9 (.cons node609 (.cons node598 (.cons node610 (.cons node600 (.cons node601 (.cons node0 (.cons node602 (.cons node611 (.cons node604 (.cons node612 (.cons node613 (.cons node614 .nil)))))))))))))))) (by decide +kernel)

theorem node616 : Claim [148,168,249] :=
  leaf [0,1,2,3,5,12] [4,6,8,9,10,13,14,15] (by decide +kernel)

theorem node617 : Claim [150,168,249] :=
  leaf [0,1,2,3,4,5] [6,8,9,10,14,15] (by decide +kernel)

theorem node618 : Claim [155,168,249] :=
  leaf [0,1,2,3,5,12] [4,6,8,9,10,11,13,14,15] (by decide +kernel)

theorem node619 : Claim [157,168,249] :=
  leaf [0,1,2,3,4,5] [6,8,9,10,13,14,15] (by decide +kernel)

theorem node620 : Claim [158,168,249] :=
  leaf [0,1,2,3,4,5] [8,9,10,14,15] (by decide +kernel)

theorem node621 : Claim [159,168,249] :=
  leaf [0,1,2,3,4,5] [8,9,10,15] (by decide +kernel)

theorem node622 : Claim [168,249] :=
  branch 9 (.cons node596 (.cons node0 (.cons node0 (.cons node9 (.cons node616 (.cons node598 (.cons node617 (.cons node600 (.cons node601 (.cons node0 (.cons node602 (.cons node618 (.cons node604 (.cons node619 (.cons node620 (.cons node621 .nil)))))))))))))))) (by decide +kernel)

theorem node623 : Claim [148,168,250] :=
  leaf [0,1,2,3,5,12] [4,6,8,9,10,13,14,15] (by decide +kernel)

theorem node624 : Claim [150,168,250] :=
  leaf [0,1,2,3,4,5] [6,8,9,10,14,15] (by decide +kernel)

theorem node625 : Claim [155,168,250] :=
  leaf [0,1,2,3,5,12] [4,6,8,9,10,11,13,14,15] (by decide +kernel)

theorem node626 : Claim [157,168,250] :=
  leaf [0,1,2,3,4,5] [6,8,9,10,13,14,15] (by decide +kernel)

theorem node627 : Claim [158,168,250] :=
  leaf [0,1,2,3,4,5] [8,9,10,14,15] (by decide +kernel)

theorem node628 : Claim [159,168,250] :=
  leaf [0,1,2,3,4,5] [8,9,10,15] (by decide +kernel)

theorem node629 : Claim [168,250] :=
  branch 9 (.cons node596 (.cons node0 (.cons node0 (.cons node9 (.cons node623 (.cons node598 (.cons node624 (.cons node600 (.cons node601 (.cons node0 (.cons node602 (.cons node625 (.cons node604 (.cons node626 (.cons node627 (.cons node628 .nil)))))))))))))))) (by decide +kernel)

theorem node630 : Claim [168,251] :=
  leaf [3,4,5,6,11,14,15] [1,8,9,10] (by decide +kernel)

theorem node631 : Claim [168,252] :=
  leaf [3,4,5,6,12,14,15] [1,8,9,10] (by decide +kernel)

theorem node632 : Claim [168,253] :=
  leaf [3,4,5,6,13,14,15] [1,8,9,10] (by decide +kernel)

theorem node633 : Claim [168,254] :=
  leaf [3,4,5,6,14,15] [1,8,9,10] (by decide +kernel)

theorem node634 : Claim [168] :=
  branch 15 (.cons node0 (.cons node0 (.cons node591 (.cons node592 (.cons node593 (.cons node594 (.cons node595 (.cons node608 (.cons node615 (.cons node622 (.cons node629 (.cons node630 (.cons node631 (.cons node632 (.cons node633 (.cons node0 .nil)))))))))))))))) (by decide +kernel)

theorem node635 : Claim [169] :=
  leaf [0,2,3,4,5,7,8] [1,9,10] (by decide +kernel)

theorem node636 : Claim [171] :=
  leaf [0,2,3,5,7,8,12] [1,4,6,10,11,13,14,15] (by decide +kernel)

theorem node637 : Claim [172,242] :=
  leaf [2,3,4,6,13,14,15] [0,1,5,10,12] (by decide +kernel)

theorem node638 : Claim [172,243] :=
  leaf [3,4,6,13,14,15] [0,1,5,10,12] (by decide +kernel)

theorem node639 : Claim [172,244] :=
  leaf [3,4,6,13,14,15] [0,1,5,10,12] (by decide +kernel)

theorem node640 : Claim [172,192,245] :=
  leaf [3,4,5,6,14,15] [0,1,10,12] (by decide +kernel)

theorem node641 : Claim [172,193] :=
  leaf [0,2,3,4,5,7,8] [1,10,12] (by decide +kernel)

theorem node642 : Claim [172,208,245] :=
  leaf [0,1,2,3,4,13] [5,6,10,12,14,15] (by decide +kernel)

theorem node643 : Claim [172,209,245] :=
  leaf [1,2,3,4,13] [5,6,10,12,14,15] (by decide +kernel)

theorem node644 : Claim [172,210] :=
  leaf [2,3,4,13] [0,1,5,10,12] (by decide +kernel)

theorem node645 : Claim [172,211] :=
  leaf [3,4,13] [0,1,5,10,12] (by decide +kernel)

theorem node646 : Claim [172,212] :=
  leaf [3,4,13] [0,1,5,10,12] (by decide +kernel)

theorem node647 : Claim [172,215,245] :=
  leaf [1,2,3,4,7,13] [5,6,10,12,14,15] (by decide +kernel)

theorem node648 : Claim [172,216] :=
  leaf [2,3,4,8,13] [0,1,5,10,12] (by decide +kernel)

theorem node649 : Claim [172,217,245] :=
  leaf [1,2,3,4,9,13] [5,6,10,12,14,15] (by decide +kernel)

theorem node650 : Claim [172,219] :=
  leaf [3,4,11,13] [0,1,5,10,12] (by decide +kernel)

theorem node651 : Claim [176,245] :=
  leaf [3,4,5,6,14,15] [0,1,2,10,11] (by decide +kernel)

theorem node652 : Claim [177,245] :=
  leaf [3,4,5,6,14,15] [1,2,10,11] (by decide +kernel)

theorem node653 : Claim [178,245] :=
  leaf [3,4,5,6,14,15] [2,10,11] (by decide +kernel)

theorem node654 : Claim [181,220] :=
  leaf [3,4,12,13] [0,1,2,5,10,11] (by decide +kernel)

theorem node655 : Claim [182,220] :=
  leaf [3,4,12,13] [0,1,2,6,10,11] (by decide +kernel)

theorem node656 : Claim [183,245] :=
  leaf [3,4,5,6,14,15] [1,2,7,10,11] (by decide +kernel)

theorem node657 : Claim [184,245] :=
  leaf [3,4,5,6,14,15] [2,8,10,11] (by decide +kernel)

theorem node658 : Claim [185,245] :=
  leaf [3,4,5,6,14,15] [1,2,9,10,11] (by decide +kernel)

theorem node659 : Claim [186,245] :=
  leaf [3,4,5,6,14,15] [2,10,11] (by decide +kernel)

theorem node660 : Claim [188,194,245] :=
  leaf [3,4,5,6,14,15] [2,10,11,12] (by decide +kernel)

theorem node661 : Claim [189,194,220,245] :=
  leaf [3,4,5,6,14,15] [2,10,11,12,13] (by decide +kernel)

theorem node662 : Claim [190,220] :=
  leaf [3,4,12,13] [0,1,2,10,11,14] (by decide +kernel)

theorem node663 : Claim [191,220] :=
  leaf [3,4,12,13] [0,1,2,10,11,15] (by decide +kernel)

theorem node664 : Claim [194,220,245] :=
  branch 11 (.cons node651 (.cons node652 (.cons node653 (.cons node0 (.cons node0 (.cons node654 (.cons node655 (.cons node656 (.cons node657 (.cons node658 (.cons node659 (.cons node0 (.cons node660 (.cons node661 (.cons node662 (.cons node663 .nil)))))))))))))))) (by decide +kernel)

theorem node665 : Claim [97,172,222] :=
  leaf [0,2,3,4,7,8,13,14] [1,5,6,10,12] (by decide +kernel)

theorem node666 : Claim [98,172] :=
  leaf [2,3,4,6,13] [0,1,5,10,12] (by decide +kernel)

theorem node667 : Claim [99,172] :=
  leaf [3,4,6,13] [0,1,5,10,12] (by decide +kernel)

theorem node668 : Claim [100,172] :=
  leaf [3,4,6,13] [0,1,5,10,12] (by decide +kernel)

theorem node669 : Claim [101,172,222] :=
  leaf [0,1,2,3,4,13,14] [5,6,10,12] (by decide +kernel)

theorem node670 : Claim [103,172] :=
  leaf [2,3,4,6,7,8,13] [0,1,5,10,12] (by decide +kernel)

theorem node671 : Claim [104,172] :=
  leaf [2,3,4,6,8,13] [0,1,5,10,12] (by decide +kernel)

theorem node672 : Claim [105,172] :=
  leaf [2,3,4,6,9,13] [0,1,5,10,12] (by decide +kernel)

theorem node673 : Claim [106,172,222] :=
  leaf [0,1,2,3,4,13,14] [5,6,10,12] (by decide +kernel)

theorem node674 : Claim [107,172] :=
  leaf [3,4,6,11,13] [0,1,5,10,12] (by decide +kernel)

theorem node675 : Claim [108,172,222] :=
  leaf [0,1,2,3,4,13,14] [5,6,10,12] (by decide +kernel)

theorem node676 : Claim [109,172] :=
  leaf [3,4,6,13] [0,1,5,10,12] (by decide +kernel)

theorem node677 : Claim [111,172,222,245] :=
  leaf [0,1,2,3,4,13,14] [5,6,10,12,15] (by decide +kernel)

theorem node678 : Claim [172,222,245] :=
  branch 6 (.cons node0 (.cons node665 (.cons node666 (.cons node667 (.cons node668 (.cons node669 (.cons node0 (.cons node670 (.cons node671 (.cons node672 (.cons node673 (.cons node674 (.cons node675 (.cons node676 (.cons node0 (.cons node677 .nil)))))))))))))))) (by decide +kernel)

theorem node679 : Claim [172,223,225] :=
  leaf [0,2,3,4,7,8,13,15] [1,5,6,10,12,14] (by decide +kernel)

theorem node680 : Claim [172,226] :=
  leaf [2,3,4,6,13,14] [0,1,5,10,12] (by decide +kernel)

theorem node681 : Claim [172,227] :=
  leaf [3,4,6,13,14] [0,1,5,10,12] (by decide +kernel)

theorem node682 : Claim [172,228] :=
  leaf [3,4,6,13,14] [0,1,5,10,12] (by decide +kernel)

theorem node683 : Claim [172,223,229] :=
  leaf [0,1,2,3,4,13,15] [5,6,10,12,14] (by decide +kernel)

theorem node684 : Claim [172,230] :=
  leaf [3,4,6,13,14] [0,1,5,10,12] (by decide +kernel)

theorem node685 : Claim [172,231] :=
  leaf [2,3,4,6,7,8,13,14] [0,1,5,10,12] (by decide +kernel)

theorem node686 : Claim [172,232] :=
  leaf [2,3,4,6,8,13,14] [0,1,5,10,12] (by decide +kernel)

theorem node687 : Claim [172,233] :=
  leaf [2,3,4,6,9,13,14] [0,1,5,10,12] (by decide +kernel)

theorem node688 : Claim [172,223,234] :=
  leaf [0,1,2,3,4,13,15] [5,6,10,12,14] (by decide +kernel)

theorem node689 : Claim [172,235] :=
  leaf [3,4,6,11,13,14] [0,1,5,10,12] (by decide +kernel)

theorem node690 : Claim [172,223,236] :=
  leaf [0,1,2,3,4,13,15] [5,6,10,12,14] (by decide +kernel)

theorem node691 : Claim [172,237] :=
  leaf [3,4,6,13,14] [0,1,5,10,12] (by decide +kernel)

theorem node692 : Claim [172,223] :=
  branch 14 (.cons node0 (.cons node679 (.cons node680 (.cons node681 (.cons node682 (.cons node683 (.cons node684 (.cons node685 (.cons node686 (.cons node687 (.cons node688 (.cons node689 (.cons node690 (.cons node691 (.cons node0 (.cons node0 .nil)))))))))))))))) (by decide +kernel)

theorem node693 : Claim [172,194,245] :=
  branch 13 (.cons node642 (.cons node643 (.cons node644 (.cons node645 (.cons node646 (.cons node0 (.cons node0 (.cons node647 (.cons node648 (.cons node649 (.cons node486 (.cons node650 (.cons node664 (.cons node0 (.cons node678 (.cons node692 .nil)))))))))))))))) (by decide +kernel)

theorem node694 : Claim [195] :=
  leaf [3,12] [0,1,2,4,5,10,11] (by decide +kernel)

theorem node695 : Claim [172,198] :=
  leaf [0,2,3,4,5,7,8] [1,6,10,12,14,15] (by decide +kernel)

theorem node696 : Claim [172,199,245] :=
  leaf [3,4,5,6,14,15] [1,7,10,12] (by decide +kernel)

theorem node697 : Claim [172,200,245] :=
  leaf [3,4,5,6,14,15] [1,8,9,10,12] (by decide +kernel)

theorem node698 : Claim [172,201] :=
  leaf [0,2,3,4,5,7,8] [1,9,10,12] (by decide +kernel)

theorem node699 : Claim [172,202] :=
  leaf [0,1,2,3,4,5] [10,12] (by decide +kernel)

theorem node700 : Claim [172,181,245] :=
  branch 13 (.cons node642 (.cons node643 (.cons node644 (.cons node645 (.cons node646 (.cons node0 (.cons node0 (.cons node647 (.cons node648 (.cons node649 (.cons node486 (.cons node650 (.cons node654 (.cons node0 (.cons node678 (.cons node692 .nil)))))))))))))))) (by decide +kernel)

theorem node701 : Claim [172,182,203] :=
  leaf [0,2,3,4,5,7,8] [1,6,10,11,12,14,15] (by decide +kernel)

theorem node702 : Claim [172,188,203] :=
  leaf [0,1,2,3,4,5] [10,11,12] (by decide +kernel)

theorem node703 : Claim [172,189,203] :=
  leaf [0,2,3,4,5,7,8] [1,6,10,11,12,13,14,15] (by decide +kernel)

theorem node704 : Claim [172,190,203] :=
  leaf [0,2,3,4,5,7,8] [1,10,11,12,14,15] (by decide +kernel)

theorem node705 : Claim [172,191,203] :=
  leaf [0,2,3,4,5,7,8] [1,10,11,12,15] (by decide +kernel)

theorem node706 : Claim [172,203,245] :=
  branch 11 (.cons node651 (.cons node652 (.cons node653 (.cons node0 (.cons node0 (.cons node700 (.cons node701 (.cons node656 (.cons node657 (.cons node658 (.cons node659 (.cons node0 (.cons node702 (.cons node703 (.cons node704 (.cons node705 .nil)))))))))))))))) (by decide +kernel)

theorem node707 : Claim [172,205] :=
  leaf [0,2,3,4,5,7,8] [1,6,10,12,13,14,15] (by decide +kernel)

theorem node708 : Claim [172,206] :=
  leaf [0,2,3,4,5,7,8] [1,10,12,14,15] (by decide +kernel)

theorem node709 : Claim [172,207] :=
  leaf [0,2,3,4,5,7,8] [1,10,12,15] (by decide +kernel)

theorem node710 : Claim [172,245] :=
  branch 12 (.cons node640 (.cons node641 (.cons node693 (.cons node694 (.cons node0 (.cons node0 (.cons node695 (.cons node696 (.cons node697 (.cons node698 (.cons node699 (.cons node706 (.cons node0 (.cons node707 (.cons node708 (.cons node709 .nil)))))))))))))))) (by decide +kernel)

theorem node711 : Claim [172,246] :=
  leaf [3,4,6,13,14,15] [0,1,5,10,12] (by decide +kernel)

theorem node712 : Claim [172,247] :=
  leaf [2,3,4,6,7,8,13,14,15] [0,1,5,10,12] (by decide +kernel)

theorem node713 : Claim [172,248] :=
  leaf [2,3,4,6,8,13,14,15] [0,1,5,10,12] (by decide +kernel)

theorem node714 : Claim [172,249] :=
  leaf [2,3,4,6,9,13,14,15] [0,1,5,10,12] (by decide +kernel)

theorem node715 : Claim [172,208,250] :=
  leaf [0,1,2,3,4,13] [5,6,10,12,14,15] (by decide +kernel)

theorem node716 : Claim [172,209,250] :=
  leaf [1,2,3,4,13] [5,6,10,12,14,15] (by decide +kernel)

theorem node717 : Claim [172,215,250] :=
  leaf [1,2,3,4,7,13] [5,6,10,12,14,15] (by decide +kernel)

theorem node718 : Claim [172,217,250] :=
  leaf [1,2,3,4,9,13] [5,6,10,12,14,15] (by decide +kernel)

theorem node719 : Claim [154,172] :=
  leaf [1,2,3,4,6,13,14,15] [0,5,7,8,9,10,12] (by decide +kernel)

theorem node720 : Claim [20,172,177,225,250] :=
  branch 9 (.cons node245 (.cons node0 (.cons node0 (.cons node9 (.cons node33 (.cons node246 (.cons node118 (.cons node247 (.cons node248 (.cons node0 (.cons node719 (.cons node527 (.cons node253 (.cons node209 (.cons node254 (.cons node255 .nil)))))))))))))))) (by decide +kernel)

theorem node721 : Claim [20,172,225,250] :=
  branch 11 (.cons node32 (.cons node720 (.cons node119 (.cons node0 (.cons node0 (.cons node35 (.cons node120 (.cons node37 (.cons node38 (.cons node39 (.cons node121 (.cons node0 (.cons node41 (.cons node122 (.cons node123 (.cons node124 .nil)))))))))))))))) (by decide +kernel)

theorem node722 : Claim [33,172] :=
  branch 9 (.cons node286 (.cons node0 (.cons node0 (.cons node9 (.cons node58 (.cons node287 (.cons node127 (.cons node288 (.cons node289 (.cons node0 (.cons node719 (.cons node154 (.cons node290 (.cons node212 (.cons node291 (.cons node292 .nil)))))))))))))))) (by decide +kernel)

theorem node723 : Claim [27,172,250] :=
  branch 2 (.cons node57 (.cons node722 (.cons node0 (.cons node0 (.cons node59 (.cons node60 (.cons node128 (.cons node62 (.cons node63 (.cons node64 (.cons node129 (.cons node0 (.cons node66 (.cons node130 (.cons node131 (.cons node132 .nil)))))))))))))))) (by decide +kernel)

theorem node724 : Claim [64,172,250] :=
  leaf [0,1,2,3,4] [5,6,10,12,14,15] (by decide +kernel)

theorem node725 : Claim [65,172,250] :=
  leaf [1,2,3,4] [5,6,10,12,14,15] (by decide +kernel)

theorem node726 : Claim [66,172] :=
  leaf [2,3,4] [0,1,5,10,12] (by decide +kernel)

theorem node727 : Claim [67,172] :=
  leaf [3,4] [0,1,5,10,12] (by decide +kernel)

theorem node728 : Claim [71,172,250] :=
  leaf [1,2,3,4,7] [5,6,10,12,14,15] (by decide +kernel)

theorem node729 : Claim [72,172] :=
  leaf [2,3,4,8] [0,1,5,10,12] (by decide +kernel)

theorem node730 : Claim [73,172,250] :=
  leaf [1,2,3,4,9] [5,6,10,12,14,15] (by decide +kernel)

theorem node731 : Claim [75,172] :=
  leaf [3,4,11] [0,1,5,10,12] (by decide +kernel)

theorem node732 : Claim [76,177] :=
  leaf [3,4,12] [1,2,10,11] (by decide +kernel)

theorem node733 : Claim [29,178] :=
  leaf [0,1,3,4,5,13] [2,10,11] (by decide +kernel)

theorem node734 : Claim [76,181] :=
  leaf [3,4,12] [0,1,2,5,10,11] (by decide +kernel)

theorem node735 : Claim [29,182,250] :=
  leaf [0,1,3,4,5,13] [2,6,10,11,14,15] (by decide +kernel)

theorem node736 : Claim [29,186] :=
  leaf [0,1,3,4,5,13] [2,10,11] (by decide +kernel)

theorem node737 : Claim [76,189] :=
  leaf [3,4,12] [0,1,2,5,10,11,13] (by decide +kernel)

theorem node738 : Claim [29,190,250] :=
  leaf [0,1,3,4,5,13] [2,10,11,14,15] (by decide +kernel)

theorem node739 : Claim [29,191,250] :=
  leaf [0,1,3,4,5,13] [2,10,11,15] (by decide +kernel)

theorem node740 : Claim [29,76,250] :=
  branch 11 (.cons node72 (.cons node732 (.cons node733 (.cons node0 (.cons node0 (.cons node734 (.cons node735 (.cons node73 (.cons node74 (.cons node75 (.cons node736 (.cons node0 (.cons node76 (.cons node737 (.cons node738 (.cons node739 .nil)))))))))))))))) (by decide +kernel)

theorem node741 : Claim [29,172,250] :=
  branch 4 (.cons node724 (.cons node725 (.cons node726 (.cons node727 (.cons node0 (.cons node0 (.cons node93 (.cons node728 (.cons node729 (.cons node730 (.cons node311 (.cons node731 (.cons node740 (.cons node0 (.cons node312 (.cons node313 .nil)))))))))))))))) (by decide +kernel)

theorem node742 : Claim [172,218,225,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node721 (.cons node46 (.cons node282 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node723 (.cons node71 (.cons node741 (.cons node542 (.cons node371 .nil)))))))))))))))) (by decide +kernel)

theorem node743 : Claim [36,172,177,234] :=
  branch 9 (.cons node245 (.cons node0 (.cons node0 (.cons node9 (.cons node33 (.cons node246 (.cons node118 (.cons node247 (.cons node248 (.cons node0 (.cons node719 (.cons node409 (.cons node253 (.cons node209 (.cons node254 (.cons node255 .nil)))))))))))))))) (by decide +kernel)

theorem node744 : Claim [20,36,172,234,250] :=
  branch 11 (.cons node32 (.cons node743 (.cons node119 (.cons node0 (.cons node0 (.cons node35 (.cons node120 (.cons node37 (.cons node38 (.cons node39 (.cons node121 (.cons node0 (.cons node41 (.cons node122 (.cons node123 (.cons node124 .nil)))))))))))))))) (by decide +kernel)

theorem node745 : Claim [20,172,234,250] :=
  branch 2 (.cons node153 (.cons node722 (.cons node0 (.cons node0 (.cons node744 (.cons node156 (.cons node250 (.cons node158 (.cons node159 (.cons node160 (.cons node324 (.cons node0 (.cons node162 (.cons node251 (.cons node325 (.cons node326 .nil)))))))))))))))) (by decide +kernel)

theorem node746 : Claim [172,218,234,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node745 (.cons node46 (.cons node282 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node723 (.cons node71 (.cons node741 (.cons node542 (.cons node394 .nil)))))))))))))))) (by decide +kernel)

theorem node747 : Claim [218,236] :=
  leaf [3,5,6,12,14] [2,4,10,11,13] (by decide +kernel)

theorem node748 : Claim [172,218,250] :=
  branch 14 (.cons node0 (.cons node742 (.cons node680 (.cons node681 (.cons node682 (.cons node544 (.cons node684 (.cons node685 (.cons node686 (.cons node687 (.cons node746 (.cons node689 (.cons node747 (.cons node691 (.cons node0 (.cons node0 .nil)))))))))))))))) (by decide +kernel)

theorem node749 : Claim [176,220] :=
  leaf [3,4,12,13] [0,1,2,10,11] (by decide +kernel)

theorem node750 : Claim [177,220] :=
  leaf [3,4,12,13] [1,2,10,11] (by decide +kernel)

theorem node751 : Claim [178,220] :=
  leaf [3,4,12,13] [2,10,11] (by decide +kernel)

theorem node752 : Claim [183,220] :=
  leaf [3,4,12,13] [1,2,7,10,11] (by decide +kernel)

theorem node753 : Claim [184,220] :=
  leaf [3,4,12,13] [2,8,10,11] (by decide +kernel)

theorem node754 : Claim [185,220] :=
  leaf [3,4,12,13] [1,2,9,10,11] (by decide +kernel)

theorem node755 : Claim [186,220] :=
  leaf [3,4,12,13] [2,10,11] (by decide +kernel)

theorem node756 : Claim [172,188,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node41 (.cons node46 (.cons node52 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node723 (.cons node71 (.cons node76 (.cons node82 (.cons node88 .nil)))))))))))))))) (by decide +kernel)

theorem node757 : Claim [22,70,189] :=
  leaf [1,3,4,6,14,15] [0,2,5,7,8,10,11,13] (by decide +kernel)

theorem node758 : Claim [22,172,189,250] :=
  branch 4 (.cons node724 (.cons node725 (.cons node726 (.cons node727 (.cons node0 (.cons node0 (.cons node757 (.cons node728 (.cons node729 (.cons node730 (.cons node278 (.cons node731 (.cons node737 (.cons node0 (.cons node279 (.cons node280 .nil)))))))))))))))) (by decide +kernel)

theorem node759 : Claim [30,70,189] :=
  leaf [1,3,4,6,14,15] [0,2,5,7,8,10,11,13] (by decide +kernel)

theorem node760 : Claim [30,74] :=
  leaf [0,1,3,5,12,14] [2,4,10,11] (by decide +kernel)

theorem node761 : Claim [30,78,189] :=
  leaf [1,3,4,14,15] [0,2,5,7,8,10,11,13] (by decide +kernel)

theorem node762 : Claim [30,79,189] :=
  leaf [1,3,4,14,15] [0,2,5,7,8,10,11,13] (by decide +kernel)

theorem node763 : Claim [30,172,189,250] :=
  branch 4 (.cons node724 (.cons node725 (.cons node726 (.cons node727 (.cons node0 (.cons node0 (.cons node759 (.cons node728 (.cons node729 (.cons node730 (.cons node760 (.cons node731 (.cons node737 (.cons node0 (.cons node761 (.cons node762 .nil)))))))))))))))) (by decide +kernel)

theorem node764 : Claim [31,70,189] :=
  leaf [1,3,4,6,14,15] [0,2,5,7,8,10,11,13] (by decide +kernel)

theorem node765 : Claim [31,74] :=
  leaf [0,1,3,5,12,15] [2,4,10,11] (by decide +kernel)

theorem node766 : Claim [31,78,189] :=
  leaf [1,3,4,14,15] [0,2,5,7,8,10,11,13] (by decide +kernel)

theorem node767 : Claim [31,79,189] :=
  leaf [1,3,4,15] [0,2,5,7,8,10,11,13] (by decide +kernel)

theorem node768 : Claim [31,172,189,250] :=
  branch 4 (.cons node724 (.cons node725 (.cons node726 (.cons node727 (.cons node0 (.cons node0 (.cons node764 (.cons node728 (.cons node729 (.cons node730 (.cons node765 (.cons node731 (.cons node737 (.cons node0 (.cons node766 (.cons node767 .nil)))))))))))))))) (by decide +kernel)

theorem node769 : Claim [172,189,250] :=
  branch 1 (.cons node30 (.cons node0 (.cons node0 (.cons node31 (.cons node122 (.cons node46 (.cons node758 (.cons node54 (.cons node55 (.cons node56 (.cons node0 (.cons node723 (.cons node71 (.cons node741 (.cons node763 (.cons node768 .nil)))))))))))))))) (by decide +kernel)

theorem node770 : Claim [172,220,250] :=
  branch 11 (.cons node749 (.cons node750 (.cons node751 (.cons node0 (.cons node0 (.cons node654 (.cons node655 (.cons node752 (.cons node753 (.cons node754 (.cons node755 (.cons node0 (.cons node756 (.cons node769 (.cons node662 (.cons node663 .nil)))))))))))))))) (by decide +kernel)

theorem node771 : Claim [111,172,222,250] :=
  leaf [0,1,2,3,4,13,14] [5,6,10,12,15] (by decide +kernel)

theorem node772 : Claim [172,222,250] :=
  branch 6 (.cons node0 (.cons node665 (.cons node666 (.cons node667 (.cons node668 (.cons node669 (.cons node0 (.cons node670 (.cons node671 (.cons node672 (.cons node673 (.cons node674 (.cons node675 (.cons node676 (.cons node0 (.cons node771 .nil)))))))))))))))) (by decide +kernel)

theorem node773 : Claim [172,250] :=
  branch 13 (.cons node715 (.cons node716 (.cons node644 (.cons node645 (.cons node646 (.cons node0 (.cons node0 (.cons node717 (.cons node648 (.cons node718 (.cons node748 (.cons node650 (.cons node770 (.cons node0 (.cons node772 (.cons node692 .nil)))))))))))))))) (by decide +kernel)

theorem node774 : Claim [172,251] :=
  leaf [3,4,6,11,13,14,15] [0,1,5,10,12] (by decide +kernel)

theorem node775 : Claim [172,208,252] :=
  leaf [0,1,2,3,4,13] [5,6,10,12,14,15] (by decide +kernel)

theorem node776 : Claim [172,209,252] :=
  leaf [1,2,3,4,13] [5,6,10,12,14,15] (by decide +kernel)

theorem node777 : Claim [172,215,252] :=
  leaf [1,2,3,4,7,13] [5,6,10,12,14,15] (by decide +kernel)

theorem node778 : Claim [172,217,252] :=
  leaf [1,2,3,4,9,13] [5,6,10,12,14,15] (by decide +kernel)

theorem node779 : Claim [218,252] :=
  leaf [3,5,6,12,14,15] [2,4,10,11,13] (by decide +kernel)

theorem node780 : Claim [81,172] :=
  leaf [0,2,3,4,6,7,8,13] [1,5,10,12] (by decide +kernel)

theorem node781 : Claim [82,172,192] :=
  leaf [2,3,4,5] [0,1,10,12] (by decide +kernel)

theorem node782 : Claim [83,188,192] :=
  leaf [3,4,5] [0,1,2,10,11,12] (by decide +kernel)

theorem node783 : Claim [84,188,192] :=
  leaf [3,4,5] [0,1,2,10,11,12] (by decide +kernel)

theorem node784 : Claim [87,172,192] :=
  leaf [2,3,4,5,7,8] [0,1,10,12] (by decide +kernel)

theorem node785 : Claim [88,172,192] :=
  leaf [2,3,4,5,8] [0,1,10,12] (by decide +kernel)

theorem node786 : Claim [89,172,192] :=
  leaf [2,3,4,5,9] [0,1,10,12] (by decide +kernel)

theorem node787 : Claim [90,172] :=
  leaf [0,1,2,3,4,6,13] [5,10,12] (by decide +kernel)

theorem node788 : Claim [91,172,192] :=
  leaf [3,4,5,11] [0,1,10,12] (by decide +kernel)

theorem node789 : Claim [92,172] :=
  leaf [0,1,2,3,4,6,13] [5,10,12] (by decide +kernel)

theorem node790 : Claim [93,188,192] :=
  leaf [3,4,5,13] [0,1,2,10,11,12] (by decide +kernel)

theorem node791 : Claim [94,172,252] :=
  leaf [0,1,2,3,4,6,13] [5,10,12,14,15] (by decide +kernel)

theorem node792 : Claim [95,172,252] :=
  leaf [0,1,2,3,4,6,13] [5,10,12,15] (by decide +kernel)

theorem node793 : Claim [172,188,192,252] :=
  branch 5 (.cons node0 (.cons node780 (.cons node781 (.cons node782 (.cons node783 (.cons node0 (.cons node0 (.cons node784 (.cons node785 (.cons node786 (.cons node787 (.cons node788 (.cons node789 (.cons node790 (.cons node791 (.cons node792 .nil)))))))))))))))) (by decide +kernel)

theorem node794 : Claim [144,188,194] :=
  leaf [0,3,4,5,7,8,9] [2,10,11,12] (by decide +kernel)

theorem node795 : Claim [148,188,194] :=
  leaf [0,3,4,5,7,8,9] [2,10,11,12] (by decide +kernel)

theorem node796 : Claim [149,188,194] :=
  leaf [0,3,4,5,7,8,9] [2,10,11,12] (by decide +kernel)

theorem node797 : Claim [150,188,194] :=
  leaf [0,3,4,5,6,7,8,9] [2,10,11,12] (by decide +kernel)

theorem node798 : Claim [151,188,194] :=
  leaf [0,3,4,5,7,8,9] [2,10,11,12] (by decide +kernel)

theorem node799 : Claim [152,188,194] :=
  leaf [0,3,4,5,7,8,9] [2,10,11,12] (by decide +kernel)

theorem node800 : Claim [155,172,188] :=
  leaf [1,2,3,4,6,13,14,15] [0,5,7,8,9,10,11,12] (by decide +kernel)

theorem node801 : Claim [156,172] :=
  leaf [1,2,3,4,6,13,14,15] [0,5,7,8,9,10,12] (by decide +kernel)

theorem node802 : Claim [157,188,194] :=
  leaf [0,3,4,5,7,8,9,13] [2,10,11,12] (by decide +kernel)

theorem node803 : Claim [158,188,194] :=
  leaf [0,3,4,5,7,8,9,14] [2,10,11,12] (by decide +kernel)

theorem node804 : Claim [159,188,194] :=
  leaf [0,3,4,5,7,8,9,15] [2,10,11,12] (by decide +kernel)

theorem node805 : Claim [172,188,194] :=
  branch 9 (.cons node794 (.cons node0 (.cons node0 (.cons node9 (.cons node795 (.cons node796 (.cons node797 (.cons node798 (.cons node799 (.cons node0 (.cons node719 (.cons node800 (.cons node801 (.cons node802 (.cons node803 (.cons node804 .nil)))))))))))))))) (by decide +kernel)

theorem node806 : Claim [2,172,199] :=
  leaf [0,2,3,4,5] [1,7,10,12] (by decide +kernel)

theorem node807 : Claim [3,188,199] :=
  leaf [0,3,4,5] [1,2,7,10,11,12] (by decide +kernel)

theorem node808 : Claim [4,188,199] :=
  leaf [0,3,4,5] [1,2,7,10,11,12] (by decide +kernel)

theorem node809 : Claim [5,188,199] :=
  leaf [0,3,4,5] [1,2,7,10,11,12] (by decide +kernel)

theorem node810 : Claim [6,188,199] :=
  leaf [0,3,4,5,6] [1,2,7,10,11,12] (by decide +kernel)

theorem node811 : Claim [8,172,199] :=
  leaf [0,2,3,4,5,8] [1,7,10,12] (by decide +kernel)

theorem node812 : Claim [9,172,199] :=
  leaf [0,2,3,4,5,9] [1,7,10,12] (by decide +kernel)

theorem node813 : Claim [10,172] :=
  leaf [1,2,3,4,6,13,14,15] [0,5,10,12] (by decide +kernel)

theorem node814 : Claim [11,172,199] :=
  leaf [0,3,4,5,11] [1,7,10,12] (by decide +kernel)

theorem node815 : Claim [12,172] :=
  leaf [1,2,3,4,6,13,14,15] [0,5,10,12] (by decide +kernel)

theorem node816 : Claim [13,188,199] :=
  leaf [0,3,4,5,13] [1,2,7,10,11,12] (by decide +kernel)

theorem node817 : Claim [14,188,199] :=
  leaf [0,3,4,5,14] [1,2,7,10,11,12] (by decide +kernel)

theorem node818 : Claim [15,188,199] :=
  leaf [0,3,4,5,15] [1,2,7,10,11,12] (by decide +kernel)

theorem node819 : Claim [172,188,199] :=
  branch 0 (.cons node0 (.cons node0 (.cons node806 (.cons node807 (.cons node808 (.cons node809 (.cons node810 (.cons node0 (.cons node811 (.cons node812 (.cons node813 (.cons node814 (.cons node815 (.cons node816 (.cons node817 (.cons node818 .nil)))))))))))))))) (by decide +kernel)

theorem node820 : Claim [112,188,200] :=
  leaf [0,3,4,5,7] [2,8,10,11,12] (by decide +kernel)

theorem node821 : Claim [114,172,200] :=
  leaf [0,2,3,4,5,7] [1,8,9,10,12] (by decide +kernel)

theorem node822 : Claim [115,188,200] :=
  leaf [0,3,4,5,7] [2,8,10,11,12] (by decide +kernel)

theorem node823 : Claim [116,188,200] :=
  leaf [0,3,4,5,7] [2,8,10,11,12] (by decide +kernel)

theorem node824 : Claim [117,188,200] :=
  leaf [0,3,4,5,7] [2,8,10,11,12] (by decide +kernel)

theorem node825 : Claim [118,188,200] :=
  leaf [0,3,4,5,6,7] [2,8,10,11,12] (by decide +kernel)

theorem node826 : Claim [121,144,188,200] :=
  leaf [0,3,4,5,7,9] [2,8,10,11,12] (by decide +kernel)

theorem node827 : Claim [121,148,188,200] :=
  leaf [0,3,4,5,7,9] [2,8,10,11,12] (by decide +kernel)

theorem node828 : Claim [121,149,188,200] :=
  leaf [0,3,4,5,7,9] [2,8,10,11,12] (by decide +kernel)

theorem node829 : Claim [150,172,200,252] :=
  leaf [0,1,2,3,4,5] [6,8,9,10,12,14,15] (by decide +kernel)

theorem node830 : Claim [151,172,200] :=
  leaf [0,1,2,3,4,5] [7,8,9,10,12] (by decide +kernel)

theorem node831 : Claim [152,172,200] :=
  leaf [0,1,2,3,4,5] [8,9,10,12] (by decide +kernel)

theorem node832 : Claim [157,172,200,252] :=
  leaf [0,1,2,3,4,5] [6,8,9,10,12,13,14,15] (by decide +kernel)

theorem node833 : Claim [158,172,200,252] :=
  leaf [0,1,2,3,4,5] [8,9,10,12,14,15] (by decide +kernel)

theorem node834 : Claim [159,172,200,252] :=
  leaf [0,1,2,3,4,5] [8,9,10,12,15] (by decide +kernel)

theorem node835 : Claim [121,172,188,200,252] :=
  branch 9 (.cons node826 (.cons node0 (.cons node0 (.cons node9 (.cons node827 (.cons node828 (.cons node829 (.cons node830 (.cons node831 (.cons node0 (.cons node719 (.cons node800 (.cons node801 (.cons node832 (.cons node833 (.cons node834 .nil)))))))))))))))) (by decide +kernel)

theorem node836 : Claim [122,172] :=
  leaf [1,2,3,4,6,13,14,15] [0,5,7,10,12] (by decide +kernel)

theorem node837 : Claim [123,172,200] :=
  leaf [0,3,4,5,7,11] [1,8,9,10,12] (by decide +kernel)

theorem node838 : Claim [124,172] :=
  leaf [1,2,3,4,6,13,14,15] [0,5,7,10,12] (by decide +kernel)

theorem node839 : Claim [125,188,200] :=
  leaf [0,3,4,5,7,13] [2,8,10,11,12] (by decide +kernel)

theorem node840 : Claim [126,188,200] :=
  leaf [0,3,4,5,7,14] [2,8,10,11,12] (by decide +kernel)

theorem node841 : Claim [127,188,200] :=
  leaf [0,3,4,5,7,15] [2,8,10,11,12] (by decide +kernel)

theorem node842 : Claim [172,188,200,252] :=
  branch 7 (.cons node820 (.cons node0 (.cons node821 (.cons node822 (.cons node823 (.cons node824 (.cons node825 (.cons node0 (.cons node0 (.cons node835 (.cons node836 (.cons node837 (.cons node838 (.cons node839 (.cons node840 (.cons node841 .nil)))))))))))))))) (by decide +kernel)

theorem node843 : Claim [172,188,252] :=
  branch 12 (.cons node793 (.cons node641 (.cons node805 (.cons node694 (.cons node0 (.cons node0 (.cons node695 (.cons node819 (.cons node842 (.cons node698 (.cons node699 (.cons node702 (.cons node0 (.cons node707 (.cons node708 (.cons node709 .nil)))))))))))))))) (by decide +kernel)

theorem node844 : Claim [64,172,252] :=
  leaf [0,1,2,3,4] [5,6,10,12,14,15] (by decide +kernel)

theorem node845 : Claim [65,172,252] :=
  leaf [1,2,3,4] [5,6,10,12,14,15] (by decide +kernel)

theorem node846 : Claim [70,189,252] :=
  leaf [3,4,6,12,14,15] [0,1,2,5,10,11,13] (by decide +kernel)

theorem node847 : Claim [71,172,252] :=
  leaf [1,2,3,4,7] [5,6,10,12,14,15] (by decide +kernel)

theorem node848 : Claim [73,172,252] :=
  leaf [1,2,3,4,9] [5,6,10,12,14,15] (by decide +kernel)

theorem node849 : Claim [74,252] :=
  leaf [3,5,6,12,14,15] [2,4,10,11] (by decide +kernel)

theorem node850 : Claim [78,189,252] :=
  leaf [3,4,12,14,15] [0,1,2,5,10,11,13] (by decide +kernel)

theorem node851 : Claim [79,189,252] :=
  leaf [3,4,12,15] [0,1,2,5,10,11,13] (by decide +kernel)

theorem node852 : Claim [172,189,252] :=
  branch 4 (.cons node844 (.cons node845 (.cons node726 (.cons node727 (.cons node0 (.cons node0 (.cons node846 (.cons node847 (.cons node729 (.cons node848 (.cons node849 (.cons node731 (.cons node737 (.cons node0 (.cons node850 (.cons node851 .nil)))))))))))))))) (by decide +kernel)

theorem node853 : Claim [172,220,252] :=
  branch 11 (.cons node749 (.cons node750 (.cons node751 (.cons node0 (.cons node0 (.cons node654 (.cons node655 (.cons node752 (.cons node753 (.cons node754 (.cons node755 (.cons node0 (.cons node843 (.cons node852 (.cons node662 (.cons node663 .nil)))))))))))))))) (by decide +kernel)

theorem node854 : Claim [111,172,222,252] :=
  leaf [0,1,2,3,4,13,14] [5,6,10,12,15] (by decide +kernel)

theorem node855 : Claim [172,222,252] :=
  branch 6 (.cons node0 (.cons node665 (.cons node666 (.cons node667 (.cons node668 (.cons node669 (.cons node0 (.cons node670 (.cons node671 (.cons node672 (.cons node673 (.cons node674 (.cons node675 (.cons node676 (.cons node0 (.cons node854 .nil)))))))))))))))) (by decide +kernel)

theorem node856 : Claim [172,252] :=
  branch 13 (.cons node775 (.cons node776 (.cons node644 (.cons node645 (.cons node646 (.cons node0 (.cons node0 (.cons node777 (.cons node648 (.cons node778 (.cons node779 (.cons node650 (.cons node853 (.cons node0 (.cons node855 (.cons node692 .nil)))))))))))))))) (by decide +kernel)

theorem node857 : Claim [172,253] :=
  leaf [3,4,6,13,14,15] [0,1,5,10,12] (by decide +kernel)

theorem node858 : Claim [172,254] :=
  leaf [3,4,6,13,14,15] [0,1,5,10,12] (by decide +kernel)

theorem node859 : Claim [172] :=
  branch 15 (.cons node0 (.cons node0 (.cons node637 (.cons node638 (.cons node639 (.cons node710 (.cons node711 (.cons node712 (.cons node713 (.cons node714 (.cons node773 (.cons node774 (.cons node856 (.cons node857 (.cons node858 (.cons node0 .nil)))))))))))))))) (by decide +kernel)

theorem node860 : Claim [173] :=
  leaf [0,2,3,4,5,7,8] [1,6,10,13,14,15] (by decide +kernel)

theorem node861 : Claim [174] :=
  leaf [0,2,3,4,5,7,8] [1,10,14,15] (by decide +kernel)

theorem node862 : Claim [175] :=
  leaf [0,2,3,4,5,7,8] [1,10,15] (by decide +kernel)

theorem root : Claim [] :=
  branch 10 (.cons node472 (.cons node473 (.cons node0 (.cons node0 (.cons node474 (.cons node557 (.cons node558 (.cons node590 (.cons node634 (.cons node635 (.cons node0 (.cons node636 (.cons node859 (.cons node860 (.cons node861 (.cons node862 .nil)))))))))))))))) (by decide +kernel)

end PEqualNP.Outside.L_lib_29063

open PEqualNP.Outside.L_lib_29063

theorem PEqualNP.Outside.L_lib_29063 : (let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 13], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [0, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  change ∀ v, v < 16 → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧ _ at h
  apply root M (fun v hv => (h v hv).1)
  · intro v hv
    have hlen : ∀ i ∈ List.range 16, (base.getD i []).length = 2 := by decide +kernel
    have hex : ∃ w ∈ M.getD v [], w ∉ base.getD v [] := by
      by_contra! hn
      have sub : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
        simpa only [Finset.subset_iff, List.mem_toFinset] using hn
      have := Finset.card_le_card sub
      have := List.toFinset_card_le (base.getD v [])
      have := hlen v (List.mem_range.mpr hv)
      have := (h v hv).2.2
      omega
    obtain ⟨w,hw,hn⟩ := hex
    obtain ⟨hw',hne⟩ := (h v hv).2.1 w hw
    exact ⟨w,by simpa [choices] using And.intro hw' (And.intro hne hn), (pack M v w hw').mpr hw⟩
  · simp
