import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.TraceCore

inductive Shape where
  | raw (i : Nat)
  | branch (s t : Shape)

def combinations (a b : Finset Nat) : Finset Nat :=
  (a ∪ b) ∪ ((a.biUnion fun x => b.image fun y => x &&& y) ∪
    (a.biUnion fun x => b.image fun y => x ||| y))

def possible (raw : Nat → Nat) (bank : Finset Nat) : Shape → Finset Nat
  | .raw i => insert (raw i) bank
  | .branch s t => bank ∪ combinations (possible raw bank s) (possible raw bank t)

/-- A word records four or more input rows packed in parallel. Each port of
the fixed tree may instead read a common helper. Either projection is free. -/
inductive Realizes (raw : Nat → Nat) (bank : Finset Nat) : Shape → Nat → Prop where
  | input (i) : Realizes raw bank (.raw i) (raw i)
  | tap (s) {v} (ok : v ∈ bank) : Realizes raw bank s v
  | lhs {s t v} : Realizes raw bank s v → Realizes raw bank (.branch s t) v
  | rhs {s t v} : Realizes raw bank t v → Realizes raw bank (.branch s t) v
  | meet {s t u v} : Realizes raw bank s u → Realizes raw bank t v →
      Realizes raw bank (.branch s t) (u &&& v)
  | join {s t u v} : Realizes raw bank s u → Realizes raw bank t v →
      Realizes raw bank (.branch s t) (u ||| v)

theorem sound {raw : Nat → Nat} {bank cap : Finset Nat} (sub : bank ⊆ cap)
    {s v} (h : Realizes raw bank s v) : v ∈ possible raw cap s := by
  induction h with
  | input i => simp [possible]
  | tap s ok =>
    cases s <;> simp [possible, sub ok]
  | lhs h ih => simp [possible, combinations, ih]
  | rhs h ih => simp [possible, combinations, ih]
  | meet l r il ir =>
    apply Finset.mem_union_right
    apply Finset.mem_union_right
    apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨_,il,Finset.mem_image.mpr ⟨_,ir,rfl⟩⟩
  | join l r il ir =>
    apply Finset.mem_union_right
    apply Finset.mem_union_right
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨_,il,Finset.mem_image.mpr ⟨_,ir,rfl⟩⟩

theorem excludes {raw : Nat → Nat} {bank cap : Finset Nat} {s v}
    (bad : v ∉ possible raw cap s) (sub : bank ⊆ cap) : ¬ Realizes raw bank s v :=
  fun r => bad (sound sub r)

/-- A larger profile improves every positive sample and every negative sample. -/
def leOn (goal a b : Nat) : Prop := ∀ i : Nat,
  if goal.testBit i then a.testBit i = true → b.testBit i = true
  else b.testBit i = true → a.testBit i = true

theorem selfOn (g a : Nat) : leOn g a a := by
  intro i
  cases g.testBit i <;> simp

theorem greatest {g v : Nat} (h : leOn g g v) : v = g := by
  apply Nat.eq_of_testBit_eq
  intro i
  specialize h i
  cases a : g.testBit i <;> cases b : v.testBit i <;> simp_all

theorem opOn {g a b u v : Nat} (h : leOn g a u) (k : leOn g b v) :
    leOn g (a &&& b) (u &&& v) ∧ leOn g (a ||| b) (u ||| v) := by
  constructor <;> intro i <;> specialize h i <;> specialize k i <;>
    cases hg : g.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;>
    cases hu : u.testBit i <;> cases hv : v.testBit i <;>
    simp_all [Nat.testBit_and, Nat.testBit_or]

theorem increase {g raw bank cap}
    (mapBank : ∀ a ∈ bank, ∃ b ∈ cap, leOn g a b) {s v}
    (r : Realizes raw bank s v) :
    ∃ z, Realizes raw cap s z ∧ leOn g v z := by
  induction r with
  | input i => exact ⟨_,.input i,selfOn _ _⟩
  | tap s ok =>
    obtain ⟨b,bcap,h⟩ := mapBank _ ok
    exact ⟨b,.tap s bcap,h⟩
  | lhs h ih =>
    obtain ⟨z,hz,rel⟩ := ih
    exact ⟨z,.lhs hz,rel⟩
  | rhs h ih =>
    obtain ⟨z,hz,rel⟩ := ih
    exact ⟨z,.rhs hz,rel⟩
  | meet l r il ir =>
    obtain ⟨a,ha,ra⟩ := il
    obtain ⟨b,hb,rb⟩ := ir
    exact ⟨_,.meet ha hb,(opOn ra rb).1⟩
  | join l r il ir =>
    obtain ⟨a,ha,ra⟩ := il
    obtain ⟨b,hb,rb⟩ := ir
    exact ⟨_,.join ha hb,(opOn ra rb).2⟩

theorem dominatedCut {g raw bank cap s}
    (mapBank : ∀ a ∈ bank, ∃ b ∈ cap, leOn g a b)
    (h : g ∉ possible raw cap s) : ¬ Realizes raw bank s g := by
  intro real
  obtain ⟨z,hz,le⟩ := increase mapBank real
  have eq := greatest le
  exact h (eq ▸ sound (fun _ q => q) hz)

set_option maxRecDepth 12000

def donor : Shape :=
  let w42 := Shape.branch (.raw 27) (.raw 39)
  let w43 := Shape.branch (.raw 22) (.raw 32)
  let w44 := Shape.branch (.raw 22) (.raw 34)
  let w45 := Shape.branch (.raw 34) (.raw 41)
  let w46 := Shape.branch (.raw 21) (.raw 36)
  let w47 := Shape.branch (.raw 35) (.raw 36)
  let w48 := Shape.branch (.raw 35) (.raw 38)
  let w49 := Shape.branch (.raw 27) (.raw 35)
  let w50 := Shape.branch (.raw 25) (.raw 31)
  let w51 := Shape.branch (.raw 22) (.raw 33)
  let w52 := Shape.branch (.raw 33) (.raw 39)
  let w53 := Shape.branch (.raw 38) w44
  let w54 := Shape.branch (.raw 25) w48
  let w55 := Shape.branch (.raw 25) (.raw 30)
  let w56 := Shape.branch (.raw 41) w47
  let w57 := Shape.branch w43 w56
  let w58 := Shape.branch (.raw 26) w51
  let w59 := Shape.branch (.raw 23) (.raw 39)
  let w60 := Shape.branch (.raw 28) w49
  let w61 := Shape.branch w45 w52
  let w62 := Shape.branch (.raw 30) (.raw 31)
  let w63 := Shape.branch (.raw 26) (.raw 34)
  let w64 := Shape.branch (.raw 24) (.raw 33)
  let w65 := Shape.branch (.raw 29) (.raw 37)
  let w66 := Shape.branch (.raw 24) w53
  let w67 := Shape.branch w54 w59
  let w68 := Shape.branch (.raw 15) w57
  let w69 := Shape.branch (.raw 24) (.raw 40)
  let w70 := Shape.branch (.raw 23) (.raw 24)
  let w71 := Shape.branch (.raw 23) (.raw 32)
  let w72 := Shape.branch (.raw 32) (.raw 39)
  let w73 := Shape.branch w60 w64
  let w74 := Shape.branch (.raw 28) (.raw 37)
  let w75 := Shape.branch (.raw 34) (.raw 40)
  let w76 := Shape.branch (.raw 40) (.raw 41)
  let w77 := Shape.branch w63 w71
  let w78 := Shape.branch (.raw 25) w76
  let w79 := Shape.branch w50 w58
  let w80 := Shape.branch (.raw 27) w62
  let w81 := Shape.branch (.raw 26) (.raw 35)
  let w82 := Shape.branch (.raw 26) w69
  let w83 := Shape.branch (.raw 5) w79
  let w84 := Shape.branch (.raw 7) w73
  let w85 := Shape.branch (.raw 41) w70
  let w86 := Shape.branch (.raw 30) w61
  let w87 := Shape.branch (.raw 38) w80
  let w88 := Shape.branch (.raw 27) (.raw 37)
  let w89 := Shape.branch (.raw 29) w42
  let w90 := Shape.branch (.raw 28) (.raw 29)
  let w91 := Shape.branch (.raw 31) w75
  let w92 := Shape.branch (.raw 18) w67
  let w93 := Shape.branch (.raw 30) w81
  let w94 := Shape.branch (.raw 21) w55
  let w95 := Shape.branch (.raw 25) (.raw 34)
  let w96 := Shape.branch (.raw 36) w95
  let w97 := Shape.branch (.raw 33) w46
  let w98 := Shape.branch (.raw 37) w66
  let w99 := Shape.branch (.raw 31) w72
  let w100 := Shape.branch (.raw 21) w91
  let w101 := Shape.branch (.raw 31) w85
  let w102 := Shape.branch w78 w88
  let w103 := Shape.branch (.raw 17) w98
  let w104 := Shape.branch (.raw 35) w100
  let w105 := Shape.branch (.raw 24) w94
  let w106 := Shape.branch w74 w99
  let w107 := Shape.branch (.raw 23) w97
  let w108 := Shape.branch (.raw 37) w107
  let w109 := Shape.branch (.raw 22) (.raw 28)
  let w110 := Shape.branch (.raw 14) w104
  let w111 := Shape.branch (.raw 16) w108
  let w112 := Shape.branch (.raw 36) w87
  let w113 := Shape.branch (.raw 22) w89
  let w114 := Shape.branch (.raw 30) (.raw 40)
  let w115 := Shape.branch (.raw 11) w106
  let w116 := Shape.branch (.raw 38) (.raw 26)
  let w117 := Shape.branch (.raw 32) w105
  let w118 := Shape.branch (.raw 10) w112
  let w119 := Shape.branch (.raw 21) w113
  let w120 := Shape.branch (.raw 29) w101
  let w121 := Shape.branch (.raw 36) w82
  let w122 := Shape.branch (.raw 20) w102
  let w123 := Shape.branch (.raw 28) w116
  let w124 := Shape.branch (.raw 4) w117
  let w125 := Shape.branch w111 w118
  let w126 := Shape.branch w83 w124
  let w127 := Shape.branch (.raw 23) w109
  let w128 := Shape.branch (.raw 27) w77
  let w129 := Shape.branch (.raw 6) w128
  let w130 := Shape.branch w65 w93
  let w131 := Shape.branch w114 w127
  let w132 := Shape.branch w110 w126
  let w133 := Shape.branch w90 w96
  let w134 := Shape.branch (.raw 8) w133
  let w135 := Shape.branch (.raw 2) w131
  let w136 := Shape.branch w84 w134
  let w137 := Shape.branch (.raw 13) w86
  let w138 := Shape.branch (.raw 3) w120
  let w139 := Shape.branch (.raw 39) w121
  let w140 := Shape.branch w103 w138
  let w141 := Shape.branch (.raw 0) w123
  let w142 := Shape.branch w129 w137
  let w143 := Shape.branch w92 w141
  let w144 := Shape.branch (.raw 19) w139
  let w145 := Shape.branch (.raw 9) w130
  let w146 := Shape.branch (.raw 1) w119
  let w147 := Shape.branch w132 w145
  let w148 := Shape.branch w115 w122
  let w149 := Shape.branch (.raw 29) (.raw 40)
  let w150 := Shape.branch (.raw 32) w149
  let w151 := Shape.branch w125 w147
  let w152 := Shape.branch w142 w148
  let w153 := Shape.branch (.raw 33) w150
  let w154 := Shape.branch w68 w152
  let w155 := Shape.branch w140 w151
  let w156 := Shape.branch w136 w155
  let w157 := Shape.branch (.raw 12) w153
  let w158 := Shape.branch w135 w157
  let w159 := Shape.branch w146 w158
  let w160 := Shape.branch w144 w159
  let w161 := Shape.branch w156 w160
  let w162 := Shape.branch w154 w161
  let w163 := Shape.branch w143 w162
  w163

def raw1 (i : Nat) : Nat := [5, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 12, 8, 8, 8, 12, 8, 12, 8, 8, 8, 8, 12, 12, 12, 12, 12, 12, 8, 12, 8, 11][i]?.getD 0
def helpers1 : Finset Nat := {8,8}
set_option maxHeartbeats 1800000 in
theorem cut1 : 3 ∉ possible raw1 helpers1 donor := by decide +kernel
theorem price1 (bank : Finset Nat) (sub : bank ⊆ helpers1) : ¬Realizes raw1 bank donor 3 := excludes cut1 sub

theorem strongerCut (bank : Finset Nat) (h : ∀ a ∈ bank, ∃ b ∈ helpers1, leOn 3 a b) :
    ¬Realizes raw1 bank donor 3 := dominatedCut h cut1


abbrev Assignment := Fin 42 → Bool
def sample (n : Nat) : Assignment := fun i => n.testBit i.val
def pack (a b c d : Bool) : Nat := (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) + (if d then 8 else 0)
def trace (f : Assignment → Bool) := pack (f (sample 2199023255553)) (f (sample 2199023263744)) (f (sample 820508622861)) (f (sample 4398044413952))
theorem packMeet (a b c d e f g h : Bool) :
    pack (a && e) (b && f) (c && g) (d && h) = (pack a b c d &&& pack e f g h) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> rfl
theorem packJoin (a b c d e f g h : Bool) :
    pack (a || e) (b || f) (c || g) (d || h) = (pack a b c d ||| pack e f g h) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> rfl
theorem rawWords : ∀ i : Fin 42, trace (fun x => x i) = raw1 i.val := by decide +kernel

inductive Wired (k : Nat) : Shape → Type where
  | input (i : Fin 42) : Wired k (.raw i.val)
  | use (s : Shape) (j : Fin k) : Wired k s
  | lhs {s t} : Wired k s → Wired k (.branch s t)
  | rhs {s t} : Wired k t → Wired k (.branch s t)
  | meet {s t} : Wired k s → Wired k t → Wired k (.branch s t)
  | join {s t} : Wired k s → Wired k t → Wired k (.branch s t)

def evaluate {k} (bank : Fin k → Assignment → Bool) : {s : Shape} → Wired k s → Assignment → Bool
  | _, .input i, x => x i
  | _, .use _ j, x => bank j x
  | _, .lhs l, x => evaluate bank l x
  | _, .rhs r, x => evaluate bank r x
  | _, .meet l r, x => evaluate bank l x && evaluate bank r x
  | _, .join l r, x => evaluate bank l x || evaluate bank r x

theorem forward {k s} (r : Wired k s) (bank : Fin k → Assignment → Bool)
    (pool : Finset Nat) (contains : ∀ j, trace (bank j) ∈ pool) :
    Realizes raw1 pool s (trace (evaluate bank r)) := by
  induction r with
  | input i =>
    change Realizes raw1 pool (.raw i.val) (trace (fun x => x i))
    rw [rawWords]
    exact .input i.val
  | use s j => exact .tap s (contains j)
  | lhs l ih => exact .lhs ih
  | rhs r ih => exact .rhs ih
  | meet l r il ir =>
    have h : trace (evaluate bank (.meet l r)) =
        (trace (evaluate bank l) &&& trace (evaluate bank r)) := packMeet _ _ _ _ _ _ _ _
    rw [h]
    exact .meet il ir
  | join l r il ir =>
    have h : trace (evaluate bank (.join l r)) =
        (trace (evaluate bank l) ||| trace (evaluate bank r)) := packJoin _ _ _ _ _ _ _ _
    rw [h]
    exact .join il ir
def literal : List (Fin 42 × Fin 42) := [(0,26),(0,28),(0,38),(0,41),(1,21),(1,22),(1,27),(1,29),(1,39),(2,22),(2,23),(2,28),(2,30),(2,40),(3,23),(3,24),(3,29),(3,31),(3,41),(4,21),(4,24),(4,25),(4,30),(4,32),(5,22),(5,25),(5,26),(5,31),(5,33),(6,23),(6,26),(6,27),(6,32),(6,34),(7,24),(7,27),(7,28),(7,33),(7,35),(8,25),(8,28),(8,29),(8,34),(8,36),(9,26),(9,29),(9,30),(9,35),(9,37),(10,27),(10,30),(10,31),(10,36),(10,38),(11,28),(11,31),(11,32),(11,37),(11,39),(12,29),(12,32),(12,33),(12,38),(12,40),(13,30),(13,33),(13,34),(13,39),(13,41),(14,21),(14,31),(14,34),(14,35),(14,40),(15,22),(15,32),(15,35),(15,36),(15,41),(16,21),(16,23),(16,33),(16,36),(16,37),(17,22),(17,24),(17,34),(17,37),(17,38),(18,23),(18,25),(18,35),(18,38),(18,39),(19,24),(19,26),(19,36),(19,39),(19,40),(20,25),(20,27),(20,37),(20,40),(20,41)]
def edgeValue (x : Assignment) := literal.any fun (a,b) => x a && x b
theorem labels : trace edgeValue = 3 := by decide +kernel

theorem physicalCut {k : Nat} (r : Wired k donor) (bank : Fin k → Assignment → Bool)
    (allow : ∀ j, ∃ b ∈ helpers1, leOn 3 (trace (bank j)) b) :
    ¬(∀ x, evaluate bank r x = edgeValue x) := by
  intro correct
  let pool := Finset.univ.image fun j => trace (bank j)
  have realized := forward r bank pool (fun j => Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have eq : evaluate bank r = edgeValue := funext correct
  rw [eq,labels] at realized
  apply strongerCut pool _ realized
  intro a ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
  exact allow j

end PEqualNP.Outside.L_meta_9743.TraceCore
