import PEqualNP.Defs

namespace PEqualNP.Outside.PrivatePort9838

private theorem injBool {f : Bool → Bool} {a b : Bool} (h : f a ≠ f b) :
    Function.Injective f := by
  intro u v huv
  cases a <;> cases b <;> cases u <;> cases v <;> simp_all

private theorem surjBool {f : Bool → Bool} (h : f false ≠ f true) :
    Function.Surjective f := by
  intro b
  cases a : f false <;> cases d : f true <;> cases b <;> first
    | exact ⟨false,a⟩
    | exact ⟨true,d⟩
    | simp_all

/-- One operand must change if a two-input node transmits a second independent
variable on both data rows but switches from ignoring the first to reading it.
The node and both external unary contexts may be arbitrary Boolean functions. -/
theorem distinguish (u₀ u₁ v₀ v₁ h₀ h₁ : Bool → Bool) (g : Bool → Bool → Bool)
    (minus : ∀ a b, h₀ (g (u₀ a) (v₀ b)) = b)
    (plus : ∀ a b, h₁ (g (u₁ a) (v₁ b)) = (a || b)) : u₀ ≠ u₁ := by
  rintro rfl
  have hj : h₀ (g (u₀ false) (v₀ false)) ≠ h₀ (g (u₀ false) (v₀ true)) := by
    simp [minus]
  have vi : v₀ false ≠ v₀ true := by
    intro hv
    apply hj
    rw [hv]
  have eq (d : Bool) : g (u₀ false) d = g (u₀ true) d := by
    obtain ⟨b,rfl⟩ := surjBool vi d
    apply injBool hj
    rw [minus,minus]
  have bad := congrArg h₁ (eq (v₁ false))
  rw [plus,plus] at bad
  contradiction

abbrev V := Fin 20
def rows : Array Nat := #[131233,262466,524934,1293,2584,5170,10340,20680,41360,82720,165440,330880,661760,274945,549888,51203,102404,204810,409620,819240]

def adj (p i : V) := ((rows[p.val]?).getD 0).testBit i.val
def base (i : V) (p : V) := !adj p i
def bump (i t : V) (p : V) := decide (p=t) || base i p
def coefficient (x : V → Bool) (i : V) := (List.finRange 20).any (fun p => x p && adj p i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem board : (∀ i j : V, i ≠ j → coefficient (base i) j = true) ∧
    (∀ i : V, coefficient (base i) i = false) ∧
    (∀ i t j : V, adj t i = true → coefficient (bump i t) j = true) ∧
    (∑ i : V, ((Finset.univ : Finset V).filter (fun p => adj p i)).card) = 95 := by
  decide +kernel


abbrev OpBank := Nat → Bool → Bool → Bool
def dataInput (j k p q : Nat) (pulse a b : Bool) (n : Nat) : Bool :=
  if n=j then a else if n=k then b else if n=p then pulse else decide (n=q)
def edgeList : List (Nat × Nat) := [(0,20),(0,25),(0,27),(0,37),(1,21),(1,26),(1,28),(1,38),(2,21),(2,22),(2,27),(2,29),(2,39),(3,20),(3,22),(3,23),(3,28),(3,30),(4,23),(4,24),(4,29),(4,31),(5,21),(5,24),(5,25),(5,30),(5,32),(6,22),(6,25),(6,26),(6,31),(6,33),(7,23),(7,26),(7,27),(7,32),(7,34),(8,24),(8,27),(8,28),(8,33),(8,35),(9,25),(9,28),(9,29),(9,34),(9,36),(10,26),(10,29),(10,30),(10,35),(10,37),(11,27),(11,30),(11,31),(11,36),(11,38),(12,28),(12,31),(12,32),(12,37),(12,39),(13,20),(13,29),(13,32),(13,33),(13,38),(14,30),(14,33),(14,34),(14,39),(15,20),(15,21),(15,31),(15,34),(15,35),(16,22),(16,32),(16,35),(16,36),(17,21),(17,23),(17,33),(17,36),(17,37),(18,22),(18,24),(18,34),(18,37),(18,38),(19,23),(19,25),(19,35),(19,38),(19,39)]
def target (x : Nat → Bool) := edgeList.any (fun e => x e.1 && x e.2)

namespace Net0
def net (op : OpBank) (x : Nat → Bool) : Bool :=
  let w40 := op 40 (x 8) (x 4)
  let w41 := op 41 (x 5) w40
  let w42 := op 42 (x 18) w41
  let w43 := op 43 (x 24) w42
  let w44 := op 44 (x 13) (x 14)
  let w45 := op 45 (x 17) (x 8)
  let w46 := op 46 w45 w44
  let w47 := op 47 (x 33) w46
  let w48 := op 48 (x 11) (x 15)
  let w49 := op 49 (x 6) (x 12)
  let w50 := op 50 w48 w49
  let w51 := op 51 (x 4) w50
  let w52 := op 52 (x 31) w51
  let w53 := op 53 (x 2) (x 8)
  let w54 := op 54 (x 0) (x 11)
  let w55 := op 55 (x 7) w54
  let w56 := op 56 w53 w55
  let w57 := op 57 (x 27) w56
  let w58 := op 58 (x 3) (x 12)
  let w59 := op 59 (x 8) w58
  let w60 := op 60 w59 (x 9)
  let w61 := op 61 (x 1) w60
  let w62 := op 62 (x 28) w61
  let w63 := op 63 (x 18) (x 7)
  let w64 := op 64 w63 (x 14)
  let w65 := op 65 w64 (x 15)
  let w66 := op 66 (x 9) w65
  let w67 := op 67 (x 34) w66
  let w68 := op 68 (x 7) (x 10)
  let w69 := op 69 (x 6) (x 1)
  let w70 := op 70 w68 w69
  let w71 := op 71 (x 26) w70
  let w72 := op 72 (x 17) (x 16)
  let w73 := op 73 (x 9) (x 11)
  let w74 := op 74 w72 w73
  let w75 := op 75 (x 36) w74
  let w76 := op 76 (x 7) (x 19)
  let w77 := op 77 w76 (x 4)
  let w78 := op 78 (x 3) w77
  let w79 := op 79 (x 17) w78
  let w80 := op 80 (x 23) w79
  let w81 := op 81 (x 10) (x 16)
  let w82 := op 82 (x 15) w81
  let w83 := op 83 (x 8) (x 19)
  let w84 := op 84 w83 w82
  let w85 := op 85 (x 35) w84
  let w86 := op 86 (x 13) (x 0)
  let w87 := op 87 w86 (x 15)
  let w88 := op 88 (x 3) w87
  let w89 := op 89 (x 20) w88
  let w90 := op 90 (x 10) (x 9)
  let w91 := op 91 (x 13) (x 2)
  let w92 := op 92 w91 w90
  let w93 := op 93 (x 4) w92
  let w94 := op 94 (x 29) w93
  let w95 := op 95 (x 6) (x 2)
  let w96 := op 96 (x 16) w95
  let w97 := op 97 (x 18) (x 3)
  let w98 := op 98 w97 w96
  let w99 := op 99 (x 22) w98
  let w100 := op 100 (x 19) (x 6)
  let w101 := op 101 (x 5) (x 0)
  let w102 := op 102 w100 w101
  let w103 := op 103 w102 (x 9)
  let w104 := op 104 (x 25) w103
  let w105 := op 105 (x 0) (x 18)
  let w106 := op 106 (x 10) (x 17)
  let w107 := op 107 (x 12) w106
  let w108 := op 108 w107 w105
  let w109 := op 109 (x 37) w108
  let w110 := op 110 (x 10) (x 11)
  let w111 := op 111 (x 14) w110
  let w112 := op 112 (x 3) (x 5)
  let w113 := op 113 w111 w112
  let w114 := op 114 (x 30) w113
  let w115 := op 115 (x 13) (x 7)
  let w116 := op 116 (x 5) w115
  let w117 := op 117 (x 16) (x 12)
  let w118 := op 118 w117 w116
  let w119 := op 119 (x 32) w118
  let w120 := op 120 (x 12) (x 19)
  let w121 := op 121 (x 2) w120
  let w122 := op 122 (x 14) w121
  let w123 := op 123 (x 39) w122
  let w124 := op 124 (x 1) (x 13)
  let w125 := op 125 (x 19) (x 18)
  let w126 := op 126 (x 11) w125
  let w127 := op 127 w124 w126
  let w128 := op 128 (x 38) w127
  let w129 := op 129 (x 17) (x 2)
  let w130 := op 130 (x 15) w129
  let w131 := op 131 (x 1) (x 5)
  let w132 := op 132 w130 w131
  let w133 := op 133 (x 21) w132
  let w134 := op 134 w62 w128
  let w135 := op 135 w104 w133
  let w136 := op 136 w85 w80
  let w137 := op 137 w136 w47
  let w138 := op 138 w57 w109
  let w139 := op 139 w138 w75
  let w140 := op 140 w89 w114
  let w141 := op 141 w137 w99
  let w142 := op 142 w119 w94
  let w143 := op 143 w139 w142
  let w144 := op 144 w141 w143
  let w145 := op 145 w140 w67
  let w146 := op 146 w43 w52
  let w147 := op 147 w145 w123
  let w148 := op 148 w144 w134
  let w149 := op 149 w146 w148
  let w150 := op 150 w135 w149
  let w151 := op 151 w71 w147
  let w152 := op 152 w151 w150
  w152
abbrev input := dataInput 33 35 6 16
def u (op : OpBank) (t : Bool) : Bool :=
  (op 47 t (op 46 (op 45 false false) (op 44 false false)))
def v0 (op : OpBank) (t : Bool) : Bool :=
  (op 136 (op 85 t (op 84 (op 83 false false) (op 82 false (op 81 false true)))) (op 80 false (op 79 false (op 78 false (op 77 (op 76 false false) false)))))
def v1 (op : OpBank) (t : Bool) : Bool :=
  (op 136 (op 85 t (op 84 (op 83 false false) (op 82 false (op 81 false true)))) (op 80 false (op 79 false (op 78 false (op 77 (op 76 false false) false)))))
def h0 (op : OpBank) (t : Bool) : Bool :=
  (op 152 (op 151 (op 71 false (op 70 (op 68 false false) (op 69 false false))) (op 147 (op 145 (op 140 (op 89 false (op 88 false (op 87 (op 86 false false) false))) (op 114 false (op 113 (op 111 false (op 110 false false)) (op 112 false false)))) (op 67 false (op 66 false (op 65 (op 64 (op 63 false false) false) false)))) (op 123 false (op 122 false (op 121 false (op 120 false false)))))) (op 150 (op 135 (op 104 false (op 103 (op 102 (op 100 false false) (op 101 false false)) false)) (op 133 false (op 132 (op 130 false (op 129 false false)) (op 131 false false)))) (op 149 (op 146 (op 43 false (op 42 false (op 41 false (op 40 false false)))) (op 52 false (op 51 false (op 50 (op 48 false false) (op 49 false false))))) (op 148 (op 144 (op 141 t (op 99 false (op 98 (op 97 false false) (op 96 true (op 95 false false))))) (op 143 (op 139 (op 138 (op 57 false (op 56 (op 53 false false) (op 55 false (op 54 false false)))) (op 109 false (op 108 (op 107 false (op 106 false false)) (op 105 false false)))) (op 75 false (op 74 (op 72 false true) (op 73 false false)))) (op 142 (op 119 false (op 118 (op 117 true false) (op 116 false (op 115 false false)))) (op 94 false (op 93 false (op 92 (op 91 false false) (op 90 false false))))))) (op 134 (op 62 false (op 61 false (op 60 (op 59 false (op 58 false false)) false))) (op 128 false (op 127 (op 124 false false) (op 126 false (op 125 false false)))))))))
def h1 (op : OpBank) (t : Bool) : Bool :=
  (op 152 (op 151 (op 71 false (op 70 (op 68 false false) (op 69 true false))) (op 147 (op 145 (op 140 (op 89 false (op 88 false (op 87 (op 86 false false) false))) (op 114 false (op 113 (op 111 false (op 110 false false)) (op 112 false false)))) (op 67 false (op 66 false (op 65 (op 64 (op 63 false false) false) false)))) (op 123 false (op 122 false (op 121 false (op 120 false false)))))) (op 150 (op 135 (op 104 false (op 103 (op 102 (op 100 false true) (op 101 false false)) false)) (op 133 false (op 132 (op 130 false (op 129 false false)) (op 131 false false)))) (op 149 (op 146 (op 43 false (op 42 false (op 41 false (op 40 false false)))) (op 52 false (op 51 false (op 50 (op 48 false false) (op 49 true false))))) (op 148 (op 144 (op 141 t (op 99 false (op 98 (op 97 false false) (op 96 true (op 95 true false))))) (op 143 (op 139 (op 138 (op 57 false (op 56 (op 53 false false) (op 55 false (op 54 false false)))) (op 109 false (op 108 (op 107 false (op 106 false false)) (op 105 false false)))) (op 75 false (op 74 (op 72 false true) (op 73 false false)))) (op 142 (op 119 false (op 118 (op 117 true false) (op 116 false (op 115 false false)))) (op 94 false (op 93 false (op 92 (op 91 false false) (op 90 false false))))))) (op 134 (op 62 false (op 61 false (op 60 (op 59 false (op 58 false false)) false))) (op 128 false (op 127 (op 124 false false) (op 126 false (op 125 false false)))))))))
theorem low : ∀ a b, target (input false a b) = b := by decide +kernel
theorem high : ∀ a b, target (input true a b) = (a || b) := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem excluded (op : OpBank) (correct : ∀ x, net op x = target x) : False := by
  apply distinguish (u op) (u op) (v0 op) (v1 op) (h0 op) (h1 op) (fun a b => op 137 b a)
  · intro a b
    change net op (input false a b) = b
    rw [correct,low]
  · intro a b
    change net op (input true a b) = (a || b)
    rw [correct,high]
  · rfl
end Net0

namespace Net1
def net (op : OpBank) (x : Nat → Bool) : Bool :=
  let w40 := op 40 (x 16) (x 19)
  let w41 := op 41 w40 (x 8)
  let w42 := op 42 w41 (x 15)
  let w43 := op 43 w42 (x 10)
  let w44 := op 44 (x 35) w43
  let w45 := op 45 (x 10) (x 13)
  let w46 := op 46 w45 (x 4)
  let w47 := op 47 w46 (x 9)
  let w48 := op 48 w47 (x 2)
  let w49 := op 49 (x 29) w48
  let w50 := op 50 (x 12) (x 14)
  let w51 := op 51 (x 19) w50
  let w52 := op 52 w51 (x 2)
  let w53 := op 53 (x 39) w52
  let w54 := op 54 (x 10) (x 6)
  let w55 := op 55 (x 1) (x 7)
  let w56 := op 56 w54 w55
  let w57 := op 57 (x 26) w56
  let w58 := op 58 (x 5) (x 2)
  let w59 := op 59 (x 1) w58
  let w60 := op 60 (x 17) (x 15)
  let w61 := op 61 w59 w60
  let w62 := op 62 (x 21) w61
  let w63 := op 63 (x 17) (x 10)
  let w64 := op 64 (x 18) (x 12)
  let w65 := op 65 w63 w64
  let w66 := op 66 w65 (x 0)
  let w67 := op 67 (x 37) w66
  let w68 := op 68 (x 6) (x 5)
  let w69 := op 69 w68 (x 0)
  let w70 := op 70 (x 9) (x 19)
  let w71 := op 71 w70 w69
  let w72 := op 72 (x 25) w71
  let w73 := op 73 (x 3) (x 11)
  let w74 := op 74 (x 10) (x 14)
  let w75 := op 75 w73 (x 5)
  let w76 := op 76 w75 w74
  let w77 := op 77 (x 30) w76
  let w78 := op 78 (x 5) (x 12)
  let w79 := op 79 w78 (x 16)
  let w80 := op 80 (x 13) w79
  let w81 := op 81 (x 7) w80
  let w82 := op 82 (x 32) w81
  let w83 := op 83 (x 6) (x 2)
  let w84 := op 84 (x 3) (x 16)
  let w85 := op 85 (x 18) w84
  let w86 := op 86 w85 w83
  let w87 := op 87 (x 22) w86
  let w88 := op 88 (x 19) (x 11)
  let w89 := op 89 (x 18) w88
  let w90 := op 90 w89 (x 13)
  let w91 := op 91 (x 1) w90
  let w92 := op 92 (x 38) w91
  let w93 := op 93 (x 0) (x 13)
  let w94 := op 94 w93 (x 15)
  let w95 := op 95 (x 3) w94
  let w96 := op 96 (x 20) w95
  let w97 := op 97 (x 15) (x 9)
  let w98 := op 98 (x 14) w97
  let w99 := op 99 w98 (x 18)
  let w100 := op 100 w99 (x 7)
  let w101 := op 101 (x 34) w100
  let w102 := op 102 (x 17) (x 11)
  let w103 := op 103 (x 16) w102
  let w104 := op 104 (x 9) w103
  let w105 := op 105 (x 36) w104
  let w106 := op 106 (x 8) (x 5)
  let w107 := op 107 (x 4) w106
  let w108 := op 108 (x 18) w107
  let w109 := op 109 (x 24) w108
  let w110 := op 110 (x 9) (x 1)
  let w111 := op 111 (x 8) w110
  let w112 := op 112 w111 (x 3)
  let w113 := op 113 w112 (x 12)
  let w114 := op 114 (x 28) w113
  let w115 := op 115 (x 4) (x 17)
  let w116 := op 116 (x 3) (x 7)
  let w117 := op 117 (x 19) w115
  let w118 := op 118 w117 w116
  let w119 := op 119 (x 23) w118
  let w120 := op 120 (x 14) (x 17)
  let w121 := op 121 (x 8) w120
  let w122 := op 122 (x 13) w121
  let w123 := op 123 (x 33) w122
  let w124 := op 124 (x 6) (x 15)
  let w125 := op 125 (x 11) w124
  let w126 := op 126 (x 12) (x 4)
  let w127 := op 127 w126 w125
  let w128 := op 128 (x 31) w127
  let w129 := op 129 (x 2) (x 7)
  let w130 := op 130 (x 8) (x 11)
  let w131 := op 131 w130 (x 0)
  let w132 := op 132 w129 w131
  let w133 := op 133 (x 27) w132
  let w134 := op 134 w119 w123
  let w135 := op 135 w57 w101
  let w136 := op 136 w77 w67
  let w137 := op 137 w72 w114
  let w138 := op 138 w135 w134
  let w139 := op 139 w138 w137
  let w140 := op 140 w44 w109
  let w141 := op 141 w82 w96
  let w142 := op 142 w49 w62
  let w143 := op 143 w142 w92
  let w144 := op 144 w140 w105
  let w145 := op 145 w143 w136
  let w146 := op 146 w53 w139
  let w147 := op 147 w133 w87
  let w148 := op 148 w145 w144
  let w149 := op 149 w128 w147
  let w150 := op 150 w141 w146
  let w151 := op 151 w149 w150
  let w152 := op 152 w151 w148
  w152
abbrev input := dataInput 33 23 6 19
def u (op : OpBank) (t : Bool) : Bool :=
  (op 123 t (op 122 false (op 121 false (op 120 false false))))
def v0 (op : OpBank) (t : Bool) : Bool :=
  (op 119 t (op 118 (op 117 true (op 115 false false)) (op 116 false false)))
def v1 (op : OpBank) (t : Bool) : Bool :=
  (op 119 t (op 118 (op 117 true (op 115 false false)) (op 116 false false)))
def h0 (op : OpBank) (t : Bool) : Bool :=
  (op 152 (op 151 (op 149 (op 128 false (op 127 (op 126 false false) (op 125 false (op 124 false false)))) (op 147 (op 133 false (op 132 (op 129 false false) (op 131 (op 130 false false) false))) (op 87 false (op 86 (op 85 false (op 84 false false)) (op 83 false false))))) (op 150 (op 141 (op 82 false (op 81 false (op 80 false (op 79 (op 78 false false) false)))) (op 96 false (op 95 false (op 94 (op 93 false false) false)))) (op 146 (op 53 false (op 52 (op 51 true (op 50 false false)) false)) (op 139 (op 138 (op 135 (op 57 false (op 56 (op 54 false false) (op 55 false false))) (op 101 false (op 100 (op 99 (op 98 false (op 97 false false)) false) false))) t) (op 137 (op 72 false (op 71 (op 70 false true) (op 69 (op 68 false false) false))) (op 114 false (op 113 (op 112 (op 111 false (op 110 false false)) false) false))))))) (op 148 (op 145 (op 143 (op 142 (op 49 false (op 48 (op 47 (op 46 (op 45 false false) false) false) false)) (op 62 false (op 61 (op 59 false (op 58 false false)) (op 60 false false)))) (op 92 false (op 91 false (op 90 (op 89 false (op 88 true false)) false)))) (op 136 (op 77 false (op 76 (op 75 (op 73 false false) false) (op 74 false false))) (op 67 false (op 66 (op 65 (op 63 false false) (op 64 false false)) false)))) (op 144 (op 140 (op 44 false (op 43 (op 42 (op 41 (op 40 false true) false) false) false)) (op 109 false (op 108 false (op 107 false (op 106 false false))))) (op 105 false (op 104 false (op 103 false (op 102 false false)))))))
def h1 (op : OpBank) (t : Bool) : Bool :=
  (op 152 (op 151 (op 149 (op 128 false (op 127 (op 126 false false) (op 125 false (op 124 true false)))) (op 147 (op 133 false (op 132 (op 129 false false) (op 131 (op 130 false false) false))) (op 87 false (op 86 (op 85 false (op 84 false false)) (op 83 true false))))) (op 150 (op 141 (op 82 false (op 81 false (op 80 false (op 79 (op 78 false false) false)))) (op 96 false (op 95 false (op 94 (op 93 false false) false)))) (op 146 (op 53 false (op 52 (op 51 true (op 50 false false)) false)) (op 139 (op 138 (op 135 (op 57 false (op 56 (op 54 false true) (op 55 false false))) (op 101 false (op 100 (op 99 (op 98 false (op 97 false false)) false) false))) t) (op 137 (op 72 false (op 71 (op 70 false true) (op 69 (op 68 true false) false))) (op 114 false (op 113 (op 112 (op 111 false (op 110 false false)) false) false))))))) (op 148 (op 145 (op 143 (op 142 (op 49 false (op 48 (op 47 (op 46 (op 45 false false) false) false) false)) (op 62 false (op 61 (op 59 false (op 58 false false)) (op 60 false false)))) (op 92 false (op 91 false (op 90 (op 89 false (op 88 true false)) false)))) (op 136 (op 77 false (op 76 (op 75 (op 73 false false) false) (op 74 false false))) (op 67 false (op 66 (op 65 (op 63 false false) (op 64 false false)) false)))) (op 144 (op 140 (op 44 false (op 43 (op 42 (op 41 (op 40 false true) false) false) false)) (op 109 false (op 108 false (op 107 false (op 106 false false))))) (op 105 false (op 104 false (op 103 false (op 102 false false)))))))
theorem low : ∀ a b, target (input false a b) = b := by decide +kernel
theorem high : ∀ a b, target (input true a b) = (a || b) := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem excluded (op : OpBank) (correct : ∀ x, net op x = target x) : False := by
  apply distinguish (u op) (u op) (v0 op) (v1 op) (h0 op) (h1 op) (fun a b => op 134 b a)
  · intro a b
    change net op (input false a b) = b
    rw [correct,low]
  · intro a b
    change net op (input true a b) = (a || b)
    rw [correct,high]
  · rfl
end Net1

namespace Net2
def net (op : OpBank) (x : Nat → Bool) : Bool :=
  let w40 := op 40 (x 5) (x 9)
  let w41 := op 41 (x 6) (x 19)
  let w42 := op 42 w41 w40
  let w43 := op 43 w42 (x 0)
  let w44 := op 44 (x 25) w43
  let w45 := op 45 (x 13) (x 4)
  let w46 := op 46 (x 13) (x 16)
  let w47 := op 47 (x 2) (x 9)
  let w48 := op 48 (x 7) (x 5)
  let w49 := op 49 w47 (x 10)
  let w50 := op 50 w48 (x 12)
  let w51 := op 51 w49 w45
  let w52 := op 52 w50 w46
  let w53 := op 53 w52 (x 32)
  let w54 := op 54 w51 (x 29)
  let w55 := op 55 (x 13) (x 0)
  let w56 := op 56 w55 (x 15)
  let w57 := op 57 w56 (x 20)
  let w58 := op 58 (x 6) (x 7)
  let w59 := op 59 (x 19) (x 2)
  let w60 := op 60 w58 (x 1)
  let w61 := op 61 w59 (x 14)
  let w62 := op 62 (x 10) w60
  let w63 := op 63 (x 12) w61
  let w64 := op 64 w62 (x 26)
  let w65 := op 65 w63 (x 39)
  let w66 := op 66 (x 15) (x 6)
  let w67 := op 67 (x 15) (x 19)
  let w68 := op 68 w66 (x 12)
  let w69 := op 69 w67 (x 10)
  let w70 := op 70 w68 (x 4)
  let w71 := op 71 w69 (x 16)
  let w72 := op 72 w70 (x 11)
  let w73 := op 73 w71 (x 8)
  let w74 := op 74 w72 (x 31)
  let w75 := op 75 w73 (x 35)
  let w76 := op 76 (x 2) (x 7)
  let w77 := op 77 (x 8) (x 11)
  let w78 := op 78 w76 w77
  let w79 := op 79 w78 (x 0)
  let w80 := op 80 w79 (x 27)
  let w81 := op 81 (x 18) (x 8)
  let w82 := op 82 (x 17) (x 11)
  let w83 := op 83 (x 5) (x 4)
  let w84 := op 84 (x 9) (x 16)
  let w85 := op 85 w83 w81
  let w86 := op 86 w84 w82
  let w87 := op 87 w86 (x 36)
  let w88 := op 88 w85 (x 24)
  let w89 := op 89 (x 12) (x 8)
  let w90 := op 90 (x 10) (x 11)
  let w91 := op 91 w89 (x 1)
  let w92 := op 92 w90 (x 14)
  let w93 := op 93 w91 (x 3)
  let w94 := op 94 w92 (x 3)
  let w95 := op 95 w93 (x 9)
  let w96 := op 96 w94 (x 5)
  let w97 := op 97 w96 (x 30)
  let w98 := op 98 w95 (x 28)
  let w99 := op 99 (x 17) (x 2)
  let w100 := op 100 (x 18) (x 7)
  let w101 := op 101 (x 15) (x 5)
  let w102 := op 102 (x 15) (x 9)
  let w103 := op 103 (x 1) w99
  let w104 := op 104 (x 14) w100
  let w105 := op 105 w103 w101
  let w106 := op 106 w104 w102
  let w107 := op 107 w106 (x 34)
  let w108 := op 108 w105 (x 21)
  let w109 := op 109 (x 10) (x 12)
  let w110 := op 110 (x 17) (x 18)
  let w111 := op 111 w109 (x 0)
  let w112 := op 112 w111 w110
  let w113 := op 113 w112 (x 37)
  let w114 := op 114 (x 13) (x 14)
  let w115 := op 115 (x 13) (x 1)
  let w116 := op 116 (x 17) w114
  let w117 := op 117 (x 18) w115
  let w118 := op 118 w116 (x 8)
  let w119 := op 119 w117 (x 11)
  let w120 := op 120 w118 (x 6)
  let w121 := op 121 w119 (x 19)
  let w122 := op 122 w121 (x 38)
  let w123 := op 123 w120 (x 33)
  let w124 := op 124 (x 6) (x 16)
  let w125 := op 125 (x 19) (x 4)
  let w126 := op 126 (x 18) (x 2)
  let w127 := op 127 (x 17) (x 7)
  let w128 := op 128 w124 (x 3)
  let w129 := op 129 w125 (x 3)
  let w130 := op 130 w126 w128
  let w131 := op 131 w127 w129
  let w132 := op 132 w131 (x 23)
  let w133 := op 133 w130 (x 22)
  let w134 := op 134 w98 w53
  let w135 := op 135 w97 w54
  let w136 := op 136 w133 w107
  let w137 := op 137 w132 w108
  let w138 := op 138 w135 w87
  let w139 := op 139 w134 w88
  let w140 := op 140 w122 w123
  let w141 := op 141 w64 w65
  let w142 := op 142 w136 w137
  let w143 := op 143 w74 w75
  let w144 := op 144 w138 w139
  let w145 := op 145 w144 w142
  let w146 := op 146 w57 w44
  let w147 := op 147 w143 w140
  let w148 := op 148 w146 w113
  let w149 := op 149 w147 w80
  let w150 := op 150 w149 w141
  let w151 := op 151 w145 w148
  let w152 := op 152 w151 w150
  w152
abbrev input := dataInput 20 25 3 9
def u (op : OpBank) (t : Bool) : Bool :=
  (op 57 (op 56 (op 55 false false) false) t)
def v0 (op : OpBank) (t : Bool) : Bool :=
  (op 44 t (op 43 (op 42 (op 41 false false) (op 40 false true)) false))
def v1 (op : OpBank) (t : Bool) : Bool :=
  (op 44 t (op 43 (op 42 (op 41 false false) (op 40 false true)) false))
def h0 (op : OpBank) (t : Bool) : Bool :=
  (op 152 (op 151 (op 145 (op 144 (op 138 (op 135 (op 97 (op 96 (op 94 (op 92 (op 90 false false) false) false) false) false) (op 54 (op 51 (op 49 (op 47 false true) false) (op 45 false false)) false)) (op 87 (op 86 (op 84 true false) (op 82 false false)) false)) (op 139 (op 134 (op 98 (op 95 (op 93 (op 91 (op 89 false false) false) false) true) false) (op 53 (op 52 (op 50 (op 48 false false) false) (op 46 false false)) false)) (op 88 (op 85 (op 83 false false) (op 81 false false)) false))) (op 142 (op 136 (op 133 (op 130 (op 126 false false) (op 128 (op 124 false false) false)) false) (op 107 (op 106 (op 104 false (op 100 false false)) (op 102 false true)) false)) (op 137 (op 132 (op 131 (op 127 false false) (op 129 (op 125 false false) false)) false) (op 108 (op 105 (op 103 false (op 99 false false)) (op 101 false false)) false)))) (op 148 t (op 113 (op 112 (op 111 (op 109 false false) false) (op 110 false false)) false))) (op 150 (op 149 (op 147 (op 143 (op 74 (op 72 (op 70 (op 68 (op 66 false false) false) false) false) false) (op 75 (op 73 (op 71 (op 69 (op 67 false false) false) false) false) false)) (op 140 (op 122 (op 121 (op 119 (op 117 false (op 115 false false)) false) false) false) (op 123 (op 120 (op 118 (op 116 false (op 114 false false)) false) false) false))) (op 80 (op 79 (op 78 (op 76 false false) (op 77 false false)) false) false)) (op 141 (op 64 (op 62 false (op 60 (op 58 false false) false)) false) (op 65 (op 63 false (op 61 (op 59 false false) false)) false))))
def h1 (op : OpBank) (t : Bool) : Bool :=
  (op 152 (op 151 (op 145 (op 144 (op 138 (op 135 (op 97 (op 96 (op 94 (op 92 (op 90 false false) false) true) false) false) (op 54 (op 51 (op 49 (op 47 false true) false) (op 45 false false)) false)) (op 87 (op 86 (op 84 true false) (op 82 false false)) false)) (op 139 (op 134 (op 98 (op 95 (op 93 (op 91 (op 89 false false) false) true) true) false) (op 53 (op 52 (op 50 (op 48 false false) false) (op 46 false false)) false)) (op 88 (op 85 (op 83 false false) (op 81 false false)) false))) (op 142 (op 136 (op 133 (op 130 (op 126 false false) (op 128 (op 124 false false) true)) false) (op 107 (op 106 (op 104 false (op 100 false false)) (op 102 false true)) false)) (op 137 (op 132 (op 131 (op 127 false false) (op 129 (op 125 false false) true)) false) (op 108 (op 105 (op 103 false (op 99 false false)) (op 101 false false)) false)))) (op 148 t (op 113 (op 112 (op 111 (op 109 false false) false) (op 110 false false)) false))) (op 150 (op 149 (op 147 (op 143 (op 74 (op 72 (op 70 (op 68 (op 66 false false) false) false) false) false) (op 75 (op 73 (op 71 (op 69 (op 67 false false) false) false) false) false)) (op 140 (op 122 (op 121 (op 119 (op 117 false (op 115 false false)) false) false) false) (op 123 (op 120 (op 118 (op 116 false (op 114 false false)) false) false) false))) (op 80 (op 79 (op 78 (op 76 false false) (op 77 false false)) false) false)) (op 141 (op 64 (op 62 false (op 60 (op 58 false false) false)) false) (op 65 (op 63 false (op 61 (op 59 false false) false)) false))))
theorem low : ∀ a b, target (input false a b) = b := by decide +kernel
theorem high : ∀ a b, target (input true a b) = (a || b) := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem excluded (op : OpBank) (correct : ∀ x, net op x = target x) : False := by
  apply distinguish (u op) (u op) (v0 op) (v1 op) (h0 op) (h1 op) (fun a b => op 146 a b)
  · intro a b
    change net op (input false a b) = b
    rw [correct,low]
  · intro a b
    change net op (input true a b) = (a || b)
    rw [correct,high]
  · rfl
end Net2

namespace Net3
def net (op : OpBank) (x : Nat → Bool) : Bool :=
  let w40 := op 40 (x 29) (x 38)
  let w41 := op 41 (x 33) (x 32)
  let w42 := op 42 (x 20) w40
  let w43 := op 43 w42 w41
  let w44 := op 44 (x 13) w43
  let w45 := op 45 (x 22) (x 35)
  let w46 := op 46 w45 (x 32)
  let w47 := op 47 (x 36) w46
  let w48 := op 48 (x 16) w47
  let w49 := op 49 (x 28) (x 26)
  let w50 := op 50 (x 31) (x 24)
  let w51 := op 51 (x 38) w49
  let w52 := op 52 (x 29) w50
  let w53 := op 53 (x 21) w51
  let w54 := op 54 (x 23) w52
  let w55 := op 55 (x 1) w53
  let w56 := op 56 (x 4) w54
  let w57 := op 57 (x 21) (x 23)
  let w58 := op 58 (x 37) (x 36)
  let w59 := op 59 (x 33) w58
  let w60 := op 60 w59 w57
  let w61 := op 61 (x 17) w60
  let w62 := op 62 (x 30) (x 34)
  let w63 := op 63 (x 39) (x 33)
  let w64 := op 64 w63 w62
  let w65 := op 65 (x 14) w64
  let w66 := op 66 (x 28) (x 31)
  let w67 := op 67 w66 (x 39)
  let w68 := op 68 w67 (x 32)
  let w69 := op 69 (x 12) w68
  let w70 := op 70 (x 22) (x 33)
  let w71 := op 71 (x 35) (x 33)
  let w72 := op 72 (x 25) w70
  let w73 := op 73 (x 27) w71
  let w74 := op 74 w72 (x 31)
  let w75 := op 75 w73 (x 28)
  let w76 := op 76 (x 26) w74
  let w77 := op 77 (x 24) w75
  let w78 := op 78 (x 6) w76
  let w79 := op 79 (x 8) w77
  let w80 := op 80 (x 27) (x 39)
  let w81 := op 81 (x 25) (x 39)
  let w82 := op 82 (x 22) w80
  let w83 := op 83 (x 35) w81
  let w84 := op 84 (x 21) w82
  let w85 := op 85 (x 23) w83
  let w86 := op 86 w84 (x 29)
  let w87 := op 87 w85 (x 38)
  let w88 := op 88 (x 2) w86
  let w89 := op 89 (x 19) w87
  let w90 := op 90 (x 28) (x 25)
  let w91 := op 91 (x 31) (x 27)
  let w92 := op 92 (x 29) w90
  let w93 := op 93 (x 38) w91
  let w94 := op 94 w92 (x 34)
  let w95 := op 95 w93 (x 30)
  let w96 := op 96 (x 36) w94
  let w97 := op 97 (x 36) w95
  let w98 := op 98 (x 9) w96
  let w99 := op 99 (x 11) w97
  let w100 := op 100 (x 29) (x 30)
  let w101 := op 101 (x 38) (x 34)
  let w102 := op 102 (x 37) w100
  let w103 := op 103 (x 37) w101
  let w104 := op 104 (x 26) (x 35)
  let w105 := op 105 (x 24) (x 22)
  let w106 := op 106 w102 w104
  let w107 := op 107 w103 w105
  let w108 := op 108 (x 10) w106
  let w109 := op 109 (x 18) w107
  let w110 := op 110 (x 25) (x 27)
  let w111 := op 111 w110 (x 20)
  let w112 := op 112 (x 37) w111
  let w113 := op 113 (x 0) w112
  let w114 := op 114 (x 30) (x 23)
  let w115 := op 115 (x 34) (x 21)
  let w116 := op 116 (x 28) w114
  let w117 := op 117 (x 31) w115
  let w118 := op 118 (x 22) (x 20)
  let w119 := op 119 (x 35) (x 20)
  let w120 := op 120 w118 w116
  let w121 := op 121 w119 w117
  let w122 := op 122 (x 3) w120
  let w123 := op 123 (x 15) w121
  let w124 := op 124 (x 30) (x 32)
  let w125 := op 125 (x 34) (x 32)
  let w126 := op 126 (x 21) (x 25)
  let w127 := op 127 (x 23) (x 27)
  let w128 := op 128 (x 24) w126
  let w129 := op 129 (x 26) w127
  let w130 := op 130 w128 w124
  let w131 := op 131 w129 w125
  let w132 := op 132 (x 5) w130
  let w133 := op 133 (x 7) w131
  let w134 := op 134 w98 w89
  let w135 := op 135 w99 w88
  let w136 := op 136 w108 w109
  let w137 := op 137 w134 w122
  let w138 := op 138 w135 w123
  let w139 := op 139 w78 w133
  let w140 := op 140 w79 w132
  let w141 := op 141 w55 w140
  let w142 := op 142 w56 w139
  let w143 := op 143 w141 w138
  let w144 := op 144 w142 w137
  let w145 := op 145 w143 w144
  let w146 := op 146 w65 w113
  let w147 := op 147 w61 w69
  let w148 := op 148 w146 w145
  let w149 := op 149 w48 w147
  let w150 := op 150 w44 w149
  let w151 := op 151 w148 w136
  let w152 := op 152 w150 w151
  w152
abbrev input := dataInput 12 17 37 33
def u (op : OpBank) (t : Bool) : Bool :=
  (op 69 t (op 68 (op 67 (op 66 false false) false) false))
def v0 (op : OpBank) (t : Bool) : Bool :=
  (op 61 t (op 60 (op 59 true (op 58 false false)) (op 57 false false)))
def v1 (op : OpBank) (t : Bool) : Bool :=
  (op 61 t (op 60 (op 59 true (op 58 true false)) (op 57 false false)))
def h0 (op : OpBank) (t : Bool) : Bool :=
  (op 152 (op 150 (op 44 false (op 43 (op 42 false (op 40 false false)) (op 41 true false))) (op 149 (op 48 false (op 47 false (op 46 (op 45 false false) false))) t)) (op 151 (op 148 (op 146 (op 65 false (op 64 (op 63 false true) (op 62 false false))) (op 113 false (op 112 false (op 111 (op 110 false false) false)))) (op 145 (op 143 (op 141 (op 55 false (op 53 false (op 51 false (op 49 false false)))) (op 140 (op 79 false (op 77 false (op 75 (op 73 false (op 71 false true)) false))) (op 132 false (op 130 (op 128 false (op 126 false false)) (op 124 false false))))) (op 138 (op 135 (op 99 false (op 97 false (op 95 (op 93 false (op 91 false false)) false))) (op 88 false (op 86 (op 84 false (op 82 false (op 80 false false))) false))) (op 123 false (op 121 (op 119 false false) (op 117 false (op 115 false false)))))) (op 144 (op 142 (op 56 false (op 54 false (op 52 false (op 50 false false)))) (op 139 (op 78 false (op 76 false (op 74 (op 72 false (op 70 false true)) false))) (op 133 false (op 131 (op 129 false (op 127 false false)) (op 125 false false))))) (op 137 (op 134 (op 98 false (op 96 false (op 94 (op 92 false (op 90 false false)) false))) (op 89 false (op 87 (op 85 false (op 83 false (op 81 false false))) false))) (op 122 false (op 120 (op 118 false false) (op 116 false (op 114 false false)))))))) (op 136 (op 108 false (op 106 (op 102 false (op 100 false false)) (op 104 false false))) (op 109 false (op 107 (op 103 false (op 101 false false)) (op 105 false false))))))
def h1 (op : OpBank) (t : Bool) : Bool :=
  (op 152 (op 150 (op 44 false (op 43 (op 42 false (op 40 false false)) (op 41 true false))) (op 149 (op 48 false (op 47 false (op 46 (op 45 false false) false))) t)) (op 151 (op 148 (op 146 (op 65 false (op 64 (op 63 false true) (op 62 false false))) (op 113 false (op 112 true (op 111 (op 110 false false) false)))) (op 145 (op 143 (op 141 (op 55 false (op 53 false (op 51 false (op 49 false false)))) (op 140 (op 79 false (op 77 false (op 75 (op 73 false (op 71 false true)) false))) (op 132 false (op 130 (op 128 false (op 126 false false)) (op 124 false false))))) (op 138 (op 135 (op 99 false (op 97 false (op 95 (op 93 false (op 91 false false)) false))) (op 88 false (op 86 (op 84 false (op 82 false (op 80 false false))) false))) (op 123 false (op 121 (op 119 false false) (op 117 false (op 115 false false)))))) (op 144 (op 142 (op 56 false (op 54 false (op 52 false (op 50 false false)))) (op 139 (op 78 false (op 76 false (op 74 (op 72 false (op 70 false true)) false))) (op 133 false (op 131 (op 129 false (op 127 false false)) (op 125 false false))))) (op 137 (op 134 (op 98 false (op 96 false (op 94 (op 92 false (op 90 false false)) false))) (op 89 false (op 87 (op 85 false (op 83 false (op 81 false false))) false))) (op 122 false (op 120 (op 118 false false) (op 116 false (op 114 false false)))))))) (op 136 (op 108 false (op 106 (op 102 true (op 100 false false)) (op 104 false false))) (op 109 false (op 107 (op 103 true (op 101 false false)) (op 105 false false))))))
theorem low : ∀ a b, target (input false a b) = b := by decide +kernel
theorem high : ∀ a b, target (input true a b) = (a || b) := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem excluded (op : OpBank) (correct : ∀ x, net op x = target x) : False := by
  apply distinguish (u op) (u op) (v0 op) (v1 op) (h0 op) (h1 op) (fun a b => op 147 b a)
  · intro a b
    change net op (input false a b) = b
    rw [correct,low]
  · intro a b
    change net op (input true a b) = (a || b)
    rw [correct,high]
  · rfl
end Net3

end PEqualNP.Outside.PrivatePort9838
