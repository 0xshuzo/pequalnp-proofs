import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_28030_aux

private def step (a b : Fin 3) : Int := if (a.val+1)%3 = b.val then 1 else -1
private theorem reverseStep : ∀ a b : Fin 3, a ≠ b → step b a = -step a b := by decide +kernel
private theorem squareStep : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → a ≠ d → d ≠ c →
    step a b + step b c = step a d + step d c := by decide +kernel
private theorem oddStep : ∀ a b : Fin 3, step a b % 2 = 1 := by decide +kernel
private def relabel (a b x : Fin 3) : Fin 3 := if x = a then 0 else if x = b then 1 else 2
private theorem separates : ∀ a b : Fin 3, a ≠ b → ∀ x y : Fin 3, x ≠ y → relabel a b x ≠ relabel a b y := by decide +kernel
private theorem hasColor : ∀ v : Fin 3, v ≠ 0 → v ≠ 1 → v ≠ 2 → False := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block10 (original : Nat → Fin 3)
    (e2_5 : original 2 ≠ original 5)
    (e2_37 : original 2 ≠ original 37)
    (e2_65 : original 2 ≠ original 65)
    (e2_92 : original 2 ≠ original 92)
    (e5_16 : original 5 ≠ original 16)
    (e5_17 : original 5 ≠ original 17)
    (e5_22 : original 5 ≠ original 22)
    (e16_23 : original 16 ≠ original 23)
    (e16_81 : original 16 ≠ original 81)
    (e16_87 : original 16 ≠ original 87)
    (e17_44 : original 17 ≠ original 44)
    (e17_81 : original 17 ≠ original 81)
    (e17_92 : original 17 ≠ original 92)
    (e22_23 : original 22 ≠ original 23)
    (e22_60 : original 22 ≠ original 60)
    (e22_65 : original 22 ≠ original 65)
    (e23_37 : original 23 ≠ original 37)
    (e23_92 : original 23 ≠ original 92)
    (e37_44 : original 37 ≠ original 44)
    (e37_60 : original 37 ≠ original 60)
    (e44_65 : original 44 ≠ original 65)
    (e44_87 : original 44 ≠ original 87)
    (e60_81 : original 60 ≠ original 81)
    (e60_87 : original 60 ≠ original 87)
    (e65_81 : original 65 ≠ original 81)
    (e87_92 : original 87 ≠ original 92)
    : False := by
  have anchors : original 2 ≠ original 5 := e2_5
  let col := fun v => relabel (original 2) (original 5) (original v)
  have edge1 : col 2 ≠ col 37 := separates _ _ anchors _ _ (e2_37)
  have edge2 : col 2 ≠ col 65 := separates _ _ anchors _ _ (e2_65)
  have edge3 : col 2 ≠ col 92 := separates _ _ anchors _ _ (e2_92)
  have edge4 : col 5 ≠ col 16 := separates _ _ anchors _ _ (e5_16)
  have edge5 : col 5 ≠ col 17 := separates _ _ anchors _ _ (e5_17)
  have edge6 : col 5 ≠ col 22 := separates _ _ anchors _ _ (e5_22)
  have edge7 : col 16 ≠ col 23 := separates _ _ anchors _ _ (e16_23)
  have edge8 : col 16 ≠ col 81 := separates _ _ anchors _ _ (e16_81)
  have edge9 : col 16 ≠ col 87 := separates _ _ anchors _ _ (e16_87)
  have edge10 : col 17 ≠ col 44 := separates _ _ anchors _ _ (e17_44)
  have edge11 : col 17 ≠ col 81 := separates _ _ anchors _ _ (e17_81)
  have edge12 : col 17 ≠ col 92 := separates _ _ anchors _ _ (e17_92)
  have edge13 : col 22 ≠ col 23 := separates _ _ anchors _ _ (e22_23)
  have edge14 : col 22 ≠ col 60 := separates _ _ anchors _ _ (e22_60)
  have edge15 : col 22 ≠ col 65 := separates _ _ anchors _ _ (e22_65)
  have edge16 : col 23 ≠ col 37 := separates _ _ anchors _ _ (e23_37)
  have edge17 : col 23 ≠ col 92 := separates _ _ anchors _ _ (e23_92)
  have edge18 : col 37 ≠ col 44 := separates _ _ anchors _ _ (e37_44)
  have edge19 : col 37 ≠ col 60 := separates _ _ anchors _ _ (e37_60)
  have edge20 : col 44 ≠ col 65 := separates _ _ anchors _ _ (e44_65)
  have edge21 : col 44 ≠ col 87 := separates _ _ anchors _ _ (e44_87)
  have edge22 : col 60 ≠ col 81 := separates _ _ anchors _ _ (e60_81)
  have edge23 : col 60 ≠ col 87 := separates _ _ anchors _ _ (e60_87)
  have edge24 : col 65 ≠ col 81 := separates _ _ anchors _ _ (e65_81)
  have edge25 : col 87 ≠ col 92 := separates _ _ anchors _ _ (e87_92)
  have clause17 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := hasColor (col 16)
  have clause18 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := hasColor (col 17)
  have clause23 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := hasColor (col 22)
  have clause24 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := hasColor (col 23)
  have clause38 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := hasColor (col 37)
  have clause45 : col 44 ≠ 0 → col 44 ≠ 1 → col 44 ≠ 2 → False := hasColor (col 44)
  have clause61 : col 60 ≠ 0 → col 60 ≠ 1 → col 60 ≠ 2 → False := hasColor (col 60)
  have clause66 : col 65 ≠ 0 → col 65 ≠ 1 → col 65 ≠ 2 → False := hasColor (col 65)
  have clause82 : col 81 ≠ 0 → col 81 ≠ 1 → col 81 ≠ 2 → False := hasColor (col 81)
  have clause88 : col 87 ≠ 0 → col 87 ≠ 1 → col 87 ≠ 2 → False := hasColor (col 87)
  have clause93 : col 92 ≠ 0 → col 92 ≠ 1 → col 92 ≠ 2 → False := hasColor (col 92)
  have clause97 : col 2 = 0 → col 37 = 0 → False := fun h1 h2 => edge1 (h1.trans h2.symm)
  have clause100 : col 2 = 0 → col 65 = 0 → False := fun h1 h2 => edge2 (h1.trans h2.symm)
  have clause103 : col 2 = 0 → col 92 = 0 → False := fun h1 h2 => edge3 (h1.trans h2.symm)
  have clause107 : col 5 = 1 → col 16 = 1 → False := fun h1 h2 => edge4 (h1.trans h2.symm)
  have clause110 : col 5 = 1 → col 17 = 1 → False := fun h1 h2 => edge5 (h1.trans h2.symm)
  have clause113 : col 5 = 1 → col 22 = 1 → False := fun h1 h2 => edge6 (h1.trans h2.symm)
  have clause115 : col 16 = 0 → col 23 = 0 → False := fun h1 h2 => edge7 (h1.trans h2.symm)
  have clause117 : col 16 = 2 → col 23 = 2 → False := fun h1 h2 => edge7 (h1.trans h2.symm)
  have clause118 : col 16 = 0 → col 81 = 0 → False := fun h1 h2 => edge8 (h1.trans h2.symm)
  have clause120 : col 16 = 2 → col 81 = 2 → False := fun h1 h2 => edge8 (h1.trans h2.symm)
  have clause121 : col 16 = 0 → col 87 = 0 → False := fun h1 h2 => edge9 (h1.trans h2.symm)
  have clause123 : col 16 = 2 → col 87 = 2 → False := fun h1 h2 => edge9 (h1.trans h2.symm)
  have clause124 : col 17 = 0 → col 44 = 0 → False := fun h1 h2 => edge10 (h1.trans h2.symm)
  have clause126 : col 17 = 2 → col 44 = 2 → False := fun h1 h2 => edge10 (h1.trans h2.symm)
  have clause127 : col 17 = 0 → col 81 = 0 → False := fun h1 h2 => edge11 (h1.trans h2.symm)
  have clause132 : col 17 = 2 → col 92 = 2 → False := fun h1 h2 => edge12 (h1.trans h2.symm)
  have clause133 : col 22 = 0 → col 23 = 0 → False := fun h1 h2 => edge13 (h1.trans h2.symm)
  have clause135 : col 22 = 2 → col 23 = 2 → False := fun h1 h2 => edge13 (h1.trans h2.symm)
  have clause136 : col 22 = 0 → col 60 = 0 → False := fun h1 h2 => edge14 (h1.trans h2.symm)
  have clause141 : col 22 = 2 → col 65 = 2 → False := fun h1 h2 => edge15 (h1.trans h2.symm)
  have clause143 : col 23 = 1 → col 37 = 1 → False := fun h1 h2 => edge16 (h1.trans h2.symm)
  have clause144 : col 23 = 2 → col 37 = 2 → False := fun h1 h2 => edge16 (h1.trans h2.symm)
  have clause146 : col 23 = 1 → col 92 = 1 → False := fun h1 h2 => edge17 (h1.trans h2.symm)
  have clause147 : col 23 = 2 → col 92 = 2 → False := fun h1 h2 => edge17 (h1.trans h2.symm)
  have clause150 : col 37 = 2 → col 44 = 2 → False := fun h1 h2 => edge18 (h1.trans h2.symm)
  have clause152 : col 37 = 1 → col 60 = 1 → False := fun h1 h2 => edge19 (h1.trans h2.symm)
  have clause153 : col 37 = 2 → col 60 = 2 → False := fun h1 h2 => edge19 (h1.trans h2.symm)
  have clause155 : col 44 = 1 → col 65 = 1 → False := fun h1 h2 => edge20 (h1.trans h2.symm)
  have clause157 : col 44 = 0 → col 87 = 0 → False := fun h1 h2 => edge21 (h1.trans h2.symm)
  have clause158 : col 44 = 1 → col 87 = 1 → False := fun h1 h2 => edge21 (h1.trans h2.symm)
  have clause161 : col 60 = 1 → col 81 = 1 → False := fun h1 h2 => edge22 (h1.trans h2.symm)
  have clause162 : col 60 = 2 → col 81 = 2 → False := fun h1 h2 => edge22 (h1.trans h2.symm)
  have clause163 : col 60 = 0 → col 87 = 0 → False := fun h1 h2 => edge23 (h1.trans h2.symm)
  have clause165 : col 60 = 2 → col 87 = 2 → False := fun h1 h2 => edge23 (h1.trans h2.symm)
  have clause167 : col 65 = 1 → col 81 = 1 → False := fun h1 h2 => edge24 (h1.trans h2.symm)
  have clause168 : col 65 = 2 → col 81 = 2 → False := fun h1 h2 => edge24 (h1.trans h2.symm)
  have clause170 : col 87 = 1 → col 92 = 1 → False := fun h1 h2 => edge25 (h1.trans h2.symm)
  have clause171 : col 87 = 2 → col 92 = 2 → False := fun h1 h2 => edge25 (h1.trans h2.symm)
  have clause172 : col 2 ≠ 0 → False := fun h => h (by simp [col, relabel])
  have clause173 : col 5 ≠ 1 → False := fun h => h (by simp [col, relabel, Ne.symm anchors])
  have clause175 : col 37 = 0 → False := by
    intro h0
    have v0 : col 2 = 0 := Classical.byContradiction (fun h => clause172 h)
    exact clause97 v0 h0
  have clause176 : col 65 = 0 → False := by
    intro h0
    have v0 : col 2 = 0 := Classical.byContradiction (fun h => clause172 h)
    exact clause100 v0 h0
  have clause177 : col 92 = 0 → False := by
    intro h0
    have v0 : col 2 = 0 := Classical.byContradiction (fun h => clause172 h)
    exact clause103 v0 h0
  have clause179 : col 16 = 1 → False := by
    intro h0
    have v0 : col 5 = 1 := Classical.byContradiction (fun h => clause173 h)
    exact clause107 v0 h0
  have clause180 : col 17 = 1 → False := by
    intro h0
    have v0 : col 5 = 1 := Classical.byContradiction (fun h => clause173 h)
    exact clause110 v0 h0
  have clause181 : col 22 = 1 → False := by
    intro h0
    have v0 : col 5 = 1 := Classical.byContradiction (fun h => clause173 h)
    exact clause113 v0 h0
  have clause182 : col 23 = 0 → col 81 ≠ 0 → False := by
    intro h0 h1
    have v0 : col 16 ≠ 1 := fun h => clause179 h
    have v1 : col 22 ≠ 1 := fun h => clause181 h
    have v2 : col 65 ≠ 0 := fun h => clause176 h
    have v3 : col 16 ≠ 0 := fun h => clause115 h h0
    have v4 : col 22 ≠ 0 := fun h => clause133 h h0
    have v5 : col 16 = 2 := Classical.byContradiction (fun h => clause17 v3 v0 h)
    have v6 : col 22 = 2 := Classical.byContradiction (fun h => clause23 v4 v1 h)
    have v7 : col 81 ≠ 2 := fun h => clause120 v5 h
    have v8 : col 65 ≠ 2 := fun h => clause141 v6 h
    have v9 : col 81 = 1 := Classical.byContradiction (fun h => clause82 h1 h v7)
    have v10 : col 65 = 1 := Classical.byContradiction (fun h => clause66 v2 h v8)
    exact clause167 v10 v9
  have clause183 : col 92 = 2 → False := by
    intro h0
    have v0 : col 17 ≠ 1 := fun h => clause180 h
    have v1 : col 37 ≠ 0 := fun h => clause175 h
    have v2 : col 65 ≠ 0 := fun h => clause176 h
    have v3 : col 17 ≠ 2 := fun h => clause132 h h0
    have v4 : col 23 ≠ 2 := fun h => clause147 h h0
    have v5 : col 87 ≠ 2 := fun h => clause171 h h0
    have v6 : col 17 = 0 := Classical.byContradiction (fun h => clause18 h v0 v3)
    have v7 : col 44 ≠ 0 := fun h => clause124 v6 h
    have v8 : col 81 ≠ 0 := fun h => clause127 v6 h
    have v9 : col 23 ≠ 0 := fun h => clause182 h v8
    have v10 : col 23 = 1 := Classical.byContradiction (fun h => clause24 v9 h v4)
    have v11 : col 37 ≠ 1 := fun h => clause143 v10 h
    have v12 : col 37 = 2 := Classical.byContradiction (fun h => clause38 v1 v11 h)
    have v13 : col 44 ≠ 2 := fun h => clause150 v12 h
    have v14 : col 60 ≠ 2 := fun h => clause153 v12 h
    have v15 : col 44 = 1 := Classical.byContradiction (fun h => clause45 v7 h v13)
    have v16 : col 65 ≠ 1 := fun h => clause155 v15 h
    have v17 : col 87 ≠ 1 := fun h => clause158 v15 h
    have v18 : col 65 = 2 := Classical.byContradiction (fun h => clause66 v2 v16 h)
    have v19 : col 87 = 0 := Classical.byContradiction (fun h => clause88 h v17 v5)
    have v20 : col 81 ≠ 2 := fun h => clause168 v18 h
    have v21 : col 60 ≠ 0 := fun h => clause163 h v19
    have v22 : col 81 = 1 := Classical.byContradiction (fun h => clause82 v8 h v20)
    have v23 : col 60 = 1 := Classical.byContradiction (fun h => clause61 v21 h v14)
    exact clause161 v23 v22
  have clause184 : col 92 ≠ 1 → False := by
    intro h0
    have v0 : col 92 ≠ 2 := fun h => clause183 h
    have v1 : col 92 ≠ 0 := fun h => clause177 h
    exact clause93 v1 h0 v0
  have clause185 : col 23 = 1 → False := by
    intro h0
    have v0 : col 92 = 1 := Classical.byContradiction (fun h => clause184 h)
    exact clause146 h0 v0
  have clause186 : col 87 = 1 → False := by
    intro h0
    have v0 : col 92 = 1 := Classical.byContradiction (fun h => clause184 h)
    exact clause170 h0 v0
  have clause187 : col 81 = 1 → False := by
    intro h0
    have v0 : col 65 ≠ 0 := fun h => clause176 h
    have v1 : col 22 ≠ 1 := fun h => clause181 h
    have v2 : col 23 ≠ 1 := fun h => clause185 h
    have v3 : col 16 ≠ 1 := fun h => clause179 h
    have v4 : col 87 ≠ 1 := fun h => clause186 h
    have v5 : col 60 ≠ 1 := fun h => clause161 h h0
    have v6 : col 65 ≠ 1 := fun h => clause167 h h0
    have v7 : col 65 = 2 := Classical.byContradiction (fun h => clause66 v0 v6 h)
    have v8 : col 22 ≠ 2 := fun h => clause141 h v7
    have v9 : col 22 = 0 := Classical.byContradiction (fun h => clause23 h v1 v8)
    have v10 : col 23 ≠ 0 := fun h => clause133 v9 h
    have v11 : col 60 ≠ 0 := fun h => clause136 v9 h
    have v12 : col 23 = 2 := Classical.byContradiction (fun h => clause24 v10 v2 h)
    have v13 : col 60 = 2 := Classical.byContradiction (fun h => clause61 v11 v5 h)
    have v14 : col 16 ≠ 2 := fun h => clause117 h v12
    have v15 : col 87 ≠ 2 := fun h => clause165 v13 h
    have v16 : col 16 = 0 := Classical.byContradiction (fun h => clause17 h v3 v14)
    have v17 : col 87 = 0 := Classical.byContradiction (fun h => clause88 h v4 v15)
    exact clause121 v16 v17
  have clause188 : col 81 = 0 → False := by
    intro h0
    have v0 : col 16 ≠ 1 := fun h => clause179 h
    have v1 : col 17 ≠ 1 := fun h => clause180 h
    have v2 : col 23 ≠ 1 := fun h => clause185 h
    have v3 : col 87 ≠ 1 := fun h => clause186 h
    have v4 : col 22 ≠ 1 := fun h => clause181 h
    have v5 : col 65 ≠ 0 := fun h => clause176 h
    have v6 : col 16 ≠ 0 := fun h => clause118 h h0
    have v7 : col 17 ≠ 0 := fun h => clause127 h h0
    have v8 : col 16 = 2 := Classical.byContradiction (fun h => clause17 v6 v0 h)
    have v9 : col 17 = 2 := Classical.byContradiction (fun h => clause18 v7 v1 h)
    have v10 : col 23 ≠ 2 := fun h => clause117 v8 h
    have v11 : col 87 ≠ 2 := fun h => clause123 v8 h
    have v12 : col 44 ≠ 2 := fun h => clause126 v9 h
    have v13 : col 23 = 0 := Classical.byContradiction (fun h => clause24 h v2 v10)
    have v14 : col 87 = 0 := Classical.byContradiction (fun h => clause88 h v3 v11)
    have v15 : col 22 ≠ 0 := fun h => clause133 h v13
    have v16 : col 44 ≠ 0 := fun h => clause157 h v14
    have v17 : col 22 = 2 := Classical.byContradiction (fun h => clause23 v15 v4 h)
    have v18 : col 44 = 1 := Classical.byContradiction (fun h => clause45 v16 h v12)
    have v19 : col 65 ≠ 2 := fun h => clause141 v17 h
    have v20 : col 65 ≠ 1 := fun h => clause155 v18 h
    exact clause66 v5 v20 v19
  have clause189 : col 23 = 0 → False := by
    intro h0
    have v0 : col 81 ≠ 0 := fun h => clause188 h
    exact clause182 h0 v0
  have clause190 : col 81 ≠ 2 → False := by
    intro h0
    have v0 : col 81 ≠ 0 := fun h => clause188 h
    have v1 : col 81 ≠ 1 := fun h => clause187 h
    exact clause82 v0 v1 h0
  have clause191 : col 23 ≠ 2 → False := by
    intro h0
    have v0 : col 23 ≠ 0 := fun h => clause189 h
    have v1 : col 23 ≠ 1 := fun h => clause185 h
    exact clause24 v0 v1 h0
  have clause194 : col 60 = 2 → False := by
    intro h0
    have v0 : col 81 = 2 := Classical.byContradiction (fun h => clause190 h)
    exact clause162 h0 v0
  have clause196 : col 22 = 2 → False := by
    intro h0
    have v0 : col 23 = 2 := Classical.byContradiction (fun h => clause191 h)
    exact clause135 h0 v0
  have clause197 : col 37 = 2 → False := by
    intro h0
    have v0 : col 23 = 2 := Classical.byContradiction (fun h => clause191 h)
    exact clause144 v0 h0
  have clause201 : col 22 ≠ 0 → False := by
    intro h0
    have v0 : col 22 ≠ 2 := fun h => clause196 h
    have v1 : col 22 ≠ 1 := fun h => clause181 h
    exact clause23 h0 v1 v0
  have clause202 : col 37 ≠ 1 → False := by
    intro h0
    have v0 : col 37 ≠ 2 := fun h => clause197 h
    have v1 : col 37 ≠ 0 := fun h => clause175 h
    exact clause38 v1 h0 v0
  have clause206 : col 60 = 0 → False := by
    intro h0
    have v0 : col 22 = 0 := Classical.byContradiction (fun h => clause201 h)
    exact clause136 v0 h0
  have clause207 : col 60 = 1 → False := by
    intro h0
    have v0 : col 37 = 1 := Classical.byContradiction (fun h => clause202 h)
    exact clause152 v0 h0
  have v0 : col 60 ≠ 1 := fun h => clause207 h
  have v1 : col 60 ≠ 0 := fun h => clause206 h
  have v2 : col 60 ≠ 2 := fun h => clause194 h
  exact clause61 v1 v0 v2

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block110 (col : Nat → Fin 3)
    (e7_11 : col 7 ≠ col 11)
    (e7_15 : col 7 ≠ col 15)
    (e7_32 : col 7 ≠ col 32)
    (e7_85 : col 7 ≠ col 85)
    (e8_31 : col 8 ≠ col 31)
    (e8_36 : col 8 ≠ col 36)
    (e8_49 : col 8 ≠ col 49)
    (e8_70 : col 8 ≠ col 70)
    (e9_13 : col 9 ≠ col 13)
    (e9_31 : col 9 ≠ col 31)
    (e9_50 : col 9 ≠ col 50)
    (e10_49 : col 10 ≠ col 49)
    (e10_70 : col 10 ≠ col 70)
    (e10_84 : col 10 ≠ col 84)
    (e10_90 : col 10 ≠ col 90)
    (e11_42 : col 11 ≠ col 42)
    (e11_72 : col 11 ≠ col 72)
    (e11_94 : col 11 ≠ col 94)
    (e13_25 : col 13 ≠ col 25)
    (e13_72 : col 13 ≠ col 72)
    (e13_94 : col 13 ≠ col 94)
    (e15_35 : col 15 ≠ col 35)
    (e15_75 : col 15 ≠ col 75)
    (e15_94 : col 15 ≠ col 94)
    (e25_31 : col 25 ≠ col 31)
    (e25_34 : col 25 ≠ col 34)
    (e25_70 : col 25 ≠ col 70)
    (e27_34 : col 27 ≠ col 34)
    (e27_51 : col 27 ≠ col 51)
    (e27_70 : col 27 ≠ col 70)
    (e27_90 : col 27 ≠ col 90)
    (e31_46 : col 31 ≠ col 46)
    (e32_42 : col 32 ≠ col 42)
    (e32_49 : col 32 ≠ col 49)
    (e32_84 : col 32 ≠ col 84)
    (e34_35 : col 34 ≠ col 35)
    (e34_94 : col 34 ≠ col 94)
    (e35_51 : col 35 ≠ col 51)
    (e35_61 : col 35 ≠ col 61)
    (e36_46 : col 36 ≠ col 46)
    (e36_55 : col 36 ≠ col 55)
    (e36_85 : col 36 ≠ col 85)
    (e42_50 : col 42 ≠ col 50)
    (e46_50 : col 46 ≠ col 50)
    (e49_85 : col 49 ≠ col 85)
    (e50_51 : col 50 ≠ col 51)
    (e50_55 : col 50 ≠ col 55)
    (e50_61 : col 50 ≠ col 61)
    (e50_72 : col 50 ≠ col 72)
    (e50_84 : col 50 ≠ col 84)
    (e50_90 : col 50 ≠ col 90)
    (e55_75 : col 55 ≠ col 75)
    (e61_75 : col 61 ≠ col 75)
    (e75_85 : col 75 ≠ col 85)
    : False := by
  have s1_0 : (-step (col 7) (col 85)) + step (col 7) (col 15) = (-step (col 75) (col 85)) + (-step (col 15) (col 75)) := by
    simpa only [reverseStep _ _ e7_85, reverseStep _ _ e75_85, reverseStep _ _ e15_75] using squareStep _ _ _ _ e7_85.symm e7_15 e75_85.symm e15_75.symm
  have s1_2 : step (col 15) (col 94) + (-step (col 34) (col 94)) = step (col 15) (col 35) + (-step (col 34) (col 35)) := by
    simpa only [reverseStep _ _ e34_94, reverseStep _ _ e34_35] using squareStep _ _ _ _ e15_94 e34_94.symm e15_35 e34_35.symm
  have s1_4 : (-step (col 25) (col 34)) + step (col 25) (col 70) = (-step (col 27) (col 34)) + step (col 27) (col 70) := by
    simpa only [reverseStep _ _ e25_34, reverseStep _ _ e27_34] using squareStep _ _ _ _ e25_34.symm e25_70 e27_34.symm e27_70
  have s1_6 : (-step (col 8) (col 70)) + step (col 8) (col 49) = (-step (col 10) (col 70)) + step (col 10) (col 49) := by
    simpa only [reverseStep _ _ e8_70, reverseStep _ _ e10_70] using squareStep _ _ _ _ e8_70.symm e8_49 e10_70.symm e10_49
  have s1_8 : step (col 49) (col 85) + (-step (col 7) (col 85)) = (-step (col 32) (col 49)) + (-step (col 7) (col 32)) := by
    simpa only [reverseStep _ _ e7_85, reverseStep _ _ e32_49, reverseStep _ _ e7_32] using squareStep _ _ _ _ e49_85 e7_85.symm e32_49.symm e7_32.symm
  have s1_10 : step (col 7) (col 15) + step (col 15) (col 94) = step (col 7) (col 11) + step (col 11) (col 94) := by
    exact squareStep _ _ _ _ e7_15 e15_94 e7_11 e11_94
  have s1_12 : (-step (col 34) (col 94)) + (-step (col 25) (col 34)) = (-step (col 13) (col 94)) + step (col 13) (col 25) := by
    simpa only [reverseStep _ _ e34_94, reverseStep _ _ e25_34, reverseStep _ _ e13_94] using squareStep _ _ _ _ e34_94.symm e25_34.symm e13_94.symm e13_25
  have s1_14 : step (col 25) (col 70) + (-step (col 8) (col 70)) = step (col 25) (col 31) + (-step (col 8) (col 31)) := by
    simpa only [reverseStep _ _ e8_70, reverseStep _ _ e8_31] using squareStep _ _ _ _ e25_70 e8_70.symm e25_31 e8_31.symm
  have s1_16 : step (col 8) (col 49) + step (col 49) (col 85) = step (col 8) (col 36) + step (col 36) (col 85) := by
    exact squareStep _ _ _ _ e8_49 e49_85 e8_36 e36_85
  have s2_1 : (-step (col 15) (col 75)) + step (col 15) (col 35) = (-step (col 61) (col 75)) + (-step (col 35) (col 61)) := by
    simpa only [reverseStep _ _ e15_75, reverseStep _ _ e61_75, reverseStep _ _ e35_61] using squareStep _ _ _ _ e15_75.symm e15_35 e61_75.symm e35_61.symm
  have s2_3 : (-step (col 34) (col 35)) + (-step (col 27) (col 34)) = step (col 35) (col 51) + (-step (col 27) (col 51)) := by
    simpa only [reverseStep _ _ e34_35, reverseStep _ _ e27_34, reverseStep _ _ e27_51] using squareStep _ _ _ _ e34_35.symm e27_34.symm e35_51 e27_51.symm
  have s2_5 : step (col 27) (col 70) + (-step (col 10) (col 70)) = step (col 27) (col 90) + (-step (col 10) (col 90)) := by
    simpa only [reverseStep _ _ e10_70, reverseStep _ _ e10_90] using squareStep _ _ _ _ e27_70 e10_70.symm e27_90 e10_90.symm
  have s2_7 : step (col 10) (col 49) + (-step (col 32) (col 49)) = step (col 10) (col 84) + (-step (col 32) (col 84)) := by
    simpa only [reverseStep _ _ e32_49, reverseStep _ _ e32_84] using squareStep _ _ _ _ e10_49 e32_49.symm e10_84 e32_84.symm
  have s2_9 : (-step (col 7) (col 32)) + step (col 7) (col 11) = step (col 32) (col 42) + (-step (col 11) (col 42)) := by
    simpa only [reverseStep _ _ e7_32, reverseStep _ _ e11_42] using squareStep _ _ _ _ e7_32.symm e7_11 e32_42 e11_42.symm
  have s2_11 : step (col 11) (col 94) + (-step (col 13) (col 94)) = step (col 11) (col 72) + (-step (col 13) (col 72)) := by
    simpa only [reverseStep _ _ e13_94, reverseStep _ _ e13_72] using squareStep _ _ _ _ e11_94 e13_94.symm e11_72 e13_72.symm
  have s2_13 : step (col 13) (col 25) + step (col 25) (col 31) = (-step (col 9) (col 13)) + step (col 9) (col 31) := by
    simpa only [reverseStep _ _ e9_13] using squareStep _ _ _ _ e13_25 e25_31 e9_13.symm e9_31
  have s2_15 : (-step (col 8) (col 31)) + step (col 8) (col 36) = step (col 31) (col 46) + (-step (col 36) (col 46)) := by
    simpa only [reverseStep _ _ e8_31, reverseStep _ _ e36_46] using squareStep _ _ _ _ e8_31.symm e8_36 e31_46 e36_46.symm
  have s2_17 : step (col 36) (col 85) + (-step (col 75) (col 85)) = step (col 36) (col 55) + step (col 55) (col 75) := by
    simpa only [reverseStep _ _ e75_85] using squareStep _ _ _ _ e36_85 e75_85.symm e36_55 e55_75
  have s3_0 : step (col 55) (col 75) + (-step (col 61) (col 75)) = (-step (col 50) (col 55)) + step (col 50) (col 61) := by
    simpa only [reverseStep _ _ e61_75, reverseStep _ _ e50_55] using squareStep _ _ _ _ e55_75 e61_75.symm e50_55.symm e50_61
  have s3_2 : (-step (col 35) (col 61)) + step (col 35) (col 51) = (-step (col 50) (col 61)) + step (col 50) (col 51) := by
    simpa only [reverseStep _ _ e35_61, reverseStep _ _ e50_61] using squareStep _ _ _ _ e35_61.symm e35_51 e50_61.symm e50_51
  have s3_4 : (-step (col 27) (col 51)) + step (col 27) (col 90) = (-step (col 50) (col 51)) + step (col 50) (col 90) := by
    simpa only [reverseStep _ _ e27_51, reverseStep _ _ e50_51] using squareStep _ _ _ _ e27_51.symm e27_90 e50_51.symm e50_90
  have s3_6 : (-step (col 10) (col 90)) + step (col 10) (col 84) = (-step (col 50) (col 90)) + step (col 50) (col 84) := by
    simpa only [reverseStep _ _ e10_90, reverseStep _ _ e50_90] using squareStep _ _ _ _ e10_90.symm e10_84 e50_90.symm e50_84
  have s3_8 : (-step (col 32) (col 84)) + step (col 32) (col 42) = (-step (col 50) (col 84)) + (-step (col 42) (col 50)) := by
    simpa only [reverseStep _ _ e32_84, reverseStep _ _ e50_84, reverseStep _ _ e42_50] using squareStep _ _ _ _ e32_84.symm e32_42 e50_84.symm e42_50.symm
  have s3_10 : (-step (col 11) (col 42)) + step (col 11) (col 72) = step (col 42) (col 50) + step (col 50) (col 72) := by
    simpa only [reverseStep _ _ e11_42] using squareStep _ _ _ _ e11_42.symm e11_72 e42_50 e50_72
  have s3_12 : (-step (col 13) (col 72)) + (-step (col 9) (col 13)) = (-step (col 50) (col 72)) + (-step (col 9) (col 50)) := by
    simpa only [reverseStep _ _ e13_72, reverseStep _ _ e9_13, reverseStep _ _ e50_72, reverseStep _ _ e9_50] using squareStep _ _ _ _ e13_72.symm e9_13.symm e50_72.symm e9_50.symm
  have s3_14 : step (col 9) (col 31) + step (col 31) (col 46) = step (col 9) (col 50) + (-step (col 46) (col 50)) := by
    simpa only [reverseStep _ _ e46_50] using squareStep _ _ _ _ e9_31 e31_46 e9_50 e46_50.symm
  have s3_16 : (-step (col 36) (col 46)) + step (col 36) (col 55) = step (col 46) (col 50) + step (col 50) (col 55) := by
    simpa only [reverseStep _ _ e36_46] using squareStep _ _ _ _ e36_46.symm e36_55 e46_50 e50_55
  have cancel : 2 * (step (col 7) (col 15) + step (col 15) (col 94) + (-step (col 34) (col 94)) + (-step (col 25) (col 34)) + step (col 25) (col 70) + (-step (col 8) (col 70)) + step (col 8) (col 49) + step (col 49) (col 85) + (-step (col 7) (col 85))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s1_14 + s1_16 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s2_15 + s2_17 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12 + s3_14 + s3_16
  have odd0 := oddStep (col 7) (col 15)
  have odd1 := oddStep (col 15) (col 94)
  have odd2 := oddStep (col 34) (col 94)
  have odd3 := oddStep (col 25) (col 34)
  have odd4 := oddStep (col 25) (col 70)
  have odd5 := oddStep (col 8) (col 70)
  have odd6 := oddStep (col 8) (col 49)
  have odd7 := oddStep (col 49) (col 85)
  have odd8 := oddStep (col 7) (col 85)
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block111 (col : Nat → Fin 3)
    (e0_64 : col 0 ≠ col 64)
    (e0_68 : col 0 ≠ col 68)
    (e0_88 : col 0 ≠ col 88)
    (e0_89 : col 0 ≠ col 89)
    (e1_6 : col 1 ≠ col 6)
    (e1_53 : col 1 ≠ col 53)
    (e1_88 : col 1 ≠ col 88)
    (e1_89 : col 1 ≠ col 89)
    (e3_18 : col 3 ≠ col 18)
    (e3_26 : col 3 ≠ col 26)
    (e3_43 : col 3 ≠ col 43)
    (e3_47 : col 3 ≠ col 47)
    (e4_68 : col 4 ≠ col 68)
    (e4_79 : col 4 ≠ col 79)
    (e4_88 : col 4 ≠ col 88)
    (e4_93 : col 4 ≠ col 93)
    (e6_12 : col 6 ≠ col 12)
    (e6_52 : col 6 ≠ col 52)
    (e6_74 : col 6 ≠ col 74)
    (e12_43 : col 12 ≠ col 43)
    (e12_77 : col 12 ≠ col 77)
    (e12_91 : col 12 ≠ col 91)
    (e14_30 : col 14 ≠ col 30)
    (e14_56 : col 14 ≠ col 56)
    (e14_63 : col 14 ≠ col 63)
    (e14_86 : col 14 ≠ col 86)
    (e18_19 : col 18 ≠ col 19)
    (e18_29 : col 18 ≠ col 29)
    (e19_26 : col 19 ≠ col 26)
    (e19_38 : col 19 ≠ col 38)
    (e19_41 : col 19 ≠ col 41)
    (e20_21 : col 20 ≠ col 21)
    (e20_29 : col 20 ≠ col 29)
    (e20_69 : col 20 ≠ col 69)
    (e21_38 : col 21 ≠ col 38)
    (e21_41 : col 21 ≠ col 41)
    (e21_85 : col 21 ≠ col 85)
    (e22_56 : col 22 ≠ col 56)
    (e22_68 : col 22 ≠ col 68)
    (e22_79 : col 22 ≠ col 79)
    (e22_82 : col 22 ≠ col 82)
    (e24_26 : col 24 ≠ col 26)
    (e24_38 : col 24 ≠ col 38)
    (e24_62 : col 24 ≠ col 62)
    (e24_66 : col 24 ≠ col 66)
    (e26_71 : col 26 ≠ col 71)
    (e28_29 : col 28 ≠ col 29)
    (e28_33 : col 28 ≠ col 33)
    (e28_76 : col 28 ≠ col 76)
    (e29_30 : col 29 ≠ col 30)
    (e29_39 : col 29 ≠ col 39)
    (e29_41 : col 29 ≠ col 41)
    (e29_47 : col 29 ≠ col 47)
    (e29_54 : col 29 ≠ col 54)
    (e29_67 : col 29 ≠ col 67)
    (e29_73 : col 29 ≠ col 73)
    (e29_86 : col 29 ≠ col 86)
    (e30_45 : col 30 ≠ col 45)
    (e33_39 : col 33 ≠ col 39)
    (e33_91 : col 33 ≠ col 91)
    (e33_93 : col 33 ≠ col 93)
    (e38_64 : col 38 ≠ col 64)
    (e39_80 : col 39 ≠ col 80)
    (e40_56 : col 40 ≠ col 56)
    (e40_57 : col 40 ≠ col 57)
    (e40_63 : col 40 ≠ col 63)
    (e40_82 : col 40 ≠ col 82)
    (e43_71 : col 43 ≠ col 71)
    (e43_76 : col 43 ≠ col 76)
    (e45_63 : col 45 ≠ col 63)
    (e45_73 : col 45 ≠ col 73)
    (e45_78 : col 45 ≠ col 78)
    (e47_76 : col 47 ≠ col 76)
    (e48_59 : col 48 ≠ col 59)
    (e48_67 : col 48 ≠ col 67)
    (e48_73 : col 48 ≠ col 73)
    (e48_78 : col 48 ≠ col 78)
    (e52_88 : col 52 ≠ col 88)
    (e52_91 : col 52 ≠ col 91)
    (e52_93 : col 52 ≠ col 93)
    (e53_59 : col 53 ≠ col 59)
    (e53_74 : col 53 ≠ col 74)
    (e53_78 : col 53 ≠ col 78)
    (e54_80 : col 54 ≠ col 80)
    (e54_83 : col 54 ≠ col 83)
    (e56_83 : col 56 ≠ col 83)
    (e57_58 : col 57 ≠ col 58)
    (e57_62 : col 57 ≠ col 62)
    (e57_77 : col 57 ≠ col 77)
    (e58_63 : col 58 ≠ col 63)
    (e58_74 : col 58 ≠ col 74)
    (e58_78 : col 58 ≠ col 78)
    (e59_69 : col 59 ≠ col 69)
    (e59_89 : col 59 ≠ col 89)
    (e62_71 : col 62 ≠ col 71)
    (e62_82 : col 62 ≠ col 82)
    (e64_66 : col 64 ≠ col 66)
    (e64_85 : col 64 ≠ col 85)
    (e66_68 : col 66 ≠ col 68)
    (e66_82 : col 66 ≠ col 82)
    (e67_69 : col 67 ≠ col 69)
    (e69_85 : col 69 ≠ col 85)
    (e71_77 : col 71 ≠ col 77)
    (e74_77 : col 74 ≠ col 77)
    (e76_91 : col 76 ≠ col 91)
    (e79_80 : col 79 ≠ col 80)
    (e79_83 : col 79 ≠ col 83)
    (e80_93 : col 80 ≠ col 93)
    (e83_86 : col 83 ≠ col 86)
    (e85_89 : col 85 ≠ col 89)
    : False := by
  have s1_0 : (-step (col 0) (col 88)) + step (col 0) (col 68) = (-step (col 4) (col 88)) + step (col 4) (col 68) := by
    simpa only [reverseStep _ _ e0_88, reverseStep _ _ e4_88] using squareStep _ _ _ _ e0_88.symm e0_68 e4_88.symm e4_68
  have s1_2 : (-step (col 66) (col 68)) + step (col 66) (col 82) = (-step (col 22) (col 68)) + step (col 22) (col 82) := by
    simpa only [reverseStep _ _ e66_68, reverseStep _ _ e22_68] using squareStep _ _ _ _ e66_68.symm e66_82 e22_68.symm e22_82
  have s1_4 : (-step (col 62) (col 82)) + (-step (col 57) (col 62)) = (-step (col 40) (col 82)) + step (col 40) (col 57) := by
    simpa only [reverseStep _ _ e62_82, reverseStep _ _ e57_62, reverseStep _ _ e40_82] using squareStep _ _ _ _ e62_82.symm e57_62.symm e40_82.symm e40_57
  have s1_6 : step (col 57) (col 77) + (-step (col 74) (col 77)) = step (col 57) (col 58) + step (col 58) (col 74) := by
    simpa only [reverseStep _ _ e74_77] using squareStep _ _ _ _ e57_77 e74_77.symm e57_58 e58_74
  have s1_8 : (-step (col 6) (col 74)) + (-step (col 1) (col 6)) = (-step (col 53) (col 74)) + (-step (col 1) (col 53)) := by
    simpa only [reverseStep _ _ e6_74, reverseStep _ _ e1_6, reverseStep _ _ e53_74, reverseStep _ _ e1_53] using squareStep _ _ _ _ e6_74.symm e1_6.symm e53_74.symm e1_53.symm
  have s1_10 : step (col 1) (col 88) + (-step (col 0) (col 88)) = step (col 1) (col 89) + (-step (col 0) (col 89)) := by
    simpa only [reverseStep _ _ e0_88, reverseStep _ _ e0_89] using squareStep _ _ _ _ e1_88 e0_88.symm e1_89 e0_89.symm
  have s1_12 : step (col 0) (col 68) + (-step (col 66) (col 68)) = step (col 0) (col 64) + step (col 64) (col 66) := by
    simpa only [reverseStep _ _ e66_68] using squareStep _ _ _ _ e0_68 e66_68.symm e0_64 e64_66
  have s1_14 : step (col 66) (col 82) + (-step (col 62) (col 82)) = (-step (col 24) (col 66)) + step (col 24) (col 62) := by
    simpa only [reverseStep _ _ e62_82, reverseStep _ _ e24_66] using squareStep _ _ _ _ e66_82 e62_82.symm e24_66.symm e24_62
  have s1_16 : (-step (col 57) (col 62)) + step (col 57) (col 77) = step (col 62) (col 71) + step (col 71) (col 77) := by
    simpa only [reverseStep _ _ e57_62] using squareStep _ _ _ _ e57_62.symm e57_77 e62_71 e71_77
  have s1_18 : (-step (col 74) (col 77)) + (-step (col 6) (col 74)) = (-step (col 12) (col 77)) + (-step (col 6) (col 12)) := by
    simpa only [reverseStep _ _ e74_77, reverseStep _ _ e6_74, reverseStep _ _ e12_77, reverseStep _ _ e6_12] using squareStep _ _ _ _ e74_77.symm e6_74.symm e12_77.symm e6_12.symm
  have s1_20 : (-step (col 1) (col 6)) + step (col 1) (col 88) = step (col 6) (col 52) + step (col 52) (col 88) := by
    simpa only [reverseStep _ _ e1_6] using squareStep _ _ _ _ e1_6.symm e1_88 e6_52 e52_88
  have s2_1 : step (col 4) (col 68) + (-step (col 22) (col 68)) = step (col 4) (col 79) + (-step (col 22) (col 79)) := by
    simpa only [reverseStep _ _ e22_68, reverseStep _ _ e22_79] using squareStep _ _ _ _ e4_68 e22_68.symm e4_79 e22_79.symm
  have s2_3 : step (col 22) (col 82) + (-step (col 40) (col 82)) = step (col 22) (col 56) + (-step (col 40) (col 56)) := by
    simpa only [reverseStep _ _ e40_82, reverseStep _ _ e40_56] using squareStep _ _ _ _ e22_82 e40_82.symm e22_56 e40_56.symm
  have s2_5 : step (col 40) (col 57) + step (col 57) (col 58) = step (col 40) (col 63) + (-step (col 58) (col 63)) := by
    simpa only [reverseStep _ _ e58_63] using squareStep _ _ _ _ e40_57 e57_58 e40_63 e58_63.symm
  have s2_7 : step (col 58) (col 74) + (-step (col 53) (col 74)) = step (col 58) (col 78) + (-step (col 53) (col 78)) := by
    simpa only [reverseStep _ _ e53_74, reverseStep _ _ e53_78] using squareStep _ _ _ _ e58_74 e53_74.symm e58_78 e53_78.symm
  have s2_9 : (-step (col 1) (col 53)) + step (col 1) (col 89) = step (col 53) (col 59) + step (col 59) (col 89) := by
    simpa only [reverseStep _ _ e1_53] using squareStep _ _ _ _ e1_53.symm e1_89 e53_59 e59_89
  have s2_11 : (-step (col 0) (col 89)) + step (col 0) (col 64) = (-step (col 85) (col 89)) + (-step (col 64) (col 85)) := by
    simpa only [reverseStep _ _ e0_89, reverseStep _ _ e85_89, reverseStep _ _ e64_85] using squareStep _ _ _ _ e0_89.symm e0_64 e85_89.symm e64_85.symm
  have s2_13 : step (col 64) (col 66) + (-step (col 24) (col 66)) = (-step (col 38) (col 64)) + (-step (col 24) (col 38)) := by
    simpa only [reverseStep _ _ e24_66, reverseStep _ _ e38_64, reverseStep _ _ e24_38] using squareStep _ _ _ _ e64_66 e24_66.symm e38_64.symm e24_38.symm
  have s2_15 : step (col 24) (col 62) + step (col 62) (col 71) = step (col 24) (col 26) + step (col 26) (col 71) := by
    exact squareStep _ _ _ _ e24_62 e62_71 e24_26 e26_71
  have s2_17 : step (col 71) (col 77) + (-step (col 12) (col 77)) = (-step (col 43) (col 71)) + (-step (col 12) (col 43)) := by
    simpa only [reverseStep _ _ e12_77, reverseStep _ _ e43_71, reverseStep _ _ e12_43] using squareStep _ _ _ _ e71_77 e12_77.symm e43_71.symm e12_43.symm
  have s2_19 : (-step (col 6) (col 12)) + step (col 6) (col 52) = step (col 12) (col 91) + (-step (col 52) (col 91)) := by
    simpa only [reverseStep _ _ e6_12, reverseStep _ _ e52_91] using squareStep _ _ _ _ e6_12.symm e6_52 e12_91 e52_91.symm
  have s2_21 : step (col 52) (col 88) + (-step (col 4) (col 88)) = step (col 52) (col 93) + (-step (col 4) (col 93)) := by
    simpa only [reverseStep _ _ e4_88, reverseStep _ _ e4_93] using squareStep _ _ _ _ e52_88 e4_88.symm e52_93 e4_93.symm
  have s3_0 : (-step (col 4) (col 93)) + step (col 4) (col 79) = (-step (col 80) (col 93)) + (-step (col 79) (col 80)) := by
    simpa only [reverseStep _ _ e4_93, reverseStep _ _ e80_93, reverseStep _ _ e79_80] using squareStep _ _ _ _ e4_93.symm e4_79 e80_93.symm e79_80.symm
  have s3_2 : (-step (col 22) (col 79)) + step (col 22) (col 56) = step (col 79) (col 83) + (-step (col 56) (col 83)) := by
    simpa only [reverseStep _ _ e22_79, reverseStep _ _ e56_83] using squareStep _ _ _ _ e22_79.symm e22_56 e79_83 e56_83.symm
  have s3_4 : (-step (col 40) (col 56)) + step (col 40) (col 63) = (-step (col 14) (col 56)) + step (col 14) (col 63) := by
    simpa only [reverseStep _ _ e40_56, reverseStep _ _ e14_56] using squareStep _ _ _ _ e40_56.symm e40_63 e14_56.symm e14_63
  have s3_6 : (-step (col 58) (col 63)) + step (col 58) (col 78) = (-step (col 45) (col 63)) + step (col 45) (col 78) := by
    simpa only [reverseStep _ _ e58_63, reverseStep _ _ e45_63] using squareStep _ _ _ _ e58_63.symm e58_78 e45_63.symm e45_78
  have s3_8 : (-step (col 53) (col 78)) + step (col 53) (col 59) = (-step (col 48) (col 78)) + step (col 48) (col 59) := by
    simpa only [reverseStep _ _ e53_78, reverseStep _ _ e48_78] using squareStep _ _ _ _ e53_78.symm e53_59 e48_78.symm e48_59
  have s3_10 : step (col 59) (col 89) + (-step (col 85) (col 89)) = step (col 59) (col 69) + step (col 69) (col 85) := by
    simpa only [reverseStep _ _ e85_89] using squareStep _ _ _ _ e59_89 e85_89.symm e59_69 e69_85
  have s3_12 : (-step (col 64) (col 85)) + (-step (col 38) (col 64)) = (-step (col 21) (col 85)) + step (col 21) (col 38) := by
    simpa only [reverseStep _ _ e64_85, reverseStep _ _ e38_64, reverseStep _ _ e21_85] using squareStep _ _ _ _ e64_85.symm e38_64.symm e21_85.symm e21_38
  have s3_14 : (-step (col 24) (col 38)) + step (col 24) (col 26) = (-step (col 19) (col 38)) + step (col 19) (col 26) := by
    simpa only [reverseStep _ _ e24_38, reverseStep _ _ e19_38] using squareStep _ _ _ _ e24_38.symm e24_26 e19_38.symm e19_26
  have s3_16 : step (col 26) (col 71) + (-step (col 43) (col 71)) = (-step (col 3) (col 26)) + step (col 3) (col 43) := by
    simpa only [reverseStep _ _ e43_71, reverseStep _ _ e3_26] using squareStep _ _ _ _ e26_71 e43_71.symm e3_26.symm e3_43
  have s3_18 : (-step (col 12) (col 43)) + step (col 12) (col 91) = step (col 43) (col 76) + step (col 76) (col 91) := by
    simpa only [reverseStep _ _ e12_43] using squareStep _ _ _ _ e12_43.symm e12_91 e43_76 e76_91
  have s3_20 : (-step (col 52) (col 91)) + step (col 52) (col 93) = (-step (col 33) (col 91)) + step (col 33) (col 93) := by
    simpa only [reverseStep _ _ e52_91, reverseStep _ _ e33_91] using squareStep _ _ _ _ e52_91.symm e52_93 e33_91.symm e33_93
  have s4_1 : (-step (col 79) (col 80)) + step (col 79) (col 83) = (-step (col 54) (col 80)) + step (col 54) (col 83) := by
    simpa only [reverseStep _ _ e79_80, reverseStep _ _ e54_80] using squareStep _ _ _ _ e79_80.symm e79_83 e54_80.symm e54_83
  have s4_3 : (-step (col 56) (col 83)) + (-step (col 14) (col 56)) = step (col 83) (col 86) + (-step (col 14) (col 86)) := by
    simpa only [reverseStep _ _ e56_83, reverseStep _ _ e14_56, reverseStep _ _ e14_86] using squareStep _ _ _ _ e56_83.symm e14_56.symm e83_86 e14_86.symm
  have s4_5 : step (col 14) (col 63) + (-step (col 45) (col 63)) = step (col 14) (col 30) + step (col 30) (col 45) := by
    simpa only [reverseStep _ _ e45_63] using squareStep _ _ _ _ e14_63 e45_63.symm e14_30 e30_45
  have s4_7 : step (col 45) (col 78) + (-step (col 48) (col 78)) = step (col 45) (col 73) + (-step (col 48) (col 73)) := by
    simpa only [reverseStep _ _ e48_78, reverseStep _ _ e48_73] using squareStep _ _ _ _ e45_78 e48_78.symm e45_73 e48_73.symm
  have s4_9 : step (col 48) (col 59) + step (col 59) (col 69) = step (col 48) (col 67) + step (col 67) (col 69) := by
    exact squareStep _ _ _ _ e48_59 e59_69 e48_67 e67_69
  have s4_11 : step (col 69) (col 85) + (-step (col 21) (col 85)) = (-step (col 20) (col 69)) + step (col 20) (col 21) := by
    simpa only [reverseStep _ _ e21_85, reverseStep _ _ e20_69] using squareStep _ _ _ _ e69_85 e21_85.symm e20_69.symm e20_21
  have s4_13 : step (col 21) (col 38) + (-step (col 19) (col 38)) = step (col 21) (col 41) + (-step (col 19) (col 41)) := by
    simpa only [reverseStep _ _ e19_38, reverseStep _ _ e19_41] using squareStep _ _ _ _ e21_38 e19_38.symm e21_41 e19_41.symm
  have s4_15 : step (col 19) (col 26) + (-step (col 3) (col 26)) = (-step (col 18) (col 19)) + (-step (col 3) (col 18)) := by
    simpa only [reverseStep _ _ e3_26, reverseStep _ _ e18_19, reverseStep _ _ e3_18] using squareStep _ _ _ _ e19_26 e3_26.symm e18_19.symm e3_18.symm
  have s4_17 : step (col 3) (col 43) + step (col 43) (col 76) = step (col 3) (col 47) + step (col 47) (col 76) := by
    exact squareStep _ _ _ _ e3_43 e43_76 e3_47 e47_76
  have s4_19 : step (col 76) (col 91) + (-step (col 33) (col 91)) = (-step (col 28) (col 76)) + step (col 28) (col 33) := by
    simpa only [reverseStep _ _ e33_91, reverseStep _ _ e28_76] using squareStep _ _ _ _ e76_91 e33_91.symm e28_76.symm e28_33
  have s4_21 : step (col 33) (col 93) + (-step (col 80) (col 93)) = step (col 33) (col 39) + step (col 39) (col 80) := by
    simpa only [reverseStep _ _ e80_93] using squareStep _ _ _ _ e33_93 e80_93.symm e33_39 e39_80
  have s5_0 : step (col 39) (col 80) + (-step (col 54) (col 80)) = (-step (col 29) (col 39)) + step (col 29) (col 54) := by
    simpa only [reverseStep _ _ e54_80, reverseStep _ _ e29_39] using squareStep _ _ _ _ e39_80 e54_80.symm e29_39.symm e29_54
  have s5_2 : step (col 54) (col 83) + step (col 83) (col 86) = (-step (col 29) (col 54)) + step (col 29) (col 86) := by
    simpa only [reverseStep _ _ e29_54] using squareStep _ _ _ _ e54_83 e83_86 e29_54.symm e29_86
  have s5_4 : (-step (col 14) (col 86)) + step (col 14) (col 30) = (-step (col 29) (col 86)) + step (col 29) (col 30) := by
    simpa only [reverseStep _ _ e14_86, reverseStep _ _ e29_86] using squareStep _ _ _ _ e14_86.symm e14_30 e29_86.symm e29_30
  have s5_6 : step (col 30) (col 45) + step (col 45) (col 73) = (-step (col 29) (col 30)) + step (col 29) (col 73) := by
    simpa only [reverseStep _ _ e29_30] using squareStep _ _ _ _ e30_45 e45_73 e29_30.symm e29_73
  have s5_8 : (-step (col 48) (col 73)) + step (col 48) (col 67) = (-step (col 29) (col 73)) + step (col 29) (col 67) := by
    simpa only [reverseStep _ _ e48_73, reverseStep _ _ e29_73] using squareStep _ _ _ _ e48_73.symm e48_67 e29_73.symm e29_67
  have s5_10 : step (col 67) (col 69) + (-step (col 20) (col 69)) = (-step (col 29) (col 67)) + (-step (col 20) (col 29)) := by
    simpa only [reverseStep _ _ e20_69, reverseStep _ _ e29_67, reverseStep _ _ e20_29] using squareStep _ _ _ _ e67_69 e20_69.symm e29_67.symm e20_29.symm
  have s5_12 : step (col 20) (col 21) + step (col 21) (col 41) = step (col 20) (col 29) + step (col 29) (col 41) := by
    exact squareStep _ _ _ _ e20_21 e21_41 e20_29 e29_41
  have s5_14 : (-step (col 19) (col 41)) + (-step (col 18) (col 19)) = (-step (col 29) (col 41)) + (-step (col 18) (col 29)) := by
    simpa only [reverseStep _ _ e19_41, reverseStep _ _ e18_19, reverseStep _ _ e29_41, reverseStep _ _ e18_29] using squareStep _ _ _ _ e19_41.symm e18_19.symm e29_41.symm e18_29.symm
  have s5_16 : (-step (col 3) (col 18)) + step (col 3) (col 47) = step (col 18) (col 29) + step (col 29) (col 47) := by
    simpa only [reverseStep _ _ e3_18] using squareStep _ _ _ _ e3_18.symm e3_47 e18_29 e29_47
  have s5_18 : step (col 47) (col 76) + (-step (col 28) (col 76)) = (-step (col 29) (col 47)) + (-step (col 28) (col 29)) := by
    simpa only [reverseStep _ _ e28_76, reverseStep _ _ e29_47, reverseStep _ _ e28_29] using squareStep _ _ _ _ e47_76 e28_76.symm e29_47.symm e28_29.symm
  have s5_20 : step (col 28) (col 33) + step (col 33) (col 39) = step (col 28) (col 29) + step (col 29) (col 39) := by
    exact squareStep _ _ _ _ e28_33 e33_39 e28_29 e29_39
  have cancel : 2 * (step (col 0) (col 68) + (-step (col 66) (col 68)) + step (col 66) (col 82) + (-step (col 62) (col 82)) + (-step (col 57) (col 62)) + step (col 57) (col 77) + (-step (col 74) (col 77)) + (-step (col 6) (col 74)) + (-step (col 1) (col 6)) + step (col 1) (col 88) + (-step (col 0) (col 88))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s1_14 + s1_16 + s1_18 + s1_20 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s2_15 + s2_17 + s2_19 + s2_21 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12 + s3_14 + s3_16 + s3_18 + s3_20 + s4_1 + s4_3 + s4_5 + s4_7 + s4_9 + s4_11 + s4_13 + s4_15 + s4_17 + s4_19 + s4_21 + s5_0 + s5_2 + s5_4 + s5_6 + s5_8 + s5_10 + s5_12 + s5_14 + s5_16 + s5_18 + s5_20
  have odd0 := oddStep (col 0) (col 68)
  have odd1 := oddStep (col 66) (col 68)
  have odd2 := oddStep (col 66) (col 82)
  have odd3 := oddStep (col 62) (col 82)
  have odd4 := oddStep (col 57) (col 62)
  have odd5 := oddStep (col 57) (col 77)
  have odd6 := oddStep (col 74) (col 77)
  have odd7 := oddStep (col 6) (col 74)
  have odd8 := oddStep (col 1) (col 6)
  have odd9 := oddStep (col 1) (col 88)
  have odd10 := oddStep (col 0) (col 88)
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block11 (col : Nat → Fin 3)
    (e0_64 : col 0 ≠ col 64)
    (e0_68 : col 0 ≠ col 68)
    (e0_88 : col 0 ≠ col 88)
    (e0_89 : col 0 ≠ col 89)
    (e1_6 : col 1 ≠ col 6)
    (e1_53 : col 1 ≠ col 53)
    (e1_88 : col 1 ≠ col 88)
    (e1_89 : col 1 ≠ col 89)
    (e3_18 : col 3 ≠ col 18)
    (e3_26 : col 3 ≠ col 26)
    (e3_43 : col 3 ≠ col 43)
    (e3_47 : col 3 ≠ col 47)
    (e4_68 : col 4 ≠ col 68)
    (e4_79 : col 4 ≠ col 79)
    (e4_88 : col 4 ≠ col 88)
    (e4_93 : col 4 ≠ col 93)
    (e6_12 : col 6 ≠ col 12)
    (e6_52 : col 6 ≠ col 52)
    (e6_74 : col 6 ≠ col 74)
    (e7_11 : col 7 ≠ col 11)
    (e7_15 : col 7 ≠ col 15)
    (e7_32 : col 7 ≠ col 32)
    (e7_85 : col 7 ≠ col 85)
    (e8_31 : col 8 ≠ col 31)
    (e8_36 : col 8 ≠ col 36)
    (e8_49 : col 8 ≠ col 49)
    (e8_70 : col 8 ≠ col 70)
    (e9_13 : col 9 ≠ col 13)
    (e9_31 : col 9 ≠ col 31)
    (e9_50 : col 9 ≠ col 50)
    (e10_49 : col 10 ≠ col 49)
    (e10_70 : col 10 ≠ col 70)
    (e10_84 : col 10 ≠ col 84)
    (e10_90 : col 10 ≠ col 90)
    (e11_42 : col 11 ≠ col 42)
    (e11_72 : col 11 ≠ col 72)
    (e11_94 : col 11 ≠ col 94)
    (e12_43 : col 12 ≠ col 43)
    (e12_77 : col 12 ≠ col 77)
    (e12_91 : col 12 ≠ col 91)
    (e13_25 : col 13 ≠ col 25)
    (e13_72 : col 13 ≠ col 72)
    (e13_94 : col 13 ≠ col 94)
    (e14_30 : col 14 ≠ col 30)
    (e14_56 : col 14 ≠ col 56)
    (e14_63 : col 14 ≠ col 63)
    (e14_86 : col 14 ≠ col 86)
    (e15_35 : col 15 ≠ col 35)
    (e15_75 : col 15 ≠ col 75)
    (e15_94 : col 15 ≠ col 94)
    (e18_19 : col 18 ≠ col 19)
    (e18_29 : col 18 ≠ col 29)
    (e19_26 : col 19 ≠ col 26)
    (e19_38 : col 19 ≠ col 38)
    (e19_41 : col 19 ≠ col 41)
    (e20_21 : col 20 ≠ col 21)
    (e20_29 : col 20 ≠ col 29)
    (e20_69 : col 20 ≠ col 69)
    (e21_38 : col 21 ≠ col 38)
    (e21_41 : col 21 ≠ col 41)
    (e21_85 : col 21 ≠ col 85)
    (e22_56 : col 22 ≠ col 56)
    (e22_68 : col 22 ≠ col 68)
    (e22_79 : col 22 ≠ col 79)
    (e22_82 : col 22 ≠ col 82)
    (e24_26 : col 24 ≠ col 26)
    (e24_38 : col 24 ≠ col 38)
    (e24_62 : col 24 ≠ col 62)
    (e24_66 : col 24 ≠ col 66)
    (e25_31 : col 25 ≠ col 31)
    (e25_34 : col 25 ≠ col 34)
    (e25_70 : col 25 ≠ col 70)
    (e26_71 : col 26 ≠ col 71)
    (e27_34 : col 27 ≠ col 34)
    (e27_51 : col 27 ≠ col 51)
    (e27_70 : col 27 ≠ col 70)
    (e27_90 : col 27 ≠ col 90)
    (e28_29 : col 28 ≠ col 29)
    (e28_33 : col 28 ≠ col 33)
    (e28_76 : col 28 ≠ col 76)
    (e29_30 : col 29 ≠ col 30)
    (e29_39 : col 29 ≠ col 39)
    (e29_41 : col 29 ≠ col 41)
    (e29_47 : col 29 ≠ col 47)
    (e29_54 : col 29 ≠ col 54)
    (e29_67 : col 29 ≠ col 67)
    (e29_73 : col 29 ≠ col 73)
    (e29_86 : col 29 ≠ col 86)
    (e30_45 : col 30 ≠ col 45)
    (e31_46 : col 31 ≠ col 46)
    (e32_42 : col 32 ≠ col 42)
    (e32_49 : col 32 ≠ col 49)
    (e32_84 : col 32 ≠ col 84)
    (e33_39 : col 33 ≠ col 39)
    (e33_91 : col 33 ≠ col 91)
    (e33_93 : col 33 ≠ col 93)
    (e34_35 : col 34 ≠ col 35)
    (e34_94 : col 34 ≠ col 94)
    (e35_51 : col 35 ≠ col 51)
    (e35_61 : col 35 ≠ col 61)
    (e36_46 : col 36 ≠ col 46)
    (e36_55 : col 36 ≠ col 55)
    (e36_85 : col 36 ≠ col 85)
    (e38_64 : col 38 ≠ col 64)
    (e39_80 : col 39 ≠ col 80)
    (e40_56 : col 40 ≠ col 56)
    (e40_57 : col 40 ≠ col 57)
    (e40_63 : col 40 ≠ col 63)
    (e40_82 : col 40 ≠ col 82)
    (e42_50 : col 42 ≠ col 50)
    (e43_71 : col 43 ≠ col 71)
    (e43_76 : col 43 ≠ col 76)
    (e45_63 : col 45 ≠ col 63)
    (e45_73 : col 45 ≠ col 73)
    (e45_78 : col 45 ≠ col 78)
    (e46_50 : col 46 ≠ col 50)
    (e47_76 : col 47 ≠ col 76)
    (e48_59 : col 48 ≠ col 59)
    (e48_67 : col 48 ≠ col 67)
    (e48_73 : col 48 ≠ col 73)
    (e48_78 : col 48 ≠ col 78)
    (e49_89 : col 49 ≠ col 89)
    (e50_51 : col 50 ≠ col 51)
    (e50_55 : col 50 ≠ col 55)
    (e50_61 : col 50 ≠ col 61)
    (e50_72 : col 50 ≠ col 72)
    (e50_84 : col 50 ≠ col 84)
    (e50_90 : col 50 ≠ col 90)
    (e52_88 : col 52 ≠ col 88)
    (e52_91 : col 52 ≠ col 91)
    (e52_93 : col 52 ≠ col 93)
    (e53_59 : col 53 ≠ col 59)
    (e53_74 : col 53 ≠ col 74)
    (e53_78 : col 53 ≠ col 78)
    (e54_80 : col 54 ≠ col 80)
    (e54_83 : col 54 ≠ col 83)
    (e55_75 : col 55 ≠ col 75)
    (e56_83 : col 56 ≠ col 83)
    (e57_58 : col 57 ≠ col 58)
    (e57_62 : col 57 ≠ col 62)
    (e57_77 : col 57 ≠ col 77)
    (e58_63 : col 58 ≠ col 63)
    (e58_74 : col 58 ≠ col 74)
    (e58_78 : col 58 ≠ col 78)
    (e59_69 : col 59 ≠ col 69)
    (e59_89 : col 59 ≠ col 89)
    (e61_75 : col 61 ≠ col 75)
    (e62_71 : col 62 ≠ col 71)
    (e62_82 : col 62 ≠ col 82)
    (e64_66 : col 64 ≠ col 66)
    (e64_85 : col 64 ≠ col 85)
    (e66_68 : col 66 ≠ col 68)
    (e66_82 : col 66 ≠ col 82)
    (e67_69 : col 67 ≠ col 69)
    (e69_85 : col 69 ≠ col 85)
    (e71_77 : col 71 ≠ col 77)
    (e74_77 : col 74 ≠ col 77)
    (e75_85 : col 75 ≠ col 85)
    (e76_91 : col 76 ≠ col 91)
    (e79_80 : col 79 ≠ col 80)
    (e79_83 : col 79 ≠ col 83)
    (e80_93 : col 80 ≠ col 93)
    (e83_86 : col 83 ≠ col 86)
    : False := by
  have eq49 : col 49 = col 85 := by
    by_contra e49_85
    exact block110 col e7_11 e7_15 e7_32 e7_85 e8_31 e8_36 e8_49 e8_70 e9_13 e9_31 e9_50 e10_49 e10_70 e10_84 e10_90 e11_42 e11_72 e11_94 e13_25 e13_72 e13_94 e15_35 e15_75 e15_94 e25_31 e25_34 e25_70 e27_34 e27_51 e27_70 e27_90 e31_46 e32_42 e32_49 e32_84 e34_35 e34_94 e35_51 e35_61 e36_46 e36_55 e36_85 e42_50 e46_50 e49_85 e50_51 e50_55 e50_61 e50_72 e50_84 e50_90 e55_75 e61_75 e75_85
  have eq89 : col 85 = col 89 := by
    by_contra e85_89
    exact block111 col e0_64 e0_68 e0_88 e0_89 e1_6 e1_53 e1_88 e1_89 e3_18 e3_26 e3_43 e3_47 e4_68 e4_79 e4_88 e4_93 e6_12 e6_52 e6_74 e12_43 e12_77 e12_91 e14_30 e14_56 e14_63 e14_86 e18_19 e18_29 e19_26 e19_38 e19_41 e20_21 e20_29 e20_69 e21_38 e21_41 e21_85 e22_56 e22_68 e22_79 e22_82 e24_26 e24_38 e24_62 e24_66 e26_71 e28_29 e28_33 e28_76 e29_30 e29_39 e29_41 e29_47 e29_54 e29_67 e29_73 e29_86 e30_45 e33_39 e33_91 e33_93 e38_64 e39_80 e40_56 e40_57 e40_63 e40_82 e43_71 e43_76 e45_63 e45_73 e45_78 e47_76 e48_59 e48_67 e48_73 e48_78 e52_88 e52_91 e52_93 e53_59 e53_74 e53_78 e54_80 e54_83 e56_83 e57_58 e57_62 e57_77 e58_63 e58_74 e58_78 e59_69 e59_89 e62_71 e62_82 e64_66 e64_85 e66_68 e66_82 e67_69 e69_85 e71_77 e74_77 e76_91 e79_80 e79_83 e80_93 e83_86 e85_89
  exact e49_89 (eq49.trans eq89)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block1 (col : Nat → Fin 3)
    (e0_64 : col 0 ≠ col 64)
    (e0_68 : col 0 ≠ col 68)
    (e0_88 : col 0 ≠ col 88)
    (e0_89 : col 0 ≠ col 89)
    (e1_6 : col 1 ≠ col 6)
    (e1_53 : col 1 ≠ col 53)
    (e1_88 : col 1 ≠ col 88)
    (e1_89 : col 1 ≠ col 89)
    (e2_5 : col 2 ≠ col 5)
    (e2_37 : col 2 ≠ col 37)
    (e2_65 : col 2 ≠ col 65)
    (e2_92 : col 2 ≠ col 92)
    (e3_18 : col 3 ≠ col 18)
    (e3_26 : col 3 ≠ col 26)
    (e3_43 : col 3 ≠ col 43)
    (e3_47 : col 3 ≠ col 47)
    (e4_68 : col 4 ≠ col 68)
    (e4_79 : col 4 ≠ col 79)
    (e4_88 : col 4 ≠ col 88)
    (e4_93 : col 4 ≠ col 93)
    (e5_16 : col 5 ≠ col 16)
    (e5_17 : col 5 ≠ col 17)
    (e5_22 : col 5 ≠ col 22)
    (e6_12 : col 6 ≠ col 12)
    (e6_52 : col 6 ≠ col 52)
    (e6_74 : col 6 ≠ col 74)
    (e7_11 : col 7 ≠ col 11)
    (e7_15 : col 7 ≠ col 15)
    (e7_32 : col 7 ≠ col 32)
    (e7_85 : col 7 ≠ col 85)
    (e8_31 : col 8 ≠ col 31)
    (e8_36 : col 8 ≠ col 36)
    (e8_49 : col 8 ≠ col 49)
    (e8_70 : col 8 ≠ col 70)
    (e9_13 : col 9 ≠ col 13)
    (e9_31 : col 9 ≠ col 31)
    (e9_50 : col 9 ≠ col 50)
    (e10_49 : col 10 ≠ col 49)
    (e10_70 : col 10 ≠ col 70)
    (e10_84 : col 10 ≠ col 84)
    (e10_90 : col 10 ≠ col 90)
    (e11_42 : col 11 ≠ col 42)
    (e11_72 : col 11 ≠ col 72)
    (e11_94 : col 11 ≠ col 94)
    (e12_43 : col 12 ≠ col 43)
    (e12_77 : col 12 ≠ col 77)
    (e12_91 : col 12 ≠ col 91)
    (e13_25 : col 13 ≠ col 25)
    (e13_72 : col 13 ≠ col 72)
    (e13_94 : col 13 ≠ col 94)
    (e14_30 : col 14 ≠ col 30)
    (e14_56 : col 14 ≠ col 56)
    (e14_63 : col 14 ≠ col 63)
    (e14_86 : col 14 ≠ col 86)
    (e15_35 : col 15 ≠ col 35)
    (e15_75 : col 15 ≠ col 75)
    (e15_94 : col 15 ≠ col 94)
    (e16_23 : col 16 ≠ col 23)
    (e16_81 : col 16 ≠ col 81)
    (e16_87 : col 16 ≠ col 87)
    (e17_44 : col 17 ≠ col 44)
    (e17_81 : col 17 ≠ col 81)
    (e17_92 : col 17 ≠ col 92)
    (e18_19 : col 18 ≠ col 19)
    (e18_29 : col 18 ≠ col 29)
    (e19_26 : col 19 ≠ col 26)
    (e19_38 : col 19 ≠ col 38)
    (e19_41 : col 19 ≠ col 41)
    (e20_21 : col 20 ≠ col 21)
    (e20_29 : col 20 ≠ col 29)
    (e20_69 : col 20 ≠ col 69)
    (e21_38 : col 21 ≠ col 38)
    (e21_41 : col 21 ≠ col 41)
    (e21_85 : col 21 ≠ col 85)
    (e22_23 : col 22 ≠ col 23)
    (e22_56 : col 22 ≠ col 56)
    (e22_60 : col 22 ≠ col 60)
    (e22_68 : col 22 ≠ col 68)
    (e22_82 : col 22 ≠ col 82)
    (e23_37 : col 23 ≠ col 37)
    (e23_92 : col 23 ≠ col 92)
    (e24_26 : col 24 ≠ col 26)
    (e24_38 : col 24 ≠ col 38)
    (e24_62 : col 24 ≠ col 62)
    (e24_66 : col 24 ≠ col 66)
    (e25_31 : col 25 ≠ col 31)
    (e25_34 : col 25 ≠ col 34)
    (e25_70 : col 25 ≠ col 70)
    (e26_71 : col 26 ≠ col 71)
    (e27_34 : col 27 ≠ col 34)
    (e27_51 : col 27 ≠ col 51)
    (e27_70 : col 27 ≠ col 70)
    (e27_90 : col 27 ≠ col 90)
    (e28_29 : col 28 ≠ col 29)
    (e28_33 : col 28 ≠ col 33)
    (e28_76 : col 28 ≠ col 76)
    (e29_30 : col 29 ≠ col 30)
    (e29_39 : col 29 ≠ col 39)
    (e29_41 : col 29 ≠ col 41)
    (e29_47 : col 29 ≠ col 47)
    (e29_54 : col 29 ≠ col 54)
    (e29_67 : col 29 ≠ col 67)
    (e29_73 : col 29 ≠ col 73)
    (e29_86 : col 29 ≠ col 86)
    (e30_45 : col 30 ≠ col 45)
    (e31_46 : col 31 ≠ col 46)
    (e32_42 : col 32 ≠ col 42)
    (e32_49 : col 32 ≠ col 49)
    (e32_84 : col 32 ≠ col 84)
    (e33_39 : col 33 ≠ col 39)
    (e33_91 : col 33 ≠ col 91)
    (e33_93 : col 33 ≠ col 93)
    (e34_35 : col 34 ≠ col 35)
    (e34_94 : col 34 ≠ col 94)
    (e35_51 : col 35 ≠ col 51)
    (e35_61 : col 35 ≠ col 61)
    (e36_46 : col 36 ≠ col 46)
    (e36_55 : col 36 ≠ col 55)
    (e36_85 : col 36 ≠ col 85)
    (e37_44 : col 37 ≠ col 44)
    (e37_60 : col 37 ≠ col 60)
    (e38_64 : col 38 ≠ col 64)
    (e39_80 : col 39 ≠ col 80)
    (e40_56 : col 40 ≠ col 56)
    (e40_57 : col 40 ≠ col 57)
    (e40_63 : col 40 ≠ col 63)
    (e40_82 : col 40 ≠ col 82)
    (e42_50 : col 42 ≠ col 50)
    (e43_71 : col 43 ≠ col 71)
    (e43_76 : col 43 ≠ col 76)
    (e44_65 : col 44 ≠ col 65)
    (e44_87 : col 44 ≠ col 87)
    (e45_63 : col 45 ≠ col 63)
    (e45_73 : col 45 ≠ col 73)
    (e45_78 : col 45 ≠ col 78)
    (e46_50 : col 46 ≠ col 50)
    (e47_76 : col 47 ≠ col 76)
    (e48_59 : col 48 ≠ col 59)
    (e48_67 : col 48 ≠ col 67)
    (e48_73 : col 48 ≠ col 73)
    (e48_78 : col 48 ≠ col 78)
    (e49_89 : col 49 ≠ col 89)
    (e50_51 : col 50 ≠ col 51)
    (e50_55 : col 50 ≠ col 55)
    (e50_61 : col 50 ≠ col 61)
    (e50_72 : col 50 ≠ col 72)
    (e50_84 : col 50 ≠ col 84)
    (e50_90 : col 50 ≠ col 90)
    (e52_88 : col 52 ≠ col 88)
    (e52_91 : col 52 ≠ col 91)
    (e52_93 : col 52 ≠ col 93)
    (e53_59 : col 53 ≠ col 59)
    (e53_74 : col 53 ≠ col 74)
    (e53_78 : col 53 ≠ col 78)
    (e54_80 : col 54 ≠ col 80)
    (e54_83 : col 54 ≠ col 83)
    (e55_75 : col 55 ≠ col 75)
    (e56_83 : col 56 ≠ col 83)
    (e57_58 : col 57 ≠ col 58)
    (e57_62 : col 57 ≠ col 62)
    (e57_77 : col 57 ≠ col 77)
    (e58_63 : col 58 ≠ col 63)
    (e58_74 : col 58 ≠ col 74)
    (e58_78 : col 58 ≠ col 78)
    (e59_69 : col 59 ≠ col 69)
    (e59_89 : col 59 ≠ col 89)
    (e60_81 : col 60 ≠ col 81)
    (e60_87 : col 60 ≠ col 87)
    (e61_75 : col 61 ≠ col 75)
    (e62_71 : col 62 ≠ col 71)
    (e62_82 : col 62 ≠ col 82)
    (e64_66 : col 64 ≠ col 66)
    (e64_85 : col 64 ≠ col 85)
    (e65_79 : col 65 ≠ col 79)
    (e65_81 : col 65 ≠ col 81)
    (e66_68 : col 66 ≠ col 68)
    (e66_82 : col 66 ≠ col 82)
    (e67_69 : col 67 ≠ col 69)
    (e69_85 : col 69 ≠ col 85)
    (e71_77 : col 71 ≠ col 77)
    (e74_77 : col 74 ≠ col 77)
    (e75_85 : col 75 ≠ col 85)
    (e76_91 : col 76 ≠ col 91)
    (e79_80 : col 79 ≠ col 80)
    (e79_83 : col 79 ≠ col 83)
    (e80_93 : col 80 ≠ col 93)
    (e83_86 : col 83 ≠ col 86)
    (e87_92 : col 87 ≠ col 92)
    : False := by
  have eq65 : col 22 = col 65 := by
    by_contra e22_65
    exact block10 col e2_5 e2_37 e2_65 e2_92 e5_16 e5_17 e5_22 e16_23 e16_81 e16_87 e17_44 e17_81 e17_92 e22_23 e22_60 e22_65 e23_37 e23_92 e37_44 e37_60 e44_65 e44_87 e60_81 e60_87 e65_81 e87_92
  have eq79 : col 22 = col 79 := by
    by_contra e22_79
    exact block11 col e0_64 e0_68 e0_88 e0_89 e1_6 e1_53 e1_88 e1_89 e3_18 e3_26 e3_43 e3_47 e4_68 e4_79 e4_88 e4_93 e6_12 e6_52 e6_74 e7_11 e7_15 e7_32 e7_85 e8_31 e8_36 e8_49 e8_70 e9_13 e9_31 e9_50 e10_49 e10_70 e10_84 e10_90 e11_42 e11_72 e11_94 e12_43 e12_77 e12_91 e13_25 e13_72 e13_94 e14_30 e14_56 e14_63 e14_86 e15_35 e15_75 e15_94 e18_19 e18_29 e19_26 e19_38 e19_41 e20_21 e20_29 e20_69 e21_38 e21_41 e21_85 e22_56 e22_68 e22_79 e22_82 e24_26 e24_38 e24_62 e24_66 e25_31 e25_34 e25_70 e26_71 e27_34 e27_51 e27_70 e27_90 e28_29 e28_33 e28_76 e29_30 e29_39 e29_41 e29_47 e29_54 e29_67 e29_73 e29_86 e30_45 e31_46 e32_42 e32_49 e32_84 e33_39 e33_91 e33_93 e34_35 e34_94 e35_51 e35_61 e36_46 e36_55 e36_85 e38_64 e39_80 e40_56 e40_57 e40_63 e40_82 e42_50 e43_71 e43_76 e45_63 e45_73 e45_78 e46_50 e47_76 e48_59 e48_67 e48_73 e48_78 e49_89 e50_51 e50_55 e50_61 e50_72 e50_84 e50_90 e52_88 e52_91 e52_93 e53_59 e53_74 e53_78 e54_80 e54_83 e55_75 e56_83 e57_58 e57_62 e57_77 e58_63 e58_74 e58_78 e59_69 e59_89 e61_75 e62_71 e62_82 e64_66 e64_85 e66_68 e66_82 e67_69 e69_85 e71_77 e74_77 e75_85 e76_91 e79_80 e79_83 e80_93 e83_86
  exact e65_79 (eq65.symm.trans eq79)

end PEqualNP.Outside.L_lib_28030_aux

open PEqualNP.Outside.L_lib_28030_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_28030 : (
∀ (E : List (ℕ × ℕ)),
  E = [(0, 64), (0, 68), (0, 88), (0, 89), (1, 6), (1, 53), (1, 88), (1, 89), (2, 5), (2, 37), (2, 65), (2, 92), (3, 18), (3, 26), (3, 43), (3, 47), (4, 68), (4, 79), (4, 88), (4, 93), (5, 16), (5, 17), (5, 22), (6, 12), (6, 52), (6, 74), (7, 11), (7, 15), (7, 32), (7, 85), (8, 31), (8, 36), (8, 49), (8, 70), (9, 13), (9, 31), (9, 50), (10, 49), (10, 70), (10, 84), (10, 90), (11, 42), (11, 72), (11, 94), (12, 43), (12, 77), (12, 91), (13, 25), (13, 72), (13, 94), (14, 30), (14, 56), (14, 63), (14, 86), (15, 35), (15, 75), (15, 94), (16, 23), (16, 81), (16, 87), (17, 44), (17, 81), (17, 92), (18, 19), (18, 29), (19, 26), (19, 38), (19, 41), (20, 21), (20, 29), (20, 69), (21, 38), (21, 41), (21, 85), (22, 23), (22, 56), (22, 60), (22, 68), (22, 82), (23, 37), (23, 92), (24, 26), (24, 38), (24, 62), (24, 66), (25, 31), (25, 34), (25, 70), (26, 71), (27, 34), (27, 51), (27, 70), (27, 90), (28, 29), (28, 33), (28, 76), (29, 30), (29, 39), (29, 41), (29, 47), (29, 54), (29, 67), (29, 73), (29, 86), (30, 45), (31, 46), (32, 42), (32, 49), (32, 84), (33, 39), (33, 91), (33, 93), (34, 35), (34, 94), (35, 51), (35, 61), (36, 46), (36, 55), (36, 85), (37, 44), (37, 60), (38, 64), (39, 80), (40, 56), (40, 57), (40, 63), (40, 82), (42, 50), (43, 71), (43, 76), (44, 65), (44, 87), (45, 63), (45, 73), (45, 78), (46, 50), (47, 76), (48, 59), (48, 67), (48, 73), (48, 78), (49, 89), (50, 51), (50, 55), (50, 61), (50, 72), (50, 84), (50, 90), (52, 88), (52, 91), (52, 93), (53, 59), (53, 74), (53, 78), (54, 80), (54, 83), (55, 75), (56, 83), (57, 58), (57, 62), (57, 77), (58, 63), (58, 74), (58, 78), (59, 69), (59, 89), (60, 81), (60, 87), (61, 75), (62, 71), (62, 82), (64, 66), (64, 85), (65, 79), (65, 81), (66, 68), (66, 82), (67, 69), (69, 85), (71, 77), (74, 77), (75, 85), (76, 91), (79, 80), (79, 83), (80, 93), (83, 86), (87, 92)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
) := by
  rintro E rfl ⟨col, proper⟩
  apply block1 col
  · exact proper (0, 64) (by decide +kernel)
  · exact proper (0, 68) (by decide +kernel)
  · exact proper (0, 88) (by decide +kernel)
  · exact proper (0, 89) (by decide +kernel)
  · exact proper (1, 6) (by decide +kernel)
  · exact proper (1, 53) (by decide +kernel)
  · exact proper (1, 88) (by decide +kernel)
  · exact proper (1, 89) (by decide +kernel)
  · exact proper (2, 5) (by decide +kernel)
  · exact proper (2, 37) (by decide +kernel)
  · exact proper (2, 65) (by decide +kernel)
  · exact proper (2, 92) (by decide +kernel)
  · exact proper (3, 18) (by decide +kernel)
  · exact proper (3, 26) (by decide +kernel)
  · exact proper (3, 43) (by decide +kernel)
  · exact proper (3, 47) (by decide +kernel)
  · exact proper (4, 68) (by decide +kernel)
  · exact proper (4, 79) (by decide +kernel)
  · exact proper (4, 88) (by decide +kernel)
  · exact proper (4, 93) (by decide +kernel)
  · exact proper (5, 16) (by decide +kernel)
  · exact proper (5, 17) (by decide +kernel)
  · exact proper (5, 22) (by decide +kernel)
  · exact proper (6, 12) (by decide +kernel)
  · exact proper (6, 52) (by decide +kernel)
  · exact proper (6, 74) (by decide +kernel)
  · exact proper (7, 11) (by decide +kernel)
  · exact proper (7, 15) (by decide +kernel)
  · exact proper (7, 32) (by decide +kernel)
  · exact proper (7, 85) (by decide +kernel)
  · exact proper (8, 31) (by decide +kernel)
  · exact proper (8, 36) (by decide +kernel)
  · exact proper (8, 49) (by decide +kernel)
  · exact proper (8, 70) (by decide +kernel)
  · exact proper (9, 13) (by decide +kernel)
  · exact proper (9, 31) (by decide +kernel)
  · exact proper (9, 50) (by decide +kernel)
  · exact proper (10, 49) (by decide +kernel)
  · exact proper (10, 70) (by decide +kernel)
  · exact proper (10, 84) (by decide +kernel)
  · exact proper (10, 90) (by decide +kernel)
  · exact proper (11, 42) (by decide +kernel)
  · exact proper (11, 72) (by decide +kernel)
  · exact proper (11, 94) (by decide +kernel)
  · exact proper (12, 43) (by decide +kernel)
  · exact proper (12, 77) (by decide +kernel)
  · exact proper (12, 91) (by decide +kernel)
  · exact proper (13, 25) (by decide +kernel)
  · exact proper (13, 72) (by decide +kernel)
  · exact proper (13, 94) (by decide +kernel)
  · exact proper (14, 30) (by decide +kernel)
  · exact proper (14, 56) (by decide +kernel)
  · exact proper (14, 63) (by decide +kernel)
  · exact proper (14, 86) (by decide +kernel)
  · exact proper (15, 35) (by decide +kernel)
  · exact proper (15, 75) (by decide +kernel)
  · exact proper (15, 94) (by decide +kernel)
  · exact proper (16, 23) (by decide +kernel)
  · exact proper (16, 81) (by decide +kernel)
  · exact proper (16, 87) (by decide +kernel)
  · exact proper (17, 44) (by decide +kernel)
  · exact proper (17, 81) (by decide +kernel)
  · exact proper (17, 92) (by decide +kernel)
  · exact proper (18, 19) (by decide +kernel)
  · exact proper (18, 29) (by decide +kernel)
  · exact proper (19, 26) (by decide +kernel)
  · exact proper (19, 38) (by decide +kernel)
  · exact proper (19, 41) (by decide +kernel)
  · exact proper (20, 21) (by decide +kernel)
  · exact proper (20, 29) (by decide +kernel)
  · exact proper (20, 69) (by decide +kernel)
  · exact proper (21, 38) (by decide +kernel)
  · exact proper (21, 41) (by decide +kernel)
  · exact proper (21, 85) (by decide +kernel)
  · exact proper (22, 23) (by decide +kernel)
  · exact proper (22, 56) (by decide +kernel)
  · exact proper (22, 60) (by decide +kernel)
  · exact proper (22, 68) (by decide +kernel)
  · exact proper (22, 82) (by decide +kernel)
  · exact proper (23, 37) (by decide +kernel)
  · exact proper (23, 92) (by decide +kernel)
  · exact proper (24, 26) (by decide +kernel)
  · exact proper (24, 38) (by decide +kernel)
  · exact proper (24, 62) (by decide +kernel)
  · exact proper (24, 66) (by decide +kernel)
  · exact proper (25, 31) (by decide +kernel)
  · exact proper (25, 34) (by decide +kernel)
  · exact proper (25, 70) (by decide +kernel)
  · exact proper (26, 71) (by decide +kernel)
  · exact proper (27, 34) (by decide +kernel)
  · exact proper (27, 51) (by decide +kernel)
  · exact proper (27, 70) (by decide +kernel)
  · exact proper (27, 90) (by decide +kernel)
  · exact proper (28, 29) (by decide +kernel)
  · exact proper (28, 33) (by decide +kernel)
  · exact proper (28, 76) (by decide +kernel)
  · exact proper (29, 30) (by decide +kernel)
  · exact proper (29, 39) (by decide +kernel)
  · exact proper (29, 41) (by decide +kernel)
  · exact proper (29, 47) (by decide +kernel)
  · exact proper (29, 54) (by decide +kernel)
  · exact proper (29, 67) (by decide +kernel)
  · exact proper (29, 73) (by decide +kernel)
  · exact proper (29, 86) (by decide +kernel)
  · exact proper (30, 45) (by decide +kernel)
  · exact proper (31, 46) (by decide +kernel)
  · exact proper (32, 42) (by decide +kernel)
  · exact proper (32, 49) (by decide +kernel)
  · exact proper (32, 84) (by decide +kernel)
  · exact proper (33, 39) (by decide +kernel)
  · exact proper (33, 91) (by decide +kernel)
  · exact proper (33, 93) (by decide +kernel)
  · exact proper (34, 35) (by decide +kernel)
  · exact proper (34, 94) (by decide +kernel)
  · exact proper (35, 51) (by decide +kernel)
  · exact proper (35, 61) (by decide +kernel)
  · exact proper (36, 46) (by decide +kernel)
  · exact proper (36, 55) (by decide +kernel)
  · exact proper (36, 85) (by decide +kernel)
  · exact proper (37, 44) (by decide +kernel)
  · exact proper (37, 60) (by decide +kernel)
  · exact proper (38, 64) (by decide +kernel)
  · exact proper (39, 80) (by decide +kernel)
  · exact proper (40, 56) (by decide +kernel)
  · exact proper (40, 57) (by decide +kernel)
  · exact proper (40, 63) (by decide +kernel)
  · exact proper (40, 82) (by decide +kernel)
  · exact proper (42, 50) (by decide +kernel)
  · exact proper (43, 71) (by decide +kernel)
  · exact proper (43, 76) (by decide +kernel)
  · exact proper (44, 65) (by decide +kernel)
  · exact proper (44, 87) (by decide +kernel)
  · exact proper (45, 63) (by decide +kernel)
  · exact proper (45, 73) (by decide +kernel)
  · exact proper (45, 78) (by decide +kernel)
  · exact proper (46, 50) (by decide +kernel)
  · exact proper (47, 76) (by decide +kernel)
  · exact proper (48, 59) (by decide +kernel)
  · exact proper (48, 67) (by decide +kernel)
  · exact proper (48, 73) (by decide +kernel)
  · exact proper (48, 78) (by decide +kernel)
  · exact proper (49, 89) (by decide +kernel)
  · exact proper (50, 51) (by decide +kernel)
  · exact proper (50, 55) (by decide +kernel)
  · exact proper (50, 61) (by decide +kernel)
  · exact proper (50, 72) (by decide +kernel)
  · exact proper (50, 84) (by decide +kernel)
  · exact proper (50, 90) (by decide +kernel)
  · exact proper (52, 88) (by decide +kernel)
  · exact proper (52, 91) (by decide +kernel)
  · exact proper (52, 93) (by decide +kernel)
  · exact proper (53, 59) (by decide +kernel)
  · exact proper (53, 74) (by decide +kernel)
  · exact proper (53, 78) (by decide +kernel)
  · exact proper (54, 80) (by decide +kernel)
  · exact proper (54, 83) (by decide +kernel)
  · exact proper (55, 75) (by decide +kernel)
  · exact proper (56, 83) (by decide +kernel)
  · exact proper (57, 58) (by decide +kernel)
  · exact proper (57, 62) (by decide +kernel)
  · exact proper (57, 77) (by decide +kernel)
  · exact proper (58, 63) (by decide +kernel)
  · exact proper (58, 74) (by decide +kernel)
  · exact proper (58, 78) (by decide +kernel)
  · exact proper (59, 69) (by decide +kernel)
  · exact proper (59, 89) (by decide +kernel)
  · exact proper (60, 81) (by decide +kernel)
  · exact proper (60, 87) (by decide +kernel)
  · exact proper (61, 75) (by decide +kernel)
  · exact proper (62, 71) (by decide +kernel)
  · exact proper (62, 82) (by decide +kernel)
  · exact proper (64, 66) (by decide +kernel)
  · exact proper (64, 85) (by decide +kernel)
  · exact proper (65, 79) (by decide +kernel)
  · exact proper (65, 81) (by decide +kernel)
  · exact proper (66, 68) (by decide +kernel)
  · exact proper (66, 82) (by decide +kernel)
  · exact proper (67, 69) (by decide +kernel)
  · exact proper (69, 85) (by decide +kernel)
  · exact proper (71, 77) (by decide +kernel)
  · exact proper (74, 77) (by decide +kernel)
  · exact proper (75, 85) (by decide +kernel)
  · exact proper (76, 91) (by decide +kernel)
  · exact proper (79, 80) (by decide +kernel)
  · exact proper (79, 83) (by decide +kernel)
  · exact proper (80, 93) (by decide +kernel)
  · exact proper (83, 86) (by decide +kernel)
  · exact proper (87, 92) (by decide +kernel)
