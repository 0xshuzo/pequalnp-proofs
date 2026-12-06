import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_27797_aux

def relabel (a b x : Fin 3) : Fin 3 := if x = a then 0 else if x = b then 1 else 2

theorem separates : ∀ a b : Fin 3, a ≠ b → ∀ x y : Fin 3, x ≠ y → relabel a b x ≠ relabel a b y := by
  decide +kernel

theorem hasColor : ∀ v : Fin 3, v ≠ 0 → v ≠ 1 → v ≠ 2 → False := by
  decide +kernel

end PEqualNP.Outside.L_lib_27797_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Outside.L_lib_27797 : (
∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 22), (0, 25), (1, 20), (1, 33), (1, 47), (1, 49), (2, 4), (2, 18), (2, 38), (3, 27), (3, 45), (3, 48), (4, 15), (4, 32), (4, 33), (4, 43), (5, 22), (5, 32), (5, 43), (6, 10), (6, 16), (6, 42), (6, 47), (7, 8), (7, 16), (7, 21), (7, 34), (7, 35), (8, 11), (8, 30), (8, 40), (9, 27), (9, 35), (9, 45), (10, 25), (10, 36), (10, 38), (10, 39), (11, 16), (11, 29), (11, 31), (11, 42), (12, 18), (12, 21), (12, 31), (12, 42), (12, 46), (12, 51), (13, 15), (13, 29), (13, 33), (13, 34), (13, 49), (14, 15), (14, 29), (14, 37), (14, 44), (15, 46), (16, 36), (17, 22), (17, 23), (17, 32), (18, 28), (18, 45), (18, 48), (19, 34), (19, 45), (19, 50), (20, 25), (20, 26), (20, 36), (20, 44), (21, 25), (22, 37), (22, 41), (22, 45), (22, 49), (22, 50), (23, 26), (23, 37), (23, 44), (24, 34), (24, 35), (24, 45), (25, 41), (25, 46), (26, 32), (26, 33), (27, 30), (27, 47), (28, 29), (28, 31), (28, 38), (28, 51), (30, 35), (30, 39), (31, 40), (34, 36), (36, 41), (36, 50), (38, 40), (38, 50), (39, 40), (39, 47), (41, 43), (42, 48), (43, 46), (44, 46), (45, 51), (47, 48)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
) := by
  intro E hE colored
  subst E
  obtain ⟨original, edgesRespect⟩ := colored
  have anchors : original 22 ≠ original 45 := edgesRespect (22,45) (by decide +kernel)
  let col := fun v => PEqualNP.Outside.L_lib_27797_aux.relabel (original 22) (original 45) (original v)
  have edge0 : col 0 ≠ col 1 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (0, 1) (by decide +kernel))
  have edge1 : col 0 ≠ col 22 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (0, 22) (by decide +kernel))
  have edge2 : col 0 ≠ col 25 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (0, 25) (by decide +kernel))
  have edge3 : col 1 ≠ col 20 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (1, 20) (by decide +kernel))
  have edge4 : col 1 ≠ col 33 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (1, 33) (by decide +kernel))
  have edge5 : col 1 ≠ col 47 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (1, 47) (by decide +kernel))
  have edge6 : col 1 ≠ col 49 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (1, 49) (by decide +kernel))
  have edge7 : col 2 ≠ col 4 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (2, 4) (by decide +kernel))
  have edge8 : col 2 ≠ col 18 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (2, 18) (by decide +kernel))
  have edge9 : col 2 ≠ col 38 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (2, 38) (by decide +kernel))
  have edge10 : col 3 ≠ col 27 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (3, 27) (by decide +kernel))
  have edge11 : col 3 ≠ col 45 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (3, 45) (by decide +kernel))
  have edge12 : col 3 ≠ col 48 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (3, 48) (by decide +kernel))
  have edge13 : col 4 ≠ col 15 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (4, 15) (by decide +kernel))
  have edge14 : col 4 ≠ col 32 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (4, 32) (by decide +kernel))
  have edge15 : col 4 ≠ col 33 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (4, 33) (by decide +kernel))
  have edge16 : col 4 ≠ col 43 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (4, 43) (by decide +kernel))
  have edge17 : col 5 ≠ col 22 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (5, 22) (by decide +kernel))
  have edge18 : col 5 ≠ col 32 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (5, 32) (by decide +kernel))
  have edge19 : col 5 ≠ col 43 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (5, 43) (by decide +kernel))
  have edge20 : col 6 ≠ col 10 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (6, 10) (by decide +kernel))
  have edge21 : col 6 ≠ col 16 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (6, 16) (by decide +kernel))
  have edge22 : col 6 ≠ col 42 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (6, 42) (by decide +kernel))
  have edge23 : col 6 ≠ col 47 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (6, 47) (by decide +kernel))
  have edge24 : col 7 ≠ col 8 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (7, 8) (by decide +kernel))
  have edge25 : col 7 ≠ col 16 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (7, 16) (by decide +kernel))
  have edge26 : col 7 ≠ col 21 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (7, 21) (by decide +kernel))
  have edge27 : col 7 ≠ col 34 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (7, 34) (by decide +kernel))
  have edge28 : col 7 ≠ col 35 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (7, 35) (by decide +kernel))
  have edge29 : col 8 ≠ col 11 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (8, 11) (by decide +kernel))
  have edge30 : col 8 ≠ col 30 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (8, 30) (by decide +kernel))
  have edge31 : col 8 ≠ col 40 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (8, 40) (by decide +kernel))
  have edge32 : col 9 ≠ col 27 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (9, 27) (by decide +kernel))
  have edge33 : col 9 ≠ col 35 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (9, 35) (by decide +kernel))
  have edge34 : col 9 ≠ col 45 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (9, 45) (by decide +kernel))
  have edge35 : col 10 ≠ col 25 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (10, 25) (by decide +kernel))
  have edge36 : col 10 ≠ col 36 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (10, 36) (by decide +kernel))
  have edge37 : col 10 ≠ col 38 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (10, 38) (by decide +kernel))
  have edge38 : col 10 ≠ col 39 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (10, 39) (by decide +kernel))
  have edge39 : col 11 ≠ col 16 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (11, 16) (by decide +kernel))
  have edge40 : col 11 ≠ col 29 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (11, 29) (by decide +kernel))
  have edge41 : col 11 ≠ col 31 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (11, 31) (by decide +kernel))
  have edge42 : col 11 ≠ col 42 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (11, 42) (by decide +kernel))
  have edge43 : col 12 ≠ col 18 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (12, 18) (by decide +kernel))
  have edge44 : col 12 ≠ col 21 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (12, 21) (by decide +kernel))
  have edge45 : col 12 ≠ col 31 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (12, 31) (by decide +kernel))
  have edge46 : col 12 ≠ col 42 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (12, 42) (by decide +kernel))
  have edge47 : col 12 ≠ col 46 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (12, 46) (by decide +kernel))
  have edge48 : col 12 ≠ col 51 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (12, 51) (by decide +kernel))
  have edge49 : col 13 ≠ col 15 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (13, 15) (by decide +kernel))
  have edge50 : col 13 ≠ col 29 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (13, 29) (by decide +kernel))
  have edge51 : col 13 ≠ col 33 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (13, 33) (by decide +kernel))
  have edge52 : col 13 ≠ col 34 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (13, 34) (by decide +kernel))
  have edge53 : col 13 ≠ col 49 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (13, 49) (by decide +kernel))
  have edge54 : col 14 ≠ col 15 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (14, 15) (by decide +kernel))
  have edge55 : col 14 ≠ col 29 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (14, 29) (by decide +kernel))
  have edge56 : col 14 ≠ col 37 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (14, 37) (by decide +kernel))
  have edge57 : col 14 ≠ col 44 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (14, 44) (by decide +kernel))
  have edge58 : col 15 ≠ col 46 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (15, 46) (by decide +kernel))
  have edge59 : col 16 ≠ col 36 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (16, 36) (by decide +kernel))
  have edge60 : col 17 ≠ col 22 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (17, 22) (by decide +kernel))
  have edge61 : col 17 ≠ col 23 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (17, 23) (by decide +kernel))
  have edge62 : col 17 ≠ col 32 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (17, 32) (by decide +kernel))
  have edge63 : col 18 ≠ col 28 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (18, 28) (by decide +kernel))
  have edge64 : col 18 ≠ col 45 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (18, 45) (by decide +kernel))
  have edge65 : col 18 ≠ col 48 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (18, 48) (by decide +kernel))
  have edge66 : col 19 ≠ col 34 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (19, 34) (by decide +kernel))
  have edge67 : col 19 ≠ col 45 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (19, 45) (by decide +kernel))
  have edge68 : col 19 ≠ col 50 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (19, 50) (by decide +kernel))
  have edge69 : col 20 ≠ col 25 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (20, 25) (by decide +kernel))
  have edge70 : col 20 ≠ col 26 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (20, 26) (by decide +kernel))
  have edge71 : col 20 ≠ col 36 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (20, 36) (by decide +kernel))
  have edge72 : col 20 ≠ col 44 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (20, 44) (by decide +kernel))
  have edge73 : col 21 ≠ col 25 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (21, 25) (by decide +kernel))
  have edge74 : col 22 ≠ col 37 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (22, 37) (by decide +kernel))
  have edge75 : col 22 ≠ col 41 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (22, 41) (by decide +kernel))
  have edge77 : col 22 ≠ col 49 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (22, 49) (by decide +kernel))
  have edge78 : col 22 ≠ col 50 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (22, 50) (by decide +kernel))
  have edge79 : col 23 ≠ col 26 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (23, 26) (by decide +kernel))
  have edge80 : col 23 ≠ col 37 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (23, 37) (by decide +kernel))
  have edge81 : col 23 ≠ col 44 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (23, 44) (by decide +kernel))
  have edge82 : col 24 ≠ col 34 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (24, 34) (by decide +kernel))
  have edge83 : col 24 ≠ col 35 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (24, 35) (by decide +kernel))
  have edge84 : col 24 ≠ col 45 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (24, 45) (by decide +kernel))
  have edge85 : col 25 ≠ col 41 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (25, 41) (by decide +kernel))
  have edge86 : col 25 ≠ col 46 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (25, 46) (by decide +kernel))
  have edge87 : col 26 ≠ col 32 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (26, 32) (by decide +kernel))
  have edge88 : col 26 ≠ col 33 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (26, 33) (by decide +kernel))
  have edge89 : col 27 ≠ col 30 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (27, 30) (by decide +kernel))
  have edge90 : col 27 ≠ col 47 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (27, 47) (by decide +kernel))
  have edge91 : col 28 ≠ col 29 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (28, 29) (by decide +kernel))
  have edge92 : col 28 ≠ col 31 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (28, 31) (by decide +kernel))
  have edge93 : col 28 ≠ col 38 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (28, 38) (by decide +kernel))
  have edge94 : col 28 ≠ col 51 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (28, 51) (by decide +kernel))
  have edge95 : col 30 ≠ col 35 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (30, 35) (by decide +kernel))
  have edge96 : col 30 ≠ col 39 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (30, 39) (by decide +kernel))
  have edge97 : col 31 ≠ col 40 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (31, 40) (by decide +kernel))
  have edge98 : col 34 ≠ col 36 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (34, 36) (by decide +kernel))
  have edge99 : col 36 ≠ col 41 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (36, 41) (by decide +kernel))
  have edge100 : col 36 ≠ col 50 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (36, 50) (by decide +kernel))
  have edge101 : col 38 ≠ col 40 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (38, 40) (by decide +kernel))
  have edge102 : col 38 ≠ col 50 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (38, 50) (by decide +kernel))
  have edge103 : col 39 ≠ col 40 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (39, 40) (by decide +kernel))
  have edge104 : col 39 ≠ col 47 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (39, 47) (by decide +kernel))
  have edge105 : col 41 ≠ col 43 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (41, 43) (by decide +kernel))
  have edge106 : col 42 ≠ col 48 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (42, 48) (by decide +kernel))
  have edge107 : col 43 ≠ col 46 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (43, 46) (by decide +kernel))
  have edge108 : col 44 ≠ col 46 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (44, 46) (by decide +kernel))
  have edge109 : col 45 ≠ col 51 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (45, 51) (by decide +kernel))
  have edge110 : col 47 ≠ col 48 := PEqualNP.Outside.L_lib_27797_aux.separates _ _ anchors _ _ (edgesRespect (47, 48) (by decide +kernel))
  have clause1 : col 0 ≠ 0 → col 0 ≠ 1 → col 0 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 0)
  have clause2 : col 1 ≠ 0 → col 1 ≠ 1 → col 1 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 1)
  have clause3 : col 2 ≠ 0 → col 2 ≠ 1 → col 2 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 2)
  have clause4 : col 3 ≠ 0 → col 3 ≠ 1 → col 3 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 3)
  have clause5 : col 4 ≠ 0 → col 4 ≠ 1 → col 4 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 4)
  have clause6 : col 5 ≠ 0 → col 5 ≠ 1 → col 5 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 5)
  have clause7 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 6)
  have clause8 : col 7 ≠ 0 → col 7 ≠ 1 → col 7 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 7)
  have clause9 : col 8 ≠ 0 → col 8 ≠ 1 → col 8 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 8)
  have clause10 : col 9 ≠ 0 → col 9 ≠ 1 → col 9 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 9)
  have clause11 : col 10 ≠ 0 → col 10 ≠ 1 → col 10 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 10)
  have clause12 : col 11 ≠ 0 → col 11 ≠ 1 → col 11 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 11)
  have clause13 : col 12 ≠ 0 → col 12 ≠ 1 → col 12 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 12)
  have clause14 : col 13 ≠ 0 → col 13 ≠ 1 → col 13 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 13)
  have clause15 : col 14 ≠ 0 → col 14 ≠ 1 → col 14 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 14)
  have clause16 : col 15 ≠ 0 → col 15 ≠ 1 → col 15 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 15)
  have clause17 : col 16 ≠ 0 → col 16 ≠ 1 → col 16 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 16)
  have clause18 : col 17 ≠ 0 → col 17 ≠ 1 → col 17 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 17)
  have clause19 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 18)
  have clause20 : col 19 ≠ 0 → col 19 ≠ 1 → col 19 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 19)
  have clause21 : col 20 ≠ 0 → col 20 ≠ 1 → col 20 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 20)
  have clause22 : col 21 ≠ 0 → col 21 ≠ 1 → col 21 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 21)
  have clause24 : col 23 ≠ 0 → col 23 ≠ 1 → col 23 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 23)
  have clause25 : col 24 ≠ 0 → col 24 ≠ 1 → col 24 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 24)
  have clause26 : col 25 ≠ 0 → col 25 ≠ 1 → col 25 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 25)
  have clause27 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 26)
  have clause28 : col 27 ≠ 0 → col 27 ≠ 1 → col 27 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 27)
  have clause29 : col 28 ≠ 0 → col 28 ≠ 1 → col 28 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 28)
  have clause30 : col 29 ≠ 0 → col 29 ≠ 1 → col 29 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 29)
  have clause31 : col 30 ≠ 0 → col 30 ≠ 1 → col 30 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 30)
  have clause32 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 31)
  have clause33 : col 32 ≠ 0 → col 32 ≠ 1 → col 32 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 32)
  have clause34 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 33)
  have clause35 : col 34 ≠ 0 → col 34 ≠ 1 → col 34 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 34)
  have clause36 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 35)
  have clause37 : col 36 ≠ 0 → col 36 ≠ 1 → col 36 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 36)
  have clause38 : col 37 ≠ 0 → col 37 ≠ 1 → col 37 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 37)
  have clause39 : col 38 ≠ 0 → col 38 ≠ 1 → col 38 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 38)
  have clause40 : col 39 ≠ 0 → col 39 ≠ 1 → col 39 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 39)
  have clause41 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 40)
  have clause42 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 41)
  have clause43 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 42)
  have clause44 : col 43 ≠ 0 → col 43 ≠ 1 → col 43 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 43)
  have clause45 : col 44 ≠ 0 → col 44 ≠ 1 → col 44 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 44)
  have clause47 : col 46 ≠ 0 → col 46 ≠ 1 → col 46 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 46)
  have clause48 : col 47 ≠ 0 → col 47 ≠ 1 → col 47 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 47)
  have clause49 : col 48 ≠ 0 → col 48 ≠ 1 → col 48 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 48)
  have clause50 : col 49 ≠ 0 → col 49 ≠ 1 → col 49 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 49)
  have clause51 : col 50 ≠ 0 → col 50 ≠ 1 → col 50 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 50)
  have clause52 : col 51 ≠ 0 → col 51 ≠ 1 → col 51 ≠ 2 → False := PEqualNP.Outside.L_lib_27797_aux.hasColor (col 51)
  have clause54 : col 0 = 1 → col 1 = 1 → False := fun h1 h2 => edge0 (h1.trans h2.symm)
  have clause55 : col 0 = 2 → col 1 = 2 → False := fun h1 h2 => edge0 (h1.trans h2.symm)
  have clause56 : col 0 = 0 → col 22 = 0 → False := fun h1 h2 => edge1 (h1.trans h2.symm)
  have clause60 : col 0 = 1 → col 25 = 1 → False := fun h1 h2 => edge2 (h1.trans h2.symm)
  have clause61 : col 0 = 2 → col 25 = 2 → False := fun h1 h2 => edge2 (h1.trans h2.symm)
  have clause62 : col 1 = 0 → col 20 = 0 → False := fun h1 h2 => edge3 (h1.trans h2.symm)
  have clause63 : col 1 = 1 → col 20 = 1 → False := fun h1 h2 => edge3 (h1.trans h2.symm)
  have clause64 : col 1 = 2 → col 20 = 2 → False := fun h1 h2 => edge3 (h1.trans h2.symm)
  have clause65 : col 1 = 0 → col 33 = 0 → False := fun h1 h2 => edge4 (h1.trans h2.symm)
  have clause66 : col 1 = 1 → col 33 = 1 → False := fun h1 h2 => edge4 (h1.trans h2.symm)
  have clause67 : col 1 = 2 → col 33 = 2 → False := fun h1 h2 => edge4 (h1.trans h2.symm)
  have clause68 : col 1 = 0 → col 47 = 0 → False := fun h1 h2 => edge5 (h1.trans h2.symm)
  have clause70 : col 1 = 2 → col 47 = 2 → False := fun h1 h2 => edge5 (h1.trans h2.symm)
  have clause72 : col 1 = 1 → col 49 = 1 → False := fun h1 h2 => edge6 (h1.trans h2.symm)
  have clause73 : col 1 = 2 → col 49 = 2 → False := fun h1 h2 => edge6 (h1.trans h2.symm)
  have clause74 : col 2 = 0 → col 4 = 0 → False := fun h1 h2 => edge7 (h1.trans h2.symm)
  have clause75 : col 2 = 1 → col 4 = 1 → False := fun h1 h2 => edge7 (h1.trans h2.symm)
  have clause76 : col 2 = 2 → col 4 = 2 → False := fun h1 h2 => edge7 (h1.trans h2.symm)
  have clause77 : col 2 = 0 → col 18 = 0 → False := fun h1 h2 => edge8 (h1.trans h2.symm)
  have clause79 : col 2 = 2 → col 18 = 2 → False := fun h1 h2 => edge8 (h1.trans h2.symm)
  have clause81 : col 2 = 1 → col 38 = 1 → False := fun h1 h2 => edge9 (h1.trans h2.symm)
  have clause82 : col 2 = 2 → col 38 = 2 → False := fun h1 h2 => edge9 (h1.trans h2.symm)
  have clause83 : col 3 = 0 → col 27 = 0 → False := fun h1 h2 => edge10 (h1.trans h2.symm)
  have clause85 : col 3 = 2 → col 27 = 2 → False := fun h1 h2 => edge10 (h1.trans h2.symm)
  have clause87 : col 3 = 1 → col 45 = 1 → False := fun h1 h2 => edge11 (h1.trans h2.symm)
  have clause89 : col 3 = 0 → col 48 = 0 → False := fun h1 h2 => edge12 (h1.trans h2.symm)
  have clause91 : col 3 = 2 → col 48 = 2 → False := fun h1 h2 => edge12 (h1.trans h2.symm)
  have clause92 : col 4 = 0 → col 15 = 0 → False := fun h1 h2 => edge13 (h1.trans h2.symm)
  have clause93 : col 4 = 1 → col 15 = 1 → False := fun h1 h2 => edge13 (h1.trans h2.symm)
  have clause94 : col 4 = 2 → col 15 = 2 → False := fun h1 h2 => edge13 (h1.trans h2.symm)
  have clause95 : col 4 = 0 → col 32 = 0 → False := fun h1 h2 => edge14 (h1.trans h2.symm)
  have clause96 : col 4 = 1 → col 32 = 1 → False := fun h1 h2 => edge14 (h1.trans h2.symm)
  have clause97 : col 4 = 2 → col 32 = 2 → False := fun h1 h2 => edge14 (h1.trans h2.symm)
  have clause98 : col 4 = 0 → col 33 = 0 → False := fun h1 h2 => edge15 (h1.trans h2.symm)
  have clause99 : col 4 = 1 → col 33 = 1 → False := fun h1 h2 => edge15 (h1.trans h2.symm)
  have clause100 : col 4 = 2 → col 33 = 2 → False := fun h1 h2 => edge15 (h1.trans h2.symm)
  have clause101 : col 4 = 0 → col 43 = 0 → False := fun h1 h2 => edge16 (h1.trans h2.symm)
  have clause102 : col 4 = 1 → col 43 = 1 → False := fun h1 h2 => edge16 (h1.trans h2.symm)
  have clause103 : col 4 = 2 → col 43 = 2 → False := fun h1 h2 => edge16 (h1.trans h2.symm)
  have clause104 : col 5 = 0 → col 22 = 0 → False := fun h1 h2 => edge17 (h1.trans h2.symm)
  have clause108 : col 5 = 1 → col 32 = 1 → False := fun h1 h2 => edge18 (h1.trans h2.symm)
  have clause109 : col 5 = 2 → col 32 = 2 → False := fun h1 h2 => edge18 (h1.trans h2.symm)
  have clause111 : col 5 = 1 → col 43 = 1 → False := fun h1 h2 => edge19 (h1.trans h2.symm)
  have clause112 : col 5 = 2 → col 43 = 2 → False := fun h1 h2 => edge19 (h1.trans h2.symm)
  have clause113 : col 6 = 0 → col 10 = 0 → False := fun h1 h2 => edge20 (h1.trans h2.symm)
  have clause114 : col 6 = 1 → col 10 = 1 → False := fun h1 h2 => edge20 (h1.trans h2.symm)
  have clause115 : col 6 = 2 → col 10 = 2 → False := fun h1 h2 => edge20 (h1.trans h2.symm)
  have clause116 : col 6 = 0 → col 16 = 0 → False := fun h1 h2 => edge21 (h1.trans h2.symm)
  have clause117 : col 6 = 1 → col 16 = 1 → False := fun h1 h2 => edge21 (h1.trans h2.symm)
  have clause118 : col 6 = 2 → col 16 = 2 → False := fun h1 h2 => edge21 (h1.trans h2.symm)
  have clause119 : col 6 = 0 → col 42 = 0 → False := fun h1 h2 => edge22 (h1.trans h2.symm)
  have clause120 : col 6 = 1 → col 42 = 1 → False := fun h1 h2 => edge22 (h1.trans h2.symm)
  have clause121 : col 6 = 2 → col 42 = 2 → False := fun h1 h2 => edge22 (h1.trans h2.symm)
  have clause122 : col 6 = 0 → col 47 = 0 → False := fun h1 h2 => edge23 (h1.trans h2.symm)
  have clause123 : col 6 = 1 → col 47 = 1 → False := fun h1 h2 => edge23 (h1.trans h2.symm)
  have clause124 : col 6 = 2 → col 47 = 2 → False := fun h1 h2 => edge23 (h1.trans h2.symm)
  have clause125 : col 7 = 0 → col 8 = 0 → False := fun h1 h2 => edge24 (h1.trans h2.symm)
  have clause126 : col 7 = 1 → col 8 = 1 → False := fun h1 h2 => edge24 (h1.trans h2.symm)
  have clause127 : col 7 = 2 → col 8 = 2 → False := fun h1 h2 => edge24 (h1.trans h2.symm)
  have clause128 : col 7 = 0 → col 16 = 0 → False := fun h1 h2 => edge25 (h1.trans h2.symm)
  have clause129 : col 7 = 1 → col 16 = 1 → False := fun h1 h2 => edge25 (h1.trans h2.symm)
  have clause130 : col 7 = 2 → col 16 = 2 → False := fun h1 h2 => edge25 (h1.trans h2.symm)
  have clause132 : col 7 = 1 → col 21 = 1 → False := fun h1 h2 => edge26 (h1.trans h2.symm)
  have clause133 : col 7 = 2 → col 21 = 2 → False := fun h1 h2 => edge26 (h1.trans h2.symm)
  have clause134 : col 7 = 0 → col 34 = 0 → False := fun h1 h2 => edge27 (h1.trans h2.symm)
  have clause135 : col 7 = 1 → col 34 = 1 → False := fun h1 h2 => edge27 (h1.trans h2.symm)
  have clause136 : col 7 = 2 → col 34 = 2 → False := fun h1 h2 => edge27 (h1.trans h2.symm)
  have clause137 : col 7 = 0 → col 35 = 0 → False := fun h1 h2 => edge28 (h1.trans h2.symm)
  have clause138 : col 7 = 1 → col 35 = 1 → False := fun h1 h2 => edge28 (h1.trans h2.symm)
  have clause139 : col 7 = 2 → col 35 = 2 → False := fun h1 h2 => edge28 (h1.trans h2.symm)
  have clause140 : col 8 = 0 → col 11 = 0 → False := fun h1 h2 => edge29 (h1.trans h2.symm)
  have clause141 : col 8 = 1 → col 11 = 1 → False := fun h1 h2 => edge29 (h1.trans h2.symm)
  have clause142 : col 8 = 2 → col 11 = 2 → False := fun h1 h2 => edge29 (h1.trans h2.symm)
  have clause143 : col 8 = 0 → col 30 = 0 → False := fun h1 h2 => edge30 (h1.trans h2.symm)
  have clause144 : col 8 = 1 → col 30 = 1 → False := fun h1 h2 => edge30 (h1.trans h2.symm)
  have clause145 : col 8 = 2 → col 30 = 2 → False := fun h1 h2 => edge30 (h1.trans h2.symm)
  have clause146 : col 8 = 0 → col 40 = 0 → False := fun h1 h2 => edge31 (h1.trans h2.symm)
  have clause147 : col 8 = 1 → col 40 = 1 → False := fun h1 h2 => edge31 (h1.trans h2.symm)
  have clause148 : col 8 = 2 → col 40 = 2 → False := fun h1 h2 => edge31 (h1.trans h2.symm)
  have clause149 : col 9 = 0 → col 27 = 0 → False := fun h1 h2 => edge32 (h1.trans h2.symm)
  have clause151 : col 9 = 2 → col 27 = 2 → False := fun h1 h2 => edge32 (h1.trans h2.symm)
  have clause152 : col 9 = 0 → col 35 = 0 → False := fun h1 h2 => edge33 (h1.trans h2.symm)
  have clause154 : col 9 = 2 → col 35 = 2 → False := fun h1 h2 => edge33 (h1.trans h2.symm)
  have clause156 : col 9 = 1 → col 45 = 1 → False := fun h1 h2 => edge34 (h1.trans h2.symm)
  have clause158 : col 10 = 0 → col 25 = 0 → False := fun h1 h2 => edge35 (h1.trans h2.symm)
  have clause159 : col 10 = 1 → col 25 = 1 → False := fun h1 h2 => edge35 (h1.trans h2.symm)
  have clause160 : col 10 = 2 → col 25 = 2 → False := fun h1 h2 => edge35 (h1.trans h2.symm)
  have clause161 : col 10 = 0 → col 36 = 0 → False := fun h1 h2 => edge36 (h1.trans h2.symm)
  have clause162 : col 10 = 1 → col 36 = 1 → False := fun h1 h2 => edge36 (h1.trans h2.symm)
  have clause163 : col 10 = 2 → col 36 = 2 → False := fun h1 h2 => edge36 (h1.trans h2.symm)
  have clause164 : col 10 = 0 → col 38 = 0 → False := fun h1 h2 => edge37 (h1.trans h2.symm)
  have clause165 : col 10 = 1 → col 38 = 1 → False := fun h1 h2 => edge37 (h1.trans h2.symm)
  have clause166 : col 10 = 2 → col 38 = 2 → False := fun h1 h2 => edge37 (h1.trans h2.symm)
  have clause167 : col 10 = 0 → col 39 = 0 → False := fun h1 h2 => edge38 (h1.trans h2.symm)
  have clause168 : col 10 = 1 → col 39 = 1 → False := fun h1 h2 => edge38 (h1.trans h2.symm)
  have clause169 : col 10 = 2 → col 39 = 2 → False := fun h1 h2 => edge38 (h1.trans h2.symm)
  have clause170 : col 11 = 0 → col 16 = 0 → False := fun h1 h2 => edge39 (h1.trans h2.symm)
  have clause171 : col 11 = 1 → col 16 = 1 → False := fun h1 h2 => edge39 (h1.trans h2.symm)
  have clause172 : col 11 = 2 → col 16 = 2 → False := fun h1 h2 => edge39 (h1.trans h2.symm)
  have clause173 : col 11 = 0 → col 29 = 0 → False := fun h1 h2 => edge40 (h1.trans h2.symm)
  have clause174 : col 11 = 1 → col 29 = 1 → False := fun h1 h2 => edge40 (h1.trans h2.symm)
  have clause175 : col 11 = 2 → col 29 = 2 → False := fun h1 h2 => edge40 (h1.trans h2.symm)
  have clause176 : col 11 = 0 → col 31 = 0 → False := fun h1 h2 => edge41 (h1.trans h2.symm)
  have clause177 : col 11 = 1 → col 31 = 1 → False := fun h1 h2 => edge41 (h1.trans h2.symm)
  have clause178 : col 11 = 2 → col 31 = 2 → False := fun h1 h2 => edge41 (h1.trans h2.symm)
  have clause179 : col 11 = 0 → col 42 = 0 → False := fun h1 h2 => edge42 (h1.trans h2.symm)
  have clause180 : col 11 = 1 → col 42 = 1 → False := fun h1 h2 => edge42 (h1.trans h2.symm)
  have clause181 : col 11 = 2 → col 42 = 2 → False := fun h1 h2 => edge42 (h1.trans h2.symm)
  have clause182 : col 12 = 0 → col 18 = 0 → False := fun h1 h2 => edge43 (h1.trans h2.symm)
  have clause184 : col 12 = 2 → col 18 = 2 → False := fun h1 h2 => edge43 (h1.trans h2.symm)
  have clause185 : col 12 = 0 → col 21 = 0 → False := fun h1 h2 => edge44 (h1.trans h2.symm)
  have clause186 : col 12 = 1 → col 21 = 1 → False := fun h1 h2 => edge44 (h1.trans h2.symm)
  have clause187 : col 12 = 2 → col 21 = 2 → False := fun h1 h2 => edge44 (h1.trans h2.symm)
  have clause188 : col 12 = 0 → col 31 = 0 → False := fun h1 h2 => edge45 (h1.trans h2.symm)
  have clause189 : col 12 = 1 → col 31 = 1 → False := fun h1 h2 => edge45 (h1.trans h2.symm)
  have clause190 : col 12 = 2 → col 31 = 2 → False := fun h1 h2 => edge45 (h1.trans h2.symm)
  have clause191 : col 12 = 0 → col 42 = 0 → False := fun h1 h2 => edge46 (h1.trans h2.symm)
  have clause192 : col 12 = 1 → col 42 = 1 → False := fun h1 h2 => edge46 (h1.trans h2.symm)
  have clause193 : col 12 = 2 → col 42 = 2 → False := fun h1 h2 => edge46 (h1.trans h2.symm)
  have clause194 : col 12 = 0 → col 46 = 0 → False := fun h1 h2 => edge47 (h1.trans h2.symm)
  have clause195 : col 12 = 1 → col 46 = 1 → False := fun h1 h2 => edge47 (h1.trans h2.symm)
  have clause196 : col 12 = 2 → col 46 = 2 → False := fun h1 h2 => edge47 (h1.trans h2.symm)
  have clause197 : col 12 = 0 → col 51 = 0 → False := fun h1 h2 => edge48 (h1.trans h2.symm)
  have clause199 : col 12 = 2 → col 51 = 2 → False := fun h1 h2 => edge48 (h1.trans h2.symm)
  have clause200 : col 13 = 0 → col 15 = 0 → False := fun h1 h2 => edge49 (h1.trans h2.symm)
  have clause201 : col 13 = 1 → col 15 = 1 → False := fun h1 h2 => edge49 (h1.trans h2.symm)
  have clause202 : col 13 = 2 → col 15 = 2 → False := fun h1 h2 => edge49 (h1.trans h2.symm)
  have clause203 : col 13 = 0 → col 29 = 0 → False := fun h1 h2 => edge50 (h1.trans h2.symm)
  have clause204 : col 13 = 1 → col 29 = 1 → False := fun h1 h2 => edge50 (h1.trans h2.symm)
  have clause205 : col 13 = 2 → col 29 = 2 → False := fun h1 h2 => edge50 (h1.trans h2.symm)
  have clause206 : col 13 = 0 → col 33 = 0 → False := fun h1 h2 => edge51 (h1.trans h2.symm)
  have clause207 : col 13 = 1 → col 33 = 1 → False := fun h1 h2 => edge51 (h1.trans h2.symm)
  have clause208 : col 13 = 2 → col 33 = 2 → False := fun h1 h2 => edge51 (h1.trans h2.symm)
  have clause210 : col 13 = 1 → col 34 = 1 → False := fun h1 h2 => edge52 (h1.trans h2.symm)
  have clause211 : col 13 = 2 → col 34 = 2 → False := fun h1 h2 => edge52 (h1.trans h2.symm)
  have clause213 : col 13 = 1 → col 49 = 1 → False := fun h1 h2 => edge53 (h1.trans h2.symm)
  have clause214 : col 13 = 2 → col 49 = 2 → False := fun h1 h2 => edge53 (h1.trans h2.symm)
  have clause215 : col 14 = 0 → col 15 = 0 → False := fun h1 h2 => edge54 (h1.trans h2.symm)
  have clause216 : col 14 = 1 → col 15 = 1 → False := fun h1 h2 => edge54 (h1.trans h2.symm)
  have clause217 : col 14 = 2 → col 15 = 2 → False := fun h1 h2 => edge54 (h1.trans h2.symm)
  have clause218 : col 14 = 0 → col 29 = 0 → False := fun h1 h2 => edge55 (h1.trans h2.symm)
  have clause219 : col 14 = 1 → col 29 = 1 → False := fun h1 h2 => edge55 (h1.trans h2.symm)
  have clause220 : col 14 = 2 → col 29 = 2 → False := fun h1 h2 => edge55 (h1.trans h2.symm)
  have clause222 : col 14 = 1 → col 37 = 1 → False := fun h1 h2 => edge56 (h1.trans h2.symm)
  have clause223 : col 14 = 2 → col 37 = 2 → False := fun h1 h2 => edge56 (h1.trans h2.symm)
  have clause224 : col 14 = 0 → col 44 = 0 → False := fun h1 h2 => edge57 (h1.trans h2.symm)
  have clause225 : col 14 = 1 → col 44 = 1 → False := fun h1 h2 => edge57 (h1.trans h2.symm)
  have clause226 : col 14 = 2 → col 44 = 2 → False := fun h1 h2 => edge57 (h1.trans h2.symm)
  have clause227 : col 15 = 0 → col 46 = 0 → False := fun h1 h2 => edge58 (h1.trans h2.symm)
  have clause228 : col 15 = 1 → col 46 = 1 → False := fun h1 h2 => edge58 (h1.trans h2.symm)
  have clause229 : col 15 = 2 → col 46 = 2 → False := fun h1 h2 => edge58 (h1.trans h2.symm)
  have clause230 : col 16 = 0 → col 36 = 0 → False := fun h1 h2 => edge59 (h1.trans h2.symm)
  have clause231 : col 16 = 1 → col 36 = 1 → False := fun h1 h2 => edge59 (h1.trans h2.symm)
  have clause232 : col 16 = 2 → col 36 = 2 → False := fun h1 h2 => edge59 (h1.trans h2.symm)
  have clause233 : col 17 = 0 → col 22 = 0 → False := fun h1 h2 => edge60 (h1.trans h2.symm)
  have clause237 : col 17 = 1 → col 23 = 1 → False := fun h1 h2 => edge61 (h1.trans h2.symm)
  have clause238 : col 17 = 2 → col 23 = 2 → False := fun h1 h2 => edge61 (h1.trans h2.symm)
  have clause240 : col 17 = 1 → col 32 = 1 → False := fun h1 h2 => edge62 (h1.trans h2.symm)
  have clause241 : col 17 = 2 → col 32 = 2 → False := fun h1 h2 => edge62 (h1.trans h2.symm)
  have clause242 : col 18 = 0 → col 28 = 0 → False := fun h1 h2 => edge63 (h1.trans h2.symm)
  have clause244 : col 18 = 2 → col 28 = 2 → False := fun h1 h2 => edge63 (h1.trans h2.symm)
  have clause246 : col 18 = 1 → col 45 = 1 → False := fun h1 h2 => edge64 (h1.trans h2.symm)
  have clause248 : col 18 = 0 → col 48 = 0 → False := fun h1 h2 => edge65 (h1.trans h2.symm)
  have clause250 : col 18 = 2 → col 48 = 2 → False := fun h1 h2 => edge65 (h1.trans h2.symm)
  have clause251 : col 19 = 0 → col 34 = 0 → False := fun h1 h2 => edge66 (h1.trans h2.symm)
  have clause255 : col 19 = 1 → col 45 = 1 → False := fun h1 h2 => edge67 (h1.trans h2.symm)
  have clause259 : col 19 = 2 → col 50 = 2 → False := fun h1 h2 => edge68 (h1.trans h2.symm)
  have clause260 : col 20 = 0 → col 25 = 0 → False := fun h1 h2 => edge69 (h1.trans h2.symm)
  have clause261 : col 20 = 1 → col 25 = 1 → False := fun h1 h2 => edge69 (h1.trans h2.symm)
  have clause262 : col 20 = 2 → col 25 = 2 → False := fun h1 h2 => edge69 (h1.trans h2.symm)
  have clause263 : col 20 = 0 → col 26 = 0 → False := fun h1 h2 => edge70 (h1.trans h2.symm)
  have clause264 : col 20 = 1 → col 26 = 1 → False := fun h1 h2 => edge70 (h1.trans h2.symm)
  have clause265 : col 20 = 2 → col 26 = 2 → False := fun h1 h2 => edge70 (h1.trans h2.symm)
  have clause266 : col 20 = 0 → col 36 = 0 → False := fun h1 h2 => edge71 (h1.trans h2.symm)
  have clause267 : col 20 = 1 → col 36 = 1 → False := fun h1 h2 => edge71 (h1.trans h2.symm)
  have clause268 : col 20 = 2 → col 36 = 2 → False := fun h1 h2 => edge71 (h1.trans h2.symm)
  have clause269 : col 20 = 0 → col 44 = 0 → False := fun h1 h2 => edge72 (h1.trans h2.symm)
  have clause270 : col 20 = 1 → col 44 = 1 → False := fun h1 h2 => edge72 (h1.trans h2.symm)
  have clause271 : col 20 = 2 → col 44 = 2 → False := fun h1 h2 => edge72 (h1.trans h2.symm)
  have clause272 : col 21 = 0 → col 25 = 0 → False := fun h1 h2 => edge73 (h1.trans h2.symm)
  have clause273 : col 21 = 1 → col 25 = 1 → False := fun h1 h2 => edge73 (h1.trans h2.symm)
  have clause274 : col 21 = 2 → col 25 = 2 → False := fun h1 h2 => edge73 (h1.trans h2.symm)
  have clause275 : col 22 = 0 → col 37 = 0 → False := fun h1 h2 => edge74 (h1.trans h2.symm)
  have clause278 : col 22 = 0 → col 41 = 0 → False := fun h1 h2 => edge75 (h1.trans h2.symm)
  have clause284 : col 22 = 0 → col 49 = 0 → False := fun h1 h2 => edge77 (h1.trans h2.symm)
  have clause287 : col 22 = 0 → col 50 = 0 → False := fun h1 h2 => edge78 (h1.trans h2.symm)
  have clause290 : col 23 = 0 → col 26 = 0 → False := fun h1 h2 => edge79 (h1.trans h2.symm)
  have clause291 : col 23 = 1 → col 26 = 1 → False := fun h1 h2 => edge79 (h1.trans h2.symm)
  have clause292 : col 23 = 2 → col 26 = 2 → False := fun h1 h2 => edge79 (h1.trans h2.symm)
  have clause294 : col 23 = 1 → col 37 = 1 → False := fun h1 h2 => edge80 (h1.trans h2.symm)
  have clause295 : col 23 = 2 → col 37 = 2 → False := fun h1 h2 => edge80 (h1.trans h2.symm)
  have clause296 : col 23 = 0 → col 44 = 0 → False := fun h1 h2 => edge81 (h1.trans h2.symm)
  have clause297 : col 23 = 1 → col 44 = 1 → False := fun h1 h2 => edge81 (h1.trans h2.symm)
  have clause298 : col 23 = 2 → col 44 = 2 → False := fun h1 h2 => edge81 (h1.trans h2.symm)
  have clause299 : col 24 = 0 → col 34 = 0 → False := fun h1 h2 => edge82 (h1.trans h2.symm)
  have clause301 : col 24 = 2 → col 34 = 2 → False := fun h1 h2 => edge82 (h1.trans h2.symm)
  have clause302 : col 24 = 0 → col 35 = 0 → False := fun h1 h2 => edge83 (h1.trans h2.symm)
  have clause304 : col 24 = 2 → col 35 = 2 → False := fun h1 h2 => edge83 (h1.trans h2.symm)
  have clause306 : col 24 = 1 → col 45 = 1 → False := fun h1 h2 => edge84 (h1.trans h2.symm)
  have clause309 : col 25 = 1 → col 41 = 1 → False := fun h1 h2 => edge85 (h1.trans h2.symm)
  have clause310 : col 25 = 2 → col 41 = 2 → False := fun h1 h2 => edge85 (h1.trans h2.symm)
  have clause311 : col 25 = 0 → col 46 = 0 → False := fun h1 h2 => edge86 (h1.trans h2.symm)
  have clause312 : col 25 = 1 → col 46 = 1 → False := fun h1 h2 => edge86 (h1.trans h2.symm)
  have clause313 : col 25 = 2 → col 46 = 2 → False := fun h1 h2 => edge86 (h1.trans h2.symm)
  have clause314 : col 26 = 0 → col 32 = 0 → False := fun h1 h2 => edge87 (h1.trans h2.symm)
  have clause315 : col 26 = 1 → col 32 = 1 → False := fun h1 h2 => edge87 (h1.trans h2.symm)
  have clause316 : col 26 = 2 → col 32 = 2 → False := fun h1 h2 => edge87 (h1.trans h2.symm)
  have clause317 : col 26 = 0 → col 33 = 0 → False := fun h1 h2 => edge88 (h1.trans h2.symm)
  have clause318 : col 26 = 1 → col 33 = 1 → False := fun h1 h2 => edge88 (h1.trans h2.symm)
  have clause319 : col 26 = 2 → col 33 = 2 → False := fun h1 h2 => edge88 (h1.trans h2.symm)
  have clause320 : col 27 = 0 → col 30 = 0 → False := fun h1 h2 => edge89 (h1.trans h2.symm)
  have clause321 : col 27 = 1 → col 30 = 1 → False := fun h1 h2 => edge89 (h1.trans h2.symm)
  have clause322 : col 27 = 2 → col 30 = 2 → False := fun h1 h2 => edge89 (h1.trans h2.symm)
  have clause323 : col 27 = 0 → col 47 = 0 → False := fun h1 h2 => edge90 (h1.trans h2.symm)
  have clause324 : col 27 = 1 → col 47 = 1 → False := fun h1 h2 => edge90 (h1.trans h2.symm)
  have clause325 : col 27 = 2 → col 47 = 2 → False := fun h1 h2 => edge90 (h1.trans h2.symm)
  have clause326 : col 28 = 0 → col 29 = 0 → False := fun h1 h2 => edge91 (h1.trans h2.symm)
  have clause327 : col 28 = 1 → col 29 = 1 → False := fun h1 h2 => edge91 (h1.trans h2.symm)
  have clause328 : col 28 = 2 → col 29 = 2 → False := fun h1 h2 => edge91 (h1.trans h2.symm)
  have clause329 : col 28 = 0 → col 31 = 0 → False := fun h1 h2 => edge92 (h1.trans h2.symm)
  have clause330 : col 28 = 1 → col 31 = 1 → False := fun h1 h2 => edge92 (h1.trans h2.symm)
  have clause331 : col 28 = 2 → col 31 = 2 → False := fun h1 h2 => edge92 (h1.trans h2.symm)
  have clause332 : col 28 = 0 → col 38 = 0 → False := fun h1 h2 => edge93 (h1.trans h2.symm)
  have clause333 : col 28 = 1 → col 38 = 1 → False := fun h1 h2 => edge93 (h1.trans h2.symm)
  have clause334 : col 28 = 2 → col 38 = 2 → False := fun h1 h2 => edge93 (h1.trans h2.symm)
  have clause335 : col 28 = 0 → col 51 = 0 → False := fun h1 h2 => edge94 (h1.trans h2.symm)
  have clause337 : col 28 = 2 → col 51 = 2 → False := fun h1 h2 => edge94 (h1.trans h2.symm)
  have clause338 : col 30 = 0 → col 35 = 0 → False := fun h1 h2 => edge95 (h1.trans h2.symm)
  have clause339 : col 30 = 1 → col 35 = 1 → False := fun h1 h2 => edge95 (h1.trans h2.symm)
  have clause340 : col 30 = 2 → col 35 = 2 → False := fun h1 h2 => edge95 (h1.trans h2.symm)
  have clause341 : col 30 = 0 → col 39 = 0 → False := fun h1 h2 => edge96 (h1.trans h2.symm)
  have clause342 : col 30 = 1 → col 39 = 1 → False := fun h1 h2 => edge96 (h1.trans h2.symm)
  have clause343 : col 30 = 2 → col 39 = 2 → False := fun h1 h2 => edge96 (h1.trans h2.symm)
  have clause344 : col 31 = 0 → col 40 = 0 → False := fun h1 h2 => edge97 (h1.trans h2.symm)
  have clause345 : col 31 = 1 → col 40 = 1 → False := fun h1 h2 => edge97 (h1.trans h2.symm)
  have clause346 : col 31 = 2 → col 40 = 2 → False := fun h1 h2 => edge97 (h1.trans h2.symm)
  have clause347 : col 34 = 0 → col 36 = 0 → False := fun h1 h2 => edge98 (h1.trans h2.symm)
  have clause348 : col 34 = 1 → col 36 = 1 → False := fun h1 h2 => edge98 (h1.trans h2.symm)
  have clause349 : col 34 = 2 → col 36 = 2 → False := fun h1 h2 => edge98 (h1.trans h2.symm)
  have clause351 : col 36 = 1 → col 41 = 1 → False := fun h1 h2 => edge99 (h1.trans h2.symm)
  have clause352 : col 36 = 2 → col 41 = 2 → False := fun h1 h2 => edge99 (h1.trans h2.symm)
  have clause354 : col 36 = 1 → col 50 = 1 → False := fun h1 h2 => edge100 (h1.trans h2.symm)
  have clause355 : col 36 = 2 → col 50 = 2 → False := fun h1 h2 => edge100 (h1.trans h2.symm)
  have clause356 : col 38 = 0 → col 40 = 0 → False := fun h1 h2 => edge101 (h1.trans h2.symm)
  have clause357 : col 38 = 1 → col 40 = 1 → False := fun h1 h2 => edge101 (h1.trans h2.symm)
  have clause358 : col 38 = 2 → col 40 = 2 → False := fun h1 h2 => edge101 (h1.trans h2.symm)
  have clause360 : col 38 = 1 → col 50 = 1 → False := fun h1 h2 => edge102 (h1.trans h2.symm)
  have clause361 : col 38 = 2 → col 50 = 2 → False := fun h1 h2 => edge102 (h1.trans h2.symm)
  have clause362 : col 39 = 0 → col 40 = 0 → False := fun h1 h2 => edge103 (h1.trans h2.symm)
  have clause363 : col 39 = 1 → col 40 = 1 → False := fun h1 h2 => edge103 (h1.trans h2.symm)
  have clause364 : col 39 = 2 → col 40 = 2 → False := fun h1 h2 => edge103 (h1.trans h2.symm)
  have clause365 : col 39 = 0 → col 47 = 0 → False := fun h1 h2 => edge104 (h1.trans h2.symm)
  have clause366 : col 39 = 1 → col 47 = 1 → False := fun h1 h2 => edge104 (h1.trans h2.symm)
  have clause367 : col 39 = 2 → col 47 = 2 → False := fun h1 h2 => edge104 (h1.trans h2.symm)
  have clause369 : col 41 = 1 → col 43 = 1 → False := fun h1 h2 => edge105 (h1.trans h2.symm)
  have clause370 : col 41 = 2 → col 43 = 2 → False := fun h1 h2 => edge105 (h1.trans h2.symm)
  have clause371 : col 42 = 0 → col 48 = 0 → False := fun h1 h2 => edge106 (h1.trans h2.symm)
  have clause372 : col 42 = 1 → col 48 = 1 → False := fun h1 h2 => edge106 (h1.trans h2.symm)
  have clause373 : col 42 = 2 → col 48 = 2 → False := fun h1 h2 => edge106 (h1.trans h2.symm)
  have clause374 : col 43 = 0 → col 46 = 0 → False := fun h1 h2 => edge107 (h1.trans h2.symm)
  have clause375 : col 43 = 1 → col 46 = 1 → False := fun h1 h2 => edge107 (h1.trans h2.symm)
  have clause376 : col 43 = 2 → col 46 = 2 → False := fun h1 h2 => edge107 (h1.trans h2.symm)
  have clause377 : col 44 = 0 → col 46 = 0 → False := fun h1 h2 => edge108 (h1.trans h2.symm)
  have clause378 : col 44 = 1 → col 46 = 1 → False := fun h1 h2 => edge108 (h1.trans h2.symm)
  have clause379 : col 44 = 2 → col 46 = 2 → False := fun h1 h2 => edge108 (h1.trans h2.symm)
  have clause381 : col 45 = 1 → col 51 = 1 → False := fun h1 h2 => edge109 (h1.trans h2.symm)
  have clause383 : col 47 = 0 → col 48 = 0 → False := fun h1 h2 => edge110 (h1.trans h2.symm)
  have clause384 : col 47 = 1 → col 48 = 1 → False := fun h1 h2 => edge110 (h1.trans h2.symm)
  have clause385 : col 47 = 2 → col 48 = 2 → False := fun h1 h2 => edge110 (h1.trans h2.symm)
  have clause386 : col 22 ≠ 0 → False := fun h => h (by simp [col, PEqualNP.Outside.L_lib_27797_aux.relabel])
  have clause387 : col 45 ≠ 1 → False := fun h => h (by simp [col, PEqualNP.Outside.L_lib_27797_aux.relabel, Ne.symm anchors])
  have clause388 : col 0 = 0 → False := by
    intro h0
    have v0 : col 22 = 0 := Classical.byContradiction (fun h => clause386 h)
    exact clause56 h0 v0
  have clause389 : col 5 = 0 → False := by
    intro h0
    have v0 : col 22 = 0 := Classical.byContradiction (fun h => clause386 h)
    exact clause104 h0 v0
  have clause390 : col 17 = 0 → False := by
    intro h0
    have v0 : col 22 = 0 := Classical.byContradiction (fun h => clause386 h)
    exact clause233 h0 v0
  have clause391 : col 37 = 0 → False := by
    intro h0
    have v0 : col 22 = 0 := Classical.byContradiction (fun h => clause386 h)
    exact clause275 v0 h0
  have clause392 : col 41 = 0 → False := by
    intro h0
    have v0 : col 22 = 0 := Classical.byContradiction (fun h => clause386 h)
    exact clause278 v0 h0
  have clause394 : col 49 = 0 → False := by
    intro h0
    have v0 : col 22 = 0 := Classical.byContradiction (fun h => clause386 h)
    exact clause284 v0 h0
  have clause395 : col 50 = 0 → False := by
    intro h0
    have v0 : col 22 = 0 := Classical.byContradiction (fun h => clause386 h)
    exact clause287 v0 h0
  have clause396 : col 3 = 1 → False := by
    intro h0
    have v0 : col 45 = 1 := Classical.byContradiction (fun h => clause387 h)
    exact clause87 h0 v0
  have clause397 : col 9 = 1 → False := by
    intro h0
    have v0 : col 45 = 1 := Classical.byContradiction (fun h => clause387 h)
    exact clause156 h0 v0
  have clause398 : col 18 = 1 → False := by
    intro h0
    have v0 : col 45 = 1 := Classical.byContradiction (fun h => clause387 h)
    exact clause246 h0 v0
  have clause399 : col 19 = 1 → False := by
    intro h0
    have v0 : col 45 = 1 := Classical.byContradiction (fun h => clause387 h)
    exact clause255 h0 v0
  have clause401 : col 24 = 1 → False := by
    intro h0
    have v0 : col 45 = 1 := Classical.byContradiction (fun h => clause387 h)
    exact clause306 h0 v0
  have clause402 : col 51 = 1 → False := by
    intro h0
    have v0 : col 45 = 1 := Classical.byContradiction (fun h => clause387 h)
    exact clause381 v0 h0
  have clause403 : col 48 = 2 → col 11 ≠ 2 → col 47 ≠ 0 → col 16 ≠ 0 → col 42 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 42 ≠ 2 := fun h => clause373 h h0
    have v1 : col 47 ≠ 2 := fun h => clause385 h h0
    have v2 : col 42 = 0 := Classical.byContradiction (fun h => clause43 h h4 v0)
    have v3 : col 47 = 1 := Classical.byContradiction (fun h => clause48 h2 h v1)
    have v4 : col 6 ≠ 0 := fun h => clause119 h v2
    have v5 : col 11 ≠ 0 := fun h => clause179 h v2
    have v6 : col 6 ≠ 1 := fun h => clause123 h v3
    have v7 : col 11 = 1 := Classical.byContradiction (fun h => clause12 v5 h h1)
    have v8 : col 6 = 2 := Classical.byContradiction (fun h => clause7 v4 v6 h)
    have v9 : col 16 ≠ 1 := fun h => clause171 v7 h
    have v10 : col 16 ≠ 2 := fun h => clause118 v8 h
    exact clause17 h3 v9 v10
  have clause404 : col 16 = 1 → col 27 = 0 → col 11 ≠ 2 → col 40 ≠ 0 → col 31 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 9 ≠ 1 := fun h => clause397 h
    have v1 : col 9 ≠ 0 := fun h => clause149 h h1
    have v2 : col 9 = 2 := Classical.byContradiction (fun h => clause10 v1 v0 h)
    have v3 : col 35 ≠ 2 := fun h => clause154 v2 h
    have v4 : col 30 ≠ 0 := fun h => clause320 h1 h
    have v5 : col 7 ≠ 1 := fun h => clause129 h h0
    have v6 : col 11 ≠ 1 := fun h => clause171 h h0
    have v7 : col 11 = 0 := Classical.byContradiction (fun h => clause12 h v6 h2)
    have v8 : col 8 ≠ 0 := fun h => clause140 h v7
    have v9 : col 31 ≠ 0 := fun h => clause176 v7 h
    have v10 : col 31 = 2 := Classical.byContradiction (fun h => clause32 v9 h4 h)
    have v11 : col 40 ≠ 2 := fun h => clause346 v10 h
    have v12 : col 40 = 1 := Classical.byContradiction (fun h => clause41 h3 h v11)
    have v13 : col 8 ≠ 1 := fun h => clause147 h v12
    have v14 : col 8 = 2 := Classical.byContradiction (fun h => clause9 v8 v13 h)
    have v15 : col 7 ≠ 2 := fun h => clause127 h v14
    have v16 : col 30 ≠ 2 := fun h => clause145 v14 h
    have v17 : col 7 = 0 := Classical.byContradiction (fun h => clause8 h v5 v15)
    have v18 : col 30 = 1 := Classical.byContradiction (fun h => clause31 v4 h v16)
    have v19 : col 35 ≠ 0 := fun h => clause137 v17 h
    have v20 : col 35 ≠ 1 := fun h => clause339 v18 h
    exact clause36 v19 v20 v3
  have clause405 : col 35 = 0 → col 7 ≠ 2 → col 34 ≠ 0 → False := by
    intro h0 h1 h2
    have v0 : col 24 ≠ 1 := fun h => clause401 h
    have v1 : col 7 ≠ 0 := fun h => clause137 h h0
    have v2 : col 24 ≠ 0 := fun h => clause302 h h0
    have v3 : col 7 = 1 := Classical.byContradiction (fun h => clause8 v1 h h1)
    have v4 : col 24 = 2 := Classical.byContradiction (fun h => clause25 v2 v0 h)
    have v5 : col 34 ≠ 1 := fun h => clause135 v3 h
    have v6 : col 34 ≠ 2 := fun h => clause301 v4 h
    exact clause35 h2 v5 v6
  have clause406 : col 8 = 1 → col 11 ≠ 2 → col 40 ≠ 0 → col 31 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 11 ≠ 1 := fun h => clause141 h0 h
    have v1 : col 40 ≠ 1 := fun h => clause147 h0 h
    have v2 : col 11 = 0 := Classical.byContradiction (fun h => clause12 h v0 h1)
    have v3 : col 40 = 2 := Classical.byContradiction (fun h => clause41 h2 v1 h)
    have v4 : col 31 ≠ 0 := fun h => clause176 v2 h
    have v5 : col 31 ≠ 2 := fun h => clause346 h v3
    exact clause32 v4 h3 v5
  have clause407 : col 30 = 0 → col 39 ≠ 1 → col 48 ≠ 2 → col 47 ≠ 0 → False := by
    intro h0 h1 h2 h3
    have v0 : col 3 ≠ 1 := fun h => clause396 h
    have v1 : col 27 ≠ 0 := fun h => clause320 h h0
    have v2 : col 39 ≠ 0 := fun h => clause341 h0 h
    have v3 : col 39 = 2 := Classical.byContradiction (fun h => clause40 v2 h1 h)
    have v4 : col 47 ≠ 2 := fun h => clause367 v3 h
    have v5 : col 47 = 1 := Classical.byContradiction (fun h => clause48 h3 h v4)
    have v6 : col 27 ≠ 1 := fun h => clause324 h v5
    have v7 : col 48 ≠ 1 := fun h => clause384 v5 h
    have v8 : col 27 = 2 := Classical.byContradiction (fun h => clause28 v1 v6 h)
    have v9 : col 48 = 0 := Classical.byContradiction (fun h => clause49 h v7 h2)
    have v10 : col 3 ≠ 2 := fun h => clause85 h v8
    have v11 : col 3 ≠ 0 := fun h => clause89 h v9
    exact clause4 v11 v0 v10
  have clause408 : col 27 = 2 → col 48 ≠ 2 → col 47 ≠ 0 → False := by
    intro h0 h1 h2
    have v0 : col 3 ≠ 1 := fun h => clause396 h
    have v1 : col 3 ≠ 2 := fun h => clause85 h h0
    have v2 : col 47 ≠ 2 := fun h => clause325 h0 h
    have v3 : col 3 = 0 := Classical.byContradiction (fun h => clause4 h v0 v1)
    have v4 : col 47 = 1 := Classical.byContradiction (fun h => clause48 h2 h v2)
    have v5 : col 48 ≠ 0 := fun h => clause89 v3 h
    have v6 : col 48 ≠ 1 := fun h => clause384 v4 h
    exact clause49 v5 v6 h1
  have clause409 : col 27 = 0 → col 11 ≠ 2 → col 16 ≠ 0 → col 40 ≠ 0 → col 34 ≠ 0 → col 31 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 9 ≠ 1 := fun h => clause397 h
    have v1 : col 8 ≠ 1 := fun h => clause406 h h1 h3 h5
    have v2 : col 9 ≠ 0 := fun h => clause149 h h0
    have v3 : col 30 ≠ 0 := fun h => clause320 h0 h
    have v4 : col 16 ≠ 1 := fun h => clause404 h h0 h1 h3 h5
    have v5 : col 9 = 2 := Classical.byContradiction (fun h => clause10 v2 v0 h)
    have v6 : col 16 = 2 := Classical.byContradiction (fun h => clause17 h2 v4 h)
    have v7 : col 35 ≠ 2 := fun h => clause154 v5 h
    have v8 : col 7 ≠ 2 := fun h => clause130 h v6
    have v9 : col 35 ≠ 0 := fun h => clause405 h v8 h4
    have v10 : col 35 = 1 := Classical.byContradiction (fun h => clause36 v9 h v7)
    have v11 : col 7 ≠ 1 := fun h => clause138 h v10
    have v12 : col 30 ≠ 1 := fun h => clause339 h v10
    have v13 : col 7 = 0 := Classical.byContradiction (fun h => clause8 h v11 v8)
    have v14 : col 30 = 2 := Classical.byContradiction (fun h => clause31 v3 v12 h)
    have v15 : col 8 ≠ 0 := fun h => clause125 v13 h
    have v16 : col 8 ≠ 2 := fun h => clause145 h v14
    exact clause9 v15 v1 v16
  have clause410 : col 30 = 2 → col 8 ≠ 1 → col 11 ≠ 2 → col 16 ≠ 0 → col 34 ≠ 0 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 8 ≠ 2 := fun h => clause145 h h0
    have v1 : col 35 ≠ 2 := fun h => clause340 h0 h
    have v2 : col 8 = 0 := Classical.byContradiction (fun h => clause9 h h1 v0)
    have v3 : col 7 ≠ 0 := fun h => clause125 h v2
    have v4 : col 11 ≠ 0 := fun h => clause140 v2 h
    have v5 : col 11 = 1 := Classical.byContradiction (fun h => clause12 v4 h h2)
    have v6 : col 16 ≠ 1 := fun h => clause171 v5 h
    have v7 : col 16 = 2 := Classical.byContradiction (fun h => clause17 h3 v6 h)
    have v8 : col 7 ≠ 2 := fun h => clause130 h v7
    have v9 : col 35 ≠ 0 := fun h => clause405 h v8 h4
    have v10 : col 7 = 1 := Classical.byContradiction (fun h => clause8 v3 h v8)
    have v11 : col 35 = 1 := Classical.byContradiction (fun h => clause36 v9 h v1)
    exact clause138 v10 v11
  have clause412 : col 6 = 2 → col 11 ≠ 2 → col 16 ≠ 0 → col 42 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 16 ≠ 2 := fun h => clause118 h0 h
    have v1 : col 42 ≠ 2 := fun h => clause121 h0 h
    have v2 : col 16 = 1 := Classical.byContradiction (fun h => clause17 h2 h v0)
    have v3 : col 42 = 0 := Classical.byContradiction (fun h => clause43 h h3 v1)
    have v4 : col 11 ≠ 1 := fun h => clause171 h v2
    have v5 : col 11 ≠ 0 := fun h => clause179 h v3
    exact clause12 v5 v4 h1
  have clause413 : col 47 ≠ 0 → col 39 ≠ 1 → col 30 ≠ 2 → col 27 ≠ 0 → col 11 ≠ 2 → col 16 ≠ 0 → col 42 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 48 ≠ 2 := fun h => clause403 h h4 h0 h5 h6
    have v1 : col 27 ≠ 2 := fun h => clause408 h v0 h0
    have v2 : col 30 ≠ 0 := fun h => clause407 h h1 v0 h0
    have v3 : col 27 = 1 := Classical.byContradiction (fun h => clause28 h3 h v1)
    have v4 : col 30 = 1 := Classical.byContradiction (fun h => clause31 v2 h h2)
    exact clause321 v3 v4
  have clause414 : col 39 ≠ 1 → col 30 ≠ 2 → col 27 ≠ 0 → col 11 ≠ 2 → col 16 ≠ 0 → col 10 ≠ 0 → col 42 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 6 ≠ 2 := fun h => clause412 h h3 h4 h6
    have v1 : col 47 = 0 := Classical.byContradiction (fun h => clause413 h h0 h1 h2 h3 h4 h6)
    have v2 : col 6 ≠ 0 := fun h => clause122 h v1
    have v3 : col 39 ≠ 0 := fun h => clause365 h v1
    have v4 : col 6 = 1 := Classical.byContradiction (fun h => clause7 v2 h v0)
    have v5 : col 39 = 2 := Classical.byContradiction (fun h => clause40 v3 h0 h)
    have v6 : col 10 ≠ 1 := fun h => clause114 v4 h
    have v7 : col 10 ≠ 2 := fun h => clause169 h v5
    exact clause11 h5 v6 v7
  have clause415 : col 11 ≠ 2 → col 16 ≠ 0 → col 40 ≠ 0 → col 10 ≠ 0 → col 34 ≠ 0 → col 12 = 1 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 42 ≠ 1 := fun h => clause192 h5 h
    have v1 : col 31 ≠ 1 := fun h => clause189 h5 h
    have v2 : col 8 ≠ 1 := fun h => clause406 h h0 h2 v1
    have v3 : col 27 ≠ 0 := fun h => clause409 h h0 h1 h2 h4 v1
    have v4 : col 30 ≠ 2 := fun h => clause410 h v2 h0 h1 h4
    have v5 : col 39 = 1 := Classical.byContradiction (fun h => clause414 h v4 v3 h0 h1 h3 v0)
    have v6 : col 30 ≠ 1 := fun h => clause342 h v5
    have v7 : col 40 ≠ 1 := fun h => clause363 v5 h
    have v8 : col 30 = 0 := Classical.byContradiction (fun h => clause31 h v6 v4)
    have v9 : col 40 = 2 := Classical.byContradiction (fun h => clause41 h2 v7 h)
    have v10 : col 8 ≠ 0 := fun h => clause143 h v8
    have v11 : col 8 ≠ 2 := fun h => clause148 h v9
    exact clause9 v10 v2 v11
  have clause416 : col 8 = 1 → col 39 ≠ 1 → col 47 ≠ 2 → col 48 ≠ 0 → col 40 ≠ 0 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 3 ≠ 1 := fun h => clause396 h
    have v1 : col 30 ≠ 1 := fun h => clause144 h0 h
    have v2 : col 40 ≠ 1 := fun h => clause147 h0 h
    have v3 : col 40 = 2 := Classical.byContradiction (fun h => clause41 h4 v2 h)
    have v4 : col 39 ≠ 2 := fun h => clause364 h v3
    have v5 : col 39 = 0 := Classical.byContradiction (fun h => clause40 h h1 v4)
    have v6 : col 30 ≠ 0 := fun h => clause341 h v5
    have v7 : col 47 ≠ 0 := fun h => clause365 v5 h
    have v8 : col 30 = 2 := Classical.byContradiction (fun h => clause31 v6 v1 h)
    have v9 : col 47 = 1 := Classical.byContradiction (fun h => clause48 v7 h h2)
    have v10 : col 27 ≠ 2 := fun h => clause322 h v8
    have v11 : col 27 ≠ 1 := fun h => clause324 h v9
    have v12 : col 48 ≠ 1 := fun h => clause384 v9 h
    have v13 : col 27 = 0 := Classical.byContradiction (fun h => clause28 h v11 v10)
    have v14 : col 48 = 2 := Classical.byContradiction (fun h => clause49 h3 v12 h)
    have v15 : col 3 ≠ 0 := fun h => clause83 h v13
    have v16 : col 3 ≠ 2 := fun h => clause91 h v14
    exact clause4 v15 v0 v16
  have clause417 : col 36 = 0 → col 40 ≠ 0 → col 10 ≠ 0 → col 34 ≠ 0 → col 29 ≠ 1 → col 12 = 1 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 46 ≠ 1 := fun h => clause195 h5 h
    have v1 : col 42 ≠ 1 := fun h => clause192 h5 h
    have v2 : col 21 ≠ 1 := fun h => clause186 h5 h
    have v3 : col 16 ≠ 0 := fun h => clause230 h h0
    have v4 : col 20 ≠ 0 := fun h => clause266 h h0
    have v5 : col 11 = 2 := Classical.byContradiction (fun h => clause415 h v3 h1 h2 h3 h5)
    have v6 : col 8 ≠ 2 := fun h => clause142 h v5
    have v7 : col 16 ≠ 2 := fun h => clause172 v5 h
    have v8 : col 29 ≠ 2 := fun h => clause175 v5 h
    have v9 : col 42 ≠ 2 := fun h => clause181 v5 h
    have v10 : col 16 = 1 := Classical.byContradiction (fun h => clause17 v3 h v7)
    have v11 : col 29 = 0 := Classical.byContradiction (fun h => clause30 h h4 v8)
    have v12 : col 42 = 0 := Classical.byContradiction (fun h => clause43 h v1 v9)
    have v13 : col 6 ≠ 1 := fun h => clause117 h v10
    have v14 : col 7 ≠ 1 := fun h => clause129 h v10
    have v15 : col 13 ≠ 0 := fun h => clause203 h v11
    have v16 : col 14 ≠ 0 := fun h => clause218 h v11
    have v17 : col 6 ≠ 0 := fun h => clause119 h v12
    have v18 : col 48 ≠ 0 := fun h => clause371 v12 h
    have v19 : col 6 = 2 := Classical.byContradiction (fun h => clause7 v17 v13 h)
    have v20 : col 10 ≠ 2 := fun h => clause115 v19 h
    have v21 : col 47 ≠ 2 := fun h => clause124 v19 h
    have v22 : col 10 = 1 := Classical.byContradiction (fun h => clause11 h2 h v20)
    have v23 : col 25 ≠ 1 := fun h => clause159 v22 h
    have v24 : col 39 ≠ 1 := fun h => clause168 v22 h
    have v25 : col 8 ≠ 1 := fun h => clause416 h v24 v21 v18 h1
    have v26 : col 8 = 0 := Classical.byContradiction (fun h => clause9 h v25 v6)
    have v27 : col 7 ≠ 0 := fun h => clause125 h v26
    have v28 : col 7 = 2 := Classical.byContradiction (fun h => clause8 v27 v14 h)
    have v29 : col 21 ≠ 2 := fun h => clause133 v28 h
    have v30 : col 34 ≠ 2 := fun h => clause136 v28 h
    have v31 : col 21 = 0 := Classical.byContradiction (fun h => clause22 h v2 v29)
    have v32 : col 34 = 1 := Classical.byContradiction (fun h => clause35 h3 h v30)
    have v33 : col 25 ≠ 0 := fun h => clause272 v31 h
    have v34 : col 13 ≠ 1 := fun h => clause210 h v32
    have v35 : col 25 = 2 := Classical.byContradiction (fun h => clause26 v33 v23 h)
    have v36 : col 13 = 2 := Classical.byContradiction (fun h => clause14 v15 v34 h)
    have v37 : col 20 ≠ 2 := fun h => clause262 h v35
    have v38 : col 46 ≠ 2 := fun h => clause313 v35 h
    have v39 : col 15 ≠ 2 := fun h => clause202 v36 h
    have v40 : col 20 = 1 := Classical.byContradiction (fun h => clause21 v4 h v37)
    have v41 : col 46 = 0 := Classical.byContradiction (fun h => clause47 h v0 v38)
    have v42 : col 44 ≠ 1 := fun h => clause270 v40 h
    have v43 : col 15 ≠ 0 := fun h => clause227 h v41
    have v44 : col 44 ≠ 0 := fun h => clause377 h v41
    have v45 : col 15 = 1 := Classical.byContradiction (fun h => clause16 v43 h v39)
    have v46 : col 44 = 2 := Classical.byContradiction (fun h => clause45 v44 v42 h)
    have v47 : col 14 ≠ 1 := fun h => clause216 h v45
    have v48 : col 14 ≠ 2 := fun h => clause226 h v46
    exact clause15 v16 v47 v48
  have clause418 : col 27 = 2 → col 47 ≠ 0 → col 6 ≠ 2 → col 42 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 47 ≠ 2 := fun h => clause325 h0 h
    have v1 : col 48 = 2 := Classical.byContradiction (fun h => clause408 h0 h h1)
    have v2 : col 47 = 1 := Classical.byContradiction (fun h => clause48 h1 h v0)
    have v3 : col 42 ≠ 2 := fun h => clause373 h v1
    have v4 : col 6 ≠ 1 := fun h => clause123 h v2
    have v5 : col 42 = 0 := Classical.byContradiction (fun h => clause43 h h3 v3)
    have v6 : col 6 = 0 := Classical.byContradiction (fun h => clause7 h v4 h2)
    exact clause119 v6 v5
  have clause419 : col 30 = 2 → col 8 ≠ 1 → col 35 ≠ 0 → col 7 ≠ 2 → False := by
    intro h0 h1 h2 h3
    have v0 : col 8 ≠ 2 := fun h => clause145 h h0
    have v1 : col 35 ≠ 2 := fun h => clause340 h0 h
    have v2 : col 8 = 0 := Classical.byContradiction (fun h => clause9 h h1 v0)
    have v3 : col 35 = 1 := Classical.byContradiction (fun h => clause36 h2 h v1)
    have v4 : col 7 ≠ 0 := fun h => clause125 h v2
    have v5 : col 7 ≠ 1 := fun h => clause138 h v3
    exact clause8 v4 v5 h3
  have clause420 : col 39 = 0 → col 30 ≠ 2 → col 35 ≠ 0 → col 6 ≠ 2 → col 42 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 9 ≠ 1 := fun h => clause397 h
    have v1 : col 30 ≠ 0 := fun h => clause341 h h0
    have v2 : col 47 ≠ 0 := fun h => clause365 h0 h
    have v3 : col 27 ≠ 2 := fun h => clause418 h v2 h3 h4
    have v4 : col 30 = 1 := Classical.byContradiction (fun h => clause31 v1 h h1)
    have v5 : col 27 ≠ 1 := fun h => clause321 h v4
    have v6 : col 35 ≠ 1 := fun h => clause339 v4 h
    have v7 : col 27 = 0 := Classical.byContradiction (fun h => clause28 h v5 v3)
    have v8 : col 35 = 2 := Classical.byContradiction (fun h => clause36 h2 v6 h)
    have v9 : col 9 ≠ 0 := fun h => clause149 h v7
    have v10 : col 9 ≠ 2 := fun h => clause154 h v8
    exact clause10 v9 v0 v10
  have clause421 : col 8 ≠ 1 → col 35 ≠ 0 → col 7 ≠ 2 → col 39 ≠ 2 → col 6 ≠ 2 → col 40 ≠ 0 → col 42 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 30 ≠ 2 := fun h => clause419 h h0 h1 h2
    have v1 : col 39 ≠ 0 := fun h => clause420 h v0 h1 h4 h6
    have v2 : col 39 = 1 := Classical.byContradiction (fun h => clause40 v1 h h3)
    have v3 : col 30 ≠ 1 := fun h => clause342 h v2
    have v4 : col 40 ≠ 1 := fun h => clause363 v2 h
    have v5 : col 30 = 0 := Classical.byContradiction (fun h => clause31 h v3 v0)
    have v6 : col 40 = 2 := Classical.byContradiction (fun h => clause41 h5 v4 h)
    have v7 : col 8 ≠ 0 := fun h => clause143 h v5
    have v8 : col 8 ≠ 2 := fun h => clause148 h v6
    exact clause9 v7 h0 v8
  have clause422 : col 50 = 2 → col 38 ≠ 1 → col 29 ≠ 1 → col 12 = 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 19 ≠ 1 := fun h => clause399 h
    have v1 : col 42 ≠ 1 := fun h => clause192 h3 h
    have v2 : col 31 ≠ 1 := fun h => clause189 h3 h
    have v3 : col 19 ≠ 2 := fun h => clause259 h h0
    have v4 : col 36 ≠ 2 := fun h => clause355 h h0
    have v5 : col 38 ≠ 2 := fun h => clause361 h h0
    have v6 : col 19 = 0 := Classical.byContradiction (fun h => clause20 h v0 v3)
    have v7 : col 38 = 0 := Classical.byContradiction (fun h => clause39 h h1 v5)
    have v8 : col 34 ≠ 0 := fun h => clause251 v6 h
    have v9 : col 10 ≠ 0 := fun h => clause164 h v7
    have v10 : col 40 ≠ 0 := fun h => clause356 v7 h
    have v11 : col 36 ≠ 0 := fun h => clause417 h v10 v9 v8 h2 h3
    have v12 : col 36 = 1 := Classical.byContradiction (fun h => clause37 v11 h v4)
    have v13 : col 10 ≠ 1 := fun h => clause162 h v12
    have v14 : col 16 ≠ 1 := fun h => clause231 h v12
    have v15 : col 34 ≠ 1 := fun h => clause348 h v12
    have v16 : col 10 = 2 := Classical.byContradiction (fun h => clause11 v9 v13 h)
    have v17 : col 34 = 2 := Classical.byContradiction (fun h => clause35 v8 v15 h)
    have v18 : col 6 ≠ 2 := fun h => clause115 h v16
    have v19 : col 39 ≠ 2 := fun h => clause169 v16 h
    have v20 : col 7 ≠ 2 := fun h => clause136 h v17
    have v21 : col 35 ≠ 0 := fun h => clause405 h v20 v8
    have v22 : col 8 = 1 := Classical.byContradiction (fun h => clause421 h v21 v20 v19 v18 v10 v1)
    have v23 : col 7 ≠ 1 := fun h => clause126 h v22
    have v24 : col 11 = 2 := Classical.byContradiction (fun h => clause406 v22 h v10 v2)
    have v25 : col 7 = 0 := Classical.byContradiction (fun h => clause8 h v23 v20)
    have v26 : col 16 ≠ 2 := fun h => clause172 v24 h
    have v27 : col 16 ≠ 0 := fun h => clause128 v25 h
    exact clause17 v27 v14 v26
  have clause423 : col 10 = 2 → col 34 ≠ 0 → col 38 ≠ 1 → col 29 ≠ 1 → col 12 = 1 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 50 ≠ 0 := fun h => clause395 h
    have v1 : col 50 ≠ 2 := fun h => clause422 h h2 h3 h4
    have v2 : col 50 = 1 := Classical.byContradiction (fun h => clause51 v0 h v1)
    have v3 : col 36 ≠ 1 := fun h => clause354 h v2
    have v4 : col 36 ≠ 2 := fun h => clause163 h0 h
    have v5 : col 38 ≠ 2 := fun h => clause166 h0 h
    have v6 : col 36 = 0 := Classical.byContradiction (fun h => clause37 h v3 v4)
    have v7 : col 38 = 0 := Classical.byContradiction (fun h => clause39 h h2 v5)
    have v8 : col 10 ≠ 0 := fun h => clause161 h v6
    have v9 : col 40 = 0 := Classical.byContradiction (fun h => clause417 v6 h v8 h1 h3 h4)
    exact clause356 v7 v9
  have clause424 : col 10 = 1 → col 48 ≠ 2 → col 39 ≠ 0 → col 6 ≠ 2 → col 30 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 6 ≠ 1 := fun h => clause114 h h0
    have v1 : col 39 ≠ 1 := fun h => clause168 h0 h
    have v2 : col 6 = 0 := Classical.byContradiction (fun h => clause7 h v0 h3)
    have v3 : col 39 = 2 := Classical.byContradiction (fun h => clause40 h2 v1 h)
    have v4 : col 47 ≠ 0 := fun h => clause122 v2 h
    have v5 : col 30 ≠ 2 := fun h => clause343 h v3
    have v6 : col 30 ≠ 0 := fun h => clause407 h v1 h1 v4
    exact clause31 v6 h4 v5
  have clause425 : col 10 = 0 → col 6 ≠ 2 → col 16 ≠ 0 → col 36 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 6 ≠ 0 := fun h => clause113 h h0
    have v1 : col 36 ≠ 0 := fun h => clause161 h0 h
    have v2 : col 6 = 1 := Classical.byContradiction (fun h => clause7 v0 h h1)
    have v3 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v1 h3 h)
    have v4 : col 16 ≠ 1 := fun h => clause117 v2 h
    have v5 : col 16 ≠ 2 := fun h => clause232 h v3
    exact clause17 h2 v4 v5
  have clause426 : col 6 ≠ 2 → col 16 ≠ 0 → col 10 ≠ 2 → col 8 = 1 → col 36 ≠ 1 → col 42 ≠ 1 → col 31 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 30 ≠ 1 := fun h => clause144 h3 h
    have v1 : col 10 ≠ 0 := fun h => clause425 h h0 h1 h4
    have v2 : col 10 = 1 := Classical.byContradiction (fun h => clause11 v1 h h2)
    have v3 : col 6 ≠ 1 := fun h => clause114 h v2
    have v4 : col 6 = 0 := Classical.byContradiction (fun h => clause7 h v3 h0)
    have v5 : col 42 ≠ 0 := fun h => clause119 v4 h
    have v6 : col 42 = 2 := Classical.byContradiction (fun h => clause43 v5 h5 h)
    have v7 : col 11 ≠ 2 := fun h => clause181 h v6
    have v8 : col 48 ≠ 2 := fun h => clause373 v6 h
    have v9 : col 40 = 0 := Classical.byContradiction (fun h => clause406 h3 v7 h h6)
    have v10 : col 39 = 0 := Classical.byContradiction (fun h => clause424 v2 v8 h h0 v0)
    exact clause362 v10 v9
  have clause427 : col 16 ≠ 0 → col 10 ≠ 2 → col 8 = 1 → col 36 ≠ 1 → col 38 ≠ 1 → col 42 ≠ 1 → col 31 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 40 ≠ 1 := fun h => clause147 h2 h
    have v1 : col 6 = 2 := Classical.byContradiction (fun h => clause426 h h0 h1 h2 h3 h5 h6)
    have v2 : col 42 ≠ 2 := fun h => clause121 v1 h
    have v3 : col 47 ≠ 2 := fun h => clause124 v1 h
    have v4 : col 11 = 2 := Classical.byContradiction (fun h => clause412 v1 h h0 h5)
    have v5 : col 42 = 0 := Classical.byContradiction (fun h => clause43 h h5 v2)
    have v6 : col 31 ≠ 2 := fun h => clause178 v4 h
    have v7 : col 48 ≠ 0 := fun h => clause371 v5 h
    have v8 : col 31 = 0 := Classical.byContradiction (fun h => clause32 h h6 v6)
    have v9 : col 40 ≠ 0 := fun h => clause344 v8 h
    have v10 : col 40 = 2 := Classical.byContradiction (fun h => clause41 v9 v0 h)
    have v11 : col 39 = 1 := Classical.byContradiction (fun h => clause416 h2 h v3 v7 v9)
    have v12 : col 38 ≠ 2 := fun h => clause358 h v10
    have v13 : col 10 ≠ 1 := fun h => clause168 h v11
    have v14 : col 38 = 0 := Classical.byContradiction (fun h => clause39 h h4 v12)
    have v15 : col 10 = 0 := Classical.byContradiction (fun h => clause11 h v13 h1)
    exact clause164 v15 v14
  have clause428 : col 10 ≠ 2 → col 8 = 1 → col 36 ≠ 1 → col 38 ≠ 1 → col 42 ≠ 1 → col 31 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 40 ≠ 1 := fun h => clause147 h1 h
    have v1 : col 11 ≠ 1 := fun h => clause141 h1 h
    have v2 : col 16 = 0 := Classical.byContradiction (fun h => clause427 h h0 h1 h2 h3 h4 h5)
    have v3 : col 6 ≠ 0 := fun h => clause116 h v2
    have v4 : col 11 ≠ 0 := fun h => clause170 h v2
    have v5 : col 11 = 2 := Classical.byContradiction (fun h => clause12 v4 v1 h)
    have v6 : col 31 ≠ 2 := fun h => clause178 v5 h
    have v7 : col 42 ≠ 2 := fun h => clause181 v5 h
    have v8 : col 31 = 0 := Classical.byContradiction (fun h => clause32 h h5 v6)
    have v9 : col 42 = 0 := Classical.byContradiction (fun h => clause43 h h4 v7)
    have v10 : col 40 ≠ 0 := fun h => clause344 v8 h
    have v11 : col 48 ≠ 0 := fun h => clause371 v9 h
    have v12 : col 40 = 2 := Classical.byContradiction (fun h => clause41 v10 v0 h)
    have v13 : col 38 ≠ 2 := fun h => clause358 h v12
    have v14 : col 38 = 0 := Classical.byContradiction (fun h => clause39 h h3 v13)
    have v15 : col 10 ≠ 0 := fun h => clause164 h v14
    have v16 : col 10 = 1 := Classical.byContradiction (fun h => clause11 v15 h h0)
    have v17 : col 6 ≠ 1 := fun h => clause114 h v16
    have v18 : col 39 ≠ 1 := fun h => clause168 v16 h
    have v19 : col 6 = 2 := Classical.byContradiction (fun h => clause7 v3 v17 h)
    have v20 : col 47 = 2 := Classical.byContradiction (fun h => clause416 h1 v18 h v11 v10)
    exact clause124 v19 v20
  have clause429 : col 10 = 2 → col 38 ≠ 1 → col 29 ≠ 1 → col 12 = 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 50 ≠ 0 := fun h => clause395 h
    have v1 : col 50 ≠ 2 := fun h => clause422 h h1 h2 h3
    have v2 : col 50 = 1 := Classical.byContradiction (fun h => clause51 v0 h v1)
    have v3 : col 36 ≠ 1 := fun h => clause354 h v2
    have v4 : col 36 ≠ 2 := fun h => clause163 h0 h
    have v5 : col 34 = 0 := Classical.byContradiction (fun h => clause423 h0 h h1 h2 h3)
    have v6 : col 36 = 0 := Classical.byContradiction (fun h => clause37 h v3 v4)
    exact clause347 v5 v6
  have clause430 : col 6 = 0 → col 16 ≠ 2 → col 7 ≠ 0 → col 8 ≠ 1 → col 42 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 16 ≠ 0 := fun h => clause116 h0 h
    have v1 : col 42 ≠ 0 := fun h => clause119 h0 h
    have v2 : col 16 = 1 := Classical.byContradiction (fun h => clause17 v0 h h1)
    have v3 : col 42 = 2 := Classical.byContradiction (fun h => clause43 v1 h4 h)
    have v4 : col 7 ≠ 1 := fun h => clause129 h v2
    have v5 : col 11 ≠ 1 := fun h => clause171 h v2
    have v6 : col 11 ≠ 2 := fun h => clause181 h v3
    have v7 : col 7 = 2 := Classical.byContradiction (fun h => clause8 h2 v4 h)
    have v8 : col 11 = 0 := Classical.byContradiction (fun h => clause12 h v5 v6)
    have v9 : col 8 ≠ 2 := fun h => clause127 v7 h
    have v10 : col 8 ≠ 0 := fun h => clause140 h v8
    exact clause9 v10 h3 v9
  have clause431 : col 27 = 2 → col 30 ≠ 0 → col 35 ≠ 2 → False := by
    intro h0 h1 h2
    have v0 : col 9 ≠ 1 := fun h => clause397 h
    have v1 : col 9 ≠ 2 := fun h => clause151 h h0
    have v2 : col 30 ≠ 2 := fun h => clause322 h0 h
    have v3 : col 9 = 0 := Classical.byContradiction (fun h => clause10 h v0 v1)
    have v4 : col 30 = 1 := Classical.byContradiction (fun h => clause31 h1 h v2)
    have v5 : col 35 ≠ 0 := fun h => clause152 v3 h
    have v6 : col 35 ≠ 1 := fun h => clause339 v4 h
    exact clause36 v5 v6 h2
  have clause432 : col 27 = 0 → col 48 ≠ 0 → col 47 ≠ 2 → False := by
    intro h0 h1 h2
    have v0 : col 3 ≠ 1 := fun h => clause396 h
    have v1 : col 3 ≠ 0 := fun h => clause83 h h0
    have v2 : col 47 ≠ 0 := fun h => clause323 h0 h
    have v3 : col 3 = 2 := Classical.byContradiction (fun h => clause4 v1 v0 h)
    have v4 : col 47 = 1 := Classical.byContradiction (fun h => clause48 v2 h h2)
    have v5 : col 48 ≠ 2 := fun h => clause91 v3 h
    have v6 : col 48 ≠ 1 := fun h => clause384 v4 h
    exact clause49 h1 v6 v5
  have clause433 : col 30 ≠ 0 → col 27 ≠ 0 → col 47 ≠ 2 → col 39 ≠ 1 → col 35 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 27 ≠ 2 := fun h => clause431 h h0 h4
    have v1 : col 27 = 1 := Classical.byContradiction (fun h => clause28 h1 h v0)
    have v2 : col 30 ≠ 1 := fun h => clause321 v1 h
    have v3 : col 47 ≠ 1 := fun h => clause324 v1 h
    have v4 : col 30 = 2 := Classical.byContradiction (fun h => clause31 h0 v2 h)
    have v5 : col 47 = 0 := Classical.byContradiction (fun h => clause48 h v3 h2)
    have v6 : col 39 ≠ 2 := fun h => clause343 v4 h
    have v7 : col 39 ≠ 0 := fun h => clause365 h v5
    exact clause40 v7 h3 v6
  have clause434 : col 30 = 0 → col 34 = 0 → col 8 ≠ 1 → False := by
    intro h0 h1 h2
    have v0 : col 24 ≠ 1 := fun h => clause401 h
    have v1 : col 24 ≠ 0 := fun h => clause299 h h1
    have v2 : col 24 = 2 := Classical.byContradiction (fun h => clause25 v1 v0 h)
    have v3 : col 35 ≠ 2 := fun h => clause304 v2 h
    have v4 : col 7 ≠ 0 := fun h => clause134 h h1
    have v5 : col 8 ≠ 0 := fun h => clause143 h h0
    have v6 : col 35 ≠ 0 := fun h => clause338 h0 h
    have v7 : col 8 = 2 := Classical.byContradiction (fun h => clause9 v5 h2 h)
    have v8 : col 35 = 1 := Classical.byContradiction (fun h => clause36 v6 h v3)
    have v9 : col 7 ≠ 2 := fun h => clause127 h v7
    have v10 : col 7 ≠ 1 := fun h => clause138 h v8
    exact clause8 v4 v10 v9
  have clause435 : col 39 = 1 → col 40 ≠ 0 → col 10 ≠ 2 → col 38 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 10 ≠ 1 := fun h => clause168 h h0
    have v1 : col 40 ≠ 1 := fun h => clause363 h0 h
    have v2 : col 10 = 0 := Classical.byContradiction (fun h => clause11 h v0 h2)
    have v3 : col 40 = 2 := Classical.byContradiction (fun h => clause41 h1 v1 h)
    have v4 : col 38 ≠ 0 := fun h => clause164 v2 h
    have v5 : col 38 ≠ 2 := fun h => clause358 h v3
    exact clause39 v4 h3 v5
  have clause436 : col 27 ≠ 0 → col 30 ≠ 0 → col 6 ≠ 0 → col 35 ≠ 2 → col 8 ≠ 1 → col 10 ≠ 2 → col 38 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 27 ≠ 2 := fun h => clause431 h h1 h3
    have v1 : col 27 = 1 := Classical.byContradiction (fun h => clause28 h0 h v0)
    have v2 : col 30 ≠ 1 := fun h => clause321 v1 h
    have v3 : col 30 = 2 := Classical.byContradiction (fun h => clause31 h1 v2 h)
    have v4 : col 8 ≠ 2 := fun h => clause145 h v3
    have v5 : col 39 ≠ 2 := fun h => clause343 v3 h
    have v6 : col 8 = 0 := Classical.byContradiction (fun h => clause9 h h4 v4)
    have v7 : col 40 ≠ 0 := fun h => clause146 v6 h
    have v8 : col 39 ≠ 1 := fun h => clause435 h v7 h5 h6
    have v9 : col 47 = 2 := Classical.byContradiction (fun h => clause433 h1 h0 h v8 h3)
    have v10 : col 39 = 0 := Classical.byContradiction (fun h => clause40 h v8 v5)
    have v11 : col 6 ≠ 2 := fun h => clause124 h v9
    have v12 : col 10 ≠ 0 := fun h => clause167 h v10
    have v13 : col 6 = 1 := Classical.byContradiction (fun h => clause7 h2 h v11)
    have v14 : col 10 = 1 := Classical.byContradiction (fun h => clause11 v12 h h5)
    exact clause114 v13 v14
  have clause437 : col 39 = 1 → col 30 ≠ 0 → col 8 ≠ 1 → col 10 ≠ 2 → col 38 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 30 ≠ 1 := fun h => clause342 h h0
    have v1 : col 40 = 0 := Classical.byContradiction (fun h => clause435 h0 h h3 h4)
    have v2 : col 30 = 2 := Classical.byContradiction (fun h => clause31 h1 v0 h)
    have v3 : col 8 ≠ 0 := fun h => clause146 h v1
    have v4 : col 8 ≠ 2 := fun h => clause145 h v2
    exact clause9 v3 h2 v4
  have clause438 : col 47 ≠ 2 → col 27 = 0 → col 6 ≠ 0 → col 42 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 47 ≠ 0 := fun h => clause323 h1 h
    have v1 : col 47 = 1 := Classical.byContradiction (fun h => clause48 v0 h h0)
    have v2 : col 48 = 0 := Classical.byContradiction (fun h => clause432 h1 h h0)
    have v3 : col 6 ≠ 1 := fun h => clause123 h v1
    have v4 : col 42 ≠ 0 := fun h => clause371 h v2
    have v5 : col 6 = 2 := Classical.byContradiction (fun h => clause7 h2 v3 h)
    have v6 : col 42 = 2 := Classical.byContradiction (fun h => clause43 v4 h3 h)
    exact clause121 v5 v6
  have clause439 : col 34 = 0 → col 8 ≠ 1 → col 10 ≠ 2 → col 36 ≠ 1 → col 38 ≠ 1 → col 42 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 24 ≠ 1 := fun h => clause401 h
    have v1 : col 7 ≠ 0 := fun h => clause134 h h0
    have v2 : col 24 ≠ 0 := fun h => clause299 h h0
    have v3 : col 36 ≠ 0 := fun h => clause347 h0 h
    have v4 : col 24 = 2 := Classical.byContradiction (fun h => clause25 v2 v0 h)
    have v5 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v3 h3 h)
    have v6 : col 35 ≠ 2 := fun h => clause304 v4 h
    have v7 : col 16 ≠ 2 := fun h => clause232 h v5
    have v8 : col 6 ≠ 0 := fun h => clause430 h v7 v1 h1 h5
    have v9 : col 30 ≠ 0 := fun h => clause434 h h0 h1
    have v10 : col 27 = 0 := Classical.byContradiction (fun h => clause436 h v9 v8 v6 h1 h2 h4)
    have v11 : col 39 ≠ 1 := fun h => clause437 h v9 h1 h2 h4
    have v12 : col 47 = 2 := Classical.byContradiction (fun h => clause438 h v10 v8 h5)
    have v13 : col 6 ≠ 2 := fun h => clause124 h v12
    have v14 : col 39 ≠ 2 := fun h => clause367 h v12
    have v15 : col 6 = 1 := Classical.byContradiction (fun h => clause7 v8 h v13)
    have v16 : col 39 = 0 := Classical.byContradiction (fun h => clause40 h v11 v14)
    have v17 : col 10 ≠ 1 := fun h => clause114 v15 h
    have v18 : col 10 ≠ 0 := fun h => clause167 h v16
    exact clause11 v18 v17 h2
  have clause440 : col 6 = 0 → col 39 = 0 → col 34 ≠ 0 → col 12 = 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 40 ≠ 0 := fun h => clause362 h1 h
    have v1 : col 10 ≠ 0 := fun h => clause167 h h1
    have v2 : col 42 ≠ 1 := fun h => clause192 h3 h
    have v3 : col 16 ≠ 0 := fun h => clause116 h0 h
    have v4 : col 42 ≠ 0 := fun h => clause119 h0 h
    have v5 : col 11 = 2 := Classical.byContradiction (fun h => clause415 h v3 v0 v1 h2 h3)
    have v6 : col 42 = 2 := Classical.byContradiction (fun h => clause43 v4 v2 h)
    exact clause181 v5 v6
  have clause441 : col 39 = 0 → col 30 ≠ 0 → col 38 ≠ 1 → col 29 ≠ 1 → col 12 = 1 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 50 ≠ 0 := fun h => clause395 h
    have v1 : col 42 ≠ 1 := fun h => clause192 h4 h
    have v2 : col 50 ≠ 2 := fun h => clause422 h h2 h3 h4
    have v3 : col 50 = 1 := Classical.byContradiction (fun h => clause51 v0 h v2)
    have v4 : col 36 ≠ 1 := fun h => clause354 h v3
    have v5 : col 10 ≠ 2 := fun h => clause429 h h2 h3 h4
    have v6 : col 31 ≠ 1 := fun h => clause189 h4 h
    have v7 : col 8 ≠ 1 := fun h => clause428 v5 h v4 h2 v1 v6
    have v8 : col 34 ≠ 0 := fun h => clause439 h v7 v5 v4 h2 v1
    have v9 : col 10 ≠ 0 := fun h => clause167 h h0
    have v10 : col 40 ≠ 0 := fun h => clause362 h0 h
    have v11 : col 10 = 1 := Classical.byContradiction (fun h => clause11 v9 h v5)
    have v12 : col 36 ≠ 0 := fun h => clause417 h v10 v9 v8 h3 h4
    have v13 : col 6 ≠ 1 := fun h => clause114 h v11
    have v14 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v12 v4 h)
    have v15 : col 34 ≠ 2 := fun h => clause349 h v14
    have v16 : col 34 = 1 := Classical.byContradiction (fun h => clause35 v8 h v15)
    have v17 : col 7 ≠ 1 := fun h => clause135 h v16
    have v18 : col 6 ≠ 0 := fun h => clause440 h h0 v8 h4
    have v19 : col 6 = 2 := Classical.byContradiction (fun h => clause7 v18 v13 h)
    have v20 : col 47 ≠ 2 := fun h => clause124 v19 h
    have v21 : col 27 ≠ 0 := fun h => clause438 v20 h v18 v1
    have v22 : col 35 = 2 := Classical.byContradiction (fun h => clause436 v21 h1 v18 h v7 v5 h2)
    have v23 : col 7 ≠ 2 := fun h => clause139 h v22
    have v24 : col 7 = 0 := Classical.byContradiction (fun h => clause8 h v17 v23)
    have v25 : col 8 ≠ 0 := fun h => clause125 v24 h
    have v26 : col 16 ≠ 0 := fun h => clause128 v24 h
    have v27 : col 8 = 2 := Classical.byContradiction (fun h => clause9 v25 v7 h)
    have v28 : col 11 = 2 := Classical.byContradiction (fun h => clause412 v19 h v26 v1)
    exact clause142 v27 v28
  have clause442 : col 7 = 0 → col 6 = 2 → col 8 ≠ 1 → col 42 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 8 ≠ 0 := fun h => clause125 h0 h
    have v1 : col 16 ≠ 0 := fun h => clause128 h0 h
    have v2 : col 8 = 2 := Classical.byContradiction (fun h => clause9 v0 h2 h)
    have v3 : col 11 = 2 := Classical.byContradiction (fun h => clause412 h1 h v1 h3)
    exact clause142 v2 v3
  have clause443 : col 6 = 2 → col 47 ≠ 2 → col 30 ≠ 0 → col 8 ≠ 1 → col 10 ≠ 2 → col 36 ≠ 1 → col 38 ≠ 1 → col 42 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have v0 : col 34 ≠ 0 := fun h => clause439 h h3 h4 h5 h6 h7
    have v1 : col 16 ≠ 2 := fun h => clause118 h0 h
    have v2 : col 42 ≠ 2 := fun h => clause121 h0 h
    have v3 : col 42 = 0 := Classical.byContradiction (fun h => clause43 h h7 v2)
    have v4 : col 6 ≠ 0 := fun h => clause119 h v3
    have v5 : col 27 ≠ 0 := fun h => clause438 h1 h v4 h7
    have v6 : col 35 = 2 := Classical.byContradiction (fun h => clause436 v5 h2 v4 h h3 h4 h6)
    have v7 : col 7 ≠ 2 := fun h => clause139 h v6
    have v8 : col 7 ≠ 0 := fun h => clause442 h h0 h3 h7
    have v9 : col 7 = 1 := Classical.byContradiction (fun h => clause8 v8 h v7)
    have v10 : col 16 ≠ 1 := fun h => clause129 v9 h
    have v11 : col 34 ≠ 1 := fun h => clause135 v9 h
    have v12 : col 16 = 0 := Classical.byContradiction (fun h => clause17 h v10 v1)
    have v13 : col 34 = 2 := Classical.byContradiction (fun h => clause35 v0 v11 h)
    have v14 : col 36 ≠ 0 := fun h => clause230 v12 h
    have v15 : col 36 ≠ 2 := fun h => clause349 v13 h
    exact clause37 v14 h5 v15
  have clause444 : col 16 = 0 → col 47 ≠ 2 → col 30 ≠ 0 → col 8 ≠ 1 → col 10 ≠ 2 → col 36 ≠ 1 → col 38 ≠ 1 → col 42 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have v0 : col 34 ≠ 0 := fun h => clause439 h h3 h4 h5 h6 h7
    have v1 : col 6 ≠ 0 := fun h => clause116 h h0
    have v2 : col 7 ≠ 0 := fun h => clause128 h h0
    have v3 : col 36 ≠ 0 := fun h => clause230 h0 h
    have v4 : col 27 ≠ 0 := fun h => clause438 h1 h v1 h7
    have v5 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v3 h5 h)
    have v6 : col 35 = 2 := Classical.byContradiction (fun h => clause436 v4 h2 v1 h h3 h4 h6)
    have v7 : col 34 ≠ 2 := fun h => clause349 h v5
    have v8 : col 7 ≠ 2 := fun h => clause139 h v6
    have v9 : col 34 = 1 := Classical.byContradiction (fun h => clause35 v0 h v7)
    have v10 : col 7 = 1 := Classical.byContradiction (fun h => clause8 v2 h v8)
    exact clause135 v10 v9
  have clause445 : col 30 ≠ 0 → col 38 ≠ 1 → col 29 ≠ 1 → col 12 = 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 50 ≠ 0 := fun h => clause395 h
    have v1 : col 9 ≠ 1 := fun h => clause397 h
    have v2 : col 42 ≠ 1 := fun h => clause192 h3 h
    have v3 : col 50 ≠ 2 := fun h => clause422 h h1 h2 h3
    have v4 : col 50 = 1 := Classical.byContradiction (fun h => clause51 v0 h v3)
    have v5 : col 36 ≠ 1 := fun h => clause354 h v4
    have v6 : col 10 ≠ 2 := fun h => clause429 h h1 h2 h3
    have v7 : col 31 ≠ 1 := fun h => clause189 h3 h
    have v8 : col 8 ≠ 1 := fun h => clause428 v6 h v5 h1 v2 v7
    have v9 : col 34 ≠ 0 := fun h => clause439 h v8 v6 v5 h1 v2
    have v10 : col 39 ≠ 1 := fun h => clause437 h h0 v8 v6 h1
    have v11 : col 39 ≠ 0 := fun h => clause441 h h0 h1 h2 h3
    have v12 : col 39 = 2 := Classical.byContradiction (fun h => clause40 v11 v10 h)
    have v13 : col 30 ≠ 2 := fun h => clause343 h v12
    have v14 : col 47 ≠ 2 := fun h => clause367 v12 h
    have v15 : col 30 = 1 := Classical.byContradiction (fun h => clause31 h0 h v13)
    have v16 : col 27 ≠ 1 := fun h => clause321 h v15
    have v17 : col 35 ≠ 1 := fun h => clause339 v15 h
    have v18 : col 6 ≠ 2 := fun h => clause443 h v14 h0 v8 v6 v5 h1 v2
    have v19 : col 16 ≠ 0 := fun h => clause444 h v14 h0 v8 v6 v5 h1 v2
    have v20 : col 10 ≠ 0 := fun h => clause425 h v18 v19 v5
    have v21 : col 10 = 1 := Classical.byContradiction (fun h => clause11 v20 h v6)
    have v22 : col 6 ≠ 1 := fun h => clause114 h v21
    have v23 : col 6 = 0 := Classical.byContradiction (fun h => clause7 h v22 v18)
    have v24 : col 42 ≠ 0 := fun h => clause119 v23 h
    have v25 : col 47 ≠ 0 := fun h => clause122 v23 h
    have v26 : col 42 = 2 := Classical.byContradiction (fun h => clause43 v24 v2 h)
    have v27 : col 27 ≠ 2 := fun h => clause418 h v25 v18 v2
    have v28 : col 11 ≠ 2 := fun h => clause181 h v26
    have v29 : col 27 = 0 := Classical.byContradiction (fun h => clause28 h v16 v27)
    have v30 : col 40 = 0 := Classical.byContradiction (fun h => clause415 v28 v19 h v20 v9 h3)
    have v31 : col 9 ≠ 0 := fun h => clause149 h v29
    have v32 : col 8 ≠ 0 := fun h => clause146 h v30
    have v33 : col 9 = 2 := Classical.byContradiction (fun h => clause10 v31 v1 h)
    have v34 : col 8 = 2 := Classical.byContradiction (fun h => clause9 v32 v8 h)
    have v35 : col 35 ≠ 2 := fun h => clause154 v33 h
    have v36 : col 7 ≠ 2 := fun h => clause127 h v34
    have v37 : col 35 = 0 := Classical.byContradiction (fun h => clause36 h v17 v35)
    exact clause405 v37 v36 v9
  have clause446 : col 16 ≠ 0 → col 30 ≠ 2 → col 11 ≠ 2 → col 27 ≠ 0 → col 10 ≠ 2 → col 36 ≠ 1 → col 42 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 6 ≠ 2 := fun h => clause412 h h2 h0 h6
    have v1 : col 10 ≠ 0 := fun h => clause425 h v0 h0 h5
    have v2 : col 10 = 1 := Classical.byContradiction (fun h => clause11 v1 h h4)
    have v3 : col 39 = 1 := Classical.byContradiction (fun h => clause414 h h1 h3 h2 h0 v1 h6)
    exact clause168 v2 v3
  have clause448 : col 16 = 0 → col 34 ≠ 0 → col 8 ≠ 1 → col 36 ≠ 1 → col 12 = 1 → col 38 ≠ 1 → col 28 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 31 ≠ 1 := fun h => clause189 h4 h
    have v1 : col 7 ≠ 0 := fun h => clause128 h h0
    have v2 : col 11 ≠ 0 := fun h => clause170 h h0
    have v3 : col 36 ≠ 0 := fun h => clause230 h0 h
    have v4 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v3 h3 h)
    have v5 : col 34 ≠ 2 := fun h => clause349 h v4
    have v6 : col 34 = 1 := Classical.byContradiction (fun h => clause35 h1 h v5)
    have v7 : col 7 ≠ 1 := fun h => clause135 h v6
    have v8 : col 7 = 2 := Classical.byContradiction (fun h => clause8 v1 v7 h)
    have v9 : col 8 ≠ 2 := fun h => clause127 v8 h
    have v10 : col 8 = 0 := Classical.byContradiction (fun h => clause9 h h2 v9)
    have v11 : col 30 ≠ 0 := fun h => clause143 v10 h
    have v12 : col 29 = 1 := Classical.byContradiction (fun h => clause445 v11 h5 h h4)
    have v13 : col 11 ≠ 1 := fun h => clause174 h v12
    have v14 : col 28 ≠ 1 := fun h => clause327 h v12
    have v15 : col 11 = 2 := Classical.byContradiction (fun h => clause12 v2 v13 h)
    have v16 : col 28 = 0 := Classical.byContradiction (fun h => clause29 h v14 h6)
    have v17 : col 31 ≠ 2 := fun h => clause178 v15 h
    have v18 : col 31 ≠ 0 := fun h => clause329 v16 h
    exact clause32 v18 v0 v17
  have clause449 : col 30 ≠ 0 → col 36 ≠ 1 → col 12 = 1 → col 38 ≠ 1 → col 10 ≠ 2 → col 28 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 9 ≠ 1 := fun h => clause397 h
    have v1 : col 31 ≠ 1 := fun h => clause189 h2 h
    have v2 : col 42 ≠ 1 := fun h => clause192 h2 h
    have v3 : col 8 ≠ 1 := fun h => clause428 h4 h h1 h3 v2 v1
    have v4 : col 34 ≠ 0 := fun h => clause439 h v3 h4 h1 h3 v2
    have v5 : col 16 ≠ 0 := fun h => clause448 h v4 v3 h1 h2 h3 h5
    have v6 : col 29 = 1 := Classical.byContradiction (fun h => clause445 h0 h3 h h2)
    have v7 : col 11 ≠ 1 := fun h => clause174 h v6
    have v8 : col 28 ≠ 1 := fun h => clause327 h v6
    have v9 : col 28 = 0 := Classical.byContradiction (fun h => clause29 h v8 h5)
    have v10 : col 31 ≠ 0 := fun h => clause329 v9 h
    have v11 : col 31 = 2 := Classical.byContradiction (fun h => clause32 v10 v1 h)
    have v12 : col 11 ≠ 2 := fun h => clause178 h v11
    have v13 : col 30 ≠ 2 := fun h => clause410 h v3 v12 v5 v4
    have v14 : col 11 = 0 := Classical.byContradiction (fun h => clause12 h v7 v12)
    have v15 : col 30 = 1 := Classical.byContradiction (fun h => clause31 h0 h v13)
    have v16 : col 27 = 0 := Classical.byContradiction (fun h => clause446 v5 v13 v12 h h4 h1 v2)
    have v17 : col 8 ≠ 0 := fun h => clause140 h v14
    have v18 : col 35 ≠ 1 := fun h => clause339 v15 h
    have v19 : col 9 ≠ 0 := fun h => clause149 h v16
    have v20 : col 8 = 2 := Classical.byContradiction (fun h => clause9 v17 v3 h)
    have v21 : col 9 = 2 := Classical.byContradiction (fun h => clause10 v19 v0 h)
    have v22 : col 7 ≠ 2 := fun h => clause127 h v20
    have v23 : col 35 ≠ 2 := fun h => clause154 v21 h
    have v24 : col 35 ≠ 0 := fun h => clause405 h v22 v4
    exact clause36 v24 v18 v23
  have clause450 : col 36 ≠ 1 → col 12 = 1 → col 38 ≠ 1 → col 10 ≠ 2 → col 28 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 42 ≠ 1 := fun h => clause192 h1 h
    have v1 : col 31 ≠ 1 := fun h => clause189 h1 h
    have v2 : col 8 ≠ 1 := fun h => clause428 h3 h h0 h2 v0 v1
    have v3 : col 34 ≠ 0 := fun h => clause439 h v2 h3 h0 h2 v0
    have v4 : col 16 ≠ 0 := fun h => clause448 h v3 v2 h0 h1 h2 h4
    have v5 : col 30 = 0 := Classical.byContradiction (fun h => clause449 h h0 h1 h2 h3 h4)
    have v6 : col 8 ≠ 0 := fun h => clause143 h v5
    have v7 : col 27 ≠ 0 := fun h => clause320 h v5
    have v8 : col 8 = 2 := Classical.byContradiction (fun h => clause9 v6 v2 h)
    have v9 : col 11 ≠ 2 := fun h => clause142 v8 h
    have v10 : col 30 ≠ 2 := fun h => clause145 v8 h
    exact clause446 v4 v10 v9 v7 h3 h0 v0
  have clause451 : col 36 = 1 → col 38 ≠ 1 → col 10 ≠ 2 → False := by
    intro h0 h1 h2
    have v0 : col 50 ≠ 0 := fun h => clause395 h
    have v1 : col 10 ≠ 1 := fun h => clause162 h h0
    have v2 : col 50 ≠ 1 := fun h => clause354 h0 h
    have v3 : col 10 = 0 := Classical.byContradiction (fun h => clause11 h v1 h2)
    have v4 : col 50 = 2 := Classical.byContradiction (fun h => clause51 v0 v2 h)
    have v5 : col 38 ≠ 0 := fun h => clause164 v3 h
    have v6 : col 38 ≠ 2 := fun h => clause361 h v4
    exact clause39 v5 h1 v6
  have clause453 : col 42 = 1 → col 11 ≠ 2 → col 31 ≠ 1 → col 40 ≠ 0 → col 39 ≠ 1 → col 48 ≠ 2 → col 36 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 8 ≠ 1 := fun h => clause406 h h1 h3 h2
    have v1 : col 11 ≠ 1 := fun h => clause180 h h0
    have v2 : col 48 ≠ 1 := fun h => clause372 h0 h
    have v3 : col 11 = 0 := Classical.byContradiction (fun h => clause12 h v1 h1)
    have v4 : col 48 = 0 := Classical.byContradiction (fun h => clause49 h v2 h5)
    have v5 : col 8 ≠ 0 := fun h => clause140 h v3
    have v6 : col 16 ≠ 0 := fun h => clause170 v3 h
    have v7 : col 47 ≠ 0 := fun h => clause383 h v4
    have v8 : col 8 = 2 := Classical.byContradiction (fun h => clause9 v5 v0 h)
    have v9 : col 30 ≠ 0 := fun h => clause407 h h4 h5 v7
    have v10 : col 27 ≠ 2 := fun h => clause408 h h5 v7
    have v11 : col 30 ≠ 2 := fun h => clause145 v8 h
    have v12 : col 30 = 1 := Classical.byContradiction (fun h => clause31 v9 h v11)
    have v13 : col 27 ≠ 1 := fun h => clause321 h v12
    have v14 : col 27 = 0 := Classical.byContradiction (fun h => clause28 h v13 v10)
    have v15 : col 34 = 0 := Classical.byContradiction (fun h => clause409 v14 h1 v6 h3 h h2)
    have v16 : col 16 ≠ 1 := fun h => clause404 h v14 h1 h3 h2
    have v17 : col 36 ≠ 0 := fun h => clause347 v15 h
    have v18 : col 16 = 2 := Classical.byContradiction (fun h => clause17 v6 v16 h)
    have v19 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v17 h6 h)
    exact clause232 v18 v19
  have clause454 : col 38 = 0 → col 10 = 1 → col 48 ≠ 2 → col 42 ≠ 0 → col 31 ≠ 0 → col 38 ≠ 1 → col 10 ≠ 2 → col 28 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have v0 : col 39 ≠ 1 := fun h => clause168 h1 h
    have v1 : col 6 ≠ 1 := fun h => clause114 h h1
    have v2 : col 36 ≠ 1 := fun h => clause451 h h5 h6
    have v3 : col 28 ≠ 0 := fun h => clause332 h h0
    have v4 : col 40 ≠ 0 := fun h => clause356 h0 h
    have v5 : col 28 = 1 := Classical.byContradiction (fun h => clause29 v3 h h7)
    have v6 : col 31 ≠ 1 := fun h => clause330 v5 h
    have v7 : col 31 = 2 := Classical.byContradiction (fun h => clause32 h4 v6 h)
    have v8 : col 11 ≠ 2 := fun h => clause178 h v7
    have v9 : col 8 ≠ 1 := fun h => clause406 h v8 v4 v6
    have v10 : col 42 ≠ 1 := fun h => clause453 h v8 v6 v4 v0 h2 v2
    have v11 : col 42 = 2 := Classical.byContradiction (fun h => clause43 h3 v10 h)
    have v12 : col 34 ≠ 0 := fun h => clause439 h v9 h6 v2 h5 v10
    have v13 : col 6 ≠ 2 := fun h => clause121 h v11
    have v14 : col 6 = 0 := Classical.byContradiction (fun h => clause7 h v1 v13)
    have v15 : col 16 ≠ 0 := fun h => clause116 v14 h
    have v16 : col 47 ≠ 0 := fun h => clause122 v14 h
    have v17 : col 30 ≠ 2 := fun h => clause410 h v9 v8 v15 v12
    have v18 : col 27 ≠ 0 := fun h => clause409 h v8 v15 v4 v12 v6
    exact clause413 v16 v0 v17 v18 v8 v15 v10
  have clause455 : col 8 ≠ 1 → col 30 ≠ 0 → col 6 = 0 → col 11 ≠ 2 → col 42 ≠ 1 → col 38 ≠ 1 → col 10 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 9 ≠ 1 := fun h => clause397 h
    have v1 : col 16 ≠ 0 := fun h => clause116 h2 h
    have v2 : col 36 ≠ 1 := fun h => clause451 h h5 h6
    have v3 : col 34 ≠ 0 := fun h => clause439 h h0 h6 v2 h5 h4
    have v4 : col 30 ≠ 2 := fun h => clause410 h h0 h3 v1 v3
    have v5 : col 27 = 0 := Classical.byContradiction (fun h => clause446 v1 v4 h3 h h6 v2 h4)
    have v6 : col 30 = 1 := Classical.byContradiction (fun h => clause31 h1 h v4)
    have v7 : col 9 ≠ 0 := fun h => clause149 h v5
    have v8 : col 35 ≠ 1 := fun h => clause339 v6 h
    have v9 : col 9 = 2 := Classical.byContradiction (fun h => clause10 v7 v0 h)
    have v10 : col 35 ≠ 2 := fun h => clause154 v9 h
    have v11 : col 35 = 0 := Classical.byContradiction (fun h => clause36 h v8 v10)
    have v12 : col 7 ≠ 0 := fun h => clause137 h v11
    have v13 : col 7 = 2 := Classical.byContradiction (fun h => clause405 v11 h v3)
    have v14 : col 16 = 2 := Classical.byContradiction (fun h => clause430 h2 h v12 h0 h4)
    exact clause130 v13 v14
  have clause456 : col 42 ≠ 1 → col 40 ≠ 2 → col 10 = 1 → col 48 ≠ 2 → col 42 ≠ 0 → col 38 ≠ 1 → col 10 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 39 ≠ 1 := fun h => clause168 h2 h
    have v1 : col 6 ≠ 1 := fun h => clause114 h h2
    have v2 : col 42 = 2 := Classical.byContradiction (fun h => clause43 h4 h0 h)
    have v3 : col 6 ≠ 2 := fun h => clause121 h v2
    have v4 : col 11 ≠ 2 := fun h => clause181 h v2
    have v5 : col 6 = 0 := Classical.byContradiction (fun h => clause7 h v1 v3)
    have v6 : col 47 ≠ 0 := fun h => clause122 v5 h
    have v7 : col 30 ≠ 0 := fun h => clause407 h v0 h3 v6
    have v8 : col 8 = 1 := Classical.byContradiction (fun h => clause455 h v7 v5 v4 h0 h5 h6)
    have v9 : col 30 ≠ 1 := fun h => clause144 v8 h
    have v10 : col 40 ≠ 1 := fun h => clause147 v8 h
    have v11 : col 39 = 0 := Classical.byContradiction (fun h => clause424 h2 h3 h v3 v9)
    have v12 : col 40 = 0 := Classical.byContradiction (fun h => clause41 h v10 h1)
    exact clause362 v11 v12
  have clause457 : col 8 = 1 → col 30 ≠ 0 → col 40 ≠ 2 → col 39 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 30 ≠ 1 := fun h => clause144 h0 h
    have v1 : col 40 ≠ 1 := fun h => clause147 h0 h
    have v2 : col 30 = 2 := Classical.byContradiction (fun h => clause31 h1 v0 h)
    have v3 : col 40 = 0 := Classical.byContradiction (fun h => clause41 h v1 h2)
    have v4 : col 39 ≠ 2 := fun h => clause343 v2 h
    have v5 : col 39 ≠ 0 := fun h => clause362 h v3
    exact clause40 v5 h3 v4
  have clause458 : col 11 = 0 → col 8 ≠ 1 → col 27 ≠ 2 → col 30 ≠ 0 → col 36 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 9 ≠ 1 := fun h => clause397 h
    have v1 : col 8 ≠ 0 := fun h => clause140 h h0
    have v2 : col 16 ≠ 0 := fun h => clause170 h0 h
    have v3 : col 8 = 2 := Classical.byContradiction (fun h => clause9 v1 h1 h)
    have v4 : col 7 ≠ 2 := fun h => clause127 h v3
    have v5 : col 30 ≠ 2 := fun h => clause145 v3 h
    have v6 : col 30 = 1 := Classical.byContradiction (fun h => clause31 h3 h v5)
    have v7 : col 27 ≠ 1 := fun h => clause321 h v6
    have v8 : col 35 ≠ 1 := fun h => clause339 v6 h
    have v9 : col 27 = 0 := Classical.byContradiction (fun h => clause28 h v7 h2)
    have v10 : col 9 ≠ 0 := fun h => clause149 h v9
    have v11 : col 9 = 2 := Classical.byContradiction (fun h => clause10 v10 v0 h)
    have v12 : col 35 ≠ 2 := fun h => clause154 v11 h
    have v13 : col 35 = 0 := Classical.byContradiction (fun h => clause36 h v8 v12)
    have v14 : col 7 ≠ 0 := fun h => clause137 h v13
    have v15 : col 34 = 0 := Classical.byContradiction (fun h => clause405 v13 v4 h)
    have v16 : col 7 = 1 := Classical.byContradiction (fun h => clause8 v14 h v4)
    have v17 : col 36 ≠ 0 := fun h => clause347 v15 h
    have v18 : col 16 ≠ 1 := fun h => clause129 v16 h
    have v19 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v17 h4 h)
    have v20 : col 16 = 2 := Classical.byContradiction (fun h => clause17 v2 v18 h)
    exact clause232 v20 v19
  have clause459 : col 10 = 1 → col 48 ≠ 2 → col 42 ≠ 0 → col 31 ≠ 0 → col 38 ≠ 1 → col 10 ≠ 2 → col 28 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 36 ≠ 1 := fun h => clause451 h h4 h5
    have v1 : col 39 ≠ 1 := fun h => clause168 h0 h
    have v2 : col 38 ≠ 0 := fun h => clause454 h h0 h1 h2 h3 h4 h5 h6
    have v3 : col 38 = 2 := Classical.byContradiction (fun h => clause39 v2 h4 h)
    have v4 : col 40 ≠ 2 := fun h => clause358 v3 h
    have v5 : col 42 = 1 := Classical.byContradiction (fun h => clause456 h v4 h0 h1 h2 h4 h5)
    have v6 : col 11 ≠ 1 := fun h => clause180 h v5
    have v7 : col 48 ≠ 1 := fun h => clause372 v5 h
    have v8 : col 48 = 0 := Classical.byContradiction (fun h => clause49 h v7 h1)
    have v9 : col 47 ≠ 0 := fun h => clause383 h v8
    have v10 : col 30 ≠ 0 := fun h => clause407 h v1 h1 v9
    have v11 : col 27 ≠ 2 := fun h => clause408 h h1 v9
    have v12 : col 8 ≠ 1 := fun h => clause457 h v10 v4 v1
    have v13 : col 11 ≠ 0 := fun h => clause458 h v12 v11 v10 v0
    have v14 : col 11 = 2 := Classical.byContradiction (fun h => clause12 v13 v6 h)
    have v15 : col 8 ≠ 2 := fun h => clause142 h v14
    have v16 : col 31 ≠ 2 := fun h => clause178 v14 h
    have v17 : col 8 = 0 := Classical.byContradiction (fun h => clause9 h v12 v15)
    have v18 : col 31 = 1 := Classical.byContradiction (fun h => clause32 h3 h v16)
    have v19 : col 40 ≠ 0 := fun h => clause146 v17 h
    have v20 : col 40 ≠ 1 := fun h => clause345 v18 h
    exact clause41 v19 v20 v4
  have clause460 : col 11 = 2 → col 8 ≠ 1 → col 40 ≠ 2 → col 31 ≠ 0 → False := by
    intro h0 h1 h2 h3
    have v0 : col 8 ≠ 2 := fun h => clause142 h h0
    have v1 : col 31 ≠ 2 := fun h => clause178 h0 h
    have v2 : col 8 = 0 := Classical.byContradiction (fun h => clause9 h h1 v0)
    have v3 : col 31 = 1 := Classical.byContradiction (fun h => clause32 h3 h v1)
    have v4 : col 40 ≠ 0 := fun h => clause146 v2 h
    have v5 : col 40 ≠ 1 := fun h => clause345 v3 h
    exact clause41 v4 v5 h2
  have clause461 : col 8 = 0 → col 47 ≠ 2 → col 11 ≠ 2 → col 8 ≠ 1 → col 7 ≠ 1 → col 6 ≠ 0 → col 38 ≠ 1 → col 10 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have v0 : col 7 ≠ 0 := fun h => clause125 h h0
    have v1 : col 11 ≠ 0 := fun h => clause140 h0 h
    have v2 : col 30 ≠ 0 := fun h => clause143 h0 h
    have v3 : col 7 = 2 := Classical.byContradiction (fun h => clause8 v0 h4 h)
    have v4 : col 11 = 1 := Classical.byContradiction (fun h => clause12 v1 h h2)
    have v5 : col 35 ≠ 2 := fun h => clause139 v3 h
    have v6 : col 42 ≠ 1 := fun h => clause180 v4 h
    have v7 : col 27 = 0 := Classical.byContradiction (fun h => clause436 h v2 h5 v5 h3 h7 h6)
    exact clause438 h1 v7 h5 v6
  have clause462 : col 39 ≠ 1 → col 11 ≠ 2 → col 8 ≠ 1 → col 7 ≠ 1 → col 10 = 0 → col 48 ≠ 2 → col 38 ≠ 1 → col 10 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have v0 : col 36 ≠ 1 := fun h => clause451 h h6 h7
    have v1 : col 36 ≠ 0 := fun h => clause161 h4 h
    have v2 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v1 v0 h)
    have v3 : col 16 ≠ 2 := fun h => clause232 h v2
    have v4 : col 39 ≠ 0 := fun h => clause167 h4 h
    have v5 : col 6 ≠ 0 := fun h => clause113 h h4
    have v6 : col 39 = 2 := Classical.byContradiction (fun h => clause40 v4 h0 h)
    have v7 : col 47 ≠ 2 := fun h => clause367 v6 h
    have v8 : col 8 ≠ 0 := fun h => clause461 h v7 h1 h2 h3 v5 h6 h7
    have v9 : col 8 = 2 := Classical.byContradiction (fun h => clause9 v8 h2 h)
    have v10 : col 7 ≠ 2 := fun h => clause127 h v9
    have v11 : col 7 = 0 := Classical.byContradiction (fun h => clause8 h h3 v10)
    have v12 : col 16 ≠ 0 := fun h => clause128 v11 h
    have v13 : col 6 = 2 := Classical.byContradiction (fun h => clause425 h4 h v12 v0)
    have v14 : col 16 = 1 := Classical.byContradiction (fun h => clause17 v12 h v3)
    have v15 : col 42 = 1 := Classical.byContradiction (fun h => clause412 v13 h1 v12 h)
    have v16 : col 11 ≠ 1 := fun h => clause171 h v14
    have v17 : col 48 ≠ 1 := fun h => clause372 v15 h
    have v18 : col 11 = 0 := Classical.byContradiction (fun h => clause12 h v16 h1)
    have v19 : col 48 = 0 := Classical.byContradiction (fun h => clause49 h v17 h5)
    have v20 : col 47 ≠ 0 := fun h => clause383 h v19
    have v21 : col 30 ≠ 0 := fun h => clause407 h h0 h5 v20
    have v22 : col 27 ≠ 2 := fun h => clause408 h h5 v20
    exact clause458 v18 h2 v22 v21 v0
  have clause463 : col 8 ≠ 1 → col 7 ≠ 1 → col 10 = 0 → col 48 ≠ 2 → col 31 ≠ 0 → col 38 ≠ 1 → col 10 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 38 ≠ 0 := fun h => clause164 h2 h
    have v1 : col 38 = 2 := Classical.byContradiction (fun h => clause39 v0 h5 h)
    have v2 : col 40 ≠ 2 := fun h => clause358 v1 h
    have v3 : col 36 ≠ 1 := fun h => clause451 h h5 h6
    have v4 : col 11 ≠ 2 := fun h => clause460 h h0 v2 h4
    have v5 : col 39 = 1 := Classical.byContradiction (fun h => clause462 h v4 h0 h1 h2 h3 h5 h6)
    have v6 : col 47 ≠ 1 := fun h => clause366 v5 h
    have v7 : col 40 = 0 := Classical.byContradiction (fun h => clause435 v5 h h6 h5)
    have v8 : col 30 = 0 := Classical.byContradiction (fun h => clause437 v5 h h0 h6 h5)
    have v9 : col 8 ≠ 0 := fun h => clause146 h v7
    have v10 : col 27 ≠ 0 := fun h => clause320 h v8
    have v11 : col 8 = 2 := Classical.byContradiction (fun h => clause9 v9 h0 h)
    have v12 : col 7 ≠ 2 := fun h => clause127 h v11
    have v13 : col 30 ≠ 2 := fun h => clause145 v11 h
    have v14 : col 7 = 0 := Classical.byContradiction (fun h => clause8 h h1 v12)
    have v15 : col 16 ≠ 0 := fun h => clause128 v14 h
    have v16 : col 6 = 2 := Classical.byContradiction (fun h => clause425 h2 h v15 v3)
    have v17 : col 42 = 1 := Classical.byContradiction (fun h => clause446 v15 v13 v4 v10 h6 v3 h)
    have v18 : col 47 ≠ 2 := fun h => clause124 v16 h
    have v19 : col 48 ≠ 1 := fun h => clause372 v17 h
    have v20 : col 47 = 0 := Classical.byContradiction (fun h => clause48 h v6 v18)
    have v21 : col 48 = 0 := Classical.byContradiction (fun h => clause49 h v19 h3)
    exact clause383 v20 v21
  have clause464 : col 11 ≠ 2 → col 8 = 1 → col 40 ≠ 2 → col 10 = 0 → col 48 ≠ 2 → col 36 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 11 ≠ 1 := fun h => clause141 h1 h
    have v1 : col 11 = 0 := Classical.byContradiction (fun h => clause12 h v0 h0)
    have v2 : col 16 ≠ 0 := fun h => clause170 v1 h
    have v3 : col 6 = 2 := Classical.byContradiction (fun h => clause425 h3 h v2 h5)
    have v4 : col 47 ≠ 2 := fun h => clause124 v3 h
    have v5 : col 42 = 1 := Classical.byContradiction (fun h => clause412 v3 h0 v2 h)
    have v6 : col 48 ≠ 1 := fun h => clause372 v5 h
    have v7 : col 48 = 0 := Classical.byContradiction (fun h => clause49 h v6 h4)
    have v8 : col 47 ≠ 0 := fun h => clause383 h v7
    have v9 : col 47 = 1 := Classical.byContradiction (fun h => clause48 v8 h v4)
    have v10 : col 39 ≠ 1 := fun h => clause366 h v9
    have v11 : col 30 = 0 := Classical.byContradiction (fun h => clause457 h1 h h2 v10)
    exact clause407 v11 v10 h4 v8
  have clause465 : col 38 ≠ 1 → col 10 ≠ 2 → col 51 = 2 → False := by
    intro h0 h1 h2
    have v0 : col 18 ≠ 1 := fun h => clause398 h
    have v1 : col 41 ≠ 0 := fun h => clause392 h
    have v2 : col 28 ≠ 2 := fun h => clause337 h h2
    have v3 : col 12 ≠ 2 := fun h => clause199 h h2
    have v4 : col 36 ≠ 1 := fun h => clause451 h h0 h1
    have v5 : col 12 ≠ 1 := fun h => clause450 v4 h h0 h1 v2
    have v6 : col 12 = 0 := Classical.byContradiction (fun h => clause13 h v5 v3)
    have v7 : col 18 ≠ 0 := fun h => clause182 v6 h
    have v8 : col 21 ≠ 0 := fun h => clause185 v6 h
    have v9 : col 31 ≠ 0 := fun h => clause188 v6 h
    have v10 : col 42 ≠ 0 := fun h => clause191 v6 h
    have v11 : col 18 = 2 := Classical.byContradiction (fun h => clause19 v7 v0 h)
    have v12 : col 48 ≠ 2 := fun h => clause250 v11 h
    have v13 : col 10 ≠ 1 := fun h => clause459 h v12 v10 v9 h0 h1 v2
    have v14 : col 10 = 0 := Classical.byContradiction (fun h => clause11 h v13 h1)
    have v15 : col 6 ≠ 0 := fun h => clause113 h v14
    have v16 : col 25 ≠ 0 := fun h => clause158 v14 h
    have v17 : col 36 ≠ 0 := fun h => clause161 v14 h
    have v18 : col 38 ≠ 0 := fun h => clause164 v14 h
    have v19 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v17 v4 h)
    have v20 : col 38 = 2 := Classical.byContradiction (fun h => clause39 v18 h0 h)
    have v21 : col 41 ≠ 2 := fun h => clause352 v19 h
    have v22 : col 40 ≠ 2 := fun h => clause358 v20 h
    have v23 : col 41 = 1 := Classical.byContradiction (fun h => clause42 v1 h v21)
    have v24 : col 25 ≠ 1 := fun h => clause309 h v23
    have v25 : col 25 = 2 := Classical.byContradiction (fun h => clause26 v16 v24 h)
    have v26 : col 21 ≠ 2 := fun h => clause274 h v25
    have v27 : col 21 = 1 := Classical.byContradiction (fun h => clause22 v8 h v26)
    have v28 : col 7 ≠ 1 := fun h => clause132 h v27
    have v29 : col 8 = 1 := Classical.byContradiction (fun h => clause463 h v28 v14 v12 v9 h0 h1)
    have v30 : col 11 = 2 := Classical.byContradiction (fun h => clause464 h v29 v22 v14 v12 v4)
    have v31 : col 42 ≠ 2 := fun h => clause181 v30 h
    have v32 : col 42 = 1 := Classical.byContradiction (fun h => clause43 v10 h v31)
    have v33 : col 6 ≠ 1 := fun h => clause120 h v32
    have v34 : col 48 ≠ 1 := fun h => clause372 v32 h
    have v35 : col 6 = 2 := Classical.byContradiction (fun h => clause7 v15 v33 h)
    have v36 : col 48 = 0 := Classical.byContradiction (fun h => clause49 h v34 v12)
    have v37 : col 47 ≠ 2 := fun h => clause124 v35 h
    have v38 : col 47 ≠ 0 := fun h => clause383 h v36
    have v39 : col 47 = 1 := Classical.byContradiction (fun h => clause48 v38 h v37)
    have v40 : col 39 ≠ 1 := fun h => clause366 h v39
    have v41 : col 30 = 0 := Classical.byContradiction (fun h => clause457 v29 h v22 v40)
    exact clause407 v41 v40 v12 v38
  have clause466 : col 13 = 0 → col 15 ≠ 2 → col 33 ≠ 1 → col 4 ≠ 0 → False := by
    intro h0 h1 h2 h3
    have v0 : col 15 ≠ 0 := fun h => clause200 h0 h
    have v1 : col 33 ≠ 0 := fun h => clause206 h0 h
    have v2 : col 15 = 1 := Classical.byContradiction (fun h => clause16 v0 h h1)
    have v3 : col 33 = 2 := Classical.byContradiction (fun h => clause34 v1 h2 h)
    have v4 : col 4 ≠ 1 := fun h => clause93 h v2
    have v5 : col 4 ≠ 2 := fun h => clause100 h v3
    exact clause5 h3 v4 v5
  have clause467 : col 46 = 2 → col 33 ≠ 1 → col 13 ≠ 2 → col 4 ≠ 0 → col 20 ≠ 1 → col 29 ≠ 0 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 37 ≠ 0 := fun h => clause391 h
    have v1 : col 17 ≠ 0 := fun h => clause390 h
    have v2 : col 15 ≠ 2 := fun h => clause229 h h0
    have v3 : col 44 ≠ 2 := fun h => clause379 h h0
    have v4 : col 13 ≠ 0 := fun h => clause466 h v2 h1 h3
    have v5 : col 13 = 1 := Classical.byContradiction (fun h => clause14 v4 h h2)
    have v6 : col 15 ≠ 1 := fun h => clause201 v5 h
    have v7 : col 29 ≠ 1 := fun h => clause204 v5 h
    have v8 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v6 v2)
    have v9 : col 29 = 2 := Classical.byContradiction (fun h => clause30 h5 v7 h)
    have v10 : col 14 ≠ 0 := fun h => clause215 h v8
    have v11 : col 14 ≠ 2 := fun h => clause220 h v9
    have v12 : col 14 = 1 := Classical.byContradiction (fun h => clause15 v10 h v11)
    have v13 : col 37 ≠ 1 := fun h => clause222 v12 h
    have v14 : col 44 ≠ 1 := fun h => clause225 v12 h
    have v15 : col 37 = 2 := Classical.byContradiction (fun h => clause38 v0 v13 h)
    have v16 : col 44 = 0 := Classical.byContradiction (fun h => clause45 h v14 v3)
    have v17 : col 23 ≠ 2 := fun h => clause295 h v15
    have v18 : col 20 ≠ 0 := fun h => clause269 h v16
    have v19 : col 23 ≠ 0 := fun h => clause296 h v16
    have v20 : col 20 = 2 := Classical.byContradiction (fun h => clause21 v18 h4 h)
    have v21 : col 23 = 1 := Classical.byContradiction (fun h => clause24 v19 h v17)
    have v22 : col 26 ≠ 2 := fun h => clause265 v20 h
    have v23 : col 17 ≠ 1 := fun h => clause237 h v21
    have v24 : col 26 ≠ 1 := fun h => clause291 v21 h
    have v25 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h v24 v22)
    have v26 : col 17 = 2 := Classical.byContradiction (fun h => clause18 v1 v23 h)
    have v27 : col 32 ≠ 0 := fun h => clause314 v25 h
    have v28 : col 33 ≠ 0 := fun h => clause317 v25 h
    have v29 : col 32 ≠ 2 := fun h => clause241 v26 h
    have v30 : col 33 = 2 := Classical.byContradiction (fun h => clause34 v28 h1 h)
    have v31 : col 32 = 1 := Classical.byContradiction (fun h => clause33 v27 h v29)
    have v32 : col 4 ≠ 2 := fun h => clause100 h v30
    have v33 : col 4 ≠ 1 := fun h => clause96 h v31
    exact clause5 h3 v33 v32
  have clause468 : col 33 ≠ 1 → col 46 ≠ 1 → col 43 ≠ 2 → col 13 ≠ 2 → col 4 ≠ 0 → col 20 ≠ 1 → col 29 ≠ 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 46 ≠ 2 := fun h => clause467 h h0 h3 h4 h5 h6
    have v1 : col 46 = 0 := Classical.byContradiction (fun h => clause47 h h1 v0)
    have v2 : col 15 ≠ 0 := fun h => clause227 h v1
    have v3 : col 43 ≠ 0 := fun h => clause374 h v1
    have v4 : col 43 = 1 := Classical.byContradiction (fun h => clause44 v3 h h2)
    have v5 : col 4 ≠ 1 := fun h => clause102 h v4
    have v6 : col 4 = 2 := Classical.byContradiction (fun h => clause5 h4 v5 h)
    have v7 : col 15 ≠ 2 := fun h => clause94 v6 h
    have v8 : col 13 ≠ 0 := fun h => clause466 h v7 h0 h4
    have v9 : col 15 = 1 := Classical.byContradiction (fun h => clause16 v2 h v7)
    have v10 : col 13 = 1 := Classical.byContradiction (fun h => clause14 v8 h h3)
    exact clause201 v10 v9
  have clause469 : col 10 ≠ 2 → col 51 = 2 → False := by
    intro h0 h1
    have v0 : col 50 ≠ 0 := fun h => clause395 h
    have v1 : col 18 ≠ 1 := fun h => clause398 h
    have v2 : col 19 ≠ 1 := fun h => clause399 h
    have v3 : col 41 ≠ 0 := fun h => clause392 h
    have v4 : col 0 ≠ 0 := fun h => clause388 h
    have v5 : col 17 ≠ 0 := fun h => clause390 h
    have v6 : col 37 ≠ 0 := fun h => clause391 h
    have v7 : col 28 ≠ 2 := fun h => clause337 h h1
    have v8 : col 38 = 1 := Classical.byContradiction (fun h => clause465 h h0 h1)
    have v9 : col 2 ≠ 1 := fun h => clause81 h v8
    have v10 : col 10 ≠ 1 := fun h => clause165 h v8
    have v11 : col 28 ≠ 1 := fun h => clause333 h v8
    have v12 : col 50 ≠ 1 := fun h => clause360 v8 h
    have v13 : col 10 = 0 := Classical.byContradiction (fun h => clause11 h v10 h0)
    have v14 : col 28 = 0 := Classical.byContradiction (fun h => clause29 h v11 v7)
    have v15 : col 50 = 2 := Classical.byContradiction (fun h => clause51 v0 v12 h)
    have v16 : col 25 ≠ 0 := fun h => clause158 v13 h
    have v17 : col 36 ≠ 0 := fun h => clause161 v13 h
    have v18 : col 18 ≠ 0 := fun h => clause242 h v14
    have v19 : col 29 ≠ 0 := fun h => clause326 v14 h
    have v20 : col 19 ≠ 2 := fun h => clause259 h v15
    have v21 : col 36 ≠ 2 := fun h => clause355 h v15
    have v22 : col 18 = 2 := Classical.byContradiction (fun h => clause19 v18 v1 h)
    have v23 : col 19 = 0 := Classical.byContradiction (fun h => clause20 h v2 v20)
    have v24 : col 36 = 1 := Classical.byContradiction (fun h => clause37 v17 h v21)
    have v25 : col 2 ≠ 2 := fun h => clause79 h v22
    have v26 : col 34 ≠ 0 := fun h => clause251 v23 h
    have v27 : col 20 ≠ 1 := fun h => clause267 h v24
    have v28 : col 34 ≠ 1 := fun h => clause348 h v24
    have v29 : col 41 ≠ 1 := fun h => clause351 v24 h
    have v30 : col 2 = 0 := Classical.byContradiction (fun h => clause3 h v9 v25)
    have v31 : col 34 = 2 := Classical.byContradiction (fun h => clause35 v26 v28 h)
    have v32 : col 41 = 2 := Classical.byContradiction (fun h => clause42 v3 v29 h)
    have v33 : col 4 ≠ 0 := fun h => clause74 v30 h
    have v34 : col 13 ≠ 2 := fun h => clause211 h v31
    have v35 : col 25 ≠ 2 := fun h => clause310 h v32
    have v36 : col 43 ≠ 2 := fun h => clause370 v32 h
    have v37 : col 25 = 1 := Classical.byContradiction (fun h => clause26 v16 h v35)
    have v38 : col 0 ≠ 1 := fun h => clause60 h v37
    have v39 : col 46 ≠ 1 := fun h => clause312 v37 h
    have v40 : col 0 = 2 := Classical.byContradiction (fun h => clause1 v4 v38 h)
    have v41 : col 1 ≠ 2 := fun h => clause55 v40 h
    have v42 : col 33 = 1 := Classical.byContradiction (fun h => clause468 h v39 v36 v34 v33 v27 v19)
    have v43 : col 1 ≠ 1 := fun h => clause66 h v42
    have v44 : col 4 ≠ 1 := fun h => clause99 h v42
    have v45 : col 13 ≠ 1 := fun h => clause207 h v42
    have v46 : col 26 ≠ 1 := fun h => clause318 h v42
    have v47 : col 1 = 0 := Classical.byContradiction (fun h => clause2 h v43 v41)
    have v48 : col 4 = 2 := Classical.byContradiction (fun h => clause5 v33 v44 h)
    have v49 : col 13 = 0 := Classical.byContradiction (fun h => clause14 h v45 v34)
    have v50 : col 20 ≠ 0 := fun h => clause62 v47 h
    have v51 : col 15 ≠ 2 := fun h => clause94 v48 h
    have v52 : col 32 ≠ 2 := fun h => clause97 v48 h
    have v53 : col 15 ≠ 0 := fun h => clause200 v49 h
    have v54 : col 20 = 2 := Classical.byContradiction (fun h => clause21 v50 v27 h)
    have v55 : col 15 = 1 := Classical.byContradiction (fun h => clause16 v53 h v51)
    have v56 : col 26 ≠ 2 := fun h => clause265 v54 h
    have v57 : col 44 ≠ 2 := fun h => clause271 v54 h
    have v58 : col 14 ≠ 1 := fun h => clause216 h v55
    have v59 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h v46 v56)
    have v60 : col 23 ≠ 0 := fun h => clause290 h v59
    have v61 : col 32 ≠ 0 := fun h => clause314 v59 h
    have v62 : col 32 = 1 := Classical.byContradiction (fun h => clause33 v61 h v52)
    have v63 : col 17 ≠ 1 := fun h => clause240 h v62
    have v64 : col 17 = 2 := Classical.byContradiction (fun h => clause18 v5 v63 h)
    have v65 : col 23 ≠ 2 := fun h => clause238 v64 h
    have v66 : col 23 = 1 := Classical.byContradiction (fun h => clause24 v60 h v65)
    have v67 : col 37 ≠ 1 := fun h => clause294 v66 h
    have v68 : col 44 ≠ 1 := fun h => clause297 v66 h
    have v69 : col 37 = 2 := Classical.byContradiction (fun h => clause38 v6 v67 h)
    have v70 : col 44 = 0 := Classical.byContradiction (fun h => clause45 h v68 v57)
    have v71 : col 14 ≠ 2 := fun h => clause223 h v69
    have v72 : col 14 ≠ 0 := fun h => clause224 h v70
    exact clause15 v72 v58 v71
  have clause470 : col 20 = 2 → col 32 ≠ 2 → col 26 ≠ 1 → col 14 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 17 ≠ 0 := fun h => clause390 h
    have v1 : col 37 ≠ 0 := fun h => clause391 h
    have v2 : col 26 ≠ 2 := fun h => clause265 h0 h
    have v3 : col 44 ≠ 2 := fun h => clause271 h0 h
    have v4 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h h2 v2)
    have v5 : col 23 ≠ 0 := fun h => clause290 h v4
    have v6 : col 32 ≠ 0 := fun h => clause314 v4 h
    have v7 : col 32 = 1 := Classical.byContradiction (fun h => clause33 v6 h h1)
    have v8 : col 17 ≠ 1 := fun h => clause240 h v7
    have v9 : col 17 = 2 := Classical.byContradiction (fun h => clause18 v0 v8 h)
    have v10 : col 23 ≠ 2 := fun h => clause238 v9 h
    have v11 : col 23 = 1 := Classical.byContradiction (fun h => clause24 v5 h v10)
    have v12 : col 37 ≠ 1 := fun h => clause294 v11 h
    have v13 : col 44 ≠ 1 := fun h => clause297 v11 h
    have v14 : col 37 = 2 := Classical.byContradiction (fun h => clause38 v1 v12 h)
    have v15 : col 44 = 0 := Classical.byContradiction (fun h => clause45 h v13 v3)
    have v16 : col 14 ≠ 2 := fun h => clause223 h v14
    have v17 : col 14 ≠ 0 := fun h => clause224 h v15
    exact clause15 v17 h3 v16
  have clause471 : col 20 = 0 → col 1 ≠ 1 → col 25 ≠ 2 → False := by
    intro h0 h1 h2
    have v0 : col 0 ≠ 0 := fun h => clause388 h
    have v1 : col 1 ≠ 0 := fun h => clause62 h h0
    have v2 : col 25 ≠ 0 := fun h => clause260 h0 h
    have v3 : col 1 = 2 := Classical.byContradiction (fun h => clause2 v1 h1 h)
    have v4 : col 25 = 1 := Classical.byContradiction (fun h => clause26 v2 h h2)
    have v5 : col 0 ≠ 2 := fun h => clause55 h v3
    have v6 : col 0 ≠ 1 := fun h => clause60 h v4
    exact clause1 v0 v6 v5
  have clause472 : col 32 ≠ 2 → col 26 ≠ 1 → col 20 ≠ 0 → col 15 = 1 → col 25 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 37 ≠ 0 := fun h => clause391 h
    have v1 : col 17 ≠ 0 := fun h => clause390 h
    have v2 : col 46 ≠ 1 := fun h => clause228 h3 h
    have v3 : col 14 ≠ 1 := fun h => clause216 h h3
    have v4 : col 20 ≠ 2 := fun h => clause470 h h0 h1 v3
    have v5 : col 20 = 1 := Classical.byContradiction (fun h => clause21 h2 h v4)
    have v6 : col 25 ≠ 1 := fun h => clause261 v5 h
    have v7 : col 44 ≠ 1 := fun h => clause270 v5 h
    have v8 : col 25 = 0 := Classical.byContradiction (fun h => clause26 h v6 h4)
    have v9 : col 46 ≠ 0 := fun h => clause311 v8 h
    have v10 : col 46 = 2 := Classical.byContradiction (fun h => clause47 v9 v2 h)
    have v11 : col 44 ≠ 2 := fun h => clause379 h v10
    have v12 : col 44 = 0 := Classical.byContradiction (fun h => clause45 h v7 v11)
    have v13 : col 14 ≠ 0 := fun h => clause224 h v12
    have v14 : col 23 ≠ 0 := fun h => clause296 h v12
    have v15 : col 14 = 2 := Classical.byContradiction (fun h => clause15 v13 v3 h)
    have v16 : col 37 ≠ 2 := fun h => clause223 v15 h
    have v17 : col 37 = 1 := Classical.byContradiction (fun h => clause38 v0 h v16)
    have v18 : col 23 ≠ 1 := fun h => clause294 h v17
    have v19 : col 23 = 2 := Classical.byContradiction (fun h => clause24 v14 v18 h)
    have v20 : col 17 ≠ 2 := fun h => clause238 h v19
    have v21 : col 26 ≠ 2 := fun h => clause292 v19 h
    have v22 : col 17 = 1 := Classical.byContradiction (fun h => clause18 v1 h v20)
    have v23 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h h1 v21)
    have v24 : col 32 ≠ 1 := fun h => clause240 v22 h
    have v25 : col 32 ≠ 0 := fun h => clause314 v23 h
    exact clause33 v25 v24 h0
  have clause473 : col 43 = 2 → col 46 ≠ 1 → col 25 ≠ 2 → False := by
    intro h0 h1 h2
    have v0 : col 41 ≠ 0 := fun h => clause392 h
    have v1 : col 41 ≠ 2 := fun h => clause370 h h0
    have v2 : col 46 ≠ 2 := fun h => clause376 h0 h
    have v3 : col 41 = 1 := Classical.byContradiction (fun h => clause42 v0 h v1)
    have v4 : col 46 = 0 := Classical.byContradiction (fun h => clause47 h h1 v2)
    have v5 : col 25 ≠ 1 := fun h => clause309 h v3
    have v6 : col 25 ≠ 0 := fun h => clause311 h v4
    exact clause26 v6 v5 h2
  have clause474 : col 4 ≠ 0 → col 20 ≠ 0 → col 15 ≠ 2 → col 13 = 0 → col 25 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 15 ≠ 0 := fun h => clause200 h3 h
    have v1 : col 15 = 1 := Classical.byContradiction (fun h => clause16 v0 h h2)
    have v2 : col 4 ≠ 1 := fun h => clause93 h v1
    have v3 : col 33 = 1 := Classical.byContradiction (fun h => clause466 h3 h2 h h0)
    have v4 : col 4 = 2 := Classical.byContradiction (fun h => clause5 h0 v2 h)
    have v5 : col 26 ≠ 1 := fun h => clause318 h v3
    have v6 : col 32 ≠ 2 := fun h => clause97 v4 h
    exact clause472 v6 v5 h1 v1 h4
  have clause475 : col 20 ≠ 0 → col 15 ≠ 2 → col 13 = 0 → col 25 ≠ 2 → False := by
    intro h0 h1 h2 h3
    have v0 : col 5 ≠ 0 := fun h => clause389 h
    have v1 : col 15 ≠ 0 := fun h => clause200 h2 h
    have v2 : col 15 = 1 := Classical.byContradiction (fun h => clause16 v1 h h1)
    have v3 : col 46 ≠ 1 := fun h => clause228 v2 h
    have v4 : col 43 ≠ 2 := fun h => clause473 h v3 h3
    have v5 : col 4 = 0 := Classical.byContradiction (fun h => clause474 h h0 h1 h2 h3)
    have v6 : col 32 ≠ 0 := fun h => clause95 v5 h
    have v7 : col 43 ≠ 0 := fun h => clause101 v5 h
    have v8 : col 43 = 1 := Classical.byContradiction (fun h => clause44 v7 h v4)
    have v9 : col 5 ≠ 1 := fun h => clause111 h v8
    have v10 : col 5 = 2 := Classical.byContradiction (fun h => clause6 v0 v9 h)
    have v11 : col 32 ≠ 2 := fun h => clause109 v10 h
    have v12 : col 26 = 1 := Classical.byContradiction (fun h => clause472 v11 h h0 v2 h3)
    have v13 : col 32 = 1 := Classical.byContradiction (fun h => clause33 v6 h v11)
    exact clause315 v12 v13
  have clause476 : col 15 ≠ 2 → col 13 = 0 → col 13 ≠ 2 → col 25 ≠ 2 → False := by
    intro h0 h1 h2 h3
    have v0 : col 5 ≠ 0 := fun h => clause389 h
    have v1 : col 33 ≠ 0 := fun h => clause206 h1 h
    have v2 : col 29 ≠ 0 := fun h => clause203 h1 h
    have v3 : col 15 ≠ 0 := fun h => clause200 h1 h
    have v4 : col 15 = 1 := Classical.byContradiction (fun h => clause16 v3 h h0)
    have v5 : col 46 ≠ 1 := fun h => clause228 v4 h
    have v6 : col 43 ≠ 2 := fun h => clause473 h v5 h3
    have v7 : col 20 = 0 := Classical.byContradiction (fun h => clause475 h h0 h1 h3)
    have v8 : col 26 ≠ 0 := fun h => clause263 v7 h
    have v9 : col 1 = 1 := Classical.byContradiction (fun h => clause471 v7 h h3)
    have v10 : col 20 ≠ 1 := fun h => clause63 v9 h
    have v11 : col 33 ≠ 1 := fun h => clause66 v9 h
    have v12 : col 4 = 0 := Classical.byContradiction (fun h => clause468 v11 v5 v6 h2 h v10 v2)
    have v13 : col 33 = 2 := Classical.byContradiction (fun h => clause34 v1 v11 h)
    have v14 : col 32 ≠ 0 := fun h => clause95 v12 h
    have v15 : col 43 ≠ 0 := fun h => clause101 v12 h
    have v16 : col 26 ≠ 2 := fun h => clause319 h v13
    have v17 : col 43 = 1 := Classical.byContradiction (fun h => clause44 v15 h v6)
    have v18 : col 26 = 1 := Classical.byContradiction (fun h => clause27 v8 h v16)
    have v19 : col 5 ≠ 1 := fun h => clause111 h v17
    have v20 : col 32 ≠ 1 := fun h => clause315 v18 h
    have v21 : col 5 = 2 := Classical.byContradiction (fun h => clause6 v0 v19 h)
    have v22 : col 32 = 2 := Classical.byContradiction (fun h => clause33 v14 v20 h)
    exact clause109 v21 v22
  have clause477 : col 15 = 1 → col 4 ≠ 2 → col 33 ≠ 0 → col 25 ≠ 2 → False := by
    intro h0 h1 h2 h3
    have v0 : col 5 ≠ 0 := fun h => clause389 h
    have v1 : col 4 ≠ 1 := fun h => clause93 h h0
    have v2 : col 46 ≠ 1 := fun h => clause228 h0 h
    have v3 : col 4 = 0 := Classical.byContradiction (fun h => clause5 h v1 h1)
    have v4 : col 43 ≠ 2 := fun h => clause473 h v2 h3
    have v5 : col 32 ≠ 0 := fun h => clause95 v3 h
    have v6 : col 43 ≠ 0 := fun h => clause101 v3 h
    have v7 : col 43 = 1 := Classical.byContradiction (fun h => clause44 v6 h v4)
    have v8 : col 5 ≠ 1 := fun h => clause111 h v7
    have v9 : col 5 = 2 := Classical.byContradiction (fun h => clause6 v0 v8 h)
    have v10 : col 32 ≠ 2 := fun h => clause109 v9 h
    have v11 : col 32 = 1 := Classical.byContradiction (fun h => clause33 v5 h v10)
    have v12 : col 26 ≠ 1 := fun h => clause315 h v11
    have v13 : col 20 = 0 := Classical.byContradiction (fun h => clause472 v10 v12 h h0 h3)
    have v14 : col 26 ≠ 0 := fun h => clause263 v13 h
    have v15 : col 1 = 1 := Classical.byContradiction (fun h => clause471 v13 h h3)
    have v16 : col 26 = 2 := Classical.byContradiction (fun h => clause27 v14 v12 h)
    have v17 : col 33 ≠ 1 := fun h => clause66 v15 h
    have v18 : col 33 ≠ 2 := fun h => clause319 v16 h
    exact clause34 h2 v17 v18
  have clause478 : col 20 = 0 → col 43 ≠ 0 → col 13 = 0 → col 13 ≠ 2 → col 25 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 5 ≠ 0 := fun h => clause389 h
    have v1 : col 33 ≠ 0 := fun h => clause206 h2 h
    have v2 : col 29 ≠ 0 := fun h => clause203 h2 h
    have v3 : col 25 ≠ 0 := fun h => clause260 h0 h
    have v4 : col 26 ≠ 0 := fun h => clause263 h0 h
    have v5 : col 1 = 1 := Classical.byContradiction (fun h => clause471 h0 h h4)
    have v6 : col 25 = 1 := Classical.byContradiction (fun h => clause26 v3 h h4)
    have v7 : col 20 ≠ 1 := fun h => clause63 v5 h
    have v8 : col 33 ≠ 1 := fun h => clause66 v5 h
    have v9 : col 46 ≠ 1 := fun h => clause312 v6 h
    have v10 : col 33 = 2 := Classical.byContradiction (fun h => clause34 v1 v8 h)
    have v11 : col 43 ≠ 2 := fun h => clause473 h v9 h4
    have v12 : col 26 ≠ 2 := fun h => clause319 h v10
    have v13 : col 43 = 1 := Classical.byContradiction (fun h => clause44 h1 h v11)
    have v14 : col 4 = 0 := Classical.byContradiction (fun h => clause468 v8 v9 v11 h3 h v7 v2)
    have v15 : col 26 = 1 := Classical.byContradiction (fun h => clause27 v4 h v12)
    have v16 : col 5 ≠ 1 := fun h => clause111 h v13
    have v17 : col 32 ≠ 0 := fun h => clause95 v14 h
    have v18 : col 32 ≠ 1 := fun h => clause315 v15 h
    have v19 : col 5 = 2 := Classical.byContradiction (fun h => clause6 v0 v16 h)
    have v20 : col 32 = 2 := Classical.byContradiction (fun h => clause33 v17 v18 h)
    exact clause109 v19 v20
  have clause479 : col 32 = 2 → col 44 ≠ 2 → col 43 ≠ 0 → col 14 ≠ 2 → col 25 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 5 ≠ 0 := fun h => clause389 h
    have v1 : col 17 ≠ 0 := fun h => clause390 h
    have v2 : col 37 ≠ 0 := fun h => clause391 h
    have v3 : col 5 ≠ 2 := fun h => clause109 h h0
    have v4 : col 17 ≠ 2 := fun h => clause241 h h0
    have v5 : col 5 = 1 := Classical.byContradiction (fun h => clause6 v0 h v3)
    have v6 : col 17 = 1 := Classical.byContradiction (fun h => clause18 v1 h v4)
    have v7 : col 43 ≠ 1 := fun h => clause111 v5 h
    have v8 : col 23 ≠ 1 := fun h => clause237 v6 h
    have v9 : col 43 = 2 := Classical.byContradiction (fun h => clause44 h2 v7 h)
    have v10 : col 46 = 1 := Classical.byContradiction (fun h => clause473 v9 h h4)
    have v11 : col 44 ≠ 1 := fun h => clause378 h v10
    have v12 : col 44 = 0 := Classical.byContradiction (fun h => clause45 h v11 h1)
    have v13 : col 14 ≠ 0 := fun h => clause224 h v12
    have v14 : col 23 ≠ 0 := fun h => clause296 h v12
    have v15 : col 14 = 1 := Classical.byContradiction (fun h => clause15 v13 h h3)
    have v16 : col 23 = 2 := Classical.byContradiction (fun h => clause24 v14 v8 h)
    have v17 : col 37 ≠ 1 := fun h => clause222 v15 h
    have v18 : col 37 ≠ 2 := fun h => clause295 v16 h
    exact clause38 v2 v17 v18
  have clause480 : col 43 = 2 → col 32 ≠ 2 → col 44 ≠ 2 → col 26 ≠ 2 → col 14 ≠ 2 → col 25 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 5 ≠ 0 := fun h => clause389 h
    have v1 : col 37 ≠ 0 := fun h => clause391 h
    have v2 : col 5 ≠ 2 := fun h => clause112 h h0
    have v3 : col 46 = 1 := Classical.byContradiction (fun h => clause473 h0 h h5)
    have v4 : col 5 = 1 := Classical.byContradiction (fun h => clause6 v0 h v2)
    have v5 : col 44 ≠ 1 := fun h => clause378 h v3
    have v6 : col 32 ≠ 1 := fun h => clause108 v4 h
    have v7 : col 44 = 0 := Classical.byContradiction (fun h => clause45 h v5 h2)
    have v8 : col 32 = 0 := Classical.byContradiction (fun h => clause33 h v6 h1)
    have v9 : col 14 ≠ 0 := fun h => clause224 h v7
    have v10 : col 23 ≠ 0 := fun h => clause296 h v7
    have v11 : col 26 ≠ 0 := fun h => clause314 h v8
    have v12 : col 14 = 1 := Classical.byContradiction (fun h => clause15 v9 h h4)
    have v13 : col 26 = 1 := Classical.byContradiction (fun h => clause27 v11 h h3)
    have v14 : col 37 ≠ 1 := fun h => clause222 v12 h
    have v15 : col 23 ≠ 1 := fun h => clause291 h v13
    have v16 : col 37 = 2 := Classical.byContradiction (fun h => clause38 v1 v14 h)
    have v17 : col 23 = 2 := Classical.byContradiction (fun h => clause24 v10 v15 h)
    exact clause295 v17 v16
  have clause481 : col 20 = 2 → col 43 ≠ 0 → col 15 = 2 → col 25 ≠ 2 → False := by
    intro h0 h1 h2 h3
    have v0 : col 46 ≠ 2 := fun h => clause229 h2 h
    have v1 : col 14 ≠ 2 := fun h => clause217 h h2
    have v2 : col 4 ≠ 2 := fun h => clause94 h h2
    have v3 : col 26 ≠ 2 := fun h => clause265 h0 h
    have v4 : col 44 ≠ 2 := fun h => clause271 h0 h
    have v5 : col 32 ≠ 2 := fun h => clause479 h v4 h1 v1 h3
    have v6 : col 43 ≠ 2 := fun h => clause480 h v5 v4 v3 v1 h3
    have v7 : col 43 = 1 := Classical.byContradiction (fun h => clause44 h1 h v6)
    have v8 : col 4 ≠ 1 := fun h => clause102 h v7
    have v9 : col 46 ≠ 1 := fun h => clause375 v7 h
    have v10 : col 4 = 0 := Classical.byContradiction (fun h => clause5 h v8 v2)
    have v11 : col 46 = 0 := Classical.byContradiction (fun h => clause47 h v9 v0)
    have v12 : col 32 ≠ 0 := fun h => clause95 v10 h
    have v13 : col 44 ≠ 0 := fun h => clause377 h v11
    have v14 : col 32 = 1 := Classical.byContradiction (fun h => clause33 v12 h v5)
    have v15 : col 44 = 1 := Classical.byContradiction (fun h => clause45 v13 h v4)
    have v16 : col 26 ≠ 1 := fun h => clause315 h v14
    have v17 : col 14 ≠ 1 := fun h => clause225 h v15
    exact clause470 h0 v5 v16 v17
  have clause482 : col 32 = 0 → col 26 ≠ 1 → col 4 ≠ 2 → col 33 ≠ 0 → False := by
    intro h0 h1 h2 h3
    have v0 : col 4 ≠ 0 := fun h => clause95 h h0
    have v1 : col 26 ≠ 0 := fun h => clause314 h h0
    have v2 : col 4 = 1 := Classical.byContradiction (fun h => clause5 v0 h h2)
    have v3 : col 26 = 2 := Classical.byContradiction (fun h => clause27 v1 h1 h)
    have v4 : col 33 ≠ 1 := fun h => clause99 v2 h
    have v5 : col 33 ≠ 2 := fun h => clause319 v3 h
    exact clause34 h3 v4 v5
  have clause483 : col 43 ≠ 0 → col 13 = 0 → col 13 ≠ 2 → col 25 ≠ 2 → False := by
    intro h0 h1 h2 h3
    have v0 : col 5 ≠ 0 := fun h => clause389 h
    have v1 : col 17 ≠ 0 := fun h => clause390 h
    have v2 : col 15 = 2 := Classical.byContradiction (fun h => clause476 h h1 h2 h3)
    have v3 : col 46 ≠ 2 := fun h => clause229 v2 h
    have v4 : col 14 ≠ 2 := fun h => clause217 h v2
    have v5 : col 4 ≠ 2 := fun h => clause94 h v2
    have v6 : col 33 ≠ 0 := fun h => clause206 h1 h
    have v7 : col 20 ≠ 0 := fun h => clause478 h h0 h1 h2 h3
    have v8 : col 20 ≠ 2 := fun h => clause481 h h0 v2 h3
    have v9 : col 20 = 1 := Classical.byContradiction (fun h => clause21 v7 h v8)
    have v10 : col 25 ≠ 1 := fun h => clause261 v9 h
    have v11 : col 26 ≠ 1 := fun h => clause264 v9 h
    have v12 : col 25 = 0 := Classical.byContradiction (fun h => clause26 h v10 h3)
    have v13 : col 46 ≠ 0 := fun h => clause311 v12 h
    have v14 : col 46 = 1 := Classical.byContradiction (fun h => clause47 v13 h v3)
    have v15 : col 43 ≠ 1 := fun h => clause375 h v14
    have v16 : col 43 = 2 := Classical.byContradiction (fun h => clause44 h0 v15 h)
    have v17 : col 5 ≠ 2 := fun h => clause112 h v16
    have v18 : col 5 = 1 := Classical.byContradiction (fun h => clause6 v0 h v17)
    have v19 : col 32 ≠ 1 := fun h => clause108 v18 h
    have v20 : col 32 ≠ 0 := fun h => clause482 h v11 v5 v6
    have v21 : col 32 = 2 := Classical.byContradiction (fun h => clause33 v20 v19 h)
    have v22 : col 17 ≠ 2 := fun h => clause241 h v21
    have v23 : col 26 ≠ 2 := fun h => clause316 h v21
    have v24 : col 44 = 2 := Classical.byContradiction (fun h => clause479 v21 h h0 v4 h3)
    have v25 : col 17 = 1 := Classical.byContradiction (fun h => clause18 v1 h v22)
    have v26 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h v11 v23)
    have v27 : col 23 ≠ 2 := fun h => clause298 h v24
    have v28 : col 23 ≠ 1 := fun h => clause237 v25 h
    have v29 : col 23 ≠ 0 := fun h => clause290 h v26
    exact clause24 v29 v28 v27
  have clause484 : col 23 = 2 → col 44 ≠ 1 → col 14 ≠ 2 → False := by
    intro h0 h1 h2
    have v0 : col 37 ≠ 0 := fun h => clause391 h
    have v1 : col 37 ≠ 2 := fun h => clause295 h0 h
    have v2 : col 44 ≠ 2 := fun h => clause298 h0 h
    have v3 : col 37 = 1 := Classical.byContradiction (fun h => clause38 v0 h v1)
    have v4 : col 44 = 0 := Classical.byContradiction (fun h => clause45 h h1 v2)
    have v5 : col 14 ≠ 1 := fun h => clause222 h v3
    have v6 : col 14 ≠ 0 := fun h => clause224 h v4
    exact clause15 v6 v5 h2
  have clause485 : col 23 = 0 → col 20 ≠ 0 → col 26 ≠ 2 → col 44 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 26 ≠ 0 := fun h => clause290 h0 h
    have v1 : col 44 ≠ 0 := fun h => clause296 h0 h
    have v2 : col 26 = 1 := Classical.byContradiction (fun h => clause27 v0 h h2)
    have v3 : col 44 = 2 := Classical.byContradiction (fun h => clause45 v1 h3 h)
    have v4 : col 20 ≠ 1 := fun h => clause264 h v2
    have v5 : col 20 ≠ 2 := fun h => clause271 h v3
    exact clause21 h1 v4 v5
  have clause486 : col 13 = 0 → col 13 ≠ 2 → col 25 ≠ 2 → False := by
    intro h0 h1 h2
    have v0 : col 17 ≠ 0 := fun h => clause390 h
    have v1 : col 33 ≠ 0 := fun h => clause206 h0 h
    have v2 : col 15 = 2 := Classical.byContradiction (fun h => clause476 h h0 h1 h2)
    have v3 : col 4 ≠ 2 := fun h => clause94 h v2
    have v4 : col 14 ≠ 2 := fun h => clause217 h v2
    have v5 : col 46 ≠ 2 := fun h => clause229 v2 h
    have v6 : col 43 = 0 := Classical.byContradiction (fun h => clause483 h h0 h1 h2)
    have v7 : col 4 ≠ 0 := fun h => clause101 h v6
    have v8 : col 46 ≠ 0 := fun h => clause374 v6 h
    have v9 : col 4 = 1 := Classical.byContradiction (fun h => clause5 v7 h v3)
    have v10 : col 46 = 1 := Classical.byContradiction (fun h => clause47 v8 h v5)
    have v11 : col 32 ≠ 1 := fun h => clause96 v9 h
    have v12 : col 33 ≠ 1 := fun h => clause99 v9 h
    have v13 : col 25 ≠ 1 := fun h => clause312 h v10
    have v14 : col 44 ≠ 1 := fun h => clause378 h v10
    have v15 : col 33 = 2 := Classical.byContradiction (fun h => clause34 v1 v12 h)
    have v16 : col 25 = 0 := Classical.byContradiction (fun h => clause26 h v13 h2)
    have v17 : col 26 ≠ 2 := fun h => clause319 h v15
    have v18 : col 20 ≠ 0 := fun h => clause260 h v16
    have v19 : col 23 ≠ 2 := fun h => clause484 h v14 v4
    have v20 : col 23 ≠ 0 := fun h => clause485 h v18 v17 v14
    have v21 : col 23 = 1 := Classical.byContradiction (fun h => clause24 v20 h v19)
    have v22 : col 17 ≠ 1 := fun h => clause237 h v21
    have v23 : col 26 ≠ 1 := fun h => clause291 v21 h
    have v24 : col 17 = 2 := Classical.byContradiction (fun h => clause18 v0 v22 h)
    have v25 : col 32 ≠ 0 := fun h => clause482 h v23 v3 v1
    have v26 : col 32 ≠ 2 := fun h => clause241 v24 h
    exact clause33 v25 v11 v26
  have clause487 : col 26 = 0 → col 32 ≠ 2 → col 43 ≠ 1 → col 33 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 5 ≠ 0 := fun h => clause389 h
    have v1 : col 32 ≠ 0 := fun h => clause314 h0 h
    have v2 : col 33 ≠ 0 := fun h => clause317 h0 h
    have v3 : col 32 = 1 := Classical.byContradiction (fun h => clause33 v1 h h1)
    have v4 : col 33 = 2 := Classical.byContradiction (fun h => clause34 v2 h3 h)
    have v5 : col 4 ≠ 1 := fun h => clause96 h v3
    have v6 : col 5 ≠ 1 := fun h => clause108 h v3
    have v7 : col 4 ≠ 2 := fun h => clause100 h v4
    have v8 : col 4 = 0 := Classical.byContradiction (fun h => clause5 h v5 v7)
    have v9 : col 5 = 2 := Classical.byContradiction (fun h => clause6 v0 v6 h)
    have v10 : col 43 ≠ 0 := fun h => clause101 v8 h
    have v11 : col 43 ≠ 2 := fun h => clause112 v9 h
    exact clause44 v10 h2 v11
  have clause488 : col 26 = 2 → col 20 ≠ 0 → col 13 = 1 → False := by
    intro h0 h1 h2
    have v0 : col 49 ≠ 0 := fun h => clause394 h
    have v1 : col 49 ≠ 1 := fun h => clause213 h2 h
    have v2 : col 49 = 2 := Classical.byContradiction (fun h => clause50 v0 v1 h)
    have v3 : col 1 ≠ 2 := fun h => clause73 h v2
    have v4 : col 33 ≠ 1 := fun h => clause207 h2 h
    have v5 : col 20 ≠ 2 := fun h => clause265 h h0
    have v6 : col 33 ≠ 2 := fun h => clause319 h0 h
    have v7 : col 20 = 1 := Classical.byContradiction (fun h => clause21 h1 h v5)
    have v8 : col 33 = 0 := Classical.byContradiction (fun h => clause34 h v4 v6)
    have v9 : col 1 ≠ 1 := fun h => clause63 h v7
    have v10 : col 1 ≠ 0 := fun h => clause65 h v8
    exact clause2 v10 v9 v3
  have clause489 : col 23 = 1 → col 26 ≠ 2 → col 43 ≠ 1 → col 33 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 17 ≠ 0 := fun h => clause390 h
    have v1 : col 17 ≠ 1 := fun h => clause237 h h0
    have v2 : col 26 ≠ 1 := fun h => clause291 h0 h
    have v3 : col 17 = 2 := Classical.byContradiction (fun h => clause18 v0 v1 h)
    have v4 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h v2 h1)
    have v5 : col 32 ≠ 2 := fun h => clause241 v3 h
    exact clause487 v4 v5 h2 h3
  have clause490 : col 36 = 0 → col 39 ≠ 1 → col 42 ≠ 1 → col 40 ≠ 0 → col 11 ≠ 2 → col 31 ≠ 1 → col 10 ≠ 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 8 ≠ 1 := fun h => clause406 h h4 h3 h5
    have v1 : col 16 ≠ 0 := fun h => clause230 h h0
    have v2 : col 34 ≠ 0 := fun h => clause347 h h0
    have v3 : col 27 ≠ 0 := fun h => clause409 h h4 v1 h3 v2 h5
    have v4 : col 30 ≠ 2 := fun h => clause410 h v0 h4 v1 v2
    exact clause414 h1 v4 v3 h4 v1 h6 h2
  have clause491 : col 46 = 1 → col 13 = 1 → col 51 = 2 → False := by
    intro h0 h1 h2
    have v0 : col 50 ≠ 0 := fun h => clause395 h
    have v1 : col 19 ≠ 1 := fun h => clause399 h
    have v2 : col 34 ≠ 1 := fun h => clause210 h1 h
    have v3 : col 33 ≠ 1 := fun h => clause207 h1 h
    have v4 : col 29 ≠ 1 := fun h => clause204 h1 h
    have v5 : col 10 = 2 := Classical.byContradiction (fun h => clause469 h h2)
    have v6 : col 39 ≠ 2 := fun h => clause169 v5 h
    have v7 : col 38 ≠ 2 := fun h => clause166 v5 h
    have v8 : col 36 ≠ 2 := fun h => clause163 v5 h
    have v9 : col 25 ≠ 2 := fun h => clause160 v5 h
    have v10 : col 6 ≠ 2 := fun h => clause115 h v5
    have v11 : col 28 ≠ 2 := fun h => clause337 h h2
    have v12 : col 12 ≠ 2 := fun h => clause199 h h2
    have v13 : col 12 ≠ 1 := fun h => clause195 h h0
    have v14 : col 25 ≠ 1 := fun h => clause312 h h0
    have v15 : col 43 ≠ 1 := fun h => clause375 h h0
    have v16 : col 44 ≠ 1 := fun h => clause378 h h0
    have v17 : col 12 = 0 := Classical.byContradiction (fun h => clause13 h v13 v12)
    have v18 : col 25 = 0 := Classical.byContradiction (fun h => clause26 h v14 v9)
    have v19 : col 31 ≠ 0 := fun h => clause188 v17 h
    have v20 : col 10 ≠ 0 := fun h => clause158 h v18
    have v21 : col 20 ≠ 0 := fun h => clause260 h v18
    have v22 : col 26 ≠ 2 := fun h => clause488 h v21 h1
    have v23 : col 23 ≠ 0 := fun h => clause485 h v21 v22 v16
    have v24 : col 23 ≠ 1 := fun h => clause489 h v22 v15 v3
    have v25 : col 23 = 2 := Classical.byContradiction (fun h => clause24 v23 v24 h)
    have v26 : col 14 = 2 := Classical.byContradiction (fun h => clause484 v25 v16 h)
    have v27 : col 29 ≠ 2 := fun h => clause220 v26 h
    have v28 : col 29 = 0 := Classical.byContradiction (fun h => clause30 h v4 v27)
    have v29 : col 11 ≠ 0 := fun h => clause173 h v28
    have v30 : col 28 ≠ 0 := fun h => clause326 h v28
    have v31 : col 28 = 1 := Classical.byContradiction (fun h => clause29 v30 h v11)
    have v32 : col 31 ≠ 1 := fun h => clause330 v31 h
    have v33 : col 38 ≠ 1 := fun h => clause333 v31 h
    have v34 : col 31 = 2 := Classical.byContradiction (fun h => clause32 v19 v32 h)
    have v35 : col 38 = 0 := Classical.byContradiction (fun h => clause39 h v33 v7)
    have v36 : col 11 ≠ 2 := fun h => clause178 h v34
    have v37 : col 40 ≠ 2 := fun h => clause346 v34 h
    have v38 : col 40 ≠ 0 := fun h => clause356 v35 h
    have v39 : col 11 = 1 := Classical.byContradiction (fun h => clause12 v29 h v36)
    have v40 : col 40 = 1 := Classical.byContradiction (fun h => clause41 v38 h v37)
    have v41 : col 8 ≠ 1 := fun h => clause406 h v36 v38 v32
    have v42 : col 42 ≠ 1 := fun h => clause180 v39 h
    have v43 : col 39 ≠ 1 := fun h => clause363 h v40
    have v44 : col 36 ≠ 0 := fun h => clause490 h v43 v42 v38 v36 v32 v20
    have v45 : col 36 = 1 := Classical.byContradiction (fun h => clause37 v44 h v8)
    have v46 : col 50 ≠ 1 := fun h => clause354 v45 h
    have v47 : col 50 = 2 := Classical.byContradiction (fun h => clause51 v0 v46 h)
    have v48 : col 19 ≠ 2 := fun h => clause259 h v47
    have v49 : col 19 = 0 := Classical.byContradiction (fun h => clause20 h v1 v48)
    have v50 : col 34 ≠ 0 := fun h => clause251 v49 h
    have v51 : col 34 = 2 := Classical.byContradiction (fun h => clause35 v50 v2 h)
    have v52 : col 7 ≠ 2 := fun h => clause136 h v51
    have v53 : col 35 ≠ 0 := fun h => clause405 h v52 v50
    exact clause421 v41 v53 v52 v6 v10 v38 v42
  have clause492 : col 36 = 1 → col 46 = 2 → col 13 ≠ 2 → col 51 = 2 → False := by
    intro h0 h1 h2 h3
    have v0 : col 50 ≠ 0 := fun h => clause395 h
    have v1 : col 19 ≠ 1 := fun h => clause399 h
    have v2 : col 10 = 2 := Classical.byContradiction (fun h => clause469 h h3)
    have v3 : col 25 ≠ 2 := fun h => clause160 v2 h
    have v4 : col 13 ≠ 0 := fun h => clause486 h h2 v3
    have v5 : col 13 = 1 := Classical.byContradiction (fun h => clause14 v4 h h2)
    have v6 : col 15 ≠ 1 := fun h => clause201 v5 h
    have v7 : col 15 ≠ 2 := fun h => clause229 h h1
    have v8 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v6 v7)
    have v9 : col 4 ≠ 0 := fun h => clause92 h v8
    have v10 : col 34 ≠ 1 := fun h => clause210 v5 h
    have v11 : col 33 ≠ 1 := fun h => clause207 v5 h
    have v12 : col 29 ≠ 1 := fun h => clause204 v5 h
    have v13 : col 39 ≠ 2 := fun h => clause169 v2 h
    have v14 : col 38 ≠ 2 := fun h => clause166 v2 h
    have v15 : col 6 ≠ 2 := fun h => clause115 h v2
    have v16 : col 28 ≠ 2 := fun h => clause337 h h3
    have v17 : col 12 ≠ 2 := fun h => clause199 h h3
    have v18 : col 20 ≠ 1 := fun h => clause267 h h0
    have v19 : col 50 ≠ 1 := fun h => clause354 h0 h
    have v20 : col 29 = 0 := Classical.byContradiction (fun h => clause467 h1 v11 h2 v9 v18 h)
    have v21 : col 50 = 2 := Classical.byContradiction (fun h => clause51 v0 v19 h)
    have v22 : col 11 ≠ 0 := fun h => clause173 h v20
    have v23 : col 28 ≠ 0 := fun h => clause326 h v20
    have v24 : col 19 ≠ 2 := fun h => clause259 h v21
    have v25 : col 28 = 1 := Classical.byContradiction (fun h => clause29 v23 h v16)
    have v26 : col 19 = 0 := Classical.byContradiction (fun h => clause20 h v1 v24)
    have v27 : col 31 ≠ 1 := fun h => clause330 v25 h
    have v28 : col 38 ≠ 1 := fun h => clause333 v25 h
    have v29 : col 34 ≠ 0 := fun h => clause251 v26 h
    have v30 : col 12 ≠ 1 := fun h => clause429 v2 v28 v12 h
    have v31 : col 38 = 0 := Classical.byContradiction (fun h => clause39 h v28 v14)
    have v32 : col 34 = 2 := Classical.byContradiction (fun h => clause35 v29 v10 h)
    have v33 : col 12 = 0 := Classical.byContradiction (fun h => clause13 h v30 v17)
    have v34 : col 40 ≠ 0 := fun h => clause356 v31 h
    have v35 : col 7 ≠ 2 := fun h => clause136 h v32
    have v36 : col 31 ≠ 0 := fun h => clause188 v33 h
    have v37 : col 35 ≠ 0 := fun h => clause405 h v35 v29
    have v38 : col 31 = 2 := Classical.byContradiction (fun h => clause32 v36 v27 h)
    have v39 : col 11 ≠ 2 := fun h => clause178 h v38
    have v40 : col 11 = 1 := Classical.byContradiction (fun h => clause12 v22 h v39)
    have v41 : col 8 ≠ 1 := fun h => clause406 h v39 v34 v27
    have v42 : col 42 ≠ 1 := fun h => clause180 v40 h
    exact clause421 v41 v37 v35 v13 v15 v34 v42
  have clause493 : col 28 = 1 → col 7 ≠ 2 → col 36 ≠ 1 → col 29 ≠ 1 → col 51 = 2 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 18 ≠ 1 := fun h => clause398 h
    have v1 : col 10 = 2 := Classical.byContradiction (fun h => clause469 h h4)
    have v2 : col 36 ≠ 2 := fun h => clause163 v1 h
    have v3 : col 36 = 0 := Classical.byContradiction (fun h => clause37 h h2 v2)
    have v4 : col 34 ≠ 0 := fun h => clause347 h v3
    have v5 : col 35 ≠ 0 := fun h => clause405 h h1 v4
    have v6 : col 39 ≠ 2 := fun h => clause169 v1 h
    have v7 : col 38 ≠ 2 := fun h => clause166 v1 h
    have v8 : col 6 ≠ 2 := fun h => clause115 h v1
    have v9 : col 12 ≠ 2 := fun h => clause199 h h4
    have v10 : col 31 ≠ 1 := fun h => clause330 h0 h
    have v11 : col 38 ≠ 1 := fun h => clause333 h0 h
    have v12 : col 12 ≠ 1 := fun h => clause429 v1 v11 h3 h
    have v13 : col 38 = 0 := Classical.byContradiction (fun h => clause39 h v11 v7)
    have v14 : col 12 = 0 := Classical.byContradiction (fun h => clause13 h v12 v9)
    have v15 : col 40 ≠ 0 := fun h => clause356 v13 h
    have v16 : col 18 ≠ 0 := fun h => clause182 v14 h
    have v17 : col 31 ≠ 0 := fun h => clause188 v14 h
    have v18 : col 18 = 2 := Classical.byContradiction (fun h => clause19 v16 v0 h)
    have v19 : col 31 = 2 := Classical.byContradiction (fun h => clause32 v17 v10 h)
    have v20 : col 48 ≠ 2 := fun h => clause250 v18 h
    have v21 : col 11 ≠ 2 := fun h => clause178 h v19
    have v22 : col 40 ≠ 2 := fun h => clause346 v19 h
    have v23 : col 8 ≠ 1 := fun h => clause406 h v21 v15 v10
    have v24 : col 40 = 1 := Classical.byContradiction (fun h => clause41 v15 h v22)
    have v25 : col 42 = 1 := Classical.byContradiction (fun h => clause421 v23 v5 h1 v6 v8 v15 h)
    have v26 : col 39 ≠ 1 := fun h => clause363 h v24
    exact clause453 v25 v21 v10 v15 v26 v20 h2
  have clause494 : col 25 = 0 → col 13 ≠ 2 → col 51 = 2 → False := by
    intro h0 h1 h2
    have v0 : col 49 ≠ 0 := fun h => clause394 h
    have v1 : col 10 = 2 := Classical.byContradiction (fun h => clause469 h h2)
    have v2 : col 25 ≠ 2 := fun h => clause160 v1 h
    have v3 : col 13 ≠ 0 := fun h => clause486 h h1 v2
    have v4 : col 13 = 1 := Classical.byContradiction (fun h => clause14 v3 h h1)
    have v5 : col 46 ≠ 1 := fun h => clause491 h v4 h2
    have v6 : col 49 ≠ 1 := fun h => clause213 v4 h
    have v7 : col 49 = 2 := Classical.byContradiction (fun h => clause50 v0 v6 h)
    have v8 : col 1 ≠ 2 := fun h => clause73 h v7
    have v9 : col 34 ≠ 1 := fun h => clause210 v4 h
    have v10 : col 33 ≠ 1 := fun h => clause207 v4 h
    have v11 : col 29 ≠ 1 := fun h => clause204 v4 h
    have v12 : col 15 ≠ 1 := fun h => clause201 v4 h
    have v13 : col 36 ≠ 2 := fun h => clause163 v1 h
    have v14 : col 28 ≠ 2 := fun h => clause337 h h2
    have v15 : col 20 ≠ 0 := fun h => clause260 h h0
    have v16 : col 46 ≠ 0 := fun h => clause311 h0 h
    have v17 : col 26 ≠ 2 := fun h => clause488 h v15 v4
    have v18 : col 46 = 2 := Classical.byContradiction (fun h => clause47 v16 v5 h)
    have v19 : col 15 ≠ 2 := fun h => clause229 h v18
    have v20 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v12 v19)
    have v21 : col 4 ≠ 0 := fun h => clause92 h v20
    have v22 : col 36 ≠ 1 := fun h => clause492 h v18 h1 h2
    have v23 : col 36 = 0 := Classical.byContradiction (fun h => clause37 h v22 v13)
    have v24 : col 34 ≠ 0 := fun h => clause347 h v23
    have v25 : col 34 = 2 := Classical.byContradiction (fun h => clause35 v24 v9 h)
    have v26 : col 7 ≠ 2 := fun h => clause136 h v25
    have v27 : col 28 ≠ 1 := fun h => clause493 h v26 v22 v11 h2
    have v28 : col 28 = 0 := Classical.byContradiction (fun h => clause29 h v27 v14)
    have v29 : col 29 ≠ 0 := fun h => clause326 v28 h
    have v30 : col 29 = 2 := Classical.byContradiction (fun h => clause30 v29 v11 h)
    have v31 : col 20 = 1 := Classical.byContradiction (fun h => clause467 v18 v10 h1 v21 h v29)
    have v32 : col 14 ≠ 2 := fun h => clause220 h v30
    have v33 : col 1 ≠ 1 := fun h => clause63 h v31
    have v34 : col 44 ≠ 1 := fun h => clause270 v31 h
    have v35 : col 23 ≠ 2 := fun h => clause484 h v34 v32
    have v36 : col 1 = 0 := Classical.byContradiction (fun h => clause2 h v33 v8)
    have v37 : col 23 ≠ 0 := fun h => clause485 h v15 v17 v34
    have v38 : col 23 = 1 := Classical.byContradiction (fun h => clause24 v37 h v35)
    have v39 : col 33 ≠ 0 := fun h => clause65 v36 h
    have v40 : col 43 = 1 := Classical.byContradiction (fun h => clause489 v38 v17 h v10)
    have v41 : col 33 = 2 := Classical.byContradiction (fun h => clause34 v39 v10 h)
    have v42 : col 4 ≠ 1 := fun h => clause102 h v40
    have v43 : col 4 ≠ 2 := fun h => clause100 h v41
    exact clause5 v21 v42 v43
  have clause495 : col 28 = 0 → col 20 ≠ 1 → col 43 ≠ 2 → col 46 ≠ 1 → col 33 ≠ 1 → col 13 ≠ 2 → col 38 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 18 ≠ 1 := fun h => clause398 h
    have v1 : col 18 ≠ 0 := fun h => clause242 h h0
    have v2 : col 29 ≠ 0 := fun h => clause326 h0 h
    have v3 : col 38 ≠ 0 := fun h => clause332 h0 h
    have v4 : col 18 = 2 := Classical.byContradiction (fun h => clause19 v1 v0 h)
    have v5 : col 4 = 0 := Classical.byContradiction (fun h => clause468 h4 h3 h2 h5 h h1 v2)
    have v6 : col 38 = 1 := Classical.byContradiction (fun h => clause39 v3 h h6)
    have v7 : col 2 ≠ 2 := fun h => clause79 h v4
    have v8 : col 2 ≠ 0 := fun h => clause74 h v5
    have v9 : col 2 ≠ 1 := fun h => clause81 h v6
    exact clause3 v8 v9 v7
  have clause496 : col 13 ≠ 2 → col 51 = 2 → False := by
    intro h0 h1
    have v0 : col 10 = 2 := Classical.byContradiction (fun h => clause469 h h1)
    have v1 : col 38 ≠ 2 := fun h => clause166 v0 h
    have v2 : col 25 ≠ 2 := fun h => clause160 v0 h
    have v3 : col 28 ≠ 2 := fun h => clause337 h h1
    have v4 : col 12 ≠ 2 := fun h => clause199 h h1
    have v5 : col 13 ≠ 0 := fun h => clause486 h h0 v2
    have v6 : col 13 = 1 := Classical.byContradiction (fun h => clause14 v5 h h0)
    have v7 : col 29 ≠ 1 := fun h => clause204 v6 h
    have v8 : col 33 ≠ 1 := fun h => clause207 v6 h
    have v9 : col 46 ≠ 1 := fun h => clause491 h v6 h1
    have v10 : col 43 ≠ 2 := fun h => clause473 h v9 v2
    have v11 : col 25 ≠ 0 := fun h => clause494 h h0 h1
    have v12 : col 25 = 1 := Classical.byContradiction (fun h => clause26 v11 h v2)
    have v13 : col 20 ≠ 1 := fun h => clause261 h v12
    have v14 : col 21 ≠ 1 := fun h => clause273 h v12
    have v15 : col 28 ≠ 0 := fun h => clause495 h v13 v10 v9 v8 h0 v1
    have v16 : col 28 = 1 := Classical.byContradiction (fun h => clause29 v15 h v3)
    have v17 : col 38 ≠ 1 := fun h => clause333 v16 h
    have v18 : col 12 ≠ 1 := fun h => clause429 v0 v17 v7 h
    have v19 : col 12 = 0 := Classical.byContradiction (fun h => clause13 h v18 v4)
    have v20 : col 21 ≠ 0 := fun h => clause185 v19 h
    have v21 : col 46 ≠ 0 := fun h => clause194 v19 h
    have v22 : col 21 = 2 := Classical.byContradiction (fun h => clause22 v20 v14 h)
    have v23 : col 46 = 2 := Classical.byContradiction (fun h => clause47 v21 v9 h)
    have v24 : col 7 ≠ 2 := fun h => clause133 h v22
    have v25 : col 36 ≠ 1 := fun h => clause492 h v23 h0 h1
    exact clause493 v16 v24 v25 v7 h1
  have clause497 : col 36 = 1 → col 34 ≠ 2 → False := by
    intro h0 h1
    have v0 : col 50 ≠ 0 := fun h => clause395 h
    have v1 : col 19 ≠ 1 := fun h => clause399 h
    have v2 : col 34 ≠ 1 := fun h => clause348 h h0
    have v3 : col 50 ≠ 1 := fun h => clause354 h0 h
    have v4 : col 34 = 0 := Classical.byContradiction (fun h => clause35 h v2 h1)
    have v5 : col 50 = 2 := Classical.byContradiction (fun h => clause51 v0 v3 h)
    have v6 : col 19 ≠ 0 := fun h => clause251 h v4
    have v7 : col 19 ≠ 2 := fun h => clause259 h v5
    exact clause20 v6 v1 v7
  have clause498 : col 28 = 1 → col 51 = 2 → False := by
    intro h0 h1
    have v0 : col 10 = 2 := Classical.byContradiction (fun h => clause469 h h1)
    have v1 : col 36 ≠ 2 := fun h => clause163 v0 h
    have v2 : col 13 = 2 := Classical.byContradiction (fun h => clause496 h h1)
    have v3 : col 34 ≠ 2 := fun h => clause211 v2 h
    have v4 : col 36 ≠ 1 := fun h => clause497 h v3
    have v5 : col 36 = 0 := Classical.byContradiction (fun h => clause37 h v4 v1)
    have v6 : col 16 ≠ 0 := fun h => clause230 h v5
    have v7 : col 29 ≠ 2 := fun h => clause205 v2 h
    have v8 : col 12 ≠ 2 := fun h => clause199 h h1
    have v9 : col 29 ≠ 1 := fun h => clause327 h0 h
    have v10 : col 31 ≠ 1 := fun h => clause330 h0 h
    have v11 : col 38 ≠ 1 := fun h => clause333 h0 h
    have v12 : col 7 = 2 := Classical.byContradiction (fun h => clause493 h0 h v4 v9 h1)
    have v13 : col 29 = 0 := Classical.byContradiction (fun h => clause30 h v9 v7)
    have v14 : col 12 ≠ 1 := fun h => clause429 v0 v11 v9 h
    have v15 : col 16 ≠ 2 := fun h => clause130 v12 h
    have v16 : col 11 ≠ 0 := fun h => clause173 h v13
    have v17 : col 12 = 0 := Classical.byContradiction (fun h => clause13 h v14 v8)
    have v18 : col 16 = 1 := Classical.byContradiction (fun h => clause17 v6 h v15)
    have v19 : col 31 ≠ 0 := fun h => clause188 v17 h
    have v20 : col 11 ≠ 1 := fun h => clause171 h v18
    have v21 : col 31 = 2 := Classical.byContradiction (fun h => clause32 v19 v10 h)
    have v22 : col 11 = 2 := Classical.byContradiction (fun h => clause12 v16 v20 h)
    exact clause178 v22 v21
  have clause499 : col 33 = 0 → col 51 = 2 → False := by
    intro h0 h1
    have v0 : col 49 ≠ 0 := fun h => clause394 h
    have v1 : col 37 ≠ 0 := fun h => clause391 h
    have v2 : col 13 = 2 := Classical.byContradiction (fun h => clause496 h h1)
    have v3 : col 29 ≠ 2 := fun h => clause205 v2 h
    have v4 : col 28 ≠ 2 := fun h => clause337 h h1
    have v5 : col 28 ≠ 1 := fun h => clause498 h h1
    have v6 : col 28 = 0 := Classical.byContradiction (fun h => clause29 h v5 v4)
    have v7 : col 29 ≠ 0 := fun h => clause326 v6 h
    have v8 : col 29 = 1 := Classical.byContradiction (fun h => clause30 v7 h v3)
    have v9 : col 14 ≠ 1 := fun h => clause219 h v8
    have v10 : col 10 = 2 := Classical.byContradiction (fun h => clause469 h h1)
    have v11 : col 25 ≠ 2 := fun h => clause160 v10 h
    have v12 : col 49 ≠ 2 := fun h => clause214 v2 h
    have v13 : col 49 = 1 := Classical.byContradiction (fun h => clause50 v0 h v12)
    have v14 : col 1 ≠ 1 := fun h => clause72 h v13
    have v15 : col 20 ≠ 0 := fun h => clause471 h v14 v11
    have v16 : col 15 ≠ 2 := fun h => clause202 v2 h
    have v17 : col 1 ≠ 0 := fun h => clause65 h h0
    have v18 : col 26 ≠ 0 := fun h => clause317 h h0
    have v19 : col 1 = 2 := Classical.byContradiction (fun h => clause2 v17 v14 h)
    have v20 : col 20 ≠ 2 := fun h => clause64 v19 h
    have v21 : col 20 = 1 := Classical.byContradiction (fun h => clause21 v15 h v20)
    have v22 : col 26 ≠ 1 := fun h => clause264 v21 h
    have v23 : col 44 ≠ 1 := fun h => clause270 v21 h
    have v24 : col 26 = 2 := Classical.byContradiction (fun h => clause27 v18 v22 h)
    have v25 : col 23 ≠ 2 := fun h => clause292 h v24
    have v26 : col 32 ≠ 2 := fun h => clause316 v24 h
    have v27 : col 15 ≠ 1 := fun h => clause472 v26 v22 v15 h v11
    have v28 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v27 v16)
    have v29 : col 14 ≠ 0 := fun h => clause215 h v28
    have v30 : col 14 = 2 := Classical.byContradiction (fun h => clause15 v29 v9 h)
    have v31 : col 37 ≠ 2 := fun h => clause223 v30 h
    have v32 : col 44 ≠ 2 := fun h => clause226 v30 h
    have v33 : col 37 = 1 := Classical.byContradiction (fun h => clause38 v1 h v31)
    have v34 : col 44 = 0 := Classical.byContradiction (fun h => clause45 h v23 v32)
    have v35 : col 23 ≠ 1 := fun h => clause294 h v33
    have v36 : col 23 ≠ 0 := fun h => clause296 h v34
    exact clause24 v36 v35 v25
  have clause500 : col 51 = 2 → False := by
    intro h0
    have v0 : col 49 ≠ 0 := fun h => clause394 h
    have v1 : col 18 ≠ 1 := fun h => clause398 h
    have v2 : col 37 ≠ 0 := fun h => clause391 h
    have v3 : col 17 ≠ 0 := fun h => clause390 h
    have v4 : col 28 ≠ 2 := fun h => clause337 h h0
    have v5 : col 10 = 2 := Classical.byContradiction (fun h => clause469 h h0)
    have v6 : col 25 ≠ 2 := fun h => clause160 v5 h
    have v7 : col 38 ≠ 2 := fun h => clause166 v5 h
    have v8 : col 13 = 2 := Classical.byContradiction (fun h => clause496 h h0)
    have v9 : col 15 ≠ 2 := fun h => clause202 v8 h
    have v10 : col 29 ≠ 2 := fun h => clause205 v8 h
    have v11 : col 33 ≠ 2 := fun h => clause208 v8 h
    have v12 : col 49 ≠ 2 := fun h => clause214 v8 h
    have v13 : col 49 = 1 := Classical.byContradiction (fun h => clause50 v0 h v12)
    have v14 : col 1 ≠ 1 := fun h => clause72 h v13
    have v15 : col 20 ≠ 0 := fun h => clause471 h v14 v6
    have v16 : col 28 ≠ 1 := fun h => clause498 h h0
    have v17 : col 28 = 0 := Classical.byContradiction (fun h => clause29 h v16 v4)
    have v18 : col 18 ≠ 0 := fun h => clause242 h v17
    have v19 : col 29 ≠ 0 := fun h => clause326 v17 h
    have v20 : col 38 ≠ 0 := fun h => clause332 v17 h
    have v21 : col 18 = 2 := Classical.byContradiction (fun h => clause19 v18 v1 h)
    have v22 : col 29 = 1 := Classical.byContradiction (fun h => clause30 v19 h v10)
    have v23 : col 38 = 1 := Classical.byContradiction (fun h => clause39 v20 h v7)
    have v24 : col 2 ≠ 2 := fun h => clause79 h v21
    have v25 : col 14 ≠ 1 := fun h => clause219 h v22
    have v26 : col 2 ≠ 1 := fun h => clause81 h v23
    have v27 : col 2 = 0 := Classical.byContradiction (fun h => clause3 h v26 v24)
    have v28 : col 4 ≠ 0 := fun h => clause74 v27 h
    have v29 : col 33 ≠ 0 := fun h => clause499 h h0
    have v30 : col 33 = 1 := Classical.byContradiction (fun h => clause34 v29 h v11)
    have v31 : col 4 ≠ 1 := fun h => clause99 h v30
    have v32 : col 26 ≠ 1 := fun h => clause318 h v30
    have v33 : col 4 = 2 := Classical.byContradiction (fun h => clause5 v28 v31 h)
    have v34 : col 32 ≠ 2 := fun h => clause97 v33 h
    have v35 : col 15 ≠ 1 := fun h => clause472 v34 v32 v15 h v6
    have v36 : col 20 ≠ 2 := fun h => clause470 h v34 v32 v25
    have v37 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v35 v9)
    have v38 : col 20 = 1 := Classical.byContradiction (fun h => clause21 v15 h v36)
    have v39 : col 14 ≠ 0 := fun h => clause215 h v37
    have v40 : col 44 ≠ 1 := fun h => clause270 v38 h
    have v41 : col 14 = 2 := Classical.byContradiction (fun h => clause15 v39 v25 h)
    have v42 : col 37 ≠ 2 := fun h => clause223 v41 h
    have v43 : col 44 ≠ 2 := fun h => clause226 v41 h
    have v44 : col 37 = 1 := Classical.byContradiction (fun h => clause38 v2 h v42)
    have v45 : col 44 = 0 := Classical.byContradiction (fun h => clause45 h v40 v43)
    have v46 : col 23 ≠ 1 := fun h => clause294 h v44
    have v47 : col 23 ≠ 0 := fun h => clause296 h v45
    have v48 : col 23 = 2 := Classical.byContradiction (fun h => clause24 v47 v46 h)
    have v49 : col 17 ≠ 2 := fun h => clause238 h v48
    have v50 : col 26 ≠ 2 := fun h => clause292 v48 h
    have v51 : col 17 = 1 := Classical.byContradiction (fun h => clause18 v3 h v49)
    have v52 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h v32 v50)
    have v53 : col 32 ≠ 1 := fun h => clause240 v51 h
    have v54 : col 32 ≠ 0 := fun h => clause314 v52 h
    exact clause33 v54 v53 v34
  have clause501 : col 51 ≠ 0 → False := by
    intro h0
    have v0 : col 51 ≠ 2 := fun h => clause500 h
    have v1 : col 51 ≠ 1 := fun h => clause402 h
    exact clause52 h0 v1 v0
  have clause502 : col 12 = 0 → False := by
    intro h0
    have v0 : col 51 = 0 := Classical.byContradiction (fun h => clause501 h)
    exact clause197 h0 v0
  have clause503 : col 28 = 0 → False := by
    intro h0
    have v0 : col 51 = 0 := Classical.byContradiction (fun h => clause501 h)
    exact clause335 h0 v0
  have clause504 : col 23 = 2 → col 26 = 0 → col 25 ≠ 2 → col 44 ≠ 1 → col 4 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 17 ≠ 0 := fun h => clause390 h
    have v1 : col 33 ≠ 0 := fun h => clause317 h1 h
    have v2 : col 32 ≠ 0 := fun h => clause314 h1 h
    have v3 : col 17 ≠ 2 := fun h => clause238 h h0
    have v4 : col 14 = 2 := Classical.byContradiction (fun h => clause484 h0 h3 h)
    have v5 : col 17 = 1 := Classical.byContradiction (fun h => clause18 v0 h v3)
    have v6 : col 15 ≠ 2 := fun h => clause217 v4 h
    have v7 : col 32 ≠ 1 := fun h => clause240 v5 h
    have v8 : col 32 = 2 := Classical.byContradiction (fun h => clause33 v2 v7 h)
    have v9 : col 4 ≠ 2 := fun h => clause97 h v8
    have v10 : col 15 ≠ 1 := fun h => clause477 h v9 v1 h2
    have v11 : col 4 = 0 := Classical.byContradiction (fun h => clause5 h h4 v9)
    have v12 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v10 v6)
    exact clause92 v11 v12
  have clause505 : col 7 = 2 → col 16 ≠ 0 → col 39 ≠ 2 → col 6 ≠ 2 → col 27 ≠ 0 → col 47 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 16 ≠ 2 := fun h => clause130 h0 h
    have v1 : col 35 ≠ 2 := fun h => clause139 h0 h
    have v2 : col 16 = 1 := Classical.byContradiction (fun h => clause17 h1 h v0)
    have v3 : col 6 ≠ 1 := fun h => clause117 h v2
    have v4 : col 6 = 0 := Classical.byContradiction (fun h => clause7 h v3 h3)
    have v5 : col 47 ≠ 0 := fun h => clause122 v4 h
    have v6 : col 47 = 1 := Classical.byContradiction (fun h => clause48 v5 h h5)
    have v7 : col 39 ≠ 1 := fun h => clause366 h v6
    have v8 : col 39 = 0 := Classical.byContradiction (fun h => clause40 h v7 h2)
    have v9 : col 30 = 0 := Classical.byContradiction (fun h => clause433 h h4 h5 v7 v1)
    exact clause341 v9 v8
  have clause506 : col 16 = 1 → col 8 ≠ 0 → col 6 ≠ 2 → col 40 ≠ 0 → col 48 ≠ 0 → col 47 ≠ 2 → col 11 ≠ 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 6 ≠ 1 := fun h => clause117 h h0
    have v1 : col 11 ≠ 1 := fun h => clause171 h h0
    have v2 : col 6 = 0 := Classical.byContradiction (fun h => clause7 h v0 h2)
    have v3 : col 11 = 2 := Classical.byContradiction (fun h => clause12 h6 v1 h)
    have v4 : col 47 ≠ 0 := fun h => clause122 v2 h
    have v5 : col 8 ≠ 2 := fun h => clause142 h v3
    have v6 : col 47 = 1 := Classical.byContradiction (fun h => clause48 v4 h h5)
    have v7 : col 8 = 1 := Classical.byContradiction (fun h => clause9 h1 h v5)
    have v8 : col 39 ≠ 1 := fun h => clause366 h v6
    exact clause416 v7 v8 h5 h4 h3
  have clause507 : col 10 = 2 → col 40 ≠ 0 → col 48 ≠ 0 → col 47 ≠ 2 → col 11 ≠ 0 → col 34 ≠ 2 → col 36 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 27 ≠ 0 := fun h => clause432 h h2 h3
    have v1 : col 6 ≠ 2 := fun h => clause115 h h0
    have v2 : col 36 ≠ 2 := fun h => clause163 h0 h
    have v3 : col 39 ≠ 2 := fun h => clause169 h0 h
    have v4 : col 36 = 0 := Classical.byContradiction (fun h => clause37 h h6 v2)
    have v5 : col 16 ≠ 0 := fun h => clause230 h v4
    have v6 : col 34 ≠ 0 := fun h => clause347 h v4
    have v7 : col 34 = 1 := Classical.byContradiction (fun h => clause35 v6 h h5)
    have v8 : col 7 ≠ 1 := fun h => clause135 h v7
    have v9 : col 7 ≠ 2 := fun h => clause505 h v5 v3 v1 v0 h3
    have v10 : col 7 = 0 := Classical.byContradiction (fun h => clause8 h v8 v9)
    have v11 : col 35 ≠ 0 := fun h => clause405 h v9 v6
    have v12 : col 8 ≠ 0 := fun h => clause125 v10 h
    have v13 : col 16 ≠ 1 := fun h => clause506 h v12 v1 h1 h2 h3 h4
    have v14 : col 16 = 2 := Classical.byContradiction (fun h => clause17 v5 v13 h)
    have v15 : col 11 ≠ 2 := fun h => clause172 h v14
    have v16 : col 11 = 1 := Classical.byContradiction (fun h => clause12 h4 h v15)
    have v17 : col 8 ≠ 1 := fun h => clause141 h v16
    have v18 : col 42 ≠ 1 := fun h => clause180 v16 h
    exact clause421 v17 v11 v9 v3 v1 h1 v18
  have clause508 : col 16 = 2 → col 39 ≠ 1 → col 40 ≠ 0 → col 11 ≠ 0 → col 10 ≠ 0 → col 36 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 11 ≠ 2 := fun h => clause172 h h0
    have v1 : col 36 ≠ 2 := fun h => clause232 h0 h
    have v2 : col 11 = 1 := Classical.byContradiction (fun h => clause12 h3 h v0)
    have v3 : col 36 = 0 := Classical.byContradiction (fun h => clause37 h h5 v1)
    have v4 : col 31 ≠ 1 := fun h => clause177 v2 h
    have v5 : col 42 ≠ 1 := fun h => clause180 v2 h
    exact clause490 v3 h1 v5 h2 v0 v4 h4
  have clause509 : col 16 = 1 → col 8 ≠ 1 → col 39 ≠ 1 → col 27 ≠ 0 → col 47 ≠ 2 → col 11 ≠ 0 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 7 ≠ 1 := fun h => clause129 h h0
    have v1 : col 11 ≠ 1 := fun h => clause171 h h0
    have v2 : col 11 = 2 := Classical.byContradiction (fun h => clause12 h5 v1 h)
    have v3 : col 8 ≠ 2 := fun h => clause142 h v2
    have v4 : col 8 = 0 := Classical.byContradiction (fun h => clause9 h h1 v3)
    have v5 : col 7 ≠ 0 := fun h => clause125 h v4
    have v6 : col 30 ≠ 0 := fun h => clause143 v4 h
    have v7 : col 7 = 2 := Classical.byContradiction (fun h => clause8 v5 v0 h)
    have v8 : col 35 = 2 := Classical.byContradiction (fun h => clause433 v6 h3 h4 h2 h)
    exact clause139 v7 v8
  have clause510 : col 30 ≠ 0 → col 7 ≠ 0 → col 39 ≠ 1 → col 38 ≠ 1 → col 27 ≠ 0 → col 47 ≠ 2 → col 29 ≠ 1 → col 21 ≠ 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have v0 : col 12 ≠ 0 := fun h => clause502 h
    have v1 : col 12 ≠ 1 := fun h => clause445 h0 h3 h6 h
    have v2 : col 35 = 2 := Classical.byContradiction (fun h => clause433 h0 h4 h5 h2 h)
    have v3 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v0 v1 h)
    have v4 : col 7 ≠ 2 := fun h => clause139 h v2
    have v5 : col 21 ≠ 2 := fun h => clause187 v3 h
    have v6 : col 7 = 1 := Classical.byContradiction (fun h => clause8 h1 h v4)
    have v7 : col 21 = 1 := Classical.byContradiction (fun h => clause22 h7 h v5)
    exact clause132 v6 v7
  have clause511 : col 28 = 2 → col 47 ≠ 2 → col 11 ≠ 0 → col 29 ≠ 1 → col 2 ≠ 2 → col 34 ≠ 2 → col 25 = 0 → col 36 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have v0 : col 18 ≠ 1 := fun h => clause398 h
    have v1 : col 21 ≠ 0 := fun h => clause272 h h6
    have v2 : col 10 ≠ 0 := fun h => clause158 h h6
    have v3 : col 18 ≠ 2 := fun h => clause244 h h0
    have v4 : col 38 ≠ 2 := fun h => clause334 h0 h
    have v5 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v0 v3)
    have v6 : col 2 ≠ 0 := fun h => clause77 h v5
    have v7 : col 48 ≠ 0 := fun h => clause248 v5 h
    have v8 : col 2 = 1 := Classical.byContradiction (fun h => clause3 v6 h h4)
    have v9 : col 27 ≠ 0 := fun h => clause432 h v7 h1
    have v10 : col 38 ≠ 1 := fun h => clause81 v8 h
    have v11 : col 38 = 0 := Classical.byContradiction (fun h => clause39 h v10 v4)
    have v12 : col 40 ≠ 0 := fun h => clause356 v11 h
    have v13 : col 10 ≠ 2 := fun h => clause507 h v12 v7 h1 h2 h5 h7
    have v14 : col 39 ≠ 1 := fun h => clause435 h v12 v13 v10
    have v15 : col 8 ≠ 1 := fun h => clause416 h v14 h1 v7 v12
    have v16 : col 16 ≠ 2 := fun h => clause508 h v14 v12 h2 v2 h7
    have v17 : col 16 ≠ 1 := fun h => clause509 h v15 v14 v9 h1 h2
    have v18 : col 16 = 0 := Classical.byContradiction (fun h => clause17 h v17 v16)
    have v19 : col 7 ≠ 0 := fun h => clause128 h v18
    have v20 : col 30 = 0 := Classical.byContradiction (fun h => clause510 h v19 v14 v10 v9 h1 h3 v1)
    have v21 : col 8 ≠ 0 := fun h => clause143 h v20
    have v22 : col 34 ≠ 0 := fun h => clause434 v20 h v15
    have v23 : col 8 = 2 := Classical.byContradiction (fun h => clause9 v21 v15 h)
    have v24 : col 34 = 1 := Classical.byContradiction (fun h => clause35 v22 h h5)
    have v25 : col 7 ≠ 2 := fun h => clause127 h v23
    have v26 : col 7 ≠ 1 := fun h => clause135 h v24
    exact clause8 v19 v26 v25
  have clause512 : col 10 ≠ 2 → col 28 ≠ 2 → col 47 ≠ 2 → col 11 ≠ 0 → col 29 ≠ 1 → col 25 = 0 → col 36 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 28 ≠ 0 := fun h => clause503 h
    have v1 : col 12 ≠ 0 := fun h => clause502 h
    have v2 : col 18 ≠ 1 := fun h => clause398 h
    have v3 : col 28 = 1 := Classical.byContradiction (fun h => clause29 v0 h h1)
    have v4 : col 38 ≠ 1 := fun h => clause333 v3 h
    have v5 : col 31 ≠ 1 := fun h => clause330 v3 h
    have v6 : col 21 ≠ 0 := fun h => clause272 h h5
    have v7 : col 10 ≠ 0 := fun h => clause158 h h5
    have v8 : col 10 = 1 := Classical.byContradiction (fun h => clause11 v7 h h0)
    have v9 : col 12 ≠ 1 := fun h => clause450 h6 h v4 h0 h1
    have v10 : col 39 ≠ 1 := fun h => clause168 v8 h
    have v11 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v1 v9 h)
    have v12 : col 18 ≠ 2 := fun h => clause184 v11 h
    have v13 : col 21 ≠ 2 := fun h => clause187 v11 h
    have v14 : col 31 ≠ 2 := fun h => clause190 v11 h
    have v15 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v2 v12)
    have v16 : col 21 = 1 := Classical.byContradiction (fun h => clause22 v6 h v13)
    have v17 : col 31 = 0 := Classical.byContradiction (fun h => clause32 h v5 v14)
    have v18 : col 48 ≠ 0 := fun h => clause248 v15 h
    have v19 : col 7 ≠ 1 := fun h => clause132 h v16
    have v20 : col 40 ≠ 0 := fun h => clause344 v17 h
    have v21 : col 27 ≠ 0 := fun h => clause432 h v18 h2
    have v22 : col 8 ≠ 1 := fun h => clause416 h v10 h2 v18 v20
    have v23 : col 16 ≠ 2 := fun h => clause508 h v10 v20 h3 v7 h6
    have v24 : col 16 ≠ 1 := fun h => clause509 h v22 v10 v21 h2 h3
    have v25 : col 16 = 0 := Classical.byContradiction (fun h => clause17 h v24 v23)
    have v26 : col 7 ≠ 0 := fun h => clause128 h v25
    have v27 : col 30 = 0 := Classical.byContradiction (fun h => clause510 h v26 v10 v4 v21 h2 h4 v6)
    have v28 : col 7 = 2 := Classical.byContradiction (fun h => clause8 v26 v19 h)
    have v29 : col 8 ≠ 0 := fun h => clause143 h v27
    have v30 : col 8 ≠ 2 := fun h => clause127 v28 h
    exact clause9 v29 v22 v30
  have clause513 : col 47 ≠ 2 → col 11 ≠ 0 → col 36 ≠ 1 → col 29 ≠ 1 → col 2 ≠ 2 → col 34 ≠ 2 → col 25 = 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 18 ≠ 1 := fun h => clause398 h
    have v1 : col 12 ≠ 0 := fun h => clause502 h
    have v2 : col 28 ≠ 0 := fun h => clause503 h
    have v3 : col 28 ≠ 2 := fun h => clause511 h h0 h1 h3 h4 h5 h6 h2
    have v4 : col 28 = 1 := Classical.byContradiction (fun h => clause29 v2 h v3)
    have v5 : col 38 ≠ 1 := fun h => clause333 v4 h
    have v6 : col 10 = 2 := Classical.byContradiction (fun h => clause512 h v3 h0 h1 h3 h6 h2)
    have v7 : col 38 ≠ 2 := fun h => clause166 v6 h
    have v8 : col 12 ≠ 1 := fun h => clause429 v6 v5 h3 h
    have v9 : col 38 = 0 := Classical.byContradiction (fun h => clause39 h v5 v7)
    have v10 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v1 v8 h)
    have v11 : col 40 ≠ 0 := fun h => clause356 v9 h
    have v12 : col 18 ≠ 2 := fun h => clause184 v10 h
    have v13 : col 48 = 0 := Classical.byContradiction (fun h => clause507 v6 v11 h h0 h1 h5 h2)
    have v14 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v0 v12)
    exact clause248 v14 v13
  have clause514 : col 40 ≠ 0 → col 36 = 0 → col 48 ≠ 2 → col 39 ≠ 2 → col 6 ≠ 2 → col 11 ≠ 0 → col 29 ≠ 1 → col 10 ≠ 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have v0 : col 12 ≠ 0 := fun h => clause502 h
    have v1 : col 18 ≠ 1 := fun h => clause398 h
    have v2 : col 34 ≠ 0 := fun h => clause347 h h1
    have v3 : col 16 ≠ 0 := fun h => clause230 h h1
    have v4 : col 12 ≠ 1 := fun h => clause417 h1 h0 h7 v2 h6 h
    have v5 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v0 v4 h)
    have v6 : col 18 ≠ 2 := fun h => clause184 v5 h
    have v7 : col 42 ≠ 2 := fun h => clause193 v5 h
    have v8 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v1 v6)
    have v9 : col 48 ≠ 0 := fun h => clause248 v8 h
    have v10 : col 48 = 1 := Classical.byContradiction (fun h => clause49 v9 h h2)
    have v11 : col 42 ≠ 1 := fun h => clause372 h v10
    have v12 : col 42 = 0 := Classical.byContradiction (fun h => clause43 h v11 v7)
    have v13 : col 6 ≠ 0 := fun h => clause119 h v12
    have v14 : col 6 = 1 := Classical.byContradiction (fun h => clause7 v13 h h4)
    have v15 : col 16 ≠ 1 := fun h => clause117 v14 h
    have v16 : col 16 = 2 := Classical.byContradiction (fun h => clause17 v3 v15 h)
    have v17 : col 7 ≠ 2 := fun h => clause130 h v16
    have v18 : col 11 ≠ 2 := fun h => clause172 h v16
    have v19 : col 35 ≠ 0 := fun h => clause405 h v17 v2
    have v20 : col 11 = 1 := Classical.byContradiction (fun h => clause12 h5 h v18)
    have v21 : col 8 = 1 := Classical.byContradiction (fun h => clause421 h v19 v17 h3 h4 h0 v11)
    exact clause141 v21 v20
  have clause515 : col 38 = 1 → col 2 ≠ 2 → False := by
    intro h0 h1
    have v0 : col 28 ≠ 0 := fun h => clause503 h
    have v1 : col 18 ≠ 1 := fun h => clause398 h
    have v2 : col 2 ≠ 1 := fun h => clause81 h h0
    have v3 : col 28 ≠ 1 := fun h => clause333 h h0
    have v4 : col 2 = 0 := Classical.byContradiction (fun h => clause3 h v2 h1)
    have v5 : col 28 = 2 := Classical.byContradiction (fun h => clause29 v0 v3 h)
    have v6 : col 18 ≠ 0 := fun h => clause77 v4 h
    have v7 : col 18 ≠ 2 := fun h => clause244 h v5
    exact clause19 v6 v1 v7
  have clause516 : col 18 = 2 → col 38 ≠ 1 → col 29 ≠ 1 → col 36 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 12 ≠ 0 := fun h => clause502 h
    have v1 : col 12 ≠ 2 := fun h => clause184 h h0
    have v2 : col 28 ≠ 2 := fun h => clause244 h0 h
    have v3 : col 12 = 1 := Classical.byContradiction (fun h => clause13 v0 h v1)
    have v4 : col 10 = 2 := Classical.byContradiction (fun h => clause450 h3 v3 h1 h v2)
    exact clause429 v4 h1 h2 v3
  have clause517 : col 12 = 1 → col 28 ≠ 2 → col 38 ≠ 1 → col 29 ≠ 1 → col 36 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 10 = 2 := Classical.byContradiction (fun h => clause450 h4 h0 h2 h h1)
    exact clause429 v0 h2 h3 h0
  have clause518 : col 28 ≠ 2 → col 38 ≠ 1 → col 48 ≠ 2 → col 39 ≠ 2 → col 6 ≠ 2 → col 11 ≠ 0 → col 29 ≠ 1 → col 10 ≠ 0 → col 36 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7 h8
    have v0 : col 18 ≠ 1 := fun h => clause398 h
    have v1 : col 28 ≠ 0 := fun h => clause503 h
    have v2 : col 12 ≠ 0 := fun h => clause502 h
    have v3 : col 18 ≠ 2 := fun h => clause516 h h1 h6 h8
    have v4 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v0 v3)
    have v5 : col 48 ≠ 0 := fun h => clause248 v4 h
    have v6 : col 48 = 1 := Classical.byContradiction (fun h => clause49 v5 h h2)
    have v7 : col 42 ≠ 1 := fun h => clause372 h v6
    have v8 : col 28 = 1 := Classical.byContradiction (fun h => clause29 v1 h h0)
    have v9 : col 31 ≠ 1 := fun h => clause330 v8 h
    have v10 : col 12 ≠ 1 := fun h => clause517 h h0 h1 h6 h8
    have v11 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v2 v10 h)
    have v12 : col 31 ≠ 2 := fun h => clause190 v11 h
    have v13 : col 42 ≠ 2 := fun h => clause193 v11 h
    have v14 : col 31 = 0 := Classical.byContradiction (fun h => clause32 h v9 v12)
    have v15 : col 42 = 0 := Classical.byContradiction (fun h => clause43 h v7 v13)
    have v16 : col 40 ≠ 0 := fun h => clause344 v14 h
    have v17 : col 6 ≠ 0 := fun h => clause119 h v15
    have v18 : col 36 ≠ 0 := fun h => clause514 v16 h h2 h3 h4 h5 h6 h7
    have v19 : col 6 = 1 := Classical.byContradiction (fun h => clause7 v17 h h4)
    have v20 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v18 h8 h)
    have v21 : col 10 ≠ 1 := fun h => clause114 v19 h
    have v22 : col 10 ≠ 2 := fun h => clause163 h v20
    exact clause11 h7 v21 v22
  have clause519 : col 15 ≠ 2 → col 23 = 1 → col 25 = 0 → col 25 ≠ 2 → col 36 ≠ 1 → col 33 = 1 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 37 ≠ 0 := fun h => clause391 h
    have v1 : col 17 ≠ 0 := fun h => clause390 h
    have v2 : col 18 ≠ 1 := fun h => clause398 h
    have v3 : col 12 ≠ 0 := fun h => clause502 h
    have v4 : col 26 ≠ 1 := fun h => clause318 h h5
    have v5 : col 1 ≠ 1 := fun h => clause66 h h5
    have v6 : col 20 ≠ 0 := fun h => clause471 h v5 h3
    have v7 : col 17 ≠ 1 := fun h => clause237 h h1
    have v8 : col 17 = 2 := Classical.byContradiction (fun h => clause18 v1 v7 h)
    have v9 : col 32 ≠ 2 := fun h => clause241 v8 h
    have v10 : col 15 ≠ 1 := fun h => clause472 v9 v4 v6 h h3
    have v11 : col 37 ≠ 1 := fun h => clause294 h1 h
    have v12 : col 37 = 2 := Classical.byContradiction (fun h => clause38 v0 v11 h)
    have v13 : col 14 ≠ 2 := fun h => clause223 h v12
    have v14 : col 10 ≠ 0 := fun h => clause158 h h2
    have v15 : col 13 ≠ 1 := fun h => clause207 h h5
    have v16 : col 4 ≠ 1 := fun h => clause99 h h5
    have v17 : col 13 ≠ 0 := fun h => clause475 v6 h0 h h3
    have v18 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v10 h0)
    have v19 : col 13 = 2 := Classical.byContradiction (fun h => clause14 v17 v15 h)
    have v20 : col 4 ≠ 0 := fun h => clause92 h v18
    have v21 : col 14 ≠ 0 := fun h => clause215 h v18
    have v22 : col 29 ≠ 2 := fun h => clause205 v19 h
    have v23 : col 34 ≠ 2 := fun h => clause211 v19 h
    have v24 : col 4 = 2 := Classical.byContradiction (fun h => clause5 v20 v16 h)
    have v25 : col 14 = 1 := Classical.byContradiction (fun h => clause15 v21 h v13)
    have v26 : col 2 ≠ 2 := fun h => clause76 h v24
    have v27 : col 29 ≠ 1 := fun h => clause219 v25 h
    have v28 : col 29 = 0 := Classical.byContradiction (fun h => clause30 h v27 v22)
    have v29 : col 11 ≠ 0 := fun h => clause173 h v28
    have v30 : col 47 = 2 := Classical.byContradiction (fun h => clause513 h v29 h4 v27 v26 v23 h2)
    have v31 : col 1 ≠ 2 := fun h => clause70 h v30
    have v32 : col 6 ≠ 2 := fun h => clause124 h v30
    have v33 : col 39 ≠ 2 := fun h => clause367 h v30
    have v34 : col 48 ≠ 2 := fun h => clause385 v30 h
    have v35 : col 1 = 0 := Classical.byContradiction (fun h => clause2 h v5 v31)
    have v36 : col 47 ≠ 0 := fun h => clause68 v35 h
    have v37 : col 38 ≠ 1 := fun h => clause515 h v26
    have v38 : col 18 ≠ 2 := fun h => clause516 h v37 v27 h4
    have v39 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v2 v38)
    have v40 : col 48 ≠ 0 := fun h => clause248 v39 h
    have v41 : col 48 = 1 := Classical.byContradiction (fun h => clause49 v40 h v34)
    have v42 : col 42 ≠ 1 := fun h => clause372 h v41
    have v43 : col 28 = 2 := Classical.byContradiction (fun h => clause518 h v37 v34 v33 v32 v29 v27 v14 h4)
    have v44 : col 38 ≠ 2 := fun h => clause334 v43 h
    have v45 : col 38 = 0 := Classical.byContradiction (fun h => clause39 h v37 v44)
    have v46 : col 40 ≠ 0 := fun h => clause356 v45 h
    have v47 : col 36 ≠ 0 := fun h => clause514 v46 h v34 v33 v32 v29 v27 v14
    have v48 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v47 h4 h)
    have v49 : col 10 ≠ 2 := fun h => clause163 h v48
    have v50 : col 10 = 1 := Classical.byContradiction (fun h => clause11 v14 h v49)
    have v51 : col 39 ≠ 1 := fun h => clause435 h v46 v49 v37
    have v52 : col 6 ≠ 1 := fun h => clause114 h v50
    have v53 : col 30 ≠ 0 := fun h => clause407 h v51 v34 v36
    have v54 : col 6 = 0 := Classical.byContradiction (fun h => clause7 h v52 v32)
    have v55 : col 12 ≠ 1 := fun h => clause445 v53 v37 v27 h
    have v56 : col 42 ≠ 0 := fun h => clause119 v54 h
    have v57 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v3 v55 h)
    have v58 : col 42 = 2 := Classical.byContradiction (fun h => clause43 v56 v42 h)
    exact clause193 v57 v58
  have clause520 : col 13 ≠ 2 → col 25 ≠ 2 → col 13 ≠ 1 → False := by
    intro h0 h1 h2
    have v0 : col 13 ≠ 0 := fun h => clause486 h h0 h1
    exact clause14 v0 h2 h0
  have clause521 : col 14 = 1 → col 2 ≠ 2 → col 40 ≠ 0 → col 48 ≠ 0 → col 23 ≠ 1 → col 34 ≠ 2 → col 29 ≠ 2 → col 25 = 0 → col 20 = 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7 h8
    have v0 : col 37 ≠ 0 := fun h => clause391 h
    have v1 : col 12 ≠ 0 := fun h => clause502 h
    have v2 : col 46 ≠ 0 := fun h => clause311 h7 h
    have v3 : col 10 ≠ 0 := fun h => clause158 h h7
    have v4 : col 44 ≠ 1 := fun h => clause270 h8 h
    have v5 : col 36 ≠ 1 := fun h => clause267 h8 h
    have v6 : col 29 ≠ 1 := fun h => clause219 h0 h
    have v7 : col 37 ≠ 1 := fun h => clause222 h0 h
    have v8 : col 29 = 0 := Classical.byContradiction (fun h => clause30 h v6 h6)
    have v9 : col 37 = 2 := Classical.byContradiction (fun h => clause38 v0 v7 h)
    have v10 : col 11 ≠ 0 := fun h => clause173 h v8
    have v11 : col 23 ≠ 2 := fun h => clause295 h v9
    have v12 : col 47 = 2 := Classical.byContradiction (fun h => clause513 h v10 v5 v6 h1 h5 h7)
    have v13 : col 23 = 0 := Classical.byContradiction (fun h => clause24 h h4 v11)
    have v14 : col 6 ≠ 2 := fun h => clause124 h v12
    have v15 : col 39 ≠ 2 := fun h => clause367 h v12
    have v16 : col 48 ≠ 2 := fun h => clause385 v12 h
    have v17 : col 44 ≠ 0 := fun h => clause296 v13 h
    have v18 : col 48 = 1 := Classical.byContradiction (fun h => clause49 h3 h v16)
    have v19 : col 36 ≠ 0 := fun h => clause514 h2 h v16 v15 v14 v10 v6 v3
    have v20 : col 44 = 2 := Classical.byContradiction (fun h => clause45 v17 v4 h)
    have v21 : col 42 ≠ 1 := fun h => clause372 h v18
    have v22 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v19 v5 h)
    have v23 : col 46 ≠ 2 := fun h => clause379 v20 h
    have v24 : col 10 ≠ 2 := fun h => clause163 h v22
    have v25 : col 46 = 1 := Classical.byContradiction (fun h => clause47 v2 h v23)
    have v26 : col 10 = 1 := Classical.byContradiction (fun h => clause11 v3 h v24)
    have v27 : col 12 ≠ 1 := fun h => clause195 h v25
    have v28 : col 6 ≠ 1 := fun h => clause114 h v26
    have v29 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v1 v27 h)
    have v30 : col 6 = 0 := Classical.byContradiction (fun h => clause7 h v28 v14)
    have v31 : col 42 ≠ 2 := fun h => clause193 v29 h
    have v32 : col 42 ≠ 0 := fun h => clause119 v30 h
    exact clause43 v32 v21 v31
  have clause522 : col 23 = 2 → col 25 ≠ 2 → col 44 ≠ 1 → col 33 = 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 26 ≠ 1 := fun h => clause318 h h3
    have v1 : col 4 ≠ 1 := fun h => clause99 h h3
    have v2 : col 26 ≠ 2 := fun h => clause292 h0 h
    have v3 : col 26 ≠ 0 := fun h => clause504 h0 h h1 h2 v1
    exact clause27 v3 v0 v2
  have clause523 : col 38 ≠ 1 → col 38 ≠ 0 → col 48 ≠ 2 → col 39 ≠ 2 → col 6 ≠ 2 → col 11 ≠ 0 → col 29 ≠ 1 → col 10 ≠ 0 → col 36 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7 h8
    have v0 : col 28 = 2 := Classical.byContradiction (fun h => clause518 h h0 h2 h3 h4 h5 h6 h7 h8)
    have v1 : col 38 = 2 := Classical.byContradiction (fun h => clause39 h1 h0 h)
    exact clause334 v0 v1
  have clause524 : col 25 ≠ 2 → col 20 = 1 → col 33 = 1 → False := by
    intro h0 h1 h2
    have v0 : col 12 ≠ 0 := fun h => clause502 h
    have v1 : col 18 ≠ 1 := fun h => clause398 h
    have v2 : col 44 ≠ 1 := fun h => clause270 h1 h
    have v3 : col 36 ≠ 1 := fun h => clause267 h1 h
    have v4 : col 25 ≠ 1 := fun h => clause261 h1 h
    have v5 : col 26 ≠ 1 := fun h => clause318 h h2
    have v6 : col 13 ≠ 1 := fun h => clause207 h h2
    have v7 : col 4 ≠ 1 := fun h => clause99 h h2
    have v8 : col 1 ≠ 1 := fun h => clause66 h h2
    have v9 : col 20 ≠ 0 := fun h => clause471 h v8 h0
    have v10 : col 25 = 0 := Classical.byContradiction (fun h => clause26 h v4 h0)
    have v11 : col 10 ≠ 0 := fun h => clause158 h v10
    have v12 : col 46 ≠ 0 := fun h => clause311 v10 h
    have v13 : col 13 = 2 := Classical.byContradiction (fun h => clause520 h h0 v6)
    have v14 : col 15 ≠ 2 := fun h => clause202 v13 h
    have v15 : col 29 ≠ 2 := fun h => clause205 v13 h
    have v16 : col 34 ≠ 2 := fun h => clause211 v13 h
    have v17 : col 23 ≠ 1 := fun h => clause519 v14 h v10 h0 v3 h2
    have v18 : col 23 ≠ 2 := fun h => clause522 h h0 v2 h2
    have v19 : col 23 = 0 := Classical.byContradiction (fun h => clause24 h v17 v18)
    have v20 : col 44 ≠ 0 := fun h => clause296 v19 h
    have v21 : col 26 = 2 := Classical.byContradiction (fun h => clause485 v19 v9 h v2)
    have v22 : col 44 = 2 := Classical.byContradiction (fun h => clause45 v20 v2 h)
    have v23 : col 32 ≠ 2 := fun h => clause316 v21 h
    have v24 : col 14 ≠ 2 := fun h => clause226 h v22
    have v25 : col 46 ≠ 2 := fun h => clause379 v22 h
    have v26 : col 15 ≠ 1 := fun h => clause472 v23 v5 v9 h h0
    have v27 : col 46 = 1 := Classical.byContradiction (fun h => clause47 v12 h v25)
    have v28 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v26 v14)
    have v29 : col 14 ≠ 0 := fun h => clause215 h v28
    have v30 : col 12 ≠ 1 := fun h => clause195 h v27
    have v31 : col 4 ≠ 0 := fun h => clause92 h v28
    have v32 : col 14 = 1 := Classical.byContradiction (fun h => clause15 v29 h v24)
    have v33 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v0 v30 h)
    have v34 : col 4 = 2 := Classical.byContradiction (fun h => clause5 v31 v7 h)
    have v35 : col 29 ≠ 1 := fun h => clause219 v32 h
    have v36 : col 2 ≠ 2 := fun h => clause76 h v34
    have v37 : col 18 ≠ 2 := fun h => clause184 v33 h
    have v38 : col 29 = 0 := Classical.byContradiction (fun h => clause30 h v35 v15)
    have v39 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v1 v37)
    have v40 : col 11 ≠ 0 := fun h => clause173 h v38
    have v41 : col 48 ≠ 0 := fun h => clause248 v39 h
    have v42 : col 47 = 2 := Classical.byContradiction (fun h => clause513 h v40 v3 v35 v36 v16 v10)
    have v43 : col 40 = 0 := Classical.byContradiction (fun h => clause521 v32 v36 h v41 v17 v16 v15 v10 h1)
    have v44 : col 6 ≠ 2 := fun h => clause124 h v42
    have v45 : col 39 ≠ 2 := fun h => clause367 h v42
    have v46 : col 48 ≠ 2 := fun h => clause385 v42 h
    have v47 : col 38 ≠ 0 := fun h => clause356 h v43
    have v48 : col 38 = 1 := Classical.byContradiction (fun h => clause523 h v47 v46 v45 v44 v40 v35 v11 v3)
    exact clause515 v48 v36
  have clause525 : col 38 ≠ 1 → col 40 = 0 → col 29 ≠ 1 → col 36 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 28 ≠ 0 := fun h => clause503 h
    have v1 : col 12 ≠ 0 := fun h => clause502 h
    have v2 : col 38 ≠ 0 := fun h => clause356 h h1
    have v3 : col 31 ≠ 0 := fun h => clause344 h h1
    have v4 : col 38 = 2 := Classical.byContradiction (fun h => clause39 v2 h0 h)
    have v5 : col 28 ≠ 2 := fun h => clause334 h v4
    have v6 : col 28 = 1 := Classical.byContradiction (fun h => clause29 v0 h v5)
    have v7 : col 12 ≠ 1 := fun h => clause517 h v5 h0 h2 h3
    have v8 : col 31 ≠ 1 := fun h => clause330 v6 h
    have v9 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v1 v7 h)
    have v10 : col 31 = 2 := Classical.byContradiction (fun h => clause32 v3 v8 h)
    exact clause190 v9 v10
  have clause526 : col 38 = 1 → col 10 ≠ 2 → col 36 ≠ 1 → False := by
    intro h0 h1 h2
    have v0 : col 50 ≠ 0 := fun h => clause395 h
    have v1 : col 10 ≠ 1 := fun h => clause165 h h0
    have v2 : col 50 ≠ 1 := fun h => clause360 h0 h
    have v3 : col 10 = 0 := Classical.byContradiction (fun h => clause11 h v1 h1)
    have v4 : col 50 = 2 := Classical.byContradiction (fun h => clause51 v0 v2 h)
    have v5 : col 36 ≠ 0 := fun h => clause161 v3 h
    have v6 : col 36 ≠ 2 := fun h => clause355 h v4
    exact clause37 v5 h2 v6
  have clause527 : col 47 = 2 → col 11 ≠ 0 → col 36 = 0 → col 40 ≠ 0 → col 29 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 10 ≠ 0 := fun h => clause161 h h2
    have v1 : col 6 ≠ 2 := fun h => clause124 h h0
    have v2 : col 39 ≠ 2 := fun h => clause367 h h0
    have v3 : col 48 ≠ 2 := fun h => clause385 h0 h
    exact clause514 h3 h2 v3 v2 v1 h1 h4 v0
  have clause528 : col 11 ≠ 0 → col 36 = 0 → col 48 ≠ 0 → col 39 ≠ 1 → col 40 ≠ 0 → col 29 ≠ 1 → col 36 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 16 ≠ 0 := fun h => clause230 h h1
    have v1 : col 10 ≠ 0 := fun h => clause161 h h1
    have v2 : col 16 ≠ 2 := fun h => clause508 h h3 h4 h0 v1 h6
    have v3 : col 16 = 1 := Classical.byContradiction (fun h => clause17 v0 h v2)
    have v4 : col 47 ≠ 2 := fun h => clause527 h h0 h1 h4 h5
    have v5 : col 27 ≠ 0 := fun h => clause432 h h2 v4
    have v6 : col 8 ≠ 1 := fun h => clause416 h h3 v4 h2 h4
    exact clause509 v3 v6 h3 v5 v4 h0
  have clause530 : col 36 = 0 → col 48 ≠ 0 → col 39 ≠ 1 → col 40 ≠ 0 → col 29 ≠ 1 → col 36 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 12 ≠ 0 := fun h => clause502 h
    have v1 : col 28 ≠ 0 := fun h => clause503 h
    have v2 : col 10 ≠ 0 := fun h => clause161 h h0
    have v3 : col 34 ≠ 0 := fun h => clause347 h h0
    have v4 : col 11 = 0 := Classical.byContradiction (fun h => clause528 h h0 h1 h2 h3 h4 h5)
    have v5 : col 12 ≠ 1 := fun h => clause417 h0 h3 v2 v3 h4 h
    have v6 : col 29 ≠ 0 := fun h => clause173 v4 h
    have v7 : col 31 ≠ 0 := fun h => clause176 v4 h
    have v8 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v0 v5 h)
    have v9 : col 29 = 2 := Classical.byContradiction (fun h => clause30 v6 h4 h)
    have v10 : col 31 ≠ 2 := fun h => clause190 v8 h
    have v11 : col 28 ≠ 2 := fun h => clause328 h v9
    have v12 : col 31 = 1 := Classical.byContradiction (fun h => clause32 v7 h v10)
    have v13 : col 28 = 1 := Classical.byContradiction (fun h => clause29 v1 h v11)
    exact clause330 v13 v12
  have clause531 : col 32 = 2 → col 23 ≠ 2 → col 26 ≠ 1 → False := by
    intro h0 h1 h2
    have v0 : col 17 ≠ 0 := fun h => clause390 h
    have v1 : col 17 ≠ 2 := fun h => clause241 h h0
    have v2 : col 26 ≠ 2 := fun h => clause316 h h0
    have v3 : col 17 = 1 := Classical.byContradiction (fun h => clause18 v0 h v1)
    have v4 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h h2 v2)
    have v5 : col 23 ≠ 1 := fun h => clause237 v3 h
    have v6 : col 23 ≠ 0 := fun h => clause290 h v4
    exact clause24 v6 v5 h1
  have clause533 : col 7 = 2 → col 8 ≠ 1 → col 27 ≠ 0 → col 47 ≠ 2 → col 39 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 8 ≠ 2 := fun h => clause127 h0 h
    have v1 : col 35 ≠ 2 := fun h => clause139 h0 h
    have v2 : col 8 = 0 := Classical.byContradiction (fun h => clause9 h h1 v0)
    have v3 : col 30 = 0 := Classical.byContradiction (fun h => clause433 h h2 h3 h4 v1)
    exact clause143 v2 v3
  have clause534 : col 47 ≠ 2 → col 11 ≠ 0 → col 34 ≠ 2 → col 16 ≠ 2 → col 48 ≠ 0 → col 39 ≠ 1 → col 40 ≠ 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 24 ≠ 1 := fun h => clause401 h
    have v1 : col 27 ≠ 0 := fun h => clause432 h h4 h0
    have v2 : col 8 ≠ 1 := fun h => clause416 h h5 h0 h4 h6
    have v3 : col 16 ≠ 1 := fun h => clause509 h v2 h5 v1 h0 h1
    have v4 : col 16 = 0 := Classical.byContradiction (fun h => clause17 h v3 h3)
    have v5 : col 7 ≠ 0 := fun h => clause128 h v4
    have v6 : col 7 ≠ 2 := fun h => clause533 h v2 v1 h0 h5
    have v7 : col 7 = 1 := Classical.byContradiction (fun h => clause8 v5 h v6)
    have v8 : col 34 ≠ 1 := fun h => clause135 v7 h
    have v9 : col 34 = 0 := Classical.byContradiction (fun h => clause35 h v8 h2)
    have v10 : col 24 ≠ 0 := fun h => clause299 h v9
    have v11 : col 30 ≠ 0 := fun h => clause434 h v9 v2
    have v12 : col 24 = 2 := Classical.byContradiction (fun h => clause25 v10 v0 h)
    have v13 : col 35 = 2 := Classical.byContradiction (fun h => clause433 v11 v1 h0 h5 h)
    exact clause304 v12 v13
  have clause535 : col 15 = 0 → col 34 ≠ 2 → col 16 ≠ 2 → col 48 ≠ 0 → col 39 ≠ 1 → col 40 ≠ 0 → col 29 ≠ 1 → col 25 = 2 → col 13 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7 h8
    have v0 : col 12 ≠ 0 := fun h => clause502 h
    have v1 : col 46 ≠ 2 := fun h => clause313 h7 h
    have v2 : col 10 ≠ 2 := fun h => clause160 h h7
    have v3 : col 13 ≠ 0 := fun h => clause200 h h0
    have v4 : col 46 ≠ 0 := fun h => clause227 h0 h
    have v5 : col 13 = 2 := Classical.byContradiction (fun h => clause14 v3 h8 h)
    have v6 : col 46 = 1 := Classical.byContradiction (fun h => clause47 v4 h v1)
    have v7 : col 29 ≠ 2 := fun h => clause205 v5 h
    have v8 : col 12 ≠ 1 := fun h => clause195 h v6
    have v9 : col 29 = 0 := Classical.byContradiction (fun h => clause30 h h6 v7)
    have v10 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v0 v8 h)
    have v11 : col 11 ≠ 0 := fun h => clause173 h v9
    have v12 : col 42 ≠ 2 := fun h => clause193 v10 h
    have v13 : col 47 = 2 := Classical.byContradiction (fun h => clause534 h v11 h1 h2 h3 h4 h5)
    have v14 : col 6 ≠ 2 := fun h => clause124 h v13
    have v15 : col 39 ≠ 2 := fun h => clause367 h v13
    have v16 : col 48 ≠ 2 := fun h => clause385 v13 h
    have v17 : col 39 = 0 := Classical.byContradiction (fun h => clause40 h h4 v15)
    have v18 : col 48 = 1 := Classical.byContradiction (fun h => clause49 h3 h v16)
    have v19 : col 10 ≠ 0 := fun h => clause167 h v17
    have v20 : col 42 ≠ 1 := fun h => clause372 h v18
    have v21 : col 10 = 1 := Classical.byContradiction (fun h => clause11 v19 h v2)
    have v22 : col 42 = 0 := Classical.byContradiction (fun h => clause43 h v20 v12)
    have v23 : col 6 ≠ 1 := fun h => clause114 h v21
    have v24 : col 6 ≠ 0 := fun h => clause119 h v22
    exact clause7 v24 v23 v14
  have clause536 : col 14 = 1 → col 20 = 1 → col 33 = 1 → False := by
    intro h0 h1 h2
    have v0 : col 41 ≠ 0 := fun h => clause392 h
    have v1 : col 37 ≠ 0 := fun h => clause391 h
    have v2 : col 18 ≠ 1 := fun h => clause398 h
    have v3 : col 5 ≠ 0 := fun h => clause389 h
    have v4 : col 36 ≠ 1 := fun h => clause267 h1 h
    have v5 : col 25 = 2 := Classical.byContradiction (fun h => clause524 h h1 h2)
    have v6 : col 10 ≠ 2 := fun h => clause160 h v5
    have v7 : col 38 ≠ 1 := fun h => clause526 h v6 v4
    have v8 : col 41 ≠ 2 := fun h => clause310 v5 h
    have v9 : col 41 = 1 := Classical.byContradiction (fun h => clause42 v0 h v8)
    have v10 : col 43 ≠ 1 := fun h => clause369 v9 h
    have v11 : col 26 ≠ 1 := fun h => clause318 h h2
    have v12 : col 13 ≠ 1 := fun h => clause207 h h2
    have v13 : col 4 ≠ 1 := fun h => clause99 h h2
    have v14 : col 15 ≠ 1 := fun h => clause216 h0 h
    have v15 : col 29 ≠ 1 := fun h => clause219 h0 h
    have v16 : col 37 ≠ 1 := fun h => clause222 h0 h
    have v17 : col 37 = 2 := Classical.byContradiction (fun h => clause38 v1 v16 h)
    have v18 : col 23 ≠ 2 := fun h => clause295 h v17
    have v19 : col 18 ≠ 2 := fun h => clause516 h v7 v15 v4
    have v20 : col 40 ≠ 0 := fun h => clause525 v7 h v15 v4
    have v21 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v2 v19)
    have v22 : col 39 ≠ 1 := fun h => clause435 h v20 v6 v7
    have v23 : col 48 ≠ 0 := fun h => clause248 v21 h
    have v24 : col 36 ≠ 0 := fun h => clause530 h v23 v22 v20 v15 v4
    have v25 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v24 v4 h)
    have v26 : col 16 ≠ 2 := fun h => clause232 h v25
    have v27 : col 34 ≠ 2 := fun h => clause349 h v25
    have v28 : col 32 ≠ 2 := fun h => clause531 h v18 v11
    have v29 : col 15 ≠ 0 := fun h => clause535 h v27 v26 v23 v22 v20 v15 v5 v12
    have v30 : col 15 = 2 := Classical.byContradiction (fun h => clause16 v29 v14 h)
    have v31 : col 4 ≠ 2 := fun h => clause94 h v30
    have v32 : col 4 = 0 := Classical.byContradiction (fun h => clause5 h v13 v31)
    have v33 : col 32 ≠ 0 := fun h => clause95 v32 h
    have v34 : col 43 ≠ 0 := fun h => clause101 v32 h
    have v35 : col 32 = 1 := Classical.byContradiction (fun h => clause33 v33 h v28)
    have v36 : col 43 = 2 := Classical.byContradiction (fun h => clause44 v34 v10 h)
    have v37 : col 5 ≠ 1 := fun h => clause108 h v35
    have v38 : col 5 ≠ 2 := fun h => clause112 h v36
    exact clause6 v3 v37 v38
  have clause537 : col 15 = 2 → col 20 = 1 → col 33 = 1 → False := by
    intro h0 h1 h2
    have v0 : col 41 ≠ 0 := fun h => clause392 h
    have v1 : col 5 ≠ 0 := fun h => clause389 h
    have v2 : col 25 = 2 := Classical.byContradiction (fun h => clause524 h h1 h2)
    have v3 : col 41 ≠ 2 := fun h => clause310 v2 h
    have v4 : col 41 = 1 := Classical.byContradiction (fun h => clause42 v0 h v3)
    have v5 : col 43 ≠ 1 := fun h => clause369 v4 h
    have v6 : col 44 ≠ 1 := fun h => clause270 h1 h
    have v7 : col 26 ≠ 1 := fun h => clause318 h h2
    have v8 : col 4 ≠ 1 := fun h => clause99 h h2
    have v9 : col 4 ≠ 2 := fun h => clause94 h h0
    have v10 : col 14 ≠ 2 := fun h => clause217 h h0
    have v11 : col 4 = 0 := Classical.byContradiction (fun h => clause5 h v8 v9)
    have v12 : col 23 ≠ 2 := fun h => clause484 h v6 v10
    have v13 : col 32 ≠ 0 := fun h => clause95 v11 h
    have v14 : col 43 ≠ 0 := fun h => clause101 v11 h
    have v15 : col 32 ≠ 2 := fun h => clause531 h v12 v7
    have v16 : col 32 = 1 := Classical.byContradiction (fun h => clause33 v13 h v15)
    have v17 : col 43 = 2 := Classical.byContradiction (fun h => clause44 v14 v5 h)
    have v18 : col 5 ≠ 1 := fun h => clause108 h v16
    have v19 : col 5 ≠ 2 := fun h => clause112 h v17
    exact clause6 v1 v18 v19
  have clause538 : col 46 = 0 → col 20 = 1 → col 33 = 1 → False := by
    intro h0 h1 h2
    have v0 : col 41 ≠ 0 := fun h => clause392 h
    have v1 : col 5 ≠ 0 := fun h => clause389 h
    have v2 : col 25 = 2 := Classical.byContradiction (fun h => clause524 h h1 h2)
    have v3 : col 41 ≠ 2 := fun h => clause310 v2 h
    have v4 : col 41 = 1 := Classical.byContradiction (fun h => clause42 v0 h v3)
    have v5 : col 43 ≠ 1 := fun h => clause369 v4 h
    have v6 : col 44 ≠ 1 := fun h => clause270 h1 h
    have v7 : col 26 ≠ 1 := fun h => clause318 h h2
    have v8 : col 4 ≠ 1 := fun h => clause99 h h2
    have v9 : col 43 ≠ 0 := fun h => clause374 h h0
    have v10 : col 44 ≠ 0 := fun h => clause377 h h0
    have v11 : col 43 = 2 := Classical.byContradiction (fun h => clause44 v9 v5 h)
    have v12 : col 44 = 2 := Classical.byContradiction (fun h => clause45 v10 v6 h)
    have v13 : col 4 ≠ 2 := fun h => clause103 h v11
    have v14 : col 5 ≠ 2 := fun h => clause112 h v11
    have v15 : col 23 ≠ 2 := fun h => clause298 h v12
    have v16 : col 4 = 0 := Classical.byContradiction (fun h => clause5 h v8 v13)
    have v17 : col 5 = 1 := Classical.byContradiction (fun h => clause6 v1 h v14)
    have v18 : col 32 ≠ 2 := fun h => clause531 h v15 v7
    have v19 : col 32 ≠ 0 := fun h => clause95 v16 h
    have v20 : col 32 ≠ 1 := fun h => clause108 v17 h
    exact clause33 v19 v20 v18
  have clause539 : col 20 = 1 → col 33 = 1 → False := by
    intro h0 h1
    have v0 : col 37 ≠ 0 := fun h => clause391 h
    have v1 : col 17 ≠ 0 := fun h => clause390 h
    have v2 : col 26 ≠ 1 := fun h => clause318 h h1
    have v3 : col 4 ≠ 1 := fun h => clause99 h h1
    have v4 : col 44 ≠ 1 := fun h => clause270 h0 h
    have v5 : col 25 = 2 := Classical.byContradiction (fun h => clause524 h h0 h1)
    have v6 : col 46 ≠ 2 := fun h => clause313 v5 h
    have v7 : col 14 ≠ 1 := fun h => clause536 h h0 h1
    have v8 : col 15 ≠ 2 := fun h => clause537 h h0 h1
    have v9 : col 46 ≠ 0 := fun h => clause538 h h0 h1
    have v10 : col 46 = 1 := Classical.byContradiction (fun h => clause47 v9 h v6)
    have v11 : col 15 ≠ 1 := fun h => clause228 h v10
    have v12 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v11 v8)
    have v13 : col 4 ≠ 0 := fun h => clause92 h v12
    have v14 : col 14 ≠ 0 := fun h => clause215 h v12
    have v15 : col 4 = 2 := Classical.byContradiction (fun h => clause5 v13 v3 h)
    have v16 : col 14 = 2 := Classical.byContradiction (fun h => clause15 v14 v7 h)
    have v17 : col 32 ≠ 2 := fun h => clause97 v15 h
    have v18 : col 37 ≠ 2 := fun h => clause223 v16 h
    have v19 : col 44 ≠ 2 := fun h => clause226 v16 h
    have v20 : col 37 = 1 := Classical.byContradiction (fun h => clause38 v0 h v18)
    have v21 : col 44 = 0 := Classical.byContradiction (fun h => clause45 h v4 v19)
    have v22 : col 23 ≠ 1 := fun h => clause294 h v20
    have v23 : col 23 ≠ 0 := fun h => clause296 h v21
    have v24 : col 23 = 2 := Classical.byContradiction (fun h => clause24 v23 v22 h)
    have v25 : col 17 ≠ 2 := fun h => clause238 h v24
    have v26 : col 26 ≠ 2 := fun h => clause292 v24 h
    have v27 : col 17 = 1 := Classical.byContradiction (fun h => clause18 v1 h v25)
    have v28 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h v2 v26)
    have v29 : col 32 ≠ 1 := fun h => clause240 v27 h
    have v30 : col 32 ≠ 0 := fun h => clause314 v28 h
    exact clause33 v30 v29 v17
  have clause540 : col 23 = 2 → col 33 = 1 → False := by
    intro h0 h1
    have v0 : col 17 ≠ 0 := fun h => clause390 h
    have v1 : col 20 ≠ 1 := fun h => clause539 h h1
    have v2 : col 26 ≠ 1 := fun h => clause318 h h1
    have v3 : col 13 ≠ 1 := fun h => clause207 h h1
    have v4 : col 4 ≠ 1 := fun h => clause99 h h1
    have v5 : col 17 ≠ 2 := fun h => clause238 h h0
    have v6 : col 26 ≠ 2 := fun h => clause292 h0 h
    have v7 : col 17 = 1 := Classical.byContradiction (fun h => clause18 v0 h v5)
    have v8 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h v2 v6)
    have v9 : col 32 ≠ 1 := fun h => clause240 v7 h
    have v10 : col 20 ≠ 0 := fun h => clause263 h v8
    have v11 : col 32 ≠ 0 := fun h => clause314 v8 h
    have v12 : col 33 ≠ 0 := fun h => clause317 v8 h
    have v13 : col 20 = 2 := Classical.byContradiction (fun h => clause21 v10 v1 h)
    have v14 : col 32 = 2 := Classical.byContradiction (fun h => clause33 v11 v9 h)
    have v15 : col 25 ≠ 2 := fun h => clause262 v13 h
    have v16 : col 4 ≠ 2 := fun h => clause97 h v14
    have v17 : col 13 = 2 := Classical.byContradiction (fun h => clause520 h v15 v3)
    have v18 : col 15 ≠ 1 := fun h => clause477 h v16 v12 v15
    have v19 : col 4 = 0 := Classical.byContradiction (fun h => clause5 h v4 v16)
    have v20 : col 15 ≠ 2 := fun h => clause202 v17 h
    have v21 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v18 v20)
    exact clause92 v19 v21
  have clause541 : col 32 = 0 → col 33 = 1 → False := by
    intro h0 h1
    have v0 : col 41 ≠ 0 := fun h => clause392 h
    have v1 : col 12 ≠ 0 := fun h => clause502 h
    have v2 : col 18 ≠ 1 := fun h => clause398 h
    have v3 : col 20 ≠ 1 := fun h => clause539 h h1
    have v4 : col 26 ≠ 1 := fun h => clause318 h h1
    have v5 : col 13 ≠ 1 := fun h => clause207 h h1
    have v6 : col 4 ≠ 1 := fun h => clause99 h h1
    have v7 : col 1 ≠ 1 := fun h => clause66 h h1
    have v8 : col 4 ≠ 0 := fun h => clause95 h h0
    have v9 : col 26 ≠ 0 := fun h => clause314 h h0
    have v10 : col 4 = 2 := Classical.byContradiction (fun h => clause5 v8 v6 h)
    have v11 : col 26 = 2 := Classical.byContradiction (fun h => clause27 v9 v4 h)
    have v12 : col 2 ≠ 2 := fun h => clause76 h v10
    have v13 : col 15 ≠ 2 := fun h => clause94 v10 h
    have v14 : col 43 ≠ 2 := fun h => clause103 v10 h
    have v15 : col 20 ≠ 2 := fun h => clause265 h v11
    have v16 : col 38 ≠ 1 := fun h => clause515 h v12
    have v17 : col 20 = 0 := Classical.byContradiction (fun h => clause21 h v3 v15)
    have v18 : col 36 ≠ 0 := fun h => clause266 v17 h
    have v19 : col 44 ≠ 0 := fun h => clause269 v17 h
    have v20 : col 25 = 2 := Classical.byContradiction (fun h => clause471 v17 v7 h)
    have v21 : col 10 ≠ 2 := fun h => clause160 h v20
    have v22 : col 41 ≠ 2 := fun h => clause310 v20 h
    have v23 : col 46 ≠ 2 := fun h => clause313 v20 h
    have v24 : col 36 ≠ 1 := fun h => clause451 h v16 v21
    have v25 : col 41 = 1 := Classical.byContradiction (fun h => clause42 v0 h v22)
    have v26 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v18 v24 h)
    have v27 : col 43 ≠ 1 := fun h => clause369 v25 h
    have v28 : col 16 ≠ 2 := fun h => clause232 h v26
    have v29 : col 34 ≠ 2 := fun h => clause349 h v26
    have v30 : col 43 = 0 := Classical.byContradiction (fun h => clause44 h v27 v14)
    have v31 : col 46 ≠ 0 := fun h => clause374 v30 h
    have v32 : col 46 = 1 := Classical.byContradiction (fun h => clause47 v31 h v23)
    have v33 : col 12 ≠ 1 := fun h => clause195 h v32
    have v34 : col 15 ≠ 1 := fun h => clause228 h v32
    have v35 : col 44 ≠ 1 := fun h => clause378 h v32
    have v36 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v1 v33 h)
    have v37 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v34 v13)
    have v38 : col 44 = 2 := Classical.byContradiction (fun h => clause45 v19 v35 h)
    have v39 : col 18 ≠ 2 := fun h => clause184 v36 h
    have v40 : col 14 ≠ 0 := fun h => clause215 h v37
    have v41 : col 14 ≠ 2 := fun h => clause226 h v38
    have v42 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v2 v39)
    have v43 : col 14 = 1 := Classical.byContradiction (fun h => clause15 v40 h v41)
    have v44 : col 48 ≠ 0 := fun h => clause248 v42 h
    have v45 : col 29 ≠ 1 := fun h => clause219 v43 h
    have v46 : col 40 ≠ 0 := fun h => clause525 v16 h v45 v24
    have v47 : col 39 ≠ 1 := fun h => clause435 h v46 v21 v16
    exact clause535 v37 v29 v28 v44 v47 v46 v45 v20 v5
  have clause542 : col 25 = 2 → col 4 = 2 → col 33 = 1 → False := by
    intro h0 h1 h2
    have v0 : col 5 ≠ 0 := fun h => clause389 h
    have v1 : col 41 ≠ 0 := fun h => clause392 h
    have v2 : col 12 ≠ 0 := fun h => clause502 h
    have v3 : col 18 ≠ 1 := fun h => clause398 h
    have v4 : col 2 ≠ 2 := fun h => clause76 h h1
    have v5 : col 38 ≠ 1 := fun h => clause515 h v4
    have v6 : col 15 ≠ 2 := fun h => clause94 h1 h
    have v7 : col 26 ≠ 1 := fun h => clause318 h h2
    have v8 : col 23 ≠ 2 := fun h => clause540 h h2
    have v9 : col 32 ≠ 2 := fun h => clause531 h v8 v7
    have v10 : col 32 ≠ 0 := fun h => clause541 h h2
    have v11 : col 32 = 1 := Classical.byContradiction (fun h => clause33 v10 h v9)
    have v12 : col 5 ≠ 1 := fun h => clause108 h v11
    have v13 : col 5 = 2 := Classical.byContradiction (fun h => clause6 v0 v12 h)
    have v14 : col 43 ≠ 2 := fun h => clause112 v13 h
    have v15 : col 20 ≠ 1 := fun h => clause539 h h2
    have v16 : col 13 ≠ 1 := fun h => clause207 h h2
    have v17 : col 10 ≠ 2 := fun h => clause160 h h0
    have v18 : col 20 ≠ 2 := fun h => clause262 h h0
    have v19 : col 41 ≠ 2 := fun h => clause310 h0 h
    have v20 : col 46 ≠ 2 := fun h => clause313 h0 h
    have v21 : col 36 ≠ 1 := fun h => clause451 h v5 v17
    have v22 : col 20 = 0 := Classical.byContradiction (fun h => clause21 h v15 v18)
    have v23 : col 41 = 1 := Classical.byContradiction (fun h => clause42 v1 h v19)
    have v24 : col 36 ≠ 0 := fun h => clause266 v22 h
    have v25 : col 44 ≠ 0 := fun h => clause269 v22 h
    have v26 : col 43 ≠ 1 := fun h => clause369 v23 h
    have v27 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v24 v21 h)
    have v28 : col 43 = 0 := Classical.byContradiction (fun h => clause44 h v26 v14)
    have v29 : col 16 ≠ 2 := fun h => clause232 h v27
    have v30 : col 34 ≠ 2 := fun h => clause349 h v27
    have v31 : col 46 ≠ 0 := fun h => clause374 v28 h
    have v32 : col 46 = 1 := Classical.byContradiction (fun h => clause47 v31 h v20)
    have v33 : col 12 ≠ 1 := fun h => clause195 h v32
    have v34 : col 15 ≠ 1 := fun h => clause228 h v32
    have v35 : col 44 ≠ 1 := fun h => clause378 h v32
    have v36 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v2 v33 h)
    have v37 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v34 v6)
    have v38 : col 44 = 2 := Classical.byContradiction (fun h => clause45 v25 v35 h)
    have v39 : col 18 ≠ 2 := fun h => clause184 v36 h
    have v40 : col 14 ≠ 0 := fun h => clause215 h v37
    have v41 : col 14 ≠ 2 := fun h => clause226 h v38
    have v42 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v3 v39)
    have v43 : col 14 = 1 := Classical.byContradiction (fun h => clause15 v40 h v41)
    have v44 : col 48 ≠ 0 := fun h => clause248 v42 h
    have v45 : col 29 ≠ 1 := fun h => clause219 v43 h
    have v46 : col 40 ≠ 0 := fun h => clause525 v5 h v45 v21
    have v47 : col 39 ≠ 1 := fun h => clause435 h v46 v17 v5
    exact clause535 v37 v30 v29 v44 v47 v46 v45 h0 v16
  have clause543 : col 4 = 2 → col 33 = 1 → False := by
    intro h0 h1
    have v0 : col 12 ≠ 0 := fun h => clause502 h
    have v1 : col 26 ≠ 1 := fun h => clause318 h h1
    have v2 : col 23 ≠ 2 := fun h => clause540 h h1
    have v3 : col 32 ≠ 2 := fun h => clause531 h v2 v1
    have v4 : col 20 ≠ 1 := fun h => clause539 h h1
    have v5 : col 13 ≠ 1 := fun h => clause207 h h1
    have v6 : col 1 ≠ 1 := fun h => clause66 h h1
    have v7 : col 2 ≠ 2 := fun h => clause76 h h0
    have v8 : col 15 ≠ 2 := fun h => clause94 h0 h
    have v9 : col 38 ≠ 1 := fun h => clause515 h v7
    have v10 : col 25 ≠ 2 := fun h => clause542 h h0 h1
    have v11 : col 20 ≠ 0 := fun h => clause471 h v6 v10
    have v12 : col 13 = 2 := Classical.byContradiction (fun h => clause520 h v10 v5)
    have v13 : col 15 ≠ 1 := fun h => clause472 v3 v1 v11 h v10
    have v14 : col 20 = 2 := Classical.byContradiction (fun h => clause21 v11 v4 h)
    have v15 : col 34 ≠ 2 := fun h => clause211 v12 h
    have v16 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v13 v8)
    have v17 : col 26 ≠ 2 := fun h => clause265 v14 h
    have v18 : col 36 ≠ 2 := fun h => clause268 v14 h
    have v19 : col 14 = 1 := Classical.byContradiction (fun h => clause470 v14 v3 v1 h)
    have v20 : col 36 ≠ 1 := fun h => clause497 h v15
    have v21 : col 46 ≠ 0 := fun h => clause227 v16 h
    have v22 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h v1 v17)
    have v23 : col 36 = 0 := Classical.byContradiction (fun h => clause37 h v20 v18)
    have v24 : col 29 ≠ 1 := fun h => clause219 v19 h
    have v25 : col 23 ≠ 0 := fun h => clause290 h v22
    have v26 : col 10 ≠ 0 := fun h => clause161 h v23
    have v27 : col 34 ≠ 0 := fun h => clause347 h v23
    have v28 : col 40 ≠ 0 := fun h => clause525 v9 h v24 v20
    have v29 : col 23 = 1 := Classical.byContradiction (fun h => clause24 v25 h v2)
    have v30 : col 12 ≠ 1 := fun h => clause417 v23 v28 v26 v27 v24 h
    have v31 : col 25 ≠ 0 := fun h => clause519 v8 v29 h v10 v20 h1
    have v32 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v0 v30 h)
    have v33 : col 25 = 1 := Classical.byContradiction (fun h => clause26 v31 h v10)
    have v34 : col 46 ≠ 2 := fun h => clause196 v32 h
    have v35 : col 46 ≠ 1 := fun h => clause312 v33 h
    exact clause47 v21 v35 v34
  have clause544 : col 33 = 1 → False := by
    intro h0
    have v0 : col 5 ≠ 0 := fun h => clause389 h
    have v1 : col 41 ≠ 0 := fun h => clause392 h
    have v2 : col 1 ≠ 1 := fun h => clause66 h h0
    have v3 : col 4 ≠ 1 := fun h => clause99 h h0
    have v4 : col 13 ≠ 1 := fun h => clause207 h h0
    have v5 : col 26 ≠ 1 := fun h => clause318 h h0
    have v6 : col 23 ≠ 2 := fun h => clause540 h h0
    have v7 : col 32 ≠ 2 := fun h => clause531 h v6 v5
    have v8 : col 32 ≠ 0 := fun h => clause541 h h0
    have v9 : col 32 = 1 := Classical.byContradiction (fun h => clause33 v8 h v7)
    have v10 : col 5 ≠ 1 := fun h => clause108 h v9
    have v11 : col 5 = 2 := Classical.byContradiction (fun h => clause6 v0 v10 h)
    have v12 : col 43 ≠ 2 := fun h => clause112 v11 h
    have v13 : col 4 ≠ 2 := fun h => clause543 h h0
    have v14 : col 4 = 0 := Classical.byContradiction (fun h => clause5 h v3 v13)
    have v15 : col 15 ≠ 0 := fun h => clause92 v14 h
    have v16 : col 43 ≠ 0 := fun h => clause101 v14 h
    have v17 : col 43 = 1 := Classical.byContradiction (fun h => clause44 v16 h v12)
    have v18 : col 41 ≠ 1 := fun h => clause369 h v17
    have v19 : col 41 = 2 := Classical.byContradiction (fun h => clause42 v1 v18 h)
    have v20 : col 25 ≠ 2 := fun h => clause310 h v19
    have v21 : col 20 ≠ 0 := fun h => clause471 h v2 v20
    have v22 : col 13 = 2 := Classical.byContradiction (fun h => clause520 h v20 v4)
    have v23 : col 15 ≠ 1 := fun h => clause472 v7 v5 v21 h v20
    have v24 : col 15 ≠ 2 := fun h => clause202 v22 h
    exact clause16 v15 v23 v24
  have clause545 : col 13 = 2 → col 25 ≠ 2 → col 20 ≠ 1 → False := by
    intro h0 h1 h2
    have v0 : col 33 ≠ 1 := fun h => clause544 h
    have v1 : col 49 ≠ 0 := fun h => clause394 h
    have v2 : col 33 ≠ 2 := fun h => clause208 h0 h
    have v3 : col 49 ≠ 2 := fun h => clause214 h0 h
    have v4 : col 33 = 0 := Classical.byContradiction (fun h => clause34 h v0 v2)
    have v5 : col 49 = 1 := Classical.byContradiction (fun h => clause50 v1 h v3)
    have v6 : col 1 ≠ 0 := fun h => clause65 h v4
    have v7 : col 1 ≠ 1 := fun h => clause72 h v5
    have v8 : col 1 = 2 := Classical.byContradiction (fun h => clause2 v6 v7 h)
    have v9 : col 20 ≠ 0 := fun h => clause471 h v7 h1
    have v10 : col 20 ≠ 2 := fun h => clause64 v8 h
    exact clause21 v9 h2 v10
  have clause546 : col 14 = 1 → col 23 ≠ 1 → col 26 ≠ 2 → col 20 ≠ 0 → False := by
    intro h0 h1 h2 h3
    have v0 : col 37 ≠ 0 := fun h => clause391 h
    have v1 : col 37 ≠ 1 := fun h => clause222 h0 h
    have v2 : col 44 ≠ 1 := fun h => clause225 h0 h
    have v3 : col 37 = 2 := Classical.byContradiction (fun h => clause38 v0 v1 h)
    have v4 : col 23 ≠ 0 := fun h => clause485 h h3 h2 v2
    have v5 : col 23 ≠ 2 := fun h => clause295 h v3
    exact clause24 v4 h1 v5
  have clause547 : col 36 ≠ 1 → col 12 = 1 → col 36 ≠ 2 → col 29 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 28 ≠ 0 := fun h => clause503 h
    have v1 : col 31 ≠ 1 := fun h => clause189 h1 h
    have v2 : col 36 = 0 := Classical.byContradiction (fun h => clause37 h h0 h2)
    have v3 : col 10 ≠ 0 := fun h => clause161 h v2
    have v4 : col 34 ≠ 0 := fun h => clause347 h v2
    have v5 : col 40 = 0 := Classical.byContradiction (fun h => clause417 v2 h v3 v4 h3 h1)
    have v6 : col 31 ≠ 0 := fun h => clause344 h v5
    have v7 : col 38 = 1 := Classical.byContradiction (fun h => clause525 h v5 h3 h0)
    have v8 : col 31 = 2 := Classical.byContradiction (fun h => clause32 v6 v1 h)
    have v9 : col 28 ≠ 1 := fun h => clause333 h v7
    have v10 : col 28 ≠ 2 := fun h => clause331 h v8
    exact clause29 v0 v9 v10
  have clause549 : col 8 = 1 → col 40 ≠ 0 → col 7 ≠ 2 → col 16 ≠ 1 → col 31 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 7 ≠ 1 := fun h => clause126 h h0
    have v1 : col 11 = 2 := Classical.byContradiction (fun h => clause406 h0 h h1 h4)
    have v2 : col 7 = 0 := Classical.byContradiction (fun h => clause8 h v0 h2)
    have v3 : col 16 ≠ 2 := fun h => clause172 v1 h
    have v4 : col 16 ≠ 0 := fun h => clause128 v2 h
    exact clause17 v4 h3 v3
  have clause550 : col 12 = 1 → col 36 ≠ 2 → col 29 ≠ 1 → False := by
    intro h0 h1 h2
    have v0 : col 50 ≠ 0 := fun h => clause395 h
    have v1 : col 24 ≠ 1 := fun h => clause401 h
    have v2 : col 28 ≠ 0 := fun h => clause503 h
    have v3 : col 31 ≠ 1 := fun h => clause189 h0 h
    have v4 : col 42 ≠ 1 := fun h => clause192 h0 h
    have v5 : col 36 = 1 := Classical.byContradiction (fun h => clause547 h h0 h1 h2)
    have v6 : col 10 ≠ 1 := fun h => clause162 h v5
    have v7 : col 16 ≠ 1 := fun h => clause231 h v5
    have v8 : col 50 ≠ 1 := fun h => clause354 v5 h
    have v9 : col 34 = 2 := Classical.byContradiction (fun h => clause497 v5 h)
    have v10 : col 50 = 2 := Classical.byContradiction (fun h => clause51 v0 v8 h)
    have v11 : col 7 ≠ 2 := fun h => clause136 h v9
    have v12 : col 24 ≠ 2 := fun h => clause301 h v9
    have v13 : col 38 = 1 := Classical.byContradiction (fun h => clause422 v10 h h2 h0)
    have v14 : col 24 = 0 := Classical.byContradiction (fun h => clause25 h v1 v12)
    have v15 : col 28 ≠ 1 := fun h => clause333 h v13
    have v16 : col 40 ≠ 1 := fun h => clause357 v13 h
    have v17 : col 35 ≠ 0 := fun h => clause302 v14 h
    have v18 : col 28 = 2 := Classical.byContradiction (fun h => clause29 v2 v15 h)
    have v19 : col 31 ≠ 2 := fun h => clause331 v18 h
    have v20 : col 31 = 0 := Classical.byContradiction (fun h => clause32 h v3 v19)
    have v21 : col 40 ≠ 0 := fun h => clause344 v20 h
    have v22 : col 40 = 2 := Classical.byContradiction (fun h => clause41 v21 v16 h)
    have v23 : col 8 ≠ 2 := fun h => clause148 h v22
    have v24 : col 39 ≠ 2 := fun h => clause364 h v22
    have v25 : col 8 ≠ 1 := fun h => clause549 h v21 v11 v7 v3
    have v26 : col 8 = 0 := Classical.byContradiction (fun h => clause9 h v25 v23)
    have v27 : col 30 ≠ 2 := fun h => clause419 h v25 v17 v11
    have v28 : col 6 = 2 := Classical.byContradiction (fun h => clause421 v25 v17 v11 v24 h v21 v4)
    have v29 : col 30 ≠ 0 := fun h => clause143 v26 h
    have v30 : col 10 ≠ 2 := fun h => clause115 v28 h
    have v31 : col 30 = 1 := Classical.byContradiction (fun h => clause31 v29 h v27)
    have v32 : col 10 = 0 := Classical.byContradiction (fun h => clause11 h v6 v30)
    have v33 : col 39 ≠ 1 := fun h => clause342 v31 h
    have v34 : col 39 ≠ 0 := fun h => clause167 v32 h
    exact clause40 v34 v33 v24
  have clause551 : col 36 = 1 → col 40 ≠ 0 → col 7 ≠ 1 → col 10 ≠ 0 → col 11 ≠ 0 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 10 ≠ 1 := fun h => clause162 h h0
    have v1 : col 16 ≠ 1 := fun h => clause231 h h0
    have v2 : col 34 = 2 := Classical.byContradiction (fun h => clause497 h0 h)
    have v3 : col 10 = 2 := Classical.byContradiction (fun h => clause11 h3 v0 h)
    have v4 : col 7 ≠ 2 := fun h => clause136 h v2
    have v5 : col 6 ≠ 2 := fun h => clause115 h v3
    have v6 : col 39 ≠ 2 := fun h => clause169 v3 h
    have v7 : col 7 = 0 := Classical.byContradiction (fun h => clause8 h h2 v4)
    have v8 : col 16 ≠ 0 := fun h => clause128 v7 h
    have v9 : col 35 ≠ 0 := fun h => clause137 v7 h
    have v10 : col 16 = 2 := Classical.byContradiction (fun h => clause17 v8 v1 h)
    have v11 : col 11 ≠ 2 := fun h => clause172 h v10
    have v12 : col 11 = 1 := Classical.byContradiction (fun h => clause12 h4 h v11)
    have v13 : col 8 ≠ 1 := fun h => clause141 h v12
    have v14 : col 42 ≠ 1 := fun h => clause180 v12 h
    exact clause421 v13 v9 v4 v6 v5 h1 v14
  have clause552 : col 40 ≠ 0 → col 47 ≠ 0 → col 7 ≠ 1 → col 10 ≠ 0 → col 11 ≠ 0 → col 36 ≠ 2 → col 29 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 12 ≠ 0 := fun h => clause502 h
    have v1 : col 18 ≠ 1 := fun h => clause398 h
    have v2 : col 12 ≠ 1 := fun h => clause550 h h5 h6
    have v3 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v0 v2 h)
    have v4 : col 18 ≠ 2 := fun h => clause184 v3 h
    have v5 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v1 v4)
    have v6 : col 48 ≠ 0 := fun h => clause248 v5 h
    have v7 : col 36 ≠ 1 := fun h => clause551 h h0 h2 h3 h4
    have v8 : col 36 = 0 := Classical.byContradiction (fun h => clause37 h v7 h5)
    have v9 : col 39 = 1 := Classical.byContradiction (fun h => clause530 v8 v6 h h0 h6 v7)
    have v10 : col 47 ≠ 2 := fun h => clause527 h h4 v8 h0 h6
    have v11 : col 47 ≠ 1 := fun h => clause366 v9 h
    exact clause48 h1 v11 v10
  have clause553 : col 47 ≠ 0 → col 7 ≠ 1 → col 10 ≠ 0 → col 38 ≠ 2 → col 11 ≠ 0 → col 36 ≠ 2 → col 13 = 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 12 ≠ 0 := fun h => clause502 h
    have v1 : col 18 ≠ 1 := fun h => clause398 h
    have v2 : col 50 ≠ 0 := fun h => clause395 h
    have v3 : col 19 ≠ 1 := fun h => clause399 h
    have v4 : col 29 ≠ 1 := fun h => clause204 h6 h
    have v5 : col 12 ≠ 1 := fun h => clause550 h h5 v4
    have v6 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v0 v5 h)
    have v7 : col 18 ≠ 2 := fun h => clause184 v6 h
    have v8 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v1 v7)
    have v9 : col 48 ≠ 0 := fun h => clause248 v8 h
    have v10 : col 42 ≠ 2 := fun h => clause193 v6 h
    have v11 : col 31 ≠ 2 := fun h => clause190 v6 h
    have v12 : col 34 ≠ 1 := fun h => clause210 h6 h
    have v13 : col 40 = 0 := Classical.byContradiction (fun h => clause552 h h0 h1 h2 h4 h5 v4)
    have v14 : col 31 ≠ 0 := fun h => clause344 h v13
    have v15 : col 38 ≠ 0 := fun h => clause356 h v13
    have v16 : col 39 ≠ 0 := fun h => clause362 h v13
    have v17 : col 31 = 1 := Classical.byContradiction (fun h => clause32 v14 h v11)
    have v18 : col 38 = 1 := Classical.byContradiction (fun h => clause39 v15 h h3)
    have v19 : col 11 ≠ 1 := fun h => clause177 h v17
    have v20 : col 10 ≠ 1 := fun h => clause165 h v18
    have v21 : col 50 ≠ 1 := fun h => clause360 v18 h
    have v22 : col 11 = 2 := Classical.byContradiction (fun h => clause12 h4 v19 h)
    have v23 : col 10 = 2 := Classical.byContradiction (fun h => clause11 h2 v20 h)
    have v24 : col 50 = 2 := Classical.byContradiction (fun h => clause51 v2 v21 h)
    have v25 : col 16 ≠ 2 := fun h => clause172 v22 h
    have v26 : col 6 ≠ 2 := fun h => clause115 h v23
    have v27 : col 39 ≠ 2 := fun h => clause169 v23 h
    have v28 : col 19 ≠ 2 := fun h => clause259 h v24
    have v29 : col 39 = 1 := Classical.byContradiction (fun h => clause40 v16 h v27)
    have v30 : col 19 = 0 := Classical.byContradiction (fun h => clause20 h v3 v28)
    have v31 : col 47 ≠ 1 := fun h => clause366 v29 h
    have v32 : col 34 ≠ 0 := fun h => clause251 v30 h
    have v33 : col 47 = 2 := Classical.byContradiction (fun h => clause48 h0 v31 h)
    have v34 : col 34 = 2 := Classical.byContradiction (fun h => clause35 v32 v12 h)
    have v35 : col 48 ≠ 2 := fun h => clause385 v33 h
    have v36 : col 7 ≠ 2 := fun h => clause136 h v34
    have v37 : col 48 = 1 := Classical.byContradiction (fun h => clause49 v9 h v35)
    have v38 : col 7 = 0 := Classical.byContradiction (fun h => clause8 h h1 v36)
    have v39 : col 42 ≠ 1 := fun h => clause372 h v37
    have v40 : col 16 ≠ 0 := fun h => clause128 v38 h
    have v41 : col 42 = 0 := Classical.byContradiction (fun h => clause43 h v39 v10)
    have v42 : col 16 = 1 := Classical.byContradiction (fun h => clause17 v40 h v25)
    have v43 : col 6 ≠ 0 := fun h => clause119 h v41
    have v44 : col 6 ≠ 1 := fun h => clause117 h v42
    exact clause7 v43 v44 v26
  have clause554 : col 40 = 0 → col 6 ≠ 0 → col 7 ≠ 1 → col 10 ≠ 0 → col 38 ≠ 2 → col 31 ≠ 2 → col 11 ≠ 0 → col 34 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have v0 : col 50 ≠ 0 := fun h => clause395 h
    have v1 : col 19 ≠ 1 := fun h => clause399 h
    have v2 : col 31 ≠ 0 := fun h => clause344 h h0
    have v3 : col 38 ≠ 0 := fun h => clause356 h h0
    have v4 : col 31 = 1 := Classical.byContradiction (fun h => clause32 v2 h h5)
    have v5 : col 38 = 1 := Classical.byContradiction (fun h => clause39 v3 h h4)
    have v6 : col 11 ≠ 1 := fun h => clause177 h v4
    have v7 : col 10 ≠ 1 := fun h => clause165 h v5
    have v8 : col 50 ≠ 1 := fun h => clause360 v5 h
    have v9 : col 11 = 2 := Classical.byContradiction (fun h => clause12 h6 v6 h)
    have v10 : col 10 = 2 := Classical.byContradiction (fun h => clause11 h3 v7 h)
    have v11 : col 50 = 2 := Classical.byContradiction (fun h => clause51 v0 v8 h)
    have v12 : col 16 ≠ 2 := fun h => clause172 v9 h
    have v13 : col 6 ≠ 2 := fun h => clause115 h v10
    have v14 : col 19 ≠ 2 := fun h => clause259 h v11
    have v15 : col 6 = 1 := Classical.byContradiction (fun h => clause7 h1 h v13)
    have v16 : col 19 = 0 := Classical.byContradiction (fun h => clause20 h v1 v14)
    have v17 : col 16 ≠ 1 := fun h => clause117 v15 h
    have v18 : col 34 ≠ 0 := fun h => clause251 v16 h
    have v19 : col 16 = 0 := Classical.byContradiction (fun h => clause17 h v17 v12)
    have v20 : col 34 = 2 := Classical.byContradiction (fun h => clause35 v18 h7 h)
    have v21 : col 7 ≠ 0 := fun h => clause128 h v19
    have v22 : col 7 ≠ 2 := fun h => clause136 h v20
    exact clause8 v21 h2 v22
  have clause555 : col 20 ≠ 0 → col 13 = 1 → col 43 ≠ 1 → col 2 ≠ 1 → col 46 ≠ 0 → col 14 ≠ 0 → col 25 ≠ 2 → col 20 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have v0 : col 33 ≠ 1 := fun h => clause544 h
    have v1 : col 12 ≠ 0 := fun h => clause502 h
    have v2 : col 18 ≠ 1 := fun h => clause398 h
    have v3 : col 34 ≠ 1 := fun h => clause210 h1 h
    have v4 : col 29 ≠ 1 := fun h => clause204 h1 h
    have v5 : col 26 ≠ 2 := fun h => clause488 h h0 h1
    have v6 : col 20 = 2 := Classical.byContradiction (fun h => clause21 h0 h7 h)
    have v7 : col 23 ≠ 1 := fun h => clause489 h v5 h2 v0
    have v8 : col 36 ≠ 2 := fun h => clause268 v6 h
    have v9 : col 14 ≠ 1 := fun h => clause546 h v7 v5 h0
    have v10 : col 14 = 2 := Classical.byContradiction (fun h => clause15 h5 v9 h)
    have v11 : col 29 ≠ 2 := fun h => clause220 v10 h
    have v12 : col 12 ≠ 1 := fun h => clause550 h v8 v4
    have v13 : col 29 = 0 := Classical.byContradiction (fun h => clause30 h v4 v11)
    have v14 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v1 v12 h)
    have v15 : col 11 ≠ 0 := fun h => clause173 h v13
    have v16 : col 18 ≠ 2 := fun h => clause184 v14 h
    have v17 : col 21 ≠ 2 := fun h => clause187 v14 h
    have v18 : col 31 ≠ 2 := fun h => clause190 v14 h
    have v19 : col 46 ≠ 2 := fun h => clause196 v14 h
    have v20 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v2 v16)
    have v21 : col 46 = 1 := Classical.byContradiction (fun h => clause47 h4 h v19)
    have v22 : col 2 ≠ 0 := fun h => clause77 h v20
    have v23 : col 48 ≠ 0 := fun h => clause248 v20 h
    have v24 : col 25 ≠ 1 := fun h => clause312 h v21
    have v25 : col 2 = 2 := Classical.byContradiction (fun h => clause3 v22 h3 h)
    have v26 : col 25 = 0 := Classical.byContradiction (fun h => clause26 h v24 h6)
    have v27 : col 38 ≠ 2 := fun h => clause82 v25 h
    have v28 : col 10 ≠ 0 := fun h => clause158 h v26
    have v29 : col 21 ≠ 0 := fun h => clause272 h v26
    have v30 : col 21 = 1 := Classical.byContradiction (fun h => clause22 v29 h v17)
    have v31 : col 7 ≠ 1 := fun h => clause132 h v30
    have v32 : col 47 = 0 := Classical.byContradiction (fun h => clause553 h v31 v28 v27 v15 v8 h1)
    have v33 : col 6 ≠ 0 := fun h => clause122 h v32
    have v34 : col 40 ≠ 0 := fun h => clause554 h v33 v31 v28 v27 v18 v15 v3
    have v35 : col 36 ≠ 1 := fun h => clause551 h v34 v31 v28 v15
    have v36 : col 36 = 0 := Classical.byContradiction (fun h => clause37 h v35 v8)
    have v37 : col 16 ≠ 0 := fun h => clause230 h v36
    have v38 : col 34 ≠ 0 := fun h => clause347 h v36
    have v39 : col 39 = 1 := Classical.byContradiction (fun h => clause530 v36 v23 h v34 v4 v35)
    have v40 : col 47 ≠ 2 := fun h => clause527 h v15 v36 v34 v4
    have v41 : col 34 = 2 := Classical.byContradiction (fun h => clause35 v38 v3 h)
    have v42 : col 10 ≠ 1 := fun h => clause168 h v39
    have v43 : col 40 ≠ 1 := fun h => clause363 v39 h
    have v44 : col 7 ≠ 2 := fun h => clause136 h v41
    have v45 : col 10 = 2 := Classical.byContradiction (fun h => clause11 v28 v42 h)
    have v46 : col 40 = 2 := Classical.byContradiction (fun h => clause41 v34 v43 h)
    have v47 : col 7 = 0 := Classical.byContradiction (fun h => clause8 h v31 v44)
    have v48 : col 6 ≠ 2 := fun h => clause115 h v45
    have v49 : col 8 ≠ 2 := fun h => clause148 h v46
    have v50 : col 8 ≠ 0 := fun h => clause125 v47 h
    have v51 : col 8 = 1 := Classical.byContradiction (fun h => clause9 v50 h v49)
    have v52 : col 16 ≠ 1 := fun h => clause506 h v50 v48 v34 v23 v40 v15
    have v53 : col 11 ≠ 1 := fun h => clause141 v51 h
    have v54 : col 16 = 2 := Classical.byContradiction (fun h => clause17 v37 v52 h)
    have v55 : col 11 = 2 := Classical.byContradiction (fun h => clause12 v15 v53 h)
    exact clause172 v55 v54
  have clause556 : col 15 = 0 → col 25 ≠ 2 → col 4 ≠ 2 → col 20 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 41 ≠ 0 := fun h => clause392 h
    have v1 : col 12 ≠ 0 := fun h => clause502 h
    have v2 : col 13 ≠ 2 := fun h => clause545 h h1 h3
    have v3 : col 4 ≠ 0 := fun h => clause92 h h0
    have v4 : col 13 ≠ 0 := fun h => clause200 h h0
    have v5 : col 14 ≠ 0 := fun h => clause215 h h0
    have v6 : col 46 ≠ 0 := fun h => clause227 h0 h
    have v7 : col 4 = 1 := Classical.byContradiction (fun h => clause5 v3 h h2)
    have v8 : col 2 ≠ 1 := fun h => clause75 h v7
    have v9 : col 43 ≠ 1 := fun h => clause102 v7 h
    have v10 : col 13 = 1 := Classical.byContradiction (fun h => clause14 v4 h v2)
    have v11 : col 29 ≠ 1 := fun h => clause204 v10 h
    have v12 : col 20 = 0 := Classical.byContradiction (fun h => clause555 h v10 v9 v8 v6 v5 h1 h3)
    have v13 : col 25 ≠ 0 := fun h => clause260 v12 h
    have v14 : col 25 = 1 := Classical.byContradiction (fun h => clause26 v13 h h1)
    have v15 : col 41 ≠ 1 := fun h => clause309 v14 h
    have v16 : col 46 ≠ 1 := fun h => clause312 v14 h
    have v17 : col 41 = 2 := Classical.byContradiction (fun h => clause42 v0 v15 h)
    have v18 : col 46 = 2 := Classical.byContradiction (fun h => clause47 v6 v16 h)
    have v19 : col 36 ≠ 2 := fun h => clause352 h v17
    have v20 : col 12 ≠ 2 := fun h => clause196 h v18
    have v21 : col 12 ≠ 1 := fun h => clause550 h v19 v11
    exact clause13 v1 v21 v20
  have clause557 : col 25 ≠ 2 → col 15 ≠ 2 → col 4 ≠ 2 → col 20 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 13 ≠ 2 := fun h => clause545 h h0 h3
    have v1 : col 15 ≠ 0 := fun h => clause556 h h0 h2 h3
    have v2 : col 13 ≠ 0 := fun h => clause486 h v0 h0
    have v3 : col 13 = 1 := Classical.byContradiction (fun h => clause14 v2 h v0)
    have v4 : col 15 = 1 := Classical.byContradiction (fun h => clause16 v1 h h1)
    exact clause201 v3 v4
  have clause558 : col 15 ≠ 2 → col 4 ≠ 2 → col 20 ≠ 1 → False := by
    intro h0 h1 h2
    have v0 : col 18 ≠ 1 := fun h => clause398 h
    have v1 : col 12 ≠ 0 := fun h => clause502 h
    have v2 : col 49 ≠ 0 := fun h => clause394 h
    have v3 : col 33 ≠ 1 := fun h => clause544 h
    have v4 : col 41 ≠ 0 := fun h => clause392 h
    have v5 : col 0 ≠ 0 := fun h => clause388 h
    have v6 : col 25 = 2 := Classical.byContradiction (fun h => clause557 h h0 h1 h2)
    have v7 : col 0 ≠ 2 := fun h => clause61 h v6
    have v8 : col 10 ≠ 2 := fun h => clause160 h v6
    have v9 : col 20 ≠ 2 := fun h => clause262 h v6
    have v10 : col 41 ≠ 2 := fun h => clause310 v6 h
    have v11 : col 46 ≠ 2 := fun h => clause313 v6 h
    have v12 : col 0 = 1 := Classical.byContradiction (fun h => clause1 v5 h v7)
    have v13 : col 20 = 0 := Classical.byContradiction (fun h => clause21 h h2 v9)
    have v14 : col 41 = 1 := Classical.byContradiction (fun h => clause42 v4 h v10)
    have v15 : col 1 ≠ 1 := fun h => clause54 v12 h
    have v16 : col 1 ≠ 0 := fun h => clause62 h v13
    have v17 : col 36 ≠ 0 := fun h => clause266 v13 h
    have v18 : col 44 ≠ 0 := fun h => clause269 v13 h
    have v19 : col 36 ≠ 1 := fun h => clause351 h v14
    have v20 : col 1 = 2 := Classical.byContradiction (fun h => clause2 v16 v15 h)
    have v21 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v17 v19 h)
    have v22 : col 38 ≠ 1 := fun h => clause526 h v8 v19
    have v23 : col 33 ≠ 2 := fun h => clause67 v20 h
    have v24 : col 49 ≠ 2 := fun h => clause73 v20 h
    have v25 : col 16 ≠ 2 := fun h => clause232 h v21
    have v26 : col 34 ≠ 2 := fun h => clause349 h v21
    have v27 : col 33 = 0 := Classical.byContradiction (fun h => clause34 h v3 v23)
    have v28 : col 49 = 1 := Classical.byContradiction (fun h => clause50 v2 h v24)
    have v29 : col 4 ≠ 0 := fun h => clause98 h v27
    have v30 : col 13 ≠ 1 := fun h => clause213 h v28
    have v31 : col 4 = 1 := Classical.byContradiction (fun h => clause5 v29 h h1)
    have v32 : col 15 ≠ 1 := fun h => clause93 v31 h
    have v33 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v32 h0)
    have v34 : col 14 ≠ 0 := fun h => clause215 h v33
    have v35 : col 46 ≠ 0 := fun h => clause227 v33 h
    have v36 : col 46 = 1 := Classical.byContradiction (fun h => clause47 v35 h v11)
    have v37 : col 12 ≠ 1 := fun h => clause195 h v36
    have v38 : col 44 ≠ 1 := fun h => clause378 h v36
    have v39 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v1 v37 h)
    have v40 : col 44 = 2 := Classical.byContradiction (fun h => clause45 v18 v38 h)
    have v41 : col 18 ≠ 2 := fun h => clause184 v39 h
    have v42 : col 14 ≠ 2 := fun h => clause226 h v40
    have v43 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v0 v41)
    have v44 : col 14 = 1 := Classical.byContradiction (fun h => clause15 v34 h v42)
    have v45 : col 48 ≠ 0 := fun h => clause248 v43 h
    have v46 : col 29 ≠ 1 := fun h => clause219 v44 h
    have v47 : col 40 ≠ 0 := fun h => clause525 v22 h v46 v19
    have v48 : col 39 ≠ 1 := fun h => clause435 h v47 v8 v22
    exact clause535 v33 v26 v25 v45 v48 v47 v46 v6 v30
  have clause559 : col 13 ≠ 1 → col 13 ≠ 2 → col 20 ≠ 1 → False := by
    intro h0 h1 h2
    have v0 : col 0 ≠ 0 := fun h => clause388 h
    have v1 : col 33 ≠ 1 := fun h => clause544 h
    have v2 : col 25 = 2 := Classical.byContradiction (fun h => clause520 h1 h h0)
    have v3 : col 13 = 0 := Classical.byContradiction (fun h => clause14 h h0 h1)
    have v4 : col 0 ≠ 2 := fun h => clause61 h v2
    have v5 : col 20 ≠ 2 := fun h => clause262 h v2
    have v6 : col 33 ≠ 0 := fun h => clause206 v3 h
    have v7 : col 0 = 1 := Classical.byContradiction (fun h => clause1 v0 h v4)
    have v8 : col 20 = 0 := Classical.byContradiction (fun h => clause21 h h2 v5)
    have v9 : col 33 = 2 := Classical.byContradiction (fun h => clause34 v6 v1 h)
    have v10 : col 1 ≠ 1 := fun h => clause54 v7 h
    have v11 : col 1 ≠ 0 := fun h => clause62 h v8
    have v12 : col 1 ≠ 2 := fun h => clause67 h v9
    exact clause2 v11 v10 v12
  have clause560 : col 25 = 2 → col 1 ≠ 2 → col 20 ≠ 1 → False := by
    intro h0 h1 h2
    have v0 : col 0 ≠ 0 := fun h => clause388 h
    have v1 : col 0 ≠ 2 := fun h => clause61 h h0
    have v2 : col 20 ≠ 2 := fun h => clause262 h h0
    have v3 : col 0 = 1 := Classical.byContradiction (fun h => clause1 v0 h v1)
    have v4 : col 20 = 0 := Classical.byContradiction (fun h => clause21 h h2 v2)
    have v5 : col 1 ≠ 1 := fun h => clause54 v3 h
    have v6 : col 1 ≠ 0 := fun h => clause62 h v4
    exact clause2 v6 v5 h1
  have clause561 : col 20 = 0 → col 25 ≠ 2 → col 46 ≠ 2 → col 4 ≠ 2 → False := by
    intro h0 h1 h2 h3
    have v0 : col 5 ≠ 0 := fun h => clause389 h
    have v1 : col 33 ≠ 1 := fun h => clause544 h
    have v2 : col 25 ≠ 0 := fun h => clause260 h0 h
    have v3 : col 26 ≠ 0 := fun h => clause263 h0 h
    have v4 : col 25 = 1 := Classical.byContradiction (fun h => clause26 v2 h h1)
    have v5 : col 46 ≠ 1 := fun h => clause312 v4 h
    have v6 : col 43 ≠ 2 := fun h => clause473 h v5 h1
    have v7 : col 46 = 0 := Classical.byContradiction (fun h => clause47 h v5 h2)
    have v8 : col 43 ≠ 0 := fun h => clause374 h v7
    have v9 : col 43 = 1 := Classical.byContradiction (fun h => clause44 v8 h v6)
    have v10 : col 4 ≠ 1 := fun h => clause102 h v9
    have v11 : col 5 ≠ 1 := fun h => clause111 h v9
    have v12 : col 4 = 0 := Classical.byContradiction (fun h => clause5 h v10 h3)
    have v13 : col 5 = 2 := Classical.byContradiction (fun h => clause6 v0 v11 h)
    have v14 : col 32 ≠ 0 := fun h => clause95 v12 h
    have v15 : col 33 ≠ 0 := fun h => clause98 v12 h
    have v16 : col 32 ≠ 2 := fun h => clause109 v13 h
    have v17 : col 33 = 2 := Classical.byContradiction (fun h => clause34 v15 v1 h)
    have v18 : col 32 = 1 := Classical.byContradiction (fun h => clause33 v14 h v16)
    have v19 : col 26 ≠ 2 := fun h => clause319 h v17
    have v20 : col 26 ≠ 1 := fun h => clause315 h v18
    exact clause27 v3 v20 v19
  have clause562 : col 4 ≠ 2 → col 20 ≠ 1 → False := by
    intro h0 h1
    have v0 : col 49 ≠ 0 := fun h => clause394 h
    have v1 : col 15 = 2 := Classical.byContradiction (fun h => clause558 h h0 h1)
    have v2 : col 13 ≠ 2 := fun h => clause202 h v1
    have v3 : col 46 ≠ 2 := fun h => clause229 v1 h
    have v4 : col 13 = 1 := Classical.byContradiction (fun h => clause559 h v2 h1)
    have v5 : col 49 ≠ 1 := fun h => clause213 v4 h
    have v6 : col 49 = 2 := Classical.byContradiction (fun h => clause50 v0 v5 h)
    have v7 : col 1 ≠ 2 := fun h => clause73 h v6
    have v8 : col 25 ≠ 2 := fun h => clause560 h v7 h1
    have v9 : col 20 ≠ 0 := fun h => clause561 h v8 v3 h0
    have v10 : col 20 = 2 := Classical.byContradiction (fun h => clause21 v9 h1 h)
    have v11 : col 44 ≠ 2 := fun h => clause271 v10 h
    have v12 : col 43 = 0 := Classical.byContradiction (fun h => clause481 v10 h v1 v8)
    have v13 : col 4 ≠ 0 := fun h => clause101 h v12
    have v14 : col 46 ≠ 0 := fun h => clause374 v12 h
    have v15 : col 4 = 1 := Classical.byContradiction (fun h => clause5 v13 h h0)
    have v16 : col 46 = 1 := Classical.byContradiction (fun h => clause47 v14 h v3)
    have v17 : col 2 ≠ 1 := fun h => clause75 h v15
    have v18 : col 43 ≠ 1 := fun h => clause102 v15 h
    have v19 : col 44 ≠ 1 := fun h => clause378 h v16
    have v20 : col 14 = 0 := Classical.byContradiction (fun h => clause555 v9 v4 v18 v17 v14 h v8 h1)
    have v21 : col 44 = 0 := Classical.byContradiction (fun h => clause45 h v19 v11)
    exact clause224 v20 v21
  have clause563 : col 40 ≠ 0 → col 7 ≠ 1 → col 10 ≠ 0 → col 11 ≠ 0 → col 36 ≠ 2 → col 13 = 1 → col 38 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 12 ≠ 0 := fun h => clause502 h
    have v1 : col 18 ≠ 1 := fun h => clause398 h
    have v2 : col 29 ≠ 1 := fun h => clause204 h5 h
    have v3 : col 12 ≠ 1 := fun h => clause550 h h4 v2
    have v4 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v0 v3 h)
    have v5 : col 18 ≠ 2 := fun h => clause184 v4 h
    have v6 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v1 v5)
    have v7 : col 48 ≠ 0 := fun h => clause248 v6 h
    have v8 : col 34 ≠ 1 := fun h => clause210 h5 h
    have v9 : col 36 ≠ 1 := fun h => clause551 h h0 h1 h2 h3
    have v10 : col 47 = 0 := Classical.byContradiction (fun h => clause552 h0 h h1 h2 h3 h4 v2)
    have v11 : col 36 = 0 := Classical.byContradiction (fun h => clause37 h v9 h4)
    have v12 : col 6 ≠ 0 := fun h => clause122 h v10
    have v13 : col 16 ≠ 0 := fun h => clause230 h v11
    have v14 : col 34 ≠ 0 := fun h => clause347 h v11
    have v15 : col 39 = 1 := Classical.byContradiction (fun h => clause530 v11 v7 h h0 v2 v9)
    have v16 : col 34 = 2 := Classical.byContradiction (fun h => clause35 v14 v8 h)
    have v17 : col 40 ≠ 1 := fun h => clause363 v15 h
    have v18 : col 10 = 2 := Classical.byContradiction (fun h => clause435 v15 h0 h h6)
    have v19 : col 7 ≠ 2 := fun h => clause136 h v16
    have v20 : col 40 = 2 := Classical.byContradiction (fun h => clause41 h0 v17 h)
    have v21 : col 6 ≠ 2 := fun h => clause115 h v18
    have v22 : col 7 = 0 := Classical.byContradiction (fun h => clause8 h h1 v19)
    have v23 : col 8 ≠ 2 := fun h => clause148 h v20
    have v24 : col 6 = 1 := Classical.byContradiction (fun h => clause7 v12 h v21)
    have v25 : col 8 ≠ 0 := fun h => clause125 v22 h
    have v26 : col 8 = 1 := Classical.byContradiction (fun h => clause9 v25 h v23)
    have v27 : col 16 ≠ 1 := fun h => clause117 v24 h
    have v28 : col 11 ≠ 1 := fun h => clause141 v26 h
    have v29 : col 16 = 2 := Classical.byContradiction (fun h => clause17 v13 v27 h)
    have v30 : col 11 = 2 := Classical.byContradiction (fun h => clause12 h3 v28 h)
    exact clause172 v30 v29
  have clause564 : col 40 = 0 → col 29 ≠ 1 → col 38 ≠ 1 → False := by
    intro h0 h1 h2
    have v0 : col 38 ≠ 0 := fun h => clause356 h h0
    have v1 : col 36 = 1 := Classical.byContradiction (fun h => clause525 h2 h0 h1 h)
    have v2 : col 38 = 2 := Classical.byContradiction (fun h => clause39 v0 h2 h)
    have v3 : col 10 = 2 := Classical.byContradiction (fun h => clause451 v1 h2 h)
    exact clause166 v3 v2
  have clause565 : col 36 ≠ 2 → col 46 ≠ 0 → col 14 ≠ 0 → col 13 = 1 → col 25 ≠ 2 → col 38 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 12 ≠ 0 := fun h => clause502 h
    have v1 : col 33 ≠ 1 := fun h => clause544 h
    have v2 : col 29 ≠ 1 := fun h => clause204 h3 h
    have v3 : col 40 ≠ 0 := fun h => clause564 h v2 h5
    have v4 : col 12 ≠ 1 := fun h => clause550 h h0 v2
    have v5 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v0 v4 h)
    have v6 : col 21 ≠ 2 := fun h => clause187 v5 h
    have v7 : col 46 ≠ 2 := fun h => clause196 v5 h
    have v8 : col 46 = 1 := Classical.byContradiction (fun h => clause47 h1 h v7)
    have v9 : col 25 ≠ 1 := fun h => clause312 h v8
    have v10 : col 43 ≠ 1 := fun h => clause375 h v8
    have v11 : col 25 = 0 := Classical.byContradiction (fun h => clause26 h v9 h4)
    have v12 : col 10 ≠ 0 := fun h => clause158 h v11
    have v13 : col 20 ≠ 0 := fun h => clause260 h v11
    have v14 : col 21 ≠ 0 := fun h => clause272 h v11
    have v15 : col 26 ≠ 2 := fun h => clause488 h v13 h3
    have v16 : col 21 = 1 := Classical.byContradiction (fun h => clause22 v14 h v6)
    have v17 : col 23 ≠ 1 := fun h => clause489 h v15 v10 v1
    have v18 : col 7 ≠ 1 := fun h => clause132 h v16
    have v19 : col 14 ≠ 1 := fun h => clause546 h v17 v15 v13
    have v20 : col 11 = 0 := Classical.byContradiction (fun h => clause563 v3 v18 v12 h h0 h3 h5)
    have v21 : col 14 = 2 := Classical.byContradiction (fun h => clause15 h2 v19 h)
    have v22 : col 29 ≠ 0 := fun h => clause173 v20 h
    have v23 : col 29 ≠ 2 := fun h => clause220 v21 h
    exact clause30 v22 v2 v23
  have clause566 : col 25 ≠ 2 → col 20 ≠ 1 → False := by
    intro h0 h1
    have v0 : col 41 ≠ 0 := fun h => clause392 h
    have v1 : col 4 = 2 := Classical.byContradiction (fun h => clause562 h h1)
    have v2 : col 2 ≠ 2 := fun h => clause76 h v1
    have v3 : col 38 ≠ 1 := fun h => clause515 h v2
    have v4 : col 15 ≠ 2 := fun h => clause94 v1 h
    have v5 : col 13 ≠ 2 := fun h => clause545 h h0 h1
    have v6 : col 13 = 1 := Classical.byContradiction (fun h => clause520 v5 h0 h)
    have v7 : col 15 ≠ 1 := fun h => clause201 v6 h
    have v8 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v7 v4)
    have v9 : col 14 ≠ 0 := fun h => clause215 h v8
    have v10 : col 46 ≠ 0 := fun h => clause227 v8 h
    have v11 : col 36 = 2 := Classical.byContradiction (fun h => clause565 h v10 v9 v6 h0 v3)
    have v12 : col 20 ≠ 2 := fun h => clause268 h v11
    have v13 : col 41 ≠ 2 := fun h => clause352 v11 h
    have v14 : col 20 = 0 := Classical.byContradiction (fun h => clause21 h h1 v12)
    have v15 : col 41 = 1 := Classical.byContradiction (fun h => clause42 v0 h v13)
    have v16 : col 25 ≠ 0 := fun h => clause260 v14 h
    have v17 : col 25 ≠ 1 := fun h => clause309 h v15
    exact clause26 v16 v17 h0
  have clause567 : col 20 ≠ 1 → False := by
    intro h0
    have v0 : col 41 ≠ 0 := fun h => clause392 h
    have v1 : col 49 ≠ 0 := fun h => clause394 h
    have v2 : col 12 ≠ 0 := fun h => clause502 h
    have v3 : col 18 ≠ 1 := fun h => clause398 h
    have v4 : col 4 = 2 := Classical.byContradiction (fun h => clause562 h h0)
    have v5 : col 2 ≠ 2 := fun h => clause76 h v4
    have v6 : col 15 ≠ 2 := fun h => clause94 v4 h
    have v7 : col 43 ≠ 2 := fun h => clause103 v4 h
    have v8 : col 38 ≠ 1 := fun h => clause515 h v5
    have v9 : col 25 = 2 := Classical.byContradiction (fun h => clause566 h h0)
    have v10 : col 10 ≠ 2 := fun h => clause160 h v9
    have v11 : col 20 ≠ 2 := fun h => clause262 h v9
    have v12 : col 41 ≠ 2 := fun h => clause310 v9 h
    have v13 : col 46 ≠ 2 := fun h => clause313 v9 h
    have v14 : col 1 = 2 := Classical.byContradiction (fun h => clause560 v9 h h0)
    have v15 : col 36 ≠ 1 := fun h => clause451 h v8 v10
    have v16 : col 20 = 0 := Classical.byContradiction (fun h => clause21 h h0 v11)
    have v17 : col 41 = 1 := Classical.byContradiction (fun h => clause42 v0 h v12)
    have v18 : col 49 ≠ 2 := fun h => clause73 v14 h
    have v19 : col 36 ≠ 0 := fun h => clause266 v16 h
    have v20 : col 44 ≠ 0 := fun h => clause269 v16 h
    have v21 : col 43 ≠ 1 := fun h => clause369 v17 h
    have v22 : col 49 = 1 := Classical.byContradiction (fun h => clause50 v1 h v18)
    have v23 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v19 v15 h)
    have v24 : col 43 = 0 := Classical.byContradiction (fun h => clause44 h v21 v7)
    have v25 : col 13 ≠ 1 := fun h => clause213 h v22
    have v26 : col 16 ≠ 2 := fun h => clause232 h v23
    have v27 : col 34 ≠ 2 := fun h => clause349 h v23
    have v28 : col 46 ≠ 0 := fun h => clause374 v24 h
    have v29 : col 46 = 1 := Classical.byContradiction (fun h => clause47 v28 h v13)
    have v30 : col 12 ≠ 1 := fun h => clause195 h v29
    have v31 : col 15 ≠ 1 := fun h => clause228 h v29
    have v32 : col 44 ≠ 1 := fun h => clause378 h v29
    have v33 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v2 v30 h)
    have v34 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v31 v6)
    have v35 : col 44 = 2 := Classical.byContradiction (fun h => clause45 v20 v32 h)
    have v36 : col 18 ≠ 2 := fun h => clause184 v33 h
    have v37 : col 14 ≠ 0 := fun h => clause215 h v34
    have v38 : col 14 ≠ 2 := fun h => clause226 h v35
    have v39 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v3 v36)
    have v40 : col 14 = 1 := Classical.byContradiction (fun h => clause15 v37 h v38)
    have v41 : col 48 ≠ 0 := fun h => clause248 v39 h
    have v42 : col 29 ≠ 1 := fun h => clause219 v40 h
    have v43 : col 40 ≠ 0 := fun h => clause564 h v42 v8
    have v44 : col 39 = 1 := Classical.byContradiction (fun h => clause535 v34 v27 v26 v41 h v43 v42 v9 v25)
    exact clause435 v44 v43 v10 v8
  have clause568 : col 1 = 1 → False := by
    intro h0
    have v0 : col 20 = 1 := Classical.byContradiction (fun h => clause567 h)
    exact clause63 h0 v0
  have clause569 : col 25 = 1 → False := by
    intro h0
    have v0 : col 20 = 1 := Classical.byContradiction (fun h => clause567 h)
    exact clause261 v0 h0
  have clause570 : col 26 = 1 → False := by
    intro h0
    have v0 : col 20 = 1 := Classical.byContradiction (fun h => clause567 h)
    exact clause264 v0 h0
  have clause571 : col 36 = 1 → False := by
    intro h0
    have v0 : col 20 = 1 := Classical.byContradiction (fun h => clause567 h)
    exact clause267 v0 h0
  have clause572 : col 44 = 1 → False := by
    intro h0
    have v0 : col 20 = 1 := Classical.byContradiction (fun h => clause567 h)
    exact clause270 v0 h0
  have clause573 : col 46 = 1 → col 14 ≠ 2 → col 15 ≠ 2 → col 25 = 2 → col 36 = 2 → col 13 ≠ 1 → False := by
    intro h0 h1 h2 h3 h4 h5
    have v0 : col 36 ≠ 1 := fun h => clause571 h
    have v1 : col 12 ≠ 0 := fun h => clause502 h
    have v2 : col 18 ≠ 1 := fun h => clause398 h
    have v3 : col 10 ≠ 2 := fun h => clause163 h h4
    have v4 : col 38 ≠ 1 := fun h => clause526 h v3 v0
    have v5 : col 34 ≠ 2 := fun h => clause349 h h4
    have v6 : col 16 ≠ 2 := fun h => clause232 h h4
    have v7 : col 12 ≠ 1 := fun h => clause195 h h0
    have v8 : col 15 ≠ 1 := fun h => clause228 h h0
    have v9 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v1 v7 h)
    have v10 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v8 h2)
    have v11 : col 18 ≠ 2 := fun h => clause184 v9 h
    have v12 : col 14 ≠ 0 := fun h => clause215 h v10
    have v13 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v2 v11)
    have v14 : col 14 = 1 := Classical.byContradiction (fun h => clause15 v12 h h1)
    have v15 : col 48 ≠ 0 := fun h => clause248 v13 h
    have v16 : col 29 ≠ 1 := fun h => clause219 v14 h
    have v17 : col 40 ≠ 0 := fun h => clause564 h v16 v4
    have v18 : col 39 = 1 := Classical.byContradiction (fun h => clause535 v10 v5 v6 v15 h v17 v16 h3 h5)
    exact clause435 v18 v17 v3 v4
  have clause574 : col 46 = 0 → col 13 = 2 → col 43 ≠ 1 → False := by
    intro h0 h1 h2
    have v0 : col 33 ≠ 1 := fun h => clause544 h
    have v1 : col 33 ≠ 2 := fun h => clause208 h1 h
    have v2 : col 33 = 0 := Classical.byContradiction (fun h => clause34 h v0 v1)
    have v3 : col 4 ≠ 0 := fun h => clause98 h v2
    have v4 : col 15 ≠ 2 := fun h => clause202 h1 h
    have v5 : col 15 ≠ 0 := fun h => clause227 h h0
    have v6 : col 43 ≠ 0 := fun h => clause374 h h0
    have v7 : col 15 = 1 := Classical.byContradiction (fun h => clause16 v5 h v4)
    have v8 : col 43 = 2 := Classical.byContradiction (fun h => clause44 v6 h2 h)
    have v9 : col 4 ≠ 1 := fun h => clause93 h v7
    have v10 : col 4 ≠ 2 := fun h => clause103 h v8
    exact clause5 v3 v9 v10
  have clause575 : col 13 = 2 → col 25 = 2 → col 36 = 2 → col 13 ≠ 1 → False := by
    intro h0 h1 h2 h3
    have v0 : col 41 ≠ 0 := fun h => clause392 h
    have v1 : col 33 ≠ 1 := fun h => clause544 h
    have v2 : col 26 ≠ 1 := fun h => clause570 h
    have v3 : col 37 ≠ 0 := fun h => clause391 h
    have v4 : col 44 ≠ 1 := fun h => clause572 h
    have v5 : col 46 ≠ 2 := fun h => clause313 h1 h
    have v6 : col 41 ≠ 2 := fun h => clause352 h2 h
    have v7 : col 41 = 1 := Classical.byContradiction (fun h => clause42 v0 h v6)
    have v8 : col 43 ≠ 1 := fun h => clause369 v7 h
    have v9 : col 15 ≠ 2 := fun h => clause202 h0 h
    have v10 : col 33 ≠ 2 := fun h => clause208 h0 h
    have v11 : col 33 = 0 := Classical.byContradiction (fun h => clause34 h v1 v10)
    have v12 : col 26 ≠ 0 := fun h => clause317 h v11
    have v13 : col 26 = 2 := Classical.byContradiction (fun h => clause27 v12 v2 h)
    have v14 : col 23 ≠ 2 := fun h => clause292 h v13
    have v15 : col 46 ≠ 0 := fun h => clause574 h h0 v8
    have v16 : col 46 = 1 := Classical.byContradiction (fun h => clause47 v15 h v5)
    have v17 : col 14 = 2 := Classical.byContradiction (fun h => clause573 v16 h v9 h1 h2 h3)
    have v18 : col 37 ≠ 2 := fun h => clause223 v17 h
    have v19 : col 44 ≠ 2 := fun h => clause226 v17 h
    have v20 : col 37 = 1 := Classical.byContradiction (fun h => clause38 v3 h v18)
    have v21 : col 44 = 0 := Classical.byContradiction (fun h => clause45 h v4 v19)
    have v22 : col 23 ≠ 1 := fun h => clause294 h v20
    have v23 : col 23 ≠ 0 := fun h => clause296 h v21
    exact clause24 v23 v22 v14
  have clause576 : col 25 = 2 → col 36 = 2 → col 13 ≠ 1 → False := by
    intro h0 h1 h2
    have v0 : col 41 ≠ 0 := fun h => clause392 h
    have v1 : col 26 ≠ 1 := fun h => clause570 h
    have v2 : col 33 ≠ 1 := fun h => clause544 h
    have v3 : col 44 ≠ 1 := fun h => clause572 h
    have v4 : col 41 ≠ 2 := fun h => clause352 h1 h
    have v5 : col 41 = 1 := Classical.byContradiction (fun h => clause42 v0 h v4)
    have v6 : col 43 ≠ 1 := fun h => clause369 v5 h
    have v7 : col 46 ≠ 2 := fun h => clause313 h0 h
    have v8 : col 13 ≠ 2 := fun h => clause575 h h0 h1 h2
    have v9 : col 13 = 0 := Classical.byContradiction (fun h => clause14 h h2 v8)
    have v10 : col 15 ≠ 0 := fun h => clause200 v9 h
    have v11 : col 33 ≠ 0 := fun h => clause206 v9 h
    have v12 : col 33 = 2 := Classical.byContradiction (fun h => clause34 v11 v2 h)
    have v13 : col 26 ≠ 2 := fun h => clause319 h v12
    have v14 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h v1 v13)
    have v15 : col 23 ≠ 1 := fun h => clause489 h v13 v6 v2
    have v16 : col 23 ≠ 0 := fun h => clause290 h v14
    have v17 : col 23 = 2 := Classical.byContradiction (fun h => clause24 v16 v15 h)
    have v18 : col 44 ≠ 2 := fun h => clause298 v17 h
    have v19 : col 14 = 2 := Classical.byContradiction (fun h => clause484 v17 v3 h)
    have v20 : col 44 = 0 := Classical.byContradiction (fun h => clause45 h v3 v18)
    have v21 : col 15 ≠ 2 := fun h => clause217 v19 h
    have v22 : col 46 ≠ 0 := fun h => clause377 v20 h
    have v23 : col 15 = 1 := Classical.byContradiction (fun h => clause16 v10 h v21)
    have v24 : col 46 = 1 := Classical.byContradiction (fun h => clause47 v22 h v7)
    exact clause228 v23 v24
  have clause577 : col 14 = 2 → col 23 ≠ 2 → False := by
    intro h0 h1
    have v0 : col 37 ≠ 0 := fun h => clause391 h
    have v1 : col 44 ≠ 1 := fun h => clause572 h
    have v2 : col 37 ≠ 2 := fun h => clause223 h0 h
    have v3 : col 44 ≠ 2 := fun h => clause226 h0 h
    have v4 : col 37 = 1 := Classical.byContradiction (fun h => clause38 v0 h v2)
    have v5 : col 44 = 0 := Classical.byContradiction (fun h => clause45 h v1 v3)
    have v6 : col 23 ≠ 1 := fun h => clause294 h v4
    have v7 : col 23 ≠ 0 := fun h => clause296 h v5
    exact clause24 v7 v6 h1
  have clause578 : col 36 = 2 → col 13 ≠ 1 → False := by
    intro h0 h1
    have v0 : col 25 ≠ 1 := fun h => clause569 h
    have v1 : col 33 ≠ 1 := fun h => clause544 h
    have v2 : col 1 ≠ 1 := fun h => clause568 h
    have v3 : col 26 ≠ 1 := fun h => clause570 h
    have v4 : col 36 ≠ 1 := fun h => clause571 h
    have v5 : col 18 ≠ 1 := fun h => clause398 h
    have v6 : col 10 ≠ 2 := fun h => clause163 h h0
    have v7 : col 16 ≠ 2 := fun h => clause232 h h0
    have v8 : col 34 ≠ 2 := fun h => clause349 h h0
    have v9 : col 38 ≠ 1 := fun h => clause526 h v6 v4
    have v10 : col 25 ≠ 2 := fun h => clause576 h h0 h1
    have v11 : col 13 = 2 := Classical.byContradiction (fun h => clause520 h v10 h1)
    have v12 : col 20 ≠ 0 := fun h => clause471 h v2 v10
    have v13 : col 25 = 0 := Classical.byContradiction (fun h => clause26 h v0 v10)
    have v14 : col 15 ≠ 2 := fun h => clause202 v11 h
    have v15 : col 29 ≠ 2 := fun h => clause205 v11 h
    have v16 : col 33 ≠ 2 := fun h => clause208 v11 h
    have v17 : col 10 ≠ 0 := fun h => clause158 h v13
    have v18 : col 33 = 0 := Classical.byContradiction (fun h => clause34 h v1 v16)
    have v19 : col 10 = 1 := Classical.byContradiction (fun h => clause11 v17 h v6)
    have v20 : col 1 ≠ 0 := fun h => clause65 h v18
    have v21 : col 26 ≠ 0 := fun h => clause317 h v18
    have v22 : col 39 ≠ 1 := fun h => clause168 v19 h
    have v23 : col 1 = 2 := Classical.byContradiction (fun h => clause2 v20 v2 h)
    have v24 : col 26 = 2 := Classical.byContradiction (fun h => clause27 v21 v3 h)
    have v25 : col 47 ≠ 2 := fun h => clause70 v23 h
    have v26 : col 23 ≠ 2 := fun h => clause292 h v24
    have v27 : col 32 ≠ 2 := fun h => clause316 v24 h
    have v28 : col 15 ≠ 1 := fun h => clause472 v27 v3 v12 h v10
    have v29 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v28 v14)
    have v30 : col 14 ≠ 0 := fun h => clause215 h v29
    have v31 : col 14 ≠ 2 := fun h => clause577 h v26
    have v32 : col 14 = 1 := Classical.byContradiction (fun h => clause15 v30 h v31)
    have v33 : col 29 ≠ 1 := fun h => clause219 v32 h
    have v34 : col 40 ≠ 0 := fun h => clause564 h v33 v9
    have v35 : col 29 = 0 := Classical.byContradiction (fun h => clause30 h v33 v15)
    have v36 : col 11 ≠ 0 := fun h => clause173 h v35
    have v37 : col 18 ≠ 2 := fun h => clause516 h v9 v33 v4
    have v38 : col 48 = 0 := Classical.byContradiction (fun h => clause534 v25 v36 v8 v7 h v22 v34)
    have v39 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v5 v37)
    exact clause248 v39 v38
  have clause579 : col 38 ≠ 1 → col 48 ≠ 0 → col 11 ≠ 0 → col 29 ≠ 1 → col 34 ≠ 2 → col 47 ≠ 2 → col 36 = 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have v0 : col 36 ≠ 1 := fun h => clause571 h
    have v1 : col 40 ≠ 0 := fun h => clause564 h h3 h0
    have v2 : col 39 = 1 := Classical.byContradiction (fun h => clause530 h6 h1 h v1 h3 v0)
    have v3 : col 10 ≠ 2 := fun h => clause507 h v1 h1 h5 h2 h4 v0
    exact clause435 v2 v1 v3 h0
  have clause580 : col 29 ≠ 1 → col 34 ≠ 2 → col 29 ≠ 2 → col 47 ≠ 2 → col 36 ≠ 2 → False := by
    intro h0 h1 h2 h3 h4
    have v0 : col 12 ≠ 0 := fun h => clause502 h
    have v1 : col 18 ≠ 1 := fun h => clause398 h
    have v2 : col 36 ≠ 1 := fun h => clause571 h
    have v3 : col 36 = 0 := Classical.byContradiction (fun h => clause37 h v2 h4)
    have v4 : col 16 ≠ 0 := fun h => clause230 h v3
    have v5 : col 29 = 0 := Classical.byContradiction (fun h => clause30 h h0 h2)
    have v6 : col 12 ≠ 1 := fun h => clause550 h h4 h0
    have v7 : col 11 ≠ 0 := fun h => clause173 h v5
    have v8 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v0 v6 h)
    have v9 : col 18 ≠ 2 := fun h => clause184 v8 h
    have v10 : col 31 ≠ 2 := fun h => clause190 v8 h
    have v11 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v1 v9)
    have v12 : col 48 ≠ 0 := fun h => clause248 v11 h
    have v13 : col 38 = 1 := Classical.byContradiction (fun h => clause579 h v12 v7 h0 h1 h3 v3)
    have v14 : col 10 = 2 := Classical.byContradiction (fun h => clause526 v13 h v2)
    have v15 : col 6 ≠ 2 := fun h => clause115 h v14
    have v16 : col 39 ≠ 2 := fun h => clause169 v14 h
    have v17 : col 40 = 0 := Classical.byContradiction (fun h => clause507 v14 h v12 h3 v7 h1 v2)
    have v18 : col 31 ≠ 0 := fun h => clause344 h v17
    have v19 : col 39 ≠ 0 := fun h => clause362 h v17
    have v20 : col 31 = 1 := Classical.byContradiction (fun h => clause32 v18 h v10)
    have v21 : col 39 = 1 := Classical.byContradiction (fun h => clause40 v19 h v16)
    have v22 : col 11 ≠ 1 := fun h => clause177 h v20
    have v23 : col 47 ≠ 1 := fun h => clause366 v21 h
    have v24 : col 11 = 2 := Classical.byContradiction (fun h => clause12 v7 v22 h)
    have v25 : col 47 = 0 := Classical.byContradiction (fun h => clause48 h v23 h3)
    have v26 : col 16 ≠ 2 := fun h => clause172 v24 h
    have v27 : col 6 ≠ 0 := fun h => clause122 h v25
    have v28 : col 16 = 1 := Classical.byContradiction (fun h => clause17 v4 h v26)
    have v29 : col 6 = 1 := Classical.byContradiction (fun h => clause7 v27 h v15)
    exact clause117 v29 v28
  have clause581 : col 33 = 0 → col 14 ≠ 2 → col 13 ≠ 1 → False := by
    intro h0 h1 h2
    have v0 : col 36 ≠ 1 := fun h => clause571 h
    have v1 : col 1 ≠ 1 := fun h => clause568 h
    have v2 : col 44 ≠ 1 := fun h => clause572 h
    have v3 : col 26 ≠ 1 := fun h => clause570 h
    have v4 : col 41 ≠ 0 := fun h => clause392 h
    have v5 : col 23 ≠ 2 := fun h => clause484 h v2 h1
    have v6 : col 32 ≠ 2 := fun h => clause531 h v5 v3
    have v7 : col 36 ≠ 2 := fun h => clause578 h h2
    have v8 : col 36 = 0 := Classical.byContradiction (fun h => clause37 h v0 v7)
    have v9 : col 20 ≠ 0 := fun h => clause266 h v8
    have v10 : col 1 ≠ 0 := fun h => clause65 h h0
    have v11 : col 13 ≠ 0 := fun h => clause206 h h0
    have v12 : col 1 = 2 := Classical.byContradiction (fun h => clause2 v10 v1 h)
    have v13 : col 13 = 2 := Classical.byContradiction (fun h => clause14 v11 h2 h)
    have v14 : col 47 ≠ 2 := fun h => clause70 v12 h
    have v15 : col 15 ≠ 2 := fun h => clause202 v13 h
    have v16 : col 29 ≠ 2 := fun h => clause205 v13 h
    have v17 : col 34 ≠ 2 := fun h => clause211 v13 h
    have v18 : col 29 = 1 := Classical.byContradiction (fun h => clause580 h v17 v16 v14 v7)
    have v19 : col 14 ≠ 1 := fun h => clause219 h v18
    have v20 : col 14 = 0 := Classical.byContradiction (fun h => clause15 h v19 h1)
    have v21 : col 15 ≠ 0 := fun h => clause215 v20 h
    have v22 : col 44 ≠ 0 := fun h => clause224 v20 h
    have v23 : col 15 = 1 := Classical.byContradiction (fun h => clause16 v21 h v15)
    have v24 : col 44 = 2 := Classical.byContradiction (fun h => clause45 v22 v2 h)
    have v25 : col 46 ≠ 1 := fun h => clause228 v23 h
    have v26 : col 25 = 2 := Classical.byContradiction (fun h => clause472 v6 v3 v9 v23 h)
    have v27 : col 46 ≠ 2 := fun h => clause379 v24 h
    have v28 : col 41 ≠ 2 := fun h => clause310 v26 h
    have v29 : col 46 = 0 := Classical.byContradiction (fun h => clause47 h v25 v27)
    have v30 : col 41 = 1 := Classical.byContradiction (fun h => clause42 v4 h v28)
    have v31 : col 43 = 1 := Classical.byContradiction (fun h => clause574 v29 v13 h)
    exact clause369 v30 v31
  have clause582 : col 14 ≠ 2 → col 13 ≠ 1 → False := by
    intro h0 h1
    have v0 : col 44 ≠ 1 := fun h => clause572 h
    have v1 : col 26 ≠ 1 := fun h => clause570 h
    have v2 : col 33 ≠ 1 := fun h => clause544 h
    have v3 : col 41 ≠ 0 := fun h => clause392 h
    have v4 : col 23 ≠ 2 := fun h => clause484 h v0 h0
    have v5 : col 32 ≠ 2 := fun h => clause531 h v4 v1
    have v6 : col 33 ≠ 0 := fun h => clause581 h h0 h1
    have v7 : col 33 = 2 := Classical.byContradiction (fun h => clause34 v6 v2 h)
    have v8 : col 13 ≠ 2 := fun h => clause208 h v7
    have v9 : col 26 ≠ 2 := fun h => clause319 h v7
    have v10 : col 25 = 2 := Classical.byContradiction (fun h => clause520 v8 h h1)
    have v11 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h v1 v9)
    have v12 : col 41 ≠ 2 := fun h => clause310 v10 h
    have v13 : col 43 = 1 := Classical.byContradiction (fun h => clause487 v11 v5 h v2)
    have v14 : col 41 = 1 := Classical.byContradiction (fun h => clause42 v3 h v12)
    exact clause369 v14 v13
  have clause583 : col 13 ≠ 1 → False := by
    intro h0
    have v0 : col 44 ≠ 1 := fun h => clause572 h
    have v1 : col 26 ≠ 1 := fun h => clause570 h
    have v2 : col 33 ≠ 1 := fun h => clause544 h
    have v3 : col 14 = 2 := Classical.byContradiction (fun h => clause582 h h0)
    have v4 : col 15 ≠ 2 := fun h => clause217 v3 h
    have v5 : col 44 ≠ 2 := fun h => clause226 v3 h
    have v6 : col 23 = 2 := Classical.byContradiction (fun h => clause577 v3 h)
    have v7 : col 44 = 0 := Classical.byContradiction (fun h => clause45 h v0 v5)
    have v8 : col 26 ≠ 2 := fun h => clause292 v6 h
    have v9 : col 46 ≠ 0 := fun h => clause377 v7 h
    have v10 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h v1 v8)
    have v11 : col 33 ≠ 0 := fun h => clause317 v10 h
    have v12 : col 33 = 2 := Classical.byContradiction (fun h => clause34 v11 v2 h)
    have v13 : col 13 ≠ 2 := fun h => clause208 h v12
    have v14 : col 13 = 0 := Classical.byContradiction (fun h => clause14 h h0 v13)
    have v15 : col 25 = 2 := Classical.byContradiction (fun h => clause520 v13 h h0)
    have v16 : col 15 ≠ 0 := fun h => clause200 v14 h
    have v17 : col 46 ≠ 2 := fun h => clause313 v15 h
    have v18 : col 15 = 1 := Classical.byContradiction (fun h => clause16 v16 h v4)
    have v19 : col 46 = 1 := Classical.byContradiction (fun h => clause47 v9 h v17)
    exact clause228 v18 v19
  have clause584 : col 15 = 1 → False := by
    intro h0
    have v0 : col 13 = 1 := Classical.byContradiction (fun h => clause583 h)
    exact clause201 v0 h0
  have clause585 : col 29 = 1 → False := by
    intro h0
    have v0 : col 13 = 1 := Classical.byContradiction (fun h => clause583 h)
    exact clause204 v0 h0
  have clause587 : col 49 = 1 → False := by
    intro h0
    have v0 : col 13 = 1 := Classical.byContradiction (fun h => clause583 h)
    exact clause213 v0 h0
  have clause588 : col 49 ≠ 2 → False := by
    intro h0
    have v0 : col 49 ≠ 1 := fun h => clause587 h
    have v1 : col 49 ≠ 0 := fun h => clause394 h
    exact clause50 v1 v0 h0
  have clause589 : col 1 = 2 → False := by
    intro h0
    have v0 : col 49 = 2 := Classical.byContradiction (fun h => clause588 h)
    exact clause73 h0 v0
  have clause592 : col 1 ≠ 0 → False := by
    intro h0
    have v0 : col 1 ≠ 2 := fun h => clause589 h
    have v1 : col 1 ≠ 1 := fun h => clause568 h
    exact clause2 h0 v1 v0
  have clause593 : col 20 = 0 → False := by
    intro h0
    have v0 : col 1 = 0 := Classical.byContradiction (fun h => clause592 h)
    exact clause62 v0 h0
  have clause594 : col 33 = 0 → False := by
    intro h0
    have v0 : col 1 = 0 := Classical.byContradiction (fun h => clause592 h)
    exact clause65 v0 h0
  have clause595 : col 47 = 0 → False := by
    intro h0
    have v0 : col 1 = 0 := Classical.byContradiction (fun h => clause592 h)
    exact clause68 v0 h0
  have clause596 : col 26 = 2 → False := by
    intro h0
    have v0 : col 20 ≠ 0 := fun h => clause593 h
    have v1 : col 13 = 1 := Classical.byContradiction (fun h => clause583 h)
    exact clause488 h0 v0 v1
  have clause597 : col 33 ≠ 2 → False := by
    intro h0
    have v0 : col 33 ≠ 0 := fun h => clause594 h
    have v1 : col 33 ≠ 1 := fun h => clause544 h
    exact clause34 v0 v1 h0
  have clause598 : col 26 ≠ 0 → False := by
    intro h0
    have v0 : col 26 ≠ 2 := fun h => clause596 h
    have v1 : col 26 ≠ 1 := fun h => clause570 h
    exact clause27 h0 v1 v0
  have clause600 : col 4 = 2 → False := by
    intro h0
    have v0 : col 33 = 2 := Classical.byContradiction (fun h => clause597 h)
    exact clause100 h0 v0
  have clause602 : col 25 = 2 → col 14 = 2 → False := by
    intro h0 h1
    have v0 : col 15 ≠ 1 := fun h => clause584 h
    have v1 : col 4 ≠ 2 := fun h => clause600 h
    have v2 : col 18 ≠ 1 := fun h => clause398 h
    have v3 : col 12 ≠ 0 := fun h => clause502 h
    have v4 : col 29 ≠ 1 := fun h => clause585 h
    have v5 : col 36 ≠ 1 := fun h => clause571 h
    have v6 : col 15 ≠ 2 := fun h => clause217 h1 h
    have v7 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v0 v6)
    have v8 : col 4 ≠ 0 := fun h => clause92 h v7
    have v9 : col 4 = 1 := Classical.byContradiction (fun h => clause5 v8 h v1)
    have v10 : col 2 ≠ 1 := fun h => clause75 h v9
    have v11 : col 29 ≠ 2 := fun h => clause220 h1 h
    have v12 : col 29 = 0 := Classical.byContradiction (fun h => clause30 h v4 v11)
    have v13 : col 11 ≠ 0 := fun h => clause173 h v12
    have v14 : col 46 ≠ 0 := fun h => clause227 v7 h
    have v15 : col 10 ≠ 2 := fun h => clause160 h h0
    have v16 : col 46 ≠ 2 := fun h => clause313 h0 h
    have v17 : col 38 ≠ 1 := fun h => clause526 h v15 v5
    have v18 : col 46 = 1 := Classical.byContradiction (fun h => clause47 v14 h v16)
    have v19 : col 40 ≠ 0 := fun h => clause564 h v4 v17
    have v20 : col 18 ≠ 2 := fun h => clause516 h v17 v4 v5
    have v21 : col 12 ≠ 1 := fun h => clause195 h v18
    have v22 : col 39 ≠ 1 := fun h => clause435 h v19 v15 v17
    have v23 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v2 v20)
    have v24 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v3 v21 h)
    have v25 : col 2 ≠ 0 := fun h => clause77 h v23
    have v26 : col 48 ≠ 0 := fun h => clause248 v23 h
    have v27 : col 42 ≠ 2 := fun h => clause193 v24 h
    have v28 : col 2 = 2 := Classical.byContradiction (fun h => clause3 v25 v10 h)
    have v29 : col 36 ≠ 0 := fun h => clause530 h v26 v22 v19 v4 v5
    have v30 : col 38 ≠ 2 := fun h => clause82 v28 h
    have v31 : col 36 = 2 := Classical.byContradiction (fun h => clause37 v29 v5 h)
    have v32 : col 38 = 0 := Classical.byContradiction (fun h => clause39 h v17 v30)
    have v33 : col 16 ≠ 2 := fun h => clause232 h v31
    have v34 : col 34 ≠ 2 := fun h => clause349 h v31
    have v35 : col 10 ≠ 0 := fun h => clause164 h v32
    have v36 : col 47 = 2 := Classical.byContradiction (fun h => clause534 h v13 v34 v33 v26 v22 v19)
    have v37 : col 10 = 1 := Classical.byContradiction (fun h => clause11 v35 h v15)
    have v38 : col 6 ≠ 2 := fun h => clause124 h v36
    have v39 : col 48 ≠ 2 := fun h => clause385 v36 h
    have v40 : col 6 ≠ 1 := fun h => clause114 h v37
    have v41 : col 48 = 1 := Classical.byContradiction (fun h => clause49 v26 h v39)
    have v42 : col 6 = 0 := Classical.byContradiction (fun h => clause7 h v40 v38)
    have v43 : col 42 ≠ 1 := fun h => clause372 h v41
    have v44 : col 42 ≠ 0 := fun h => clause119 v42 h
    exact clause43 v44 v43 v27
  have clause603 : col 36 = 2 → col 14 = 2 → False := by
    intro h0 h1
    have v0 : col 25 ≠ 1 := fun h => clause569 h
    have v1 : col 36 ≠ 1 := fun h => clause571 h
    have v2 : col 18 ≠ 1 := fun h => clause398 h
    have v3 : col 47 ≠ 0 := fun h => clause595 h
    have v4 : col 29 ≠ 1 := fun h => clause585 h
    have v5 : col 12 ≠ 0 := fun h => clause502 h
    have v6 : col 25 ≠ 2 := fun h => clause602 h h1
    have v7 : col 25 = 0 := Classical.byContradiction (fun h => clause26 h v0 v6)
    have v8 : col 10 ≠ 0 := fun h => clause158 h v7
    have v9 : col 29 ≠ 2 := fun h => clause220 h1 h
    have v10 : col 29 = 0 := Classical.byContradiction (fun h => clause30 h v4 v9)
    have v11 : col 11 ≠ 0 := fun h => clause173 h v10
    have v12 : col 10 ≠ 2 := fun h => clause163 h h0
    have v13 : col 16 ≠ 2 := fun h => clause232 h h0
    have v14 : col 34 ≠ 2 := fun h => clause349 h h0
    have v15 : col 38 ≠ 1 := fun h => clause526 h v12 v1
    have v16 : col 10 = 1 := Classical.byContradiction (fun h => clause11 v8 h v12)
    have v17 : col 40 ≠ 0 := fun h => clause564 h v4 v15
    have v18 : col 18 ≠ 2 := fun h => clause516 h v15 v4 v1
    have v19 : col 6 ≠ 1 := fun h => clause114 h v16
    have v20 : col 39 ≠ 1 := fun h => clause168 v16 h
    have v21 : col 18 = 0 := Classical.byContradiction (fun h => clause19 h v2 v18)
    have v22 : col 48 ≠ 0 := fun h => clause248 v21 h
    have v23 : col 47 = 2 := Classical.byContradiction (fun h => clause534 h v11 v14 v13 v22 v20 v17)
    have v24 : col 6 ≠ 2 := fun h => clause124 h v23
    have v25 : col 48 ≠ 2 := fun h => clause385 v23 h
    have v26 : col 6 = 0 := Classical.byContradiction (fun h => clause7 h v19 v24)
    have v27 : col 48 = 1 := Classical.byContradiction (fun h => clause49 v22 h v25)
    have v28 : col 30 ≠ 0 := fun h => clause407 h v20 v25 v3
    have v29 : col 42 ≠ 0 := fun h => clause119 v26 h
    have v30 : col 42 ≠ 1 := fun h => clause372 h v27
    have v31 : col 12 ≠ 1 := fun h => clause445 v28 v15 v4 h
    have v32 : col 42 = 2 := Classical.byContradiction (fun h => clause43 v29 v30 h)
    have v33 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v5 v31 h)
    exact clause193 v33 v32
  have clause604 : col 14 = 2 → False := by
    intro h0
    have v0 : col 15 ≠ 1 := fun h => clause584 h
    have v1 : col 25 ≠ 1 := fun h => clause569 h
    have v2 : col 29 ≠ 1 := fun h => clause585 h
    have v3 : col 12 ≠ 0 := fun h => clause502 h
    have v4 : col 13 = 1 := Classical.byContradiction (fun h => clause583 h)
    have v5 : col 47 ≠ 0 := fun h => clause595 h
    have v6 : col 15 ≠ 2 := fun h => clause217 h0 h
    have v7 : col 29 ≠ 2 := fun h => clause220 h0 h
    have v8 : col 15 = 0 := Classical.byContradiction (fun h => clause16 h v0 v6)
    have v9 : col 29 = 0 := Classical.byContradiction (fun h => clause30 h v2 v7)
    have v10 : col 14 ≠ 0 := fun h => clause215 h v8
    have v11 : col 46 ≠ 0 := fun h => clause227 v8 h
    have v12 : col 11 ≠ 0 := fun h => clause173 h v9
    have v13 : col 25 ≠ 2 := fun h => clause602 h h0
    have v14 : col 25 = 0 := Classical.byContradiction (fun h => clause26 h v1 v13)
    have v15 : col 10 ≠ 0 := fun h => clause158 h v14
    have v16 : col 21 ≠ 0 := fun h => clause272 h v14
    have v17 : col 36 ≠ 2 := fun h => clause603 h h0
    have v18 : col 12 ≠ 1 := fun h => clause550 h v17 v2
    have v19 : col 38 = 1 := Classical.byContradiction (fun h => clause565 v17 v11 v10 v4 v13 h)
    have v20 : col 12 = 2 := Classical.byContradiction (fun h => clause13 v3 v18 h)
    have v21 : col 2 = 2 := Classical.byContradiction (fun h => clause515 v19 h)
    have v22 : col 21 ≠ 2 := fun h => clause187 v20 h
    have v23 : col 38 ≠ 2 := fun h => clause82 v21 h
    have v24 : col 21 = 1 := Classical.byContradiction (fun h => clause22 v16 h v22)
    have v25 : col 7 = 1 := Classical.byContradiction (fun h => clause553 v5 h v15 v23 v12 v17 v4)
    exact clause132 v25 v24
  have clause605 : col 23 = 2 → False := by
    intro h0
    have v0 : col 14 ≠ 2 := fun h => clause604 h
    have v1 : col 44 ≠ 1 := fun h => clause572 h
    exact clause484 h0 v1 v0
  have clause606 : col 32 = 2 → False := by
    intro h0
    have v0 : col 23 ≠ 2 := fun h => clause605 h
    have v1 : col 26 ≠ 1 := fun h => clause570 h
    exact clause531 h0 v0 v1
  have clause608 : col 43 ≠ 1 → False := by
    intro h0
    have v0 : col 32 ≠ 2 := fun h => clause606 h
    have v1 : col 26 = 0 := Classical.byContradiction (fun h => clause598 h)
    have v2 : col 33 ≠ 1 := fun h => clause544 h
    exact clause487 v1 v0 h0 v2
  have clause612 : col 4 = 1 → False := by
    intro h0
    have v0 : col 43 = 1 := Classical.byContradiction (fun h => clause608 h)
    exact clause102 h0 v0
  have clause614 : col 41 = 1 → False := by
    intro h0
    have v0 : col 43 = 1 := Classical.byContradiction (fun h => clause608 h)
    exact clause369 h0 v0
  have clause615 : col 46 = 1 → False := by
    intro h0
    have v0 : col 43 = 1 := Classical.byContradiction (fun h => clause608 h)
    exact clause375 v0 h0
  have clause618 : col 4 ≠ 0 → False := by
    intro h0
    have v0 : col 4 ≠ 1 := fun h => clause612 h
    have v1 : col 4 ≠ 2 := fun h => clause600 h
    exact clause5 h0 v0 v1
  have clause620 : col 41 ≠ 2 → False := by
    intro h0
    have v0 : col 41 ≠ 1 := fun h => clause614 h
    have v1 : col 41 ≠ 0 := fun h => clause392 h
    exact clause42 v1 v0 h0
  have clause622 : col 15 = 0 → False := by
    intro h0
    have v0 : col 4 = 0 := Classical.byContradiction (fun h => clause618 h)
    exact clause92 v0 h0
  have clause625 : col 25 = 2 → False := by
    intro h0
    have v0 : col 41 = 2 := Classical.byContradiction (fun h => clause620 h)
    exact clause310 h0 v0
  have clause627 : col 15 ≠ 2 → False := by
    intro h0
    have v0 : col 15 ≠ 0 := fun h => clause622 h
    have v1 : col 15 ≠ 1 := fun h => clause584 h
    exact clause16 v0 v1 h0
  have clause629 : col 25 ≠ 0 → False := by
    intro h0
    have v0 : col 25 ≠ 2 := fun h => clause625 h
    have v1 : col 25 ≠ 1 := fun h => clause569 h
    exact clause26 h0 v1 v0
  have clause633 : col 46 = 2 → False := by
    intro h0
    have v0 : col 15 = 2 := Classical.byContradiction (fun h => clause627 h)
    exact clause229 v0 h0
  have clause636 : col 46 = 0 → False := by
    intro h0
    have v0 : col 25 = 0 := Classical.byContradiction (fun h => clause629 h)
    exact clause311 v0 h0
  have v0 : col 46 ≠ 2 := fun h => clause633 h
  have v1 : col 46 ≠ 0 := fun h => clause636 h
  have v2 : col 46 ≠ 1 := fun h => clause615 h
  exact clause47 v1 v2 v0
