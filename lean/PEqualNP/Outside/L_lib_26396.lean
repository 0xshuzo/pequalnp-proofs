import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26396

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
theorem key : ∀ c0 : Fin 3, ∀ c1 : Fin 3, c0 ≠ c1 → ∀ c2 : Fin 3, c0 ≠ c2 →
    ∀ c3 : Fin 3, c0 ≠ c3 → ∀ c4 : Fin 3, c0 ≠ c4 → ∀ c5 : Fin 3, c0 ≠ c5 →
    ∀ c6 : Fin 3, c1 ≠ c6 → c5 ≠ c6 → ∀ c7 : Fin 3, c1 ≠ c7 →
    ∀ c8 : Fin 3, c1 ≠ c8 → c2 ≠ c8 → ∀ c9 : Fin 3, c2 ≠ c9 → c3 ≠ c9 →
    ∀ c10 : Fin 3, c3 ≠ c10 → c6 ≠ c10 → c7 ≠ c10 →
    ∀ c11 : Fin 3, c3 ≠ c11 → c4 ≠ c11 → c7 ≠ c11 →
    ∀ c12 : Fin 3, c4 ≠ c12 → c5 ≠ c12 →
    ∀ c13 : Fin 3, c5 ≠ c13 → c9 ≠ c13 → c10 ≠ c13 →
    ∀ c14 : Fin 3, c7 ≠ c14 → c8 ≠ c14 → c9 ≠ c14 →
    ∀ c15 : Fin 3, c11 ≠ c15 → c12 ≠ c15 → c13 ≠ c15 → c14 ≠ c15 → False := by
  decide

end PEqualNP.Outside.L_lib_26396

open PEqualNP.Outside.L_lib_26396 in

theorem PEqualNP.Outside.L_lib_26396 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 9), (3, 10), (3, 11), (4, 11), (4, 12), (5, 6), (5, 12), (5, 13), (6, 10), (7, 10), (7, 11), (7, 14), (8, 14), (9, 13), (9, 14), (10, 13), (11, 15), (12, 15), (13, 15), (14, 15)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  rintro ⟨col, h⟩
  subst hE
  simp only [List.mem_cons, forall_eq_or_imp, forall_eq, List.not_mem_nil, or_false, false_implies, and_true] at h
  obtain ⟨h01, h02, h03, h04, h05, h16, h17, h18, h28, h29, h39, h310, h311, h411, h412, h56, h512, h513, h610, h710, h711, h714, h814, h913, h914, h1013, h1115, h1215, h1315, h1415⟩ := h
  exact key (col 0) (col 1) h01 (col 2) h02 (col 3) h03 (col 4) h04 (col 5) h05 (col 6) h16 h56
    (col 7) h17 (col 8) h18 h28 (col 9) h29 h39 (col 10) h310 h610 h710 (col 11) h311 h411 h711
    (col 12) h412 h512 (col 13) h513 h913 h1013 (col 14) h714 h814 h914 (col 15) h1115 h1215 h1315 h1415
