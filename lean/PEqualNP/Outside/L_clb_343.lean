import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_343 : (((Finset.univ : Finset (Equiv.Perm (Fin 4))).image (fun σ => (Finset.univ : Finset (Fin 4)).image (fun i => ({σ i, σ (i + 1)} : Finset (Fin 4))))).card = 3) := by
  decide +kernel
