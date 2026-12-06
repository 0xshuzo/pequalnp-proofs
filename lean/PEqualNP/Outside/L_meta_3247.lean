import Mathlib.Tactic.FinCases
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_3247_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
def witness : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[14,3]⟩,⟨.and,[15,7]⟩,⟨.or,[6,0]⟩,⟨.or,[17,2]⟩,⟨.and,[18,8]⟩,⟨.or,[5,6]⟩,⟨.or,[20,1]⟩,⟨.and,[21,9]⟩,⟨.or,[4,5]⟩,⟨.or,[23,0]⟩,⟨.and,[24,10]⟩,⟨.or,[3,4]⟩,⟨.or,[26,6]⟩,⟨.and,[27,11]⟩,⟨.or,[2,3]⟩,⟨.or,[29,5]⟩,⟨.and,[30,12]⟩,⟨.or,[1,2]⟩,⟨.or,[32,4]⟩,⟨.and,[33,13]⟩,⟨.or,[16,19]⟩,⟨.or,[35,22]⟩,⟨.or,[36,25]⟩,⟨.or,[37,28]⟩,⟨.or,[38,31]⟩,⟨.or,[39,34]⟩],40⟩
def step (ws : List Bool) (g : Gate) := ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]
def gs0 : List Gate := []
theorem calc0 (x : Fin 14 → Bool) : gs0.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13] := by rfl
def val0 (x : Fin 14 → Bool) := (x 0 || (x 1 || false))
def gs1 : List Gate := gs0 ++ [⟨.or,[0,1]⟩]
theorem calc1 (x : Fin 14 → Bool) : gs1.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x] := by
  rw [gs1, List.foldl_append, calc0]
  rfl
def val1 (x : Fin 14 → Bool) := (val0 x || (x 3 || false))
def gs2 : List Gate := gs1 ++ [⟨.or,[14,3]⟩]
theorem calc2 (x : Fin 14 → Bool) : gs2.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x] := by
  rw [gs2, List.foldl_append, calc1]
  rfl
def val2 (x : Fin 14 → Bool) := (val1 x && (x 7 && true))
def gs3 : List Gate := gs2 ++ [⟨.and,[15,7]⟩]
theorem calc3 (x : Fin 14 → Bool) : gs3.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x] := by
  rw [gs3, List.foldl_append, calc2]
  rfl
def val3 (x : Fin 14 → Bool) := (x 6 || (x 0 || false))
def gs4 : List Gate := gs3 ++ [⟨.or,[6,0]⟩]
theorem calc4 (x : Fin 14 → Bool) : gs4.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x] := by
  rw [gs4, List.foldl_append, calc3]
  rfl
def val4 (x : Fin 14 → Bool) := (val3 x || (x 2 || false))
def gs5 : List Gate := gs4 ++ [⟨.or,[17,2]⟩]
theorem calc5 (x : Fin 14 → Bool) : gs5.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x] := by
  rw [gs5, List.foldl_append, calc4]
  rfl
def val5 (x : Fin 14 → Bool) := (val4 x && (x 8 && true))
def gs6 : List Gate := gs5 ++ [⟨.and,[18,8]⟩]
theorem calc6 (x : Fin 14 → Bool) : gs6.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x] := by
  rw [gs6, List.foldl_append, calc5]
  rfl
def val6 (x : Fin 14 → Bool) := (x 5 || (x 6 || false))
def gs7 : List Gate := gs6 ++ [⟨.or,[5,6]⟩]
theorem calc7 (x : Fin 14 → Bool) : gs7.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x] := by
  rw [gs7, List.foldl_append, calc6]
  rfl
def val7 (x : Fin 14 → Bool) := (val6 x || (x 1 || false))
def gs8 : List Gate := gs7 ++ [⟨.or,[20,1]⟩]
theorem calc8 (x : Fin 14 → Bool) : gs8.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x] := by
  rw [gs8, List.foldl_append, calc7]
  rfl
def val8 (x : Fin 14 → Bool) := (val7 x && (x 9 && true))
def gs9 : List Gate := gs8 ++ [⟨.and,[21,9]⟩]
theorem calc9 (x : Fin 14 → Bool) : gs9.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x] := by
  rw [gs9, List.foldl_append, calc8]
  rfl
def val9 (x : Fin 14 → Bool) := (x 4 || (x 5 || false))
def gs10 : List Gate := gs9 ++ [⟨.or,[4,5]⟩]
theorem calc10 (x : Fin 14 → Bool) : gs10.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x] := by
  rw [gs10, List.foldl_append, calc9]
  rfl
def val10 (x : Fin 14 → Bool) := (val9 x || (x 0 || false))
def gs11 : List Gate := gs10 ++ [⟨.or,[23,0]⟩]
theorem calc11 (x : Fin 14 → Bool) : gs11.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x] := by
  rw [gs11, List.foldl_append, calc10]
  rfl
def val11 (x : Fin 14 → Bool) := (val10 x && (x 10 && true))
def gs12 : List Gate := gs11 ++ [⟨.and,[24,10]⟩]
theorem calc12 (x : Fin 14 → Bool) : gs12.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x] := by
  rw [gs12, List.foldl_append, calc11]
  rfl
def val12 (x : Fin 14 → Bool) := (x 3 || (x 4 || false))
def gs13 : List Gate := gs12 ++ [⟨.or,[3,4]⟩]
theorem calc13 (x : Fin 14 → Bool) : gs13.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x,val12 x] := by
  rw [gs13, List.foldl_append, calc12]
  rfl
def val13 (x : Fin 14 → Bool) := (val12 x || (x 6 || false))
def gs14 : List Gate := gs13 ++ [⟨.or,[26,6]⟩]
theorem calc14 (x : Fin 14 → Bool) : gs14.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x,val12 x,val13 x] := by
  rw [gs14, List.foldl_append, calc13]
  rfl
def val14 (x : Fin 14 → Bool) := (val13 x && (x 11 && true))
def gs15 : List Gate := gs14 ++ [⟨.and,[27,11]⟩]
theorem calc15 (x : Fin 14 → Bool) : gs15.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x,val12 x,val13 x,val14 x] := by
  rw [gs15, List.foldl_append, calc14]
  rfl
def val15 (x : Fin 14 → Bool) := (x 2 || (x 3 || false))
def gs16 : List Gate := gs15 ++ [⟨.or,[2,3]⟩]
theorem calc16 (x : Fin 14 → Bool) : gs16.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x,val12 x,val13 x,val14 x,val15 x] := by
  rw [gs16, List.foldl_append, calc15]
  rfl
def val16 (x : Fin 14 → Bool) := (val15 x || (x 5 || false))
def gs17 : List Gate := gs16 ++ [⟨.or,[29,5]⟩]
theorem calc17 (x : Fin 14 → Bool) : gs17.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x,val12 x,val13 x,val14 x,val15 x,val16 x] := by
  rw [gs17, List.foldl_append, calc16]
  rfl
def val17 (x : Fin 14 → Bool) := (val16 x && (x 12 && true))
def gs18 : List Gate := gs17 ++ [⟨.and,[30,12]⟩]
theorem calc18 (x : Fin 14 → Bool) : gs18.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x,val12 x,val13 x,val14 x,val15 x,val16 x,val17 x] := by
  rw [gs18, List.foldl_append, calc17]
  rfl
def val18 (x : Fin 14 → Bool) := (x 1 || (x 2 || false))
def gs19 : List Gate := gs18 ++ [⟨.or,[1,2]⟩]
theorem calc19 (x : Fin 14 → Bool) : gs19.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x,val12 x,val13 x,val14 x,val15 x,val16 x,val17 x,val18 x] := by
  rw [gs19, List.foldl_append, calc18]
  rfl
def val19 (x : Fin 14 → Bool) := (val18 x || (x 4 || false))
def gs20 : List Gate := gs19 ++ [⟨.or,[32,4]⟩]
theorem calc20 (x : Fin 14 → Bool) : gs20.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x,val12 x,val13 x,val14 x,val15 x,val16 x,val17 x,val18 x,val19 x] := by
  rw [gs20, List.foldl_append, calc19]
  rfl
def val20 (x : Fin 14 → Bool) := (val19 x && (x 13 && true))
def gs21 : List Gate := gs20 ++ [⟨.and,[33,13]⟩]
theorem calc21 (x : Fin 14 → Bool) : gs21.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x,val12 x,val13 x,val14 x,val15 x,val16 x,val17 x,val18 x,val19 x,val20 x] := by
  rw [gs21, List.foldl_append, calc20]
  rfl
def val21 (x : Fin 14 → Bool) := (val2 x || (val5 x || false))
def gs22 : List Gate := gs21 ++ [⟨.or,[16,19]⟩]
theorem calc22 (x : Fin 14 → Bool) : gs22.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x,val12 x,val13 x,val14 x,val15 x,val16 x,val17 x,val18 x,val19 x,val20 x,val21 x] := by
  rw [gs22, List.foldl_append, calc21]
  rfl
def val22 (x : Fin 14 → Bool) := (val21 x || (val8 x || false))
def gs23 : List Gate := gs22 ++ [⟨.or,[35,22]⟩]
theorem calc23 (x : Fin 14 → Bool) : gs23.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x,val12 x,val13 x,val14 x,val15 x,val16 x,val17 x,val18 x,val19 x,val20 x,val21 x,val22 x] := by
  rw [gs23, List.foldl_append, calc22]
  rfl
def val23 (x : Fin 14 → Bool) := (val22 x || (val11 x || false))
def gs24 : List Gate := gs23 ++ [⟨.or,[36,25]⟩]
theorem calc24 (x : Fin 14 → Bool) : gs24.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x,val12 x,val13 x,val14 x,val15 x,val16 x,val17 x,val18 x,val19 x,val20 x,val21 x,val22 x,val23 x] := by
  rw [gs24, List.foldl_append, calc23]
  rfl
def val24 (x : Fin 14 → Bool) := (val23 x || (val14 x || false))
def gs25 : List Gate := gs24 ++ [⟨.or,[37,28]⟩]
theorem calc25 (x : Fin 14 → Bool) : gs25.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x,val12 x,val13 x,val14 x,val15 x,val16 x,val17 x,val18 x,val19 x,val20 x,val21 x,val22 x,val23 x,val24 x] := by
  rw [gs25, List.foldl_append, calc24]
  rfl
def val25 (x : Fin 14 → Bool) := (val24 x || (val17 x || false))
def gs26 : List Gate := gs25 ++ [⟨.or,[38,31]⟩]
theorem calc26 (x : Fin 14 → Bool) : gs26.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x,val12 x,val13 x,val14 x,val15 x,val16 x,val17 x,val18 x,val19 x,val20 x,val21 x,val22 x,val23 x,val24 x,val25 x] := by
  rw [gs26, List.foldl_append, calc25]
  rfl
def val26 (x : Fin 14 → Bool) := (val25 x || (val20 x || false))
def gs27 : List Gate := gs26 ++ [⟨.or,[39,34]⟩]
theorem calc27 (x : Fin 14 → Bool) : gs27.foldl step (List.ofFn x) = [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,val0 x,val1 x,val2 x,val3 x,val4 x,val5 x,val6 x,val7 x,val8 x,val9 x,val10 x,val11 x,val12 x,val13 x,val14 x,val15 x,val16 x,val17 x,val18 x,val19 x,val20 x,val21 x,val22 x,val23 x,val24 x,val25 x,val26 x] := by
  rw [gs27, List.foldl_append, calc26]
  rfl
theorem state (x : Fin 14 → Bool) : witness.eval (List.ofFn x) = (((((((((x 0 || (x 1 || false)) || (x 3 || false)) && (x 7 && true)) || ((((x 6 || (x 0 || false)) || (x 2 || false)) && (x 8 && true)) || false)) || ((((x 5 || (x 6 || false)) || (x 1 || false)) && (x 9 && true)) || false)) || ((((x 4 || (x 5 || false)) || (x 0 || false)) && (x 10 && true)) || false)) || ((((x 3 || (x 4 || false)) || (x 6 || false)) && (x 11 && true)) || false)) || ((((x 2 || (x 3 || false)) || (x 5 || false)) && (x 12 && true)) || false)) || ((((x 1 || (x 2 || false)) || (x 4 || false)) && (x 13 && true)) || false)) := by
  change (gs27.foldl step (List.ofFn x)).getD 40 false = _
  rw [calc27]
  rfl
theorem represented (x : Fin 14 → Bool) : witness.eval (List.ofFn x)=true ↔ ∃ p l : Fin 7, (p+l=0 ∨ p+l=1 ∨ p+l=3) ∧ x (Fin.castAdd 7 p)=true ∧ x (Fin.natAdd 7 l)=true := by
  rw [state]
  simp only [Bool.and_true,Bool.or_false,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · intro h
    rcases h with (((((h | h) | h) | h) | h) | h) | h
    · obtain ⟨hit,hl⟩ := h
      rcases hit with (hp | hp) | hp
      · exact ⟨0,0,by decide,hp,hl⟩
      · exact ⟨1,0,by decide,hp,hl⟩
      · exact ⟨3,0,by decide,hp,hl⟩
    · obtain ⟨hit,hl⟩ := h
      rcases hit with (hp | hp) | hp
      · exact ⟨6,1,by decide,hp,hl⟩
      · exact ⟨0,1,by decide,hp,hl⟩
      · exact ⟨2,1,by decide,hp,hl⟩
    · obtain ⟨hit,hl⟩ := h
      rcases hit with (hp | hp) | hp
      · exact ⟨5,2,by decide,hp,hl⟩
      · exact ⟨6,2,by decide,hp,hl⟩
      · exact ⟨1,2,by decide,hp,hl⟩
    · obtain ⟨hit,hl⟩ := h
      rcases hit with (hp | hp) | hp
      · exact ⟨4,3,by decide,hp,hl⟩
      · exact ⟨5,3,by decide,hp,hl⟩
      · exact ⟨0,3,by decide,hp,hl⟩
    · obtain ⟨hit,hl⟩ := h
      rcases hit with (hp | hp) | hp
      · exact ⟨3,4,by decide,hp,hl⟩
      · exact ⟨4,4,by decide,hp,hl⟩
      · exact ⟨6,4,by decide,hp,hl⟩
    · obtain ⟨hit,hl⟩ := h
      rcases hit with (hp | hp) | hp
      · exact ⟨2,5,by decide,hp,hl⟩
      · exact ⟨3,5,by decide,hp,hl⟩
      · exact ⟨5,5,by decide,hp,hl⟩
    · obtain ⟨hit,hl⟩ := h
      rcases hit with (hp | hp) | hp
      · exact ⟨1,6,by decide,hp,hl⟩
      · exact ⟨2,6,by decide,hp,hl⟩
      · exact ⟨4,6,by decide,hp,hl⟩
  · rintro ⟨p,l,h,hp,hl⟩
    rcases h with h | h | h
    · have eq : p = (0 : Fin 7)-l := eq_sub_iff_add_eq.mpr h
      subst p
      fin_cases l
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (And.intro (Or.inl (Or.inl hp)) hl))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (And.intro (Or.inl (Or.inl hp)) hl))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (And.intro (Or.inl (Or.inl hp)) hl)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (And.intro (Or.inl (Or.inl hp)) hl))))
      · exact Or.inl (Or.inl (Or.inr (And.intro (Or.inl (Or.inl hp)) hl)))
      · exact Or.inl (Or.inr (And.intro (Or.inl (Or.inl hp)) hl))
      · exact Or.inr (And.intro (Or.inl (Or.inl hp)) hl)
    · have eq : p = (1 : Fin 7)-l := eq_sub_iff_add_eq.mpr h
      subst p
      fin_cases l
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (And.intro (Or.inl (Or.inr hp)) hl))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (And.intro (Or.inl (Or.inr hp)) hl))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (And.intro (Or.inl (Or.inr hp)) hl)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (And.intro (Or.inl (Or.inr hp)) hl))))
      · exact Or.inl (Or.inl (Or.inr (And.intro (Or.inl (Or.inr hp)) hl)))
      · exact Or.inl (Or.inr (And.intro (Or.inl (Or.inr hp)) hl))
      · exact Or.inr (And.intro (Or.inl (Or.inr hp)) hl)
    · have eq : p = (3 : Fin 7)-l := eq_sub_iff_add_eq.mpr h
      subst p
      fin_cases l
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (And.intro (Or.inr hp) hl))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (And.intro (Or.inr hp) hl))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (And.intro (Or.inr hp) hl)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (And.intro (Or.inr hp) hl))))
      · exact Or.inl (Or.inl (Or.inr (And.intro (Or.inr hp) hl)))
      · exact Or.inl (Or.inr (And.intro (Or.inr hp) hl))
      · exact Or.inr (And.intro (Or.inr hp) hl)
theorem valid (i : Fin 27) : let g := gateAt witness i
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ u v : Nat, g.inputs=[u,v] ∧ u≠v ∧ u<14+i.val ∧ v<14+i.val := by
  fin_cases i <;> first | exact ⟨Or.inl rfl,_,_,rfl,by decide,by decide,by decide⟩ | exact ⟨Or.inr rfl,_,_,rfl,by decide,by decide,by decide⟩

theorem singleUse : ∀ i j k : Fin 27, 14+i.val ∈ (gateAt witness j).inputs →
    14+i.val ∈ (gateAt witness k).inputs → j=k := by decide +kernel

theorem live : ∀ i : Fin 26, ∃ j : Fin 27, 14+i.val ∈ (gateAt witness j).inputs := by decide +kernel

theorem actual {k : Nat} {g : Gate} (h : witness.gates[k]?=some g) : k<27 ∧ gateAt witness k=g := by
  obtain ⟨b,e⟩:=List.getElem?_eq_some_iff.mp h
  refine ⟨b,?_⟩
  simpa [gateAt,List.getD, List.getElem?_eq_getElem b] using e

theorem access (k : Fin 27) : witness.gates[k.val]?=some (gateAt witness k) := by
  have b : k.val<witness.gates.length := k.isLt
  simp [gateAt,List.getD,List.getElem?_eq_getElem b]

end PEqualNP.Outside.L_meta_3247_aux
open PEqualNP.Outside.L_meta_3247_aux in
theorem PEqualNP.Outside.L_meta_3247 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, C.size = 27 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ u v : ℕ, g.inputs = [u, v] ∧ u ≠ v ∧ u < 14 + k ∧ v < 14 + k) ∧ C.output + 1 = 14 + C.size ∧ (∀ k : ℕ, k + 1 < C.size → ∃ (k' : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k']? = some g ∧ 14 + k ∈ g.inputs) ∧ (∀ x : Fin 14 → Bool, C.eval (List.ofFn x) = true ↔ ∃ p l : Fin 7, (p + l = 0 ∨ p + l = 1 ∨ p + l = 3) ∧ x (Fin.castAdd 7 p) = true ∧ x (Fin.natAdd 7 l) = true) ∧ ¬ (∃ j : ℕ, j < C.size ∧ (∀ i : Fin 14, (C.wires (List.ofFn (fun t : Fin 14 => decide (t = i)))).getD (14 + j) false = false) ∧ (∃ x : Fin 14 → Bool, (C.wires (List.ofFn x)).getD (14 + j) false = true ∧ ¬ ∃ p l : Fin 7, (p + l = 0 ∨ p + l = 1 ∨ p + l = 3) ∧ x (Fin.castAdd 7 p) = true ∧ x (Fin.natAdd 7 l) = true) ∧ ∃ (k k' : ℕ) (g g' : PEqualNP.CircuitLowerBounds.Gate), k ≠ k' ∧ C.gates[k]? = some g ∧ C.gates[k']? = some g' ∧ 14 + j ∈ g.inputs ∧ 14 + j ∈ g'.inputs) := by
  refine ⟨witness,rfl,?_,rfl,?_,represented,?_⟩
  · intro k g h
    obtain ⟨b,e⟩ := actual h
    exact e ▸ valid ⟨k,b⟩
  · intro k hk
    have b : k<26 := by change k+1<27 at hk; omega
    obtain ⟨j,h⟩ := live ⟨k,b⟩
    exact ⟨j,_,access j,h⟩
  · rintro ⟨i,hi,_,_,j,k,g,g',hne,hj,hk,one,two⟩
    obtain ⟨bj,rfl⟩ := actual hj
    obtain ⟨bk,rfl⟩ := actual hk
    exact hne (congrArg Fin.val (singleUse ⟨i,hi⟩ ⟨j,bj⟩ ⟨k,bk⟩ one two))
