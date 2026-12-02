import PEqualNP.Defs
import Std.Tactic.BVDecide
namespace PEqualNP.Outside.HeawoodExtremalDec02
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def c : Circuit := ⟨[⟨.or,[4,11]⟩, ⟨.and,[0,14]⟩, ⟨.or,[1,9]⟩, ⟨.and,[8,16]⟩, ⟨.or,[7,10]⟩, ⟨.and,[2,18]⟩, ⟨.and,[3,13]⟩, ⟨.and,[5,7]⟩, ⟨.and,[6,12]⟩, ⟨.or,[15,17]⟩, ⟨.or,[23,19]⟩, ⟨.or,[24,20]⟩, ⟨.or,[25,21]⟩, ⟨.or,[26,22]⟩, ⟨.not,[27]⟩],28⟩
def edge (x : BitVec 14) : Bool := (x.getLsbD 0 && x.getLsbD 7) || (x.getLsbD 0 && x.getLsbD 8) || (x.getLsbD 0 && x.getLsbD 10) || (x.getLsbD 1 && x.getLsbD 7) || (x.getLsbD 1 && x.getLsbD 9) || (x.getLsbD 1 && x.getLsbD 13) || (x.getLsbD 2 && x.getLsbD 8) || (x.getLsbD 2 && x.getLsbD 12) || (x.getLsbD 2 && x.getLsbD 13) || (x.getLsbD 3 && x.getLsbD 7) || (x.getLsbD 3 && x.getLsbD 11) || (x.getLsbD 3 && x.getLsbD 12) || (x.getLsbD 4 && x.getLsbD 10) || (x.getLsbD 4 && x.getLsbD 11) || (x.getLsbD 4 && x.getLsbD 13) || (x.getLsbD 5 && x.getLsbD 9) || (x.getLsbD 5 && x.getLsbD 10) || (x.getLsbD 5 && x.getLsbD 12) || (x.getLsbD 6 && x.getLsbD 8) || (x.getLsbD 6 && x.getLsbD 9) || (x.getLsbD 6 && x.getLsbD 11)
def oneEdge (x : BitVec 14) : Bool := (x == 129) || (x == 257) || (x == 1025) || (x == 130) || (x == 514) || (x == 8194) || (x == 260) || (x == 4100) || (x == 8196) || (x == 136) || (x == 2056) || (x == 4104) || (x == 1040) || (x == 2064) || (x == 8208) || (x == 544) || (x == 1056) || (x == 4128) || (x == 320) || (x == 576) || (x == 2112)
def maximalIndependent (x : BitVec 14) : Bool := !edge x && (x.getLsbD 0 || x.getLsbD 7 || x.getLsbD 8 || x.getLsbD 10) && (x.getLsbD 1 || x.getLsbD 7 || x.getLsbD 9 || x.getLsbD 13) && (x.getLsbD 2 || x.getLsbD 8 || x.getLsbD 12 || x.getLsbD 13) && (x.getLsbD 3 || x.getLsbD 7 || x.getLsbD 11 || x.getLsbD 12) && (x.getLsbD 4 || x.getLsbD 10 || x.getLsbD 11 || x.getLsbD 13) && (x.getLsbD 5 || x.getLsbD 9 || x.getLsbD 10 || x.getLsbD 12) && (x.getLsbD 6 || x.getLsbD 8 || x.getLsbD 9 || x.getLsbD 11) && (x.getLsbD 7 || x.getLsbD 0 || x.getLsbD 1 || x.getLsbD 3) && (x.getLsbD 8 || x.getLsbD 0 || x.getLsbD 2 || x.getLsbD 6) && (x.getLsbD 9 || x.getLsbD 1 || x.getLsbD 5 || x.getLsbD 6) && (x.getLsbD 10 || x.getLsbD 0 || x.getLsbD 4 || x.getLsbD 5) && (x.getLsbD 11 || x.getLsbD 3 || x.getLsbD 4 || x.getLsbD 6) && (x.getLsbD 12 || x.getLsbD 2 || x.getLsbD 3 || x.getLsbD 5) && (x.getLsbD 13 || x.getLsbD 1 || x.getLsbD 2 || x.getLsbD 4)
def bits (x : BitVec 14) : List Bool := [x.getLsbD 0, x.getLsbD 1, x.getLsbD 2, x.getLsbD 3, x.getLsbD 4, x.getLsbD 5, x.getLsbD 6, x.getLsbD 7, x.getLsbD 8, x.getLsbD 9, x.getLsbD 10, x.getLsbD 11, x.getLsbD 12, x.getLsbD 13]
theorem physical : FanInTwo c ∧ c.size = 15 := by
  refine ⟨?_,rfl⟩
  intro g hg
  simp only [c,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr (Or.inl rfl),by decide⟩ | exact ⟨Or.inr (Or.inr rfl),by decide⟩

theorem extremal (x : BitVec 14) (hx : oneEdge x || maximalIndependent x) :
    c.eval (bits x) = edge x := by
  simp only [oneEdge,maximalIndependent,edge] at hx
  simp [c,Circuit.eval,Circuit.wires,GateOp.eval,bits,List.getD_eq_getElem?_getD,edge] <;> bv_decide

theorem misses_empty : c.eval (bits 0) ≠ edge 0 := by decide +kernel
end PEqualNP.Outside.HeawoodExtremalDec02
