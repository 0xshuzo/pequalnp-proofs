import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9822.FirstCofactorControls
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def ok (g : Gate) : Bool :=
  decide (g.op = .and ∨ g.op = .or ∨ g.op = .not) && decide (g.inputs.length ≤ 2)
theorem legal {C : Circuit} (h : C.gates.all ok = true) : FanInTwo C := by
  intro g hg
  have z := (List.all_eq_true.1 h) g hg
  simpa only [ok, Bool.and_eq_true, decide_eq_true_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using z


def board (x : Fin 10 → Bool) := (x 1 && x 2) || (x 3 && x 4) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 6) || (x 2 && x 7) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 7 && x 9) || (x 6 && x 9) || (x 6 && x 8) || (x 5 && x 8)
def f0 (x : Fin 10 → Bool) := (x 1 && x 2) || (x 3 && x 4) || (x 1 && x 6) || (x 2 && x 7) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 7 && x 9) || (x 6 && x 9) || (x 6 && x 8) || (x 5 && x 8)
theorem face0 (x : Fin 10 → Bool) : board (![false, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9]) = f0 x := by
  simp [board,f0]
def c0_4_6 : Circuit := ⟨[⟨.or,[4,6]⟩, ⟨.or,[1,7]⟩, ⟨.and,[2,11]⟩, ⟨.or,[4,8]⟩, ⟨.and,[3,13]⟩, ⟨.or,[7,8]⟩, ⟨.and,[5,15]⟩, ⟨.or,[1,8]⟩, ⟨.and,[6,17]⟩, ⟨.or,[10,7]⟩, ⟨.and,[9,19]⟩, ⟨.or,[12,14]⟩, ⟨.or,[21,16]⟩, ⟨.or,[22,18]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c0_4_6_valid : c0_4_6.gates.head? = some ⟨.or,[4,6]⟩ ∧
    FanInTwo c0_4_6 ∧ c0_4_6.size = 15 ∧
    ∀ x : Fin 10 → Bool, c0_4_6.eval (List.ofFn x) = f0 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 2 && ((x 1 || (x 7 || false)) && true)) || ((x 3 && ((x 4 || (x 8 || false)) && true)) || false)) || ((x 5 && ((x 7 || (x 8 || false)) && true)) || false)) || ((x 6 && ((x 1 || (x 8 || false)) && true)) || false)) || ((x 9 && (((x 4 || (x 6 || false)) || (x 7 || false)) && true)) || false)) = f0 x
  simp only [f0,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c0_4_7 : Circuit := ⟨[⟨.or,[4,7]⟩, ⟨.or,[1,7]⟩, ⟨.and,[2,11]⟩, ⟨.or,[4,8]⟩, ⟨.and,[3,13]⟩, ⟨.or,[7,8]⟩, ⟨.and,[5,15]⟩, ⟨.or,[1,9]⟩, ⟨.or,[17,8]⟩, ⟨.and,[6,18]⟩, ⟨.and,[9,10]⟩, ⟨.or,[12,14]⟩, ⟨.or,[21,16]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c0_4_7_valid : c0_4_7.gates.head? = some ⟨.or,[4,7]⟩ ∧
    FanInTwo c0_4_7 ∧ c0_4_7.size = 15 ∧
    ∀ x : Fin 10 → Bool, c0_4_7.eval (List.ofFn x) = f0 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 2 && ((x 1 || (x 7 || false)) && true)) || ((x 3 && ((x 4 || (x 8 || false)) && true)) || false)) || ((x 5 && ((x 7 || (x 8 || false)) && true)) || false)) || ((x 6 && (((x 1 || (x 9 || false)) || (x 8 || false)) && true)) || false)) || ((x 9 && ((x 4 || (x 7 || false)) && true)) || false)) = f0 x
  simp only [f0,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c0_4_8 : Circuit := ⟨[⟨.or,[4,8]⟩, ⟨.or,[1,7]⟩, ⟨.and,[2,11]⟩, ⟨.and,[3,10]⟩, ⟨.or,[7,8]⟩, ⟨.and,[5,14]⟩, ⟨.or,[1,9]⟩, ⟨.or,[16,8]⟩, ⟨.and,[6,17]⟩, ⟨.or,[4,7]⟩, ⟨.and,[9,19]⟩, ⟨.or,[12,13]⟩, ⟨.or,[21,15]⟩, ⟨.or,[22,18]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c0_4_8_valid : c0_4_8.gates.head? = some ⟨.or,[4,8]⟩ ∧
    FanInTwo c0_4_8 ∧ c0_4_8.size = 15 ∧
    ∀ x : Fin 10 → Bool, c0_4_8.eval (List.ofFn x) = f0 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 2 && ((x 1 || (x 7 || false)) && true)) || ((x 3 && ((x 4 || (x 8 || false)) && true)) || false)) || ((x 5 && ((x 7 || (x 8 || false)) && true)) || false)) || ((x 6 && (((x 1 || (x 9 || false)) || (x 8 || false)) && true)) || false)) || ((x 9 && ((x 4 || (x 7 || false)) && true)) || false)) = f0 x
  simp only [f0,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c0_5_6 : Circuit := ⟨[⟨.or,[5,6]⟩, ⟨.or,[1,7]⟩, ⟨.and,[2,11]⟩, ⟨.or,[3,9]⟩, ⟨.and,[4,13]⟩, ⟨.or,[1,9]⟩, ⟨.and,[6,15]⟩, ⟨.or,[5,9]⟩, ⟨.and,[7,17]⟩, ⟨.or,[10,3]⟩, ⟨.and,[8,19]⟩, ⟨.or,[12,14]⟩, ⟨.or,[21,16]⟩, ⟨.or,[22,18]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c0_5_6_valid : c0_5_6.gates.head? = some ⟨.or,[5,6]⟩ ∧
    FanInTwo c0_5_6 ∧ c0_5_6.size = 15 ∧
    ∀ x : Fin 10 → Bool, c0_5_6.eval (List.ofFn x) = f0 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 2 && ((x 1 || (x 7 || false)) && true)) || ((x 4 && ((x 3 || (x 9 || false)) && true)) || false)) || ((x 6 && ((x 1 || (x 9 || false)) && true)) || false)) || ((x 7 && ((x 5 || (x 9 || false)) && true)) || false)) || ((x 8 && (((x 5 || (x 6 || false)) || (x 3 || false)) && true)) || false)) = f0 x
  simp only [f0,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c0_5_9 : Circuit := ⟨[⟨.or,[5,9]⟩, ⟨.or,[1,7]⟩, ⟨.and,[2,11]⟩, ⟨.or,[3,9]⟩, ⟨.and,[4,13]⟩, ⟨.or,[1,9]⟩, ⟨.or,[15,8]⟩, ⟨.and,[6,16]⟩, ⟨.and,[7,10]⟩, ⟨.or,[3,5]⟩, ⟨.and,[8,19]⟩, ⟨.or,[12,14]⟩, ⟨.or,[21,17]⟩, ⟨.or,[22,18]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c0_5_9_valid : c0_5_9.gates.head? = some ⟨.or,[5,9]⟩ ∧
    FanInTwo c0_5_9 ∧ c0_5_9.size = 15 ∧
    ∀ x : Fin 10 → Bool, c0_5_9.eval (List.ofFn x) = f0 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 2 && ((x 1 || (x 7 || false)) && true)) || ((x 4 && ((x 3 || (x 9 || false)) && true)) || false)) || ((x 6 && (((x 1 || (x 9 || false)) || (x 8 || false)) && true)) || false)) || ((x 7 && ((x 5 || (x 9 || false)) && true)) || false)) || ((x 8 && ((x 3 || (x 5 || false)) && true)) || false)) = f0 x
  simp only [f0,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c0_6_7 : Circuit := ⟨[⟨.or,[6,7]⟩, ⟨.or,[1,7]⟩, ⟨.and,[2,11]⟩, ⟨.or,[4,8]⟩, ⟨.and,[3,13]⟩, ⟨.or,[7,8]⟩, ⟨.and,[5,15]⟩, ⟨.or,[1,8]⟩, ⟨.and,[6,17]⟩, ⟨.or,[10,4]⟩, ⟨.and,[9,19]⟩, ⟨.or,[12,14]⟩, ⟨.or,[21,16]⟩, ⟨.or,[22,18]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c0_6_7_valid : c0_6_7.gates.head? = some ⟨.or,[6,7]⟩ ∧
    FanInTwo c0_6_7 ∧ c0_6_7.size = 15 ∧
    ∀ x : Fin 10 → Bool, c0_6_7.eval (List.ofFn x) = f0 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 2 && ((x 1 || (x 7 || false)) && true)) || ((x 3 && ((x 4 || (x 8 || false)) && true)) || false)) || ((x 5 && ((x 7 || (x 8 || false)) && true)) || false)) || ((x 6 && ((x 1 || (x 8 || false)) && true)) || false)) || ((x 9 && (((x 6 || (x 7 || false)) || (x 4 || false)) && true)) || false)) = f0 x
  simp only [f0,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c0_7_8 : Circuit := ⟨[⟨.or,[7,8]⟩, ⟨.or,[1,7]⟩, ⟨.and,[2,11]⟩, ⟨.or,[4,8]⟩, ⟨.and,[3,13]⟩, ⟨.and,[5,10]⟩, ⟨.or,[1,9]⟩, ⟨.or,[16,8]⟩, ⟨.and,[6,17]⟩, ⟨.or,[4,7]⟩, ⟨.and,[9,19]⟩, ⟨.or,[12,14]⟩, ⟨.or,[21,15]⟩, ⟨.or,[22,18]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c0_7_8_valid : c0_7_8.gates.head? = some ⟨.or,[7,8]⟩ ∧
    FanInTwo c0_7_8 ∧ c0_7_8.size = 15 ∧
    ∀ x : Fin 10 → Bool, c0_7_8.eval (List.ofFn x) = f0 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 2 && ((x 1 || (x 7 || false)) && true)) || ((x 3 && ((x 4 || (x 8 || false)) && true)) || false)) || ((x 5 && ((x 7 || (x 8 || false)) && true)) || false)) || ((x 6 && (((x 1 || (x 9 || false)) || (x 8 || false)) && true)) || false)) || ((x 9 && ((x 4 || (x 7 || false)) && true)) || false)) = f0 x
  simp only [f0,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c0_8_9 : Circuit := ⟨[⟨.or,[8,9]⟩, ⟨.or,[1,7]⟩, ⟨.and,[2,11]⟩, ⟨.or,[3,9]⟩, ⟨.and,[4,13]⟩, ⟨.or,[10,1]⟩, ⟨.and,[6,15]⟩, ⟨.or,[5,9]⟩, ⟨.and,[7,17]⟩, ⟨.or,[3,5]⟩, ⟨.and,[8,19]⟩, ⟨.or,[12,14]⟩, ⟨.or,[21,16]⟩, ⟨.or,[22,18]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c0_8_9_valid : c0_8_9.gates.head? = some ⟨.or,[8,9]⟩ ∧
    FanInTwo c0_8_9 ∧ c0_8_9.size = 15 ∧
    ∀ x : Fin 10 → Bool, c0_8_9.eval (List.ofFn x) = f0 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 2 && ((x 1 || (x 7 || false)) && true)) || ((x 4 && ((x 3 || (x 9 || false)) && true)) || false)) || ((x 6 && (((x 8 || (x 9 || false)) || (x 1 || false)) && true)) || false)) || ((x 7 && ((x 5 || (x 9 || false)) && true)) || false)) || ((x 8 && ((x 3 || (x 5 || false)) && true)) || false)) = f0 x
  simp only [f0,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def f1 (x : Fin 10 → Bool) := (x 3 && x 4) || (x 0 && x 4) || (x 0 && x 5) || (x 2 && x 7) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 7 && x 9) || (x 6 && x 9) || (x 6 && x 8) || (x 5 && x 8)
theorem face1 (x : Fin 10 → Bool) : board (![x 0, false, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9]) = f1 x := by
  simp [board,f1]
def c1_4_5 : Circuit := ⟨[⟨.or,[4,5]⟩, ⟨.and,[0,10]⟩, ⟨.or,[3,9]⟩, ⟨.and,[4,12]⟩, ⟨.or,[2,5]⟩, ⟨.or,[14,9]⟩, ⟨.and,[7,15]⟩, ⟨.or,[3,6]⟩, ⟨.or,[17,5]⟩, ⟨.and,[8,18]⟩, ⟨.and,[9,6]⟩, ⟨.or,[11,13]⟩, ⟨.or,[21,16]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c1_4_5_valid : c1_4_5.gates.head? = some ⟨.or,[4,5]⟩ ∧
    FanInTwo c1_4_5 ∧ c1_4_5.size = 15 ∧
    ∀ x : Fin 10 → Bool, c1_4_5.eval (List.ofFn x) = f1 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 0 && ((x 4 || (x 5 || false)) && true)) || ((x 4 && ((x 3 || (x 9 || false)) && true)) || false)) || ((x 7 && (((x 2 || (x 5 || false)) || (x 9 || false)) && true)) || false)) || ((x 8 && (((x 3 || (x 6 || false)) || (x 5 || false)) && true)) || false)) || ((x 9 && (x 6 && true)) || false)) = f1 x
  simp only [f1,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c1_4_6 : Circuit := ⟨[⟨.or,[4,6]⟩, ⟨.or,[3,0]⟩, ⟨.and,[4,11]⟩, ⟨.or,[0,7]⟩, ⟨.or,[13,8]⟩, ⟨.and,[5,14]⟩, ⟨.or,[2,9]⟩, ⟨.and,[7,16]⟩, ⟨.or,[3,6]⟩, ⟨.and,[8,18]⟩, ⟨.and,[9,10]⟩, ⟨.or,[12,15]⟩, ⟨.or,[21,17]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c1_4_6_valid : c1_4_6.gates.head? = some ⟨.or,[4,6]⟩ ∧
    FanInTwo c1_4_6 ∧ c1_4_6.size = 15 ∧
    ∀ x : Fin 10 → Bool, c1_4_6.eval (List.ofFn x) = f1 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 4 && ((x 3 || (x 0 || false)) && true)) || ((x 5 && (((x 0 || (x 7 || false)) || (x 8 || false)) && true)) || false)) || ((x 7 && ((x 2 || (x 9 || false)) && true)) || false)) || ((x 8 && ((x 3 || (x 6 || false)) && true)) || false)) || ((x 9 && ((x 4 || (x 6 || false)) && true)) || false)) = f1 x
  simp only [f1,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c1_4_7 : Circuit := ⟨[⟨.or,[4,7]⟩, ⟨.or,[3,0]⟩, ⟨.and,[4,11]⟩, ⟨.or,[0,7]⟩, ⟨.or,[13,8]⟩, ⟨.and,[5,14]⟩, ⟨.and,[7,2]⟩, ⟨.or,[3,6]⟩, ⟨.and,[8,17]⟩, ⟨.or,[10,6]⟩, ⟨.and,[9,19]⟩, ⟨.or,[12,15]⟩, ⟨.or,[21,16]⟩, ⟨.or,[22,18]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c1_4_7_valid : c1_4_7.gates.head? = some ⟨.or,[4,7]⟩ ∧
    FanInTwo c1_4_7 ∧ c1_4_7.size = 15 ∧
    ∀ x : Fin 10 → Bool, c1_4_7.eval (List.ofFn x) = f1 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 4 && ((x 3 || (x 0 || false)) && true)) || ((x 5 && (((x 0 || (x 7 || false)) || (x 8 || false)) && true)) || false)) || ((x 7 && (x 2 && true)) || false)) || ((x 8 && ((x 3 || (x 6 || false)) && true)) || false)) || ((x 9 && (((x 4 || (x 7 || false)) || (x 6 || false)) && true)) || false)) = f1 x
  simp only [f1,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c1_4_8 : Circuit := ⟨[⟨.or,[4,8]⟩, ⟨.and,[3,10]⟩, ⟨.or,[0,9]⟩, ⟨.and,[4,12]⟩, ⟨.or,[0,7]⟩, ⟨.or,[14,8]⟩, ⟨.and,[5,15]⟩, ⟨.or,[9,8]⟩, ⟨.and,[6,17]⟩, ⟨.or,[2,9]⟩, ⟨.and,[7,19]⟩, ⟨.or,[11,13]⟩, ⟨.or,[21,16]⟩, ⟨.or,[22,18]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c1_4_8_valid : c1_4_8.gates.head? = some ⟨.or,[4,8]⟩ ∧
    FanInTwo c1_4_8 ∧ c1_4_8.size = 15 ∧
    ∀ x : Fin 10 → Bool, c1_4_8.eval (List.ofFn x) = f1 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 3 && ((x 4 || (x 8 || false)) && true)) || ((x 4 && ((x 0 || (x 9 || false)) && true)) || false)) || ((x 5 && (((x 0 || (x 7 || false)) || (x 8 || false)) && true)) || false)) || ((x 6 && ((x 9 || (x 8 || false)) && true)) || false)) || ((x 7 && ((x 2 || (x 9 || false)) && true)) || false)) = f1 x
  simp only [f1,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c1_5_6 : Circuit := ⟨[⟨.or,[5,6]⟩, ⟨.or,[3,0]⟩, ⟨.or,[11,9]⟩, ⟨.and,[4,12]⟩, ⟨.or,[0,7]⟩, ⟨.and,[5,14]⟩, ⟨.or,[2,9]⟩, ⟨.and,[7,16]⟩, ⟨.or,[10,3]⟩, ⟨.and,[8,18]⟩, ⟨.and,[9,6]⟩, ⟨.or,[13,15]⟩, ⟨.or,[21,17]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c1_5_6_valid : c1_5_6.gates.head? = some ⟨.or,[5,6]⟩ ∧
    FanInTwo c1_5_6 ∧ c1_5_6.size = 15 ∧
    ∀ x : Fin 10 → Bool, c1_5_6.eval (List.ofFn x) = f1 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 4 && (((x 3 || (x 0 || false)) || (x 9 || false)) && true)) || ((x 5 && ((x 0 || (x 7 || false)) && true)) || false)) || ((x 7 && ((x 2 || (x 9 || false)) && true)) || false)) || ((x 8 && (((x 5 || (x 6 || false)) || (x 3 || false)) && true)) || false)) || ((x 9 && (x 6 && true)) || false)) = f1 x
  simp only [f1,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c1_5_9 : Circuit := ⟨[⟨.or,[5,9]⟩, ⟨.or,[3,0]⟩, ⟨.or,[11,9]⟩, ⟨.and,[4,12]⟩, ⟨.or,[0,8]⟩, ⟨.and,[5,14]⟩, ⟨.or,[10,2]⟩, ⟨.and,[7,16]⟩, ⟨.or,[3,6]⟩, ⟨.and,[8,18]⟩, ⟨.and,[9,6]⟩, ⟨.or,[13,15]⟩, ⟨.or,[21,17]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c1_5_9_valid : c1_5_9.gates.head? = some ⟨.or,[5,9]⟩ ∧
    FanInTwo c1_5_9 ∧ c1_5_9.size = 15 ∧
    ∀ x : Fin 10 → Bool, c1_5_9.eval (List.ofFn x) = f1 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 4 && (((x 3 || (x 0 || false)) || (x 9 || false)) && true)) || ((x 5 && ((x 0 || (x 8 || false)) && true)) || false)) || ((x 7 && (((x 5 || (x 9 || false)) || (x 2 || false)) && true)) || false)) || ((x 8 && ((x 3 || (x 6 || false)) && true)) || false)) || ((x 9 && (x 6 && true)) || false)) = f1 x
  simp only [f1,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c1_6_7 : Circuit := ⟨[⟨.or,[6,7]⟩, ⟨.or,[3,0]⟩, ⟨.or,[11,9]⟩, ⟨.and,[4,12]⟩, ⟨.or,[0,7]⟩, ⟨.or,[14,8]⟩, ⟨.and,[5,15]⟩, ⟨.and,[7,2]⟩, ⟨.or,[3,6]⟩, ⟨.and,[8,18]⟩, ⟨.and,[9,10]⟩, ⟨.or,[13,16]⟩, ⟨.or,[21,17]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c1_6_7_valid : c1_6_7.gates.head? = some ⟨.or,[6,7]⟩ ∧
    FanInTwo c1_6_7 ∧ c1_6_7.size = 15 ∧
    ∀ x : Fin 10 → Bool, c1_6_7.eval (List.ofFn x) = f1 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 4 && (((x 3 || (x 0 || false)) || (x 9 || false)) && true)) || ((x 5 && (((x 0 || (x 7 || false)) || (x 8 || false)) && true)) || false)) || ((x 7 && (x 2 && true)) || false)) || ((x 8 && ((x 3 || (x 6 || false)) && true)) || false)) || ((x 9 && ((x 6 || (x 7 || false)) && true)) || false)) = f1 x
  simp only [f1,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c1_7_8 : Circuit := ⟨[⟨.or,[7,8]⟩, ⟨.or,[3,0]⟩, ⟨.or,[11,9]⟩, ⟨.and,[4,12]⟩, ⟨.or,[10,0]⟩, ⟨.and,[5,14]⟩, ⟨.or,[2,9]⟩, ⟨.and,[7,16]⟩, ⟨.or,[3,6]⟩, ⟨.and,[8,18]⟩, ⟨.and,[9,6]⟩, ⟨.or,[13,15]⟩, ⟨.or,[21,17]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c1_7_8_valid : c1_7_8.gates.head? = some ⟨.or,[7,8]⟩ ∧
    FanInTwo c1_7_8 ∧ c1_7_8.size = 15 ∧
    ∀ x : Fin 10 → Bool, c1_7_8.eval (List.ofFn x) = f1 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 4 && (((x 3 || (x 0 || false)) || (x 9 || false)) && true)) || ((x 5 && (((x 7 || (x 8 || false)) || (x 0 || false)) && true)) || false)) || ((x 7 && ((x 2 || (x 9 || false)) && true)) || false)) || ((x 8 && ((x 3 || (x 6 || false)) && true)) || false)) || ((x 9 && (x 6 && true)) || false)) = f1 x
  simp only [f1,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c1_8_9 : Circuit := ⟨[⟨.or,[8,9]⟩, ⟨.or,[3,0]⟩, ⟨.or,[11,9]⟩, ⟨.and,[4,12]⟩, ⟨.or,[0,7]⟩, ⟨.or,[14,8]⟩, ⟨.and,[5,15]⟩, ⟨.and,[6,10]⟩, ⟨.or,[2,9]⟩, ⟨.and,[7,18]⟩, ⟨.and,[8,3]⟩, ⟨.or,[13,16]⟩, ⟨.or,[21,17]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c1_8_9_valid : c1_8_9.gates.head? = some ⟨.or,[8,9]⟩ ∧
    FanInTwo c1_8_9 ∧ c1_8_9.size = 15 ∧
    ∀ x : Fin 10 → Bool, c1_8_9.eval (List.ofFn x) = f1 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 4 && (((x 3 || (x 0 || false)) || (x 9 || false)) && true)) || ((x 5 && (((x 0 || (x 7 || false)) || (x 8 || false)) && true)) || false)) || ((x 6 && ((x 8 || (x 9 || false)) && true)) || false)) || ((x 7 && ((x 2 || (x 9 || false)) && true)) || false)) || ((x 8 && (x 3 && true)) || false)) = f1 x
  simp only [f1,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def f2 (x : Fin 10 → Bool) := (x 3 && x 4) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 6) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 7 && x 9) || (x 6 && x 9) || (x 6 && x 8) || (x 5 && x 8)
theorem face2 (x : Fin 10 → Bool) : board (![x 0, x 1, false, x 3, x 4, x 5, x 6, x 7, x 8, x 9]) = f2 x := by
  simp [board,f2]
def c2_4_5 : Circuit := ⟨[⟨.or,[4,5]⟩, ⟨.and,[0,10]⟩, ⟨.or,[3,9]⟩, ⟨.and,[4,12]⟩, ⟨.or,[1,9]⟩, ⟨.or,[14,8]⟩, ⟨.and,[6,15]⟩, ⟨.or,[5,9]⟩, ⟨.and,[7,17]⟩, ⟨.or,[3,5]⟩, ⟨.and,[8,19]⟩, ⟨.or,[11,13]⟩, ⟨.or,[21,16]⟩, ⟨.or,[22,18]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c2_4_5_valid : c2_4_5.gates.head? = some ⟨.or,[4,5]⟩ ∧
    FanInTwo c2_4_5 ∧ c2_4_5.size = 15 ∧
    ∀ x : Fin 10 → Bool, c2_4_5.eval (List.ofFn x) = f2 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 0 && ((x 4 || (x 5 || false)) && true)) || ((x 4 && ((x 3 || (x 9 || false)) && true)) || false)) || ((x 6 && (((x 1 || (x 9 || false)) || (x 8 || false)) && true)) || false)) || ((x 7 && ((x 5 || (x 9 || false)) && true)) || false)) || ((x 8 && ((x 3 || (x 5 || false)) && true)) || false)) = f2 x
  simp only [f2,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c2_4_6 : Circuit := ⟨[⟨.or,[4,6]⟩, ⟨.or,[3,0]⟩, ⟨.and,[4,11]⟩, ⟨.or,[0,7]⟩, ⟨.or,[13,8]⟩, ⟨.and,[5,14]⟩, ⟨.or,[1,8]⟩, ⟨.and,[6,16]⟩, ⟨.and,[8,3]⟩, ⟨.or,[10,7]⟩, ⟨.and,[9,19]⟩, ⟨.or,[12,15]⟩, ⟨.or,[21,17]⟩, ⟨.or,[22,18]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c2_4_6_valid : c2_4_6.gates.head? = some ⟨.or,[4,6]⟩ ∧
    FanInTwo c2_4_6 ∧ c2_4_6.size = 15 ∧
    ∀ x : Fin 10 → Bool, c2_4_6.eval (List.ofFn x) = f2 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 4 && ((x 3 || (x 0 || false)) && true)) || ((x 5 && (((x 0 || (x 7 || false)) || (x 8 || false)) && true)) || false)) || ((x 6 && ((x 1 || (x 8 || false)) && true)) || false)) || ((x 8 && (x 3 && true)) || false)) || ((x 9 && (((x 4 || (x 6 || false)) || (x 7 || false)) && true)) || false)) = f2 x
  simp only [f2,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c2_4_7 : Circuit := ⟨[⟨.or,[4,7]⟩, ⟨.or,[3,0]⟩, ⟨.and,[4,11]⟩, ⟨.or,[0,7]⟩, ⟨.or,[13,8]⟩, ⟨.and,[5,14]⟩, ⟨.or,[1,9]⟩, ⟨.or,[16,8]⟩, ⟨.and,[6,17]⟩, ⟨.and,[8,3]⟩, ⟨.and,[9,10]⟩, ⟨.or,[12,15]⟩, ⟨.or,[21,18]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c2_4_7_valid : c2_4_7.gates.head? = some ⟨.or,[4,7]⟩ ∧
    FanInTwo c2_4_7 ∧ c2_4_7.size = 15 ∧
    ∀ x : Fin 10 → Bool, c2_4_7.eval (List.ofFn x) = f2 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 4 && ((x 3 || (x 0 || false)) && true)) || ((x 5 && (((x 0 || (x 7 || false)) || (x 8 || false)) && true)) || false)) || ((x 6 && (((x 1 || (x 9 || false)) || (x 8 || false)) && true)) || false)) || ((x 8 && (x 3 && true)) || false)) || ((x 9 && ((x 4 || (x 7 || false)) && true)) || false)) = f2 x
  simp only [f2,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c2_4_8 : Circuit := ⟨[⟨.or,[4,8]⟩, ⟨.and,[3,10]⟩, ⟨.or,[0,9]⟩, ⟨.and,[4,12]⟩, ⟨.or,[0,7]⟩, ⟨.or,[14,8]⟩, ⟨.and,[5,15]⟩, ⟨.or,[1,9]⟩, ⟨.or,[17,8]⟩, ⟨.and,[6,18]⟩, ⟨.and,[9,7]⟩, ⟨.or,[11,13]⟩, ⟨.or,[21,16]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c2_4_8_valid : c2_4_8.gates.head? = some ⟨.or,[4,8]⟩ ∧
    FanInTwo c2_4_8 ∧ c2_4_8.size = 15 ∧
    ∀ x : Fin 10 → Bool, c2_4_8.eval (List.ofFn x) = f2 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 3 && ((x 4 || (x 8 || false)) && true)) || ((x 4 && ((x 0 || (x 9 || false)) && true)) || false)) || ((x 5 && (((x 0 || (x 7 || false)) || (x 8 || false)) && true)) || false)) || ((x 6 && (((x 1 || (x 9 || false)) || (x 8 || false)) && true)) || false)) || ((x 9 && (x 7 && true)) || false)) = f2 x
  simp only [f2,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c2_5_6 : Circuit := ⟨[⟨.or,[5,6]⟩, ⟨.or,[3,0]⟩, ⟨.or,[11,9]⟩, ⟨.and,[4,12]⟩, ⟨.or,[0,7]⟩, ⟨.and,[5,14]⟩, ⟨.or,[1,9]⟩, ⟨.and,[6,16]⟩, ⟨.or,[10,3]⟩, ⟨.and,[8,18]⟩, ⟨.and,[9,7]⟩, ⟨.or,[13,15]⟩, ⟨.or,[21,17]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c2_5_6_valid : c2_5_6.gates.head? = some ⟨.or,[5,6]⟩ ∧
    FanInTwo c2_5_6 ∧ c2_5_6.size = 15 ∧
    ∀ x : Fin 10 → Bool, c2_5_6.eval (List.ofFn x) = f2 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 4 && (((x 3 || (x 0 || false)) || (x 9 || false)) && true)) || ((x 5 && ((x 0 || (x 7 || false)) && true)) || false)) || ((x 6 && ((x 1 || (x 9 || false)) && true)) || false)) || ((x 8 && (((x 5 || (x 6 || false)) || (x 3 || false)) && true)) || false)) || ((x 9 && (x 7 && true)) || false)) = f2 x
  simp only [f2,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c2_5_9 : Circuit := ⟨[⟨.or,[5,9]⟩, ⟨.or,[3,0]⟩, ⟨.or,[11,9]⟩, ⟨.and,[4,12]⟩, ⟨.or,[0,8]⟩, ⟨.and,[5,14]⟩, ⟨.or,[1,9]⟩, ⟨.or,[16,8]⟩, ⟨.and,[6,17]⟩, ⟨.and,[7,10]⟩, ⟨.and,[8,3]⟩, ⟨.or,[13,15]⟩, ⟨.or,[21,18]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c2_5_9_valid : c2_5_9.gates.head? = some ⟨.or,[5,9]⟩ ∧
    FanInTwo c2_5_9 ∧ c2_5_9.size = 15 ∧
    ∀ x : Fin 10 → Bool, c2_5_9.eval (List.ofFn x) = f2 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 4 && (((x 3 || (x 0 || false)) || (x 9 || false)) && true)) || ((x 5 && ((x 0 || (x 8 || false)) && true)) || false)) || ((x 6 && (((x 1 || (x 9 || false)) || (x 8 || false)) && true)) || false)) || ((x 7 && ((x 5 || (x 9 || false)) && true)) || false)) || ((x 8 && (x 3 && true)) || false)) = f2 x
  simp only [f2,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c2_6_7 : Circuit := ⟨[⟨.or,[6,7]⟩, ⟨.or,[3,0]⟩, ⟨.or,[11,9]⟩, ⟨.and,[4,12]⟩, ⟨.or,[0,7]⟩, ⟨.or,[14,8]⟩, ⟨.and,[5,15]⟩, ⟨.or,[1,8]⟩, ⟨.and,[6,17]⟩, ⟨.and,[8,3]⟩, ⟨.and,[9,10]⟩, ⟨.or,[13,16]⟩, ⟨.or,[21,18]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c2_6_7_valid : c2_6_7.gates.head? = some ⟨.or,[6,7]⟩ ∧
    FanInTwo c2_6_7 ∧ c2_6_7.size = 15 ∧
    ∀ x : Fin 10 → Bool, c2_6_7.eval (List.ofFn x) = f2 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 4 && (((x 3 || (x 0 || false)) || (x 9 || false)) && true)) || ((x 5 && (((x 0 || (x 7 || false)) || (x 8 || false)) && true)) || false)) || ((x 6 && ((x 1 || (x 8 || false)) && true)) || false)) || ((x 8 && (x 3 && true)) || false)) || ((x 9 && ((x 6 || (x 7 || false)) && true)) || false)) = f2 x
  simp only [f2,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c2_7_8 : Circuit := ⟨[⟨.or,[7,8]⟩, ⟨.or,[3,0]⟩, ⟨.or,[11,9]⟩, ⟨.and,[4,12]⟩, ⟨.or,[10,0]⟩, ⟨.and,[5,14]⟩, ⟨.or,[1,9]⟩, ⟨.or,[16,8]⟩, ⟨.and,[6,17]⟩, ⟨.and,[8,3]⟩, ⟨.and,[9,7]⟩, ⟨.or,[13,15]⟩, ⟨.or,[21,18]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c2_7_8_valid : c2_7_8.gates.head? = some ⟨.or,[7,8]⟩ ∧
    FanInTwo c2_7_8 ∧ c2_7_8.size = 15 ∧
    ∀ x : Fin 10 → Bool, c2_7_8.eval (List.ofFn x) = f2 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 4 && (((x 3 || (x 0 || false)) || (x 9 || false)) && true)) || ((x 5 && (((x 7 || (x 8 || false)) || (x 0 || false)) && true)) || false)) || ((x 6 && (((x 1 || (x 9 || false)) || (x 8 || false)) && true)) || false)) || ((x 8 && (x 3 && true)) || false)) || ((x 9 && (x 7 && true)) || false)) = f2 x
  simp only [f2,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c2_8_9 : Circuit := ⟨[⟨.or,[8,9]⟩, ⟨.or,[3,0]⟩, ⟨.or,[11,9]⟩, ⟨.and,[4,12]⟩, ⟨.or,[0,7]⟩, ⟨.or,[14,8]⟩, ⟨.and,[5,15]⟩, ⟨.or,[10,1]⟩, ⟨.and,[6,17]⟩, ⟨.and,[8,3]⟩, ⟨.and,[9,7]⟩, ⟨.or,[13,16]⟩, ⟨.or,[21,18]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c2_8_9_valid : c2_8_9.gates.head? = some ⟨.or,[8,9]⟩ ∧
    FanInTwo c2_8_9 ∧ c2_8_9.size = 15 ∧
    ∀ x : Fin 10 → Bool, c2_8_9.eval (List.ofFn x) = f2 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 4 && (((x 3 || (x 0 || false)) || (x 9 || false)) && true)) || ((x 5 && (((x 0 || (x 7 || false)) || (x 8 || false)) && true)) || false)) || ((x 6 && (((x 8 || (x 9 || false)) || (x 1 || false)) && true)) || false)) || ((x 8 && (x 3 && true)) || false)) || ((x 9 && (x 7 && true)) || false)) = f2 x
  simp only [f2,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def f3 (x : Fin 10 → Bool) := (x 1 && x 2) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 6) || (x 2 && x 7) || (x 4 && x 9) || (x 5 && x 7) || (x 7 && x 9) || (x 6 && x 9) || (x 6 && x 8) || (x 5 && x 8)
theorem face3 (x : Fin 10 → Bool) : board (![x 0, x 1, x 2, false, x 4, x 5, x 6, x 7, x 8, x 9]) = f3 x := by
  simp [board,f3]
def c3_4_5 : Circuit := ⟨[⟨.or,[4,5]⟩, ⟨.and,[0,10]⟩, ⟨.or,[1,7]⟩, ⟨.and,[2,12]⟩, ⟨.or,[7,8]⟩, ⟨.and,[5,14]⟩, ⟨.or,[1,9]⟩, ⟨.or,[16,8]⟩, ⟨.and,[6,17]⟩, ⟨.or,[4,7]⟩, ⟨.and,[9,19]⟩, ⟨.or,[11,13]⟩, ⟨.or,[21,15]⟩, ⟨.or,[22,18]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c3_4_5_valid : c3_4_5.gates.head? = some ⟨.or,[4,5]⟩ ∧
    FanInTwo c3_4_5 ∧ c3_4_5.size = 15 ∧
    ∀ x : Fin 10 → Bool, c3_4_5.eval (List.ofFn x) = f3 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 0 && ((x 4 || (x 5 || false)) && true)) || ((x 2 && ((x 1 || (x 7 || false)) && true)) || false)) || ((x 5 && ((x 7 || (x 8 || false)) && true)) || false)) || ((x 6 && (((x 1 || (x 9 || false)) || (x 8 || false)) && true)) || false)) || ((x 9 && ((x 4 || (x 7 || false)) && true)) || false)) = f3 x
  simp only [f3,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c3_4_6 : Circuit := ⟨[⟨.or,[4,6]⟩, ⟨.or,[1,7]⟩, ⟨.and,[2,11]⟩, ⟨.and,[4,0]⟩, ⟨.or,[0,7]⟩, ⟨.or,[14,8]⟩, ⟨.and,[5,15]⟩, ⟨.or,[1,8]⟩, ⟨.and,[6,17]⟩, ⟨.or,[10,7]⟩, ⟨.and,[9,19]⟩, ⟨.or,[12,13]⟩, ⟨.or,[21,16]⟩, ⟨.or,[22,18]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c3_4_6_valid : c3_4_6.gates.head? = some ⟨.or,[4,6]⟩ ∧
    FanInTwo c3_4_6 ∧ c3_4_6.size = 15 ∧
    ∀ x : Fin 10 → Bool, c3_4_6.eval (List.ofFn x) = f3 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 2 && ((x 1 || (x 7 || false)) && true)) || ((x 4 && (x 0 && true)) || false)) || ((x 5 && (((x 0 || (x 7 || false)) || (x 8 || false)) && true)) || false)) || ((x 6 && ((x 1 || (x 8 || false)) && true)) || false)) || ((x 9 && (((x 4 || (x 6 || false)) || (x 7 || false)) && true)) || false)) = f3 x
  simp only [f3,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c3_4_7 : Circuit := ⟨[⟨.or,[4,7]⟩, ⟨.or,[1,7]⟩, ⟨.and,[2,11]⟩, ⟨.and,[4,0]⟩, ⟨.or,[0,7]⟩, ⟨.or,[14,8]⟩, ⟨.and,[5,15]⟩, ⟨.or,[1,9]⟩, ⟨.or,[17,8]⟩, ⟨.and,[6,18]⟩, ⟨.and,[9,10]⟩, ⟨.or,[12,13]⟩, ⟨.or,[21,16]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c3_4_7_valid : c3_4_7.gates.head? = some ⟨.or,[4,7]⟩ ∧
    FanInTwo c3_4_7 ∧ c3_4_7.size = 15 ∧
    ∀ x : Fin 10 → Bool, c3_4_7.eval (List.ofFn x) = f3 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 2 && ((x 1 || (x 7 || false)) && true)) || ((x 4 && (x 0 && true)) || false)) || ((x 5 && (((x 0 || (x 7 || false)) || (x 8 || false)) && true)) || false)) || ((x 6 && (((x 1 || (x 9 || false)) || (x 8 || false)) && true)) || false)) || ((x 9 && ((x 4 || (x 7 || false)) && true)) || false)) = f3 x
  simp only [f3,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c3_5_6 : Circuit := ⟨[⟨.or,[5,6]⟩, ⟨.or,[4,5]⟩, ⟨.and,[0,11]⟩, ⟨.or,[2,6]⟩, ⟨.and,[1,13]⟩, ⟨.or,[2,5]⟩, ⟨.or,[15,9]⟩, ⟨.and,[7,16]⟩, ⟨.and,[8,10]⟩, ⟨.or,[4,6]⟩, ⟨.and,[9,19]⟩, ⟨.or,[12,14]⟩, ⟨.or,[21,17]⟩, ⟨.or,[22,18]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c3_5_6_valid : c3_5_6.gates.head? = some ⟨.or,[5,6]⟩ ∧
    FanInTwo c3_5_6 ∧ c3_5_6.size = 15 ∧
    ∀ x : Fin 10 → Bool, c3_5_6.eval (List.ofFn x) = f3 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 0 && ((x 4 || (x 5 || false)) && true)) || ((x 1 && ((x 2 || (x 6 || false)) && true)) || false)) || ((x 7 && (((x 2 || (x 5 || false)) || (x 9 || false)) && true)) || false)) || ((x 8 && ((x 5 || (x 6 || false)) && true)) || false)) || ((x 9 && ((x 4 || (x 6 || false)) && true)) || false)) = f3 x
  simp only [f3,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c3_5_9 : Circuit := ⟨[⟨.or,[5,9]⟩, ⟨.or,[1,7]⟩, ⟨.and,[2,11]⟩, ⟨.or,[0,9]⟩, ⟨.and,[4,13]⟩, ⟨.or,[0,8]⟩, ⟨.and,[5,15]⟩, ⟨.or,[1,9]⟩, ⟨.or,[17,8]⟩, ⟨.and,[6,18]⟩, ⟨.and,[7,10]⟩, ⟨.or,[12,14]⟩, ⟨.or,[21,16]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c3_5_9_valid : c3_5_9.gates.head? = some ⟨.or,[5,9]⟩ ∧
    FanInTwo c3_5_9 ∧ c3_5_9.size = 15 ∧
    ∀ x : Fin 10 → Bool, c3_5_9.eval (List.ofFn x) = f3 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 2 && ((x 1 || (x 7 || false)) && true)) || ((x 4 && ((x 0 || (x 9 || false)) && true)) || false)) || ((x 5 && ((x 0 || (x 8 || false)) && true)) || false)) || ((x 6 && (((x 1 || (x 9 || false)) || (x 8 || false)) && true)) || false)) || ((x 7 && ((x 5 || (x 9 || false)) && true)) || false)) = f3 x
  simp only [f3,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c3_6_7 : Circuit := ⟨[⟨.or,[6,7]⟩, ⟨.or,[1,7]⟩, ⟨.and,[2,11]⟩, ⟨.or,[0,9]⟩, ⟨.and,[4,13]⟩, ⟨.or,[0,7]⟩, ⟨.or,[15,8]⟩, ⟨.and,[5,16]⟩, ⟨.or,[1,8]⟩, ⟨.and,[6,18]⟩, ⟨.and,[9,10]⟩, ⟨.or,[12,14]⟩, ⟨.or,[21,17]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c3_6_7_valid : c3_6_7.gates.head? = some ⟨.or,[6,7]⟩ ∧
    FanInTwo c3_6_7 ∧ c3_6_7.size = 15 ∧
    ∀ x : Fin 10 → Bool, c3_6_7.eval (List.ofFn x) = f3 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 2 && ((x 1 || (x 7 || false)) && true)) || ((x 4 && ((x 0 || (x 9 || false)) && true)) || false)) || ((x 5 && (((x 0 || (x 7 || false)) || (x 8 || false)) && true)) || false)) || ((x 6 && ((x 1 || (x 8 || false)) && true)) || false)) || ((x 9 && ((x 6 || (x 7 || false)) && true)) || false)) = f3 x
  simp only [f3,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c3_7_8 : Circuit := ⟨[⟨.or,[7,8]⟩, ⟨.or,[1,7]⟩, ⟨.and,[2,11]⟩, ⟨.or,[0,9]⟩, ⟨.and,[4,13]⟩, ⟨.or,[10,0]⟩, ⟨.and,[5,15]⟩, ⟨.or,[1,9]⟩, ⟨.or,[17,8]⟩, ⟨.and,[6,18]⟩, ⟨.and,[9,7]⟩, ⟨.or,[12,14]⟩, ⟨.or,[21,16]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c3_7_8_valid : c3_7_8.gates.head? = some ⟨.or,[7,8]⟩ ∧
    FanInTwo c3_7_8 ∧ c3_7_8.size = 15 ∧
    ∀ x : Fin 10 → Bool, c3_7_8.eval (List.ofFn x) = f3 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 2 && ((x 1 || (x 7 || false)) && true)) || ((x 4 && ((x 0 || (x 9 || false)) && true)) || false)) || ((x 5 && (((x 7 || (x 8 || false)) || (x 0 || false)) && true)) || false)) || ((x 6 && (((x 1 || (x 9 || false)) || (x 8 || false)) && true)) || false)) || ((x 9 && (x 7 && true)) || false)) = f3 x
  simp only [f3,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
def c3_8_9 : Circuit := ⟨[⟨.or,[8,9]⟩, ⟨.or,[1,7]⟩, ⟨.and,[2,11]⟩, ⟨.or,[0,9]⟩, ⟨.and,[4,13]⟩, ⟨.or,[0,7]⟩, ⟨.or,[15,8]⟩, ⟨.and,[5,16]⟩, ⟨.or,[10,1]⟩, ⟨.and,[6,18]⟩, ⟨.and,[9,7]⟩, ⟨.or,[12,14]⟩, ⟨.or,[21,17]⟩, ⟨.or,[22,19]⟩, ⟨.or,[23,20]⟩],24⟩
theorem c3_8_9_valid : c3_8_9.gates.head? = some ⟨.or,[8,9]⟩ ∧
    FanInTwo c3_8_9 ∧ c3_8_9.size = 15 ∧
    ∀ x : Fin 10 → Bool, c3_8_9.eval (List.ofFn x) = f3 x := by
  refine ⟨rfl,legal (by decide +kernel),rfl,?_⟩
  intro x
  change (((((x 2 && ((x 1 || (x 7 || false)) && true)) || ((x 4 && ((x 0 || (x 9 || false)) && true)) || false)) || ((x 5 && (((x 0 || (x 7 || false)) || (x 8 || false)) && true)) || false)) || ((x 6 && (((x 8 || (x 9 || false)) || (x 1 || false)) && true)) || false)) || ((x 9 && (x 7 && true)) || false)) = f3 x
  simp only [f3,Bool.and_true,Bool.or_false,Bool.and_or_distrib_left,Bool.and_or_distrib_right]
  ac_rfl
end PEqualNP.Outside.L_meta_9822.FirstCofactorControls
