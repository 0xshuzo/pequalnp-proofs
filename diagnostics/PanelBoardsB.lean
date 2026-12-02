import PEqualNP.Defs
namespace Panel18862
abbrev V (r : Nat) := Fin r → Bool
def word {r : Nat} (w : Nat) : V r := fun i => w.testBit i.val
def meet {r} (a b : V r) : V r := fun i => a i && b i
def join {r} (a b : V r) : V r := fun i => a i || b i
abbrev Instr := Bool × Nat × Nat
def applyGate {r} (bank : List (V r)) (g : Instr) : V r :=
  let a := bank.getD g.2.1 (word 0)
  let b := bank.getD g.2.2 (word 0)
  if g.1 then meet a b else join a b
def run {r} (xs : List (V r)) (P : List Instr) : List (V r) :=
  P.foldl (fun bank g => bank ++ [applyGate bank g]) xs
def edge (v : Nat) : Bool := (List.range 13).any fun i => (List.range 13).any fun j =>
  decide ((i+j)%13 ∈ ([0,1,3,9] : List Nat)) && v.testBit i && v.testBit (13+j)
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000

namespace One
abbrev W := V 7
def boards : List Nat := [262160, 8209, 8210, 8216, 8720, 8208, 539]
def raw : List W := (List.range 26).map (fun i j => (boards.getD j.val 0).testBit i)
def oldGates : List Instr := [(false,1,2), (false,26,4), (false,27,10), (true,25,28), (false,2,3), (false,30,5), (false,31,11), (true,24,32), (false,3,4), (false,34,6), (false,35,12), (true,23,36), (false,4,5), (false,38,7), (false,39,0), (true,22,40), (false,5,6), (false,42,8), (false,43,1), (true,21,44), (false,6,7), (false,46,9), (false,47,2), (true,20,48), (false,7,8), (false,50,10), (false,51,3), (true,19,52), (false,8,9), (false,54,11), (false,55,4), (true,18,56), (false,9,10), (false,58,12), (false,59,5), (true,17,60), (false,10,11), (false,62,0), (false,63,6), (true,16,64), (false,11,12), (false,66,1), (false,67,7), (true,15,68), (false,12,0), (false,70,2), (false,71,8), (true,14,72), (false,29,33), (false,74,37), (false,75,41), (false,76,45), (false,77,49), (false,78,53), (false,79,57), (false,80,61), (false,81,65), (false,82,69), (false,83,73)]
def idx : Fin 5 → Nat := fun i => ([62, 66, 68, 72, 80] : List Nat).getD i.val 0
def pair : Fin 5 → (Fin 7 × Fin 7) := fun i =>
  ([(1,6), (1,5), (2,5), (3,5), (4,5)] : List (Fin 7 × Fin 7)).getD i.val (0,0)
def bank : List Nat := [0, 1, 62, 66, 68, 72, 80, 127]
def pool : Finset W := (bank.map word).toFinset
def target : W := word 31
theorem edge_bind (j : Fin 7) : edge (boards.getD j.val 0) = target j := by
  exact (by decide +kernel : ∀ j : Fin 7, edge (boards.getD j.val 0) = target j) j
theorem distinct : Function.Injective (fun i : Fin 5 => (word (idx i) : W)) := by
  exact (by decide +kernel : ∀ i j : Fin 5, (word (idx i) : W) = word (idx j) → i = j)
theorem domain (i : Fin 5) (w : W) (hw : w ∈ pool)
    (hp : w (pair i).1 = true) (hn : w (pair i).2 = false) : w = word (idx i) := by
  have h : ∀ i : Fin 5, ∀ x ∈ bank, (word x : W) (pair i).1 = true →
      (word x : W) (pair i).2 = false → (word x : W) = word (idx i) := by decide +kernel
  have m : w ∈ bank.map word := List.mem_toFinset.mp hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  exact h i x hx hp hn
theorem raw_cold : ∀ i : Fin 5, (word (idx i) : W) 0 = false := by decide +kernel
theorem target_data : target 0 = true ∧ ∀ i : Fin 5, target (pair i).1 = true ∧ target (pair i).2 = false := by decide +kernel
theorem prefix_size : oldGates.length = 59 := by decide +kernel
theorem prefix_bound : ∀ v ∈ (run raw oldGates ++ [word 0,word 127]), v ∈ pool := by decide +kernel
end One

namespace Two
abbrev W := V 13
def boards : List Nat := [262160, 8209, 8210, 8216, 8720, 16401, 16404, 16656, 20496, 24592, 16922, 12564, 4895]
def raw : List W := (List.range 26).map (fun i j => (boards.getD j.val 0).testBit i)
def oldGates : List Instr := [(false,1,2), (false,26,4), (false,27,10), (true,25,28), (false,2,3), (false,30,5), (false,31,11), (true,24,32), (false,3,4), (false,34,6), (false,35,12), (true,23,36), (false,4,5), (false,38,7), (false,39,0), (true,22,40), (false,5,6), (false,42,8), (false,43,1), (true,21,44), (false,6,7), (false,46,9), (false,47,2), (true,20,48), (false,7,8), (false,50,10), (false,51,3), (true,19,52), (false,8,9), (false,54,11), (false,55,4), (true,18,56), (false,9,10), (false,58,12), (false,59,5), (true,17,60), (false,10,11), (false,62,0), (false,63,6), (true,16,64), (false,11,12), (false,66,1), (false,67,7), (true,15,68), (false,29,33), (false,70,37), (false,71,41), (false,72,45), (false,73,49), (false,74,53), (false,75,57), (false,76,61), (false,77,65), (false,78,69)]
def idx : Fin 9 → Nat := fun i => ([2590, 2016, 4130, 5124, 5128, 5136, 6208, 6272, 6400] : List Nat).getD i.val 0
def pair : Fin 9 → (Fin 13 × Fin 13) := fun i =>
  ([(1,12), (5,12), (1,9), (2,11), (3,11), (4,11), (6,10), (7,10), (8,10)] : List (Fin 13 × Fin 13)).getD i.val (0,0)
def bank : List Nat := [0, 1, 2016, 2590, 4130, 5124, 5128, 5136, 6208, 6272, 6400, 7236, 7240, 7248, 7300, 7304, 7312, 7428, 7432, 7440, 8191]
def pool : Finset W := (bank.map word).toFinset
def target : W := word 511
theorem edge_bind (j : Fin 13) : edge (boards.getD j.val 0) = target j := by
  exact (by decide +kernel : ∀ j : Fin 13, edge (boards.getD j.val 0) = target j) j
theorem distinct : Function.Injective (fun i : Fin 9 => (word (idx i) : W)) := by
  exact (by decide +kernel : ∀ i j : Fin 9, (word (idx i) : W) = word (idx j) → i = j)
theorem domain (i : Fin 9) (w : W) (hw : w ∈ pool)
    (hp : w (pair i).1 = true) (hn : w (pair i).2 = false) : w = word (idx i) := by
  have h : ∀ i : Fin 9, ∀ x ∈ bank, (word x : W) (pair i).1 = true →
      (word x : W) (pair i).2 = false → (word x : W) = word (idx i) := by decide +kernel
  have m : w ∈ bank.map word := List.mem_toFinset.mp hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  exact h i x hx hp hn
theorem raw_cold : ∀ i : Fin 9, (word (idx i) : W) 0 = false := by decide +kernel
theorem target_data : target 0 = true ∧ ∀ i : Fin 9, target (pair i).1 = true ∧ target (pair i).2 = false := by decide +kernel
theorem prefix_size : oldGates.length = 54 := by decide +kernel
theorem prefix_bound : ∀ v ∈ (run raw oldGates ++ [word 0,word 8191]), v ∈ pool := by decide +kernel
end Two
end Panel18862
