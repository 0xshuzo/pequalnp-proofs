import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17864.Dirty
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev I := Fin 13
def D : Finset I := {0,1,3,9}
def rows : List (I × List I) := [(0,[0, 1, 3, 9]),(1,[1, 2, 4, 10]),(2,[2, 3, 5, 11]),(3,[3, 4, 6, 12]),(4,[4, 5, 7, 0]),(5,[5, 6, 8, 1]),(6,[6, 7, 9, 2]),(7,[7, 8, 10, 3]),(8,[8, 9, 11, 4]),(9,[9, 10, 12, 5]),(10,[10, 11, 0, 6]),(11,[11, 12, 1, 7]),(12,[12, 0, 2, 8])]
def C : Circuit := ⟨[⟨.or,[0,4]⟩,⟨.and,[26,27]⟩,⟨.or,[3,9]⟩,⟨.or,[1,29]⟩,⟨.or,[28,30]⟩,⟨.and,[13,31]⟩,⟨.or,[4,10]⟩,⟨.or,[2,33]⟩,⟨.or,[1,34]⟩,⟨.and,[14,35]⟩,⟨.or,[5,11]⟩,⟨.or,[3,37]⟩,⟨.or,[2,38]⟩,⟨.and,[15,39]⟩,⟨.or,[6,12]⟩,⟨.or,[4,41]⟩,⟨.or,[3,42]⟩,⟨.and,[16,43]⟩,⟨.or,[7,28]⟩,⟨.or,[5,45]⟩,⟨.or,[4,46]⟩,⟨.and,[17,47]⟩,⟨.or,[8,1]⟩,⟨.or,[6,49]⟩,⟨.or,[5,50]⟩,⟨.and,[18,51]⟩,⟨.or,[9,2]⟩,⟨.or,[7,53]⟩,⟨.or,[6,54]⟩,⟨.and,[19,55]⟩,⟨.or,[10,3]⟩,⟨.or,[8,57]⟩,⟨.or,[7,58]⟩,⟨.and,[20,59]⟩,⟨.or,[11,4]⟩,⟨.or,[9,61]⟩,⟨.or,[8,62]⟩,⟨.and,[21,63]⟩,⟨.or,[12,5]⟩,⟨.or,[10,65]⟩,⟨.or,[9,66]⟩,⟨.and,[22,67]⟩,⟨.or,[0,6]⟩,⟨.or,[11,69]⟩,⟨.or,[10,70]⟩,⟨.and,[23,71]⟩,⟨.or,[1,7]⟩,⟨.or,[12,73]⟩,⟨.or,[11,74]⟩,⟨.and,[24,75]⟩,⟨.or,[2,8]⟩,⟨.or,[0,77]⟩,⟨.or,[12,78]⟩,⟨.and,[25,79]⟩,⟨.or,[76,80]⟩,⟨.or,[72,81]⟩,⟨.or,[68,82]⟩,⟨.or,[64,83]⟩,⟨.or,[60,84]⟩,⟨.or,[56,85]⟩,⟨.or,[52,86]⟩,⟨.or,[48,87]⟩,⟨.or,[44,88]⟩,⟨.or,[40,89]⟩,⟨.or,[36,90]⟩,⟨.or,[32,91]⟩],92⟩
def ext (x : List Bool) := x ++ [([0,1] : List Nat).any fun i => x.getD i false]
def inputs (P L : I → Bool) := List.ofFn P ++ List.ofFn L
def O (a b : Bool) := GateOp.or.eval [a,b]
def A (a b : Bool) := GateOp.and.eval [a,b]
theorem orBool (a b : Bool) : O a b=(a||b) := by cases a <;> cases b <;> rfl
theorem andBool (a b : Bool) : A a b=(a&&b) := by cases a <;> cases b <;> rfl
def expanded (P L : I → Bool) := (O (A (L 0) (O (A (O (P 0) (P 1)) (O (P 0) (P 4))) (O (P 1) (O (P 3) (P 9))))) (O (A (L 1) (O (P 1) (O (P 2) (O (P 4) (P 10))))) (O (A (L 2) (O (P 2) (O (P 3) (O (P 5) (P 11))))) (O (A (L 3) (O (P 3) (O (P 4) (O (P 6) (P 12))))) (O (A (L 4) (O (P 4) (O (P 5) (O (P 7) (A (O (P 0) (P 1)) (O (P 0) (P 4))))))) (O (A (L 5) (O (P 5) (O (P 6) (O (P 8) (P 1))))) (O (A (L 6) (O (P 6) (O (P 7) (O (P 9) (P 2))))) (O (A (L 7) (O (P 7) (O (P 8) (O (P 10) (P 3))))) (O (A (L 8) (O (P 8) (O (P 9) (O (P 11) (P 4))))) (O (A (L 9) (O (P 9) (O (P 10) (O (P 12) (P 5))))) (O (A (L 10) (O (P 10) (O (P 11) (O (P 0) (P 6))))) (O (A (L 11) (O (P 11) (O (P 12) (O (P 1) (P 7))))) (A (L 12) (O (P 12) (O (P 0) (O (P 2) (P 8)))))))))))))))))
def target (P L : I → Bool) := rows.any fun q => L q.1 && q.2.any P

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem evalExpanded (P L : I → Bool) : C.eval (ext (inputs P L))=expanded P L := by
  let u26 := O (P 0) (P 1)
  let u27 := O (P 0) (P 4)
  let u28 := A u26 u27
  let u29 := O (P 3) (P 9)
  let u30 := O (P 1) u29
  let u31 := O u28 u30
  let u32 := A (L 0) u31
  let u33 := O (P 4) (P 10)
  let u34 := O (P 2) u33
  let u35 := O (P 1) u34
  let u36 := A (L 1) u35
  let u37 := O (P 5) (P 11)
  let u38 := O (P 3) u37
  let u39 := O (P 2) u38
  let u40 := A (L 2) u39
  let u41 := O (P 6) (P 12)
  let u42 := O (P 4) u41
  let u43 := O (P 3) u42
  let u44 := A (L 3) u43
  let u45 := O (P 7) u28
  let u46 := O (P 5) u45
  let u47 := O (P 4) u46
  let u48 := A (L 4) u47
  let u49 := O (P 8) (P 1)
  let u50 := O (P 6) u49
  let u51 := O (P 5) u50
  let u52 := A (L 5) u51
  let u53 := O (P 9) (P 2)
  let u54 := O (P 7) u53
  let u55 := O (P 6) u54
  let u56 := A (L 6) u55
  let u57 := O (P 10) (P 3)
  let u58 := O (P 8) u57
  let u59 := O (P 7) u58
  let u60 := A (L 7) u59
  let u61 := O (P 11) (P 4)
  let u62 := O (P 9) u61
  let u63 := O (P 8) u62
  let u64 := A (L 8) u63
  let u65 := O (P 12) (P 5)
  let u66 := O (P 10) u65
  let u67 := O (P 9) u66
  let u68 := A (L 9) u67
  let u69 := O (P 0) (P 6)
  let u70 := O (P 11) u69
  let u71 := O (P 10) u70
  let u72 := A (L 10) u71
  let u73 := O (P 1) (P 7)
  let u74 := O (P 12) u73
  let u75 := O (P 11) u74
  let u76 := A (L 11) u75
  let u77 := O (P 2) (P 8)
  let u78 := O (P 0) u77
  let u79 := O (P 12) u78
  let u80 := A (L 12) u79
  let u81 := O u76 u80
  let u82 := O u72 u81
  let u83 := O u68 u82
  let u84 := O u64 u83
  let u85 := O u60 u84
  let u86 := O u56 u85
  let u87 := O u52 u86
  let u88 := O u48 u87
  let u89 := O u44 u88
  let u90 := O u40 u89
  let u91 := O u36 u90
  let u92 := O u32 u91
  let values : List Bool := [(P 0),(P 1),(P 2),(P 3),(P 4),(P 5),(P 6),(P 7),(P 8),(P 9),(P 10),(P 11),(P 12),(L 0),(L 1),(L 2),(L 3),(L 4),(L 5),(L 6),(L 7),(L 8),(L 9),(L 10),(L 11),(L 12),u26,u27,u28,u29,u30,u31,u32,u33,u34,u35,u36,u37,u38,u39,u40,u41,u42,u43,u44,u45,u46,u47,u48,u49,u50,u51,u52,u53,u54,u55,u56,u57,u58,u59,u60,u61,u62,u63,u64,u65,u66,u67,u68,u69,u70,u71,u72,u73,u74,u75,u76,u77,u78,u79,u80,u81,u82,u83,u84,u85,u86,u87,u88,u89,u90,u91,u92]
  let step := fun (w : List Bool) (g : Gate) => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
  have h27 : step (values.take 27) (⟨.or,[0,4]⟩ : Gate) = values.take 28 := by rfl
  have h28 : step (values.take 28) (⟨.and,[26,27]⟩ : Gate) = values.take 29 := by rfl
  have h29 : step (values.take 29) (⟨.or,[3,9]⟩ : Gate) = values.take 30 := by rfl
  have h30 : step (values.take 30) (⟨.or,[1,29]⟩ : Gate) = values.take 31 := by rfl
  have h31 : step (values.take 31) (⟨.or,[28,30]⟩ : Gate) = values.take 32 := by rfl
  have h32 : step (values.take 32) (⟨.and,[13,31]⟩ : Gate) = values.take 33 := by rfl
  have h33 : step (values.take 33) (⟨.or,[4,10]⟩ : Gate) = values.take 34 := by rfl
  have h34 : step (values.take 34) (⟨.or,[2,33]⟩ : Gate) = values.take 35 := by rfl
  have h35 : step (values.take 35) (⟨.or,[1,34]⟩ : Gate) = values.take 36 := by rfl
  have h36 : step (values.take 36) (⟨.and,[14,35]⟩ : Gate) = values.take 37 := by rfl
  have h37 : step (values.take 37) (⟨.or,[5,11]⟩ : Gate) = values.take 38 := by rfl
  have h38 : step (values.take 38) (⟨.or,[3,37]⟩ : Gate) = values.take 39 := by rfl
  have h39 : step (values.take 39) (⟨.or,[2,38]⟩ : Gate) = values.take 40 := by rfl
  have h40 : step (values.take 40) (⟨.and,[15,39]⟩ : Gate) = values.take 41 := by rfl
  have h41 : step (values.take 41) (⟨.or,[6,12]⟩ : Gate) = values.take 42 := by rfl
  have h42 : step (values.take 42) (⟨.or,[4,41]⟩ : Gate) = values.take 43 := by rfl
  have h43 : step (values.take 43) (⟨.or,[3,42]⟩ : Gate) = values.take 44 := by rfl
  have h44 : step (values.take 44) (⟨.and,[16,43]⟩ : Gate) = values.take 45 := by rfl
  have h45 : step (values.take 45) (⟨.or,[7,28]⟩ : Gate) = values.take 46 := by rfl
  have h46 : step (values.take 46) (⟨.or,[5,45]⟩ : Gate) = values.take 47 := by rfl
  have h47 : step (values.take 47) (⟨.or,[4,46]⟩ : Gate) = values.take 48 := by rfl
  have h48 : step (values.take 48) (⟨.and,[17,47]⟩ : Gate) = values.take 49 := by rfl
  have h49 : step (values.take 49) (⟨.or,[8,1]⟩ : Gate) = values.take 50 := by rfl
  have h50 : step (values.take 50) (⟨.or,[6,49]⟩ : Gate) = values.take 51 := by rfl
  have h51 : step (values.take 51) (⟨.or,[5,50]⟩ : Gate) = values.take 52 := by rfl
  have h52 : step (values.take 52) (⟨.and,[18,51]⟩ : Gate) = values.take 53 := by rfl
  have h53 : step (values.take 53) (⟨.or,[9,2]⟩ : Gate) = values.take 54 := by rfl
  have h54 : step (values.take 54) (⟨.or,[7,53]⟩ : Gate) = values.take 55 := by rfl
  have h55 : step (values.take 55) (⟨.or,[6,54]⟩ : Gate) = values.take 56 := by rfl
  have h56 : step (values.take 56) (⟨.and,[19,55]⟩ : Gate) = values.take 57 := by rfl
  have h57 : step (values.take 57) (⟨.or,[10,3]⟩ : Gate) = values.take 58 := by rfl
  have h58 : step (values.take 58) (⟨.or,[8,57]⟩ : Gate) = values.take 59 := by rfl
  have h59 : step (values.take 59) (⟨.or,[7,58]⟩ : Gate) = values.take 60 := by rfl
  have h60 : step (values.take 60) (⟨.and,[20,59]⟩ : Gate) = values.take 61 := by rfl
  have h61 : step (values.take 61) (⟨.or,[11,4]⟩ : Gate) = values.take 62 := by rfl
  have h62 : step (values.take 62) (⟨.or,[9,61]⟩ : Gate) = values.take 63 := by rfl
  have h63 : step (values.take 63) (⟨.or,[8,62]⟩ : Gate) = values.take 64 := by rfl
  have h64 : step (values.take 64) (⟨.and,[21,63]⟩ : Gate) = values.take 65 := by rfl
  have h65 : step (values.take 65) (⟨.or,[12,5]⟩ : Gate) = values.take 66 := by rfl
  have h66 : step (values.take 66) (⟨.or,[10,65]⟩ : Gate) = values.take 67 := by rfl
  have h67 : step (values.take 67) (⟨.or,[9,66]⟩ : Gate) = values.take 68 := by rfl
  have h68 : step (values.take 68) (⟨.and,[22,67]⟩ : Gate) = values.take 69 := by rfl
  have h69 : step (values.take 69) (⟨.or,[0,6]⟩ : Gate) = values.take 70 := by rfl
  have h70 : step (values.take 70) (⟨.or,[11,69]⟩ : Gate) = values.take 71 := by rfl
  have h71 : step (values.take 71) (⟨.or,[10,70]⟩ : Gate) = values.take 72 := by rfl
  have h72 : step (values.take 72) (⟨.and,[23,71]⟩ : Gate) = values.take 73 := by rfl
  have h73 : step (values.take 73) (⟨.or,[1,7]⟩ : Gate) = values.take 74 := by rfl
  have h74 : step (values.take 74) (⟨.or,[12,73]⟩ : Gate) = values.take 75 := by rfl
  have h75 : step (values.take 75) (⟨.or,[11,74]⟩ : Gate) = values.take 76 := by rfl
  have h76 : step (values.take 76) (⟨.and,[24,75]⟩ : Gate) = values.take 77 := by rfl
  have h77 : step (values.take 77) (⟨.or,[2,8]⟩ : Gate) = values.take 78 := by rfl
  have h78 : step (values.take 78) (⟨.or,[0,77]⟩ : Gate) = values.take 79 := by rfl
  have h79 : step (values.take 79) (⟨.or,[12,78]⟩ : Gate) = values.take 80 := by rfl
  have h80 : step (values.take 80) (⟨.and,[25,79]⟩ : Gate) = values.take 81 := by rfl
  have h81 : step (values.take 81) (⟨.or,[76,80]⟩ : Gate) = values.take 82 := by rfl
  have h82 : step (values.take 82) (⟨.or,[72,81]⟩ : Gate) = values.take 83 := by rfl
  have h83 : step (values.take 83) (⟨.or,[68,82]⟩ : Gate) = values.take 84 := by rfl
  have h84 : step (values.take 84) (⟨.or,[64,83]⟩ : Gate) = values.take 85 := by rfl
  have h85 : step (values.take 85) (⟨.or,[60,84]⟩ : Gate) = values.take 86 := by rfl
  have h86 : step (values.take 86) (⟨.or,[56,85]⟩ : Gate) = values.take 87 := by rfl
  have h87 : step (values.take 87) (⟨.or,[52,86]⟩ : Gate) = values.take 88 := by rfl
  have h88 : step (values.take 88) (⟨.or,[48,87]⟩ : Gate) = values.take 89 := by rfl
  have h89 : step (values.take 89) (⟨.or,[44,88]⟩ : Gate) = values.take 90 := by rfl
  have h90 : step (values.take 90) (⟨.or,[40,89]⟩ : Gate) = values.take 91 := by rfl
  have h91 : step (values.take 91) (⟨.or,[36,90]⟩ : Gate) = values.take 92 := by rfl
  have h92 : step (values.take 92) (⟨.or,[32,91]⟩ : Gate) = values.take 93 := by rfl
  have init : ext (inputs P L)=values.take 27 := by rfl
  change (C.gates.foldl step (ext (inputs P L))).getD 92 false = _
  rw [init]
  unfold C
  rw [List.foldl_cons,h27,List.foldl_cons,h28,List.foldl_cons,h29,List.foldl_cons,h30]
  rw [List.foldl_cons,h31,List.foldl_cons,h32,List.foldl_cons,h33,List.foldl_cons,h34]
  rw [List.foldl_cons,h35,List.foldl_cons,h36,List.foldl_cons,h37,List.foldl_cons,h38]
  rw [List.foldl_cons,h39,List.foldl_cons,h40,List.foldl_cons,h41,List.foldl_cons,h42]
  rw [List.foldl_cons,h43,List.foldl_cons,h44,List.foldl_cons,h45,List.foldl_cons,h46]
  rw [List.foldl_cons,h47,List.foldl_cons,h48,List.foldl_cons,h49,List.foldl_cons,h50]
  rw [List.foldl_cons,h51,List.foldl_cons,h52,List.foldl_cons,h53,List.foldl_cons,h54]
  rw [List.foldl_cons,h55,List.foldl_cons,h56,List.foldl_cons,h57,List.foldl_cons,h58]
  rw [List.foldl_cons,h59,List.foldl_cons,h60,List.foldl_cons,h61,List.foldl_cons,h62]
  rw [List.foldl_cons,h63,List.foldl_cons,h64,List.foldl_cons,h65,List.foldl_cons,h66]
  rw [List.foldl_cons,h67,List.foldl_cons,h68,List.foldl_cons,h69,List.foldl_cons,h70]
  rw [List.foldl_cons,h71,List.foldl_cons,h72,List.foldl_cons,h73,List.foldl_cons,h74]
  rw [List.foldl_cons,h75,List.foldl_cons,h76,List.foldl_cons,h77,List.foldl_cons,h78]
  rw [List.foldl_cons,h79,List.foldl_cons,h80,List.foldl_cons,h81,List.foldl_cons,h82]
  rw [List.foldl_cons,h83,List.foldl_cons,h84,List.foldl_cons,h85,List.foldl_cons,h86]
  rw [List.foldl_cons,h87,List.foldl_cons,h88,List.foldl_cons,h89,List.foldl_cons,h90]
  rw [List.foldl_cons,h91,List.foldl_cons,h92]
  rfl

theorem circuitEval (P L : I → Bool) : C.eval (ext (inputs P L)) = target P L := by
  rw [evalExpanded]
  cases h : P 0 <;> cases j : P 1 <;> cases i : P 4 <;>
    simp [expanded,orBool,andBool,target,rows,h,j,i]

def legal (g : Gate) : Bool :=
  (match g.op with | .and | .or => true | _ => false) && decide (g.inputs.length ≤ 2)
theorem monotone : Monotone2 C := by
  intro g hg
  have all : C.gates.all legal = true := by decide +kernel
  have h := List.all_eq_true.mp all g hg
  cases e : g.op <;> simp [legal,e] at h ⊢ <;> exact h
theorem back : ∀ i : Fin C.gates.length, ∀ w ∈ (C.gates.get i).inputs, w<27+i.val := by decide +kernel
theorem size : C.size=66 := rfl

set_option maxRecDepth 8192 in
theorem positively : ∀ p l : I, p-l∈D →
    target (fun j=>decide (j=p)) (fun j=>decide (j=l))=true := by decide +kernel
theorem members : ∀ q∈rows, ∀ p∈q.2,p-q.1∈D := by decide +kernel
theorem positive (p l : I) (h : p-l∈D) :
    C.eval (ext (inputs (fun j=>decide (j=p)) (fun j=>decide (j=l))))=true :=
  (circuitEval _ _).trans (positively p l h)
theorem negative (Q : Finset I) : C.eval (ext (inputs (fun p=>decide (p∈Q))
    (fun l=>decide (∀ p∈Q,p-l∉D))))=false := by
  rw [circuitEval]
  cases h : target (fun p=>decide (p∈Q)) (fun l=>decide (∀ p∈Q,p-l∉D)) with
  | false => rfl
  | true =>
    simp only [target,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨q,hq,none,p,hp,hin⟩ := h
    exact (none p hin (members q hq p hp)).elim

attribute [local instance] PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
def mark (raw : List Bool) := (C.wires (ext raw)).getD 28 false
def patch (g : Gate) : Circuit := ⟨C.gates.set 1 g,C.output⟩
def quadr (Q : Finset I) := Q.card=4 ∧ ∀ l : I, (Q.filter fun p=>p-l∈D).card≤2
instance (Q : Finset I) : Decidable (quadr Q) := inferInstanceAs (Decidable (_ ∧ _))
def negRow (Q : Finset I) := inputs (fun i=>decide (i∈Q)) (fun l=>decide (∀i∈Q,i-l∉D))
def flag (p l : I) := inputs (fun i=>decide (i=p)) (fun i=>decide (i=l))
theorem structural :
    (¬∃ (j : Fin C.gates.length), ∃ w∈(C.gates.get j).inputs,
      (C.gates.get j).op=.and ∧ 27≤w ∧ ∃ i : Fin C.gates.length,
        w=27+i.val ∧ (C.gates.get i).op=.and) ∧
    (PEqualNP.MetaComplexity.NestedCover.gateAt C (C.size-1)).op=.or := by decide +kernel
theorem critical_flags :
    (patch ⟨.or,[]⟩).eval (ext (flag 0 0)) = false ∧
    (patch ⟨.or,[]⟩).eval (ext (flag 0 4)) = false := by decide +kernel
theorem dirtyExample : let Q : Finset I := {0,1,2,5}; quadr Q ∧ mark (negRow Q) = true := by decide +kernel
theorem leftExample : let Q : Finset I := {1,2,3,6}; quadr Q ∧ (patch ⟨.or,[26]⟩).eval (ext (negRow Q)) = true := by decide +kernel
theorem rightExample : let Q : Finset I := {2,4,5,6}; quadr Q ∧ (patch ⟨.or,[27]⟩).eval (ext (negRow Q)) = true := by decide +kernel
end PEqualNP.Outside.L_meta_17864.Dirty
