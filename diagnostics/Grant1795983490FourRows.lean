import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17864.Major
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev I := Fin 13
def D : Finset I := {0,1,3,9}
def rows : List (I × List I) := [(0,[0, 1, 3, 9]),(1,[1, 2, 4, 10]),(2,[2, 3, 5, 11]),(3,[3, 4, 6, 12]),(4,[4, 5, 7, 0]),(5,[5, 6, 8, 1]),(6,[6, 7, 9, 2]),(7,[7, 8, 10, 3]),(8,[8, 9, 11, 4]),(9,[9, 10, 12, 5]),(10,[10, 11, 0, 6]),(11,[11, 12, 1, 7]),(12,[12, 0, 2, 8])]
def C : Circuit := ⟨[⟨.or,[2,13]⟩,⟨.and,[26,27]⟩,⟨.or,[28,3]⟩,⟨.or,[0,2]⟩,⟨.and,[29,30]⟩,⟨.or,[3,9]⟩,⟨.or,[1,32]⟩,⟨.or,[31,33]⟩,⟨.and,[13,34]⟩,⟨.or,[4,10]⟩,⟨.or,[2,36]⟩,⟨.or,[1,37]⟩,⟨.and,[14,38]⟩,⟨.or,[5,11]⟩,⟨.or,[3,40]⟩,⟨.or,[31,41]⟩,⟨.and,[15,42]⟩,⟨.or,[6,12]⟩,⟨.or,[4,44]⟩,⟨.or,[3,45]⟩,⟨.and,[16,46]⟩,⟨.or,[7,0]⟩,⟨.or,[5,48]⟩,⟨.or,[4,49]⟩,⟨.and,[17,50]⟩,⟨.or,[8,1]⟩,⟨.or,[6,52]⟩,⟨.or,[5,53]⟩,⟨.and,[18,54]⟩,⟨.or,[9,2]⟩,⟨.or,[7,56]⟩,⟨.or,[6,57]⟩,⟨.and,[19,58]⟩,⟨.or,[10,3]⟩,⟨.or,[8,60]⟩,⟨.or,[7,61]⟩,⟨.and,[20,62]⟩,⟨.or,[11,4]⟩,⟨.or,[9,64]⟩,⟨.or,[8,65]⟩,⟨.and,[21,66]⟩,⟨.or,[12,5]⟩,⟨.or,[10,68]⟩,⟨.or,[9,69]⟩,⟨.and,[22,70]⟩,⟨.or,[0,6]⟩,⟨.or,[11,72]⟩,⟨.or,[10,73]⟩,⟨.and,[23,74]⟩,⟨.or,[1,7]⟩,⟨.or,[12,76]⟩,⟨.or,[11,77]⟩,⟨.and,[24,78]⟩,⟨.or,[8,30]⟩,⟨.or,[12,80]⟩,⟨.and,[25,81]⟩,⟨.or,[79,82]⟩,⟨.or,[75,83]⟩,⟨.or,[71,84]⟩,⟨.or,[67,85]⟩,⟨.or,[63,86]⟩,⟨.or,[59,87]⟩,⟨.or,[55,88]⟩,⟨.or,[51,89]⟩,⟨.or,[47,90]⟩,⟨.or,[43,91]⟩,⟨.or,[39,92]⟩,⟨.or,[35,93]⟩],94⟩
def ext (x : List Bool) := x ++ [([0,15] : List Nat).any fun i => x.getD i false]
def inputs (P L : I → Bool) := List.ofFn P ++ List.ofFn L
def O (a b : Bool) := GateOp.or.eval [a,b]
def A (a b : Bool) := GateOp.and.eval [a,b]
theorem orBool (a b : Bool) : O a b=(a||b) := by cases a <;> cases b <;> rfl
theorem andBool (a b : Bool) : A a b=(a&&b) := by cases a <;> cases b <;> rfl
def expanded (P L : I → Bool) := (O (A (L 0) (O (A (O (A (O (P 0) (L 2)) (O (P 2) (L 0))) (P 3)) (O (P 0) (P 2))) (O (P 1) (O (P 3) (P 9))))) (O (A (L 1) (O (P 1) (O (P 2) (O (P 4) (P 10))))) (O (A (L 2) (O (A (O (A (O (P 0) (L 2)) (O (P 2) (L 0))) (P 3)) (O (P 0) (P 2))) (O (P 3) (O (P 5) (P 11))))) (O (A (L 3) (O (P 3) (O (P 4) (O (P 6) (P 12))))) (O (A (L 4) (O (P 4) (O (P 5) (O (P 7) (P 0))))) (O (A (L 5) (O (P 5) (O (P 6) (O (P 8) (P 1))))) (O (A (L 6) (O (P 6) (O (P 7) (O (P 9) (P 2))))) (O (A (L 7) (O (P 7) (O (P 8) (O (P 10) (P 3))))) (O (A (L 8) (O (P 8) (O (P 9) (O (P 11) (P 4))))) (O (A (L 9) (O (P 9) (O (P 10) (O (P 12) (P 5))))) (O (A (L 10) (O (P 10) (O (P 11) (O (P 0) (P 6))))) (O (A (L 11) (O (P 11) (O (P 12) (O (P 1) (P 7))))) (A (L 12) (O (P 12) (O (P 8) (O (P 0) (P 2)))))))))))))))))
def target (P L : I → Bool) := rows.any fun q => L q.1 && q.2.any P

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem evalExpanded (P L : I → Bool) : C.eval (ext (inputs P L))=expanded P L := by
  let u26 := O (P 0) (L 2)
  let u27 := O (P 2) (L 0)
  let u28 := A u26 u27
  let u29 := O u28 (P 3)
  let u30 := O (P 0) (P 2)
  let u31 := A u29 u30
  let u32 := O (P 3) (P 9)
  let u33 := O (P 1) u32
  let u34 := O u31 u33
  let u35 := A (L 0) u34
  let u36 := O (P 4) (P 10)
  let u37 := O (P 2) u36
  let u38 := O (P 1) u37
  let u39 := A (L 1) u38
  let u40 := O (P 5) (P 11)
  let u41 := O (P 3) u40
  let u42 := O u31 u41
  let u43 := A (L 2) u42
  let u44 := O (P 6) (P 12)
  let u45 := O (P 4) u44
  let u46 := O (P 3) u45
  let u47 := A (L 3) u46
  let u48 := O (P 7) (P 0)
  let u49 := O (P 5) u48
  let u50 := O (P 4) u49
  let u51 := A (L 4) u50
  let u52 := O (P 8) (P 1)
  let u53 := O (P 6) u52
  let u54 := O (P 5) u53
  let u55 := A (L 5) u54
  let u56 := O (P 9) (P 2)
  let u57 := O (P 7) u56
  let u58 := O (P 6) u57
  let u59 := A (L 6) u58
  let u60 := O (P 10) (P 3)
  let u61 := O (P 8) u60
  let u62 := O (P 7) u61
  let u63 := A (L 7) u62
  let u64 := O (P 11) (P 4)
  let u65 := O (P 9) u64
  let u66 := O (P 8) u65
  let u67 := A (L 8) u66
  let u68 := O (P 12) (P 5)
  let u69 := O (P 10) u68
  let u70 := O (P 9) u69
  let u71 := A (L 9) u70
  let u72 := O (P 0) (P 6)
  let u73 := O (P 11) u72
  let u74 := O (P 10) u73
  let u75 := A (L 10) u74
  let u76 := O (P 1) (P 7)
  let u77 := O (P 12) u76
  let u78 := O (P 11) u77
  let u79 := A (L 11) u78
  let u80 := O (P 8) u30
  let u81 := O (P 12) u80
  let u82 := A (L 12) u81
  let u83 := O u79 u82
  let u84 := O u75 u83
  let u85 := O u71 u84
  let u86 := O u67 u85
  let u87 := O u63 u86
  let u88 := O u59 u87
  let u89 := O u55 u88
  let u90 := O u51 u89
  let u91 := O u47 u90
  let u92 := O u43 u91
  let u93 := O u39 u92
  let u94 := O u35 u93
  let values : List Bool := [(P 0),(P 1),(P 2),(P 3),(P 4),(P 5),(P 6),(P 7),(P 8),(P 9),(P 10),(P 11),(P 12),(L 0),(L 1),(L 2),(L 3),(L 4),(L 5),(L 6),(L 7),(L 8),(L 9),(L 10),(L 11),(L 12),u26,u27,u28,u29,u30,u31,u32,u33,u34,u35,u36,u37,u38,u39,u40,u41,u42,u43,u44,u45,u46,u47,u48,u49,u50,u51,u52,u53,u54,u55,u56,u57,u58,u59,u60,u61,u62,u63,u64,u65,u66,u67,u68,u69,u70,u71,u72,u73,u74,u75,u76,u77,u78,u79,u80,u81,u82,u83,u84,u85,u86,u87,u88,u89,u90,u91,u92,u93,u94]
  let step := fun (w : List Bool) (g : Gate) => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
  have h27 : step (values.take 27) (⟨.or,[2,13]⟩ : Gate) = values.take 28 := by rfl
  have h28 : step (values.take 28) (⟨.and,[26,27]⟩ : Gate) = values.take 29 := by rfl
  have h29 : step (values.take 29) (⟨.or,[28,3]⟩ : Gate) = values.take 30 := by rfl
  have h30 : step (values.take 30) (⟨.or,[0,2]⟩ : Gate) = values.take 31 := by rfl
  have h31 : step (values.take 31) (⟨.and,[29,30]⟩ : Gate) = values.take 32 := by rfl
  have h32 : step (values.take 32) (⟨.or,[3,9]⟩ : Gate) = values.take 33 := by rfl
  have h33 : step (values.take 33) (⟨.or,[1,32]⟩ : Gate) = values.take 34 := by rfl
  have h34 : step (values.take 34) (⟨.or,[31,33]⟩ : Gate) = values.take 35 := by rfl
  have h35 : step (values.take 35) (⟨.and,[13,34]⟩ : Gate) = values.take 36 := by rfl
  have h36 : step (values.take 36) (⟨.or,[4,10]⟩ : Gate) = values.take 37 := by rfl
  have h37 : step (values.take 37) (⟨.or,[2,36]⟩ : Gate) = values.take 38 := by rfl
  have h38 : step (values.take 38) (⟨.or,[1,37]⟩ : Gate) = values.take 39 := by rfl
  have h39 : step (values.take 39) (⟨.and,[14,38]⟩ : Gate) = values.take 40 := by rfl
  have h40 : step (values.take 40) (⟨.or,[5,11]⟩ : Gate) = values.take 41 := by rfl
  have h41 : step (values.take 41) (⟨.or,[3,40]⟩ : Gate) = values.take 42 := by rfl
  have h42 : step (values.take 42) (⟨.or,[31,41]⟩ : Gate) = values.take 43 := by rfl
  have h43 : step (values.take 43) (⟨.and,[15,42]⟩ : Gate) = values.take 44 := by rfl
  have h44 : step (values.take 44) (⟨.or,[6,12]⟩ : Gate) = values.take 45 := by rfl
  have h45 : step (values.take 45) (⟨.or,[4,44]⟩ : Gate) = values.take 46 := by rfl
  have h46 : step (values.take 46) (⟨.or,[3,45]⟩ : Gate) = values.take 47 := by rfl
  have h47 : step (values.take 47) (⟨.and,[16,46]⟩ : Gate) = values.take 48 := by rfl
  have h48 : step (values.take 48) (⟨.or,[7,0]⟩ : Gate) = values.take 49 := by rfl
  have h49 : step (values.take 49) (⟨.or,[5,48]⟩ : Gate) = values.take 50 := by rfl
  have h50 : step (values.take 50) (⟨.or,[4,49]⟩ : Gate) = values.take 51 := by rfl
  have h51 : step (values.take 51) (⟨.and,[17,50]⟩ : Gate) = values.take 52 := by rfl
  have h52 : step (values.take 52) (⟨.or,[8,1]⟩ : Gate) = values.take 53 := by rfl
  have h53 : step (values.take 53) (⟨.or,[6,52]⟩ : Gate) = values.take 54 := by rfl
  have h54 : step (values.take 54) (⟨.or,[5,53]⟩ : Gate) = values.take 55 := by rfl
  have h55 : step (values.take 55) (⟨.and,[18,54]⟩ : Gate) = values.take 56 := by rfl
  have h56 : step (values.take 56) (⟨.or,[9,2]⟩ : Gate) = values.take 57 := by rfl
  have h57 : step (values.take 57) (⟨.or,[7,56]⟩ : Gate) = values.take 58 := by rfl
  have h58 : step (values.take 58) (⟨.or,[6,57]⟩ : Gate) = values.take 59 := by rfl
  have h59 : step (values.take 59) (⟨.and,[19,58]⟩ : Gate) = values.take 60 := by rfl
  have h60 : step (values.take 60) (⟨.or,[10,3]⟩ : Gate) = values.take 61 := by rfl
  have h61 : step (values.take 61) (⟨.or,[8,60]⟩ : Gate) = values.take 62 := by rfl
  have h62 : step (values.take 62) (⟨.or,[7,61]⟩ : Gate) = values.take 63 := by rfl
  have h63 : step (values.take 63) (⟨.and,[20,62]⟩ : Gate) = values.take 64 := by rfl
  have h64 : step (values.take 64) (⟨.or,[11,4]⟩ : Gate) = values.take 65 := by rfl
  have h65 : step (values.take 65) (⟨.or,[9,64]⟩ : Gate) = values.take 66 := by rfl
  have h66 : step (values.take 66) (⟨.or,[8,65]⟩ : Gate) = values.take 67 := by rfl
  have h67 : step (values.take 67) (⟨.and,[21,66]⟩ : Gate) = values.take 68 := by rfl
  have h68 : step (values.take 68) (⟨.or,[12,5]⟩ : Gate) = values.take 69 := by rfl
  have h69 : step (values.take 69) (⟨.or,[10,68]⟩ : Gate) = values.take 70 := by rfl
  have h70 : step (values.take 70) (⟨.or,[9,69]⟩ : Gate) = values.take 71 := by rfl
  have h71 : step (values.take 71) (⟨.and,[22,70]⟩ : Gate) = values.take 72 := by rfl
  have h72 : step (values.take 72) (⟨.or,[0,6]⟩ : Gate) = values.take 73 := by rfl
  have h73 : step (values.take 73) (⟨.or,[11,72]⟩ : Gate) = values.take 74 := by rfl
  have h74 : step (values.take 74) (⟨.or,[10,73]⟩ : Gate) = values.take 75 := by rfl
  have h75 : step (values.take 75) (⟨.and,[23,74]⟩ : Gate) = values.take 76 := by rfl
  have h76 : step (values.take 76) (⟨.or,[1,7]⟩ : Gate) = values.take 77 := by rfl
  have h77 : step (values.take 77) (⟨.or,[12,76]⟩ : Gate) = values.take 78 := by rfl
  have h78 : step (values.take 78) (⟨.or,[11,77]⟩ : Gate) = values.take 79 := by rfl
  have h79 : step (values.take 79) (⟨.and,[24,78]⟩ : Gate) = values.take 80 := by rfl
  have h80 : step (values.take 80) (⟨.or,[8,30]⟩ : Gate) = values.take 81 := by rfl
  have h81 : step (values.take 81) (⟨.or,[12,80]⟩ : Gate) = values.take 82 := by rfl
  have h82 : step (values.take 82) (⟨.and,[25,81]⟩ : Gate) = values.take 83 := by rfl
  have h83 : step (values.take 83) (⟨.or,[79,82]⟩ : Gate) = values.take 84 := by rfl
  have h84 : step (values.take 84) (⟨.or,[75,83]⟩ : Gate) = values.take 85 := by rfl
  have h85 : step (values.take 85) (⟨.or,[71,84]⟩ : Gate) = values.take 86 := by rfl
  have h86 : step (values.take 86) (⟨.or,[67,85]⟩ : Gate) = values.take 87 := by rfl
  have h87 : step (values.take 87) (⟨.or,[63,86]⟩ : Gate) = values.take 88 := by rfl
  have h88 : step (values.take 88) (⟨.or,[59,87]⟩ : Gate) = values.take 89 := by rfl
  have h89 : step (values.take 89) (⟨.or,[55,88]⟩ : Gate) = values.take 90 := by rfl
  have h90 : step (values.take 90) (⟨.or,[51,89]⟩ : Gate) = values.take 91 := by rfl
  have h91 : step (values.take 91) (⟨.or,[47,90]⟩ : Gate) = values.take 92 := by rfl
  have h92 : step (values.take 92) (⟨.or,[43,91]⟩ : Gate) = values.take 93 := by rfl
  have h93 : step (values.take 93) (⟨.or,[39,92]⟩ : Gate) = values.take 94 := by rfl
  have h94 : step (values.take 94) (⟨.or,[35,93]⟩ : Gate) = values.take 95 := by rfl
  have init : ext (inputs P L)=values.take 27 := by rfl
  change (C.gates.foldl step (ext (inputs P L))).getD 94 false = _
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
  rw [List.foldl_cons,h91,List.foldl_cons,h92,List.foldl_cons,h93,List.foldl_cons,h94]
  rfl

theorem circuitEval (P L : I → Bool) : C.eval (ext (inputs P L)) = target P L := by
  rw [evalExpanded]
  cases h : P 0 <;> cases j : P 2 <;> cases i : P 3 <;> cases k : L 0 <;> cases m : L 2 <;>
    simp [expanded,orBool,andBool,target,rows,h,j,i,k,m,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

def legal (g : Gate) : Bool :=
  (match g.op with | .and | .or => true | _ => false) && decide (g.inputs.length ≤ 2)
theorem monotone : Monotone2 C := by
  intro g hg
  have all : C.gates.all legal = true := by decide +kernel
  have h := List.all_eq_true.mp all g hg
  cases e : g.op <;> simp [legal,e] at h ⊢ <;> exact h
theorem back : ∀ i : Fin C.gates.length, ∀ w ∈ (C.gates.get i).inputs, w<27+i.val := by decide +kernel
theorem size : C.size=68 := rfl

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
    (patch ⟨.or,[]⟩).eval (ext (flag 2 2)) = false := by decide +kernel
theorem dirtyExample : let Q : Finset I := {0,1,2,5}; quadr Q ∧ mark (negRow Q) = true := by decide +kernel
theorem leftExample : let Q : Finset I := {0,1,4,6}; quadr Q ∧ (patch ⟨.or,[26]⟩).eval (ext (negRow Q)) = true := by decide +kernel
theorem rightExample : let Q : Finset I := {2,4,5,6}; quadr Q ∧ (patch ⟨.or,[27]⟩).eval (ext (negRow Q)) = true := by decide +kernel
def sample (j : Fin 4) : List Bool :=
  ![ext (flag 0 0),ext (negRow {0,1,4,6}),ext (negRow {2,4,5,6}),ext (flag 2 2)] j
def targetBit (j : Fin 4) : Bool := decide (j=0 ∨ j=3)
def clamp (b : Bool) : Gate := ⟨if b then .and else .or,[]⟩
def applyG (g : Gate) (x : List Bool) : Bool := g.op.eval (g.inputs.map fun j=>x.getD j false)
def prefixBits (x : List Bool) := x++[applyG (⟨.or,[2,13]⟩ : Gate) x]
def step (x : List Bool) (g : Gate) := x++[applyG g x]
lemma gate_context (g h : Gate) (x : List Bool)
    (e : applyG g (prefixBits x) = applyG h (prefixBits x)) : (patch g).eval x = (patch h).eval x := by
  change ((C.gates.drop 2).foldl step ((prefixBits x)++[applyG g (prefixBits x)])).getD C.output false =
      ((C.gates.drop 2).foldl step ((prefixBits x)++[applyG h (prefixBits x)])).getD C.output false
  rw [e]

lemma clampEval (b : Bool) (v : List Bool) : applyG (clamp b) v = b := by cases b <;> rfl
lemma sensitive : ∀ j : Fin 4, (patch (clamp (!(targetBit j)))).eval (sample j) ≠ targetBit j := by decide +kernel
lemma forced (g : Gate) (ok : ∀ j, (patch g).eval (sample j) = targetBit j) :
    ∀ j, applyG g (prefixBits (sample j)) = targetBit j := by
  intro j
  by_contra ne
  have eqn : applyG g (prefixBits (sample j)) = !(targetBit j) := by
    cases h : applyG g (prefixBits (sample j)) <;> cases h' : targetBit j <;> simp_all
  have e := gate_context g (clamp (!(targetBit j))) (sample j) (eqn.trans (clampEval _ _).symm)
  exact sensitive j (e.symm.trans (ok j))

def localGate (u : Bool) (a b : Option (Fin 28)) : Gate :=
  ⟨if u then .and else .or, (a.toList++b.toList).map Fin.val⟩
def firstWires : Fin 4 → Finset Nat :=
  ![{0,13,26,27},{0,1,4,6,15,20,22,26},{2,4,5,6,13,20,24,27},{2,15,26,27}]
lemma wireValues : ∀ i : Fin 4, ∀ j : Fin 28,
    (prefixBits (sample i)).getD j.val false = decide (j.val∈firstWires i) := by decide +kernel

def vals (u : Bool) (a b : Option (Fin 28)) (i : Fin 4) :=
  (localGate u a b).op.eval ((a.toList++b.toList).map fun j=>decide (j.val∈firstWires i))
lemma evaluate (u : Bool) (a b : Option (Fin 28)) (i : Fin 4) :
    applyG (localGate u a b) (prefixBits (sample i)) = vals u a b i := by
  simp only [applyG,localGate,vals,List.map_map,Function.comp_def,wireValues]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma uniquely_identified : ∀ (u : Bool) (a b : Option (Fin 28)),
    (∀ i, vals u a b i = targetBit i) → u=true ∧
    ((a=some 26 ∧ b=some 27) ∨ (a=some 27 ∧ b=some 26)) := by decide +kernel

theorem only_replacement (u : Bool) (a b : Option (Fin 28))
    (ok : ∀ j, (patch (localGate u a b)).eval (sample j) = targetBit j) :
    u=true ∧ ((a=some 26 ∧ b=some 27) ∨ (a=some 27 ∧ b=some 26)) := by
  apply uniquely_identified
  intro i
  rw [←evaluate]
  exact forced _ ok i

end PEqualNP.Outside.L_meta_17864.Major
