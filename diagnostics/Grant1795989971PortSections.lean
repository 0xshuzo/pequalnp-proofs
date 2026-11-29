import PEqualNP.Defs
namespace Grant9806.PortSections
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
inductive T where
  | z
  | v (i : Nat)
  | a (s t : T)
  | b (s t : T)
  deriving DecidableEq

def ev (x : Nat → Bool) : T → Bool
  | .z => false
  | .v i => x i
  | .a s t => ev x s && ev x t
  | .b s t => ev x s || ev x t
def meet : T → T → T
  | .z,_ | _,.z => .z
  | s,t => .a s t
def join : T → T → T
  | .z,t => t
  | s,.z => s
  | s,t => .b s t
theorem ev_meet (x : Nat → Bool) (s t : T) :
    ev x (meet s t) = (ev x s && ev x t) := by
  cases s <;> cases t <;> simp [meet,ev]
theorem ev_join (x : Nat → Bool) (s t : T) :
    ev x (join s t) = (ev x s || ev x t) := by
  cases s <;> cases t <;> simp [join,ev]
def sub (f : Nat → T) : T → T
  | .z => .z
  | .v i => f i
  | .a s t => meet (sub f s) (sub f t)
  | .b s t => join (sub f s) (sub f t)
theorem ev_sub (x : Nat → Bool) (f : Nat → T) (t : T) :
    ev x (sub f t) = ev (fun i => ev x (f i)) t := by
  induction t <;> simp_all [sub,ev,ev_meet,ev_join]
def clamp0 : Nat → T
  | 0 => .z
  | 1 => .v 0
  | 2 => .v 1
  | 3 => .v 2
  | 4 => .v 3
  | 5 => .v 4
  | 6 => .v 5
  | 7 => .z
  | 8 => .v 6
  | 9 => .v 7
  | 10 => .v 8
  | 11 => .v 9
  | 12 => .v 10
  | 13 => .v 11
  | _ => .z
def clamp1 : Nat → T
  | 0 => .z
  | 1 => .v 10
  | 2 => .v 8
  | 3 => .v 9
  | 4 => .v 7
  | 5 => .v 11
  | 6 => .v 6
  | 7 => .v 2
  | 8 => .z
  | 9 => .v 1
  | 10 => .v 0
  | 11 => .v 5
  | 12 => .v 3
  | 13 => .v 4
  | _ => .z
def clamp (s : Bool) := if s then clamp1 else clamp0
def board (x : Nat → Bool) : Bool := (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
def core (x : Fin 12 → Bool) : Bool := (x 0 && x 7) || (x 0 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9)
def readX (x : Fin 12 → Bool) (i : Nat) : Bool :=
  if h : i < 12 then x ⟨i,h⟩ else false
theorem sub_board (s : Bool) (x : Fin 12 → Bool) :
    board (fun i => ev (readX x) (clamp s i)) = core x := by
  cases s <;> simp [board, core, clamp, clamp0, clamp1, ev, readX, Bool.or_assoc,
    Bool.or_left_comm, Bool.or_comm, Bool.and_comm]
def targets : List T := List.ofFn fun i : Fin 12 => T.v i.val

theorem targets_eval (x : Fin 12 → Bool) :
    targets.map (ev (readX x)) = List.ofFn x := by
  simp [targets, List.map_ofFn, Function.comp_def, ev, readX]

def rowOK (s : Bool) (ws : List T) := decide (ws.map (sub (clamp s)) = targets)

theorem no_decoder (hcore : ¬ HasCircuitSize 12 core 18) (s : Bool) (ws : List T)
    (h : rowOK s ws = true) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (cost : C.size ≤ 18) (hC : ∀ x : Nat → Bool, C.eval (ws.map (ev x)) = board x) :
    False := by
  apply hcore
  refine ⟨C,legal,cost,?_⟩
  intro x
  have qs : ws.map (sub (clamp s)) = targets := of_decide_eq_true h
  have feed := congrArg (List.map (ev (readX x))) qs
  rw [targets_eval] at feed
  simp only [List.map_map, Function.comp_def, ev_sub] at feed
  rw [← feed, hC, sub_board]
def t0 : T := (.b (.v 1) ((.a (.v 7) (.v 3))))
def t1 : T := .v 2
def t2 : T := .v 3
def t3 : T := (.b (.v 4) ((.a (.v 0) (.v 10))))
def t4 : T := .v 5
def t5 : T := .v 6
def t6 : T := .v 8
def t7 : T := (.b (.v 9) ((.a (.v 7) ((.b (.v 1) ((.a (.v 7) (.v 3))))))))
def t8 : T := .v 10
def t9 : T := .v 11
def t10 : T := .v 12
def t11 : T := .v 13
def t12 : T := (.b (.v 1) ((.a (.v 7) ((.b (.v 1) (.v 3))))))
def t13 : T := (.b (.v 9) ((.a (.v 7) ((.b (.v 1) (.v 3))))))
def t14 : T := .v 9
def t15 : T := (.b (.v 13) ((.a (.v 7) ((.b (.v 1) ((.a (.v 7) (.v 3))))))))
def t16 : T := (.b (.v 13) ((.a (.v 7) ((.b (.v 1) (.v 3))))))
def t17 : T := .v 7
def t18 : T := (.b (.v 12) ((.a (.v 8) ((.b (.v 2) ((.a (.v 8) (.v 6))))))))
def t19 : T := (.b (.v 2) ((.a (.v 8) (.v 6))))
def t20 : T := .v 1
def t21 : T := (.b (.v 12) ((.a (.v 8) ((.b (.v 2) (.v 6))))))
def t22 : T := (.b (.v 2) ((.a (.v 8) ((.b (.v 2) (.v 6))))))
def t23 : T := (.b (.v 13) ((.a (.v 8) ((.b (.v 2) ((.a (.v 8) (.v 6))))))))
def t24 : T := (.b (.v 13) ((.a (.v 8) ((.b (.v 2) (.v 6))))))
def t25 : T := (.b (.v 3) ((.a (.v 7) (.v 1))))
def t26 : T := (.b (.v 11) ((.a (.v 7) ((.b (.v 3) ((.a (.v 7) (.v 1))))))))
def t27 : T := (.b (.v 3) ((.a (.v 7) ((.b (.v 3) (.v 1))))))
def t28 : T := (.b (.v 11) ((.a (.v 7) ((.b (.v 3) (.v 1))))))
def t29 : T := (.b (.v 12) ((.a (.v 7) ((.b (.v 3) ((.a (.v 7) (.v 1))))))))
def t30 : T := (.b (.v 12) ((.a (.v 7) ((.b (.v 3) (.v 1))))))
def t31 : T := (.b (.v 9) ((.a (.v 8) ((.b (.v 6) ((.a (.v 8) (.v 2))))))))
def t32 : T := (.b (.v 6) ((.a (.v 8) (.v 2))))
def t33 : T := (.b (.v 9) ((.a (.v 8) ((.b (.v 6) (.v 2))))))
def t34 : T := (.b (.v 6) ((.a (.v 8) ((.b (.v 6) (.v 2))))))
def t35 : T := (.b (.v 11) ((.a (.v 8) ((.b (.v 6) ((.a (.v 8) (.v 2))))))))
def t36 : T := (.b (.v 11) ((.a (.v 8) ((.b (.v 6) (.v 2))))))
def t37 : T := (.b (.v 7) ((.a (.v 8) ((.b (.v 2) (.v 6))))))
def t38 : T := (.b (.v 1) ((.a (.v 8) ((.b (.v 2) (.v 6))))))
def t39 : T := (.b (.v 9) ((.a (.v 8) ((.b (.v 2) (.v 6))))))
def t40 : T := (.b (.v 2) ((.a (.v 7) ((.b (.v 1) (.v 3))))))
def t41 : T := (.b (.v 8) ((.a (.v 7) ((.b (.v 1) (.v 3))))))
def t42 : T := (.b (.v 12) ((.a (.v 7) ((.b (.v 1) (.v 3))))))
def t43 : T := (.b (.v 3) ((.a (.v 8) ((.b (.v 2) (.v 6))))))
def t44 : T := (.b (.v 11) ((.a (.v 8) ((.b (.v 2) (.v 6))))))
def t45 : T := (.b (.v 5) ((.a (.v 7) ((.b (.v 1) (.v 3))))))
def t46 : T := (.b (.v 5) ((.a (.v 8) ((.b (.v 2) (.v 6))))))
def t47 : T := (.b (.v 6) ((.a (.v 7) ((.b (.v 1) (.v 3))))))
def t48 : T := (.b (.v 11) ((.a (.v 7) ((.b (.v 1) (.v 3))))))
def t49 : T := (.b (.v 9) ((.a (.v 7) (.v 1))))
def t50 : T := (.b (.v 11) ((.a (.v 7) (.v 3))))
def t51 : T := (.b (.v 12) ((.a (.v 7) (.v 3))))
def t52 : T := (.b (.v 13) ((.a (.v 7) (.v 1))))
def t53 : T := (.b (.v 9) ((.a (.v 8) (.v 6))))
def t54 : T := (.b (.v 12) ((.a (.v 8) (.v 2))))
def t55 : T := (.b (.v 13) ((.a (.v 8) (.v 2))))
def t56 : T := (.b (.v 11) ((.a (.v 8) (.v 6))))
def t57 : T := .v 4
def t58 : T := (.b (.v 5) ((.a (.v 0) (.v 10))))
def t59 : T := (.b (.v 4) ((.a (.v 7) ((.b (.v 1) (.v 3))))))
def t60 : T := (.b (.v 4) ((.a (.v 8) ((.b (.v 2) (.v 6))))))
def deck0 : List (Bool × List T) := [
  (false,[t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11]),
  (false,[t12,t1,t2,t3,t4,t5,t6,t13,t8,t9,t10,t11]),
  (false,[t12,t1,t2,t3,t4,t5,t6,t13,t8,t9,t10,t11]),
  (false,[t0,t1,t2,t3,t4,t5,t6,t14,t8,t9,t10,t15]),
  (false,[t12,t1,t2,t3,t4,t5,t6,t14,t8,t9,t10,t16]),
  (false,[t12,t1,t2,t3,t4,t5,t6,t14,t8,t9,t10,t16]),
  (true,[t8,t14,t17,t18,t11,t9,t5,t3,t19,t2,t20,t4]),
  (true,[t8,t14,t17,t21,t11,t9,t5,t3,t22,t2,t20,t4]),
  (true,[t8,t14,t17,t21,t11,t9,t5,t3,t22,t2,t20,t4]),
  (true,[t8,t14,t17,t10,t23,t9,t5,t3,t19,t2,t20,t4]),
  (true,[t8,t14,t17,t10,t24,t9,t5,t3,t22,t2,t20,t4]),
  (true,[t8,t14,t17,t10,t24,t9,t5,t3,t22,t2,t20,t4])]
theorem checked0 : deck0.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck1 : List (Bool × List T) := [
  (false,[t20,t1,t25,t3,t4,t5,t6,t14,t8,t26,t10,t11]),
  (false,[t20,t1,t27,t3,t4,t5,t6,t14,t8,t28,t10,t11]),
  (false,[t20,t1,t27,t3,t4,t5,t6,t14,t8,t28,t10,t11]),
  (false,[t20,t1,t25,t3,t4,t5,t6,t14,t8,t9,t29,t11]),
  (false,[t20,t1,t27,t3,t4,t5,t6,t14,t8,t9,t30,t11]),
  (false,[t20,t1,t27,t3,t4,t5,t6,t14,t8,t9,t30,t11]),
  (true,[t8,t31,t17,t10,t11,t9,t32,t3,t1,t2,t20,t4]),
  (true,[t8,t33,t17,t10,t11,t9,t34,t3,t1,t2,t20,t4]),
  (true,[t8,t33,t17,t10,t11,t9,t34,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t10,t11,t35,t32,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t10,t11,t36,t34,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t10,t11,t36,t34,t3,t1,t2,t20,t4])]
theorem checked1 : deck1.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck2 : List (Bool × List T) := [
  (true,[t8,t14,t37,t10,t11,t9,t5,t3,t1,t2,t38,t4]),
  (true,[t8,t14,t37,t10,t11,t9,t5,t3,t1,t2,t38,t4]),
  (true,[t8,t39,t17,t10,t11,t9,t5,t3,t1,t2,t38,t4]),
  (true,[t8,t39,t17,t10,t11,t9,t5,t3,t1,t2,t38,t4]),
  (true,[t8,t14,t17,t10,t24,t9,t5,t3,t1,t2,t38,t4]),
  (true,[t8,t14,t17,t10,t24,t9,t5,t3,t1,t2,t38,t4]),
  (false,[t20,t40,t2,t3,t4,t5,t41,t14,t8,t9,t10,t11]),
  (false,[t20,t40,t2,t3,t4,t5,t41,t14,t8,t9,t10,t11]),
  (false,[t20,t40,t2,t3,t4,t5,t6,t14,t8,t9,t42,t11]),
  (false,[t20,t40,t2,t3,t4,t5,t6,t14,t8,t9,t42,t11]),
  (false,[t20,t40,t2,t3,t4,t5,t6,t14,t8,t9,t10,t16]),
  (false,[t20,t40,t2,t3,t4,t5,t6,t14,t8,t9,t10,t16])]
theorem checked2 : deck2.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck3 : List (Bool × List T) := [
  (true,[t8,t14,t37,t10,t11,t9,t5,t3,t1,t43,t20,t4]),
  (true,[t8,t14,t37,t10,t11,t9,t5,t3,t1,t43,t20,t4]),
  (true,[t8,t14,t17,t10,t11,t44,t5,t3,t1,t43,t20,t4]),
  (true,[t8,t14,t17,t10,t11,t44,t5,t3,t1,t43,t20,t4]),
  (true,[t8,t14,t17,t21,t11,t9,t5,t3,t1,t43,t20,t4]),
  (true,[t8,t14,t17,t21,t11,t9,t5,t3,t1,t43,t20,t4]),
  (false,[t20,t1,t2,t3,t45,t5,t6,t13,t8,t9,t10,t11]),
  (false,[t20,t1,t2,t3,t45,t5,t6,t13,t8,t9,t10,t11]),
  (false,[t20,t1,t2,t3,t45,t5,t6,t14,t8,t9,t42,t11]),
  (false,[t20,t1,t2,t3,t45,t5,t6,t14,t8,t9,t42,t11]),
  (true,[t8,t39,t17,t10,t11,t9,t5,t3,t1,t2,t20,t46]),
  (true,[t8,t39,t17,t10,t11,t9,t5,t3,t1,t2,t20,t46])]
theorem checked3 : deck3.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck4 : List (Bool × List T) := [
  (true,[t8,t14,t17,t21,t11,t9,t5,t3,t1,t2,t20,t46]),
  (true,[t8,t14,t17,t21,t11,t9,t5,t3,t1,t2,t20,t46]),
  (false,[t20,t1,t2,t3,t4,t47,t41,t14,t8,t9,t10,t11]),
  (false,[t20,t1,t2,t3,t4,t47,t41,t14,t8,t9,t10,t11]),
  (false,[t20,t1,t2,t3,t4,t47,t6,t13,t8,t9,t10,t11]),
  (false,[t20,t1,t2,t3,t4,t47,t6,t13,t8,t9,t10,t11]),
  (false,[t20,t1,t2,t3,t4,t47,t6,t14,t8,t48,t10,t11]),
  (false,[t20,t1,t2,t3,t4,t47,t6,t14,t8,t48,t10,t11]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t49,t8,t50,t10,t11]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t49,t8,t50,t10,t11]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t49,t8,t50,t10,t11]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t49,t8,t50,t10,t11])]
theorem checked4 : deck4.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck5 : List (Bool × List T) := [
  (false,[t20,t1,t2,t3,t4,t5,t6,t49,t8,t50,t10,t11]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t49,t8,t50,t10,t11]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t13,t8,t48,t10,t11]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t13,t8,t48,t10,t11]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t49,t8,t9,t51,t11]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t49,t8,t9,t51,t11]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t49,t8,t9,t51,t11]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t49,t8,t9,t51,t11]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t49,t8,t9,t51,t11]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t49,t8,t9,t51,t11]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t13,t8,t9,t42,t11]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t13,t8,t9,t42,t11])]
theorem checked5 : deck5.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck6 : List (Bool × List T) := [
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t50,t10,t52]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t50,t10,t52]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t50,t10,t52]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t50,t10,t52]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t50,t10,t52]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t50,t10,t52]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t48,t10,t16]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t48,t10,t16]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t9,t51,t52]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t9,t51,t52]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t9,t51,t52]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t9,t51,t52])]
theorem checked6 : deck6.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck7 : List (Bool × List T) := [
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t9,t51,t52]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t9,t51,t52]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t9,t42,t16]),
  (false,[t20,t1,t2,t3,t4,t5,t6,t14,t8,t9,t42,t16]),
  (true,[t8,t53,t17,t54,t11,t9,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t53,t17,t54,t11,t9,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t53,t17,t54,t11,t9,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t53,t17,t54,t11,t9,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t53,t17,t54,t11,t9,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t53,t17,t54,t11,t9,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t39,t17,t21,t11,t9,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t39,t17,t21,t11,t9,t5,t3,t1,t2,t20,t4])]
theorem checked7 : deck7.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck8 : List (Bool × List T) := [
  (true,[t8,t53,t17,t10,t55,t9,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t53,t17,t10,t55,t9,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t53,t17,t10,t55,t9,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t53,t17,t10,t55,t9,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t53,t17,t10,t55,t9,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t53,t17,t10,t55,t9,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t39,t17,t10,t24,t9,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t39,t17,t10,t24,t9,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t54,t11,t56,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t54,t11,t56,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t54,t11,t56,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t54,t11,t56,t5,t3,t1,t2,t20,t4])]
theorem checked8 : deck8.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck9 : List (Bool × List T) := [
  (true,[t8,t14,t17,t54,t11,t56,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t54,t11,t56,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t21,t11,t44,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t21,t11,t44,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t10,t55,t56,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t10,t55,t56,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t10,t55,t56,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t10,t55,t56,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t10,t55,t56,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t10,t55,t56,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t10,t24,t44,t5,t3,t1,t2,t20,t4]),
  (true,[t8,t14,t17,t10,t24,t44,t5,t3,t1,t2,t20,t4])]
theorem checked9 : deck9.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck10 : List (Bool × List T) := [
  (false,[t0,t1,t2,t57,t58,t5,t6,t7,t8,t9,t10,t11]),
  (false,[t12,t1,t2,t57,t58,t5,t6,t13,t8,t9,t10,t11]),
  (false,[t12,t1,t2,t57,t58,t5,t6,t13,t8,t9,t10,t11]),
  (false,[t0,t1,t2,t57,t58,t5,t6,t14,t8,t9,t10,t15]),
  (false,[t12,t1,t2,t57,t58,t5,t6,t14,t8,t9,t10,t16]),
  (false,[t12,t1,t2,t57,t58,t5,t6,t14,t8,t9,t10,t16]),
  (true,[t8,t14,t17,t18,t11,t9,t5,t57,t19,t2,t20,t58]),
  (true,[t8,t14,t17,t21,t11,t9,t5,t57,t22,t2,t20,t58]),
  (true,[t8,t14,t17,t21,t11,t9,t5,t57,t22,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t23,t9,t5,t57,t19,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t24,t9,t5,t57,t22,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t24,t9,t5,t57,t22,t2,t20,t58])]
theorem checked10 : deck10.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck11 : List (Bool × List T) := [
  (false,[t20,t1,t25,t57,t58,t5,t6,t14,t8,t26,t10,t11]),
  (false,[t20,t1,t27,t57,t58,t5,t6,t14,t8,t28,t10,t11]),
  (false,[t20,t1,t27,t57,t58,t5,t6,t14,t8,t28,t10,t11]),
  (false,[t20,t1,t25,t57,t58,t5,t6,t14,t8,t9,t29,t11]),
  (false,[t20,t1,t27,t57,t58,t5,t6,t14,t8,t9,t30,t11]),
  (false,[t20,t1,t27,t57,t58,t5,t6,t14,t8,t9,t30,t11]),
  (true,[t8,t31,t17,t10,t11,t9,t32,t57,t1,t2,t20,t58]),
  (true,[t8,t33,t17,t10,t11,t9,t34,t57,t1,t2,t20,t58]),
  (true,[t8,t33,t17,t10,t11,t9,t34,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t11,t35,t32,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t11,t36,t34,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t11,t36,t34,t57,t1,t2,t20,t58])]
theorem checked11 : deck11.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck12 : List (Bool × List T) := [
  (true,[t8,t14,t37,t10,t11,t9,t5,t57,t1,t2,t38,t58]),
  (true,[t8,t14,t37,t10,t11,t9,t5,t57,t1,t2,t38,t58]),
  (true,[t8,t39,t17,t10,t11,t9,t5,t57,t1,t2,t38,t58]),
  (true,[t8,t39,t17,t10,t11,t9,t5,t57,t1,t2,t38,t58]),
  (true,[t8,t14,t17,t10,t24,t9,t5,t57,t1,t2,t38,t58]),
  (true,[t8,t14,t17,t10,t24,t9,t5,t57,t1,t2,t38,t58]),
  (false,[t20,t40,t2,t57,t58,t5,t41,t14,t8,t9,t10,t11]),
  (false,[t20,t40,t2,t57,t58,t5,t41,t14,t8,t9,t10,t11]),
  (false,[t20,t40,t2,t57,t58,t5,t6,t14,t8,t9,t42,t11]),
  (false,[t20,t40,t2,t57,t58,t5,t6,t14,t8,t9,t42,t11]),
  (false,[t20,t40,t2,t57,t58,t5,t6,t14,t8,t9,t10,t16]),
  (false,[t20,t40,t2,t57,t58,t5,t6,t14,t8,t9,t10,t16])]
theorem checked12 : deck12.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck13 : List (Bool × List T) := [
  (true,[t8,t14,t37,t10,t11,t9,t5,t57,t1,t43,t20,t58]),
  (true,[t8,t14,t37,t10,t11,t9,t5,t57,t1,t43,t20,t58]),
  (true,[t8,t14,t17,t10,t11,t44,t5,t57,t1,t43,t20,t58]),
  (true,[t8,t14,t17,t10,t11,t44,t5,t57,t1,t43,t20,t58]),
  (true,[t8,t14,t17,t21,t11,t9,t5,t57,t1,t43,t20,t58]),
  (true,[t8,t14,t17,t21,t11,t9,t5,t57,t1,t43,t20,t58]),
  (false,[t20,t1,t2,t59,t58,t5,t6,t14,t8,t48,t10,t11]),
  (false,[t20,t1,t2,t59,t58,t5,t6,t14,t8,t48,t10,t11]),
  (false,[t20,t1,t2,t59,t58,t5,t6,t14,t8,t9,t10,t16]),
  (false,[t20,t1,t2,t59,t58,t5,t6,t14,t8,t9,t10,t16]),
  (true,[t8,t14,t17,t10,t11,t44,t5,t60,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t11,t44,t5,t60,t1,t2,t20,t58])]
theorem checked13 : deck13.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck14 : List (Bool × List T) := [
  (true,[t8,t14,t17,t10,t24,t9,t5,t60,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t24,t9,t5,t60,t1,t2,t20,t58]),
  (false,[t20,t1,t2,t57,t58,t47,t41,t14,t8,t9,t10,t11]),
  (false,[t20,t1,t2,t57,t58,t47,t41,t14,t8,t9,t10,t11]),
  (false,[t20,t1,t2,t57,t58,t47,t6,t13,t8,t9,t10,t11]),
  (false,[t20,t1,t2,t57,t58,t47,t6,t13,t8,t9,t10,t11]),
  (false,[t20,t1,t2,t57,t58,t47,t6,t14,t8,t48,t10,t11]),
  (false,[t20,t1,t2,t57,t58,t47,t6,t14,t8,t48,t10,t11]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t49,t8,t50,t10,t11]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t49,t8,t50,t10,t11]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t49,t8,t50,t10,t11]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t49,t8,t50,t10,t11])]
theorem checked14 : deck14.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck15 : List (Bool × List T) := [
  (false,[t20,t1,t2,t57,t58,t5,t6,t49,t8,t50,t10,t11]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t49,t8,t50,t10,t11]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t13,t8,t48,t10,t11]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t13,t8,t48,t10,t11]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t49,t8,t9,t51,t11]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t49,t8,t9,t51,t11]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t49,t8,t9,t51,t11]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t49,t8,t9,t51,t11]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t49,t8,t9,t51,t11]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t49,t8,t9,t51,t11]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t13,t8,t9,t42,t11]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t13,t8,t9,t42,t11])]
theorem checked15 : deck15.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck16 : List (Bool × List T) := [
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t50,t10,t52]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t50,t10,t52]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t50,t10,t52]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t50,t10,t52]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t50,t10,t52]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t50,t10,t52]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t48,t10,t16]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t48,t10,t16]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t9,t51,t52]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t9,t51,t52]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t9,t51,t52]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t9,t51,t52])]
theorem checked16 : deck16.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck17 : List (Bool × List T) := [
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t9,t51,t52]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t9,t51,t52]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t9,t42,t16]),
  (false,[t20,t1,t2,t57,t58,t5,t6,t14,t8,t9,t42,t16]),
  (true,[t8,t53,t17,t54,t11,t9,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t53,t17,t54,t11,t9,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t53,t17,t54,t11,t9,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t53,t17,t54,t11,t9,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t53,t17,t54,t11,t9,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t53,t17,t54,t11,t9,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t39,t17,t21,t11,t9,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t39,t17,t21,t11,t9,t5,t57,t1,t2,t20,t58])]
theorem checked17 : deck17.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck18 : List (Bool × List T) := [
  (true,[t8,t53,t17,t10,t55,t9,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t53,t17,t10,t55,t9,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t53,t17,t10,t55,t9,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t53,t17,t10,t55,t9,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t53,t17,t10,t55,t9,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t53,t17,t10,t55,t9,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t39,t17,t10,t24,t9,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t39,t17,t10,t24,t9,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t54,t11,t56,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t54,t11,t56,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t54,t11,t56,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t54,t11,t56,t5,t57,t1,t2,t20,t58])]
theorem checked18 : deck18.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
def deck19 : List (Bool × List T) := [
  (true,[t8,t14,t17,t54,t11,t56,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t54,t11,t56,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t21,t11,t44,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t21,t11,t44,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t55,t56,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t55,t56,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t55,t56,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t55,t56,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t55,t56,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t55,t56,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t24,t44,t5,t57,t1,t2,t20,t58]),
  (true,[t8,t14,t17,t10,t24,t44,t5,t57,t1,t2,t20,t58])]
theorem checked19 : deck19.all (fun p => rowOK p.1 p.2) = true := by decide +kernel
end Grant9806.PortSections
