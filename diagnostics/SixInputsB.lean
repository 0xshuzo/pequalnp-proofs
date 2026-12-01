import PEqualNP.Defs

namespace ForkPrice9743

inductive Shape where
  | free | plus | minus | cutAnd | cutOr
  deriving DecidableEq
instance : Fintype Shape where
  elems := {.free, .plus, .minus, .cutAnd, .cutOr}
  complete x := by cases x <;> decide
inductive Table where
  | zero | one | pos | neg | both | either
  deriving DecidableEq
instance : Fintype Table where
  elems := {.zero, .one, .pos, .neg, .both, .either}
  complete x := by cases x <;> decide
def eval : Table → Bool → Bool → Bool
  | .zero,_,_ => false
  | .one,_,_ => true
  | .pos,p,_ => p
  | .neg,_,n => n
  | .both,p,n => p && n
  | .either,p,n => p || n
def op (o a b : Bool) := if o then a || b else a && b
def allowed : Shape → Table → Bool
  | _,.zero | _,.one => true
  | .plus,.pos | .minus,.neg => true
  | .cutAnd,.pos | .cutAnd,.neg | .cutAnd,.both => true
  | .cutOr,.pos | .cutOr,.neg | .cutOr,.either => true
  | _,_ => false
def merge (o : Bool) : Shape → Shape → Option Shape
  | .free,s | s,.free => some s
  | .plus,.plus => some .plus
  | .minus,.minus => some .minus
  | .plus,.minus | .minus,.plus => some (if o then .cutOr else .cutAnd)
  | _,_ => none
def replacement : Shape → Bool
  | .cutOr => true
  | _ => false
set_option maxHeartbeats 2000000 in
theorem gateTable : ∀ o a b c u v, merge o a b=some c →
    allowed a u=true → allowed b v=true →
    ∃ w, allowed c w=true ∧ ∀ p n, eval w p n=op o (eval u p n) (eval v p n) := by
  decide +kernel

def leftFee : Shape → Nat
  | .free | .minus => 0
  | _ => 1
def rightFee : Shape → Nat
  | .free | .plus => 0
  | _ => 1
theorem joinFee : ∀ (o : Bool) (a b : Shape), leftFee a + leftFee b ≤ 1 →
    rightFee a + rightFee b ≤ 1 → ∃ s, merge o a b = some s ∧
    leftFee s = leftFee a + leftFee b ∧ rightFee s = rightFee a + rightFee b := by decide +kernel

inductive Branch (W : Type) where
  | one | two | other (w : W) | gate (op : Bool) (l r : Branch W)
def occurrences {W} (b : Bool) : Branch W → Nat
  | .one => if b then 0 else 1
  | .two => if b then 1 else 0
  | .other _ => 0
  | .gate _ l r => occurrences b l + occurrences b r
def val {W} (x : W → Bool) (p q : Bool) : Branch W → Bool
  | .one => p
  | .two => q
  | .other w => x w
  | .gate t l r => op t (val x p q l) (val x p q r)
theorem twoReads {W} (f : Branch W) (lone : occurrences false f ≤ 1) (ltwo : occurrences true f ≤ 1) :
    ∃ s, leftFee s = occurrences false f ∧ rightFee s = occurrences true f ∧
      ∀ x : W → Bool, ∃ u, allowed s u = true ∧ ∀ p q, val x p q f = eval u p q := by
  induction f with
  | one => exact ⟨.plus,rfl,rfl,fun _ => ⟨.pos,rfl,fun _ _ => rfl⟩⟩
  | two => exact ⟨.minus,rfl,rfl,fun _ => ⟨.neg,rfl,fun _ _ => rfl⟩⟩
  | other w =>
    refine ⟨.free,rfl,rfl,?_⟩
    intro x
    cases h : x w
    · exact ⟨.zero,rfl,fun _ _ => h⟩
    · exact ⟨.one,rfl,fun _ _ => h⟩
  | gate o l r il ir =>
    simp only [occurrences] at lone ltwo ⊢
    obtain ⟨a,al,ar,au⟩ := il (by omega) (by omega)
    obtain ⟨b,bl,br,bu⟩ := ir (by omega) (by omega)
    obtain ⟨s,hs,lfee,rfee⟩ := joinFee o a b (by omega) (by omega)
    refine ⟨s,by omega,by omega,?_⟩
    intro x
    obtain ⟨u,hu,eu⟩ := au x
    obtain ⟨v,hv,ev⟩ := bu x
    obtain ⟨w,hw,ew⟩ := gateTable o a b s u v hs hu hv
    exact ⟨w,hw,fun p q => by simp only [val,eu,ev,ew]⟩

def cut (h : Bool → Bool) (u : Table) (v : Bool) :=
   h (eval u v v) = v ∧ h (eval u false true) = !v ∧ h (eval u true false) = !v
def unary (a b : Bool) (q : Bool) : Bool := if q then b else a
instance (h : Bool → Bool) (u : Table) (v : Bool) : Decidable (cut h u v) := by unfold cut; infer_instance
set_option maxHeartbeats 1000000 in
theorem noSwitch : ∀ (s : Shape) (u v : Table) (a b c d : Bool),
    (a = true → b = true) → (c = true → d = true) → allowed s u = true → allowed s v = true →
    cut (unary a b) u true → cut (unary c d) v false → False := by decide +kernel
theorem unaryEta (h : Bool → Bool) : unary (h false) (h true) = h := by
  funext q
  cases q <;> rfl
theorem cannotSwitch (s : Shape) (u v : Table) (h g : Bool → Bool)
    (mh : h false = true → h true = true) (mg : g false = true → g true = true)
    (hu : allowed s u = true) (hv : allowed s v = true) : cut h u true → cut g v false → False := by
  simpa only [unaryEta] using noSwitch s u v (h false) (h true) (g false) (g true) mh mg hu hv

theorem separate {W} (f : Branch W) (one : occurrences false f ≤ 1) (two : occurrences true f ≤ 1)
    (x y : W → Bool) (h g : Bool → Bool) (mh : h false = true → h true = true) (mg : g false = true → g true = true)
    (hit : h (val x true true f) = true)
    (miss₁ : h (val x false true f) = false) (miss₂ : h (val x true false f) = false)
    (miss : g (val y false false f) = false)
    (hit₁ : g (val y false true f) = true) (hit₂ : g (val y true false f) = true) : False := by
  obtain ⟨s,_,_,prices⟩ := twoReads f one two
  obtain ⟨u,hu,eu⟩ := prices x
  obtain ⟨v,hv,ev⟩ := prices y
  apply cannotSwitch s u v h g mh mg hu hv
  · exact ⟨by rwa [←eu], by rwa [←eu], by rwa [←eu]⟩
  · exact ⟨by rwa [←ev], by rwa [←ev], by rwa [←ev]⟩
end ForkPrice9743

namespace PEqualNP.Outside.L_meta_9743.MedianRepair.Six
open ForkPrice9743
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
def net0 : List (Bool × Nat × Nat) := [(true,24,22),(true,38,42),(true,37,43),(true,44,34),(false,17,45),(true,35,24),(true,27,47),(true,48,28),(true,49,33),(false,7,50),(true,31,35),(true,21,34),(true,53,40),(true,54,52),(false,14,55),(true,36,37),(true,57,21),(true,58,33),(true,23,59),(false,16,60),(true,39,29),(true,62,22),(true,27,63),(true,64,21),(false,1,65),(true,41,27),(true,25,67),(true,68,37),(true,40,69),(false,20,70),(true,32,33),(true,38,29),(true,72,73),(true,74,40),(false,12,75),(true,25,39),(true,77,23),(true,38,78),(true,79,35),(false,18,80),(true,38,31),(true,82,30),(true,27,83),(true,84,36),(false,10,85),(true,29,35),(true,26,87),(true,30,88),(true,89,37),(false,9,90),(true,37,31),(true,28,39),(true,32,93),(true,94,92),(false,11,95),(true,41,22),(true,97,32),(true,35,36),(true,98,99),(false,15,100),(true,38,41),(true,28,26),(true,102,103),(false,0,104),(true,31,25),(true,33,106),(true,107,22),(true,26,108),(false,5,109),(true,30,28),(true,22,40),(true,23,111),(true,112,113),(false,2,114),(true,32,21),(true,25,116),(true,30,117),(true,24,118),(false,4,119),(true,36,40),(true,24,121),(true,26,39),(true,123,122),(false,19,124),(true,34,26),(true,126,32),(true,23,127),(true,27,128),(false,6,129),(true,23,29),(true,41,31),(true,132,131),(false,3,133),(true,25,29),(true,135,36),(true,28,136),(true,34,137),(false,8,138),(true,33,34),(true,30,39),(true,41,140),(true,142,141),(false,13,143),(true,130,96),(true,144,134),(true,125,81),(true,66,46),(true,120,145),(true,147,105),(true,146,115),(true,61,76),(true,152,150),(true,91,149),(true,56,154),(true,86,139),(true,148,101),(true,110,151),(true,71,156),(true,51,158),(true,157,160),(true,155,159),(true,161,153),(true,163,162)]
def net1 : List (Bool × Nat × Nat) := [(true,24,22),(true,38,42),(true,37,43),(true,44,34),(false,17,45),(true,35,24),(true,27,47),(true,48,28),(true,49,33),(false,7,50),(true,31,35),(true,21,34),(true,53,40),(true,54,52),(false,14,55),(true,36,37),(true,57,21),(true,58,33),(true,23,59),(false,16,60),(true,39,29),(true,62,22),(true,27,63),(true,64,21),(false,1,65),(true,41,27),(true,25,67),(true,68,37),(true,40,69),(false,20,70),(true,32,33),(true,38,29),(true,72,73),(true,74,40),(false,12,75),(true,25,39),(true,77,23),(true,38,78),(true,79,35),(false,18,80),(true,38,31),(true,82,30),(true,27,83),(true,84,36),(false,10,85),(true,29,35),(true,26,87),(true,30,88),(true,89,37),(false,9,90),(true,37,31),(true,28,39),(true,32,93),(true,94,92),(false,11,95),(true,41,22),(true,97,32),(true,35,36),(true,98,99),(false,15,100),(true,38,41),(true,28,26),(true,102,103),(false,0,104),(true,31,25),(true,33,106),(true,107,22),(true,26,108),(false,5,109),(true,30,28),(true,22,40),(true,23,111),(true,112,113),(false,2,114),(true,32,21),(true,25,116),(true,30,117),(true,24,118),(false,4,119),(true,36,40),(true,24,121),(true,26,39),(true,123,122),(false,19,124),(true,34,26),(true,126,32),(true,23,127),(true,27,128),(false,6,129),(true,23,29),(true,41,31),(true,132,131),(false,3,133),(true,25,29),(true,135,36),(true,28,136),(true,34,137),(false,8,138),(true,33,34),(true,30,39),(true,41,140),(true,142,141),(false,13,143),(true,130,96),(true,144,134),(true,125,81),(true,66,46),(true,120,145),(true,147,105),(true,146,115),(true,61,76),(true,152,150),(true,91,149),(true,56,154),(true,86,139),(true,148,101),(true,110,151),(true,71,156),(true,51,158),(true,157,160),(true,155,159),(true,161,153),(true,163,162)]
def net2 : List (Bool × Nat × Nat) := [(true,24,22),(true,38,42),(true,37,43),(true,44,34),(false,17,45),(true,35,24),(true,27,47),(true,48,28),(true,49,33),(false,7,50),(true,31,35),(true,21,34),(true,53,40),(true,54,52),(false,14,55),(true,36,37),(true,57,21),(true,58,33),(true,23,59),(false,16,60),(true,39,29),(true,62,22),(true,27,63),(true,64,21),(false,1,65),(true,41,27),(true,25,67),(true,68,37),(true,40,69),(false,20,70),(true,32,33),(true,38,29),(true,72,73),(true,74,40),(false,12,75),(true,25,39),(true,77,23),(true,38,78),(true,79,35),(false,18,80),(true,38,31),(true,82,30),(true,27,83),(true,84,36),(false,10,85),(true,29,35),(true,26,87),(true,30,88),(true,89,37),(false,9,90),(true,37,31),(true,28,39),(true,32,93),(true,94,92),(false,11,95),(true,41,22),(true,97,32),(true,35,36),(true,98,99),(false,15,100),(true,38,41),(true,28,26),(true,102,103),(false,0,104),(true,31,25),(true,33,106),(true,107,22),(true,26,108),(false,5,109),(true,30,28),(true,22,40),(true,23,111),(true,112,113),(false,2,114),(true,32,21),(true,25,116),(true,30,117),(true,24,118),(false,4,119),(true,36,40),(true,24,121),(true,26,39),(true,123,122),(false,19,124),(true,34,26),(true,126,32),(true,23,127),(true,27,128),(false,6,129),(true,23,29),(true,41,31),(true,132,131),(false,3,133),(true,25,29),(true,135,36),(true,28,136),(true,34,137),(false,8,138),(true,33,34),(true,30,39),(true,41,140),(true,142,141),(false,13,143),(true,130,96),(true,144,134),(true,125,81),(true,66,46),(true,120,145),(true,147,105),(true,146,115),(true,61,76),(true,152,150),(true,91,149),(true,56,154),(true,86,139),(true,148,101),(true,110,151),(true,71,156),(true,51,158),(true,157,160),(true,155,159),(true,161,153),(true,163,162)]
def net3 : List (Bool × Nat × Nat) := [(true,24,22),(true,38,42),(true,37,43),(true,44,34),(false,17,45),(true,35,24),(true,27,47),(true,48,28),(true,49,33),(false,7,50),(true,31,35),(true,21,34),(true,53,40),(true,54,52),(false,14,55),(true,36,37),(true,57,21),(true,58,33),(true,23,59),(false,16,60),(true,39,29),(true,62,22),(true,27,63),(true,64,21),(false,1,65),(true,41,27),(true,25,67),(true,68,37),(true,40,69),(false,20,70),(true,32,33),(true,38,29),(true,72,73),(true,74,40),(false,12,75),(true,25,39),(true,77,23),(true,38,78),(true,79,35),(false,18,80),(true,38,31),(true,82,30),(true,27,83),(true,84,36),(false,10,85),(true,29,35),(true,26,87),(true,30,88),(true,89,37),(false,9,90),(true,37,31),(true,28,39),(true,32,93),(true,94,92),(false,11,95),(true,41,22),(true,97,32),(true,35,36),(true,98,99),(false,15,100),(true,38,41),(true,28,26),(true,102,103),(false,0,104),(true,31,25),(true,33,106),(true,107,22),(true,26,108),(false,5,109),(true,30,28),(true,22,40),(true,23,111),(true,112,113),(false,2,114),(true,32,21),(true,25,116),(true,30,117),(true,24,118),(false,4,119),(true,36,40),(true,24,121),(true,26,39),(true,123,122),(false,19,124),(true,34,26),(true,126,32),(true,23,127),(true,27,128),(false,6,129),(true,23,29),(true,41,31),(true,132,131),(false,3,133),(true,25,29),(true,135,36),(true,28,136),(true,34,137),(false,8,138),(true,33,34),(true,30,39),(true,41,140),(true,142,141),(false,13,143),(true,130,96),(true,144,134),(true,125,81),(true,66,46),(true,120,145),(true,147,105),(true,146,115),(true,61,76),(true,152,150),(true,91,149),(true,56,154),(true,86,139),(true,148,101),(true,110,151),(true,71,156),(true,51,158),(true,157,160),(true,155,159),(true,161,153),(true,163,162)]
def net4 : List (Bool × Nat × Nat) := [(true,24,22),(true,38,42),(true,37,43),(true,44,34),(false,17,45),(true,35,24),(true,27,47),(true,48,28),(true,49,33),(false,7,50),(true,31,35),(true,21,34),(true,53,40),(true,54,52),(false,14,55),(true,36,37),(true,57,21),(true,58,33),(true,23,59),(false,16,60),(true,39,29),(true,62,22),(true,27,63),(true,64,21),(false,1,65),(true,41,27),(true,25,67),(true,68,37),(true,40,69),(false,20,70),(true,32,33),(true,38,29),(true,72,73),(true,74,40),(false,12,75),(true,25,39),(true,77,23),(true,38,78),(true,79,35),(false,18,80),(true,38,31),(true,82,30),(true,27,83),(true,84,36),(false,10,85),(true,29,35),(true,26,87),(true,30,88),(true,89,37),(false,9,90),(true,37,31),(true,28,39),(true,32,93),(true,94,92),(false,11,95),(true,41,22),(true,97,32),(true,35,36),(true,98,99),(false,15,100),(true,38,41),(true,28,26),(true,102,103),(false,0,104),(true,31,25),(true,33,106),(true,107,22),(true,26,108),(false,5,109),(true,30,28),(true,22,40),(true,23,111),(true,112,113),(false,2,114),(true,32,21),(true,25,116),(true,30,117),(true,24,118),(false,4,119),(true,36,40),(true,24,121),(true,26,39),(true,123,122),(false,19,124),(true,34,26),(true,126,32),(true,23,127),(true,27,128),(false,6,129),(true,24,23),(true,41,31),(true,132,131),(false,3,133),(true,25,29),(true,135,36),(true,28,136),(true,34,137),(false,8,138),(true,33,34),(true,30,39),(true,41,140),(true,142,141),(false,13,143),(true,130,96),(true,144,134),(true,125,81),(true,66,46),(true,120,145),(true,147,105),(true,146,115),(true,61,76),(true,152,150),(true,91,149),(true,56,154),(true,86,139),(true,148,101),(true,110,151),(true,71,156),(true,51,158),(true,157,160),(true,155,159),(true,161,153),(true,163,162)]
def net5 : List (Bool × Nat × Nat) := [(true,24,22),(true,38,42),(true,37,43),(true,44,34),(false,17,45),(true,35,24),(true,27,47),(true,48,28),(true,49,33),(false,7,50),(true,31,35),(true,21,34),(true,53,40),(true,54,52),(false,14,55),(true,36,37),(true,57,21),(true,58,33),(true,23,59),(false,16,60),(true,39,29),(true,62,22),(true,27,63),(true,64,21),(false,1,65),(true,41,27),(true,25,67),(true,68,37),(true,40,69),(false,20,70),(true,32,33),(true,38,29),(true,72,73),(true,74,40),(false,12,75),(true,25,39),(true,77,23),(true,38,78),(true,79,35),(false,18,80),(true,38,31),(true,82,30),(true,27,83),(true,84,36),(false,10,85),(true,29,35),(true,26,87),(true,30,88),(true,89,37),(false,9,90),(true,37,31),(true,28,39),(true,32,93),(true,94,92),(false,11,95),(true,41,22),(true,97,32),(true,35,36),(true,98,99),(false,15,100),(true,38,41),(true,28,26),(true,102,103),(false,0,104),(true,31,25),(true,33,106),(true,107,22),(true,26,108),(false,5,109),(true,30,28),(true,22,40),(true,23,111),(true,112,113),(false,2,114),(true,32,21),(true,25,116),(true,30,117),(true,24,118),(false,4,119),(true,36,40),(true,24,121),(true,26,39),(true,123,122),(false,19,124),(true,34,26),(true,126,32),(true,23,127),(true,27,128),(false,6,129),(true,24,23),(true,41,31),(true,132,131),(false,3,133),(true,25,29),(true,135,36),(true,28,136),(true,34,137),(false,8,138),(true,33,34),(true,30,39),(true,41,140),(true,142,141),(false,13,143),(true,130,96),(true,144,134),(true,125,81),(true,66,46),(true,120,145),(true,147,105),(true,146,115),(true,61,76),(true,152,150),(true,91,149),(true,56,154),(true,86,139),(true,148,101),(true,110,151),(true,71,156),(true,51,158),(true,157,160),(true,155,159),(true,161,153),(true,163,162)]
def net6 : List (Bool × Nat × Nat) := [(true,24,22),(true,38,42),(true,37,43),(true,44,34),(false,17,45),(true,35,24),(true,27,47),(true,48,28),(true,49,33),(false,7,50),(true,31,35),(true,21,34),(true,53,40),(true,54,52),(false,14,55),(true,36,37),(true,57,21),(true,58,33),(true,23,59),(false,16,60),(true,39,29),(true,62,22),(true,27,63),(true,64,21),(false,1,65),(true,41,27),(true,25,67),(true,68,37),(true,40,69),(false,20,70),(true,32,33),(true,38,29),(true,72,73),(true,74,40),(false,12,75),(true,25,39),(true,77,23),(true,38,78),(true,79,35),(false,18,80),(true,38,31),(true,82,30),(true,27,83),(true,84,36),(false,10,85),(true,29,35),(true,26,87),(true,30,88),(true,89,37),(false,9,90),(true,37,31),(true,28,39),(true,32,93),(true,94,92),(false,11,95),(true,41,22),(true,97,32),(true,35,36),(true,98,99),(false,15,100),(true,38,41),(true,28,26),(true,102,103),(false,0,104),(true,31,25),(true,33,106),(true,107,22),(true,26,108),(false,5,109),(true,30,28),(true,22,40),(true,23,111),(true,112,113),(false,2,114),(true,32,21),(true,25,116),(true,30,117),(true,24,118),(false,4,119),(true,36,40),(true,24,121),(true,26,39),(true,123,122),(false,19,124),(true,34,26),(true,126,32),(true,23,127),(true,27,128),(false,6,129),(true,24,29),(true,41,23),(true,132,131),(false,3,133),(true,25,29),(true,135,36),(true,28,136),(true,34,137),(false,8,138),(true,33,34),(true,30,39),(true,41,140),(true,142,141),(false,13,143),(true,130,96),(true,144,134),(true,125,81),(true,66,46),(true,120,145),(true,147,105),(true,146,115),(true,61,76),(true,152,150),(true,91,149),(true,56,154),(true,86,139),(true,148,101),(true,110,151),(true,71,156),(true,51,158),(true,157,160),(true,155,159),(true,161,153),(true,163,162)]
def net (d : Fin 7) := (#[net0,net1,net2,net3,net4,net5,net6][d.val]?).getD []
abbrev Port := Nat × Nat
def edge (edges : List Port) (x : Nat) : Bool :=
  edges.any fun e => x.testBit e.1 && x.testBit e.2
def board : List Port := [(0, 26), (0, 28), (0, 38), (0, 41), (1, 21), (1, 22), (1, 27), (1, 29), (1, 39), (2, 22), (2, 23), (2, 28), (2, 30), (2, 40), (3, 23), (3, 24), (3, 29), (3, 31), (3, 41), (4, 21), (4, 24), (4, 25), (4, 30), (4, 32), (5, 22), (5, 25), (5, 26), (5, 31), (5, 33), (6, 23), (6, 26), (6, 27), (6, 32), (6, 34), (7, 24), (7, 27), (7, 28), (7, 33), (7, 35), (8, 25), (8, 28), (8, 29), (8, 34), (8, 36), (9, 26), (9, 29), (9, 30), (9, 35), (9, 37), (10, 27), (10, 30), (10, 31), (10, 36), (10, 38), (11, 28), (11, 31), (11, 32), (11, 37), (11, 39), (12, 29), (12, 32), (12, 33), (12, 38), (12, 40), (13, 30), (13, 33), (13, 34), (13, 39), (13, 41), (14, 21), (14, 31), (14, 34), (14, 35), (14, 40), (15, 22), (15, 32), (15, 35), (15, 36), (15, 41), (16, 21), (16, 23), (16, 33), (16, 36), (16, 37), (17, 22), (17, 24), (17, 34), (17, 37), (17, 38), (18, 23), (18, 25), (18, 35), (18, 38), (18, 39), (19, 24), (19, 26), (19, 36), (19, 39), (19, 40), (20, 25), (20, 27), (20, 37), (20, 40), (20, 41)]
def runGate (st : Nat × Nat) (g : Bool × Nat × Nat) : Nat × Nat :=
  let x := st.2.testBit g.2.1
  let y := st.2.testBit g.2.2
  let z := if g.1 then x || y else x && y
  (st.1+1, if z then st.2 ||| 2^st.1 else st.2)
def bits (ids : List Nat) (x : Nat) : Nat :=
  ids.foldr (fun i k => 2*k+(if x.testBit i then 1 else 0)) 0

def cutState (d : Fin 7) (m : Nat) := ((net d).take 104).foldl runGate (42,m)
def view (d : Fin 7) (m : Nat) :=
  bits [13,23,24,29,30,31,33,34,39,131,140,141] (cutState d m).2
def finish (d : Fin 7) (m : Nat) (b : Bool) :=
  let saved := (cutState d m).2
  let value := if b then saved ||| 2^146 else saved
  (((net d).drop 105).foldl runGate (147,value)).2.testBit 164
def sample (r : Fin 6) : Nat := (#[2199023255560,2199023255552,8,8396800,2199031652352,8396808][r.val]?).getD 0
def side (r : Fin 6) := decide (3 ≤ r.val)
def leftBit (r : Fin 6) := (r.val==0) || (r.val==2) || (r.val==5)
def rightBit (r : Fin 6) := (r.val==0) || (r.val==1) || (r.val==4)
def answer (r : Fin 6) := (r.val==0) || decide (4≤r.val)
def signature (d : Fin 7) (sideOn : Bool) : Nat :=
  if sideOn then (if d.val=6 then 3 else 515) else 0
def context (d : Fin 7) (sideOn : Bool) (i : Fin 12) := (signature d sideOn).testBit i.val
def audit (d : Fin 7) (r : Fin 6) : Bool :=
  let m := sample r
  decide (m < 2^42) && (view d m == signature d (side r)) &&
    (m.testBit 3 == leftBit r) && (m.testBit 41 == rightBit r) &&
    (edge board m == answer r) && (finish d m false == false) && (finish d m true == true)
theorem audit0 : ∀ r : Fin 6, audit 0 r=true := by decide +kernel
theorem audit1 : ∀ r : Fin 6, audit 1 r=true := by decide +kernel
theorem audit2 : ∀ r : Fin 6, audit 2 r=true := by decide +kernel
theorem audit3 : ∀ r : Fin 6, audit 3 r=true := by decide +kernel
theorem audit4 : ∀ r : Fin 6, audit 4 r=true := by decide +kernel
theorem audit5 : ∀ r : Fin 6, audit 5 r=true := by decide +kernel
theorem audit6 : ∀ r : Fin 6, audit 6 r=true := by decide +kernel

theorem audited (d : Fin 7) (r : Fin 6) : audit d r=true := by
  fin_cases d
  · exact audit0 r
  · exact audit1 r
  · exact audit2 r
  · exact audit3 r
  · exact audit4 r
  · exact audit5 r
  · exact audit6 r

def decoded (d : Fin 7) (f : Branch (Fin 12)) (m : Nat) : Bool :=
  val (fun i : Fin 12 => (view d m).testBit i.val) (m.testBit 3) (m.testBit 41) f

theorem impossible (d : Fin 7) (f : Branch (Fin 12))
    (read3 : occurrences false f ≤ 1) (read41 : occurrences true f ≤ 1)
    (correct : ∀ m : Nat, m<2^42 → finish d m (decoded d f m) = edge board m) : False := by
  have row (r : Fin 6) :
      val (context d (side r)) (leftBit r) (rightBit r) f = answer r := by
    have chk := audited d r
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] at chk
    obtain ⟨bound,v,l,rr,a,z,o⟩ := chk
    have idb (b : Bool) : finish d (sample r) b = b := by cases b <;> assumption
    have features : (fun i : Fin 12 => (view d (sample r)).testBit i.val) = context d (side r) := by
      funext i
      change (view d (sample r)).testBit i.val = (signature d (side r)).testBit i.val
      exact congrArg (fun u : Nat => u.testBit i.val) v
    have ev : decoded d f (sample r) =
        val (context d (side r)) (leftBit r) (rightBit r) f := by
      unfold decoded
      rw [features,l,rr]
    exact ev.symm.trans ((idb _).symm.trans ((correct _ bound).trans a))
  exact separate f read3 read41 (context d false) (context d true) id id
    (fun _ => rfl) (fun _ => rfl) (row 0) (row 1) (row 2) (row 3) (row 4) (row 5)
end PEqualNP.Outside.L_meta_9743.MedianRepair.Six
