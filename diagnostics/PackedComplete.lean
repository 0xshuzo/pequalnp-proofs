import PEqualNP.Defs

namespace Residual18862
variable {U I : Type} [DecidableEq U]
inductive Tape (step : U → U → U → Prop) (S : Finset U) : Nat → Finset U → Prop where
  | nil : Tape step S 0 S
  | snoc {n B a b w} : Tape step S n B → a ∈ B → b ∈ B → step a b w →
      Tape step S (n+1) (insert w B)

def Hits (sep : I → U → Prop) (F : Finset U) := ∀ i, ∃ v ∈ F, sep i v

theorem back {step : U → U → U → Prop} {S B : Finset U} {n : Nat}
    (t : Tape step S n B) (cold : U → Bool) (sep : I → U → Prop)
    (push : ∀ a b w, step a b w → ∀ i, sep i w → sep i a ∨ sep i b)
    (hot : ∀ a b w, step a b w → cold w = false → cold a = false ∨ cold b = false)
    (F : Finset U) (sub : F ⊆ B) (hit : Hits sep F) :
    ∃ E ⊆ S, Hits sep E ∧ (E.filter (fun v => cold v = true)).card ≤
      n + (F.filter (fun v => cold v = true)).card := by
  classical
  induction t generalizing F with
  | nil => exact ⟨F,sub,hit,by simp⟩
  | @snoc n B a b w tail ha hb hs ih =>
    by_cases hw : w ∈ F
    · let R := F.erase w
      let T := insert a (insert b R)
      have tr : R ⊆ B := by
        intro x hx
        have xx := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (sub xx.2)).resolve_left xx.1
      have ts : T ⊆ B := Finset.insert_subset ha (Finset.insert_subset hb tr)
      have th : Hits sep T := by
        intro i
        obtain ⟨v,hv,sv⟩ := hit i
        by_cases eq : v = w
        · subst v
          rcases push a b w hs i sv with sa|sb
          · exact ⟨a,by simp [T],sa⟩
          · exact ⟨b,by simp [T],sb⟩
        · exact ⟨v,by simp [T,R,eq,hv],sv⟩
      obtain ⟨E,hE,eH,cE⟩ := ih T ts th
      refine ⟨E,hE,eH,?_⟩
      let C := fun x : U => cold x = true
      have delta : (T.filter C).card ≤ (F.filter C).card + 1 := by
        have er : insert w R = F := Finset.insert_erase hw
        have absent : w ∉ R.filter C := by simp [R]
        have ca (x : U) (V : Finset U) : (insert x V).card ≤ V.card + 1 := Finset.card_insert_le _ _
        by_cases c : C w
        · have re : (F.filter C).card = (R.filter C).card + 1 := by
            rw [← er,Finset.filter_insert,if_pos c,Finset.card_insert_of_notMem absent]
          have a1 := ca a (insert b (R.filter C))
          have a2 := ca b (R.filter C)
          have a3 := ca a (R.filter C)
          by_cases ax : C a <;> by_cases bx : C b <;> simp [T,Finset.filter_insert,ax,bx] <;> omega
        · have re : (F.filter C).card = (R.filter C).card := by
            rw [← er,Finset.filter_insert,if_neg c]
          have cw : cold w = false := by simpa [C] using c
          rcases hot a b w hs cw with a0|b0
          · have ax : ¬ C a := by simp [C,a0]
            have a1 := ca b (R.filter C)
            by_cases bx : C b <;> simp [T,Finset.filter_insert,ax,bx] <;> omega
          · have bx : ¬ C b := by simp [C,b0]
            have a1 := ca a (R.filter C)
            by_cases ax : C a <;> simp [T,Finset.filter_insert,ax,bx] <;> omega
      change (E.filter C).card ≤ n + (T.filter C).card at cE
      change (E.filter C).card ≤ n + 1 + (F.filter C).card
      omega
    · have sub' : F ⊆ B := by
        intro v hv
        exact (Finset.mem_insert.mp (sub hv)).resolve_left (fun e => hw (e ▸ hv))
      obtain ⟨E,hE,eH,cE⟩ := ih F sub' hit
      exact ⟨E,hE,eH,by omega⟩

theorem price [Fintype I] {step : U → U → U → Prop} {S B : Finset U} {n : Nat}
    (t : Tape step S n B) (cold : U → Bool) (sep : I → U → Prop)
    (push : ∀ a b w, step a b w → ∀ i, sep i w → sep i a ∨ sep i b)
    (hot : ∀ a b w, step a b w → cold w = false → cold a = false ∨ cold b = false)
    (idW : I → U) (inj : Function.Injective idW)
    (idCold : ∀ i, cold (idW i) = true)
    (force : ∀ i w, w ∈ S → sep i w → w = idW i)
    (F : Finset U) (sub : F ⊆ B) (hit : Hits sep F) (lit : ∀ w ∈ F, cold w = false) :
    Fintype.card I ≤ n := by
  classical
  obtain ⟨E,es,eh,bound⟩ := back t cold sep push hot F sub hit
  have ez : F.filter (fun v => cold v = true) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have m := Finset.mem_filter.mp hv
    simp [lit v m.1] at m
  rw [ez] at bound
  simp only [Finset.card_empty,Nat.add_zero] at bound
  have contained : Finset.univ.image idW ⊆ E.filter (fun v => cold v = true) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨v,he,hs⟩ := eh i
    have eq := force i v (es he) hs
    exact Finset.mem_filter.mpr ⟨eq ▸ he,idCold i⟩
  have le := Finset.card_le_card contained
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ] at le
  exact le.trans bound
end Residual18862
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


def codeGate (xs : List Nat) (g : Instr) : Nat :=
  if g.1 then xs.getD g.2.1 0 &&& xs.getD g.2.2 0 else xs.getD g.2.1 0 ||| xs.getD g.2.2 0
def codeRun (xs : List Nat) (P : List Instr) : List Nat :=
  P.foldl (fun bank g => bank ++ [codeGate bank g]) xs
theorem codeGet {r} (xs : List Nat) (i : Nat) :
    (xs.map (@word r)).getD i (word 0) = word (xs.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases xs[i]? <;> rfl
theorem codeMap {r} (xs : List Nat) (P : List Instr) :
    (codeRun xs P).map (@word r) = run (xs.map word) P := by
  induction P generalizing xs with
  | nil => rfl
  | cons g P ih =>
    change (codeRun (xs ++ [codeGate xs g]) P).map _ = run (xs.map _ ++ [applyGate (xs.map _) g]) P
    rw [ih,List.map_append,List.map_singleton]
    have e : word (r:=r) (codeGate xs g) = applyGate (xs.map word) g := by
      funext j
      cases h : g.1 <;> simp [codeGate,applyGate,h,codeGet,word,meet,join,Nat.testBit_and,Nat.testBit_or]
    rw [e]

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
def columns : List Nat := [66, 68, 0, 72, 127, 0, 0, 0, 0, 80, 0, 0, 0, 62, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
theorem raw_codes : raw = columns.map word := by decide +kernel
theorem prefix_bound : ∀ v ∈ (run raw oldGates ++ [word 0,word 127]), v ∈ pool := by
  have num : ∀ v ∈ (codeRun columns oldGates ++ [0,127]), v ∈ bank := by decide +kernel
  intro v hv
  rw [raw_codes,← codeMap] at hv
  have mapped : v ∈ (codeRun columns oldGates ++ [0,127]).map word := by
    simpa only [List.map_append,List.map_cons,List.map_nil] using hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mapped
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (num w hw))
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
def columns : List Nat := [4130, 5124, 6208, 5128, 8191, 0, 0, 0, 6272, 5136, 0, 0, 6400, 2590, 2016, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
theorem raw_codes : raw = columns.map word := by decide +kernel
theorem prefix_bound : ∀ v ∈ (run raw oldGates ++ [word 0,word 8191]), v ∈ pool := by
  have num : ∀ v ∈ (codeRun columns oldGates ++ [0,8191]), v ∈ bank := by decide +kernel
  intro v hv
  rw [raw_codes,← codeMap] at hv
  have mapped : v ∈ (codeRun columns oldGates ++ [0,8191]).map word := by
    simpa only [List.map_append,List.map_cons,List.map_nil] using hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mapped
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (num w hw))
end Two
end Panel18862

namespace Panel18862
open Residual18862
def bin {r} (a b w : V r) := w = meet a b ∨ w = join a b

theorem bound {r d : Nat} (z : Fin r) (idW : Fin d → V r) (idx : Function.Injective idW)
    (pair : Fin d → Fin r × Fin r) (S B : Finset (V r)) (n : Nat)
    (tape : Tape bin S n B)
    (idCold : ∀ i, idW i z = false)
    (force : ∀ i w, w ∈ S → w (pair i).1 = true → w (pair i).2 = false → w = idW i)
    (a b goal : V r) (aB : a ∈ B) (bB : b ∈ B) (ok : meet a b = goal)
    (g0 : goal z = true) (g : ∀ i, goal (pair i).1 = true ∧ goal (pair i).2 = false) : d ≤ n := by
  let cold := fun w : V r => !(w z)
  let sep := fun i : Fin d => fun w : V r => w (pair i).1 = true ∧ w (pair i).2 = false
  have push (u v w : V r) (h : bin u v w) (i : Fin d) : sep i w → sep i u ∨ sep i v := by
    rcases h with rfl|rfl <;> simp only [sep,meet,join] <;> generalize (pair i).1 = p <;> generalize (pair i).2 = q <;>
      cases u p <;> cases u q <;> cases v p <;> cases v q <;> decide
  have hot (u v w : V r) (h : bin u v w) : cold w = false → cold u = false ∨ cold v = false := by
    rcases h with rfl|rfl <;> simp only [cold,meet,join] <;> cases u z <;> cases v z <;> decide
  have val (j : Fin r) : (a j && b j) = goal j := congrFun ok j
  have light : a z = true ∧ b z = true := by
    have h := (val z).trans g0
    simpa using h
  have hhit : Hits sep {a,b} := by
    intro i
    obtain ⟨p,q⟩ := g i
    have hp : a (pair i).1 = true ∧ b (pair i).1 = true := by simpa using (val _).trans p
    have hn := (val _).trans q
    cases ha : a (pair i).2 with
    | false => exact ⟨a,by simp,hp.1,ha⟩
    | true =>
      have hb : b (pair i).2 = false := by simpa [ha] using hn
      exact ⟨b,by simp,hp.2,hb⟩
  have paid := price tape cold sep push hot idW idx (fun i => by simp [cold,idCold i])
    (fun i w h v => force i w h v.1 v.2) ({a,b}) (Finset.insert_subset aB (Finset.singleton_subset_iff.mpr bB)) hhit
    (by intro w hw; rcases Finset.mem_insert.mp hw with rfl|h
        · simp [cold,light.1]
        · have e : w = b := Finset.mem_singleton.mp h
          simp [cold,e,light.2])
  simpa using paid

/-- Overapproximating the initial bank permits invalid integer references (false) and all sharing. -/
theorem fromList {r} (B : Finset (V r)) (xs : List (V r)) (P : List Instr)
    (zeroB : word 0 ∈ B) (memB : ∀ w ∈ xs, w ∈ B) :
    ∃ T, Tape bin B P.length T ∧ ∀ w ∈ run xs P, w ∈ T := by
  classical
  induction P generalizing xs B with
  | nil => exact ⟨B,.nil,memB⟩
  | cons g gs ih =>
    let w := applyGate xs g
    let l := xs.getD g.2.1 (word 0)
    let v := xs.getD g.2.2 (word 0)
    have getmem (i : Nat) : xs.getD i (word 0) ∈ B := by
      rw [List.getD_eq_getElem?_getD]
      cases h : xs[i]? with
      | none => exact zeroB
      | some x => exact memB x (List.mem_of_getElem? h)
    have hs : bin l v w := by cases h : g.1 <;> simp [bin,w,l,v,applyGate,h]
    obtain ⟨T,t,hT⟩ := ih (insert w B) (xs++[w]) (Finset.mem_insert_of_mem zeroB) (by
      intro a ha
      rcases List.mem_append.mp ha with hx|hw
      · exact Finset.mem_insert_of_mem (memB a hx)
      · exact Finset.mem_insert.mpr (Or.inl (List.mem_singleton.mp hw)))
    have start : Tape bin B 1 (insert w B) := .snoc .nil (getmem _) (getmem _) hs
    have append {A : Finset (V r)} {k} (r1 : Tape bin (insert w B) k A) :
        Tape bin B (1+k) A := by
      induction r1 with
      | nil => exact start
      | snoc _ m n op rec => exact .snoc rec m n op
    exact ⟨T,by simpa [Nat.add_comm] using append t,hT⟩

namespace One
theorem suffix_lower (P : List Instr) (a b : W)
    (aT : a ∈ run (run raw oldGates ++ [word 0,word 127]) P)
    (bT : b ∈ run (run raw oldGates ++ [word 0,word 127]) P)
    (ok : meet a b = target) : 5 ≤ P.length := by
  obtain ⟨T,t,hT⟩ := fromList pool _ P (by decide +kernel) prefix_bound
  exact bound 0 _ distinct pair pool T P.length t raw_cold domain a b target
    (hT a aT) (hT b bT) ok target_data.1 target_data.2
end One

namespace Two
theorem suffix_lower (P : List Instr) (a b : W)
    (aT : a ∈ run (run raw oldGates ++ [word 0,word 8191]) P)
    (bT : b ∈ run (run raw oldGates ++ [word 0,word 8191]) P)
    (ok : meet a b = target) : 9 ≤ P.length := by
  obtain ⟨T,t,hT⟩ := fromList pool _ P (by decide +kernel) prefix_bound
  exact bound 0 _ distinct pair pool T P.length t raw_cold domain a b target
    (hT a aT) (hT b bT) ok target_data.1 target_data.2
end Two
end Panel18862
namespace Panel18862
abbrev Board := Fin 26 → Bool
abbrev Signal := Board → Bool
def physicalInputs : List Signal := (List.finRange 26).map (fun j x => x j)
def meetP (a b : Signal) : Signal := fun x => a x && b x
def joinP (a b : Signal) : Signal := fun x => a x || b x
def physicalGate (xs : List Signal) (g : Instr) : Signal :=
  let a := xs.getD g.2.1 (fun _ => false)
  let b := xs.getD g.2.2 (fun _ => false)
  if g.1 then meetP a b else joinP a b
def physicalRun (xs : List Signal) (P : List Instr) : List Signal :=
  P.foldl (fun bank g => bank ++ [physicalGate bank g]) xs
def original (x : Board) : Prop := ∃ p l : Fin 13,
  (p.val + l.val) % 13 ∈ ([0,1,3,9] : List Nat) ∧ x (Fin.castAdd 13 p) = true ∧
  x (Fin.natAdd 13 l) = true
instance (x : Board) : Decidable (original x) := by unfold original; infer_instance
def subBoard {r} (rows : List Nat) (j : Fin r) : Board := fun i => (rows.getD j.val 0).testBit i.val
def restrictSig {r} (rows : List Nat) (w : Signal) : V r := fun j => w (subBoard rows j)
theorem restrictGet {r : Nat} (rows : List Nat) (xs : List Signal) (i : Nat) :
  (xs.map (restrictSig (r:=r) rows)).getD i (word 0) =
    restrictSig rows (xs.getD i (fun _ => false)) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases xs[i]? with
  | none => funext j; simp [word,restrictSig]
  | some x => rfl
theorem restrictRun {r : Nat} (rows : List Nat) (P : List Instr) (xs : List Signal) :
    (physicalRun xs P).map (restrictSig (r:=r) rows) = run (xs.map (restrictSig rows)) P := by
  induction P generalizing xs with
  | nil => rfl
  | cons g P ih =>
    change (physicalRun (xs ++ [physicalGate xs g]) P).map _ =
      run (xs.map _ ++ [applyGate (xs.map _) g]) P
    rw [ih,List.map_append,List.map_singleton]
    have eq : restrictSig rows (physicalGate xs g) = applyGate (xs.map (restrictSig (r:=r) rows)) g := by
      simp only [physicalGate,applyGate,restrictGet]
      cases g.1 <;> rfl
    rw [eq]

namespace One
def fullBank (P : List Instr) := physicalRun
  (physicalRun physicalInputs oldGates ++ [(fun _ => false),(fun _ => true)]) P
theorem target_physical (j : Fin 7) : original (subBoard boards j) ↔ target j = true := by
  exact (by decide +kernel : ∀ j : Fin 7, original (subBoard boards j) ↔ target j = true) j
theorem suffix_physical (P : List Instr) (A B : Signal)
    (a : A ∈ fullBank P) (b : B ∈ fullBank P)
    (computes : ∀ x, (A x && B x) = true ↔ original x) :
    5 ≤ P.length := by
  have init : physicalInputs.map (restrictSig (r:=7) boards) = raw := by
    rfl
  have agree : (fullBank P).map (restrictSig (r:=7) boards) =
      run (run raw oldGates ++ [word 0,word 127]) P := by
    rw [fullBank,restrictRun,List.map_append,restrictRun,init]
    have lit : ([(fun _ : Board => false),(fun _ : Board => true)] : List Signal).map (restrictSig boards) =
        [word (r:=7) 0,word 127] := by decide +kernel
    rw [lit]
  apply suffix_lower P (restrictSig boards A) (restrictSig boards B)
  · rw [← agree]
    exact List.mem_map_of_mem a
  · rw [← agree]
    exact List.mem_map_of_mem b
  · funext j
    have eq := (computes (subBoard boards j)).trans (target_physical j)
    change (A (subBoard boards j) && B (subBoard boards j)) = target j
    exact Bool.eq_iff_iff.mpr eq
end One

namespace Two
def fullBank (P : List Instr) := physicalRun
  (physicalRun physicalInputs oldGates ++ [(fun _ => false),(fun _ => true)]) P
theorem target_physical (j : Fin 13) : original (subBoard boards j) ↔ target j = true := by
  exact (by decide +kernel : ∀ j : Fin 13, original (subBoard boards j) ↔ target j = true) j
theorem suffix_physical (P : List Instr) (A B : Signal)
    (a : A ∈ fullBank P) (b : B ∈ fullBank P)
    (computes : ∀ x, (A x && B x) = true ↔ original x) :
    9 ≤ P.length := by
  have init : physicalInputs.map (restrictSig (r:=13) boards) = raw := by
    rfl
  have agree : (fullBank P).map (restrictSig (r:=13) boards) =
      run (run raw oldGates ++ [word 0,word 8191]) P := by
    rw [fullBank,restrictRun,List.map_append,restrictRun,init]
    have lit : ([(fun _ : Board => false),(fun _ : Board => true)] : List Signal).map (restrictSig boards) =
        [word (r:=13) 0,word 8191] := by decide +kernel
    rw [lit]
  apply suffix_lower P (restrictSig boards A) (restrictSig boards B)
  · rw [← agree]
    exact List.mem_map_of_mem a
  · rw [← agree]
    exact List.mem_map_of_mem b
  · funext j
    have eq := (computes (subBoard boards j)).trans (target_physical j)
    change (A (subBoard boards j) && B (subBoard boards j)) = target j
    exact Bool.eq_iff_iff.mpr eq
end Two
end Panel18862
