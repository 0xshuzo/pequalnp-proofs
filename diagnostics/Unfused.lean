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


def pin (i : Nat) : Fin 26 := ⟨i % 26, Nat.mod_lt _ (by decide)⟩
def pencil (c mask : Nat) : Signal := fun x => (List.range 4).any (fun j =>
  mask.testBit j && x (pin ((([0,1,3,9] : List Nat).getD j 0 + 13 - c) % 13)))
def star (c : Nat) : Signal := fun x => x (pin (13+c)) && pencil c 15 x
def seeds (k : Nat) : List Signal := physicalInputs ++ [(fun _ => false),(fun _ => true)] ++
  (List.range (13-k)).flatMap (fun j => (List.range 16).map (pencil (k+j)) ++ [star (k+j)])
namespace NoUnionOne
abbrev W := V 19
def boards : List Nat := [33562100, 15861, 24052, 40436, 73204, 138740, 269812, 531956, 1056244, 2104820, 4201972, 8396276, 16784884, 15862, 15868, 16372, 7668, 8191, 15860]
def idx : Fin 16 → Nat := fun i => ([319490, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 131074, 139264, 147456, 163840] : List Nat).getD i.val 0
def pair : Fin 16 → (Fin 19 × Fin 19) := fun i =>
  ([(1,17), (2,16), (3,16), (4,16), (5,16), (6,16), (7,16), (8,16), (9,16), (10,16), (11,16), (12,16), (1,18), (13,18), (14,18), (15,18)] : List (Fin 19 × Fin 19)).getD i.val (0,0)
def bank : List Nat := [0, 1, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 131074, 139264, 147456, 163840, 319490, 524287]
def pool : Finset W := (bank.map word).toFinset
def target : W := word 65535
theorem edge_bind (j : Fin 19) : edge (boards.getD j.val 0) = target j := by
  exact (by decide +kernel : ∀ j : Fin 19, edge (boards.getD j.val 0) = target j) j
theorem distinct : Function.Injective (fun i : Fin 16 => (word (idx i) : W)) := by
  exact (by decide +kernel : ∀ i j : Fin 16, (word (idx i) : W) = word (idx j) → i = j)
theorem domain (i : Fin 16) (w : W) (hw : w ∈ pool)
    (hp : w (pair i).1 = true) (hn : w (pair i).2 = false) : w = word (idx i) := by
  have h : ∀ i : Fin 16, ∀ x ∈ bank, (word x : W) (pair i).1 = true →
      (word x : W) (pair i).2 = false → (word x : W) = word (idx i) := by decide +kernel
  have m : w ∈ bank.map word := List.mem_toFinset.mp hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  exact h i x hx hp hn
theorem raw_cold : ∀ i : Fin 16, (word (idx i) : W) 0 = false := by decide +kernel
theorem target_data : target 0 = true ∧ ∀ i : Fin 16, target (pair i).1 = true ∧ target (pair i).2 = false := by decide +kernel

theorem seed_bound : ∀ w ∈ (seeds 1).map (restrictSig (r:=19) boards), w ∈ pool := by
  have num : ((seeds 1).map (restrictSig (r:=19) boards)).all (fun w => decide (w ∈ pool)) = true := by decide +kernel
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp num w hw)
theorem board_truth : ∀ j : Fin 19, original (subBoard boards j) ↔ target j = true := by decide +kernel
theorem arbitrarySuffix (xs : List Signal) (P : List Instr) (A B : Signal)
    (seeded : ∀ q ∈ xs, q ∈ seeds 1) (a : A ∈ physicalRun xs P) (b : B ∈ physicalRun xs P)
    (computes : ∀ x, (A x && B x) = true ↔ original x) : 16 ≤ P.length := by
  let proj := restrictSig (r:=19) boards
  have inc : ∀ w ∈ xs.map proj, w ∈ pool := by
    intro w hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
    exact seed_bound _ (List.mem_map_of_mem (seeded q hq))
  obtain ⟨T,t,hT⟩ := fromList pool (xs.map proj) P (by decide +kernel) inc
  have valid (q : Signal) (hq : q ∈ physicalRun xs P) : proj q ∈ T := by
    apply hT
    rw [← restrictRun boards P xs]
    exact List.mem_map_of_mem hq
  apply bound 0 _ distinct pair pool T P.length t raw_cold domain (proj A) (proj B) target
    (valid A a) (valid B b) _ target_data.1 target_data.2
  funext j
  exact Bool.eq_iff_iff.mpr ((computes (subBoard boards j)).trans (board_truth j))
end NoUnionOne
namespace NoUnionTwo
abbrev W := V 23
def boards : List Nat := [33557744, 11505, 19697, 36080, 68848, 134384, 265456, 527600, 1051888, 2100464, 4197616, 8391920, 16780528, 11506, 19700, 11512, 19952, 12016, 23792, 3312, 8191, 15860, 20218]
def idx : Fin 19 → Nat := fun i => ([2269186, 4538372, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 1048582, 5251072, 3162112, 5275648, 3211264, 5373952, 3407872] : List Nat).getD i.val 0
def pair : Fin 19 → (Fin 23 × Fin 23) := fun i =>
  ([(1,20), (2,20), (3,19), (4,19), (5,19), (6,19), (7,19), (8,19), (9,19), (10,19), (11,19), (12,19), (1,21), (13,21), (14,22), (15,21), (16,22), (17,21), (18,22)] : List (Fin 23 × Fin 23)).getD i.val (0,0)
def bank : List Nat := [0, 1, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 1048582, 2269186, 3162112, 3211264, 3407872, 4538372, 5251072, 5275648, 5373952, 7364608, 7389184, 7413760, 7438336, 7487488, 7536640, 7610368, 7634944, 7733248, 8388607]
def pool : Finset W := (bank.map word).toFinset
def target : W := word 524287
theorem edge_bind (j : Fin 23) : edge (boards.getD j.val 0) = target j := by
  exact (by decide +kernel : ∀ j : Fin 23, edge (boards.getD j.val 0) = target j) j
theorem distinct : Function.Injective (fun i : Fin 19 => (word (idx i) : W)) := by
  exact (by decide +kernel : ∀ i j : Fin 19, (word (idx i) : W) = word (idx j) → i = j)
theorem domain (i : Fin 19) (w : W) (hw : w ∈ pool)
    (hp : w (pair i).1 = true) (hn : w (pair i).2 = false) : w = word (idx i) := by
  have h : ∀ i : Fin 19, ∀ x ∈ bank, (word x : W) (pair i).1 = true →
      (word x : W) (pair i).2 = false → (word x : W) = word (idx i) := by decide +kernel
  have m : w ∈ bank.map word := List.mem_toFinset.mp hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  exact h i x hx hp hn
theorem raw_cold : ∀ i : Fin 19, (word (idx i) : W) 0 = false := by decide +kernel
theorem target_data : target 0 = true ∧ ∀ i : Fin 19, target (pair i).1 = true ∧ target (pair i).2 = false := by decide +kernel

theorem seed_bound : ∀ w ∈ (seeds 2).map (restrictSig (r:=23) boards), w ∈ pool := by
  have num : ((seeds 2).map (restrictSig (r:=23) boards)).all (fun w => decide (w ∈ pool)) = true := by decide +kernel
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp num w hw)
theorem board_truth : ∀ j : Fin 23, original (subBoard boards j) ↔ target j = true := by decide +kernel
theorem arbitrarySuffix (xs : List Signal) (P : List Instr) (A B : Signal)
    (seeded : ∀ q ∈ xs, q ∈ seeds 2) (a : A ∈ physicalRun xs P) (b : B ∈ physicalRun xs P)
    (computes : ∀ x, (A x && B x) = true ↔ original x) : 19 ≤ P.length := by
  let proj := restrictSig (r:=23) boards
  have inc : ∀ w ∈ xs.map proj, w ∈ pool := by
    intro w hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
    exact seed_bound _ (List.mem_map_of_mem (seeded q hq))
  obtain ⟨T,t,hT⟩ := fromList pool (xs.map proj) P (by decide +kernel) inc
  have valid (q : Signal) (hq : q ∈ physicalRun xs P) : proj q ∈ T := by
    apply hT
    rw [← restrictRun boards P xs]
    exact List.mem_map_of_mem hq
  apply bound 0 _ distinct pair pool T P.length t raw_cold domain (proj A) (proj B) target
    (valid A a) (valid B b) _ target_data.1 target_data.2
  funext j
  exact Bool.eq_iff_iff.mpr ((computes (subBoard boards j)).trans (board_truth j))
end NoUnionTwo
end Panel18862
