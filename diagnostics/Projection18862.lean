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



end Panel18862
namespace Fresh18862
open Residual18862
abbrev Row (n : ℕ) := Fin n → Bool
abbrev Term (n : ℕ) := Set (Row n)
def base (n : ℕ) : Set (Term n) := {∅,Set.univ} ∪ Set.range (fun i : Fin n => {x : Row n | x i=true})
noncomputable def avail {n} (L : List (Term n)) : Set (Term n) := by
  classical
  exact base n ∪ ↑L.toFinset
def legal {n} (L : List (Term n)) := ∀ i T, L[i]? = some T →
    ∃ A ∈ avail (L.take i), ∃ B ∈ avail (L.take i), T=A∩B ∨ T=A∪B

noncomputable def words {n : ℕ} {U : Type} [DecidableEq U]
    (sig : Term n → U) (L : List (Term n)) : Finset U :=
  (L.map sig).toFinset

/-- Only the first appearance of a signature outside the free pool costs a gate. -/
theorem squeeze {n : ℕ} {U : Type} [DecidableEq U] {step : U → U → U → Prop}
    (sig : Term n → U) (B : Finset U)
    (raw : ∀ A ∈ base n, sig A ∈ B)
    (gate : ∀ A C T : Term n, T=A∩C ∨ T=A∪C → step (sig A) (sig C) (sig T))
    (L : List (Term n)) (leg : legal L) :
    Tape step B ((words sig L) \ B).card (B ∪ words sig L) := by
  classical
  induction L using List.reverseRecOn with
  | nil => simpa [words] using (Tape.nil (step:=step) (S:=B))
  | append_singleton L T ih =>
    have prev : legal L := by
      intro i S hi
      have h := (List.getElem?_eq_some_iff.mp hi).1
      have h2 := leg i S ((List.getElem?_append_left h).trans hi)
      rwa [List.take_append_of_le_length h.le] at h2
    have hist := ih prev
    obtain ⟨A,ha,C,hc,expr⟩ := leg L.length T (by simp)
    rw [List.take_append_length] at ha hc
    have inBank (q : Term n) (hq : q ∈ avail L) : sig q ∈ B ∪ words sig L := by
      rcases hq with h|h
      · exact Finset.mem_union_left _ (raw q h)
      · have hm : q ∈ L := by simpa using h
        exact Finset.mem_union_right _ (by simpa [words] using List.mem_map_of_mem (f:=sig) hm)
    have last : words sig (L++[T]) = insert (sig T) (words sig L) := by
      ext w
      simp [words, or_comm]
    rw [last]
    by_cases h : sig T ∈ B ∪ words sig L
    · have hbank : B ∪ insert (sig T) (words sig L) = B ∪ words sig L := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert] at *
        aesop
      have hdiff : insert (sig T) (words sig L) \ B = words sig L \ B := by
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at *
        aesop
      simpa only [hbank,hdiff] using hist
    · have ht := Tape.snoc hist (inBank A ha) (inBank C hc) (gate A C T expr)
      have hbank : B ∪ insert (sig T) (words sig L) = insert (sig T) (B ∪ words sig L) := by
        ext w
        simp only [Finset.mem_insert, Finset.mem_union]
        tauto
      have hdiff : insert (sig T) (words sig L) \ B = insert (sig T) (words sig L \ B) := by
        have hB : sig T ∉ B := fun hb => h (Finset.mem_union_left _ hb)
        ext w
        simp only [Finset.mem_insert, Finset.mem_sdiff] at *
        aesop
      have missing : sig T ∉ words sig L \ B := fun hw => h (Finset.mem_union_right _ (Finset.mem_sdiff.mp hw).1)
      simpa only [hbank,hdiff,Finset.card_insert_of_notMem missing] using ht

end Fresh18862

namespace Fresh18862
open Panel18862 Residual18862

noncomputable def sample {r} (rows : List Nat) (T : Term 26) : V r := by
  classical
  exact fun j => decide (subBoard rows j ∈ T)

theorem sample_true {r} (rows : List Nat) (T : Term 26) (j : Fin r) :
    sample (r:=r) rows T j = true ↔ subBoard rows j ∈ T := by
  classical
  simp [sample]

theorem sample_gate {r} (rows : List Nat) (A B T : Term 26) (h : T=A∩B ∨ T=A∪B) :
    bin (sample rows A) (sample rows B) (sample (r:=r) rows T) := by
  rcases h with rfl|rfl
  · left
    funext j
    apply Bool.eq_iff_iff.mpr
    simp [meet,sample_true]
  · right
    funext j
    apply Bool.eq_iff_iff.mpr
    simp [join,sample_true]

theorem read_available {r} (rows : List Nat) (pool : Finset (V r))
    (raw : ∀ A∈base 26, sample rows A ∈ pool) (L : List (Term 26)) (A : Term 26)
    (h : A∈avail L) : sample rows A ∈ pool ∪ words (sample rows) L := by
  classical
  rcases h with h|h
  · exact Finset.mem_union_left _ (raw A h)
  · have hm : A ∈ L := by simpa using h
    exact Finset.mem_union_right _ (by simpa [words] using List.mem_map_of_mem (f:=sample (r:=r) rows) hm)

def objective : Term 26 := {x | original x}

namespace OnePoint
abbrev W := V 27
def rows : List Nat := [8193, 16385, 32771, 65537, 131105, 262161, 524297, 1048581, 2097155, 4194305, 8388617, 16777221, 33554435, 1048641, 32897, 262401, 131585, 132097, 34817, 36865, 1, 8191, 34685, 1056059, 531063, 267503, 133599]
def bank : List Nat := [0, 1, 2, 8, 256, 512, 1024, 2048, 4096, 4997124, 8396928, 16777280, 23134208, 33587232, 48365568, 61341696, 65011728, 67305488, 81821696, 94633984, 98566176, 102776832, 115344448, 123734144, 123740160, 127930628, 132120624, 132126020, 132136976, 132136992, 132137008, 132155520, 132187200, 132190468, 132191556, 132259840, 132390912, 132513792, 132521984, 132647040, 132677632, 132679808, 134217727]
def pool : Finset W := (bank.map word).toFinset
def idx : Fin 24 → W := fun i => word (([2, 4997124, 8, 67305488, 33587232, 16777280, 8396928, 256, 512, 1024, 2048, 4096, 127930628, 123734144, 115344448, 98566176, 65011728, 123740160, 102776832, 81821696, 23134208, 48365568, 94633984, 61341696] : List Nat).getD i.val 0)
def pairs : Fin 24 → Fin 27 × Fin 27 := fun i => ([[1, 20], [2, 21], [3, 20], [4, 21], [5, 21], [6, 21], [7, 21], [8, 21], [9, 20], [10, 21], [11, 21], [12, 21], [2, 22], [7, 23], [6, 24], [5, 25], [4, 26], [13, 23], [14, 22], [15, 25], [16, 26], [17, 26], [18, 22], [19, 22]] : List (Fin 27 × Fin 27)).getD i.val (0,0)
def tgt : W := word 1048575
theorem idx_injective : Function.Injective idx := by decide +kernel
theorem cold : ∀ i, idx i 0 = false := by decide +kernel
theorem hit : tgt 0 = true ∧ ∀ i, tgt (pairs i).1 = true ∧ tgt (pairs i).2 = false := by decide +kernel
theorem only : ∀ i w, w ∈ pool → w (pairs i).1 = true → w (pairs i).2 = false → w=idx i := by
  intro i w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  have aux : ∀ j : Fin 24, ∀ v ∈ bank, (word (r:=27) v) (pairs j).1 = true → (word v) (pairs j).2 = false → word v=idx j := by decide +kernel
  exact aux i v hv
theorem raws : ∀ i : Fin 26, (fun j => subBoard rows j i) ∈ pool := by decide +kernel
theorem goalOn : ∀ j : Fin 27, original (subBoard rows j) ↔ tgt j = true := by decide +kernel

theorem base_mem (A : Term 26) (ha : A∈base 26) : sample rows A ∈ pool := by
  rcases ha with h|⟨i,rfl⟩
  · rcases h with e|e
    · subst A
      have eq : sample rows (∅ : Term 26) = (word 0 : W) := by
        funext j
        simp [sample,word]
      rw [eq]
      decide +kernel
    · have eqA : A = Set.univ := e
      subst A
      have eq : sample rows (Set.univ : Term 26) = (fun _ => true : W) := by
        funext j
        simp [sample]
      rw [eq]
      decide +kernel
  · convert raws i using 1
    funext j
    apply Bool.eq_iff_iff.mpr
    exact sample_true rows _ j

theorem literal_distinct (L : List (Term 26)) (leg : legal L)
    (A B : Term 26) (ha : A∈avail L) (hb : B∈avail L) (h : A∩B=objective) :
    24 ≤ (words (sample rows) L \ pool).card := by
  classical
  have t := squeeze (sample rows) pool base_mem (sample_gate rows) L leg
  apply bound 0 idx idx_injective pairs pool _ _ t cold only (sample rows A) (sample rows B) tgt
    (read_available rows pool base_mem L A ha) (read_available rows pool base_mem L B hb) _ hit.1 hit.2
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [← goalOn j]
  change ((sample rows A j && sample rows B j) = true) ↔ subBoard rows j ∈ objective
  rw [← h]
  simp [sample_true]
end OnePoint
end Fresh18862
