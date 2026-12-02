import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.PhysicalChannels

abbrev Tape := Array (List Nat)
abbrev Response := Nat → Nat → Prop

structure Realizes (g : Tape) (v : Response) : Prop where
  raw : ∀ a i, i<42 → (v a i ↔ a.testBit i=true)
  step : ∀ a b i, 42 ≤ i → i<g.size → (∀ j ∈ g[i]!, v a j → v b j) → v a i → v b i

def Cert (g : Tape) (a b : Nat) (cut : List Nat) (out mark : Nat) : Prop :=
  out<g.size ∧ mark.testBit out=true ∧ ∀ i : Fin g.size, mark.testBit i.val=true →
  i.val∈cut ∨ (i.val<42 ∧ (a.testBit i.val=true → b.testBit i.val=true)) ∨
    (42 ≤ i.val ∧ ∀ j ∈ g[i.val]!, j < i.val ∧ mark.testBit j=true)

def test (g : Tape) (a b : Nat) (cut : List Nat) (out mark : Nat) : Bool :=
  decide (out < g.size) && mark.testBit out && (List.range g.size).all (fun i =>
    decide (mark.testBit i=true → i∈cut ∨ (i<42 ∧ (a.testBit i=true → b.testBit i=true)) ∨
      (42 ≤ i ∧ (g[i]!.all fun j => decide (j < i ∧ mark.testBit j=true))=true)))

theorem certify {g : Tape} {a b out mark : Nat} {cut : List Nat} (ok : test g a b cut out mark=true) :
    Cert g a b cut out mark := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨ok.1.1,ok.1.2,?_⟩
  intro j
  simpa only [List.all_eq_true,decide_eq_true_eq] using ok.2 j.val (List.mem_range.mpr j.isLt)

theorem propagate (g : Tape) (v : Response) (h : Realizes g v)
    (a b out mark : Nat) (cut : List Nat) (cert : Cert g a b cut out mark)
    (bridges : ∀ j∈cut, v a j → v b j) : v a out → v b out := by
  obtain ⟨len,root,step⟩ := cert
  have every (i : Nat) : i<g.size → mark.testBit i=true → v a i → v b i := by
    induction i using Nat.strong_induction_on with
    | ind i prev =>
      intro small marked vi
      rcases step ⟨i,small⟩ marked with stop | ⟨pin,val⟩ | ⟨gate,body⟩
      · exact bridges i stop vi
      · exact (h.raw b i pin).mpr (val ((h.raw a i pin).mp vi))
      · refine h.step a b i gate small ?_ vi
        intro j hj
        have info := body j hj
        exact prev j info.1 (by omega) info.2
  exact every out len root

def posA := 2^4+2^21
def posB := 2^5+2^22
def posC := 2^3+2^31
def negA := 2^21+2^31
def negB := 2^22+2^31
def negC := 2^3

def Agreement (v : Response) (root : Nat) : Prop :=
  v posA root ∧ v posB root ∧ v posC root ∧ ¬v negA root ∧ ¬v negB root ∧ ¬v negC root

structure Witness where
  root : Nat
  cutA : Nat
  cutB : Nat
  marks : Fin 5 → Nat

def Valid (g : Tape) (z : Witness) : Prop :=
  Cert g posA negA [z.cutA] z.root (z.marks 0) ∧
  Cert g posB negB [z.cutB] z.root (z.marks 1) ∧
  Cert g posC negA [] z.cutA (z.marks 2) ∧
  Cert g posC negB [] z.cutB (z.marks 3) ∧
  Cert g posC negC [z.cutA,z.cutB] z.root (z.marks 4)

theorem contradiction (g : Tape) (z : Witness) (valid : Valid g z)
    (v : Response) (h : Realizes g v) (agrees : Agreement v z.root) : False := by
  obtain ⟨a,b,c,u,w,off⟩ := agrees
  obtain ⟨qa,qb,ia,ib,cc⟩ := valid
  have noA : ¬v negA z.cutA := by
    intro on
    apply u (propagate g v h posA negA _ _ _ qa ?_ a)
    intro j hj _
    have eq : j=z.cutA := by simpa using hj
    simpa [eq] using on
  have noB : ¬v negB z.cutB := by
    intro on
    apply w (propagate g v h posB negB _ _ _ qb ?_ b)
    intro j hj _
    have eq : j=z.cutB := by simpa using hj
    simpa [eq] using on
  have lowA : ¬v posC z.cutA := fun p => noA (propagate g v h posC negA _ _ _ ia (by simp) p)
  have lowB : ¬v posC z.cutB := fun p => noB (propagate g v h posC negB _ _ _ ib (by simp) p)
  apply off (propagate g v h posC negC _ _ _ cc ?_ c)
  intro j hj p
  rcases (show j=z.cutA ∨ j=z.cutB by simpa using hj) with e|e
  · exact (lowA (e ▸ p)).elim
  · exact (lowB (e ▸ p)).elim

def tape0 : Tape := #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [27, 41], [25, 42], [37, 43], [40, 44], [25, 31, 45], [33, 45, 46], [22, 45, 47], [26, 45, 48], [5, 45, 49], [29, 39, 45, 50], [22, 45, 50, 51], [27, 45, 50, 52], [21, 45, 50, 53], [1, 45, 50, 54], [22, 24, 45, 50], [38, 45, 50, 56], [37, 45, 50, 57], [34, 45, 50, 58], [17, 45, 50, 59], [45, 50, 55, 60], [22, 41, 45, 50], [32, 45, 50, 62], [35, 36, 45, 50], [45, 50, 63, 64], [15, 45, 50, 65], [45, 50, 61, 66], [24, 35, 45, 50], [27, 45, 50, 68], [28, 45, 50, 69], [33, 45, 50, 70], [7, 45, 50, 71], [33, 34, 45, 50], [41, 45, 50, 73], [30, 39, 45, 50], [45, 50, 74, 75], [13, 45, 50, 76], [23, 41, 45, 50], [24, 29, 45, 50], [45, 50, 78, 79], [3, 45, 50, 80], [45, 50, 77, 81], [22, 40, 45, 50], [28, 30, 45, 50], [23, 45, 50, 84], [45, 50, 83, 85], [2, 45, 50, 86], [45, 50, 82, 87], [45, 50, 88], [45, 50, 72, 89], [45, 50, 67, 90], [36, 37, 45, 50], [21, 45, 50, 92], [33, 45, 50, 93], [23, 45, 50, 94], [16, 45, 50, 95], [32, 33, 45, 50], [29, 38, 45, 50], [45, 50, 97, 98], [40, 45, 50, 99], [12, 45, 50, 100], [45, 50, 96, 101], [26, 39, 45, 50], [36, 40, 45, 50], [24, 45, 50, 104], [45, 50, 103, 105], [19, 45, 50, 106], [25, 39, 45, 50], [23, 45, 50, 108], [38, 45, 50, 109], [35, 45, 50, 110], [18, 45, 50, 111], [45, 50, 107, 112], [38, 41, 45, 50], [26, 28, 45, 50], [45, 50, 114, 115], [0, 45, 50, 116], [45, 50, 113, 117], [45, 50, 102, 118], [45, 50, 91, 119], [21, 34, 45, 50], [40, 45, 50, 121], [31, 35, 45, 50], [45, 50, 122, 123], [14, 45, 50, 124], [29, 35, 45, 50], [26, 45, 50, 126], [30, 45, 50, 127], [37, 45, 50, 128], [9, 45, 50, 129], [21, 32, 45, 50], [25, 45, 50, 131], [30, 45, 50, 132], [24, 45, 50, 133], [4, 45, 50, 134], [26, 34, 45, 50], [32, 45, 50, 136], [23, 45, 50, 137], [27, 45, 50, 138], [6, 45, 50, 139], [28, 39, 45, 50], [32, 45, 50, 141], [31, 37, 45, 50], [45, 50, 142, 143], [11, 45, 50, 144], [45, 50, 140, 145], [45, 50, 135, 146], [45, 50, 130, 147], [45, 50, 125, 148], [20, 45, 50], [31, 38, 45, 50], [30, 45, 50, 151], [27, 45, 50, 152], [36, 45, 50, 153], [10, 45, 50, 154], [25, 29, 45, 50], [36, 45, 50, 156], [28, 45, 50, 157], [34, 45, 50, 158], [8, 45, 50, 159], [45, 50, 155, 160], [45, 50, 150, 161], [45, 50, 149, 162], [45, 50, 120, 163]]
def case0 : Witness := ⟨164,163,50,![46766803509301632701741865323385838569479175405551, 46768052394588893382517914646921056628989841375199, 23384026197293117463258522878885386643628720390135, 23384026197293117463258522878885386643628720390135, 37909137116261162898336749113524562390733876625407]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem valid0 : Valid tape0 case0 := by
  unfold Valid
  refine ⟨certify ?_,certify ?_,certify ?_,certify ?_,certify ?_⟩ <;> decide +kernel
def tape1 : Tape := #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [21, 22, 34], [22, 40, 42], [22, 31, 35], [22, 43, 44], [14, 22, 45], [22, 29, 35], [22, 26, 47], [22, 30, 48], [22, 37, 49], [9, 22, 50], [21, 22, 32], [22, 25, 52], [22, 30, 53], [22, 24, 54], [4, 22, 55], [22, 26, 34], [22, 32, 57], [22, 23, 58], [22, 27, 59], [6, 22, 60], [22, 28, 39], [22, 32, 62], [22, 31, 37], [22, 63, 64], [11, 22, 65], [22, 61, 66], [22, 56, 67], [22, 51, 68], [22, 46, 69], [22, 27, 41], [22, 25, 71], [22, 37, 72], [22, 40, 73], [20, 22, 74], [22, 31, 38], [22, 30, 76], [22, 27, 77], [22, 36, 78], [10, 22, 79], [22, 25, 29], [22, 36, 81], [22, 28, 82], [22, 34, 83], [8, 22, 84], [22, 80, 85], [22, 75, 86], [22, 70, 87], [22, 29, 39, 88], [22, 88, 89], [22, 27, 88, 90], [21, 22, 88, 91], [1, 22, 88, 92], [22, 24, 88], [22, 38, 88, 94], [22, 37, 88, 95], [22, 34, 88, 96], [17, 22, 88, 97], [22, 88, 93, 98], [22, 41, 88], [22, 32, 88, 100], [22, 35, 36, 88], [22, 88, 101, 102], [15, 22, 88, 103], [22, 88, 99, 104], [22, 24, 35, 88], [22, 27, 88, 106], [22, 28, 88, 107], [22, 33, 88, 108], [7, 22, 88, 109], [22, 25, 31, 88], [22, 33, 88, 111], [22, 88, 112], [22, 26, 88, 113], [5, 22, 88, 114], [22, 33, 34, 88], [22, 41, 88, 116], [22, 30, 39, 88], [22, 88, 117, 118], [13, 22, 88, 119], [22, 23, 41, 88], [22, 24, 29, 88], [22, 88, 121, 122], [3, 22, 88, 123], [22, 88, 120, 124], [22, 40, 88], [22, 28, 30, 88], [22, 23, 88, 127], [22, 88, 126, 128], [2, 22, 88, 129], [22, 88, 125, 130], [22, 88, 115, 131], [22, 88, 110, 132], [22, 88, 105, 133], [22, 36, 37, 88], [21, 22, 88, 135], [22, 33, 88, 136], [22, 23, 88, 137], [16, 22, 88, 138], [22, 32, 33, 88], [22, 29, 38, 88], [22, 88, 140, 141], [22, 40, 88, 142], [12, 22, 88, 143], [22, 88, 139, 144], [22, 26, 39, 88], [22, 36, 40, 88], [22, 24, 88, 147], [22, 88, 146, 148], [19, 22, 88, 149], [22, 25, 39, 88], [22, 23, 88, 151], [22, 38, 88, 152], [22, 35, 88, 153], [18, 22, 88, 154], [22, 88, 150, 155], [22, 38, 41, 88], [22, 26, 28, 88], [22, 88, 157, 158], [0, 22, 88, 159], [22, 88, 156, 160], [22, 88, 145, 161], [22, 88, 134, 162], [22, 88, 163]]
def case1 : Witness := ⟨164,88,115,![46768052394588893382517914644854949235140333666287, 46768052394588893382517914646921056628989841375199, 11692013057749536371319187084225928526541818429431, 11692013057749536371319187084225928526541818429431, 46768052394588854440291241177319964517613239795711]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem valid1 : Valid tape1 case1 := by
  unfold Valid
  refine ⟨certify ?_,certify ?_,certify ?_,certify ?_,certify ?_⟩ <;> decide +kernel
end PEqualNP.Outside.L_meta_9743.PhysicalChannels
