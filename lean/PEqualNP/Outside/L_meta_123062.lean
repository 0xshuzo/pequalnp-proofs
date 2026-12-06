import PEqualNP.Defs
/-
L-meta-123062: part 2 of 6 of the split of L-meta-76503. The 4 by 5 table 834645 (bit 5i+j; wires 0..3 are its rows, wires
4..8 its columns) has no AND/OR circuit of fan-in two with at most 12 gates among the circuits of one case:
no wire computes (row 0 OR row 2) or (row 2 OR row 3); some wire computes (row 0 OR column 1) or (row 3 OR column 1); some wire computes (row 2 OR column 4).
Search engine: everything from `unpack` to `repLowerOnRows` is odinfree's Karchmer-Wigderson engine, the text of the
merged PEqualNP.Outside.L_meta_64185 cut to the declarations used; no definition or proof of it is changed.
Credit: odinfree.
Adapted from that engine (statements changed, proof skeletons kept): `extractAvoid` from `extractMonoPlan` (a plan that
never makes an excluded word), `repExact` from `repMonoBuilds`, `wireWord` and `wireRep` from `repLowerOnRows`, `topSound`
from `lowerKW`; `xAutos` and `xCert` follow `c0b0Autos` and `c0b0Certified`.
Ours: the lemmas `gateWeaken`, `eraseBuild`, `prefixBuild` (a computed wire is moved to the front of the gate list),
`wireIn`, `wireAt` and `leafClose`, the packed data format (the q-functions), the tables and the planner that made them,
the case tables `xTab` with their words `xS` and the index bound `xBound` (a wire with a nonzero word lies below 9 + C.size).
Written by Claude, an AI coding agent, on behalf of the account owner, Zigler.
-/
namespace PEqualNP.Outside.L_meta_123062
def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])
def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)
def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep
def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))
theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp
theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask
def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b
theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]
variable {mask : Nat} {target : Nat}
def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)
theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w
def Masked (mask word : Nat) : Prop := word &&& mask = word
theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw
theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all
def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b
theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩
theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]
theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega
def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w
theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]
theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h
theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]
theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
variable {rows : Nat}
def fullMask (rows : Nat) : Nat := 2 ^ rows - 1
theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat
def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val
theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]
theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]
theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))
theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits, fullMask]
theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]
theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]
theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i
theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
def Dominates (mask target better worse : Nat) : Prop :=
  ∀ i, mask.testBit i = true →
    worse.testBit i = target.testBit i → better.testBit i = target.testBit i
def dominanceB (mask target better worse : Nat) : Bool :=
  (((worse ^^^ target) ^^^ mask) &&& (better ^^^ target) &&& mask) == 0
theorem dominanceB_spec {mask target better worse : Nat} :
    dominanceB mask target better worse = true ↔ Dominates mask target better worse := by
  rw [show dominanceB mask target better worse = true ↔
       (((worse ^^^ target) ^^^ mask) &&& (better ^^^ target) &&& mask) = 0 by simp [dominanceB]]
  constructor
  · intro hz i mi wi
    have bit := congrArg (fun n : Nat => n.testBit i) hz
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit] at bit
    cases ti : target.testBit i <;> cases bi : better.testBit i <;> simp_all
  · intro dom
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
    cases mi : mask.testBit i
    · simp
    cases wi : worse.testBit i <;> cases ti : target.testBit i <;>
      cases bi : better.testBit i <;> simp_all [Dominates]
def MonoGate (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)
def MonoBuilds (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => MonoGate mask bank w ∧ MonoBuilds mask (w :: bank) ws
def MonoLower (mask : Nat) (bank : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, MonoBuilds mask bank values →
    AvailableWord mask (values ++ bank) target → minimum ≤ values.length
def DominanceRule (enabled : Bool) (mask target : Nat) (stock : List Nat)
    (S : Finset Nat) (w : Nat) : Prop :=
  enabled = true → ∀ x, (x ∈ S ∨ AvailableWord mask stock x) → ¬ Dominates mask target x w
def MonoPlan (enabled : Bool) (mask target : Nat) (stock : List Nat) :
    Nat → Finset Nat → Prop
  | 0, S => S = {target} ∧ properWord mask target
  | k + 1, S => ∃ (U : Finset Nat) (a b : Nat) (op : Bool),
      S = insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord op a b ∉ S ∧ binWord op a b ∉ stock ∧ DominanceRule enabled mask target stock S (binWord op a b) ∧
      MonoPlan enabled mask target stock k (insert (binWord op a b) U)
theorem monoPlanLive {enabled : Bool} {stock : List Nat} {k : Nat} {S : Finset Nat}
    (run : MonoPlan enabled mask target stock k S) : LiveWord mask target k 0 S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := run
    exact LiveWord.stop hp
  | succ k ih =>
    obtain ⟨U, a, b, op, rfl, pa, pb, ab, fresh, _, _, tail⟩ := run
    exact LiveWord.binary pa pb ab fresh (ih tail)
def AdmissibleBuilds (enabled : Bool) (mask target : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => MonoGate mask bank w ∧
    (enabled = true → ∀ d, AvailableWord mask bank d → ¬ Dominates mask target d w) ∧
    AdmissibleBuilds enabled mask target (w :: bank) ws
theorem monoAdmissible {mask : Nat} {bank values : List Nat}
    (build : MonoBuilds mask bank values) : AdmissibleBuilds false mask target bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons w ws ih => exact ⟨build.1, by simp, ih build.2⟩
theorem extractMonoPlan {enabled : Bool} {stock bank values : List Nat}
    (stockSub : ∀ w ∈ stock, w ∈ bank)
    (masked : ∀ w ∈ bank, Masked mask w)
    (build : AdmissibleBuilds enabled mask target bank values)
    (hit : AvailableWord mask (values ++ bank) target) (goal : properWord mask target) :
    ∃ k S, k ≤ values.length ∧ MonoPlan enabled mask target stock k S ∧ ∀ w ∈ S, w ∈ bank := by
  have mem := (hit.resolve_left goal.1).resolve_left goal.2
  induction values generalizing bank with
  | nil => exact ⟨0, {target}, Nat.zero_le _, ⟨rfl, goal⟩, by simpa using mem⟩
  | cons w ws ih =>
    have sub : ∀ v ∈ stock, v ∈ w :: bank := fun v hv => List.mem_cons_of_mem _ (stockSub v hv)
    have masked' : ∀ v ∈ w :: bank, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate masked (Or.inr build.1)
      · exact masked _ hv
    have mem' : target ∈ ws ++ w :: bank := by
      simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using mem
    obtain ⟨k, S, hk, plan, hs⟩ := ih sub masked' build.2.2 (Or.inr (Or.inr mem')) mem'
    have dropped (h : w ∉ S ∨ w ∈ bank) : ∀ v ∈ S, v ∈ bank := by
      intro v hv
      rcases List.mem_cons.mp (hs v hv) with rfl | hv'
      · exact h.resolve_left (fun hn => hn hv)
      · exact hv'
    by_cases used : w ∈ S
    swap
    · exact ⟨k, S, by simp only [List.length_cons]; omega, plan, dropped (Or.inl used)⟩
    by_cases old : w ∈ bank
    · exact ⟨k, S, by simp only [List.length_cons]; omega, plan, dropped (Or.inr old)⟩
    have proper := liveWordProper (monoPlanLive plan) w used
    have binary : binaryWitness mask bank w := by
      obtain ⟨a, b, ha, hb, h | h⟩ := build.1
      · rw [h]
        refine (classifyBinary masked false ha hb).resolve_left ?_
        intro hr
        exact ((hr.resolve_left (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using old)) (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using proper))
      · rw [h]
        refine (classifyBinary masked true ha hb).resolve_left ?_
        intro hr
        exact ((hr.resolve_left (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using old)) (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using proper))
    obtain ⟨op, a, b, ha, hb, pa, pb, ab, rfl⟩ := binary
    let v := binWord op a b
    let U := S.erase v
    have bankU : ∀ x ∈ U, x ∈ bank := by
      intro x hx
      obtain ⟨ne, hx⟩ := Finset.mem_erase.mp hx
      exact (List.mem_cons.mp (hs x hx)).resolve_left ne
    have bankNew : ∀ x ∈ insert a (insert b U), x ∈ bank := by simpa using And.intro ha (And.intro hb bankU)
    have rule : DominanceRule enabled mask target stock (insert a (insert b U)) v := by
      intro on d hd
      apply build.2.1 on d
      rcases hd with hd | hd
      · exact Or.inr (Or.inr (bankNew d hd))
      · exact availableWeaken (fun y hy => Or.inr (Or.inr (stockSub y hy))) hd
    refine ⟨k+1, _, by simp only [List.length_cons]; omega,
      ⟨U,a,b,op,rfl,pa,pb,ab,fun h => old (bankNew _ h),fun h => old (stockSub _ h),rule,?_⟩, bankNew⟩
    simpa [U, v, Finset.insert_erase used] using plan
theorem keepFilterEq {S U : Finset Nat} {a b : Nat} (ab : a ≠ b)
    (eq : S = insert a (insert b U)) :
    S.filter (fun x => (decide (a ∈ U) = true ∨ x ≠ a) ∧
      (decide (b ∈ U) = true ∨ x ≠ b)) = U := by
  ext x
  rw [Finset.mem_filter, eq]
  by_cases ha : x = a
  · subst x; simp [ab]
  by_cases hb : x = b
  · subst x; simp [ab.symm]
  simp [ha, hb]
namespace PackedRect
def domN (w d : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.land w 4095) (Nat.sub 16777215 d)) 0 &&
  Nat.beq (Nat.land (Nat.land d (Nat.sub 16777215 w)) 16773120) 0
def blk (m : Bool) (w d : ℕ) : Bool := cond m (domN w d) (Nat.beq w d)
theorem land_compl (w : ℕ) : w &&& (16777215 - w) = 0 := by
  rcases lt_or_ge w (2 ^ 24) with h | h
  · apply Nat.eq_of_testBit_eq
    intro i
    have e : 16777215 - w = 2 ^ 24 - (w + 1) := by omega
    rw [e, Nat.testBit_and, Nat.testBit_two_pow_sub_succ h]
    cases w.testBit i <;> simp
  · have e : 16777215 - w = 0 := by omega
    simp [e]
theorem domN_refl (w : ℕ) : domN w w = true := by
  have h := land_compl w
  have h1 : Nat.land (Nat.land w 4095) (Nat.sub 16777215 w) = 0 := by
    show (w &&& 4095) &&& (16777215 - w) = 0
    rw [Nat.and_right_comm, h]; simp
  have h2 : Nat.land (Nat.land w (Nat.sub 16777215 w)) 16773120 = 0 := by
    show (w &&& (16777215 - w)) &&& 16773120 = 0
    rw [h]; simp
  unfold domN
  rw [h1, h2]
  rfl
theorem blk_refl (m : Bool) (w : ℕ) : blk m w w = true := by
  cases m
  · simp [blk]
  · simp [blk, domN_refl]
def Reach (m : Bool) : Finset Nat → Nat → Prop
  | D, 0 => D = {4095}
  | D, k + 1 => D = {4095} ∨ ∃ (u v w : Nat) (ka kb : Bool),
    u ∈ D ∧ v ∈ D ∧ (w = u &&& v ∨ w = u ||| v) ∧
    (∀ d ∈ D, blk m w d = false) ∧ True ∧
    Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k
theorem Reach.ind {m : Bool} {P : ∀ D k, Reach m D k → Prop}
    (done : ∀ k, P {4095} k (by cases k <;> first | rfl | exact Or.inl rfl))
    (step : ∀ D k u v w (ka kb : Bool) (hu : u ∈ D) (hv : v ∈ D)
      (hw : w = u &&& v ∨ w = u ||| v) (hd : ∀ d ∈ D, blk m w d = false), True →
      (tail : Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k) →
      P (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k tail →
      P D (k + 1) (Or.inr ⟨u,v,w,ka,kb,hu,hv,hw,hd,trivial,tail⟩))
    {D k} (h : Reach m D k) : P D k h := by
  induction k generalizing D with
  | zero =>
    change D = {4095} at h
    subst D
    exact done 0
  | succ k ih =>
    rcases h with he | ⟨u, v, w, ka, kb, hu, hv, gate, hd, hb, tail⟩
    · subst D
      exact done (k + 1)
    · exact step D k u v w ka kb hu hv gate hd hb tail (ih tail)
theorem Reach.card {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) : D.card ≤ k + 1 := by
  induction h using Reach.ind with
  | done k => simp
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at ih
    have hsub : D ⊆ insert u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) := by
      intro x hx
      by_cases h1 : x = u
      · simp [h1]
      by_cases h2 : x = v
      · simp [h2]
      simp [hx, h1, h2]
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_insert_le u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))))
    have h4 := Finset.card_insert_le v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    omega
theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]
theorem Reach.sep {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (e i : ℕ) (he : e < 12)
    (hi : 12 ≤ i) : ∃ w ∈ D, w.testBit e = true ∧ w.testBit i = false := by
  induction h using Reach.ind with
  | done k =>
    refine ⟨4095, by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    obtain ⟨x, hx, h1, h2⟩ := ih
    rcases Finset.mem_insert.mp hx with hxw | hx
    · subst hxw
      rcases hw with hw | hw
      · subst hw
        rw [Nat.testBit_and] at h1 h2
        cases hum : u.testBit i
        · exact ⟨u, hu, by simp_all, hum⟩
        · exact ⟨v, hv, by simp_all, by simp_all⟩
      · subst hw
        rw [Nat.testBit_or] at h1 h2
        cases hue : u.testBit e
        · exact ⟨v, hv, by simp_all, by simp_all⟩
        · exact ⟨u, hu, hue, by simp_all⟩
    · exact ⟨x, Finset.mem_of_mem_filter _ hx, h1, h2⟩
def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)
theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl
def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)
def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12
theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp
theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]
theorem sep_bit {m : Bool} {D : Finset ℕ} {k : ℕ} (hR : Reach m D k) (p : ℕ) (hp : p < 144) :
    ∃ x ∈ D, (rectW x).testBit p = true := by
  obtain ⟨x, hx, h1, h2⟩ := hR.sep (p / 12) (12 + p % 12) (by omega) (by omega)
  refine ⟨x, hx, ?_⟩
  have := rectW_tb x (p / 12) (p % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h1 h2
  rwa [Nat.div_add_mod] at this
def full : ℕ := 22300745198530623141535718272648361505980415
theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]
def covR (c : ℕ) : Bool := Nat.beq (Nat.land c full) full
theorem covR_of (c : ℕ) (h : ∀ p, p < 144 → c.testBit p = true) : covR c = true := by
  have e : Nat.land c full = full := by
    show c &&& full = full
    rw [full_eq]
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hp : p < 144
    · simp [hp, h p hp]
    · simp [hp]
  unfold covR
  rw [e]
  exact Nat.beq_refl _
def orR : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.lor (rectW x) (orR l)
theorem orR_tb (p : ℕ) : ∀ l : List ℕ, ∀ x ∈ l, (rectW x).testBit p = true →
    (orR l).testBit p = true := by
  intro l
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    intro x hx h
    show (rectW a ||| orR l).testBit p = true
    rw [Nat.testBit_or]
    rcases List.mem_cons.mp hx with hxa | hx
    · rw [← hxa, h]; rfl
    · rw [ih x hx h]; simp
theorem cover_sound {m : Bool} {l : List ℕ} {k : ℕ} (h : covR (orR l) = false) :
    ¬ Reach m l.toFinset k := by
  intro hR
  have : covR (orR l) = true := by
    apply covR_of
    intro p hp
    obtain ⟨x, hx, hb⟩ := sep_bit hR p hp
    exact orR_tb p l x (List.mem_toFinset.mp hx) hb
  rw [h] at this
  exact Bool.noConfusion this
def bor (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b true a
def band (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
def bnot (a : Bool) : Bool := @Bool.rec (fun _ => Bool) true false a
theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl
theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl
theorem bnot_eq (a : Bool) : bnot a = !a := by cases a <;> rfl
def tb' (w e : ℕ) : Bool := bnot (Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)
theorem tb'_eq (w e : ℕ) : tb' w e = tb w e := by
  unfold tb' tb; rw [bnot_eq]
def rect' (x J n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0
    (fun e ih => Nat.lor (@Bool.rec (fun _ => ℕ) 0 (Nat.shiftLeft J (Nat.mul 12 e)) (tb' x e)) ih) n
theorem rect'_eq (x J n : ℕ) : rect' x J n = rect x J n := by
  induction n with
  | zero => rfl
  | succ e ih =>
    show Nat.lor (@Bool.rec (fun _ => ℕ) 0 (Nat.shiftLeft J (Nat.mul 12 e)) (tb' x e)) (rect' x J e) =
      Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)
    rw [ih, tb'_eq]
    cases tb x e <;> rfl
theorem rectTest (x J n q : Nat) (bounded : J < 4096) :
    (rect x J n).testBit q =
      (decide (q / 12 < n) && x.testBit (q / 12) && J.testBit (q % 12)) := by
  induction n with
  | zero => simp [rect]
  | succ n ih =>
    change ((cond (tb x n) (J <<< (12*n)) 0) ||| rect x J n).testBit q = _
    rw [Nat.testBit_or, ih, tb_eq]
    by_cases before : q / 12 < n
    · have start : ¬ 12*n ≤ q := by omega
      have next : q/12 < n+1 := by omega
      cases x.testBit n <;> simp [Nat.testBit_shiftLeft, start, before, next]
    by_cases lane : q / 12 = n
    · have start : 12*n ≤ q := by omega
      have off : q-12*n = q % 12 := by omega
      have next : q/12 < n+1 := by omega
      cases enabled : x.testBit n <;> simp [Nat.testBit_shiftLeft, start, off, before, next, lane, enabled]
    · have next : ¬ q/12 < n+1 := by omega
      have off : 12 ≤ q-12*n := by omega
      have beyond : J.testBit (q-12*n) = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le bounded (Nat.pow_le_pow_right (by decide : 0 < 2) off)
      cases x.testBit n <;> simp [Nat.testBit_shiftLeft, before, next, beyond]
def rectScan (p : Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec p (fun k prev s => prev s && prev (s + 2^k))
theorem rectScanAt {p : Nat → Bool} {k s i : Nat}
    (h : rectScan p k s = true) (lo : s ≤ i) (hi : i < s + 2^k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have eq : i = s := by omega
    simpa [eq, rectScan] using h
  | succ k ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    by_cases half : i < s + 2^k
    · exact ih left lo half
    · apply ih right (by omega)
      rw [Nat.pow_succ] at hi
      omega
def rectRowMask (p : Nat) : Nat :=
  let table := 0xfffffffffffffffffffff000ffffff000fffffffff000000fff000fffffffff000fff000fff000000ffffff000000000000fffffffff000ffffff000000fff000fff000fff000000000000ffffff000000fff000000000000fff000000000000
  (unpack table 48 (p &&& 15)) |||
    ((unpack table 48 ((p >>> 4) &&& 15)) <<< 48) |||
    ((unpack table 48 ((p >>> 8) &&& 15)) <<< 96)
def rectRepeat (J : Nat) : Nat := J * 0x1001001001001001001001001001001001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rectArithmeticCheck :
    rectScan (fun v => Nat.beq (rectRowMask v) (rect' v 4095 12) &&
      Nat.beq (rectRepeat v) (rect' 4095 v 12)) 12 0 = true := by
  decide +kernel
theorem rectArithmeticAt {i : Nat} (h : i < 4096) :
    rectRowMask i = rect i 4095 12 ∧ rectRepeat i = rect 4095 i 12 := by
  have line := rectScanAt rectArithmeticCheck (i := i) (Nat.zero_le _) (by simpa using h)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp line
  exact ⟨(Nat.beq_eq.mp a).trans (rect'_eq ..), (Nat.beq_eq.mp b).trans (rect'_eq ..)⟩
def rectW' (x : Nat) : Nat :=
  let J := (x >>> 12) ^^^ 4095
  if Nat.blt J 4096 then rectRowMask (x % 4096) &&& rectRepeat J
  else rect' x J 12
theorem rectW'_eq (x : Nat) : rectW' x = rectW x := by
  unfold rectW' rectW
  let J := (x >>> 12) ^^^ 4095
  change (if Nat.blt J 4096 then rectRowMask (x % 4096) &&& rectRepeat J
    else rect' x J 12) = rect x J 12
  split
  · next good =>
    have small := Nat.blt_eq.mp good
    have modSmall : x % 4096 < 4096 := Nat.mod_lt _ (by decide)
    rw [(rectArithmeticAt modSmall).1, (rectArithmeticAt small).2]
    apply Nat.eq_of_testBit_eq
    intro q
    rw [Nat.testBit_and, rectTest _ _ _ _ (by decide), rectTest _ _ _ _ small,
      rectTest _ _ _ _ small, tb4095, tb4095]
    change (_ && (x % 2^12).testBit (q/12) && _ && _) = _
    rw [Nat.testBit_mod_two_pow]
    have modLt : q % 12 < 12 := Nat.mod_lt _ (by decide)
    simp only [modLt, decide_true, Bool.and_true]
    cases decide (q/12 < 12) <;> rfl
  · exact rect'_eq ..
theorem ite_p {c : Prop} [Decidable c] (a b : ℕ) (h : c) : (if c then a else b) = a := by
  split
  · rfl
  · contradiction
theorem ite_n {c : Prop} [Decidable c] (a b : ℕ) (h : ¬ c) : (if c then a else b) = b := by
  split
  · contradiction
  · rfl
theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab
theorem kw_step (D D' : Finset ℕ) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, e < 12 → 12 ≤ i →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, e < 12 → 12 ≤ i →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, e < 12 → 12 ≤ i → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_p _ _ (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_n _ _ (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_p _ _ (h3), ite_p _ _ (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_n _ _ (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_n _ _ (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_n _ _ h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_n _ _ h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_n _ _ (h3n)]
        exact h3
theorem size_lb2 (D : Finset ℕ) (u v : ℕ) (ka kb : Bool) :
    D.card ≤ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card +
      (cond ka 0 1 + cond kb 0 1) := by
  have hsub : D ⊆ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ∪
      ((cond ka ∅ {u}) ∪ (cond kb ∅ {v})) := by
    intro x hx
    by_cases h1 : x = u <;> by_cases h2 : x = v <;> cases ka <;> cases kb <;> simp_all
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    ((cond ka ∅ {u}) ∪ (cond kb ∅ {v}))
  have h3 := Finset.card_union_le (cond ka (∅ : Finset ℕ) {u}) (cond kb ∅ {v})
  have h4 : (cond ka (∅ : Finset ℕ) {u}).card = cond ka 0 1 := by cases ka <;> simp
  have h5 : (cond kb (∅ : Finset ℕ) {v}).card = cond kb 0 1 := by cases kb <;> simp
  omega
theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem Reach.kw {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (ht : D.card = k + 1) :
    ∃ f : ℕ → ℕ → ℕ,
      (∀ e i, e < 12 → 12 ≤ i →
        f e i ∈ D ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
      (∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → f e i = f e' i' → f e i' = f e i) := by
  induction h using Reach.ind with
  | done k =>
    refine ⟨fun _ _ => 4095, ?_, ?_⟩
    · intro e i he hi
      refine ⟨by simp, ?_, ?_⟩
      · rw [tb4095]; simpa using he
      · rw [tb4095]; simpa using hi
    · intros; rfl
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      rintro rfl
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    have hkk : ka = false ∧ kb = false := by
      have h1 := hR.card
      rw [Finset.card_insert_of_notMem hwF] at h1
      have h2 := size_lb2 D u v ka kb
      generalize (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card = c at h1 h2
      cases ka <;> cases kb
      · exact ⟨rfl, rfl⟩
      · exfalso
        have h2' : D.card ≤ c + (1 + 0) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 1) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 0) := h2
        omega
    obtain ⟨rfl, rfl⟩ := hkk
    have h1 := hR.card
    rw [Finset.card_insert_of_notMem hwF] at h1
    have h2 : D.card ≤ (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))).card + (1 + 1) :=
      size_lb2 D u v false false
    have hc : (insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v)))).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hwF]; omega
    obtain ⟨f, hf, hr⟩ := ih hc
    have huD : u ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwu h.symm
      · have := (Finset.mem_filter.mp h).2.1
        simp at this
    have hvD : v ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwv h.symm
      · have := (Finset.mem_filter.mp h).2.2
        simp at this
    have hsub : ∀ x ∈ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))), x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    rcases hw with rfl | rfl
    · exact kw_step D _ u v (u &&& v) (fun _ i => !(u.testBit i)) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => and_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv u v e i h1 h2 h3)
        (fun e i e' i' h => h.symm)
    · exact kw_step D _ u v (u ||| v) (fun e _ => u.testBit e) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => or_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv u v e i h1 h2 h3)
        (fun e i e' i' _ => rfl)
theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q
theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q
theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q
theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]
theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl
theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim
def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)
def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)
theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]
theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp
theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp
def rowM : ℕ := 5445847423328601499764522166702896582657
theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩
def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM
def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095
def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)
def hull (p : ℕ) : ℕ := hullC (Nat.land p full)
theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩
theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩
theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩
theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩
def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))
def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))
def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))
def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0
def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)
def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)
def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')
def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)
theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1
theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1
theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1
theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2
theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2
theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3
theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl
theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)
theorem orL_tb' (q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as, a.testBit q = true →
    (orL as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b l ih =>
    intro a ha h
    show (Nat.lor b (orL l)).testBit q = true
    rw [tb_lor]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [h]; rfl
    · rw [ih a ha h]; simp
theorem Part.covR {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    covR (orL (zs.map Prod.snd)) = true := by
  apply covR_of
  intro q hq
  obtain ⟨z, hz, hzq⟩ := hP.cov q hq
  exact orL_tb' q _ z.2 (List.mem_map.mpr ⟨z, hz, rfl⟩) (hP.sub z hz q hzq)
theorem part_of_reach {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) :
    ∃ zs : List ((ℕ → Prop) × ℕ), zs.map Prod.snd = l.map rectW ∧ Part zs := by
  have hc : l.toFinset.card = k + 1 := by rw [List.toFinset_card_of_nodup hnd, hlen]
  obtain ⟨f, hf, hr⟩ := hR.kw hc
  refine ⟨l.map (fun w => ((fun q => q < 144 ∧ f (q / 12) (12 + q % 12) = w), rectW w)), ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro e i e' i' he hi he' hi' h1 h2
      have h1' : f ((12 * e + i) / 12) (12 + (12 * e + i) % 12) = w := h1.2
      have h2' : f ((12 * e' + i') / 12) (12 + (12 * e' + i') % 12) = w := h2.2
      have e1 : (12 * e + i) / 12 = e := by omega
      have e2 : (12 * e + i) % 12 = i := by omega
      have e3 : (12 * e' + i') / 12 = e' := by omega
      have e4 : (12 * e' + i') % 12 = i' := by omega
      have e5 : (12 * e + i') / 12 = e := by omega
      have e6 : (12 * e + i') % 12 = i' := by omega
      rw [e1, e2] at h1'
      rw [e3, e4] at h2'
      show 12 * e + i' < 144 ∧ f ((12 * e + i') / 12) (12 + (12 * e + i') % 12) = w
      rw [e5, e6]
      exact ⟨by omega, (hr e (12 + i) e' (12 + i') he he' (by omega) (by omega)
        (h1'.trans h2'.symm)).trans h1'⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) hnd
    · intro q hq
      have h := (hf (q / 12) (12 + q % 12) (by omega) (by omega)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp h, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      have hq1 : q < 144 := hq.1
      have hq2 : f (q / 12) (12 + q % 12) = w := hq.2
      have h := hf (q / 12) (12 + q % 12) (by omega) (by omega)
      rw [hq2] at h
      have h3 := rectW_tb w (q / 12) (q % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h.2.1 h.2.2
      rwa [Nat.div_add_mod] at h3
theorem rectOK1_sound {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) : rectOK1 l = true := by
  obtain ⟨zs, he, hP⟩ := part_of_reach hnd hlen hR
  unfold rectOK1
  rw [← he]
  exact avOK1_sound hP
def tw' (l : List ℕ) : ℕ → ℕ → ℕ :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ) (fun _ t => t)
    (fun a _ ih o t => ih (Nat.lor o a) (Nat.lor t (Nat.land o a))) l
theorem tw'_eq (l : List ℕ) : ∀ o t : ℕ, tw' l o t = tw l o t := by
  induction l with
  | nil => intro o t; rfl
  | cons a l ih =>
    intro o t
    show tw' l (Nat.lor o a) (Nat.lor t (Nat.land o a)) = tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))
    exact ih _ _
def hullsOK' (t : ℕ) (l : List ℕ) : ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → Bool) (fun _ => true)
    (fun a _ ih acc => (fun h => band (Nat.beq (Nat.land h a) h)
      (band (Nat.beq (Nat.land acc h) 0) (ih (Nat.lor acc h)))) (priv t a)) l
theorem hullsOK'_eq (t : ℕ) (l : List ℕ) : ∀ acc : ℕ, hullsOK' t l acc = hullsOK t l acc := by
  induction l with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    show band (Nat.beq (Nat.land (priv t a) a) (priv t a))
      (band (Nat.beq (Nat.land acc (priv t a)) 0) (hullsOK' t l (Nat.lor acc (priv t a)))) =
      (Nat.beq (Nat.land (priv t a) a) (priv t a) &&
        (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a))))
    rw [ih, band_eq, band_eq]
def mapW' (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih => rectW' x :: ih) l
theorem mapW'_eq (l : List ℕ) : mapW' l = l.map rectW := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show rectW' x :: mapW' l = rectW x :: l.map rectW
    rw [ih, rectW'_eq]
def Pc (x e i : ℕ) : Prop := x.testBit e = true ∧ x.testBit i = false
def IsRect2 (S : ℕ → ℕ → Prop) : Prop := ∀ e i e' i' : ℕ, S e i → S e' i' → S e i'
theorem pc_rect (x : ℕ) : IsRect2 (Pc x) := fun _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩
def KS (D : Finset ℕ) (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ)
    (Pi : ℕ → ℕ → ℕ → Prop) : Prop :=
  (∀ e i, e < 12 → 12 ≤ i → f e i ∈ D ∧ env (f e i) e i) ∧
  (∀ x ∈ D, IsRect2 (env x)) ∧
  (∀ x ∈ D, ∀ e i, env x e i → Pc x e i) ∧
  (∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ e i, env x e i → env y e i → False) ∧
  (∀ x ∈ D, 1 ≤ c x → ∀ e i, env x e i → Pi (c x) e i) ∧
  (∀ n, IsRect2 (Pi n)) ∧
  (∀ n e i, 1 ≤ n → Pi n e i → ∃ y ∈ D, 1 ≤ c y ∧ c y ≤ n ∧ Pc y e i) ∧
  (∀ x ∈ D, c x ≤ j)
theorem KS.own {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ e i, e < 12 → 12 ≤ i → f e i ∈ D ∧ env (f e i) e i := h.1
theorem KS.envR {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, IsRect2 (env x) := h.2.1
theorem KS.envP {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, ∀ e i, env x e i → Pc x e i := h.2.2.1
theorem KS.s1 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ e i, env x e i → env y e i → False := h.2.2.2.1
theorem KS.s2 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, 1 ≤ c x → ∀ e i, env x e i → Pi (c x) e i := h.2.2.2.2.1
theorem KS.piR {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ n, IsRect2 (Pi n) := h.2.2.2.2.2.1
theorem KS.s3 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ n e i, 1 ≤ n → Pi n e i → ∃ y ∈ D, 1 ≤ c y ∧ c y ≤ n ∧ Pc y e i := h.2.2.2.2.2.2.1
theorem KS.lab {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, c x ≤ j := h.2.2.2.2.2.2.2
theorem ks_done : KS {4095} 0 (fun _ _ => 4095) (fun _ e i => Pc 4095 e i) (fun _ => 0)
    (fun _ _ _ => False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    refine ⟨by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  · intro x _; exact pc_rect 4095
  · intro x hx e i h
    rw [Finset.mem_singleton.mp hx]; exact h
  · intro x hx y hy hxy
    exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
  · intro x _ h; simp at h
  · intro n e i e' i' h; exact h.elim
  · intro n e i _ h; exact h.elim
  · intro x _; exact le_rfl
def shiftL (c : ℕ → ℕ) (x y : ℕ) : ℕ := if y = x then 1 else if c y = 0 then 0 else c y + 1
theorem shiftL_self (c : ℕ → ℕ) (x : ℕ) : shiftL c x x = 1 := by
  unfold shiftL; exact ite_p _ _ rfl
theorem shiftL_ne (c : ℕ → ℕ) (x y : ℕ) (h : y ≠ x) :
    (c y = 0 ∧ shiftL c x y = 0) ∨ (1 ≤ c y ∧ shiftL c x y = c y + 1) := by
  unfold shiftL
  rw [ite_n _ _ h]
  by_cases h0 : c y = 0
  · rw [ite_p _ _ h0]; exact Or.inl ⟨h0, rfl⟩
  · rw [ite_n _ _ h0]; exact Or.inr ⟨by omega, rfl⟩
theorem KS.promote {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) (x : ℕ) (hxD : x ∈ D) :
    KS D (j + 1) f (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x)
      (fun n e i => (n = 1 ∧ Pc x e i) ∨ (2 ≤ n ∧ Pi (n - 1) e i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2⟩ := h.own e i he hi
    refine ⟨h1, ?_⟩
    by_cases hx : f e i = x
    · exact Or.inl ⟨hx, hx ▸ h.envP _ h1 e i h2⟩
    · exact Or.inr ⟨hx, h2⟩
  · intro y hy e i e' i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2⟩
    · exact Or.inl ⟨hx, pc_rect x e i e' i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · exact Or.inr ⟨hx, h.envR y hy e i e' i' h1 h2⟩
  · intro y hy e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx]; exact h1
    · exact h.envP y hy e i h1
  · intro y hy z hz hyz hc e i h1 h2
    by_cases hyx : y = x
    · have hzx : z ≠ x := fun hh => hyz (hyx.trans hh.symm)
      rw [hyx, shiftL_self] at hc
      rcases shiftL_ne c x z hzx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
    · by_cases hzx : z = x
      · rw [hzx, shiftL_self] at hc
        rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
      · have hcc : c y = c z := by
          rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;>
            rcases shiftL_ne c x z hzx with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
        rcases h1 with ⟨hx, _⟩ | ⟨_, h1⟩
        · exact hyx hx
        · rcases h2 with ⟨hx, _⟩ | ⟨_, h2⟩
          · exact hzx hx
          · exact h.s1 y hy z hz hyz hcc e i h1 h2
  · intro y hy hc e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx, shiftL_self]; exact Or.inl ⟨rfl, h1⟩
    · rcases shiftL_ne c x y hx with ⟨_, h3⟩ | ⟨h4, h3⟩
      · omega
      · rw [h3]
        refine Or.inr ⟨by omega, ?_⟩
        rw [Nat.add_sub_cancel]
        exact h.s2 y hy h4 e i h1
  · intro n e i e' i' h1 h2
    rcases h1 with ⟨hn, h1⟩ | ⟨hn, h1⟩ <;> rcases h2 with ⟨hn', h2⟩ | ⟨hn', h2⟩
    · exact Or.inl ⟨hn, pc_rect x e i e' i' h1 h2⟩
    · omega
    · omega
    · exact Or.inr ⟨hn, h.piR _ e i e' i' h1 h2⟩
  · intro n e i hn h1
    rcases h1 with ⟨hn1, h1⟩ | ⟨hn2, h1⟩
    · exact ⟨x, hxD, by rw [shiftL_self], by rw [shiftL_self]; omega, h1⟩
    · obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 (n - 1) e i (by omega) h1
      by_cases hyx : y = x
      · exact ⟨y, hy, by rw [hyx, shiftL_self], by rw [hyx, shiftL_self]; omega, h5⟩
      · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩
        · omega
        · exact ⟨y, hy, by omega, by omega, h5⟩
  · intro y hy
    have := h.lab y hy
    by_cases hyx : y = x
    · rw [hyx, shiftL_self]; omega
    · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega
def Prom (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) : Prop :=
  (∀ e i, Pc x e i → env x e i) ∧ 1 ≤ c x ∧ (1 ≤ c w → c x ≤ c w)
theorem prom_self (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) :
    Prom (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x) w x := by
  refine ⟨fun e i h => Or.inl ⟨rfl, h⟩, by rw [shiftL_self], fun h => by rw [shiftL_self]; exact h⟩
theorem prom_other (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x y : ℕ) (hyx : y ≠ x) (hwx : w ≠ x)
    (h : Prom env c w y) :
    Prom (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x) w y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun e i hp => Or.inr ⟨hyx, h1 e i hp⟩, ?_, ?_⟩
  · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega
  · intro hw
    rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;>
      rcases shiftL_ne c x w hwx with ⟨_, h7⟩ | ⟨_, h7⟩ <;> omega
theorem ks_prom {D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (hK : KS D' j f env c Pi) (u v w : ℕ) (_huw : u ≠ w) (hvw : v ≠ w)
    (huv : u ≠ v) (ka kb : Bool) (hua : u ∈ D' ↔ ka = true) (hvb : v ∈ D' ↔ kb = true) :
    ∃ (j2 : ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ) (Pi2 : ℕ → ℕ → ℕ → Prop),
      KS D' j2 f env2 c2 Pi2 ∧ j2 = j + (cond ka 1 0 + cond kb 1 0) ∧
      (u ∈ D' → Prom env2 c2 w u) ∧ (v ∈ D' → Prom env2 c2 w v) := by
  cases ka <;> cases kb
  · exact ⟨j, env, c, Pi, hK, rfl, fun h => Bool.noConfusion (hua.mp h),
      fun h => Bool.noConfusion (hvb.mp h)⟩
  · exact ⟨_, _, _, _, hK.promote v (hvb.mpr rfl), rfl, fun h => Bool.noConfusion (hua.mp h),
      fun _ => prom_self env c w v⟩
  · exact ⟨_, _, _, _, hK.promote u (hua.mpr rfl), rfl, fun _ => prom_self env c w u,
      fun h => Bool.noConfusion (hvb.mp h)⟩
  · exact ⟨_, _, _, _, (hK.promote u (hua.mpr rfl)).promote v (hvb.mpr rfl), rfl,
      fun _ => prom_other _ _ w v u huv (Ne.symm hvw) (prom_self env c w u),
      fun _ => prom_self _ _ w v⟩
theorem KS.step {D D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D' j f env c Pi) (u v w : ℕ) (hu : u ∈ D) (hv : v ∈ D)
    (huv : u ≠ v) (hwD : w ∉ D) (hw : w ∈ D') (hD' : ∀ x ∈ D', x ≠ w → x ∈ D)
    (cc : ℕ → ℕ → Bool)
    (hcu : ∀ e i, Pc w e i → cc e i = true → Pc u e i)
    (hcv : ∀ e i, Pc w e i → cc e i = false → Pc v e i)
    (hcr : ∀ (b : Bool) (e i e' i' : ℕ), cc e i = b → cc e' i' = b → cc e i' = b)
    (hku : u ∈ D' → Prom env c w u) (hkv : v ∈ D' → Prom env c w v) :
    ∃ (f2 : ℕ → ℕ → ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ), KS D j f2 env2 c2 Pi := by
  have hc2a : ∀ x, x ∈ D' → (if x ∈ D' then c x else c w) = c x := fun x hx => ite_p _ _ hx
  have hc2b : ∀ x, x ∉ D' → (if x ∈ D' then c x else c w) = c w := fun x hx => ite_n _ _ hx
  refine ⟨fun e i => if f e i = w then cond (cc e i) u v else f e i,
    fun x e i => (x ∈ D' ∧ env x e i) ∨
      (x ∉ D' ∧ env w e i ∧ ((x = u ∧ cc e i = true) ∨ (x = v ∧ cc e i = false))),
    fun x => if x ∈ D' then c x else c w, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2⟩ := h.own e i he hi
    show (if f e i = w then cond (cc e i) u v else f e i) ∈ D ∧
      (((if f e i = w then cond (cc e i) u v else f e i) ∈ D' ∧
        env (if f e i = w then cond (cc e i) u v else f e i) e i) ∨
      ((if f e i = w then cond (cc e i) u v else f e i) ∉ D' ∧ env w e i ∧
        (((if f e i = w then cond (cc e i) u v else f e i) = u ∧ cc e i = true) ∨
         ((if f e i = w then cond (cc e i) u v else f e i) = v ∧ cc e i = false))))
    by_cases hfw : f e i = w
    · rw [ite_p _ _ hfw]
      rw [hfw] at h2
      have hpw := h.envP w hw e i h2
      cases hcc : cc e i
      · refine ⟨hv, ?_⟩
        by_cases hvD : v ∈ D'
        · exact Or.inl ⟨hvD, (hkv hvD).1 e i (hcv e i hpw hcc)⟩
        · exact Or.inr ⟨hvD, h2, Or.inr ⟨rfl, rfl⟩⟩
      · refine ⟨hu, ?_⟩
        by_cases huD : u ∈ D'
        · exact Or.inl ⟨huD, (hku huD).1 e i (hcu e i hpw hcc)⟩
        · exact Or.inr ⟨huD, h2, Or.inl ⟨rfl, rfl⟩⟩
    · rw [ite_n _ _ hfw]
      exact ⟨hD' _ h1 hfw, Or.inl ⟨h1, h2⟩⟩
  · intro x _ e i e' i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1, h1c⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2, h2c⟩
    · exact Or.inl ⟨hx, h.envR x hx e i e' i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · refine Or.inr ⟨hx, h.envR w hw e i e' i' h1 h2, ?_⟩
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hxu', hc2⟩ | ⟨hxv', hc2⟩
      · exact Or.inl ⟨hxu, hcr true e i e' i' hc1 hc2⟩
      · exact absurd (hxu.symm.trans hxv') huv
      · exact absurd (hxu'.symm.trans hxv) huv
      · exact Or.inr ⟨hxv, hcr false e i e' i' hc1 hc2⟩
  · intro x _ e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨_, h1, h1c⟩
    · exact h.envP x hx e i h1
    · have hpw := h.envP w hw e i h1
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩
      · rw [hxu]; exact hcu e i hpw hc1
      · rw [hxv]; exact hcv e i hpw hc1
  · intro x hx y hy hxy hc e i h1 h2
    have hxw : x ≠ w := fun hh => hwD (hh ▸ hx)
    have hyw : y ≠ w := fun hh => hwD (hh ▸ hy)
    have hc' : (if x ∈ D' then c x else c w) = (if y ∈ D' then c y else c w) := hc
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, h1c⟩ <;> rcases h2 with ⟨hy', h2⟩ | ⟨hy', h2, h2c⟩
    · rw [hc2a x hx', hc2a y hy'] at hc'
      exact h.s1 x hx' y hy' hxy hc' e i h1 h2
    · rw [hc2a x hx', hc2b y hy'] at hc'
      exact h.s1 x hx' w hw hxw hc' e i h1 h2
    · rw [hc2b x hx', hc2a y hy'] at hc'
      exact h.s1 w hw y hy' (Ne.symm hyw) hc' e i h1 h2
    · rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hyu, hc2⟩ | ⟨hyv, hc2⟩
      · exact hxy (hxu.trans hyu.symm)
      · rw [hc1] at hc2; exact Bool.noConfusion hc2
      · rw [hc1] at hc2; exact Bool.noConfusion hc2
      · exact hxy (hxv.trans hyv.symm)
  · intro x _ hc e i h1
    have hc' : 1 ≤ (if x ∈ D' then c x else c w) := hc
    show Pi (if x ∈ D' then c x else c w) e i
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, _⟩
    · rw [hc2a x hx'] at hc' ⊢
      exact h.s2 x hx' hc' e i h1
    · rw [hc2b x hx'] at hc' ⊢
      exact h.s2 w hw hc' e i h1
  · exact h.piR
  · intro n e i hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n e i hn h1
    show ∃ y ∈ D, 1 ≤ (if y ∈ D' then c y else c w) ∧ (if y ∈ D' then c y else c w) ≤ n ∧ Pc y e i
    by_cases hyw : y = w
    · rw [hyw] at h3 h4 h5
      cases hcc : cc e i
      · refine ⟨v, hv, ?_, ?_, hcv e i h5 hcc⟩
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]; exact (hkv hvD).2.1
          · rw [hc2b v hvD]; exact h3
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]; exact le_trans ((hkv hvD).2.2 h3) h4
          · rw [hc2b v hvD]; exact h4
      · refine ⟨u, hu, ?_, ?_, hcu e i h5 hcc⟩
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]; exact (hku huD).2.1
          · rw [hc2b u huD]; exact h3
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]; exact le_trans ((hku huD).2.2 h3) h4
          · rw [hc2b u huD]; exact h4
    · exact ⟨y, hD' y hy hyw, by rw [hc2a y hy]; exact h3, by rw [hc2a y hy]; exact h4, h5⟩
  · intro x _
    show (if x ∈ D' then c x else c w) ≤ j
    by_cases hx' : x ∈ D'
    · rw [hc2a x hx']; exact h.lab x hx'
    · rw [hc2b x hx']; exact h.lab w hw
theorem cond_sum (b : Bool) : (cond b 1 0 : ℕ) + cond b 0 1 = 1 := by cases b <;> rfl
theorem Reach.ks {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) :
    ∃ (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (Pi : ℕ → ℕ → ℕ → Prop),
      KS D j f env c Pi ∧ j + D.card ≤ k + 1 := by
  induction h using Reach.ind with
  | done k => exact ⟨0, _, _, _, _, ks_done, by simp⟩
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    obtain ⟨j, f, env, c, Pi, hK, hj⟩ := ih
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      rintro rfl
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at hj
    have hsz := size_lb2 D u v ka kb
    generalize (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card = size at hj hsz
    have hua : u ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        ka = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, h, _⟩)
        · exact absurd h.symm hwu
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hu, Or.inl h, Or.inr huv⟩
    have hvb : v ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        kb = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, _, h⟩)
        · exact absurd h.symm hwv
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hv, Or.inr (Ne.symm huv), Or.inl h⟩
    obtain ⟨j2, env2, c2, Pi2, hK2, hj2, hpu, hpv⟩ :=
      ks_prom hK u v w (Ne.symm hwu) (Ne.symm hwv) huv ka kb hua hvb
    have hD' : ∀ x ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))),
        x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    have hfin : ∃ (f2 : ℕ → ℕ → ℕ) (env3 : ℕ → ℕ → ℕ → Prop) (c3 : ℕ → ℕ),
        KS D j2 f2 env3 c3 Pi2 := by
      rcases hw with rfl | rfl
      · exact hK2.step u v (u &&& v) hu hv huv hwD (Finset.mem_insert_self _ _) hD'
          (fun _ i => !(u.testBit i))
          (fun e i h1 h3 => and_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => and_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' _ h2 => h2) hpu hpv
      · exact hK2.step u v (u ||| v) hu hv huv hwD (Finset.mem_insert_self _ _) hD'
          (fun e _ => u.testBit e)
          (fun e i h1 h3 => or_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => or_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' h1 _ => h1) hpu hpv
    obtain ⟨f2, env3, c3, hK3⟩ := hfin
    refine ⟨j2, f2, env3, c3, Pi2, hK3, ?_⟩
    have e1 := cond_sum ka
    have e2 := cond_sum kb
    omega
def MS (l : List ℕ) (j : ℕ) (Env : ℕ → ℕ → Prop) (c : ℕ → ℕ) (PiM : ℕ → ℕ → Prop) : Prop :=
  (∀ q, q < 144 → ∃ x ∈ l, Env x q) ∧
  (∀ x ∈ l, IsRect (Env x)) ∧
  (∀ x ∈ l, ∀ q, Env x q → q < 144 ∧ (rectW x).testBit q = true) ∧
  (∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y → ∀ q, Env x q → Env y q → False) ∧
  (∀ x ∈ l, 1 ≤ c x → ∀ q, Env x q → PiM (c x) q) ∧
  (∀ n, IsRect (PiM n)) ∧
  (∀ n q, 1 ≤ n → PiM n q → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ n ∧ (rectW y).testBit q = true) ∧
  (∀ x ∈ l, c x ≤ j)
theorem MS.own {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ q, q < 144 → ∃ x ∈ l, Env x q := h.1
theorem MS.envR {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, IsRect (Env x) := h.2.1
theorem MS.envB {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, ∀ q, Env x q → q < 144 ∧ (rectW x).testBit q = true := h.2.2.1
theorem MS.s1 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y → ∀ q, Env x q → Env y q → False := h.2.2.2.1
theorem MS.s2 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, 1 ≤ c x → ∀ q, Env x q → PiM (c x) q := h.2.2.2.2.1
theorem MS.piR {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ n, IsRect (PiM n) := h.2.2.2.2.2.1
theorem MS.s3 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ n q, 1 ≤ n → PiM n q → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ n ∧ (rectW y).testBit q = true := h.2.2.2.2.2.2.1
theorem MS.lab {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, c x ≤ j := h.2.2.2.2.2.2.2
theorem rect_conv (S : ℕ → ℕ → Prop) (hS : IsRect2 S) :
    IsRect (fun q => q < 144 ∧ S (q / 12) (12 + q % 12)) := by
  intro e i e' i' he hi he' hi' h1 h2
  have h1' : S ((12 * e + i) / 12) (12 + (12 * e + i) % 12) := h1.2
  have h2' : S ((12 * e' + i') / 12) (12 + (12 * e' + i') % 12) := h2.2
  have e1 : (12 * e + i) / 12 = e := by omega
  have e2 : (12 * e + i) % 12 = i := by omega
  have e3 : (12 * e' + i') / 12 = e' := by omega
  have e4 : (12 * e' + i') % 12 = i' := by omega
  have e5 : (12 * e + i') / 12 = e := by omega
  have e6 : (12 * e + i') % 12 = i' := by omega
  rw [e1, e2] at h1'
  rw [e3, e4] at h2'
  show 12 * e + i' < 144 ∧ S ((12 * e + i') / 12) (12 + (12 * e + i') % 12)
  rw [e5, e6]
  exact ⟨by omega, hS _ _ _ _ h1' h2'⟩
theorem pc_bit (x q : ℕ) (hq : q < 144) (h : Pc x (q / 12) (12 + q % 12)) :
    (rectW x).testBit q = true := by
  have h3 := rectW_tb x (q / 12) (q % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h.1 h.2
  rwa [Nat.div_add_mod] at h3
theorem KS.toMS {l : List ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS l.toFinset j f env c Pi) :
    MS l j (fun x q => q < 144 ∧ env x (q / 12) (12 + q % 12)) c
      (fun n q => q < 144 ∧ Pi n (q / 12) (12 + q % 12)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := h.own (q / 12) (12 + q % 12) (by omega) (by omega)
    exact ⟨_, List.mem_toFinset.mp h1, hq, h2⟩
  · intro x hx
    exact rect_conv _ (h.envR x (List.mem_toFinset.mpr hx))
  · intro x hx q hq
    exact ⟨hq.1, pc_bit x q hq.1 (h.envP x (List.mem_toFinset.mpr hx) _ _ hq.2)⟩
  · intro x hx y hy hxy hc q h1 h2
    exact h.s1 x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hxy hc _ _ h1.2 h2.2
  · intro x hx hc q h1
    exact ⟨h1.1, h.s2 x (List.mem_toFinset.mpr hx) hc _ _ h1.2⟩
  · intro n
    exact rect_conv _ (h.piR n)
  · intro n q hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n _ _ hn h1.2
    exact ⟨y, List.mem_toFinset.mp hy, h3, h4, pc_bit y q h1.1 h5⟩
  · intro x hx
    exact h.lab x (List.mem_toFinset.mpr hx)
theorem MS.priv_env {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) : ∀ y ∈ l, ∀ q,
    (priv (tw (l.map rectW) 0 0) (rectW y)).testBit q = true → Env y q := by
  intro y hy q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land (rectW y) (Nat.xor (tw (l.map rectW) 0 0) full)).testBit x = true → Env y x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (l.map rectW) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z, hz, hzq⟩ := hM.own x hx
    by_cases hzz : z = y
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) l hpw z hz y hy hzz
        ⟨(hM.envB z hz x hzq).2, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hM.envR y hy (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3
def ValidLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ x ∈ l, c x ≤ K) ∧
  (∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y →
    Nat.land (priv (tw (l.map rectW) 0 0) (rectW x)) (priv (tw (l.map rectW) 0 0) (rectW y)) = 0) ∧
  (∀ i U : ℕ, 1 ≤ i →
    (∀ q, U.testBit q = true →
      ∃ x ∈ l, c x = i ∧ (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true) →
    ∀ q, (hull U).testBit q = true → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ i ∧ (rectW y).testBit q = true) ∧
  (∀ x ∈ l, ∀ q, (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true →
    (rectW x).testBit q = true)
theorem MS.validLab {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) (K : ℕ) (hK : j ≤ K) : ValidLab l K c := by
  refine ⟨fun x hx => le_trans (hM.lab x hx) hK, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hc
    exact land_disj _ _ (fun q h1 h2 =>
      hM.s1 x hx y hy hxy hc q (hM.priv_env x hx q h1) (hM.priv_env y hy q h2))
  · intro i U hi hU q hq
    obtain ⟨_, a, e', ha, he', h1, h2⟩ := hull_spec _ q hq
    obtain ⟨x1, hx1, hc1, hb1⟩ := hU _ h1
    obtain ⟨x2, hx2, hc2, hb2⟩ := hU _ h2
    have hp1 := hM.s2 x1 hx1 (by omega) _ (hM.priv_env x1 hx1 _ hb1)
    have hp2 := hM.s2 x2 hx2 (by omega) _ (hM.priv_env x2 hx2 _ hb2)
    rw [hc1] at hp1
    rw [hc2] at hp2
    have h3 := hM.piR i (q / 12) a e' (q % 12) (by omega) ha he' (Nat.mod_lt _ (by norm_num))
      hp1 hp2
    rw [Nat.div_add_mod] at h3
    exact hM.s3 i q hi h3
  · intro x hx q hq
    exact (hM.envB x hx q (hM.priv_env x hx q hq)).2
theorem reach_validLab {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hR : Reach m l.toFinset k) :
    ∃ c : ℕ → ℕ, ValidLab l (Nat.sub (Nat.succ k) l.length) c := by
  obtain ⟨j, f, env, c, Pi, hK, hj⟩ := hR.ks
  rw [List.toFinset_card_of_nodup hnd] at hj
  exact ⟨c, hK.toMS.validLab _ (by
    show j ≤ (k + 1) - l.length
    omega)⟩
def fld (x i : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 144 i)) full
def put (x i v : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft v (Nat.mul 144 i))
def subM (h c : ℕ) : Bool := Nat.beq (Nat.land h c) h
def chkA (bc hs cs K : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, pre =>
    subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))) &&
    chkA bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))
def tryL (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 =>
    (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0 &&
      (chkA bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
          (put cs (Nat.sub K n) a) K K 0 &&
        cont (put us (Nat.sub K n) h)
          (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
          (put cs (Nat.sub K n) a))) ||
    tryL K bc a h cont us hs cs n
def orA : List ℕ → ℕ
  | [] => 0
  | it :: r => Nat.lor (fld it 0) (orA r)
def go (K base : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [] => fun _ _ _ => true
  | it :: rest => fun us hs cs =>
    tryL K (Nat.lor base (orA rest)) (fld it 0) (fld it 1) (go K base rest) us hs cs (Nat.succ K)
def vs (t t2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => cond (Nat.beq (Nat.land (priv t a) t2) 0) (vs t t2 l)
      (put (Nat.land a full) 1 (priv t a) :: vs t t2 l)
def fcov (t t2 : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => cond (Nat.beq (Nat.land (priv t a) t2) 0) (Nat.lor a (fcov t t2 l)) (fcov t t2 l)
def degI (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => cond (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) (degI x l) (Nat.succ (degI x l))
def insD (all : List ℕ) (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: l => cond (Nat.blt (degI y all) (degI x all)) (x :: y :: l) (y :: insD all x l)
def sortD (all : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: l => insD all x (sortD all l)
theorem insD_perm (all : List ℕ) (x : ℕ) : ∀ l : List ℕ, (insD all x l).Perm (x :: l) := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons y l ih =>
    unfold insD
    cases Nat.blt (degI y all) (degI x all)
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y l)
    · exact List.Perm.refl _
theorem sortD_perm (all : List ℕ) : ∀ l : List ℕ, (sortD all l).Perm l := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons x l ih => exact (insD_perm all x _).trans (List.Perm.cons x ih)
def classP3 (K t t2 : ℕ) (as : List ℕ) : Bool :=
  go K (fcov t t2 as)
    (cond (Nat.blt 1 K) (sortD (vs t t2 as) (vs t t2 as)) (vs t t2 as)) 0 0 0
def classP2 (K : ℕ) (as : List ℕ) (t : ℕ) : Bool := classP3 K t (tw (as.map (priv t)) 0 0) as
def classP (l : List ℕ) (k : ℕ) : Bool :=
  classP2 (Nat.sub (Nat.succ k) l.length) (l.map rectW) (tw (l.map rectW) 0 0)
def chkA' (bc hs cs K n : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun _ => true)
    (fun n ih pre => band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (ih (Nat.lor pre (fld cs (Nat.sub K n))))) n
theorem chkA'_eq (bc hs cs K n : ℕ) : ∀ pre : ℕ, chkA' bc hs cs K n pre = chkA bc hs cs K n pre := by
  induction n with
  | zero => intro pre; rfl
  | succ n ih =>
    intro pre
    show band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (chkA' bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))) =
      (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))) &&
        chkA bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n))))
    rw [ih, band_eq]
def tryL' (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) false
    (fun n ih => bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkA' bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K K 0)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      ih) n
theorem tryL'_eq (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) :
    tryL' K bc a h cont us hs cs n = tryL K bc a h cont us hs cs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkA' bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K K 0)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      (tryL' K bc a h cont us hs cs n) = tryL K bc a h cont us hs cs (n + 1)
    rw [ih, bor_eq, band_eq, band_eq, chkA'_eq]
    rfl
def orA' (l : List ℕ) : ℕ := @List.rec ℕ (fun _ => ℕ) 0 (fun it _ ih => Nat.lor (fld it 0) ih) l
theorem orA'_eq (l : List ℕ) : orA' l = orA l := by
  induction l with
  | nil => rfl
  | cons it r ih => show Nat.lor (fld it 0) (orA' r) = Nat.lor (fld it 0) (orA r); rw [ih]
def go' (K base : ℕ) (l : List ℕ) : ℕ → ℕ → ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun it rest ih us hs cs =>
      tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) ih us hs cs (Nat.succ K)) l
theorem go'_eq (K base : ℕ) (l : List ℕ) : go' K base l = go K base l := by
  induction l with
  | nil => rfl
  | cons it rest ih =>
    funext us hs cs
    show tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) (go' K base rest) us hs cs
      (Nat.succ K) = tryL K (Nat.lor base (orA rest)) (fld it 0) (fld it 1) (go K base rest) us hs cs
      (Nat.succ K)
    rw [ih, orA'_eq, tryL'_eq]
def vs' (t t2 : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) []
    (fun a _ ih => @Bool.rec (fun _ => List ℕ) (put (Nat.land a full) 1 (priv t a) :: ih) ih
      (Nat.beq (Nat.land (priv t a) t2) 0)) l
theorem vs'_eq (t t2 : ℕ) (l : List ℕ) : vs' t t2 l = vs t t2 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => List ℕ) (put (Nat.land a full) 1 (priv t a) :: vs' t t2 l) (vs' t t2 l)
      (Nat.beq (Nat.land (priv t a) t2) 0) =
      cond (Nat.beq (Nat.land (priv t a) t2) 0) (vs t t2 l)
        (put (Nat.land a full) 1 (priv t a) :: vs t t2 l)
    rw [ih]
    cases Nat.beq (Nat.land (priv t a) t2) 0 <;> rfl
def fcov' (t t2 : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun a _ ih => @Bool.rec (fun _ => ℕ) ih (Nat.lor a ih) (Nat.beq (Nat.land (priv t a) t2) 0)) l
theorem fcov'_eq (t t2 : ℕ) (l : List ℕ) : fcov' t t2 l = fcov t t2 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => ℕ) (fcov' t t2 l) (Nat.lor a (fcov' t t2 l))
      (Nat.beq (Nat.land (priv t a) t2) 0) =
      cond (Nat.beq (Nat.land (priv t a) t2) 0) (Nat.lor a (fcov t t2 l)) (fcov t t2 l)
    rw [ih]
    cases Nat.beq (Nat.land (priv t a) t2) 0 <;> rfl
def degI' (x : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun y _ ih => @Bool.rec (fun _ => ℕ) (Nat.succ ih) ih
      (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0)) l
theorem degI'_eq (x : ℕ) (l : List ℕ) : degI' x l = degI x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => ℕ) (Nat.succ (degI' x l)) (degI' x l)
      (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) =
      cond (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) (degI x l) (Nat.succ (degI x l))
    rw [ih]
    cases Nat.beq (Nat.land (fld y 1) (fld x 1)) 0 <;> rfl
def insD' (all : List ℕ) (x : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [x]
    (fun y t ih => @Bool.rec (fun _ => List ℕ) (y :: ih) (x :: y :: t)
      (Nat.blt (degI' y all) (degI' x all))) l
theorem insD'_eq (all : List ℕ) (x : ℕ) (l : List ℕ) : insD' all x l = insD all x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => List ℕ) (y :: insD' all x l) (x :: y :: l)
      (Nat.blt (degI' y all) (degI' x all)) =
      cond (Nat.blt (degI y all) (degI x all)) (x :: y :: l) (y :: insD all x l)
    rw [ih, degI'_eq, degI'_eq]
    cases Nat.blt (degI y all) (degI x all) <;> rfl
def sortD' (all : List ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih => insD' all x ih) l
theorem sortD'_eq (all : List ℕ) (l : List ℕ) : sortD' all l = sortD all l := by
  induction l with
  | nil => rfl
  | cons x l ih => show insD' all x (sortD' all l) = insD all x (sortD all l); rw [ih, insD'_eq]
def mapP' (t : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun a _ ih => priv t a :: ih) l
theorem mapP'_eq (t : ℕ) (l : List ℕ) : mapP' t l = l.map (priv t) := by
  induction l with
  | nil => rfl
  | cons a l ih => show priv t a :: mapP' t l = priv t a :: l.map (priv t); rw [ih]
def classQ (K : ℕ) (as : List ℕ) : Bool :=
  (fun t => (fun t2 => (fun items =>
      go' K (fcov' t t2 as)
        (@Bool.rec (fun _ => List ℕ) items (sortD' items items) (Nat.blt 1 K)) 0 0 0)
    (vs' t t2 as)) (tw' (mapP' t as) 0 0)) (tw' as 0 0)
def classP' (l : List ℕ) (k : ℕ) : Bool := classQ (Nat.sub (Nat.succ k) (l.length)) (mapW' l)
theorem classP'_eq (l : List ℕ) (k : ℕ) : classP' l k = classP l k := by
  show go' _ (fcov' _ _ (mapW' l))
    (@Bool.rec (fun _ => List ℕ) (vs' _ _ (mapW' l)) (sortD' (vs' _ _ (mapW' l)) (vs' _ _ (mapW' l)))
      (Nat.blt 1 (Nat.sub (Nat.succ k) (l.length)))) 0 0 0 = classP l k
  rw [mapW'_eq, tw'_eq, mapP'_eq, tw'_eq, go'_eq, fcov'_eq, vs'_eq, sortD'_eq]
  unfold classP classP2 classP3
  cases Nat.blt 1 (Nat.sub (Nat.succ k) l.length) <;> rfl
def privH (l : List ℕ) (x : ℕ) : ℕ := priv (tw (l.map rectW) 0 0) (rectW x)
def t2Of (l : List ℕ) : ℕ := tw ((l.map rectW).map (priv (tw (l.map rectW) 0 0))) 0 0
def isConf (l : List ℕ) (x : ℕ) : Prop := Nat.land (privH l x) (t2Of l) ≠ 0
def ClassLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ x ∈ l, isConf l x → c x ≤ K) ∧
  (l.Pairwise (fun x y => isConf l x → isConf l y → c x = c y →
        Nat.land (privH l x) (privH l y) = 0)) ∧
  (∀ i U : ℕ, 1 ≤ i → i ≤ K →
        (∀ r, U.testBit r = true →
          ∃ x ∈ l, isConf l x ∧ c x = i ∧ (privH l x).testBit r = true) →
        ∀ q, (hull U).testBit q = true →
        ∃ y ∈ l, (rectW y).testBit q = true ∧ (isConf l y → 1 ≤ c y ∧ c y ≤ i))
theorem ClassLab.le {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    ∀ x ∈ l, isConf l x → c x ≤ K := h.1
theorem ClassLab.ne {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    l.Pairwise (fun x y => isConf l x → isConf l y → c x = c y →
        Nat.land (privH l x) (privH l y) = 0) := h.2.1
theorem ClassLab.cov {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    ∀ i U : ℕ, 1 ≤ i → i ≤ K →
        (∀ r, U.testBit r = true →
          ∃ x ∈ l, isConf l x ∧ c x = i ∧ (privH l x).testBit r = true) →
        ∀ q, (hull U).testBit q = true →
        ∃ y ∈ l, (rectW y).testBit q = true ∧ (isConf l y → 1 ≤ c y ∧ c y ≤ i) := h.2.2
theorem ValidLab.classLab {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (hnd : l.Nodup)
    (h : ValidLab l K c) : ClassLab l K c := by
  obtain ⟨h1, h2, h3, _⟩ := h
  refine ⟨fun x hx _ => h1 x hx, ?_, ?_⟩
  · have hnd' : l.Pairwise (fun x y => x ≠ y) := hnd
    exact List.Pairwise.imp_of_mem (fun hx hy hxy _ _ hc => h2 _ hx _ hy hxy hc) hnd'
  · intro i U hi1 _ hU q hq
    obtain ⟨y, hy, hc1, hc2, hb⟩ :=
      h3 i U hi1 (fun r hr => (hU r hr).imp (fun x hx => ⟨hx.1, hx.2.2⟩)) q hq
    exact ⟨y, hy, hb, fun _ => ⟨hc1, hc2⟩⟩
theorem fld_tb (x i q : ℕ) :
    (fld x i).testBit q = (x.testBit (144 * i + q) && decide (q < 144)) := by
  unfold fld
  rw [tb_land, full_tb]
  show ((x >>> (144 * i)).testBit q && decide (q < 144)) = _
  rw [Nat.testBit_shiftRight]
theorem put_tb (x i v r : ℕ) :
    (put x i v).testBit r = (x.testBit r || (decide (144 * i ≤ r) && v.testBit (r - 144 * i))) := by
  unfold put
  rw [tb_lor]
  show (x.testBit r || (v <<< (144 * i)).testBit r) = _
  rw [Nat.testBit_shiftLeft]
theorem fld_lt (x i q : ℕ) (h : (fld x i).testBit q = true) : q < 144 := by
  rw [fld_tb, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2
theorem fld_zero (j q : ℕ) : (fld 0 j).testBit q = false := by
  rw [fld_tb, Nat.zero_testBit]
  rfl
theorem fld_put_same (x i v q : ℕ) (hv : ∀ r, v.testBit r = true → r < 144) :
    (fld (put x i v) i).testBit q = ((fld x i).testBit q || v.testBit q) := by
  rw [fld_tb, put_tb, fld_tb]
  have e : 144 * i + q - 144 * i = q := by omega
  have e2 : decide (144 * i ≤ 144 * i + q) = true := decide_eq_true (by omega)
  rw [e, e2]
  cases h : v.testBit q
  · simp
  · have e3 : decide (q < 144) = true := decide_eq_true (hv q h)
    rw [e3]
    simp
theorem fld_put_ne (x i j v q : ℕ) (hv : ∀ r, v.testBit r = true → r < 144) (hij : j ≠ i) :
    (fld (put x i v) j).testBit q = (fld x j).testBit q := by
  rw [fld_tb, put_tb, fld_tb]
  by_cases hq : q < 144
  · have e : (decide (144 * i ≤ 144 * j + q) && v.testBit (144 * j + q - 144 * i)) = false := by
      by_cases hle : 144 * i ≤ 144 * j + q
      · have hb : v.testBit (144 * j + q - 144 * i) = false := by
          cases hc : v.testBit (144 * j + q - 144 * i)
          · rfl
          · have := hv _ hc
            omega
        rw [hb]
        exact Bool.and_false _
      · rw [decide_eq_false hle]
        rfl
    rw [e, Bool.or_false]
  · rw [decide_eq_false hq, Bool.and_false, Bool.and_false]
theorem land_zero_tb (a b q : ℕ) (h : Nat.land a b = 0) (ha : a.testBit q = true)
    (hb : b.testBit q = true) : False := by
  have e := tb_land a b q
  rw [h, ha, hb, Nat.zero_testBit] at e
  exact Bool.noConfusion e
theorem chkA_true (bc hs cs K : ℕ)
    (G : ∀ i, 1 ≤ i → i ≤ K → ∀ q, (fld hs i).testBit q = true →
      bc.testBit q = true ∨ ∃ j, 1 ≤ j ∧ j ≤ i ∧ (fld cs j).testBit q = true) :
    ∀ n pre : ℕ, n ≤ K →
      (∀ j, 1 ≤ j → j + n ≤ K → ∀ q, (fld cs j).testBit q = true → pre.testBit q = true) →
      chkA bc hs cs K n pre = true := by
  intro n
  induction n with
  | zero => intro pre _ _; rfl
  | succ n ih =>
    intro pre hn hpre
    show (subM (fld hs (K - n)) (Nat.lor bc (Nat.lor pre (fld cs (K - n)))) &&
      chkA bc hs cs K n (Nat.lor pre (fld cs (K - n)))) = true
    rw [Bool.and_eq_true]
    constructor
    · have e : Nat.land (fld hs (K - n)) (Nat.lor bc (Nat.lor pre (fld cs (K - n)))) =
          fld hs (K - n) := by
        apply land_sub
        intro q hq
        rw [tb_lor, tb_lor]
        rcases G (K - n) (by omega) (by omega) q hq with h | ⟨j, hj1, hj2, hj⟩
        · rw [h]; rfl
        · by_cases hj' : j = K - n
          · subst hj'; rw [hj]; simp
          · rw [hpre j hj1 (by omega) q hj]; simp
      unfold subM
      rw [e]
      exact Nat.beq_refl _
    · apply ih _ (by omega)
      intro j hj1 hj2 q hq
      rw [tb_lor]
      by_cases hj' : j = K - n
      · subst hj'; rw [hq]; simp
      · rw [hpre j hj1 (by omega) q hq]; simp
theorem tryL_true (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs j : ℕ)
    (h1 : Nat.land (fld us j) h = 0)
    (h2 : chkA bc (put hs j (hull (Nat.lor (fld us j) h))) (put cs j a) K K 0 = true)
    (h3 : cont (put us j h) (put hs j (hull (Nat.lor (fld us j) h))) (put cs j a) = true) :
    ∀ n : ℕ, j ≤ K → K - j < n → tryL K bc a h cont us hs cs n = true := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro hj hn
    show ((Nat.beq (Nat.land (fld us (K - n)) h) 0 &&
      (chkA bc (put hs (K - n) (hull (Nat.lor (fld us (K - n)) h)))
          (put cs (K - n) a) K K 0 &&
        cont (put us (K - n) h)
          (put hs (K - n) (hull (Nat.lor (fld us (K - n)) h)))
          (put cs (K - n) a))) ||
      tryL K bc a h cont us hs cs n) = true
    by_cases e : K - j = n
    · have e2 : K - n = j := by omega
      rw [e2, h1, h2, h3]
      rfl
    · rw [ih hj (by omega)]
      exact Bool.or_true _
theorem orA_tb (q : ℕ) : ∀ (rest : List (ℕ × ℕ)), ∀ p ∈ rest, (fld p.1 0).testBit q = true →
    (orA (rest.map Prod.fst)).testBit q = true := by
  intro rest
  induction rest with
  | nil => intro p hp; simp at hp
  | cons r rest ih =>
    intro p hp hb
    show (Nat.lor (fld r.1 0) (orA (rest.map Prod.fst))).testBit q = true
    rw [tb_lor]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hb]; rfl
    · rw [ih p hp hb]; exact Bool.or_true _
theorem go_inv (K base : ℕ) (M : ℕ × ℕ → Prop)
    (h2 : ∀ i, 1 ≤ i → i ≤ K → ∀ q,
      (∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = i ∧ (fld p.1 1).testBit r = true) ∧
        (hull U).testBit q = true) →
      base.testBit q = true ∨ ∃ p, M p ∧ 1 ≤ p.2 ∧ p.2 ≤ i ∧ (fld p.1 0).testBit q = true) :
    ∀ (rest : List (ℕ × ℕ)) (us hs cs : ℕ),
      (∀ p ∈ rest, M p) → (∀ p ∈ rest, p.2 ≤ K) →
      rest.Pairwise (fun p r => p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0) →
      (∀ r ∈ rest, ∀ q, (fld us r.2).testBit q = true → (fld r.1 1).testBit q = true → False) →
      (∀ j q, (fld us j).testBit q = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit q = true) →
      (∀ j q, (fld hs j).testBit q = true →
        ∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit r = true) ∧
          (hull U).testBit q = true) →
      (∀ p, M p → p ∈ rest ∨ ∀ q, (fld p.1 0).testBit q = true → (fld cs p.2).testBit q = true) →
      go K base (rest.map Prod.fst) us hs cs = true := by
  intro rest
  induction rest with
  | nil => intro us hs cs _ _ _ _ _ _ _; rfl
  | cons it rest ih =>
    intro us hs cs hM hK hP Ius Ius2 Ihs Ics
    show tryL K (Nat.lor base (orA (rest.map Prod.fst))) (fld it.1 0) (fld it.1 1)
      (go K base (rest.map Prod.fst)) us hs cs (Nat.succ K) = true
    have hit : it ∈ it :: rest := List.mem_cons_self
    have bh : ∀ r, (fld it.1 1).testBit r = true → r < 144 := fun r => fld_lt _ _ r
    have ba : ∀ r, (fld it.1 0).testBit r = true → r < 144 := fun r => fld_lt _ _ r
    have bH : ∀ r, (hull (Nat.lor (fld us it.2) (fld it.1 1))).testBit r = true → r < 144 :=
      fun r hr => (hull_spec _ r hr).1
    have Fus : ∀ j q, (fld (put us it.2 (fld it.1 1)) j).testBit q = true →
        ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit q = true := by
      intro j q hq
      by_cases hj : j = it.2
      · subst hj
        rw [fld_put_same _ _ _ _ bh, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact Ius2 _ q hq
        · exact ⟨it, hM it hit, rfl, hq⟩
      · rw [fld_put_ne _ _ _ _ _ bh hj] at hq
        exact Ius2 j q hq
    have Fhs : ∀ j q,
        (fld (put hs it.2 (hull (Nat.lor (fld us it.2) (fld it.1 1)))) j).testBit q = true →
        ∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit r = true) ∧
          (hull U).testBit q = true := by
      intro j q hq
      by_cases hj : j = it.2
      · subst hj
        rw [fld_put_same _ _ _ _ bH, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact Ihs _ q hq
        · refine ⟨Nat.lor (fld us it.2) (fld it.1 1), ?_, hq⟩
          intro r hr
          rw [tb_lor, Bool.or_eq_true] at hr
          rcases hr with hr | hr
          · exact Ius2 _ r hr
          · exact ⟨it, hM it hit, rfl, hr⟩
      · rw [fld_put_ne _ _ _ _ _ bH hj] at hq
        exact Ihs j q hq
    have Fcs : ∀ p, M p → p ∈ rest ∨
        ∀ q, (fld p.1 0).testBit q = true →
          (fld (put cs it.2 (fld it.1 0)) p.2).testBit q = true := by
      intro p hp
      have key : (∀ q, (fld p.1 0).testBit q = true → (fld cs p.2).testBit q = true) →
          ∀ q, (fld p.1 0).testBit q = true →
            (fld (put cs it.2 (fld it.1 0)) p.2).testBit q = true := by
        intro hold q hq
        by_cases hj : p.2 = it.2
        · rw [hj, fld_put_same _ _ _ _ ba, ← hj, hold q hq]
          rfl
        · rw [fld_put_ne _ _ _ _ _ ba hj]
          exact hold q hq
      rcases Ics p hp with hin | hold
      · rcases List.mem_cons.mp hin with rfl | hin
        · right
          intro q hq
          rw [fld_put_same _ _ _ _ ba, hq]
          exact Bool.or_true _
        · exact Or.inl hin
      · exact Or.inr (key hold)
    have hP' := List.pairwise_cons.mp hP
    apply tryL_true K _ _ _ _ us hs cs it.2 ?_ ?_ ?_ (Nat.succ K) (hK it hit)
      (Nat.lt_succ_of_le (Nat.sub_le _ _))
    · exact land_disj _ _ (Ius it hit)
    · apply chkA_true _ _ _ _ ?_ K 0 (Nat.le_refl _)
      · intro j hj1 hj2; omega
      · intro i hi1 hi2 q hq
        rcases h2 i hi1 hi2 q (Fhs i q hq) with hb | ⟨p, hp, hp1, hp2, hpq⟩
        · left
          rw [tb_lor, hb]
          rfl
        · rcases Fcs p hp with hin | hc
          · left
            rw [tb_lor, orA_tb q rest p hin hpq]
            exact Bool.or_true _
          · exact Or.inr ⟨p.2, hp1, hp2, hc q hpq⟩
    · apply ih _ _ _ (fun p hp => hM p (List.mem_cons_of_mem _ hp))
        (fun p hp => hK p (List.mem_cons_of_mem _ hp)) hP'.2 ?_ Fus Fhs Fcs
      intro r hr q hq hrq
      by_cases hj : r.2 = it.2
      · rw [hj, fld_put_same _ _ _ _ bh, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · rw [← hj] at hq
          exact Ius r (List.mem_cons_of_mem _ hr) q hq hrq
        · exact land_zero_tb _ _ q (hP'.1 r hr hj.symm) hq hrq
      · rw [fld_put_ne _ _ _ _ _ bh hj] at hq
        exact Ius r (List.mem_cons_of_mem _ hr) q hq hrq
theorem perm_map_lift {α β : Type} (f : α → β) {l1 l2 : List β} (h : l1.Perm l2) :
    ∀ ps : List α, ps.map f = l1 → ∃ ps' : List α, ps'.Perm ps ∧ ps'.map f = l2 := by
  induction h with
  | nil => intro ps hps; exact ⟨ps, List.Perm.refl _, hps⟩
  | cons x _ ih =>
    intro ps hps
    rcases ps with _ | ⟨p, ps⟩
    · simp at hps
    · rw [List.map_cons, List.cons.injEq] at hps
      obtain ⟨qs, hq1, hq2⟩ := ih ps hps.2
      refine ⟨p :: qs, List.Perm.cons p hq1, ?_⟩
      rw [List.map_cons, hq2, hps.1]
  | swap x y l =>
    intro ps hps
    rcases ps with _ | ⟨p, _ | ⟨q, r⟩⟩
    · simp at hps
    · rw [List.map_cons, List.cons.injEq] at hps
      simp at hps
    · rw [List.map_cons, List.map_cons, List.cons.injEq, List.cons.injEq] at hps
      refine ⟨q :: p :: r, List.Perm.swap _ _ _, ?_⟩
      rw [List.map_cons, List.map_cons, hps.1, hps.2.1, hps.2.2]
  | trans _ _ ih1 ih2 =>
    intro ps hps
    obtain ⟨qs, a, b⟩ := ih1 ps hps
    obtain ⟨rs, c, d⟩ := ih2 qs b
    exact ⟨rs, c.trans a, d⟩
theorem go_complete (K base : ℕ) (all : List (ℕ × ℕ)) (its : List ℕ)
    (hperm : its.Perm (all.map Prod.fst))
    (hK : ∀ p ∈ all, p.2 ≤ K)
    (h1 : all.Pairwise (fun p r => p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0))
    (h2 : ∀ i, 1 ≤ i → i ≤ K → ∀ q,
      (∃ U : ℕ, (∀ r, U.testBit r = true →
          ∃ p, p ∈ all ∧ p.2 = i ∧ (fld p.1 1).testBit r = true) ∧
        (hull U).testBit q = true) →
      base.testBit q = true ∨
        ∃ p, p ∈ all ∧ 1 ≤ p.2 ∧ p.2 ≤ i ∧ (fld p.1 0).testBit q = true) :
    go K base its 0 0 0 = true := by
  obtain ⟨ps, hps, hmap⟩ := perm_map_lift Prod.fst hperm.symm all rfl
  rw [← hmap]
  have hsym : ∀ {p r : ℕ × ℕ}, (p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0) →
      (r.2 = p.2 → Nat.land (fld r.1 1) (fld p.1 1) = 0) := by
    intro p r h e
    have h' := h e.symm
    apply land_disj
    intro q ha hb
    exact land_zero_tb _ _ q h' hb ha
  apply go_inv K base (fun p => p ∈ all) h2 ps 0 0 0
  · exact fun p hp => hps.mem_iff.mp hp
  · exact fun p hp => hK p (hps.mem_iff.mp hp)
  · exact (hps.pairwise_iff hsym).mpr h1
  · intro r _ q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · intro j q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · intro j q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · exact fun p hp => Or.inl (hps.mem_iff.mpr hp)
theorem vs_eq (t t2 : ℕ) : ∀ l : List ℕ, vs t t2 (l.map rectW) =
    (l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
      (fun x => put (Nat.land (rectW x) full) 1 (priv t (rectW x))) := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    show cond (Nat.beq (Nat.land (priv t (rectW x)) t2) 0) (vs t t2 (l.map rectW))
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)) :: vs t t2 (l.map rectW)) = _
    rw [ih]
    cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
    · rw [List.filter_cons_of_pos (by rw [hb]; rfl)]
      rfl
    · rw [List.filter_cons_of_neg (by rw [hb]; exact Bool.noConfusion)]
      rfl
theorem fcov_tb (t t2 q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as,
    Nat.beq (Nat.land (priv t a) t2) 0 = true → a.testBit q = true →
    (fcov t t2 as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b as ih =>
    intro a ha hb hq
    show (cond (Nat.beq (Nat.land (priv t b) t2) 0) (Nat.lor b (fcov t t2 as))
      (fcov t t2 as)).testBit q = true
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [hb]
      show (Nat.lor a (fcov t t2 as)).testBit q = true
      rw [tb_lor, hq]
      rfl
    · have := ih a ha hb hq
      cases Nat.beq (Nat.land (priv t b) t2) 0
      · exact this
      · show (Nat.lor b (fcov t t2 as)).testBit q = true
        rw [tb_lor, this]
        exact Bool.or_true _
theorem item_tb1 (a h q : ℕ) (hh : (fld (put (Nat.land a full) 1 h) 1).testBit q = true) :
    h.testBit q = true := by
  rw [fld_tb, put_tb, tb_land, full_tb] at hh
  have e : 144 * 1 + q - 144 * 1 = q := by omega
  have e1 : decide (144 * 1 + q < 144) = false := decide_eq_false (by omega)
  rw [e, e1, Bool.and_false, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at hh
  exact hh.1.2
theorem item_tb0 (a h q : ℕ) (hq : q < 144) (ha : a.testBit q = true) :
    (fld (put (Nat.land a full) 1 h) 0).testBit q = true := by
  rw [fld_tb, put_tb, tb_land, full_tb]
  have e : 144 * 0 + q = q := by omega
  rw [e, ha, decide_eq_true hq]
  rfl
theorem beq0_false {n : ℕ} (h : Nat.beq n 0 = false) : n ≠ 0 := by
  intro e
  rw [e] at h
  exact Bool.noConfusion h
theorem classP3_of_lab (K t t2 : ℕ) (l : List ℕ) (c : ℕ → ℕ)
    (hle : ∀ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 → c x ≤ K)
    (hne : l.Pairwise (fun x y => Nat.land (priv t (rectW x)) t2 ≠ 0 →
      Nat.land (priv t (rectW y)) t2 ≠ 0 → c x = c y →
      Nat.land (priv t (rectW x)) (priv t (rectW y)) = 0))
    (hcov : ∀ i U : ℕ, 1 ≤ i → i ≤ K →
      (∀ r, U.testBit r = true → ∃ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 ∧ c x = i ∧
        (priv t (rectW x)).testBit r = true) →
      ∀ q, (hull U).testBit q = true → ∃ y ∈ l, (rectW y).testBit q = true ∧
        (Nat.land (priv t (rectW y)) t2 ≠ 0 → 1 ≤ c y ∧ c y ≤ i)) :
    classP3 K t t2 (l.map rectW) = true := by
  have hmem : ∀ p : ℕ × ℕ,
      p ∈ (l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
        (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) →
      ∃ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 ∧
        p = (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    refine ⟨x, hx1, ?_, rfl⟩
    apply beq0_false
    cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
    · rfl
    · rw [hb] at hx2
      exact Bool.noConfusion hx2
  unfold classP3
  apply go_complete K _
    ((l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
      (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)))
  · have e : ((l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
        (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x))).map Prod.fst =
        vs t t2 (l.map rectW) := by
      rw [vs_eq, List.map_map]
      rfl
    rw [e]
    cases Nat.blt 1 K
    · exact List.Perm.refl _
    · exact sortD_perm _ _
  · intro p hp
    obtain ⟨x, hx, hc, rfl⟩ := hmem p hp
    exact hle x hx hc
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ hne)
    intro x y hx hy hxy hc
    have hx' := hmem _ (List.mem_map_of_mem (f := fun x =>
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) hx)
    have hy' := hmem _ (List.mem_map_of_mem (f := fun x =>
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) hy)
    obtain ⟨x', _, hcx, ex⟩ := hx'
    obtain ⟨y', _, hcy, ey⟩ := hy'
    have ex1 := congrArg Prod.fst ex
    have ey1 := congrArg Prod.fst ey
    have ex2 := congrArg Prod.snd ex
    have ey2 := congrArg Prod.snd ey
    have hcx' : Nat.land (priv t (rectW x)) t2 ≠ 0 := by
      have hx2 := (List.mem_filter.mp hx).2
      apply beq0_false
      cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
      · rfl
      · rw [hb] at hx2
        exact Bool.noConfusion hx2
    have hcy' : Nat.land (priv t (rectW y)) t2 ≠ 0 := by
      have hy2 := (List.mem_filter.mp hy).2
      apply beq0_false
      cases hb : Nat.beq (Nat.land (priv t (rectW y)) t2) 0
      · rfl
      · rw [hb] at hy2
        exact Bool.noConfusion hy2
    have h0 := hxy hcx' hcy' hc
    apply land_disj
    intro q ha hb
    exact land_zero_tb _ _ q h0 (item_tb1 _ _ q ha) (item_tb1 _ _ q hb)
  · intro i hi1 hi2 q hq
    obtain ⟨U, hU, hUq⟩ := hq
    have hq144 : q < 144 := (hull_spec U q hUq).1
    obtain ⟨y, hy, hyq, hyc⟩ := hcov i U hi1 hi2 (by
      intro r hr
      obtain ⟨p, hp, hpi, hpr⟩ := hU r hr
      obtain ⟨x, hx, hc, rfl⟩ := hmem p hp
      exact ⟨x, hx, hc, hpi, item_tb1 _ _ r hpr⟩) q hUq
    cases hb : Nat.beq (Nat.land (priv t (rectW y)) t2) 0
    · right
      have hc := hyc (beq0_false hb)
      refine ⟨(put (Nat.land (rectW y) full) 1 (priv t (rectW y)), c y), ?_, hc.1, hc.2,
        item_tb0 _ _ q hq144 hyq⟩
      apply List.mem_map_of_mem
      apply List.mem_filter.mpr
      refine ⟨hy, ?_⟩
      rw [hb]
      rfl
    · left
      exact fcov_tb t t2 q _ (rectW y) (List.mem_map_of_mem hy) hb hyq
theorem classP_of_classLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ)
    (h : ClassLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true :=
  classP3_of_lab _ _ _ l c h.le h.ne h.cov
theorem classP_of_validLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true :=
  classP_of_classLab l k c (h.classLab hnd)
theorem classP'_of_validLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP' l k = true := by
  rw [classP'_eq]
  exact classP_of_validLab l k c hnd h
theorem reachMore {m : Bool} {S : Finset Nat} {k : Nat} (h : Reach m S k) : Reach m S (k+1) := by
  induction h using Reach.ind with
  | done k => exact Or.inl rfl
  | step D k u v w ka kb hu hv gate hd hb tail ih =>
    exact Or.inr ⟨u,v,w,ka,kb,hu,hv,gate,hd,hb,ih⟩
theorem reachPad {m : Bool} {S : Finset Nat} {k cap : Nat}
    (le : k ≤ cap) (h : Reach m S k) : Reach m S cap := by
  induction le with
  | refl => exact h
  | step _ ih => exact reachMore ih
def forceWord (w : Nat) (k : Nat → Bool) : Bool :=
  Nat.rec (k 0) (fun n _ => k (n + 1)) w
theorem forceWordEq (w : Nat) (k : Nat → Bool) : forceWord w k = k w := by
  cases w <;> rfl
def forceColumns (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun f => f [])
    (fun a _ next f => forceWord a (fun w => next (fun tail => f (w :: tail)))) ws) k
theorem forceColumnsEq (ws : List Nat) (k : List Nat → Bool) : forceColumns ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons a ws ih =>
    change forceWord a (fun w => forceColumns ws (fun tail => k (w :: tail))) = _
    rw [forceWordEq, ih]
def tryFast (K base a h : Nat) (cont : Nat → Nat → Nat → Bool)
    (us hs cs n : Nat) : Bool :=
  Nat.rec false (fun i more =>
    let j := K - i
    forceWord (fld us j) (fun old =>
      if Nat.beq (old &&& h) 0 then
        forceWord (hull (old ||| h)) (fun box =>
          forceWord (put hs j box) (fun boxes =>
            forceWord (put cs j a) (fun covered =>
              (chkA' base boxes covered K K 0 && cont (put us j h) boxes covered) || more)))
      else more)) n
theorem tryFastEq (K base a h : Nat) (cont : Nat → Nat → Nat → Bool)
    (us hs cs n : Nat) : tryFast K base a h cont us hs cs n = tryL' K base a h cont us hs cs n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    let j := K-i
    let old := fld us j
    let box := hull (old ||| h)
    let boxes := put hs j box
    let covered := put cs j a
    change forceWord old (fun prev => if Nat.beq (prev &&& h) 0 then
      forceWord (hull (prev ||| h)) (fun shape =>
        forceWord (put hs j shape) (fun saved =>
          forceWord covered (fun bank =>
            (chkA' base saved bank K K 0 && cont (put us j h) saved bank) ||
              tryFast K base a h cont us hs cs i))) else tryFast K base a h cont us hs cs i)
      = bor (band (Nat.beq (old &&& h) 0)
        (band (chkA' base boxes covered K K 0) (cont (put us j h) boxes covered)))
        (tryL' K base a h cont us hs cs i)
    simp only [forceWordEq, ih, bor_eq, band_eq]
    cases Nat.beq (old &&& h) 0 <;> rfl
def goFast (K base : Nat) (items : List Nat) : Nat → Nat → Nat → Bool :=
  List.rec (fun _ _ _ => true)
    (fun item rest run us hs cs =>
      forceWord (base ||| orA' rest) (fun cover =>
        tryFast K cover (fld item 0) (fld item 1) run us hs cs (K+1))) items
theorem goFastEq (K base : Nat) (items : List Nat) : goFast K base items = go' K base items := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    funext us hs cs
    change forceWord (base ||| orA' rest) (fun cover =>
      tryFast K cover (fld item 0) (fld item 1) (goFast K base rest) us hs cs (K+1)) =
      tryL' K (base ||| orA' rest) (fld item 0) (fld item 1) (go' K base rest) us hs cs (K+1)
    rw [forceWordEq, tryFastEq, ih]
def classQFast (K : Nat) (as : List Nat) : Bool :=
  forceWord (tw' as 0 0) fun t =>
    forceColumns (mapP' t as) fun ps =>
      forceWord (tw' ps 0 0) fun t2 =>
        forceColumns (vs' t t2 as) fun items =>
          forceWord (fcov' t t2 as) fun cover =>
            goFast K cover (cond (Nat.blt 1 K) (sortD' items items) items) 0 0 0
theorem classQFastEq (K : Nat) (as : List Nat) : classQFast K as = classQ K as := by
  simp only [classQFast, forceWordEq, forceColumnsEq, goFastEq, classQ]
  cases Nat.blt 1 K <;> rfl
def forceClass (ws : List Nat) (fuel : Nat) : Bool :=
  forceColumns (mapW' ws) (classQFast (fuel + 1 - ws.length))
theorem forceClassEq (ws : List Nat) (fuel : Nat) : forceClass ws fuel = classP' ws fuel := by
  simp only [forceClass, forceColumnsEq, classQFastEq, classP']
  rfl
noncomputable def packedClassTerm : {f : List Nat → Nat → Bool // f = forceClass} := by
  refine ⟨?f, ?proof⟩
  case proof =>
    delta forceClass classQFast forceColumns forceWord goFast tryFast chkA' fld put subM hull hullC rowsOf colsOf orS orSL rowM full
      band bor bnot vs' fcov' priv tw' mapP' mapW' rectW' rectRowMask rectRepeat rect' tb' orA' sortD' insD' degI'
    beta_reduce
    exact rfl
noncomputable def packedClass : List Nat → Nat → Bool := packedClassTerm.1
theorem packedClassEq : packedClass = classP' := by
  unfold packedClass
  rw [packedClassTerm.2]
  funext ws fuel
  exact forceClassEq ws fuel
def orFast (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ acc => rectW' w ||| acc) ws
theorem orFastEq (ws : List Nat) : orFast ws = orR ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change rectW' w ||| orFast ws = rectW w ||| orR ws
    rw [rectW'_eq, ih]
def fastRectColumn (ws : List Nat) : Bool :=
  forceColumns (mapW' ws) fun rs =>
    forceWord (tw' rs 0 0) fun twice => hullsOK' twice rs 0
theorem fastRectColumnEq (ws : List Nat) : fastRectColumn ws = rectOK1 ws := by
  simp only [fastRectColumn, forceColumnsEq, forceWordEq, mapW'_eq, hullsOK'_eq, tw'_eq, rectOK1, avOK1]
noncomputable def fastRectTerm : {f : List Nat → Bool // f = fastRectColumn} := by
  refine ⟨?algorithm, ?proof⟩
  case proof =>
    delta fastRectColumn forceColumns forceWord mapW' hullsOK' tw' priv hull hullC rowsOf colsOf orS orSL rowM full rectW'
      rect' tb' band bor bnot
    beta_reduce
    exact rfl
noncomputable def fastRect := fastRectTerm.1
theorem fastRectEq (ws : List Nat) : fastRect ws = rectOK1 ws :=
  congrFun fastRectTerm.2 ws |>.trans (fastRectColumnEq ws)
end PackedRect
def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def BitLinear (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]
theorem bitLinearOr {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩
theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem mixStepLinear (move : (List (Nat × Nat) × List (Nat × Nat))) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih
def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w
theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem bitLinearComp {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩
theorem mixMoveLinear (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)
theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Nat} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
def MonoAuto (target : Nat) (stock : List Nat) (map : Fin rows → Fin rows) : Prop :=
  Function.Surjective map ∧ relabel map target = target ∧
    stock.toFinset.image (relabel map) = stock.toFinset
theorem monoImage {map : Fin rows → Fin rows} {target : Nat} {stock : List Nat}
    (auto : MonoAuto target stock map) (stockMasked : ∀ w ∈ stock, Masked (fullMask rows) w)
    {k : Nat} {S : Finset Nat}
    (stateMasked : ∀ w ∈ S, Masked (fullMask rows) w)
    (run : MonoPlan false (fullMask rows) target stock k S) :
    MonoPlan false (fullMask rows) target stock k (S.image (relabel map)) := by
  let f := relabel map
  have inj {a b : Nat} (ha : Masked (fullMask rows) a) (hb : Masked (fullMask rows) b) :
      f a = f b → a = b := relabelInj map auto.1 ha hb
  have maskConst : Masked (fullMask rows) (fullMask rows) := by simp [Masked]
  have zeroConst : Masked (fullMask rows) 0 := by simp [Masked]
  have proper {w : Nat} (hm : Masked (fullMask rows) w) (hp : properWord (fullMask rows) w) :
      properWord (fullMask rows) (f w) := by
    refine ⟨fun h => hp.1 (inj hm zeroConst (h.trans (relabelZero map).symm)),
      fun h => hp.2 (inj hm maskConst (h.trans (relabelMask map).symm))⟩
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := run
    change (Finset.image f {target}) = {target} ∧ _
    rw [Finset.image_singleton, show f target = target from auto.2.1]
    exact ⟨rfl, hp⟩
  | succ k ih =>
    obtain ⟨U,a,b,op,rfl,pa,pb,ab,fresh,old,_,tail⟩ := run
    let v := binWord op a b
    have ma := stateMasked a (Finset.mem_insert_self ..)
    have mb := stateMasked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked (fullMask rows) v := by
      have av : ∀ w ∈ [a,b], Masked (fullMask rows) w := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl) <;> assumption
      apply maskedGate av
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have childMasked : ∀ w ∈ insert v U, Masked (fullMask rows) w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hU
      · exact mv
      · exact stateMasked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have mapV : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have freshMap : f v ∉ (insert a (insert b U)).image f := by
      intro hh
      obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp hh
      have eq := inj (stateMasked _ hw) mv hEq
      change v ∉ _ at fresh
      exact fresh (eq ▸ hw)
    have oldMap : f v ∉ stock := by
      intro hm
      have he : f v ∈ stock.toFinset.image f := by
        rw [auto.2.2]
        exact List.mem_toFinset.mpr hm
      obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp he
      have wm := List.mem_toFinset.mp hw
      have heq := inj (stockMasked _ wm) mv eq
      change v ∉ stock at old
      exact old (heq ▸ wm)
    have next := ih childMasked tail
    change MonoPlan false (fullMask rows) target stock (k+1) ((insert a (insert b U)).image f)
    refine ⟨U.image f,f a,f b,op,by simp only [Finset.image_insert],proper ma pa,proper mb pb,
      fun h => ab (inj ma mb h),?_,?_,by simp [DominanceRule],?_⟩
    · rwa [← mapV]
    · rwa [← mapV]
    · rw [Finset.image_insert] at next
      change MonoPlan false (fullMask rows) target stock k (insert (f v) (U.image f)) at next
      rw [mapV] at next
      exact next
def KWAuto (target : Nat) (stock : List Nat) (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) : Prop :=
  MonoAuto target stock move.2 ∧
    ∀ w, Masked (fullMask 24) w → mixMove move.1 w = relabel move.2 w
def imageWords (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove move.1 w) next) ws
theorem imageWordsSet (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (ws : List Nat)
    (agree : ∀ w ∈ ws, mixMove move.1 w = relabel move.2 w) :
    (imageWords move ws).toFinset = ws.toFinset.image (relabel move.2) := by
  induction ws with
  | nil => simp [imageWords]
  | cons w ws ih =>
    change (insertWord (mixMove move.1 w) (imageWords move ws)).toFinset = _
    rw [insertWordSet, ih (fun w h => agree w (List.mem_cons_of_mem _ h)),
      agree w (by simp), List.toFinset_cons, Finset.image_insert]
def kwMove (fuel : Nat) (ws : List Nat) (x y w : Nat) (keep : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel - 1, insertWord w (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)), [(w,x,y)])
theorem binaryTransition {mask fuel : Nat} {x y : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hf : fuel ≠ 0)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (p : properWord mask (binWord d x y)) :
    ∃ a b keep child, a < b ∧ b < ws.length ∧ keep < 4 ∧
      childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) = some child ∧
      ws.getD a 0 = x ∧ ws.getD b 0 = y ∧ child.2.1 = (kwMove fuel ws x y (binWord d x y) keep).2.1 ∧
      child.1 = fuel - 1 ∧ child.2.2.head?.map Prod.fst = some (binWord d x y) ∧ child.2.1.Nodup ∧ child.2.1.toFinset = insert (binWord d x y) U := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨a, b, keep, child, hab, hb, keepLt, ?_, ?_⟩
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) hf keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨hx, hy, by simp [child, kwMove, rest, v, bx, by'], rfl, rfl, insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), ?_⟩
    change (insertWord v rest).toFinset = insert v U
    rw [insertWordSet, keepPairSet nd xy he]
theorem monoPlanPacked {enabled : Bool} {stock : List Nat} {k : Nat} {S : Finset Nat}
    (h : MonoPlan enabled 16777215 4095 stock k S) :
    PackedRect.Reach false S k := by
  induction k generalizing S with
  | zero => exact h.1
  | succ k ih =>
    obtain ⟨U,a,b,op,eq,pa,pb,ab,fresh,old,rule,tail⟩ := h
    have allowed : ∀ d ∈ S, PackedRect.blk false (binWord op a b) d = false := by
      intro d hd
      apply Bool.eq_false_iff.mpr
      intro h
      have e : binWord op a b = d := by simpa [PackedRect.blk] using h
      exact fresh (e.symm ▸ hd)
    have ha : a ∈ S := by rw [eq]; simp
    have hb : b ∈ S := by rw [eq]; simp
    have opEq : binWord op a b = a &&& b ∨ binWord op a b = a ||| b := by
      cases op <;> simp [binWord]
    apply Or.inr
    refine ⟨a,b,binWord op a b,decide (a ∈ U),decide (b ∈ U),ha,hb,opEq,allowed,trivial,?_⟩
    rw [keepFilterEq ab eq]
    exact ih tail
theorem packedValidClass {enabled : Bool} {stock ws : List Nat} {k fuel : Nat}
    (nd : ws.Nodup) (cap : k ≤ fuel)
    (plan : MonoPlan enabled 16777215 4095 stock k ws.toFinset) :
    PackedRect.covR (PackedRect.orR ws) = true ∧
      (if ws.length == fuel + 1 then PackedRect.rectOK1 ws else PackedRect.classP' ws fuel) = true := by
  have packed := monoPlanPacked plan
  have grow : PackedRect.Reach false ws.toFinset fuel := by
    exact PackedRect.reachPad cap packed
  have cover : PackedRect.covR (PackedRect.orR ws) = true := by
    cases h : PackedRect.covR (PackedRect.orR ws)
    · exact False.elim (PackedRect.cover_sound h grow)
    · rfl
  refine ⟨cover, ?_⟩
  by_cases hlen : ws.length = fuel + 1
  · simp [hlen, PackedRect.rectOK1_sound nd hlen grow]
  · obtain ⟨c, hc⟩ := PackedRect.reach_validLab nd grow
    simp [hlen, PackedRect.classP'_of_validLab _ _ c nd hc]
def MonoViable (enabled : Bool) (mask target : Nat) (stock : List Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ (∀ w ∈ state.2.1, Masked mask w) ∧
    ∃ k, k ≤ state.1 ∧ MonoPlan enabled mask target stock k state.2.1.toFinset
def monoBlocked (dom : Bool) (mask target : Nat) (stock : List Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match child.2.2.head? with
  | none => true
  | some (w, _, _) =>
    stock.contains w || (dom && (dominanceB mask target 0 w || dominanceB mask target mask w ||
      (state.2.1 ++ stock).any (fun d => dominanceB mask target d w)))
theorem monoBlockedClear {dom : Bool} {stock : List Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    {w : Nat} (value : child.2.2.head?.map Prod.fst = some w) (fresh : w ∉ stock)
    (rule : DominanceRule dom mask target stock state.2.1.toFinset w) :
    monoBlocked dom mask target stock state child = false := by
  cases eq : child.2.2.head? with
  | none => simp [eq] at value
  | some recipe =>
    unfold monoBlocked
    rw [eq]
    obtain ⟨v,a,b⟩ := recipe
    have ev : v = w := by simpa [eq] using value
    subst v
    have absent : stock.contains w = false := by simpa using fresh
    change (stock.contains w || _) = false
    rw [absent, Bool.false_or]
    cases enabled : dom
    · rfl
    have zero : dominanceB mask target 0 w = false :=
      Bool.eq_false_iff.mpr (fun h => rule enabled _ (Or.inr (Or.inl rfl)) (dominanceB_spec.mp h))
    have one : dominanceB mask target mask w = false :=
      Bool.eq_false_iff.mpr (fun h => rule enabled _ (Or.inr (Or.inr (Or.inl rfl))) (dominanceB_spec.mp h))
    have bank : (state.2.1 ++ stock).any (fun d => dominanceB mask target d w) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨d, hd, dc⟩ := List.any_eq_true.mp h
      rcases List.mem_append.mp hd with hl | hs
      · exact rule enabled d (Or.inl (List.mem_toFinset.mpr hl)) (dominanceB_spec.mp dc)
      · exact rule enabled d (Or.inr (Or.inr (Or.inr hs))) (dominanceB_spec.mp dc)
    simp [enabled, zero, one, bank]
theorem monoProgress {dom : Bool} {stock : List Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : MonoViable dom mask target stock state) :
    target ∈ state.2.1 ∨ ∃ a b op keep child, a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4 ∧
      childState mask (gateToken a b op keep) state = some child ∧
      monoBlocked dom mask target stock state child = false ∧
      let x := state.2.1.getD a 0
      let y := state.2.1.getD b 0
      let w := if op == 0 then x &&& y else x ||| y
      properWord mask w ∧ w ∉ state.2.1 ∧ w ∉ stock ∧
      child.2.1 = (kwMove state.1 state.2.1 x y w keep).2.1 ∧
      child.1 = state.1 - 1 ∧ MonoViable dom mask target stock child := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨nd, masked, k, cap, plan⟩ := h
  cases k with
  | zero =>
    exact Or.inl (List.mem_toFinset.mp (by rw [plan.1]; simp))
  | succ k =>
    right
    obtain ⟨U,x,y,d,he,px,py,xy,fresh,old,rule,tail⟩ := plan
    have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
    have ne : ws.idxOf x ≠ ws.idxOf y := by
      intro h
      apply xy
      rw [← getWord xm, h, getWord ym]
    have advance {x y : Nat} (eq : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
        (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ ws.toFinset)
        (old : binWord d x y ∉ stock) (rule : DominanceRule dom mask target stock ws.toFinset (binWord d x y))
        (tail : MonoPlan dom mask target stock k (insert (binWord d x y) U)) :
        ∃ a b op keep child, a < b ∧ b < ws.length ∧ op < 2 ∧ keep < 4 ∧
          childState mask (gateToken a b op keep) (fuel, ws, history) = some child ∧
          monoBlocked dom mask target stock (fuel, ws, history) child = false ∧
          let left := ws.getD a 0
          let right := ws.getD b 0
          let w := if op == 0 then left &&& right else left ||| right
          properWord mask w ∧ w ∉ ws ∧ w ∉ stock ∧
          child.2.1 = (kwMove fuel ws left right w keep).2.1 ∧
          child.1 = fuel - 1 ∧ MonoViable dom mask target stock child := by
      have pf := liveWordProper (monoPlanLive tail) _ (Finset.mem_insert_self ..)
      have hf : fuel ≠ 0 := by change k + 1 ≤ fuel at cap; omega
      obtain ⟨a,b,keep,child,hab,hb,hk,eval,hx,hy,words,budget,val,nodup,childSet⟩ :=
        binaryTransition (fuel := fuel) (history := history) nd width hf eq xy ordered (by simpa only [← eq] using fresh) pf
      refine ⟨a,b,if d then 1 else 0,keep,child,hab,hb,by cases d <;> decide,hk,eval,
        monoBlockedClear val old rule,?_,?_,?_,?_,budget,nodup,?_,k,?_,?_⟩
      · simp only [hx,hy]; cases d <;> exact pf
      · simp only [hx,hy,← List.mem_toFinset]; cases d <;> exact fresh
      · simp only [hx,hy]; cases d <;> exact old
      · simp only [hx,hy]; cases d <;> exact words
      · intro w hw
        have hm := List.mem_toFinset.mpr hw
        rw [childSet] at hm
        rcases Finset.mem_insert.mp hm with rfl | hU
        · have av : ∀ w ∈ ws, Masked mask w := masked
          apply maskedGate av
          have hx : x ∈ ws := by rw [← List.mem_toFinset,eq]; simp
          have hy : y ∈ ws := by rw [← List.mem_toFinset,eq]; simp
          exact Or.inr ⟨x,y,Or.inr (Or.inr hx),Or.inr (Or.inr hy),by cases d <;> simp [binWord]⟩
        · apply masked
          rw [← List.mem_toFinset, eq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU)
      · rw [budget]
        change k + 1 ≤ fuel at cap
        omega
      · rwa [childSet]
    by_cases order : ws.idxOf x < ws.idxOf y
    · exact advance he xy order fresh old rule tail
    · apply advance (x := y) (y := x)
      · rw [he, Finset.insert_comm]
      · exact xy.symm
      · omega
      · simpa only [binWord_comm d y x] using fresh
      · simpa only [binWord_comm d y x] using old
      · simpa only [binWord_comm d y x] using rule
      · simpa only [binWord_comm d y x] using tail
def kwTableSize (table : (Nat × Nat × (Nat → List Nat))) : Nat := table.1
def unpackKW (dictionary fieldBits width word : Nat) : List Nat :=
  (Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun i next data =>
      let slot := unpack data fieldBits i
      if slot == 0 then [] else unpack dictionary 24 (slot-1) :: next data) width) word
def packKW (width : Nat) (ws : List Nat) : Nat :=
  let packed := (List.rec (motive := fun _ => Nat → Nat) id
    (fun w _ next acc => next ((acc <<< 24) ||| w)) ws) 0
  packed <<< (24 * (width - ws.length))
def kwLookup (table : (Nat × Nat × (Nat → List Nat))) (i : Nat) : Option (List Nat) :=
  if i < kwTableSize table then some (table.2.2 i) else none
theorem kwLookupInside {table : (Nat × Nat × (Nat → List Nat))} {i : Nat} {ws : List Nat}
    (lookup : kwLookup table i = some ws) : i < kwTableSize table := by
  by_contra! h
  simp [kwLookup, Nat.not_lt.mpr h] at lookup
def kwWordsEq (a b : List Nat) : Bool :=
  (List.rec (motive := fun _ => List Nat → Bool)
    (fun ys => List.rec true (fun _ _ _ => false) ys)
    (fun x _ next ys => List.rec false (fun y tail _ => Nat.beq x y && next tail) ys) a) b
theorem kwWordsEqSpec {a b : List Nat} (h : kwWordsEq a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [kwWordsEq]
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      change (Nat.beq x y && kwWordsEq xs ys) = true at h
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      rw [Nat.beq_eq.mp head, ih tail]
def kwSearch (entries : (Nat × Nat × (Nat → List Nat))) (key : List Nat) (limit lo hi : Nat) : Bool :=
  let packed := packKW entries.2.1 key
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let stored := packKW entries.2.1 (entries.2.2 mid)
        if Nat.beq packed stored then
          match kwLookup entries mid with
          | none => false
          | some ws => kwWordsEq key ws
        else if Nat.blt packed stored then next lo mid else next (mid + 1) hi
      else false) limit) lo hi
def kwFind (entries : (Nat × Nat × (Nat → List Nat))) (key : List Nat) : Bool :=
  kwSearch entries key (entries.1.log2 + 2) 0 entries.1
theorem kwSearchSpec {entries : (Nat × Nat × (Nat → List Nat))} {key : List Nat} {limit lo hi : Nat}
    (ok : kwSearch entries key limit lo hi = true) : ∃ i : Nat, kwLookup entries i = some key := by
  induction limit generalizing lo hi with
  | zero => contradiction
  | succ limit ih =>
    let mid := (lo + hi) / 2
    let stored := packKW entries.2.1 (entries.2.2 mid)
    let packed := packKW entries.2.1 key
    change (if Nat.blt lo hi then
        if Nat.beq packed stored then
          match kwLookup entries mid with
          | none => false
          | some ws => kwWordsEq key ws
        else if Nat.blt packed stored then kwSearch entries key limit lo mid
          else kwSearch entries key limit (mid + 1) hi
      else false) = true at ok
    split at ok
    · split at ok
      · split at ok
        · contradiction
        next ws entry =>
          have eq : key = ws := kwWordsEqSpec ok
          exact ⟨mid, by rwa [eq]⟩
      · split at ok <;> exact ih ok
    · contradiction
theorem kwFindSpec {entries : (Nat × Nat × (Nat → List Nat))} {key : List Nat} (ok : kwFind entries key = true) :
    ∃ i : Nat, kwLookup entries i = some key := kwSearchSpec ok
def kwReferences (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (entries memo : (Nat × Nat × (Nat → List Nat))) (ws : List Nat) : Bool :=
  (kwFind entries ws || kwFind memo ws) ||
    maps.any (fun f => let image := imageWords f ws; kwFind entries image || kwFind memo image)
def kwHintFind (packed budget lo hi token : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ next first endAt =>
      if Nat.blt first endAt then
        let mid := (first + endAt) / 2
        let entry := (packed >>> (34 * mid)) &&& ((1 <<< 34) - 1)
        let code := entry >>> 18
        if Nat.beq code token then entry &&& ((1 <<< 18) - 1)
        else if Nat.blt token code then next first mid else next (mid + 1) endAt
      else 0) budget) lo hi
def kwHintLookup (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (entries memo : (Nat × Nat × (Nat → List Nat)))
    (ws : List Nat) (hint : Nat) : Bool :=
  if hint == 0 then false
  else
    let code := hint - 1
    let table := if (code / 16) % 2 == 0 then entries else memo
    match kwLookup table (code / 32) with
    | none => false
    | some stored =>
      let transform := code % 16
      if transform == 0 then kwWordsEq ws stored
      else
        match maps[transform - 1]? with
        | none => false
        | some f => kwWordsEq (imageWords f ws) stored
theorem kwHintSpec {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))} {entries memo : (Nat × Nat × (Nat → List Nat))}
    {ws : List Nat} {hint : Nat} (ok : kwHintLookup maps entries memo ws hint = true) :
    ∃ key i, (kwLookup entries i = some key ∨ kwLookup memo i = some key) ∧
      (key = ws ∨ ∃ f ∈ maps, key = imageWords f ws) := by
  unfold kwHintLookup at ok
  split at ok
  · contradiction
  next good =>
    let index := (hint - 1) / 32
    let table := if (hint - 1) / 16 % 2 == 0 then entries else memo
    change (match kwLookup table index with
      | none => false
      | some stored =>
        if (hint - 1) % 16 == 0 then kwWordsEq ws stored
        else match maps[(hint - 1) % 16 - 1]? with
             | none => false
             | some f => kwWordsEq (imageWords f ws) stored) = true at ok
    split at ok
    · contradiction
    next stored found =>
      have member : kwLookup entries index = some stored ∨ kwLookup memo index = some stored := by
        unfold table at found
        split at found
        · exact Or.inl found
        · exact Or.inr found
      refine ⟨stored,index,member,?_⟩
      split at ok
      · exact Or.inl (kwWordsEqSpec ok).symm
      · split at ok
        · contradiction
        next f hf =>
          exact Or.inr ⟨f,List.mem_of_getElem? hf,(kwWordsEqSpec ok).symm⟩
def kwReferenceCheck (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (entries memo : (Nat × Nat × (Nat → List Nat)))
    (ws : List Nat) (hint : Option Nat) : Bool :=
  match hint with
  | none => kwReferences maps entries memo ws
  | some code => kwHintLookup maps entries memo ws code
theorem kwReferenceSpec {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))} {entries memo : (Nat × Nat × (Nat → List Nat))}
    {ws : List Nat} {hint : Option Nat}
    (ok : kwReferenceCheck maps entries memo ws hint = true) :
    ∃ key i, (kwLookup entries i = some key ∨ kwLookup memo i = some key) ∧
      (key = ws ∨ ∃ f ∈ maps, key = imageWords f ws) := by
  cases hint with
  | some code => exact kwHintSpec ok
  | none =>
    have ref {key : List Nat} (lookup : (kwFind entries key || kwFind memo key) = true) :
        ∃ i, kwLookup entries i = some key ∨ kwLookup memo i = some key := by
      rcases Bool.or_eq_true_iff.mp lookup with he | hm
      · obtain ⟨i,hi⟩ := kwFindSpec he; exact ⟨i,Or.inl hi⟩
      · obtain ⟨i,hi⟩ := kwFindSpec hm; exact ⟨i,Or.inr hi⟩
    rcases Bool.or_eq_true_iff.mp ok with base | image
    · obtain ⟨i,hi⟩ := ref base
      exact ⟨ws,i,hi,Or.inl rfl⟩
    · obtain ⟨f,hf,hm⟩ := List.any_eq_true.mp image
      obtain ⟨i,hi⟩ := ref hm
      exact ⟨_,i,hi,Or.inr ⟨f,hf,rfl⟩⟩
noncomputable def kwColor (fuel : Nat) (ws : List Nat) : Bool :=
  if ws.length == fuel + 1 then PackedRect.fastRect ws else PackedRect.packedClass ws fuel
noncomputable def kwPruned (fuel : Nat) (ws : List Nat) : Bool :=
  ws.length > fuel + 1 || !kwColor fuel ws || !PackedRect.covR (PackedRect.orFast ws)
noncomputable def kwClosed (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (entries memo : (Nat × Nat × (Nat → List Nat))) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (hint : Option Nat := none) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 || !PackedRect.covR (PackedRect.orFast ws) ||
    (!ws.contains 4095 && (fuel == 0 || kwReferenceCheck maps entries memo ws hint || !kwColor fuel ws))
def kwSortedAfter (previous : Nat) (ws : List Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w _ next prior => Nat.blt prior w && next w) ws) previous
theorem kwSortedSpec {previous : Nat} {ws : List Nat} (valid : kwSortedAfter previous ws = true) :
    (previous :: ws).Pairwise (· < ·) := by
  induction ws generalizing previous with
  | nil => simp
  | cons w tail ih =>
    change (Nat.blt previous w && kwSortedAfter w tail) = true at valid
    obtain ⟨less, sorted⟩ := Bool.and_eq_true_iff.mp valid
    exact List.Pairwise.cons_cons_of_trans (Nat.blt_eq.mp less) (ih sorted)
def kwStateValid (ws : List Nat) : Bool :=
  kwSortedAfter 0 ws && (ws.all fun w => w &&& 16777215 == w)
theorem kwStateValidSpec {ws : List Nat} (valid : kwStateValid ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked 16777215 w := by
  simp only [kwStateValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Masked] at valid
  refine ⟨?_, valid.2⟩
  exact (List.pairwise_cons.mp (kwSortedSpec valid.1)).2.imp (fun h => Nat.ne_of_lt h)
noncomputable def kwAfterCover (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  ws.length > fuel + 1 ||
    (!ws.contains 4095 && (fuel == 0 || kwReferenceCheck maps next memo ws (some hint) || !kwColor fuel ws))
def kwCoverRest (ws : List Nat) (x y : Nat) : Nat :=
  List.rec 0 (fun w _ next => if w == x || w == y then next else PackedRect.rectW' w ||| next) ws
def kwCoverAdd (rest x y out : Nat) (keep : Nat) : Nat :=
  let left := if keep.testBit 0 then PackedRect.rectW' x else 0
  let right := if keep.testBit 1 then PackedRect.rectW' y else 0
  (rest ||| PackedRect.rectW' out) ||| (left ||| right)
def kwForceWord (word : Nat) (cont : Nat → Bool) : Bool :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem kwForceWordEq (word : Nat) (cont : Nat → Bool) :
    kwForceWord word cont = cont word := by cases word <;> rfl
def kwForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => kwForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem kwForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    kwForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change kwForceWord w (fun v => kwForceWords ws (fun rest => cont (v :: rest))) = _
    rw [kwForceWordEq, ih]
def kwRetainedCount (size keep : Nat) : Nat :=
  (size + 1 - (if keep.testBit 0 then 0 else 1)) - (if keep.testBit 1 then 0 else 1)
def kwCachedRest (ws cols : List Nat) (x y : Nat) : Nat :=
  (List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun w _ more cs => List.rec 0 (fun c tail _ =>
      if Nat.beq w x || Nat.beq w y then more tail else Nat.lor c (more tail)) cs) ws) cols
theorem kwCachedRestEq (ws : List Nat) (x y : Nat) :
    kwCachedRest ws (PackedRect.mapW' ws) x y = kwCoverRest ws x y := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (if Nat.beq w x || Nat.beq w y then kwCachedRest ws (PackedRect.mapW' ws) x y
      else PackedRect.rectW' w ||| kwCachedRest ws (PackedRect.mapW' ws) x y) = _
    rw [ih]
    rfl
def kwCachedAdd (rest x y out : Nat) (keep : Nat) : Nat :=
  (rest ||| out) ||| ((if keep.testBit 0 then x else 0) ||| (if keep.testBit 1 then y else 0))
theorem kwCachedAddEq {ws : List Nat} {a b : Nat} (ha : a < ws.length) (hb : b < ws.length)
    (rest out keep : Nat) :
    kwCachedAdd rest ((PackedRect.mapW' ws).getD a 0) ((PackedRect.mapW' ws).getD b 0)
      (PackedRect.rectW' out) keep = kwCoverAdd rest (ws.getD a 0) (ws.getD b 0) out keep := by
  rw [PackedRect.mapW'_eq]
  simp only [kwCachedAdd, kwCoverAdd, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.map_some,
    Option.getD_some, PackedRect.rectW'_eq]
def kwScanWords (check : Nat → Nat → Bool) (ws : List Nat) (start : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w _ rest i => check i w && rest (i+1)) ws) start
theorem kwScanAt {check : Nat → Nat → Bool} {ws : List Nat} {start i : Nat}
    (ok : kwScanWords check ws start = true) (inside : i < ws.length) :
    check (start+i) (ws.getD i 0) = true := by
  induction ws generalizing start i with
  | nil => simp at inside
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => exact head
    | succ i =>
      have e : start+i.succ = (start+1)+i := by omega
      rw [e]
      exact ih tail (by simpa using inside)
def kwScanPairs (check : Nat → Nat → Nat → Nat → Bool) (ws : List Nat) (start : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w tail rest i => kwScanWords (check i w) tail (i+1) && rest (i+1)) ws) start
theorem kwScanPairAt {check : Nat → Nat → Nat → Nat → Bool} {ws : List Nat} {start a b : Nat}
    (ok : kwScanPairs check ws start = true) (lt : a < b) (inside : b < ws.length) :
    check (start+a) (ws.getD a 0) (start+b) (ws.getD b 0) = true := by
  induction ws generalizing start a b with
  | nil => simp at inside
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases b with
    | zero => omega
    | succ b =>
      have eb : start+b.succ = (start+1)+b := by omega
      rw [eb]
      cases a with
      | zero => exact kwScanAt head (by simpa using inside)
      | succ a =>
        have ea : start+a.succ = (start+1)+a := by omega
        rw [ea]
        exact ih tail (by omega) (by simpa using inside)
noncomputable def kwCheckState (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (hints : Nat → Nat) : Bool :=
  let n := ws.length
  kwStateValid ws && (n ≤ 64) && !ws.contains 4095 &&
    kwForceWords (PackedRect.mapW' ws) (fun columns =>
      kwScanPairs (fun a x b y =>
          kwForceWord (kwCachedRest ws columns x y) (fun rest =>
            treeBlock 0 2 (fun op =>
              let z := if op == 0 then x &&& y else x ||| y
              (z == 0 || z == 16777215 || stock.contains z || ws.contains z) ||
                kwForceWord (PackedRect.rectW' z) (fun out =>
                  treeBlock 0 4 (fun keep =>
                    (kwRetainedCount n keep > (fuel-1)+1) ||
                    !PackedRect.covR (kwCachedAdd rest (columns.getD a 0) (columns.getD b 0) out keep) ||
                    kwForceWords (kwMove fuel ws x y z keep).2.1
                      (fun child => kwAfterCover maps next memo (fuel-1) child (hints (gateToken a b op keep)))))))) ws 0)
noncomputable def kwFastStateTerm :
    {f : Bool → List Nat → List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) → (Nat × Nat × (Nat → List Nat)) → (Nat × Nat × (Nat → List Nat)) →
      Nat → List Nat → (Nat → Nat) → Bool // f = kwCheckState} := by
  refine ⟨?algorithm, ?proof⟩
  case proof =>
    delta kwCheckState treeBlock kwScanPairs kwScanWords kwCachedRest kwCachedAdd PackedRect.mapW' PackedRect.rectW' PackedRect.rectRowMask PackedRect.rectRepeat kwAfterCover kwReferenceCheck kwHintLookup
      kwMove keepWord insertWord kwWordsEq imageWords mixMove mixStep kwForceWords kwForceWord kwColor kwLookup kwTableSize packKW unpackKW
    beta_reduce
    exact rfl
noncomputable def kwFastState := kwFastStateTerm.1
theorem kwFastStateEq : kwFastState = kwCheckState := kwFastStateTerm.2
noncomputable def kwCheckNodeIn (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (here next memo : (Nat × Nat × (Nat → List Nat))) (hints : Nat → Nat → Nat) (fuel i : Nat) : Bool :=
  match kwLookup here i with
  | none => false
  | some ws => kwForceWords ws (fun known => kwFastState dom stock maps next memo fuel known (hints i))
noncomputable def kwCheckNode (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))) (hints : (Nat → Nat → Nat → Nat)) (fuel i : Nat) : Bool :=
  kwCheckNodeIn dom stock maps (levels fuel) (levels (fuel-1)) (memo (fuel-1)) (hints fuel) fuel i
noncomputable def kwCheckRoots (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (entries memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) fun token =>
    kwClosed maps entries memo (rootState stock fuel token)
theorem kwLocal {stock ws : List Nat} {k fuel : Nat}
    (nd : ws.Nodup) (cap : k ≤ fuel)
    (plan : MonoPlan false 16777215 4095 stock k ws.toFinset) :
    ¬ ws.length > fuel + 1 ∧ PackedRect.covR (PackedRect.orFast ws) = true ∧ kwColor fuel ws = true := by
  obtain ⟨cover, coloring⟩ := packedValidClass nd cap plan
  have card := (liveWordSize (monoPlanLive plan)).2
  rw [List.toFinset_card_of_nodup nd] at card
  exact ⟨by omega, by simpa only [PackedRect.orFastEq] using cover,
    by simpa only [kwColor, PackedRect.fastRectEq, PackedRect.packedClassEq] using coloring⟩
noncomputable def kwCheckMemoIn (table : (Nat × Nat × (Nat → List Nat))) (fuel i : Nat) : Bool :=
  match kwLookup table i with
  | none => false
  | some ws => kwForceWords ws (fun known => kwStateValid known && kwPruned fuel known)
noncomputable def kwCheckMemo (memo : (Nat → (Nat × Nat × (Nat → List Nat)))) (fuel i : Nat) : Bool :=
  kwCheckMemoIn (memo fuel) fuel i
theorem kwMemoSound {stock : List Nat} {memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {fuel : Nat}
    (certified : treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    ∀ (i : Nat) (ws : List Nat), kwLookup (memo fuel) i = some ws → ∀ k ≤ fuel,
      ¬ MonoPlan false 16777215 4095 stock k ws.toFinset := by
  intro i ws hm k cap plan
  have inside := kwLookupInside hm
  have checked := treeBlock_at certified (Nat.zero_le i) (by simpa using inside)
  simp only [kwCheckMemo, kwCheckMemoIn, hm, kwForceWordsEq, Bool.and_eq_true] at checked
  have ⟨card, cover, color⟩ := kwLocal (kwStateValidSpec checked.1).1 cap plan
  simp [kwPruned, card, cover, color] at checked
theorem kwClosedSound {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    (autos : ∀ f ∈ maps, KWAuto 4095 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 16777215 w)
    {entries memo : (Nat × Nat × (Nat → List Nat))} {state : (Nat × List Nat × List (Nat × Nat × Nat))} {hint : Option Nat}
    (refutes : ∀ (i : Nat) (ws : List Nat), kwLookup entries i = some ws → ∀ k ≤ state.1,
      ¬ MonoPlan false 16777215 4095 stock k ws.toFinset)
    (refuteMemo : ∀ (i : Nat) (ws : List Nat), kwLookup memo i = some ws → ∀ k ≤ state.1,
      ¬ MonoPlan false 16777215 4095 stock k ws.toFinset)
    (closed : kwClosed maps entries memo state hint = true)
    (viable : MonoViable false 16777215 4095 stock state) : False := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨nd, masked, k, cap, plan⟩ := viable
  change k ≤ fuel at cap
  obtain ⟨card, cover, color⟩ := kwLocal nd cap plan
  simp only [kwClosed, card, decide_false, cover, color, Bool.not_true, Bool.false_or,
    Bool.or_false, Bool.and_eq_true] at closed
  rcases Bool.or_eq_true_iff.mp closed.2 with hz | refs
  · have h0 : k = 0 := by rw [beq_iff_eq] at hz; omega
    subst k
    have mem : 4095 ∈ ws.toFinset := by rw [plan.1]; simp
    have absent : 4095 ∉ ws := by simpa using closed.1
    exact absent (List.mem_toFinset.mp mem)
  · obtain ⟨key,i,lookup,equiv⟩ := kwReferenceSpec refs
    have possible : MonoPlan false 16777215 4095 stock k key.toFinset := by
      rcases equiv with rfl | ⟨f,hf,rfl⟩
      · exact plan
      · rw [imageWordsSet f ws (fun w hw => (autos f hf).2 w (masked w hw))]
        exact monoImage (autos f hf).1 stockMasked (fun w hw => masked w (List.mem_toFinset.mp hw)) plan
    rcases lookup with hi | hi
    · exact refutes i key hi k cap possible
    · exact refuteMemo i key hi k cap possible
theorem kwUnionBit (ws : List Nat) (i : Nat) :
    (PackedRect.orFast ws).testBit i = true ↔ ∃ w ∈ ws, (PackedRect.rectW' w).testBit i = true := by
  induction ws with
  | nil => simp [PackedRect.orFast]
  | cons w ws ih =>
    change (PackedRect.rectW' w ||| PackedRect.orFast ws).testBit i = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨v,hv,ht⟩)
      · exact ⟨w, Or.inl rfl, h⟩
      · exact ⟨v, Or.inr hv, ht⟩
    · rintro ⟨v,rfl | hv, ht⟩
      · exact Or.inl ht
      · exact Or.inr ⟨v,hv,ht⟩
theorem kwRestBit (ws : List Nat) (x y : Nat) (i : Nat) :
    (kwCoverRest ws x y).testBit i = true ↔
      ∃ w ∈ ws, w ≠ x ∧ w ≠ y ∧ (PackedRect.rectW' w).testBit i = true := by
  induction ws with
  | nil => simp [kwCoverRest]
  | cons w ws ih =>
    change (if w == x || w == y then kwCoverRest ws x y
        else PackedRect.rectW' w ||| kwCoverRest ws x y).testBit i = true ↔ _
    by_cases hx : w = x <;> by_cases hy : w = y <;>
      simp only [hx, hy, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true, or_true, true_or,
        or_false, false_or, ↓reduceIte, Nat.testBit_or, ih, List.mem_cons]
    all_goals grind
theorem kwCoverChild {ws : List Nat} {x y w : Nat} {keep fuel : Nat}
    (nd : ws.Nodup) (xy : x ≠ y) (hx : x ∈ ws) (hy : y ∈ ws) :
    kwCoverAdd (kwCoverRest ws x y) x y w keep =
      PackedRect.orFast (kwMove fuel ws x y w keep).2.1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  unfold kwMove
  simp only [kwCoverAdd, kwUnionBit, insertWordMem, Bool.or_eq_true, Nat.testBit_or, kwRestBit]
  cases left : keep.testBit 0 <;> cases right : keep.testBit 1 <;>
    simp only [left, right, keepWord, Bool.false_eq_true, ite_true, ite_false, Nat.zero_testBit,
      or_false, false_or, nd.mem_erase_iff, (nd.erase x).mem_erase_iff] <;> grind
theorem insertWordLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (if w ≤ x then w :: x :: xs else x :: insertWord w xs).length = _
    split <;> simp [ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem kwChildLength {ws : List Nat} {x y w : Nat} {keep fuel : Nat}
    (xy : x ≠ y) (hx : x ∈ ws) (hy : y ∈ ws) :
    kwRetainedCount ws.length keep = (kwMove fuel ws x y w keep).2.1.length := by
  have hy' : y ∈ ws.erase x := (List.mem_erase_of_ne xy.symm).mpr hy
  have lb : 0 < (ws.erase x).length := List.length_pos_of_mem hy'
  rw [List.length_erase_of_mem hx] at lb
  change (ws.length + 1 - (if keep.testBit 0 then 0 else 1)) -
    (if keep.testBit 1 then 0 else 1) =
      (insertWord w (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws))).length
  simp only [insertWordLength]
  cases left : keep.testBit 0 <;> cases right : keep.testBit 1 <;>
    simp only [left, right, Bool.false_eq_true, ite_true, ite_false, keepWord,
      List.length_erase_of_mem hx, List.length_erase_of_mem hy, List.length_erase_of_mem hy',
      Nat.sub_zero] <;> omega
theorem kwChildFrontier {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    {next memo : (Nat × Nat × (Nat → List Nat))} {hints : Nat → Nat} {fuel a b op keep : Nat} {ws : List Nat} {child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (checked : kwCheckState false stock maps next memo fuel ws hints = true)
    (ab : a < b) (hb : b < ws.length) (hop : op < 2) (hk : keep < 4)
    (out : Nat) (outEq : out = if op == 0 then ws.getD a 0 &&& ws.getD b 0 else ws.getD a 0 ||| ws.getD b 0)
    (proper : properWord 16777215 out) (fresh : out ∉ ws) (new : out ∉ stock)
    (childFuel : child.1 = fuel - 1)
    (childWords : child.2.1 = (kwMove fuel ws (ws.getD a 0) (ws.getD b 0) out keep).2.1) :
    kwClosed maps next memo child (some (hints (gateToken a b op keep))) = true := by
  simp only [kwCheckState, kwForceWordsEq, Bool.and_eq_true, decide_eq_true_eq] at checked
  have nd := (kwStateValidSpec checked.1.1.1).1
  have pair := kwScanPairAt checked.2 ab hb
  have hv := pair
  simp only [Nat.zero_add] at hv
  rw [kwForceWordEq] at hv
  have opv := treeBlock_at hv (i := op) (Nat.zero_le _) (by omega)
  let x := ws.getD a 0
  let y := ws.getD b 0
  have hx : x ∈ ws := by
    simpa [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a < ws.length by omega)]
      using List.getElem_mem (l := ws) (show a < ws.length by omega)
  have hy : y ∈ ws := by
    simpa [y, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb] using List.getElem_mem (l := ws) hb
  have xy : x ≠ y := by
    intro e
    simp [x,y,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,List.getElem?_eq_getElem (show a < ws.length by omega)] at e
    exact (Nat.ne_of_lt ab) (nd.getElem_inj_iff.mp e)
  rw [← outEq, kwForceWordEq] at opv
  have ok := treeBlock_at (by
    simpa [proper.1, proper.2, fresh, new] using opv) (i := keep) (Nat.zero_le _) (by simpa using hk)
  have addEq (rest w keep : Nat) := kwCachedAddEq (Nat.lt_trans ab hb) hb rest w keep
  simp only [List.getD_eq_getElem?_getD] at addEq
  rw [kwCachedRestEq, addEq] at ok
  change (decide (kwRetainedCount ws.length keep > (fuel-1)+1) ||
    !PackedRect.covR (kwCoverAdd (kwCoverRest ws x y) x y out keep) ||
    kwAfterCover maps next memo (fuel-1) (kwMove fuel ws x y out keep).2.1
      (hints (gateToken a b op keep))) = true at ok
  rw [kwChildLength (w := out) (fuel := fuel) xy hx hy,
    kwCoverChild (fuel := fuel) nd xy hx hy, ← childWords] at ok
  rcases Bool.or_eq_true_iff.mp ok with quick | rest
  · rcases Bool.or_eq_true_iff.mp quick with card | cut
    · rcases child with ⟨f,words,history⟩
      have cap : f = fuel - 1 := childFuel
      subst f
      unfold kwClosed
      exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl card)))
    · rcases child with ⟨f,words,history⟩
      simp [kwClosed, cut]
  · rcases child with ⟨f,words,history⟩
    change f = fuel - 1 at childFuel
    change words = _ at childWords
    change kwAfterCover maps next memo (fuel-1) words (hints (gateToken a b op keep)) = true at rest
    unfold kwAfterCover at rest
    rcases Bool.or_eq_true_iff.mp rest with tooMany | closed
    · simp [kwClosed, childFuel, tooMany]
    · unfold kwClosed
      rw [childFuel]
      exact Bool.or_eq_true_iff.mpr (Or.inr closed)
theorem kwLevelSound {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    {levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {hints : (Nat → Nat → Nat → Nat)} {budget : Nat}
    (autos : ∀ f ∈ maps, KWAuto 4095 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 16777215 w)
    (certified : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (levels fuel))
      (kwCheckNode false stock maps levels memo hints fuel) = true)
    (certMemo : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    ∀ fuel ≤ budget, ∀ (i : Nat) (ws : List Nat), kwLookup (levels fuel) i = some ws →
      ∀ k ≤ fuel, ¬ MonoPlan false 16777215 4095 stock k ws.toFinset := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro bf i ws fromLevel k cap plan
    have inside := kwLookupInside fromLevel
    have checked := treeBlock_at (certified fuel bf) (Nat.zero_le i) (by simpa using inside)
    have ok : kwCheckState false stock maps (levels (fuel-1)) (memo (fuel-1)) fuel ws (hints fuel i) = true := by
      simpa only [kwCheckNode, kwCheckNodeIn, kwFastStateEq, kwForceWordsEq, fromLevel] using checked
    have components := ok
    simp only [kwCheckState, Bool.and_eq_true, decide_eq_true_eq] at components
    obtain ⟨nd, masked⟩ := kwStateValidSpec components.1.1.1
    have width := components.1.1.2
    have absent : 4095 ∉ ws := by simpa using components.1.2
    have v : MonoViable false 16777215 4095 stock (fuel, ws, []) := ⟨nd,masked,k,cap,plan⟩
    have fuelPos : 0 < fuel := by
      by_contra! empty
      have kz : k = 0 := by omega
      subst k
      exact absent (List.mem_toFinset.mp (by rw [plan.1]; simp))
    rcases monoProgress width v with hit | ⟨a,b,op,keep,child,ab,hb,hop,hk,eval,allow,hproper,hfresh,hnew,childWords,childFuel,childOK⟩
    · exact absent hit
    have childClosed := kwChildFrontier ok ab hb hop hk _ rfl hproper hfresh hnew childFuel childWords
    apply kwClosedSound autos stockMasked _ _ childClosed childOK
    · intro j ys found k' bound
      change child.1 = fuel - 1 at childFuel
      rw [childFuel] at bound
      exact ih (fuel-1) (by omega) (by omega) j ys found k' bound
    · intro j ys found k' bound
      change child.1 = fuel - 1 at childFuel
      rw [childFuel] at bound
      exact kwMemoSound (certMemo (fuel-1) (by omega)) j ys found k' bound
theorem lowerKW {roots stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))} {levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {hints : (Nat → Nat → Nat → Nat)}
    {budget : Nat}
    (autos : ∀ f ∈ maps, KWAuto 4095 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 16777215 w)
    (rootMasked : ∀ w ∈ roots, Masked 16777215 w)
    (stockNd : stock.Nodup) (stockSub : ∀ w ∈ stock, w ∈ roots)
    (cover : ∀ w ∈ roots, properWord 16777215 w → w ∈ stock)
    (rootCheck : kwCheckRoots stock maps (levels budget) (memo budget) budget = true)
    (certified : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (levels fuel))
      (kwCheckNode false stock maps levels memo hints fuel) = true)
    (certMemo : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    MonoLower 16777215 roots 4095 (budget + 1) := by
  intro values build hit
  by_contra! short
  obtain ⟨k,S,hk,plan,sub⟩ := extractMonoPlan stockSub rootMasked (monoAdmissible build) hit
    (by unfold properWord; decide : properWord 16777215 4095)
  have stockCovers : S ⊆ stock.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (cover w (sub w hw) (liveWordProper (monoPlanLive plan) w hw))
  obtain ⟨token, ht, eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr stockCovers] at eq
  have ok := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using ht)
  apply kwClosedSound (state := rootState stock budget token) (memo := memo budget) autos stockMasked
    (kwLevelSound autos stockMasked certified certMemo budget (Nat.le_refl _))
    (kwMemoSound (certMemo budget (Nat.le_refl _))) ok
  have sublist := rootWordSublist stock token
  refine ⟨sublist.nodup stockNd, fun w hw => stockMasked w (sublist.subset hw), k, ?_, ?_⟩
  · change k ≤ budget
    omega
  · change MonoPlan false 16777215 4095 stock k (rootWords stock token).toFinset
    rwa [eq]
theorem monoBuildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : MonoBuilds mask small values) :
    MonoBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨a,b,ha,hb,g⟩ := build.1
    refine ⟨⟨a,b,availableWeaken supply ha,availableWeaken supply hb,g⟩, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
def repGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | _ => 0
def repStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [repGateVal bank g]
theorem repGetDBit {rows : Nat} (bank : List (BitVec rows)) (i k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem repAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem repOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem repGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (repGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl
  · simp only [repGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, repAndBit, List.map_map]
    congr 1; apply List.map_congr_left; intro k _; exact repGetDBit bank i.val k
  · simp only [repGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, repOrBit, List.map_map]
    congr 1; apply List.map_congr_left; intro k _; exact repGetDBit bank i.val k
theorem repFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hmon : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl repStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (repStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [repStep, List.map_append, List.map_cons, List.map_nil,
        repGateBit bank i g (hmon g List.mem_cons_self).1]
    rw [ih (repStep bank g) (fun g' hg' => hmon g' (List.mem_cons_of_mem _ hg')), hstep]
theorem repMonoOfAv {mask : Nat} {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : MonoGate mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩
theorem repGateMono {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    MonoGate (fullMask rows) (bank.map BitVec.toNat) (repGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact repMonoOfAv (by simpa [repGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact repMonoOfAv (by simpa [repGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [repGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact repMonoOfAv (by simpa [repGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact repMonoOfAv (by simpa [repGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [repGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
theorem repMonoBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hmon : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ MonoBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl repStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := repGateVal bank g
    have hg := hmon g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (repStep bank g) (fun g' hg' => hmon g' (List.mem_cons_of_mem _ hg'))
    have eq : (repStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [repStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨repGateMono bank g hg.1 hg.2, monoBuildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
theorem repLowerOnRows {n m q : Nat} (rows : Fin q → Fin n × Fin m)
    (raw : List (BitVec q)) (goal : BitVec q) (minimum : Nat)
    (A : Fin n → Fin m → Bool)
    (inputs : ∀ i : Fin q, raw.map (fun w => w.getLsbD i.val) =
      PEqualNP.Represents.oneEach (rows i).1 (rows i).2)
    (output : ∀ i : Fin q, goal.getLsbD i.val = A (rows i).1 (rows i).2)
    (lower : MonoLower (fullMask q) (raw.map BitVec.toNat) goal.toNat minimum)
    (k : Nat) (h : PEqualNP.Represents.RepSizeAtMost A k) : minimum ≤ k := by
  obtain ⟨C, monotone, size, represents⟩ := h
  obtain ⟨values, length, builds, subset⟩ := repMonoBuilds raw C.gates monotone
  let bank := C.gates.foldl repStep raw
  have equal : bank.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let i : Fin q := ⟨j, hj⟩
    have hbits := repFoldBits raw i C.gates monotone
    have eval : (C.wires (PEqualNP.Represents.oneEach (rows i).1 (rows i).2)).getD C.output false =
        A (rows i).1 (rows i).2 := represents _ _
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun l => w.getD l false)])
      (PEqualNP.Represents.oneEach (rows i).1 (rows i).2)).getD C.output false = _ at eval
    rw [← inputs i, ← hbits] at eval
    change (bank.getD C.output 0).getLsbD i.val = goal.getLsbD i.val
    rw [output i, ← eval, ← repGetDBit]
  have available : AvailableWord (fullMask q) (values ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← equal, List.getD_eq_getElem?_getD]
    cases member : bank[C.output]? with
    | none => exact Or.inl rfl
    | some w => exact Or.inr (Or.inr (subset w (List.mem_of_getElem? member)))
  have bound := lower values builds available
  have gateCount : C.gates.length ≤ k := size
  omega
theorem gateWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (supply : ∀ x ∈ small, AvailableWord mask big x) (g : MonoGate mask small w) :
    MonoGate mask big w := by
  obtain ⟨a, b, ha, hb, h⟩ := g
  exact ⟨a, b, availableWeaken supply ha, availableWeaken supply hb, h⟩
theorem eraseBuild {mask : Nat} {z : Nat} (vs : List Nat) : ∀ bank : List Nat,
    MonoBuilds mask bank vs → z ∈ vs → MonoGate mask bank z →
    MonoBuilds mask (z :: bank) (vs.erase z) := by
  induction vs with
  | nil => intro bank _ h; simp at h
  | cons v t ih =>
    intro bank build hz gz
    by_cases e : v = z
    · subst e
      rw [List.erase_cons_head]
      exact build.2
    · have hzt : z ∈ t := by
        rcases List.mem_cons.mp hz with h | h
        · exact absurd h.symm e
        · exact h
      have er : (v :: t).erase z = v :: t.erase z := by
        simp [e]
      rw [er]
      have sup1 : ∀ x ∈ bank, AvailableWord mask (z :: bank) x :=
        fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))
      have sup2 : ∀ x ∈ bank, AvailableWord mask (v :: bank) x :=
        fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))
      have next := ih (v :: bank) build.2 hzt (gateWeaken sup2 gz)
      refine ⟨gateWeaken sup1 build.1, monoBuildsWeaken ?_ next⟩
      intro x hx
      refine Or.inr (Or.inr ?_)
      simp only [List.mem_cons] at hx ⊢
      tauto
theorem prefixBuild {mask : Nat} (pre : List Nat) : ∀ (vs bank : List Nat),
    MonoBuilds mask bank vs → pre.Nodup → (∀ z ∈ pre, z ∈ vs) → (∀ z ∈ pre, MonoGate mask bank z) →
    ∃ rest : List Nat, rest.length + pre.length = vs.length ∧ MonoBuilds mask (pre ++ bank) rest ∧
      (∀ v ∈ rest, v ∈ vs) ∧ (∀ v ∈ vs, v ∈ rest ∨ v ∈ pre) := by
  induction pre with
  | nil =>
    intro vs bank build _ _ _
    exact ⟨vs, by simp, by simpa using build, fun _ h => h, fun _ h => Or.inl h⟩
  | cons z ps ih =>
    intro vs bank build nd hin hg
    have hz : z ∈ vs := hin z (by simp)
    have b1 := eraseBuild vs bank build hz (hg z (by simp))
    have nd2 := List.nodup_cons.mp nd
    have sup : ∀ x ∈ bank, AvailableWord mask (z :: bank) x :=
      fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))
    obtain ⟨rest, len, b2, sub, cov⟩ := ih (vs.erase z) (z :: bank) b1 nd2.2
      (fun p hp => (List.mem_erase_of_ne (fun (e : p = z) => nd2.1 (e ▸ hp))).mpr
        (hin p (List.mem_cons_of_mem _ hp)))
      (fun p hp => gateWeaken sup (hg p (List.mem_cons_of_mem _ hp)))
    refine ⟨rest, ?_, monoBuildsWeaken ?_ b2, fun v hv => List.mem_of_mem_erase (sub v hv), ?_⟩
    · have h1 := List.length_erase_of_mem hz
      have h2 := List.length_pos_of_mem hz
      simp only [List.length_cons]
      omega
    · intro x hx
      refine Or.inr (Or.inr ?_)
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      tauto
    · intro v hv
      by_cases e : v = z
      · exact Or.inr (by simp [e])
      · rcases cov v ((List.mem_erase_of_ne e).mpr hv) with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
theorem extractAvoid {mask target : Nat} {stockF forb bank values : List Nat}
    (stockSub : ∀ w ∈ stockF, w ∈ bank ∨ w ∈ forb)
    (masked : ∀ w ∈ bank, Masked mask w)
    (build : MonoBuilds mask bank values)
    (avoid : ∀ v ∈ values, v ∉ forb)
    (hit : AvailableWord mask (values ++ bank) target) (goal : properWord mask target) :
    ∃ k S, k ≤ values.length ∧ MonoPlan false mask target stockF k S ∧
      ∀ w ∈ S, w ∈ bank := by
  have mem := (hit.resolve_left goal.1).resolve_left goal.2
  induction values generalizing bank with
  | nil => exact ⟨0, {target}, Nat.zero_le _, ⟨rfl, goal⟩, by simpa using mem⟩
  | cons w ws ih =>
    have sub : ∀ v ∈ stockF, v ∈ w :: bank ∨ v ∈ forb :=
      fun v hv => (stockSub v hv).imp (List.mem_cons_of_mem _) id
    have masked2 : ∀ v ∈ w :: bank, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate masked (Or.inr build.1)
      · exact masked _ hv
    have mem2 : target ∈ ws ++ w :: bank := by
      simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using mem
    obtain ⟨k, S, hk, plan, hs⟩ := ih sub masked2 build.2
      (fun v hv => avoid v (List.mem_cons_of_mem _ hv)) (Or.inr (Or.inr mem2)) mem2
    have dropped (h : w ∉ S ∨ w ∈ bank) : ∀ v ∈ S, v ∈ bank := by
      intro v hv
      rcases List.mem_cons.mp (hs v hv) with rfl | hv2
      · exact h.resolve_left (fun hn => hn hv)
      · exact hv2
    by_cases used : w ∈ S
    swap
    · exact ⟨k, S, by simp only [List.length_cons]; omega, plan, dropped (Or.inl used)⟩
    by_cases old : w ∈ bank
    · exact ⟨k, S, by simp only [List.length_cons]; omega, plan, dropped (Or.inr old)⟩
    have proper := liveWordProper (monoPlanLive plan) w used
    have notForb : w ∉ forb := avoid w List.mem_cons_self
    have binary : binaryWitness mask bank w := by
      obtain ⟨a, b, ha, hb, h | h⟩ := build.1
      · rw [h]
        refine (classifyBinary masked false ha hb).resolve_left ?_
        intro hr
        exact ((hr.resolve_left (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using old)) (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using proper))
      · rw [h]
        refine (classifyBinary masked true ha hb).resolve_left ?_
        intro hr
        exact ((hr.resolve_left (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using old)) (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using proper))
    obtain ⟨op, a, b, ha, hb, pa, pb, ab, rfl⟩ := binary
    let v := binWord op a b
    let U := S.erase v
    have bankU : ∀ x ∈ U, x ∈ bank := by
      intro x hx
      obtain ⟨ne, hx⟩ := Finset.mem_erase.mp hx
      exact (List.mem_cons.mp (hs x hx)).resolve_left ne
    have bankNew : ∀ x ∈ insert a (insert b U), x ∈ bank := by
      simpa using And.intro ha (And.intro hb bankU)
    have rule : DominanceRule false mask target stockF (insert a (insert b U)) v :=
      fun on => Bool.noConfusion on
    refine ⟨k+1, _, by simp only [List.length_cons]; omega,
      ⟨U,a,b,op,rfl,pa,pb,ab,fun h => old (bankNew _ h),?_,rule,?_⟩, bankNew⟩
    · intro h
      rcases stockSub _ h with h | h
      · exact old h
      · exact notForb h
    · simpa [U, v, Finset.insert_erase used] using plan
theorem repExact {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hmon : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs : List Nat, vs.length = gs.length ∧
      MonoBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      (gs.foldl repStep bank).map BitVec.toNat = bank.map BitVec.toNat ++ vs := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, by simp⟩
  | cons g gs ih =>
    let v := repGateVal bank g
    have hg := hmon g List.mem_cons_self
    obtain ⟨xs, len, build, eqn⟩ := ih (repStep bank g)
      (fun g2 hg2 => hmon g2 (List.mem_cons_of_mem _ hg2))
    have eq : (repStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [repStep, v]
    rw [eq] at build eqn
    refine ⟨v.toNat :: xs, by simp [len], ⟨repGateMono bank g hg.1 hg.2, monoBuildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · rw [List.foldl_cons, eqn]; simp
theorem wireWord {n m q : Nat} (rows : Fin q → Fin n × Fin m) (raw : List (BitVec q))
    (inputs : ∀ i : Fin q, raw.map (fun w => w.getLsbD i.val) =
      PEqualNP.Represents.oneEach (rows i).1 (rows i).2)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hmon : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2)
    (A : Fin n → Fin m → Bool) (z : BitVec q)
    (hz : ∀ i : Fin q, z.getLsbD i.val = A (rows i).1 (rows i).2) (k : Nat)
    (h : PEqualNP.Represents.Represents A ⟨gs, k⟩) : (gs.foldl repStep raw).getD k 0 = z := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin q := ⟨j, hj⟩
  have hbits := repFoldBits raw i gs hmon
  have eval : (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gs, k⟩
      (PEqualNP.Represents.oneEach (rows i).1 (rows i).2)).getD k false =
      A (rows i).1 (rows i).2 := h _ _
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun l => w.getD l false)])
    (PEqualNP.Represents.oneEach (rows i).1 (rows i).2)).getD k false = _ at eval
  rw [← inputs i, ← hbits] at eval
  change ((gs.foldl repStep raw).getD k 0).getLsbD i.val = z.getLsbD i.val
  rw [hz i, ← eval, ← repGetDBit]
theorem wireRep {n m q : Nat} (rows : Fin q → Fin n × Fin m) (raw : List (BitVec q))
    (inputs : ∀ i : Fin q, raw.map (fun w => w.getLsbD i.val) =
      PEqualNP.Represents.oneEach (rows i).1 (rows i).2)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hmon : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2)
    (A : Fin n → Fin m → Bool) (z : BitVec q)
    (hz : ∀ i : Fin q, z.getLsbD i.val = A (rows i).1 (rows i).2)
    (cells : ∀ (u : Fin n) (v : Fin m), ∃ i : Fin q, rows i = (u, v)) (k : Nat)
    (h : (gs.foldl repStep raw).getD k 0 = z) : PEqualNP.Represents.Represents A ⟨gs, k⟩ := by
  intro u v
  obtain ⟨i, hi⟩ := cells u v
  have hu : (rows i).1 = u := by rw [hi]
  have hv : (rows i).2 = v := by rw [hi]
  have hbits := repFoldBits raw i gs hmon
  rw [← hu, ← hv]
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun l => w.getD l false)])
    (PEqualNP.Represents.oneEach (rows i).1 (rows i).2)).getD k false = _
  rw [← inputs i, ← hbits, ← repGetDBit, h]
  exact hz i
theorem wireIn {q : Nat} (bank : List (BitVec q)) (k : Nat) (z : BitVec q)
    (h : bank.getD k 0 = z) (hz : z ≠ 0) : z.toNat ∈ bank.map BitVec.toNat := by
  rw [List.getD_eq_getElem?_getD] at h
  cases member : bank[k]? with
  | none =>
    rw [member] at h
    exact absurd h.symm hz
  | some w =>
    rw [member] at h
    have e : w = z := h
    subst e
    exact List.mem_map_of_mem (List.mem_of_getElem? member)
theorem wireAt {q : Nat} (bank : List (BitVec q)) (z : BitVec q)
    (h : z.toNat ∈ bank.map BitVec.toNat) : ∃ k, bank.getD k 0 = z := by
  obtain ⟨w, hw, e⟩ := List.mem_map.mp h
  have e2 : w = z := BitVec.eq_of_toNat_eq e
  subst e2
  obtain ⟨k, hk, e3⟩ := List.getElem_of_mem hw
  exact ⟨k, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, e3]; rfl⟩
theorem topSound {stockF : List Nat}
    {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    {levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {hints : (Nat → Nat → Nat → Nat)}
    {fuel : Nat} {allW : List Nat} {hint : Nat → Nat}
    (autos : ∀ f ∈ maps, KWAuto 4095 stockF f)
    (stockMasked : ∀ w ∈ stockF, Masked 16777215 w)
    (certified : ∀ f ≤ fuel, treeBlock 0 (kwTableSize (levels f))
      (kwCheckNode false stockF maps levels memo hints f) = true)
    (certMemo : ∀ f ≤ fuel, treeBlock 0 (kwTableSize (memo f)) (kwCheckMemo memo f) = true)
    (valid : kwStateValid allW = true)
    (top : treeBlock 0 (2 ^ allW.length) (fun token =>
      kwClosed maps (levels fuel) (memo fuel) (fuel, rootWords allW token, [])
        (some (hint token))) = true) :
    ∀ k ≤ fuel, ∀ S : Finset Nat, S ⊆ allW.toFinset →
      ¬ MonoPlan false 16777215 4095 stockF k S := by
  intro k hk S hS plan
  obtain ⟨token, ht, eq⟩ := rootToken allW S
  rw [Finset.inter_eq_right.mpr hS] at eq
  have ok := treeBlock_at top (Nat.zero_le token) (by simpa using ht)
  obtain ⟨nd, masked⟩ := kwStateValidSpec valid
  apply kwClosedSound (state := (fuel, rootWords allW token, [])) (memo := memo fuel) autos
    stockMasked (kwLevelSound autos stockMasked certified certMemo fuel (Nat.le_refl _))
    (kwMemoSound (certMemo fuel (Nat.le_refl _))) ok
  have sublist := rootWordSublist allW token
  refine ⟨sublist.nodup nd, fun w hw => masked w (sublist.subset hw), k, hk, ?_⟩
  change MonoPlan false 16777215 4095 stockF k (rootWords allW token).toFinset
  rwa [eq]
theorem leafClose {stockF forb : List Nat}
    {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    {levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {hints : (Nat → Nat → Nat → Nat)}
    {fuel : Nat} {allW : List Nat} {hint : Nat → Nat}
    (autos : ∀ f ∈ maps, KWAuto 4095 stockF f)
    (stockMasked : ∀ w ∈ stockF, Masked 16777215 w)
    (certified : ∀ f ≤ fuel, treeBlock 0 (kwTableSize (levels f))
      (kwCheckNode false stockF maps levels memo hints f) = true)
    (certMemo : ∀ f ≤ fuel, treeBlock 0 (kwTableSize (memo f)) (kwCheckMemo memo f) = true)
    (valid : kwStateValid allW = true)
    (top : treeBlock 0 (2 ^ allW.length) (fun token =>
      kwClosed maps (levels fuel) (memo fuel) (fuel, rootWords allW token, [])
        (some (hint token))) = true)
    {bank : List Nat} (pre : List Nat) {vs : List Nat}
    (stockSub : ∀ w ∈ stockF, w ∈ bank ∨ w ∈ forb)
    (bankMasked : ∀ w ∈ bank, Masked 16777215 w)
    (bankAll : ∀ w ∈ pre ++ bank, w ∈ allW)
    (build : MonoBuilds 16777215 bank vs)
    (nd : pre.Nodup) (hin : ∀ z ∈ pre, z ∈ vs) (hg : ∀ z ∈ pre, MonoGate 16777215 bank z)
    (avoid : ∀ v ∈ vs, v ∉ forb)
    (hit : AvailableWord 16777215 (vs ++ bank) 4095)
    (size : vs.length ≤ fuel + pre.length) : False := by
  obtain ⟨rest, len, b2, sub, cov⟩ := prefixBuild pre vs bank build nd hin hg
  have masked2 : ∀ w ∈ pre ++ bank, Masked 16777215 w := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact maskedGate bankMasked (Or.inr (hg w h))
    · exact bankMasked w h
  have hit2 : AvailableWord 16777215 (rest ++ (pre ++ bank)) 4095 := by
    rcases hit with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ?_)
      rcases List.mem_append.mp h with h | h
      · rcases cov _ h with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ (List.mem_append_right _ h)
  obtain ⟨k, S, hk, plan, hS⟩ := extractAvoid (stockF := stockF) (forb := forb)
    (fun w hw => (stockSub w hw).imp (List.mem_append_right _) id) masked2 b2
    (fun v hv => avoid v (sub v hv)) hit2 (by unfold properWord; decide)
  exact topSound autos stockMasked certified certMemo valid top k (by omega) S
    (fun w hw => List.mem_toFinset.mpr (bankAll w (hS w hw))) plan
def xStock : List Nat := [12295, 74368, 530472, 1081410, 1574656, 2113809, 6539272, 8650992, 12977156]
def xForb : List Nat := [8663287, 10225648]
def xStockF : List Nat := [12295, 74368, 530472, 1081410, 1574656, 2113809, 6539272, 8650992, 12977156, 8663287, 10225648]
def xMapRows (i : Fin 24) : Fin 24 := ([8, 9, 10, 3, 4, 5, 7, 6, 0, 1, 2, 11, 19, 20, 14, 16, 15, 17, 18, 12, 13, 21, 22, 23] : List (Fin 24)).getD i.val 0
def xMap : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) := ([([(0xe64838, 0), (0x8040, 1), (0x3000, 7), (0x7, 8)], [(0x10080, 1), (0x180000, 7), (0x700, 8)])], xMapRows)
def xMaps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) := [xMap]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem xAutos : ∀ f ∈ xMaps, KWAuto 4095 xStockF f := by
  simp only [xMaps, List.mem_cons, List.not_mem_nil, or_false]
  intro f h
  rcases h with rfl
  change MonoAuto 4095 xStockF xMapRows ∧ _
  refine ⟨by unfold MonoAuto Function.Surjective; decide +kernel, ?_⟩
  intro w h
  exact wordMoveAgreement (by unfold Masked; decide +kernel) (by decide +kernel) h
theorem xMasked : ∀ w ∈ xStockF, Masked 16777215 w := by
  unfold Masked
  decide +kernel
def xStockN : Nat := 0xc604048400f063c808204111180700108042081828012280003007
def xDict : Nat := 0xf7ccfef6c5f7e7eefce7cdfde7ccfce7cc0ce7c8f8e767f5e645f5de8ffede87f6de8746de1ffcde1f2cde0ffcde07f6de07f4de0704d684f6ce1cfcc736f7c726f4c63cffc636f7c634f7c63407c60cfcc604f4a441f19c87f29c1ff89480f28c38ff8c18f88532f78522f08408f87bdf397bdf287bcf5b7bcf4a7bcf197bcf0873c95b73c84a63fa8f63f91f63f80f63eb9963ea8863c91938df7b38c753385f3938471131e3d330c15321739721639120711720491920439120415319b7c719a7c2193faf193fa819378719278018bf6f18b747189f6a188742183faf183f6f183f2f183707181f2818074211a2c210b04708382f013287012a88003287000808000042
def xPi : Nat := 0x55505754535251564f004300000041403f3e42444d45494847463d3c3b35373439363a38330000002a292827262f2e2d2c2b25001e001c201d231f211b191a180012001107161400050d0e0c0b060308130a0f0009020000
def xSig : Nat := 0xfffbfefe7fdfafe7e3fefb7ebe5fcfa7e3e1ff7bbede6fd7abe5e2fe7b3e9e4fc7a3e1e0eff3fafc7edf2fa7c3eef37abc5ecf27a3c1ef73badc6ed72ba5c2ee733a9c4ec723a1c0dfebf6fa7ddeaf67a3deeb76ba5dcea763a1df6bb6da6dd6ab65a2de6b369a4dc6a361a0cfe3f2f87cde2f2783cee372b85cce272381cf63b2d86cd62b2582ce6332984cc6232180bfdbeef67bddaee763bedb6eb65bcda6e361bf5baed66bd5aae562be5b2e964bc5a2e160afd3eaf47add2ea743aed36ab45acd26a341af53aad46ad52aa542ae532a944ac522a1409fcbe6f279dcae67239ecb66b259cca663219f4ba6d269d4aa65229e4b269249c4a261208fc3e2f078dc2e27038ec362b058cc2623018f43a2d068d42a25028e43229048c42221007fbbdeee77dbade6e37ebb5eae57cba5e2e17f3b9ece67d3a9e4e27e3b1e8e47c3a1e0e06fb3daec76db2da6c36eb35aac56cb25a2c16f339acc66d329a4c26e331a8c46c321a0c05fabd6ea75daad66a35eab56aa55caa562a15f2b96ca65d2a964a25e2b168a45c2a160a04fa3d2e874da2d26834ea352a854ca2522814f2392c864d22924824e23128844c22120803f9bcee673d9ace6633e9b4ea653c9a4e2613f1b8ec663d1a8e4623e1b0e8643c1a0e0602f93cae472d92ca6432e934aa452c924a2412f138ac462d128a4422e130a8442c120a0401f8bc6e271d8ac66231e8b46a251c8a462211f0b86c261d0a864221e0b068241c0a060200f83c2e070d82c26030e8342a050c82422010f0382c060d02824020e03028040c0202000
def qF {α : Type} (v : Nat) (k : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun n _ => k (Nat.succ n)) v
def qEnt (t w i : Nat) : Nat :=
  Nat.land (Nat.shiftRight t (Nat.mul w i)) (Nat.sub (Nat.shiftLeft 1 w) 1)
def qIns (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => cond (Nat.ble w a) (w :: a :: tail) (a :: next)) ws
def qNth (ws : List Nat) (a : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ next k => Nat.rec (motive := fun _ => Nat) w (fun j _ => next j) k) ws) a
def qSt (m : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ next bits => cond (Nat.beq (Nat.land bits 1) 0) (next (Nat.shiftRight bits 1))
      (w :: next (Nat.shiftRight bits 1))) xStock) m
def qWord (s : Nat) : Nat := Nat.land (Nat.shiftRight xDict (Nat.mul 24 (Nat.sub s 1))) 16777215
def qRead (d e : Nat) : List Nat :=
  (Nat.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun k next acc =>
      qF (Nat.land (Nat.shiftRight e (Nat.add 9 (Nat.mul 8 k))) 255) fun s =>
        cond (Nat.beq s 0) (next acc) (next (qIns (qWord s) acc))) d) (qSt (Nat.land e 511))
def qSeg (pack budget lo hi token : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ next first endAt =>
      cond (Nat.blt first endAt)
        (qF (Nat.shiftRight (Nat.add first endAt) 1) fun mid =>
          qF (Nat.land (Nat.shiftRight pack (Nat.mul 14 mid)) 16383) fun entry =>
            qF (Nat.shiftRight entry 1) fun code =>
              cond (Nat.beq code token) (Nat.succ (Nat.land entry 1))
                (cond (Nat.blt token code) (next first mid) (next (Nat.succ mid) endAt)))
        0) budget) lo hi
def qFind (tab w budget cnt key : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ next lo hi =>
      cond (Nat.blt lo hi)
        (qF (Nat.shiftRight (Nat.add lo hi) 1) fun mid =>
          qF (qEnt tab w mid) fun e =>
            cond (Nat.beq e key) (Nat.succ mid)
              (cond (Nat.blt key e) (next lo mid) (next (Nat.succ mid) hi)))
        0) budget) 0 cnt
def qDrop (dx dy : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j ih =>
    qF (qEnt xStockN 24 j) fun w =>
      cond (cond (Nat.beq w dx) true (Nat.beq w dy)) (Nat.lor ih (Nat.shiftLeft 1 j)) ih) 9
def qBits (d p dx dy t : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih =>
    qF (Nat.land (Nat.shiftRight p (Nat.mul 8 k)) 255) fun s =>
      cond (Nat.beq s 0) ih
        (qF (qWord s) fun w =>
          cond (cond (Nat.beq w dx) true (Nat.beq w dy)) ih
            (Nat.lor ih (Nat.shiftLeft 1 (cond (Nat.beq t 0) s (qEnt xPi 8 s)))))) d
def qLog (b : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ s => s)
    (fun j next x s =>
      qF (Nat.shiftLeft 1 j) fun k =>
        qF (Nat.shiftRight x k) fun y =>
          cond (Nat.beq y 0) (next x s) (next y (Nat.add s k))) 8) b 0
def qPeel (dn bits : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun _ next b acc =>
      cond (Nat.beq b 0) (next 0 (Nat.shiftLeft acc 8))
        (qF (qLog b) fun s => next (Nat.xor b (Nat.shiftLeft 1 s)) (Nat.lor (Nat.shiftLeft acc 8) s))) dn) bits 0
def qChild (d dn tab w tabn wn budn cntn i tok t : Nat) : Nat :=
  qF (qEnt tab w i) fun e =>
  (fun (ws : List Nat) =>
  qF (Nat.land tok 3) fun keep =>
  qF (qNth ws (Nat.div tok 768)) fun x =>
  qF (qNth ws (Nat.mod (Nat.div tok 12) 64)) fun y =>
  qF (cond (Nat.beq (Nat.mod (Nat.shiftRight tok 2) 3) 0) (Nat.land x y) (Nat.lor x y)) fun z =>
  qF (cond (Nat.beq (Nat.land keep 1) 0) x 0) fun dx =>
  qF (cond (Nat.beq (Nat.land keep 2) 0) y 0) fun dy =>
  qF (qFind xDict 24 8 87 (cond (Nat.beq t 0) z (mixMove xMap.1 z))) fun sz =>
  qF (Nat.xor (Nat.land e 511) (qDrop dx dy)) fun m1 =>
  qF (cond (Nat.beq t 0) m1 (qEnt xSig 9 m1)) fun m2 =>
  qF (Nat.lor (Nat.shiftLeft 1 sz) (qBits d (Nat.shiftRight e 9) dx dy t)) fun bits =>
  qF (Nat.lor (Nat.shiftLeft (qPeel dn bits) 9) m2) fun key =>
  qF (qFind tabn wn budn cntn key) fun r =>
    cond (Nat.beq r 0) 0 (Nat.add (Nat.mul 32 (Nat.sub r 1)) (Nat.succ t))) (qRead d e)
theorem tA (l r : Nat) (c : Nat → Bool) (a : treeBlock 0 l c = true) (b : treeBlock l r c = true) :
    treeBlock 0 (l + r) c = true :=
  treeBlock_merge a (by rwa [Nat.zero_add])
theorem tE (c : Nat) {l : Nat} {k : Nat → Bool} (a : treeBlock 0 l k = true) (b : treeBlock l c k = true) :
    treeBlock 0 (l + c) k = true :=
  treeBlock_merge a (by rwa [Nat.zero_add])
def qHint (d dn tab w tabn wn budn cntn off ow pack budget i token : Nat) : Nat :=
  qF (qSeg pack budget (qEnt off ow i) (qEnt off ow (Nat.succ i)) token) fun r =>
    cond (Nat.beq r 0) 0 (qChild d dn tab w tabn wn budn cntn i token (Nat.sub r 1))
def xT10 : Nat := 0x3c0af59e055acf029de7814eb3c0a379e051acf01bf6780d7b3c067f9e033ecf018fe780c7b3c007f9e001fc2803d60c01fb
def xO10 : Nat := 0xeee6e1d8b7b19a8f857854482c1f0f0800
def xH10 : Nat := 0x7b21eb07a618804ac868002c80567ad1e984a6809a015a4c87a6129832c0c901a6006e00e80387ad1eb27ac1e9c7a618b2626988462098804ad929e4a6928649e926e3268c8431b0c561a686841a0868019b065602d808601b805600f802600924b432d0c9001b803a00e1e9e7a7189e620929e49e926e3278c6e31b0c561a7868219b866c195863e027806e015803e009802493824c892c18e2632926c49a0c6c03840c900864cc92c18ce62c926c49a0c6c03340b10086ae092c18b062118804a10cc832a0c8432006b1021402193324ca93224b492c1eca7ac9e9c7a69e98633989e62192b24a7129a4a6128449bd26c49a92683248c6e31b069d1a1466e033408501b806d0154025008c021ab31ece62118804a10ccc32a0c8432000cd021402192da4b47ad9e9a62d98864ad929a4a1126f49b126a49a0c9231b8c6c1a1868519b80b602d408501b806d0154025008c0219321e984a6126c49a0c6d31a069901b803a00e402300864b47ad9e9a62dd28449b126831b4c681a140b601b803a00e402300864b292c1eb07a718801a00056ab2aac893224b449b126831b0021
def xT9 : Nat := 0xa678152b533c0a55a99e051ad4cf0285ea678142b533c069da99e032ed4cf018f6a6780c3f533c061da99e000fd4c280356a61400eb530a0057a985002ad4c180376a60c00fb5306005fa983002ed4c00017ea47814ab523c0a15a91e032ed48f01876a41400ab5206005da89e054ad44f02956a278142b513c069da89e032ed44f01876a21401ab510600dda79e051ad3cf018f69e78007f4f0a0075a783003ed2cf029d69678146b4a3c0a75a51e051ad1cf02ad68e7814eb473c0a37a39e051ad1cf01af68e780cfb473c063fa39e031ed1c2803d68e0c01fb463c0a75a31e051ad18f019f68c780c7b453c0a35a29e031ed10f028d688780c7b423c0a359f9e053acfcf028d67e780c7b3f3c003f9f1e053acf8f028d67876146b3c3b063d9e1c853acf0e428d67870146b3c38063d9e1b051acf0d818f67868146b3c310a759e16833ecf0ac29e6785614e33c2b0a5b9e158529cf0ac19e678560cbb3c2b065b9e15832ccf0ac1876785600b73c280a759e13056a4f09829d2784c14ad3c260a559e13052a4f0982856784a158b3c250a659e12852acf094291e784a148b3c250a159e128336cf0941976784a0c9f3c25064d9e12830ecf094013e784a003f3c220a759e11051acf08429d67842146b3c21067d9e10831ecf07c29e6783e14e33c1f0a399e0f851acf07c28c6783e0cf33c1f06399e0f801dcf07429d2783a146b3c1d0a349e0e831ecf07029d67838146b3c150a759e0a851acf04c29d67826146b3c13067d9e09831ecf04029d67820146b3c0f0af19e078558cf03c29e6781e14eb3c0f0a739e078538cf03c28e6781e146b3c0f0a339e078518cf03c1be6781e0de33c0f06b99e078358cf03c19ee781e0cf33c0f06759e078339cf03c19c6781e0c773c0f06399e07831acf03c18ce781e0c633c0f007b9e078039cf03c00ee781e00673c0c0af59e06055acf03029de781814eb3c0c0a379e06051acf03019f678180c7b3c0c00fd9e06005ecf03001fe781800fb3c0c003f9e06001ecf02c29de781614eb3c0b0a379e05851acf02c19f678160c7b3c0b007f9e05801fcf02820d678140eeb3c0a07359e05033ecf02819d678140cea3c0a063d9e05031acf02818d478140afb3c0a05759e0502ba8f02814f678140a6b3c0a05351e05012acf0280856781400eb3c0a00359e03012ecf0180876780c00fb3c06003d9305006a4942803161e1401e30f0600f987830078c302803d6180001fb
def xO9 : Nat := 0x2f85edbd37a2f25d1b9971ae0dbab49662ca58eb15602bd573ad957aabd54aa552aa1d41a7b4ee9c534a614ae92522a3d43e814fd9eb3b274ce39c337e6ccd399b2de58cab94b232434808f51d2374688c316e2cc5689711a1fc398650be16c2a84907e0bc1481f02a024007f8fe5fb3f17d6f9df1bde7b0f51e73cd790f19e03bc770eb1d039f732e45c6b836eadc5b43616b0d2da4b4467ace197b25636c4183b005e8ba56dad4592b155f2b454ea7d4c293520a2d432804fc9e5392694c69792ca5449c8d51722343c82d021ff3f27d0f79d63a272cdb1b133c660c89802f65dcb81662be56caa1342604748c1132184187f0e51bc32c628bd1742d0588ac1542984f89b12e234438820f21d83a06c0cc1882c04e0880fc1d0360680b8130210340600b01101a02802000
def xH9 : Nat := 0x4a08082015929a4a0809a0158056326006e00e803862692864a0926e31b8c6c315869a19b866c195863e021808201b805600f8026009189a49b0c6c026402162c926c49a0c6c02c402162c926c31b00b100858844a10cb03210c8002140217ac989e62698864a1126f49b126831b8c6c1a1868519b809d026408501b806d0154025008c0217ac928449b126831b4c681a1406e00e8039008c0217a6129a0268056620128232006800208056326006e00e803862692864a0926e31b0c5619b006e015802692c18b249b0c6c02c40217a6189a4a6126c31b069900858844a10cb03210c8002140217ac98864a1126f49b0c6e31b0685021406e01b4025008c02149b0c6d31a006e00e8039008e4b07ac00567a68056ab224c862c926c49a0c6c02c402192c989e49b126831b009d0085e9a015a4b249b0c6c0085eb0015a4b04a080567a692860218056932126c31b0021ab2126c49a0c6c00864b2627926c49a0c6c027402192c0056ab2126c31b00217ac126a3268c6a31a0c561a6868219a866818f806a015802600924c862c98824a0126c49a0c6c1a0868102c40810094021932128049a06810085eb0620126a31a068019a006a015a4c8620928049b126831b068102040217ac1e980149e9c7a60c52027805200f9eb00149e9c0149e9802c809a01480220085eb07a600b201480220084c9002c806a00e80220085e9c7a69e98626988249e8c6e31b06ad1a6868219b009e026806e015805200f8026009002200864b049a0c6803240b100864c892c126831a00c900858804a00ca832000c900864b492ca4b07ac9e9a621128449b126a49a0c9231b4c6a31a06c51a1466a02d40b202c408501a8025008c02192c1eb002c80520088021ab224c849a0c6803240219321eb002c8052008802192c9e9c02780520088021ab824c849a0c680324021ab2a4b449a0c6802d4021626988231b0c5419b005600e926c49a00b101b40510085e98015a4b049a0c6c7ac189a6208c6e31b066c195063c01580220085eb07a6129a1a000557a71e984a78682195805500918b249b126831b006d00858b249b126831b406d00e40217ac06800155e9c015526a01a8056620926c49a0c6c02040217b21e9862006800149eb47ac1880314868002d805200f8c54015803a49b126801b40510085eb06200c801a000569321e984a6126831b0699195005600880217b218801a0005293812b00085ec8014802262c126819a006a00f8cb001a805200e80390088c98015803a00e1ec8620129a315126c49a006d014402149b0cb031b0c6801b40214a18c56015402149b126802d406d014402100e5ec86200c801a00055026803e62c126831a866801a803e1a600560088021195005600880214a6926a3218c82315865418f809e01b805600f80267a7189e6208c6e31b066c195063c0278056008802101598b049a8c6819a006a0159eb062c126a31a068019a006a0158c9801b803a00e189a4a1928249b8c6c315866c01b80560099e9c49a8c9e31a8c68315869e1a0866818f806a01580260091ec84a0126c31b24c8620928049b126831b06810204021621128432c0c8432000850085eb2621928449b0c6e31b068501b402192d18b6620928049b126831b06821a040b502040250084c6800e64b44a012681a0402193218c862c18981a60668014a4b462d189819a005293218c862c1898320006a014802200864b462d18983208c8002d806a01480220086ae07b81ec87ac129849a0c681a040810086acc7b31eb0633129849a0c681a040cd020402193218c86260c8019a406a01480220085eb04ac12801a00650014803e92d18b46260cb43210c8019a40b601a8052008802192d18b46260cb431506b61a6866a19a063a0091e9c627929c4a00c6e1a7868219b8652194005200f802600924c863218984a08c5419a002192d18b462612b64a08c5419a866802d402500864b462d18980085eb062012b04a00c52194003e92d1e9862d0c6a31a06b41a6063c00880217a7189e620929c4a00c521a7866e194865018f806e00faacc7b31eb04a01268033409900864c863218b06260c681a6005592d18b46260c6801546b01a6006a92d06b41a600b601a86b01a6006a008802192d06b41a6006a008802149a0021ab318cc49a00cd00864c87a612b032c069801a805292d1eb67a692b432d0c841a1006a0149ec87ac1e9803280b20085eb47a600b60268021932005200e802300864c8014803a00880219321e98324069800e80217ad1eb27ac1e9c7a618b26269882620126c31e869a1a0868019b00b6021806e015803e00e8026009002200864b432d00b6014803a008c02192d1eb67a69884321068402d805200e802200864b432400b600e80217a79e9c627988249b926c31e869e1a0866c027806e015803e00e8026009002200864e093224b04b812c803840c97ac12b203200b000824cc92c12cc4ac00cd02c5e984a680b40260020ab824b032a0c681ac64cc932a4c892d24b07b29eb27a71e9a7a6189c62112cc4a10c923150c501a7468519480cd021402500880214ac129801b405000858b249b0cb03240c6c0081eb47a71e9862c989a62092b64a7929a4a1926e31e8c5619b065602d006c01580240088020ab318cc32a0c6803364b692d1eb67a698844ad92b44a10c923150c501a1465202d80b5021402500880214ad129802d406d014002162d926c32d0c9031b00b40081e9c62798824a7926e31e8c5619b866c195809e027006c015802400880209320c5000e8022008405600e802200824b44ad0c5002d803a00880217a7189e620926e19b009e015803a008802093824c892c1e984b2069803264cc92c12b002c6ae092c12b03320ca81ac003893324ca93224b492c1eca7ac9e9c7a69e9862492cc4ad12b04a712924a10cb23270c8431a8c521ac869c1a686981a1066a033409d0214024ab30ccc32a003892da4b47ad9e9a62492b44a4928432d8c8431a8c521ad869a1a1066a02d40850092ae092c12b032a0021ab318cc32a00cd00864e093224b04b812c803840c993324b04b312b003340b1ab824b04ac0cc832a0c681ac403993324ca93224b492c1eca7ac9e9c7a69e9862492cc4a10c9c3210c543148c501a74685033408500940230086acc6330ccc32a0c68033403992da4b47ad9e9a62492b74ad12843210c543148c501a140b602d408500940230086ae092c12b032006b000e24c87a6126a1ac869a1a6066a0092acc320003892d126a1ad869a19a8024ab80c800086acc6330c800334021ab80c80ab318cc32000cd92d1eb67a68c841ad06981a118b249b0cb01a624b462d926c32d2ae092c12b049a0c8031a06b1020406800864c87a6129831b069801b1eb06200c801958081ab318cc49a0c8031a00cd020406800864b431b006c7a70656ab8126831a06c91ac466802040689321e9831b06b01a6006c1a686560264081ab318cc49a0c681b346b119a00cd020406892d1eb67a6928431b06b41a6068402d006c7a7189e6208c6e31b069e195809d020406d19b80b0026008000e066e027009802000387ac18801a000567a7005662118804a1063903200b07ad988462012841ad463902d00b0932126c49a0c6c00864b462d926c49a0c6c02d40217a6803e7a6805692ca4b07ac1e9c0086acaab224c892d24b292c0020ab2aac893224b47a60698ab2aac893224b4
def xT8 : Nat := 0x563c1f0a31aa9e05000ad50f0280056a8780c003b543c00001faa12850022d5094180136a8140000ab540600005da9a59e050ad4d2c280156a69614002b534a3c0a15a9a505002ad4d1cf02856a68e780c3b53470a0055a9a385001ad4d1c280056a68e0c00bb534706003da9a383000ed4d18f02856a68c780c3b53460a0055a9a303002ed4d10280056a6880c003b533f3c0a15a99f85002ad4cfc280056a67c78142b533e0a0055a99e1c850ad4cf0882856a67842142b533c21061da99e0f850cd4cf07c2856a6783e1423533c1f0619a99e0f800dd4cf0742856a6783a1429533c1d061da99e0e050ad4cf0542856a67826142b533c13061da99e08050ad4cf03c2a46a6781e14a3533c0f0a31a99e07850cd4cf03c2856a6781e1427533c0f0a11a99e07834cd4cf03c1966a6781e0ca3533c0f0639a99e07830dd4cf03c1866a6781e0c23533c0f001ba99e078009d4cf0302a56a6781814ab533c0c0a35a99e06050bd4cf0302856a678180c3b533c0c009da99e06002ed4cf03000f6a67818003f533c0c001da99e05850bd4cf02c2856a678160c3b533c0b001fa99e05040ad4cf0281c56a678140c3b533c0a0615a99e05030a94cf0281476a678140a2b533c0a0515299e05000ad4cf0180076a6721400ab53390a0015a99b05000ad4cd8180076a6621400ab532d06005da99585002cd4cac280146a6560c00b353280a0055a99305002a54c94280116a64a0c009b53220a0055a99085002ad4c84180176a63e1400b3531f0a0051a98f83002cd4c74280152a6381400ab53100a0055a987850068d4c3c2801c6a61e1400b3530f0a0055a987850029d4c3c280146a61e0c01b3530f060079a98783002dd4c3c180166a61e0000b7530c0a00d5a98605003ad4c3028015ea6181400ab530c06005da98600006ed4c300001f6a6180000bf530c00005da98585002bd4c2c280156a6160c00bb530b00005fa98503002ed4c28180156a6140c00aa530a05005da98502802ad4c28000156a60c0000bb52473c0a15a9239e030ed491c280156a48e0c00bb523c0f0a51a91e078508d48f03c1966a4781e0ca3523c0f0619a91e078308d48f0302956a47818142b523c0c005da91e06000ed483c280146a41e0c00b3520c0a0055a90600002ed452cf02856a28e78142b51473c061da89f9e050ad44f0e42856a2781e1523513c0f0a51a89e078508d44f03c1a66a2781e0cb3513c0f0651a89e07830cd44f03c1846a27818152b513c0c0a55a89e06050ad44f0300276a2781800bb513c0c001da887850068d443c180366a2181401ab510c0000dda81e0e851a53d1c2800d69e8e0c007b4f450a0035a7a105001ad3cf09828569e7844144b4f3c210a25a79e108316d3cf07c28a69e783e144b4f3c1f0a21a79e0f8314d3cf07c00ae9e783a144b4f3c1d0a24a79e0e8316d3cf07028969e7820146b4f3c0f0a35a79e078518d3cf03c18e69e781e0c634f3c0f0033a79e06051ad3cf03000f69e7814106b4f3c0a0535a79e05029a93c982801529e4a14008b4f220a0065a790850032d3c841801b69e3e1400d34f1f0a0061a78f830034d3c742801929e381400cb4f0f0a0071a78783003cd3c3c1801c69e181400eb4f0c00007da69e078338d34f03c18ce9a781e0c634c3c0f0671a61e078318d2cfcf028d6967820006b4b3c0c0075a59e06001ad2cf0281cd694781800eb4a3c0c0035a3a105001ad1cfcf028d68e7e14016b473f0a0075a39f85001bd1cfc2800d68e7e0c007b473f00003fa39f1e051ad1cf82801d68e784c142b473c250a15a39e12830ed1cf08418d68e783e146b473c1f0a31a39e0f831cd1cf07428d28e7838146b473c130635a39e078518d1cf03c1ac68e781e0ce3473c0f0639a39e07831ad1cf03c18ce8e781e0c63473c0f0033a39e06051ad1cf03019d48e78180c6b473c0c0635239e06005ad1cf03001d68e7818006f473c0c0035a39e05851ad1cf02c18d68e7816006f473c0a0735a39e05031ad1cf02816d28e78140ae9473c0a0536a39e05029ad1cf02814d48e78140a69473c0a0215a39e05001ad1cf01808768e780c007b470f0600f1a38600007ad1c281403d28c7e78146b463f0a0075a31e078338d18f03c18c68c78180cea463c0c0635231e06003ad18f03000d68c78140ae9463c0a0534a29e12850ad14f07c28c68a783a1469453c100a31a29e07831cd14f03c18c68a781e0c62453c0c0a35a29e050398d10f03c18c6887818146b443c0c003da19e05029a908f094285684783e146b423c1f0a31a11e0e851a508f05428d28478261469423c0f0a31a11e06051ad08f02c28d68478141069423c0a05349f9e1c851acfcf09829527e784c142b3f3c210a359f9e0f851ccfcf05428d67e781e15633f3c0f0a719f9e07851ccfcf03c28d67e781e14673f3c0f0a319f9e0783588fcf03c19c47e781e0c733f3c0f06331f9e078318cfcf03c18c47e781e00773f3c0f00339f9e06001ecfcf02814d47e781402733f3c0601391f87850078cfc3c1803c47c784c14a93e3c0f0a719f1e078518cf8f03c19c47c781e0c623d3c0a00159e9e03000ecf4280001567a1400002b3d0600005d9e8300000ecf0ec882896787642144b3c3b21062d9e1d8e0512cf0ec3c28c678761e0c733c3b0f06319e1d86051acf0ec3000f678741e0ce33c3a0f06339e1d078318cf0e498295278724c14293c39250a459e1c928502cf0e44000d678721800eb3c390c00359e1c85039acf0e04028c678701e0c733c380f06319e1c0783188f0e03028d67870140e633c362b0a199e1b158508cf0d8ac1866786c4c14293c36250a059e1b128306cf0d83c18c6786c18146b3c360c003d9e1a85029a8f0d05428d278682614693c340f0a319e1a06051acf0d02c28d67868140a693c330a00159e1983000ecf0c894291678624c14a93c31250a459e1886003acf0bcac1966785e1e0ce33c2f0600799e17128326cf0b43019d478584a14933c2c250a419e16128324cf0aca0294678564c14a13c2b250a419e15928324cf0ac3c196678561e0ca33c2b0f06511e1587830ccf0ac3c184678561e0c223c2b0c0a719e15860529cf0ac30196678561800f33c2b0c005b9e15858529cf0ac2819667856140ca33c2b0a06511e158502bc4f0ac28156a78544c14a93c29250a459e1413052a4f0a094291678501e14e33c27250a449e138e850a4f09c280152784e14002b3c26250a449e1311052a4f0987c2942784c3e142b3c261f0a119e130e850a4f098702952784c2a14a93c26150a149e1309852a4f0984c2852784c2014a93c260f0a529e13078528cf0983c2942784c1e14233c260c0ad49e1306053a4f09830295a784c1814ab3c260c0a549e1306050acf0982c295a784c1614ab3c260b0a549e1305850acf098282052784c140ea93c260a06549e130502aa4f098281452784c1400a93c25220a459e12910502cf094842916784a42140b3c2521064d9e12908306cf0947c2926784a3e14833c251f0a099e128f8502cf0947c2806784a3e0c933c251f06099e128f8005cf094742912784a3a14093c251d060d9e128e0522cf094702816784a20148b3c25100a159e12878528cf0943c290e784a1e14833c250f0a159e12878508cf0943c19a6784a1e0cb33c250f06519e12878325cf0943c1926784a1e0c333c250f06119e12878009cf094302b16784a1814cb3c250c0a559e12860523cf094302916784a18142b3c250c064d9e12860036cf094300176784a18009f3c250c004d9e1286000ecf0942c291e784a16148b3c250a08159e12850326cf094281916784a140c8a3c250a05459e1285028acf094281454784a14008b3c241f0a319e118f8518cf08c3c28c678461e0ce33c230f06319e11878019cf08c2801c6784614006b3c230a00319e1183003ccf08c1800e678443a14c93c221d0a249e1106003acf0883000d678423814cb3c211c0a259e10878338cf0843c18c67842180cea3c210c06351e1086003acf0843000d67842140ae93c210a05349e100f8518cf0807428d2783e3a14c13c1f1d0a259e0f8e85124f07c742886783e3a14413c1f1d06689e0f8e8314cf07c7418a2783e3814d33c1f1c0a619e0f8e0514cf07c702886783e2014633c1f0f0a319e0f8783188f07c3029c6783e1814633c1f0c00799e0f86001ccf07c2820c6783e140af13c1f0a05389e0f85029a8f07c2814c6783e140a623c1e1d0a349e0e88051a4f0743c29c2783a1e14693c1d0f0a309e0e8783384f0743c18c6783a1e0c613c1d0f00329e0e86053a4f0743028d2783a1410693c1d0a05349e0e078538cf0703c28c678381e0ce23c1c0f06311e0d850022cf06c280016782e1e0ce33c170f06319e0b0502ba8f0582814d4782c1400eb3c160a00359e0a0502ba8f0502814d478281400eb3c140a00359e09878338cf04c3c18c67826140ae93c130a05349e09078338cf0483c18c678241e00e73c120f00339e0905003acf0482800d678221e14e33c110f0a319e08878338cf0443c18c678221e00e73c110f00339e08078338cf0403c18c678201800eb3c100c00359e07860538cf03c3028c6781e1800f33c0f0c00759e07860038cf03c3000e6781e18006b3c0f0c00319e07858538cf03c2c28c6781e140ee33c0f0a07319e07850338cf03c2818c6781e140ae93c0f0a05719e078502b88f03c2815c2781e140a693c0f0a05319e078502988f03c2814c2781e1404a33c0f0a02119e07850038cf03c2800c6781e0e0ce23c0f0706311e078302f80f03c1816c0781e0c0af13c0f0605721e078302b88f03c1815c2781e0c0ae03c0f0605389e078302990f03c1814c4781e0c0a613c0f0605301e0783012ccf03c180946781e0c04333c0f0602119e0783003ccf03c1801c6781e0c00733c0f0600319e0782803d4f03c1401ca781e0a00e43c0f05003a9e078280194f03c1400c87818140cea3c0c0a06351e060502ba8f0302814d478181404ab3c0c0a02159e0605003acf0302800d678180400bb3c0c02001d9e0600003ecf0300000f67816140cea3c0b0a06351e058502ba8f02c2814d478140800a93c0a040014930605006a494302803161e0c0a01e0
def xO8 : Nat := 0x86686486285984f84d84884283d83683483383082f82e82a82682382381e81c81a81781581281080e80d80c80a8088078068058038007fa7f47ec7e77df7d77d67d27ca7c57c27c17bf7bd7b77b67b47b37b07a97a879b79979879579479378778478178177f77c77c77a76e76d76b76976976675975775475275174e74c74674474373d73673573473173072f72e72d72c72a72872772572472372272071d71871270c7087036ff6fc6fa6f86f76f46f26f16e96e76e46e36da6d76d46cf6cd6c56c46c16be6bb6b06ae6ad6ab6aa6a46a26a169f69e69d69a69669268f68d68968668368167e67c67a67967567267167066f66e66d66966566466366266065d65c65b65965665365265064d64c64b64864764664564464363d63863763663062f62b62661f61b61460e60c60a6045ff5fe5fc5f75f05ea5e35e05dd5d85d65d35d05cb5c95c75c55c25bd5ba5b65b35b15ac5a95a65a159e59c59759159058e58c58a58858458258158057e57b57857557156556155c55955655454b54353e53953052952251d51c51851551351150e50c4fc4f84f64f24ef4eb4e84e54e34d54d34d04ce4cc4c94c64c34c04bc4ba4ad4a94a54a149d49b49849549248f48d48a48848748448147e47b47947747647347046d46846746646546446346145c45945545445345245044f44e44c44844544344043c43543343243042c42942741941741441240e40c4013fd3fa3f83f53f03eb3e93e73e63e43e23e13e03df3db3da3d93d53cf3cf3cf3cd3cd3cb3ca3c83c83c83c63c23bd3bc3b83b73b53b13ad3a83a63a53a33a13a039f39e39d39c39b39a39939839739338f38d38c38b38938838738638538137e37d37c37937737637537236e36b36736436336236136135e35c35a35735434d34934734634534334233f33e33d33c33b33a33733633533433032b32732432332031c31931431331030f30d30c30b3083073053033013002fb2f92f72ec2ea2e82e62e42e32e12df2dd2db2d52d42d12d02cb2c62c22bd2b82b52ad2aa2a129d29729629429228e28c28b28928728228127e27b27427326f26c26b26826325f25f25f25a25325124824524424323e23b23823323123022e22922722622522121e21d21821420f20b2072042001fc1f71f31ed1ea1e81e41e21df1dc1da1d71d31d11ce1cb1c81c51bf1bb1b81b51b11ac1a61a31a019b19919619219018e18918618017b17717116d16916315f15915414f14b14814514013c13813213012a12512312011c11811611211111010f10d10a1071051010ff0fd0fb0f80f70f50f50f40f10ed0e90e40e10de0dd0da0d90d70d60d40d20cf0cc0cb0c80c60c50c30c00bd0ba0b60b50b30b20af0ac0aa0a70a30a109e09a09509308f08c08808608308308308107f07e07a07907806906606205e05c05205004b04704104003f03c03a03903703603303002c02802702402301f01b01801701501101000d009008007006005004003002000
def xH8 : Nat := 0x4a00c6a008802149a8c6a31a0c5619a063e01a805600998824a0126c31b06821a04099020402500852801a0526a31a066801a8056620928049b0c6c1a0402149a8c6819a006a01598824a0126c31b0681020402102080520148c52014803e01480520208052008802149a0c6802640210148022008589a31b8c6c19b003e31a002149a002149a92680084052008926831a0021014802231a00210158c6c4a080554a080550090055015409a01498b019a005262c0c82320006a01480227b2129831a0681020402162c0c983210c8019a406a014802262c0c5419a866818e929831b866e1948650014803e00998b04a08c5419a8668026402500858b031a8c6818f00224a60c5219b8652194063e01b803e7b2128002c409900858b031a005501a806a00880b10085eb24a60c841a1006a01480820268021026805200e80237ac98843210684014803a008803a626926e49b066c021808201b805600f803a0098022008529802640b14a0809800812b031a1eb2621129c4a60c5431406850274085009402200852860210020314003a008929802652b04a600b132c00387ac929c4a612843210c6a314868419a809d0214024008529802652b002c4cb031a00397ac929c4a10c843150c523140685027408500940230084c8000e126a19a802432000213201eb23210684626926c49a0c8031a008101a002131b006c195926831a066802c408101a1eb24a10c6c1ac0684026006c026405649b0c6c0084052314805631b00524a60021014802200f9282315005500f805649b0c6c62c066801498b0320006a01480227b2129831a0681020402162c0c8019a406a01480224a60650014803e62c128231506680085298314865000f98b031a00554a600527a6009a020805200e8023014802200e989a49b066c01b803e00e8026008a4b002c5e98626069931a1eb26210c54314068502140250088021314003a008a4b04ac00b17a6129832606980264cb000e1eb24a712843210c521a10085009002192c12b002c5e98326069932c0c6800e5eb24a10c843150c5231406850214025008c021320003849a8c800084c8049a0c8031a008101a002131b006c1959268020406c015926c31b00210208052008802149a0c68026402101480220084c6800864b07ac009a0085e9a0218021ab224c802c409800824b24a7009d0210020ab224c892caac893212b002c64b24a7009d7a6a4b292ca4b201480820148022008526831a009900840550149eb092c00217a6808600864c8ab2128200824b24a7009d4a1808400824c8ab2129892c929c02764c8ab224b24a7009d92c2ac8ab22ac801a9eb031a8c68014802200858804a0126831a002131a066831a8c6819a063c00880217ac1eb031a8c6800864c862c128049a00217ac0c9831b0c6801480220085eb032606820091898315866a195803e00980247ac129a49a8c5400940217ac00211a60680626126a195863e015803e932126802c40810085eb09320680932188032006800085eb049a926819a009a01a802193218804ac12801a040b149a866a19a009801a0024008126a19a00209320c801a024c84ac0c801a040b1932069893212801a60c6a31a008149a0c52194005200f86680159eb01a01eb031a24c84a000217ac0c680148022008589819a003e7ac126a3150021626126800f9eb01a01eb049a066801a802193218801a0526a19a00209321e9832006981a024c832006817a6002049a0c9031a00b00081e9c31e8c520270098008002002700207a600507a600527ac1e987a71e98314809c92c12687ac1e9c00880217a600500085e9801400217a600500084c9001a0038008588249e8c9431b06ad19b005501480500090022008526831a0068008526831a006800e402192c005000864b0014002100880217a60c6a31a0668026806a014802200858804a0126831a068102c408100858b0626128019a002192c18b062606680085e984a61280194009a014803a008802062c18984a00c5019a00b10085e984a00652194009a01a803a6260c681a000500084021026803a00880217a600b00261e9802c0c5002c64b002c402132400b07a71e9a7a6189a620926c31e86ad19b009c026809801b00240088020026803a00880214a400b17ac1e98320069832400b00085e9c3208c521a75e9802c00987ac1e9802c0c9002c1e9c626988249e8c6c1ab466c027009a026006c0090022008526802c4c6802c002131a00b092c002131a00b00085e9802c40997ac1e9802c4c9002c40391ac069802c006802640817a7189a620927a31b066c027409a026406d014805100f469a19a863a18e409a014802200858804a006b118e526831a00b100864b002c24b07ac00b092c1eb002c64c80144021932005100864c802c24b27a7009c7ac0c807a724c87ac00b192c9e9c02764c87ac00b192c9e9c0274c6831512984a0063c620866c01480b101a40210260054008189849a863e015805531a0c5431524b092c06550204c6a31a063c00880216260638008528019b002200812980148052008802119a0668620866c7ac188231b06547ac06800144c8200f465401540216260c8001440216260cb0320066901a4051008469801a5e987ac1e9832c005100e002101440380084c9000e1e9c7a69e98626988249b0c7a19b006c015003c00e0024008588032098986200c824ac00214a68c5419e06540150020621128249a8c863208c56198863e015805500f92b03140039008405400e00204ac00217a6065502052b019a063802000504a68c5401a405501464b07ac1e98626003d9321eb092c9e9c7ac1e9a015926c49a0c6c0084056015926c49a0c6c008589e49b126831b009d0085268008406a008528049a80207a6002049a0c9031a00207ad0c7a31480b4008003a18e809e00e80260148c520149eb062006800149ec87a618801a01eb46200c521a000b549a069801480690084054008063e31a0c54014803e315003e0158c6c31524c87a60c981a624c87a60c981a6465502040520148022008466819a0654015926c49a0c6c00858b019a005200e80527b218801a0005000840207b21ec84a600217b21880320008162c00520089298194005200f98b04a08c5400f002600f806901400210150020320863e02d4069008409c0150020621128649a8c8618f80560155ec862006800200cb000e00217b20cb000e403801a4050008405418f9ec800e403d62c0c68015403d0155ec84a60c52194003e4a7066a194865001a9298314865000f8c68008802100f92b04a0003a3260c6800e802662d0638008529c4a0066c00880204a712b0194003d014809e01480520148c98014803a0088022008406e009802200840b17b21880320068002046b0008466800858b26208c9c3260c6c19b065218e80b5021406d19a00b519a002119a0021314808519a189e19b129a315065401546540155e9c627988231b0654027403e7ac06800149e9c7ac0c6801480220085e9c31a8c680278021932128031a002192d18b44a000b50085eb031a00520088021626066800f9e9c3270c6c31a009e01480220085e9c327069e6211286315868619a865600f80260091eb049a8c540085e9c4a7926a315009d0085e9c626003e621003e92d00b502040217ac00557a71298014a4b432d1eb049a066801a802100e989a01b803e92d18803201e9c49a926819a009e01a80217b224c86200681020466801a002031a1eb2621068592d18804ad068102d466802700680081ec84a00c801a000819321ec84a00c801a606800204cb000e1eb24a712984a10c843148684021402492d0c801a000217b224c84a00c801a0408132c0c6800e5eb2321068592d12b4320068102d4c8000e126a92d06b449a0c6802040680084c6c01b065601b24b44a006b41a60c680274081015a4b462d12b44a6065092d12b44a6002092d18b4626066800858c862c066800818b419a00b400818b419a00217ac12b04a0002092d18b462600217a7129c4a0009e00824c8632189819a24b462d18984ad066802d5eb04a0003a7a7003a93218981a6066892d0668932005000864b4014002162c006862d00b401a24c86260c9801a64b401a64c8626006892d00b501a24c8626006992d00b501a64b44ad12981ad069819424b462612b4194189831a002692d06380085e9c4a0865418f1e9c4a0066c00880206210c6a315865600f80267ac0c6a18f24b402d40217a70c9e31a863c02764c819a5eb01a0003c92d0cb419a40b57a7003c92d066892d18b462606680085880014805193218c8626069819a006892d18b4626066801a24c8632189819a24b462d189832d066802d64b41ad069819a24c8632189819a64b462d189832d066902d58b402d409901a64b462d18981ad069819a129c4a0009c020005092d18b462612b419424b462d06b419a1eb04ac128092d18b419a1e9c4a71280314809e4ac1280314806962d00b402000204a71280314809d01b40694a70c529321e98632189831a066892d18b46260c6819a24b419a24b47a60c6893218c862c189892d18b462600b44a000694a7128001a8069015805600800b400806b102c40991ad40b502646b01a624b41ad069802d40b102640b502646b01a624b41ad069800800b400824b44ac0c9000812b432400b400812b032c0c9000812b432d0c9002d00204ac0cb01a624b44ad0cb400864b402d002100800b4008002002d00204ac00204ad00b400824c87a6069892d24c87a6069892d00b493224c80085eb0009002092d0cb402d64b402d40217a7009c009002093224b402d002192d00b400864c87a6069892d00b4932005100e64c81ac069801400990205eb0015403892d00b5014403992d06b41a600b4014009d0205e9c027405500e063902c00981a7863902700987ac00217a7009e00858983269880320a4c84a68c5419e065401500546271884620129a4a0926a3278c863208c6e315866218f805500fa4b44ad00b54a78c5419e0654627866c01b00540270054621128649a8c86315866218f8056015403e03200b0626926c18e00b002618b41ad40b402c189e49b069c18e009c02624c800824b44ad00b50270020932005400e003e92d12b402d409c01500384a18c57015803e9321e98326009992d24c87a6009992d00c802c009800e00b402c009800e24c87a6069892d00c802c18b41ad40b402c24c892d12b402d64c87a60c9802664b402664b4015805692ca4b27a69e98
def xT7 : Nat := 0xae781e0c0022563c251f0a01ab1e12050018d54f028140052a88e1400002b543c220a0005aa1e10850002d50f084180036a8783e140013543c1f0a0005aa1e0f850000d50f07c180026a8783e000017543c1d0a0004aa1e0e830006d50f070280016a8782014002b543c0f0a0015aa1e07850008d50f03c180066a8781814002b543c0c00001daa1e0504000ad50f028140056a8641400008b542e0600004daa1605000024d50b028000106a8580c00009354290a000045aa1385000022550943c280106a84a1e0c009354250c0a0045aa1286000026d508828000116a8421400008b54210600004daa0f85000024d507c28000106a83e0c000093541d0a000044aa0e05000022d503c28000146a81e0c0000b3540c0a000055aa060000002ed4d34f03c1846a6967e14002b534b3c0c0015a9a58800000ad4d2c30000156a6961800002b534b0a070015a9a51e06000ad4d2830000156a68e7e14002b53473c0f0611a9a39e06030a94d1cf0300056a68e78140a2953471f0a0015a9a38f850008d4d1c74280052a68e1e0c006353470f060015a9a387830008d4d1c30180154a68e180000ab53470a070015a9a38502802a54d18f03c1846a68c78180c2a53463c0c0015a9a31e05028a54d1830180154a68c180000ab53460a050054a9a20605000ad4d1030000076a67e781e1423533f3c0f0611299f9c85000ad4cfc3c280146a67e1e140063533f0f0a0011a99f8783002894cfc28140054a67c781e1423533e0f0a0051a99e1d078308d4cf0e4300056a678483e1423533c231f0a11a99e11878508d4cf08c280056a67846140023533c23060019a99e110e850254cf088300056a6784238140b533c210c0615299e1086000ad4cf084281452a678403e1423533c201d0a14a99e0f8e8502d4cf07c742812a6783e3a1403533c1f1d0a00a99e0f8e8304d4cf07c741822a6783e381413533c1f1c0a01a99e0f880508d4cf07c3c2846a6783e181423533c1f0c0019a99e0f850408d4cf07c281462a6783e140a23533c1e1d0a14a99e0e88050a54cf0743c2852a6783a1e1421533c1d0c0a14a99e0e85040a54cf074281452a678381e1423533c160a0015a99e0a05000ad4cf04c281452a6782414002b533c110f0a11a99e0806000ad4cf03c302846a6781e180033533c0f0c0015a99e07860008d4cf03c2c2846a6781e140e23533c0f0a0611a99e0785028a54cf03c281446a6781e140a21533c0f0a0011a99e078302a814cf03c181462a6781e0c0a20533c0f060019a99e0782800d54cf030281854a67818140a2a533c0c0a0015a99e0600000ed4cf02c281854a67816140a2a533910000015a99c8600002ad4cd830280056a66c1800003b53310c000055a9978300002cd4cb430180154a656181400a3532b0c000059a9958502802c54ca03c280146a64c181400a953250f060049a99286050022d4c9430000136a646140000a3532306000059a9910e85002254c8830000156a6423814008b53210c06005529908600002ad4c8428140152a63e3a140081531f1d060048a98f8e050024d4c7c70280106a63e181400a3531f0c000059a98f8502802c54c743c280142a63a181400a9531c0f0a0051a9880600002ad4c3c30280146a61e180000b3530f0c000055a98786000028d4c3c2c280146a61e140c00a3530f0a050054a98785028028d4c3c28140142a61e140000a3530f06050058a9878300002cd4c3c1400016aa618140c00aa530c0a05005529860500002ad4c3000000176a616140c00aa52473f0a0015a9239e078308d491cf0300056a48e78140a2952470c000055a9238502802a548fcf03c2846a47e781e0c22523f0f0a0051a91f87830028948f03c181540a4781e0c0a20514d3c0f0611a8a59e06000ad451cfc280056a28e781e0c2351473c0c061528a39e06000ad451cf0281452a27e781e1423513f3c0f0611289e1d078308d44f0e4300056a2781e0c0aa0513c0f060510281e0f05001a53d1c841800969e8e3e14004b4f471f0a0021a7a38f830014d3d1c3c1800c69e8e1800006b4f470a050034a7a28f850010d3d08742800929e7e1e1400634f3f0f060031279e1587830893cf09c7428129e784c3e140b4f3c261f0a01a79e130e850253cf0982820529e784c140a294f3c241f0a21a79e118f8510d3cf08c3c28869e78461e0c434f3c230f0023a79e11850012d3cf08c2800869e78460c00534f3c210f0621a79e100f8510d3cf0807428929e783e1e14434f3c1f0c0a21a79e0f860014d3cf07c2814a29e783e140a4a4f3c1f0a0521a79e0f85029093cf0787428929e783a2014494f3c1d0f0a24a79e0e87851053cf0743c18869e783a1e0c414f3c1d0f0022a79e0e86051253cf0703c28869e78381e0c424f3c0f060531279e0783029813cf03c1400c89e4e140000894f26220a0044a7930f85002053c98702801129e4c181400a94f250c0a0045a79187830030d3c8c280001869e460c0000d34f1f0c0a0061a78f86000034d3c7c281401a29e3a1e1400c14f1d0f060060a78e8605003253c703c2801869e1e0c0a00e04d3f3c0f0631269f87830019934fc3c1800c49a78561e0c224d3c12060035269e09030018d34f0480000ce9a78200c00634d3c0f060570269e07830299134f03c1814c09a781e0c04234c3f3c0f0631261e078302b8130f03c1814c0967e7818006a4b3c12000035a49e8500000ad24f4180000768e84140a0069473f3c0f0631239f9e06001a91cfc942800568e7e3e140063473f1d0a0034a39f87850018d1cfc3c1802c48e7e1e0c00e2473f0f060033239f87830018d1cfc3c1800c48e7e1e000067473f0c060035239f8600005a91cfc300001d48e7e1800006e473f0c000035a39f8600001a91cfc2c1800d48e7e1600006e473f0a060035239f8502801a91cfc281400d28e7e1404002b473f0a010031a39f8500001ad1cfc180400e48e7c781e0c62473e3c0c0035239f0783003891cf8300001d48e786e18006a473c2b0f0611239e1586032891cf0ac3018548e784c140a29473c25210605a39e128f8502d1cf0947c28068e784a3e0c13473c251d0a04a39e128e0502d1cf0943c18468e784a18002b473c250a0514a39e11830018d1cf0847418928e783e3a1449473c1f1d0a20a39e0f8e831451cf07c7028868e783e180063473c1f0a0530a39e0f85029811cf0782800d28e783a1e0c61473c1d0c0034a39e0e07831891cf0703000d48e7834140049473c12060035239e07860018d1cf03c2814c28e781e0c0a62473c0f060530a39e0783029811cf03c1808468e781e0c0063473c0f050032a39e0602801a91cf0301400d28e781804002b473c0c000035a39e0502810a51cf0281400d28e7814060069473c0a030034231f9e078318918fc3c1801c48c7856180ca2453f0f060031229e128f8500d14f0944028468a784a1e0c22453c1d100a30a29e0e878318914f0483c18c48a7824140063453c110f0631229e07830298110f0483c00c684784a3e140b423c251f0a01a11e1285040a508f0942814528478403e1461423c1f0a0830a11e0f850298508f07c2814c084782c140069423c140a0034a11e078502984fcf0e83c18c47e78724c14293f3c2b0f06111f9e130a850a4fcf0948428167e784a3e14133f3c250f0a119f9e128783088fcf08c3c18c47e78461400633f3c210f06311f9e0e8785184fcf0743c18c47e78381e14623f3c190a00299f9e0b8783188fcf04c3c18c47e78241e0c623f3c120f00331f9e088785188fcf0443c18c47e78221e00663f3c100f06311f9e078605188fcf03c3000c47e781e1614623f3c0f0a07311f9e078503188fcf03c2814c47e781e1404233f3c0f0a00319f9e078302980fcf03c1808447e781e0c00623f3c0f0500321f9e0600801c8fcf0282400c67e78140a02703d3c0f0a00119e9e0783000ccf4f03c1800467a781814002b3d3c0c00001d9e8785000028cf43c280000467a1e0c0000b33d0f060000519e878300000ccf43c180000467a18140000ab3d0c0a0000159e860000002ecf430000000767876461e0c433c3b210f06219e1d8e078510cf0ec3c1814c07874561e0c223c3a120600351e1d09030018cf0e8480000ce7874200c00633c3a0f0605701e1d078302990f0e83c1814c078741e0c04233c39261000149e1c9306002a4f0e49830005278724c140e293c39251000059e1c92860022cf0e49430001678722400006b3c38120f06311e1c09050018cf0e0443c18c478701e0c0a603c362b0c0a119e1b1586000ccf0d898302852786c4a18140b3c36250c000d9e1b09078018cf0d0582800d27868281400693c340f0a05309e1987850008cf0cc3c18006678661e0c00233c330c0a00159e198600000ecf0c89c28011278644a18008b3c31260c00549e1892860022cf0c094180126785e56180ca23c2f2b0b06511e17878302b80f0b894301914785a56180ca23c2d250c06451e1614850020cf0b09c28010278584a1814833c2c250c00499e16128502a44f0b03c1800447856501814a23c2b260c0a509e1592860520cf0ac8430194478563a1e0c223c2b120f06511e15890783088f0ac443c19447856221e0c223c2b0f0c06511e15878583288f0ac3c18154078561e0c0a203c2b0c0a06511e15858503288f0a8983c294278524a1e14833c27250c0a449e13910500224f09c80280052784e3e3a14093c271f1d0a009e138f8500204f09c7c280006784e3c1400293c270c0a00549e138502800a4f09894302912784c441800a93c26201f0a109e130f8e05204f0987c302942784c3e1410213c261f0a05109e130f8502880f09858280152784c2c1400293c26140a00549e130a05000a4f09848280152784c201800a93c260f0c0a509e13078503284f0983c281542784c1e140a213c260c0a00549e12920f8500cf0948c7c2806784a461e14033c25230a00419e1291850002cf0948c280006784a460c00933c25230600099e1291060022cf09484301914784a4218008b3c25210a05449e12900f8500cf0947c3c2806784a3e1814833c251f0c0a019e128f860024cf0947c300026784a3e140a913c251f0a05089e128f850280cf0947c281404784a3a1e14813c251d0f0a009e128e8783204f094743c1802784a3a1814893c251d0c0a049e128e078520cf094703c2806784a381e0c823c251c0f06011e1288060022cf0943c302906784a1e140c833c250f0605501e12878302880f09430281914784a18140a8a3c250c0a00459e12858503228f0907c74288278463e140a603c231d0f0a209e118e8783304f08c743c188278463a1e00453c231d0600689e118e8300144f08c3c1815c078461e0c0a603c230a0500701e11850280180f0887430019278443a1800493c211c0f06611e108e0783108f0847030019478423818004a3c201f1d0a209e0f8f0e85104f07c74402882783e3a1e14413c1f1d0f06211e0f8e8605304f07c74302882783e3a1800d13c1f1d0c00289e0f8e8504104f07c74281482783e3a140a403c1f1c0c0a611e0f8e0605108f0783c1814c0783c1e0c00623c1e0f0500321e0e878302980f06c3028011678361814000b3c180f0605701e0c078302980f0603c1401c878301e0a00643c170f0605701e0b878302980f0503c1815c078281e0c0a603c130f0605701e09878302980f0483c1815c078241e0c0a603c120f0500721e09078280190f0483c08014678241e0400233c110f0605701e08878302980f0443c1401c878221e0a00643c100f0605701e08078302980f03c301401c4781e180a00e03c0f0c0500311e07860280180f03c18140940781e0c0a04203c0f060500701e07830280180f03028100152781814080029
def xO7 : Nat := 0xb12c4b0ec2b0ac0b02beaf2b7adeb3ac2b0abeacab2acaaaa6a92a2a82a0a7e9fa769ba6a98a6297a5a94a4a90a428fa368aa2686a1685a0a809fa7c9ea799e2789e2789e2789e2769d6749ce729c26e9b26c9ae6a9a6699a6699a6699a6699a6699a6699a6699a26799e679966499264992629865f97a5c96e5a9625795a559525394e519424f9364b91e4590a419023f8f63a8e2378d6338ca318c22e8ae2a8a6288a2288a2288a2288a22889e25896258962488a208821f87e1e87a1e87a1e87a1e87a1e87a1e87a1e87a1e87a1e87a1e87a1e87a1e87a1d86e1a8661885e1685a1584e128460e8320a8260681605816058120280a02806007fdff7fdff7fdff7fdff7fdff7f5fc7edfa7e9fa7e9fa7e9fa7e9fa7e5f97ddf67d9f57d1f47d1f37cdf27c5f17bdee7b5eb7a9ea7a9ea7a9e87a1e6791e3781e0781df779dc769d9761d7755d374dd1741ce735cc72dca721c7719c6719c470dc1705c06f9bd6f1b96ddb66d9b56d5b36c9b16c1af6b5ac6adaa6a9a869da6695a3685a067d9c6659865d946458d6358d6358c631886118460d825f97a5dd755d1735c9715b56b5a9695a1675996057d5e5755d5715a55d55549515414f5394c52d4a52549521475093f4f13b4e5364cd314c12f4ad2849d244851f4751a45d1745d1545113449124451043d0e4350d4310b42909421074150440d0340d0340d02409024090240902409023fcff3f8fd3f4fc3ecfb3ecfb3e8f93e4f83dcf33c0ef3b8ed3b4eb3ace9398e6398e4388e2388e2388e2388e2388e2384e1384e137cdf37cdd374db368da35cd735cd6350d4344cf32ccb32ccb324c8320c831cc6314c3304c02fcbc2e4b62d4b52ccb22c8b22c8b12c4b12c4b12c4b12c4b12c4b12c4b12c4b02c0ae2b8ae2b4ac2b0ac2acab2acab2a8aa2a8a92a0a5290a3288a2288a2284a027c9e2789e2789e2789e2789e2789d2689925c96250932408e22c8a2288921c8620c832047f1fc7e1f87e1f47d1f47d1f47d1f47b1e4781d8751c8711bc6e1b86e1b86b1a86819c6618c6217c5c1685915c5614c52144501384d1304c1304c12c4a1284a1284a124471184611445110410fc3e0f43b0e4380e0380dc360d0320c4300c02e0b42c0a4280982508c22084210801f07c1f07c1f07c1f07c1f07c1f07c1f0741b0641704c0e0380e0380e0340c02c0a02408010000000000000
def xH7 : Nat := 0x314928031a8c6831a8c684a000213200c6c31a00520088c56195803e009926a315002100f809902040216200c8049a926819a006a6200681320068032006814a012800084052008803e49a8c5400f806a62006813200680320068131a12800084c68014802200f926a315002100f926819a006a6200681320068032006810200020014008001400210200681020008162c06684a60650194865000840201a00c6a01440240084c6a026002002652b019412b062c066862c129862c066800e8668014006901a12b0194065018e065418f066c0088c56195803e00980990084c6a18f008119a403c19a18b019a18b019a006862c066819a18b019a58b019a065019a06684a60c5262c0c6819a066831a18b0008402400800510260050020403831a8c6e4a618b019a003a19a005001a40680098c6a18f066900f18b019a006862c066862c06694a618b031a066862c00210090020014405000e0050008408002000810080050008408002000810080c6a31b92680085eb06261268008526819a0068014805119480520084654008802031a1eb07ac00207ac002100800217ac18980081eb04a61eb01a012807ac00217ac1eb07ac00817ac068001a1280626008200800550145eb07ac0098014406831480520144c53014803e009988019a068000818987ac1eb01a01eb07ac18987ac18807ac0c526200c5019e066218e863a3200c78026002031e009800800206200c5019e0650621066218e92681a6063802618800208052008802149a0c680264021620188031a066801400214a0065000e00204a0065000e403800858806200678008126a198809501540380080678620188019e002149a8c6219f065402540551940650194005119a0639194063801a00500084c5001a40517a61e987a61e98626066818e868031400217a61880020803a008802031400990084082014803a19a06680260c6819a009831a066802652981940c687a61880020803a0088c6818e0099194128019400984a006500260c6800e9280194128031400994a00650026408200e8c80026009902618801a6009802600991a600981a64099026008200e9eb07ac005119500220080c68320128031a189800e405131a0c9831a0051008526819a006801440514a012984a012984a00c980144021326067832606787a612823150c9801a4c9801a40214a08c54008002102180214a08c54008129c02752863150084008129c0274020314863a3200c780080c7800800206200c5019e0650627066218e926818e00b000e863a0274c501a00021315002000e866862c006900f002662c066801a18b062c0051014129c3260c9c62c18b031a066800e929c1940650315003a009865400880204a7065062c0c6819a0c684a00c9c32000254ac1280014529c4a00c8431a009d3261e9c4a71e9c0081e9c62600207a7188402180207ac1e9c02746807a7069c1a01e9c7ac06807a71eb07a70c9c0275eb07a70c9c0275e9c1a7068002100686261884021805102140550145eb07a71eb07a7009c014405101440517a70c9c3201e9c0275eb07a70c9c02752b04a6129c31a0c8431a1eb04a01e9c7ac1e9c7a70c807a70c807a71e9c7ac12807a71eb07a7069c0275e9c7a7128031a1eb00205e9c4a7129c4a70c9819e0c9c19e0c9819e0c9c19e129818e00b0026129c1a7063802700983260c9c7ac18987a718844a08c5402600804a18c540210080
def xT6 : Nat := 0x2b1e1292050000d511c7c28000016a88e3e14000003543c241f0a0001aa1e118f850000d50f08c3c280006a878461400000b543c230a000001aa1e1183000004d50f0807c280006a8783e1e140003543c1f0c0a0001aa1e0f86000004d50f07c28140022a8783e140a0003543c1d0f0a0000aa1e0e86050002550f0703c280006a8600c00000093542c0c0a000041aa160600000024d50b02814000122a8521e1400008354270c0a000044aa118500000020d508c1800000126a83e1814000083541f0c00000049aa0f8502800024550743c28000102a83a1814000089541c0f0a000041a9a69f8783000894d34f03c181440a6967e1800002a53473f0f06001129a39f8600000a94d1cdc30000054a68e3e3a14000953471f1d0a0000a9a3878302800814cfce83c180044a67e1e140a0022533c3a0f060510299e120f8e850054cf08c743c2802a678463a0c0011533c221d0c0004a99e108e06000294cf0807c742802a6783e3c3a1401533c1f1d100a00a99e0f8e87850054cf07c74302802a6783e3a180011533c1f1d0a0800a99e0f8e85028054cf07c70302804a6781e180a0022533c0f0c05001029918e8300002454c887430000112a642381800008a531f1d0c0a0040a98f8e8600002454c7c7030280104a61e180a0000a2530f0c0500005029239f878300089491cfc30000054a29a781e0c0a2051473f0f06001128a39f8600000a944f0e83c1814409e8e460c0000434f3f1d0f0a0020a79f8e0785001093cf0ac743c18049e784e401400094f3c271e0a0004a79e13100f850053cf0987c2814029e784c3e140a004f3c231f0a0520279e118783029013cf08c281400809e783c1e0c0a404f3c1e0f050022279e0e8783029013c9c30280001129e4c3e181400814f230f06050060271e8783000008d34fc48180000c49a7e24000000664d3f0f06020011269e8783000008d34f0ac481800449a78240c0a00604d3c1205000032269e0901000008d34f040181400c09a781e0c0a042049410a00000015a49e8783000008d24f43000000056927a140a00002947400a03000034239f928f850000d1cfc94742800128e7e4a1e0c0022473f250c000015239f8f8e85001051cfc7c300000c48e7e3e140a0060473f1a0a000024a39f8c85000010d1cfc3c300000c48e7e1e0c0a0060473f0f06020011239f878300001891cfc3c140000c88e7e180400002a473f0c01000031239f860000001a91cfc28140400c08e7e1406000068473c372b0c0011239e158903000891cf0947c3000068e784a3e140a01473c251f0a0500239e128f05000251cf094743c18028e784a3a180009473c231d060020a39e0f8f05029011cf07c782800828e783e3a180041473c1a0f060020a39e0d0600001251cf0380c0000d084784a403e1401423c251f0a0500a11e128f850280104f43c28000046827a1e0c0000223f3c25230a00019f9e128e8785004fcf094703c28047e78241e0400223d3c120f0000119e9e07830280080f4e83c180000467a241e000000a33d120f000000119e8783028000280f43c18140000407876461e0c0a403c3a2b120600111e1d09030280180f0e848140000c8787424040000233c3a10060500301e1d07830281080f0e498480000527866241e0000233c330f060500101e1913860000224f0b0a43028010478584e181400813c2b211d0c06401e1391060000224f09c807c280002784e3e3c1400013c271f0c0a00409e138f850280004f09c7c28140000784a463e140a003c25230a0500401e1291850280000f0483c1408014078241e0a040020
def xO6 : Nat := 0x993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c99264478d1224384fdfbd76e9cb86ed5a3362c172d58a952a54a952a52a542850a13a64c992a448912234485020408101e3c78f1d3664b95244070e1c3460a14204070c183060c183060c183060c18180
def xH6 : Nat := 0x314008000806601980c50314002019806601a006380200c5002000500084080020008100e403800800390144650014402031a003831a003900e00200140050020008002040810200081020408131a863c3200c800080c6a18f0c500080c800080c84021002031a863c31b863c198066018e00983140098008063c32000980200c840210080
def xT5 : Nat := 0x27208783000008938f448000000469c7a1e0c0a00204d3f1202000011269e8900000008d34f43c181400409a78240a04002049410f0600001124a0860000000a920fc34000000c48e7e4a3e180002473f251f0a0500239f8f8e86001011cfc64300000848e7e32140a0040413d120f0000111e9e09078280080f4e848000000467a741e0c0a00203d120f050000501e8907828000080f0e848140800407866241e0a0020
def xO5 : Nat := 0xedbaa9877777777765432100
def xH5 : Nat := 0x18e00680080638008063801a066819a002018e066819b0080
def xT4 : Nat := 0x4e41120011271e890288134f44814407a74240a20
def xLv10 : (Nat × Nat × (Nat → List Nat)) := (16, 10, fun i => qF (qEnt xT10 25 i) (qRead 2))
def xLv9 : (Nat × Nat × (Nat → List Nat)) := (217, 10, fun i => qF (qEnt xT9 33 i) (qRead 3))
def xLv8 : (Nat × Nat × (Nat → List Nat)) := (716, 9, fun i => qF (qEnt xT8 41 i) (qRead 4))
def xLv7 : (Nat × Nat × (Nat → List Nat)) := (689, 8, fun i => qF (qEnt xT7 49 i) (qRead 5))
def xLv6 : (Nat × Nat × (Nat → List Nat)) := (183, 7, fun i => qF (qEnt xT6 57 i) (qRead 6))
def xLv5 : (Nat × Nat × (Nat → List Nat)) := (23, 6, fun i => qF (qEnt xT5 57 i) (qRead 6))
def xLv4 : (Nat × Nat × (Nat → List Nat)) := (4, 5, fun i => qF (qEnt xT4 41 i) (qRead 4))
def xLevels : (Nat → (Nat × Nat × (Nat → List Nat)))
  | 10 => xLv10
  | 9 => xLv9
  | 8 => xLv8
  | 7 => xLv7
  | 6 => xLv6
  | 5 => xLv5
  | 4 => xLv4
  | _ => (0, 0, fun _ => [])
def xMemo : (Nat → (Nat × Nat × (Nat → List Nat))) := fun _ => (0, 0, fun _ => [])
def xHints : (Nat → Nat → Nat → Nat)
  | 10, i, token => qHint 2 3 xT10 25 xT9 33 9 217 xO10 8 xH10 6 i token
  | 9, i, token => qHint 3 4 xT9 33 xT8 41 11 716 xO9 11 xH9 6 i token
  | 8, i, token => qHint 4 5 xT8 41 xT7 49 11 689 xO8 12 xH8 5 i token
  | 7, i, token => qHint 5 6 xT7 49 xT6 57 9 183 xO7 10 xH7 3 i token
  | 6, i, token => qHint 6 6 xT6 57 xT5 57 6 23 xO6 7 xH6 2 i token
  | 5, i, token => qHint 6 4 xT5 57 xT4 41 4 4 xO5 4 xH5 2 i token
  | _, _, _ => 0
noncomputable def xCk10 := kwCheckNodeIn false xStockF xMaps xLv10 xLv9 (0, 0, fun _ => []) (xHints 10) 10
theorem b10_0 : treeBlock 0 9 xCk10 = true := by decide +kernel
theorem b10_9 : treeBlock 9 7 xCk10 = true := by decide +kernel
theorem xV10 : treeBlock 0 16 xCk10 = true :=
  tA 9 7 xCk10 b10_0 b10_9
noncomputable def xCk9 := kwCheckNodeIn false xStockF xMaps xLv9 xLv8 (0, 0, fun _ => []) (xHints 9) 9
theorem b9_0 : treeBlock 0 15 xCk9 = true := by decide +kernel
theorem b9_15 : treeBlock 15 17 xCk9 = true := by decide +kernel
theorem b9_32 : treeBlock 32 25 xCk9 = true := by decide +kernel
theorem b9_57 : treeBlock 57 20 xCk9 = true := by decide +kernel
theorem b9_77 : treeBlock 77 18 xCk9 = true := by decide +kernel
theorem b9_95 : treeBlock 95 17 xCk9 = true := by decide +kernel
theorem b9_112 : treeBlock 112 14 xCk9 = true := by decide +kernel
theorem b9_126 : treeBlock 126 20 xCk9 = true := by decide +kernel
theorem b9_146 : treeBlock 146 23 xCk9 = true := by decide +kernel
theorem b9_169 : treeBlock 169 20 xCk9 = true := by decide +kernel
theorem b9_189 : treeBlock 189 18 xCk9 = true := by decide +kernel
theorem b9_207 : treeBlock 207 10 xCk9 = true := by decide +kernel
theorem xV9 : treeBlock 0 217 xCk9 = true :=
  tA 207 10 xCk9 (tA 189 18 xCk9 (tA 169 20 xCk9 (tA 146 23 xCk9 (tA 126 20 xCk9 (tA 112 14 xCk9 (tA 95 17 xCk9 (tA 77 18 xCk9 (tA 57 20 xCk9 (tA 32 25 xCk9 (tA 15 17 xCk9 b9_0 b9_15) b9_32) b9_57) b9_77) b9_95) b9_112) b9_126) b9_146) b9_169) b9_189) b9_207
noncomputable def xCk8 := kwCheckNodeIn false xStockF xMaps xLv8 xLv7 (0, 0, fun _ => []) (xHints 8) 8
theorem b8_0 : treeBlock 0 36 xCk8 = true := by decide +kernel
theorem b8_36 : treeBlock 36 35 xCk8 = true := by decide +kernel
theorem b8_71 : treeBlock 71 45 xCk8 = true := by decide +kernel
theorem b8_116 : treeBlock 116 32 xCk8 = true := by decide +kernel
theorem b8_148 : treeBlock 148 41 xCk8 = true := by decide +kernel
theorem b8_189 : treeBlock 189 33 xCk8 = true := by decide +kernel
theorem b8_222 : treeBlock 222 34 xCk8 = true := by decide +kernel
theorem b8_256 : treeBlock 256 37 xCk8 = true := by decide +kernel
theorem b8_293 : treeBlock 293 43 xCk8 = true := by decide +kernel
theorem b8_336 : treeBlock 336 39 xCk8 = true := by decide +kernel
theorem b8_375 : treeBlock 375 50 xCk8 = true := by decide +kernel
theorem b8_425 : treeBlock 425 53 xCk8 = true := by decide +kernel
theorem b8_478 : treeBlock 478 43 xCk8 = true := by decide +kernel
theorem b8_521 : treeBlock 521 46 xCk8 = true := by decide +kernel
theorem b8_567 : treeBlock 567 51 xCk8 = true := by decide +kernel
theorem b8_618 : treeBlock 618 43 xCk8 = true := by decide +kernel
theorem b8_661 : treeBlock 661 41 xCk8 = true := by decide +kernel
theorem b8_702 : treeBlock 702 14 xCk8 = true := by decide +kernel
theorem xV8 : treeBlock 0 716 xCk8 = true :=
  tA 702 14 xCk8 (tA 661 41 xCk8 (tA 618 43 xCk8 (tA 567 51 xCk8 (tA 521 46 xCk8 (tA 478 43 xCk8 (tA 425 53 xCk8 (tA 375 50 xCk8 (tA 336 39 xCk8 (tA 293 43 xCk8 (tA 256 37 xCk8 (tA 222 34 xCk8 (tA 189 33 xCk8 (tA 148 41 xCk8 (tA 116 32 xCk8 (tA 71 45 xCk8 (tA 36 35 xCk8 b8_0 b8_36) b8_71) b8_116) b8_148) b8_189) b8_222) b8_256) b8_293) b8_336) b8_375) b8_425) b8_478) b8_521) b8_567) b8_618) b8_661) b8_702
noncomputable def xCk7 := kwCheckNodeIn false xStockF xMaps xLv7 xLv6 (0, 0, fun _ => []) (xHints 7) 7
theorem b7_0 : treeBlock 0 65 xCk7 = true := by decide +kernel
theorem b7_65 : treeBlock 65 67 xCk7 = true := by decide +kernel
theorem b7_132 : treeBlock 132 76 xCk7 = true := by decide +kernel
theorem b7_208 : treeBlock 208 74 xCk7 = true := by decide +kernel
theorem b7_282 : treeBlock 282 79 xCk7 = true := by decide +kernel
theorem b7_361 : treeBlock 361 75 xCk7 = true := by decide +kernel
theorem b7_436 : treeBlock 436 78 xCk7 = true := by decide +kernel
theorem b7_514 : treeBlock 514 78 xCk7 = true := by decide +kernel
theorem b7_592 : treeBlock 592 80 xCk7 = true := by decide +kernel
theorem b7_672 : treeBlock 672 17 xCk7 = true := by decide +kernel
theorem xV7 : treeBlock 0 689 xCk7 = true :=
  tA 672 17 xCk7 (tA 592 80 xCk7 (tA 514 78 xCk7 (tA 436 78 xCk7 (tA 361 75 xCk7 (tA 282 79 xCk7 (tA 208 74 xCk7 (tA 132 76 xCk7 (tA 65 67 xCk7 b7_0 b7_65) b7_132) b7_208) b7_282) b7_361) b7_436) b7_514) b7_592) b7_672
noncomputable def xCk6 := kwCheckNodeIn false xStockF xMaps xLv6 xLv5 (0, 0, fun _ => []) (xHints 6) 6
theorem b6_0 : treeBlock 0 108 xCk6 = true := by decide +kernel
theorem b6_108 : treeBlock 108 75 xCk6 = true := by decide +kernel
theorem xV6 : treeBlock 0 183 xCk6 = true :=
  tA 108 75 xCk6 b6_0 b6_108
noncomputable def xCk5 := kwCheckNodeIn false xStockF xMaps xLv5 xLv4 (0, 0, fun _ => []) (xHints 5) 5
theorem b5_0 : treeBlock 0 23 xCk5 = true := by decide +kernel
noncomputable def xCk4 := kwCheckNodeIn false xStockF xMaps xLv4 (0, 0, fun _ => []) (0, 0, fun _ => []) (xHints 4) 4
theorem b4_0 : treeBlock 0 4 xCk4 = true := by decide +kernel
theorem xCert : ∀ fuel ≤ 10, treeBlock 0 (kwTableSize (xLevels fuel)) (kwCheckNode false xStockF xMaps xLevels xMemo xHints fuel) = true := by
  intro fuel cap
  interval_cases fuel
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact b4_0
  · exact b5_0
  · exact xV6
  · exact xV7
  · exact xV8
  · exact xV9
  · exact xV10
theorem xMemoCert : ∀ fuel ≤ 10, treeBlock 0 (kwTableSize (xMemo fuel)) (kwCheckMemo xMemo fuel) = true :=
  fun _ _ => rfl
def xRows (i : Fin 24) : Fin 4 × Fin 5 :=
  ([(0, 0), (0, 2), (0, 4), (1, 1), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 3), (3, 4), (1, 1), (0, 1), (0, 3), (1, 0), (1, 2), (1, 3), (1, 4), (2, 4), (3, 1), (3, 2), (1, 0), (1, 4), (2, 4)] : List (Fin 4 × Fin 5)).getD i.val (0, 0)
def xBase : List (BitVec 24) := [12295, 6539272, 8650992, 1574656, 2113809, 530472, 1081410, 74368, 12977156]
def xBaseN : List Nat := [12295, 6539272, 8650992, 1574656, 2113809, 530472, 1081410, 74368, 12977156]
theorem xInputs : ∀ i : Fin 24, xBase.map (fun w => w.getLsbD i.val) =
    PEqualNP.Represents.oneEach (xRows i).1 (xRows i).2 := by decide +kernel
theorem xCells : ∀ (u : Fin 4) (v : Fin 5), ∃ i : Fin 24, xRows i = (u, v) := by decide +kernel
theorem xGoal : ∀ i : Fin 24, (4095 : BitVec 24).getLsbD i.val =
    (fun (u : Fin 4) (v : Fin 5) => Nat.testBit 834645 (5 * u.val + v.val)) (xRows i).1 (xRows i).2 := by decide +kernel
theorem xStockSub : ∀ w ∈ xStockF, w ∈ xBaseN ∨ w ∈ xForb := by decide +kernel
theorem xBankMasked : ∀ w ∈ xBaseN, Masked 16777215 w := by
  unfold Masked
  decide +kernel
def xTab0_2 : Fin 4 → Fin 5 → Bool := fun i _ => decide (i.val = 0 ∨ i.val = 2)
theorem xS0_2 : ∀ i : Fin 24, (8663287 : BitVec 24).getLsbD i.val = xTab0_2 (xRows i).1 (xRows i).2 := by decide +kernel
def xTab0_5 : Fin 4 → Fin 5 → Bool := fun i j => decide (i.val = 0 ∨ j.val = 1)
theorem xS0_5 : ∀ i : Fin 24, (538671 : BitVec 24).getLsbD i.val = xTab0_5 (xRows i).1 (xRows i).2 := by decide +kernel
def xTab2_3 : Fin 4 → Fin 5 → Bool := fun i _ => decide (i.val = 2 ∨ i.val = 3)
theorem xS2_3 : ∀ i : Fin 24, (10225648 : BitVec 24).getLsbD i.val = xTab2_3 (xRows i).1 (xRows i).2 := by decide +kernel
def xTab2_8 : Fin 4 → Fin 5 → Bool := fun i j => decide (i.val = 2 ∨ j.val = 4)
theorem xS2_8 : ∀ i : Fin 24, (12977396 : BitVec 24).getLsbD i.val = xTab2_8 (xRows i).1 (xRows i).2 := by decide +kernel
def xTab3_5 : Fin 4 → Fin 5 → Bool := fun i j => decide (i.val = 3 ∨ j.val = 1)
theorem xS3_5 : ∀ i : Fin 24, (1580840 : BitVec 24).getLsbD i.val = xTab3_5 (xRows i).1 (xRows i).2 := by decide +kernel
theorem xCirc (C : PEqualNP.CircuitLowerBounds.Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hs : C.size ≤ 12) (hr : PEqualNP.Represents.Represents (fun (u : Fin 4) (v : Fin 5) => Nat.testBit 834645 (5 * u.val + v.val)) C) :
    ∃ vs : List Nat, MonoBuilds 16777215 xBaseN vs ∧ vs.length ≤ 12 ∧
      AvailableWord 16777215 (vs ++ xBaseN) 4095 ∧
      (∀ (z : BitVec 24) (k : Nat), (C.gates.foldl repStep xBase).getD k 0 = z → z ≠ 0 →
        z.toNat ∉ xBaseN → z.toNat ∈ vs) ∧
      (∀ z : BitVec 24, z.toNat ∈ vs → ∃ k, (C.gates.foldl repStep xBase).getD k 0 = z) := by
  obtain ⟨vs, len, build, eqn⟩ := repExact xBase C.gates hm
  have eqn2 : (C.gates.foldl repStep xBase).map BitVec.toNat = xBaseN ++ vs := eqn
  have inVs : ∀ (z : BitVec 24) (k : Nat), (C.gates.foldl repStep xBase).getD k 0 = z → z ≠ 0 →
      z.toNat ∉ xBaseN → z.toNat ∈ vs := by
    intro z k h hz hb
    have m := wireIn _ k z h hz
    rw [eqn2] at m
    exact (List.mem_append.mp m).resolve_left hb
  refine ⟨vs, build, ?_, ?_, inVs, ?_⟩
  · have h : C.gates.length ≤ 12 := hs
    omega
  · have e := wireWord xRows xBase xInputs C.gates hm _ (4095 : BitVec 24) xGoal C.output hr
    have m := inVs _ _ e (by decide) (by decide)
    exact Or.inr (Or.inr (List.mem_append_left _ m))
  · intro z hz
    exact wireAt _ z (by rw [eqn2]; exact List.mem_append_right _ hz)
theorem xBound (C : PEqualNP.CircuitLowerBounds.Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (z : BitVec 24) (k : Nat) (h : (C.gates.foldl repStep xBase).getD k 0 = z) (hz : z ≠ 0) :
    k < 9 + C.size := by
  obtain ⟨vs, len, -, eqn⟩ := repExact xBase C.gates hm
  have e := congrArg List.length eqn
  simp only [List.length_map, List.length_append] at e
  have hlt : k < (C.gates.foldl repStep xBase).length := by
    rw [List.getD_eq_getElem?_getD] at h
    cases member : (C.gates.foldl repStep xBase)[k]? with
    | none =>
      rw [member] at h
      exact absurd h.symm hz
    | some w =>
      obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp member
      exact hk
  have hb : xBase.length = 9 := rfl
  have hc : C.size = C.gates.length := rfl
  omega
def tHint (pack cnt token : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j ih =>
    qF (qEnt pack 30 j) fun e =>
      cond (Nat.beq (Nat.shiftRight e 18) token) (Nat.land e 262143) ih) cnt
def xAll0 : List Nat := [12295, 74368, 530472, 538671, 1081410, 1574656, 2113809, 6539272, 8650992, 12977156, 12977396]
def xTopH0 : Nat := 0x7fb00485fe801e26fb00405be801c25ff003857f801a25fb003057e801825f7001853fc00a14fe005893ec00814fa005093dc00413fb00004fe80022
theorem xValid0 : kwStateValid xAll0 = true := by decide +kernel
theorem xTop0 : treeBlock 0 (2 ^ xAll0.length) (fun token =>
    kwClosed xMaps (xLevels 10) (xMemo 10) (10, rootWords xAll0 token, [])
      (some (tHint xTopH0 16 token))) = true := by decide +kernel
theorem xLeaf0 (vs : List Nat) (build : MonoBuilds 16777215 xBaseN vs)
    (hin : ∀ z ∈ ([538671, 12977396] : List Nat), z ∈ vs) (avoid : ∀ v ∈ vs, v ∉ xForb)
    (hit : AvailableWord 16777215 (vs ++ xBaseN) 4095) (size : vs.length ≤ 12) : False := by
  refine leafClose (stockF := xStockF) (forb := xForb) (fuel := 10) (hint := tHint xTopH0 16)
    xAutos xMasked xCert xMemoCert xValid0 xTop0 [538671, 12977396] xStockSub xBankMasked
    (by decide +kernel) build (by decide +kernel) hin ?_ avoid hit (by simpa using size)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨12295, 530472, Or.inr (Or.inr (by decide +kernel)), Or.inr (Or.inr (by decide +kernel)), Or.inr (by decide +kernel)⟩
  · exact ⟨8650992, 12977156, Or.inr (Or.inr (by decide +kernel)), Or.inr (Or.inr (by decide +kernel)), Or.inr (by decide +kernel)⟩
def xAll1 : List Nat := [12295, 74368, 530472, 1081410, 1574656, 1580840, 2113809, 6539272, 8650992, 12977156, 12977396]
def xTopH1 : Nat := 0x7fb00489fac01e16fb00409bac01c15ff003897ec00c25ef006857ac01815df001853fc00a24fb002093bc01614eb0050537c00413fb00008fac0021
theorem xValid1 : kwStateValid xAll1 = true := by decide +kernel
theorem xTop1 : treeBlock 0 (2 ^ xAll1.length) (fun token =>
    kwClosed xMaps (xLevels 10) (xMemo 10) (10, rootWords xAll1 token, [])
      (some (tHint xTopH1 16 token))) = true := by decide +kernel
theorem xLeaf1 (vs : List Nat) (build : MonoBuilds 16777215 xBaseN vs)
    (hin : ∀ z ∈ ([1580840, 12977396] : List Nat), z ∈ vs) (avoid : ∀ v ∈ vs, v ∉ xForb)
    (hit : AvailableWord 16777215 (vs ++ xBaseN) 4095) (size : vs.length ≤ 12) : False := by
  refine leafClose (stockF := xStockF) (forb := xForb) (fuel := 10) (hint := tHint xTopH1 16)
    xAutos xMasked xCert xMemoCert xValid1 xTop1 [1580840, 12977396] xStockSub xBankMasked
    (by decide +kernel) build (by decide +kernel) hin ?_ avoid hit (by simpa using size)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨1574656, 530472, Or.inr (Or.inr (by decide +kernel)), Or.inr (Or.inr (by decide +kernel)), Or.inr (by decide +kernel)⟩
  · exact ⟨8650992, 12977156, Or.inr (Or.inr (by decide +kernel)), Or.inr (Or.inr (by decide +kernel)), Or.inr (by decide +kernel)⟩
end PEqualNP.Outside.L_meta_123062
open PEqualNP.Outside.L_meta_123062 in
theorem PEqualNP.Outside.L_meta_123062 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 9 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 4) (j : Fin 5) => Nat.testBit 834645 (5 * i.val + j.val)) C ∧
  (let seen := fun (W : Fin 4 → Fin 5 → Bool) =>
     ∃ k : Fin (9 + C.size), PEqualNP.Represents.Represents W ⟨C.gates, k.val⟩
   ¬ (seen (fun i _ => decide (i.val = 0 ∨ i.val = 2)) ∨
     seen (fun i _ => decide (i.val = 2 ∨ i.val = 3))) ∧
   (seen (fun i j => decide (i.val = 0 ∨ j.val = 1)) ∨
     seen (fun i j => decide (i.val = 3 ∨ j.val = 1))) ∧
   seen (fun i j => decide (i.val = 2 ∨ j.val = 4)))) := by
  rintro ⟨C, hm, -, hs, hr, hc⟩
  obtain ⟨hx1, h1, h2⟩ := hc
  obtain ⟨vs, build, size, hit, inVs, atVs⟩ := xCirc C hm hs hr
  have avoid : ∀ v ∈ vs, v ∉ xForb := by
    intro v hv hf
    simp only [xForb, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · obtain ⟨k, hk⟩ := atVs (8663287 : BitVec 24) hv
      exact hx1 (Or.inl ⟨⟨k, xBound C hm _ k hk (by decide)⟩, wireRep xRows xBase xInputs C.gates hm xTab0_2 _ xS0_2 xCells k hk⟩)
    · obtain ⟨k, hk⟩ := atVs (10225648 : BitVec 24) hv
      exact hx1 (Or.inr ⟨⟨k, xBound C hm _ k hk (by decide)⟩, wireRep xRows xBase xInputs C.gates hm xTab2_3 _ xS2_3 xCells k hk⟩)
  rcases h1 with ⟨k1, hr1⟩ | ⟨k1, hr1⟩
  · rcases h2 with ⟨k2, hr2⟩
    · refine xLeaf0 vs build ?_ avoid hit size
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact inVs (538671 : BitVec 24) k1.val (wireWord xRows xBase xInputs C.gates hm xTab0_5 _ xS0_5 k1.val hr1) (by decide) (by decide +kernel)
      · exact inVs (12977396 : BitVec 24) k2.val (wireWord xRows xBase xInputs C.gates hm xTab2_8 _ xS2_8 k2.val hr2) (by decide) (by decide +kernel)
  · rcases h2 with ⟨k2, hr2⟩
    · refine xLeaf1 vs build ?_ avoid hit size
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact inVs (1580840 : BitVec 24) k1.val (wireWord xRows xBase xInputs C.gates hm xTab3_5 _ xS3_5 k1.val hr1) (by decide) (by decide +kernel)
      · exact inVs (12977396 : BitVec 24) k2.val (wireWord xRows xBase xInputs C.gates hm xTab2_8 _ xS2_8 k2.val hr2) (by decide) (by decide +kernel)
