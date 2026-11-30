import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_59711

def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)

def Below (a b : Bool) : Prop := a = true → b = true
inductive VLe : List Bool → List Bool → Prop where
  | nil : VLe [] []
  | cons {a b A B} : Below a b → VLe A B → VLe (a :: A) (b :: B)
theorem VLe.atWire {A B : List Bool} (h : VLe A B) (i : ℕ) :
    Below (A.getD i false) (B.getD i false) := by
  induction h generalizing i with
  | nil => simp [Below]
  | cons hab h ih => cases i with
    | zero => exact hab
    | succ i => exact ih i

theorem VLe.snoc {A B : List Bool} (h : VLe A B) {a b : Bool} (v : Below a b) :
    VLe (A ++ [a]) (B ++ [b]) := by
  induction h with
  | nil => exact .cons v .nil
  | cons h _ ih => exact .cons h ih

theorem vecLe {n : ℕ} (x y : Fin n → Bool) (h : ∀ i, Below (x i) (y i)) :
    VLe (List.ofFn x) (List.ofFn y) := by
  induction n with
  | zero => simp [VLe.nil]
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact .cons (h 0) (ih _ _ (fun i => h i.succ))

def gateVal (g : Gate) (a : List Bool) : Bool :=
  g.op.eval (g.inputs.map (fun i => a.getD i false))

def setSign (b : Bool) (g : Gate) : Gate :=
  match g.op with
  | .not => if b then ⟨.and, []⟩ else ⟨.or, []⟩
  | _ => g

def readAs (b : Bool) (C : Circuit) : Circuit := ⟨C.gates.map (setSign b), C.output⟩
def AO (g : Gate) := (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2
def Signed (g : Gate) := (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

theorem legalSet {g : Gate} (h : Signed g) (b : Bool) : AO (setSign b g) := by
  rcases g with ⟨op,ins⟩
  rcases h with ⟨h,d⟩
  rcases h with rfl | rfl | rfl <;> cases b <;>
    simp_all [setSign,AO]

theorem gateLe {A B} (h : VLe A B) {g : Gate} (good : AO g) :
    Below (gateVal g A) (gateVal g B) := by
  rcases g with ⟨op,ins⟩
  rcases good.1 with rfl | rfl
  · simp only [Below,gateVal,GateOp.eval,List.all_eq_true,List.mem_map,id_eq]
    intro all b hb
    rcases hb with ⟨i,hi,rfl⟩
    exact h.atWire i (all _ ⟨i,hi,rfl⟩)
  · simp only [Below,gateVal,GateOp.eval,List.any_eq_true,List.mem_map,id_eq]
    rintro ⟨b,⟨i,h1,rfl⟩,ht⟩
    exact ⟨_,⟨i,h1,rfl⟩,h.atWire i ht⟩

theorem foldLe (gs : List Gate) (f h : Gate → Gate) (A B : List Bool) (hab : VLe A B)
    (H : ∀ g ∈ gs, ∀ a b, VLe a b → Below (gateVal (f g) a) (gateVal (h g) b)) :
    VLe ((gs.map f).foldl (fun w g => w ++ [gateVal g w]) A)
        ((gs.map h).foldl (fun w g => w ++ [gateVal g w]) B) := by
  induction gs generalizing A B with
  | nil => exact hab
  | cons g gs ih =>
    apply ih _ _ (hab.snoc (H g (by simp) _ _ hab))
    exact fun u hu => H u (by simp [hu])

theorem endpoints (C : Circuit) (good : ∀ g ∈ C.gates, Signed g) (x y : Fin 8 → Bool)
    (xy : ∀ i, Below (x i) (y i)) :
    Below ((readAs false C).eval (List.ofFn x)) (C.eval (List.ofFn y)) ∧
    Below (C.eval (List.ofFn x)) ((readAs true C).eval (List.ofFn y)) ∧
    ∀ b, Below ((readAs b C).eval (List.ofFn x)) ((readAs b C).eval (List.ofFn y)) := by
  have hb := vecLe x y xy
  constructor
  · have ht := foldLe C.gates (setSign false) id _ _ hb (by
      intro g hg A B H
      rcases (good g hg).1 with hh | hh | hh
      · simpa [setSign,hh] using gateLe H (g := g) ⟨Or.inl hh,(good g hg).2⟩
      · simpa [setSign,hh] using gateLe H (g := g) ⟨Or.inr hh,(good g hg).2⟩
      · simp [setSign,hh,Below,gateVal,GateOp.eval])
    simpa [readAs,Circuit.eval,Circuit.wires,gateVal] using ht.atWire C.output
  constructor
  · have ht := foldLe C.gates id (setSign true) _ _ hb (by
      intro g hg A B H
      rcases (good g hg).1 with hh | hh | hh
      · simpa [setSign,hh] using gateLe H (g := g) ⟨Or.inl hh,(good g hg).2⟩
      · simpa [setSign,hh] using gateLe H (g := g) ⟨Or.inr hh,(good g hg).2⟩
      · simp [setSign,hh,Below,gateVal,GateOp.eval])
    simpa [readAs,Circuit.eval,Circuit.wires,gateVal] using ht.atWire C.output
  · intro b
    have ht := foldLe C.gates (setSign b) (setSign b) _ _ hb (by
      intro g hg A B H
      exact gateLe H (legalSet (good _ hg) b))
    simpa [readAs,Circuit.eval,Circuit.wires,gateVal] using ht.atWire C.output

def yesRows : List ℕ := [5, 10, 17, 18, 20, 33, 34, 40, 65, 68, 72, 96, 129, 130, 132, 136, 144, 160, 192]
def noRows : List ℕ := [3, 6, 9, 12, 24, 36, 48, 66, 80, 128]
def bits (w : ℕ) (i : Fin 8) : Bool := w.testBit i.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem extremal : (∀ x : Fin 8 → Bool, target x = true →
    ∃ w ∈ yesRows, ∀ i, bits w i = true → x i = true) ∧
    (∀ x : Fin 8 → Bool, target x = false →
    ∃ w ∈ noRows, ∀ i, x i = true → bits w i = true) := by decide +kernel

theorem clampTest (C : Circuit) (good : ∀ g ∈ C.gates, Signed g)
    (exactC : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target x) (b : Bool)
    (tests : ∀ w ∈ (if b then noRows else yesRows),
      (readAs b C).eval (List.ofFn (bits w)) = !b) :
    (readAs b C).gates.length = C.gates.length ∧
    (∀ g ∈ (readAs b C).gates, AO g) ∧
    ∀ x : Fin 8 → Bool, (readAs b C).eval (List.ofFn x) = target x := by
  refine ⟨by simp [readAs], ?_, ?_⟩
  · intro g hg
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
    exact legalSet (good z hz) b
  intro x
  have sandwich := endpoints C good x x (fun _ h => h)
  cases b <;> cases hv : target x with
  | false =>
    first
    | have H := sandwich.1
      by_contra hh
      have t : (readAs false C).eval (List.ofFn x) = true := by cases h : (readAs false C).eval (List.ofFn x) <;> simp_all
      have h := H t
      rw [exactC,hv] at h
      contradiction
    | obtain ⟨w,hw,hx⟩ := extremal.2 x hv
      have hm := (endpoints C good x (bits w) hx).2.2 true
      have hz := tests w hw
      cases h : (readAs true C).eval (List.ofFn x) <;> simp_all [Below]
  | true =>
    first
    | obtain ⟨w,hw,hx⟩ := extremal.1 x hv
      exact (endpoints C good (bits w) x hx).2.2 false (tests w hw)
    | exact sandwich.2.1 ((exactC x).trans hv)



def rawGate (isOr : Bool) (i j : Fin 8) : Gate :=
  ⟨if isOr then .or else .and, [i.val, j.val]⟩

def patchGate (r g : Gate) : Gate := match g.op with
  | .not => r
  | _ => g

def patched (C : Circuit) (r : Gate) : Circuit :=
  ⟨C.gates.map (patchGate r), C.output⟩

theorem raw_read (x : Fin 8 → Bool) (t : List Bool) (b : Bool) (i j : Fin 8) :
    gateVal (rawGate b i j) (List.ofFn x ++ t) =
    gateVal (rawGate b i j) (List.ofFn x) := by
  have hi : i.val < (List.ofFn x).length := by simpa using i.isLt
  have hj : j.val < (List.ofFn x).length := by simpa using j.isLt
  simp only [gateVal, rawGate, List.map_cons, List.map_nil,
    List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hj]

def rowBefore (d : Bool) (i j : Fin 8) : ℕ :=
  (if d then [0, 6, 4, 12, 16, 32, 64, 128, 9, 0, 12, 8, 16, 32, 80, 128, 1, 3, 0, 9, 16, 48, 64, 128, 3, 2, 6, 0, 48, 32, 64, 128, 1, 2, 4, 9, 0, 36, 66, 128, 1, 2, 6, 8, 24, 0, 64, 128, 1, 3, 4, 8, 24, 32, 0, 128, 1, 2, 4, 8, 16, 32, 64, 0] else [4, 4, 16, 4, 4, 4, 4, 4, 8, 8, 8, 16, 8, 8, 8, 8, 16, 1, 1, 1, 1, 1, 1, 1, 2, 32, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1] : List ℕ).getD (8*i.val+j.val) 0

def rowAfter (d : Bool) (i j : Fin 8) := rowBefore d i j ||| 2^i.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem collisionRows : ∀ (d : Bool) (i j : Fin 8), i ≠ j →
    let x := bits (rowBefore d i j)
    let y := bits (rowAfter d i j)
    target x = false ∧ target y = true ∧ (∀ k, k ≠ i → x k = y k) ∧
      gateVal (rawGate d i j) (List.ofFn x) = gateVal (rawGate d i j) (List.ofFn y) ∧
      gateVal (rawGate d j i) (List.ofFn x) = gateVal (rawGate d j i) (List.ofFn y) := by decide +kernel

def runWords (gs : List Gate) (ws : List Bool) : List Bool :=
  gs.foldl (fun a g => a ++ [gateVal g a]) ws

theorem sameTape (x y : Fin 8 → Bool) (gs : List Gate)
    (agree : ∀ g ∈ gs, ∀ t, gateVal g (List.ofFn x ++ t) = gateVal g (List.ofFn y ++ t)) :
    ∀ t, ∃ u, runWords gs (List.ofFn x ++ t) = List.ofFn x ++ u ∧
      runWords gs (List.ofFn y ++ t) = List.ofFn y ++ u := by
  induction gs with
  | nil => intro t; exact ⟨t,rfl,rfl⟩
  | cons g gs ih =>
    intro t
    obtain ⟨u,hx,hy⟩ := ih (fun a ha => agree a (List.mem_cons_of_mem _ ha)) (t ++ [gateVal g (List.ofFn x ++ t)])
    refine ⟨u,?_,?_⟩
    · simpa only [runWords,List.foldl_cons,List.append_assoc] using hx
    · rw [agree g List.mem_cons_self t] at hy
      simpa only [runWords,List.foldl_cons,List.append_assoc] using hy

theorem output_not_raw (C : Circuit) (faith : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target x)
    (i : Fin 8) : C.output ≠ i.val := by
  intro eqo
  let x := bits (2^i.val)
  obtain ⟨u,h,_⟩ := sameTape x x C.gates (fun _ _ _ => rfl) []
  simp only [List.append_nil] at h
  have h0 := faith x
  change (runWords C.gates (List.ofFn x)).getD C.output false = target x at h0
  rw [eqo,h,List.getD_append _ _ _ _ (by simp)] at h0
  have hno : ∀ j : Fin 8, (List.ofFn (bits (2^j.val))).getD j.val false ≠ target (bits (2^j.val)) := by decide +kernel
  exact hno i h0

def effectivePorts (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

lemma port_agree (g : Gate) (i : ℕ) (A B : List Bool)
    (off : ∀ k, k ≠ i → A.getD k false = B.getD k false) (miss : i ∉ effectivePorts g) :
    gateVal g A = gateVal g B := by
  have maps (xs : List ℕ) (avoid : i ∉ xs) : xs.map (fun k => A.getD k false) = xs.map (fun k => B.getD k false) := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      have ha : a ≠ i := by rintro rfl; exact avoid List.mem_cons_self
      have ht : i ∉ as := fun h => avoid (List.mem_cons_of_mem _ h)
      simp only [List.map_cons,off a ha,ih ht]
  obtain ⟨op,args⟩ := g
  cases op <;> first
    | exact congrArg _ (maps args miss)
    | cases args with
      | nil => rfl
      | cons a rest =>
        have ha : a ≠ i := by rintro rfl; simp [effectivePorts] at miss
        simp [gateVal,GateOp.eval,off a ha]

lemma tape_off (i : Fin 8) (x y : Fin 8 → Bool) (hx : ∀ k, k ≠ i → x k = y k)
    (t : List Bool) (k : ℕ) (hn : k ≠ i.val) :
    (List.ofFn x ++ t).getD k false = (List.ofFn y ++ t).getD k false := by
  by_cases small : k < 8
  · have a : k < (List.ofFn x).length := by simpa using small
    have b : k < (List.ofFn y).length := by simpa using small
    rw [List.getD_append _ _ _ _ a,List.getD_append _ _ _ _ b,
      List.getD_eq_getElem a,List.getD_eq_getElem b]
    simpa using hx (⟨k,small⟩ : Fin 8) (fun h => hn (congrArg Fin.val h))
  · rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt small),List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt small)]
    simp

theorem anotherReader (C : Circuit) (faith : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target x)
    (d : Bool) (i j : Fin 8) (hne : i ≠ j) :
    ∃ g ∈ C.gates, i.val ∈ effectivePorts g ∧ g ≠ rawGate d i j ∧ g ≠ rawGate d j i := by
  classical
  by_contra empty
  let x := bits (rowBefore d i j)
  let y := bits (rowAfter d i j)
  obtain ⟨hx,hy,off,c1,c2⟩ := collisionRows d i j hne
  have agree : ∀ g ∈ C.gates, ∀ t, gateVal g (List.ofFn x ++ t) = gateVal g (List.ofFn y ++ t) := by
    intro g hg t
    by_cases missing : i.val ∈ effectivePorts g
    · by_cases e : g = rawGate d i j
      · rw [e,raw_read,raw_read]; exact c1
      by_cases e2 : g = rawGate d j i
      · rw [e2,raw_read,raw_read]; exact c2
      exact False.elim (empty ⟨g,hg,missing,e,e2⟩)
    · exact port_agree g i.val _ _ (tape_off i x y off t) missing
  obtain ⟨u,eq1,eq2⟩ := sameTape x y C.gates agree []
  simp only [List.append_nil] at eq1 eq2
  have a := faith x
  have b := faith y
  change (runWords C.gates (List.ofFn x)).getD C.output false = target x at a
  change (runWords C.gates (List.ofFn y)).getD C.output false = target y at b
  rw [eq1] at a
  rw [eq2] at b
  have eq := tape_off i x y off u C.output (output_not_raw C faith i)
  have xn : target x = false := hx
  have yn : target y = true := hy
  rw [a,b,xn,yn] at eq
  contradiction

end PEqualNP.Outside.L_meta_59711
