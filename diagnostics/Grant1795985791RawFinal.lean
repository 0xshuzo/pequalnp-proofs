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

theorem patch_eval (C : Circuit) (x : Fin 8 → Bool) (b : Bool) (i j : Fin 8) :
    (patched C (rawGate b i j)).eval (List.ofFn x) =
    (readAs (gateVal (rawGate b i j) (List.ofFn x)) C).eval (List.ofFn x) := by
  let r := rawGate b i j
  let v := gateVal r (List.ofFn x)
  have aux (gs : List Gate) (t : List Bool) :
      (gs.map (patchGate r)).foldl (fun a g => a ++ [gateVal g a]) (List.ofFn x ++ t) =
      (gs.map (setSign v)).foldl (fun a g => a ++ [gateVal g a]) (List.ofFn x ++ t) := by
    induction gs generalizing t with
    | nil => rfl
    | cons g gs ih =>
      let a := List.ofFn x ++ t
      have h : gateVal (patchGate r g) a = gateVal (setSign v g) a := by
        by_cases e : g.op = .not
        · rw [show patchGate r g = r by simp [patchGate, e]]
          change gateVal (rawGate b i j) (List.ofFn x ++ t) = _
          rw [raw_read, show gateVal (rawGate b i j) (List.ofFn x) = v from rfl]
          cases ev : v <;> simp [setSign, e, ev, gateVal, GateOp.eval]
        · cases q : g.op <;> simp_all [patchGate, setSign]
      simp only [List.map_cons, List.foldl_cons]
      change _ = (gs.map (setSign v)).foldl _ (a ++ [gateVal (setSign v g) a])
      rw [← h]
      simpa only [a, List.append_assoc] using ih (t ++ [gateVal (patchGate r g) a])
  simpa only [patched, readAs, Circuit.eval, Circuit.wires, gateVal, List.append_nil, r, v] using
    congrArg (fun (a : List Bool) => a.getD C.output false) (aux C.gates [])

theorem patch_legal (C : Circuit) (good : ∀ g ∈ C.gates, Signed g)
    (b : Bool) (i j : Fin 8) : ∀ g ∈ (patched C (rawGate b i j)).gates, AO g := by
  intro h hh
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hh
  rcases good g hg with ⟨ht,hw⟩
  rcases ht with e | e | e <;> cases b <;> simp_all [patchGate, rawGate, AO]

theorem monoEval (C : Circuit) (good : ∀ g ∈ C.gates, AO g)
    (x y : Fin 8 → Bool) (le : ∀ i, Below (x i) (y i)) :
    Below (C.eval (List.ofFn x)) (C.eval (List.ofFn y)) := by
  have hh := foldLe C.gates id id _ _ (vecLe x y le)
    (fun g hg _ _ vle => gateLe vle (good g hg))
  simpa [Circuit.eval, Circuit.wires, gateVal] using hh.atWire C.output

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem rawPatchTest (C : Circuit) (good : ∀ g ∈ C.gates, Signed g)
    (exactC : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target x)
    (b : Bool) (i j : Fin 8)
    (pos : ∀ w ∈ yesRows, (readAs false C).eval (List.ofFn (bits w)) = true ∨
      gateVal (rawGate b i j) (List.ofFn (bits w)) = true)
    (neg : ∀ w ∈ noRows, (readAs true C).eval (List.ofFn (bits w)) = false ∨
      gateVal (rawGate b i j) (List.ofFn (bits w)) = false) :
    ∃ D : Circuit, D.gates.length = C.gates.length ∧
      (∀ g ∈ D.gates, AO g) ∧ ∀ x : Fin 8 → Bool, D.eval (List.ofFn x) = target x := by
  let D := patched C (rawGate b i j)
  have legal := patch_legal C good b i j
  refine ⟨D, by simp [D, patched], legal, ?_⟩
  have values : (∀ w ∈ yesRows, target (bits w) = true) ∧
      (∀ w ∈ noRows, target (bits w) = false) := by decide +kernel
  intro x
  cases e : target x with
  | true =>
    obtain ⟨w,hw,hx⟩ := extremal.1 x e
    apply monoEval D legal (bits w) x hx
    rw [show D = patched C (rawGate b i j) from rfl, patch_eval]
    cases q : gateVal (rawGate b i j) (List.ofFn (bits w)) with
    | false => exact (pos w hw).resolve_right (by intro ht; rw [q] at ht; contradiction)
    | true =>
      exact (endpoints C good (bits w) (bits w) (fun _ h => h)).2.1 ((exactC _).trans (values.1 w hw))
  | false =>
    obtain ⟨w,hw,hx⟩ := extremal.2 x e
    have hf : D.eval (List.ofFn (bits w)) = false := by
      rw [show D = patched C (rawGate b i j) from rfl, patch_eval]
      cases q : gateVal (rawGate b i j) (List.ofFn (bits w)) with
      | true => exact (neg w hw).resolve_right (by intro ht; rw [q] at ht; contradiction)
      | false =>
        have H := (endpoints C good (bits w) (bits w) (fun _ h => h)).1
        cases t : (readAs false C).eval (List.ofFn (bits w)) with
        | false => rfl
        | true =>
          have impossible := H t
          rw [exactC, values.2 w hw] at impossible
          contradiction
    cases val : D.eval (List.ofFn x) with
    | false => rfl
    | true =>
      have impossible := monoEval D legal x (bits w) hx val
      rw [hf] at impossible
      contradiction


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem single_missing_edge (C : Circuit) (good : ∀ g ∈ C.gates, Signed g)
    (exactC : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target x)
    (p : ℕ) (hp : p ∈ yesRows)
    (other : ∀ w ∈ yesRows, w ≠ p → (readAs false C).eval (List.ofFn (bits w)) = true) :
    ∃ D : Circuit, D.gates.length = C.gates.length ∧
      (∀ g ∈ D.gates, AO g) ∧ ∀ x : Fin 8 → Bool, D.eval (List.ofFn x) = target x := by
  have price : ∀ w ∈ yesRows, ∃ i j : Fin 8,
      gateVal (rawGate false i j) (List.ofFn (bits w)) = true ∧
      ∀ n ∈ noRows, gateVal (rawGate false i j) (List.ofFn (bits n)) = false := by decide +kernel
  obtain ⟨i,j,yes,no⟩ := price p hp
  apply rawPatchTest C good exactC false i j
  · intro w hw
    by_cases he : w = p
    · subst w
      exact Or.inr yes
    · exact Or.inl (other w hw he)
  · exact fun w hw => Or.inr (no w hw)


private theorem endpoint_outside {e n : ℕ} (he : e ∈ yesRows) (hn : n ∈ noRows) :
    ∃ i : Fin 8, bits e i = true ∧ bits n i = false := by
  have all : ∀ e ∈ yesRows, ∀ n ∈ noRows,
      ∃ i : Fin 8, bits e i = true ∧ bits n i = false := by decide +kernel
  exact all e he n hn

theorem two_missed_one_spurious (C : Circuit) (good : ∀ g ∈ C.gates, Signed g)
    (exactC : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target x)
    (a b n : ℕ) (ha : a ∈ yesRows) (hb : b ∈ yesRows) (hn : n ∈ noRows)
    (low : ∀ w ∈ yesRows, w ≠ a → w ≠ b → (readAs false C).eval (List.ofFn (bits w)) = true)
    (high : ∀ w ∈ noRows, w ≠ n → (readAs true C).eval (List.ofFn (bits w)) = false) :
    ∃ D : Circuit, D.gates.length = C.gates.length ∧
      (∀ g ∈ D.gates, AO g) ∧ ∀ x : Fin 8 → Bool, D.eval (List.ofFn x) = target x := by
  obtain ⟨i, ai, ni⟩ := endpoint_outside ha hn
  obtain ⟨j, bj, nj⟩ := endpoint_outside hb hn
  have yesRead : ∀ w ∈ yesRows, ∀ i j : Fin 8,
      gateVal (rawGate true i j) (List.ofFn (bits w)) = (bits w i || bits w j) := by decide +kernel
  have noRead : ∀ w ∈ noRows, ∀ i j : Fin 8,
      gateVal (rawGate true i j) (List.ofFn (bits w)) = (bits w i || bits w j) := by decide +kernel
  apply rawPatchTest C good exactC true i j
  · intro w hw
    by_cases aw : w = a
    · subst w
      exact Or.inr (by rw [yesRead a ha, ai] <;> rfl)
    by_cases bw : w = b
    · subst w
      exact Or.inr (by simp only [yesRead b hb, bj, Bool.or_true])
    exact Or.inl (low w hw aw bw)
  · intro w hw
    by_cases nw : w = n
    · subst w
      exact Or.inr (by rw [noRead n hn, ni, nj] <;> rfl)
    exact Or.inl (high w hw nw)


def Fits (C : Circuit) (d : Bool) (i j : Fin 8) : Prop :=
  (∀ w ∈ yesRows, (readAs false C).eval (List.ofFn (bits w)) = true ∨
      gateVal (rawGate d i j) (List.ofFn (bits w)) = true) ∧
  (∀ w ∈ noRows, (readAs true C).eval (List.ofFn (bits w)) = false ∨
      gateVal (rawGate d i j) (List.ofFn (bits w)) = false)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem patched_iff_fits (C : Circuit) (good : ∀ g ∈ C.gates, Signed g)
    (exactC : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target x)
    (d : Bool) (i j : Fin 8) :
    (∀ x : Fin 8 → Bool, (patched C (rawGate d i j)).eval (List.ofFn x) = target x) ↔
    Fits C d i j := by
  have values : (∀ w ∈ yesRows, target (bits w) = true) ∧
      (∀ w ∈ noRows, target (bits w) = false) := by decide +kernel
  constructor
  · intro he
    constructor
    · intro w hw
      have h := (he (bits w)).trans (values.1 w hw)
      rw [patch_eval] at h
      cases q : gateVal (rawGate d i j) (List.ofFn (bits w)) with
      | true => exact Or.inr rfl
      | false => exact Or.inl (by simpa only [q] using h)
    · intro w hw
      have h := (he (bits w)).trans (values.2 w hw)
      rw [patch_eval] at h
      cases q : gateVal (rawGate d i j) (List.ofFn (bits w)) with
      | false => exact Or.inr rfl
      | true => exact Or.inl (by simpa only [q] using h)
  · intro h
    have legal := patch_legal C good d i j
    intro x
    cases e : target x with
    | true =>
      obtain ⟨w,hw,hx⟩ := extremal.1 x e
      apply monoEval _ legal (bits w) x hx
      rw [patch_eval]
      cases q : gateVal (rawGate d i j) (List.ofFn (bits w)) with
      | false => exact (h.1 w hw).resolve_right (by intro t; rw [q] at t; contradiction)
      | true => exact (endpoints C good (bits w) (bits w) (fun _ t => t)).2.1 ((exactC _).trans (values.1 w hw))
    | false =>
      obtain ⟨w,hw,hx⟩ := extremal.2 x e
      have hf : (patched C (rawGate d i j)).eval (List.ofFn (bits w)) = false := by
        rw [patch_eval]
        cases q : gateVal (rawGate d i j) (List.ofFn (bits w)) with
        | true => exact (h.2 w hw).resolve_right (by intro t; rw [q] at t; contradiction)
        | false =>
          cases u : (readAs false C).eval (List.ofFn (bits w)) with
          | false => rfl
          | true =>
            have no := (endpoints C good (bits w) (bits w) (fun _ t => t)).1 u
            rw [exactC, values.2 w hw] at no
            contradiction
      cases u : (patched C (rawGate d i j)).eval (List.ofFn x) with
      | false => rfl
      | true =>
        have z := monoEval _ legal x (bits w) hx u
        rw [hf] at z
        contradiction

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem two_misses_force_or (C : Circuit) (a b : ℕ) (ha : a ∈ yesRows) (hb : b ∈ yesRows)
    (hne : a ≠ b) (la : (readAs false C).eval (List.ofFn (bits a)) = false)
    (lb : (readAs false C).eval (List.ofFn (bits b)) = false) :
    (∃ (d : Bool) (i j : Fin 8), Fits C d i j) ↔ ∃ i j : Fin 8, Fits C true i j := by
  constructor
  · rintro ⟨d,i,j,h⟩
    cases d with
    | true => exact ⟨i,j,h⟩
    | false =>
      have hits : ∀ a ∈ yesRows, ∀ b ∈ yesRows, a ≠ b → ∀ i j : Fin 8,
          gateVal (rawGate false i j) (List.ofFn (bits a)) = true →
          gateVal (rawGate false i j) (List.ofFn (bits b)) = true → i = j := by decide +kernel
      have aa := (h.1 a ha).resolve_left (by intro t; rw [la] at t; contradiction)
      have bb := (h.1 b hb).resolve_left (by intro t; rw [lb] at t; contradiction)
      obtain rfl := hits a ha b hb hne i j aa bb
      have idw (w : ℕ) : gateVal (rawGate false i i) (List.ofFn (bits w)) =
          gateVal (rawGate true i i) (List.ofFn (bits w)) := by
        simp [gateVal,rawGate,GateOp.eval]
      refine ⟨i,i,?_,?_⟩
      · intro w hw
        simpa only [← idw w] using h.1 w hw
      · intro w hw
        simpa only [← idw w] using h.2 w hw
  · rintro ⟨i,j,h⟩
    exact ⟨true,i,j,h⟩

theorem two_by_two_raw_obstruction : 5 ∈ yesRows ∧ 10 ∈ yesRows ∧
    3 ∈ noRows ∧ 6 ∈ noRows ∧
    ¬ ∃ (d : Bool) (i j : Fin 8),
      gateVal (rawGate d i j) (List.ofFn (bits 5)) = true ∧
      gateVal (rawGate d i j) (List.ofFn (bits 10)) = true ∧
      gateVal (rawGate d i j) (List.ofFn (bits 3)) = false ∧
      gateVal (rawGate d i j) (List.ofFn (bits 6)) = false := by decide +kernel

end PEqualNP.Outside.L_meta_59711
