import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18541.Complete

open PEqualNP.CircuitLowerBounds

def fw {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) : List α :=
  gs.foldl (fun w g => w ++ [f w g]) init

lemma fw_nil {α : Type} (f : List α → Gate → α) (init : List α) : fw f [] init = init := rfl

lemma fw_cons {α : Type} (f : List α → Gate → α) (g : Gate) (gs : List Gate) (init : List α) :
    fw f (g :: gs) init = fw f gs (init ++ [f init g]) := rfl

lemma fw_append {α : Type} (f : List α → Gate → α) (gs hs : List Gate) (init : List α) :
    fw f (gs ++ hs) init = fw f hs (fw f gs init) := by
  simp [fw, List.foldl_append]

lemma fw_snoc {α : Type} (f : List α → Gate → α) (gs : List Gate) (g : Gate) (init : List α) :
    fw f (gs ++ [g]) init = fw f gs init ++ [f (fw f gs init) g] := by
  rw [fw_append]; rfl

lemma fw_length {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) :
    (fw f gs init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [fw_nil]
  | cons g gs ih => rw [fw_cons, ih]; simp; omega

lemma fw_prefix {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) :
    ∃ r, fw f gs init = init ++ r := by
  induction gs generalizing init with
  | nil => exact ⟨[], by simp [fw_nil]⟩
  | cons g gs ih =>
    obtain ⟨r, hr⟩ := ih (init ++ [f init g])
    exact ⟨[f init g] ++ r, by rw [fw_cons, hr]; simp⟩

lemma getD_append_left' {α : Type} (l r : List α) (i : ℕ) (d : α) (h : i < l.length) :
    (l ++ r).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_take' {α : Type} (l : List α) (m i : ℕ) (d : α) :
    (l.take m).getD i d = if i < m then l.getD i d else d := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

lemma fw_take {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) (j : ℕ)
    (hj : j ≤ gs.length) :
    (fw f gs init).take (init.length + j) = fw f (gs.take j) init := by
  have h := List.take_append_drop j gs
  conv_lhs => rw [← h, fw_append]
  obtain ⟨r, hr⟩ := fw_prefix f (gs.drop j) (fw f (gs.take j) init)
  rw [hr]
  have hl : (fw f (gs.take j) init).length = init.length + j := by
    rw [fw_length]; simp; omega
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

lemma fw_getD_gate {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) (j : ℕ)
    (hj : j < gs.length) (d : α) :
    (fw f gs init).getD (init.length + j) d =
      f ((fw f gs init).take (init.length + j)) gs[j] := by
  rw [fw_take f gs init j hj.le]
  have h : gs = gs.take j ++ [gs[j]] ++ gs.drop (j + 1) := by
    simp
  conv_lhs => rw [h, fw_append, fw_snoc]
  obtain ⟨r, hr⟩ := fw_prefix f (gs.drop (j + 1)) (fw f (gs.take j) init ++ [f (fw f (gs.take j) init) gs[j]])
  rw [hr]
  have hl : (fw f (gs.take j) init).length = init.length + j := by
    rw [fw_length]; simp; omega
  rw [getD_append_left' _ _ _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, hl]

open PEqualNP.MetaComplexity.NestedCover PEqualNP.ReadTwo

private def evalOne (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => w.getD i false)

private theorem gate_eq {n : Nat} {C : Circuit} (ao : PEqualNP.TopForm.IsAO2 n C)
    (x : Fin n → Bool) (j : Nat) (hj : j < C.gates.length) :
    wval C x (n+j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (wval C x)) := by
  have h := fw_getD_gate evalOne C.gates (List.ofFn x) j hj false
  simp only [List.length_ofFn] at h
  have hg : gateAt C j = C.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, hj]
  change (fw evalOne C.gates (List.ofFn x)).getD (n+j) false = _
  rw [h]
  unfold evalOne
  rw [← hg]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [getD_take', if_pos (ao.2.1 j hj i hi)]
  rfl

private theorem input {n : ℕ} (C : Circuit) (x : Fin n → Bool) (a : Fin n) : wval C x a.val = x a := by
  obtain ⟨r,hr⟩ := fw_prefix evalOne C.gates (List.ofFn x)
  change (fw evalOne C.gates (List.ofFn x)).getD a.val false = _
  rw [hr,getD_append_left' _ _ _ _ (by simpa using a.isLt)]
  simp [List.getD_eq_getElem?_getD,a.isLt]

open PEqualNP.TopForm PEqualNP.BlindGate PEqualNP.HeptadCover

private lemma read_old (D : Circuit) (G : List Gate) (o : ℕ) (x : Fin 26 → Bool) (i : ℕ)
    (hi : i < 26 + D.size) :
    wireValue ⟨D.gates ++ G,o⟩ 26 x i = wireValue D 26 x i := by
  change (fw evalOne (D.gates ++ G) (List.ofFn x)).getD i false = _
  rw [fw_append]
  obtain ⟨t,e⟩ := fw_prefix evalOne G (fw evalOne D.gates (List.ofFn x))
  rw [e,getD_append_left' _ _ _ _ (by simpa [fw_length,Circuit.size] using hi)]
  rfl

private lemma extend (D : Circuit) (G : List Gate) (o : ℕ) (base : IsAO2 26 D)
    (ops : ∀ g ∈ G, g.op = .and ∨ g.op = .or)
    (size : ∀ g ∈ G, g.inputs.length = 2)
    (back : ∀ (j : ℕ) (hj : j < G.length), ∀ i ∈ G[j].inputs, i < 26+D.size+j) :
    IsAO2 26 ⟨D.gates ++ G,o⟩ := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    exact (List.mem_append.mp hg).elim (base.1 g) (ops g)
  · intro j hj i hi
    have jgood : j < (D.gates ++ G).length := hj
    rw [show gateAt ⟨D.gates ++ G,o⟩ j = (D.gates ++ G)[j] from by
      change (D.gates ++ G).getD j _ = _
      rw [List.getD_eq_getElem?_getD,getElem?_pos (D.gates ++ G) j jgood,Option.getD_some]] at hi
    by_cases before : j < D.gates.length
    · rw [List.getElem_append_left before] at hi
      apply base.2.1 j before i
      simpa [gateAt,List.getD_eq_getElem?_getD,before] using hi
    · rw [List.getElem_append_right (by omega : D.gates.length ≤ j)] at hi
      have h := back (j-D.gates.length) (by simp at hj; omega) i hi
      simp only [Circuit.size] at h
      omega
  · intro g hg
    exact (List.mem_append.mp hg).elim (base.2.2 g) (size g)

private lemma read_gate (D : Circuit) (G : List Gate) (o j a b : ℕ) (op : GateOp)
    (legal : IsAO2 26 ⟨D.gates ++ G,o⟩) (hj : j < G.length) (e : G[j] = ⟨op,[a,b]⟩)
    (x : Fin 26 → Bool) :
    wireValue ⟨D.gates ++ G,o⟩ 26 x (26+D.size+j) =
      op.eval [wireValue ⟨D.gates ++ G,o⟩ 26 x a,wireValue ⟨D.gates ++ G,o⟩ 26 x b] := by
  let C : Circuit := ⟨D.gates ++ G,o⟩
  have hi : D.size+j < C.gates.length := by simp [C,Circuit.size]; omega
  have hg : gateAt C (D.size+j) = ⟨op,[a,b]⟩ := by
    rw [show gateAt C (D.size+j) = C.gates[D.size+j] from by
      simp [gateAt,List.getD_eq_getElem?_getD,hi]]
    change (D.gates ++ G)[D.size+j] = _
    rw [List.getElem_append_right (show D.gates.length ≤ D.size+j from Nat.le_add_right ..)]
    simpa only [Circuit.size,Nat.add_sub_cancel_left] using e
  have h := gate_eq legal x (D.size+j) hi
  rw [hg] at h
  simpa only [PEqualNP.BlindGate.wireValue,wval,Nat.add_assoc,List.map_cons,List.map_nil] using h


abbrev I := Fin 13
abbrev V := Fin 26
def Suffix (D : Circuit) (d : I → ℕ) : List Gate :=
  let k := 26+D.size
  [⟨.and,[0,d 0]⟩,⟨.and,[1,d 1]⟩,⟨.and,[3,d 3]⟩,⟨.and,[9,d 9]⟩,
   ⟨.or,[k,k+1]⟩,⟨.or,[k+2,k+3]⟩,⟨.or,[k+4,k+5]⟩,⟨.or,[D.output,k+6]⟩]
def close (D : Circuit) (d : I → ℕ) : Circuit := ⟨D.gates ++ Suffix D d,26+D.size+7⟩
def Main (x : V → Bool) := ∃ p l : I, p ∉ singerLines3 0 ∧ l ≠ 0 ∧ p ∈ singerLines3 l ∧
    x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true
def Port (p : I) (x : V → Bool) := ∃ l : I, l ≠ 0 ∧ p ∈ singerLines3 l ∧ x (Fin.natAdd 13 l)=true
def Full (x : V → Bool) := ∃ p l : I, l ≠ 0 ∧ p ∈ singerLines3 l ∧
    x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true
instance (p : I) (x : V → Bool) : Decidable (Port p x) := by unfold Port;infer_instance
instance (x : V → Bool) : Decidable (Full x) := by unfold Full;infer_instance
instance (x : V → Bool) : Decidable (Main x) := by unfold Main;infer_instance
def Outputs (D : Circuit) (d : I → ℕ) := ∀ x : V → Bool,
    (D.eval (List.ofFn x)=true ↔ Main x) ∧ ∀ p ∈ singerLines3 0, (wireValue D 26 x (d p)=true ↔ Port p x)
def Bounds (D : Circuit) (d : I → ℕ) := D.output<26+D.size ∧
    ∀ p ∈ singerLines3 0, d p<26+D.size ∧ d p ≠ p.val
def Cell (d : I → ℕ) (D : Circuit) (p : I) (x : V → Bool) :=
    x (Fin.castAdd 13 p) && wireValue D 26 x (d p)
theorem semantics {D : Circuit} {d : I → ℕ} (o : Outputs D d) (x : V → Bool) :
    Full x ↔ D.eval (List.ofFn x)=true ∨ ∃ p ∈ singerLines3 0, Cell d D p x=true := by
  obtain ⟨main,ports⟩ := o x
  rw [main]
  constructor
  · rintro ⟨p,l,hw,hinc,hp,hl⟩
    by_cases b : p ∈ singerLines3 0
    · exact Or.inr ⟨p,b,Bool.and_eq_true_iff.mpr ⟨hp,(ports p b).mpr ⟨l,hw,hinc,hl⟩⟩⟩
    · exact Or.inl ⟨p,l,b,hw,hinc,hp,hl⟩
  · rintro (⟨p,l,_,hw,hi,hp,hl⟩ | ⟨p,b,h⟩)
    · exact ⟨p,l,hw,hi,hp,hl⟩
    · obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨l,hw,hi,hl⟩ := (ports p b).mp ht
      exact ⟨p,l,hw,hi,hp,hl⟩
theorem completed (D : Circuit) (d : I → ℕ) (ao : IsAO2 26 D) (nod : ∀ g∈D.gates,g.inputs.Nodup)
    (bounds : Bounds D d) (outs : Outputs D d) :
    let C:=close D d
    IsAO2 26 C ∧ (∀ g∈C.gates,g.inputs.Nodup) ∧ C.size = D.size+8 ∧
    (∀ x, C.eval (List.ofFn x)=true ↔ Full x) ∧
    ∀ x : V → Bool, ∀ j : Fin 4, wireValue C 26 x (26+D.size+j.val) =
      Cell d D (([0,1,3,9] : List I).getD j.val 0) x := by
  let C:=close D d
  let G:=Suffix D d
  let k:=26+D.size
  obtain ⟨out,ports⟩ := bounds
  have a0 := ports 0 (by decide)
  have a1 := ports 1 (by decide)
  have a3 := ports 3 (by decide)
  have a9 := ports 9 (by decide)

  have len : G.length = 8 := rfl
  have legal : IsAO2 26 C := by
    apply extend D G _ ao
    · intro g hg
      simp only [G,Suffix,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · intro g hg
      simp only [G,Suffix,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · intro j hj
      have hh : j<8 := by simpa only [len] using hj
      interval_cases j <;> simp [G,Suffix,List.mem_cons] <;> omega
  have ev (x : V → Bool) :
      (C.eval (List.ofFn x)=true ↔ Full x) ∧
      ∀ j : Fin 4, wireValue C 26 x (k+j.val) = Cell d D (([0,1,3,9]:List I).getD j.val 0) x := by
    have old (i : ℕ) (hi : i<k) : wireValue C 26 x i = wireValue D 26 x i := read_old D G _ x i hi
    have inp (i : V) : wireValue C 26 x i.val=x i := input C x i
    have g0 : wireValue C 26 x (k+0) = GateOp.and.eval [wireValue C 26 x (0),wireValue C 26 x (d 0)] := read_gate D G _ 0 (0) (d 0) .and legal (by rw [len]; decide) rfl x
    have cast0 : Fin.castAdd 13 (0 : I) = (0 : V) := by decide
    have i0 : wireValue C 26 x 0=x 0 := inp 0
    have e0 : wireValue C 26 x (k+0)=Cell d D 0 x := by simpa only [Cell,cast0,i0,old _ a0.1,GateOp.eval,List.all_cons,List.all_nil,id,Bool.and_true] using g0
    have g1 : wireValue C 26 x (k+1) = GateOp.and.eval [wireValue C 26 x (1),wireValue C 26 x (d 1)] := read_gate D G _ 1 (1) (d 1) .and legal (by rw [len]; decide) rfl x
    have cast1 : Fin.castAdd 13 (1 : I) = (1 : V) := by decide
    have i1 : wireValue C 26 x 1=x 1 := inp 1
    have e1 : wireValue C 26 x (k+1)=Cell d D 1 x := by simpa only [Cell,cast1,i1,old _ a1.1,GateOp.eval,List.all_cons,List.all_nil,id,Bool.and_true] using g1
    have g2 : wireValue C 26 x (k+2) = GateOp.and.eval [wireValue C 26 x (3),wireValue C 26 x (d 3)] := read_gate D G _ 2 (3) (d 3) .and legal (by rw [len]; decide) rfl x
    have cast3 : Fin.castAdd 13 (3 : I) = (3 : V) := by decide
    have i3 : wireValue C 26 x 3=x 3 := inp 3
    have e2 : wireValue C 26 x (k+2)=Cell d D 3 x := by simpa only [Cell,cast3,i3,old _ a3.1,GateOp.eval,List.all_cons,List.all_nil,id,Bool.and_true] using g2
    have g3 : wireValue C 26 x (k+3) = GateOp.and.eval [wireValue C 26 x (9),wireValue C 26 x (d 9)] := read_gate D G _ 3 (9) (d 9) .and legal (by rw [len]; decide) rfl x
    have cast9 : Fin.castAdd 13 (9 : I) = (9 : V) := by decide
    have i9 : wireValue C 26 x 9=x 9 := inp 9
    have e3 : wireValue C 26 x (k+3)=Cell d D 9 x := by simpa only [Cell,cast9,i9,old _ a9.1,GateOp.eval,List.all_cons,List.all_nil,id,Bool.and_true] using g3
    have g4 : wireValue C 26 x (k+4) = GateOp.or.eval [wireValue C 26 x (k+0),wireValue C 26 x (k+1)] := read_gate D G _ 4 (k+0) (k+1) .or legal (by rw [len]; decide) rfl x
    have g5 : wireValue C 26 x (k+5) = GateOp.or.eval [wireValue C 26 x (k+2),wireValue C 26 x (k+3)] := read_gate D G _ 5 (k+2) (k+3) .or legal (by rw [len]; decide) rfl x
    have g6 : wireValue C 26 x (k+6) = GateOp.or.eval [wireValue C 26 x (k+4),wireValue C 26 x (k+5)] := read_gate D G _ 6 (k+4) (k+5) .or legal (by rw [len]; decide) rfl x
    have g7 : wireValue C 26 x (k+7) = GateOp.or.eval [wireValue C 26 x (D.output),wireValue C 26 x (k+6)] := read_gate D G _ 7 (D.output) (k+6) .or legal (by rw [len]; decide) rfl x

    have oo : wireValue C 26 x D.output=D.eval (List.ofFn x) := old _ out
    constructor
    · change wireValue C 26 x (k+7)=true ↔ _
      rw [semantics outs x,g7,g6,g5,g4,e3,e2,e1,e0,oo]
      have hpts : singerLines3 (0 : I) = {0,1,3,9} := by decide
      simp only [GateOp.eval,List.any_cons,List.any_nil,id,Bool.or_false,Bool.or_eq_true,hpts,
        Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro (h|((h|h)|(h|h)))
        · exact Or.inl h
        · exact Or.inr ⟨0,by simp,h⟩
        · exact Or.inr ⟨1,by simp,h⟩
        · exact Or.inr ⟨3,by simp,h⟩
        · exact Or.inr ⟨9,by simp,h⟩
      · rintro (h|⟨p,(rfl|rfl|rfl|rfl),h⟩) <;> tauto
    · intro j
      fin_cases j
      · exact e0
      · exact e1
      · exact e2
      · exact e3
  refine ⟨legal,?_,by simp [C,close,Circuit.size,Suffix],fun x => (ev x).1,fun x => (ev x).2⟩
  intro g hg
  rcases List.mem_append.mp hg with h|h
  · exact nod _ h
  · simp only [Suffix,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> omega

theorem fromPuncturedOR (lower : ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 → (∀ (x3 : Fin (26 : ℕ) → Bool), x3 (13 : Fin (26 : ℕ)) = Bool.false → (x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x5 : Fin (13 : ℕ)) (x6 : Fin (13 : ℕ)), x5 ∈ PEqualNP.HeptadCover.singerLines3 x6 ∧ x3 (Fin.castAdd (13 : ℕ) x5) = Bool.true ∧ x3 (Fin.natAdd (13 : ℕ) x6) = Bool.true)) → (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op ≠ PEqualNP.CircuitLowerBounds.GateOp.and → (59 : ℕ) ≤ x1.size) : ¬ (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : Fin (13 : ℕ) → ℕ), x1.size ≤ (50 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 ∧ (∀ x3 ∈ x1.gates, x3.inputs.Nodup) ∧ x1.output < (26 : ℕ) + x1.size ∧ (∀ x3 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), x2 x3 < (26 : ℕ) + x1.size ∧ x2 x3 ≠ ↑x3) ∧ ∀ (x3 : Fin (26 : ℕ) → Bool), (x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (13 : ℕ)) (x5 : Fin (13 : ℕ)), x4 ∉ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x5 ∧ x3 (Fin.castAdd (13 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (13 : ℕ) x5) = Bool.true) ∧ ∀ x4 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), PEqualNP.BlindGate.wireValue x1 (26 : ℕ) x3 (x2 x4) = Bool.true ↔ ∃ (x6 : Fin (13 : ℕ)), x6 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x6 ∧ x3 (Fin.natAdd (13 : ℕ) x6) = Bool.true) := by

  rintro ⟨D,d,sz,ao,nd,hout,hports,hsem⟩
  obtain ⟨legal,_,count,ev,_⟩ := completed D d ao nd ⟨hout,hports⟩ hsem
  have top : (gateAt (close D d) ((close D d).size-1)).op ≠ .and := by
    rw [count, show D.size+8-1=D.size+7 by omega]
    have he : (D.gates ++ Suffix D d)[D.size+7]? = some (⟨.or,[D.output,26+D.size+6]⟩ : Gate) := by
      rw [List.getElem?_append_right (show D.gates.length ≤ D.size+7 from Nat.le_add_right ..)]
      simp only [Circuit.size,Nat.add_sub_cancel_left]
      rfl
    change (((D.gates ++ Suffix D d).getD (D.size+7) _).op ≠ .and)
    simp [List.getD_eq_getElem?_getD,he]
  have slice (x : V → Bool) (hzero : x 13=false) : (close D d).eval (List.ofFn x)=true ↔
      ∃ p l : I, p∈singerLines3 l ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true := by
    rw [ev]
    constructor
    · rintro ⟨p,l,_,hi,hp,hl⟩
      exact ⟨p,l,hi,hp,hl⟩
    · rintro ⟨p,l,hi,hp,hl⟩
      refine ⟨p,l,?_,hi,hp,hl⟩
      rintro rfl
      change x 13 = true at hl
      simp [hzero] at hl
  have h := lower (close D d) legal slice top
  omega
end PEqualNP.Outside.L_meta_18541.Complete
