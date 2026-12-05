import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_420_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def WireForm (n : ℕ) (g : (Fin n → Bool) → Bool) (f : (Fin n → Bool) → Bool) : Prop :=
  (f = fun _ => true) ∨
  ∃ (S : Finset (Fin n)) (useG : Bool),
    f = fun x => decide (∃ i ∈ S, x i = true) || (useG && g x)

lemma wireForm_false {n : ℕ} {g : (Fin n → Bool) → Bool} :
    WireForm n g (fun _ => false) := by
  right; refine ⟨∅, false, ?_⟩; funext x; simp

lemma wireForm_input {n : ℕ} {g : (Fin n → Bool) → Bool} (k : Fin n) :
    WireForm n g (fun x => x k) := by
  right; refine ⟨{k}, false, ?_⟩; funext x; simp

lemma wireForm_or {n : ℕ} {g : (Fin n → Bool) → Bool} {f₁ f₂ : (Fin n → Bool) → Bool}
    (h₁ : WireForm n g f₁) (h₂ : WireForm n g f₂) :
    WireForm n g (fun x => f₁ x || f₂ x) := by
  rcases h₁ with rfl | ⟨S₁, u₁, rfl⟩
  · left; funext x; rfl
  · rcases h₂ with rfl | ⟨S₂, u₂, rfl⟩
    · left; funext x; simp
    · right
      refine ⟨S₁ ∪ S₂, u₁ || u₂, ?_⟩
      funext x; dsimp only
      by_cases p1 : ∃ i ∈ S₁, x i = true <;> by_cases p2 : ∃ i ∈ S₂, x i = true
      · have p12 : ∃ i ∈ S₁ ∪ S₂, x i = true := by
          rcases p1 with ⟨i, hi, hx⟩; exact ⟨i, Finset.mem_union_left S₂ hi, hx⟩
        rw [decide_eq_true p1, decide_eq_true p2, decide_eq_true p12]; rfl
      · have p12 : ∃ i ∈ S₁ ∪ S₂, x i = true := by
          rcases p1 with ⟨i, hi, hx⟩; exact ⟨i, Finset.mem_union_left S₂ hi, hx⟩
        rw [decide_eq_true p1, decide_eq_false p2, decide_eq_true p12]; rfl
      · have p12 : ∃ i ∈ S₁ ∪ S₂, x i = true := by
          rcases p2 with ⟨i, hi, hx⟩; exact ⟨i, Finset.mem_union_right S₁ hi, hx⟩
        rw [decide_eq_false p1, decide_eq_true p2, decide_eq_true p12]
        cases u₁ <;> cases g x <;> rfl
      · have p12 : ¬ ∃ i ∈ S₁ ∪ S₂, x i = true := by
          rintro ⟨i, hi, hx⟩
          rcases Finset.mem_union.mp hi with hi | hi
          · exact p1 ⟨i, hi, hx⟩
          · exact p2 ⟨i, hi, hx⟩
        rw [decide_eq_false p1, decide_eq_false p2, decide_eq_false p12]
        cases u₁ <;> cases u₂ <;> cases g x <;> rfl

lemma wireForm_any {n : ℕ} {g : (Fin n → Bool) → Bool}
    (w : (Fin n → Bool) → List Bool)
    (hw : ∀ k : ℕ, WireForm n g (fun x => (w x).getD k false))
    (ins : List ℕ) :
    WireForm n g (fun x => (ins.map (fun i => (w x).getD i false)).any id) := by
  induction ins with
  | nil => simpa using (wireForm_false (n := n) (g := g))
  | cons a t ih =>
    simpa [List.map_cons, List.any_cons] using wireForm_or (hw a) ih

lemma wireForm_change_g {n : ℕ} {g₂ : (Fin n → Bool) → Bool} {f : (Fin n → Bool) → Bool}
    (hf : WireForm n (fun _ => false) f) : WireForm n g₂ f := by
  rcases hf with rfl | ⟨S, u, rfl⟩
  · left; rfl
  · right; refine ⟨S, false, ?_⟩; funext x; simp

def stepWires (gs : List Gate) (w0 : List Bool) : List Bool :=
  gs.foldl (fun w gt => w ++ [gt.op.eval (gt.inputs.map fun i => w.getD i false)]) w0

lemma stepWires_len (gs : List Gate) (w0 : List Bool) :
    (stepWires gs w0).length = w0.length + gs.length := by
  induction gs generalizing w0 with
  | nil => simp [stepWires]
  | cons gt rest ih =>
    simp only [stepWires, List.foldl_cons]
    have h := ih (w0 ++ [gt.op.eval (gt.inputs.map fun i => w0.getD i false)])
    simp only [stepWires, List.length_append, List.length_singleton] at h
    rw [h, List.length_cons]
    omega

lemma getD_append_single (l : List Bool) (b : Bool) (k : ℕ) :
    (l ++ [b]).getD k false = if k < l.length then l.getD k false else if k = l.length then b else false := by
  by_cases h1 : k < l.length
  · simp [h1, List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · by_cases h2 : k = l.length
    · subst h2; simp [List.getD_eq_getElem?_getD]
    · have hlen : (l ++ [b]).length ≤ k := by simp; omega
      simp [h1, h2, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

lemma stepWires_or_pres {n : ℕ} {g : (Fin n → Bool) → Bool}
    (gs : List Gate) (hgs : ∀ gt ∈ gs, gt.op = GateOp.or)
    (w0 : (Fin n → Bool) → List Bool)
    (hlen : ∃ m : ℕ, ∀ x, (w0 x).length = m)
    (hw0 : ∀ k : ℕ, WireForm n g (fun x => (w0 x).getD k false)) :
    ∀ k : ℕ, WireForm n g (fun x => (stepWires gs (w0 x)).getD k false) := by
  induction gs generalizing w0 with
  | nil => exact hw0
  | cons gt rest ih =>
    have hgt : gt.op = GateOp.or := hgs gt (by simp)
    have hrest : ∀ gt' ∈ rest, gt'.op = GateOp.or := fun gt' h => hgs gt' (by simp [h])
    let w1 : (Fin n → Bool) → List Bool :=
      fun x => w0 x ++ [gt.op.eval (gt.inputs.map fun i => (w0 x).getD i false)]
    have hlen1 : ∃ m : ℕ, ∀ x, (w1 x).length = m := by
      rcases hlen with ⟨m, hm⟩
      exact ⟨m + 1, fun x => by simp [w1, hm x]⟩
    have hw1 : ∀ k : ℕ, WireForm n g (fun x => (w1 x).getD k false) := by
      rcases hlen with ⟨m, hm⟩
      intro k
      have heq : (fun x => (w1 x).getD k false) =
          if k < m then (fun x => (w0 x).getD k false)
          else if k = m then (fun x => (gt.inputs.map fun i => (w0 x).getD i false).any id)
          else (fun _ => false) := by
        funext x
        simp only [w1, getD_append_single, hm x, hgt, GateOp.eval]
        split_ifs <;> rfl
      rw [heq]
      split_ifs
      · exact hw0 k
      · exact wireForm_any w0 hw0 gt.inputs
      · exact wireForm_false
    exact ih hrest w1 hlen1 hw1

lemma initial_wires_good {n : ℕ} {g : (Fin n → Bool) → Bool} :
    ∀ k : ℕ, WireForm n g (fun x : Fin n → Bool => (List.ofFn x).getD k false) := by
  intro k
  by_cases hk : k < n
  · have h : (fun x : Fin n → Bool => (List.ofFn x).getD k false) = (fun x => x ⟨k, hk⟩) := by
      funext x; simp [List.getD_eq_getElem?_getD, hk]
    rw [h]; exact wireForm_input ⟨k, hk⟩
  · have h : (fun x : Fin n → Bool => (List.ofFn x).getD k false) = (fun _ => false) := by
      funext x
      have hlen : (List.ofFn x).length ≤ k := by simp; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
    rw [h]; exact wireForm_false

lemma circuit_at_most_one_and {n : ℕ} (C : Circuit) (hm : Monotone2 C)
    (A : Finset ℕ) (hAcard : A.card ≤ 1)
    (hA : ∀ (j : ℕ) (g : Gate), C.gates[j]? = some g → g.op = GateOp.and → j ∈ A) :
    ∃ P Q : Finset (Fin n),
      WireForm n (fun x => decide (∃ i ∈ P, x i = true) && decide (∃ i ∈ Q, x i = true))
        (fun x => C.eval (List.ofFn x)) := by
  by_cases hno : ∀ gt ∈ C.gates, gt.op = GateOp.or
  · refine ⟨∅, ∅, ?_⟩
    have h0 := stepWires_or_pres C.gates hno (fun x : Fin n → Bool => List.ofFn x)
      ⟨n, fun x => by simp⟩ (initial_wires_good (g := fun _ => false)) C.output
    exact wireForm_change_g h0
  · have hex : ∃ gt0 ∈ C.gates, gt0.op ≠ GateOp.or := by
      by_contra h
      exact hno (fun gt hgt => by by_contra hne; exact h ⟨gt, hgt, hne⟩)
    rcases hex with ⟨gt0, hmem0, hne0⟩
    have hgt0_and : gt0.op = GateOp.and := by
      rcases (hm gt0 hmem0).1 with h | h
      · exact h
      · exact absurd h hne0
    rcases List.mem_iff_getElem.mp hmem0 with ⟨j0, hj0, hget0⟩
    have hj0A : j0 ∈ A := hA j0 gt0 (by simp [hj0, hget0]) hgt0_and
    have huniq : ∀ j ∈ A, j = j0 := fun j hj => Finset.card_le_one.mp hAcard j hj j0 hj0A
    have hsplit : C.gates = C.gates.take j0 ++ [gt0] ++ C.gates.drop (j0 + 1) := by
      have h1 : C.gates = C.gates.take j0 ++ C.gates.drop j0 := (List.take_append_drop j0 C.gates).symm
      have h2 : C.gates.drop j0 = gt0 :: C.gates.drop (j0 + 1) := by
        rw [← hget0]; exact List.drop_eq_getElem_cons hj0
      conv_lhs => rw [h1, h2]
      simp
    have htake_or : ∀ gt ∈ C.gates.take j0, gt.op = GateOp.or := by
      intro gt hgt
      rcases List.mem_iff_getElem.mp hgt with ⟨i, hi, hgi⟩
      have hi1 : i < j0 := by have := hi; simp at this; omega
      have hi2 : i < C.gates.length := by omega
      have hgi' : C.gates[i] = gt := by simpa [List.getElem_take] using hgi
      rcases (hm gt (List.mem_of_getElem hgi')).1 with hand | hor
      · have hiA : i ∈ A := hA i gt (by simp [hi2, hgi']) hand
        have := huniq i hiA; omega
      · exact hor
    have hdrop_or : ∀ gt ∈ C.gates.drop (j0 + 1), gt.op = GateOp.or := by
      intro gt hgt
      rcases List.mem_iff_getElem.mp hgt with ⟨i, hi, hgi⟩
      have hi2 : j0 + 1 + i < C.gates.length := by have := hi; simp at this; omega
      have hgi' : C.gates[j0 + 1 + i] = gt := by simpa [List.getElem_drop] using hgi
      rcases (hm gt (List.mem_of_getElem hgi')).1 with hand | hor
      · have hiA : j0 + 1 + i ∈ A := hA (j0 + 1 + i) gt (by simp [hi2, hgi']) hand
        have := huniq (j0 + 1 + i) hiA; omega
      · exact hor
    let wPre : (Fin n → Bool) → List Bool := fun x => stepWires (C.gates.take j0) (List.ofFn x)
    have hlenPre : ∃ m : ℕ, ∀ x, (wPre x).length = m :=
      ⟨n + (C.gates.take j0).length, fun x => by simp [wPre, stepWires_len]⟩
    have hwPre : ∀ k : ℕ, WireForm n (fun _ => false) (fun x => (wPre x).getD k false) :=
      stepWires_or_pres (C.gates.take j0) htake_or (fun x => List.ofFn x)
        ⟨n, fun x => by simp⟩ initial_wires_good
    let fNew : (Fin n → Bool) → Bool := fun x => gt0.op.eval (gt0.inputs.map fun i => (wPre x).getD i false)
    have hNew : ∃ P Q : Finset (Fin n),
        WireForm n (fun x => decide (∃ i ∈ P, x i = true) && decide (∃ i ∈ Q, x i = true)) fNew := by
      have hlen_in : gt0.inputs.length ≤ 2 := (hm gt0 hmem0).2
      rcases hlist : gt0.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · refine ⟨∅, ∅, ?_⟩
        left; funext x; simp [fNew, hgt0_and, hlist, GateOp.eval]
      · refine ⟨∅, ∅, ?_⟩
        have hf : fNew = (fun x => (wPre x).getD a false) := by
          funext x; simp [fNew, hgt0_and, hlist, GateOp.eval]
        rw [hf]; exact wireForm_change_g (hwPre a)
      · have hf : fNew = (fun x => (wPre x).getD a false && (wPre x).getD b false) := by
          funext x; simp [fNew, hgt0_and, hlist, GateOp.eval]
        rw [hf]
        rcases hwPre a with haT | ⟨P, uP, haO⟩
        · refine ⟨∅, ∅, ?_⟩
          have h1 : (fun x => (wPre x).getD a false && (wPre x).getD b false) = (fun x => (wPre x).getD b false) := by
            funext x; have hx := congrFun haT x; rw [hx]; simp
          rw [h1]; exact wireForm_change_g (hwPre b)
        · rcases hwPre b with hbT | ⟨Q, uQ, hbO⟩
          · refine ⟨∅, ∅, ?_⟩
            have h1 : (fun x => (wPre x).getD a false && (wPre x).getD b false) = (fun x => (wPre x).getD a false) := by
              funext x; have hx := congrFun hbT x; rw [hx]; simp
            rw [h1]; exact wireForm_change_g (hwPre a)
          · refine ⟨P, Q, ?_⟩
            right; refine ⟨∅, true, ?_⟩
            funext x
            have hxa := congrFun haO x
            have hxb := congrFun hbO x
            rw [hxa, hxb]; simp
      · simp [hlist] at hlen_in
    rcases hNew with ⟨P, Q, hfNew⟩
    refine ⟨P, Q, ?_⟩
    let g := fun x : Fin n → Bool => decide (∃ i ∈ P, x i = true) && decide (∃ i ∈ Q, x i = true)
    let wMid : (Fin n → Bool) → List Bool := fun x => wPre x ++ [fNew x]
    have hlenMid : ∃ m : ℕ, ∀ x, (wMid x).length = m := by
      rcases hlenPre with ⟨m, hm⟩
      exact ⟨m + 1, fun x => by simp [wMid, hm x]⟩
    have hwMid : ∀ k : ℕ, WireForm n g (fun x => (wMid x).getD k false) := by
      rcases hlenPre with ⟨m, hm⟩
      intro k
      have heq : (fun x => (wMid x).getD k false) =
          if k < m then (fun x => (wPre x).getD k false)
          else if k = m then fNew
          else (fun _ => false) := by
        funext x
        simp only [wMid, getD_append_single, hm x]
        split_ifs <;> rfl
      rw [heq]
      split_ifs
      · exact wireForm_change_g (hwPre k)
      · exact hfNew
      · exact wireForm_false
    have hfin := stepWires_or_pres (C.gates.drop (j0 + 1)) hdrop_or wMid hlenMid hwMid C.output
    have heval : (fun x : Fin n → Bool => C.eval (List.ofFn x)) =
        (fun x => (stepWires (C.gates.drop (j0 + 1)) (wMid x)).getD C.output false) := by
      funext x
      simp only [Circuit.eval, Circuit.wires]
      conv_lhs => rw [hsplit]
      simp [stepWires, wMid, wPre, fNew, List.foldl_append]
    rw [heval]
    exact hfin

lemma bool_triangle_impossible (s0 s1 s2 p0 p1 p2 q0 q1 q2 u : Bool)
    (h0 : (s0 || (u && (p0 && q0))) = false)
    (h1 : (s1 || (u && (p1 && q1))) = false)
    (h2 : (s2 || (u && (p2 && q2))) = false)
    (h01 : ((s0 || s1) || (u && ((p0 || p1) && (q0 || q1)))) = true)
    (h02 : ((s0 || s2) || (u && ((p0 || p2) && (q0 || q2)))) = true)
    (h12 : ((s1 || s2) || (u && ((p1 || p2) && (q1 || q2)))) = true) : False := by
  cases s0 <;> simp at h0
  cases s1 <;> simp at h1
  cases s2 <;> simp at h2
  cases u <;> simp at h0 h1 h2 h01 h02 h12
  cases p0 <;> cases p1 <;> cases p2 <;> cases q0 <;> cases q1 <;> cases q2 <;> simp_all

lemma triangle_contradiction {n : ℕ} (hn : 3 ≤ n)
    {P Q : Finset (Fin n)} {f : (Fin n → Bool) → Bool}
    (hw : WireForm n (fun x => decide (∃ i ∈ P, x i = true) && decide (∃ i ∈ Q, x i = true)) f)
    (hfz : f (fun _ => false) = false)
    (hf0 : f (fun i => decide (i.val = 0)) = false)
    (hf1 : f (fun i => decide (i.val = 1)) = false)
    (hf2 : f (fun i => decide (i.val = 2)) = false)
    (hf01 : f (fun i => decide (i.val = 0 ∨ i.val = 1)) = true)
    (hf02 : f (fun i => decide (i.val = 0 ∨ i.val = 2)) = true)
    (hf12 : f (fun i => decide (i.val = 1 ∨ i.val = 2)) = true) : False := by
  rcases hw with rfl | ⟨S, u, rfl⟩
  · simp at hfz
  · let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    have hs1 : ∀ (T : Finset (Fin n)) (v : Fin n),
        decide (∃ i ∈ T, decide (i.val = v.val) = true) = decide (v ∈ T) := by
      intro T v
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨i, hi, hiv⟩
        have : i = v := Fin.ext (of_decide_eq_true hiv)
        simpa [this] using hi
      · intro hv
        exact ⟨v, hv, decide_eq_true rfl⟩
    have hs2 : ∀ (T : Finset (Fin n)) (a b : Fin n),
        decide (∃ i ∈ T, decide (i.val = a.val ∨ i.val = b.val) = true) =
        (decide (a ∈ T) || decide (b ∈ T)) := by
      intro T a b
      by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
      · rw [decide_eq_true ha, decide_eq_true hb, decide_eq_true ⟨a, ha, decide_eq_true (Or.inl rfl)⟩]; rfl
      · rw [decide_eq_true ha, decide_eq_false hb, decide_eq_true ⟨a, ha, decide_eq_true (Or.inl rfl)⟩]; rfl
      · rw [decide_eq_false ha, decide_eq_true hb, decide_eq_true ⟨b, hb, decide_eq_true (Or.inr rfl)⟩]; rfl
      · have hno : ¬ ∃ i ∈ T, decide (i.val = a.val ∨ i.val = b.val) = true := by
          rintro ⟨i, hi, hiab⟩
          rcases of_decide_eq_true hiab with h | h
          · exact ha ((Fin.ext h) ▸ hi)
          · exact hb ((Fin.ext h) ▸ hi)
        rw [decide_eq_false ha, decide_eq_false hb, decide_eq_false hno]; rfl
    have e0 : (decide (v0 ∈ S) || (u && (decide (v0 ∈ P) && decide (v0 ∈ Q)))) = false := by
      have := hf0; dsimp only at this
      rw [show (0 : ℕ) = v0.val from rfl, hs1 S v0, hs1 P v0, hs1 Q v0] at this; exact this
    have e1 : (decide (v1 ∈ S) || (u && (decide (v1 ∈ P) && decide (v1 ∈ Q)))) = false := by
      have := hf1; dsimp only at this
      rw [show (1 : ℕ) = v1.val from rfl, hs1 S v1, hs1 P v1, hs1 Q v1] at this; exact this
    have e2 : (decide (v2 ∈ S) || (u && (decide (v2 ∈ P) && decide (v2 ∈ Q)))) = false := by
      have := hf2; dsimp only at this
      rw [show (2 : ℕ) = v2.val from rfl, hs1 S v2, hs1 P v2, hs1 Q v2] at this; exact this
    have e01 : ((decide (v0 ∈ S) || decide (v1 ∈ S)) ||
        (u && ((decide (v0 ∈ P) || decide (v1 ∈ P)) && (decide (v0 ∈ Q) || decide (v1 ∈ Q))))) = true := by
      have := hf01; dsimp only at this
      rw [show (0 : ℕ) = v0.val from rfl, show (1 : ℕ) = v1.val from rfl, hs2 S v0 v1, hs2 P v0 v1, hs2 Q v0 v1] at this; exact this
    have e02 : ((decide (v0 ∈ S) || decide (v2 ∈ S)) ||
        (u && ((decide (v0 ∈ P) || decide (v2 ∈ P)) && (decide (v0 ∈ Q) || decide (v2 ∈ Q))))) = true := by
      have := hf02; dsimp only at this
      rw [show (0 : ℕ) = v0.val from rfl, show (2 : ℕ) = v2.val from rfl, hs2 S v0 v2, hs2 P v0 v2, hs2 Q v0 v2] at this; exact this
    have e12 : ((decide (v1 ∈ S) || decide (v2 ∈ S)) ||
        (u && ((decide (v1 ∈ P) || decide (v2 ∈ P)) && (decide (v1 ∈ Q) || decide (v2 ∈ Q))))) = true := by
      have := hf12; dsimp only at this
      rw [show (1 : ℕ) = v1.val from rfl, show (2 : ℕ) = v2.val from rfl, hs2 S v1 v2, hs2 P v1 v2, hs2 Q v1 v2] at this; exact this
    exact bool_triangle_impossible _ _ _ _ _ _ _ _ _ _ e0 e1 e2 e01 e02 e12

end PEqualNP.Outside.L_meta_420_aux

theorem PEqualNP.Outside.L_meta_420 : ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ (∃ A : Finset ℕ, A.card ≤ 1 ∧ ∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g → g.op = PEqualNP.CircuitLowerBounds.GateOp.and → j ∈ A) ∧ ∀ x : Fin 5 → Bool, (C.eval (List.ofFn x) = true ↔ ∃ u v : Fin 5, (u.val, v.val) ∈ ([(0, 1), (0, 2), (1, 2), (1, 3), (2, 4)] : List (ℕ × ℕ)) ∧ x u = true ∧ x v = true) := by
  rintro ⟨C, hm, ⟨A, hAcard, hA⟩, heval⟩
  rcases PEqualNP.Outside.L_meta_420_aux.circuit_at_most_one_and (n := 5) C hm A hAcard hA with ⟨P, Q, hw⟩
  have hfz : C.eval (List.ofFn (fun _ : Fin 5 => false)) = false := by
    by_contra h
    have ht : C.eval (List.ofFn (fun _ : Fin 5 => false)) = true := by cases hc : C.eval _ <;> simp_all
    rcases (heval _).mp ht with ⟨u, v, _, hu, _⟩
    simp at hu
  have hfs : ∀ k : ℕ, C.eval (List.ofFn (fun i : Fin 5 => decide (i.val = k))) = false := by
    intro k
    by_contra h
    have ht : C.eval (List.ofFn (fun i : Fin 5 => decide (i.val = k))) = true := by cases hc : C.eval _ <;> simp_all
    rcases (heval _).mp ht with ⟨u, v, huv, hu, hv⟩
    have hu' : u.val = k := of_decide_eq_true hu
    have hv' : v.val = k := of_decide_eq_true hv
    have heq : u.val = v.val := hu'.trans hv'.symm
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at huv
    omega
  have hfe : ∀ a b : Fin 5, (a.val, b.val) ∈ ([(0, 1), (0, 2), (1, 2)] : List (ℕ × ℕ)) →
      C.eval (List.ofFn (fun i : Fin 5 => decide (i.val = a.val ∨ i.val = b.val))) = true := by
    intro a b hab
    apply (heval _).mpr
    refine ⟨a, b, ?_, by simp, by simp⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hab ⊢
    tauto
  exact PEqualNP.Outside.L_meta_420_aux.triangle_contradiction (by omega) hw hfz (hfs 0) (hfs 1) (hfs 2)
    (hfe ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp))
    (hfe ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp))
    (hfe ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp))
