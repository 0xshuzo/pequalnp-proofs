import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2788_aux

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

def appendGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

lemma fold_prefix (gs : List Gate) (w : List Bool) :
    ∃ t : List Bool, gs.foldl appendGate w = w ++ t := by
  induction gs generalizing w with
  | nil => exact ⟨[],by simp⟩
  | cons g gs ih =>
    obtain ⟨t,ht⟩ := ih (appendGate w g)
    refine ⟨[g.op.eval (g.inputs.map (fun i => w.getD i false))] ++ t, ?_⟩
    rw [List.foldl_cons, ht]
    simp [appendGate, List.append_assoc]

lemma fold_length (gs : List Gate) (w : List Bool) :
    (gs.foldl appendGate w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, appendGate, List.length_append, List.length_cons, List.length_nil]
    omega

def val {d : ℕ} (C : Circuit) (x : Fin d → Bool) (w : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD w false

lemma val_input {d : ℕ} (C : Circuit) (x : Fin d → Bool) (w : ℕ) (hw : w < d) :
    val C x w = x ⟨w,hw⟩ := by
  obtain ⟨tail,ht⟩ := fold_prefix C.gates (List.ofFn x)
  unfold val Circuit.wires
  change (C.gates.foldl appendGate (List.ofFn x)).getD w false = _
  rw [ht, List.getD_append _ _ _ _ (by simpa using hw),
    List.getD_eq_getElem _ _ (by simpa using hw)]
  simp

lemma val_gate {d : ℕ} (C : Circuit) (reads : ReadsBack d C) (x : Fin d → Bool)
    (j : ℕ) (hj : j < C.size) :
    val C x (d+j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (val C x)) := by
  have hlen : j < C.gates.length := hj
  let w := (C.gates.take j).foldl appendGate (List.ofFn x)
  let g := gateAt C j
  let z := g.op.eval (g.inputs.map (fun i => w.getD i false))
  have split : C.gates = C.gates.take j ++ g :: C.gates.drop (j+1) := by
    calc
      _ = C.gates.take j ++ C.gates.drop j := (List.take_append_drop _ _).symm
      _ = _ := by
        have gg : g = C.gates[j] := List.getD_eq_getElem _ _ hlen
        rw [List.drop_eq_getElem_cons hlen, gg]
  obtain ⟨tail,ht⟩ := fold_prefix (C.gates.drop (j+1)) (w ++ [z])
  have ws : C.wires (List.ofFn x) = (w ++ [z]) ++ tail := by
    change C.gates.foldl appendGate (List.ofFn x) = _
    rw [split, List.foldl_append, List.foldl_cons]
    exact ht
  have wl : w.length = d+j := by simp [w,fold_length,Nat.min_eq_left hlen.le]
  have atgate : val C x (d+j) = z := by
    unfold val
    rw [ws, List.append_assoc, ← wl, List.getD_append_right _ _ _ _ le_rfl]
    simp
  rw [atgate]
  unfold z
  congr 1
  apply List.map_congr_left
  intro i hi
  have lt : i < w.length := by rw [wl]; exact reads j hlen i hi
  unfold val
  rw [ws,List.append_assoc,List.getD_append _ _ _ _ lt]

def cross (d : ℕ) (C : Circuit) (side : ℕ → Bool) (w : ℕ) : Bool :=
  (List.range C.size).any (fun j =>
    (gateAt C j).inputs.contains w && (side w != side (d+j)))

lemma crossing {d : ℕ} {C : Circuit} {side : ℕ → Bool} {w j : ℕ} (hj : j < C.size)
    (mem : w ∈ (gateAt C j).inputs) (cut : side w ≠ side (d+j)) : cross d C side w = true := by
  apply List.any_eq_true.mpr
  exact ⟨j,List.mem_range.mpr hj,by simpa using And.intro mem cut⟩

def mix {d : ℕ} (side : ℕ → Bool) (x y : Fin d → Bool) : Fin d → Bool :=
  fun i => if side i.val then x i else y i

lemma val_mix {d : ℕ} (C : Circuit) (side : ℕ → Bool) (reads : ReadsBack d C)
    (x y : Fin d → Bool)
    (cross_equal : ∀ w < d+C.size, cross d C side w = true → val C x w = val C y w)
    (w : ℕ) (hw : w < d+C.size) :
    val C (mix side x y) w = if side w then val C x w else val C y w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases base : w < d
    · simp only [val_input C _ w base, mix]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt base)
      have hj : j < C.size := by omega
      have read (i : ℕ) (hi : i ∈ (gateAt C j).inputs) :
          val C (mix side x y) i = if side (d+j) then val C x i else val C y i := by
        have ilt := reads j hj i hi
        rw [ih i ilt (ilt.trans hw)]
        by_cases hs : side i = side (d+j)
        · rw [hs]
        · rw [cross_equal i (ilt.trans hw) (crossing hj hi hs), ite_self, ite_self]
      rw [val_gate C reads _ j hj]
      have hm := List.map_congr_left (l := (gateAt C j).inputs) read
      rw [hm]
      cases hs : side (d+j) <;> simp [hs, val_gate C reads _ j hj]

def Fits {d k : ℕ} (a b : Fin k ↪ Fin d) (fixed x : Fin d → Bool) : Prop :=
  ∀ j, (∀ i, a i ≠ j) → (∀ i, b i ≠ j) → x j = fixed j

def paid {d k : ℕ} (a b : Fin k ↪ Fin d) (C : Circuit) (side : ℕ → Bool) : Finset (Fin k) :=
  univ.filter (fun i => cross d C side (a i).val || cross d C side (b i).val)

def gates (d : ℕ) (C : Circuit) (side : ℕ → Bool) : Finset ℕ :=
  (range C.size).filter (fun j => cross d C side (d+j))

lemma recover {d k : ℕ} (a b : Fin k ↪ Fin d) (fixed : Fin d → Bool)
    (C : Circuit) (side : ℕ → Bool) (reads : ReadsBack d C) (hout : C.output < d+C.size)
    (sides : ∀ i, side (a i).val = true ∧ side (b i).val = false)
    (accepts : ∀ x, Fits a b fixed x →
      (C.eval (List.ofFn x) = true ↔ ∀ i, x (a i) = true ∨ x (b i) = true)) :
    ∀ x y : Fin d → Bool, Fits a b fixed x → Fits a b fixed y →
      (∀ i, x (b i) = !(x (a i)) ∧ y (b i) = !(y (a i))) →
      (∀ i ∈ paid a b C side, x (a i) = y (a i)) →
      (∀ j ∈ gates d C side, val C x (d+j) = val C y (d+j)) → x = y := by
  classical
  have distinguish (x y : Fin d → Bool) (hx : Fits a b fixed x) (hy : Fits a b fixed y)
      (compl : ∀ i, x (b i) = !(x (a i)) ∧ y (b i) = !(y (a i)))
      (hp : ∀ i ∈ paid a b C side, x (a i) = y (a i))
      (hg : ∀ j ∈ gates d C side, val C x (d+j) = val C y (d+j))
      (i : Fin k) (xf : x (a i) = false) (yt : y (a i) = true) : False := by
    have cirAgree (w : ℕ) (hw : w < d+C.size) (hc : cross d C side w = true) :
        val C x w = val C y w := by
      by_cases wd : w < d
      · rw [val_input C x w wd, val_input C y w wd]
        let j : Fin d := ⟨w,wd⟩
        change x j = y j
        by_cases ha : ∃ i, a i = j
        · obtain ⟨s,hs⟩ := ha
          rw [← hs]
          have h : cross d C side (a s).val = true := by simpa [hs,j] using hc
          exact hp s (by simp [paid,h])
        by_cases hb : ∃ i, b i = j
        · obtain ⟨s,hs⟩ := hb
          rw [← hs,(compl s).1,(compl s).2]
          have h : cross d C side (b s).val = true := by simpa [hs,j] using hc
          rw [hp s (by simp [paid,h])]
        exact (hx j (fun i h => ha ⟨i,h⟩) (fun i h => hb ⟨i,h⟩)).trans
          (hy j (fun i h => ha ⟨i,h⟩) (fun i h => hb ⟨i,h⟩)).symm
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt wd)
        exact hg j (by simp [gates,hc,show j < C.size by omega])
    have xok : val C x C.output = true := (accepts x hx).mpr (fun j => by
      cases h : x (a j) <;> simp [h,(compl j).1])
    have yok : val C y C.output = true := (accepts y hy).mpr (fun j => by
      cases h : y (a j) <;> simp [h,(compl j).2])
    let z := mix side x y
    have hz : Fits a b fixed z := by
      intro j ha hb
      simp [z,mix,hx j ha hb,hy j ha hb]
    have zo : val C z C.output = true := (val_mix C side reads x y cirAgree _ hout).trans
      (by simp [xok,yok])
    have he := ((accepts z hz).mp zo) i
    simp [z,mix,(sides i).1,(sides i).2,xf,(compl i).2,yt] at he
  intro x y hx hy compl hp hg
  have he (i : Fin k) : x (a i) = y (a i) := by
    cases ex : x (a i) <;> cases ey : y (a i)
    · rfl
    · exact False.elim (distinguish x y hx hy compl hp hg i ex ey)
    · exact False.elim (distinguish y x hy hx (fun j => (compl j).symm)
        (fun j hj => (hp j hj).symm) (fun j hj => (hg j hj).symm) i ey ex)
    · rfl
  funext j
  by_cases ha : ∃ i, a i = j
  · obtain ⟨i,rfl⟩ := ha
    exact he i
  by_cases hb : ∃ i, b i = j
  · obtain ⟨i,rfl⟩ := hb
    rw [(compl i).1,(compl i).2,he i]
  exact (hx j (fun i h => ha ⟨i,h⟩) (fun i h => hb ⟨i,h⟩)).trans
    (hy j (fun i h => ha ⟨i,h⟩) (fun i h => hb ⟨i,h⟩)).symm

lemma count {d k : ℕ} (a b : Fin k ↪ Fin d) (fixed : Fin d → Bool)
    (C : Circuit) (side : ℕ → Bool) (reads : ReadsBack d C) (hout : C.output < d+C.size)
    (sides : ∀ i, side (a i).val = true ∧ side (b i).val = false)
    (accepts : ∀ x, Fits a b fixed x →
      (C.eval (List.ofFn x) = true ↔ ∀ i, x (a i) = true ∨ x (b i) = true)) :
    k ≤ (paid a b C side).card + (gates d C side).card := by
  classical
  let x (z : Fin k → Bool) (u : Fin d) :=
    if ha : ∃ i, a i = u then z ha.choose
    else if hb : ∃ i, b i = u then !(z hb.choose)
    else fixed u
  have ax (z : Fin k → Bool) (i : Fin k) : x z (a i) = z i := by
    have ha : ∃ j, a j = a i := ⟨i,rfl⟩
    dsimp only [x]
    rw [dite_eq_left ha,a.injective (ha.choose_spec)]
  have bx (z : Fin k → Bool) (i : Fin k) : x z (b i) = !(z i) := by
    have ha : ¬∃ j, a j = b i := by
      rintro ⟨j,eq⟩
      have h := (sides j).1
      rw [eq,(sides i).2] at h
      contradiction
    have hb : ∃ j, b j = b i := ⟨i,rfl⟩
    dsimp only [x]
    rw [dite_eq_right ha,dite_eq_left hb,b.injective (hb.choose_spec)]
  have fx (z : Fin k → Bool) : Fits a b fixed (x z) := by
    intro j ha hb
    dsimp only [x]
    rw [dite_eq_right (fun ⟨i,h⟩ => ha i h),dite_eq_right (fun ⟨i,h⟩ => hb i h)]
  let enc (z : Fin k → Bool) :
      (paid a b C side → Bool) × (gates d C side → Bool) :=
    (fun i => x z (a i), fun j => val C (x z) (d+j))
  have inj : Function.Injective enc := by
    intro z w h
    have eq := recover a b fixed C side reads hout sides accepts (x z) (x w) (fx z) (fx w)
      (fun i => by simp [ax,bx])
      (fun i hi => congrFun (congrArg Prod.fst h) ⟨i,hi⟩)
      (fun j hj => congrFun (congrArg Prod.snd h) ⟨j,hj⟩)
    funext i
    rw [← ax z i, ← ax w i,eq]
  have hc := Fintype.card_le_of_injective enc inj
  simp [Fintype.card_prod,Fintype.card_fun,←pow_add] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

end PEqualNP.Outside.L_lib_2788_aux

theorem PEqualNP.Outside.L_lib_2788 :
    ∀ (d k : ℕ) (a b : Fin k ↪ Fin d) (fixed : Fin d → Bool)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (side : ℕ → Bool),
  PEqualNP.MetaComplexity.NestedCover.ReadsBack d C → C.output < d+C.size →
  (∀ i, side (a i).val = true ∧ side (b i).val = false) →
  let fits := fun (x : Fin d → Bool) =>
    ∀ j, (∀ i, a i ≠ j) → (∀ i, b i ≠ j) → x j = fixed j
  (∀ x, fits x →
    (C.eval (List.ofFn x) = true ↔ ∀ i, x (a i) = true ∨ x (b i) = true)) →
  let cross := fun (w : ℕ) => (List.range C.size).any (fun j =>
    (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.contains w &&
      (side w != side (d+j)))
  let paid := (Finset.univ : Finset (Fin k)).filter (fun i =>
    cross (a i).val || cross (b i).val)
  let gates := (Finset.range C.size).filter (fun j => cross (d+j))
  (∀ x y : Fin d → Bool, fits x → fits y →
    (∀ i, x (b i) = !(x (a i)) ∧ y (b i) = !(y (a i))) →
    (∀ i ∈ paid, x (a i) = y (a i)) →
    (∀ j ∈ gates, (C.wires (List.ofFn x)).getD (d+j) false =
      (C.wires (List.ofFn y)).getD (d+j) false) → x = y) ∧
  k ≤ paid.card + gates.card := by
  intro d k a b fixed C side reads out sides fits acc cross paid gates
  exact ⟨PEqualNP.Outside.L_lib_2788_aux.recover a b fixed C side reads out sides acc,
    PEqualNP.Outside.L_lib_2788_aux.count a b fixed C side reads out sides acc⟩
