import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17864

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def D : Finset (Fin 13) :=
  {(0 : Fin 13), (1 : Fin 13), (3 : Fin 13), (9 : Fin 13)}

def ptLine (p l : Fin 13) : List Bool :=
  (List.ofFn fun x : Fin 13 => Decidable.decide (x = p)) ++
    List.ofFn fun x : Fin 13 => Decidable.decide (x = l)

def quadIn (Q : Finset (Fin 13)) : List Bool :=
  (List.ofFn fun x : Fin 13 => Decidable.decide (x ∈ Q)) ++
    List.ofFn fun x : Fin 13 => Decidable.decide (∀ y ∈ Q, y - x ∉ D)

def isQuad (Q : Finset (Fin 13)) : Prop :=
  Q.card = 4 ∧ ∀ l : Fin 13, (Q.filter fun p => p - l ∈ D).card ≤ 2

def valid (C : Circuit) (ins : List ℕ) : Prop :=
  let ext : List Bool → List Bool := fun v => v ++ [ins.any fun i => v.getD i false]
  (∀ p l : Fin 13, p - l ∈ D → C.eval (ext (ptLine p l)) = true) ∧
    ∀ Q : Finset (Fin 13), isQuad Q → C.eval (ext (quadIn Q)) = false

def noAA (C : Circuit) : Prop :=
  ¬∃ (j : Fin C.gates.length), ∃ w ∈ (C.gates.get j).inputs,
    (C.gates.get j).op = .and ∧ 27 ≤ w ∧ ∃ i : Fin C.gates.length,
      w = 27+i.val ∧ (C.gates.get i).op = .and

def lastOr (C : Circuit) : Prop := (NestedCover.gateAt C (C.size-1)).op = .or
def good (s : ℕ) (ins : List ℕ) : Prop :=
  ∃ C : Circuit,
    C.size = s ∧
    Monotone2 C ∧
    (∀ j : Fin C.gates.length, ∀ a ∈ (C.gates.get j).inputs, a < 27 + j.val) ∧
    noAA C ∧ lastOr C ∧ valid C ins

def wireMap (σ τ : Fin 13 → Fin 13) (w : ℕ) : ℕ :=
  if h1 : w < 13 then (σ ⟨w, h1⟩).val
  else if h2 : w < 26 then 13 + (τ ⟨w - 13, by omega⟩).val
  else w

def mapCircuit (σ τ : Fin 13 → Fin 13) (C : Circuit) : Circuit :=
  ⟨C.gates.map fun g => ⟨g.op, g.inputs.map (wireMap σ τ)⟩, wireMap σ τ C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma getD_append_left_lt (w t : List Bool) (i : ℕ) (hi : i < w.length) :
    (w ++ t).getD i false = w.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_self (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (le_refl w.length)]
  simp

lemma getD_ge_len (w : List Bool) (i : ℕ) (hi : w.length ≤ i) :
    w.getD i false = false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

lemma ptLine_len (p l : Fin 13) : (ptLine p l).length = 26 := by
  simp [ptLine]

lemma quadIn_len (Q : Finset (Fin 13)) : (quadIn Q).length = 26 := by
  simp [quadIn]

lemma wireMap_lt26 (σ τ : Fin 13 → Fin 13) (w : ℕ) (hw : w < 26) :
    wireMap σ τ w < 26 := by
  unfold wireMap
  split_ifs with h1
  · have := (σ ⟨w, h1⟩).isLt; omega
  · have := (τ ⟨w - 13, by omega⟩).isLt; omega

lemma wireMap_ge26 (σ τ : Fin 13 → Fin 13) (w : ℕ) (hw : 26 ≤ w) :
    wireMap σ τ w = w := by
  unfold wireMap
  have h1 : ¬ w < 13 := by omega
  have h2 : ¬ w < 26 := by omega
  simp [h1, h2]

lemma get_map (σ τ : Fin 13 → Fin 13) (C : Circuit)
    (j : Fin (mapCircuit σ τ C).gates.length) :
    (mapCircuit σ τ C).gates.get j =
      ⟨(C.gates.get ⟨j.val,by simpa [mapCircuit] using j.isLt⟩).op,
        (C.gates.get ⟨j.val,by simpa [mapCircuit] using j.isLt⟩).inputs.map (wireMap σ τ)⟩ := by
  rw [List.get_eq_getElem,List.get_eq_getElem]
  simp [mapCircuit]

lemma mapped_noAA (σ τ : Fin 13 → Fin 13) (C : Circuit) (h : noAA C) :
    noAA (mapCircuit σ τ C) := by
  rintro ⟨j,w,hmem,hand,hw,i,hi,hprev⟩
  rw [get_map] at hmem hand hprev
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hmem
  have high : 26 ≤ a := by
    by_contra! low
    have := wireMap_lt26 σ τ a low
    omega
  rw [wireMap_ge26 σ τ a high] at hw hi
  exact h ⟨⟨j.val,by simpa [mapCircuit] using j.isLt⟩,a,ha,hand,hw,
    ⟨i.val,by simpa [mapCircuit] using i.isLt⟩,hi,hprev⟩

lemma mapped_last (σ τ : Fin 13 → Fin 13) (C : Circuit) (h : lastOr C) :
    lastOr (mapCircuit σ τ C) := by
  cases hg : C.gates with
  | nil => simp [lastOr,NestedCover.gateAt,mapCircuit,Circuit.size,hg,List.getD_eq_getElem?_getD]
  | cons a as =>
    have bound : C.size-1<C.gates.length := by simp [Circuit.size,hg]
    have len : (mapCircuit σ τ C).size=C.size := by simp [mapCircuit,Circuit.size]
    have bound' : C.size-1 < (mapCircuit σ τ C).gates.length := by simpa [mapCircuit] using bound
    change ((mapCircuit σ τ C).gates.getD ((mapCircuit σ τ C).size-1) _).op = _
    change (C.gates.getD (C.size-1) _).op = _ at h
    rw [len,List.getD_eq_getElem _ _ bound']
    rw [List.getD_eq_getElem _ _ bound] at h
    simpa [mapCircuit] using h

lemma foldl_map_wires (σ τ : Fin 13 → Fin 13) (gs : List Gate) (w w' : List Bool)
    (hlen : w.length = w'.length) (hlen26 : 26 ≤ w.length)
    (hinit : ∀ i : ℕ, w'.getD (wireMap σ τ i) false = w.getD i false) :
    ∀ i : ℕ,
      ((gs.map fun g => ⟨g.op, g.inputs.map (wireMap σ τ)⟩).foldl step w').getD (wireMap σ τ i) false =
      (gs.foldl step w).getD i false := by
  induction gs generalizing w w' with
  | nil => exact hinit
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih (step w g) (step w' ⟨g.op, g.inputs.map (wireMap σ τ)⟩)
    · simp [step, hlen]
    · simp only [step, List.length_append, List.length_cons, List.length_nil]; omega
    · intro i
      by_cases hlt : i < w.length
      · have hlt' : wireMap σ τ i < w'.length := by
          by_cases h26 : i < 26
          · have := wireMap_lt26 σ τ i h26; omega
          · rw [wireMap_ge26 σ τ i (by omega)]; omega
        simp only [step]
        rw [getD_append_left_lt w' _ _ hlt', getD_append_left_lt w _ _ hlt]
        exact hinit i
      · by_cases heq : i = w.length
        · subst heq
          have hwm : wireMap σ τ w.length = w'.length := by
            rw [wireMap_ge26 σ τ w.length hlen26, hlen]
          simp only [step]
          rw [hwm, getD_append_self, getD_append_self]
          congr 1
          rw [List.map_map]
          apply List.map_congr_left
          intro a _
          exact hinit a
        · have hge : (step w g).length ≤ i := by
            simp only [step, List.length_append, List.length_cons, List.length_nil]; omega
          have hge' : (step w' ⟨g.op, g.inputs.map (wireMap σ τ)⟩).length ≤ wireMap σ τ i := by
            rw [wireMap_ge26 σ τ i (by omega)]
            simp only [step, List.length_append, List.length_cons, List.length_nil]; omega
          rw [getD_ge_len _ _ hge', getD_ge_len _ _ hge]

lemma good_replace (s : ℕ) (ins ins' : List ℕ)
    (heq : ∀ v : List Bool, v.length = 26 →
      (ins'.any fun i => v.getD i false) = (ins.any fun i => v.getD i false))
    (h : good s ins) : good s ins' := by
  obtain ⟨C, hsz, hmono, hrb, hn, hl, hval1, hval2⟩ := h
  refine ⟨C, hsz, hmono, hrb, hn, hl, ?_, ?_⟩
  · intro p l hpl
    have h1 := hval1 p l hpl
    have h2 := heq (ptLine p l) (ptLine_len p l)
    dsimp only at h1 ⊢
    rw [h2]
    exact h1
  · intro Q hQ
    have h1 := hval2 Q hQ
    have h2 := heq (quadIn Q) (quadIn_len Q)
    dsimp only at h1 ⊢
    rw [h2]
    exact h1

lemma good_swap (s a b : ℕ) (h : good s [a, b]) : good s [b, a] := by
  apply good_replace s [a, b] [b, a] _ h
  intro v _
  simp [Bool.or_comm]

lemma good_aut (s : ℕ) (ins : List ℕ) (σ σi τ τi : Fin 13 → Fin 13)
    (hσ1 : ∀ p, σi (σ p) = p) (hσ2 : ∀ p, σ (σi p) = p)
    (hτ1 : ∀ l, τi (τ l) = l) (hτ2 : ∀ l, τ (τi l) = l)
    (hD : ∀ p l : Fin 13, σ p - τ l ∈ D ↔ p - l ∈ D)
    (h : good s ins) : good s (ins.map (wireMap σ τ)) := by
  obtain ⟨C, hsz, hmono, hrb, hn, hl, hval1, hval2⟩ := h
  refine ⟨mapCircuit σ τ C, ?_, ?_, ?_, mapped_noAA σ τ C hn, mapped_last σ τ C hl, ?_, ?_⟩
  · simp only [Circuit.size] at hsz ⊢
    simp [mapCircuit, hsz]
  · intro g hg
    simp only [mapCircuit, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    have hm := hmono g0 hg0
    exact ⟨hm.1, by simpa using hm.2⟩
  · intro j a ha
    have hj : j.val < C.gates.length := by simpa [mapCircuit] using j.isLt
    have hget : (mapCircuit σ τ C).gates.get j =
        ⟨(C.gates.get ⟨j.val, hj⟩).op, (C.gates.get ⟨j.val, hj⟩).inputs.map (wireMap σ τ)⟩ := by
      rw [List.get_eq_getElem, List.get_eq_getElem]
      simp [mapCircuit]
    rw [hget] at ha
    simp only [List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have hblt : b < 27 + j.val := hrb ⟨j.val, hj⟩ b hb
    by_cases h26 : b < 26
    · have := wireMap_lt26 σ τ b h26; omega
    · rw [wireMap_ge26 σ τ b (by omega)]; exact hblt
  · have heval_eq : ∀ (v v' : List Bool), v.length = 26 → v'.length = 26 →
        (∀ p : Fin 13, v'.getD (σ p).val false = v.getD p.val false) →
        (∀ l : Fin 13, v'.getD (13 + (τ l).val) false = v.getD (13 + l.val) false) →
        (mapCircuit σ τ C).eval (v' ++ [(ins.map (wireMap σ τ)).any fun i => v'.getD i false]) =
        C.eval (v ++ [ins.any fun i => v.getD i false]) := by
      intro v v' hv hv' hp hl
      have hv_map : ∀ i : ℕ, v'.getD (wireMap σ τ i) false = v.getD i false := by
        intro i
        by_cases h1 : i < 13
        · unfold wireMap; simp only [h1, ↓reduceDIte]; exact hp ⟨i, h1⟩
        · by_cases h2 : i < 26
          · unfold wireMap
            simp only [h1, h2, ↓reduceDIte]
            have h3 := hl ⟨i - 13, by omega⟩
            have h4 : 13 + (i - 13) = i := by omega
            rwa [h4] at h3
          · rw [wireMap_ge26 σ τ i (by omega)]
            rw [getD_ge_len v' i (by omega), getD_ge_len v i (by omega)]
      have hany : ((ins.map (wireMap σ τ)).any fun i => v'.getD i false) =
          (ins.any fun i => v.getD i false) := by
        rw [List.any_map]
        congr 1
        funext i
        exact hv_map i
      rw [hany]
      set b := ins.any fun i => v.getD i false
      have hinit : ∀ i : ℕ, (v' ++ [b]).getD (wireMap σ τ i) false = (v ++ [b]).getD i false := by
        intro i
        by_cases h26 : i < 26
        · have hlt' : wireMap σ τ i < v'.length := by rw [hv']; exact wireMap_lt26 σ τ i h26
          rw [getD_append_left_lt v' [b] _ hlt', getD_append_left_lt v [b] _ (by omega)]
          exact hv_map i
        · by_cases h27 : i = 26
          · subst h27
            rw [wireMap_ge26 σ τ 26 (by omega)]
            rw [← hv', getD_append_self, hv', ← hv, getD_append_self]
          · rw [wireMap_ge26 σ τ i (by omega)]
            rw [getD_ge_len (v' ++ [b]) i (by simp [hv']; omega),
                getD_ge_len (v ++ [b]) i (by simp [hv]; omega)]
      exact foldl_map_wires σ τ C.gates (v ++ [b]) (v' ++ [b])
        (by simp [hv, hv']) (by simp [hv]) hinit C.output
    intro p' l' hpl'
    let p := σi p'
    let l := τi l'
    have hpl : p - l ∈ D := by
      have h1 := (hD p l).mp
      rw [hσ2 p', hτ2 l'] at h1
      exact h1 hpl'
    rw [heval_eq (ptLine p l) (ptLine p' l') (ptLine_len p l) (ptLine_len p' l')]
    · exact hval1 p l hpl
    · intro q
      have hlt1 : (σ q).val < (List.ofFn fun x : Fin 13 => Decidable.decide (x = p')).length := by simp
      have hlt2 : q.val < (List.ofFn fun x : Fin 13 => Decidable.decide (x = p)).length := by simp
      simp only [ptLine]
      rw [getD_append_left_lt _ _ _ hlt1, getD_append_left_lt _ _ _ hlt2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte,
        Option.getD_some, Fin.eta]
      have hiff : σ q = p' ↔ q = p := by
        constructor
        · intro hq; calc q = σi (σ q) := (hσ1 q).symm
            _ = σi p' := by rw [hq]
        · intro hq; rw [hq]; exact hσ2 p'
      simp [hiff]
    · intro r
      simp only [ptLine, List.getD_eq_getElem?_getD]
      have hlen1 : (List.ofFn fun x : Fin 13 => Decidable.decide (x = p')).length = 13 := by simp
      have hlen2 : (List.ofFn fun x : Fin 13 => Decidable.decide (x = p)).length = 13 := by simp
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      simp only [hlen1, hlen2, Nat.add_sub_cancel_left, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte,
        Option.getD_some, Fin.eta]
      have hiff : τ r = l' ↔ r = l := by
        constructor
        · intro hr; calc r = τi (τ r) := (hτ1 r).symm
            _ = τi l' := by rw [hr]
        · intro hr; rw [hr]; exact hτ2 l'
      simp [hiff]
  · have heval_eq : ∀ (v v' : List Bool), v.length = 26 → v'.length = 26 →
        (∀ p : Fin 13, v'.getD (σ p).val false = v.getD p.val false) →
        (∀ l : Fin 13, v'.getD (13 + (τ l).val) false = v.getD (13 + l.val) false) →
        (mapCircuit σ τ C).eval (v' ++ [(ins.map (wireMap σ τ)).any fun i => v'.getD i false]) =
        C.eval (v ++ [ins.any fun i => v.getD i false]) := by
      intro v v' hv hv' hp hl
      have hv_map : ∀ i : ℕ, v'.getD (wireMap σ τ i) false = v.getD i false := by
        intro i
        by_cases h1 : i < 13
        · unfold wireMap; simp only [h1, ↓reduceDIte]; exact hp ⟨i, h1⟩
        · by_cases h2 : i < 26
          · unfold wireMap
            simp only [h1, h2, ↓reduceDIte]
            have h3 := hl ⟨i - 13, by omega⟩
            have h4 : 13 + (i - 13) = i := by omega
            rwa [h4] at h3
          · rw [wireMap_ge26 σ τ i (by omega)]
            rw [getD_ge_len v' i (by omega), getD_ge_len v i (by omega)]
      have hany : ((ins.map (wireMap σ τ)).any fun i => v'.getD i false) =
          (ins.any fun i => v.getD i false) := by
        rw [List.any_map]
        congr 1
        funext i
        exact hv_map i
      rw [hany]
      set b := ins.any fun i => v.getD i false
      have hinit : ∀ i : ℕ, (v' ++ [b]).getD (wireMap σ τ i) false = (v ++ [b]).getD i false := by
        intro i
        by_cases h26 : i < 26
        · have hlt' : wireMap σ τ i < v'.length := by rw [hv']; exact wireMap_lt26 σ τ i h26
          rw [getD_append_left_lt v' [b] _ hlt', getD_append_left_lt v [b] _ (by omega)]
          exact hv_map i
        · by_cases h27 : i = 26
          · subst h27
            rw [wireMap_ge26 σ τ 26 (by omega)]
            rw [← hv', getD_append_self, hv', ← hv, getD_append_self]
          · rw [wireMap_ge26 σ τ i (by omega)]
            rw [getD_ge_len (v' ++ [b]) i (by simp [hv']; omega),
                getD_ge_len (v ++ [b]) i (by simp [hv]; omega)]
      exact foldl_map_wires σ τ C.gates (v ++ [b]) (v' ++ [b])
        (by simp [hv, hv']) (by simp [hv]) hinit C.output
    intro Q' hQ'
    let Q := Q'.image σi
    have hσi_inj : Function.Injective σi := Function.LeftInverse.injective hσ2
    have hσ_inj : Function.Injective σ := Function.LeftInverse.injective hσ1
    have hmemQ : ∀ p : Fin 13, σ p ∈ Q' ↔ p ∈ Q := by
      intro p
      constructor
      · intro hp; exact Finset.mem_image.mpr ⟨σ p, hp, hσ1 p⟩
      · intro hp
        rcases Finset.mem_image.mp hp with ⟨p', hp', hpeq⟩
        have : σ p = p' := by rw [← hpeq, hσ2 p']
        rwa [this]
    have hQ : isQuad Q := by
      refine ⟨?_, ?_⟩
      · rw [Finset.card_image_of_injective Q' hσi_inj]; exact hQ'.1
      · intro l
        have hsub : (Q.filter fun p => p - l ∈ D).image σ = Q'.filter fun p' => p' - τ l ∈ D := by
          ext p'
          simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨p, ⟨hpQ, hpl⟩, rfl⟩
            exact ⟨(hmemQ p).mpr hpQ, (hD p l).mpr hpl⟩
          · rintro ⟨hp', hp'l⟩
            refine ⟨σi p', ⟨Finset.mem_image.mpr ⟨p', hp', rfl⟩, ?_⟩, hσ2 p'⟩
            have h1 := (hD (σi p') l).mp
            rw [hσ2 p'] at h1
            exact h1 hp'l
        rw [← Finset.card_image_of_injective _ hσ_inj, hsub]
        exact hQ'.2 (τ l)
    rw [heval_eq (quadIn Q) (quadIn Q') (quadIn_len Q) (quadIn_len Q')]
    · exact hval2 Q hQ
    · intro p
      have hlt1 : (σ p).val < (List.ofFn fun x : Fin 13 => Decidable.decide (x ∈ Q')).length := by simp
      have hlt2 : p.val < (List.ofFn fun x : Fin 13 => Decidable.decide (x ∈ Q)).length := by simp
      simp only [quadIn]
      rw [getD_append_left_lt _ _ _ hlt1, getD_append_left_lt _ _ _ hlt2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte,
        Option.getD_some, Fin.eta]
      simp [hmemQ p]
    · intro l
      simp only [quadIn, List.getD_eq_getElem?_getD]
      have hlen1 : (List.ofFn fun x : Fin 13 => Decidable.decide (x ∈ Q')).length = 13 := by simp
      have hlen2 : (List.ofFn fun x : Fin 13 => Decidable.decide (x ∈ Q)).length = 13 := by simp
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      simp only [hlen1, hlen2, Nat.add_sub_cancel_left, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte,
        Option.getD_some, Fin.eta]
      have hiff : (∀ y ∈ Q', y - τ l ∉ D) ↔ (∀ y ∈ Q, y - l ∉ D) := by
        constructor
        · intro h1 y hy hyl
          exact h1 (σ y) ((hmemQ y).mpr hy) ((hD y l).mpr hyl)
        · intro h1 y' hy' hy'l
          have hyQ : σi y' ∈ Q := Finset.mem_image.mpr ⟨y', hy', rfl⟩
          have h2 := (hD (σi y') l).mp
          rw [hσ2 y'] at h2
          exact h1 (σi y') hyQ (h2 hy'l)
      simp [hiff]

lemma good_shift (s : ℕ) (ins : List ℕ) (c : Fin 13) (h : good s ins) :
    good s (ins.map (wireMap (fun x => x + c) (fun x => x + c))) := by
  apply good_aut s ins (fun x => x + c) (fun x => x - c) (fun x => x + c) (fun x => x - c)
    (fun p => by abel) (fun p => by abel) (fun l => by abel) (fun l => by abel)
    (fun p l => by simp [add_sub_add_right_eq_sub]) h

lemma good_frob3 (s : ℕ) (ins : List ℕ) (h : good s ins) :
    good s (ins.map (wireMap (fun x => 3 * x) (fun x => 3 * x))) := by
  apply good_aut s ins (fun x => 3 * x) (fun x => 9 * x) (fun x => 3 * x) (fun x => 9 * x)
    (by decide) (by decide) (by decide) (by decide) (by decide) h

lemma good_frob9 (s : ℕ) (ins : List ℕ) (h : good s ins) :
    good s (ins.map (wireMap (fun x => 9 * x) (fun x => 9 * x))) := by
  apply good_aut s ins (fun x => 9 * x) (fun x => 3 * x) (fun x => 9 * x) (fun x => 3 * x)
    (by decide) (by decide) (by decide) (by decide) (by decide) h

def tbl (l : List (Fin 13)) (x : Fin 13) : Fin 13 := l.getD x.val 0

def a1s : Fin 13 → Fin 13 := tbl [0, 12, 1, 2, 11, 10, 5, 6, 9, 8, 7, 4, 3]
def a1t : Fin 13 → Fin 13 := tbl [12, 11, 1, 2, 10, 9, 5, 6, 8, 7, 4, 3, 0]
def a1si : Fin 13 → Fin 13 := tbl [0, 2, 3, 12, 11, 6, 7, 10, 9, 8, 5, 4, 1]
def a1ti : Fin 13 → Fin 13 := tbl [12, 2, 3, 11, 10, 6, 7, 9, 8, 5, 4, 1, 0]

def a2s : Fin 13 → Fin 13 := tbl [0, 6, 5, 10, 8, 12, 3, 2, 4, 11, 1, 9, 7]
def a2t : Fin 13 → Fin 13 := tbl [10, 5, 9, 7, 12, 3, 2, 1, 8, 11, 0, 6, 4]
def a2si : Fin 13 → Fin 13 := tbl [0, 10, 7, 6, 8, 2, 1, 12, 4, 11, 3, 9, 5]
def a2ti : Fin 13 → Fin 13 := tbl [10, 7, 6, 5, 12, 1, 11, 3, 8, 2, 0, 9, 4]

def a3s : Fin 13 → Fin 13 := tbl [0, 9, 4, 1, 11, 10, 12, 6, 5, 3, 8, 2, 7]
def a3t : Fin 13 → Fin 13 := tbl [0, 8, 1, 11, 10, 9, 3, 5, 2, 7, 12, 6, 4]
def a3si : Fin 13 → Fin 13 := tbl [0, 3, 11, 9, 2, 8, 7, 12, 10, 1, 5, 4, 6]
def a3ti : Fin 13 → Fin 13 := tbl [0, 2, 8, 6, 12, 7, 11, 9, 1, 5, 4, 3, 10]

lemma good_a1 (s : ℕ) (ins : List ℕ) (h : good s ins) :
    good s (ins.map (wireMap a1s a1t)) :=
  good_aut s ins a1s a1si a1t a1ti (by decide) (by decide) (by decide) (by decide) (by decide) h

lemma good_a2 (s : ℕ) (ins : List ℕ) (h : good s ins) :
    good s (ins.map (wireMap a2s a2t)) :=
  good_aut s ins a2s a2si a2t a2ti (by decide) (by decide) (by decide) (by decide) (by decide) h

lemma good_a3 (s : ℕ) (ins : List ℕ) (h : good s ins) :
    good s (ins.map (wireMap a3s a3t)) :=
  good_aut s ins a3s a3si a3t a3ti (by decide) (by decide) (by decide) (by decide) (by decide) h

lemma pts_0d (s : ℕ) (d : Fin 13) (hd : d ≠ 0) (h : good s [0, d.val]) : good s [0, 1] := by
  fin_cases d
  · exact absurd rfl hd
  · exact h
  · simpa [wireMap, a1s, tbl] using good_a1 s [0, 2] h
  · simpa [wireMap] using good_frob9 s [0, 3] h
  · have h1 : good s [9, 0] := by simpa [wireMap] using good_shift s [0, 4] 9 h
    have h2 : good s [1, 0] := by simpa [wireMap] using good_frob3 s [9, 0] h1
    exact good_swap s 1 0 h2
  · have h1 : good s [0, 2] := by simpa [wireMap] using good_frob3 s [0, 5] h
    simpa [wireMap, a1s, tbl] using good_a1 s [0, 2] h1
  · have h1 : good s [0, 2] := by simpa [wireMap] using good_frob9 s [0, 6] h
    simpa [wireMap, a1s, tbl] using good_a1 s [0, 2] h1
  · have h1 : good s [6, 0] := by simpa [wireMap] using good_shift s [0, 7] 6 h
    have h2 : good s [2, 0] := by simpa [wireMap] using good_frob9 s [6, 0] h1
    have h3 : good s [1, 0] := by simpa [wireMap, a1s, tbl] using good_a1 s [2, 0] h2
    exact good_swap s 1 0 h3
  · have h1 : good s [5, 0] := by simpa [wireMap] using good_shift s [0, 8] 5 h
    have h2 : good s [2, 0] := by simpa [wireMap] using good_frob3 s [5, 0] h1
    have h3 : good s [1, 0] := by simpa [wireMap, a1s, tbl] using good_a1 s [2, 0] h2
    exact good_swap s 1 0 h3
  · simpa [wireMap] using good_frob3 s [0, 9] h
  · have h1 : good s [3, 0] := by simpa [wireMap] using good_shift s [0, 10] 3 h
    have h2 : good s [1, 0] := by simpa [wireMap] using good_frob9 s [3, 0] h1
    exact good_swap s 1 0 h2
  · have h1 : good s [2, 0] := by simpa [wireMap] using good_shift s [0, 11] 2 h
    have h2 : good s [1, 0] := by simpa [wireMap, a1s, tbl] using good_a1 s [2, 0] h1
    exact good_swap s 1 0 h2
  · have h1 : good s [1, 0] := by simpa [wireMap] using good_shift s [0, 12] 1 h
    exact good_swap s 1 0 h1

lemma lines_0d (s : ℕ) (d : Fin 13) (hd : d ≠ 0) (h : good s [13, 13 + d.val]) : good s [13, 14] := by
  fin_cases d
  · exact absurd rfl hd
  · exact h
  · simpa [wireMap, a3t, tbl] using good_a3 s [13, 15] h
  · simpa [wireMap] using good_frob9 s [13, 16] h
  · have h1 : good s [22, 13] := by simpa [wireMap] using good_shift s [13, 17] 9 h
    have h2 : good s [14, 13] := by simpa [wireMap] using good_frob3 s [22, 13] h1
    exact good_swap s 14 13 h2
  · have h1 : good s [13, 15] := by simpa [wireMap] using good_frob3 s [13, 18] h
    simpa [wireMap, a3t, tbl] using good_a3 s [13, 15] h1
  · have h1 : good s [13, 15] := by simpa [wireMap] using good_frob9 s [13, 19] h
    simpa [wireMap, a3t, tbl] using good_a3 s [13, 15] h1
  · have h1 : good s [19, 13] := by simpa [wireMap] using good_shift s [13, 20] 6 h
    have h2 : good s [15, 13] := by simpa [wireMap] using good_frob9 s [19, 13] h1
    have h3 : good s [14, 13] := by simpa [wireMap, a3t, tbl] using good_a3 s [15, 13] h2
    exact good_swap s 14 13 h3
  · have h1 : good s [18, 13] := by simpa [wireMap] using good_shift s [13, 21] 5 h
    have h2 : good s [15, 13] := by simpa [wireMap] using good_frob3 s [18, 13] h1
    have h3 : good s [14, 13] := by simpa [wireMap, a3t, tbl] using good_a3 s [15, 13] h2
    exact good_swap s 14 13 h3
  · simpa [wireMap] using good_frob3 s [13, 22] h
  · have h1 : good s [16, 13] := by simpa [wireMap] using good_shift s [13, 23] 3 h
    have h2 : good s [14, 13] := by simpa [wireMap] using good_frob9 s [16, 13] h1
    exact good_swap s 14 13 h2
  · have h1 : good s [15, 13] := by simpa [wireMap] using good_shift s [13, 24] 2 h
    have h2 : good s [14, 13] := by simpa [wireMap, a3t, tbl] using good_a3 s [15, 13] h1
    exact good_swap s 14 13 h2
  · have h1 : good s [14, 13] := by simpa [wireMap] using good_shift s [13, 25] 1 h
    exact good_swap s 14 13 h1

lemma ptline_0d (s : ℕ) (d : Fin 13) (h : good s [0, 13 + d.val]) :
    good s [0, 13] ∨ good s [0, 14] := by
  fin_cases d
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (by simpa [wireMap, a1s, a1t, tbl] using good_a1 s [0, 15] h)
  · exact Or.inr (by simpa [wireMap] using good_frob9 s [0, 16] h)
  · have h1 : good s [0, 25] := by simpa [wireMap] using good_frob3 s [0, 17] h
    exact Or.inl (by simpa [wireMap, a1s, a1t, tbl] using good_a1 s [0, 25] h1)
  · have h1 : good s [0, 15] := by simpa [wireMap] using good_frob3 s [0, 18] h
    exact Or.inr (by simpa [wireMap, a1s, a1t, tbl] using good_a1 s [0, 15] h1)
  · have h1 : good s [0, 15] := by simpa [wireMap] using good_frob9 s [0, 19] h
    exact Or.inr (by simpa [wireMap, a1s, a1t, tbl] using good_a1 s [0, 15] h1)
  · exact Or.inr (by simpa [wireMap, a2s, a2t, tbl] using good_a2 s [0, 20] h)
  · have h1 : good s [0, 20] := by simpa [wireMap] using good_frob9 s [0, 21] h
    exact Or.inr (by simpa [wireMap, a2s, a2t, tbl] using good_a2 s [0, 20] h1)
  · exact Or.inr (by simpa [wireMap] using good_frob3 s [0, 22] h)
  · have h1 : good s [0, 25] := by simpa [wireMap] using good_frob9 s [0, 23] h
    exact Or.inl (by simpa [wireMap, a1s, a1t, tbl] using good_a1 s [0, 25] h1)
  · have h1 : good s [0, 20] := by simpa [wireMap] using good_frob3 s [0, 24] h
    exact Or.inr (by simpa [wireMap, a2s, a2t, tbl] using good_a2 s [0, 20] h1)
  · exact Or.inl (by simpa [wireMap, a1s, a1t, tbl] using good_a1 s [0, 25] h)

lemma reduce_one (s a : ℕ) (h : good s [a]) :
    ∃ ins ∈ [[], [0], [13], [0, 1], [13, 14], [0, 13], [0, 14]], good s ins := by
  by_cases h1 : a < 13
  · refine ⟨[0], by simp, ?_⟩
    have hsh := good_shift s [a] (-⟨a, h1⟩) h
    have hm : [a].map (wireMap (fun x => x + -⟨a, h1⟩) (fun x => x + -⟨a, h1⟩)) = [0] := by
      simp [wireMap, h1]
    rwa [hm] at hsh
  · by_cases h2 : a < 26
    · refine ⟨[13], by simp, ?_⟩
      have hsh := good_shift s [a] (-⟨a - 13, by omega⟩) h
      have hm : [a].map (wireMap (fun x => x + -⟨a - 13, by omega⟩) (fun x => x + -⟨a - 13, by omega⟩)) = [13] := by
        simp [wireMap, h1, h2]
      rwa [hm] at hsh
    · refine ⟨[], by simp, ?_⟩
      apply good_replace s [a] [] _ h
      intro v hv
      have h0 := getD_ge_len v a (by omega)
      simp only [List.any_cons, List.any_nil, h0, Bool.or_false]

lemma reduce_two_ordered (s a b : ℕ) (hab : a < b) (hb : b < 26) (h : good s [a, b]) :
    ∃ ins ∈ [[], [0], [13], [0, 1], [13, 14], [0, 13], [0, 14]], good s ins := by
  by_cases ha13 : a < 13
  · by_cases hb13 : b < 13
    · refine ⟨[0, 1], by simp, ?_⟩
      let pa : Fin 13 := ⟨a, ha13⟩
      let pb : Fin 13 := ⟨b, hb13⟩
      have hsh := good_shift s [a, b] (-pa) h
      have hm : [a, b].map (wireMap (fun x => x + -pa) (fun x => x + -pa)) = [0, (pb + -pa).val] := by
        simp [wireMap, ha13, hb13, pa, pb]
      rw [hm] at hsh
      have hne : pb + -pa ≠ 0 := by
        intro heq
        have : pb = pa := by
          calc pb = pb + -pa + pa := by abel
            _ = 0 + pa := by rw [heq]
            _ = pa := zero_add pa
        have : b = a := congrArg Fin.val this
        omega
      exact pts_0d s (pb + -pa) hne hsh
    · let pa : Fin 13 := ⟨a, ha13⟩
      let lb : Fin 13 := ⟨b - 13, by omega⟩
      have hsh := good_shift s [a, b] (-pa) h
      have hm : [a, b].map (wireMap (fun x => x + -pa) (fun x => x + -pa)) = [0, 13 + (lb + -pa).val] := by
        simp [wireMap, ha13, hb13, hb, pa, lb]
      rw [hm] at hsh
      rcases ptline_0d s (lb + -pa) hsh with h13 | h14
      · exact ⟨[0, 13], by simp, h13⟩
      · exact ⟨[0, 14], by simp, h14⟩
  · refine ⟨[13, 14], by simp, ?_⟩
    have ha26 : a < 26 := by omega
    have hb13 : ¬ b < 13 := by omega
    let la : Fin 13 := ⟨a - 13, by omega⟩
    let lb : Fin 13 := ⟨b - 13, by omega⟩
    have hsh := good_shift s [a, b] (-la) h
    have hm : [a, b].map (wireMap (fun x => x + -la) (fun x => x + -la)) = [13, 13 + (lb + -la).val] := by
      simp [wireMap, ha13, ha26, hb13, hb, la, lb]
    rw [hm] at hsh
    have hne : lb + -la ≠ 0 := by
      intro heq
      have : lb = la := by
        calc lb = lb + -la + la := by abel
          _ = 0 + la := by rw [heq]
          _ = la := zero_add la
      have : b - 13 = a - 13 := congrArg Fin.val this
      omega
    exact lines_0d s (lb + -la) hne hsh

lemma reduce_all (s : ℕ) (ins : List ℕ) (hlen : ins.length ≤ 2) (h : good s ins) :
    ∃ ins' ∈ [[], [0], [13], [0, 1], [13, 14], [0, 13], [0, 14]], good s ins' := by
  match ins with
  | [] => exact ⟨[], by simp, h⟩
  | [a] => exact reduce_one s a h
  | [a, b] =>
    by_cases ha : a < 26
    · by_cases hb : b < 26
      · by_cases hlt : a < b
        · exact reduce_two_ordered s a b hlt hb h
        · by_cases heq : a = b
          · subst heq
            have h1 : good s [a] := by
              apply good_replace s [a, a] [a] _ h
              intro v _; simp
            exact reduce_one s a h1
          · exact reduce_two_ordered s b a (by omega) ha (good_swap s a b h)
      · have h1 : good s [a] := by
          apply good_replace s [a, b] [a] _ h
          intro v hv
          have h0 := getD_ge_len v b (by omega)
          simp only [List.any_cons, List.any_nil, h0, Bool.or_false]
        exact reduce_one s a h1
    · have h1 : good s [b] := by
        apply good_replace s [a, b] [b] _ h
        intro v hv
        have h0 := getD_ge_len v a (by omega)
        simp only [List.any_cons, List.any_nil, h0, Bool.false_or, Bool.or_false]
      exact reduce_one s b h1
  | _ :: _ :: _ :: _ => simp at hlen

def representatives : List (List Nat) := [[],[0],[13],[0,1],[13,14],[0,13],[0,14]]

theorem seven_classes :
    (∀ s ins, ins.length ≤ 2 → good s ins → 63 ≤ s) ↔
    (∀ s ins, ins ∈ representatives → good s ins → 63 ≤ s) := by
  constructor
  · intro h s ins hi hg
    have hlen : ∀ r ∈ representatives, (r : List Nat).length ≤ 2 := by decide
    exact h s ins (hlen _ hi) hg
  · intro h s ins hi hg
    obtain ⟨r,hr,gr⟩ := reduce_all s ins hi hg
    exact h s r hr gr

open NestedCover
attribute [local instance] gateOpDecEq

-- Encode a missing source as an empty row and a copied source as a singleton.
def reads (r : Option Nat) (i : Nat) : List Nat := if i=26 then r.toList else [i]
def mappedInputs (r : Option Nat) (xs : List Nat) := xs.flatMap (reads r)
def absent (r : Option Nat) (xs : List Nat) : Prop := r=none ∧ 26∈xs
instance (r : Option Nat) (xs : List Nat) : Decidable (absent r xs) := inferInstanceAs (Decidable (_ ∧ _))
def changed (r : Option Nat) (g : Gate) : Gate :=
  if g.op=.and ∧ absent r g.inputs then ⟨.or,[]⟩ else ⟨g.op,mappedInputs r g.inputs⟩

lemma mapped_length (r : Option Nat) (xs : List Nat) : (mappedInputs r xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [mappedInputs]
  | cons x xs ih =>
    have h : (reads r x).length ≤ 1 := by
      cases r <;> by_cases e : x=26 <;> simp [reads,e]
    change (reads r x ++ mappedInputs r xs).length ≤ xs.length+1
    rw [List.length_append]; omega

lemma changed_struct (r : Option Nat) (g : Gate) :
    ((changed r g).op=.and → g.op=.and) ∧ (g.op=.or → (changed r g).op=.or) ∧
    ((changed r g).op = g.op ∨ (changed r g).op = .or) ∧
    (changed r g).inputs.length ≤ g.inputs.length ∧
    (∀ w ∈ (changed r g).inputs, w ∈ mappedInputs r g.inputs) := by
  unfold changed
  split
  · simp
  · simp [mapped_length]

lemma mapped_origin {r : Option Nat} (hr : ∀ a ∈ r, a<26) {xs : List Nat} {w : Nat}
    (h : w ∈ mappedInputs r xs) : w<26 ∨ w∈xs := by
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  by_cases eqn : i=26
  · left
    simp only [reads,eqn,if_true,Option.mem_toList] at h
    exact hr _ h
  · right
    have hw : w=i := by simpa [reads,eqn] using h
    exact hw.symm ▸ hi

def bit (f : Nat → Bool) (r : Option Nat) := (r.toList).any f
lemma runs_or (r : Option Nat) (xs : List Nat) (f old : Nat → Bool)
    (he : ∀ i, (reads r i).any f = old i) :
    (mappedInputs r xs).any f = xs.any old := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simpa [mappedInputs,List.any_append,he] using congrArg ((old i) || ·) ih

lemma runs_and (r : Option Nat) (xs : List Nat) (f old : Nat → Bool)
    (he : ∀ i, (reads r i).any f = old i) (ha : ¬absent r xs) :
    (mappedInputs r xs).all f = xs.all old := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have ha' : ¬absent r xs := fun h => ha ⟨h.1,List.mem_cons_of_mem _ h.2⟩
    have h1 : (reads r i).all f = old i := by
      rw [←he i]
      by_cases e : i=26
      · cases hr : r with
        | none => exact False.elim (ha ⟨hr,by simp [e]⟩)
        | some a => simp [reads,e,hr]
      · simp [reads,e]
    change (reads r i ++ mappedInputs r xs).all f = _
    rw [List.all_append,h1,ih ha']; rfl

lemma gate_eval (r : Option Nat) (g : Gate) (f old : Nat → Bool)
    (hm : g.op=.and ∨ g.op=.or) (he : ∀ i, (reads r i).any f = old i) :
    (changed r g).op.eval ((changed r g).inputs.map f) = g.op.eval (g.inputs.map old) := by
  by_cases t : g.op=.and ∧ absent r g.inputs
  · have z : old 26 = false := by rw [←he 26]; simp [reads,t.2.1]
    have hfa : (g.inputs.map old).all id = false := by
      cases eqn : (g.inputs.map old).all id with
      | false => rfl
      | true =>
        have hmem := List.mem_map_of_mem (f:=old) t.2.2
        have := List.all_eq_true.mp eqn _ hmem
        simp [z] at this
    simpa [changed,t,t.1,GateOp.eval] using hfa.symm
  · rw [changed,if_neg t]
    rcases hm with ho|ho
    · simpa [ho,GateOp.eval,List.all_map,Function.comp_def] using
        runs_and r g.inputs f old he (fun ha=>t ⟨ho,ha⟩)
    · simpa [ho,GateOp.eval,List.any_map,Function.comp_def] using runs_or r g.inputs f old he

def splice (r : Option Nat) (C : Circuit) : Circuit :=
  ⟨C.gates.map (changed r), if C.output=26 then r.getD (27+C.size) else C.output⟩

lemma carry (r : Option Nat) (hr : ∀ a ∈ r, a<26) (gs : List Gate)
    (hm : ∀ g∈gs, g.op=.and ∨ g.op=.or) (w v : List Bool)
    (len : w.length=v.length) (ht : 26<w.length)
    (he : ∀ i, (reads r i).any (fun j=>v.getD j false)=w.getD i false) :
    ∀ i, (reads r i).any (fun j=>((gs.map (changed r)).foldl step v).getD j false) =
      (gs.foldl step w).getD i false := by
  induction gs generalizing w v with
  | nil => exact he
  | cons g gs ih =>
    simp only [List.map_cons,List.foldl_cons]
    apply ih (fun h hh=>hm h (by simp [hh])) (step w g) (step v (changed r g))
    · simp [step,len]
    · simp [step]; omega
    · intro i
      by_cases hi : i<w.length
      · have hh : (step w g).getD i false = w.getD i false := getD_append_left_lt w _ _ hi
        rw [hh]
        have inn (j : Nat) (hj : j ∈ reads r i) :
            (step v (changed r g)).getD j false = v.getD j false := by
          apply getD_append_left_lt
          by_cases ei : i=26
          · simp only [reads,ei,if_true,Option.mem_toList] at hj
            have := hr _ hj; omega
          · have eqn : j=i := by simpa [reads,ei] using hj
            omega
        rw [←he i]
        exact
          (show (reads r i).any (fun j=>(step v (changed r g)).getD j false) =
            (reads r i).any (fun j=>v.getD j false) from by
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true]
            constructor <;> rintro ⟨j,hj,vj⟩
            · exact ⟨j,hj,(inn j hj) ▸ vj⟩
            · exact ⟨j,hj,(inn j hj).symm ▸ vj⟩)
      · have ne : i≠26 := by omega
        simp only [reads,ne,if_false,List.any_cons,List.any_nil,Bool.or_false]
        by_cases eqn : i=w.length
        · subst i
          have vg := getD_append_self v ((changed r g).op.eval ((changed r g).inputs.map fun i=>v.getD i false))
          have wg := getD_append_self w (g.op.eval (g.inputs.map fun i=>w.getD i false))
          unfold step
          rw [wg,len,vg]
          exact gate_eval r g _ _ (hm g (by simp)) he
        · rw [getD_ge_len _ _ (by simp [step];omega),getD_ge_len _ _ (by simp [step];omega)]

lemma steps_len (gs : List Gate) (w : List Bool) : (gs.foldl step w).length=w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih,step,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma splice_eval (r : Option Nat) (hr : ∀ a ∈ r, a<26) (C : Circuit) (hm : Monotone2 C)
    (x : List Bool) (hlen : x.length=26) (b : Bool) :
    (splice r C).eval (x++[b]) = C.eval (x++[r.toList.any fun i=>x.getD i false]) := by
  let v := x++[b]
  let w := x++[r.toList.any fun i=>x.getD i false]
  have len : w.length=v.length := by simp [w,v]
  have ht : 26<w.length := by simp [w,hlen]
  have he (i : Nat) : (reads r i).any (fun j=>v.getD j false)=w.getD i false := by
    by_cases eqn : i=26
    · subst i
      have hw : w.getD 26 false = r.toList.any fun i=>x.getD i false := by
        change (x ++ [_]).getD 26 false = _
        rw [←hlen]; exact getD_append_self x _
      rw [hw]; cases orr : r with
      | none => simp [reads]
      | some j =>
        have hj : j<x.length := by have := hr j (by simp [orr]);omega
        change (v.getD j false || false) = (x.getD j false || false)
        simpa only [Bool.or_false] using getD_append_left_lt x [b] j hj
    · simp only [reads,eqn,if_false,List.any_cons,List.any_nil,Bool.or_false]
      by_cases lo : i<x.length
      · exact (getD_append_left_lt x [b] i lo).trans (getD_append_left_lt x [_] i lo).symm
      · rw [getD_ge_len _ _ (by simp [v];omega),getD_ge_len _ _ (by simp [w];omega)]
  have hh := carry r hr C.gates (fun g hg=>(hm _ hg).1) w v len ht he C.output
  change ((C.gates.map (changed r)).foldl step v).getD
    (if C.output=26 then r.getD (27+C.size) else C.output) false = (C.gates.foldl step w).getD C.output false
  by_cases eqn : C.output=26
  · cases rs : r with
    | none =>
      have hsz : ((C.gates.map (changed none)).foldl step v).length ≤ 27+C.size := by
        simp [steps_len,Circuit.size,v,hlen]
      simp only [eqn,ite_true,Option.getD_none]
      rw [getD_ge_len _ _ hsz]
      simpa only [eqn,rs,reads,ite_true,Option.toList_none,List.any_nil] using hh
    | some j => simpa [reads,eqn,rs] using hh
  · simpa [reads,eqn] using hh

lemma get_splice (r : Option Nat) (C : Circuit) (j : Fin (splice r C).gates.length) :
    (splice r C).gates.get j = changed r (C.gates.get ⟨j.val,by simpa [splice] using j.isLt⟩) := by
  rw [List.get_eq_getElem,List.get_eq_getElem]
  simp [splice]

lemma splice_noAA (r : Option Nat) (hr : ∀ a∈r,a<26) (C : Circuit) (h : noAA C) : noAA (splice r C) := by
  rintro ⟨j,w,mem,isA,hi,i,eqn,prior⟩
  rw [get_splice] at mem isA prior
  rcases mapped_origin hr ((changed_struct r _).2.2.2.2 w mem) with lo|old
  · omega
  · exact h ⟨⟨j.val,by simpa [splice] using j.isLt⟩,w,old,(changed_struct r _).1 isA,hi,
      ⟨i.val,by simpa [splice] using i.isLt⟩,eqn,(changed_struct r _).1 prior⟩

lemma splice_last (r : Option Nat) (C : Circuit) (h : lastOr C) : lastOr (splice r C) := by
  cases hg : C.gates with
  | nil => simp [lastOr,NestedCover.gateAt,splice,Circuit.size,hg,List.getD_eq_getElem?_getD]
  | cons a as =>
    have bound : C.size-1<C.gates.length := by simp [Circuit.size,hg]
    have len : (splice r C).size=C.size := by simp [splice,Circuit.size]
    have bound' : C.size-1 < (splice r C).gates.length := by simpa [splice] using bound
    change ((splice r C).gates.getD ((splice r C).size-1) _).op = _
    change (C.gates.getD (C.size-1) _).op = _ at h
    rw [len,List.getD_eq_getElem _ _ bound']
    rw [List.getD_eq_getElem _ _ bound] at h
    simpa [splice] using (changed_struct r _).2.1 h

lemma bypass_good (r : Option Nat) (hr : ∀ a∈r,a<26) (s : Nat) (old : good s r.toList)
    (newHeader : List Nat) : good s newHeader := by
  obtain ⟨C,cost,hm,back,aa,op,yes,no⟩ := old
  refine ⟨splice r C,by simpa [splice,Circuit.size] using cost,?_,?_,
    splice_noAA r hr C aa,splice_last r C op,?_,?_⟩
  · intro g hg
    obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
    have h := changed_struct r g0
    have good0 := hm g0 hg0
    exact ⟨h.2.2.1.elim (fun e=>e.symm ▸ good0.1) Or.inr,h.2.2.2.1.trans good0.2⟩
  · intro j w hw
    rw [get_splice] at hw
    rcases mapped_origin hr ((changed_struct _ _).2.2.2.2 w hw) with low|hold
    · omega
    · exact back ⟨j.val,by simpa [splice] using j.isLt⟩ w hold
  · intro p l inc
    exact (splice_eval r hr C hm _ (ptLine_len p l) _).trans (yes p l inc)
  · intro Q quad
    exact (splice_eval r hr C hm _ (quadIn_len Q) _).trans (no Q quad)

def four : List (List Nat) := [[0,1],[13,14],[0,13],[0,14]]

theorem four_classes :
    (∀ s ins, ins.length ≤ 2 → good s ins → 63 ≤ s) ↔
    (∀ s ins, ins ∈ four → good s ins → 63 ≤ s) := by
  constructor
  · intro h s ins hi hg
    have hlen : ∀ r∈four, (r : List Nat).length≤2 := by decide
    exact h s ins (hlen _ hi) hg
  · intro h
    apply seven_classes.mpr
    intro s ins hi hg
    change ins∈[[],[0],[13],[0,1],[13,14],[0,13],[0,14]] at hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rest
    · exact h _ _ (show [0,1]∈four by decide) (bypass_good none (by simp) s hg _)
    · exact h _ _ (show [0,1]∈four by decide) (bypass_good (some 0) (by simp) s hg _)
    · exact h _ _ (show [0,1]∈four by decide) (bypass_good (some 13) (by simp) s hg _)
    · apply h _ _ _ hg
      simpa [four] using rest

theorem exact_four : (∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : List ℕ),   x2.length ≤ (2 : ℕ) →     PEqualNP.MetaComplexity.Monotone2 x1 →       (∀ (x5 : Fin x1.gates.length), ∀ x6 ∈ (x1.gates.get x5).inputs, x6 < (27 : ℕ) + ↑x5) →         have x6 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};         have x7 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x7 x8 : Fin (13 : ℕ)) => (List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 = x7)) ++ List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 = x8);         have x8 : Finset (Fin (13 : ℕ)) → List Bool := fun (x8 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 ∈ x8)) ++ List.ofFn fun (x9 : Fin (13 : ℕ)) => Decidable.decide (∀ x10 ∈ x8, x10 - x9 ∉ x6);         have x9 : Finset (Fin (13 : ℕ)) → Prop := fun (x9 : Finset (Fin (13 : ℕ))) => x9.card = (4 : ℕ) ∧ ∀ (x10 : Fin (13 : ℕ)), {x11 ∈ x9 | x11 - x10 ∈ x6}.card ≤ (2 : ℕ);         have x10 : List Bool → List Bool := fun (x10 : List Bool) => x10 ++ [x2.any fun (x11 : ℕ) => x10.getD x11 Bool.false];         (∀ (x11 x12 : Fin (13 : ℕ)), x11 - x12 ∈ x6 → x1.eval (x10 (x7 x11 x12)) = Bool.true) → (∀ (x12 : Finset (Fin (13 : ℕ))), x9 x12 → x1.eval (x10 (x8 x12)) = Bool.false) → (¬∃ (x13 : Fin x1.gates.length), ∃ x14 ∈ (x1.gates.get x13).inputs, (x1.gates.get x13).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (27 : ℕ) ≤ x14 ∧ ∃ (x15 : Fin x1.gates.length), x14 = (27 : ℕ) + ↑x15 ∧ (x1.gates.get x15).op = PEqualNP.CircuitLowerBounds.GateOp.and) → (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.or → (63 : ℕ) ≤ x1.size) ↔ (∀ s ins, ins ∈ four → good s ins → 63 ≤ s) := by
  rw [←four_classes]
  constructor
  · intro h s ins hl hg
    obtain ⟨C,cost,hm,back,aa,op,yes,no⟩ := hg
    rw [←cost]
    exact h C ins hl hm back yes no aa op
  · intro h C ins hl hm back d pt quad ok ext yes no aa op
    exact h C.size ins hl ⟨C,rfl,hm,back,aa,op,yes,no⟩

end PEqualNP.Outside.L_meta_17864
