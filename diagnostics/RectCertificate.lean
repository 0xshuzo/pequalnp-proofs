import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9755.FormulaPrice
abbrev Pos := Fin 14
abbrev Neg := Fin 15
abbrev Pin := Fin 10
def pos : Pos → ℕ := ![17, 33, 6, 66, 12, 132, 24, 264, 528, 160, 288, 320, 576, 640]
def neg : Neg → ℕ := ![50, 69, 104, 116, 139, 201, 208, 276, 387, 402, 523, 548, 554, 771, 773]
def weight : Pos → Neg → ℤ := ![![4, 0, 0, 2, 1, 5, 1, 1, 4, 8, 0, 0, -8, 1, 5], ![4, 0, 1, 2, 1, 5, 0, 0, 0, -8, 4, 1, 8, 1, 5], ![0, 4, 0, 2, 0, -8, 0, 1, 1, 5, 1, 1, 5, 4, 8], ![0, 4, 1, 2, 4, 8, 1, 0, 1, 5, 1, 0, 5, 0, -8], ![0, 0, 1, 8, 0, 8, -1, 0, -1, -8, 0, 1, 7, -2, 7], ![0, 0, -1, 8, 0, 8, 1, 1, 0, 7, -1, 0, -8, -2, 7], ![0, 0, 1, 8, 0, 7, 1, 0, -2, 7, 0, -1, 8, -1, -8], ![0, 0, 0, -8, 3, 5, 0, 0, 3, 5, 3, 0, 5, 3, 5], ![0, 0, -1, 8, -1, -8, 0, 1, -2, 7, 0, 1, 8, 0, 7], ![0, 0, 1, 8, 0, 7, 1, -1, 0, 8, -2, 0, 7, -1, -8], ![0, 0, 0, 8, -1, -8, -1, 1, 0, 8, -2, 1, 7, 0, 7], ![0, 0, 0, 8, -2, 7, 1, 1, 0, 7, -1, -1, -8, 0, 8], ![0, 0, 1, 8, -2, 7, 0, -1, -1, -8, 0, 1, 7, 0, 8], ![0, 0, 0, -8, 3, 5, 0, 0, 3, 5, 3, 0, 5, 3, 5]]
def mark : Pos → Neg → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1]]
def W (R : Finset Pos) (C : Finset Neg) : ℤ := ∑ b∈C, ∑ a∈R, weight a b
def Q (R : Finset Pos) (C : Finset Neg) : ℕ := ∑ b∈C, ∑ a∈R, mark a b
def price (R : Finset Pos) (C : Finset Neg) : ℤ := W R C + ((Q R C % 2 : ℕ) : ℤ)

def evalMask (m : ℕ) (i : Pin) := m.testBit i.val
def goodR (i : Pin) := Finset.univ.filter (fun a : Pos=>evalMask (pos a) i=true)
def goodC (i : Pin) := Finset.univ.filter (fun b : Neg=>evalMask (neg b) i=false)
def high (w : Neg → ℤ) (q : Neg → ℕ) : List Neg → ℤ × ℤ
  | [] => (0,1)
  | b::t =>
    let z := high w q t
    if q b%2=0 then (max z.1 (w b+z.1),max z.2 (w b+z.2))
    else (max z.1 (w b+z.2),max z.2 (w b+z.1))
def pick (z : ℤ × ℤ) (k : ℕ) := if k%2=0 then z.1 else z.2

theorem upper (w : Neg→ℤ) (q : Neg→ℕ) (L : List Neg) (C : Finset Neg) (k : ℕ)
    (sub : C⊆L.toFinset) (nod : L.Nodup) :
    (∑ j∈C,w j) + (((k+∑ j∈C,q j)%2 : ℕ):ℤ) ≤ pick (high w q L) k := by
  induction L generalizing k C with
  | nil =>
    have : C=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx=>by simpa using sub hx)
    subst C
    by_cases v:k%2=0 <;> simp [high,pick,v] <;> omega
  | cons b L ih =>
    have nd := List.nodup_cons.mp nod
    by_cases hb:b∈C
    · have sub2 : C.erase b⊆L.toFinset := by
        intro j hj
        have sj:=sub (Finset.mem_of_mem_erase hj)
        simpa [List.toFinset_cons,Finset.mem_insert,Finset.ne_of_mem_erase hj] using sj
      have rec:=ih (C.erase b) (k+q b) sub2 nd.2
      have sw := Finset.sum_erase_add C w hb
      have sq := Finset.sum_erase_add C q hb
      have modEq : (k + ∑ j∈C,q j)%2 = (k+q b+∑ j∈C.erase b,q j)%2 := by omega
      rw [modEq,←sw]
      by_cases hq:q b%2=0 <;> by_cases hk:k%2=0
      all_goals have par : (k+q b)%2 = (if (k%2=0 ↔ q b%2=0) then 0 else 1) := by
        split <;> omega
      all_goals simp [pick,high,hq,hk,par] at rec ⊢
      all_goals omega
    · have sub2 : C⊆L.toFinset := by
        intro j hj
        have sj:=sub hj
        have ne : j≠b := fun eq=>hb (eq ▸ hj)
        simpa [List.toFinset_cons,Finset.mem_insert,ne] using sj
      have rec:=ih C k sub2 nd.2
      by_cases hq:q b%2=0 <;> by_cases hk:k%2=0 <;> simp [high,pick,hq,hk] at rec ⊢ <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem finite : ∀ i : Pin, ∀ R∈(goodR i).powerset,
    (high (fun b=>∑ a∈R,weight a b) (fun b=>∑ a∈R,mark a b) (goodC i).toList).1≤16 := by
  decide +kernel
theorem literal (i : Pin) (R : Finset Pos) (C : Finset Neg) (hr : R⊆goodR i) (hc : C⊆goodC i) :
    price R C≤16 := by
  have rec := upper (fun b=>∑ a∈R,weight a b) (fun b=>∑ a∈R,mark a b) (goodC i).toList C 0
    (by simpa using hc) (Finset.nodup_toList _)
  have pay := finite i R (Finset.mem_powerset.mpr hr)
  apply le_trans _ pay
  simpa [price,W,Q,pick] using rec
set_option maxHeartbeats 0 in
theorem whole : price Finset.univ Finset.univ=305 := by decide +kernel
end PEqualNP.Outside.L_meta_9755.FormulaPrice
