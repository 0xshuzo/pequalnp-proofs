import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26086_aux

open scoped Classical

private def F : List (List ℕ) :=
  [[0,2,4],[0,2,5],[4,3,7],[2,7,9],[0,11,6],[4,2,9],[0,5,11],[10,3,9]]

private def P : List (List ℕ) :=
  [[0,2,4],[12,14,5],[4,3,7],[2,7,9],[12,11,6],[4,14,9],[0,5,11],[10,3,9]]

private def D : List (List ℕ) :=
  [[0,6,12],[0,6,13],[2,7,9],[6,9,11],[0,5,8],[2,6,11],[0,3,5],[4,7,11]]

private def g (x : ℕ) := if x=6 then 0 else if x=7 then 1 else x
private def g₁ (x : ℕ) := [0,2,5,1,3,4,2].getD x 0
private def rename (h : ℕ → ℕ) (l : ℕ) := 2*h (l/2) + l%2
private def cl (C : List (List ℕ)) (c : ℕ) := C.getD c []
private def val (C : List (List ℕ)) (A : ℕ → Bool) (c p : ℕ) :=
  A ((cl C c).getD p 0 / 2) != ((cl C c).getD p 0 % 2 == 1)
private def nae (C : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p, p < (cl C c).length ∧ ∃ q, q < (cl C c).length ∧ val C A c p ≠ val C A c q

private def bad (C : List (List ℕ)) : Prop :=
  ¬∃ A : ℕ → Bool, ∀ c, c < C.length → nae C A c
private def minl (C : List (List ℕ)) : Prop :=
  ∀ c, c < C.length → ∃ A : ℕ → Bool, ∀ d, d < C.length → d ≠ c → nae C A d
private def sq (C : List (List ℕ)) : Prop :=
  (∀ c, c < C.length → ∀ p, p < (cl C c).length → (cl C c).getD p 0 / 2 < C.length) ∧
  (∀ v, v < C.length → ∃ c, c < C.length ∧ ∃ p, p < (cl C c).length ∧ (cl C c).getD p 0 / 2 = v)

private def cuts (C G : List (List ℕ)) (h : ℕ → ℕ) : Prop :=
  C.length = G.length ∧ ∀ c, c < C.length → (cl C c).map (rename h) = cl G c

private theorem D_shape : ∀ c : Fin 8, (cl D c.val).length = 3 ∧
    (∀ p : Fin 3,(cl D c.val).getD p.val 0 / 2 < 7) ∧
    Function.Injective (fun p : Fin 3 => (cl D c.val).getD p.val 0 / 2) := by decide +kernel

private theorem D_uses : ∀ j : Fin 7, ∃ c : Fin 8, ∃ p : Fin 3,
    (cl D c.val).getD p.val 0 / 2=j.val := by decide +kernel

private theorem P_shape : ∀ c : Fin 8, (cl P c.val).length = 3 ∧
    ∀ p : Fin 3,(cl P c.val).getD p.val 0 / 2 < 8 := by decide +kernel

private theorem F_shape : ∀ c : Fin 8, (cl F c.val).length = 3 := by decide +kernel

private theorem P_sq : sq P := by
  have occurs : ∀ j : Fin 8, ∃ c : Fin 8, ∃ p : Fin 3,
      (cl P c.val).getD p.val 0 / 2=j.val := by decide +kernel
  constructor
  · intro c hc p hp
    have shape := P_shape ⟨c,hc⟩
    exact shape.2 ⟨p,shape.1 ▸ hp⟩
  · intro v hv
    obtain ⟨c,p,he⟩ := occurs ⟨v,hv⟩
    exact ⟨c.val,c.isLt,p.val,(P_shape c).1.symm ▸ p.isLt,he⟩

private theorem P_F : cuts P F g := by
  have h : ∀ c : Fin 8, (cl P c.val).map (rename g)=cl F c.val := by decide +kernel
  exact ⟨rfl,fun c hc => h ⟨c,hc⟩⟩

private theorem D_F : cuts D F g₁ := by
  have h : ∀ c : Fin 8, (cl D c.val).map (rename g₁)=cl F c.val := by decide +kernel
  exact ⟨rfl,fun c hc => h ⟨c,hc⟩⟩

private theorem nae_three {C : List (List ℕ)} {A : ℕ → Bool} {c : ℕ} (h : (cl C c).length = 3) :
    nae C A c ↔ val C A c 0 ≠ val C A c 1 ∨ val C A c 0 ≠ val C A c 2 := by
  constructor
  · rintro ⟨p,hp,q,hq,ne⟩
    by_contra! no
    rw [h] at hp hq
    have eq (r : ℕ) (hr : r<3) : val C A c r = val C A c 0 := by
      have H : r=0 ∨ r=1 ∨ r=2 := by omega
      rcases H with rfl|rfl|rfl
      · rfl
      · exact no.1.symm
      · exact no.2.symm
    exact ne ((eq p hp).trans (eq q hq).symm)
  · rintro (h₁|h₂)
    · exact ⟨0,by omega,1,by omega,h₁⟩
    · exact ⟨0,by omega,2,by omega,h₂⟩

private def good3 (C : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Bool :=
  (val C A c 0 != val C A c 1) || (val C A c 0 != val C A c 2)

private theorem good3_iff {C : List (List ℕ)} {A : ℕ → Bool} {c : ℕ} (h : (cl C c).length=3) :
    good3 C A c = true ↔ nae C A c := by
  rw [nae_three h]
  simp [good3,bne_iff_ne]

private def bits (A : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if A n then 2^n + bits A n else bits A n

private theorem bits_lt (A : ℕ → Bool) (n : ℕ) : bits A n < 2^n := by
  induction n with
  | zero =>
    change 0 < 1
    decide
  | succ k ih =>
    rw [bits,pow_succ]
    split <;> omega

private theorem bits_at (A : ℕ → Bool) (n i : ℕ) (hi : i<n) : (bits A n).testBit i=A i := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [bits]
    by_cases h : i=k
    · subst k
      have h₀ := Nat.testBit_lt_two_pow (bits_lt A i)
      cases h : A i <;> simp [h,h₀,Nat.testBit_two_pow_add_eq]
    · have e : i<k := by omega
      cases hA : A k <;> simp [hA,Nat.testBit_two_pow_add_gt e,ih e]

private theorem bad8 (C : List (List ℕ)) (n : ℕ) (hm : C.length=8)
    (width : ∀ c : Fin 8,(cl C c.val).length=3)
    (vars : ∀ c : Fin 8,∀ p : Fin 3,(cl C c.val).getD p.val 0 / 2 < n)
    (test : ∀ b : Fin (2^n), ((List.range 8).all (good3 C b.val.testBit))=false) : bad C := by
  rintro ⟨A,hA⟩
  let b : Fin (2^n) := ⟨bits A n,bits_lt A n⟩
  have all : ((List.range 8).all (good3 C b.val.testBit))=true := by
    apply List.all_eq_true.mpr
    intro c hc
    have hc' := List.mem_range.mp hc
    have good := (good3_iff (width ⟨c,hc'⟩)).2 (hA c (hm.symm ▸ hc'))
    have h (p : Fin 3) : val C b.val.testBit c p.val = val C A c p.val := by
      unfold val
      rw [bits_at A n _ (vars ⟨c,hc'⟩ p)]
    have h₀ : val C b.val.testBit c 0 = val C A c 0 := h 0
    have h₁ : val C b.val.testBit c 1 = val C A c 1 := h 1
    have h₂ : val C b.val.testBit c 2 = val C A c 2 := h 2
    simpa only [good3,h₀,h₁,h₂] using good
  rw [test b] at all
  cases all

private theorem P_bad : bad P := by
  apply bad8 P 8 rfl (fun c => (P_shape c).1) (fun c => (P_shape c).2)
  intro b
  exact (show ∀ v : Fin 256, ((List.range 8).all (good3 P v.val.testBit))=false by decide +kernel) b

private theorem D_bad : bad D := by
  apply bad8 D 7 rfl (fun c => (D_shape c).1) (fun c => (D_shape c).2.1)
  intro b
  exact (show ∀ v : Fin 128, ((List.range 8).all (good3 D v.val.testBit))=false by decide +kernel) b

private theorem F_min : minl F := by
  let hint (c : Fin 8) := ([0,12,5,2,13,14,1,18] : List ℕ).getD c.val 0
  have test : ∀ c d : Fin 8,d≠c → good3 F (hint c).testBit d.val=true := by decide +kernel
  intro c hc
  refine ⟨(hint ⟨c,hc⟩).testBit,fun d hd ne => ?_⟩
  exact (good3_iff (F_shape ⟨d,hd⟩)).1 (test ⟨c,hc⟩ ⟨d,hd⟩ (fun h => ne (congrArg Fin.val h)))

private def owns (v : Fin 7) (c : Fin 8) : Bool :=
  (List.range 3).any (fun p => (cl D c.val).getD p 0 / 2 == v.val)

private theorem owns_of (v : Fin 7) (c : Fin 8) (p : Fin 3) (h : (cl D c.val).getD p.val 0 / 2=v.val) :
    owns v c=true := by
  exact List.any_eq_true.mpr ⟨p.val,List.mem_range.mpr p.isLt,beq_iff_eq.mpr h⟩

private def proper (v : Fin 7) (mark : Fin 8 → Bool) : Prop :=
  (∀ c : Fin 8, mark c=true → owns v c=true) ∧
  (∃ c : Fin 8, mark c=true) ∧ (∃ c : Fin 8, owns v c=true ∧ mark c=false)

private def splitD (v : Fin 7) (mark : Fin 8 → Bool) (c : Fin 8) : List ℕ :=
  (cl D c.val).map fun l => if l/2=v.val ∧ mark c=true then 14+l%2 else l

private def hints (v : Fin 7) : List (ℕ × ℕ) :=
  match v.val with
  | 0 => [(1,109),(2,45),(3,45),(16,19),(17,83),(18,19),(19,63),(64,1),(65,65),(66,1),(67,45),(80,1),(81,65),(82,1)]
  | 1 => [(4,3),(32,26),(36,3),(64,62),(68,39),(96,26)]
  | 2 => [(16,44),(64,62),(80,44),(128,5),(144,5),(192,23)]
  | 3 => [(1,109),(2,45),(3,45),(4,24),(5,88),(6,24),(7,29),(8,8),(9,72),(10,8),(11,13),(12,8),(13,72),(14,8),(15,13),
    (32,26),(33,90),(34,26),(35,31),(36,24),(37,88),(38,24),(39,29),(40,8),(41,72),(42,8),(43,11),(44,8),(45,72),(46,8),(47,13),
    (128,40),(129,104),(130,40),(131,43),(132,24),(133,88),(134,24),(135,45),(136,8),(137,72),(138,8),(139,43),
    (140,8),(141,72),(142,8),(143,45),(160,26),(161,90),(162,26),(163,43),(164,24),(165,88),(166,24),(167,63),
    (168,8),(169,72),(170,8),(171,11),(172,8),(173,72),(174,8)]
  | 4 => [(4,24),(8,55),(12,60),(16,19),(20,24),(24,19)]
  | 5 => [(8,55),(32,37),(40,37),(128,40),(136,58),(160,40)]
  | _ => [(1,109),(2,64)]

private def hint (v : Fin 7) (m : Fin 256) : ℕ :=
  ((hints v).find? (fun p => p.1==m.val)).getD (0,0) |>.2

private def trySplit (v : Fin 7) (m : Fin 256) : List (List ℕ) :=
  List.ofFn (splitD v (fun c => m.val.testBit c.val))

private def canSplit (v : Fin 7) (m : Fin 256) : Bool :=
  (List.finRange 8).all (fun c => !(m.val.testBit c.val) || owns v c) &&
    (List.finRange 8).any (fun c => m.val.testBit c.val) &&
    (List.finRange 8).any (fun c => owns v c && !(m.val.testBit c.val))

private theorem canSplit_iff (v : Fin 7) (m : Fin 256) :
    canSplit v m=true ↔ proper v (fun c => m.val.testBit c.val) := by
  simp [canSplit,proper,List.all_eq_true,List.any_eq_true,or_iff_not_imp_left,and_assoc]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 12000000 in
private theorem allSplits : ∀ (v : Fin 7) (m : Fin 256), canSplit v m=true →
    (List.range 8).all (good3 (trySplit v m) (hint v m).testBit)=true := by
  intro v
  fin_cases v <;> decide +kernel

private theorem split_model (v : Fin 7) (mark : Fin 8 → Bool) (hm : proper v mark) :
    ∃ A : ℕ → Bool, ∀ c : Fin 8, nae (List.ofFn (splitD v mark)) A c.val := by
  let w (i : ℕ) := if h : i<8 then mark ⟨i,h⟩ else false
  let m : Fin 256 := ⟨bits w 8,bits_lt w 8⟩
  have E : (fun c : Fin 8 => m.val.testBit c.val) = mark := by
    funext c
    rw [bits_at w 8 c.val c.isLt]
    obtain ⟨i,hi⟩ := c
    exact dite_eq_left hi
  have allowed : canSplit v m=true := (canSplit_iff v m).2 (E.symm ▸ hm)
  have sol := allSplits v m allowed
  have eq : trySplit v m = List.ofFn (splitD v mark) := by unfold trySplit; rw [E]
  rw [eq] at sol
  refine ⟨(hint v m).testBit,fun c => ?_⟩
  have e : cl (List.ofFn (splitD v mark)) c.val = splitD v mark c := by
    unfold cl
    rw [List.getD_eq_getElem _ _ (by simpa using c.isLt),List.getElem_ofFn]
  have three : (cl (List.ofFn (splitD v mark)) c.val).length=3 := by
    rw [e,splitD,List.length_map,(D_shape c).1]
  exact (good3_iff three).1 (List.all_eq_true.mp sol c.val (List.mem_range.mpr c.isLt))

private theorem renamed_pos (C : List (List ℕ)) (h : ℕ → ℕ) (cut : cuts C D h)
    (c : Fin 8) :
    (cl C c.val).length = 3 ∧
    ∀ p : Fin 3, rename h ((cl C c.val).getD p.val 0) = (cl D c.val).getD p.val 0 := by
  have q : c.val < C.length := by rw [cut.1]; exact c.isLt
  have map := cut.2 c.val q
  have size := congrArg List.length map
  rw [List.length_map,(D_shape c).1] at size
  refine ⟨size,fun p => ?_⟩
  have hp : p.val < (cl C c.val).length := size.symm ▸ p.isLt
  have HH : ((cl C c.val).map (rename h)).getD p.val 0 = rename h ((cl C c.val).getD p.val 0) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hp),List.getElem_map,List.getD_eq_getElem _ _ hp]
  rw [map] at HH
  exact HH.symm

private theorem renamed_div (h : ℕ → ℕ) (l : ℕ) : rename h l / 2 = h (l/2) := by unfold rename; omega
private theorem renamed_mod (h : ℕ → ℕ) (l : ℕ) : rename h l % 2 = l % 2 := by unfold rename; omega

private theorem noSquare : ¬∃ (C : List (List ℕ)) (h : ℕ → ℕ), cuts C D h ∧ sq C ∧ bad C := by
  rintro ⟨C,h,cut,hC,hbad⟩
  have length : C.length=8 := cut.1
  let get (c : Fin 8) (p : Fin 3) := (cl C c.val).getD p.val 0
  have pvalid (c : Fin 8) (p : Fin 3) : p.val < (cl C c.val).length :=
    (renamed_pos C h cut c).1.symm ▸ p.isLt
  have get_lt (c : Fin 8) (p : Fin 3) : get c p / 2 < 8 :=
    length ▸ hC.1 c.val (length.symm ▸ c.isLt) p.val (pvalid c p)
  have image (c : Fin 8) (p : Fin 3) : h (get c p / 2) = (cl D c.val).getD p.val 0 / 2 :=
    (renamed_div h (get c p)).symm.trans (congrArg (· / 2) ((renamed_pos C h cut c).2 p))
  have parity (c : Fin 8) (p : Fin 3) : get c p % 2 = (cl D c.val).getD p.val 0 % 2 :=
    (renamed_mod h (get c p)).symm.trans (congrArg (· % 2) ((renamed_pos C h cut c).2 p))
  have get_all (u : Fin 8) : ∃ (c : Fin 8) (p : Fin 3), get c p / 2=u.val := by
    obtain ⟨c,hc,p,hp,e⟩ := hC.2 u.val (length.symm ▸ u.isLt)
    let c' : Fin 8 := ⟨c,length ▸ hc⟩
    have hp' : p<3 := (renamed_pos C h cut c').1 ▸ hp
    exact ⟨c',⟨p,hp'⟩,e⟩
  have h_bounded (u : Fin 8) : h u.val < 7 := by
    obtain ⟨c,p,eq⟩ := get_all u
    rw [←eq,image]
    exact (D_shape c).2.1 p
  let H (u : Fin 8) : Fin 7 := ⟨h u.val,h_bounded u⟩
  have onto : Function.Surjective H := by
    intro v
    obtain ⟨c,p,e⟩ := D_uses v
    exact ⟨⟨get c p / 2,get_lt c p⟩,Fin.ext ((image c p).trans e)⟩
  have noninj : ¬Function.Injective H := by
    intro nn
    have hc := Fintype.card_le_of_injective H nn
    simp at hc
  obtain ⟨a,b,eb,ne⟩ := Function.not_injective_iff.mp noninj
  have escape (u : Fin 8) : H u = H b → u=a ∨ u=b := by
    intro e
    by_contra! h'
    obtain ⟨ha,hb⟩ := h'
    let E := {u' : Fin 8 // u'≠a ∧ u'≠b}
    have sn : Function.Surjective (fun z : E => H z.val) := by
      intro v
      obtain ⟨z,hz⟩ := onto v
      by_cases za : z=a
      · subst z
        exact ⟨⟨u,ha,hb⟩,e.trans (eb.symm.trans hz)⟩
      · by_cases zb : z=b
        · subst z
          exact ⟨⟨u,ha,hb⟩,e.trans hz⟩
        · exact ⟨⟨z,za,zb⟩,hz⟩
    have hc := Fintype.card_le_of_surjective _ sn
    let set := ((Finset.univ : Finset (Fin 8)).erase a).erase b
    have hs : set.card=6 := by
      unfold set
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    have HE : Fintype.card E=6 := (Fintype.card_of_subtype set (fun u => by
      simp [set,Finset.mem_erase,and_comm])).trans hs
    rw [HE,Fintype.card_fin] at hc
    omega
  let v := H b
  let marked (c : Fin 8) : Bool :=
    (List.finRange 3).any (fun p => get c p / 2 == b.val)
  have mark_iff (c : Fin 8) : marked c=true ↔ ∃ p : Fin 3, get c p / 2=b.val := by
    simp [marked,List.any_eq_true,beq_iff_eq]
  have mark_at (c : Fin 8) (p : Fin 3) (e : (cl D c.val).getD p.val 0/2=v.val) :
      marked c = true ↔ get c p / 2=b.val := by
    rw [mark_iff]
    constructor
    · rintro ⟨q,hq⟩
      have ee := image c q
      rw [hq] at ee
      have ep : p=q := (D_shape c).2.2 (e.trans ee)
      rwa [ep]
    · exact fun h => ⟨p,h⟩
  have hm : proper v marked := by
    constructor
    · intro c Hc
      obtain ⟨p,hp⟩ := (mark_iff c).1 Hc
      have eq := image c p
      rw [hp] at eq
      exact owns_of v c p eq.symm
    constructor
    · obtain ⟨c,p,he⟩ := get_all b
      exact ⟨c,(mark_iff c).2 ⟨p,he⟩⟩
    · obtain ⟨c,p,he⟩ := get_all a
      have Hc := (image c p).symm
      rw [he] at Hc
      have eq : (cl D c.val).getD p.val 0 / 2=v.val := Hc.trans (congrArg Fin.val eb)
      refine ⟨c,owns_of v c p eq,?_⟩
      cases E : marked c
      · rfl
      · have E' := (mark_at c p eq).1 E
        exact (ne (Fin.ext (he.symm.trans E'))).elim
  obtain ⟨A,Asat⟩ := split_model v marked hm
  let B (u : ℕ) := if u=b.val then A 7 else A (h u)
  apply hbad
  refine ⟨B,fun c hc => ?_⟩
  let c' : Fin 8 := ⟨c,length ▸ hc⟩
  let Src := List.ofFn (splitD v marked)
  have hc8 : c < 8 := length ▸ hc
  have row : cl Src c = splitD v marked c' := by
    unfold Src cl
    rw [List.getD_eq_getElem _ _ (by simpa using hc8),List.getElem_ofFn]
  have s_pos (p : Fin 3) : val Src A c p.val = val C B c p.val := by
    let l := (cl D c).getD p.val 0
    have elem : (cl Src c).getD p.val 0 = (if l/2=v.val ∧ marked c'=true then 14+l%2 else l) := by
      rw [row]
      unfold splitD
      have hp : p.val < (cl D c'.val).length := (D_shape c').1.symm ▸ p.isLt
      have ll : l = (cl D c'.val)[p.val]'hp := List.getD_eq_getElem _ _ hp
      rw [List.getD_eq_getElem _ _ (by simpa using hp),List.getElem_map,ll]
    have E : (l/2=v.val ∧ marked c'=true) ↔ get c' p / 2=b.val := by
      constructor
      · exact fun h => (mark_at c' p h.1).1 h.2
      · intro h
        have e := (image c' p).symm
        rw [h] at e
        exact ⟨e,(mark_at c' p e).2 h⟩
    unfold val
    rw [elem]
    by_cases bcase : get c' p / 2=b.val
    · have div : (14+l%2)/2=7 := by omega
      have mod : (14+l%2)%2=l%2 := by omega
      rw [ite_eq_left (E.2 bcase),div,mod]
      have BB : B (get c' p/2)=A 7 := by simp [B,bcase]
      rw [show (cl C c).getD p.val 0=get c' p from rfl,BB,parity]
    · rw [ite_eq_right (fun h => bcase (E.1 h))]
      have BB : B (get c' p/2)=A (h (get c' p/2)) := by simp [B,bcase]
      rw [show (cl C c).getD p.val 0=get c' p from rfl,BB,image,parity]
  have shapeS : (cl Src c).length=3 := by rw [row,splitD,List.length_map,(D_shape c').1]
  have hh := (nae_three shapeS).1 (Asat c')
  have s₀ : val Src A c 0 = val C B c 0 := s_pos 0
  have s₁ : val Src A c 1 = val C B c 1 := s_pos 1
  have s₂ : val Src A c 2 = val C B c 2 := s_pos 2
  exact (nae_three (renamed_pos C h cut c').1).2 (by simpa only [s₀,s₁,s₂] using hh)

end PEqualNP.Outside.L_lib_26086_aux

theorem PEqualNP.Outside.L_lib_26086 :
    ∃ (Cl Cp C1 : List (List ℕ)) (g g1 : ℕ → ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let cutting : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F g =>
    Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []
  minl Cl ∧ cutting Cp Cl g ∧ sq Cp ∧ bad Cp ∧ cutting C1 Cl g1 ∧ bad C1 ∧
  ¬ ∃ (Cq : List (List ℕ)) (h : ℕ → ℕ), cutting Cq C1 h ∧ sq Cq ∧ bad Cq := by
  open L_lib_26086_aux in
  exact ⟨F,P,D,g,g₁,F_min,P_F,P_sq,P_bad,D_F,D_bad,noSquare⟩
