import PEqualNP.Defs
namespace AffineProbes18894
open PEqualNP.HeptadCover
abbrev L := Fin 13
abbrev P := Fin 9
abbrev Lines := Finset L
abbrev Points := Finset P
def point : P→L := ![2,4,5,6,7,8,10,11,12]
def dir : Fin 4→L := ![0,1,3,9]
def ns (p : L) := Finset.univ.filter (fun l : L=>l≠0 ∧ p∈singerLines3 l)
def pan (d : Fin 4) := ns (dir d)
abbrev Board := Points × Lines
def goal (b : Board) := decide (∃p∈b.1, ((ns (point p)) ∩ b.2).Nonempty)
def pi (t : Fin 18) : P := ⟨t.val%9, Nat.mod_lt _ (by decide)⟩
def pair (t : Fin 18) (on : Bool) : Board :=
  if t.val<9 then (if on then {pi t} else ∅,pan 0)
  else ({pi t},if on then Finset.univ else (ns (point (pi t)))ᶜ)
def first (b : Board) (i : Fin 18) : Bool :=
  if i.val<9 then decide (pi i∈b.1) else decide (((ns (point (pi i))) ∩ b.2).Nonempty)
def force (d : Fin 4) (b : Board) := ((pan d)∩b.2).card
set_option maxHeartbeats 3000000 in
theorem data : ∀t : Fin 18,
    goal (pair t false)=false ∧ goal (pair t true)=true ∧
    (∀j : Fin 18,j≠t → first (pair t false) j=first (pair t true) j) ∧
    (∀d : Fin 4,(force d (pair t false)=0 ∧ force d (pair t true)=0) ∨
        (2≤force d (pair t false) ∧ 2≤force d (pair t true))) := by decide +kernel

def extraDir (j : Fin 8) : Fin 4 := ⟨j.val/2,by omega⟩
def signal (extra : Fin 8→Board→Bool) (b : Board) (i : Fin 26) : Bool :=
  if h : i.val<18 then first b ⟨i.val,h⟩ else extra ⟨i.val-18,by omega⟩ b
def closed (extra : Fin 8→Board→Bool) :=
  ∀j b,(force (extraDir j) b=0 → extra j b=false) ∧
       (2≤force (extraDir j) b → extra j b=true)

theorem stable (extra : Fin 8→Board→Bool) (he : closed extra) (i : Fin 26) :
    (Finset.univ.filter (fun t : Fin 18 => signal extra (pair t false) i ≠ signal extra (pair t true) i)).card≤1 := by
  classical
  by_cases hi : i.val<18
  · let u : Fin 18 := ⟨i.val,hi⟩
    calc
      _ ≤ ({u} : Finset (Fin 18)).card := Finset.card_le_card (by
        intro t ht
        apply Finset.mem_singleton.mpr
        by_contra ne
        apply (Finset.mem_filter.mp ht).2
        simpa [signal,hi,u] using (data t).2.2.1 u (Ne.symm ne))
      _ = _ := by simp
  · have z : (Finset.univ.filter (fun t : Fin 18 => signal extra (pair t false) i ≠ signal extra (pair t true) i))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      apply (Finset.mem_filter.mp ht).2
      let j : Fin 8 := ⟨i.val-18,by omega⟩
      simp only [signal,hi,dif_neg,↓reduceDIte]
      change extra j _=extra j _
      rcases (data t).2.2.2 (extraDir j) with ⟨a,b⟩|⟨a,b⟩
      · exact ((he j _).1 a).trans ((he j _).1 b).symm
      · exact ((he j _).2 a).trans ((he j _).2 b).symm
    simp [z]
end AffineProbes18894
