import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2380_aux
attribute [local instance] Classical.propDecidable Classical.decEq
def transColors {I : Type} (P : Equiv.Perm I) := ∀ f : I → Bool, (∀i,f (P i)=f i) → ∀i j,f i=f j
def next {q : Nat} (i : Fin q) : Fin q := ⟨(i.val+1)%q,Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩

private def orbitEl {I : Type} (P : Equiv.Perm I) (x : I) : Nat → I
  | 0 => x
  | j+1 => P (orbitEl P x j)

theorem orderParam {q : Nat} (hq : 0 < q) (P : Equiv.Perm (Fin q)) (hc : transColors P) :
    ∃ L : Equiv.Perm (Fin q), ∀t, L (next t)=P (L t) := by
  classical
  let root : Fin q := ⟨0,hq⟩
  let o := orbitEl P root
  let T (k : Nat) := (Finset.range k).image o
  have noReplay (k) (hk : k<q) : o k ∉ T k := by
    intro rpt
    have forward (v) (hv : v∈T k) : P v∈T k := by
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hv
      have lt := Finset.mem_range.mp hj
      change o (j+1)∈T k
      by_cases e:j+1=k
      · rwa [e]
      · exact Finset.mem_image.mpr ⟨j+1,Finset.mem_range.mpr (by omega),rfl⟩
    have onto : (T k).map P.toEmbedding=T k :=
      Finset.eq_of_subset_of_card_le (by
        intro v hv
        obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp hv
        exact forward _ hu) (by simp)
    let f (v : Fin q) := decide (v∈T k)
    have inv (v) : f (P v)=f v := by
      apply Bool.eq_iff_iff.mpr
      simp only [f,decide_eq_true_eq]
      constructor
      · intro h
        rw [←onto] at h
        obtain ⟨u,hu,eq⟩:=Finset.mem_map.mp h
        exact P.injective eq ▸ hu
      · exact forward v
    have univ : T k=Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro v
      have atK : f (o k)=true := by simpa only [f,decide_eq_true_eq] using rpt
      have atV := (hc f inv (o k) v).symm.trans atK
      simpa only [f,decide_eq_true_eq] using atV
    have le : (T k).card≤k := Finset.card_range k ▸ (Finset.card_image_le (f:=o) (s:=Finset.range k))
    rw [univ,Finset.card_univ,Fintype.card_fin] at le
    omega
  have distinct {i j : Nat} (lt:i<j) (b:j<q) : o i ≠ o j := by
    intro eq
    apply noReplay _ b
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr lt,eq⟩
  let f (i : Fin q) := o i.val
  have inj : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (distinct h j.isLt eq).elim
    · exact h
    · exact (distinct h i.isLt eq.symm).elim
  let L : Equiv.Perm (Fin q) := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have close : o q=o 0 := by
    obtain ⟨k,hk⟩:=L.surjective (o q)
    change o k.val=o q at hk
    by_cases e:k.val=0
    · simpa [e] using hk.symm
    · have last : q=(q-1)+1 := by omega
      have pred : k.val=(k.val-1)+1 := by omega
      have eq : P (o (k.val-1))=P (o (q-1)) := by
        change o ((k.val-1)+1)=o ((q-1)+1)
        simpa only [←pred,←last] using hk
      exact (distinct (i:=k.val-1) (j:=q-1) (by have:=k.isLt;omega) (by omega) (P.injective eq)).elim
  refine ⟨L,?_⟩
  intro t
  change o ((t.val+1)%q)=o (t.val+1)
  by_cases e:t.val+1<q
  · rw [Nat.mod_eq_of_lt e]
  · have eq : t.val+1=q := by have:=t.isLt;omega
    rw [eq,Nat.mod_self,close]

theorem nextColors {q : Nat} (hq : 0 < q) : transColors (finRotate q) := by
  let zero : Fin q := ⟨0,hq⟩
  intro f inv
  have all (n : Nat) (hn:n<q) : f ⟨n,hn⟩=f zero := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let t : Fin q:=⟨n,by omega⟩
      haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
      have st : finRotate q t=⟨n+1,hn⟩ := by
        apply Fin.ext
        rw [finRotate_apply]
        change (n+1)%q=n+1
        exact Nat.mod_eq_of_lt hn
      rw [←st,inv]
      exact ih (by omega)
  exact fun i j=>(all i.val i.isLt).trans (all j.val j.isLt).symm

end PEqualNP.Outside.L_lib_2380_aux
