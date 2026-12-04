import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_134_aux.Load
variable {H : Type} [DecidableEq H]

inductive Program : List (Finset H) → Prop
  | nil : Program []
  | fresh {s : Finset H} {p} : Program p → s.card≤1 → Program (s::p)
  | merge {s a b : Finset H} {p} : Program p → a∈p → b∈p → s⊆a∪b → Program (s::p)

theorem budget {p : List (Finset H)} (ok : Program p) (D : Finset (Finset H)) (mem : ∀ s∈D, s∈p) :
    2*(D.biUnion id).card ≤ p.length+D.card := by
  classical
  induction ok generalizing D with
  | nil =>
    have eq : D=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun a h => by simpa using mem a h)
    simp [eq]
  | @fresh s p old one ih =>
    by_cases hs : s∈D
    · let Q:=D.erase s
      have qr : ∀ x∈Q,x∈p := by
        intro x hx; obtain ⟨ne,hd⟩:=Finset.mem_erase.mp hx
        exact (List.mem_cons.mp (mem x hd)).resolve_left ne
      have prev:=ih Q qr
      have eq : insert s Q=D := Finset.insert_erase hs
      have uu : D.biUnion id=s∪Q.biUnion id := by rw [←eq, Finset.biUnion_insert]; rfl
      have cap:=Finset.card_union_le s (Q.biUnion id)
      have dc : Q.card+1=D.card := Finset.card_erase_add_one hs
      rw [uu,List.length_cons];omega
    · have prior:=ih D (fun x hx => (List.mem_cons.mp (mem x hx)).resolve_left (fun eq => hs (eq ▸ hx)))
      simp only [List.length_cons];omega
  | @merge s a b p old ha hb sub ih =>
    by_cases hs : s∈D
    · let Q:=D.erase s
      let V:=insert a (insert b Q)
      have qr : ∀ x∈Q,x∈p := by
        intro x hx; obtain ⟨ne,hd⟩:=Finset.mem_erase.mp hx
        exact (List.mem_cons.mp (mem x hd)).resolve_left ne
      have vr : ∀ x∈V,x∈p := by
        intro x hx; simp only [V,Finset.mem_insert] at hx
        rcases hx with rfl|rfl|hq
        · exact ha
        · exact hb
        · exact qr _ hq
      have prev:=ih V vr
      have cov : D.biUnion id⊆ V.biUnion id := by
        intro h hh; obtain ⟨x,hx,hxv⟩:=Finset.mem_biUnion.mp hh
        by_cases e : x=s
        · subst x
          rcases Finset.mem_union.mp (sub hxv) with hA|hB
          · exact Finset.mem_biUnion.mpr ⟨a,by simp [V],hA⟩
          · exact Finset.mem_biUnion.mpr ⟨b,by simp [V],hB⟩
        · exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e,hx⟩)),hxv⟩
      have cc:=Finset.card_le_card cov
      have v1:=Finset.card_insert_le a (insert b Q)
      have v2:=Finset.card_insert_le b Q
      have dc : Q.card+1=D.card := Finset.card_erase_add_one hs
      change 2*(V.biUnion id).card ≤ p.length+(insert a (insert b Q)).card at prev
      simp only [List.length_cons];omega
    · have prior:=ih D (fun x hx => (List.mem_cons.mp (mem x hx)).resolve_left (fun eq => hs (eq ▸ hx)))
      simp only [List.length_cons];omega

theorem price {p : List (Finset H)} (ok : Program p) {s : Finset H} (inTape : s∈p) : 2*s.card ≤ p.length+1 := by
  have h:=budget ok {s} (by intro t ht; simpa only [Finset.mem_singleton.mp ht] using inTape)
  simpa using h
end PEqualNP.Outside.L_pcx_134_aux.Load
