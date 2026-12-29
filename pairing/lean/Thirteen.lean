import Agreements
namespace GirthFourteen
set_option maxHeartbeats 1500000

theorem internalFive {r m : Relation} {p a t : List Nat} {u v : Nat}
    (q : QuotientData r p []) (law : Marked r m p)
    (da : a.Nodup) (dt : t.Nodup) (sa : a ⊆ p) (st : t ⊆ p)
    (hu : u ∈ p) (hv : v ∈ p) (e : r u v = true)
    (hit : ∃ z ∈ a, r u z = true)
    (la : a.length = 6) (lt : t.length = 5)
    (large : 2 ≤ (a.filter (r v)).length)
    (sat : 30 ≤ arcs r t a + arcs r t [u,v]) : False := by
  have no (w : Nat) (hw : w ∈ t) : r w v = false := by
    cases wv : r w v with
    | false => rfl
    | true =>
      have hitV : ∃ z ∈ a, r v z = true := by
        obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (show a.filter (r v) ≠ [] from
          fun eq => by rw [eq] at large; simp at large)
        exact ⟨z,List.mem_filter.mp hz⟩
      have sub : t.erase w ⊆ p := fun _ h => st (List.mem_of_mem_erase h)
      have rest := sparseRest q sa sub hu hv e hit hitV
      have len := List.length_erase_of_mem hw
      have cap := neighborSum q sa (st hw) hv wv
      have wu : r w u = false := by
        cases h : r w u with
        | false => rfl
        | true =>
          have := q.triangles w (by simp [st hw]) u hu v hv h wv
          simp [e] at this
      rw [arcsPerm r (List.perm_cons_erase hw),arcsPerm r (List.perm_cons_erase hw) [u,v],
        arcs,arcs] at sat
      rw [la] at rest
      simp [wu,wv] at sat
      omega
  obtain ⟨z,hz,uz⟩ := hit
  have rem := List.length_erase_of_mem hz
  have le : arcs r t a + arcs r t [u,v] ≤ arcs r t (a.erase z) + t.length := by
    clear lt dt sat
    induction t with
    | nil => simp [arcs]
    | cons w ws ih =>
      have hw : w ∈ p := st (by simp)
      have rest := ih (fun _ h => st (by simp [h])) (fun _ h => no _ (by simp [h]))
      have drop := ((List.perm_cons_erase hz).filter (r w)).length_eq
      have lim := List.length_filter_le (r w) a
      rw [arcs,arcs,arcs,List.length_cons]
      have wv := no w (by simp)
      cases wu : r w u
      · cases wz : r w z <;> simp [wu,wv,wz] at drop ⊢ <;> omega
      · have wz := q.triangles u (by simp [hu]) w hw z (sa hz) ((q.sym _ _).trans wu) uz
        simp [wu,wv,wz] at drop ⊢
        omega
  exact noSquare law dt (da.sublist (List.erase_sublist z a)) st
    (fun _ h => sa (List.mem_of_mem_erase h)) (by omega) (by omega)
    (full (by rw [lt,rem,la]; omega))


theorem badThirteen {r : Relation} {p a d : List Nat} (q : QuotientData r p [])
    (perm : p.Perm (a++d)) (dom : ∀ u ∈ d, ∃ z ∈ a, r u z = true)
    (total : arcs r p p = arcs r d a + arcs r d p) (cap : arcs r d p ≤ a.length*d.length)
    (bad : ¬ Stable r d) (nd : p.Nodup) {m : Relation} (law : Marked r m p)
    (la : a.length = 6) (ld : d.length = 7) (high : 74 ≤ arcs r p p) : False := by
  obtain ⟨u,v,t,pr,e⟩ := badEdge bad q.loopless
  have sa : a ⊆ p := fun _ h => perm.symm.subset (List.mem_append.mpr (.inl h))
  have sd : u::v::t ⊆ p := fun _ h =>
    perm.symm.subset (List.mem_append.mpr (.inr (pr.symm.subset h)))
  have st : t ⊆ p := fun _ h => sd (by simp [h])
  have hu : u ∈ p := sd (by simp)
  have hv : v ∈ p := sd (by simp)
  have first := neighborSum q sa hu hv e
  have len := pr.length_eq
  simp only [List.length_cons] at len
  rw [arcsPerm r pr a,arcs,arcs] at total
  rw [len,Nat.mul_succ,Nat.mul_succ] at cap
  by_cases ht : Stable r t
  · have cost := sparseRest q sa st hu hv e (dom u (pr.symm.subset (by simp)))
      (dom v (pr.symm.subset (by simp)))
    have dp : arcs r d p = arcs r d a + arcs r d d := by
      rw [arcs_swap q.sym d p,arcsPerm r perm,arcsAppend,arcs_swap q.sym a d]
    have dd : arcs r d d = 2 + 2*arcs r t [u,v] := by
      rw [arcsPerm r pr,arcs_swap q.sym,arcsPerm r pr]
      change arcs r ([u,v]++t) ([u,v]++t) = _
      rw [arcsAppend,arcs_swap q.sym [u,v],arcsAppend,arcs_swap q.sym t ([u,v]++t),arcsAppend,
        stableZero ht,arcs_swap q.sym [u,v] t]
      have vu := (q.sym v u).trans e
      have uv : arcs r [u,v] [u,v] = 2 := by simp [arcs, q.loopless,e,vu]
      omega
    rw [arcsPerm r pr a,arcs,arcs] at dp
    rw [la] at cost
    have dt := (pr.nodup ((perm.nodup nd).sublist (List.sublist_append_right a d))).sublist
      (show t.Sublist (u::v::t) from (List.Sublist.refl t).cons v |>.cons u)
    have da := (perm.nodup nd).sublist (List.sublist_append_left a d)
    by_cases large : 2 ≤ (a.filter (r v)).length
    · exact internalFive q law da dt sa st hu hv e (dom _ (pr.symm.subset (by simp))) la
        (by omega) large (by rw [show t.length = 5 from by omega] at cost; omega)
    have eq : arcs r t [v,u] = arcs r t [u,v] := by
      rw [arcs_swap q.sym,arcsPerm r (show [v,u].Perm [u,v] from .swap _ _ _),arcs_swap q.sym]
    rw [show t.length = 5 from by omega] at cost
    exact internalFive q law da dt sa st hv hu ((q.sym _ _).trans e)
      (dom _ (pr.symm.subset (by simp))) la (by omega) (by omega) (by omega)
  · obtain ⟨w,z,rest,pr',f⟩ := badEdge ht q.loopless
    have second := neighborSum q sa (st (pr'.symm.subset (by simp)))
      (st (pr'.symm.subset (by simp))) f
    have restCap : arcs r rest a ≤ a.length*rest.length := arcs_le fun _ _ =>
      List.length_filter_le _ _
    have lt := pr'.length_eq
    simp only [List.length_cons] at lt
    rw [arcsPerm r pr' a,arcs,arcs] at total
    rw [la] at cap restCap
    omega

theorem allPairs13 {r m : Relation} {p : List Nat} (q : QuotientData r p [])
    (nd : p.Nodup) (law : Marked r m p) (len : p.length = 13) : arcs r p p ≤ 72 := by
  obtain ⟨k,hk⟩ := twiceArcs q.sym q.loopless p
  apply Classical.byContradiction
  intro no
  obtain ⟨a,d,perm,sa,dom,total,cap⟩ := cut q (by intro h; simp [h] at len)
  have size := perm.length_eq
  rw [List.length_append] at size
  have ha := (perm.nodup nd).sublist (List.sublist_append_left a d)
  have hd := (perm.nodup nd).sublist (List.sublist_append_right a d)
  have ua : a ⊆ p := fun _ h => perm.symm.subset (List.mem_append.mpr (.inl h))
  have ud : d ⊆ p := fun _ h => perm.symm.subset (List.mem_append.mpr (.inr h))
  by_cases sd : Stable r d
  · have c := rectangleLimit q.sym law ha hd ua ud
    have f := rectangleLimit q.sym law hd ha ud ua
    have h : arcs r d a = arcs r d p := by
      rw [arcs_swap q.sym d p,arcsPerm r perm,arcsAppend,stableZero sd,
        arcs_swap q.sym d a,Nat.add_zero]
    rw [arcs_swap q.sym a d] at f
    have small : ∀ i j : Fin 14, i.val + j.val = 13 → 37 ≤ i.val*j.val →
        74+i.val ≤ i.val*i.val+6*j.val → 74+j.val ≤ j.val*j.val+6*i.val → False := by decide +kernel
    exact small ⟨a.length,by omega⟩ ⟨d.length,by omega⟩ (by simp; omega) (by simp; omega)
      (by simp; omega) (by simp; omega)
  · have h := internalCost q perm dom total cap sd
    have lim : ∀ i j : Fin 14, i.val+j.val = 13 → 74+2*i.val ≤ 2*(i.val*j.val)+2 →
        i.val = 6 ∧ j.val = 7 := by decide +kernel
    have pick := lim ⟨a.length,by omega⟩ ⟨d.length,by omega⟩ (by simp; omega) (by simp; omega)
    exact badThirteen q perm dom total cap sd nd law pick.1 pick.2 (by omega)

#print axioms allPairs13
end GirthFourteen
