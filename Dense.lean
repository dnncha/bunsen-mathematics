import Placement
import Quotient

namespace GirthFourteen

def Stable (r : Relation) (a : List Nat) := ∀ x ∈ a, ∀ y ∈ a, r x y = false

theorem arcsPerm {a b : List Nat} (r : Relation) (p : a.Perm b) (c : List Nat) :
    arcs r a c = arcs r b c := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [arcs,ih]
  | swap => simp only [arcs]; omega
  | trans _ _ i j => exact i.trans j

theorem splitFilter (p : Nat → Bool) (xs : List Nat) :
    xs.Perm (xs.filter p ++ xs.filter fun x => !p x) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases h : p x with
    | true => simpa [h] using ih.cons x
    | false =>
      simp [h]
      have move (a b : List Nat) : (x::(a++b)).Perm (a++x::b) := by
        induction a with
        | nil => exact .refl _
        | cons z zs t => exact (List.Perm.swap _ _ _).trans (t.cons z)
      exact (ih.cons x).trans (move _ _)

theorem arcsAppend (r : Relation) (a b c : List Nat) :
    arcs r (a++b) c = arcs r a c + arcs r b c := by
  induction a with
  | nil => simp [arcs]
  | cons x xs ih => simp [arcs,ih,Nat.add_assoc]

theorem stableZero {r : Relation} {a : List Nat} (h : Stable r a) : arcs r a a = 0 := by
  have ub : arcs r a a ≤ 0*a.length := by
    apply arcs_le
    intro x hx
    have e : a.filter (r x) = [] :=
      List.filter_eq_nil_iff.mpr (fun y hy => by simp [h x hx y hy])
    simp [e]
  omega

theorem extendStable {r : Relation} {p : List Nat} (q : QuotientData r p [])
    (a d : List Nat) (perm : p.Perm (a++d)) (stable : Stable r a) :
    ∃ b t : List Nat, p.Perm (b++t) ∧ Stable r b ∧ a.length ≤ b.length ∧
      ∀ u ∈ t, ∃ z ∈ b, r u z = true := by
  generalize len : d.length = n
  induction n using Nat.strongRecOn generalizing a d with
  | ind n ih =>
    by_cases h : ∃ u ∈ d, ∀ z ∈ a, r u z = false
    · obtain ⟨u,hu,away⟩ := h
      have move (l : List Nat) : (l++u::d.erase u).Perm (u::(l++d.erase u)) := by
        induction l with
        | nil => exact .refl _
        | cons x xs step => exact (step.cons x).trans (.swap _ _ _)
      have perm' := perm.trans (((List.perm_cons_erase hu).append_left a).trans (move a))
      have st : Stable r (u::a) := by
        intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hx1 <;>
          rcases List.mem_cons.mp hy with rfl | hy1
        · exact q.loopless _
        · exact away _ hy1
        · rw [q.sym]; exact away _ hx1
        · exact stable _ hx1 _ hy1
      have lt := List.length_erase_of_mem hu
      have pos := List.length_pos_of_mem hu
      obtain ⟨b,t,per,hb,le,dom⟩ := ih _ (by omega : (d.erase u).length < n)
        (u::a) (d.erase u) perm' st rfl
      exact ⟨b,t,per,hb,by simp at le; omega,dom⟩
    refine ⟨a,d,perm,stable,Nat.le_refl _,?_⟩
    intro u hu
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨u,hu,?_⟩
    intro z hz
    cases e : r u z with
    | false => rfl
    | true => exact False.elim (no ⟨z,hz,e⟩)

theorem cut {r : Relation} {p : List Nat} (q : QuotientData r p []) (hne : p ≠ []) :
    ∃ a d : List Nat, p.Perm (a++d) ∧ Stable r a ∧
      (∀ u ∈ d, ∃ z ∈ a, r u z = true) ∧
      arcs r p p = arcs r d a + arcs r d p ∧ arcs r d p ≤ a.length*d.length := by
  obtain ⟨z,hz,hmax⟩ := apex (fun x => (p.filter (r x)).length) p hne
  have st : Stable r (p.filter (r z)) := by
    intro x hx y hy
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨hy,ey⟩ := List.mem_filter.mp hy
    exact q.triangles z (by simp [hz]) x hx y hy ex ey
  obtain ⟨a,d,perm,ha,le,dom⟩ := extendStable q _ _ (splitFilter (r z) p) st
  have part (t : List Nat) : arcs r p t = arcs r a t + arcs r d t :=
    (arcsPerm r perm t).trans (arcsAppend _ _ _ _)
  refine ⟨a,d,perm,ha,dom,?_,?_⟩
  · rw [part p,arcs_swap q.sym a p,part a,stableZero ha,Nat.zero_add]
  · apply arcs_le
    intro u hu
    exact Nat.le_trans (hmax _ (perm.symm.subset (List.mem_append.mpr (.inr hu)))) le

theorem neighborSum {r : Relation} {p a : List Nat} {u v : Nat}
    (q : QuotientData r p []) (sub : a ⊆ p) (hu : u ∈ p) (hv : v ∈ p) (e : r u v = true) :
    (a.filter (r u)).length + (a.filter (r v)).length ≤ a.length := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ p := sub (by simp)
    have rest := ih (fun _ hy => sub (List.mem_cons_of_mem _ hy))
    cases h : r u x <;> cases k : r v x <;> simp [h,k] <;> try omega
    rw [q.sym] at h k
    have := q.triangles x (by simp [hx]) u hu v hv h k
    simp [e] at this

theorem badEdge {r : Relation} {d : List Nat} (h : ¬ Stable r d)
    (loop : ∀ i, r i i = false) : ∃ u v t, d.Perm (u::v::t) ∧ r u v = true := by
  apply Classical.byContradiction
  intro no
  apply h
  intro u hu v hv
  cases e : r u v with
  | false => rfl
  | true =>
    have ne : v ≠ u := fun eq => by subst v; simp [loop] at e
    have mem := (List.mem_erase_of_ne ne).mpr hv
    exact False.elim (no ⟨u,v,_,(List.perm_cons_erase hu).trans
      ((List.perm_cons_erase mem).cons u),e⟩)

theorem sparseRest {r : Relation} {p a t : List Nat} {u v : Nat}
    (q : QuotientData r p []) (sub : a ⊆ p) (st : t ⊆ p) (hu : u ∈ p) (hv : v ∈ p)
    (e : r u v = true)
    (hitU : ∃ x ∈ a, r u x = true) (hitV : ∃ x ∈ a, r v x = true) :
    arcs r t a + arcs r t [u,v] ≤ a.length*t.length := by
  induction t with
  | nil => simp [arcs]
  | cons z zs ih =>
    have hz : z ∈ p := st (by simp)
    have rest := ih (fun _ hy => st (List.mem_cons_of_mem _ hy))
    have less (w : Nat) (hw : w ∈ p) (hit : ∃ x ∈ a, r w x = true) (zw : r z w = true) :
        (a.filter (r z)).length < a.length := by
      obtain ⟨x,hx,wx⟩ := hit
      apply List.length_filter_lt_length_iff_exists.mpr
      refine ⟨x,hx,?_⟩
      rw [q.sym] at zw
      simp [q.triangles w (by simp [hw]) z hz x (sub hx) zw wx]
    have lim := List.length_filter_le (r z) a
    have both := q.triangles z (by simp [hz]) u hu v hv
    rw [arcs,arcs,List.length_cons,Nat.mul_succ]
    cases zu : r z u <;> cases zv : r z v <;> simp only [List.filter_cons,zu,zv] <;> simp
    · omega
    · have := less _ hv hitV zv; omega
    · have := less _ hu hitU zu; omega
    · have := both zu zv; simp [e] at this

theorem internalCost {r : Relation} {p a d : List Nat} (q : QuotientData r p [])
    (perm : p.Perm (a++d)) (dom : ∀ u ∈ d, ∃ z ∈ a, r u z = true)
    (total : arcs r p p = arcs r d a + arcs r d p) (cap : arcs r d p ≤ a.length*d.length)
    (bad : ¬ Stable r d) : arcs r p p + 2*a.length ≤ 2*(a.length*d.length)+2 := by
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
  rw [len,Nat.mul_succ,Nat.mul_succ] at cap ⊢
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
    omega
  · obtain ⟨w,z,rest,pr',f⟩ := badEdge ht q.loopless
    have second := neighborSum q sa (st (pr'.symm.subset (by simp)))
      (st (pr'.symm.subset (by simp))) f
    have restCap : arcs r rest a ≤ a.length*rest.length := arcs_le fun _ _ =>
      List.length_filter_le _ _
    have lt := pr'.length_eq
    simp only [List.length_cons] at lt
    rw [arcsPerm r pr' a,arcs,arcs] at total
    rw [lt,Nat.mul_succ,Nat.mul_succ] at cap ⊢
    omega

theorem internalLimit : ∀ a d : Fin 13,
    9 ≤ a.val+d.val → a.val+d.val ≤ 12 →
    2*(a.val*d.val)+2+32 < 8*(a.val+d.val)+2*a.val := by decide +kernel

theorem denseBipartite {r : Relation} {p : List Nat} (q : QuotientData r p [])
    (lo : 9 ≤ p.length) (hi : p.length ≤ 12) (dense : 8*p.length ≤ arcs r p p + 32) :
    ∃ a d : List Nat, p.Perm (a++d) ∧ Stable r a ∧ Stable r d ∧
      arcs r p p = 2*arcs r a d := by
  obtain ⟨a,d,perm,sa,dom,total,cap⟩ := cut q (by intro h; simp [h] at lo)
  have size := perm.length_eq
  rw [List.length_append] at size
  have sd : Stable r d := by
    apply Classical.byContradiction
    intro bad
    have high := internalCost q perm dom total cap bad
    have lim := internalLimit ⟨a.length,by omega⟩ ⟨d.length,by omega⟩
      (by simp; omega) (by simp; omega)
    simp only at lim
    omega
  refine ⟨a,d,perm,sa,sd,?_⟩
  rw [total,arcs_swap q.sym d p,arcsPerm r perm,arcsAppend,stableZero sd,
    arcs_swap q.sym d a]
  omega

#print axioms denseBipartite

end GirthFourteen
