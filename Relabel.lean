import Chart

namespace GirthFourteen

structure Relabel (r m t d : Relation) (p q : List Nat) (f : Nat → Nat) (s : Nat → Bool) : Prop where
  perm : (p.map f).Perm q
  link : ∀ i ∈ p, ∀ j ∈ p, r i j = true → t (f i) (f j) = true ∧
    d (f i) (f j) = (m i j != s i)

theorem joined {rs cs : List Nat} (nd : (rs++cs).Nodup) {α : Type} (x y : Nat → α) :
    ∃ f : Nat → α, (∀ i ∈ rs, f i = x i) ∧ (∀ j ∈ cs, f j = y j) := by
  refine ⟨fun i => if i ∈ rs then x i else y i,fun i hi => if_pos hi,?_⟩
  exact fun j hj => if_neg (fun h => (List.pairwise_append.mp nd).2.2 j h j hj rfl)

theorem crossMatch {r m t d : Relation} {rs cs as' bs : List Nat} {b : Board}
    (a : Chart r m rs cs b) (c : Chart t d as' bs b) (nd : b.cols.Nodup) :
    ∃ (x y : Nat → Nat) (u v : Nat → Bool),
      (rs.map x).Perm as' ∧ (cs.map y).Perm bs ∧
      ∀ i ∈ rs, ∀ j ∈ cs, r i j = true → t (x i) (y j) = true ∧
        d (x i) (y j) = (m i j != u i) ∧ d (y j) (x i) = (m j i != v j) := by
  obtain ⟨w,z,e,h,pw,pz,one⟩ := a
  obtain ⟨k,l,s,v,pk,pl,two⟩ := c
  obtain ⟨x,px,rx,_⟩ := inverseOn pk (List.nodup_range _)
  obtain ⟨y,py,ry,_⟩ := inverseOn pl nd
  have pm : (rs.map (x ∘ w)).Perm as' := by simpa only [List.map_map] using (pw.map x).trans px
  have pn : (cs.map (y ∘ z)).Perm bs := by simpa only [List.map_map] using (pz.map y).trans py
  refine ⟨_,_,fun i => e i != s (x (w i)),fun j => h j != v (y (z j)),pm,pn,?_⟩
  intro i hi j hj edge
  have L := two _ (pm.subset (List.mem_map.mpr ⟨i,hi,rfl⟩)) _
    (pn.subset (List.mem_map.mpr ⟨j,hj,rfl⟩))
  simp only [Function.comp_apply] at L ⊢
  rw [rx _ (pw.subset (List.mem_map.mpr ⟨i,hi,rfl⟩)),
      ry _ (pz.subset (List.mem_map.mpr ⟨j,hj,rfl⟩)),← one i hi j hj] at L
  have undo : ∀ a b c e : Bool, (a != b) = (c != e) → a = (c != (e != b)) := by decide
  cases eq : t (x (w i)) (y (z j)) <;> simp only [raw,eq,edge,turn] at L
  · contradiction
  · simp at L
    exact ⟨rfl,undo _ _ _ _ L.1,undo _ _ _ _ L.2⟩

theorem standardDistinct (k : Nat) (v : Bool) : (standard k v).cols.Nodup := by
  unfold standard
  split <;> cases v <;> decide

theorem relabel {r m t d : Relation} {p q rs cs as' bs : List Nat} {b : Board}
    (nd : p.Nodup) (sym : ∀ i j, r i j = r j i) (sym' : ∀ i j, t i j = t j i)
    (pa : p.Perm (rs++cs)) (pb : q.Perm (as'++bs)) (sr : Stable r rs) (sc : Stable r cs)
    (a : Chart r m rs cs b) (c : Chart t d as' bs b) (cols : b.cols.Nodup) :
    ∃ f s, Relabel r m t d p q f s := by
  obtain ⟨x,y,u,v,px,py,match'⟩ := crossMatch a c cols
  obtain ⟨f,fx,fy⟩ := joined (pa.nodup nd) x y
  obtain ⟨s,su,sv⟩ := joined (pa.nodup nd) u v
  refine ⟨f,s,⟨?_,?_⟩⟩
  · apply (pa.map f).trans
    rw [List.map_append,List.map_inj_left.mpr fx,List.map_inj_left.mpr fy]
    exact (px.append py).trans pb.symm
  intro i hi j hj e
  rcases List.mem_append.mp (pa.subset hi) with l | l <;>
    rcases List.mem_append.mp (pa.subset hj) with h | h
  · simp [sr i l j h] at e
  · rw [fx i l,fy j h,su i l]
    have z := match' i l j h e
    exact ⟨z.1,z.2.1⟩
  · rw [fy i l,fx j h,sv i l,sym']
    have z := match' j h i l ((sym _ _).trans e)
    exact ⟨z.1,z.2.2⟩
  · simp [sc i l j h] at e

end GirthFourteen
