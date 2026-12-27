import Signed

namespace GirthFourteen

theorem Isomorphic.trans {g h k : Graph} {n : Nat} (a : Isomorphic g h n)
    (b : Isomorphic h k n) : Isomorphic g k n := by
  obtain ⟨f,p,e⟩ := a
  obtain ⟨u,q,d⟩ := b
  refine ⟨u ∘ f,by simpa only [List.map_map] using (p.map u).trans q,?_⟩
  intro i hi
  have v := List.mem_range.mp (p.subset (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  simpa only [List.map_map] using ((e _ hi).map u).trans (d _ v)

theorem Isomorphic.symm {g h : Graph} {n : Nat} (a : Isomorphic g h n)
    (simple : Simple g n) : Isomorphic h g n := by
  obtain ⟨f,p,e⟩ := a
  obtain ⟨u,q,right,left⟩ := inverseOn p (List.nodup_range n)
  refine ⟨u,q,?_⟩
  intro i hi
  have v := List.mem_range.mp (q.subset (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  have b := (e _ v).symm.map u
  rw [right _ (List.mem_range.mpr hi),List.map_map] at b
  have eq : (g (u i)).map (u ∘ f) = (g (u i)).map id :=
    List.map_inj_left.mpr (fun x hx => left x (List.mem_range.mpr ((simple _ v).2 x hx).1))
  simpa only [eq,List.map_id] using b

namespace Matched
variable {D E H : Matched}

theorem Iso.refl (D : Matched) : D.Iso D := by
  exact ⟨id,fun _ => false,by simp,by simp⟩

theorem Iso.trans (one : D.Iso E) (two : E.Iso H) : D.Iso H := by
  obtain ⟨f,s,p,a⟩ := one
  obtain ⟨g,t,q,b⟩ := two
  refine ⟨g ∘ f,fun i => s i != t (f i),by simpa only [List.map_map] using (p.map g).trans q,?_⟩
  intro i hi j hj x y
  have assoc : ∀ a b c : Bool, (a != (b != c)) = ((a != b) != c) := by decide
  rw [a i hi j hj,assoc,assoc]
  exact b _ (p.subset (List.mem_map.mpr ⟨i,hi,rfl⟩)) _
    (p.subset (List.mem_map.mpr ⟨j,hj,rfl⟩)) _ _

theorem Iso.symm (one : D.Iso E) (nd : E.pairs.Nodup) : E.Iso D := by
  obtain ⟨f,s,p,a⟩ := one
  obtain ⟨u,q,right,_⟩ := inverseOn p nd
  refine ⟨u,s ∘ u,q,?_⟩
  intro i hi j hj x y
  have undo : ∀ a b : Bool, ((a != b) != b) = a := by decide
  simp only [Function.comp_apply]
  rw [a _ (q.subset (List.mem_map.mpr ⟨i,hi,rfl⟩)) _
    (q.subset (List.mem_map.mpr ⟨j,hj,rfl⟩)),undo,undo,right _ hi,right _ hj]

def Optimal (D : Matched) (k : Nat) :=
  D.Qualifies ∧ D.pairs.length = k ∧ D.twiceSize + 32 = 10*k

def Projects (g : Graph) (n k : Nat) (D : Matched) :=
  ∃ s c p, ∃ F : Packing g n s c p [], F.Exhausts ∧ s.length = 2*k ∧ p.length = k ∧
    (suppress F.edge F.mark p).Qualifies ∧ D.Iso (suppress F.edge F.mark p)

theorem Projects.change {g : Graph} {n k : Nat} (a : Projects g n k E) (iso : D.Iso E) :
    Projects g n k D := by
  obtain ⟨s,c,p,F,h,sz,card,ok,rep⟩ := a
  exact ⟨s,c,p,F,h,sz,card,ok,iso.trans rep⟩

theorem Projects.lift {g h : Graph} {n k : Nat} (a : Projects g n k D) (b : Projects h n k E)
    (iso : D.Iso E) : Isomorphic g h n := by
  obtain ⟨_,_,p,F,full,_,_,one,rep⟩ := a
  obtain ⟨_,_,q,G,all,_,_,two,rep'⟩ := b
  obtain ⟨f,v,r⟩ := isoLabel one two (((rep.symm one.unique).trans iso).trans rep')
  refine Packing.liftRelabel full all (f := f) (v := v) ⟨r.perm,?_⟩
  intro i hi j hj e
  have left : (suppress F.edge F.mark p).edge i j = true := by rw [suppressEdge]; exact e
  obtain ⟨right,m⟩ := r.link _ hi _ hj left
  rw [suppressEdge] at right
  rw [suppressMarks e,suppressMarks right] at m
  exact ⟨right,m⟩

end Matched
end GirthFourteen
