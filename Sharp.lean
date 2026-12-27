import Arrays
import Strict
import Near

namespace GirthFourteen

def Resolved (hs : List Cell) :=
  ((hs.map Prod.fst).Nodup ∨ PairedRows hs) ∧
  ((hs.map Prod.snd).Nodup ∨ PairedRows (hs.map Prod.swap))

theorem resolve {r x y : Labels} {xs ys : List Nat} (grid : Grid r x y xs ys)
    (dx : xs.Nodup) (dy : ys.Nodup) (lx : xs.length = 6) (ly : ys.length = 6)
    (dense : 32 ≤ arcs r xs ys) : Resolved (missing r xs ys) := by
  have count := missing_count r xs ys
  rw [lx,ly] at count
  have cover : Covers r xs ys (missing r xs ys) :=
    fun _ hx _ hy e => missing_mem.mpr ⟨hx,hy,e⟩
  have a := exclusions grid
  have b := exclusions (transposeGrid grid)
  constructor
  · by_cases h : ((missing r xs ys).map Prod.fst).Nodup
    · exact .inl h
    · exact .inr (repeatedRow a.square a.two dx dy (by omega) (by omega) cover (by omega) h)
  · by_cases h : ((missing r xs ys).map Prod.snd).Nodup
    · exact .inl h
    right
    apply repeatedRow b.square b.two dy dx (by omega) (by omega)
    · intro v hv u hu e
      exact List.mem_map.mpr ⟨(u,v),cover u hu v hv e,rfl⟩
    · rw [List.length_map]; omega
    · simpa [List.map_map,Function.comp_def] using h

def ExtremalCut (r : Relation) (p : List Nat) : Prop :=
  ∃ a d : List Nat, p.Perm (a++d) ∧ Stable r a ∧ Stable r d ∧
    Shape a.length d.length (missing r a d) ∧
    (a.length = 6 → d.length = 6 → Resolved (missing r a d))

theorem labelledCut {r mark : Relation} {p a d : List Nat}
    (hp : p.Nodup) (labels : Marked r mark p)
    (lo : 9 ≤ p.length) (hi : p.length ≤ 12) (dense : 8*p.length ≤ arcs r p p + 32)
    (perm : p.Perm (a++d)) (sa : Stable r a) (sd : Stable r d)
    (links : arcs r p p = 2*arcs r a d) (order : a.length ≤ d.length) :
    arcs r p p + 32 = 8*p.length ∧ ExtremalCut r p := by
  have size := perm.length_eq
  rw [List.length_append] at size
  have subA : a ⊆ p := fun _ h => perm.symm.subset (List.mem_append.mpr (.inl h))
  have subD : d ⊆ p := fun _ h => perm.symm.subset (List.mem_append.mpr (.inr h))
  have da := (perm.nodup hp).sublist (List.sublist_append_left a d)
  have dd := (perm.nodup hp).sublist (List.sublist_append_right a d)
  have grid : Grid r mark (Flipped mark) a d := by
    intro i u j v k w l z
    exact labels i (subA u) j (subA v) k (subD w) l (subD z)
  have arr := arrayBound grid da dd order (by omega) (by omega)
  refine ⟨by omega,a,d,perm,sa,sd,arr.2 (by omega),?_⟩
  intro lx ly
  exact resolve grid da dd lx ly (by omega)

theorem sharpQuotient {r mark : Relation} {p b : List Nat} {m : Nat}
    (q : QuotientData r p b) (sz : 2*(p.length+b.length)+b.length ≤ 2*m)
    (hp : p.Nodup) (tri : TriangleMarks r mark p b) (labels : Marked r mark p)
    (lo : 9 ≤ m) (hi : m ≤ 12) :
    twiceLinks r p b + 32 ≤ 8*m ∧
    (8*m ≤ twiceLinks r p b + 32 → b = [] ∧ p.length = m ∧ ExtremalCut r p) := by
  by_cases dense : 8*m ≤ twiceLinks r p b + 32
  · obtain ⟨rfl,card⟩ := onlyPairs q sz tri lo hi dense
    simp only [twiceLinks,arcs,Nat.mul_zero,Nat.add_zero,← card] at dense ⊢
    obtain ⟨a,d,perm,sa,sd,e⟩ := denseBipartite q (by omega) (by omega) dense
    have result : arcs r p p + 32 = 8*p.length ∧ ExtremalCut r p := by
      rcases Nat.le_total a.length d.length with le | le
      · exact labelledCut hp labels (by omega) (by omega) dense perm sa sd e le
      · rw [arcs_swap q.sym a d] at e
        exact labelledCut hp labels (by omega) (by omega) dense
          (perm.trans List.perm_append_comm) sd sa e le
    exact ⟨Nat.le_of_eq result.1,fun _ => ⟨True.intro,True.intro,result.2⟩⟩
  · exact ⟨by omega,fun e => False.elim (dense e)⟩

#print axioms sharpQuotient

end GirthFourteen
