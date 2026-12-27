import Suppression

namespace GirthFourteen

theorem suppressSimple {r m : Relation} {p : List Nat} (q : QuotientData r p []) (nd : p.Nodup) :
    (suppress r m p).SimplePairs := by
  refine ⟨nd,?_,?_,?_⟩
  · intro i j
    simp only [suppress]
    split <;> simp
  · intro i; simp [suppress,q.loopless]
  · intro i j x y e
    simp only [suppress] at e ⊢
    rw [q.sym j i]
    split at e <;> simp_all

theorem suppressEdge {r m : Relation} {p : List Nat} : (suppress r m p).edge = r := by
  funext i j
  cases h : r i j <;> simp [Matched.edge,suppress,h]

theorem suppressMarks {r m : Relation} {p : List Nat} {i j : Nat} (e : r i j = true) :
    (suppress r m p).mark i j = m i j := by simp [Matched.mark,suppress,e]

namespace Packing

variable {g : Graph} {n : Nat} {s : List Nat} {c : Nat → Nat} {p : List Nat}
  (F : Packing g n s c p [])

theorem sameColor (conn : Connected g n) (f : Nat → Bool)
    (same : ∀ i ∈ p, ∀ j ∈ p, F.edge i j = true → f i = f j) :
    ∀ i ∈ p, ∀ j ∈ p, f i = f j := by
  have reach {x y : Nat} (hx : x < n) (w : Reach g x y) :
      y < n ∧ f (F.root x) = f (F.root y) := by
    induction w with
    | start => exact ⟨hx,rfl⟩
    | @step a b _ e ih =>
      have vb := ((F.simple _ ih.1).2 _ e).1
      refine ⟨vb,ih.2.trans ?_⟩
      by_cases tree : F.Tree a b
      · apply congrArg f
        rcases tree.2.2 with eq | eq | ⟨sa,sb,eq⟩
        · have hb := F.selected a ih.1
          rw [eq] at hb
          rw [root,root,F.fixed b hb,eq]
        · have ha := F.selected b vb
          rw [eq] at ha
          rw [root,root,F.fixed a ha,eq]
        · rw [root,root,F.fixed a sa,F.fixed b sb,eq]
      · exact same _ (by simpa using F.valid _ ih.1) _ (by simpa using F.valid _ vb)
          (F.edge_iff.mpr ⟨a,b,⟨ih.1,e,tree⟩,rfl,rfl⟩)
  intro i hi j hj
  obtain ⟨si,ci⟩ := (F.sets.centers _).mp (List.mem_append.mpr (.inl hi))
  obtain ⟨sj,cj⟩ := (F.sets.centers _).mp (List.mem_append.mpr (.inl hj))
  have vi := List.mem_range.mp (F.dom.2.1 si)
  have vj := List.mem_range.mp (F.dom.2.1 sj)
  simpa only [root,F.fixed _ si,F.fixed _ sj,ci,cj] using (reach vi (conn i vi j vj)).2

theorem compress (conn : Connected g n) (rich : RichPairs F.edge F.mark p)
    {x y : List Nat} (perm : p.Perm (x++y)) (sx : Stable F.edge x) (sy : Stable F.edge y) :
    (suppress F.edge F.mark p).Qualifies := by
  obtain ⟨f,diff⟩ := colored perm sx sy
  refine ⟨suppressSimple F.quotient (by simpa using F.sets.unique),?_,?_,
    suppressionGirth F.quotient F.law f diff⟩
  · intro i hi b
    obtain ⟨j,hj,_,_,_,e,_,label,_⟩ := rich i hi b
    exact ⟨j,hj,F.mark j i,by simp [suppress,e,label]⟩
  · intro f same
    exact F.sameColor conn f (fun i hi j hj e => same i hi j hj (by simp [suppress,e]))

theorem compressSize (full : F.Exhausts) (card : s.length = 2*p.length)
    (qual : (suppress F.edge F.mark p).Qualifies) :
    (suppress F.edge F.mark p).twiceSize = n := by
  have sz := full.length_eq
  rw [List.length_range,List.length_append,F.countEnds,List.append_nil,card] at sz
  rw [qual.sizeEq,suppressEdge]
  exact sz.symm

end Packing
end GirthFourteen
