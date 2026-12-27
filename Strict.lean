import Bounds
import Quotient

namespace GirthFourteen

def Marked (r mark : Relation) (p : List Nat) : Prop :=
  ∀ u ∈ p, ∀ v ∈ p, ∀ w ∈ p, ∀ z ∈ p, u ≠ v → w ≠ z →
    r u w = true → r u z = true → r v w = true → r v z = true →
    2 ≤ gap (mark u w) (mark u z) + gap (mark v w) (mark v z) +
      gap (mark w u) (mark w v) + gap (mark z u) (mark z v)

theorem pickFive {xs p : List Nat} (hs : xs.Sublist p) (h : 5 ≤ xs.length)
    (hp : p.Nodup) : ∃ f : Fin 5 → Nat,
    (∀ i, f i ∈ xs) ∧ (∀ i j, i < j → f i ≠ f j) := by
  let f := fun i : Fin 5 => xs[i.val]'(by omega)
  refine ⟨f, fun i => List.getElem_mem _, ?_⟩
  intro i j ij
  exact List.pairwise_iff_getElem.mp (hp.sublist hs) i.val j.val
    (by omega) (by omega) ij

theorem strictLinks {r mark : Relation} {p b : List Nat} {m e : Nat}
    (q : QuotientData r p b) (sz : 2*(p.length+b.length)+b.length ≤ 2*m)
    (links : 2*e = twiceLinks r p b) (hp : p.Nodup) (labels : Marked r mark p)
    (hm : 10 ≤ m) : e < m*m/4 := by
  have ub := linkBound q sz links
  by_cases eq : e = m*m/4
  · rw [eq] at links
    obtain ⟨_, a,d,ha,hd,card,left,right,adj⟩ :=
      equalityPartition q sz links (by omega)
    obtain ⟨f,hf,fi⟩ := pickFive ha (by omega) hp
    obtain ⟨g,hg,gi⟩ := pickFive hd (by omega) hp
    apply False.elim
    apply noK55 (fun i j => mark (f i) (g j)) (fun i j => mark (g j) (f i))
    intro i j k l ij kl
    exact labels _ (ha.subset (hf i)) _ (ha.subset (hf j))
      _ (hd.subset (hg k)) _ (hd.subset (hg l)) (fi _ _ ij) (gi _ _ kl)
      (adj _ (hf i) _ (hg k)) (adj _ (hf i) _ (hg l))
      (adj _ (hf j) _ (hg k)) (adj _ (hf j) _ (hg l))
  · omega

#print axioms linkBound
#print axioms equalityPartition
#print axioms strictLinks

end GirthFourteen
