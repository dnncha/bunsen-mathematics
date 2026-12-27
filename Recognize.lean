import Frame
import Equality

namespace GirthFourteen

def RichPairs (r m : Relation) (p : List Nat) :=
  ∀ x ∈ p, ∀ v, ∃ y ∈ p, ∃ z ∈ p, y ≠ z ∧ r x y = true ∧ r x z = true ∧
    m x y = v ∧ m x z = v

def Law (r m : Relation) (p : List Nat) :=
  ∀ i ∈ p, ∀ j ∈ p, ∀ k ∈ p, ∀ l ∈ p, i ≠ j → k ≠ l →
    r i k = true → r i l = true → r j k = true → r j l = true →
    changes (m i k != m i l) (m j k != m j l)
      (m k i != m k j) (m l i != m l j) = true

theorem hasCore {r m : Relation} {p rs cs : List Nat} (law : Law r m p)
    (fr : Frame r rs cs) (perm : p.Perm (rs++cs)) : ∃ f, Core r m rs cs f := by
  obtain ⟨t,sub,nd,sz,full⟩ := fr.full
  obtain ⟨f,h,_⟩ := indexFront (a := []) (b := t) (by simp) (by simp) nd
  refine ⟨f,fun i hi => sub (h.1 i (by omega)),?_,?_,?_⟩
  · intro i hi j hj
    exact h.2 _ (by omega) _ (by omega)
  · intro i hi
    exact full _ (h.1 i (by omega))
  · intro i hi j hj k hk l hl
    exact law i (perm.symm.subset (List.mem_append.mpr (.inl hi)))
      j (perm.symm.subset (List.mem_append.mpr (.inl hj)))
      k (perm.symm.subset (List.mem_append.mpr (.inr hk)))
      l (perm.symm.subset (List.mem_append.mpr (.inr hl)))

theorem richFrame {r m : Relation} {p rs cs : List Nat} (sym : ∀ i j, r i j = r j i)
    (law : Law r m p) (fr : Frame r rs cs) (perm : p.Perm (rs++cs)) : RichPairs r m p := by
  obtain ⟨f,h⟩ := hasCore law fr perm
  have a := h.richRows fr.cols fr.width fr.degree
  have b := h.richCols sym fr.cols fr.width
  intro i hi v
  rcases List.mem_append.mp (perm.subset hi) with l | w
  · obtain ⟨y,hy,z,hz,t⟩ := a i l v
    exact ⟨y,perm.symm.subset (List.mem_append.mpr (.inr hy)),z,
      perm.symm.subset (List.mem_append.mpr (.inr hz)),t⟩
  · obtain ⟨y,hy,z,hz,t⟩ := b i w v
    exact ⟨y,perm.symm.subset (List.mem_append.mpr (.inl hy)),z,
      perm.symm.subset (List.mem_append.mpr (.inl hz)),t⟩

namespace Packing

variable {g : Graph} {n : Nat} {s : List Nat} {c : Nat → Nat} {p : List Nat}
  (F : Packing g n s c p [])

theorem law : Law F.edge F.mark p := by
  intro i hi j hj k hk l hl ij kl ik il jk jl
  have rule := F.switches hi hj hk hl ij kl ik il jk jl
  have small : ∀ a b c d e f g h : Bool,
      2 ≤ (if a=b then 0 else 1) + (if c=d then 0 else 1) +
        (if e=f then 0 else 1) + (if g=h then 0 else 1) →
      changes (a != b) (c != d) (e != f) (g != h) = true := by decide +kernel
  exact small _ _ _ _ _ _ _ _ rule

theorem anchorEq {x u j : Nat} (hx : x ∈ s) (hu : c x = u) (hp : u ∈ p)
    (e : F.edge u j = true) (lab : F.mark u j = (x != u)) : F.anchor (F.tip u j) = x := by
  have sel := F.selected _ (F.tips e).1.1
  have rt : c (F.anchor (F.tip u j)) = u := (F.tips e).2.1
  have center := (F.sets.centers u).mp (List.mem_append.mpr (.inl hp))
  by_cases eq : x = u
  · rw [mark,eq] at lab
    rw [eq]
    by_cases ne : F.anchor (F.tip u j) = u
    · exact ne
    · have falseEq := (bne_iff_ne.mpr ne).symm.trans lab
      simp at falseEq
  · have ne : F.anchor (F.tip u j) ≠ u := bne_iff_ne.mp (lab.trans (bne_iff_ne.mpr eq))
    exact shortList (by simp [fiber,sel,rt]) (by simp [fiber,hx,hu])
      (by simp [fiber,center]) (F.sets.pair _ hp) ne eq

theorem high (h : F.Exhausts) (rich : RichPairs F.edge F.mark p) {x : Nat} (hx : x ∈ s) :
    3 ≤ (g x).length := by
  have vx := List.mem_range.mp (F.dom.2.1 hx)
  obtain ⟨t,adj,ht⟩ := F.dom.2.2 _ vx
  have hp : c x ∈ p := by simpa [root,F.fixed x hx] using F.valid x vx
  obtain ⟨y,_,z,_,ne,ey,ez,ly,lz⟩ := rich _ hp (x != c x)
  have anchor (j : Nat) (e : F.edge (c x) j = true) (l : F.mark (c x) j = (x != c x)) :
      F.tip (c x) j ∈ g x ∧ F.tip (c x) j ≠ t := by
    have link := (F.tips e).1
    have off := F.offSet h link
    have edge := F.attach _ link.1 off
    rw [F.anchorEq hx rfl hp e l] at edge
    exact ⟨((F.simple _ link.1).2 _ edge).2.2,fun eq => off (eq.symm ▸ ht)⟩
  obtain ⟨a,u⟩ := anchor y ey ly
  obtain ⟨b,v⟩ := anchor z ez lz
  have diff : F.tip (c x) y ≠ F.tip (c x) z := by
    intro eq
    have l := (F.tips ey).1
    rw [eq] at l
    have same := F.exclusive h l (F.tips ez).1
    exact ne ((F.tips ey).2.2.symm.trans ((congrArg F.root same).trans (F.tips ez).2.2))
  have count := twoMem ((List.mem_erase_of_ne u).mpr a) ((List.mem_erase_of_ne v).mpr b) diff
  rw [List.length_erase_of_mem adj] at count
  omega

end Packing
end GirthFourteen
