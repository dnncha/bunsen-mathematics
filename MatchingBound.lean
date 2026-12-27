import Classification
import Bijection

namespace GirthFourteen
namespace Matched

variable {D E : Matched} {k n : Nat}

theorem Qualifies.labels (h : D.Qualifies) : Marked D.edge D.mark D.pairs := by
  intro i hi j hj l hl z hz ij lz il iz jl jz
  have check : ∀ a b c d e f g h : Bool,
      changes (a != b) (c != d) (e != f) (g != h) = true →
      2 ≤ gap a b + gap c d + gap e f + gap g h := by decide +kernel
  exact check _ _ _ _ _ _ _ _ (h.rectangle i hi j hj l hl z hz ij lz il iz jl jz)

theorem bound (h : D.Qualifies) (card : D.pairs.length = k) (lo : 9 ≤ k) (hi : k ≤ 12) :
    D.twiceSize + 32 ≤ 10*k ∧ (D.twiceSize + 32 = 10*k → ExtremalCut D.edge D.pairs) := by
  have tri : TriangleMarks D.edge D.mark D.pairs [] := by simp [TriangleMarks]
  have t := sharpQuotient h.triangleFree (by simp [card]) h.unique tri h.labels lo hi
  simp only [twiceLinks,arcs,Nat.mul_zero,Nat.add_zero] at t
  rw [h.sizeEq]
  exact ⟨by omega,fun eq => (t.2 (by omega)).2.2⟩

theorem normal (d : D.Optimal k) (lo : 9 ≤ k) (hi : k ≤ 12) :
    ∃ v, (v = true → k = 10 ∨ k = 12) ∧ Presented D.edge D.mark D.pairs (standard k v) := by
  obtain ⟨h,card,sz⟩ := d
  obtain ⟨x,y,p,sx,sy,shape,_⟩ := (bound h card lo hi).2 sz
  have dx := (p.nodup h.unique).sublist (List.sublist_append_left x y)
  have dy := (p.nodup h.unique).sublist (List.sublist_append_right x y)
  rw [← card]
  rcases frameOfShape h.toSimplePairs.symm dx dy shape with fr | fr
  · exact reduceFrame h.rectangle fr p sx sy
  · exact reduceFrame h.rectangle fr (p.trans List.perm_append_comm) sy sx

theorem isoOfNormal {v : Bool} (one : D.Optimal k) (two : E.Optimal k)
    (a : Presented D.edge D.mark D.pairs (standard k v))
    (b : Presented E.edge E.mark E.pairs (standard k v)) : D.Iso E := by
  obtain ⟨_,_,p,sx,sy,c⟩ := a
  obtain ⟨_,_,q,_,_,d⟩ := b
  obtain ⟨f,s,r⟩ := relabel one.1.unique one.1.toSimplePairs.symm two.1.toSimplePairs.symm
    p q sx sy c d (standardDistinct k v)
  have l := one.2.2
  have h := two.2.2
  exact signedIso one.1 two.1 (by omega) r

theorem limitClasses (lo : 9 ≤ k) (hi : k ≤ 12) (D E H : Matched)
    (d : D.Optimal k) (e : E.Optimal k) (h : H.Optimal k) :
    D.Iso E ∨ ((k = 10 ∨ k = 12) ∧ (D.Iso H ∨ H.Iso E)) := by
  obtain ⟨x,hx,a⟩ := normal d lo hi
  obtain ⟨y,hy,b⟩ := normal e lo hi
  obtain ⟨z,_,c⟩ := normal h lo hi
  by_cases eq : x = y
  · subst y; exact .inl (isoOfNormal d e a b)
  have tr : x = true ∨ y = true := (show ∀ x y : Bool, x ≠ y → x = true ∨ y = true by decide) x y eq
  have pick : x = z ∨ y = z :=
    (show ∀ x y z : Bool, x ≠ y → x = z ∨ y = z by decide) x y z eq
  refine .inr ⟨tr.elim hx hy,?_⟩
  rcases pick with rfl | rfl
  · exact .inl (isoOfNormal d h a c)
  · exact .inr (isoOfNormal h e c b)

theorem project (lo : 9 ≤ k) (hi : k ≤ 12) (eq : n+32 = 10*k)
    (g : Graph) (h : Eligible g n (2*k)) :
    ∃ D : Matched, D.Optimal k ∧ Projects g n k D := by
  obtain ⟨s,dom,budget⟩ := h.total
  obtain ⟨size,_,_,c,p,F,card,⟨a,d,perm,sa,sd,shape,_⟩,full,_⟩ :=
    structureAtMaximum h lo hi eq s dom budget
  have nd : p.Nodup := by simpa using F.sets.unique
  have da := (perm.nodup nd).sublist (List.sublist_append_left a d)
  have dd := (perm.nodup nd).sublist (List.sublist_append_right a d)
  have rich : RichPairs F.edge F.mark p := by
    rcases frameOfShape F.edge_sym da dd shape with fr | fr
    · exact richFrame F.edge_sym F.law fr perm
    · exact richFrame F.edge_sym F.law fr (perm.trans List.perm_append_comm)
  have ok := F.compress h.connected rich perm sa sd
  have order := F.compressSize full (by omega) ok
  exact ⟨_,⟨ok,card,by rw [order,eq]⟩,s,c,p,F,full,size,card,ok,Iso.refl _⟩

#print axioms bound
#print axioms project

end Matched
end GirthFourteen
