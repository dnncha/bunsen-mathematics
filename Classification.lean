import Structure
import Tokens
import Moves
import Normalize

namespace GirthFourteen

theorem certifiedMove {A : Nat} (ha : A ∈ bases) {b : Board} (hb : b ∈ trials A) :
    ∃ u, verifies b u = true := by
  simp [bases] at ha
  rcases ha with rfl | rfl | rfl
  · exact movesCover covers48 hb
  · exact movesCover covers80 hb
  · exact movesCover covers96 hb

def Presented (r m : Relation) (p : List Nat) (b : Board) :=
  ∃ rs cs, p.Perm (rs++cs) ∧ Stable r rs ∧ Stable r cs ∧ Chart r m rs cs b

theorem reduceFrame {r m : Relation} {p rs cs : List Nat} (law : Law r m p)
    (fr : Frame r rs cs) (perm : p.Perm (rs++cs)) (sr : Stable r rs) (sc : Stable r cs) :
    ∃ v, (v = true → p.length = 10 ∨ p.length = 12) ∧ Presented r m p (standard p.length v) := by
  obtain ⟨f,h⟩ := hasCore law fr perm
  obtain ⟨A,ha,b,hb,ch⟩ := h.normalize tokenChecked fr
  obtain ⟨u,hu⟩ := certifiedMove ha hb
  obtain ⟨size,v,chart⟩ := canonical ch hu
  have eq : b.size = p.length := by rw [size,perm.length_eq,List.length_append]
  rw [eq] at v chart
  exact ⟨_,v,rs,cs,perm,sr,sc,chart⟩

def Form (g : Graph) (n k : Nat) (v : Bool) :=
  ∃ s c p, ∃ F : Packing g n s c p [], F.Exhausts ∧ Presented F.edge F.mark p (standard k v)

theorem classify {g : Graph} {n k : Nat} (h : Eligible g n (2*k))
    (lo : 9 ≤ k) (hi : k ≤ 12) (eq : n+32 = 10*k) :
    ∃ v, (v = true → k = 10 ∨ k = 12) ∧ Form g n k v := by
  obtain ⟨s,dom,budget⟩ := h.total
  obtain ⟨_,_,_,c,p,F,len,⟨a,d,perm,sa,sd,shape,_⟩,full,_⟩ :=
    structureAtMaximum h lo hi eq s dom budget
  have nd : p.Nodup := by simpa using F.sets.unique
  have da := (perm.nodup nd).sublist (List.sublist_append_left a d)
  have dd := (perm.nodup nd).sublist (List.sublist_append_right a d)
  have result : ∃ v, (v = true → p.length = 10 ∨ p.length = 12) ∧
      Presented F.edge F.mark p (standard p.length v) := by
    rcases frameOfShape F.edge_sym da dd shape with fr | fr
    · exact reduceFrame F.law fr perm sa sd
    · exact reduceFrame F.law fr (perm.trans List.perm_append_comm) sd sa
  rw [len] at result
  obtain ⟨v,hv,pr⟩ := result
  exact ⟨v,hv,s,c,p,F,full,pr⟩

#print axioms classify

end GirthFourteen
