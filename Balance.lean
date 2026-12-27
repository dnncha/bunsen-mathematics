import Core
import Census

namespace GirthFourteen

theorem bne_self (a : Bool) : (a != a) = false := by cases a <;> decide

theorem baseCode (m : Relation) (f : Nat → Nat) (a : Nat) :
    code m f a a ∈ [0,16,32,48,64,80,96,112] := by
  have t : ∀ a b c : Bool, pack7 false false false false a b c ∈ [0,16,32,48,64,80,96,112] :=
    by decide
  unfold code
  rw [bne_self,bne_self,bne_self,bne_self]
  exact t _ _ _

theorem fivePick {cs : List Nat} (nd : cs.Nodup) (len : 5 ≤ cs.length)
    {a b : Nat} (ha : a ∈ cs) (hb : b ∈ cs) (ab : a ≠ b) :
    ∃ c ∈ cs, ∃ d ∈ cs, ∃ e ∈ cs, [a,b,c,d,e].Nodup := by
  have sub : [a,b] ⊆ cs := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> assumption
  obtain ⟨l,p⟩ := front sub (by simp [ab])
  have t := p.length_eq
  simp at t
  match l with
  | [] | [_] | [_,_] => simp at t; omega
  | c::d::e::rest =>
    have u : (a::b::c::d::e::rest).Nodup := p.nodup nd
    refine ⟨c,p.symm.subset (by simp),d,p.symm.subset (by simp),e,p.symm.subset (by simp),?_⟩
    exact u.sublist (List.sublist_append_left [a,b,c,d,e] rest)

namespace Core

variable {r m : Relation} {rs cs : List Nat} {f : Nat → Nat} (h : Core r m rs cs f)

include h in
theorem allowed (nd : cs.Nodup) (len : 5 ≤ cs.length) {a b : Nat}
    (ha : a ∈ cs) (hb : b ∈ cs) (ab : a ≠ b) :
    code m f a a ∈ profiles (code m f a a) ∧ code m f a b ∈ profiles (code m f a a) := by
  obtain ⟨c,hc,d,hd,e,he,uniq⟩ := fivePick nd len ha hb ab
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at uniq
  exact profile (baseCode m f a) (codeFacts m f a b).1 (codeFacts m f a c).1
    (codeFacts m f a d).1 (codeFacts m f a e).1
    (h.compatible a ha hb ab) (h.compatible a ha hc (by omega)) (h.compatible a ha hd (by omega)) (h.compatible a ha he (by omega))
    (h.compatible a hb hc (by omega)) (h.compatible a hb hd (by omega)) (h.compatible a hb he (by omega))
    (h.compatible a hc hd (by omega)) (h.compatible a hc he (by omega)) (h.compatible a hd he (by omega))

def four (f : Nat → Nat) := [f 0,f 1,f 2,f 3]

def splitTwo (a b c d : Bool) :=
  ∀ v : Bool, 2 ≤ ([a,b,c,d].filter (fun w => w == v)).length

include h in
theorem balancedAt (nd : cs.Nodup) (len : 5 ≤ cs.length) {a : Nat} (ha : a ∈ cs) :
    splitTwo (m a (f 0)) (m a (f 1)) (m a (f 2)) (m a (f 3)) := by
  obtain ⟨b,hb,ab⟩ : ∃ b ∈ cs, a ≠ b := by
    have le := List.length_erase_of_mem ha
    obtain ⟨b,t,eq⟩ := List.exists_cons_of_ne_nil (show cs.erase a ≠ [] by
      intro e; rw [e,List.length_nil] at le; omega)
    have mem : b ∈ cs.erase a := by simp [eq]
    exact ⟨b,List.erase_subset _ _ mem,fun e => nd.not_mem_erase (e.symm ▸ mem)⟩
  have ok := (h.allowed nd len ha hb ab).1
  have check : ∀ a b c d : Bool,
      let key := pack7 false false false false (b != a) (c != a) (d != a)
      key ∈ profiles key → splitTwo a b c d := by
    unfold splitTwo
    simp only
    decide +kernel
  unfold code at ok
  rw [bne_self,bne_self,bne_self,bne_self] at ok
  exact check _ _ _ _ ok

include h in
theorem twoEach (nd : cs.Nodup) (len : 5 ≤ cs.length) {a : Nat} (ha : a ∈ cs) (v : Bool) :
    2 ≤ ((four f).filter fun z => m a z == v).length := by
  have b := h.balancedAt nd len ha v
  unfold four
  simp only [List.filter_cons,List.filter_nil] at b ⊢
  split <;> split <;> split <;> split <;> simp_all

end Core
end GirthFourteen
