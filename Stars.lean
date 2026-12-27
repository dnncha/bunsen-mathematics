import Graph
import Dense

namespace GirthFourteen

def Touch (x : Nat) (e : Cell) := x = e.1 ∨ x = e.2

structure EdgeCover (g : Graph) (s : List Nat) (es : List Cell) : Prop where
  valid : ∀ e ∈ es, e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 ≠ e.2 ∧ e.2 ∈ g e.1 ∧ e.1 ∈ g e.2
  hit : ∀ x ∈ s, ∃ e ∈ es, Touch x e

def PrivateEnd (es : List Cell) (x : Nat) := ∀ e ∈ es, ∀ f ∈ es,
  Touch x e → Touch x f → e = f

theorem minimalCover {g : Graph} {s : List Nat} {es : List Cell}
    (c : EdgeCover g s es) : ∃ t, EdgeCover g s t ∧
      ∀ e ∈ t, PrivateEnd t e.1 ∨ PrivateEnd t e.2 := by
  classical
  generalize len : es.length = n
  induction n using Nat.strongRecOn generalizing es with
  | ind n ih =>
    by_cases rem : ∃ e ∈ es, ∀ x ∈ s, ∃ f ∈ es, f ≠ e ∧ Touch x f
    · obtain ⟨e,he,h⟩ := rem
      let t := es.filter fun f => f != e
      have shorter : t.length < n := by
        rw [← len]
        exact List.length_filter_lt_length_iff_exists.mpr ⟨e,he,by simp⟩
      apply ih _ shorter (es := t) _ rfl
      refine ⟨fun f hf => c.valid _ (List.mem_filter.mp hf).1,?_⟩
      intro x hx
      obtain ⟨f,hf,ne,hit⟩ := h x hx
      exact ⟨f,List.mem_filter.mpr ⟨hf,bne_iff_ne.mpr ne⟩,hit⟩
    refine ⟨es,c,?_⟩
    intro e he
    have only : ∃ x ∈ s, ∀ f ∈ es, Touch x f → f = e := by
      apply Classical.byContradiction
      intro no
      apply rem
      refine ⟨e,he,?_⟩
      intro x hx
      apply Classical.byContradiction
      intro none
      exact no ⟨x,hx,fun f hf hit => Classical.byContradiction fun ne => none ⟨f,hf,ne,hit⟩⟩
    obtain ⟨x,hx,unique⟩ := only
    have priv : PrivateEnd es x := fun f hf t ht u v =>
      (unique f hf u).trans (unique t ht v).symm
    obtain ⟨f,hf,hit⟩ := c.hit x hx
    rw [unique f hf hit] at hit
    rcases hit with eq | eq
    · exact .inl (eq ▸ priv)
    · exact .inr (eq ▸ priv)

structure StarMap (g : Graph) (s : List Nat) (c : Nat → Nat) : Prop where
  closed : ∀ x ∈ s, c x ∈ s
  fixed : ∀ x ∈ s, c (c x) = c x
  spoke : ∀ x ∈ s, x ≠ c x → c x ∈ g x
  leaf : ∀ z ∈ s, c z = z → ∃ y ∈ s, y ≠ z ∧ c y = z

theorem starCover {g : Graph} {n : Nat} {s : List Nat}
    (sg : Simple g n) (dom : Dominates g n s) : ∃ c, StarMap g s c := by
  classical
  have choose : ∀ x, ∃ y, x ∈ s → y ∈ g x ∧ y ∈ s := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨y,e,hy⟩ := dom.2.2 _ (List.mem_range.mp (dom.2.1 hx))
      exact ⟨y,fun _ => ⟨e,hy⟩⟩
    · exact ⟨0,fun h => False.elim (hx h)⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp choose
  have init : EdgeCover g s (s.map fun x => (x,f x)) := by
    constructor
    · intro e he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      obtain ⟨adj,hy⟩ := hf x hx
      have a := (sg _ (List.mem_range.mp (dom.2.1 hx))).2 _ adj
      exact ⟨hx,hy,a.2.1,adj,a.2.2⟩
    · exact fun x hx => ⟨(x,f x),List.mem_map.mpr ⟨x,hx,rfl⟩,.inl rfl⟩
  obtain ⟨es,h,priv⟩ := minimalCover init
  have partner : ∀ x, ∃ y, x ∈ s → y ∈ s ∧ x ≠ y ∧ y ∈ g x ∧
      ∃ e ∈ es, (x = e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.1) := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨e,he,hit⟩ := h.hit x hx
      obtain ⟨a,b,ne,ab,ba⟩ := h.valid _ he
      rcases hit with rfl | rfl
      · exact ⟨e.2,fun _ => ⟨b,ne,ab,e,he,.inl ⟨rfl,rfl⟩⟩⟩
      · exact ⟨e.1,fun _ => ⟨a,Ne.symm ne,ba,e,he,.inr ⟨rfl,rfl⟩⟩⟩
    · exact ⟨0,fun h => False.elim (hx h)⟩
  obtain ⟨mate,hm⟩ := Classical.skolem.mp partner
  let P := PrivateEnd es
  have back (x : Nat) (hx : x ∈ s) : (P x ∨ P (mate x)) ∧ (P (mate x) → mate (mate x) = x) := by
    obtain ⟨hy,ne,_,e,he,orient⟩ := hm x hx
    have hp := priv e he
    constructor
    · rcases orient with ⟨u,v⟩ | ⟨u,v⟩ <;> rw [v,u]
      · exact hp
      · exact hp.symm
    · intro py
      obtain ⟨_,_,_,t,ht,ot⟩ := hm _ hy
      have te := py t ht e he (ot.elim (fun h => .inl h.1) (fun h => .inr h.1))
        (orient.elim (fun h => .inr h.2) (fun h => .inl h.2))
      subst t
      rcases orient with ⟨u,v⟩ | ⟨u,v⟩ <;> rcases ot with ⟨w,z⟩ | ⟨w,z⟩ <;> omega
  let center := fun x => ¬P x ∨ (P (mate x) ∧ x < mate x)
  let c := fun x => if center x then x else mate x
  have opposite (x : Nat) (hx : x ∈ s) :
      (center x → c (mate x) = x) ∧ (¬center x → c (mate x) = mate x) := by
    obtain ⟨disj,inv⟩ := back x hx
    have ne := (hm x hx).2.1
    dsimp [c,center]
    by_cases p : P (mate x)
    · rw [inv p]
      by_cases q : P x <;> simp [p,q] <;> omega
    · have q := disj.resolve_right p
      simp [p,q]
  refine ⟨c,?_,?_,?_,?_⟩
  · intro x hx
    dsimp [c]
    split <;> first | exact hx | exact (hm x hx).1
  · intro x hx
    by_cases h : center x
    · have fix : c x = x := if_pos h
      rw [fix,fix]
    · have fix : c x = mate x := if_neg h
      rw [fix]
      exact (opposite x hx).2 h
  · intro x hx ne
    dsimp [c] at *
    split
    · exact False.elim (ne (if_pos (by assumption)).symm)
    · exact (hm x hx).2.2.1
  · intro x hx eq
    have chosen : center x := by
      apply Classical.byContradiction
      intro no
      exact (hm x hx).2.1 (eq.symm.trans (if_neg no))
    exact ⟨mate x,(hm x hx).1,(hm x hx).2.1.symm,(opposite x hx).1 chosen⟩

end GirthFourteen
