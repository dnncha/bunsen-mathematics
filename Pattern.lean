import TokenData
import Recognize

namespace GirthFourteen

theorem distinctMap {l : List Nat} (nd : l.Nodup) {f : Nat → Nat}
    (inj : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun hx hy ne eq => ne (inj _ hx _ hy eq)) nd)

theorem clique (checked : bases.all tokenTest = true) {a : Nat} (ha : a ∈ bases)
    {l : List Nat} (sub : l ⊆ tokenPool a) (nd : l.Nodup) (len : 4 ≤ l.length)
    (ok : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → compatible x y = true) :
    ∃ t ∈ patterns a, l.Perm t := by
  match l with
  | [] | [_] | [_,_] | [_,_,_] => simp at len
  | x::y::z::u::rest =>
    let near := (tokenPool a).filter (compatible x)
    let both := near.filter (compatible y)
    let last := both.filter (compatible z)
    have inside {i : Nat} (hi : i ∈ y::z::u::rest) : i ∈ near :=
      List.mem_filter.mpr ⟨sub (List.mem_cons_of_mem _ hi),
        ok x (by simp) _ (by simp [hi]) (fun eq => (List.nodup_cons.mp nd).1 (eq.symm ▸ hi))⟩
    have two {i : Nat} (hi : i ∈ z::u::rest) : i ∈ both :=
      List.mem_filter.mpr ⟨inside (List.mem_cons_of_mem _ hi),
        ok y (by simp) _ (by simp [hi]) (fun eq => (List.nodup_cons.mp
          (List.nodup_cons.mp nd).2).1 (eq.symm ▸ hi))⟩
    have three {i : Nat} (hi : i ∈ u::rest) : i ∈ last :=
      List.mem_filter.mpr ⟨two (List.mem_cons_of_mem _ hi),
        ok z (by simp) _ (by simp [hi]) (fun eq => (List.nodup_cons.mp
          (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).1 (eq.symm ▸ hi))⟩
    have t := List.all_eq_true.mp (List.all_eq_true.mp checked _ ha) x (sub (by simp))
    have s := List.all_eq_true.mp t y (inside (by simp))
    have v := List.all_eq_true.mp s z (two (by simp))
    have out := List.all_eq_true.mp v u (three (by simp))
    change (last == [u] && (patterns a).any fun l =>
      l.length == 4 && [x,y,z,u].all l.contains) = true at out
    simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,List.all_eq_true,List.contains_iff] at out
    obtain ⟨eq,t,mem,sz,inc⟩ := out
    have nil : rest = [] := by
      cases rest with
      | nil => rfl
      | cons w ws =>
        have e := three (i := w) (by simp)
        simp [eq] at e
        simp [e] at nd
    subst rest
    exact ⟨t,mem,exhaust nd (fun _ hx => inc _ hx) (by simp [sz])⟩

def encode (w : Nat) (x y : Bool) := 4*w + 2*x.toNat + y.toNat

theorem decode (w : Nat) (x y : Bool) : encode w x y / 4 = w ∧
    horizontal (encode w x y) = x ∧ upright (encode w x y) = y := by
  cases x <;> cases y <;> simp [encode,horizontal,upright,bit] <;> omega

def token (m : Relation) (f : Nat → Nat) (a i c : Nat) :=
  encode (code m f a c) (m i c) (m c i != m c (f 0))

namespace Core
variable {r m : Relation} {rs cs : List Nat} {f : Nat → Nat} (h : Core r m rs cs f)

include h in
theorem inject (a : Nat) {k l : Nat} (hk : k ∈ cs) (hl : l ∈ cs)
    (eq : code m f a k = code m f a l) : k = l := by
  apply Classical.byContradiction
  intro ne
  have t := h.compatible a hk hl ne
  simp [eq,fits,testPair,changes,bne_self] at t
  obtain ⟨⟨⟨⟨⟨u,v⟩,_⟩,d⟩,_⟩,_⟩ := t
  exact (show ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False by decide) _ _ _ u v d

include h in
theorem extraOK {i : Nat} (hi : i ∈ rs) (new : i ∉ four f) (a : Nat)
    {k l : Nat} (hk : k ∈ cs) (hl : l ∈ cs) (ne : k ≠ l)
    (ik : r i k = true) (il : r i l = true) :
    GirthFourteen.compatible (token m f a i k) (token m f a i l) = true := by
  unfold GirthFourteen.compatible token
  simp only [Bool.and_eq_true,bne_iff_ne,List.all_eq_true,List.mem_range,
    (decode _ _ _).1,(decode _ _ _).2.1,(decode _ _ _).2.2]
  refine ⟨fun eq => ne (h.inject a hk hl eq),?_⟩
  intro j hj
  have diff : f j ≠ i := by
    intro e
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    apply new
    rw [← e]
    rcases this with rfl | rfl | rfl | rfl <;> simp [four]
  have kf := (codeFacts m f a k).2 _ hj
  have lf := (codeFacts m f a l).2 _ hj
  rw [kf.1,lf.1,kf.2,lf.2,cancelBit,cancelBit,cancelBit]
  exact h.law _ (h.mem j hj) i hi k hk l hl diff ne (h.full _ hj _ hk) (h.full _ hj _ hl) ik il

end Core
end GirthFourteen
