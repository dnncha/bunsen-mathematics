import Std

namespace GirthFourteen

abbrev Cell := Nat × Nat

def Covers (r : Nat → Nat → Bool) (xs ys : List Nat) (hs : List Cell) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, r x y = false → (x,y) ∈ hs

def Inside (xs ys : List Nat) (hs : List Cell) : Prop :=
  ∀ t ∈ hs, t.1 ∈ xs ∧ t.2 ∈ ys

def Forbidden (r : Nat → Nat → Bool) (xs ys : List Nat) (m n k : Nat) : Prop :=
  ∀ (as bs : List Nat) (hs : List Cell),
    as ⊆ xs → bs ⊆ ys → as.Nodup → bs.Nodup →
    m ≤ as.length → n ≤ bs.length → hs.length ≤ k →
    Inside as bs hs → (hs.map Prod.fst).Nodup → (hs.map Prod.snd).Nodup →
    Covers r as bs hs → False

theorem front {a b : List Nat} (sub : a ⊆ b) (ha : a.Nodup) :
    ∃ c, b.Perm (a ++ c) := by
  induction a generalizing b with
  | nil => exact ⟨b,by simp⟩
  | cons x a ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp ha
    have h : x ∈ b := sub (by simp)
    have rest : a ⊆ b.erase x := by
      intro y hy
      exact (List.mem_erase_of_ne (show y ≠ x from fun e => hx (e ▸ hy))).mpr
        (sub (by simp [hy]))
    obtain ⟨c,hc⟩ := ih rest hd
    exact ⟨c,(List.perm_cons_erase h).trans (hc.cons x)⟩

def Indexing (f : Nat → Nat) (a : List Nat) (m : Nat) :=
  (∀ i < m, f i ∈ a) ∧ (∀ i < m, ∀ j < m, f i = f j → i = j)

theorem indexFront {a b : List Nat} (sub : a ⊆ b) (ha : a.Nodup)
    (hb : b.Nodup) :
    ∃ f, Indexing f b b.length ∧ ∀ i (h : i < a.length), f i = a[i] := by
  obtain ⟨c,hc⟩ := front sub ha
  have len := hc.length_eq
  have hd := hc.nodup hb
  let f := fun i => (a ++ c).getD i 0
  have eq (i : Nat) (hi : i < (a++c).length) : f i = (a++c)[i] := by
    simp [f,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  refine ⟨f, ⟨?_,?_⟩, ?_⟩
  · intro i hi
    rw [eq i (by omega)]
    exact hc.symm.subset (List.getElem_mem _)
  · intro i hi j hj h
    rw [eq i (by omega),eq j (by omega)] at h
    have pw := List.pairwise_iff_getElem.mp hd
    rcases Nat.lt_trichotomy i j with lt | e | gt
    · exact False.elim (pw i j (by omega) (by omega) lt h)
    · exact e
    · exact False.elim (pw j i (by omega) (by omega) gt h.symm)
  · intro i hi
    rw [eq i (by simp; omega),List.getElem_append_left hi]

theorem avoidDiagonal {r : Nat → Nat → Bool} {as bs : List Nat} {hs : List Cell}
    (da : as.Nodup) (db : bs.Nodup) (inside : Inside as bs hs)
    (u : (hs.map Prod.fst).Nodup) (v : (hs.map Prod.snd).Nodup)
    (cover : Covers r as bs hs) :
    ∃ f g, Indexing f as as.length ∧ Indexing g bs bs.length ∧
      ∀ i < as.length, ∀ j < bs.length, (i < hs.length → i ≠ j) →
        r (f i) (g j) = true := by
  have sa : hs.map Prod.fst ⊆ as := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact (inside t ht).1
  have sb : hs.map Prod.snd ⊆ bs := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    exact (inside t ht).2
  obtain ⟨f,hf,ef⟩ := indexFront sa u da
  obtain ⟨g,hg,eg⟩ := indexFront sb v db
  refine ⟨f,g,hf,hg,?_⟩
  intro i hi j hj off
  cases h : r (f i) (g j) with
  | true => rfl
  | false =>
    have mem := cover _ (hf.1 _ hi) _ (hg.1 _ hj) h
    obtain ⟨k,hk,hcell⟩ := List.mem_iff_getElem.mp mem
    have ea := ef k (by simpa using hk)
    have eb := eg k (by simpa using hk)
    simp only [List.getElem_map,hcell] at ea eb
    obtain ⟨a,pa⟩ := front sa u
    obtain ⟨b,pb⟩ := front sb v
    have la := pa.length_eq
    have lb := pb.length_eq
    simp only [List.length_append,List.length_map] at la lb
    have ei := hf.2 k (by omega) i hi ea
    have ej := hg.2 k (by omega) j hj eb
    exact False.elim ((off (by omega)) (by omega))

theorem erase_size (xs : List Nat) (x : Nat) : xs.length ≤ (xs.erase x).length + 1 := by
  by_cases h : x ∈ xs
  · rw [List.length_erase_of_mem h]; omega
  · rw [List.erase_of_not_mem h]; omega

theorem fiveSix {r : Nat → Nat → Bool} {xs ys : List Nat}
    (a : Forbidden r xs ys 5 5 0) (b : Forbidden r xs ys 5 6 2)
    (as bs : List Nat) (hs : List Cell)
    (sa : as ⊆ xs) (sb : bs ⊆ ys) (da : as.Nodup) (db : bs.Nodup)
    (la : 5 ≤ as.length) (lb : 6 ≤ bs.length)
    (cover : Covers r as bs hs) (small : hs.length ≤ 2) :
    ∃ x y z, hs = [(x,y),(x,z)] ∧ y ≠ z ∧ x ∈ as ∧ y ∈ bs ∧ z ∈ bs := by
  have avoid (j : Nat) : ∃ x ∈ as, ∃ y ∈ bs, r x y = false ∧ y ≠ j := by
    apply Classical.byContradiction
    intro no
    apply a as (bs.erase j) [] sa (List.Subset.trans (List.erase_subset _ _) sb) da (db.erase _)
      la (by have := erase_size bs j; omega) (by decide)
      (by simp [Inside]) (by decide) (by decide)
    intro x hx y hy e
    exact False.elim (no ⟨x,hx,y,List.erase_subset _ _ hy,e,
      fun eq => db.not_mem_erase (eq ▸ hy)⟩)
  obtain ⟨u,hu,v,hv,e,_⟩ := avoid 0
  obtain ⟨w,hw,t,ht,f,ne⟩ := avoid v
  have h := cover _ hu _ hv e
  have k := cover _ hw _ ht f
  match hs with
  | [] => contradiction
  | [(x,y)] => simp at h k; omega
  | [(x,y),(z,j)] =>
    simp at h k
    have mem : x ∈ as ∧ y ∈ bs ∧ z ∈ as ∧ j ∈ bs ∧ y ≠ j := by
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | contradiction | exact ⟨hu,hv,hw,ht,Ne.symm ne⟩ | exact ⟨hw,ht,hu,hv,ne⟩
    by_cases q : x = z
    · subst z
      exact ⟨x,y,j,rfl,mem.2.2.2.2,mem.1,mem.2.1,mem.2.2.2.1⟩
    · exact False.elim (b as bs [(x,y),(z,j)] sa sb da db la lb small
        (by simp [Inside,mem]) (by simp [q]) (by simp [mem]) cover)
  | _::_::_::_ => simp at small

theorem duplicate {hs : List Cell} {f : Cell → Nat} (h : ¬ (hs.map f).Nodup) :
    ∃ a b rest, hs.Perm (a :: b :: rest) ∧ f a = f b := by
  induction hs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    by_cases hx : f x ∈ xs.map f
    · obtain ⟨y,hy,eq⟩ := List.mem_map.mp hx
      exact ⟨x,y,_,(List.perm_cons_erase hy).cons _,eq.symm⟩
    obtain ⟨a,b,t,ht,e⟩ := ih (fun hd => h ⟨hx,hd⟩)
    exact ⟨a,b,x::t, (ht.cons x).trans ((List.Perm.swap _ _ _).trans
      ((List.Perm.swap _ _ _).cons a)),e⟩

def Flipped (r : Nat → Nat → Bool) := fun i j => r j i

def PairedRows (hs : List Cell) : Prop :=
  ∃ x y a b c d, hs.Perm [(x,a),(x,b),(y,c),(y,d)] ∧ x ≠ y ∧ a ≠ b ∧ c ≠ d

theorem repeatedRow {r : Nat → Nat → Bool} {xs ys : List Nat} {hs : List Cell}
    (a : Forbidden r xs ys 5 5 0) (b : Forbidden r xs ys 5 6 2)
    (dx : xs.Nodup) (dy : ys.Nodup) (lx : 6 ≤ xs.length) (ly : 6 ≤ ys.length)
    (cover : Covers r xs ys hs) (small : hs.length ≤ 4)
    (rep : ¬ (hs.map Prod.fst).Nodup) : PairedRows hs := by
  obtain ⟨⟨x,j⟩,⟨y,k⟩,t,perm,eq⟩ := duplicate rep
  change x = y at eq
  subst y
  have len := perm.length_eq
  simp only [List.length_cons] at len
  have sub : xs.erase x ⊆ xs := List.erase_subset _ _
  have avoid : Covers r (xs.erase x) ys t := by
    intro u hu v hv e
    have ne : u ≠ x := fun he => dx.not_mem_erase (he ▸ hu)
    have mem := perm.subset (cover u (sub hu) v hv e)
    simpa [ne] using mem
  obtain ⟨z,l,m,rfl,lm,hz,_,_⟩ := fiveSix a b _ _ _ sub (List.Subset.refl _)
    (dx.erase x) dy (by have := erase_size xs x; omega) ly avoid (by omega)
  have xz : x ≠ z := fun e => dx.not_mem_erase (e.symm ▸ hz)
  have sub' : xs.erase z ⊆ xs := List.erase_subset _ _
  have avoid' : Covers r (xs.erase z) ys [(x,j),(x,k)] := by
    intro u hu v hv e
    have ne : u ≠ z := fun he => dx.not_mem_erase (he ▸ hu)
    have mem := perm.subset (cover u (sub' hu) v hv e)
    simpa [ne] using mem
  obtain ⟨_,_,_,he,jk,_⟩ := fiveSix a b _ _ _ sub' (List.Subset.refl _)
    (dx.erase z) dy (by have := erase_size xs z; omega) ly avoid' (by simp)
  simp at he
  exact ⟨x,z,j,k,l,m,perm,xz,by omega,lm⟩

theorem sixSix {r : Nat → Nat → Bool} {xs ys : List Nat} {hs : List Cell}
    (a : Forbidden r xs ys 5 5 0) (b : Forbidden r xs ys 5 6 2)
    (at' : Forbidden (Flipped r) ys xs 5 5 0) (bt : Forbidden (Flipped r) ys xs 5 6 2)
    (c : Forbidden r xs ys 6 6 4)
    (dx : xs.Nodup) (dy : ys.Nodup) (lx : 6 ≤ xs.length) (ly : 6 ≤ ys.length)
    (inside : Inside xs ys hs) (cover : Covers r xs ys hs) (small : hs.length ≤ 4) :
    hs.length = 4 ∧ (PairedRows hs ∨ PairedRows (hs.map Prod.swap)) := by
  have outcome : PairedRows hs ∨ PairedRows (hs.map Prod.swap) := by
    by_cases u : (hs.map Prod.fst).Nodup
    · by_cases v : (hs.map Prod.snd).Nodup
      · exact False.elim (c xs ys hs (List.Subset.refl _) (List.Subset.refl _)
          dx dy lx ly small inside u v cover)
      · right
        apply repeatedRow at' bt dy dx ly lx
        · intro y hy x hx e
          exact List.mem_map.mpr ⟨(x,y),cover x hx y hy e,rfl⟩
        · simpa using small
        · simpa [List.map_map,Function.comp_def] using v
    · exact .inl (repeatedRow a b dx dy lx ly cover small u)
  refine ⟨?_,outcome⟩
  rcases outcome with ⟨_,_,_,_,_,_,h,_⟩ | ⟨_,_,_,_,_,_,h,_⟩ <;> simpa using h.length_eq

theorem fiveSeven {r : Nat → Nat → Bool} {xs ys : List Nat} {hs : List Cell}
    (a : Forbidden r xs ys 5 5 0) (b : Forbidden r xs ys 5 6 2)
    (c : Forbidden r xs ys 4 7 0)
    (dx : xs.Nodup) (dy : ys.Nodup) (lx : 5 ≤ xs.length) (ly : 7 ≤ ys.length)
    (cover : Covers r xs ys hs) (small : hs.length ≤ 3) : False := by
  have step (x j : Nat) (t : List Cell) (perm : hs.Perm ((x,j)::t)) :
      ∃ z l m, t = [(z,l),(z,m)] := by
    have len := perm.length_eq
    simp only [List.length_cons] at len
    have sub : ys.erase j ⊆ ys := List.erase_subset _ _
    have rest : Covers r xs (ys.erase j) t := by
      intro u hu v hv e
      have ne : v ≠ j := fun he => dy.not_mem_erase (he ▸ hv)
      have mem := perm.subset (cover u hu v (sub hv) e)
      simpa [ne] using mem
    obtain ⟨z,l,m,eq,_⟩ := fiveSix a b _ _ _ (List.Subset.refl _) sub dx
      (dy.erase j) lx (by have := erase_size ys j; omega) rest (by omega)
    exact ⟨z,l,m,eq⟩
  cases hs with
  | nil =>
    exact a xs ys [] (List.Subset.refl _) (List.Subset.refl _) dx dy lx
      (by omega) (by decide) (by simp [Inside]) (by decide) (by decide) cover
  | cons xy t =>
    obtain ⟨x,j⟩ := xy
    obtain ⟨z,l,m,rfl⟩ := step x j t (.refl _)
    obtain ⟨w,p,q,h⟩ := step z l _ (.swap _ _ _)
    simp at h
    have e : x = z := by omega
    subst z
    apply c (xs.erase x) ys [] (List.erase_subset _ _) (List.Subset.refl _)
      (dx.erase x) dy (by have := erase_size xs x; omega) ly (by decide)
      (by simp [Inside]) (by decide) (by decide)
    intro u hu v hv edge
    have ne : u ≠ x := fun he => dx.not_mem_erase (he ▸ hu)
    have mem := cover u (List.erase_subset _ _ hu) v hv edge
    simp [ne] at mem

end GirthFourteen
