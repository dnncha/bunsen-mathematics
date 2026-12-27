import Chart

namespace GirthFourteen

def Row (r m : Relation) (cs : List Nat) (f : Nat → Nat) (a i : Nat) (l : List Nat) :=
  ((cs.filter (r i)).map (token m f a i)).Perm l

namespace Core
variable {r m : Relation} {rs cs : List Nat} {f : Nat → Nat} {a i j : Nat}
  (h : Core r m rs cs f)

include h in
theorem extra (checked : bases.all tokenTest = true) (fr : Frame r rs cs)
    {A : Nat} (ha : A ∈ bases) (all : ∀ c ∈ cs, code m f a c ∈ profiles A)
    (hi : i ∈ rs) (new : i ∉ four f) :
    ∃ l ∈ patterns A, l ≠ [] ∧ Row r m cs f a i l := by
  let L := (cs.filter (r i)).map (token m f a i)
  have size : 4 ≤ L.length := by simpa [L] using fr.degree i hi
  obtain ⟨l,hl,p⟩ := clique checked ha (l := L) (by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    refine List.mem_flatMap.mpr ⟨_,all _ (List.mem_filter.mp hk).1,?_⟩
    unfold token encode
    cases m i k <;> cases (m k i != m k (f 0)) <;> simp)
    (distinctMap (fr.cols.sublist (List.filter_sublist _)) (by
      intro k hk u hu eq
      apply h.inject a (List.mem_filter.mp hk).1 (List.mem_filter.mp hu).1
      have q (z : Nat) : token m f a i z / 4 = code m f a z := (decode _ _ _).1
      exact (q k).symm.trans ((congrArg (fun t : Nat => t/4) eq).trans (q u)))) size (by
    intro x hx y hy ne
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    obtain ⟨s,t⟩ := List.mem_filter.mp hk
    obtain ⟨v,w⟩ := List.mem_filter.mp hu
    exact h.extraOK hi new a s v (fun eq => ne (by rw [eq])) t w)
  exact ⟨l,hl,fun e => by have := p.length_eq; rw [e,List.length_nil] at this; omega,p⟩

theorem rowToken {l : List Nat} (row : Row r m cs f a i l) {t : Nat} (ht : t ∈ l) :
    ∃ k ∈ cs, r i k = true ∧ t/4 = code m f a k ∧ horizontal t = m i k ∧
      upright t = (m k i != m k (f 0)) := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (row.symm.subset ht)
  obtain ⟨hk,e⟩ := List.mem_filter.mp hk
  exact ⟨k,hk,e,decode _ _ _⟩

theorem inCols {l ws : List Nat} (row : Row r m cs f a i l)
    (p : (cs.map (code m f a)).Perm ws) : insideCols ws l = true := by
  refine List.all_eq_true.mpr (fun x hx => List.contains_iff.mpr ?_)
  obtain ⟨k,hk,_,eq,_⟩ := rowToken row hx
  exact p.subset (List.mem_map.mpr ⟨k,hk,eq.symm⟩)

include h in
theorem rowValue {l : List Nat} (row : Row r m cs f a i l) {k : Nat} (hk : k ∈ cs) :
    turn false (m k (f 0)) (raw r m i k) = lookup l (code m f a k) := by
  unfold lookup
  cases e : l.find? (fun t => t/4 == code m f a k) with
  | none =>
    have zero : r i k ≠ true := by
      intro edge
      have mem := row.subset (List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨hk,edge⟩,rfl⟩)
      exact List.find?_eq_none.mp e _ mem (beq_iff_eq.mpr (decode _ _ _).1)
    simp [raw,zero,turn]
  | some t =>
    obtain ⟨j,hj,edge,eq,u,v⟩ := rowToken row (List.mem_of_find?_eq_some e)
    have b := List.find?_some e
    have z := h.inject a hj hk (eq.symm.trans (beq_iff_eq.mp b))
    subst j
    simp [turn,raw,edge,u,v]

include h in
theorem bothRows {l d : List Nat} (one : Row r m cs f a i l)
    (two : Row r m cs f a j d) (hi : i ∈ rs) (hj : j ∈ rs) (ne : i ≠ j) :
    coexist l d = true := by
  simp only [coexist,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  intro t ht u hu
  by_cases eq : t/4 = u/4
  · right
    intro v hv w hw
    by_cases eq' : v/4 = w/4
    · by_cases eq'' : t/4 = v/4
      · exact .inl (.inr eq'')
      right
      obtain ⟨k,hk,ik,tk,t1,t2⟩ := rowToken one ht
      obtain ⟨s,hs,js,us,u1,u2⟩ := rowToken two hu
      obtain ⟨b,hb,ib,vb,v1,v2⟩ := rowToken one hv
      obtain ⟨c,hc,jc,wc,w1,w2⟩ := rowToken two hw
      have := h.inject a hs hk (us.symm.trans (eq.symm.trans tk))
      subst s
      have := h.inject a hc hb (wc.symm.trans (eq'.symm.trans vb))
      subst c
      rw [t1,t2,u1,u2,v1,v2,w1,w2,cancelBit,cancelBit]
      exact h.law i hi j hj k hk b hb ne (fun e => eq'' (by rw [tk,vb,e])) ik ib js jc
    · exact .inl (.inl eq')
  · exact .inl eq

end Core
end GirthFourteen
