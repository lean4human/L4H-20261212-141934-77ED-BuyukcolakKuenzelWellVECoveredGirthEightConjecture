import GSyncData

namespace G8.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D S : Finset V}
  {A C a b y H J u w i j : V} {v : V → V}

namespace Exchange

theorem picked_mem (hi : i ∈ picked a y S v) : i ∈ result D A C a y S v :=
  mem_union_right _ hi

theorem removed_hit (E : Exchange G D A C a b y S v)
    (hi : i ∈ removed A C S) : Hit G (result D A C a y S v) i := by
  refine Or.inr ?_
  simp only [removed,mem_insert] at hi
  rcases hi with rfl|rfl|h
  · exact ⟨a,picked_mem (by simp [picked]),E.pa.p.adj⟩
  · exact ⟨y,picked_mem (by simp [picked]),E.f.q.adj⟩
  obtain ⟨_,_,p,_⟩ := E.choice _ h
  exact ⟨_,picked_mem (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem v h))),p.q.adj⟩

theorem adj_hit (E : Exchange G D A C a b y S v)
    (hi : i ∈ removed A C S) (hij : G.Adj i j) : Hit G (result D A C a y S v) j := by
  have ha : a ∈ result D A C a y S v := picked_mem (by simp [picked])
  have hy : y ∈ result D A C a y S v := picked_mem (by simp [picked])
  have hv (H : V) (hH : H ∈ S) : v H ∈ result D A C a y S v :=
    picked_mem (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem v hH)))
  simp only [removed,mem_insert] at hi
  rcases hi with rfl|rfl|h
  · rcases E.pa.all _ hij with e|e
    · exact .inl (e.symm ▸ ha)
    · exact .inr ⟨y,hy,e.symm ▸ E.f.adj⟩
  · by_cases he : y = j
    · exact .inl (he ▸ hy)
    obtain ⟨H,hH,hj⟩ := E.covers j hij he
    exact .inr ⟨_,hv H hH,hj⟩
  obtain ⟨_,_,p,au,_⟩ := E.choice _ h
  rcases p.all _ hij with e|e
  · exact .inr ⟨a,ha,e.symm ▸ au.symm⟩
  · exact .inl (e.symm ▸ hv _ h)

theorem dominates (E : Exchange G D A C a b y S v) (K : Env G D) (x : V) :
    Hit G (result D A C a y S v) x := by
  by_cases hx : x ∈ D
  · by_cases hm : x ∈ removed A C S
    · exact E.removed_hit hm
    exact .inl (mem_union_left _ (mem_sdiff.mpr ⟨hx,hm⟩))
  obtain ⟨i,hi,p⟩ := K.e.2 x hx
  by_cases hm : i ∈ removed A C S
  · exact E.adj_hit hm p.1
  exact .inr ⟨i,mem_union_left _ (mem_sdiff.mpr ⟨hi,hm⟩),p.1.symm⟩

theorem neighbor (E : Exchange G D A C a b y S v) (K : Env G D)
    (he : Eff G (result D A C a y S v)) (hi : G.Adj y i) : i = C ∨ i = b := by
  by_cases hd : i ∈ D
  · exact .inl (K.owner ⟨hd,hi.symm⟩ E.f.q)
  obtain ⟨J,hJ,h⟩ := K.e.2 i hd
  have hj : J ∈ removed A C S := by
    by_contra hn
    have hm : J ∈ result D A C a y S v := mem_union_left _ (mem_sdiff.mpr ⟨hJ,hn⟩)
    have hy : y ∈ result D A C a y S v := picked_mem (by simp [picked])
    obtain ⟨_,_,p⟩ := he.2 i (fun hx => he.1.ind hy hx hi)
    exact K.nc E.f.q hJ ((p.2 hy hi).trans (p.2 hm h.1).symm)
  simp only [removed,mem_insert] at hj
  rcases hj with e|e|hj
  · subst J
    exact .inr (K.uniq (Edge.mk ⟨hJ,h.1⟩ E.f.q hi.symm) E.f).1
  · subst J
    exact (K.same E.f.q ⟨hJ,h.1⟩ hi).elim
  obtain ⟨_,_,p,_,hw,nw,hv⟩ := E.choice J hj
  exact (nw (K.uniq (Edge.mk E.f.q ⟨hJ,h.1⟩ hi) ⟨⟨E.f.q.mem,hw⟩,p.q,hv⟩).1).elim

end Exchange
end
end G8.Block
