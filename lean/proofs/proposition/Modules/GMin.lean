import GBase

namespace G8
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D S : Finset V}

def MinimalVE (G : SimpleGraph V) (D : Finset V) :=
  Good G D ∧ ∀ E : Finset V, E ⊆ D → VE G E → E = D

theorem min_equiv : Min G D ↔ MinimalVE G D := by
  constructor
  · intro h
    refine ⟨h.toGood, fun E he hv => Subset.antisymm he ?_⟩
    intro d hd
    obtain ⟨x,hx,hp⟩ := h.priv hd
    rcases hv hx with (hm | ⟨t,ht,ha⟩) | (hm | ⟨t,ht,ha⟩)
    · exact hm
    · exact (h.ind hd (he ht) ha).elim
    · exact (h.ind hd (he hm) hx).elim
    · exact hp (he ht) ha.symm ▸ ht
  · rintro ⟨h,hm⟩
    refine ⟨h,fun d hd => ?_⟩
    by_contra hn
    have keep (x : V) (hx : Hit G D x) (hne : x ≠ d) : Hit G (D.erase d) x := by
      rcases hx with hx | ⟨t,ht,ha⟩
      · exact Or.inl (mem_erase.mpr ⟨hne,hx⟩)
      by_cases he : t = d
      · subst t
        by_contra hno
        exact hn ⟨x,ha.symm,fun t ht ht' => by
          by_contra htd
          exact hno (Or.inr ⟨t,mem_erase.mpr ⟨htd,ht⟩,ht'.symm⟩)⟩
      · exact Or.inr ⟨t,mem_erase.mpr ⟨he,ht⟩,ha⟩
    have hv : VE G (D.erase d) := by
      intro x y ha
      by_cases ex : x = d
      · subst x
        exact Or.inr (keep y (Or.inr ⟨d,hd,ha.symm⟩) ha.ne.symm)
      by_cases ey : y = d
      · subst y
        exact Or.inl (keep x (Or.inr ⟨d,hd,ha⟩) ha.ne)
      exact (h.ve ha).imp (fun hx => keep x hx ex) (fun hy => keep y hy ey)
    exact notMem_erase d D ((hm _ (erase_subset d D) hv).symm ▸ hd)

theorem good_exists (G : SimpleGraph V) : ∃ D, Good G D := by
  let T := (univ : Finset (Finset V)).filter (Ind G)
  have ht : T.Nonempty := ⟨∅,by simp [T,Ind]⟩
  obtain ⟨D,hD,hmax⟩ := exists_max_image T card ht
  have hi := (mem_filter.mp hD).2
  refine ⟨D,hi,fun x _ _ => Or.inl ?_⟩
  by_contra hn
  have hx : x ∉ D := fun h => hn (Or.inl h)
  have hp : Ind G (insert x D) := by
    intro a b ha hb hab
    rcases mem_insert.mp ha with rfl | hma <;> rcases mem_insert.mp hb with rfl | hmb
    · exact hab.ne rfl
    · exact hn (Or.inr ⟨b,hmb,hab⟩)
    · exact hn (Or.inr ⟨a,hma,hab.symm⟩)
    · exact hi hma hmb hab
  have hle := hmax (insert x D) (mem_filter.mpr ⟨mem_univ _,hp⟩)
  rw [card_insert_of_notMem hx] at hle
  omega

theorem prune (h : Good G D) : ∃ S ⊆ D, Min G S := by
  let T := D.powerset.filter (VE G)
  have ht : T.Nonempty := ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl D),h.ve⟩⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image T card ht
  obtain ⟨hm,hv⟩ := mem_filter.mp hS
  have hs := mem_powerset.mp hm
  refine ⟨S,hs,min_equiv.mpr ⟨⟨fun _ _ hx hy => h.ind (hs hx) (hs hy),hv⟩,?_⟩⟩
  intro E he hv'
  exact eq_of_subset_of_card_le he (hmin E
    (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans he hs),hv'⟩))

theorem best_exists (G : SimpleGraph V) : ∃ D, Best G D := by
  obtain ⟨_,h⟩ := good_exists G
  obtain ⟨S,_,hs⟩ := prune h
  let T := (univ : Finset (Finset V)).filter (Min G)
  have ht : T.Nonempty := ⟨S,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨D,hD,hm⟩ := exists_max_image T (fun E => (covered G E).card) ht
  exact ⟨D,(mem_filter.mp hD).2,fun E he => hm E (mem_filter.mpr ⟨mem_univ _,he⟩)⟩

theorem make_hyp (hg : ShortFree G) (hd : Degree G)
    (he : ∀ D S, MinimalVE G D → MinimalVE G S → D.card = S.card) : Hyp G := by
  have hall : ∀ ⦃D S⦄, Min G D → Min G S → D.card = S.card :=
    fun D S h k => he D S (min_equiv.mp h) (min_equiv.mp k)
  refine ⟨hg,hd,hall,?_,?_⟩
  · intro D S hD hS
    obtain ⟨A,ha,h⟩ := prune hS
    exact le_trans (hall hD h).le (card_le_card ha)
  · intro D S hD hS hc
    obtain ⟨A,ha,h⟩ := prune hS
    exact eq_of_subset_of_card_le ha (hc.trans (hall hD h)).le ▸ h

end G8
