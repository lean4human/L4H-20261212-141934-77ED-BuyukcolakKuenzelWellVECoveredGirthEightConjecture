import GShort

namespace G8
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : Finset V} {x y z h d : V}

def merged (G : SimpleGraph V) (D : Finset V) (y : V) :=
  insert y (D.filter fun h => ¬ G.Adj h y)

omit [Fintype V] in
theorem merge_ind (hi : Ind G D) (y : V) : Ind G (merged G D y) := by
  intro a b ha hb hab
  rcases mem_insert.mp ha with rfl | h₁ <;> rcases mem_insert.mp hb with rfl | h₂
  · exact hab.ne rfl
  · exact (mem_filter.mp h₂).2 hab.symm
  · exact (mem_filter.mp h₁).2 hab
  · exact hi (mem_filter.mp h₁).1 (mem_filter.mp h₂).1 hab

omit [Fintype V] in
theorem merge_loss (H : Hyp G) (hx : Hit G D x) (hl : ¬ Hit G (merged G D y) x) :
    ∃ h ∈ D, G.Adj h y ∧ Priv G D h x := by
  have ny : x ≠ y := fun e => hl (Or.inl (mem_insert.mpr (Or.inl e)))
  have hy : y ∈ merged G D y := mem_insert_self _ _
  have all (d : V) (hd : d ∈ D) (ha : G.Adj d x) : G.Adj d y := by
    by_contra hn
    exact hl (Or.inr ⟨d,mem_insert_of_mem (mem_filter.mpr ⟨hd,hn⟩),ha.symm⟩)
  rcases hx with hm | ⟨d,hd,ha⟩
  · by_cases e : G.Adj x y
    · exact (hl (Or.inr ⟨y,hy,e⟩)).elim
    · exact (hl (Or.inl (mem_insert_of_mem (mem_filter.mpr ⟨hm,e⟩)))).elim
  · have hdy := all d hd ha.symm
    refine ⟨d,hd,hdy,ha.symm,fun e he ea => ?_⟩
    by_contra hne
    exact H.girth.no4 ea ha hdy (all e he ea).symm hne ny

omit [Fintype V] in
theorem merge_ve (H : Hyp G) (hm : Min G D)
    (hn : ∀ h ∈ D, G.Adj h y → ∀ x, Priv G D h x → ¬ Active G D x) :
    VE G (merged G D y) := by
  have aux (x z : V) (hx : Hit G D x) (ha : G.Adj x z)
      (hl : ¬ Hit G (merged G D y) x) (hr : ¬ Hit G (merged G D y) z) : False := by
    obtain ⟨h,hh,hy,hp⟩ := merge_loss H hx hl
    have hz : Hit G D z := by
      by_contra h
      exact hn _ hh hy _ hp ⟨z,ha,h⟩
    obtain ⟨d,hd,dy,dp⟩ := merge_loss H hz hr
    by_cases e : d = h
    · subst d
      exact H.girth.no3 hp.1 ha dp.1.symm
    exact H.girth.no5 hy dy.symm dp.1 ha.symm hp.1.symm (Ne.symm e)
      (fun eq => hr (Or.inl (mem_insert.mpr (Or.inl eq.symm))))
      (fun eq => hm.ind hh (eq ▸ hd) hp.1)
      (fun eq => hm.ind hd (eq ▸ hh) dp.1)
      (fun eq => hl (Or.inl (mem_insert.mpr (Or.inl eq))))
  intro a b ha
  by_contra! h
  rcases hm.ve ha with hx | hx
  · exact aux a b hx ha h.1 h.2
  · exact aux b a hx ha.symm h.2 h.1

omit [Fintype V] in
theorem merge_active (H : Hyp G) (hm : Min G D) (hh : h ∈ D) (hd : d ∈ D)
    (hy : G.Adj h y) (dy : G.Adj d y) (ne : h ≠ d) :
    ∃ t ∈ D, G.Adj t y ∧ ∃ p, Priv G D t p ∧ Active G D p := by
  by_contra! hn
  have hc := H.le hm (show Good G (merged G D y) from ⟨merge_ind hm.ind y,merge_ve H hm hn⟩)
  let F := D.filter fun t => ¬ G.Adj t y
  have sub : F ⊆ (D.erase h).erase d := by
    intro t ht
    obtain ⟨ht,ha⟩ := mem_filter.mp ht
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,
      mem_erase.mpr ⟨by rintro rfl; contradiction,ht⟩⟩
  have h₁ := card_le_card sub
  have h₂ := card_insert_le y F
  have h₃ := card_erase_add_one hh
  have h₄ := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hd⟩)
  change D.card ≤ (insert y F).card at hc
  omega

omit [Fintype V] in
theorem efficient (H : Hyp G) (hm : Min G D)
    (hn : ∀ h ∈ D, ∀ x, Priv G D h x → ¬ Active G D x) : Eff G D := by
  have one (x : V) (hx : x ∉ D) (hit : Hit G D x) : ∃ h ∈ D, Priv G D h x := by
    obtain ⟨d,hd,ha⟩ := hit.resolve_left hx
    refine ⟨d,hd,ha.symm,fun t ht he => ?_⟩
    by_contra ne
    obtain ⟨u,hu,_,p,hp,hq⟩ := merge_active H hm ht hd he ha.symm ne
    exact hn u hu p hp hq
  refine ⟨hm,fun x hx => one x hx ?_⟩
  by_contra hno
  obtain ⟨y,_,ha,_⟩ := H.deg x
  have hy := (hm.ve ha).resolve_left hno
  obtain ⟨d,hd,hp⟩ := one y (fun h => hno (Or.inr ⟨y,h,ha⟩)) hy
  exact hn d hd y hp ⟨x,ha.symm,hno⟩

end
end G8
