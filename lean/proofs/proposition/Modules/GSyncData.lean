import GBlockBase

namespace G8.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D S : Finset V}
  {A C a b y H J u w i j : V} {v : V → V}

structure Exchange (G : SimpleGraph V) (D : Finset V) (A C a b y : V)
    (S : Finset V) (v : V → V) : Prop where
  pa : Pair G D A a b
  f : Edge G D A C b y
  choice : ∀ H ∈ S, ∃ u w, Pair G D H u (v H) ∧ G.Adj a u ∧
    G.Adj C w ∧ y ≠ w ∧ G.Adj w (v H)
  covers : ∀ w, G.Adj C w → y ≠ w → ∃ H ∈ S, G.Adj w (v H)

theorem Env.exchange_exists (K : Env G D) (pa : Pair G D A a b) (f : Edge G D A C b y)
    (links : ∀ w, G.Adj C w → y ≠ w →
      ∃ H u v, Pair G D H u v ∧ G.Adj a u ∧ G.Adj w v) :
    ∃ S v, Exchange G D A C a b y S v := by
  let L := fun H v => ∃ u w, Pair G D H u v ∧ G.Adj a u ∧
    G.Adj C w ∧ y ≠ w ∧ G.Adj w v
  let S := D.filter fun H => ∃ v, L H v
  have opt (H : V) : ∃ v, H ∈ S → L H v := by
    by_cases h : H ∈ S
    · obtain ⟨v,hv⟩ := (mem_filter.mp h).2
      exact ⟨v,fun _ => hv⟩
    · exact ⟨a,fun k => (h k).elim⟩
  choose v hv using opt
  refine ⟨S,v,pa,f,hv,?_⟩
  intro w hw nw
  obtain ⟨H,u,x,p,au,wx⟩ := links w hw nw
  have hs : H ∈ S := mem_filter.mpr ⟨p.p.mem,x,u,w,p,au,hw,nw,wx⟩
  obtain ⟨_,_,q,_,hr,_,he⟩ := hv H hs
  have eq := (K.uniq (Edge.mk ⟨f.q.mem,hw⟩ p.q wx) ⟨⟨f.q.mem,hr⟩,q.q,he⟩).2
  exact ⟨H,hs,eq ▸ wx⟩

namespace Exchange

def removed (A C : V) (S : Finset V) := insert A (insert C S)

def picked (a y : V) (S : Finset V) (v : V → V) := insert a (insert y (S.image v))

def result (D : Finset V) (A C a y : V) (S : Finset V) (v : V → V) :=
  (D \ removed A C S) ∪ picked a y S v

theorem subset (E : Exchange G D A C a b y S v) : removed A C S ⊆ D := by
  refine insert_subset E.pa.p.mem (insert_subset E.f.q.mem ?_)
  intro H hH
  obtain ⟨_,_,p,_⟩ := E.choice H hH
  exact p.p.mem

theorem le (E : Exchange G D A C a b y S v) (K : Env G D) :
    (result D A C a y S v).card ≤ D.card := by
  have ha : A ∉ S := by
    intro h
    obtain ⟨_,_,p,au,_⟩ := E.choice A h
    exact K.same E.pa.p p.p au
  have hc : C ∉ S := by
    intro h
    obtain ⟨_,_,p,_,hw,_,wv⟩ := E.choice C h
    exact K.same ⟨E.f.q.mem,hw⟩ p.q wv
  have r : (removed A C S).card = S.card + 2 := by
    simp [removed,ha,hc,K.sep E.f]
  have l : (picked a y S v).card ≤ S.card + 2 := by
    have l₁ := card_insert_le a (insert y (S.image v))
    have l₂ := card_insert_le y (S.image v)
    have l₃ : (S.image v).card ≤ S.card := card_image_le
    unfold picked
    omega
  refine le_trans (card_union_le _ _) ?_
  rw [card_sdiff_of_subset E.subset]
  have := card_le_card E.subset
  omega

end Exchange
end
end G8.Block
