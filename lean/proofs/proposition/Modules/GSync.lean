import GSyncCover
import GShort
import GEff

namespace G8.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D S : Finset V}
  {A C a b y H J u w i j : V} {v : V → V}

namespace Exchange

theorem no_cross (E : Exchange G D A C a b y S v) (K : Env G D)
    (hH : H ∈ S) (hJ : J ∈ S) : ¬G.Adj (v H) (v J) := by
  intro hv
  obtain ⟨u,_,p,au,_⟩ := E.choice H hH
  obtain ⟨t,_,q,at',_⟩ := E.choice J hJ
  have hj := K.sep (Edge.mk p.q q.q hv)
  exact K.h.girth.no7 p.q.adj.symm p.p.adj au.symm at' q.p.adj.symm q.q.adj hv.symm
    p.pq.symm (K.nc E.pa.p p.p.mem).symm (K.diff p.p q.p hj)
    (K.nc E.pa.p q.p.mem) q.pq (K.nc p.q q.p.mem).symm (K.nc q.q p.p.mem)

theorem selected (E : Exchange G D A C a b y S v) (K : Env G D) :
    Ind G (picked a y S v) := by
  have ay : ¬ G.Adj a y := fun h =>
    E.pa.pq (K.uniq ⟨E.pa.p,E.f.q,h⟩ E.f).1
  have av : ∀ H ∈ S, ¬G.Adj a (v H) := by
    intro H hH he
    obtain ⟨_,_,p,au,_⟩ := E.choice H hH
    exact p.pq (K.uniq (Edge.mk E.pa.p p.p au) ⟨E.pa.p,p.q,he⟩).2
  have yv : ∀ H ∈ S, ¬G.Adj y (v H) := by
    intro H hH he
    obtain ⟨_,_,p,_,hw,nw,wv⟩ := E.choice H hH
    exact nw (K.uniq (Edge.mk E.f.q p.q he) ⟨⟨E.f.q.mem,hw⟩,p.q,wv⟩).1
  intro x z hx hz h
  simp only [picked,mem_insert,mem_image] at hx hz
  rcases hx with rfl|rfl|⟨i,hi,rfl⟩ <;> rcases hz with rfl|rfl|⟨j,hj,rfl⟩
  · exact h.ne rfl
  · exact ay h
  · exact av _ hj h
  · exact ay h.symm
  · exact h.ne rfl
  · exact yv _ hj h
  · exact av _ hi h.symm
  · exact yv _ hi h.symm
  · exact E.no_cross K hi hj h

theorem independent (E : Exchange G D A C a b y S v) (K : Env G D) :
    Ind G (result D A C a y S v) := by
  have sep : ∀ x ∈ D \ removed A C S, ∀ z ∈ picked a y S v, ¬G.Adj x z := by
    intro x hx z hz h
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hx
    have p : Pt G D x z := ⟨hd,h⟩
    apply hn
    simp only [removed,mem_insert]
    simp only [picked,mem_insert,mem_image] at hz
    rcases hz with rfl|rfl|⟨i,hi,rfl⟩
    · exact .inl (K.owner p E.pa.p)
    · exact .inr (.inl (K.owner p E.f.q))
    obtain ⟨_,_,q,_⟩ := E.choice i hi
    exact .inr (.inr ((K.owner q.q p) ▸ hi))
  intro x z hx hz
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hz with hz|hz
  · exact K.e.1.ind (mem_sdiff.mp hx).1 (mem_sdiff.mp hz).1
  · exact sep _ hx _ hz
  · exact fun h => sep _ hz _ hx h.symm
  · exact E.selected K hx hz

end Exchange

theorem Env.sync [Fintype V] (K : Env G D) (pa : Pair G D A a b) (f : Edge G D A C b y)
    (links : ∀ w, G.Adj C w → y ≠ w →
      ∃ H u v, Pair G D H u v ∧ G.Adj a u ∧ G.Adj w v) :
    ∀ i, G.Adj y i → i = C ∨ i = b := by
  obtain ⟨S,v,E⟩ := K.exchange_exists pa f links
  have good : Good G (Exchange.result D A C a y S v) :=
    ⟨E.independent K,fun x _ _ => .inl (E.dominates K x)⟩
  have hm := K.h.tight K.e.1 good (le_antisymm (E.le K) (K.h.le K.e.1 good))
  have he := ordinary_eff K.h hm (E.dominates K)
  exact fun _ hi => E.neighbor K he hi

end
end G8.Block
