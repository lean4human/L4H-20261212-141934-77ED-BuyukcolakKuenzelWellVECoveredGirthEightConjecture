import GBlockExchange

namespace G8.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

theorem Env.extendEdge (K : Env G D) (pa : Pt G D A a) :
    ∃ B x, Edge G D A B a x := by
  obtain ⟨i,j,hi,hj,ij⟩ := K.h.deg a
  have ht : ∃ x, G.Adj a x ∧ x ≠ A := by
    by_cases h : i = A
    · exact ⟨j,hj,fun e => ij (h.trans e.symm)⟩
    exact ⟨i,hi,h⟩
  obtain ⟨x,hx,ne⟩ := ht
  have h : x ∉ D := fun h => ne (K.owner ⟨h,hx.symm⟩ pa)
  obtain ⟨B,hB,hp⟩ := K.e.2 x h
  exact ⟨B,x,pa,⟨hB,hp.1⟩,hx⟩

theorem Env.distinctEnd (K : Env G D) (e : Edge G D A B a x)
    (f : Edge G D A C b y) (ab : a ≠ b) (g : Edge G D B C z t) : x ≠ z := by
  rintro rfl
  by_cases h : y = t
  · subst t
    exact K.no5 e.p.adj e.adj g.adj f.adj.symm f.p.adj.symm
      (K.nc e.q e.p.mem).symm (K.diff e.p f.q (K.sep f)) (K.diff e.q f.p (K.sep e).symm)
      (K.nc f.q e.p.mem) ab.symm
  exact K.h.girth.no7 e.p.adj e.adj g.adj g.q.adj.symm f.q.adj f.adj.symm f.p.adj.symm
    (K.nc e.q e.p.mem).symm (K.diff e.p g.q (K.sep f)) (K.nc e.q f.q.mem)
    (Ne.symm h) (K.nc f.p f.q.mem).symm (K.nc f.q e.p.mem) ab.symm

theorem Env.completeTri (K : Env G D) (e : Edge G D A B a x)
    (f : Edge G D A C b y) (ab : a ≠ b) (g : Edge G D B C z t) :
    Tri G D A B C a b x z y t :=
  ⟨e,f,g,ab,K.distinctEnd e f ab g,K.distinctEnd f e ab.symm g.rev⟩

theorem Env.demand (K : Env G D) (r : Tri G D A B C a b x z y t)
    (pw : Pt G D C w) (yw : y ≠ w) (tw : t ≠ w) :
    ∃ E u v, Pair G D E u v ∧ ((G.Adj a u ∧ G.Adj w v) ∨
      (G.Adj z u ∧ G.Adj b v)) := by
  have xw : ¬G.Adj x w := fun h => r.xz (K.uniq ⟨r.e.q,pw,h⟩ r.g).1
  have yz : ¬G.Adj y z := fun h => r.yt (K.uniq ⟨r.g.p,r.f.q,h.symm⟩ r.g).2
  have cr : Cross G {a,b,z,w} {B} {z} {C} {w} :=
    K.cross (K.one r.g.p (by simp)) (K.one pw (by simp)) r.g
      (.inr (by simpa using tw)) (.inl (.inl (by simp)))
  obtain ⟨E,u,v,p,h,k⟩ := K.exchange r.e r.f r.ab r.g.p pw r.xz yw xw yz cr
  refine ⟨E,u,v,p,?_⟩
  rcases h with h|h <;> rcases k with k|k
  · exact (r.ab (K.uniq ⟨r.e.p,p.p,h⟩ ⟨r.f.p,p.q,k⟩).1).elim
  · exact .inl ⟨h,k⟩
  · exact .inr ⟨h,k⟩
  · exact (p.pq (K.closePair r.g pw tw p.p p.q h k)).elim

end
end G8.Block
