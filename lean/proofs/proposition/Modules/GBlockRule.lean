import GBlockGood
import GShort

namespace G8.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

theorem Env.retained (K : Env G D) {L T : Finset V} (P : Batch G D T L T)
    (lt : L.card < T.card) (priv : ∀ a ∈ T, ∃ b, Priv G (swap D L T) a b) :
    ∃ E ∈ D, ∀ i, G.Adj E i → ∃ t ∈ T, G.Adj t i := by
  by_contra! h
  have hm : Min G (swap D L T) := by
    refine ⟨K.good P (Subset.refl _) (fun _ h => Or.inl h),?_⟩
    intro E hE
    rcases mem_union.mp hE with he|he
    · obtain ⟨hd,_⟩ := mem_sdiff.mp he
      obtain ⟨i,hi,hf⟩ := h E hd
      refine ⟨i,hi,?_⟩
      intro t ht hti
      rcases mem_union.mp ht with th|th
      · exact K.owner ⟨(mem_sdiff.mp th).1,hti⟩ ⟨hd,hi⟩
      · exact (hf t th hti).elim
    · exact priv E he
  have hsize := K.size P P.sub
  have heq := K.h.eq K.e.1 hm
  omega

theorem Env.closePair (K : Env G D) (e : Edge G D A B a x)
    (pz : Pt G D B z) (xz : x ≠ z) (pi : Pt G D E u) (pj : Pt G D E v)
    (ai : G.Adj a u) (zj : G.Adj z v) : u = v := by
  by_contra uv
  have be := K.sep (Edge.mk pz pj zj)
  exact K.h.girth.no7 e.adj e.q.adj.symm pz.adj zj pj.adj.symm pi.adj ai.symm
    (K.nc e.p e.q.mem) xz (K.nc pj e.q.mem).symm (K.nc pz pi.mem)
    (Ne.symm uv) (K.nc e.p pi.mem).symm (K.diff pi e.q be.symm)

theorem Env.oneSide (K : Env G D) (e : Edge G D A B a x)
    (pz : Pt G D B z) (xz : x ≠ z) (pi : Pt G D E u) (pj : Pt G D E v)
    (hi : G.Adj a u ∨ G.Adj z u) (hj : G.Adj a v ∨ G.Adj z v) : u = v := by
  rcases hi with h|h <;> rcases hj with k|k
  · exact (K.uniq ⟨e.p,pi,h⟩ ⟨e.p,pj,k⟩).2
  · exact K.closePair e pz xz pi pj h k
  · exact (K.closePair e pz xz pj pi k h).symm
  · exact (K.uniq ⟨pz,pi,h⟩ ⟨pz,pj,k⟩).2

theorem Env.bipart (K : Env G D) (hE : E ∈ D) (P Q : V → Prop)
    (hp : ∀ {u v}, Pt G D E u → Pt G D E v → P u → P v → u = v)
    (hq : ∀ {u v}, Pt G D E u → Pt G D E v → Q u → Q v → u = v)
    (hc : ∀ i, G.Adj E i → P i ∨ Q i) :
    ∃ u v, Pair G D E u v ∧ P u ∧ Q v := by
  have mk (u v : V) (pu : Pt G D E u) (pv : Pt G D E v) (uv : u ≠ v)
      (p : P u) (q : Q v) : Pair G D E u v := by
    refine ⟨pu,pv,uv,fun i hi => ?_⟩
    exact (hc i hi).imp (fun h => hp ⟨hE,hi⟩ pu h p) (fun h => hq ⟨hE,hi⟩ pv h q)
  obtain ⟨i,j,hi,hj,ij⟩ := K.h.deg E
  have pi : Pt G D E i := ⟨hE,hi⟩
  have pj : Pt G D E j := ⟨hE,hj⟩
  rcases hc i hi with h|h <;> rcases hc j hj with k|k
  · exact (ij (hp pi pj h k)).elim
  · exact ⟨i,j,mk i j pi pj ij h k,h,k⟩
  · exact ⟨j,i,mk j i pj pi ij.symm k h,k,h⟩
  · exact (ij (hq pi pj h k)).elim

end
end G8.Block
