import GFirst

namespace G8.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

theorem Env.twoPairs (K : Env G D) [Nonempty V] :
    ∃ A B C a b x z y t, Tri G D A B C a b x z y t ∧
      Pair G D A a b ∧ Pair G D B x z := by
  obtain ⟨A,a,b,p⟩ := K.firstPair
  obtain ⟨B,C,x,z,y,t,r⟩ := K.triangle p
  rcases extendPair r.f.q r.g.q r.yt with q|⟨w,pw,yw,tw⟩
  · exact ⟨A,C,B,b,a,y,t,x,z,⟨r.f,r.e,r.g.rev,r.ab.symm,r.yt,r.xz⟩,p.rev,q⟩
  obtain ⟨E,u,v,q,links⟩ := K.demand r pw yw tw
  rcases links with ⟨au,wv⟩|⟨zu,bv⟩
  · exact ⟨A,E,C,a,b,u,v,y,w,
      ⟨⟨p.p,q.p,au⟩,r.f,⟨q.q,pw,wv.symm⟩,p.pq,q.pq,yw⟩,p,q⟩
  · exact ⟨A,E,B,b,a,v,u,x,z,
      ⟨⟨p.q,q.q,bv⟩,r.e,⟨q.p,r.g.p,zu.symm⟩,p.rev.pq,q.rev.pq,r.xz⟩,p.rev,q.rev⟩

def NoNine (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ ⦃A B C a b x z y t⦄, Tri G D A B C a b x z y t →
    Pair G D A a b → Pair G D B x z → Pair G D C y t → False

theorem Env.links (K : Env G D) (n : NoNine G D) (r : Tri G D A B C a b x z y t)
    (p : Pair G D A a b) (q : Pair G D B x z) (w : V) (hw : G.Adj C w) (yw : y ≠ w) :
    ∃ H u v, Pair G D H u v ∧ G.Adj a u ∧ G.Adj w v := by
  by_cases tw : t = w
  · subst w
    exact ⟨B,x,z,q,r.e.adj,r.g.adj.symm⟩
  obtain ⟨E,u,v,s,links⟩ := K.demand r ⟨r.f.q.mem,hw⟩ yw tw
  rcases links with h|⟨zu,bv⟩
  · exact ⟨E,u,v,s,h⟩
  · exact (n ⟨r.e,⟨p.q,s.q,bv⟩,⟨q.q,s.p,zu⟩,p.pq,q.pq,s.rev.pq⟩ p q s.rev).elim

end
end G8.Block
