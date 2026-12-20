import GTwoPairs
import GSync
import GNine

namespace G8.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

theorem Env.finish [Fintype V] [Nonempty V] (K : Env G D) (n : NoNine G D) :
    False := by
  obtain ⟨A,B,C,a,b,x,z,y,t,r,p,q⟩ := K.twoPairs
  rcases extendPair r.f.q r.g.q r.yt with s|⟨w,pw,yw,tw⟩
  · exact n r p q s
  obtain ⟨E,u,v,s,au,wv⟩ := K.links n r p q w pw.adj yw
  obtain ⟨F,i,j,d,xi,wj⟩ := K.links n r.turn q p w pw.adj tw
  have R : Tri G D E A C u v a b w y :=
    ⟨⟨s.p,p.p,au.symm⟩,⟨s.q,pw,wv.symm⟩,r.f,s.pq,p.pq,yw.symm⟩
  have jv : j = v := (K.sync s R.f (K.links n R s p) j wj).resolve_left (K.nc d.q pw.mem)
  subst j
  have fe := K.owner d.q s.q
  subst F
  have iu := (s.all i d.p.adj).resolve_right d.pq
  subst i
  exact K.no3 r.e.adj xi au.symm

theorem impossible [Fintype V] {G : SimpleGraph V} (H : Hyp G) (hc : G.Connected)
    (h8 : ∃ v : V, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 8) : False := by
  let : Nonempty V := hc.nonempty
  obtain ⟨D,he⟩ := exists_eff H
  have K : Env G D := ⟨H,he,H.girth.no3,H.girth.no4,H.girth.no5,H.girth.no6⟩
  exact K.finish (fun _ _ _ _ _ _ _ _ _ => K.noNine hc h8)

end
end G8.Block
