import GNineRegion
import GEff

namespace G8.Block
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C a b x z y t : V}

theorem Env.noNine [Fintype V] (K : Env G D) (hc : G.Connected)
    (h8 : ∃ v : V, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 8)
    (r : Tri G D A B C a b x z y t)
    (pa : Pair G D A a b) (pb : Pair G D B x z) (pc : Pair G D C y t) : False := by
  have h := K.ring9 hc (fun {_} hm hd => ordinary_eff K.h hm hd) r pa pb pc
  have lim := card_le_univ (({A,a,b} ∪ {B,x,z} ∪ {C,y,t}) : Finset V)
  rw [K.count9 r pa pb pc,card_eight hc h8 h] at lim
  omega

end G8.Block
