import GNineCycle
import GNineSwap

namespace G8.Block
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C a b x z y t : V}

theorem Pair.size3 (p : Pair G D A a b) : ({A,a,b} : Finset V).card = 3 := by
  simp [p.p.adj.ne,p.q.adj.ne,p.pq]

theorem Env.apart3 (K : Env G D) (p : Pair G D A a b) (q : Pair G D B x z)
    (ne : A ≠ B) : Disjoint ({A,a,b} : Finset V) {B,x,z} := by
  simp
  exact ⟨⟨ne.symm,(K.nc p.p q.p.mem).symm,(K.nc p.q q.p.mem).symm⟩,
    ⟨K.nc q.p p.p.mem,K.diff q.p p.p ne.symm,K.diff q.p p.q ne.symm⟩,
    K.nc q.q p.p.mem,K.diff q.q p.p ne.symm,K.diff q.q p.q ne.symm⟩

theorem Env.count9 (K : Env G D) (r : Tri G D A B C a b x z y t)
    (pa : Pair G D A a b) (pb : Pair G D B x z) (pc : Pair G D C y t) :
    (({A,a,b} ∪ {B,x,z} ∪ {C,y,t}) : Finset V).card = 9 := by
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨K.apart3 pa pc (K.sep r.f),K.apart3 pb pc (K.sep r.g)⟩),
    card_union_of_disjoint (K.apart3 pa pb (K.sep r.e)),pa.size3,pb.size3,pc.size3]

theorem Env.ring9 (K : Env G D) (hc : G.Connected)
    (oe : ∀ {S}, Min G S → (∀ u, Hit G S u) → Eff G S)
    (r : Tri G D A B C a b x z y t)
    (pa : Pair G D A a b) (pb : Pair G D B x z) (pc : Pair G D C y t) :
    G.IsCycles := by
  have ha := K.rotated_bound oe r pa pb pc
  have hz := K.rotated_bound oe r.rot pb.rev pc.rev pa
  have hy := K.rotated_bound oe r.rot.rot pc pa.rev pb.rev
  have hx := K.rotated_bound oe r.turn pb pa pc.rev
  have hb := K.rotated_bound oe r.turn.rot pa.rev pc pb
  have ht := K.rotated_bound oe r.turn.rot.rot pc.rev pb.rev pa.rev
  let S : Finset V := {A,a,b} ∪ {B,x,z} ∪ {C,y,t}
  have block : ∀ u ∈ S, (G.neighborSet u).ncard = 2 ∧ ∀ j, G.Adj u j → j ∈ S := by
    have pair2 (u i k : V) (hi : i ∈ S) (hk : k ∈ S)
        (ne : i ≠ k) (ei : G.Adj u i) (ek : G.Adj u k)
        (all : ∀ j, G.Adj u j → j = i ∨ j = k) :
        (G.neighborSet u).ncard = 2 ∧ ∀ j, G.Adj u j → j ∈ S :=
      ⟨two_neighbors ne ei ek all,fun j ej => (all j ej).elim (fun e => e.symm ▸ hi)
        (fun e => e.symm ▸ hk)⟩
    intro u hu
    simp only [S,mem_union,mem_insert,mem_singleton] at hu
    rcases hu with ((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
    · exact pair2 _ _ _ (by simp [S]) (by simp [S]) pa.pq pa.p.adj pa.q.adj pa.all
    · exact pair2 _ _ _ (by simp [S]) (by simp [S]) (K.nc pb.p pa.p.mem).symm
        pa.p.adj.symm r.e.adj ha
    · exact pair2 _ _ _ (by simp [S]) (by simp [S]) (K.nc pc.p pa.p.mem).symm
        pa.q.adj.symm r.f.adj hb
    · exact pair2 _ _ _ (by simp [S]) (by simp [S]) pb.pq pb.p.adj pb.q.adj pb.all
    · exact pair2 _ _ _ (by simp [S]) (by simp [S]) (K.nc pa.p pb.p.mem).symm
        pb.p.adj.symm r.e.adj.symm hx
    · exact pair2 _ _ _ (by simp [S]) (by simp [S]) (K.nc pc.q pb.p.mem).symm
        pb.q.adj.symm r.g.adj hz
    · exact pair2 _ _ _ (by simp [S]) (by simp [S]) pc.pq pc.p.adj pc.q.adj pc.all
    · exact pair2 _ _ _ (by simp [S]) (by simp [S]) (K.nc pa.q pc.p.mem).symm
        pc.p.adj.symm r.f.adj.symm hy
    · exact pair2 _ _ _ (by simp [S]) (by simp [S]) (K.nc pb.q pc.p.mem).symm
        pc.q.adj.symm r.g.adj.symm ht
  have on := propagate hc (P := fun i => i ∈ S) (show A ∈ S by simp [S])
    (fun _ _ hi e => (block _ hi).2 _ e)
  exact fun u _ => (block u (on u)).1

end G8.Block
