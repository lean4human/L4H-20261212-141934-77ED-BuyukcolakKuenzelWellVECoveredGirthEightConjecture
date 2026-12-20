import GBase

namespace G8.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

structure Env (G : SimpleGraph V) (D : Finset V) : Prop where
  h : Hyp G
  e : Eff G D
  no3 : ∀ {a b c : V}, G.Adj a b → G.Adj b c → G.Adj c a → False
  no4 : ∀ {a b c d : V}, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False
  no5 : ∀ {a b c d e : V}, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a → a ≠ c → b ≠ d → c ≠ e → d ≠ a → e ≠ b → False
  no6 : ∀ {a b c d e f : V}, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e f → G.Adj f a → a ≠ c → b ≠ d → c ≠ e → d ≠ f → e ≠ a → f ≠ b → False

structure Pt (G : SimpleGraph V) (D : Finset V) (A a : V) : Prop where
  mem : A ∈ D
  adj : G.Adj A a

structure Edge (G : SimpleGraph V) (D : Finset V) (A B a b : V) : Prop where
  p : Pt G D A a
  q : Pt G D B b
  adj : G.Adj a b

theorem Edge.rev (e : Edge G D A B a b) : Edge G D B A b a :=
  ⟨e.q,e.p,e.adj.symm⟩

theorem Env.out (K : Env G D) (p : Pt G D A a) : a ∉ D :=
  fun h => K.e.1.ind p.mem h p.adj

theorem Env.owner (K : Env G D) (p : Pt G D A a) (q : Pt G D B a) : A = B := by
  obtain ⟨_,_,h⟩ := K.e.2 a (K.out p)
  exact (h.2 p.mem p.adj).trans (h.2 q.mem q.adj).symm

theorem Env.diff (K : Env G D) (p : Pt G D A a) (q : Pt G D B b) (hne : A ≠ B) : a ≠ b :=
  fun h => hne (K.owner (h ▸ p) q)

theorem Env.nc (K : Env G D) (p : Pt G D A a) (h : B ∈ D) : a ≠ B :=
  fun he => K.out p (he.symm ▸ h)

theorem Env.same (K : Env G D) (p : Pt G D A a) (q : Pt G D A b) : ¬G.Adj a b :=
  fun h => K.no3 p.adj h q.adj.symm

theorem Env.sep (K : Env G D) (e : Edge G D A B a b) : A ≠ B :=
  fun h => K.same (h ▸ e.p) e.q e.adj

theorem Env.uniq (K : Env G D) (e : Edge G D A B a b)
    (f : Edge G D A B x y) : a = x ∧ b = y := by
  by_cases h : a = x
  · subst x
    refine ⟨rfl, Classical.byContradiction fun hby => ?_⟩
    exact K.no4 e.adj e.q.adj.symm f.q.adj f.adj.symm (K.nc e.p e.q.mem) hby
  by_cases hy : b = y
  · subst y
    exact (K.no4 e.adj f.adj.symm f.p.adj.symm e.p.adj h (K.nc e.q e.p.mem)).elim
  exact (K.no6 e.p.adj e.adj e.q.adj.symm f.q.adj f.adj.symm f.p.adj.symm
    (K.nc e.q e.p.mem).symm (K.nc e.p e.q.mem) hy (K.nc f.p f.q.mem).symm
    (K.nc f.q f.p.mem) (Ne.symm h)).elim

theorem Env.fork (K : Env G D) (e : Edge G D A B a b)
    (f : Edge G D A C x y) (hne : a ≠ x) : B ≠ C := by
  rintro rfl
  exact hne (K.uniq e f).1

structure Tri (G : SimpleGraph V) (D : Finset V) (A B C a b x z y t : V) : Prop where
  e : Edge G D A B a x
  f : Edge G D A C b y
  g : Edge G D B C z t
  ab : a ≠ b
  xz : x ≠ z
  yt : y ≠ t

theorem Tri.rot (r : Tri G D A B C a b x z y t) : Tri G D B C A z x t y a b :=
  ⟨r.g,r.e.rev,r.f.rev,r.xz.symm,r.yt.symm,r.ab⟩

theorem Tri.turn (r : Tri G D A B C a b x z y t) : Tri G D B A C x z a b t y :=
  ⟨r.e.rev,r.g,r.f,r.xz,r.ab,r.yt.symm⟩

structure Pair (G : SimpleGraph V) (D : Finset V) (A a b : V) : Prop where
  p : Pt G D A a
  q : Pt G D A b
  pq : a ≠ b
  all : ∀ i, G.Adj A i → i = a ∨ i = b

theorem Pair.rev (p : Pair G D A a b) : Pair G D A b a :=
  ⟨p.q,p.p,p.pq.symm,fun i hi => (p.all i hi).symm⟩

end
end G8.Block
