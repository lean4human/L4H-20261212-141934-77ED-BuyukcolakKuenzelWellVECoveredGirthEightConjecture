import GDemand

namespace G8.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

theorem Env.otherPt (K : Env G D) (p : Pt G D A a) :
    ∃ b, Pt G D A b ∧ a ≠ b := by
  obtain ⟨i,j,hi,hj,ij⟩ := K.h.deg A
  by_cases h : a = i
  · exact ⟨j,⟨p.mem,hj⟩,h ▸ ij⟩
  exact ⟨i,⟨p.mem,hi⟩,h⟩

theorem extendPair (p : Pt G D A a) (q : Pt G D A b) (ab : a ≠ b) :
    Pair G D A a b ∨ ∃ c, Pt G D A c ∧ a ≠ c ∧ b ≠ c := by
  by_cases h : ∀ i, G.Adj A i → i = a ∨ i = b
  · exact .inl ⟨p,q,ab,h⟩
  push Not at h
  obtain ⟨c,hc,ca,cb⟩ := h
  exact .inr ⟨c,⟨p.mem,hc⟩,ca.symm,cb.symm⟩

theorem Env.firstPair (K : Env G D) [Nonempty V] :
    ∃ A a b, Pair G D A a b := by
  have hd : D.Nonempty := by
    obtain ⟨p⟩ := ‹Nonempty V›
    by_cases hp : p ∈ D
    · exact ⟨p,hp⟩
    obtain ⟨i,hi,_⟩ := K.e.2 p hp
    exact ⟨i,hi⟩
  obtain ⟨A,hA⟩ := hd
  obtain ⟨a,b,ha,hb,ab⟩ := K.h.deg A
  obtain ⟨B,x,e⟩ := K.extendEdge ⟨hA,ha⟩
  obtain ⟨C,y,f⟩ := K.extendEdge ⟨hA,hb⟩
  by_cases h : ∃ u v, Edge G D B C u v
  · obtain ⟨z,t,g⟩ := h
    have r := K.completeTri e f ab g
    rcases extendPair f.q g.q r.yt with p|⟨w,pw,yw,tw⟩
    · exact ⟨C,y,t,p⟩
    obtain ⟨E,u,v,p,_⟩ := K.demand r pw yw tw
    exact ⟨E,u,v,p⟩
  obtain ⟨z,pz,xz⟩ := K.otherPt e.q
  obtain ⟨w,pw,yw⟩ := K.otherPt f.q
  have no : ∀ i j, G.Adj B i → G.Adj C j → ¬ G.Adj i j :=
    fun i j hi hj he => h ⟨i,j,⟨e.q.mem,hi⟩,⟨f.q.mem,hj⟩,he⟩
  obtain ⟨E,u,v,p,_⟩ := K.exchange e f ab pz pw xz yw
    (no x w e.q.adj pw.adj) (fun he => no z y pz.adj f.q.adj he.symm)
    (apart (K.one pz (by simp)) (K.one pw (by simp)) no)
  exact ⟨E,u,v,p⟩

theorem Env.triangle (K : Env G D) (p : Pair G D A a b) :
    ∃ B C x z y t, Tri G D A B C a b x z y t := by
  obtain ⟨B,x,e⟩ := K.extendEdge p.p
  obtain ⟨C,y,f⟩ := K.extendEdge p.q
  by_cases h : ∃ u v, Edge G D B C u v
  · obtain ⟨z,t,g⟩ := h
    exact ⟨B,C,x,z,y,t,K.completeTri e f p.pq g⟩
  have no : ∀ i j, G.Adj B i → G.Adj C j → ¬ G.Adj i j :=
    fun i j hi hj he => h ⟨i,j,⟨e.q.mem,hi⟩,⟨f.q.mem,hj⟩,he⟩
  let T : Finset V := {x,y}
  have P : Batch G D T {B,C} T := by
    have X := K.one e.q (show x ∈ T by simp [T])
    have Y := K.one f.q (show y ∈ T by simp [T])
    simpa only [singleton_union,T] using X.join Y (apart X Y no)
  have i := K.sep e
  have j := K.sep f
  have k := K.fork e f p.pq
  have ne := K.diff e.q f.q k
  exfalso
  refine K.save (U := {A,B,C}) P (by simp) (by
    intro m hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact p.p.mem
    · exact e.q.mem
    · exact f.q.mem) ?_
    (by simp [T,i,j,k,ne])
  intro I hI
  rcases mem_insert.mp hI with rfl|hm
  · right
    intro l hl
    rcases p.all l hl with rfl|rfl
    · exact .inr ⟨x,by simp [T],e.adj⟩
    · exact .inr ⟨y,by simp [T],f.adj⟩
  exact .inl hm

end
end G8.Block
