import GBlockGood

namespace G8.Block
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C a b x z y t : V}

variable (K : Env G D)
include K

private theorem rotated_batch (r : Tri G D A B C a b x z y t) :
    Batch G D {a,z,y} {A,B,C} {a,z,y} := by
  let T : Finset V := {a,z,y}
  have ha : a ∈ T := by simp [T]
  have hz : z ∈ T := by simp [T]
  have hy : y ∈ T := by simp [T]
  have p := K.one r.e.p ha
  have q := K.one r.g.p hz
  have s := K.one r.f.q hy
  have pq := K.cross p q r.e (.inr (by simpa using r.xz)) (.inl (.inl ha))
  have ps := K.cross p s r.f (.inl (by simpa using r.ab.symm)) (.inr (.inl hy))
  have qs := K.cross q s r.g (.inr (by simpa using r.yt.symm)) (.inl (.inl hz))
  simpa only [singleton_union,T] using p.join (q.join s qs) (pq.join ps)

private theorem rotated_hit (r : Tri G D A B C a b x z y t)
    (pa : Pair G D A a b) (pb : Pair G D B x z) (pc : Pair G D C y t) :
    ∀ u, Hit G (swap D {A,B,C} {a,z,y}) u := by
  let T : Finset V := {a,z,y}
  let L : Finset V := {A,B,C}
  have ha : a ∈ T := by simp [T]
  have hz : z ∈ T := by simp [T]
  have hy : y ∈ T := by simp [T]
  have full : ∀ M ∈ L, Full G T M := by
    intro M hm i hi
    simp only [L,mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · rcases pa.all i hi with rfl | rfl
      · exact .inl ha
      · exact .inr ⟨y,hy,r.f.adj⟩
    · rcases pb.all i hi with rfl | rfl
      · exact .inr ⟨a,ha,r.e.adj.symm⟩
      · exact .inl hz
    · rcases pc.all i hi with rfl | rfl
      · exact .inl hy
      · exact .inr ⟨z,hz,r.g.adj.symm⟩
  intro u
  by_cases hd : u ∈ D
  · by_cases hl : u ∈ L
    · exact swap_hit ((rotated_batch K r).hit u hl)
    · exact .inl (mem_union_left _ (mem_sdiff.mpr ⟨hd,hl⟩))
  obtain ⟨M,hm,hp⟩ := K.e.2 u hd
  by_cases hl : M ∈ L
  · exact swap_hit (full M hl u hp.1)
  · exact .inr ⟨M,mem_union_left _ (mem_sdiff.mpr ⟨hm,hl⟩),hp.1.symm⟩

theorem Env.rotated_eff (oe : ∀ {S}, Min G S → (∀ u, Hit G S u) → Eff G S)
    (r : Tri G D A B C a b x z y t)
    (pa : Pair G D A a b) (pb : Pair G D B x z) (pc : Pair G D C y t) :
    Eff G (swap D {A,B,C} {a,z,y}) := by
  have P := rotated_batch K r
  have good := K.good P (Subset.refl _) (fun _ h => .inl h)
  have size := K.size P P.sub
  have sub : ({A,B,C} : Finset V).card = 3 := by
    simp [K.sep r.e,K.sep r.f,K.sep r.g]
  have st : ({a,z,y} : Finset V).card = 3 := by
    simp [K.diff pa.p pb.q (K.sep r.e), K.diff pa.p pc.p (K.sep r.f),
      K.diff pb.q pc.p (K.sep r.g)]
  exact oe (K.h.tight K.e.1 good (by omega)) (rotated_hit K r pa pb pc)

theorem Env.rotated_bound (oe : ∀ {S}, Min G S → (∀ u, Hit G S u) → Eff G S)
    (r : Tri G D A B C a b x z y t)
    (pa : Pair G D A a b) (pb : Pair G D B x z) (pc : Pair G D C y t) :
    ∀ i, G.Adj a i → i = A ∨ i = x := by
  intro i ai
  by_cases im : i ∈ D
  · exact .inl (K.owner ⟨im,ai.symm⟩ pa.p)
  obtain ⟨M,hm,hp⟩ := K.e.2 i im
  have p : Pt G D M i := ⟨hm,hp.1⟩
  by_cases hm' : M ∈ ({A,B,C} : Finset V)
  · simp only [mem_insert,mem_singleton] at hm'
    rcases hm' with rfl | rfl | rfl
    · exact (K.same pa.p p ai).elim
    · exact .inr (K.uniq ⟨pa.p,p,ai⟩ r.e).2
    · exact (r.ab (K.uniq ⟨pa.p,p,ai⟩ r.f).1).elim
  have E := K.rotated_eff oe r pa pb pc
  have am : a ∈ swap D {A,B,C} {a,z,y} := mem_union_right _ (mem_insert_self ..)
  have mm : M ∈ swap D {A,B,C} {a,z,y} := mem_union_left _ (mem_sdiff.mpr ⟨hm,hm'⟩)
  obtain ⟨_,_,hi⟩ := E.2 i (fun h => E.1.ind am h ai)
  exact (K.nc pa.p hm ((hi.2 am ai).trans (hi.2 mm hp.1).symm)).elim

end G8.Block
