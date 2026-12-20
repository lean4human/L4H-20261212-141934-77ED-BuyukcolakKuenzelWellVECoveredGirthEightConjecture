import GBlockRule

namespace G8.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

theorem Env.privateLink (K : Env G D) (e : Edge G D A B a x)
    (p : Pt G D A b) (q : Pt G D B z) (h : a ≠ b)
    (hn : ¬G.Adj x w) {U T : Finset V} (hB : B ∈ U)
    (ht : ∀ i ∈ T, i = a ∨ i = b ∨ i = z ∨ i = w) :
    Priv G (swap D U T) a x := by
  refine ⟨e.adj,?_⟩
  intro i hi hx
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨hd,hu⟩ := mem_sdiff.mp hi
    exact (hu ((K.owner e.q ⟨hd,hx⟩) ▸ hB)).elim
  rcases ht i hi with rfl|rfl|rfl|rfl
  · rfl
  · exact (h (K.uniq e ⟨p,e.q,hx⟩).1).elim
  · exact (K.same q e.q hx).elim
  · exact (hn hx.symm).elim

theorem Env.privateCtr (K : Env G D) (pz : Pt G D B z) {U T : Finset V}
    (ht : ∀ i ∈ T, G.Adj B i → i = z) : Priv G (swap D U T) z B := by
  refine ⟨pz.adj.symm,?_⟩
  intro i hi he
  rcases mem_union.mp hi with hi|hi
  · exact (K.e.1.ind (mem_sdiff.mp hi).1 pz.mem he).elim
  · exact ht i hi he.symm

theorem Env.exchange (K : Env G D) (e : Edge G D A B a x)
    (f : Edge G D A C b y) (ab : a ≠ b) (pz : Pt G D B z) (pw : Pt G D C w)
    (xz : x ≠ z) (yw : y ≠ w) (xw : ¬ G.Adj x w) (yz : ¬ G.Adj y z)
    (bc : Cross G {a,b,z,w} {B} {z} {C} {w}) :
    ∃ E u v, Pair G D E u v ∧ (G.Adj a u ∨ G.Adj z u) ∧
      (G.Adj b v ∨ G.Adj w v) := by
  let T : Finset V := {a,b,z,w}
  let L : Finset V := {A,B,C}
  have i := K.sep e
  have j := K.sep f
  have k := K.fork e f ab
  have ra := K.two e.p f.p (show a ∈ T by simp [T])
  have rb := K.one pz (show z ∈ T by simp [T])
  have rc := K.one pw (show w ∈ T by simp [T])
  have c₁ := K.cross ra rb e (Or.inr (by simpa using xz)) (Or.inl (Or.inl (by simp [T])))
  have c₂ := K.cross ra rc f (Or.inr (by simpa using yw)) (Or.inl (Or.inl (by simp [T])))
  have P : Batch G D T L T := by
    simpa only [singleton_union,insert_union, T,L] using
      ra.join (rb.join rc bc) (c₁.join c₂)
  have hs : L.card < T.card := by
    have az := K.diff e.p pz i
    have aw := K.diff e.p pw j
    have bz := K.diff f.p pz i
    have bw := K.diff f.p pw j
    have zw := K.diff pz pw k
    simp [L,T,ab,az,aw,bz,bw,zw,i,j,k]
  have pr : ∀ r ∈ T, ∃ t, Priv G (swap D L T) r t := by
    intro r hr
    simp only [T,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact ⟨_,K.privateLink e f.p pz ab xw (by simp [L]) (by simp [T])⟩
    · exact ⟨_,K.privateLink f e.p pw ab.symm yz (by simp [L]) (by simp [T])⟩
    · refine ⟨_, K.privateCtr pz ?_⟩
      intro m hm h
      have u : Pt G D B m := ⟨pz.mem,h⟩
      simp only [T,mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl
      · exact (i (K.owner e.p u)).elim
      · exact (i (K.owner f.p u)).elim
      · rfl
      · exact (k (K.owner u pw)).elim
    · refine ⟨_, K.privateCtr pw ?_⟩
      intro m hm h
      have u : Pt G D C m := ⟨pw.mem,h⟩
      simp only [T,mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl
      · exact (j (K.owner e.p u)).elim
      · exact (j (K.owner f.p u)).elim
      · exact (k (K.owner pz u)).elim
      · rfl
  obtain ⟨E,hE,h⟩ := K.retained P hs pr
  refine ⟨E,K.bipart hE (fun i => G.Adj a i ∨ G.Adj z i)
    (fun i => G.Adj b i ∨ G.Adj w i)
    (fun hi hj => K.oneSide e pz xz hi hj) (fun hi hj => K.oneSide f pw yw hi hj) ?_⟩
  intro l hl
  obtain ⟨p,hp,he⟩ := h l hl
  simp only [T,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact .inl (.inl he)
  · exact .inr (.inl he)
  · exact .inl (.inr he)
  · exact .inr (.inr he)

end
end G8.Block
