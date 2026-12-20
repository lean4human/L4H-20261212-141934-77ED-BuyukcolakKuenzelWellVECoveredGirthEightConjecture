import GBlockBase

namespace G8.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

variable {T P Q L M U R : Finset V}

structure Batch (G : SimpleGraph V) (D T L P : Finset V) : Prop where
  sub : L ⊆ D
  outside : ∀ i ∈ P, ∃ A ∈ L, G.Adj A i
  ind : Ind G P
  hit : ∀ A ∈ L, Hit G T A
  safe : ∀ ⦃A B x y⦄, A ∈ L → B ∈ L → G.Adj A x → G.Adj B y → G.Adj x y →
    Hit G T x ∨ Hit G T y

structure Cross (G : SimpleGraph V) (T L P M Q : Finset V) : Prop where
  ind : ∀ ⦃i j⦄, i ∈ P → j ∈ Q → ¬G.Adj i j
  safe : ∀ ⦃A B x y⦄, A ∈ L → B ∈ M → G.Adj A x → G.Adj B y → G.Adj x y →
    Hit G T x ∨ Hit G T y

theorem Env.row (K : Env G D) (ha : Pt G D A a) (ht : a ∈ T)
    (hp : ∀ i ∈ P, G.Adj A i) : Batch G D T {A} P := by
  refine ⟨singleton_subset_iff.mpr ha.mem,fun i hi => ⟨A,mem_singleton_self _,hp i hi⟩,
    fun i j hi hj => K.same ⟨ha.mem,hp i hi⟩ ⟨ha.mem,hp j hj⟩,?_,?_⟩
  · intro B hB
    rw [mem_singleton.mp hB]
    exact Or.inr ⟨a,ht,ha.adj⟩
  · intro B C i j hB hC hi hj hij
    rw [mem_singleton.mp hB] at hi
    rw [mem_singleton.mp hC] at hj
    exact (K.no3 hi hij hj.symm).elim

theorem Env.one (K : Env G D) (ha : Pt G D A a) (ht : a ∈ T) :
    Batch G D T {A} {a} :=
  K.row ha ht (by simpa using ha.adj)

theorem Env.two (K : Env G D) (ha : Pt G D A a) (hb : Pt G D A b) (ht : a ∈ T) :
    Batch G D T {A} {a,b} :=
  K.row ha ht (by simp [ha.adj,hb.adj])

theorem Env.cross (K : Env G D) (p : Batch G D T {A} P) (q : Batch G D T {B} Q)
    (e : Edge G D A B x y) (h : x ∉ P ∨ y ∉ Q) (h' : Hit G T x ∨ Hit G T y) :
    Cross G T {A} P {B} Q := by
  constructor
  · intro i j hi hj hij
    obtain ⟨I,hI,h₁⟩ := p.outside i hi
    obtain ⟨J,hJ,h₂⟩ := q.outside j hj
    rw [mem_singleton.mp hI] at h₁
    rw [mem_singleton.mp hJ] at h₂
    obtain ⟨rfl,rfl⟩ := K.uniq e ⟨⟨e.p.mem,h₁⟩,⟨e.q.mem,h₂⟩,hij⟩
    exact h.elim (· hi) (· hj)
  · intro I J i j hI hJ hi hj hij
    rw [mem_singleton.mp hI] at hi
    rw [mem_singleton.mp hJ] at hj
    obtain ⟨rfl,rfl⟩ := K.uniq e ⟨⟨e.p.mem,hi⟩,⟨e.q.mem,hj⟩,hij⟩
    exact h'

theorem apart (p : Batch G D T {A} P) (q : Batch G D T {B} Q)
    (h : ∀ i j, G.Adj A i → G.Adj B j → ¬G.Adj i j) :
    Cross G T {A} P {B} Q := by
  constructor
  · intro i j hi hj
    obtain ⟨I,hI,h₁⟩ := p.outside i hi
    obtain ⟨J,hJ,h₂⟩ := q.outside j hj
    rw [mem_singleton.mp hI] at h₁
    rw [mem_singleton.mp hJ] at h₂
    exact h i j h₁ h₂
  · intro I J i j hI hJ hi hj hij
    rw [mem_singleton.mp hI] at hi
    rw [mem_singleton.mp hJ] at hj
    exact (h i j hi hj hij).elim

theorem Cross.join (h : Cross G T L P M Q) (k : Cross G T L P U R) :
    Cross G T L P (M ∪ U) (Q ∪ R) where
  ind _ _ hi hj := (mem_union.mp hj).elim (h.ind hi) (k.ind hi)
  safe _ _ _ _ hi hj := (mem_union.mp hj).elim (h.safe hi) (k.safe hi)

theorem Batch.join (p : Batch G D T L P) (q : Batch G D T M Q)
    (h : Cross G T L P M Q) : Batch G D T (L ∪ M) (P ∪ Q) := by
  refine ⟨union_subset p.sub q.sub,?_,?_,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hp|hq
    · obtain ⟨I,hI,he⟩ := p.outside i hp
      exact ⟨I,mem_union_left _ hI,he⟩
    · obtain ⟨I,hI,he⟩ := q.outside i hq
      exact ⟨I,mem_union_right _ hI,he⟩
  · intro i j hi hj
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact p.ind hi hj
    · exact h.ind hi hj
    · exact fun he => h.ind hj hi he.symm
    · exact q.ind hi hj
  · intro I hi
    exact (mem_union.mp hi).elim (p.hit I) (q.hit I)
  · intro I J i j hi hj he hf hg
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact p.safe hi hj he hf hg
    · exact h.safe hi hj he hf hg
    · exact (h.safe hj hi hf he hg.symm).symm
    · exact q.safe hi hj he hf hg

end
end G8.Block
