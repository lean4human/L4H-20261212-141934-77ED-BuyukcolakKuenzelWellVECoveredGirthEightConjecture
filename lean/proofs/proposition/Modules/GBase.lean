import Target

namespace G8
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] (G : SimpleGraph V)

def Ind (D : Finset V) : Prop :=
  ∀ ⦃x y⦄, x ∈ D → y ∈ D → ¬ G.Adj x y

def Hit (D : Finset V) (x : V) : Prop :=
  x ∈ D ∨ ∃ y ∈ D, G.Adj x y

def VE (D : Finset V) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → Hit G D x ∨ Hit G D y

def Priv (D : Finset V) (h x : V) : Prop :=
  G.Adj h x ∧ ∀ ⦃d⦄, d ∈ D → G.Adj d x → d = h

def Active (D : Finset V) (x : V) : Prop :=
  ∃ z, G.Adj x z ∧ ¬ Hit G D z

def privs (D : Finset V) (h : V) : Finset V :=
  univ.filter (Priv G D h)

def covered (D : Finset V) : Finset V :=
  univ.filter (Hit G D)

structure Good (D : Finset V) : Prop where
  ind : Ind G D
  ve : VE G D

structure Min (D : Finset V) : Prop extends Good G D where
  priv : ∀ ⦃h⦄, h ∈ D → ∃ x, Priv G D h x

structure Best (D : Finset V) : Prop extends Min G D where
  max : ∀ ⦃S⦄, Min G S → (covered G S).card ≤ (covered G D).card

def ShortFree : Prop :=
  ∀ k : ℕ, k < 8 → ¬ ∃ v : V, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = k

def Degree : Prop :=
  ∀ v : V, ∃ x y : V, G.Adj v x ∧ G.Adj v y ∧ x ≠ y

structure Hyp : Prop where
  girth : ShortFree G
  deg : Degree G
  eq : ∀ ⦃D S⦄, Min G D → Min G S → D.card = S.card
  le : ∀ ⦃D S⦄, Min G D → Good G S → D.card ≤ S.card
  tight : ∀ ⦃D S⦄, Min G D → Good G S → S.card = D.card → Min G S

def Eff (D : Finset V) : Prop :=
  Min G D ∧ ∀ x, x ∉ D → ∃ h ∈ D, Priv G D h x

def Blocked (D : Finset V) (h x : V) : Prop :=
  ∃ d ∈ D, d ≠ h ∧ ∃ t, Priv G D d t ∧ (∀ u, Priv G D d u → u = t) ∧ G.Adj x t

def replaceSet (D A B : Finset V) := D \ A ∪ B

end
end G8
