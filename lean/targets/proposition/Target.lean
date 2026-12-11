import Mathlib

/-- A Brauer half diagram on `{0,…,n-1}` (note §1: an `r`-subset `T` of through vertices and
a perfect matching of its complement), encoded as an involution `h` of `Fin n` whose fixed
points are exactly the through vertices and which pairs the remaining vertices. -/
def HalfInvol (n : ℕ) (h : Fin n → Fin n) : Prop := ∀ x, h (h x) = x

/-- Through set of a half diagram: its fixed points. -/
def halfThrough (n : ℕ) (h : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => h x = x)

/-- Overlay of `K` and `L` in the middle row (note §3): the complement-matching edges of both
half diagrams, as a multigraph on `Fin n`. -/
def overlayAdj (n : ℕ) (K L : Fin n → Fin n) (u v : Fin n) : Prop :=
  (K u ≠ u ∧ K u = v) ∨ (L u ≠ u ∧ L u = v)

/-- Connectivity in the overlay. -/
def overlayConn (n : ℕ) (K L : Fin n → Fin n) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (overlayAdj n K L)

/-- Sign of the transport `f : T → T'` computed in the increasing labels of the two through
sets: `(-1)^(number of inversions)`; since both labellings are increasing, inversions of the labelled
permutation in `𝔖_r` are exactly the pairs `x < x'` in `T` with `f x' < f x`. -/
def transportSign (n : ℕ) (T : Finset (Fin n)) (f : Fin n → Fin n) : ℤ :=
  (-1) ^ ((T ×ˢ T).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1)).card

/-- Lemma (note §3, overlay lemma). -/
def wishpool_target_prop : Prop :=
  -- nonzero transport for equal or adjacent through sets, identity for equal ones,
  -- reversal gives the inverse
  (∀ (n : ℕ) (K L : Fin n → Fin n), HalfInvol n K → HalfInvol n L →
    (halfThrough n K = halfThrough n L ∨
      ((halfThrough n K).card = (halfThrough n L).card ∧
        (halfThrough n K ∩ halfThrough n L).card + 1 = (halfThrough n K).card)) →
    (∀ x ∈ halfThrough n K, ∃! y, y ∈ halfThrough n L ∧ overlayConn n K L x y) ∧
    (∀ y ∈ halfThrough n L, ∃! x, x ∈ halfThrough n K ∧ overlayConn n K L x y) ∧
    (∀ x y, overlayConn n K L x y ↔ overlayConn n L K y x) ∧
    (halfThrough n K = halfThrough n L →
      ∀ x ∈ halfThrough n K, ∀ y ∈ halfThrough n L, overlayConn n K L x y → y = x)) ∧
  -- the signed triangle
  (∀ (n : ℕ) (S : Finset (Fin n)) (a b c : Fin n),
    a ≠ b → a ≠ c → b ≠ c → a ∉ S → b ∉ S → c ∉ S →
    ∀ K₁ K₂ K₃ : Fin n → Fin n, HalfInvol n K₁ → HalfInvol n K₂ → HalfInvol n K₃ →
      halfThrough n K₁ = insert a (insert b S) →
      halfThrough n K₂ = insert a (insert c S) →
      halfThrough n K₃ = insert b (insert c S) →
      ∀ f₁₂ f₂₃ f₃₁ : Fin n → Fin n,
        (∀ x ∈ halfThrough n K₁, f₁₂ x ∈ halfThrough n K₂ ∧ overlayConn n K₁ K₂ x (f₁₂ x)) →
        (∀ x ∈ halfThrough n K₂, f₂₃ x ∈ halfThrough n K₃ ∧ overlayConn n K₂ K₃ x (f₂₃ x)) →
        (∀ x ∈ halfThrough n K₃, f₃₁ x ∈ halfThrough n K₁ ∧ overlayConn n K₃ K₁ x (f₃₁ x)) →
        transportSign n (halfThrough n K₁) f₁₂ * transportSign n (halfThrough n K₂) f₂₃ *
          transportSign n (halfThrough n K₃) f₃₁ = -1)
