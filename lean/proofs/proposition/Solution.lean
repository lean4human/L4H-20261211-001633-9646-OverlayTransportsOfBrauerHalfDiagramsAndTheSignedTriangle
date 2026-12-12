import Target

open Finset

variable {n : ℕ} {K L : Fin n → Fin n} {x y : Fin n}

private lemma brauer_fixed : x ∈ halfThrough n K ↔ K x = x := by
  simp [halfThrough]

private lemma brauer_reverse (hk : HalfInvol n K) (hl : HalfInvol n L)
    (p : overlayConn n K L x y) : overlayConn n L K y x := by
  induction p with
  | refl => exact .refl
  | @tail u v _ e ih =>
    refine Relation.ReflTransGen.head ?_ ih
    rcases e with ⟨ne, rfl⟩ | ⟨ne, rfl⟩
    · exact Or.inr ⟨by rw [hk u]; exact ne.symm, hk u⟩
    · exact Or.inl ⟨by rw [hl u]; exact ne.symm, hl u⟩

private lemma brauer_isolated (h : x ∈ halfThrough n K) (g : x ∈ halfThrough n L)
    (p : overlayConn n K L x y) : y = x := by
  induction p with
  | refl => rfl
  | tail _ e ih =>
    subst_vars
    exact False.elim (e.elim (fun a => a.1 (brauer_fixed.mp h))
      (fun a => a.1 (brauer_fixed.mp g)))

private lemma brauer_pairs (hk : HalfInvol n K) (C : Finset (Fin n))
    (closed : ∀ z ∈ C, K z ∈ C) (free : ∀ z ∈ C, K z ≠ z) :
    (∏ _z ∈ C, (-1 : ℤ)) = 1 := by
  exact prod_involution (fun z _ => K z) (fun _ _ => by norm_num)
    (fun z hz _ => free z hz) closed (fun z _ => hk z)

-- If x were the only endpoint in its component, one matching would pair
-- the whole component and the other would pair it with x removed.
private lemma brauer_reaches (hk : HalfInvol n K) (hl : HalfInvol n L)
    (small : (halfThrough n K \ halfThrough n L).card ≤ 1)
    (hx : x ∈ halfThrough n K) (hx' : x ∉ halfThrough n L) :
    ∃ y, y ∈ halfThrough n L ∧ overlayConn n K L x y := by
  classical
  by_contra h
  let C := univ.filter (overlayConn n K L x)
  have mem (z) : z ∈ C ↔ overlayConn n K L x z := by simp [C]
  have xc : x ∈ C := (mem x).mpr .refl
  have noL (z) (hz : z ∈ C) : z ∉ halfThrough n L :=
    fun hz' => h ⟨z, hz', (mem z).mp hz⟩
  have lp : (∏ _z ∈ C, (-1 : ℤ)) = 1 := by
    apply brauer_pairs hl
    · intro z hz
      exact (mem _).mpr (Relation.ReflTransGen.tail ((mem z).mp hz)
        (Or.inr ⟨fun e => noL z hz (brauer_fixed.mpr e), rfl⟩))
    · exact fun z hz e => noL z hz (brauer_fixed.mpr e)
  have free (z) (hz : z ∈ C.erase x) : K z ≠ z := by
    obtain ⟨ne, zc⟩ := mem_erase.mp hz
    exact fun e => ne (card_le_one.mp small z
      (mem_sdiff.mpr ⟨brauer_fixed.mpr e, noL z zc⟩) x (mem_sdiff.mpr ⟨hx, hx'⟩))
  have kp : (∏ _z ∈ C.erase x, (-1 : ℤ)) = 1 := by
    refine brauer_pairs hk _ ?_ free
    intro z hz
    obtain ⟨ne, zc⟩ := mem_erase.mp hz
    refine mem_erase.mpr ⟨?_, (mem _).mpr (Relation.ReflTransGen.tail
      ((mem z).mp zc) (Or.inl ⟨free z hz, rfl⟩))⟩
    intro eq
    exact ne ((hk z).symm.trans ((congrArg K eq).trans (brauer_fixed.mp hx)))
  rw [← mul_prod_erase _ _ xc, kp] at lp
  norm_num at lp

private lemma brauer_unique (hk : HalfInvol n K) (hl : HalfInvol n L)
    (small : (halfThrough n K \ halfThrough n L).card ≤ 1)
    (small' : (halfThrough n L \ halfThrough n K).card ≤ 1)
    (hx : x ∈ halfThrough n K) :
    ∃! y, y ∈ halfThrough n L ∧ overlayConn n K L x y := by
  by_cases h : x ∈ halfThrough n L
  · exact ⟨x, ⟨h, .refl⟩, fun _ hp => brauer_isolated hx h hp.2⟩
  obtain ⟨y, hy, py⟩ := brauer_reaches hk hl small hx h
  have diff (z) (hz : z ∈ halfThrough n L) (p : overlayConn n K L x z) :
      z ∈ halfThrough n L \ halfThrough n K := by
    refine mem_sdiff.mpr ⟨hz, fun hz' => h ?_⟩
    rw [brauer_isolated hz hz' (brauer_reverse hk hl p)]
    exact hz
  exact ⟨y, ⟨hy, py⟩, fun z hp =>
    card_le_one.mp small' z (diff z hp.1 hp.2) y (diff y hy py)⟩

private def brauer_cmp (x z : Fin n) : ℤ := if x < z then -1 else 1

private def brauer_factor (f : Fin n → Fin n) (u v : Fin n) : ℤ :=
  if u < v ∧ f v < f u then -1 else 1

private lemma brauer_product (T : Finset (Fin n)) (f : Fin n → Fin n) :
    transportSign n T f = ∏ u ∈ T, ∏ v ∈ T, brauer_factor f u v := by
  unfold transportSign
  rw [← prod_const, prod_filter, prod_product]
  rfl

private lemma brauer_compare (f : Fin n → Fin n) (z : Fin n)
    (hx : x ≠ z) (hy : y ≠ z) (fx : f x = y) (fz : f z = z) :
    brauer_factor f x z * brauer_factor f z x = brauer_cmp x z * brauer_cmp y z := by
  rcases hx.lt_or_gt with h | h <;> rcases hy.lt_or_gt with g | g <;>
    simp [brauer_factor, brauer_cmp, fx, fz, h, g, h.not_gt, g.not_gt]

private def brauer_change (T : Finset (Fin n)) (x y : Fin n) : ℤ :=
  ∏ z ∈ T, brauer_cmp x z * brauer_cmp y z

private lemma brauer_one_move (T : Finset (Fin n)) (f : Fin n → Fin n)
    (hx : x ∉ T) (hy : y ∉ T) (fx : f x = y) (fixed : ∀ z ∈ T, f z = z) :
    transportSign n (insert x T) f = brauer_change T x y := by
  rw [brauer_product, prod_insert hx, prod_insert hx]
  have self : brauer_factor f x x = 1 := by simp [brauer_factor]
  have row (z) (hz : z ∈ T) :
      (∏ w ∈ insert x T, brauer_factor f z w) = brauer_factor f z x := by
    rw [prod_insert hx, prod_eq_one, mul_one]
    intro w hw
    exact ite_eq_right fun g => (not_lt_of_ge g.1.le) (by simpa [fixed z hz, fixed w hw] using g.2)
  rw [self, one_mul, prod_congr rfl row, ← prod_mul_distrib]
  exact prod_congr rfl fun z hz =>
    brauer_compare f z (ne_of_mem_of_not_mem hz hx).symm
      (ne_of_mem_of_not_mem hz hy).symm fx (fixed z hz)

private lemma brauer_step (hk : HalfInvol n K) (hl : HalfInvol n L)
    (T : Finset (Fin n)) (hx : x ∉ T) (hy : y ∉ T)
    (src : halfThrough n K = insert x T) (dst : halfThrough n L = insert y T)
    (f : Fin n → Fin n)
    (hf : ∀ z ∈ halfThrough n K, f z ∈ halfThrough n L ∧ overlayConn n K L z (f z)) :
    transportSign n (halfThrough n K) f = brauer_change T x y := by
  have left (z) (hz : z ∈ T) : z ∈ halfThrough n K := by
    rw [src]
    exact mem_insert_of_mem hz
  have right (z) (hz : z ∈ T) : z ∈ halfThrough n L := by
    rw [dst]
    exact mem_insert_of_mem hz
  rw [src]
  refine brauer_one_move T f hx hy ?_ (fun z hz =>
    brauer_isolated (left z hz) (right z hz) (hf z (left z hz)).2)
  obtain ⟨hy', p⟩ := hf x (by rw [src]; exact mem_insert_self _ _)
  rw [dst, mem_insert] at hy'
  rcases hy' with eq | h
  · exact eq
  · have eq := brauer_isolated (right _ h) (left _ h) (brauer_reverse hk hl p)
    exact False.elim (hx (by rw [eq]; exact h))

private lemma brauer_opposite (h : x ≠ y) :
    brauer_cmp x y * brauer_cmp y x = -1 := by
  rcases h.lt_or_gt with g | g <;> simp [brauer_cmp, g, g.not_gt]

private lemma brauer_shared (S : Finset (Fin n)) (a b c : Fin n) :
    brauer_change S b c * brauer_change S a b * brauer_change S c a = 1 := by
  unfold brauer_change
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_eq_one
  intro z _
  unfold brauer_cmp
  split_ifs <;> norm_num

private lemma brauer_triangle (S : Finset (Fin n)) (a b c : Fin n)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) :
    brauer_change (insert a S) b c * brauer_change (insert c S) a b *
      brauer_change (insert b S) c a = -1 := by
  calc
    _ = (brauer_cmp a b * brauer_cmp b a) * (brauer_cmp a c * brauer_cmp c a) *
        (brauer_cmp b c * brauer_cmp c b) *
        (brauer_change S b c * brauer_change S a b * brauer_change S c a) := by
      unfold brauer_change
      rw [prod_insert ha, prod_insert hc, prod_insert hb]
      ring
    _ = -1 := by
      rw [brauer_opposite ab, brauer_opposite ac, brauer_opposite bc, brauer_shared]
      norm_num

private lemma brauer_small (A B : Finset (Fin n))
    (h : A = B ∨ (A.card = B.card ∧ (A ∩ B).card + 1 = A.card)) :
    (A \ B).card ≤ 1 ∧ (B \ A).card ≤ 1 := by
  rcases h with rfl | ⟨h₁, h₂⟩
  · simp
  have p := card_sdiff_add_card_inter A B
  have q := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at q
  omega

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro n K L hk hl h
    obtain ⟨small, small'⟩ := brauer_small _ _ h
    refine ⟨fun _ hx => brauer_unique hk hl small small' hx, ?_,
      fun _ _ => ⟨brauer_reverse hk hl, brauer_reverse hl hk⟩, ?_⟩
    · intro y hy
      obtain ⟨x, ⟨hx, p⟩, hu⟩ := brauer_unique hl hk small' small hy
      exact ⟨x, ⟨hx, brauer_reverse hl hk p⟩,
        fun z hz => hu z ⟨hz.1, brauer_reverse hk hl hz.2⟩⟩
    · intro eq x hx y _ p
      exact brauer_isolated hx (eq ▸ hx) p
  · intro n S a b c ab ac bc ha hb hc K₁ K₂ K₃ hk₁ hk₂ hk₃ t₁ t₂ t₃
      f₁₂ f₂₃ f₃₁ h₁₂ h₂₃ h₃₁
    have e₁₂ := brauer_step hk₁ hk₂ (insert a S) (x := b) (y := c)
      (by simp [ab.symm, hb]) (by simp [ac.symm, hc])
      (t₁.trans (insert_comm a b S)) (t₂.trans (insert_comm a c S)) f₁₂ h₁₂
    have e₂₃ := brauer_step hk₂ hk₃ (insert c S) (x := a) (y := b)
      (by simp [ac, ha]) (by simp [bc, hb]) t₂ t₃ f₂₃ h₂₃
    have e₃₁ := brauer_step hk₃ hk₁ (insert b S) (x := c) (y := a)
      (by simp [bc.symm, hc]) (by simp [ab, ha])
      (t₃.trans (insert_comm b c S)) t₁ f₃₁ h₃₁
    rw [e₁₂, e₂₃, e₃₁]
    exact brauer_triangle S a b c ab ac bc ha hb hc
