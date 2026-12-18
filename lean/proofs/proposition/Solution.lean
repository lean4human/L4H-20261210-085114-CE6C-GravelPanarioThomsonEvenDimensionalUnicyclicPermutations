import Target

/-!
Proof of Gravel–Panario–Thomson Conjecture 1 (arXiv:1809.03551v3, §4.1, p. 12)
for the frozen target `proposition`.

Write `F x = x ^ 2`, `J x = x⁻¹` (with `J 0 = 0`) and `T x = x + β`. On a field
with `2 ^ n` elements the round `k < n` equals `F ^ k * J * T`, so round
`2 j + 1` is `F` times round `2 j`. Pairing the rounds shows that the sign of
the full composition equals the sign of `F ^ h` when `n = 2 h`. For `h ≥ 2`
the involution `x ↦ x ^ (2 ^ h)` has exactly `2 ^ h` fixed points, hence an
even number of transpositions, while a cycle through all `2 ^ n` points is odd.
For `n = 2` the composition fixes `β`.

The argument follows the TrureTuring written proof
Problems/gravel-panario-thomson-even-dimensional-unicyclic-permutations.md at
commit 1161e97e2525bf5f234321685d4420c8c52f30a4 (Apache-2.0).
-/

open Polynomial

/-- In a field with `2 ^ h * 2 ^ h` elements, exactly `2 ^ h` elements satisfy
`x ^ (2 ^ h) = x`. -/
theorem GPT.card_fixed {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (h : ℕ) (hh : 1 ≤ h) (hcard : Fintype.card K = 2 ^ h * 2 ^ h) :
    (Finset.univ.filter (fun x : K => x ^ 2 ^ h = x)).card = 2 ^ h := by
  have hr1 : 1 < 2 ^ h := Nat.one_lt_two_pow (by omega)
  have hPdeg : (X ^ 2 ^ h - X : K[X]).natDegree = 2 ^ h :=
    FiniteField.X_pow_card_sub_X_natDegree_eq K hr1
  have hP0 : (X ^ 2 ^ h - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hr1
  have hdvd : (X ^ 2 ^ h - X : K[X]) ∣ (X ^ Fintype.card K - X : K[X]) := by
    refine ⟨(X ^ 2 ^ h - X : K[X]) ^ (2 ^ h - 1) + 1, ?_⟩
    have h1 : (X ^ 2 ^ h - X : K[X]) ^ 2 ^ h = X ^ (2 ^ h * 2 ^ h) - X ^ 2 ^ h := by
      rw [sub_pow_char_pow, ← pow_mul]
    have h2 : (X ^ 2 ^ h - X : K[X]) * ((X ^ 2 ^ h - X : K[X]) ^ (2 ^ h - 1) + 1) =
        (X ^ 2 ^ h - X : K[X]) ^ 2 ^ h + (X ^ 2 ^ h - X : K[X]) := by
      rw [mul_add, mul_one, ← pow_succ', Nat.sub_add_cancel hr1.le]
    rw [h2, h1, hcard]
    ring
  have hsplitQ : (X ^ Fintype.card K - X : K[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
    simp
  have hsplitP : (X ^ 2 ^ h - X : K[X]).Splits :=
    hsplitQ.of_dvd (FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card) hdvd
  have hsep : (X ^ 2 ^ h - X : K[X]).Separable :=
    galois_poly_separable 2 (2 ^ h) (dvd_pow_self 2 (by omega))
  have hcardroots : (X ^ 2 ^ h - X : K[X]).roots.card = 2 ^ h := by
    have hc := splits_iff_card_roots.mp hsplitP
    rw [hPdeg] at hc
    exact hc
  have hset : Finset.univ.filter (fun x : K => x ^ 2 ^ h = x) =
      (X ^ 2 ^ h - X : K[X]).roots.toFinset := by
    ext x
    simp [Multiset.mem_toFinset, mem_roots hP0, sub_eq_zero]
  rw [hset, Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcardroots]

/-- A permutation acting as `x ↦ x ^ (2 ^ h)` on a field with `2 ^ h * 2 ^ h`
elements is even when `h ≥ 2`. -/
theorem GPT.sign_eq_one {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (h : ℕ) (hh : 2 ≤ h) (hcard : Fintype.card K = 2 ^ h * 2 ^ h)
    (G : Equiv.Perm K) (hG : ∀ x, G x = x ^ 2 ^ h) : Equiv.Perm.sign G = 1 := by
  have hfix := GPT.card_fixed (K := K) h (by omega) hcard
  have h4 : 4 ≤ 2 ^ h := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have hGG : G ^ 2 = 1 := by
    ext x
    rw [sq, Equiv.Perm.mul_apply, hG, hG, ← pow_mul, ← hcard, FiniteField.pow_card]
    rfl
  have hG1 : G ≠ 1 := by
    intro h1
    have hall : Finset.univ.filter (fun x : K => x ^ 2 ^ h = x) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [← hG, h1]
      rfl
    rw [hall, Finset.card_univ, hcard] at hfix
    have : 2 ^ h * 4 ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul_left _ h4
    omega
  have horder : orderOf G = 2 := orderOf_eq_prime hGG hG1
  obtain ⟨m, hm⟩ := Equiv.Perm.cycleType_prime_order (horder ▸ Nat.prime_two)
  rw [horder] at hm
  have hsupp : G.support.card + 2 ^ h = 2 ^ h * 2 ^ h := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
      (fun x : K => G x ≠ x)
    have hs : Finset.univ.filter (fun x : K => G x ≠ x) = G.support := by
      ext x
      simp [Equiv.Perm.mem_support]
    have hf : Finset.univ.filter (fun x : K => ¬ G x ≠ x) =
        Finset.univ.filter (fun x : K => x ^ 2 ^ h = x) := by
      ext x
      simp [hG]
    rw [hs, hf, hfix, Finset.card_univ, hcard] at hsplit
    exact hsplit
  have hsum := Equiv.Perm.sum_cycleType G
  rw [hm, Multiset.sum_replicate, smul_eq_mul] at hsum
  rw [Equiv.Perm.sign_of_cycleType, hm, Multiset.sum_replicate, smul_eq_mul,
    Multiset.card_replicate]
  apply Even.neg_one_pow
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ h = 4 * t :=
    ⟨2 ^ (h - 2), by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_cancel' hh]⟩
  have hrr : 2 ^ h * 2 ^ h = 4 * (t * 2 ^ h) := by rw [ht]; ring
  refine ⟨3 * (t * 2 ^ h - t), ?_⟩
  omega

/-- Squaring is injective in characteristic two. -/
theorem GPT.sq_injective {K : Type*} [Field K] [CharP K 2] :
    Function.Injective (fun x : K => x ^ 2) := by
  intro x y hxy
  have h0 : (x - y) ^ 2 = 0 := by
    rw [sub_pow_char]
    exact sub_eq_zero.mpr hxy
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)

/-- Squaring as a permutation of a finite field of characteristic two. -/
noncomputable def GPT.sq (K : Type*) [Field K] [Fintype K] [CharP K 2] : Equiv.Perm K :=
  Equiv.ofBijective (fun x : K => x ^ 2) (Finite.injective_iff_bijective.mp GPT.sq_injective)

theorem GPT.sq_pow_apply {K : Type*} [Field K] [Fintype K] [CharP K 2] (k : ℕ) (x : K) :
    (GPT.sq K ^ k) x = x ^ 2 ^ k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih]
    change (x ^ 2) ^ 2 ^ k = x ^ 2 ^ (k + 1)
    rw [← pow_mul, pow_succ']

/-- Round `k` written as translation, inversion and `k` squarings. -/
noncomputable def GPT.round {K : Type*} [Field K] [Fintype K] [CharP K 2] (β : K) (k : ℕ) :
    Equiv.Perm K :=
  GPT.sq K ^ k * Equiv.inv K * Equiv.addRight β

/-- The composition of the first `m` rounds, round zero first. -/
noncomputable def GPT.comp {K : Type*} [Field K] [Fintype K] [CharP K 2] (β : K) :
    ℕ → Equiv.Perm K
  | 0 => 1
  | m + 1 => GPT.round β m * GPT.comp β m

theorem GPT.round_apply {K : Type*} [Field K] [Fintype K] [CharP K 2] (β : K) (k : ℕ)
    (x : K) : GPT.round β k x = ((x + β)⁻¹) ^ 2 ^ k := by
  simp [GPT.round, Equiv.Perm.mul_apply, GPT.sq_pow_apply]

/-- The prescribed exponent agrees with inversion followed by `k` squarings. -/
theorem GPT.round_eq {K : Type*} [Field K] [Fintype K] [CharP K 2] (n : ℕ)
    (hcard : Fintype.card K = 2 ^ n) (hn : 2 ≤ n) (β : K) (k : ℕ) (hk : k < n) (x : K) :
    (x + β) ^ (2 ^ n - 2 ^ k - 1) = GPT.round β k x := by
  rw [GPT.round_apply]
  have hk1 : 2 ^ k * 2 ≤ 2 ^ n := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) hk
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hk0 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  by_cases hy : x + β = 0
  · rw [hy, inv_zero, zero_pow (by omega), zero_pow (by positivity)]
  · have hone : (x + β) ^ (2 ^ n - 2 ^ k - 1) * (x + β) ^ 2 ^ k = 1 := by
      rw [← pow_add, show 2 ^ n - 2 ^ k - 1 + 2 ^ k = Fintype.card K - 1 by omega]
      exact FiniteField.pow_card_sub_one_eq_one _ hy
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left hone

/-- Rounds `2 j` and `2 j + 1` together have the sign of one squaring. -/
theorem GPT.sign_comp_even {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (β : K) (j : ℕ) :
    Equiv.Perm.sign (GPT.comp β (2 * j)) = Equiv.Perm.sign (GPT.sq K) ^ j := by
  induction j with
  | zero => simp [GPT.comp]
  | succ j ih =>
    have hround : GPT.round β (2 * j + 1) = GPT.sq K * GPT.round β (2 * j) := by
      simp only [GPT.round, pow_succ', mul_assoc]
    have hcomp : GPT.comp β (2 * (j + 1)) =
        GPT.round β (2 * j + 1) * (GPT.round β (2 * j) * GPT.comp β (2 * j)) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      rfl
    rw [hcomp, hround, map_mul, map_mul, map_mul, ih, pow_succ]
    have hsq := Int.units_mul_self (Equiv.Perm.sign (GPT.round β (2 * j)))
    calc Equiv.Perm.sign (GPT.sq K) * Equiv.Perm.sign (GPT.round β (2 * j)) *
          (Equiv.Perm.sign (GPT.round β (2 * j)) * Equiv.Perm.sign (GPT.sq K) ^ j)
        = Equiv.Perm.sign (GPT.sq K) ^ j * Equiv.Perm.sign (GPT.sq K) *
          (Equiv.Perm.sign (GPT.round β (2 * j)) * Equiv.Perm.sign (GPT.round β (2 * j))) := by
          ac_rfl
      _ = Equiv.Perm.sign (GPT.sq K) ^ j * Equiv.Perm.sign (GPT.sq K) := by
          rw [hsq, mul_one]

/-- A permutation with an orbit through every point is a cycle without fixed
points, and its sign is that of a cycle on all points. -/
theorem GPT.full_orbit {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α)
    (hx : ∀ y, ∃ j : ℕ, (σ ^ j) x = y) (a b : α) (hab : a ≠ b) :
    (∀ y, σ y ≠ y) ∧ Equiv.Perm.sign σ = -(-1) ^ Fintype.card α := by
  have hσx : σ x ≠ x := by
    intro hfix
    have hall : ∀ j : ℕ, (σ ^ j) x = x := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
    obtain ⟨i, hi⟩ := hx a
    obtain ⟨j, hj⟩ := hx b
    rw [hall] at hi hj
    exact hab (hi.symm.trans hj)
  have hsame : ∀ y, σ.SameCycle x y := by
    intro y
    obtain ⟨j, hj⟩ := hx y
    exact ⟨j, by rw [zpow_natCast]; exact hj⟩
  have hcyc : σ.IsCycle := ⟨x, hσx, fun y _ => hsame y⟩
  have hsupp : ∀ y, y ∈ σ.support := fun y =>
    (hsame y).mem_support_iff.mp (Equiv.Perm.mem_support.mpr hσx)
  have huniv : σ.support = Finset.univ := Finset.eq_univ_of_forall hsupp
  refine ⟨fun y => Equiv.Perm.mem_support.mp (hsupp y), ?_⟩
  rw [hcyc.sign, huniv, Finset.card_univ]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn heven Q hQ hdeg β s
  classical
  rintro ⟨x, hx⟩
  have : Fact (Irreducible Q) := ⟨hQ⟩
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have : Module.Finite (ZMod 2) (AdjoinRoot Q) := (AdjoinRoot.powerBasis hQ0).finite
  have : Finite (AdjoinRoot Q) := Module.finite_of_finite (ZMod 2)
  let : Fintype (AdjoinRoot Q) := Fintype.ofFinite _
  have : CharP (AdjoinRoot Q) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot Q)).injective 2
  have hcard : Fintype.card (AdjoinRoot Q) = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      PowerBasis.finrank (AdjoinRoot.powerBasis hQ0), AdjoinRoot.powerBasis_dim hQ0, hdeg]
  obtain ⟨h, rfl⟩ := heven
  have hh : 1 ≤ h := by omega
  have hn2 : 2 ≤ h + h := by omega
  -- The target's composition is the permutation `GPT.comp β`.
  have hbridge : ∀ m, m ≤ h + h →
      GravelPanarioThomson.composeRounds Q (h + h) β m = ⇑(GPT.comp β m) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      funext y
      have ih' := congrFun (ih (by omega)) y
      change GravelPanarioThomson.roundMap Q (h + h) β m
          (GravelPanarioThomson.composeRounds Q (h + h) β m y) = (GPT.round β m) (GPT.comp β m y)
      rw [ih']
      exact GPT.round_eq (h + h) hcard hn2 β m (by omega) _
  set σ := GPT.comp β (h + h) with hσ
  have hs : s = ⇑σ := hbridge (h + h) le_rfl
  have hiter : ∀ j : ℕ, Nat.rec (motive := fun _ => AdjoinRoot Q) x
      (fun _ previous => s previous) j = (σ ^ j) x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
      exact congrFun hs _
  have horbit : ∀ y, ∃ j : ℕ, (σ ^ j) x = y := by
    intro y
    obtain ⟨j, -, hj⟩ := hx y
    exact ⟨j, (hiter j).symm.trans hj⟩
  obtain ⟨hnofix, hsign⟩ := GPT.full_orbit σ x horbit 0 1 zero_ne_one
  rcases Nat.lt_or_ge h 2 with hlt | hge
  · -- Dimension two: the composition fixes `β`.
    obtain rfl : h = 1 := by omega
    apply hnofix β
    rw [← hs]
    change GravelPanarioThomson.roundMap Q (1 + 1) β 1
        (GravelPanarioThomson.roundMap Q (1 + 1) β 0 β) = β
    simp only [GravelPanarioThomson.roundMap, CharTwo.add_self_eq_zero]
    norm_num
  · -- Dimension at least four: the composition is even, a full cycle is odd.
    have heven_sign : Equiv.Perm.sign σ = 1 := by
      rw [hσ, ← two_mul, GPT.sign_comp_even, ← map_pow]
      apply GPT.sign_eq_one (K := AdjoinRoot Q) h hge
      · rw [hcard, pow_add]
      · intro y
        rw [GPT.sq_pow_apply]
    rw [heven_sign, hcard, Even.neg_one_pow (by
      rw [pow_add]; exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_left _)] at hsign
    exact absurd hsign (by decide)
