import OMAStatements.S_oeis_a327297
open OMA.S_oeis_a327297 QuadraticAlgebra NumberField NumberTheorySymbols jacobiSym ZMod

abbrev K (D : ℕ) := QuadraticAlgebra ℚ D 0

variable {D : ℕ} [Fact (∀ x : ℚ, x ^ 2 ≠ D + 0 * x)]

lemma I (z : 𝓞 (K D)) : (∃ n : ℤ, n = 2 * (z : K D).re) ∧ ∃ n : ℤ, n = (z : K D).norm := by
  have h := RingOfIntegers.isIntegral_coe z
  have s := h.map (starRingEnd (K D)).toIntAlgHom
  have k (q : ℚ) (e : IsIntegral ℤ (algebraMap ℚ (K D) q)) : ∃ n : ℤ, n = q :=
    IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (algebraMap ℚ (K D)).injective).1 e)
  obtain ⟨n, e⟩ := k _ ((algebraMap_trace_eq_add_star (z : K D)).symm ▸ h.add s)
  exact ⟨⟨n, by simpa [trace_def] using e⟩, k _ ((algebraMap_norm_eq_mul_star (z : K D)).symm ▸ h.mul s)⟩

lemma A (M : IsPrincipalIdealRing (𝓞 (K D))) {r : ℕ} {c : ℤ} (q : r.Prime) (u : ¬ (r:ℤ) ∣ 2 * D)
    (v : (r:ℤ) ∣ c ^ 2 - D) : ∃ X W m : ℤ, m ^ 2 = r ^ 2 ∧ W ^ 2 = D * (X ^ 2 - 4 * m) := by
  obtain ⟨w, i⟩ : ∃ w : 𝓞 (K D), (w : K D) = ω :=
    ⟨⟨ω, _, Polynomial.monic_X_pow_sub_C (D:ℤ) two_ne_zero, by ext <;> simp [sq]⟩, rfl⟩
  have d (s : ℤ) (y : s ^ 2 = 1) : ¬ (r : 𝓞 (K D)) ∣ c + s * w := λ ⟨δ, e⟩ ↦ by
    obtain ⟨⟨n, d⟩, -⟩ := I (δ * w)
    have := congr_arg (λ x : 𝓞 (K D) ↦ (x : K D).im) e
    simp [i] at this d
    exact u ⟨n * s, by exact_mod_cast (by linear_combination (-(r:ℚ) * s) * d - 2 * D * s * this.symm
      - 2 * D * (by exact_mod_cast y : (s:ℚ) ^ 2 = 1) : (2 * D : ℚ) = r * (n * s))⟩
  obtain ⟨k, B⟩ := v
  have C : (r : 𝓞 (K D)) ∣ (c + (1:ℤ) * w) * (c + (-1:ℤ) * w) := ⟨k, by
    ext <;> simp [i]; linear_combination (by exact_mod_cast B : (c:ℚ) ^ 2 - D = r * k)⟩
  have j : ¬ Irreducible (r : 𝓞 (K D)) := λ h ↦
    (h.prime.dvd_or_dvd C).elim (d 1 rfl) (d (-1) rfl)
  rw [irreducible_iff] at j
  push Not at j
  obtain ⟨a, b, l, E, F⟩ := j λ h ↦ d 1 rfl h.dvd
  have o (z : 𝓞 (K D)) (n : ℤ) (h : n = (z : K D).norm) (G : n.natAbs = 1) : IsUnit z := by
    obtain ⟨t, H⟩ : ∃ t : 𝓞 (K D), (t : K D) = star (z : K D) :=
      ⟨⟨_, (RingOfIntegers.isIntegral_coe z).map (starRingEnd (K D)).toIntAlgHom⟩, rfl⟩
    refine IsUnit.of_mul_eq_one (n * t) (RingOfIntegers.ext ?_)
    simp only [map_mul, map_intCast, H, map_one]
    rw [mul_left_comm, ← algebraMap_norm_eq_mul_star, ← h, map_intCast, ← Int.cast_mul, ← Int.natAbs_mul_self, G]
    simp
  obtain ⟨⟨X, J⟩, m, g⟩ := I a
  obtain ⟨-, L, f⟩ := I b
  obtain ⟨⟨W, p⟩, -⟩ := I (a * w)
  have e := congr_arg (λ x : 𝓞 (K D) ↦ (x : K D).norm) l
  simp only [map_mul, map_natCast, QuadraticAlgebra.norm_natCast, ← g, ← f] at e
  have := ((q.mul_eq_prime_sq_iff (E ∘ o a m g) (F ∘ o b L f)).1
    (by rw [← Int.natAbs_mul]; exact Int.natAbs_eq_iff.2 (.inl (by exact_mod_cast e.symm)))).1
  refine ⟨X, W, m, by rw [← Int.natAbs_sq, this], ?_⟩
  simp [i, norm_def] at p g
  exact_mod_cast (by rw [J, p, g]; ring : (W:ℚ) ^ 2 = D * (X ^ 2 - 4 * m))

lemma O {p D : ℕ} [a : Fact p.Prime] {X W m : ℤ} (c : p.Coprime (4 * (D / p))) (b : p ∣ D)
    (e : J(m | p) = -1) (h : W ^ 2 = D * (X ^ 2 - 4 * m)) : False := by
  obtain ⟨d, rfl⟩ := b
  rw [Nat.mul_div_cancel_left d a.1.pos] at c
  push_cast at h
  obtain ⟨w, rfl⟩ := (Nat.prime_iff_prime_int.1 a.1).dvd_of_dvd_pow (n := 2) ⟨d * (X ^ 2 - 4 * m), by rw [h]; ring⟩
  exact a.1.ne_one ((c.coprime_dvd_right (⟨2, by ring⟩ : 2 * d ∣ 4 * d)).eq_one_of_dvd (by
    exact_mod_cast (prime_dvd_of_eq_neg_one e (x := d * X) (y := 2 * d) ⟨d * w ^ 2,
      mul_left_cancel₀ (by simp [a.1.ne_zero] : (p:ℤ) ≠ 0) (by linear_combination (-(d:ℤ)) * h)⟩).2))

theorem OMA.solution : type_of% @OMA.S_oeis_a327297.main := by
  rintro D ⟨H, ρ⟩ I _ σ
  by_contra Y
  obtain ⟨f, o, E, τ, S, U⟩ : ∃ f o, D = f * o ∧ o % 2 = 1 ∧ Squarefree o ∧
      (f = 1 ∧ o % 4 = 1 ∨ f = 4 ∧ o % 4 = 3 ∨ f = 8) := by
    rcases ρ with ⟨h, u⟩ | ⟨K, h | h, u⟩
    · exact ⟨1, D, by omega, by omega, u, .inl ⟨rfl, h⟩⟩
    · exact ⟨8, D / 8, by omega, by omega,
        by rw [show D / 4 = 2 * (D / 8) by omega] at u; exact u.of_mul_right, .inr (.inr rfl)⟩
    · exact ⟨4, D / 4, by omega, by omega, u, .inr (.inl ⟨rfl, h⟩)⟩
  have L : o ∣ D := Dvd.intro_left _ E.symm
  have M : ∀ p, p.Prime → p ∣ o → p % 2 = 1 := λ p g h ↦ g.eq_two_or_odd.resolve_left (by rintro rfl; omega)
  have C : ∀ p, p.Prime → p ∣ o → p.Coprime (4 * (D / p)) := by
    rintro p g ⟨e, rfl⟩
    rw [E, mul_left_comm, Nat.mul_div_cancel_left _ g.pos, ← mul_assoc]
    refine g.coprime_iff_not_dvd.2 λ h ↦ (g.dvd_mul.1 h).elim (λ h ↦ ?_)
      λ h ↦ g.prime.not_isUnit (S p (mul_dvd_mul_left p h))
    obtain rfl := (Nat.prime_dvd_prime_iff_eq g Nat.prime_two).1 (g.dvd_of_dvd_pow (h.trans
      (by rcases U with ⟨rfl, -⟩ | ⟨rfl, -⟩ | rfl <;> decide : 4 * f ∣ 2 ^ 5)))
    omega
  have Z (z t : ℕ) (h : z ≡ 1 [MOD t]) : J(z | t) = 1 := by
    rw [mod_left' (Int.natCast_modEq_iff.2 h), Nat.cast_one, one_left]
  have G : ∀ y p q : ℕ, y % 4 = 1 → J(D | y) = 1 → p.Prime → p ∣ o → q.Prime → q ∣ o →
      J(y | p) = -1 → J(-y | q) = -1 → False := by
    intro y p q α e g d j i Ξ Φ
    have : NeZero y := ⟨by omega⟩
    have β : Nat.Coprime D y := by
      simpa using not_not.1 (mt eq_zero_iff_not_coprime.2 (by rw [e]; decide : J(D | y) ≠ 0))
    obtain ⟨r, Ψ, γ, ζ⟩ := Nat.forall_exists_prime_gt_and_modEq (2 * D) (by omega : 4 * D ≠ 0)
      (Nat.Coprime.mul_right (by rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, α, Nat.gcd_one_left]) β.symm)
    have := Fact.mk γ
    obtain ⟨c, Q⟩ := isSquare_of_jacobiSym_eq_one (by
      rwa [mod_right' D (γ.odd_of_ne_two (by omega)), ζ, ← mod_right' D ⟨y / 2, by omega⟩] : J(D | r) = 1)
    obtain ⟨X, W, m, υ, η⟩ := A σ γ (c := c.val) (λ h ↦ by have := Int.le_of_dvd (by omega) h; omega)
      ((intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by simp [← Q, sq]))
    have e (t) (h : t ∣ o) : (r:ℤ) ≡ y [ZMOD t] := Int.natCast_modEq_iff.2 (ζ.of_dvd ((h.trans L).mul_left 4))
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 υ with rfl | rfl
    · have := Fact.mk g
      exact O (C p g d) (d.trans L) (by rwa [mod_left' (e p d)]) η
    · have := Fact.mk j
      exact O (C q j i) (i.trans L) (by rwa [mod_left' (e q i).neg]) η
  have B : ∀ q, q.Prime → q ∣ o → ∃ y, y % 4 = 1 ∧ J(D | y) = -1 ∧ J(y | q) = -1 ∧
      ∀ t, t.Prime → t ∣ o → t ≠ q → J(y | t) = 1 := by
    intro q j i
    have := Fact.mk j
    obtain ⟨n, φ⟩ := FiniteField.exists_nonsquare (F := ZMod q)
      (by rw [ringChar_zmod_n]; have := M q j i; omega)
    obtain ⟨y, H, v⟩ := Nat.chineseRemainder (C q j i) n.val 1
    have K : y % 4 = 1 := v.of_dvd (dvd_mul_right 4 _)
    have R : J(y | q) = -1 := nonsquare_iff_jacobiSym_eq_neg_one.2
      (by simpa [(natCast_eq_natCast_iff _ _ _).2 H] using φ)
    have θ := i.trans L
    refine ⟨y, K, ?_, R, λ t l k w ↦ Z _ _ (v.of_dvd (Dvd.dvd.mul_left
      ((l.dvd_mul.1 (show t ∣ q * (D / q) by rw [Nat.mul_div_cancel' θ]; exact k.trans L)).resolve_left
        (w ∘ (Nat.prime_dvd_prime_iff_eq l j).1)) 4))⟩
    rw [← Nat.mul_div_cancel' θ, Nat.cast_mul, mul_left,
      quadratic_reciprocity_one_mod_four' (Nat.odd_iff.2 (M q j i)) K, R,
      mod_right' _ ⟨y / 2, by omega⟩, v, ← mod_right' _ odd_one, one_right]
    rfl
  have P : ∀ q p t, (q.Prime ∧ q ∣ o ∨ q = 2 ∧ f = 8) → p.Prime → p ∣ o → t.Prime → t ∣ o →
      p ≠ q → t ≠ q → (t = p ∧ p % 4 = 1 ∨ t ≠ p ∧ t % 4 = 3) → False := by
    intro q p t j g d l k ε w h
    obtain ⟨z, ψ, Γ, ι⟩ : ∃ z, z % 4 = 1 ∧ J(D | z) = -1 ∧
        ∀ t, t.Prime → t ∣ o → t ≠ q → J(z | t) = 1 := by
      rcases j with ⟨j, i⟩ | ⟨rfl, rfl⟩
      · obtain ⟨y, H, v, -, K⟩ := B q j i
        exact ⟨y, H, v, K⟩
      · refine ⟨4 * o + 1, by omega, ?_, λ t _ h _ ↦
          Z _ _ ((Nat.modEq_zero_iff_dvd.2 (h.mul_left 4)).add_right 1)⟩
        rw [E, Nat.cast_mul, mul_left, show ((8:ℕ):ℤ) = 2 ^ 3 by norm_num, pow_left,
          at_two ⟨2 * o, by omega⟩, χ₈_nat_eq_if_mod_eight,
          quadratic_reciprocity_one_mod_four' (Nat.odd_iff.2 τ) (by omega),
          Z _ _ ((Nat.modEq_zero_iff_dvd.2 (dvd_mul_left o 4)).add_right 1)]
        norm_num [show (4 * o + 1) % 8 = 5 by omega, show (4 * o + 1) % 2 = 1 by omega]
    obtain ⟨y, Δ, β, κ, α⟩ := B p g d
    refine G (y * z) p t (by rw [Nat.mul_mod, Δ, ψ])
      (by rw [mul_right' _ (by omega) (by omega), β, Γ]; rfl) g d l k
      (by rw [Nat.cast_mul, mul_left, κ, ι p g d ε]; rfl) ?_
    rw [jacobiSym.neg _ (Nat.odd_iff.2 (M t l k)), Nat.cast_mul, mul_left, ι t l k w]
    rcases h with ⟨rfl, h⟩ | ⟨h, u⟩
    · rw [κ, χ₄_nat_one_mod_four h]; rfl
    · rw [α t l k h, χ₄_nat_three_mod_four u]; rfl
  have T : ∀ q p, (q.Prime ∧ q ∣ o ∨ q = 2 ∧ f = 8) → p.Prime → p ∣ o → p ≠ q → p % 4 = 3 :=
    λ q p j g d h ↦ by
      by_contra u
      exact P q p p j g d g d h h (.inl ⟨rfl, by have := M p g d; omega⟩)
  have F : ∀ q p t, (q.Prime ∧ q ∣ o ∨ q = 2 ∧ f = 8) → p.Prime → p ∣ o → t.Prime → t ∣ o →
      p ≠ q → t ≠ q → t ≠ p → False := λ q p t j g d l k H v R ↦
    P q p t j g d l k H v (.inr ⟨R, T p t (.inl ⟨g, d⟩) l k R⟩)
  have N : ∀ p, p.Prime → p ∣ o → p ≠ 2 := λ p g h e ↦ by have := M p g h; omega
  have Θ : o ≠ 1 := by
    rintro rfl
    rcases U with ⟨rfl, -⟩ | ⟨-, h⟩ | rfl
    · omega
    · omega
    · exact I ⟨2, 3, Nat.prime_two.prime, by norm_num, by norm_num [E]⟩
  obtain ⟨p, g, a, s⟩ := Nat.exists_prime_and_dvd Θ
  have d : p ∣ o := ⟨a, s⟩
  by_cases μ : a = 1
  · subst μ
    rcases U with ⟨rfl, -⟩ | ⟨rfl, h⟩ | rfl
    · exact I (by rw [E, s]; simpa using g.isPrimePow)
    · exact Y ⟨4, p, by rw [E, s, mul_one], .inl rfl, .inr (.inr ⟨g, by omega⟩)⟩
    · exact Y ⟨8, p, by rw [E, s, mul_one], .inr (.inl rfl),
        .inr (.inr ⟨g, T 2 p (.inr ⟨rfl, rfl⟩) g d (N p g d)⟩)⟩
  obtain ⟨q, j, b, x⟩ := Nat.exists_prime_and_dvd μ
  have i : q ∣ o := ⟨p * b, by rw [s, x]; ring⟩
  have V : q ≠ p := by rintro rfl; exact j.prime.not_isUnit (S q ⟨b, by rw [s, x]; ring⟩)
  have ν := T q p (.inl ⟨j, i⟩) g d V.symm
  have ξ := T p q (.inl ⟨g, d⟩) j i V
  by_cases ο : b = 1
  · subst ο
    rcases U with ⟨rfl, -⟩ | ⟨rfl, h⟩ | rfl
    · exact Y ⟨p, q, by rw [E, s, x]; ring, .inr (.inr ⟨g, ν⟩), .inr (.inr ⟨j, ξ⟩)⟩
    · rw [s, x, mul_one, Nat.mul_mod, ν, ξ] at h
      omega
    · exact F 2 p q (.inr ⟨rfl, rfl⟩) g d j i (N p g d) (N q j i) V
  obtain ⟨t, l, c, Q⟩ := Nat.exists_prime_and_dvd ο
  exact F q p t (.inl ⟨j, i⟩) g d l ⟨p * q * c, by rw [s, x, Q]; ring⟩ V.symm
    (by rintro rfl; exact l.prime.not_isUnit (S t ⟨p * c, by rw [s, x, Q]; ring⟩))
    (by rintro rfl; exact l.prime.not_isUnit (S t ⟨q * c, by rw [s, x, Q]; ring⟩))
