/-
  EFX4_additive.lean: the four-agent EFX problem for ADDITIVE valuations, which is still open.

      def EFXConjecture4Additive : Prop

  STATUS: OPEN. This file states the problem precisely and proves basic facts about the
  statement. It does NOT prove the conjecture. As of November 2026 neither a proof nor a
  counterexample is known, so the theorem itself is deliberately left out (see the end of the
  file) rather than admitted with `sorry`.

  The statement. For every number m of goods and all valuations v₀, …, v₃ that are additive,
      vᵢ(S) = Σ_{g ∈ S} wᵢ(g)   with weights wᵢ(g) ∈ ℕ,
  some complete allocation (A₀, …, A₃) is EFX:
      vᵢ(Aᵢ) ≥ vᵢ(Aⱼ ∖ {g})   for all agents i ≠ j and every good g ∈ Aⱼ.

  It differs from `EFXConjecture4` (EFX4.lean) in one place only: the hypothesis
  `IsValuation (v i)` (any normalized monotone valuation) becomes `IsAdditive (v i)`. The
  definitions of EFX4.lean are reused verbatim. `EFXConjecture4` is false (EFX4_disproof.lean),
  but that counterexample is not additive (`vA_not_additive` below), so it says nothing here.

  Modelling choices, and why they lose no generality:
  * Integer weights. The literature allows real weights wᵢ(g) ≥ 0. Scaling one agent's weights
    by a positive constant changes nothing, so rational weights reduce to integer ones. For a
    fixed allocation the EFX conditions are finitely many non-strict linear inequalities in the
    weights, so the set of weight profiles that admit an EFX allocation is closed (a finite union
    of closed sets). It contains every rational profile, hence every real one. (This density
    argument is not formalized here: it needs the real numbers, i.e. Mathlib.)
  * EFX for every good g ∈ Aⱼ, as in EFX4.lean, rather than only for goods with wᵢ(g) > 0 (the
    original definition of Caragiannis et al., also used by Epoch AI). The two conjectures are
    equivalent: `efxConjecture4Additive_iff_pos`, proved below.
  * Complete allocations: `alloc : Fin m → Fin 4` gives every good to some agent. Allowing goods
    to stay unallocated ("charity") gives a different, weaker statement.

  What is known for four additive agents:
  * Three additive agents: EFX exists (Chaudhury, Garg, Mehlhorn, EC 2020; J. ACM 2024).
  * Four agents, EFX with at most one good left unallocated (Berger, Cohen, Feldman, Fiat,
    AAAI 2022).
  * Four agents, EF2X, i.e. envy-free up to any two goods (Ashuri, Gkatzelis, Sgouritsa,
    AAAI 2025).
  * EFX exists when m ≤ n + 3 = 7 goods (Mahara, Math. Oper. Res. 2024), and, by a
    computer-assisted proof, when m ≤ 9 (Alkassar, Fouz, Mehlhorn, arXiv:2608.08590, a
    preprint from August 2026).
  * Epoch AI lists the question (as a search for a counterexample) among its FrontierMath open
    problems.

  Proved below (core Lean 4.37.0-rc1, no Mathlib, no `sorry`, standard axioms only):
  * `isValuation_of_isAdditive`, `additive_of_monotone`: additive valuations satisfy
    `IsValuation`, so this conjecture is the additive special case of `EFXConjecture4`.
  * `efxConjecture4Additive_iff`: the same statement phrased directly with weight matrices.
  * `efxConjecture4Additive_iff_pos`: equivalence with the positively-valued-goods version.
  * `vA_not_additive`: the counterexample of EFX4_disproof.lean is not additive.
  * `efx4_additive_of_le_four`: the statement holds when m ≤ 4 (so it is not trivially false).
  * `decide` tests checking that `bundleSum` and `isEFX` compute what they should.

  Compile:  lean EFX4_additive.lean    (under a second)

  Everything between the two "verbatim" markers below is byte-for-byte EFX4.lean, except that
  its last two lines (the `sorry`-admitted `theorem efx_n4`) are left out.
-/

-- ======================= BEGIN VERBATIM COPY OF EFX4.lean =======================
-- EFX Conjecture for n = 4 Agents
-- Open problem in fair division / mathematical economics
--
-- Given m indivisible goods and 4 agents with monotone valuations,
-- does an EFX (envy-free up to any good) allocation always exist?
-- Known true for n ≤ 3 (Chaudhury et al., 2020). Open for n ≥ 4.
--
-- Goods: Fin m   Agents: Fin 4
-- A bundle is a characteristic function (Fin m → Bool)

-- A valid valuation: empty bundle = 0, adding a good never hurts
def IsValuation {m : Nat} (v : (Fin m → Bool) → Int) : Prop :=
  v (fun _ => false) = 0 ∧
  ∀ S T : Fin m → Bool, (∀ g, S g = true → T g = true) → v S ≤ v T

-- Agent i's bundle under allocation alloc
def agentBundle {m : Nat} (alloc : Fin m → Fin 4) (i : Fin 4) : Fin m → Bool :=
  fun g => decide (alloc g = i)

-- Agent j's bundle with item g removed
def bundleErase {m : Nat} (alloc : Fin m → Fin 4) (j : Fin 4) (g : Fin m) : Fin m → Bool :=
  fun h => decide (alloc h = j) && decide (h ≠ g)

-- Agent i does not EFX-envy agent j:
-- for every item g assigned to j, removing g from j's bundle leaves
-- a bundle that i values no more than their own
def noEFXEnvy {m : Nat} (v : Fin 4 → (Fin m → Bool) → Int)
    (alloc : Fin m → Fin 4) (i j : Fin 4) : Prop :=
  ∀ g : Fin m, alloc g = j →
    v i (agentBundle alloc i) ≥ v i (bundleErase alloc j g)

-- An allocation is EFX iff no agent EFX-envies any other
def isEFX {m : Nat} (v : Fin 4 → (Fin m → Bool) → Int)
    (alloc : Fin m → Fin 4) : Prop :=
  ∀ i j : Fin 4, i ≠ j → noEFXEnvy v alloc i j

-- THE OPEN CONJECTURE (n = 4):
-- For any m goods and 4 agents with valid monotone valuations,
-- an EFX allocation exists.
def EFXConjecture4 : Prop :=
  ∀ (m : Nat) (v : Fin 4 → (Fin m → Bool) → Int),
    (∀ i, IsValuation (v i)) →
    ∃ alloc : Fin m → Fin 4, isEFX v alloc

#check EFXConjecture4

-- ======================== END VERBATIM COPY OF EFX4.lean ========================

/-! ## The additive problem -/

/-- The value of bundle `S` under item weights `w`: the sum of `w g` over the goods `g ∈ S`. -/
def bundleSum {m : Nat} (w : Fin m → Nat) (S : Fin m → Bool) : Int :=
  ((List.finRange m).map (fun g => if S g then (w g : Int) else 0)).sum

/-- `v` is additive: `v S = Σ_{g ∈ S} w g` for some nonnegative integer weights `w`. -/
def IsAdditive {m : Nat} (v : (Fin m → Bool) → Int) : Prop :=
  ∃ w : Fin m → Nat, ∀ S : Fin m → Bool, v S = bundleSum w S

-- THE OPEN CONJECTURE (n = 4, additive valuations):
-- For any m goods and 4 agents with additive valuations, an EFX allocation exists.
def EFXConjecture4Additive : Prop :=
  ∀ (m : Nat) (v : Fin 4 → (Fin m → Bool) → Int),
    (∀ i, IsAdditive (v i)) →
    ∃ alloc : Fin m → Fin 4, isEFX v alloc

#check EFXConjecture4Additive

namespace EFX4Additive

/-! ## 1. Additive valuations are valuations in the sense of EFX4.lean -/

theorem sum_empty {m : Nat} (w : Fin m → Nat) (l : List (Fin m)) :
    (l.map (fun g => if (fun _ => false : Fin m → Bool) g then (w g : Int) else 0)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
    omega

theorem sum_mono {m : Nat} (w : Fin m → Nat) {S T : Fin m → Bool}
    (h : ∀ g, S g = true → T g = true) (l : List (Fin m)) :
    (l.map (fun g => if S g then (w g : Int) else 0)).sum ≤
      (l.map (fun g => if T g then (w g : Int) else 0)).sum := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : (if S a then (w a : Int) else 0) ≤ (if T a then (w a : Int) else 0) := by
      cases hS : S a
      · cases T a
        · exact Int.le_refl _
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [h a hS, ↓reduceIte]; exact Int.le_refl _
    omega

theorem isValuation_of_isAdditive {m : Nat} {v : (Fin m → Bool) → Int} (h : IsAdditive v) :
    IsValuation v := by
  obtain ⟨w, hw⟩ := h
  refine ⟨?_, ?_⟩
  · rw [hw]; exact sum_empty w _
  · intro S T hST
    rw [hw S, hw T]
    exact sum_mono w hST _

/-- The additive problem is the special case of `EFXConjecture4` for additive valuations. -/
theorem additive_of_monotone (H : EFXConjecture4) : EFXConjecture4Additive :=
  fun m v hv => H m v (fun i => isValuation_of_isAdditive (hv i))

/-! ## 2. The same statement, phrased with weight matrices -/

theorem efxConjecture4Additive_iff :
    EFXConjecture4Additive ↔
      ∀ (m : Nat) (w : Fin 4 → Fin m → Nat),
        ∃ alloc : Fin m → Fin 4, isEFX (fun i => bundleSum (w i)) alloc := by
  constructor
  · intro H m w
    exact H m (fun i => bundleSum (w i)) (fun i => ⟨w i, fun _ => rfl⟩)
  · intro H m v hv
    obtain ⟨w, hw⟩ := Classical.axiomOfChoice hv
    obtain ⟨alloc, ha⟩ := H m w
    have hv' : v = fun i => bundleSum (w i) := funext fun i => funext fun S => hw i S
    exact ⟨alloc, hv' ▸ ha⟩

/-! ## 3. Why EFX4_disproof.lean does not refute this statement

Additive valuations are modular: v S + v T = v (S ∪ T) + v (S ∩ T). Agent a's valuation in the
counterexample of EFX4_disproof.lean (copied below) is not: with S = {A₁} and T = {y} it gives
1 + 1 on the left and 6 + 0 on the right. -/

theorem sum_modular {m : Nat} (w : Fin m → Nat) (S T : Fin m → Bool) (l : List (Fin m)) :
    (l.map (fun g => if S g then (w g : Int) else 0)).sum +
        (l.map (fun g => if T g then (w g : Int) else 0)).sum =
      (l.map (fun g => if (S g || T g) then (w g : Int) else 0)).sum +
        (l.map (fun g => if (S g && T g) then (w g : Int) else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    cases S a <;> cases T a <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true, Bool.and_false,
        Bool.and_true] <;>
      omega

theorem modular_of_isAdditive {m : Nat} {v : (Fin m → Bool) → Int} (h : IsAdditive v)
    (S T : Fin m → Bool) :
    v S + v T = v (fun g => S g || T g) + v (fun g => S g && T g) := by
  obtain ⟨w, hw⟩ := h
  rw [hw S, hw T, hw (fun g => S g || T g), hw (fun g => S g && T g)]
  exact sum_modular w S T _

/-- Agent a's valuation from EFX4_disproof.lean (goods 0 1 = A₁ A₂, 2 3 = B₁ B₂, 4 5 = C₁ C₂,
6 = x, 7 = y, 8 = h), copied verbatim. -/
def baseVal (t u w x y ne : Bool) : Int :=
  if u && w && x then 7
  else if t && y then 6
  else if u && w then 5
  else if t && x then 4
  else if (u || w) && y then 3
  else if t && (u || w) then 2
  else if ne then 1
  else 0

def hasA (S : Fin 9 → Bool) : Bool := S 0 || S 1
def hasB (S : Fin 9 → Bool) : Bool := S 2 || S 3
def hasC (S : Fin 9 → Bool) : Bool := S 4 || S 5
def neG (S : Fin 9 → Bool) : Bool := S 0 || S 1 || S 2 || S 3 || S 4 || S 5 || S 6 || S 7
def vA (S : Fin 9 → Bool) : Int := baseVal (hasA S) (hasB S) (hasC S) (S 6) (S 7) (neG S)

theorem vA_not_additive : ¬ IsAdditive vA := by
  intro h
  have hm := modular_of_isAdditive h (fun g => decide (g = 0)) (fun g => decide (g = 7))
  revert hm
  decide

/-! ## 4. Sanity check: the statement holds when there are at most four goods -/

/-- With `m ≤ 4` goods, giving good `g` to agent `g` is EFX for any valuations in the sense of
EFX4.lean (removing a good from a one-good bundle leaves the empty bundle). -/
theorem efx4_of_le_four {m : Nat} (hm : m ≤ 4) (v : Fin 4 → (Fin m → Bool) → Int)
    (hv : ∀ i, IsValuation (v i)) : ∃ alloc : Fin m → Fin 4, isEFX v alloc := by
  refine ⟨fun g => ⟨g.val, by omega⟩, ?_⟩
  intro i j _ g hg
  have hempty : bundleErase (fun g : Fin m => (⟨g.val, by omega⟩ : Fin 4)) j g =
      (fun _ => false) := by
    funext h
    simp only [bundleErase, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hj : (⟨h.val, by omega⟩ : Fin 4) = j
    · right
      intro hne
      apply hne
      apply Fin.ext
      have h1 := congrArg Fin.val hj
      have h2 := congrArg Fin.val hg
      simp only at h1 h2
      omega
    · left; exact hj
  rw [hempty, (hv i).1]
  have h0 := (hv i).2 (fun _ => false) (agentBundle (fun g : Fin m => (⟨g.val, by omega⟩ : Fin 4)) i)
    (fun _ hf => absurd hf (by simp))
  rw [(hv i).1] at h0
  exact h0

theorem efx4_additive_of_le_four {m : Nat} (hm : m ≤ 4) (v : Fin 4 → (Fin m → Bool) → Int)
    (hv : ∀ i, IsAdditive (v i)) : ∃ alloc : Fin m → Fin 4, isEFX v alloc :=
  efx4_of_le_four hm v (fun i => isValuation_of_isAdditive (hv i))

/-! ## 5. Tests: the definitions compute what they should

Four agents with identical weights 4, 3, 2, 1, 1 on five goods. -/

def wTest : Fin 5 → Nat
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 2
  | ⟨_ + 3, _⟩ => 1

def allocGood : Fin 5 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨_ + 3, _⟩ => 3

def allocBad : Fin 5 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨_ + 4, _⟩ => 3

example : bundleSum wTest (fun _ => true) = 11 := by decide

/-- Bundles {g₀} {g₁} {g₂} {g₃, g₄} with values 4, 3, 2, 2: EFX. -/
example : isEFX (fun _ => bundleSum wTest) allocGood := by
  unfold isEFX noEFXEnvy; decide

/-- Bundles {g₀, g₁} {g₂} {g₃} {g₄}: agent 1 values {g₀, g₁} ∖ {g₁} at 4 > 2, so not EFX. -/
example : ¬ isEFX (fun _ => bundleSum wTest) allocBad := by
  unfold isEFX noEFXEnvy; decide

/-! ## 6. The "positively valued goods" version is equivalent

Caragiannis et al. (2019) defined EFX for additive valuations by requiring
vᵢ(Aᵢ) ≥ vᵢ(Aⱼ ∖ {g}) only for goods g ∈ Aⱼ with vᵢ(g) > 0 ("EFX₊"); Epoch AI's statement of
the open problem uses this version. For a single allocation it is weaker than `isEFX`, but the
two conjectures are equivalent: apply EFX₊ to the weights (m + 1)·w + 1, under which every good
is valued positively, and scale back down (`descale`). -/

/-- EFX₊ for a weight matrix `w`: the EFX inequality only for goods that `i` values positively. -/
def isEFXPos {m : Nat} (w : Fin 4 → Fin m → Nat) (alloc : Fin m → Fin 4) : Prop :=
  ∀ i j : Fin 4, i ≠ j → ∀ g : Fin m, alloc g = j → 0 < w i g →
    bundleSum (w i) (agentBundle alloc i) ≥ bundleSum (w i) (bundleErase alloc j g)

/-- The additive four-agent conjecture with EFX₊ in place of EFX. -/
def EFXConjecture4AdditivePos : Prop :=
  ∀ (m : Nat) (w : Fin 4 → Fin m → Nat), ∃ alloc : Fin m → Fin 4, isEFXPos w alloc

theorem sum_affine {m : Nat} (N : Nat) (w : Fin m → Nat) (S : Fin m → Bool) (l : List (Fin m)) :
    (l.map (fun g => if S g then ((N * w g + 1 : Nat) : Int) else 0)).sum =
      (N : Int) * (l.map (fun g => if S g then (w g : Int) else 0)).sum +
        (l.map (fun g => if S g then (1 : Int) else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]
    cases S a
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]; omega
    · simp only [↓reduceIte, Int.natCast_add, Int.natCast_mul]; omega

theorem sum_card_bounds {m : Nat} (S : Fin m → Bool) (l : List (Fin m)) :
    0 ≤ (l.map (fun g => if S g then (1 : Int) else 0)).sum ∧
      (l.map (fun g => if S g then (1 : Int) else 0)).sum ≤ l.length := by
  induction l with
  | nil => exact ⟨Int.le_refl _, Int.le_refl _⟩
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    cases S a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- With N = m + 1: if S is worth at least as much as T under the weights N·w + 1, then also
under w. (N·a + |S| ≥ N·b + |T| with 0 ≤ |S|, |T| ≤ m forces a ≥ b.) -/
theorem descale {m : Nat} (w : Fin m → Nat) (S T : Fin m → Bool)
    (h : bundleSum (fun g => (m + 1) * w g + 1) S ≥ bundleSum (fun g => (m + 1) * w g + 1) T) :
    bundleSum w S ≥ bundleSum w T := by
  unfold bundleSum at *
  rw [sum_affine (m + 1) w S, sum_affine (m + 1) w T] at h
  have hS := sum_card_bounds S (List.finRange m)
  have hT := sum_card_bounds T (List.finRange m)
  rw [List.length_finRange] at hS hT
  generalize (List.map (fun g => if S g = true then (w g : Int) else 0) (List.finRange m)).sum = a at *
  generalize (List.map (fun g => if T g = true then (w g : Int) else 0) (List.finRange m)).sum = b at *
  generalize (List.map (fun g => if S g = true then (1 : Int) else 0) (List.finRange m)).sum = c1 at *
  generalize (List.map (fun g => if T g = true then (1 : Int) else 0) (List.finRange m)).sum = c2 at *
  refine Int.not_lt.mp fun hlt => ?_
  have h1 : (1 : Int) ≤ b - a := by omega
  have h2 : ((m + 1 : Nat) : Int) * 1 ≤ ((m + 1 : Nat) : Int) * (b - a) :=
    Int.mul_le_mul_of_nonneg_left h1 (by omega)
  rw [Int.mul_one, Int.mul_sub] at h2
  omega

/-- The EFX (every good) and EFX₊ (positively valued goods) versions are equivalent. -/
theorem efxConjecture4Additive_iff_pos :
    EFXConjecture4Additive ↔ EFXConjecture4AdditivePos := by
  rw [efxConjecture4Additive_iff]
  constructor
  · intro H m w
    obtain ⟨alloc, ha⟩ := H m w
    exact ⟨alloc, fun i j hij g hg _ => ha i j hij g hg⟩
  · intro H m w
    obtain ⟨alloc, ha⟩ := H m (fun i g => (m + 1) * w i g + 1)
    exact ⟨alloc, fun i j hij g hg => descale (w i) _ _ (ha i j hij g hg (Nat.succ_pos _))⟩

end EFX4Additive

/-! ## The open theorem

No proof (and no counterexample) is known, so it is deliberately not stated here: an admitted
`theorem efx_n4_additive : EFXConjecture4Additive := by sorry` would add `sorryAx` to the
environment and could be used by accident. -/

-- Axiom audit. Expected: only standard axioms; in particular no `sorryAx`.
#print axioms EFX4Additive.additive_of_monotone
#print axioms EFX4Additive.efxConjecture4Additive_iff
#print axioms EFX4Additive.vA_not_additive
#print axioms EFX4Additive.efx4_additive_of_le_four
#print axioms EFX4Additive.efxConjecture4Additive_iff_pos
