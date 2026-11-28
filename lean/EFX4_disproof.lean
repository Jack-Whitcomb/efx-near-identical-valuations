/-
  EFX4_disproof.lean — the statement `EFXConjecture4` of EFX4.lean is FALSE.

      theorem efx_n4_false : ¬ EFXConjecture4

  There are 4 agents with integer-valued, normalized (v ∅ = 0), monotone valuations on
  9 goods for which NO complete allocation is EFX (in the "every good removable" sense
  of EFX4.lean). So `efx_n4 : EFXConjecture4` can never be proved; this file proves its
  negation instead.

  Where the instance comes from (I did not discover it):
    H. Akrami, S. Mackenzie, A. Mayorov, K. Mehlhorn, S. Srinivas, M. Suzuki,
    C. Weidenbach, "EFX Need Not Exist", arXiv:2604.18216 (v4, Nov 2026):
    § 3.1 gives three agents with monotone valuations on eight goods and no EFX
    allocation, and Lemma 3.5 pads such an instance to more agents. Here n = 4:
    one extra good h, two copies of the third agent, and the weight L = 8 on h.
    This file checks the whole argument again from scratch. It does not rely on the
    paper being correct.

  This does NOT contradict Chaudhury–Garg–Mehlhorn (2020). Their theorem covers three
  agents with ADDITIVE valuations. EFX4.lean quantifies over all MONOTONE valuations
  (`IsValuation`), a strictly larger class. For monotone valuations EFX already fails
  with three agents (the paper's 8-good instance, which is the core of the one below).

  Structure of the proof:
    1. `vCE_valid`   the four valuations satisfy `IsValuation`.
    2. `h_alone`     in an EFX allocation, the extra good h is its owner's only good
                     (proved by hand).
    3. `core`        a finite check that the kernel evaluates. For each of the 4 possible
                     owners of h and each of the 3^8 ways to give the other 8 goods to
                     the other 3 agents (26,244 allocations in all), some pair (i, g)
                     from a fixed candidate list is an explicit EFX violation: agent i
                     strictly prefers the bundle of g's owner, minus g, to its own.
                     `any_refutes_sound` shows that any such witness refutes EFX. The
                     candidate lists came from an untrusted Python search; they affect
                     only speed, never soundness.
    4. `efx_n4_false`.

  Trust base: Lean's kernel only. There is no `sorry`, no `native_decide`, and no new
  axiom (see `#print axioms` at the end). The finite check runs as 108 separate
  `decide +kernel` calls of 243 allocations each. Each call becomes its own auxiliary
  declaration, so kernel memory stays bounded.

  Compile (Lean 4.37.0-rc1, core only, no Mathlib):  lean EFX4_disproof.lean
  Measured cost: about 1 minute and under 600 MB of RAM.

  Everything between the two "verbatim" markers below is byte-for-byte EFX4.lean,
  except that its last two lines (the `sorry`-admitted `theorem efx_n4`) are left out.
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

namespace EFX4Disproof

/-! ## The instance

Goods (`Fin 9`):  0 1 = A₁ A₂,  2 3 = B₁ B₂,  4 5 = C₁ C₂,  6 = x,  7 = y,  8 = h.
Agents (`Fin 4`): 0 = a (type A), 1 = b (type B), 2 = c₁, 3 = c₂
                  (two copies of the type-C agent c of the three-agent instance).

Paper § 3.1, for an agent whose own type is T and whose other two types are U, W, on a
bundle S of the eight base goods:
  * v(S) = 7 if S contains a U-good, a W-good and x (the "exceptional triple");
  * otherwise v(S) is the value of the best pair in S, with pair values
      T·y = 6,  U·W = 5,  T·x = 4,  U·y = W·y = 3,  T·U = T·W = 2,  any other pair = 1;
    a singleton is worth 1 and ∅ is worth 0.
Every pair is worth at least 1, so the best pair is given by the first rule that fires in
the chain `baseVal` below. (`verify/check_instance.py` checks that chain against the
literal best-pair definition on all 3 × 256 bundles.)
Lemma 3.5 padding (3 → 4 agents): agents a and b ignore h, and each copy of c adds L = 8
when it holds h.
-/

/-- `t`, `u`, `w`: S contains a good of the own type / of each of the other two types.
`x`, `y`: S contains x / y.  `ne`: S contains at least one of the eight base goods. -/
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
/-- S meets the eight base goods {A₁, …, y} -/
def neG (S : Fin 9 → Bool) : Bool := S 0 || S 1 || S 2 || S 3 || S 4 || S 5 || S 6 || S 7

def vA (S : Fin 9 → Bool) : Int := baseVal (hasA S) (hasB S) (hasC S) (S 6) (S 7) (neG S)
def vB (S : Fin 9 → Bool) : Int := baseVal (hasB S) (hasA S) (hasC S) (S 6) (S 7) (neG S)
def vC (S : Fin 9 → Bool) : Int := baseVal (hasC S) (hasA S) (hasB S) (S 6) (S 7) (neG S)
/-- A copy of c values h at L = 8, more than any bundle of base goods is worth to it (≤ 7). -/
def vCopy (S : Fin 9 → Bool) : Int := (if S 8 = true then 8 else 0) + vC S

/-- The valuation profile of the counterexample. -/
def vCE : Fin 4 → (Fin 9 → Bool) → Int
  | ⟨0, _⟩ => vA
  | ⟨1, _⟩ => vB
  | ⟨_ + 2, _⟩ => vCopy

theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨_|_|_|_|i, hi⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

/-! ## 1. The four valuations satisfy `IsValuation` -/

/-- `baseVal` is monotone in each of its six Boolean features (2¹² cases). -/
theorem baseVal_mono : ∀ t t' : Bool, (t = true → t' = true) →
    ∀ u u' : Bool, (u = true → u' = true) → ∀ w w' : Bool, (w = true → w' = true) →
    ∀ x x' : Bool, (x = true → x' = true) → ∀ y y' : Bool, (y = true → y' = true) →
    ∀ ne ne' : Bool, (ne = true → ne' = true) →
      baseVal t u w x y ne ≤ baseVal t' u' w' x' y' ne' := by
  decide +kernel

theorem baseVal_le_seven : ∀ t u w x y ne : Bool, baseVal t u w x y ne ≤ 7 := by decide +kernel

theorem baseVal_nonneg : ∀ t u w x y ne : Bool, 0 ≤ baseVal t u w x y ne := by decide +kernel

theorem or2_mono {S T : Fin 9 → Bool} (h : ∀ g, S g = true → T g = true) (a b : Fin 9) :
    (S a || S b) = true → (T a || T b) = true := by
  simp only [Bool.or_eq_true]
  intro hab
  rcases hab with ha | hb
  · exact Or.inl (h a ha)
  · exact Or.inr (h b hb)

theorem neG_mono {S T : Fin 9 → Bool} (h : ∀ g, S g = true → T g = true) :
    neG S = true → neG T = true := by
  simp only [neG, Bool.or_eq_true]
  intro hs
  rcases hs with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h 0 h0)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h 1 h1)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h 2 h2))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h 3 h3)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (h 4 h4))))
  · exact Or.inl (Or.inl (Or.inr (h 5 h5)))
  · exact Or.inl (Or.inr (h 6 h6))
  · exact Or.inr (h 7 h7)

theorem vA_mono {S T : Fin 9 → Bool} (h : ∀ g, S g = true → T g = true) : vA S ≤ vA T :=
  baseVal_mono _ _ (or2_mono h 0 1) _ _ (or2_mono h 2 3) _ _ (or2_mono h 4 5)
    _ _ (h 6) _ _ (h 7) _ _ (neG_mono h)

theorem vB_mono {S T : Fin 9 → Bool} (h : ∀ g, S g = true → T g = true) : vB S ≤ vB T :=
  baseVal_mono _ _ (or2_mono h 2 3) _ _ (or2_mono h 0 1) _ _ (or2_mono h 4 5)
    _ _ (h 6) _ _ (h 7) _ _ (neG_mono h)

theorem vC_mono {S T : Fin 9 → Bool} (h : ∀ g, S g = true → T g = true) : vC S ≤ vC T :=
  baseVal_mono _ _ (or2_mono h 4 5) _ _ (or2_mono h 0 1) _ _ (or2_mono h 2 3)
    _ _ (h 6) _ _ (h 7) _ _ (neG_mono h)

theorem vC_le_seven (S : Fin 9 → Bool) : vC S ≤ 7 := baseVal_le_seven _ _ _ _ _ _

theorem vC_nonneg (S : Fin 9 → Bool) : 0 ≤ vC S := baseVal_nonneg _ _ _ _ _ _

theorem vCopy_mono {S T : Fin 9 → Bool} (h : ∀ g, S g = true → T g = true) :
    vCopy S ≤ vCopy T := by
  have hc : vC S ≤ vC T := vC_mono h
  have h8 : S 8 = true → T 8 = true := h 8
  unfold vCopy
  cases hS : S 8 <;> cases hT : T 8
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · exact absurd (h8 hS) (by simp [hT])
  · simp only [↓reduceIte]; omega

theorem vCE_valid : ∀ i, IsValuation (vCE i) := by
  intro i
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact ⟨by decide, fun _ _ h => vA_mono h⟩
  · exact ⟨by decide, fun _ _ h => vB_mono h⟩
  · exact ⟨by decide, fun _ _ h => vCopy_mono h⟩
  · exact ⟨by decide, fun _ _ h => vCopy_mono h⟩

/-! ## 2. In an EFX allocation, h is alone in its bundle -/

theorem vCE_copy (t : Fin 4) (ht : t = 2 ∨ t = 3) : vCE t = vCopy := by
  rcases ht with rfl | rfl <;> rfl

/-- If the owner of h held another good g, a copy t of c not holding h would value
(owner's bundle − g) ∋ h at ≥ 8, but its own h-free bundle at ≤ 7. -/
theorem h_alone (alloc : Fin 9 → Fin 4) (hE : isEFX vCE alloc) :
    ∀ g : Fin 9, g ≠ 8 → alloc g ≠ alloc 8 := by
  intro g hg8 hgj
  obtain ⟨t, ht, htj⟩ : ∃ t : Fin 4, (t = 2 ∨ t = 3) ∧ t ≠ alloc 8 := by
    by_cases h2 : alloc 8 = 2
    · exact ⟨3, Or.inr rfl, by rw [h2]; decide⟩
    · exact ⟨2, Or.inl rfl, fun e => h2 e.symm⟩
  have key := hE t (alloc 8) htj g hgj
  rw [vCE_copy t ht] at key
  have b1 : agentBundle alloc t 8 = false := by
    simp only [agentBundle, decide_eq_false_iff_not]
    exact fun e => htj e.symm
  have b2 : bundleErase alloc (alloc 8) g 8 = true := by
    have h8g : (8 : Fin 9) ≠ g := fun e => hg8 e.symm
    simp [bundleErase, h8g]
  unfold vCopy at key
  rw [b1, b2] at key
  have u1 := vC_le_seven (agentBundle alloc t)
  have u2 := vC_nonneg (bundleErase alloc (alloc 8) g)
  simp only [Bool.false_eq_true, ↓reduceIte] at key
  omega

/-! ## 3. A sound refutation checker -/

/-- Candidate `c = (i, g)` witnesses an EFX violation: `i` does not own `g`, and `i` strictly
prefers (bundle of `g`'s owner) − `g` to its own bundle. -/
def refutes (v : Fin 4 → (Fin 9 → Bool) → Int) (alloc : Fin 9 → Fin 4) (c : Fin 4 × Fin 9) :
    Bool :=
  decide (alloc c.2 ≠ c.1) &&
    decide (v c.1 (agentBundle alloc c.1) < v c.1 (bundleErase alloc (alloc c.2) c.2))

theorem refutes_sound {v : Fin 4 → (Fin 9 → Bool) → Int} {alloc : Fin 9 → Fin 4}
    {c : Fin 4 × Fin 9} (h : refutes v alloc c = true) : ¬ isEFX v alloc := by
  intro hE
  simp only [refutes, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hne, hlt⟩ := h
  have hge := hE c.1 (alloc c.2) (fun e => hne e.symm) c.2 rfl
  exact Int.lt_irrefl _ (Int.lt_of_lt_of_le hlt hge)

/-- Soundness for ANY candidate list. -/
theorem any_refutes_sound {v : Fin 4 → (Fin 9 → Bool) → Int} {alloc : Fin 9 → Fin 4}
    {cs : List (Fin 4 × Fin 9)} (h : cs.any (refutes v alloc) = true) : ¬ isEFX v alloc := by
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
  exact refutes_sound hc

/-- Candidate lists, indexed by the owner of h. They were found by a greedy search
(`verify/candidate_order.py`). Their only role is speed: soundness holds for any list. -/
def cands : Fin 4 → List (Fin 4 × Fin 9)
  | ⟨0, _⟩ => [(0, 0), (0, 1), (0, 2)]
  | ⟨1, _⟩ => [(1, 0), (1, 1), (1, 2)]
  | ⟨2, _⟩ => [(0, 2), (1, 4), (3, 0), (0, 6), (3, 3), (1, 1), (3, 6), (0, 5), (1, 6), (0, 0), (1, 2), (3, 4), (0, 1), (1, 3), (3, 5), (0, 3), (0, 4), (1, 0), (1, 5), (3, 1), (3, 2)]
  | ⟨_ + 3, _⟩ => [(0, 2), (1, 4), (2, 0), (0, 6), (2, 3), (1, 1), (2, 6), (0, 5), (1, 6), (0, 0), (1, 2), (2, 4), (0, 1), (1, 3), (2, 5), (0, 3), (0, 4), (1, 0), (1, 5), (2, 1), (2, 2)]

/-! ## 4. The finite core, evaluated by the kernel -/

/-- The allocation giving h (= good 8) to `o` and good `g < 8` to `a_g`. -/
def allocA (o a0 a1 a2 a3 a4 a5 a6 a7 : Fin 4) : Fin 9 → Fin 4
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5
  | ⟨6, _⟩ => a6
  | ⟨7, _⟩ => a7
  | ⟨_ + 8, _⟩ => o

/-- The 3⁵ = 243 allocations with h at `o`, goods 0, 1, 2 at `a0, a1, a2`, and goods
3, …, 7 at agents other than `o` are all refuted by some candidate. -/
def Chunk (o a0 a1 a2 : Fin 4) : Prop :=
  ∀ a3 : Fin 4, a3 ≠ o → ∀ a4 : Fin 4, a4 ≠ o → ∀ a5 : Fin 4, a5 ≠ o →
  ∀ a6 : Fin 4, a6 ≠ o → ∀ a7 : Fin 4, a7 ≠ o →
    (cands o).any (refutes vCE (allocA o a0 a1 a2 a3 a4 a5 a6 a7)) = true

/-- For each owner `o` of h: the 64 cases for `(a0, a1, a2)` either contradict a hypothesis
`aₖ ≠ o` or are one of the 27 chunks. Each chunk is a separate `decide +kernel` call, i.e. its
own kernel-checked auxiliary declaration, which keeps peak memory low. -/
theorem core0 (a0 a1 a2 : Fin 4) (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h2 : a2 ≠ 0) :
    Chunk 0 a0 a1 a2 := by
  rcases fin4_cases a0 with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases a1 with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases a2 with rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl h0
  | exact absurd rfl h1
  | exact absurd rfl h2
  | (unfold Chunk; decide +kernel)

theorem core1 (a0 a1 a2 : Fin 4) (h0 : a0 ≠ 1) (h1 : a1 ≠ 1) (h2 : a2 ≠ 1) :
    Chunk 1 a0 a1 a2 := by
  rcases fin4_cases a0 with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases a1 with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases a2 with rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl h0
  | exact absurd rfl h1
  | exact absurd rfl h2
  | (unfold Chunk; decide +kernel)

theorem core2 (a0 a1 a2 : Fin 4) (h0 : a0 ≠ 2) (h1 : a1 ≠ 2) (h2 : a2 ≠ 2) :
    Chunk 2 a0 a1 a2 := by
  rcases fin4_cases a0 with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases a1 with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases a2 with rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl h0
  | exact absurd rfl h1
  | exact absurd rfl h2
  | (unfold Chunk; decide +kernel)

theorem core3 (a0 a1 a2 : Fin 4) (h0 : a0 ≠ 3) (h1 : a1 ≠ 3) (h2 : a2 ≠ 3) :
    Chunk 3 a0 a1 a2 := by
  rcases fin4_cases a0 with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases a1 with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases a2 with rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl h0
  | exact absurd rfl h1
  | exact absurd rfl h2
  | (unfold Chunk; decide +kernel)

/-- All 4 · 3⁸ = 26,244 allocations in which h is its owner's only good are refuted. -/
theorem core (o a0 a1 a2 : Fin 4) (h0 : a0 ≠ o) (h1 : a1 ≠ o) (h2 : a2 ≠ o) :
    Chunk o a0 a1 a2 := by
  rcases fin4_cases o with rfl | rfl | rfl | rfl
  · exact core0 a0 a1 a2 h0 h1 h2
  · exact core1 a0 a1 a2 h0 h1 h2
  · exact core2 a0 a1 a2 h0 h1 h2
  · exact core3 a0 a1 a2 h0 h1 h2

/-! ## 5. Main theorem -/

theorem alloc_eq (alloc : Fin 9 → Fin 4) :
    allocA (alloc 8) (alloc 0) (alloc 1) (alloc 2) (alloc 3) (alloc 4) (alloc 5) (alloc 6)
      (alloc 7) = alloc := by
  funext g
  rcases g with ⟨_|_|_|_|_|_|_|_|_|g, hg⟩
  all_goals first | rfl | (exfalso; omega)

/-- No complete allocation of the 9 goods to the 4 agents is EFX for `vCE`. -/
theorem no_EFX (alloc : Fin 9 → Fin 4) : ¬ isEFX vCE alloc := by
  intro hE
  have alone := h_alone alloc hE
  have hc := core (alloc 8) (alloc 0) (alloc 1) (alloc 2)
    (alone 0 (by decide)) (alone 1 (by decide)) (alone 2 (by decide))
    (alloc 3) (alone 3 (by decide)) (alloc 4) (alone 4 (by decide))
    (alloc 5) (alone 5 (by decide)) (alloc 6) (alone 6 (by decide))
    (alloc 7) (alone 7 (by decide))
  rw [alloc_eq alloc] at hc
  exact any_refutes_sound hc hE

/-- An explicit counterexample: 4 agents, 9 goods, valid valuations, no EFX allocation. -/
theorem counterexample :
    ∃ v : Fin 4 → (Fin 9 → Bool) → Int,
      (∀ i, IsValuation (v i)) ∧ ∀ alloc : Fin 9 → Fin 4, ¬ isEFX v alloc :=
  ⟨vCE, vCE_valid, no_EFX⟩

end EFX4Disproof

/-- The statement `EFXConjecture4` of EFX4.lean is false. -/
theorem efx_n4_false : ¬ EFXConjecture4 := by
  intro H
  obtain ⟨alloc, hE⟩ := H 9 EFX4Disproof.vCE EFX4Disproof.vCE_valid
  exact EFX4Disproof.no_EFX alloc hE

-- Axiom audit. Expected: only standard axioms (propext, Classical.choice, Quot.sound).
-- In particular no `sorryAx`, and no `Lean.ofReduceBool` (which `native_decide` adds).
#print axioms efx_n4_false
