/-
  EFX4_near_identical.lean: EFX allocations EXIST for four additive agents when three of them are close
  to one common valuation, whatever the fourth agent's valuation is.

      theorem NearIdentical.efx4_three_plus_one   (main result: agents 0, 1, 2 near K·b, agent 3 arbitrary)
      theorem NearIdentical.efx4_near_identical   (special case: all four agents near K·b)

  This is a partial result on the OPEN additive problem `EFXConjecture4Additive` (EFX4_additive.lean).
  It is not the conjecture: it covers only instances near the "diagonal" of identical valuations,
  the region that Alkassar–Fouz–Mehlhorn (arXiv:2608.08590) found hardest for their m ≤ 9 proof.

  Statement. Let b : goods → ℕ with b(g) ≥ 1 for every good (a common base valuation) and K ∈ ℕ.
  If agents 0, 1, 2 have integer weights with
      Σ_g |w_i(g) − K·b(g)| < K,
  and agent 3's weights are arbitrary, then some complete allocation is EFX (in the every-good-removable
  sense of EFX4.lean). The all-near-b case (efx4_near_identical) is the special case where agent 3 also
  satisfies the bound.

  Proof of the main result (formal, part "Three agents near a common valuation"). Maximise, lexicographically,
      ( − Σ_r b(X_r)² ,  # of agents 0–2 holding a minimum-b part ,  Σ of their d-values over such parts ).
  At a maximiser: (G1) the partition is b-EFX (else giving a good to a minimum holder lowers Σ b²); (G2) if agent 3
  holds a minimum part, every part is minimum (else swapping agent 3 with a non-minimum holder among 0–2 raises
  the count); (G3) every minimum holder among 0–2 wins every tight comparison (else a bundle swap raises the
  sum). Agent 3 then takes its favourite part, swapping with that part's holder. The holder receives agent 3's
  old part, which is either non-minimum (so it has no tight comparisons) or, by G2, all parts are minimum (so
  there are no tight comparisons at all). Paper proof for any number of agents: near_identical_EFX.pdf.
  Every bundle comparison under K·b differs by a multiple of K. So the hypothesis says each agent
  can break ties of K·b however it likes, but never reverses a strict comparison.

  Proof (fully formal below). The potential of an allocation, compared lexicographically:
      ( − Σ_r b(X_r)² ,  Σ over agents r whose bundle has the minimum b-value of d_r(X_r) ),
  where d_r = w_r − K·b, encoded as one integer. If agent i strongly envies X_j after removing g:
    * if b(X_i) < b(X_j \ g), or b(X_i) = b(X_j \ g) is not the minimum, some minimum holder p
      strongly envies X_j \ g at the base level; giving g to p strictly lowers Σ b².
    * if b(X_i) = b(X_j \ g) is the minimum, then i takes X_j \ g and j takes X_i ∪ {g}. Every
      b-value is unchanged and the second coordinate rises by d_i(X_j \ g) − d_i(X_i) > 0.
  So a potential-maximal allocation, which exists because the potential is bounded, is EFX.
  The same argument works for any number of agents (notes/near_identical_theorem.md); this file
  does n = 4 in the conventions of EFX4.lean.

  Prior work: Plaut–Roughgarden prove the exact identical-valuations case (d = 0). The first coordinate of
  the potential (a sum of squares, equivalently the variance of bundle values, with single-good transfers)
  is Brânzei's potential for identical valuations (arXiv:2510.05429, 2025). What I did not find in the
  literature is the extension to perturbed valuations: the second coordinate and the bundle-swap move,
  which together handle ties of the common valuation. It may still be folklore.

  Compile (Lean 4.37.0-rc1, core only, no Mathlib):  lean EFX4_near_identical.lean   (a few seconds)
  Trust base: Lean's kernel. No `sorry`, no `native_decide`; `#print axioms` at the end shows only
  propext, Classical.choice, Quot.sound.

  Everything between the two "verbatim" markers below is byte-for-byte EFX4.lean, except that its
  last two lines (the `sorry`-admitted `theorem efx_n4`) are left out.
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


namespace NearIdentical

theorem lsum_add {α : Type} (l : List α) (F G : α → Int) :
    (l.map (fun x => F x + G x)).sum = (l.map F).sum + (l.map G).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]; omega

theorem lsum_mul {α : Type} (l : List α) (K : Int) (F : α → Int) :
    (l.map (fun x => K * F x)).sum = K * (l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, Int.mul_add]

theorem lsum_point {m : Nat} (l : List (Fin m)) (hl : l.Nodup) (g : Fin m) (f : Fin m → Int) :
    (l.map (fun x => if x = g then f x else 0)).sum = if g ∈ l then f g else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    rw [ih hl.2]
    by_cases hag : a = g
    · subst hag; simp [hl.1]
    · have : ¬ g = a := fun h => hag h.symm
      simp [hag, this]

/-- `Σ_{x ∈ S} f x` over the goods `Fin m`, as an integer. -/
def isum {m : Nat} (f : Fin m → Int) (S : Fin m → Bool) : Int :=
  ((List.finRange m).map (fun x => if S x then f x else 0)).sum

/-- `Σ_x |f x|`. -/
def asum {m : Nat} (f : Fin m → Int) : Int :=
  ((List.finRange m).map (fun x => ((f x).natAbs : Int))).sum

theorem isum_ext {m : Nat} (f : Fin m → Int) {S T : Fin m → Bool} (h : ∀ x, S x = T x) :
    isum f S = isum f T := by
  have : S = T := funext h
  rw [this]

theorem isum_add_point {m : Nat} (f : Fin m → Int) {S S' : Fin m → Bool} (g : Fin m)
    (h : ∀ x, S' x = (S x || decide (x = g))) (hg : S g = false) :
    isum f S' = isum f S + f g := by
  unfold isum
  have hpt : ∀ x, (if S' x then f x else 0) = (if S x then f x else 0) + (if x = g then f x else 0) := by
    intro x
    rw [h x]
    by_cases hx : x = g
    · subst hx; simp [hg]
    · simp [hx]
  have : (fun x => if S' x then f x else 0) = (fun x => (if S x then f x else 0) + (if x = g then f x else 0)) :=
    funext hpt
  rw [this, lsum_add, lsum_point _ (List.nodup_finRange m) g f]
  simp [List.mem_finRange]

theorem isum_lin {m : Nat} (K : Int) (b d : Fin m → Int) (S : Fin m → Bool) :
    isum (fun x => K * b x + d x) S = K * isum b S + isum d S := by
  unfold isum
  have : (fun x => if S x then K * b x + d x else 0) =
      (fun x => K * (if S x then b x else 0) + (if S x then d x else 0)) := by
    funext x; cases S x <;> simp
  rw [this, lsum_add, lsum_mul]

theorem lsum_abs {m : Nat} (l : List (Fin m)) (d : Fin m → Int) (S : Fin m → Bool) :
    (l.map (fun x => if S x then d x else 0)).sum ≤ (l.map (fun x => ((d x).natAbs : Int))).sum ∧
      -(l.map (fun x => ((d x).natAbs : Int))).sum ≤ (l.map (fun x => if S x then d x else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    cases S a <;> simp <;> omega

theorem isum_abs {m : Nat} (d : Fin m → Int) (S : Fin m → Bool) :
    isum d S ≤ asum d ∧ -(asum d) ≤ isum d S :=
  lsum_abs _ d S

theorem lsum_disj {m : Nat} (l : List (Fin m)) (d : Fin m → Int) (S T : Fin m → Bool)
    (h : ∀ x, ¬ (S x = true ∧ T x = true)) :
    (l.map (fun x => if S x then d x else 0)).sum - (l.map (fun x => if T x then d x else 0)).sum ≤
        (l.map (fun x => ((d x).natAbs : Int))).sum ∧
      -(l.map (fun x => ((d x).natAbs : Int))).sum ≤
        (l.map (fun x => if S x then d x else 0)).sum - (l.map (fun x => if T x then d x else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a
    cases hS : S a <;> cases hT : T a <;> simp_all <;> omega

/-- The difference of `d`-sums over two disjoint bundles is at most `Σ |d|` in absolute value. -/
theorem isum_disj {m : Nat} (d : Fin m → Int) (S T : Fin m → Bool) (h : ∀ x, ¬ (S x = true ∧ T x = true)) :
    isum d S - isum d T ≤ asum d ∧ -(asum d) ≤ isum d S - isum d T :=
  lsum_disj _ d S T h

theorem asum_nonneg {m : Nat} (d : Fin m → Int) : 0 ≤ asum d := by
  have := isum_abs d (fun _ => false)
  have h0 : isum d (fun _ => false) = 0 := by
    unfold isum
    induction (List.finRange m) with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.sum_cons]; simp at ih ⊢; exact ih
  omega

end NearIdentical

namespace NearIdentical

/-- Give good `g` to agent `p`. -/
def moveGood {m : Nat} (alloc : Fin m → Fin 4) (g : Fin m) (p : Fin 4) : Fin m → Fin 4 :=
  fun x => if x = g then p else alloc x

/-- Agent `i` takes `X_j \ g`, agent `j` takes `X_i ∪ {g}`. -/
def bundleSwap {m : Nat} (alloc : Fin m → Fin 4) (i j : Fin 4) (g : Fin m) : Fin m → Fin 4 :=
  fun x => if x = g then j else if alloc x = j then i else if alloc x = i then j else alloc x

theorem bundle_false {m : Nat} (alloc : Fin m → Fin 4) (i : Fin 4) (g : Fin m) (h : alloc g ≠ i) :
    agentBundle alloc i g = false := by
  simp [agentBundle, h]

theorem erase_self {m : Nat} (alloc : Fin m → Fin 4) (j : Fin 4) (g : Fin m) :
    bundleErase alloc j g g = false := by
  simp [bundleErase]

theorem bundle_erase_point {m : Nat} (alloc : Fin m → Fin 4) (j : Fin 4) (g : Fin m) (hg : alloc g = j) :
    ∀ x, agentBundle alloc j x = (bundleErase alloc j g x || decide (x = g)) := by
  intro x
  by_cases hx : x = g
  · subst hx; simp [agentBundle, bundleErase, hg]
  · simp [agentBundle, bundleErase, hx]

theorem move_p {m : Nat} (alloc : Fin m → Fin 4) (g : Fin m) (p : Fin 4) :
    ∀ x, agentBundle (moveGood alloc g p) p x = (agentBundle alloc p x || decide (x = g)) := by
  intro x
  by_cases hx : x = g
  · subst hx; simp [agentBundle, moveGood]
  · simp [agentBundle, moveGood, hx]

theorem move_j {m : Nat} (alloc : Fin m → Fin 4) (g : Fin m) (p : Fin 4) (hp : alloc g ≠ p) :
    ∀ x, agentBundle (moveGood alloc g p) (alloc g) x = bundleErase alloc (alloc g) g x := by
  intro x
  by_cases hx : x = g
  · subst hx
    have : ¬ p = alloc x := fun h => hp h.symm
    simp [agentBundle, moveGood, bundleErase, this]
  · simp [agentBundle, moveGood, bundleErase, hx]

theorem move_other {m : Nat} (alloc : Fin m → Fin 4) (g : Fin m) (p r : Fin 4)
    (hrp : r ≠ p) (hrj : r ≠ alloc g) :
    ∀ x, agentBundle (moveGood alloc g p) r x = agentBundle alloc r x := by
  intro x
  by_cases hx : x = g
  · subst hx
    have h1 : ¬ p = r := fun h => hrp h.symm
    have h2 : ¬ alloc x = r := fun h => hrj h.symm
    simp [agentBundle, moveGood, h1, h2]
  · simp [agentBundle, moveGood, hx]

theorem swap_i {m : Nat} (alloc : Fin m → Fin 4) (i j : Fin 4) (g : Fin m) (hij : i ≠ j) :
    ∀ x, agentBundle (bundleSwap alloc i j g) i x = bundleErase alloc j g x := by
  intro x
  have hji : ¬ j = i := fun h => hij h.symm
  by_cases hx : x = g
  · subst hx; simp [agentBundle, bundleSwap, bundleErase, hji]
  · by_cases hj : alloc x = j
    · simp [agentBundle, bundleSwap, bundleErase, hx, hj]
    · by_cases hi : alloc x = i
      · simp [agentBundle, bundleSwap, bundleErase, hx, hj, hi, hji]
      · simp [agentBundle, bundleSwap, bundleErase, hx, hj, hi]

theorem swap_j {m : Nat} (alloc : Fin m → Fin 4) (i j : Fin 4) (g : Fin m) (hij : i ≠ j) :
    ∀ x, agentBundle (bundleSwap alloc i j g) j x = (agentBundle alloc i x || decide (x = g)) := by
  intro x
  have hji : ¬ j = i := fun h => hij h.symm
  by_cases hx : x = g
  · subst hx; simp [agentBundle, bundleSwap]
  · by_cases hj : alloc x = j
    · have : ¬ alloc x = i := fun h => hij (h.symm.trans hj)
      simp [agentBundle, bundleSwap, hx, hj, hji, hij]
    · by_cases hi : alloc x = i
      · simp [agentBundle, bundleSwap, hx, hj, hi]
      · simp [agentBundle, bundleSwap, hx, hj, hi]

theorem swap_other {m : Nat} (alloc : Fin m → Fin 4) (i j r : Fin 4) (g : Fin m) (hg : alloc g = j)
    (hij : i ≠ j) (hri : r ≠ i) (hrj : r ≠ j) :
    ∀ x, agentBundle (bundleSwap alloc i j g) r x = agentBundle alloc r x := by
  intro x
  have hjr : ¬ j = r := fun h => hrj h.symm
  have hir : ¬ i = r := fun h => hri h.symm
  by_cases hx : x = g
  · subst hx; simp [agentBundle, bundleSwap, hg, hjr]
  · by_cases hj : alloc x = j
    · simp [agentBundle, bundleSwap, hx, hj, hir, hjr]
    · by_cases hi : alloc x = i
      · simp [agentBundle, bundleSwap, hx, hi, hij, hjr, hir]
      · simp [agentBundle, bundleSwap, hx, hj, hi]

theorem disjoint_erase {m : Nat} (alloc : Fin m → Fin 4) (i j : Fin 4) (g : Fin m) (hij : i ≠ j) :
    ∀ x, ¬ (agentBundle alloc i x = true ∧ bundleErase alloc j g x = true) := by
  intro x ⟨h1, h2⟩
  simp [agentBundle, bundleErase] at h1 h2
  exact hij (h1.symm.trans h2.1)

end NearIdentical


namespace NearIdentical

theorem fin4_cases (p : Fin 4) : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
  match p with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp
  | ⟨2, _⟩ => simp
  | ⟨3, _⟩ => simp

def sum4 (f : Fin 4 → Int) : Int := f 0 + f 1 + f 2 + f 3

def mn4 (v : Fin 4 → Int) : Int := min (min (v 0) (v 1)) (min (v 2) (v 3))

theorem mn4_le (v : Fin 4 → Int) (r : Fin 4) : mn4 v ≤ v r := by
  unfold mn4
  rcases fin4_cases r with rfl | rfl | rfl | rfl <;> simp <;> omega

theorem mn4_attained (v : Fin 4 → Int) : ∃ p, v p = mn4 v := by
  have h : mn4 v = v 0 ∨ mn4 v = v 1 ∨ mn4 v = v 2 ∨ mn4 v = v 3 := by
    unfold mn4
    simp only [Int.min_def]
    split <;> split <;> split <;> omega
  rcases h with h | h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩
  · exact ⟨3, h.symm⟩

theorem sum4_update2 (f f' : Fin 4 → Int) (p q : Fin 4) (hpq : p ≠ q)
    (h : ∀ r, r ≠ p → r ≠ q → f' r = f r) :
    sum4 f' - sum4 f = (f' p - f p) + (f' q - f q) := by
  have e0 := h 0; have e1 := h 1; have e2 := h 2; have e3 := h 3
  unfold sum4
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;> rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | (simp at e0 e1 e2 e3; omega)

variable {m : Nat}

/-- Base value of every agent's bundle. -/
def Bv (b : Fin m → Int) (alloc : Fin m → Fin 4) : Fin 4 → Int :=
  fun r => isum b (agentBundle alloc r)

/-- Perturbation value of every agent's own bundle. -/
def Dv (d : Fin 4 → Fin m → Int) (alloc : Fin m → Fin 4) : Fin 4 → Int :=
  fun r => isum (d r) (agentBundle alloc r)

def SQ (b : Fin m → Int) (alloc : Fin m → Fin 4) : Int :=
  sum4 (fun r => Bv b alloc r * Bv b alloc r)

def Phi (b : Fin m → Int) (d : Fin 4 → Fin m → Int) (alloc : Fin m → Fin 4) : Int :=
  sum4 (fun r => if Bv b alloc r = mn4 (Bv b alloc) then Dv d alloc r else 0)

/-- The potential: lexicographically (−Σ base², Σ over minimum holders of their perturbation value). -/
def Pot (K : Int) (b : Fin m → Int) (d : Fin 4 → Fin m → Int) (alloc : Fin m → Fin 4) : Int :=
  -(8 * K) * SQ b alloc + Phi b d alloc

/-- Agent `i`'s valuation `K·b + d_i`. -/
def wv (K : Int) (b : Fin m → Int) (d : Fin 4 → Fin m → Int) : Fin 4 → (Fin m → Bool) → Int :=
  fun i S => K * isum b S + isum (d i) S

theorem K_pos {K : Int} {d : Fin 4 → Fin m → Int} (hd : ∀ r, asum (d r) < K) : 0 < K := by
  have := asum_nonneg (d 0); have := hd 0; omega

theorem Phi_bound {K : Int} (b : Fin m → Int) {d : Fin 4 → Fin m → Int} (hd : ∀ r, asum (d r) < K)
    (alloc : Fin m → Fin 4) : Phi b d alloc < 4 * K ∧ -(4 * K) < Phi b d alloc := by
  have t : ∀ r, (if Bv b alloc r = mn4 (Bv b alloc) then Dv d alloc r else 0) < K ∧
      -K < (if Bv b alloc r = mn4 (Bv b alloc) then Dv d alloc r else 0) := by
    intro r
    have ha := isum_abs (d r) (agentBundle alloc r)
    have hr := hd r
    have hn := asum_nonneg (d r)
    split
    · unfold Dv; omega
    · omega
  have t0 := t 0; have t1 := t 1; have t2 := t 2; have t3 := t 3
  unfold Phi sum4
  dsimp only
  omega

theorem sq_nonneg' (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have h : 0 ≤ -x := by omega
    have := Int.mul_nonneg h h
    rw [Int.neg_mul_neg] at this
    exact this

theorem SQ_nonneg (b : Fin m → Int) (alloc : Fin m → Fin 4) : 0 ≤ SQ b alloc := by
  unfold SQ sum4
  dsimp only
  have h0 := sq_nonneg' (Bv b alloc 0)
  have h1 := sq_nonneg' (Bv b alloc 1)
  have h2 := sq_nonneg' (Bv b alloc 2)
  have h3 := sq_nonneg' (Bv b alloc 3)
  omega

theorem Pot_lt {K : Int} (b : Fin m → Int) {d : Fin 4 → Fin m → Int} (hd : ∀ r, asum (d r) < K)
    (alloc : Fin m → Fin 4) : Pot K b d alloc < 4 * K := by
  have hK := K_pos hd
  have hs := SQ_nonneg b alloc
  have hp := (Phi_bound b hd alloc).1
  have : 0 ≤ (8 * K) * SQ b alloc := Int.mul_nonneg (by omega) hs
  unfold Pot
  rw [Int.neg_mul]
  omega

theorem Pot_gt_of_SQ {K : Int} (b : Fin m → Int) {d : Fin 4 → Fin m → Int} (hd : ∀ r, asum (d r) < K)
    (a a' : Fin m → Fin 4) (h : SQ b a' < SQ b a) : Pot K b d a < Pot K b d a' := by
  have hK := K_pos hd
  have p1 := Phi_bound b hd a
  have p2 := Phi_bound b hd a'
  have hm : 8 * K ≤ (8 * K) * (SQ b a - SQ b a') := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ SQ b a - SQ b a' by omega) (show 0 ≤ 8 * K by omega)
    simpa using this
  have e : (8 * K) * (SQ b a - SQ b a') = (8 * K) * SQ b a - (8 * K) * SQ b a' := Int.mul_sub _ _ _
  unfold Pot
  rw [Int.neg_mul, Int.neg_mul]
  omega

/-- If no allocation has a larger potential, the allocation is EFX for the valuations `K·b + d_i`. -/
theorem efx_of_max {K : Int} {b : Fin m → Int} {d : Fin 4 → Fin m → Int}
    (hb : ∀ x, 1 ≤ b x) (hd : ∀ r, asum (d r) < K) (alloc : Fin m → Fin 4)
    (hmax : ∀ a', Pot K b d a' ≤ Pot K b d alloc) : isEFX (wv K b d) alloc := by
  intro i j hij g hg
  show wv K b d i (bundleErase alloc j g) ≤ wv K b d i (agentBundle alloc i)
  apply Int.not_lt.mp
  intro hlt
  unfold wv at hlt
  have hK := K_pos hd
  have hdi := hd i
  have hdisj := isum_disj (d i) _ _ (disjoint_erase alloc i j g hij)
  -- Bi ≤ E: otherwise K·(Bi − E) ≥ K beats the perturbation
  have hBE : isum b (agentBundle alloc i) ≤ isum b (bundleErase alloc j g) := by
    apply Int.not_lt.mp
    intro hc
    have h1 : K ≤ K * (isum b (agentBundle alloc i) - isum b (bundleErase alloc j g)) := by
      have := Int.mul_le_mul_of_nonneg_left
        (show (1 : Int) ≤ isum b (agentBundle alloc i) - isum b (bundleErase alloc j g) by omega)
        (show 0 ≤ K by omega)
      simpa using this
    have e := Int.mul_sub K (isum b (agentBundle alloc i)) (isum b (bundleErase alloc j g))
    omega
  have hBj : Bv b alloc j = isum b (bundleErase alloc j g) + b g :=
    isum_add_point b g (bundle_erase_point alloc j g hg) (erase_self alloc j g)
  have hgi : alloc g ≠ i := by rw [hg]; exact fun h => hij h.symm
  have hmi := mn4_le (Bv b alloc) i
  obtain ⟨p, hp⟩ := mn4_attained (Bv b alloc)
  have hbg := hb g
  by_cases hcase : isum b (agentBundle alloc i) = isum b (bundleErase alloc j g) ∧
      isum b (agentBundle alloc i) = mn4 (Bv b alloc)
  · -- tight triple at a minimum part: bundle swap keeps all base values and raises Phi
    obtain ⟨h1, h2⟩ := hcase
    have hDlt : isum (d i) (agentBundle alloc i) < isum (d i) (bundleErase alloc j g) := by
      rw [h1] at hlt; omega
    have hB'i : Bv b (bundleSwap alloc i j g) i = isum b (bundleErase alloc j g) :=
      isum_ext b (swap_i alloc i j g hij)
    have hB'j : Bv b (bundleSwap alloc i j g) j = isum b (agentBundle alloc i) + b g :=
      isum_add_point b g (swap_j alloc i j g hij) (bundle_false alloc i g hgi)
    have hBeq : Bv b (bundleSwap alloc i j g) = Bv b alloc := by
      funext r
      by_cases hri : r = i
      · subst hri; rw [hB'i]; exact h1.symm
      · by_cases hrj : r = j
        · subst hrj; rw [hB'j, hBj, h1]
        · exact isum_ext b (swap_other alloc i j r g hg hij hri hrj)
    have hSQ : SQ b (bundleSwap alloc i j g) = SQ b alloc := by unfold SQ; rw [hBeq]
    have hD'i : Dv d (bundleSwap alloc i j g) i = isum (d i) (bundleErase alloc j g) :=
      isum_ext (d i) (swap_i alloc i j g hij)
    have hD'o : ∀ r, r ≠ i → r ≠ j → Dv d (bundleSwap alloc i j g) r = Dv d alloc r :=
      fun r h1 h2 => isum_ext (d r) (swap_other alloc i j r g hg hij h1 h2)
    have hjmin : ¬ Bv b alloc j = mn4 (Bv b alloc) := by
      rw [hBj, ← h2, ← h1]; omega
    have hPhi : Phi b d (bundleSwap alloc i j g) - Phi b d alloc =
        isum (d i) (bundleErase alloc j g) - isum (d i) (agentBundle alloc i) := by
      unfold Phi
      rw [hBeq]
      rw [sum4_update2 _ _ i j hij (fun r hri hrj => by simp only [hD'o r hri hrj])]
      have hii : Bv b alloc i = mn4 (Bv b alloc) := h2
      simp only [hii, hjmin, ite_true, ite_false, hD'i]
      unfold Dv; omega
    have hm := hmax (bundleSwap alloc i j g)
    unfold Pot at hm
    rw [hSQ] at hm
    omega
  · -- some minimum holder p strongly envies X_j \ g at the base level: give g to p
    have hE : mn4 (Bv b alloc) < isum b (bundleErase alloc j g) := by
      have : Bv b alloc i = isum b (agentBundle alloc i) := rfl
      omega
    have hpj : p ≠ j := by
      intro hpj
      rw [hpj] at hp
      omega
    have hgp : alloc g ≠ p := by rw [hg]; exact fun h => hpj h.symm
    have hB'p : Bv b (moveGood alloc g p) p = Bv b alloc p + b g :=
      isum_add_point b g (move_p alloc g p) (bundle_false alloc p g hgp)
    have hB'j : Bv b (moveGood alloc g p) j = isum b (bundleErase alloc j g) := by
      have := isum_ext b (move_j alloc g p hgp)
      rw [hg] at this
      exact this
    have hB'o : ∀ r, r ≠ p → r ≠ j → Bv b (moveGood alloc g p) r = Bv b alloc r :=
      fun r h1 h2 => isum_ext b (move_other alloc g p r h1 (by rw [hg]; exact h2))
    have hd2 := sum4_update2 (fun r => Bv b alloc r * Bv b alloc r)
      (fun r => Bv b (moveGood alloc g p) r * Bv b (moveGood alloc g p) r) p j hpj
      (fun r h1 h2 => by simp only [hB'o r h1 h2])
    simp only [hB'p, hB'j, hBj] at hd2
    have hring : (Bv b alloc p + b g) * (Bv b alloc p + b g) - Bv b alloc p * Bv b alloc p +
        (isum b (bundleErase alloc j g) * isum b (bundleErase alloc j g) -
          (isum b (bundleErase alloc j g) + b g) * (isum b (bundleErase alloc j g) + b g)) =
        2 * b g * (Bv b alloc p - isum b (bundleErase alloc j g)) := by grind
    have hneg : 2 * b g * (Bv b alloc p - isum b (bundleErase alloc j g)) < 0 :=
      Int.mul_neg_of_pos_of_neg (by omega) (by omega)
    have hSQlt : SQ b (moveGood alloc g p) < SQ b alloc := by
      unfold SQ
      omega
    have h3 := Pot_gt_of_SQ b hd alloc (moveGood alloc g p) hSQlt
    have h4 := hmax (moveGood alloc g p)
    omega

/-- Existence of an EFX allocation for valuations `K·b + d_i` with `b ≥ 1` and `Σ_g |d_i g| < K`. -/
theorem exists_efx {K : Int} {b : Fin m → Int} {d : Fin 4 → Fin m → Int}
    (hb : ∀ x, 1 ≤ b x) (hd : ∀ r, asum (d r) < K) : ∃ alloc : Fin m → Fin 4, isEFX (wv K b d) alloc := by
  have key : ∀ n : Nat, ∀ alloc : Fin m → Fin 4, (4 * K - Pot K b d alloc).toNat ≤ n →
      ∃ a, isEFX (wv K b d) a := by
    intro n
    induction n with
    | zero =>
      intro alloc h
      have := Pot_lt b hd alloc
      omega
    | succ n ih =>
      intro alloc h
      by_cases hm : ∀ a', Pot K b d a' ≤ Pot K b d alloc
      · exact ⟨alloc, efx_of_max hb hd alloc hm⟩
      · obtain ⟨a', ha'⟩ := Classical.not_forall.mp hm
        have hlt : Pot K b d alloc < Pot K b d a' := by omega
        have := Pot_lt b hd a'
        exact ih a' (by omega)
  exact key _ (fun _ => 0) (Nat.le_refl _)

end NearIdentical

namespace NearIdentical

/-- The value of bundle `S` under nonnegative integer weights `w` (as in EFX4_additive.lean). -/
def bundleSum {m : Nat} (w : Fin m → Nat) (S : Fin m → Bool) : Int :=
  ((List.finRange m).map (fun g => if S g then (w g : Int) else 0)).sum

/-- **Main theorem.** Four agents whose additive weights are all within ℓ¹-distance `K` of `K·b`, for one
common base `b ≥ 1`, have an EFX allocation. -/
theorem efx4_near_identical {m : Nat} (K : Nat) (b : Fin m → Nat) (w : Fin 4 → Fin m → Nat)
    (hb : ∀ g, 1 ≤ b g)
    (hw : ∀ i, ((List.finRange m).map (fun g => (((w i g : Int) - K * b g).natAbs : Int))).sum < K) :
    ∃ alloc : Fin m → Fin 4, isEFX (fun i => bundleSum (w i)) alloc := by
  let d : Fin 4 → Fin m → Int := fun i g => (w i g : Int) - K * b g
  have hd : ∀ r, asum (d r) < (K : Int) := fun r => hw r
  obtain ⟨alloc, ha⟩ := exists_efx (K := (K : Int)) (b := fun g => (b g : Int)) (d := d)
    (fun g => by have := hb g; omega) hd
  have hv : (fun i => bundleSum (w i)) = wv (K : Int) (fun g => (b g : Int)) d := by
    funext i S
    show isum (fun g => (w i g : Int)) S = (K : Int) * isum (fun g => (b g : Int)) S + isum (d i) S
    rw [← isum_lin]
    have : (fun g => (w i g : Int)) = (fun g => (K : Int) * (b g : Int) + d i g) := by
      funext g; show (w i g : Int) = (K : Int) * (b g : Int) + ((w i g : Int) - K * b g); omega
    rw [this]
  exact ⟨alloc, hv ▸ ha⟩

end NearIdentical


/-! ## The hypotheses are satisfiable (the theorem is not vacuous)
Five goods, base b = (2, 1, 1, 1, 1), K = 10, and four agents who break the ties of 10·b differently. -/
namespace NearIdentical
def bEx : Fin 5 → Nat := fun g => if g = 0 then 2 else 1
def wEx : Fin 4 → Fin 5 → Nat := fun i g =>
  10 * bEx g + (if g.val = i.val + 1 then 3 else 0) + (if g.val = (i.val + 2) % 5 then 1 else 0)
theorem ex_hyps : (∀ g, 1 ≤ bEx g) ∧
    ∀ i, ((List.finRange 5).map (fun g => (((wEx i g : Int) - 10 * bEx g).natAbs : Int))).sum < 10 := by
  decide
theorem ex_efx : ∃ alloc : Fin 5 → Fin 4, isEFX (fun i => bundleSum (wEx i)) alloc :=
  efx4_near_identical 10 bEx wEx ex_hyps.1 ex_hyps.2
end NearIdentical

/-! # Three agents near a common valuation plus one ARBITRARY agent -/

namespace NearIdentical

variable {m : Nat}

/-- Agent relabelling: `a` and `c` exchange bundles. -/
def sw (a c r : Fin 4) : Fin 4 := if r = a then c else if r = c then a else r

def swapAg (α : Fin m → Fin 4) (a c : Fin 4) : Fin m → Fin 4 :=
  fun x => if α x = a then c else if α x = c then a else α x

theorem sw_sw (a c r : Fin 4) : sw a c (sw a c r) = r := by
  unfold sw
  by_cases h1 : r = a <;> by_cases h2 : r = c <;> by_cases h3 : a = c <;> simp_all <;>
    (try split <;> simp_all) <;> (try split <;> simp_all)

theorem swapAg_eq_iff (α : Fin m → Fin 4) (a c j : Fin 4) (x : Fin m) :
    swapAg α a c x = j ↔ α x = sw a c j := by
  unfold swapAg sw
  by_cases h1 : α x = a <;> by_cases h2 : α x = c <;> by_cases h3 : j = a <;> by_cases h4 : j = c <;>
    simp_all <;> (try omega) <;> (try (constructor <;> intro h <;> simp_all)) <;> (try (intro h; simp_all))

theorem swapAg_bundle (α : Fin m → Fin 4) (a c r : Fin 4) :
    ∀ x, agentBundle (swapAg α a c) r x = agentBundle α (sw a c r) x := by
  intro x
  unfold agentBundle
  by_cases h : swapAg α a c x = r
  · have h' := (swapAg_eq_iff α a c r x).mp h
    simp [h, h']
  · have h' : ¬ α x = sw a c r := fun e => h ((swapAg_eq_iff α a c r x).mpr e)
    simp [h, h']

theorem swapAg_erase (α : Fin m → Fin 4) (a c j : Fin 4) (g : Fin m) :
    ∀ x, bundleErase (swapAg α a c) j g x = bundleErase α (sw a c j) g x := by
  intro x
  have := swapAg_bundle α a c j x
  unfold agentBundle at this
  unfold bundleErase
  rw [this]

theorem Bv_swapAg (b : Fin m → Int) (α : Fin m → Fin 4) (a c r : Fin 4) :
    Bv b (swapAg α a c) r = Bv b α (sw a c r) :=
  isum_ext b (swapAg_bundle α a c r)

theorem Dv_swapAg (d : Fin 4 → Fin m → Int) (α : Fin m → Fin 4) (a c r : Fin 4) :
    isum (d r) (agentBundle (swapAg α a c) r) = isum (d r) (agentBundle α (sw a c r)) :=
  isum_ext (d r) (swapAg_bundle α a c r)

theorem mn4_comp_sw (v : Fin 4 → Int) (a c : Fin 4) : mn4 (fun r => v (sw a c r)) = mn4 v := by
  obtain ⟨p, hp⟩ := mn4_attained v
  obtain ⟨q, hq⟩ := mn4_attained (fun r => v (sw a c r))
  have h1 := mn4_le (fun r => v (sw a c r)) (sw a c p)
  have h2 := mn4_le v (sw a c q)
  simp only [sw_sw] at h1
  omega

theorem sum4_comp_sw (f : Fin 4 → Int) (a c : Fin 4) : sum4 (fun r => f (sw a c r)) = sum4 f := by
  unfold sum4 sw
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;> rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
    simp <;> omega

theorem swapAg_self (α : Fin m → Fin 4) (a : Fin 4) : swapAg α a a = α := by
  funext x; unfold swapAg; by_cases h : α x = a <;> simp [h]

/-- `1` if agent `r` holds a part of minimum base value. -/
def lowI (b : Fin m → Int) (α : Fin m → Fin 4) (r : Fin 4) : Int :=
  if Bv b α r = mn4 (Bv b α) then 1 else 0

/-- Agent `r`'s perturbation value if it holds a minimum part, else 0. -/
def lowD (b : Fin m → Int) (d : Fin 4 → Fin m → Int) (α : Fin m → Fin 4) (r : Fin 4) : Int :=
  if Bv b α r = mn4 (Bv b α) then Dv d α r else 0

/-- Number of near-identical agents (0, 1, 2) holding minimum parts. -/
def nlowN (b : Fin m → Int) (α : Fin m → Fin 4) : Int :=
  sum4 (fun r => if r = 3 then 0 else lowI b α r)

/-- Sum of the near-identical minimum holders' perturbation values. -/
def PhiN (b : Fin m → Int) (d : Fin 4 → Fin m → Int) (α : Fin m → Fin 4) : Int :=
  sum4 (fun r => if r = 3 then 0 else lowD b d α r)

/-- Potential, lexicographic in (−Σ b², nlowN, PhiN), encoded as one integer. -/
def Pot3 (K : Int) (b : Fin m → Int) (d : Fin 4 → Fin m → Int) (α : Fin m → Fin 4) : Int :=
  -(64 * K) * SQ b α + (16 * K) * nlowN b α + PhiN b d α

theorem lowI_bounds (b : Fin m → Int) (α : Fin m → Fin 4) (r : Fin 4) : 0 ≤ lowI b α r ∧ lowI b α r ≤ 1 := by
  unfold lowI; split <;> omega

theorem nlowN_bounds (b : Fin m → Int) (α : Fin m → Fin 4) : 0 ≤ nlowN b α ∧ nlowN b α ≤ 3 := by
  have h0 := lowI_bounds b α 0; have h1 := lowI_bounds b α 1; have h2 := lowI_bounds b α 2
  unfold nlowN sum4; simp; omega

theorem PhiN_bounds {K : Int} (b : Fin m → Int) {d : Fin 4 → Fin m → Int} (hd : ∀ r, asum (d r) < K)
    (α : Fin m → Fin 4) : PhiN b d α < 3 * K ∧ -(3 * K) < PhiN b d α := by
  have t : ∀ r, lowD b d α r < K ∧ -K < lowD b d α r := by
    intro r
    have ha := isum_abs (d r) (agentBundle α r)
    have hr := hd r
    have hn := asum_nonneg (d r)
    unfold lowD; split
    · unfold Dv; omega
    · omega
  have t0 := t 0; have t1 := t 1; have t2 := t 2
  unfold PhiN sum4; simp; omega

theorem Pot3_lt {K : Int} (b : Fin m → Int) {d : Fin 4 → Fin m → Int} (hd : ∀ r, asum (d r) < K)
    (α : Fin m → Fin 4) : Pot3 K b d α < 52 * K := by
  have hK := K_pos hd
  have hs := SQ_nonneg b α
  have hn := nlowN_bounds b α
  have hp := PhiN_bounds b hd α
  have e1 : 0 ≤ (64 * K) * SQ b α := Int.mul_nonneg (by omega) hs
  have e2 : (16 * K) * nlowN b α ≤ (16 * K) * 3 := Int.mul_le_mul_of_nonneg_left hn.2 (by omega)
  unfold Pot3; rw [Int.neg_mul]; omega

/-- Comparing potentials: a strictly smaller Σ b² wins outright. -/
theorem Pot3_gt_of_SQ {K : Int} (b : Fin m → Int) {d : Fin 4 → Fin m → Int} (hd : ∀ r, asum (d r) < K)
    (a a' : Fin m → Fin 4) (h : SQ b a' < SQ b a) : Pot3 K b d a < Pot3 K b d a' := by
  have hK := K_pos hd
  have n1 := nlowN_bounds b a; have n2 := nlowN_bounds b a'
  have p1 := PhiN_bounds b hd a; have p2 := PhiN_bounds b hd a'
  have hm : 64 * K ≤ (64 * K) * (SQ b a - SQ b a') := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ SQ b a - SQ b a' by omega) (show 0 ≤ 64 * K by omega)
    simpa using this
  have e : (64 * K) * (SQ b a - SQ b a') = (64 * K) * SQ b a - (64 * K) * SQ b a' := Int.mul_sub _ _ _
  have f1 : (16 * K) * nlowN b a ≤ (16 * K) * 3 := Int.mul_le_mul_of_nonneg_left n1.2 (by omega)
  have f2 : 0 ≤ (16 * K) * nlowN b a' := Int.mul_nonneg (by omega) n2.1
  unfold Pot3; rw [Int.neg_mul, Int.neg_mul]; omega

/-- Same Σ b², more near-identical minimum holders: wins. -/
theorem Pot3_gt_of_nlow {K : Int} (b : Fin m → Int) {d : Fin 4 → Fin m → Int} (hd : ∀ r, asum (d r) < K)
    (a a' : Fin m → Fin 4) (hs : SQ b a' = SQ b a) (h : nlowN b a < nlowN b a') :
    Pot3 K b d a < Pot3 K b d a' := by
  have hK := K_pos hd
  have p1 := PhiN_bounds b hd a; have p2 := PhiN_bounds b hd a'
  have hm : 16 * K ≤ (16 * K) * (nlowN b a' - nlowN b a) := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ nlowN b a' - nlowN b a by omega) (show 0 ≤ 16 * K by omega)
    simpa using this
  have e : (16 * K) * (nlowN b a' - nlowN b a) = (16 * K) * nlowN b a' - (16 * K) * nlowN b a := Int.mul_sub _ _ _
  unfold Pot3; rw [hs]; omega

/-- Same Σ b² and nlowN, larger PhiN: wins. -/
theorem Pot3_gt_of_Phi {K : Int} (b : Fin m → Int) (d : Fin 4 → Fin m → Int)
    (a a' : Fin m → Fin 4) (hs : SQ b a' = SQ b a) (hn : nlowN b a' = nlowN b a) (h : PhiN b d a < PhiN b d a') :
    Pot3 K b d a < Pot3 K b d a' := by
  unfold Pot3; rw [hs, hn]; omega

/-- A bounded-above potential attains its maximum (finitely many allocations, by descent). -/
theorem exists_Pot3_max {K : Int} (b : Fin m → Int) {d : Fin 4 → Fin m → Int} (hd : ∀ r, asum (d r) < K) :
    ∃ α : Fin m → Fin 4, ∀ α', Pot3 K b d α' ≤ Pot3 K b d α := by
  have key : ∀ n : Nat, ∀ α : Fin m → Fin 4, (52 * K - Pot3 K b d α).toNat ≤ n →
      ∃ β : Fin m → Fin 4, ∀ α', Pot3 K b d α' ≤ Pot3 K b d β := by
    intro n
    induction n with
    | zero => intro α h; have := Pot3_lt b hd α; omega
    | succ n ih =>
      intro α h
      by_cases hm : ∀ α', Pot3 K b d α' ≤ Pot3 K b d α
      · exact ⟨α, hm⟩
      · obtain ⟨α', ha'⟩ := Classical.not_forall.mp hm
        have := Pot3_lt b hd α'
        exact ih α' (by omega)
  exact key _ (fun _ => 0) (Nat.le_refl _)

end NearIdentical


namespace NearIdentical

variable {m : Nat}

theorem lsum_mono_nonneg (l : List (Fin m)) (f : Fin m → Int) (hf : ∀ x, 0 ≤ f x) (S T : Fin m → Bool)
    (h : ∀ x, S x = true → T x = true) :
    (l.map (fun x => if S x then f x else 0)).sum ≤ (l.map (fun x => if T x then f x else 0)).sum := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : (if S a then f a else 0) ≤ (if T a then f a else 0) := by
      have := hf a
      cases hS : S a
      · cases T a <;> simp <;> omega
      · simp [h a hS]
    omega

theorem isum_mono_nonneg (f : Fin m → Int) (hf : ∀ x, 0 ≤ f x) (S T : Fin m → Bool)
    (h : ∀ x, S x = true → T x = true) : isum f S ≤ isum f T :=
  lsum_mono_nonneg _ f hf S T h

/-- (G1) A Pot3-maximiser is b-EFX. -/
theorem G1_bEFX {K : Int} {b : Fin m → Int} {d : Fin 4 → Fin m → Int} (hb : ∀ x, 1 ≤ b x)
    (hd : ∀ r, asum (d r) < K) (α : Fin m → Fin 4) (hmax : ∀ α', Pot3 K b d α' ≤ Pot3 K b d α)
    (i j : Fin 4) (hij : i ≠ j) (g : Fin m) (hg : α g = j) :
    isum b (bundleErase α j g) ≤ isum b (agentBundle α i) := by
  apply Int.not_lt.mp
  intro hlt
  obtain ⟨p, hp⟩ := mn4_attained (Bv b α)
  have hmi := mn4_le (Bv b α) i
  have hBj : Bv b α j = isum b (bundleErase α j g) + b g :=
    isum_add_point b g (bundle_erase_point α j g hg) (erase_self α j g)
  have hbg := hb g
  have hBi : Bv b α i = isum b (agentBundle α i) := rfl
  have hpj : p ≠ j := by intro hpj; rw [hpj] at hp; omega
  have hgp : α g ≠ p := by rw [hg]; exact fun h => hpj h.symm
  have hB'p : Bv b (moveGood α g p) p = Bv b α p + b g :=
    isum_add_point b g (move_p α g p) (bundle_false α p g hgp)
  have hB'j : Bv b (moveGood α g p) j = isum b (bundleErase α j g) := by
    have := isum_ext b (move_j α g p hgp)
    rw [hg] at this
    exact this
  have hB'o : ∀ r, r ≠ p → r ≠ j → Bv b (moveGood α g p) r = Bv b α r :=
    fun r h1 h2 => isum_ext b (move_other α g p r h1 (by rw [hg]; exact h2))
  have hd2 := sum4_update2 (fun r => Bv b α r * Bv b α r)
    (fun r => Bv b (moveGood α g p) r * Bv b (moveGood α g p) r) p j hpj
    (fun r h1 h2 => by simp only [hB'o r h1 h2])
  simp only [hB'p, hB'j, hBj] at hd2
  have hring : (Bv b α p + b g) * (Bv b α p + b g) - Bv b α p * Bv b α p +
      (isum b (bundleErase α j g) * isum b (bundleErase α j g) -
        (isum b (bundleErase α j g) + b g) * (isum b (bundleErase α j g) + b g)) =
      2 * b g * (Bv b α p - isum b (bundleErase α j g)) := by grind
  have hneg : 2 * b g * (Bv b α p - isum b (bundleErase α j g)) < 0 :=
    Int.mul_neg_of_pos_of_neg (by omega) (by omega)
  have hSQlt : SQ b (moveGood α g p) < SQ b α := by unfold SQ; omega
  have h3 := Pot3_gt_of_SQ b hd α (moveGood α g p) hSQlt
  have h4 := hmax (moveGood α g p)
  omega

/-- In a b-EFX allocation, a tight comparison comes from a minimum part and targets a non-minimum part. -/
theorem tight_low {b : Fin m → Int} (hb : ∀ x, 1 ≤ b x) (α : Fin m → Fin 4)
    (hbefx : ∀ i j : Fin 4, i ≠ j → ∀ g, α g = j → isum b (bundleErase α j g) ≤ isum b (agentBundle α i))
    (i j : Fin 4) (hij : i ≠ j) (g : Fin m) (hg : α g = j)
    (ht : isum b (agentBundle α i) = isum b (bundleErase α j g)) :
    Bv b α i = mn4 (Bv b α) ∧ mn4 (Bv b α) < Bv b α j := by
  obtain ⟨p, hp⟩ := mn4_attained (Bv b α)
  have hmi := mn4_le (Bv b α) i
  have hBj : Bv b α j = isum b (bundleErase α j g) + b g :=
    isum_add_point b g (bundle_erase_point α j g hg) (erase_self α j g)
  have hbg := hb g
  have hBi : Bv b α i = isum b (agentBundle α i) := rfl
  by_cases hpj : p = j
  · rw [hpj] at hp; omega
  · have h1 := hbefx p j hpj g hg
    have hBp : Bv b α p = isum b (agentBundle α p) := rfl
    constructor <;> omega

/-- (G2) If the outlier (agent 3) holds a minimum part, every agent does. -/
theorem G2_all_low {K : Int} {b : Fin m → Int} {d : Fin 4 → Fin m → Int} (hd : ∀ r, asum (d r) < K)
    (α : Fin m → Fin 4) (hmax : ∀ α', Pot3 K b d α' ≤ Pot3 K b d α)
    (h3 : Bv b α 3 = mn4 (Bv b α)) (j : Fin 4) : Bv b α j = mn4 (Bv b α) := by
  by_cases hj3 : j = 3
  · rw [hj3]; exact h3
  apply Classical.byContradiction
  intro hjl
  have hB' : ∀ r, Bv b (swapAg α 3 j) r = Bv b α (sw 3 j r) := Bv_swapAg b α 3 j
  have hfun : Bv b (swapAg α 3 j) = fun r => Bv b α (sw 3 j r) := funext hB'
  have hmn : mn4 (Bv b (swapAg α 3 j)) = mn4 (Bv b α) := by rw [hfun, mn4_comp_sw]
  have hSQ : SQ b (swapAg α 3 j) = SQ b α := by
    unfold SQ
    have : (fun r => Bv b (swapAg α 3 j) r * Bv b (swapAg α 3 j) r) =
        (fun r => (fun r => Bv b α r * Bv b α r) (sw 3 j r)) := by
      funext r; simp only [hB']
    rw [this]
    exact sum4_comp_sw (fun r => Bv b α r * Bv b α r) 3 j
  have hswj : sw 3 j j = 3 := by unfold sw; simp [hj3]
  have hsw3 : sw 3 j 3 = j := by unfold sw; simp
  have hupd := sum4_update2 (fun r => if r = 3 then (0 : Int) else lowI b α r)
    (fun r => if r = 3 then (0 : Int) else lowI b (swapAg α 3 j) r) 3 j (fun h => hj3 h.symm)
    (by
      intro r hr3 hrj
      have hsr : sw 3 j r = r := by unfold sw; simp [hr3, hrj]
      simp only [hr3, if_false]
      unfold lowI
      rw [hB' r, hmn, hsr])
  have hj1 : lowI b (swapAg α 3 j) j = 1 := by
    unfold lowI; rw [hB' j, hmn, hswj]; simp [h3]
  have hj0 : lowI b α j = 0 := by unfold lowI; simp [hjl]
  simp only [hj3, if_false, if_true] at hupd
  have hnl : nlowN b α < nlowN b (swapAg α 3 j) := by
    unfold nlowN
    rw [hj1, hj0] at hupd
    omega
  have h5 := Pot3_gt_of_nlow b hd α (swapAg α 3 j) hSQ hnl
  have h6 := hmax (swapAg α 3 j)
  omega

/-- (G3) A near-identical agent holding a minimum part is satisfied on every tight comparison. -/
theorem G3_tie {K : Int} {b : Fin m → Int} {d : Fin 4 → Fin m → Int} (hb : ∀ x, 1 ≤ b x)
    (hd : ∀ r, asum (d r) < K) (α : Fin m → Fin 4) (hmax : ∀ α', Pot3 K b d α' ≤ Pot3 K b d α)
    (hbefx : ∀ i j : Fin 4, i ≠ j → ∀ g, α g = j → isum b (bundleErase α j g) ≤ isum b (agentBundle α i))
    (i j : Fin 4) (hi3 : i ≠ 3) (hij : i ≠ j) (g : Fin m) (hg : α g = j)
    (ht : isum b (agentBundle α i) = isum b (bundleErase α j g)) :
    isum (d i) (bundleErase α j g) ≤ isum (d i) (agentBundle α i) := by
  apply Int.not_lt.mp
  intro hlt
  obtain ⟨hlow, hhigh⟩ := tight_low hb α hbefx i j hij g hg ht
  have hBj : Bv b α j = isum b (bundleErase α j g) + b g :=
    isum_add_point b g (bundle_erase_point α j g hg) (erase_self α j g)
  have hgi : α g ≠ i := by rw [hg]; exact fun h => hij h.symm
  have hB'i : Bv b (bundleSwap α i j g) i = isum b (bundleErase α j g) :=
    isum_ext b (swap_i α i j g hij)
  have hB'j : Bv b (bundleSwap α i j g) j = isum b (agentBundle α i) + b g :=
    isum_add_point b g (swap_j α i j g hij) (bundle_false α i g hgi)
  have hBeq : Bv b (bundleSwap α i j g) = Bv b α := by
    funext r
    by_cases hri : r = i
    · subst hri; rw [hB'i]; exact ht.symm
    · by_cases hrj : r = j
      · subst hrj; rw [hB'j, hBj, ht]
      · exact isum_ext b (swap_other α i j r g hg hij hri hrj)
  have hSQ : SQ b (bundleSwap α i j g) = SQ b α := by unfold SQ; rw [hBeq]
  have hnl : nlowN b (bundleSwap α i j g) = nlowN b α := by unfold nlowN lowI; rw [hBeq]
  have hD'i : Dv d (bundleSwap α i j g) i = isum (d i) (bundleErase α j g) :=
    isum_ext (d i) (swap_i α i j g hij)
  have hD'o : ∀ r, r ≠ i → r ≠ j → Dv d (bundleSwap α i j g) r = Dv d α r :=
    fun r h1 h2 => isum_ext (d r) (swap_other α i j r g hg hij h1 h2)
  have hupd := sum4_update2 (fun r => if r = 3 then (0 : Int) else lowD b d α r)
    (fun r => if r = 3 then (0 : Int) else lowD b d (bundleSwap α i j g) r) i j hij
    (by
      intro r h1 h2
      unfold lowD
      rw [hBeq, hD'o r h1 h2])
  have hi' : lowD b d (bundleSwap α i j g) i - lowD b d α i =
      isum (d i) (bundleErase α j g) - isum (d i) (agentBundle α i) := by
    unfold lowD; rw [hBeq]; simp only [hlow, if_true, hD'i]; rfl
  have hjn : ¬ Bv b α j = mn4 (Bv b α) := by omega
  have hj' : lowD b d (bundleSwap α i j g) j = lowD b d α j := by
    unfold lowD; rw [hBeq]; simp [hjn]
  have hPhi : PhiN b d α < PhiN b d (bundleSwap α i j g) := by
    unfold PhiN
    simp only [hi3, if_false] at hupd
    by_cases hj3 : j = 3
    · subst hj3; simp only [if_true] at hupd; omega
    · simp only [hj3, if_false] at hupd; omega
  have h5 := Pot3_gt_of_Phi (K := K) b d α (bundleSwap α i j g) hSQ hnl hPhi
  have h6 := hmax (bundleSwap α i j g)
  omega

/-- Valuations: agents 0, 1, 2 use `K·b + d_i`; agent 3 uses an arbitrary `u`. -/
def wv3 (K : Int) (b : Fin m → Int) (d : Fin 4 → Fin m → Int) (u : Fin m → Int) :
    Fin 4 → (Fin m → Bool) → Int :=
  fun i S => if i = 3 then isum u S else K * isum b S + isum (d i) S

/-- **3 + 1 theorem (core form).** -/
theorem exists_efx_3p1 {K : Int} {b : Fin m → Int} {d : Fin 4 → Fin m → Int} {u : Fin m → Int}
    (hb : ∀ x, 1 ≤ b x) (hd : ∀ r, asum (d r) < K) (hu : ∀ x, 0 ≤ u x) :
    ∃ α : Fin m → Fin 4, isEFX (wv3 K b d u) α := by
  obtain ⟨α, hmax⟩ := exists_Pot3_max b hd
  have hbefx : ∀ i j : Fin 4, i ≠ j → ∀ g, α g = j →
      isum b (bundleErase α j g) ≤ isum b (agentBundle α i) :=
    fun i j hij g hg => G1_bEFX hb hd α hmax i j hij g hg
  obtain ⟨k, hk⟩ := mn4_attained (fun r => - isum u (agentBundle α r))
  have hfav : ∀ r, isum u (agentBundle α r) ≤ isum u (agentBundle α k) := by
    intro r
    have := mn4_le (fun r => - isum u (agentBundle α r)) r
    try simp only at hk this
    omega
  refine ⟨swapAg α 3 k, ?_⟩
  intro i j hij g hg
  have hg' : α g = sw 3 k j := (swapAg_eq_iff α 3 k j g).mp hg
  have hbi : agentBundle (swapAg α 3 k) i = agentBundle α (sw 3 k i) := funext (swapAg_bundle α 3 k i)
  have hbe : bundleErase (swapAg α 3 k) j g = bundleErase α (sw 3 k j) g :=
    funext (swapAg_erase α 3 k j g)
  have hsij : sw 3 k i ≠ sw 3 k j := by
    intro h
    apply hij
    have := congrArg (sw 3 k) h
    simpa [sw_sw] using this
  show wv3 K b d u i (bundleErase (swapAg α 3 k) j g) ≤ wv3 K b d u i (agentBundle (swapAg α 3 k) i)
  rw [hbi, hbe]
  unfold wv3
  by_cases hi3 : i = 3
  · -- the outlier holds its favourite part
    subst hi3
    simp only [if_true]
    have hs3 : sw 3 k 3 = k := by unfold sw; simp
    rw [hs3]
    have hmono := isum_mono_nonneg u hu (bundleErase α (sw 3 k j) g) (agentBundle α (sw 3 k j))
      (by intro x hx; simp [bundleErase, agentBundle] at hx ⊢; exact hx.1)
    have := hfav (sw 3 k j)
    omega
  · simp only [hi3, if_false]
    have hBE := hbefx (sw 3 k i) (sw 3 k j) hsij g hg'
    have hdisj := isum_disj (d i) (agentBundle α (sw 3 k i)) (bundleErase α (sw 3 k j) g)
      (disjoint_erase α (sw 3 k i) (sw 3 k j) g hsij)
    have hdi := hd i
    have hK := K_pos hd
    by_cases hstrict : isum b (bundleErase α (sw 3 k j) g) < isum b (agentBundle α (sw 3 k i))
    · have h1 : K ≤ K * (isum b (agentBundle α (sw 3 k i)) - isum b (bundleErase α (sw 3 k j) g)) := by
        have := Int.mul_le_mul_of_nonneg_left
          (show (1 : Int) ≤ isum b (agentBundle α (sw 3 k i)) - isum b (bundleErase α (sw 3 k j) g) by omega)
          (show 0 ≤ K by omega)
        simpa using this
      have e := Int.mul_sub K (isum b (agentBundle α (sw 3 k i))) (isum b (bundleErase α (sw 3 k j) g))
      omega
    · have ht : isum b (agentBundle α (sw 3 k i)) = isum b (bundleErase α (sw 3 k j) g) := by omega
      obtain ⟨hlow, hhigh⟩ := tight_low hb α hbefx (sw 3 k i) (sw 3 k j) hsij g hg' ht
      by_cases hik : sw 3 k i = i
      · rw [hik] at ht hsij
        have := G3_tie hb hd α hmax hbefx i (sw 3 k j) hi3 hsij g hg' ht
        rw [hik, ht]
        omega
      · -- then i = k and agent i holds the outlier's former (minimum) part: everything is minimum
        have hk3 : sw 3 k i = 3 := by
          unfold sw at hik ⊢
          by_cases h1 : i = k
          · simp [hi3, h1]
          · simp [hi3, h1] at hik
        rw [hk3] at hlow
        have hall := G2_all_low hd α hmax hlow (sw 3 k j)
        omega

/-- **Theorem (EFX4 conventions).** Agents 0, 1, 2 have integer weights within ℓ¹-distance `K` of `K·b`
(common base `b ≥ 1`); agent 3's weights are arbitrary. Then an EFX allocation exists. -/
theorem efx4_three_plus_one {m : Nat} (K : Nat) (b : Fin m → Nat) (w : Fin 4 → Fin m → Nat)
    (hb : ∀ g, 1 ≤ b g)
    (hw : ∀ i : Fin 4, i ≠ 3 →
      ((List.finRange m).map (fun g => (((w i g : Int) - K * b g).natAbs : Int))).sum < K) :
    ∃ alloc : Fin m → Fin 4, isEFX (fun i => bundleSum (w i)) alloc := by
  let d : Fin 4 → Fin m → Int := fun i g => if i = 3 then 0 else (w i g : Int) - K * b g
  have hK : (0 : Int) < K := by
    have h0 := hw 0 (by decide)
    have h1 : 0 ≤ ((List.finRange m).map (fun g => (((w 0 g : Int) - K * b g).natAbs : Int))).sum :=
      asum_nonneg (fun g => (w 0 g : Int) - K * b g)
    omega
  have hd : ∀ r, asum (d r) < (K : Int) := by
    intro r
    by_cases hr : r = 3
    · have : asum (d r) = 0 := by
        unfold asum
        have : (fun x => (((d r) x).natAbs : Int)) = fun _ => 0 := by
          funext x; simp [d, hr]
        rw [this]
        induction (List.finRange m) with
        | nil => rfl
        | cons a l ih => simp only [List.map_cons, List.sum_cons]; simp at ih ⊢; exact ih
      omega
    · have h := hw r hr
      have : (d r) = fun g => (w r g : Int) - K * b g := by funext g; simp [d, hr]
      rw [this]
      exact h
  obtain ⟨alloc, ha⟩ := exists_efx_3p1 (K := (K : Int)) (b := fun g => (b g : Int)) (d := d)
    (u := fun g => (w 3 g : Int)) (fun g => by have := hb g; omega) hd (fun g => by omega)
  have hv : (fun i => bundleSum (w i)) = wv3 (K : Int) (fun g => (b g : Int)) d (fun g => (w 3 g : Int)) := by
    funext i S
    unfold wv3
    by_cases hi : i = 3
    · subst hi; simp only [if_true]; rfl
    · simp only [hi, if_false]
      show isum (fun g => (w i g : Int)) S = (K : Int) * isum (fun g => (b g : Int)) S + isum (d i) S
      rw [← isum_lin]
      have : (fun g => (w i g : Int)) = (fun g => (K : Int) * (b g : Int) + d i g) := by
        funext g; simp only [d, hi, if_false]; omega
      rw [this]
  exact ⟨alloc, hv ▸ ha⟩

end NearIdentical


/-! ## The 3 + 1 hypotheses are satisfiable with a very different fourth agent -/
namespace NearIdentical
def wEx31 : Fin 4 → Fin 5 → Nat := fun i g =>
  if i = 3 then (if g = 2 then 100 else 0) else wEx i g
theorem ex31_efx : ∃ alloc : Fin 5 → Fin 4, isEFX (fun i => bundleSum (wEx31 i)) alloc :=
  efx4_three_plus_one 10 bEx wEx31 (fun g => by revert g; decide) (by decide)
end NearIdentical

#print axioms NearIdentical.efx4_near_identical
#print axioms NearIdentical.efx4_three_plus_one
