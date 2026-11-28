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

-- Admitted — this is the open problem:
theorem efx_n4 : EFXConjecture4 := by sorry
