import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! Finite parts of *When Entanglement Persistence Meets Fragility under
Particle Loss*. The abstract index P denotes the distinct branch pairs.
No correspondence between coverage and a density operator is assumed here. -/
namespace ParticleLoss
open Finset
open scoped BigOperators

variable {V P : Type*}

def Covered (overlap : P → Finset V) (loss : Finset V) : Prop :=
  ∃ p, loss ⊆ overlap p

theorem covered_downward {overlap : P → Finset V} {s t : Finset V}
    (hst : s ⊆ t) (ht : Covered overlap t) : Covered overlap s := by
  obtain ⟨p, hp⟩ := ht
  exact ⟨p, hst.trans hp⟩

/-- Lines 542–546. Every ell-block contains an orthogonal site for a pair
iff that pair's overlap set has fewer than ell sites. -/
theorem block_criterion (s : Finset V) (ell : ℕ) :
    (∀ t : Finset V, t.card = ell → ¬ t ⊆ s) ↔ s.card < ell := by
  constructor
  · intro h
    by_contra! hle
    obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq hle
    exact h t hcard ht
  · intro h t ht hsub
    have := Finset.card_le_card hsub
    omega

variable [Fintype V]

/-- Lines 643–650 and 897. On every nonvacuous layer, the two exact
thresholds follow from the SAC witnesses once coverage is the loss model. -/
theorem exact_layers (overlap : P → Finset V) (k h : ℕ)
    (kn : k ≤ Fintype.card V)
    (cover : ∀ s : Finset V, s.card = k → Covered overlap s)
    (miss : ∃ s : Finset V, s.card = k+1 ∧ ¬ Covered overlap s)
    (cap : ∀ p, (overlap p).card ≤ h) (hit : ∃ p, (overlap p).card = h)
    (t : ℕ) (tn : t ≤ Fintype.card V) :
    ((∀ s : Finset V, s.card = t → Covered overlap s) ↔ t ≤ k) ∧
    ((∀ s : Finset V, s.card = t → ¬ Covered overlap s) ↔ h < t) := by
  constructor
  · constructor
    · intro allCov
      by_contra! lt
      obtain ⟨s, hs, hmiss⟩ := miss
      obtain ⟨u, hsu, hu⟩ := Finset.exists_superset_card_eq (s := s) (n := t) (by omega) tn
      exact hmiss (covered_downward hsu (allCov u hu))
    · intro tk s hs
      obtain ⟨u, hsu, hu⟩ := Finset.exists_superset_card_eq (s := s) (n := k) (by omega) kn
      exact covered_downward hsu (cover u hu)
  · constructor
    · intro noneCov
      by_contra! le
      obtain ⟨p, hp⟩ := hit
      obtain ⟨s, hsub, hs⟩ := Finset.exists_subset_card_eq (s := overlap p) (n := t) (by omega)
      exact noneCov s hs ⟨p, hsub⟩
    · rintro ht s hs ⟨p, hsub⟩
      have := card_le_card hsub
      have := cap p
      omega

variable [DecidableEq V]

/-- Lines 696–701. Counts the k-loss sets covered by an abstract finite
family. Instantiate P with unordered distinct branch pairs. -/
theorem covering_count [Fintype P] (overlap : P → Finset V) (k h : ℕ)
    (cap : ∀ p, (overlap p).card ≤ h)
    (cover : ∀ s : Finset V, s.card = k → Covered overlap s) :
    (Fintype.card V).choose k ≤ Fintype.card P * h.choose k := by
  classical
  have sub : (univ : Finset V).powersetCard k ⊆
      (univ : Finset P).biUnion (fun p => (overlap p).powersetCard k) := by
    intro s hs
    obtain ⟨_, hc⟩ := mem_powersetCard.mp hs
    obtain ⟨p, hp⟩ := cover s hc
    exact mem_biUnion.mpr ⟨p, mem_univ _, mem_powersetCard.mpr ⟨hp, hc⟩⟩
  calc
    (Fintype.card V).choose k = ((univ : Finset V).powersetCard k).card := by simp
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ p : P, ((overlap p).powersetCard k).card := card_biUnion_le
    _ ≤ ∑ _p : P, h.choose k := by
      apply sum_le_sum
      intro p _
      simpa using Nat.choose_le_choose k (cap p)
    _ = _ := by simp

/-- Lines 715–724. The minimum number of nonedges per site is an input.
The incidence bound itself does not need an extremal graph theorem. -/
theorem packing_count [Fintype P] (overlap : P → Finset V) (h m : ℕ)
    (cap : ∀ p, (overlap p).card ≤ h)
    (perSite : ∀ v, m ≤ ((univ : Finset P).filter (fun p => v ∈ overlap p)).card) :
    Fintype.card V * m ≤ Fintype.card P * h := by
  classical
  calc
    Fintype.card V * m = ∑ _v : V, m := by simp
    _ ≤ ∑ v : V, ((univ : Finset P).filter (fun p => v ∈ overlap p)).card :=
      sum_le_sum (fun v _ => perSite v)
    _ = ∑ v : V, ∑ p : P, if v ∈ overlap p then 1 else 0 := by simp
    _ = ∑ p : P, ∑ v : V, if v ∈ overlap p then 1 else 0 := sum_comm
    _ = ∑ p : P, (overlap p).card := by simp
    _ ≤ ∑ _p : P, h := sum_le_sum (fun p _ => cap p)
    _ = _ := by simp

/-- A short alternative for the converse at lines 979–985.
If there are enough branches, fix d+1 of them: they cannot be mutually
orthogonal at any site. With fewer branches use persistence at one site. -/
theorem single_loss_capacity {B : Type*} [Fintype B] [DecidableEq B]
    (overlap : Finset B → Finset V) (h d : ℕ)
    (cap : ∀ e : Finset B, e.card = 2 → (overlap e).card ≤ h)
    (persistence : ∀ j : V, ∃ e : Finset B, e.card = 2 ∧ j ∈ overlap e)
    (localDim : ∀ S : Finset B, S.card = d+1 → ∀ j : V,
      ∃ e ⊆ S, e.card = 2 ∧ j ∈ overlap e) :
    Fintype.card V ≤ (d+1).choose 2 * h := by
  classical
  have bound (S : Finset B) (small : S.card ≤ d+1)
      (witness : ∀ j : V, ∃ e ⊆ S, e.card = 2 ∧ j ∈ overlap e) :
      Fintype.card V ≤ (d+1).choose 2 * h := by
    let Ω : (S.powersetCard 2) → Finset V := fun e => overlap e.val
    have cp (p : S.powersetCard 2) : (Ω p).card ≤ h :=
      cap p.val (mem_powersetCard.mp p.property).2
    have site (j : V) : 1 ≤ ((univ : Finset (S.powersetCard 2)).filter
        (fun p => j ∈ Ω p)).card := by
      obtain ⟨e, he, hc, hj⟩ := witness j
      apply Finset.card_pos.mpr
      exact ⟨⟨e, mem_powersetCard.mpr ⟨he, hc⟩⟩, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    have total := packing_count Ω h 1 cp site
    have cnt : Fintype.card ↥(S.powersetCard 2) = S.card.choose 2 := by
      rw [Fintype.card_coe, card_powersetCard]
    rw [Nat.mul_one, cnt] at total
    exact total.trans (Nat.mul_le_mul_right h (Nat.choose_le_choose 2 small))
  by_cases enough : d+1 ≤ Fintype.card B
  · obtain ⟨S, _, hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset B))
      (n := d+1) (by simpa using enough)
    exact bound S hs.le (localDim S hs)
  · apply bound univ (by simp; omega)
    intro j
    obtain ⟨e, he, hj⟩ := persistence j
    exact ⟨e, subset_univ _, he, hj⟩

/-- Lines 872–877. Agreement on all coordinates outside E identifies a
codeword whenever at least iota coordinates remain. -/
theorem restriction_injective {Alphabet : Type*} [DecidableEq Alphabet]
    (C : Finset (V → Alphabet)) (iota : ℕ)
    (cap : ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
      ((univ : Finset V).filter (fun j => a j = b j)).card < iota)
    (E : Finset V) (enough : iota ≤ Fintype.card V - E.card)
    {a b : V → Alphabet} (ha : a ∈ C) (hb : b ∈ C)
    (agree : ∀ j ∉ E, a j = b j) : a = b := by
  classical
  by_contra hab
  have sub : Eᶜ ⊆ univ.filter (fun j => a j = b j) := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, agree j (mem_compl.mp hj)⟩
  have hc := card_le_card sub
  rw [card_compl] at hc
  have := cap a ha b hb hab
  omega

/-- Lines 877–879. No codeword projects to the hybrid string, since
every retained coordinate except j still agrees with a. -/
theorem hybrid_excluded {Alphabet : Type*} [DecidableEq Alphabet]
    (C : Finset (V → Alphabet)) (iota : ℕ)
    (cap : ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
      ((univ : Finset V).filter (fun j => a j = b j)).card < iota)
    (L : Finset V) (j : V) (hj : j ∉ L)
    (size : 2 * iota ≤ Fintype.card V) (small : L.card < iota)
    {a : V → Alphabet} (ha : a ∈ C) (x : Alphabet) (diff : x ≠ a j) :
    ¬ ∃ c ∈ C, c j = x ∧ ∀ i ∉ L, i ≠ j → c i = a i := by
  rintro ⟨c, hc, hcx, hrest⟩
  have enough : iota ≤ Fintype.card V - (insert j L).card := by
    rw [card_insert_of_notMem hj]
    omega
  have heq := restriction_injective C iota cap (insert j L) enough hc ha
    (fun i hi => hrest i (fun h => hi (mem_insert_of_mem h))
      (fun h => hi (mem_insert.mpr (Or.inl h))))
  exact diff (hcx.symm.trans (congrFun heq j))

end ParticleLoss
