import Std

/-! A concrete ordinary (3,2,6)-Armstrong code, from the K4 construction
at line 987. The check quantifies over every pair of words and every site.
It does not use the quantum lifting theorem. -/
namespace ParticleLoss.Six

def words : Vector (Vector (Fin 3) 6) 4 :=
  #v[#v[0,0,0,1,1,1], #v[0,1,1,0,0,2], #v[1,0,2,0,2,0], #v[2,2,0,2,0,0]]

def agree (a b : Fin 4) (i : Fin 6) : Prop := words[a][i] = words[b][i]

instance (a b : Fin 4) (i : Fin 6) : Decidable (agree a b i) :=
  inferInstanceAs (Decidable (words[a][i] = words[b][i]))

theorem each_pair_has_one_site :
    ∀ a b : Fin 4, a < b → ∃ j : Fin 6, ∀ i : Fin 6, agree a b i ↔ i = j := by
  decide

theorem each_site_has_a_pair :
    ∀ j : Fin 6, ∃ a b : Fin 4, a < b ∧ ∀ i : Fin 6, agree a b i ↔ i = j := by
  decide

def Covered (L : Fin 6 → Prop) : Prop :=
  ∃ a b : Fin 4, a < b ∧ ∀ i, L i → agree a b i

/-- The code's covered losses are exactly the empty set and the singletons. -/
theorem covered_iff (L : Fin 6 → Prop) :
    Covered L ↔ ∃ j : Fin 6, ∀ i, L i → i = j := by
  constructor
  · rintro ⟨a, b, hab, hL⟩
    obtain ⟨j, hj⟩ := each_pair_has_one_site a b hab
    exact ⟨j, fun i hi => (hj i).1 (hL i hi)⟩
  · rintro ⟨j, hL⟩
    obtain ⟨a, b, hab, hj⟩ := each_site_has_a_pair j
    exact ⟨a, b, hab, fun i hi => (hj i).2 (hL i hi)⟩

end ParticleLoss.Six
