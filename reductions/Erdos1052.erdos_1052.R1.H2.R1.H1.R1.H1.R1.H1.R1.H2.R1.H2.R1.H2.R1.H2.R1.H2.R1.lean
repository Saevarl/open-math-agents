import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @Saevarl

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → padicValNat 2 n % 8 = 4 →
    ¬ 43 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → padicValNat 2 n % 8 = 4 →
    43 ∣ n → 19 ∣ n → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → padicValNat 2 n % 8 = 4 →
    43 ∣ n → ¬ 19 ∣ n → ¬ 103 ∣ n → padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → padicValNat 2 n % 8 = 4 →
    43 ∣ n → ¬ 19 ∣ n → 103 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n hn hc he _hmin hmod _hsieve _h664 _hksieve _h584
  by_cases h43 : 43 ∣ n
  · by_cases h19 : 19 ∣ n
    · exact (hB n hn hc he hmod h43 h19).trans ((le_max_right A B).trans (le_max_left _ _))
    · by_cases h103 : 103 ∣ n
      · exact (hD n hn hc he hmod h43 h19 h103).trans ((le_max_right C D).trans (le_max_right _ _))
      · exact (hC n hn hc he hmod h43 h19 h103).trans ((le_max_left C D).trans (le_max_right _ _))
  · exact (hA n hn hc he hmod h43).trans ((le_max_left A B).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
