import OMAStatements.S_mo_214784
import Mathlib

namespace OMA.S_mo_214784.Proof

open Polynomial OMA.S_mo_214784

lemma key (n : ℕ) (hn : 0 < n) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n) (S : Finset (Fin n))
    (k : ℕ) (hk : k ≤ S.card) :
    (rootProduct ζ S).coeff (S.card - k) =
      (-1 : ℂ) ^ k * (∑ r : Fin n, (residueCount S k r : ℂ) * ζ ^ r.val) := by
  have h1 : rootProduct ζ S = ∏ a ∈ S, (X + C (-(ζ ^ a.val))) := by
    unfold rootProduct
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_neg, sub_eq_add_neg]
  rw [h1, Finset.prod_X_add_C_coeff S (fun a => -(ζ ^ a.val)) (Nat.sub_le _ _),
    Nat.sub_sub_self hk]
  have h2 : ∀ T ∈ S.powersetCard k, ∏ i ∈ T, (-(ζ ^ i.val)) =
      (-1 : ℂ) ^ k * ζ ^ ((∑ a ∈ T, a.val) % n) := by
    intro T hT
    have hc : T.card = k := (Finset.mem_powersetCard.1 hT).2
    have : ∀ i ∈ T, -(ζ ^ i.val) = (-1 : ℂ) * ζ ^ i.val := fun i _ => by ring
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, hc,
      Finset.prod_pow_eq_pow_sum]
    congr 1
    conv_lhs => rw [← Nat.div_add_mod (∑ a ∈ T, a.val) n]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  congr 1
  let g : Finset (Fin n) → Fin n := fun T => ⟨(∑ a ∈ T, a.val) % n, Nat.mod_lt _ hn⟩
  rw [← Finset.sum_fiberwise (S.powersetCard k) g]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hfil : (S.powersetCard k).filter (fun T => g T = r) =
      (S.powersetCard k).filter (fun T => (∑ a ∈ T, a.val) % n = r.val) := by
    refine Finset.filter_congr fun T _ => ?_
    simp [g, Fin.ext_iff]
  rw [hfil]
  have h3 : ∀ T ∈ (S.powersetCard k).filter (fun T => (∑ a ∈ T, a.val) % n = r.val),
      ζ ^ ((∑ a ∈ T, a.val) % n) = ζ ^ r.val := by
    intro T hT
    rw [(Finset.mem_filter.1 hT).2]
  rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
  rfl

end OMA.S_mo_214784.Proof

open Polynomial OMA.S_mo_214784 OMA.S_mo_214784.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_214784.main := by
  intro n hn ζ hζ S
  constructor
  · intro h k hk
    obtain ⟨c, hc, hcoef⟩ := h (S.card - k)
    exact ⟨c, hc, by rw [← key n hn ζ hζ S k hk, hcoef]⟩
  · intro h j
    by_cases hj : j ≤ S.card
    · obtain ⟨b, hb, hb'⟩ := h (S.card - j) (Nat.sub_le _ _)
      refine ⟨b, hb, ?_⟩
      rw [← hb', ← key n hn ζ hζ S (S.card - j) (Nat.sub_le _ _), Nat.sub_sub_self hj]
    · refine ⟨0, le_refl _, ?_⟩
      have hdeg : (rootProduct ζ S).natDegree = S.card := by
        unfold rootProduct
        exact natDegree_finsetProd_X_sub_C_eq_card S (fun a => ζ ^ a.val)
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)]
      simp
