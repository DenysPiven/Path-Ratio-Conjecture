import Mathlib

set_option linter.unusedSectionVars false

open Finset

namespace PathRatio

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Length of the edge `uv` in the arrangement `π`. -/
def len (π : V ≃ Fin (Fintype.card V)) (u v : V) : ℕ :=
  Int.natAbs ((π u : ℤ) - π v)

lemma len_comm (π : V ≃ Fin (Fintype.card V)) (u v : V) : len π u v = len π v u := by
  unfold len; rw [← Int.natAbs_neg]; ring_nf

/-- Sum of edge lengths of `G` in the arrangement `π`. -/
def D (π : V ≃ Fin (Fintype.card V)) : ℕ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨len π, len_comm π⟩ e

/-- Summing a symmetric function over darts counts every edge twice. -/
lemma sum_darts_sym (g : V → V → ℕ) (hg : ∀ u v, g u v = g v u) :
    ∑ d : G.Dart, g d.fst d.snd = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨g, hg⟩ e := by
  have h1 : ∀ d : G.Dart, g d.fst d.snd = Sym2.lift ⟨g, hg⟩ d.edge := fun d => rfl
  simp_rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := G.edgeFinset) (g := SimpleGraph.Dart.edge)
    (fun d _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Sym2.lift ⟨g, hg⟩ e) (fun d hd => by
    rw [(Finset.mem_filter.1 hd).2]), Finset.sum_const, smul_eq_mul]
  rw [G.dart_edge_fiber_card e (by simpa using he)]

/-- Summing a vertex function over dart sources weights it by degree. -/
lemma sum_darts_fst (f : V → ℤ) :
    ∑ d : G.Dart, f d.fst = ∑ v, (G.degree v : ℤ) * f v := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun d : G.Dart => d.fst)
    (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f v) (fun d hd => by
    rw [(Finset.mem_filter.1 hd).2]), Finset.sum_const, nsmul_eq_mul,
    G.dart_fst_fiber_card_eq_degree v]

lemma sum_darts_snd (f : V → ℤ) :
    ∑ d : G.Dart, f d.snd = ∑ d : G.Dart, f d.fst :=
  Fintype.sum_equiv (SimpleGraph.Dart.symm_involutive.toPerm _) _ _ (fun _ => rfl)


/-! ## Upper bound: every edge is at most the sum of its endpoint radii -/

/-- Twice the distance of position `i` from the centre `(n-1)/2`. -/
def rad (n i : ℕ) : ℤ := |2 * (i : ℤ) - ((n : ℤ) - 1)|

lemma rad_nonneg (n i : ℕ) : 0 ≤ rad n i := abs_nonneg _

lemma rad_le (n i : ℕ) (hi : i < n) : rad n i ≤ n - 1 := by
  unfold rad; rw [abs_le]; constructor <;> omega

lemma two_len_le (π : V ≃ Fin (Fintype.card V)) (u v : V) :
    2 * (len π u v : ℤ) ≤ rad (Fintype.card V) (π u) + rad (Fintype.card V) (π v) := by
  unfold len rad
  rw [Int.natCast_natAbs, ← abs_two, ← abs_mul, abs_two]
  have := abs_sub_le (2 * ((π u : ℕ) : ℤ)) ((Fintype.card V : ℤ) - 1) (2 * ((π v : ℕ) : ℤ))
  rw [abs_sub_comm ((Fintype.card V : ℤ) - 1)] at this
  convert this using 2; ring

/-- `∑_{i<n} |2i - (n-1)| = ⌊n²/2⌋`. -/
lemma sum_rad_range (n : ℕ) : ∑ i ∈ range n, rad n i = ((n * n / 2 : ℕ) : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [rad]
  | more n ih _ =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h : ∀ i ∈ range n, rad (n + 2) (i + 1) = rad n i := by
      intro i _; unfold rad; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl h, ih]
    have h2 : (n + 2) * (n + 2) / 2 = n * n / 2 + (2 * n + 2) := by
      rw [show (n + 2) * (n + 2) = n * n + (2 * n + 2) * 2 by ring, Nat.add_mul_div_right _ _ two_pos]
    rw [h2]; unfold rad; push_cast
    rw [abs_of_nonneg (by omega), abs_of_nonpos (by omega)]; ring

lemma sum_rad (π : V ≃ Fin (Fintype.card V)) :
    ∑ v, rad (Fintype.card V) (π v) = ((Fintype.card V * Fintype.card V / 2 : ℕ) : ℤ) := by
  rw [← sum_rad_range, Fintype.sum_equiv π (fun v => rad _ (π v)) (fun i => rad _ i) (fun _ => rfl),
    Fin.sum_univ_eq_sum_range (fun i => rad (Fintype.card V) i)]

/-- `2·D ≤ ∑ deg(v)·rad(v)`. -/
lemma two_D_le (π : V ≃ Fin (Fintype.card V)) :
    2 * (D G π : ℤ) ≤ ∑ v, (G.degree v : ℤ) * rad (Fintype.card V) (π v) := by
  have h := sum_darts_sym G (len π) (len_comm π)
  have key : 2 * (2 * (D G π : ℤ)) ≤ 2 * ∑ v, (G.degree v : ℤ) * rad (Fintype.card V) (π v) := by
    calc 2 * (2 * (D G π : ℤ)) = ∑ d : G.Dart, 2 * (len π d.fst d.snd : ℤ) := by
          rw [← Finset.mul_sum]; unfold D; exact_mod_cast congrArg (2 * ·) h.symm
      _ ≤ ∑ d : G.Dart, (rad _ (π d.fst) + rad _ (π d.snd)) :=
          Finset.sum_le_sum fun d _ => two_len_le π _ _
      _ = 2 * ∑ v, (G.degree v : ℤ) * rad (Fintype.card V) (π v) := by
          rw [Finset.sum_add_distrib, sum_darts_snd G (fun v => rad _ (π v)), ← two_mul,
            sum_darts_fst G (fun v => rad _ (π v))]
  linarith


/-! ## Lower bound: an inner leaf is jumped over by some edge -/

variable {G}

lemma pos_eq (σ : V ≃ Fin (Fintype.card V)) {u v : V} (h : (σ u : ℕ) = σ v) : u = v :=
  σ.injective (Fin.ext h)

/-- In a connected graph, a leaf that is not at either end of the line lies strictly under
some edge. -/
lemma exists_jump (hG : G.Connected) (σ : V ≃ Fin (Fintype.card V)) (v : V)
    (hv : G.degree v = 1) (h0 : 0 < (σ v : ℕ)) (h1 : (σ v : ℕ) + 1 < Fintype.card V) :
    ∃ d : G.Dart, (σ d.fst : ℕ) < σ v ∧ (σ v : ℕ) < σ d.snd := by
  by_contra hno
  simp only [not_exists, not_and, not_lt] at hno
  set a := σ.symm ⟨0, by omega⟩
  set b := σ.symm ⟨Fintype.card V - 1, by omega⟩
  have ha : (σ a : ℕ) = 0 := by simp [a]
  have hb : (σ b : ℕ) = Fintype.card V - 1 := by simp [b]
  obtain ⟨p⟩ := hG.preconnected a v
  obtain ⟨d1, -, h1a, h1b⟩ := p.exists_boundary_dart {u | (σ u : ℕ) < σ v}
    (show (σ a : ℕ) < σ v by omega) (show ¬ (σ v : ℕ) < σ v by omega)
  obtain ⟨q⟩ := hG.preconnected v b
  obtain ⟨d2, -, h2a, h2b⟩ := q.exists_boundary_dart {u | (σ u : ℕ) ≤ σ v}
    (show (σ v : ℕ) ≤ σ v from le_rfl) (show ¬ (σ b : ℕ) ≤ σ v by omega)
  simp only [Set.mem_ofPred_eq, not_lt, not_le] at h1a h1b h2a h2b
  have e1 : d1.snd = v := pos_eq σ (le_antisymm (hno d1 h1a) h1b)
  have e2 : d2.fst = v := by
    by_contra hne
    have : (σ d2.fst : ℕ) < σ v := lt_of_le_of_ne h2a (fun h => hne (pos_eq σ h))
    exact absurd (hno d2 this) (not_le.2 h2b)
  have n1 : d1.fst ∈ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset]; exact e1 ▸ d1.adj.symm
  have n2 : d2.snd ∈ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset]; exact e2 ▸ d2.adj
  have hne : d1.fst ≠ d2.snd := by
    intro h; have := congrArg (fun x => (σ x : ℕ)) h; omega
  have := Finset.one_lt_card.2 ⟨_, n1, _, n2, hne⟩
  rw [SimpleGraph.card_neighborFinset_eq_degree] at this
  omega

/-- Leaves that are not at position `0` or `n - 1`. -/
def innerLeaves (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V ≃ Fin (Fintype.card V)) : Finset V :=
  univ.filter fun v => G.degree v = 1 ∧ 0 < (σ v : ℕ) ∧ (σ v : ℕ) + 1 < Fintype.card V

/-- The vertex `v` lies strictly between the ends of the dart `d`. -/
def Between (σ : V ≃ Fin (Fintype.card V)) (d : G.Dart) (v : V) : Prop :=
  ((σ d.fst : ℕ) < σ v ∧ (σ v : ℕ) < σ d.snd) ∨ ((σ d.snd : ℕ) < σ v ∧ (σ v : ℕ) < σ d.fst)

instance (σ : V ≃ Fin (Fintype.card V)) (d : G.Dart) : DecidablePred (Between σ d) :=
  fun _ => by unfold Between; infer_instance

lemma len_eq (σ : V ≃ Fin (Fintype.card V)) (u v : V) :
    (len σ u v : ℤ) = |((σ u : ℕ) : ℤ) - (σ v : ℕ)| := by
  unfold len; rw [Int.natCast_natAbs]

/-- An edge of length `ℓ` has `ℓ - 1` positions strictly under it. -/
lemma one_add_card_between_le (σ : V ≃ Fin (Fintype.card V)) (d : G.Dart) :
    1 + #((innerLeaves G σ).filter (Between σ d)) ≤ (len σ d.fst d.snd : ℤ) := by
  set a : ℕ := (σ d.fst : ℕ)
  set b : ℕ := (σ d.snd : ℕ)
  have hab : a ≠ b := fun h => d.adj.ne (pos_eq σ h)
  have hc : #((innerLeaves G σ).filter (Between σ d)) ≤ #(Finset.Ioo (min a b) (max a b)) := by
    refine Finset.card_le_card_of_injOn (fun v => (σ v : ℕ)) ?_ ?_
    · intro v hv
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv
      simp only [Finset.coe_Ioo, Set.mem_Ioo]
      rcases hv.2 with h | h <;> omega
    · intro u _ v _ h; exact pos_eq σ h
  rw [Nat.card_Ioo] at hc
  rw [len_eq]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by omega)]; rw [min_eq_left h, max_eq_right h] at hc; omega
  · rw [abs_of_nonneg (by omega)]; rw [min_eq_right h, max_eq_left h] at hc; omega

/-- `D ≥ (#edges) + (#inner leaves)` for a connected graph. -/
lemma D_ge (hG : G.Connected) (σ : V ≃ Fin (Fintype.card V)) :
    (#G.edgeFinset : ℤ) + #(innerLeaves G σ) ≤ D G σ := by
  have h := sum_darts_sym G (len σ) (len_comm σ)
  have hsum : (2 * D G σ : ℤ) = ∑ d : G.Dart, (len σ d.fst d.snd : ℤ) := by
    unfold D; exact_mod_cast h.symm
  have hcard : ∑ d : G.Dart, (1 : ℤ) = 2 * #G.edgeFinset := by
    rw [Finset.sum_const, Finset.card_univ, G.dart_card_eq_twice_card_edges]; simp
  have hswap : ∑ d : G.Dart, (#((innerLeaves G σ).filter (Between σ d)) : ℤ) =
      ∑ v ∈ innerLeaves G σ, (#(univ.filter fun d : G.Dart => Between σ d v) : ℤ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  have htwo : ∀ v ∈ innerLeaves G σ, (2 : ℤ) ≤ #(univ.filter fun d : G.Dart => Between σ d v) := by
    intro v hv
    simp only [innerLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨d, hd1, hd2⟩ := exists_jump hG σ v hv.1 hv.2.1 hv.2.2
    have hsub : ({d, d.symm} : Finset G.Dart) ⊆ univ.filter fun d : G.Dart => Between σ d v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl
      · exact Or.inl ⟨hd1, hd2⟩
      · exact Or.inr ⟨hd1, hd2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair d.symm_ne.symm] at this
    exact_mod_cast this
  have h1 : ∑ d : G.Dart, (1 + (#((innerLeaves G σ).filter (Between σ d)) : ℤ)) ≤
      ∑ d : G.Dart, (len σ d.fst d.snd : ℤ) :=
    Finset.sum_le_sum fun d _ => one_add_card_between_le σ d
  have h2 : 2 * (#(innerLeaves G σ) : ℤ) ≤
      ∑ v ∈ innerLeaves G σ, (#(univ.filter fun d : G.Dart => Between σ d v) : ℤ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun v hv => by simpa using htwo v hv
  rw [Finset.sum_add_distrib, hcard, hswap, ← hsum] at h1
  linarith

/-- At most two leaves sit at the ends of the line. -/
lemma card_leaves_le (σ : V ≃ Fin (Fintype.card V)) (hn : 2 ≤ Fintype.card V) :
    #(univ.filter fun v => G.degree v = 1) ≤ #(innerLeaves G σ) + 2 := by
  set a := σ.symm ⟨0, by omega⟩
  set b := σ.symm ⟨Fintype.card V - 1, by omega⟩
  have hsub : univ.filter (fun v => G.degree v = 1) ⊆ innerLeaves G σ ∪ {a, b} := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [innerLeaves, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : 0 < (σ v : ℕ)
    · by_cases h1 : (σ v : ℕ) + 1 < Fintype.card V
      · exact Or.inl ⟨hv, h0, h1⟩
      · right; right; apply pos_eq σ; simp [b]; omega
    · right; left; apply pos_eq σ; simp [a]; omega
  calc _ ≤ #(innerLeaves G σ ∪ {a, b}) := Finset.card_le_card hsub
    _ ≤ #(innerLeaves G σ) + #({a, b} : Finset V) := Finset.card_union_le _ _
    _ ≤ _ := by have := Finset.card_le_two (a := a) (b := b); omega

/-! ## Degree bookkeeping -/

lemma one_le_degree (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (v : V) : 1 ≤ G.degree v := by
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨p⟩ := hG.preconnected v w
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {v} rfl (by simpa using hw)
  rw [Set.mem_singleton_iff] at h1
  exact (G.degree_pos_iff_exists_adj v).2 ⟨d.snd, h1 ▸ d.adj⟩

/-- `excess v = deg v - 2` for inner vertices and `0` for leaves. -/
def excess (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℤ := (G.degree v : ℤ) - 2 + if G.degree v = 1 then 1 else 0

lemma excess_nonneg {v : V} (h : 1 ≤ G.degree v) : 0 ≤ excess G v := by
  unfold excess; split_ifs with h1 <;> omega

lemma sum_excess :
    ∑ v, excess G v = 2 * (#G.edgeFinset : ℤ) - 2 * Fintype.card V +
      #(univ.filter fun v => G.degree v = 1) := by
  simp only [excess, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Finset.sum_boole, nsmul_eq_mul]
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]; push_cast; ring

/-- Two distinct positions have radii summing to at least `2` (i.e. `r_i + r_j ≥ 1`). -/
lemma two_le_rad_add (π : V ≃ Fin (Fintype.card V)) {a b : V} (hab : a ≠ b) :
    2 ≤ rad (Fintype.card V) (π a) + rad (Fintype.card V) (π b) := by
  have hne : (π a : ℕ) ≠ π b := fun h => hab (pos_eq π h)
  unfold rad
  have := le_abs_self (2 * ((π a : ℕ) : ℤ) - ((Fintype.card V : ℤ) - 1))
  have := neg_le_abs (2 * ((π a : ℕ) : ℤ) - ((Fintype.card V : ℤ) - 1))
  have := le_abs_self (2 * ((π b : ℕ) : ℤ) - ((Fintype.card V : ℤ) - 1))
  have := neg_le_abs (2 * ((π b : ℕ) : ℤ) - ((Fintype.card V : ℤ) - 1))
  omega

/-- The upper bound: `2·D(π) + 2 ≤ 2⌊n²/2⌋ + (n-1)(L-2)`. -/
lemma upper (hdeg : ∀ v, 1 ≤ G.degree v) (π : V ≃ Fin (Fintype.card V))
    (hL : 2 ≤ #(univ.filter fun v => G.degree v = 1)) :
    2 * (D G π : ℤ) + 2 ≤ 2 * ((Fintype.card V * Fintype.card V / 2 : ℕ) : ℤ) +
      ((Fintype.card V : ℤ) - 1) * ∑ v, excess G v := by
  set r := fun v => rad (Fintype.card V) (π v)
  have hpt : ∀ v, (G.degree v : ℤ) * r v + (if G.degree v = 1 then r v else 0) ≤
      2 * r v + ((Fintype.card V : ℤ) - 1) * excess G v := by
    intro v
    have hr0 := rad_nonneg (Fintype.card V) (π v)
    have hr1 := rad_le (Fintype.card V) (π v) (π v).isLt
    have hd := hdeg v
    unfold excess
    split_ifs with h1
    · rw [h1]; push_cast; linarith
    · have : (2 : ℤ) ≤ G.degree v := by omega
      nlinarith
  have hleaf : 2 ≤ ∑ v, (if G.degree v = 1 then r v else 0) := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < #(univ.filter fun v => G.degree v = 1))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v => if G.degree v = 1 then r v else 0)
      (Finset.subset_univ {a, b}) (fun v _ _ => by split_ifs <;> simp [r, rad_nonneg])
    rw [Finset.sum_pair hab] at hsub
    simp only [ha, hb, ite_true] at hsub
    have := two_le_rad_add π hab
    simp only [r] at hsub ⊢; linarith
  have h1 := two_D_le G π
  have h2 := Finset.sum_le_sum fun v (_ : v ∈ univ) => hpt v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have h3 : ∑ v, r v = ((Fintype.card V * Fintype.card V / 2 : ℕ) : ℤ) := sum_rad π
  linarith

/-- Pure arithmetic: combine the two bounds. -/
lemma combine (n k Dp Ds x : ℤ) (hn : 2 ≤ n) (hk : n * n ≤ 2 * k + 1) (hx : 0 ≤ x)
    (hup : 2 * Dp + 2 ≤ 2 * k + (n - 1) * x) (hlow : n - 1 + x ≤ Ds) :
    (n - 1) * Dp ≤ (k - 1) * Ds := by
  have hsq : (n - 1) * (n - 1) ≤ 2 * (k - 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hup (by linarith : (0 : ℤ) ≤ n - 1),
    mul_le_mul_of_nonneg_right hsq hx,
    mul_le_mul_of_nonneg_left hlow (by nlinarith : (0 : ℤ) ≤ 2 * (k - 1))]

lemma combine_strict (n k Dp Ds x : ℤ) (hn : 3 ≤ n) (hk : n * n ≤ 2 * k + 1) (hx : 1 ≤ x)
    (hup : 2 * Dp + 2 ≤ 2 * k + (n - 1) * x) (hlow : n - 1 + x ≤ Ds) :
    (n - 1) * Dp < (k - 1) * Ds := by
  have hsq : (n - 1) * (n - 1) < 2 * (k - 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hup (by linarith : (0 : ℤ) ≤ n - 1),
    mul_lt_mul_of_pos_right hsq (by linarith : (0 : ℤ) < x),
    mul_le_mul_of_nonneg_left hlow (by nlinarith : (0 : ℤ) ≤ 2 * (k - 1))]

/-- The two bounds for a tree, in the form `combine` needs. -/
lemma tree_bounds (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) (π σ : V ≃ Fin (Fintype.card V)) :
    0 ≤ ∑ v, excess G v ∧
    2 * (D G π : ℤ) + 2 ≤ 2 * ((Fintype.card V * Fintype.card V / 2 : ℕ) : ℤ) +
      ((Fintype.card V : ℤ) - 1) * ∑ v, excess G v ∧
    (Fintype.card V : ℤ) - 1 + ∑ v, excess G v ≤ D G σ := by
  have hE := hT.card_edgeFinset
  have hdeg := one_le_degree hT.connected hn
  have hsum := sum_excess (G := G)
  have hx : 0 ≤ ∑ v, excess G v := Finset.sum_nonneg fun v _ => excess_nonneg (G := G) (hdeg v)
  refine ⟨hx, upper hdeg π ?_, ?_⟩
  · have : ((#G.edgeFinset : ℕ) : ℤ) + 1 = Fintype.card V := by exact_mod_cast hE
    omega
  · have h1 := D_ge hT.connected σ
    have h2 := card_leaves_le (G := G) σ hn
    have : ((#G.edgeFinset : ℕ) : ℤ) + 1 = Fintype.card V := by exact_mod_cast hE
    have h2' : (#(univ.filter fun v => G.degree v = 1) : ℤ) ≤ #(innerLeaves G σ) + 2 := by
      exact_mod_cast h2
    omega

/-! ## Main theorem -/

/-- **Conjecture of Ferrer-i-Cancho, Gómez-Rodríguez and Esteban** (arXiv:2006.14069, §7,
after eq. (40)). For every tree on `n` vertices and any two linear arrangements `π`, `σ`,
`(n - 1) · D(π) ≤ (⌊n²/2⌋ - 1) · D(σ)`.

Taking `π` maximal and `σ` minimal, this is `D_max / D_min ≤ (⌊n²/2⌋ - 1) / (n - 1)`,
the value for the path. -/
theorem tree_ratio_le (hT : G.IsTree) (π σ : V ≃ Fin (Fintype.card V)) :
    (Fintype.card V - 1) * D G π ≤ (Fintype.card V * Fintype.card V / 2 - 1) * D G σ := by
  by_cases hn : Fintype.card V < 2
  · rw [Nat.sub_eq_zero_of_le (by omega)]; simp
  push Not at hn
  obtain ⟨hx, hup, hlow⟩ := tree_bounds hT hn π σ
  have hk : Fintype.card V * Fintype.card V ≤ 2 * (Fintype.card V * Fintype.card V / 2) + 1 := by
    have := Nat.div_add_mod (Fintype.card V * Fintype.card V) 2
    have := Nat.mod_lt (Fintype.card V * Fintype.card V) two_pos
    omega
  have hk1 : 1 ≤ Fintype.card V * Fintype.card V / 2 := by
    have : 4 ≤ Fintype.card V * Fintype.card V := by nlinarith
    omega
  zify [show 1 ≤ Fintype.card V by omega, hk1]
  exact combine _ _ _ _ _ (by exact_mod_cast hn) (by exact_mod_cast hk) hx hup hlow

/-- Uniqueness: a tree with a vertex of degree `≥ 3` (i.e. a tree that is not a path)
has a strictly smaller ratio. -/
theorem tree_ratio_lt (hT : G.IsTree) (h3 : ∃ v, 3 ≤ G.degree v)
    (π σ : V ≃ Fin (Fintype.card V)) :
    (Fintype.card V - 1) * D G π < (Fintype.card V * Fintype.card V / 2 - 1) * D G σ := by
  obtain ⟨w, hw⟩ := h3
  have hn : 3 ≤ Fintype.card V := by have := G.degree_lt_card_verts w; omega
  obtain ⟨hx, hup, hlow⟩ := tree_bounds hT (by omega) π σ
  have hx1 : 1 ≤ ∑ v, excess G v := by
    have hdeg := one_le_degree hT.connected (by omega : 2 ≤ Fintype.card V)
    have := Finset.single_le_sum (f := excess G) (fun v _ => excess_nonneg (G := G) (hdeg v))
      (Finset.mem_univ w)
    have : 1 ≤ excess G w := by unfold excess; split_ifs <;> omega
    linarith
  have hk : Fintype.card V * Fintype.card V ≤ 2 * (Fintype.card V * Fintype.card V / 2) + 1 := by
    have := Nat.div_add_mod (Fintype.card V * Fintype.card V) 2
    have := Nat.mod_lt (Fintype.card V * Fintype.card V) two_pos
    omega
  have hk1 : 1 ≤ Fintype.card V * Fintype.card V / 2 := by
    have : 9 ≤ Fintype.card V * Fintype.card V := by nlinarith
    omega
  zify [show 1 ≤ Fintype.card V by omega, hk1]
  exact combine_strict _ _ _ _ _ (by exact_mod_cast hn) (by exact_mod_cast hk) hx1 hup hlow

/-! ## Second place: trees that are not paths -/

/-- Three distinct positions have radii summing to at least `5/2` (`n` even) or `2` (`n` odd). -/
lemma five_le_rad_add (π : V ≃ Fin (Fintype.card V)) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    5 ≤ rad (Fintype.card V) (π a) + rad (Fintype.card V) (π b) + rad (Fintype.card V) (π c)
      + ((Fintype.card V % 2 : ℕ) : ℤ) := by
  have h1 : (π a : ℕ) ≠ π b := fun h => hab (pos_eq π h)
  have h2 : (π a : ℕ) ≠ π c := fun h => hac (pos_eq π h)
  have h3 : (π b : ℕ) ≠ π c := fun h => hbc (pos_eq π h)
  unfold rad
  have := le_abs_self (2 * ((π a : ℕ) : ℤ) - ((Fintype.card V : ℤ) - 1))
  have := neg_le_abs (2 * ((π a : ℕ) : ℤ) - ((Fintype.card V : ℤ) - 1))
  have := le_abs_self (2 * ((π b : ℕ) : ℤ) - ((Fintype.card V : ℤ) - 1))
  have := neg_le_abs (2 * ((π b : ℕ) : ℤ) - ((Fintype.card V : ℤ) - 1))
  have := le_abs_self (2 * ((π c : ℕ) : ℤ) - ((Fintype.card V : ℤ) - 1))
  have := neg_le_abs (2 * ((π c : ℕ) : ℤ) - ((Fintype.card V : ℤ) - 1))
  omega

/-- The upper bound with three leaves: `2·D(π) + 5 ≤ n² + (n-1)(L-2)`. -/
lemma upper_three (hdeg : ∀ v, 1 ≤ G.degree v) (π : V ≃ Fin (Fintype.card V))
    (hL : 3 ≤ #(univ.filter fun v => G.degree v = 1)) :
    2 * (D G π : ℤ) + 5 ≤ (Fintype.card V : ℤ) * Fintype.card V +
      ((Fintype.card V : ℤ) - 1) * ∑ v, excess G v := by
  set r := fun v => rad (Fintype.card V) (π v)
  have hpt : ∀ v, (G.degree v : ℤ) * r v + (if G.degree v = 1 then r v else 0) ≤
      2 * r v + ((Fintype.card V : ℤ) - 1) * excess G v := by
    intro v
    have hr0 := rad_nonneg (Fintype.card V) (π v)
    have hr1 := rad_le (Fintype.card V) (π v) (π v).isLt
    have hd := hdeg v
    unfold excess
    split_ifs with h1
    · rw [h1]; push_cast; linarith
    · have : (2 : ℤ) ≤ G.degree v := by omega
      nlinarith
  have hleaf : 5 ≤ ∑ v, (if G.degree v = 1 then r v else 0) + ((Fintype.card V % 2 : ℕ) : ℤ) := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card.1 (by omega : 2 < #(univ.filter fun v => G.degree v = 1))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v => if G.degree v = 1 then r v else 0)
      (Finset.subset_univ {a, b, c}) (fun v _ _ => by split_ifs <;> simp [r, rad_nonneg])
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hsub
    simp only [ha, hb, hc, ite_true] at hsub
    have := five_le_rad_add π hab hac hbc
    simp only [r] at hsub ⊢; linarith
  have h1 := two_D_le G π
  have h2 := Finset.sum_le_sum fun v (_ : v ∈ univ) => hpt v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have h3 : ∑ v, r v = ((Fintype.card V * Fintype.card V / 2 : ℕ) : ℤ) := sum_rad π
  have h4 : (Fintype.card V : ℤ) * Fintype.card V =
      2 * ((Fintype.card V * Fintype.card V / 2 : ℕ) : ℤ) + ((Fintype.card V % 2 : ℕ) : ℤ) := by
    have e1 := Nat.div_add_mod (Fintype.card V * Fintype.card V) 2
    have e2 : Fintype.card V * Fintype.card V % 2 = Fintype.card V % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (Fintype.card V) with h | h <;> simp [Nat.mul_mod, h]
    rw [e2] at e1
    exact_mod_cast e1.symm
  linarith

/-- Pure arithmetic for the second-place bound. -/
lemma combine_second (n Dp Ds x : ℤ) (hn : 3 ≤ n) (hx : 1 ≤ x)
    (hup : 2 * Dp + 5 ≤ n * n + (n - 1) * x) (hlow : n - 1 + x ≤ Ds) :
    2 * n * Dp ≤ (n * n + n - 6) * Ds := by
  nlinarith [mul_le_mul_of_nonneg_left hup (by linarith : (0 : ℤ) ≤ n),
    mul_le_mul_of_nonneg_left hlow (by nlinarith : (0 : ℤ) ≤ n * n + n - 6),
    mul_nonneg (by linarith : (0 : ℤ) ≤ 2 * n - 6) (by linarith : (0 : ℤ) ≤ x - 1)]

/-- **Second place.** A tree with a vertex of degree `≥ 3` (a tree that is not a path)
satisfies `2n · D(π) ≤ (n² + n - 6) · D(σ)`, that is,
`D_max / D_min ≤ (n + 1)/2 - 3/n`. -/
theorem tree_ratio_le_second (hT : G.IsTree) (h3 : ∃ v, 3 ≤ G.degree v)
    (π σ : V ≃ Fin (Fintype.card V)) :
    2 * Fintype.card V * D G π ≤
      (Fintype.card V * Fintype.card V + Fintype.card V - 6) * D G σ := by
  obtain ⟨w, hw⟩ := h3
  have hn : 4 ≤ Fintype.card V := by have := G.degree_lt_card_verts w; omega
  have hE := hT.card_edgeFinset
  have hdeg := one_le_degree hT.connected (by omega : 2 ≤ Fintype.card V)
  have hsum := sum_excess (G := G)
  have hx1 : 1 ≤ ∑ v, excess G v := by
    have := Finset.single_le_sum (f := excess G) (fun v _ => excess_nonneg (G := G) (hdeg v))
      (Finset.mem_univ w)
    have : 1 ≤ excess G w := by unfold excess; split_ifs <;> omega
    linarith
  have hEz : ((#G.edgeFinset : ℕ) : ℤ) + 1 = Fintype.card V := by exact_mod_cast hE
  have hup := upper_three hdeg π (by omega)
  have hlow : (Fintype.card V : ℤ) - 1 + ∑ v, excess G v ≤ D G σ := by
    have h1 := D_ge hT.connected σ
    have h2 : (#(univ.filter fun v => G.degree v = 1) : ℤ) ≤ #(innerLeaves G σ) + 2 := by
      exact_mod_cast card_leaves_le (G := G) σ (by omega)
    omega
  have h6 : 6 ≤ Fintype.card V * Fintype.card V + Fintype.card V := by nlinarith
  zify [h6]
  exact combine_second _ _ _ _ (by exact_mod_cast (by omega : 3 ≤ Fintype.card V)) hx1 hup hlow

end PathRatio
