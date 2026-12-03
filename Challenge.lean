module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Basic

@[expose] public section

namespace Mathoverflow459677

/-- Generating commutation relations of the `n`-th Weyl algebra
`A_n(k) = k⟨x_1, ..., x_n, ∂_1, ..., ∂_n⟩ / ([x_i, x_j], [∂_i, ∂_j], [∂_i, x_j] - δ_{ij})`,
with `Sum.inl i` encoding `x_i` and `Sum.inr i` encoding `∂_i`. -/
inductive WeylRel (k : Type*) [CommRing k] (n : ℕ) :
    FreeAlgebra k (Fin n ⊕ Fin n) → FreeAlgebra k (Fin n ⊕ Fin n) → Prop
  | comm_x (i j : Fin n) :
      WeylRel k n (FreeAlgebra.ι k (Sum.inl i) * FreeAlgebra.ι k (Sum.inl j))
        (FreeAlgebra.ι k (Sum.inl j) * FreeAlgebra.ι k (Sum.inl i))
  | comm_d (i j : Fin n) :
      WeylRel k n (FreeAlgebra.ι k (Sum.inr i) * FreeAlgebra.ι k (Sum.inr j))
        (FreeAlgebra.ι k (Sum.inr j) * FreeAlgebra.ι k (Sum.inr i))
  | comm_dx (i j : Fin n) :
      WeylRel k n (FreeAlgebra.ι k (Sum.inr i) * FreeAlgebra.ι k (Sum.inl j))
        (FreeAlgebra.ι k (Sum.inl j) * FreeAlgebra.ι k (Sum.inr i) +
          if i = j then 1 else 0)

/-- The `n`-th Weyl algebra `A_n(k)` over a commutative ring `k`. -/
abbrev WeylAlgebra (k : Type*) [CommRing k] (n : ℕ) : Type _ :=
  RingQuot (WeylRel k n)

/-- Coordinate generator `x_i` of the `n`-th Weyl algebra `A_n(k)`. -/
noncomputable def weylX (k : Type*) [CommRing k] {n : ℕ} (i : Fin n) : WeylAlgebra k n :=
  RingQuot.mkAlgHom k (WeylRel k n) (FreeAlgebra.ι k (Sum.inl i))

/-- Differential generator `∂_i` of the `n`-th Weyl algebra `A_n(k)`. -/
noncomputable def weylD (k : Type*) [CommRing k] {n : ℕ} (i : Fin n) : WeylAlgebra k n :=
  RingQuot.mkAlgHom k (WeylRel k n) (FreeAlgebra.ι k (Sum.inr i))

/-- The invariant subalgebra `A_n(k)^G = {a ∈ A_n(k) | ∀ g ∈ G, g(a) = a}` of a subgroup
`G ≤ Aut_k(A_n(k))`. -/
def invariantSubalgebra (k : Type*) [CommRing k] (n : ℕ)
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) :
    Subalgebra k (WeylAlgebra k n) where
  carrier := {a | ∀ g ∈ G, g a = a}
  mul_mem' {a b} ha hb g hg :=
    (map_mul g a b).trans (congrArg₂ (· * ·) (ha g hg) (hb g hg))
  one_mem' g _ := map_one g
  add_mem' {a b} ha hb g hg :=
    (map_add g a b).trans (congrArg₂ (· + ·) (ha g hg) (hb g hg))
  zero_mem' g _ := map_zero g
  algebraMap_mem' r g _ := g.commutes r

/-- The canonical subgroup `S_n ≤ Aut_k(A_n(k))` consisting of all `k`-algebra automorphisms
induced by coordinate permutations `σ ∈ Perm (Fin n)` via `g(x_i) = x_{σ(i)}` and
`g(∂_i) = ∂_{σ(i)}`. -/
def symmetricSubgroup (k : Type*) [CommRing k] (n : ℕ) :
    Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n) where
  carrier := {g | ∃ σ : Equiv.Perm (Fin n),
    (∀ i, g (weylX k i) = weylX k (σ i)) ∧ (∀ i, g (weylD k i) = weylD k (σ i))}
  mul_mem' := fun ⟨σ₁, hx₁, hd₁⟩ ⟨σ₂, hx₂, hd₂⟩ =>
    ⟨σ₁ * σ₂,
      fun i => (congrArg _ (hx₂ i)).trans (hx₁ (σ₂ i)),
      fun i => (congrArg _ (hd₂ i)).trans (hd₁ (σ₂ i))⟩
  one_mem' := ⟨1, fun _ => rfl, fun _ => rfl⟩
  inv_mem' := fun {g} ⟨σ, hx, hd⟩ =>
    ⟨σ⁻¹,
      fun i => g.injective ((g.apply_symm_apply _).trans
        ((hx (σ⁻¹ i)).trans (congrArg (weylX k) (σ.apply_symm_apply i))).symm),
      fun i => g.injective ((g.apply_symm_apply _).trans
        ((hd (σ⁻¹ i)).trans (congrArg (weylD k) (σ.apply_symm_apply i))).symm)⟩

/-- The canonical sign-involution subgroup `{±1} ≤ Aut_k(A_n(k))` acting simultaneously on all
generators by `(x_i, ∂_i) ↦ (x_i, ∂_i)` or `(x_i, ∂_i) ↦ (-x_i, -∂_i)`. -/
def signSubgroup (k : Type*) [CommRing k] (n : ℕ) :
    Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n) where
  carrier := {g |
    ((∀ i, g (weylX k i) = weylX k i) ∧ (∀ i, g (weylD k i) = weylD k i)) ∨
    ((∀ i, g (weylX k i) = -weylX k i) ∧ (∀ i, g (weylD k i) = -weylD k i))}
  mul_mem' := fun h₁ h₂ => h₁.elim
    (fun ⟨hx₁, hd₁⟩ => h₂.elim
      (fun ⟨hx₂, hd₂⟩ => Or.inl
        ⟨fun i => (congrArg _ (hx₂ i)).trans (hx₁ i),
         fun i => (congrArg _ (hd₂ i)).trans (hd₁ i)⟩)
      (fun ⟨hx₂, hd₂⟩ => Or.inr
        ⟨fun i => (congrArg _ (hx₂ i)).trans ((map_neg _ _).trans (congrArg Neg.neg (hx₁ i))),
         fun i => (congrArg _ (hd₂ i)).trans ((map_neg _ _).trans (congrArg Neg.neg (hd₁ i)))⟩))
    (fun ⟨hx₁, hd₁⟩ => h₂.elim
      (fun ⟨hx₂, hd₂⟩ => Or.inr
        ⟨fun i => (congrArg _ (hx₂ i)).trans (hx₁ i),
         fun i => (congrArg _ (hd₂ i)).trans (hd₁ i)⟩)
      (fun ⟨hx₂, hd₂⟩ => Or.inl
        ⟨fun i => (congrArg _ (hx₂ i)).trans ((map_neg _ _).trans
          ((congrArg Neg.neg (hx₁ i)).trans (neg_neg _))),
         fun i => (congrArg _ (hd₂ i)).trans ((map_neg _ _).trans
          ((congrArg Neg.neg (hd₁ i)).trans (neg_neg _)))⟩))
  one_mem' := Or.inl ⟨fun _ => rfl, fun _ => rfl⟩
  inv_mem' := fun {g} h => h.elim
    (fun ⟨hx, hd⟩ => Or.inl
      ⟨fun i => g.injective ((g.apply_symm_apply _).trans (hx i).symm),
       fun i => g.injective ((g.apply_symm_apply _).trans (hd i).symm)⟩)
    (fun ⟨hx, hd⟩ => Or.inr
      ⟨fun i => g.injective ((g.apply_symm_apply _).trans
        ((map_neg g _).trans ((congrArg Neg.neg (hx i)).trans (neg_neg _))).symm),
       fun i => g.injective ((g.apply_symm_apply _).trans
        ((map_neg g _).trans ((congrArg Neg.neg (hd i)).trans (neg_neg _))).symm)⟩)

/-- The modular Artin--Schreier translation subgroup `G ≅ (ℤ/pℤ)^n ≤ Aut_k(A_n(k))` in
characteristic `p`, consisting of all automorphisms `g_v(x_i) = x_i + v_i`, `g_v(∂_i) = ∂_i`
for `v : Fin n → ZMod p` (via the canonical ring map `ZMod.castHom (dvd_refl p) k`). -/
def artinSchreierSubgroup (k : Type*) [CommRing k] (p n : ℕ) [CharP k p] :
    Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n) where
  carrier := {g | ∃ v : Fin n → ZMod p,
    (∀ i, g (weylX k i) = weylX k i + algebraMap k (WeylAlgebra k n)
      (ZMod.castHom (dvd_refl p) k (v i))) ∧
    (∀ i, g (weylD k i) = weylD k i)}
  mul_mem' := fun {g₁ _} ⟨v₁, hx₁, hd₁⟩ ⟨v₂, hx₂, hd₂⟩ =>
    ⟨v₁ + v₂,
      fun i =>
        let c := fun z : ZMod p => algebraMap k (WeylAlgebra k n) (ZMod.castHom (dvd_refl p) k z)
        (congrArg g₁ (hx₂ i)).trans ((map_add g₁ _ _).trans
          ((congrArg₂ (· + ·) (hx₁ i) (g₁.commutes _)).trans
            ((add_assoc (weylX k i) (c (v₁ i)) (c (v₂ i))).trans
              (congrArg (weylX k i + ·)
                ((map_add (algebraMap k (WeylAlgebra k n)) _ _).symm.trans
                  (congrArg (algebraMap k (WeylAlgebra k n))
                    (map_add (ZMod.castHom (dvd_refl p) k) (v₁ i) (v₂ i)).symm)))))),
      fun i => (congrArg g₁ (hd₂ i)).trans (hd₁ i)⟩
  one_mem' := ⟨0,
    fun i => (add_zero (weylX k i)).symm.trans (congrArg (weylX k i + ·)
      ((map_zero (algebraMap k (WeylAlgebra k n))).symm.trans
        (congrArg (algebraMap k (WeylAlgebra k n))
          (map_zero (ZMod.castHom (dvd_refl p) k)).symm))),
    fun _ => rfl⟩
  inv_mem' := fun {g} ⟨v, hx, hd⟩ =>
    ⟨-v,
      fun i =>
        let c := fun z : ZMod p => algebraMap k (WeylAlgebra k n) (ZMod.castHom (dvd_refl p) k z)
        g.injective ((g.apply_symm_apply _).trans
          ((map_add g _ _).trans ((congrArg₂ (· + ·) (hx i) (g.commutes _)).trans
            ((add_assoc (weylX k i) (c (v i)) (c (-v i))).trans
              ((congrArg (weylX k i + ·)
                ((map_add (algebraMap k (WeylAlgebra k n)) _ _).symm.trans
                  ((congrArg (algebraMap k (WeylAlgebra k n))
                    ((map_add (ZMod.castHom (dvd_refl p) k) (v i) (-v i)).symm.trans
                      ((congrArg (ZMod.castHom (dvd_refl p) k) (add_neg_cancel (v i))).trans
                        (map_zero (ZMod.castHom (dvd_refl p) k))))).trans
                    (map_zero (algebraMap k (WeylAlgebra k n)))))).trans
                (add_zero (weylX k i)))))).symm),
      fun i => g.injective ((g.apply_symm_apply _).trans (hd i).symm)⟩

/-- Left-module finite generation with a specified bound: `IsGeneratedByAtMost R M m` holds when
`M` admits a finite `R`-generating set of cardinality at most `m`. -/
def IsGeneratedByAtMost (R : Type*) [Semiring R] (M : Type*) [AddCommMonoid M] [Module R M]
    (m : ℕ) : Prop :=
  ∃ S : Finset M, S.card ≤ m ∧ Submodule.span R (S : Set M) = ⊤


/-- **Theorem 1 (Simplicity of invariants and finite projective structure).** For every field `k`
of characteristic zero, every integer `n ≥ 0`, and every finite subgroup
`G ≤ Aut_k(A_n(k))`, the invariant subalgebra `A_n(k)^G` is a simple domain, and the Weyl algebra
`A_n(k)` is a finitely generated projective left `A_n(k)^G`-module. -/
theorem weyl_invariant_projective_and_simple (k : Type*) [Field k] [CharZero k] (n : ℕ)
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Finite G] :
    IsDomain (invariantSubalgebra k n G) ∧
      IsSimpleRing (invariantSubalgebra k n G) ∧
      Module.Finite (invariantSubalgebra k n G) (WeylAlgebra k n) ∧
      Module.Projective (invariantSubalgebra k n G) (WeylAlgebra k n) := by
  sorry

/-- **Theorem 2 (Grothendieck `K_0` rank-two obstruction: no freeness, stable freeness, or rational
freeness).** Over ANY field `k` of characteristic zero (not assumed algebraically closed), for
every `n ≥ 1` and every nontrivial finite subgroup `G ≤ Aut_k(A_n(k))` (not assumed linear,
symplectic, or filtration-preserving), there exist no integers `r ≥ 1` and `s, t ≥ 0` with an
`A_n(k)^G`-linear isomorphism `A_n(k)^r ⊕ (A_n(k)^G)^s ≃ₗ[A_n(k)^G] (A_n(k)^G)^t`; equivalently,
the classes `[A_n(k)]` and `[A_n(k)^G]` are `ℤ`-linearly independent in `K_0(A_n(k)^G)` (if
`A_n(k)^{r₁} ⊕ (A_n(k)^G)^{s₁} ≃ₗ[A_n(k)^G] A_n(k)^{r₂} ⊕ (A_n(k)^G)^{s₂}`, then `r₁ = r₂` and
`s₁ = s₂`). -/
theorem weyl_grothendieck_rank_two_obstruction (k : Type*) [Field k] [CharZero k]
    {n : ℕ} (hn : 1 ≤ n)
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Finite G] [Nontrivial G] :
    (∀ (r s t : ℕ), 1 ≤ r →
      IsEmpty (((Fin r → WeylAlgebra k n) × (Fin s → invariantSubalgebra k n G))
        ≃ₗ[invariantSubalgebra k n G] (Fin t → invariantSubalgebra k n G))) ∧
    (∀ (r₁ s₁ r₂ s₂ : ℕ),
      Nonempty (((Fin r₁ → WeylAlgebra k n) × (Fin s₁ → invariantSubalgebra k n G))
        ≃ₗ[invariantSubalgebra k n G]
        ((Fin r₂ → WeylAlgebra k n) × (Fin s₂ → invariantSubalgebra k n G))) →
      r₁ = r₂ ∧ s₁ = s₂) := by
  sorry

/-- **Theorem 3 (Exact freeness characterization for left and right modules).** For every field `k`
of characteristic zero, every `n ≥ 1`, and every finite subgroup `G ≤ Aut_k(A_n(k))`, the Weyl
algebra `A_n(k)` is a free left `A_n(k)^G`-module if and only if `G` is trivial (`G = ⊥`), and
likewise for the canonical right `A_n(k)^G`-module structure (encoded as a left
`(A_n(k)^G)ᵐᵒᵖ`-module). -/
theorem weyl_free_over_invariants_iff (k : Type*) [Field k] [CharZero k]
    {n : ℕ} (hn : 1 ≤ n)
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Finite G] :
    (Module.Free (invariantSubalgebra k n G) (WeylAlgebra k n) ↔ Subsingleton G) ∧
    (let rightMod : Module (invariantSubalgebra k n G)ᵐᵒᵖ (WeylAlgebra k n) :=
        Module.compHom (WeylAlgebra k n) (invariantSubalgebra k n G).val.toRingHom.op;
      @Module.Free (invariantSubalgebra k n G)ᵐᵒᵖ (WeylAlgebra k n) _ _ rightMod ↔
        Subsingleton G) := by
  sorry

/-- **Theorem 4 (Negative resolution of MathOverflow 459677).** There exist no field `k` of
characteristic zero (in particular, no algebraically closed field of characteristic zero), no
integer `n ≥ 1`, and no nontrivial finite subgroup `G ≤ Aut_k(A_n(k))` for which the `n`-th Weyl
algebra `A_n(k)` is a free (let alone finitely generated free) left module over `A_n(k)^G`. -/
theorem mathoverflow_459677 :
    ¬∃ (k : Type*) (_ : Field k) (_ : CharZero k) (n : ℕ) (_ : 1 ≤ n)
      (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)),
      Finite G ∧ Nontrivial G ∧ Module.Free (invariantSubalgebra k n G) (WeylAlgebra k n) := by
  sorry

/-- **Theorem 5 (Symmetric Weyl algebra `A_n(k)^{S_n}`).** Over every field `k` of characteristic
zero and for every `n ≥ 2`, the coordinate-permutation subgroup `symmetricSubgroup k n` is finite
of order `n!` and nontrivial (canonically isomorphic to `S_n`), and `A_n(k)` is a finitely
generated projective left module over `A_n(k)^{S_n}` that is neither free, nor stably free, nor
rationally free. -/
theorem symmetric_weyl_not_free (k : Type*) [Field k] [CharZero k] {n : ℕ} (hn : 2 ≤ n) :
    let G := symmetricSubgroup k n
    Finite G ∧
      Nat.card G = Nat.factorial n ∧
      Nontrivial G ∧
      Module.Finite (invariantSubalgebra k n G) (WeylAlgebra k n) ∧
      Module.Projective (invariantSubalgebra k n G) (WeylAlgebra k n) ∧
      ¬Module.Free (invariantSubalgebra k n G) (WeylAlgebra k n) ∧
      (∀ (r s t : ℕ), 1 ≤ r →
        IsEmpty (((Fin r → WeylAlgebra k n) × (Fin s → invariantSubalgebra k n G))
          ≃ₗ[invariantSubalgebra k n G] (Fin t → invariantSubalgebra k n G))) := by
  sorry

/-- **Theorem 6 (Universal minimum generator bound `μ_{A_n^G}(A_n) ≥ |G| + 1`).** For every field
`k` of characteristic zero, every `n ≥ 1`, and every nontrivial finite subgroup
`G ≤ Aut_k(A_n(k))`, every finite left `A_n(k)^G`-generating set of `A_n(k)` has cardinality at
least `|G| + 1`. -/
theorem weyl_min_generators_ge_card_succ (k : Type*) [Field k] [CharZero k]
    {n : ℕ} (hn : 1 ≤ n)
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Finite G] [Nontrivial G]
    {m : ℕ} (hgen : IsGeneratedByAtMost (invariantSubalgebra k n G) (WeylAlgebra k n) m) :
    Nat.card G + 1 ≤ m := by
  sorry

/-- **Theorem 7 (Sharp minimum generator count `μ = |G| + 1 = 3` for `{±1}` and `S_2`).** Over
every field `k` of characteristic zero:
1. For every `n ≥ 1`, under the sign-involution subgroup `G = signSubgroup k n` of order `2`,
   `A_n(k)` is generated as a left `A_n(k)^G`-module by `3` elements (`{1, x_0, ∂_0}`) and by no
   fewer than `3` elements.
2. For `n = 2`, under the symmetric subgroup `G = symmetricSubgroup k 2` of order `2`, `A_2(k)` is
   generated as a left `A_2(k)^{S_2}`-module by `3` elements (`{1, x_0 - x_1, ∂_0 - ∂_1}`) and by
   no fewer than `3` elements. -/
theorem weyl_min_generators_three_sharp (k : Type*) [Field k] [CharZero k] :
    (∀ (n : ℕ), 1 ≤ n →
      IsGeneratedByAtMost (invariantSubalgebra k n (signSubgroup k n)) (WeylAlgebra k n) 3 ∧
      ¬IsGeneratedByAtMost (invariantSubalgebra k n (signSubgroup k n)) (WeylAlgebra k n) 2) ∧
    (IsGeneratedByAtMost (invariantSubalgebra k 2 (symmetricSubgroup k 2)) (WeylAlgebra k 2) 3 ∧
      ¬IsGeneratedByAtMost (invariantSubalgebra k 2 (symmetricSubgroup k 2))
        (WeylAlgebra k 2) 2) := by
  sorry

/-- **Theorem 8 (Modular positive-characteristic contrast: Artin--Schreier freeness of rank
`p^n`).** Over EVERY field `k` of prime characteristic `p > 0` (including algebraically closed
fields) and for every `n ≥ 1`, the Artin--Schreier translation subgroup
`G = artinSchreierSubgroup k p n ≤ Aut_k(A_n(k))` is finite of cardinality `p^n` and nontrivial,
`A_n(k)` is a finitely generated free left `A_n(k)^G`-module of exact rank `p^n` (admitting a left
`A_n(k)^G`-basis indexed by `Fin n → Fin p`), and `A_n(k)^G` is `k`-algebra isomorphic to `A_n(k)`.
Thus the characteristic-zero hypothesis in `mathoverflow_459677` is strictly necessary in every
dimension `n ≥ 1` and every prime characteristic `p > 0`. -/
theorem weyl_char_p_artin_schreier_free (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {n : ℕ} (hn : 1 ≤ n) :
    let G := artinSchreierSubgroup k p n
    Finite G ∧
      Nat.card G = p ^ n ∧
      Nontrivial G ∧
      Module.Free (invariantSubalgebra k n G) (WeylAlgebra k n) ∧
      Module.Finite (invariantSubalgebra k n G) (WeylAlgebra k n) ∧
      Nonempty (Module.Basis (Fin n → Fin p) (invariantSubalgebra k n G) (WeylAlgebra k n)) ∧
      Nonempty (invariantSubalgebra k n G ≃ₐ[k] WeylAlgebra k n) := by
  sorry

/-- **Theorem 9 (Non-modular positive-characteristic persistence of non-freeness).** Over every
field `k` of prime characteristic `p > 0`:
1. If `p ≠ 2` and `n ≥ 1`, then for `G = signSubgroup k n` (`|G| = 2`), `A_n(k)` is finitely
   generated projective over `A_n(k)^G`, neither free nor stably free nor rationally free, and has
   exact minimum generator number `3`.
2. If `p ∤ n!` and `n ≥ 2`, then for `G = symmetricSubgroup k n` (`|G| = n!`), `A_n(k)` is finitely
   generated projective over `A_n(k)^{S_n}`, neither free nor stably free nor rationally free, and
   requires at least `n! + 1` left `A_n(k)^{S_n}`-generators. -/
theorem weyl_char_p_nonmodular_not_free (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    (p ≠ 2 → ∀ (n : ℕ), 1 ≤ n →
      let G := signSubgroup k n
      Module.Finite (invariantSubalgebra k n G) (WeylAlgebra k n) ∧
        Module.Projective (invariantSubalgebra k n G) (WeylAlgebra k n) ∧
        ¬Module.Free (invariantSubalgebra k n G) (WeylAlgebra k n) ∧
        (∀ (r s t : ℕ), 1 ≤ r →
          IsEmpty (((Fin r → WeylAlgebra k n) × (Fin s → invariantSubalgebra k n G))
            ≃ₗ[invariantSubalgebra k n G] (Fin t → invariantSubalgebra k n G))) ∧
        IsGeneratedByAtMost (invariantSubalgebra k n G) (WeylAlgebra k n) 3 ∧
        ¬IsGeneratedByAtMost (invariantSubalgebra k n G) (WeylAlgebra k n) 2) ∧
    (∀ (n : ℕ), 2 ≤ n → ¬p ∣ Nat.factorial n →
      let G := symmetricSubgroup k n
      Module.Finite (invariantSubalgebra k n G) (WeylAlgebra k n) ∧
        Module.Projective (invariantSubalgebra k n G) (WeylAlgebra k n) ∧
        ¬Module.Free (invariantSubalgebra k n G) (WeylAlgebra k n) ∧
        (∀ (r s t : ℕ), 1 ≤ r →
          IsEmpty (((Fin r → WeylAlgebra k n) × (Fin s → invariantSubalgebra k n G))
            ≃ₗ[invariantSubalgebra k n G] (Fin t → invariantSubalgebra k n G))) ∧
        ∀ m : ℕ, IsGeneratedByAtMost (invariantSubalgebra k n G) (WeylAlgebra k n) m →
          Nat.factorial n + 1 ≤ m) := by
  sorry

end Mathoverflow459677

end
