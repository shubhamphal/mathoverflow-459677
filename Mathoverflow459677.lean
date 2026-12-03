module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Non-Freeness of the Weyl Algebra over Its Invariant Subalgebra

This file gives a complete negative resolution of MathOverflow question 459677 (posed by `jg1896`,
December 3, 2023), asking whether the `n`-th Weyl algebra `A_n(k)` over an algebraically closed
field `k` of characteristic zero can be a finitely generated free left module over its invariant
subalgebra `A_n(k)^G` for a nontrivial finite group `G` of `k`-algebra automorphisms (and in
particular for the symmetric group `S_n` acting by coordinate permutations).

Without assuming `k` algebraically closed and without assuming the action of `G` is linear,
symplectic, or filtration-preserving, we prove via Morita equivalence with `A_n(k) ⋊ G`, finite
subring descent to prime characteristic `ℓ ≠ p`, `C_p`-fixed points on the Revoy polynomial center
of `A_n(𝔽_q)`, Azumaya matrix specialization over `𝔽̄_q`, and Skolem--Noether spectral projections:

1. `weyl_invariant_projective_and_simple`: for any field `k` of characteristic zero, `n ≥ 1`, and
   finite `G ≤ Aut_k(A_n(k))`, `A_n(k)^G` is a simple domain and `A_n(k)` is a finitely generated
   projective left (and right) `A_n(k)^G`-module.
2. `weyl_grothendieck_rank_two_obstruction`: if `G` is nontrivial, then for no `r ≥ 1` and
   `s, t ≥ 0` is `A_n(k)^r ⊕ (A_n(k)^G)^s ≃ₗ[A_n(k)^G] (A_n(k)^G)^t`, and `[A_n(k)]`, `[A_n(k)^G]`
   are `ℤ`-linearly independent in `K_0(A_n(k)^G)` (refuting freeness, stable freeness, and
   rational freeness).
3. `weyl_free_over_invariants_iff`: `A_n(k)` is a free left `A_n(k)^G`-module if and only if `G`
   is trivial (and likewise as a right `A_n(k)^G`-module).
4. `mathoverflow_459677`: negative resolution of MathOverflow 459677 in full generality.
5. `symmetric_weyl_not_free`: for every `n ≥ 2`, the canonical permutation action embeds `S_n`
   faithfully (of order `n!`) into `Aut_k(A_n(k))`, and `A_n(k)` is finitely generated projective
   yet neither free nor stably free nor rationally free over `A_n(k)^{S_n}`.
6. `weyl_min_generators_ge_card_succ`: for every nontrivial finite `G ≤ Aut_k(A_n(k))`, every
   finite left `A_n(k)^G`-generating set of `A_n(k)` has cardinality at least `|G| + 1`.
7. `weyl_min_generators_three_sharp`: the lower bound `|G| + 1 = 3` is attained sharply for the
   sign-involution group `{±1}` on `A_n(k)` for every `n ≥ 1` (via `{1, x_0, ∂_0}`) and for the
   symmetric group `S_2` on `A_2(k)` (via `{1, x_0 - x_1, ∂_0 - ∂_1}`).
8. `weyl_char_p_artin_schreier_free`: sharp modular contrast in every prime characteristic `p > 0`
   and every `n ≥ 1`: under the Artin--Schreier translation group `G ≅ (ℤ/pℤ)^n ≤ Aut_k(A_n(k))`
   of order `p^n`, `A_n(k)` is a finitely generated free left `A_n(k)^G`-module of exact rank
   `p^n`, and `A_n(k)^G ≃ₐ[k] A_n(k)`.
9. `weyl_char_p_nonmodular_not_free`: non-modular persistence in prime characteristic `p > 0`:
   for `{±1}` (`p ≠ 2`, `n ≥ 1`) and `S_n` (`p ∤ n!`, `n ≥ 2`), `A_n(k)` remains finitely
   generated projective and neither free nor stably free over `A_n(k)^G`.
-/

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

/-! ## Module 1: Functorial PBW Basis, Opposite Algebra, Simplicity, and Left Ore Rank -/

private lemma weylX_comm (k : Type*) [CommRing k] {n : ℕ} (i j : Fin n) :
    weylX k i * weylX k j = weylX k j * weylX k i := by
  unfold weylX
  rw [← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel k (WeylRel.comm_x i j)

private lemma weylD_comm (k : Type*) [CommRing k] {n : ℕ} (i j : Fin n) :
    weylD k i * weylD k j = weylD k j * weylD k i := by
  unfold weylD
  rw [← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel k (WeylRel.comm_d i j)

private lemma weylD_mul_weylX (k : Type*) [CommRing k] {n : ℕ} (i j : Fin n) :
    weylD k i * weylX k j = weylX k j * weylD k i + if i = j then 1 else 0 := by
  have h := RingQuot.mkAlgHom_rel k (WeylRel.comm_dx (k := k) (n := n) i j)
  rw [map_mul, map_add, map_mul] at h
  refine h.trans (congrArg (weylX k j * weylD k i + ·) ?_)
  split_ifs <;> simp

private noncomputable def weylLift {k : Type*} [CommRing k] {n : ℕ}
    {A : Type*} [Ring A] [Algebra k A] (fx fd : Fin n → A)
    (hxx : ∀ i j, fx i * fx j = fx j * fx i)
    (hdd : ∀ i j, fd i * fd j = fd j * fd i)
    (hdx : ∀ i j, fd i * fx j = fx j * fd i + if i = j then 1 else 0) :
    WeylAlgebra k n →ₐ[k] A :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (Sum.elim fx fd), by
      rintro _ _ (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
      · simp [hxx i j]
      · simp [hdd i j]
      · rw [map_mul, map_add, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        refine (hdx i j).trans (congrArg (fx j * fd i + ·) ?_)
        split_ifs <;> simp⟩

private lemma weylLift_weylX {k : Type*} [CommRing k] {n : ℕ}
    {A : Type*} [Ring A] [Algebra k A] (fx fd : Fin n → A)
    (hxx : ∀ i j, fx i * fx j = fx j * fx i)
    (hdd : ∀ i j, fd i * fd j = fd j * fd i)
    (hdx : ∀ i j, fd i * fx j = fx j * fd i + if i = j then 1 else 0) (i : Fin n) :
    weylLift fx fd hxx hdd hdx (weylX k i) = fx i := by
  simp [weylLift, weylX]

private lemma weylLift_weylD {k : Type*} [CommRing k] {n : ℕ}
    {A : Type*} [Ring A] [Algebra k A] (fx fd : Fin n → A)
    (hxx : ∀ i j, fx i * fx j = fx j * fx i)
    (hdd : ∀ i j, fd i * fd j = fd j * fd i)
    (hdx : ∀ i j, fd i * fx j = fx j * fd i + if i = j then 1 else 0) (i : Fin n) :
    weylLift fx fd hxx hdd hdx (weylD k i) = fd i := by
  simp [weylLift, weylD]

private lemma weyl_induction {k : Type*} [CommRing k] {n : ℕ}
    {P : WeylAlgebra k n → Prop}
    (halg : ∀ r : k, P (algebraMap k (WeylAlgebra k n) r))
    (hx : ∀ i : Fin n, P (weylX k i))
    (hd : ∀ i : Fin n, P (weylD k i))
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ a b, P a → P b → P (a * b))
    (w : WeylAlgebra k n) : P w := by
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective k (WeylRel k n) w
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact halg r
  | grade1 s =>
    rcases s with i | i
    · exact hx i
    · exact hd i
  | add a b ha hb =>
    rw [map_add]
    exact hadd _ _ ha hb
  | mul a b ha hb =>
    rw [map_mul]
    exact hmul _ _ ha hb

private lemma weyl_algHom_ext {k : Type*} [CommRing k] {n : ℕ}
    {A : Type*} [Ring A] [Algebra k A]
    {f g : WeylAlgebra k n →ₐ[k] A}
    (hx : ∀ i, f (weylX k i) = g (weylX k i))
    (hd : ∀ i, f (weylD k i) = g (weylD k i)) : f = g := by
  refine AlgHom.ext fun w => weyl_induction (P := fun x => f x = g x)
    (fun r => by rw [f.commutes, g.commutes]) hx hd
    (fun _ _ ha hb => by rw [map_add, map_add, ha, hb])
    (fun _ _ ha hb => by rw [map_mul, map_mul, ha, hb]) w

private lemma weyl_ringHom_ext {R : Type*} [CommRing R] {n : ℕ}
    {A : Type*} [Ring A] {f g : WeylAlgebra R n →+* A}
    (halg : ∀ r : R, f (algebraMap R (WeylAlgebra R n) r) = g (algebraMap R (WeylAlgebra R n) r))
    (hx : ∀ i, f (weylX R i) = g (weylX R i))
    (hd : ∀ i, f (weylD R i) = g (weylD R i)) : f = g := by
  refine RingHom.ext fun w => weyl_induction (P := fun x => f x = g x) halg hx hd
    (fun _ _ ha hb => by rw [map_add, map_add, ha, hb])
    (fun _ _ ha hb => by rw [map_mul, map_mul, ha, hb]) w

private noncomputable def weylMapRingHom {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) : WeylAlgebra R n →+* WeylAlgebra S n :=
  @AlgHom.toRingHom R (WeylAlgebra R n) (WeylAlgebra S n) _ _ _ _
    (Algebra.compHom (WeylAlgebra S n) φ)
    (@weylLift R _ n (WeylAlgebra S n) _ (Algebra.compHom (WeylAlgebra S n) φ)
      (weylX S) (weylD S) (weylX_comm S) (weylD_comm S) (weylD_mul_weylX S))

private lemma weylMapRingHom_algebraMap {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (r : R) :
    weylMapRingHom (n := n) φ (algebraMap R (WeylAlgebra R n) r) =
      algebraMap S (WeylAlgebra S n) (φ r) :=
  @AlgHom.commutes R (WeylAlgebra R n) (WeylAlgebra S n) _ _ _ _
    (Algebra.compHom (WeylAlgebra S n) φ) _ r

private lemma weylMapRingHom_weylX {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (i : Fin n) :
    weylMapRingHom φ (weylX R i) = weylX S i :=
  @weylLift_weylX R _ n (WeylAlgebra S n) _ (Algebra.compHom (WeylAlgebra S n) φ)
    (weylX S) (weylD S) (weylX_comm S) (weylD_comm S) (weylD_mul_weylX S) i

private lemma weylMapRingHom_weylD {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (i : Fin n) :
    weylMapRingHom φ (weylD R i) = weylD S i :=
  @weylLift_weylD R _ n (WeylAlgebra S n) _ (Algebra.compHom (WeylAlgebra S n) φ)
    (weylX S) (weylD S) (weylX_comm S) (weylD_comm S) (weylD_mul_weylX S) i

private lemma weylMapRingHom_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {n : ℕ}
    (ψ : S →+* T) (φ : R →+* S) :
    (weylMapRingHom (n := n) ψ).comp (weylMapRingHom φ) = weylMapRingHom (ψ.comp φ) := by
  refine weyl_ringHom_ext (fun r => ?_) (fun i => ?_) (fun i => ?_)
  · simp [weylMapRingHom_algebraMap]
  · simp [weylMapRingHom_weylX]
  · simp [weylMapRingHom_weylD]

private noncomputable def weylOppEquiv (k : Type*) [CommRing k] (n : ℕ) :
    WeylAlgebra k n ≃ₐ[k] (WeylAlgebra k n)ᵐᵒᵖ := by
  let fx : Fin n → (WeylAlgebra k n)ᵐᵒᵖ := fun i => MulOpposite.op (weylX k i)
  let fd : Fin n → (WeylAlgebra k n)ᵐᵒᵖ := fun i => MulOpposite.op (-weylD k i)
  have hxx : ∀ i j, fx i * fx j = fx j * fx i := fun i j =>
    congrArg MulOpposite.op (weylX_comm k j i)
  have hdd : ∀ i j, fd i * fd j = fd j * fd i := fun i j => by
    simp only [fd, ← MulOpposite.op_mul, neg_mul_neg, weylD_comm k j i]
  have hdx : ∀ i j, fd i * fx j = fx j * fd i + if i = j then 1 else 0 := fun i j => by
    change MulOpposite.op (weylX k j * -weylD k i) =
      MulOpposite.op (-weylD k i * weylX k j) + if i = j then 1 else 0
    rw [mul_neg, neg_mul, weylD_mul_weylX k i j, neg_add]
    by_cases h : i = j
    · rw [if_pos h, if_pos h, ← MulOpposite.op_one, ← MulOpposite.op_add]
      exact congrArg MulOpposite.op (by abel)
    · rw [if_neg h, if_neg h, neg_zero, add_zero, add_zero]
  let fwd : WeylAlgebra k n →ₐ[k] (WeylAlgebra k n)ᵐᵒᵖ := weylLift fx fd hxx hdd hdx
  let bwd : (WeylAlgebra k n)ᵐᵒᵖ →ₐ[k] WeylAlgebra k n :=
    { toFun := fun z => MulOpposite.unop (fwd (MulOpposite.unop z))
      map_one' := by simp
      map_mul' := fun a b => by
        change MulOpposite.unop (fwd (b.unop * a.unop)) = _
        rw [map_mul, MulOpposite.unop_mul]
      map_zero' := by simp
      map_add' := fun a b => by
        change MulOpposite.unop (fwd (a.unop + b.unop)) = _
        rw [map_add, MulOpposite.unop_add]
      commutes' := fun r => by
        change MulOpposite.unop (fwd (algebraMap k (WeylAlgebra k n) r)) = _
        rw [fwd.commutes]
        rfl }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · ext z
    induction z using MulOpposite.rec' with
    | h w =>
      refine congrArg MulOpposite.op ?_
      change (bwd.comp fwd) w = AlgHom.id k (WeylAlgebra k n) w
      refine AlgHom.congr_fun (weyl_algHom_ext (fun i => ?_) (fun i => ?_)) w
      · simp [bwd, fwd, fx, weylLift_weylX]
      · simp [bwd, fwd, fd, weylLift_weylD]
  · refine weyl_algHom_ext (fun i => ?_) (fun i => ?_)
    · simp [bwd, fwd, fx, weylLift_weylX]
    · simp [bwd, fwd, fd, weylLift_weylD]

private abbrev MultiIdx (n : ℕ) : Type := Fin n → ℕ

private abbrev PBWIdx (n : ℕ) : Type := MultiIdx n × MultiIdx n

private abbrev PBWSpace (R : Type*) [Zero R] (n : ℕ) : Type _ := PBWIdx n →₀ R

private def idxDelta {n : ℕ} (i : Fin n) : MultiIdx n :=
  fun j => if j = i then 1 else 0

private def idxSub {n : ℕ} (α : MultiIdx n) (i : Fin n) : MultiIdx n :=
  fun j => if j = i then α j - 1 else α j

private lemma idxSub_add_delta {n : ℕ} {α : MultiIdx n} {i : Fin n} (h : 0 < α i) :
    idxSub α i + idxDelta i = α := by
  ext j
  simp only [Pi.add_apply, idxSub, idxDelta]
  split_ifs with hji
  · subst hji; omega
  · omega

private lemma idxAdd_delta_sub {n : ℕ} (α : MultiIdx n) (i : Fin n) :
    idxSub (α + idxDelta i) i = α := by
  ext j
  simp only [Pi.add_apply, idxSub, idxDelta]
  split_ifs <;> omega

private lemma idxSub_comm {n : ℕ} (α : MultiIdx n) (i j : Fin n) :
    idxSub (idxSub α i) j = idxSub (idxSub α j) i := by
  ext m
  simp only [idxSub]
  split_ifs <;> omega

private lemma idxAdd_sub_comm {n : ℕ} (α : MultiIdx n) {i j : Fin n} (hij : i ≠ j) :
    idxSub (α + idxDelta j) i = idxSub α i + idxDelta j := by
  ext m
  simp only [Pi.add_apply, idxSub, idxDelta]
  split_ifs <;> omega

private noncomputable def pbwLeftX (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    Module.End R (PBWSpace R n) :=
  Finsupp.lsum R fun p : PBWIdx n =>
    LinearMap.toSpanSingleton R (PBWSpace R n)
      (Finsupp.single (p.1 + idxDelta i, p.2) (1 : R))

private noncomputable def pbwLeftD (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    Module.End R (PBWSpace R n) :=
  Finsupp.lsum R fun p : PBWIdx n =>
    LinearMap.toSpanSingleton R (PBWSpace R n)
      (Finsupp.single (p.1, p.2 + idxDelta i) (1 : R) +
        Finsupp.single (idxSub p.1 i, p.2) (p.1 i : R))

private lemma pbwLeftX_single (R : Type*) [CommRing R] {n : ℕ} (i : Fin n)
    (p : PBWIdx n) (r : R) :
    pbwLeftX R i (Finsupp.single p r) = Finsupp.single (p.1 + idxDelta i, p.2) r := by
  simp [pbwLeftX]

private lemma pbwLeftD_single (R : Type*) [CommRing R] {n : ℕ} (i : Fin n)
    (p : PBWIdx n) (r : R) :
    pbwLeftD R i (Finsupp.single p r) =
      Finsupp.single (p.1, p.2 + idxDelta i) r +
        Finsupp.single (idxSub p.1 i, p.2) (r * (p.1 i : R)) := by
  simp [pbwLeftD, smul_add]

private lemma pbwLeftX_comm (R : Type*) [CommRing R] {n : ℕ} (i j : Fin n) :
    pbwLeftX R i * pbwLeftX R j = pbwLeftX R j * pbwLeftX R i := by
  refine Finsupp.lhom_ext (R := R) fun p r => ?_
  simp [Module.End.mul_apply, pbwLeftX_single, add_right_comm]

private lemma pbwLeftD_comm (R : Type*) [CommRing R] {n : ℕ} (i j : Fin n) :
    pbwLeftD R i * pbwLeftD R j = pbwLeftD R j * pbwLeftD R i := by
  refine Finsupp.lhom_ext (R := R) fun p r => ?_
  simp only [Module.End.mul_apply, pbwLeftD_single, map_add, add_right_comm p.2, idxSub_comm]
  by_cases hij : i = j
  · subst hij
    rcases eq_or_ne (p.1 i) 0 with h0 | h0
    · simp [h0, idxSub]
    · have hsub : ((idxSub p.1 i i : ℕ) : R) = (p.1 i : R) - 1 := by
        have h1 : 1 ≤ p.1 i := Nat.pos_of_ne_zero h0
        simp [idxSub, Nat.cast_sub h1]
      simp only [hsub]
  · have h1 : idxSub p.1 j i = p.1 i := by simp [idxSub, hij]
    have h2 : idxSub p.1 i j = p.1 j := by simp [idxSub, Ne.symm hij]
    rw [h1, h2]
    have hm : r * (p.1 j : R) * (p.1 i : R) = r * (p.1 i : R) * (p.1 j : R) := by ring
    rw [hm]; simp only [add_assoc, add_left_comm, add_comm]

private lemma pbwLeftD_mul_pbwLeftX (R : Type*) [CommRing R] {n : ℕ} (i j : Fin n) :
    pbwLeftD R i * pbwLeftX R j = pbwLeftX R j * pbwLeftD R i + if i = j then 1 else 0 := by
  refine Finsupp.lhom_ext (R := R) fun p r => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, pbwLeftX_single, pbwLeftD_single, map_add]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Module.End.one_apply, idxAdd_delta_sub, Pi.add_apply, idxDelta,
      Nat.cast_add, Nat.cast_one, mul_add, mul_one, Finsupp.single_add]
    rcases eq_or_ne (p.1 i) 0 with h0 | h0
    · simp [h0]
    · rw [idxSub_add_delta (Nat.pos_of_ne_zero h0)]
      abel
  · simp only [hij, ↓reduceIte, LinearMap.zero_apply, add_zero, idxAdd_sub_comm p.1 hij]
    have h1 : (p.1 + idxDelta j) i = p.1 i := by simp [idxDelta, hij]
    rw [h1]

private noncomputable def weylToPBW (R : Type*) [CommRing R] {n : ℕ} :
    WeylAlgebra R n →ₗ[R] PBWSpace R n :=
  { toFun := fun w =>
      weylLift (pbwLeftX R) (pbwLeftD R) (pbwLeftX_comm R) (pbwLeftD_comm R)
        (pbwLeftD_mul_pbwLeftX R) w (Finsupp.single (0, 0) 1)
    map_add' := fun a b => by simp
    map_smul' := fun r a => by simp }

private lemma weylToPBW_one (R : Type*) [CommRing R] {n : ℕ} :
    weylToPBW R (1 : WeylAlgebra R n) = Finsupp.single (0, 0) 1 := by
  simp [weylToPBW]

private lemma weylToPBW_weylX_mul (R : Type*) [CommRing R] {n : ℕ} (i : Fin n)
    (w : WeylAlgebra R n) :
    weylToPBW R (weylX R i * w) = pbwLeftX R i (weylToPBW R w) := by
  simp [weylToPBW, map_mul, weylLift_weylX]

private lemma weylToPBW_weylD_mul (R : Type*) [CommRing R] {n : ℕ} (i : Fin n)
    (w : WeylAlgebra R n) :
    weylToPBW R (weylD R i * w) = pbwLeftD R i (weylToPBW R w) := by
  simp [weylToPBW, map_mul, weylLift_weylD]

private def finProd {A : Type*} [Monoid A] {n : ℕ} (f : Fin n → A) : A :=
  ((List.finRange n).map f).prod

private lemma finProd_one {A : Type*} [Monoid A] {n : ℕ} :
    finProd (fun _ : Fin n => (1 : A)) = 1 := by
  unfold finProd
  induction (List.finRange n) with
  | nil => rfl
  | cons _ _ _ => simp

private lemma finProd_congr {A : Type*} [Monoid A] {n : ℕ} {f g : Fin n → A}
    (h : ∀ i, f i = g i) : finProd f = finProd g :=
  congrArg (fun fn => ((List.finRange n).map fn).prod) (funext h)

private lemma finProd_map {A B : Type*} [Monoid A] [Monoid B] {F : Type*}
    [FunLike F A B] [MonoidHomClass F A B] (φ : F) {n : ℕ} (f : Fin n → A) :
    φ (finProd f) = finProd (fun i => φ (f i)) := by
  simp [finProd, map_list_prod, Function.comp_def]

private lemma finProd_eq_prod {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    finProd f = ∏ i : Fin n, f i := by
  simpa [finProd] using (Fin.prod_univ_def f).symm

private lemma finProd_commute_right {A : Type*} [Monoid A] {n : ℕ} {a : A} {f : Fin n → A}
    (h : ∀ i, Commute a (f i)) : Commute a (finProd f) := by
  unfold finProd
  induction (List.finRange n) with
  | nil => simp
  | cons j _ ih => simpa using (h j).mul_right ih

private lemma finProd_commute_left {A : Type*} [Monoid A] {n : ℕ} {f : Fin n → A} {a : A}
    (h : ∀ i, Commute (f i) a) : Commute (finProd f) a :=
  (finProd_commute_right fun i => (h i).symm).symm

private lemma finProd_mul_distrib {A : Type*} [Monoid A] {n : ℕ} {f g : Fin n → A}
    (hc : ∀ i j, Commute (f i) (g j)) :
    finProd (fun i => f i * g i) = finProd f * finProd g := by
  have haux : ∀ l : List (Fin n),
      (l.map fun i => f i * g i).prod = (l.map f).prod * (l.map g).prod := fun l => by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      have hgl : ∀ m : List (Fin n), Commute (g i) (m.map f).prod := fun m => by
        induction m with
        | nil => simp
        | cons j _ ih' => exact (hc j i).symm.mul_right ih'
      rw [mul_assoc (f i), ← mul_assoc (g i), (hgl l).eq, mul_assoc, mul_assoc]
  exact haux (List.finRange n)

private lemma finProd_smul {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {n : ℕ}
    (c : Fin n → R) (f : Fin n → A) :
    finProd (fun i => c i • f i) = (∏ i : Fin n, c i) • finProd f := by
  have haux : ∀ l : List (Fin n),
      (l.map fun i => c i • f i).prod = (l.map c).prod • (l.map f).prod := fun l => by
    induction l with
    | nil => simp
    | cons _ _ ih => rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
  rw [← finProd_eq_prod]; exact haux (List.finRange n)

private lemma finProd_eq_single {A : Type*} [Monoid A] {n : ℕ} (f : Fin n → A) (i : Fin n)
    (h : ∀ j, j ≠ i → f j = 1) : finProd f = f i := by
  have haux : ∀ l : List (Fin n), l.Nodup →
      (l.map f).prod = if i ∈ l then f i else 1 := fun l hnd => by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨hjl, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.prod_cons, ih hnd', List.mem_cons]
      by_cases hji : j = i
      · subst hji; rw [if_neg hjl, mul_one, if_pos (Or.inl rfl)]
      · rw [h j hji, one_mul]; simp only [Ne.symm hji, false_or]
  rw [finProd, haux _ (List.nodup_finRange n), if_pos (List.mem_finRange i)]

private lemma finProd_mem_subalgebra {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : Subalgebra R A) {n : ℕ} {f : Fin n → A} (h : ∀ i, f i ∈ S) : finProd f ∈ S :=
  S.list_prod_mem fun _ hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact h i

private lemma finProd_pow_add {A : Type*} [Monoid A] {n : ℕ} {f : Fin n → A}
    (hc : ∀ i j, f i * f j = f j * f i) (a b : Fin n → ℕ) :
    finProd (fun i => f i ^ (a i + b i)) =
      finProd (fun i => f i ^ a i) * finProd (fun i => f i ^ b i) := by
  simp_rw [pow_add]
  exact finProd_mul_distrib fun i j =>
    ((show Commute (f i) (f j) from hc i j).pow_left (a i)).pow_right (b j)

private lemma finProd_mul_erase {A : Type*} [Monoid A] {n : ℕ} {f : Fin n → A}
    (hc : ∀ i j, f i * f j = f j * f i) (i : Fin n) :
    finProd f = f i * (((List.finRange n).erase i).map f).prod := by
  have haux : ∀ l : List (Fin n), i ∈ l →
      (l.map f).prod = f i * ((l.erase i).map f).prod := fun l hl => by
    induction l with
    | nil => cases hl
    | cons j l ih =>
      by_cases hji : j = i
      · subst hji; simp
      · have hil : i ∈ l := (List.mem_cons.mp hl).resolve_left (Ne.symm hji)
        rw [List.map_cons, List.prod_cons, List.erase_cons_tail (by simp [hji]),
          List.map_cons, List.prod_cons, ih hil, ← mul_assoc, hc j i, mul_assoc]
  exact haux (List.finRange n) (List.mem_finRange i)

private lemma finProd_sub_mem_ideal {A : Type*} [Ring A] (I : TwoSidedIdeal A) {n : ℕ}
    (u v : Fin n → A) (h : ∀ i, u i - v i ∈ I) : finProd u - finProd v ∈ I := by
  have haux : ∀ l : List (Fin n), (l.map u).prod - (l.map v).prod ∈ I := fun l => by
    induction l with
    | nil => simp [I.zero_mem]
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      have hrew : u i * (l.map u).prod - v i * (l.map v).prod =
          (u i - v i) * (l.map u).prod + v i * ((l.map u).prod - (l.map v).prod) := by
        simp [sub_mul, mul_sub]
      rw [hrew]
      exact I.add_mem (I.mul_mem_right _ _ (h i)) (I.mul_mem_left _ _ ih)
  exact haux (List.finRange n)

private noncomputable def weylMono (R : Type*) [CommRing R] {n : ℕ} (p : PBWIdx n) :
    WeylAlgebra R n :=
  finProd (fun i : Fin n => weylX R i ^ p.1 i) * finProd (fun i : Fin n => weylD R i ^ p.2 i)

private lemma weylMono_zero (R : Type*) [CommRing R] {n : ℕ} :
    weylMono R ((0, 0) : PBWIdx n) = 1 := by
  simp [weylMono, finProd_one]

private lemma prod_pow_mul_single {A : Type*} [Monoid A] {n : ℕ} (f : Fin n → A)
    (hcomm : ∀ i j, f i * f j = f j * f i) (α : MultiIdx n) (i : Fin n) :
    f i * finProd (fun j : Fin n => f j ^ α j) =
      finProd (fun j : Fin n => f j ^ (α + idxDelta i) j) := by
  have haux : ∀ l : List (Fin n), l.Nodup →
      (if i ∈ l then f i else 1) * (l.map fun j => f j ^ α j).prod =
        (l.map fun j => f j ^ (α + idxDelta i) j).prod := fun l hnd => by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨hjl, hnd'⟩ := List.nodup_cons.mp hnd
      have ih0 := ih hnd'
      simp only [List.map_cons, List.prod_cons, List.mem_cons]
      by_cases hji : j = i
      · subst hji
        rw [if_neg hjl, one_mul] at ih0
        rw [if_pos (Or.inl rfl), ← mul_assoc, ih0, ← pow_succ']
        simp only [Pi.add_apply, idxDelta, ↓reduceIte]
      · have hor : (i = j ∨ i ∈ l) ↔ i ∈ l := or_iff_right (Ne.symm hji)
        rw [if_congr hor rfl rfl]
        have hj0 : (α + idxDelta i) j = α j := by simp [idxDelta, hji]
        rw [hj0]
        by_cases hil : i ∈ l
        · rw [if_pos hil] at ih0 ⊢
          have hc : Commute (f i) (f j ^ α j) :=
            (show Commute (f i) (f j) from hcomm i j).pow_right (α j)
          rw [← mul_assoc, hc.eq, mul_assoc, ih0]
        · rw [if_neg hil, one_mul] at ih0 ⊢
          rw [ih0]
  simpa [finProd, List.mem_finRange i] using haux (List.finRange n) (List.nodup_finRange n)

private lemma prod_pow_mul_right {A : Type*} [Monoid A] {n : ℕ} (f : Fin n → A)
    (hcomm : ∀ i j, f i * f j = f j * f i) (α : MultiIdx n) (i : Fin n) :
    finProd (fun j : Fin n => f j ^ α j) * f i =
      finProd (fun j : Fin n => f j ^ (α + idxDelta i) j) := by
  have hc : Commute (f i) (finProd fun j : Fin n => f j ^ α j) :=
    finProd_commute_right fun j => (show Commute (f i) (f j) from hcomm i j).pow_right (α j)
  rw [← hc.eq, prod_pow_mul_single f hcomm α i]

private lemma weylX_mul_weylMono (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) (p : PBWIdx n) :
    weylX R i * weylMono R p = weylMono R (p.1 + idxDelta i, p.2) := by
  simp only [weylMono, ← mul_assoc, prod_pow_mul_single (weylX R) (weylX_comm R)]

private lemma weylMono_mul_weylD (R : Type*) [CommRing R] {n : ℕ} (p : PBWIdx n) (i : Fin n) :
    weylMono R p * weylD R i = weylMono R (p.1, p.2 + idxDelta i) := by
  simp only [weylMono, mul_assoc, prod_pow_mul_right (weylD R) (weylD_comm R)]

private lemma weylD_mul_weylX_pow (R : Type*) [CommRing R] {n : ℕ} (i j : Fin n) (m : ℕ) :
    weylD R i * weylX R j ^ m =
      weylX R j ^ m * weylD R i +
        if i = j then (m : R) • weylX R j ^ (m - 1) else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mul_assoc, weylD_mul_weylX, add_mul, mul_assoc, ih, mul_add]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, one_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul,
        one_smul, mul_smul_comm]
      cases m with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel, ← pow_succ', ← mul_assoc]; abel
    · simp only [if_neg hij, zero_mul, add_zero, mul_zero, mul_assoc]

private lemma weylD_mul_prod_weylX (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) (α : MultiIdx n) :
    weylD R i * finProd (fun j : Fin n => weylX R j ^ α j) =
      finProd (fun j : Fin n => weylX R j ^ α j) * weylD R i +
        (α i : R) • finProd (fun j : Fin n => weylX R j ^ idxSub α i j) := by
  have haux : ∀ l : List (Fin n), l.Nodup →
      weylD R i * (l.map fun j => weylX R j ^ α j).prod =
        (l.map fun j => weylX R j ^ α j).prod * weylD R i +
          if i ∈ l then (α i : R) • (l.map fun j => weylX R j ^ idxSub α i j).prod else 0 :=
    fun l hnd => by
      induction l with
      | nil => simp
      | cons j l ih =>
        obtain ⟨hjl, hnd'⟩ := List.nodup_cons.mp hnd
        have ih0 := ih hnd'
        simp only [List.map_cons, List.prod_cons, List.mem_cons]
        by_cases hji : j = i
        · subst hji
          have ih' : weylD R j * (l.map fun k => weylX R k ^ α k).prod =
              (l.map fun k => weylX R k ^ α k).prod * weylD R j := by
            simpa only [if_neg hjl, add_zero] using ih0
          rw [if_pos (Or.inl rfl), ← mul_assoc, weylD_mul_weylX_pow, if_pos rfl, add_mul,
            mul_assoc, ih', ← mul_assoc, smul_mul_assoc]
          refine congrArg₂ (· + ·) rfl (congrArg ((α j : R) • ·) ?_)
          have h1 : idxSub α j j = α j - 1 := by simp [idxSub]
          have h2 : (l.map fun k => weylX R k ^ α k) =
              (l.map fun k => weylX R k ^ idxSub α j k) :=
            List.map_congr_left fun m hm => by
              have hmj : m ≠ j := fun h => hjl (h ▸ hm)
              simp [idxSub, hmj]
          rw [h1, h2]
        · have hij : i ≠ j := Ne.symm hji
          rw [← mul_assoc, weylD_mul_weylX_pow, if_neg hij, add_zero, mul_assoc, ih0, mul_add,
            ← mul_assoc]
          have h1 : idxSub α i j = α j := by simp [idxSub, hji]
          rw [h1]
          by_cases hil : i ∈ l
          · rw [if_pos hil, if_pos (Or.inr hil), mul_smul_comm]
          · rw [if_neg hil, if_neg (fun h => h.elim hij hil), mul_zero]
  simpa [finProd, List.mem_finRange i] using haux (List.finRange n) (List.nodup_finRange n)

private lemma weylD_mul_weylMono (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) (p : PBWIdx n) :
    weylD R i * weylMono R p =
      weylMono R (p.1, p.2 + idxDelta i) +
        (p.1 i : R) • weylMono R (idxSub p.1 i, p.2) := by
  simp only [weylMono]
  rw [← mul_assoc, weylD_mul_prod_weylX, add_mul, smul_mul_assoc, mul_assoc,
    prod_pow_mul_single (weylD R) (weylD_comm R)]

private lemma weylD_pow_mul_weylX (R : Type*) [CommRing R] {n : ℕ} (j i : Fin n) (m : ℕ) :
    weylD R j ^ m * weylX R i =
      weylX R i * weylD R j ^ m +
        if j = i then (m : R) • weylD R j ^ (m - 1) else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, mul_add, ← mul_assoc, weylD_mul_weylX, add_mul, mul_assoc]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, one_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul,
        one_smul, mul_smul_comm]
      cases m with
      | zero => simp [add_comm]
      | succ m => simp only [Nat.add_sub_cancel, ← pow_succ']; abel
    · simp only [if_neg hji, zero_mul, add_zero, mul_zero]

private lemma weylMono_mul_weylX (R : Type*) [CommRing R] {n : ℕ} (p : PBWIdx n) (i : Fin n) :
    weylMono R p * weylX R i =
      weylMono R (p.1 + idxDelta i, p.2) +
        (p.2 i : R) • weylMono R (p.1, idxSub p.2 i) := by
  have hd_prod : ∀ l : List (Fin n), l.Nodup →
      (l.map fun j => weylD R j ^ p.2 j).prod * weylX R i =
        weylX R i * (l.map fun j => weylD R j ^ p.2 j).prod +
          if i ∈ l then (p.2 i : R) • (l.map fun j => weylD R j ^ idxSub p.2 i j).prod else 0 :=
    fun l hnd => by
      induction l with
      | nil => simp
      | cons j l ih =>
        obtain ⟨hjl, hnd'⟩ := List.nodup_cons.mp hnd
        have ih0 := ih hnd'
        simp only [List.map_cons, List.prod_cons, List.mem_cons]
        by_cases hji : j = i
        · subst hji
          have ih' : (l.map fun k => weylD R k ^ p.2 k).prod * weylX R j =
              weylX R j * (l.map fun k => weylD R k ^ p.2 k).prod := by
            simpa only [if_neg hjl, add_zero] using ih0
          rw [if_pos (Or.inl rfl), mul_assoc, ih', ← mul_assoc, weylD_pow_mul_weylX, if_pos rfl,
            add_mul, smul_mul_assoc, mul_assoc]
          refine congrArg₂ (· + ·) rfl (congrArg ((p.2 j : R) • ·) ?_)
          have h1 : idxSub p.2 j j = p.2 j - 1 := by simp [idxSub]
          have h2 : (l.map fun k => weylD R k ^ p.2 k) =
              (l.map fun k => weylD R k ^ idxSub p.2 j k) :=
            List.map_congr_left fun m hm => by
              have hmj : m ≠ j := fun h => hjl (h ▸ hm)
              simp [idxSub, hmj]
          rw [h1, h2]
        · rw [mul_assoc, ih0, mul_add, ← mul_assoc, weylD_pow_mul_weylX, if_neg hji, add_zero,
            mul_assoc]
          have h1 : idxSub p.2 i j = p.2 j := by simp [idxSub, hji]
          rw [h1]
          by_cases hil : i ∈ l
          · rw [if_pos hil, if_pos (Or.inr hil), mul_smul_comm]
          · rw [if_neg hil, if_neg (fun h => h.elim (Ne.symm hji) hil), mul_zero]
  have hdp : finProd (fun j : Fin n => weylD R j ^ p.2 j) * weylX R i =
      weylX R i * finProd (fun j : Fin n => weylD R j ^ p.2 j) +
        (p.2 i : R) • finProd (fun j : Fin n => weylD R j ^ idxSub p.2 i j) := by
    simpa [finProd, List.mem_finRange i] using hd_prod (List.finRange n) (List.nodup_finRange n)
  simp only [weylMono]
  rw [mul_assoc, hdp, mul_add, mul_smul_comm, ← mul_assoc,
    prod_pow_mul_right (weylX R) (weylX_comm R)]

private lemma weylToPBW_weylMono (R : Type*) [CommRing R] {n : ℕ} (p : PBWIdx n) :
    weylToPBW R (weylMono R p) = Finsupp.single p 1 := by
  have hd : ∀ (s : ℕ) (β : MultiIdx n), (∑ i, β i) = s →
      weylToPBW R (weylMono R (0, β)) = Finsupp.single (0, β) 1 := by
    intro s
    induction s with
    | zero =>
      intro β hs
      have hβ : β = 0 := funext fun i =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans hs.le)
      subst hβ
      rw [weylMono_zero, weylToPBW_one]
    | succ s ih =>
      intro β hs
      obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, 0 < β i := by
        by_contra h
        have hall : ∀ i : Fin n, β i = 0 := fun i =>
          Nat.eq_zero_of_not_pos fun hp => h ⟨i, Finset.mem_univ i, hp⟩
        simp [hall] at hs
      have hsum : (∑ j, idxSub β i j) = s := by
        have := congrArg (fun f : MultiIdx n => ∑ j, f j) (idxSub_add_delta hi)
        simp only [Pi.add_apply, Finset.sum_add_distrib, idxDelta, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at this
        omega
      have hstep := weylD_mul_weylMono R i (0, idxSub β i)
      simp only [Pi.zero_apply, Nat.cast_zero, zero_smul, add_zero, idxSub_add_delta hi] at hstep
      rw [← hstep, weylToPBW_weylD_mul, ih _ hsum, pbwLeftD_single]
      simp [idxSub_add_delta hi]
  have hx : ∀ (s : ℕ) (α β : MultiIdx n), (∑ i, α i) = s →
      weylToPBW R (weylMono R (α, β)) = Finsupp.single (α, β) 1 := by
    intro s
    induction s with
    | zero =>
      intro α β hs
      have hα : α = 0 := funext fun i =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans hs.le)
      subst hα
      exact hd _ β rfl
    | succ s ih =>
      intro α β hs
      obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, 0 < α i := by
        by_contra h
        have hall : ∀ i : Fin n, α i = 0 := fun i =>
          Nat.eq_zero_of_not_pos fun hp => h ⟨i, Finset.mem_univ i, hp⟩
        simp [hall] at hs
      have hsum : (∑ j, idxSub α i j) = s := by
        have := congrArg (fun f : MultiIdx n => ∑ j, f j) (idxSub_add_delta hi)
        simp only [Pi.add_apply, Finset.sum_add_distrib, idxDelta, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at this
        omega
      rw [← idxSub_add_delta hi, ← weylX_mul_weylMono R i (idxSub α i, β),
        weylToPBW_weylX_mul, ih _ β hsum, pbwLeftX_single]
  exact hx _ p.1 p.2 rfl

private lemma weyl_span_weylMono (R : Type*) [CommRing R] (n : ℕ) :
    Submodule.span R (Set.range (weylMono R (n := n))) = ⊤ := by
  let S := Submodule.span R (Set.range (weylMono R (n := n)))
  have hmem : ∀ p : PBWIdx n, weylMono R p ∈ S := fun p => Submodule.subset_span ⟨p, rfl⟩
  have h1 : (1 : WeylAlgebra R n) ∈ S := weylMono_zero R ▸ hmem (0, 0)
  have hxS : ∀ (i : Fin n) {w : WeylAlgebra R n}, w ∈ S → weylX R i * w ∈ S := by
    intro i w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [mul_add]; exact S.add_mem ha hb)
      (fun r a _ ha => by rw [mul_smul_comm]; exact S.smul_mem r ha) hw
    rintro _ ⟨p, rfl⟩
    rw [weylX_mul_weylMono]
    exact hmem _
  have hdS : ∀ (i : Fin n) {w : WeylAlgebra R n}, w ∈ S → weylD R i * w ∈ S := by
    intro i w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [mul_add]; exact S.add_mem ha hb)
      (fun r a _ ha => by rw [mul_smul_comm]; exact S.smul_mem r ha) hw
    rintro _ ⟨p, rfl⟩
    rw [weylD_mul_weylMono]
    exact S.add_mem (hmem _) (S.smul_mem _ (hmem _))
  let L : Submodule R (WeylAlgebra R n) :=
    { carrier := {w | ∀ u ∈ S, w * u ∈ S}
      add_mem' := fun {a b} ha hb u hu => by rw [add_mul]; exact S.add_mem (ha u hu) (hb u hu)
      zero_mem' := fun u _ => by simp
      smul_mem' := fun r a ha u hu => by rw [smul_mul_assoc]; exact S.smul_mem r (ha u hu) }
  rw [eq_top_iff]
  intro w _
  have hwL : w ∈ L := weyl_induction
    (fun r u hu => by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact S.smul_mem r hu)
    (fun i u hu => hxS i hu)
    (fun i u hu => hdS i hu)
    (fun a b ha hb => L.add_mem ha hb)
    (fun a b ha hb u hu => by rw [mul_assoc]; exact ha _ (hb u hu)) w
  simpa using hwL 1 h1

private lemma pbwEquiv_right (R : Type*) [CommRing R] (n : ℕ) (f : PBWSpace R n) :
    weylToPBW R (Finsupp.linearCombination R (weylMono R (n := n)) f) = f := by
  have h : (weylToPBW R).comp (Finsupp.linearCombination R (weylMono R (n := n))) =
      LinearMap.id :=
    Finsupp.lhom_ext (R := R) fun p r => by simp [weylToPBW_weylMono]
  exact LinearMap.congr_fun h f

private noncomputable def pbwEquiv (R : Type*) [CommRing R] (n : ℕ) :
    WeylAlgebra R n ≃ₗ[R] PBWSpace R n :=
  LinearEquiv.mk (weylToPBW R) (Finsupp.linearCombination R (weylMono R (n := n)))
    (fun w => by
      have hw : w ∈ LinearMap.range (Finsupp.linearCombination R (weylMono R (n := n))) := by
        rw [Finsupp.range_linearCombination, weyl_span_weylMono]; trivial
      obtain ⟨f, rfl⟩ := hw
      exact congrArg _ (pbwEquiv_right R n f))
    (pbwEquiv_right R n)

private noncomputable def pbwBasis (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (PBWIdx n) R (WeylAlgebra R n) :=
  Module.Basis.ofRepr (pbwEquiv R n)

private lemma pbwBasis_apply (R : Type*) [CommRing R] {n : ℕ} (p : PBWIdx n) :
    pbwBasis R n p = weylMono R p := by
  apply (pbwEquiv R n).injective
  change weylToPBW R (pbwBasis R n p) = weylToPBW R (weylMono R p)
  rw [weylToPBW_weylMono]
  exact Module.Basis.repr_self (pbwBasis R n) p

private lemma weyl_eq_sum_pbw (R : Type*) [CommRing R] {n : ℕ} (w : WeylAlgebra R n) :
    w = (weylToPBW R w).sum fun p r => r • weylMono R p := by
  exact ((pbwEquiv R n).symm_apply_apply w).symm

private lemma weylMapRingHom_weylMono {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (p : PBWIdx n) :
    weylMapRingHom φ (weylMono R p) = weylMono S p := by
  simp [weylMono, finProd_map, weylMapRingHom_weylX, weylMapRingHom_weylD]

private lemma weylToPBW_mapRingHom {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (w : WeylAlgebra R n) (p : PBWIdx n) :
    weylToPBW S (weylMapRingHom φ w) p = φ (weylToPBW R w p) := by
  have hsm : ∀ (r : R) (q : PBWIdx n),
      weylToPBW S (weylMapRingHom φ (r • weylMono R q)) = Finsupp.single q (φ r) := fun r q => by
    rw [Algebra.smul_def, map_mul, weylMapRingHom_algebraMap, weylMapRingHom_weylMono,
      ← Algebra.smul_def, map_smul, weylToPBW_weylMono, Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [weyl_eq_sum_pbw R w]
  simp only [Finsupp.sum, map_sum, hsm, Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases hp : p ∈ (weylToPBW R w).support
  · rw [Finset.sum_eq_single p (fun q _ hqp => if_neg hqp) (fun h => (h hp).elim), if_pos rfl]
  · rw [Finset.sum_eq_zero fun q hq => if_neg fun hqp : q = p => hp (hqp ▸ hq),
      Finsupp.notMem_support_iff.mp hp, map_zero]

private lemma weylX_eq_weylMono (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    weylX R i = weylMono R (idxDelta i, 0) := by
  simp only [weylMono, Pi.zero_apply, pow_zero, finProd_one, mul_one]
  refine ((finProd_eq_single _ i fun j hj => ?_).trans (by simp [idxDelta])).symm
  simp [idxDelta, hj]

private lemma algebraMap_weyl_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (algebraMap R (WeylAlgebra R n)) := by
  intro r s hrs
  have h := congrArg (fun w => weylToPBW R w (0, 0)) hrs
  simpa [Algebra.algebraMap_eq_smul_one, weylToPBW_one] using h

private def pbwDeg {n : ℕ} (p : PBWIdx n) : ℕ :=
  ∑ i : Fin n, (p.1 i + p.2 i)

private lemma pbwDeg_add {n : ℕ} (p q : PBWIdx n) :
    pbwDeg (p.1 + q.1, p.2 + q.2) = pbwDeg p + pbwDeg q := by
  simp only [pbwDeg, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by omega

private lemma pbwDeg_zero {n : ℕ} : pbwDeg ((0, 0) : PBWIdx n) = 0 := by
  simp [pbwDeg]

private def multiLt {n : ℕ} (α β : MultiIdx n) : Prop :=
  ∃ i : Fin n, α i < β i ∧ ∀ j : Fin n, j < i → α j = β j

private def pbwLt {n : ℕ} (p q : PBWIdx n) : Prop :=
  pbwDeg p < pbwDeg q ∨
    (pbwDeg p = pbwDeg q ∧ (multiLt p.1 q.1 ∨ (p.1 = q.1 ∧ multiLt p.2 q.2)))

private lemma multiLt_irrefl {n : ℕ} (α : MultiIdx n) : ¬multiLt α α := by
  rintro ⟨i, hi, _⟩
  exact lt_irrefl _ hi

private lemma multiLt_trichotomy {n : ℕ} (α β : MultiIdx n) :
    multiLt α β ∨ α = β ∨ multiLt β α := by
  by_cases heq : α = β
  · exact Or.inr (Or.inl heq)
  · have hex : ∃ i : Fin n, α i ≠ β i := by
      by_contra h
      exact heq (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
    let S : Finset (Fin n) := Finset.univ.filter fun i => α i ≠ β i
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := S.min' hSne
    have hi₀ : α i₀ ≠ β i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hmin : ∀ j < i₀, α j = β j := fun j hj => by
      by_contra hne
      exact not_le_of_gt hj (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
    rcases lt_or_gt_of_ne hi₀ with hlt | hgt
    · exact Or.inl ⟨i₀, hlt, hmin⟩
    · exact Or.inr (Or.inr ⟨i₀, hgt, fun j hj => (hmin j hj).symm⟩)

private lemma multiLt_add_right {n : ℕ} {α β : MultiIdx n} (γ : MultiIdx n) (h : multiLt α β) :
    multiLt (α + γ) (β + γ) := by
  obtain ⟨i, hi, hmin⟩ := h
  exact ⟨i, Nat.add_lt_add_right hi (γ i), fun j hj => by simp [hmin j hj]⟩

private lemma pbwLt_irrefl {n : ℕ} (p : PBWIdx n) : ¬pbwLt p p := by
  rintro (h | ⟨_, h | ⟨_, h⟩⟩)
  · exact lt_irrefl _ h
  · exact multiLt_irrefl _ h
  · exact multiLt_irrefl _ h

private lemma pbwLt_trans {n : ℕ} {p q r : PBWIdx n} (hpq : pbwLt p q) (hqr : pbwLt q r) :
    pbwLt p r := by
  have mtrans : ∀ {a b c : MultiIdx n}, multiLt a b → multiLt b c → multiLt a c := by
    rintro a b c ⟨i, hi, hmi⟩ ⟨j, hj, hmj⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ⟨i, by rw [← hmj i hij]; exact hi, fun m hm => (hmi m hm).trans (hmj m (hm.trans hij))⟩
    · exact ⟨i, hi.trans hj, fun m hm => (hmi m hm).trans (hmj m hm)⟩
    · exact ⟨j, by rw [hmi j hji]; exact hj, fun m hm => (hmi m (hm.trans hji)).trans (hmj m hm)⟩
  rcases hpq with h1 | ⟨e1, h1⟩ <;> rcases hqr with h2 | ⟨e2, h2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · refine Or.inr ⟨e1.trans e2, ?_⟩
    rcases h1 with m1 | ⟨f1, m1⟩ <;> rcases h2 with m2 | ⟨f2, m2⟩
    · exact Or.inl (mtrans m1 m2)
    · exact Or.inl (f2 ▸ m1)
    · exact Or.inl (f1.symm ▸ m2)
    · exact Or.inr ⟨f1.trans f2, mtrans m1 m2⟩

private lemma pbwLt_trichotomy {n : ℕ} (p q : PBWIdx n) :
    pbwLt p q ∨ p = q ∨ pbwLt q p := by
  rcases lt_trichotomy (pbwDeg p) (pbwDeg q) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases multiLt_trichotomy p.1 q.1 with h1 | h1 | h1
    · exact Or.inl (Or.inr ⟨h, Or.inl h1⟩)
    · rcases multiLt_trichotomy p.2 q.2 with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h1, h2⟩⟩)
      · exact Or.inr (Or.inl (Prod.ext h1 h2))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inr ⟨h1.symm, h2⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inl h1⟩))
  · exact Or.inr (Or.inr (Or.inl h))

private lemma pbwLt_add_right {n : ℕ} {p q : PBWIdx n} (r : PBWIdx n) (h : pbwLt p q) :
    pbwLt (p.1 + r.1, p.2 + r.2) (q.1 + r.1, q.2 + r.2) := by
  rcases h with hd | ⟨hd, h1 | ⟨h1, h2⟩⟩
  · exact Or.inl (by rw [pbwDeg_add, pbwDeg_add]; omega)
  · exact Or.inr ⟨by rw [pbwDeg_add, pbwDeg_add, hd], Or.inl (multiLt_add_right r.1 h1)⟩
  · exact Or.inr ⟨by rw [pbwDeg_add, pbwDeg_add, hd],
      Or.inr ⟨by simp [h1], multiLt_add_right r.2 h2⟩⟩

private lemma exists_pbwMax {n : ℕ} {S : Finset (PBWIdx n)} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ p ∈ S, p = m ∨ pbwLt p m := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert a S _ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, Finset.mem_singleton_self a, fun p hp => Or.inl (Finset.mem_singleton.mp hp)⟩
    · obtain ⟨m, hm, hall⟩ := ih hne
      rcases pbwLt_trichotomy a m with ham | rfl | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hpS
        · exact Or.inr ham
        · exact hall p hpS
      · refine ⟨a, Finset.mem_insert_self a S, fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hpS
        · exact Or.inl rfl
        · exact hall p hpS
      · refine ⟨a, Finset.mem_insert_self a S, fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hpS
        · exact Or.inl rfl
        · rcases hall p hpS with rfl | hpm
          · exact Or.inr hma
          · exact Or.inr (pbwLt_trans hpm hma)

private def pbwFilt (R : Type*) [CommRing R] (n d : ℕ) : Submodule R (WeylAlgebra R n) where
  carrier := {w | ∀ p ∈ (weylToPBW R w).support, pbwDeg p ≤ d}
  add_mem' := fun {a b} ha hb p hp =>
    (Finset.mem_union.mp (Finsupp.support_add (by rwa [map_add] at hp))).elim (ha p) (hb p)
  zero_mem' := fun _ hp => by simp at hp
  smul_mem' := fun r a ha p hp => ha p (Finsupp.support_smul (by rwa [map_smul] at hp))

private lemma mem_pbwFilt {R : Type*} [CommRing R] {n d : ℕ} {w : WeylAlgebra R n} :
    w ∈ pbwFilt R n d ↔ ∀ p ∈ (weylToPBW R w).support, pbwDeg p ≤ d := by rfl

private lemma pbwFilt_mono (R : Type*) [CommRing R] {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    pbwFilt R n d₁ ≤ pbwFilt R n d₂ :=
  fun _ hw => mem_pbwFilt.mpr fun p hp => (mem_pbwFilt.mp hw p hp).trans h

private lemma weylMono_mem_pbwFilt (R : Type*) [CommRing R] {n d : ℕ} {p : PBWIdx n}
    (hp : pbwDeg p ≤ d) : weylMono R p ∈ pbwFilt R n d :=
  mem_pbwFilt.mpr fun q hq => by
  rw [weylToPBW_weylMono] at hq
  have := Finsupp.support_single_subset hq
  rw [Finset.mem_singleton] at this
  exact this ▸ hp

private lemma weylMono_mul_lead (R : Type*) [CommRing R] {n : ℕ} (p q : PBWIdx n) :
    ∀ r ∈ (weylToPBW R (weylMono R p * weylMono R q -
      weylMono R (p.1 + q.1, p.2 + q.2))).support,
      pbwDeg r < pbwDeg p + pbwDeg q := by
  have hgen : ∀ (s : ℕ) (α β : MultiIdx n) (q : PBWIdx n), (∑ i, β i) = s →
      ∀ r ∈ (weylToPBW R (weylMono R (α, β) * weylMono R q -
        weylMono R (α + q.1, β + q.2))).support,
        pbwDeg r < pbwDeg (α, β) + pbwDeg q := by
    intro s
    induction s with
    | zero =>
      intro α β q hs
      have hβ : β = 0 := funext fun i =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans hs.le)
      subst hβ
      have hmul : weylMono R (α, 0) * weylMono R q = weylMono R (α + q.1, 0 + q.2) := by
        have hx : ∀ (t : ℕ) (γ : MultiIdx n), (∑ i, γ i) = t →
            weylMono R (γ, 0) * weylMono R q = weylMono R (γ + q.1, q.2) := by
          intro t
          induction t with
          | zero =>
            intro γ ht
            have hγ : γ = 0 := funext fun i =>
              Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_univ i)).trans ht.le)
            subst hγ
            simp [weylMono_zero]
          | succ t iht =>
            intro γ ht
            obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, 0 < γ i := by
              by_contra h
              have hall : ∀ j : Fin n, γ j = 0 := fun j =>
                Nat.eq_zero_of_not_pos fun hp => h ⟨j, Finset.mem_univ j, hp⟩
              simp [hall] at ht
            have hsum : (∑ j, idxSub γ i j) = t := by
              have := congrArg (fun f : MultiIdx n => ∑ j, f j) (idxSub_add_delta hi)
              simp only [Pi.add_apply, Finset.sum_add_distrib, idxDelta, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte] at this
              omega
            rw [← idxSub_add_delta hi, ← weylX_mul_weylMono R i (idxSub γ i, 0), mul_assoc,
              iht _ hsum, weylX_mul_weylMono]
            exact congrArg (fun f => weylMono R (f, q.2)) (by ext j; simp [Pi.add_apply]; omega)
        simpa using hx _ α rfl
      simp [hmul]
    | succ s ih =>
      intro α β q hs
      obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, 0 < β i := by
        by_contra h
        have hall : ∀ j : Fin n, β j = 0 := fun j =>
          Nat.eq_zero_of_not_pos fun hp => h ⟨j, Finset.mem_univ j, hp⟩
        simp [hall] at hs
      let β' := idxSub β i
      have hβ : β' + idxDelta i = β := idxSub_add_delta hi
      have hsum : (∑ j, β' j) = s := by
        have := congrArg (fun f : MultiIdx n => ∑ j, f j) hβ
        simp only [Pi.add_apply, Finset.sum_add_distrib, idxDelta, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at this
        omega
      have hdegβ' : pbwDeg (α, β') + 1 = pbwDeg (α, β) := by
        rw [← hβ]
        simp only [pbwDeg, Pi.add_apply, idxDelta]
        have : (∑ j : Fin n, (α j + (β' j + if j = i then 1 else 0))) =
            (∑ j : Fin n, (α j + β' j)) + ∑ j : Fin n, if j = i then 1 else 0 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by omega
        simp [this]
      have hrew : weylMono R (α, β) * weylMono R q - weylMono R (α + q.1, β + q.2) =
          (weylMono R (α, β') * weylMono R (q.1, q.2 + idxDelta i) -
            weylMono R (α + q.1, β' + (q.2 + idxDelta i))) +
          (q.1 i : R) • ((weylMono R (α, β') * weylMono R (idxSub q.1 i, q.2) -
              weylMono R (α + idxSub q.1 i, β' + q.2)) +
            weylMono R (α + idxSub q.1 i, β' + q.2)) := by
        have heqβ : β' + (q.2 + idxDelta i) = β + q.2 := by
          rw [← hβ]; ext j; simp [Pi.add_apply]; omega
        rw [← heqβ, ← hβ, ← weylMono_mul_weylD R (α, β') i, mul_assoc, weylD_mul_weylMono,
          mul_add, mul_smul_comm, sub_add_cancel]
        abel
      intro r hr
      rw [hrew, map_add] at hr
      rcases Finset.mem_union.mp (Finsupp.support_add hr) with hr1 | hr2
      · have h1 := ih α β' (q.1, q.2 + idxDelta i) hsum r hr1
        have hq1 : pbwDeg (q.1, q.2 + idxDelta i) = pbwDeg q + 1 := by
          have := pbwDeg_add q (0, idxDelta i)
          simpa [pbwDeg, idxDelta] using this
        omega
      · rw [LinearMap.map_smul] at hr2
        have hr2' := Finsupp.support_smul hr2
        have hqi : 0 < q.1 i := by
          by_contra h0
          have hq0 : q.1 i = 0 := Nat.eq_zero_of_not_pos h0
          simp [hq0] at hr2
        have hq2 : pbwDeg (idxSub q.1 i, q.2) + 1 = pbwDeg q := by
          have := pbwDeg_add (idxSub q.1 i, q.2) (idxDelta i, 0)
          rw [idxSub_add_delta hqi] at this
          simpa [pbwDeg, idxDelta] using this.symm
        rw [map_add] at hr2'
        rcases Finset.mem_union.mp (Finsupp.support_add hr2') with hr3 | hr4
        · have h3 := ih α β' (idxSub q.1 i, q.2) hsum r hr3
          omega
        · rw [weylToPBW_weylMono] at hr4
          have := Finset.mem_singleton.mp (Finsupp.support_single_subset hr4)
          subst this
          rw [pbwDeg_add (α, β') (idxSub q.1 i, q.2)]
          omega
  exact hgen _ p.1 p.2 q rfl

private lemma weylMono_mul_coeff_eq (R : Type*) [CommRing R] {n : ℕ} (p q : PBWIdx n) :
    weylToPBW R (weylMono R p * weylMono R q) (p.1 + q.1, p.2 + q.2) = 1 := by
  have h : (p.1 + q.1, p.2 + q.2) ∉
      (weylToPBW R (weylMono R p * weylMono R q -
        weylMono R (p.1 + q.1, p.2 + q.2))).support := fun hm => by
    have := weylMono_mul_lead R p q _ hm
    rw [pbwDeg_add] at this
    exact lt_irrefl _ this
  rw [Finsupp.notMem_support_iff, map_sub, Finsupp.sub_apply, weylToPBW_weylMono,
    Finsupp.single_eq_same, sub_eq_zero] at h
  exact h

private lemma weylMono_mul_coeff_zero_of_not_le (R : Type*) [CommRing R] {n : ℕ}
    (p q r : PBWIdx n) (hr : pbwDeg p + pbwDeg q ≤ pbwDeg r)
    (hne : r ≠ (p.1 + q.1, p.2 + q.2)) :
    weylToPBW R (weylMono R p * weylMono R q) r = 0 := by
  have h : r ∉ (weylToPBW R (weylMono R p * weylMono R q -
      weylMono R (p.1 + q.1, p.2 + q.2))).support := fun hm =>
    not_lt_of_ge hr (weylMono_mul_lead R p q r hm)
  rw [Finsupp.notMem_support_iff, map_sub, Finsupp.sub_apply, weylToPBW_weylMono,
    Finsupp.single_eq_of_ne hne, sub_zero] at h
  exact h

private lemma pbwFilt_mul (R : Type*) [CommRing R] {n d₁ d₂ : ℕ}
    {a b : WeylAlgebra R n} (ha : a ∈ pbwFilt R n d₁) (hb : b ∈ pbwFilt R n d₂) :
    a * b ∈ pbwFilt R n (d₁ + d₂) := by
  have hmono : ∀ p q : PBWIdx n, pbwDeg p ≤ d₁ → pbwDeg q ≤ d₂ →
      weylMono R p * weylMono R q ∈ pbwFilt R n (d₁ + d₂) := by
    intro p q hp hq
    have hsub : weylMono R p * weylMono R q - weylMono R (p.1 + q.1, p.2 + q.2) ∈
        pbwFilt R n (d₁ + d₂) := mem_pbwFilt.mpr fun r hr =>
      (weylMono_mul_lead R p q r hr).le.trans (Nat.add_le_add hp hq)
    have hlead : weylMono R (p.1 + q.1, p.2 + q.2) ∈ pbwFilt R n (d₁ + d₂) :=
      weylMono_mem_pbwFilt R (by rw [pbwDeg_add]; exact Nat.add_le_add hp hq)
    simpa using (pbwFilt R n (d₁ + d₂)).add_mem hsub hlead
  have hab : a * b = ∑ p ∈ (weylToPBW R a).support, ∑ q ∈ (weylToPBW R b).support,
      weylToPBW R a p • (weylToPBW R b q • (weylMono R p * weylMono R q)) := by
    conv_lhs => rw [weyl_eq_sum_pbw R a, weyl_eq_sum_pbw R b]
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => smul_comm _ _ _
  rw [hab]
  exact Submodule.sum_mem _ fun p hp => Submodule.sum_mem _ fun q hq =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (hmono p q (mem_pbwFilt.mp ha p hp) (mem_pbwFilt.mp hb q hq)))

private lemma weyl_lead_mul {R : Type*} [CommRing R] {n : ℕ}
    {a b : WeylAlgebra R n} {pa pb : PBWIdx n}
    (hpa : pa ∈ (weylToPBW R a).support)
    (hmaxa : ∀ p ∈ (weylToPBW R a).support, p = pa ∨ pbwLt p pa)
    (hpb : pb ∈ (weylToPBW R b).support)
    (hmaxb : ∀ q ∈ (weylToPBW R b).support, q = pb ∨ pbwLt q pb) :
    weylToPBW R (a * b) (pa.1 + pb.1, pa.2 + pb.2) =
      weylToPBW R a pa * weylToPBW R b pb ∧
    ∀ r ∈ (weylToPBW R (a * b)).support, pbwDeg r ≤ pbwDeg pa + pbwDeg pb := by
  have hda : a ∈ pbwFilt R n (pbwDeg pa) := mem_pbwFilt.mpr fun p hp => by
    rcases hmaxa p hp with rfl | (h | ⟨h, _⟩) <;> omega
  have hdb : b ∈ pbwFilt R n (pbwDeg pb) := mem_pbwFilt.mpr fun q hq => by
    rcases hmaxb q hq with rfl | (h | ⟨h, _⟩) <;> omega
  refine ⟨?_, mem_pbwFilt.mp (pbwFilt_mul R hda hdb)⟩
  have hab : a * b = ∑ p ∈ (weylToPBW R a).support, ∑ q ∈ (weylToPBW R b).support,
      (weylToPBW R a p * weylToPBW R b q) • (weylMono R p * weylMono R q) := by
    conv_lhs => rw [weyl_eq_sum_pbw R a, weyl_eq_sum_pbw R b]
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      congrArg (· • _) (mul_comm _ _)
  rw [hab]
  simp only [map_sum, LinearMap.map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single pa]
  · rw [Finset.sum_eq_single pb]
    · rw [weylMono_mul_coeff_eq, mul_one]
    · intro q hq hqne
      have hlt : pbwLt q pb := (hmaxb q hq).resolve_left hqne
      have hlt2 : pbwLt (pa.1 + q.1, pa.2 + q.2) (pa.1 + pb.1, pa.2 + pb.2) := by
        simpa [add_comm] using pbwLt_add_right pa hlt
      rw [weylMono_mul_coeff_zero_of_not_le R pa q (pa.1 + pb.1, pa.2 + pb.2)
        (by rw [pbwDeg_add]; exact Nat.add_le_add_left (mem_pbwFilt.mp hdb q hq) _)
        (fun heq => pbwLt_irrefl _ (heq ▸ hlt2)), mul_zero]
    · exact fun h => (h hpb).elim
  · intro p hp hpne
    have hltp : pbwLt p pa := (hmaxa p hp).resolve_left hpne
    refine Finset.sum_eq_zero fun q hq => ?_
    have hlt2 : pbwLt (p.1 + q.1, p.2 + q.2) (pa.1 + pb.1, pa.2 + pb.2) := by
      rcases hmaxb q hq with rfl | hltq
      · exact pbwLt_add_right q hltp
      · refine pbwLt_trans (pbwLt_add_right q hltp) ?_
        simpa [add_comm] using pbwLt_add_right pa hltq
    rw [weylMono_mul_coeff_zero_of_not_le R p q (pa.1 + pb.1, pa.2 + pb.2)
      (by rw [pbwDeg_add]; exact Nat.add_le_add (mem_pbwFilt.mp hda p hp) (mem_pbwFilt.mp hdb q hq))
      (fun heq => pbwLt_irrefl _ (heq ▸ hlt2)), mul_zero]
  · exact fun h => (h hpa).elim

private lemma weyl_isDomain (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) :
    IsDomain (WeylAlgebra R n) := by
  let _ : Nontrivial (WeylAlgebra R n) :=
    ⟨⟨1, 0, fun h => one_ne_zero (algebraMap_weyl_injective R n (by rwa [map_one, map_zero]))⟩⟩
  let _ : NoZeroDivisors (WeylAlgebra R n) := ⟨fun {a b} hab => by
  by_contra h
  have ha : a ≠ 0 := fun ha0 => h (Or.inl ha0)
  have hb : b ≠ 0 := fun hb0 => h (Or.inr hb0)
  obtain ⟨pa, hpa, hmaxa⟩ := exists_pbwMax (Finsupp.support_nonempty_iff.mpr
    (fun h0 => ha ((pbwEquiv R n).injective (h0.trans (map_zero _).symm))))
  obtain ⟨pb, hpb, hmaxb⟩ := exists_pbwMax (Finsupp.support_nonempty_iff.mpr
    (fun h0 => hb ((pbwEquiv R n).injective (h0.trans (map_zero _).symm))))
  have hlead := (weyl_lead_mul hpa hmaxa hpb hmaxb).1
  rw [hab, map_zero, Finsupp.zero_apply] at hlead
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hpa) (Finsupp.mem_support_iff.mp hpb)
    hlead.symm⟩
  exact NoZeroDivisors.to_isDomain _

private lemma weyl_eq_algebraMap_of_pbwFilt_zero {R : Type*} [CommRing R] {n : ℕ}
    {w : WeylAlgebra R n} (hw : w ∈ pbwFilt R n 0) :
    w = algebraMap R (WeylAlgebra R n) (weylToPBW R w (0, 0)) := by
  apply (pbwEquiv R n).injective
  ext p
  change weylToPBW R w p = weylToPBW R (algebraMap R (WeylAlgebra R n) (weylToPBW R w (0, 0))) p
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul, weylToPBW_one, Finsupp.smul_apply,
    smul_eq_mul, Finsupp.single_apply, mul_boole]
  by_cases hp : p = (0, 0)
  · simp [hp]
  · rw [if_neg (Ne.symm hp)]
    by_contra hne
    have h0 := mem_pbwFilt.mp hw p (Finsupp.mem_support_iff.mpr hne)
    refine hp (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · have := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h0
      dsimp; omega
    · have := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h0
      dsimp; omega

private lemma weyl_unit_mem_base {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (u : (WeylAlgebra R n)ˣ) :
    ∃ r : Rˣ, (u : WeylAlgebra R n) = algebraMap R (WeylAlgebra R n) (r : R) := by
  have hu : (u : WeylAlgebra R n) ≠ 0 := fun h =>
    one_ne_zero (algebraMap_weyl_injective R n (by simpa [h] using u.val_inv.symm))
  have hv : ((u⁻¹ : (WeylAlgebra R n)ˣ) : WeylAlgebra R n) ≠ 0 := fun h =>
    one_ne_zero (algebraMap_weyl_injective R n (by simpa [h] using u.val_inv.symm))
  obtain ⟨pa, hpa, hmaxa⟩ := exists_pbwMax (Finsupp.support_nonempty_iff.mpr
    (fun h0 => hu ((pbwEquiv R n).injective (h0.trans (map_zero _).symm))))
  obtain ⟨pb, hpb, hmaxb⟩ := exists_pbwMax (Finsupp.support_nonempty_iff.mpr
    (fun h0 => hv ((pbwEquiv R n).injective (h0.trans (map_zero _).symm))))
  have hlead := (weyl_lead_mul hpa hmaxa hpb hmaxb).1
  rw [Units.mul_inv, weylToPBW_one] at hlead
  have hne : weylToPBW R u pa * weylToPBW R (u⁻¹ : (WeylAlgebra R n)ˣ) pb ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.mp hpa) (Finsupp.mem_support_iff.mp hpb)
  have hp0 : (pa.1 + pb.1, pa.2 + pb.2) = (0, 0) := by
    by_contra h0
    rw [Finsupp.single_apply, if_neg (Ne.symm h0)] at hlead
    exact hne hlead.symm
  have hd0 : pbwDeg pa = 0 := by
    have := congrArg pbwDeg hp0
    rw [pbwDeg_add, pbwDeg_zero] at this
    omega
  have hfu : (u : WeylAlgebra R n) ∈ pbwFilt R n 0 := mem_pbwFilt.mpr fun p hp => by
    rcases hmaxa p hp with rfl | (h | ⟨h, _⟩) <;> omega
  have hfv : ((u⁻¹ : (WeylAlgebra R n)ˣ) : WeylAlgebra R n) ∈ pbwFilt R n 0 :=
    mem_pbwFilt.mpr fun q hq => by
    have hdb0 : pbwDeg pb = 0 := by
      have := congrArg pbwDeg hp0
      rw [pbwDeg_add, pbwDeg_zero] at this
      omega
    rcases hmaxb q hq with rfl | (h | ⟨h, _⟩) <;> omega
  let a := weylToPBW R (u : WeylAlgebra R n) (0, 0)
  let b := weylToPBW R ((u⁻¹ : (WeylAlgebra R n)ˣ) : WeylAlgebra R n) (0, 0)
  have hab : a * b = 1 := algebraMap_weyl_injective R n (by
    rw [map_mul, map_one, ← weyl_eq_algebraMap_of_pbwFilt_zero hfu,
      ← weyl_eq_algebraMap_of_pbwFilt_zero hfv, Units.mul_inv])
  exact ⟨⟨a, b, hab, mul_comm b a ▸ hab⟩, weyl_eq_algebraMap_of_pbwFilt_zero hfu⟩

private lemma weyl_comm_weylD (R : Type*) [CommRing R] {n : ℕ} (i : Fin n)
    (w : WeylAlgebra R n) :
    weylD R i * w - w * weylD R i =
      (weylToPBW R w).sum fun p r => (r * (p.1 i : R)) • weylMono R (idxSub p.1 i, p.2) := by
  conv_lhs => rw [weyl_eq_sum_pbw R w]
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, weylD_mul_weylMono, weylMono_mul_weylD,
    add_sub_cancel_left, smul_smul]

private lemma weyl_comm_weylX (R : Type*) [CommRing R] {n : ℕ} (i : Fin n)
    (w : WeylAlgebra R n) :
    w * weylX R i - weylX R i * w =
      (weylToPBW R w).sum fun p r => (r * (p.2 i : R)) • weylMono R (p.1, idxSub p.2 i) := by
  conv_lhs => rw [weyl_eq_sum_pbw R w]
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, weylMono_mul_weylX, weylX_mul_weylMono,
    add_sub_cancel_left, smul_smul]

private lemma weyl_isSimpleRing (k : Type*) [Field k] [CharZero k] (n : ℕ) :
    IsSimpleRing (WeylAlgebra k n) := by
  let _ : Nontrivial (WeylAlgebra k n) := (weyl_isDomain k n).toNontrivial
  refine ⟨⟨fun I => Classical.or_iff_not_imp_left.mpr fun hne => ?_⟩⟩
  obtain ⟨w₀, hw₀, hw₀ne⟩ : ∃ w ∈ I, w ≠ 0 := by
    by_contra h
    exact hne (le_antisymm (fun x hx => by
      rw [Classical.not_not.mp fun hxz => h ⟨x, hx, hxz⟩]; exact (⊥ : TwoSidedIdeal _).zero_mem)
      bot_le)
  have hind : ∀ (d : ℕ) (w : WeylAlgebra k n), w ∈ I → w ≠ 0 → w ∈ pbwFilt k n d → I = ⊤ := by
    intro d
    induction d with
    | zero =>
      intro w hw hwne hfilt
      have hweq := weyl_eq_algebraMap_of_pbwFilt_zero hfilt
      let c := weylToPBW k w (0, 0)
      have hc : c ≠ 0 := fun hc0 => hwne (by simpa [c, hc0] using hweq)
      have h1 : (1 : WeylAlgebra k n) ∈ I := by
        have hm : algebraMap k (WeylAlgebra k n) c⁻¹ * w = 1 := by
          rw [hweq, ← map_mul, inv_mul_cancel₀ hc, map_one]
        exact hm ▸ I.mul_mem_left _ _ hw
      exact top_unique fun x _ => by simpa using I.mul_mem_left x 1 h1
    | succ d ih =>
      intro w hw hwne hfilt
      by_cases hle : w ∈ pbwFilt k n d
      · exact ih w hw hwne hle
      · have hex : ∃ p ∈ (weylToPBW k w).support, pbwDeg p = d + 1 := by
          by_contra h
          exact hle (mem_pbwFilt.mpr fun p hp => Nat.lt_succ_iff.mp
            (lt_of_le_of_ne (mem_pbwFilt.mp hfilt p hp) fun he => h ⟨p, hp, he⟩))
        obtain ⟨p₀, hp₀, hdp₀⟩ := hex
        have hpos : ∃ i : Fin n, 0 < p₀.1 i ∨ 0 < p₀.2 i := by
          by_contra h
          have hall : ∀ i : Fin n, p₀.1 i = 0 ∧ p₀.2 i = 0 := fun i =>
            ⟨Nat.eq_zero_of_not_pos fun h1 => h ⟨i, Or.inl h1⟩,
             Nat.eq_zero_of_not_pos fun h2 => h ⟨i, Or.inr h2⟩⟩
          simp [pbwDeg, fun i => (hall i).1, fun i => (hall i).2] at hdp₀
        obtain ⟨i, hi1 | hi2⟩ := hpos
        · let w' := weylD k i * w - w * weylD k i
          have hw'I : w' ∈ I := I.sub_mem (I.mul_mem_left _ _ hw) (I.mul_mem_right _ _ hw)
          have hw'f : w' ∈ pbwFilt k n d := by
            rw [show w' = _ from weyl_comm_weylD k i w, Finsupp.sum]
            refine Submodule.sum_mem _ fun p hp => ?_
            rcases eq_or_ne (p.1 i) 0 with h0 | h0
            · simp [h0]
            · refine Submodule.smul_mem _ _ (weylMono_mem_pbwFilt k ?_)
              have hsub : pbwDeg (idxSub p.1 i, p.2) + 1 = pbwDeg p := by
                have := pbwDeg_add (idxSub p.1 i, p.2) (idxDelta i, 0)
                rw [idxSub_add_delta (Nat.pos_of_ne_zero h0)] at this
                simpa [pbwDeg, idxDelta] using this.symm
              have := mem_pbwFilt.mp hfilt p hp
              omega
          have hw'c : weylToPBW k w' (idxSub p₀.1 i, p₀.2) =
              weylToPBW k w p₀ * (p₀.1 i : k) := by
            change weylToPBW k (weylD k i * w - w * weylD k i) _ = _
            rw [weyl_comm_weylD, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
            rw [Finset.sum_eq_single p₀]
            · simp [weylToPBW_weylMono]
            · intro p _ hne
              simp only [LinearMap.map_smul, weylToPBW_weylMono, Finsupp.smul_apply, smul_eq_mul,
                Finsupp.single_apply, mul_boole]
              rcases eq_or_ne (p.1 i) 0 with h0 | h0
              · simp [h0]
              · rw [if_neg]
                rintro (he : (idxSub p.1 i, p.2) = (idxSub p₀.1 i, p₀.2))
                refine hne (Prod.ext ?_ (Prod.mk.inj he).2)
                rw [← idxSub_add_delta (Nat.pos_of_ne_zero h0), ← idxSub_add_delta hi1]
                exact congrArg (· + idxDelta i) (Prod.mk.inj he).1
            · exact fun h => (h hp₀).elim
          have hw'ne : w' ≠ 0 := fun h0 => by
            rw [h0, map_zero, Finsupp.zero_apply] at hw'c
            exact mul_ne_zero (Finsupp.mem_support_iff.mp hp₀)
              (Nat.cast_ne_zero.mpr hi1.ne') hw'c.symm
          exact ih w' hw'I hw'ne hw'f
        · let w' := w * weylX k i - weylX k i * w
          have hw'I : w' ∈ I := I.sub_mem (I.mul_mem_right _ _ hw) (I.mul_mem_left _ _ hw)
          have hw'f : w' ∈ pbwFilt k n d := by
            rw [show w' = _ from weyl_comm_weylX k i w, Finsupp.sum]
            refine Submodule.sum_mem _ fun p hp => ?_
            rcases eq_or_ne (p.2 i) 0 with h0 | h0
            · simp [h0]
            · refine Submodule.smul_mem _ _ (weylMono_mem_pbwFilt k ?_)
              have hsub : pbwDeg (p.1, idxSub p.2 i) + 1 = pbwDeg p := by
                have := pbwDeg_add (p.1, idxSub p.2 i) (0, idxDelta i)
                rw [idxSub_add_delta (Nat.pos_of_ne_zero h0)] at this
                simpa [pbwDeg, idxDelta] using this.symm
              have := mem_pbwFilt.mp hfilt p hp
              omega
          have hw'c : weylToPBW k w' (p₀.1, idxSub p₀.2 i) =
              weylToPBW k w p₀ * (p₀.2 i : k) := by
            change weylToPBW k (w * weylX k i - weylX k i * w) _ = _
            rw [weyl_comm_weylX, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
            rw [Finset.sum_eq_single p₀]
            · simp [weylToPBW_weylMono]
            · intro p _ hne
              simp only [LinearMap.map_smul, weylToPBW_weylMono, Finsupp.smul_apply, smul_eq_mul,
                Finsupp.single_apply, mul_boole]
              rcases eq_or_ne (p.2 i) 0 with h0 | h0
              · simp [h0]
              · rw [if_neg]
                rintro (he : (p.1, idxSub p.2 i) = (p₀.1, idxSub p₀.2 i))
                refine hne (Prod.ext (Prod.mk.inj he).1 ?_)
                rw [← idxSub_add_delta (Nat.pos_of_ne_zero h0), ← idxSub_add_delta hi2]
                exact congrArg (· + idxDelta i) (Prod.mk.inj he).2
            · exact fun h => (h hp₀).elim
          have hw'ne : w' ≠ 0 := fun h0 => by
            rw [h0, map_zero, Finsupp.zero_apply] at hw'c
            exact mul_ne_zero (Finsupp.mem_support_iff.mp hp₀)
              (Nat.cast_ne_zero.mpr hi2.ne') hw'c.symm
          exact ih w' hw'I hw'ne hw'f
  exact hind ((weylToPBW k w₀).support.sup pbwDeg) w₀ hw₀ hw₀ne
    (mem_pbwFilt.mpr fun p hp => Finset.le_sup (f := pbwDeg) hp)

private def simplexCard (m d : ℕ) : Finset (Fin m → ℕ) :=
  (Finset.univ.map
    ⟨fun f : Fin m → Fin (d + 1) => fun i => (f i).1,
     fun _ _ h => funext fun i => Fin.ext (congrFun h i)⟩).filter
    fun α => (∑ i, α i) ≤ d

private lemma mem_simplexCard_iff {m d : ℕ} (α : Fin m → ℕ) :
    α ∈ simplexCard m d ↔ (∑ i, α i) ≤ d := by
  simp only [simplexCard, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨fun i => ⟨α i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h)⟩, rfl⟩, h⟩⟩

private lemma card_simplexCard (m d : ℕ) : (simplexCard m d).card = Nat.choose (d + m) m := by
  induction m generalizing d with
  | zero =>
    have heq : simplexCard 0 d = {fun i => i.elim0} := by
      ext α
      simp [mem_simplexCard_iff, Subsingleton.elim α (fun i => i.elim0)]
    simp [heq]
  | succ m ih =>
    have hsum : ∀ D : ℕ, (∑ k ∈ Finset.range (D + 1), Nat.choose (k + m) m) =
        Nat.choose (D + m + 1) (m + 1) := by
      intro D
      induction D with
      | zero => simp
      | succ D ihD =>
        rw [Finset.sum_range_succ, ihD]
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (Nat.choose_succ_succ (D + m + 1) m).symm
    have hbij : (simplexCard (m + 1) d).card =
        (Finset.biUnion (Finset.range (d + 1)) fun k =>
          (simplexCard m k).map
            ⟨fun a : Fin m → ℕ => Fin.cons (α := fun _ => ℕ) (d - k) a,
              fun a b hab => funext fun i : Fin m => by
                simpa using congrFun hab i.succ⟩).card := by
      refine congrArg Finset.card (Finset.ext fun α => ?_)
      simp only [mem_simplexCard_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
      refine ⟨fun h => ?_, fun ⟨k, hk, β, hβ, heq⟩ => ?_⟩
      · rw [Fin.sum_univ_succ] at h
        refine ⟨d - α 0, by omega, Fin.tail α, by change (∑ i : Fin m, α i.succ) ≤ _; omega, ?_⟩
        change Fin.cons (d - (d - α 0)) (Fin.tail α) = α
        rw [show d - (d - α 0) = α 0 from by omega, Fin.cons_self_tail]
      · rw [← heq]; change (∑ i, Fin.cons (d - k) β i) ≤ d
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
    rw [hbij, Finset.card_biUnion]
    · simp only [Finset.card_map, ih]
      simpa [Nat.add_assoc] using hsum d
    · intro k₁ hk₁ k₂ hk₂ hne
      refine Finset.disjoint_left.mpr fun α h1 h2 => hne ?_
      simp only [Finset.mem_map] at h1 h2
      obtain ⟨β₁, _, rfl⟩ := h1
      obtain ⟨β₂, _, heq⟩ := h2
      have h0 : d - k₂ = d - k₁ := congrFun heq 0
      simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      omega

private def pbwFiltIdx (n d : ℕ) : Finset (PBWIdx n) :=
  (simplexCard (n + n) d).map
    ⟨fun α => (fun i => α (Fin.castAdd n i), fun i => α (Fin.natAdd n i)),
     fun a b hab => funext fun j => by
       refine Fin.addCases (fun i => ?_) (fun i => ?_) j
       · exact congrFun (congrArg Prod.fst hab) i
       · exact congrFun (congrArg Prod.snd hab) i⟩

private lemma mem_pbwFiltIdx_iff {n d : ℕ} (p : PBWIdx n) :
    p ∈ pbwFiltIdx n d ↔ pbwDeg p ≤ d := by
  simp only [pbwFiltIdx, Finset.mem_map, mem_simplexCard_iff]
  refine ⟨fun ⟨α, hα, heq⟩ => ?_, fun hp => ?_⟩
  · change (fun i => α (Fin.castAdd n i), fun i => α (Fin.natAdd n i)) = p at heq
    rw [← heq, pbwDeg, Finset.sum_add_distrib, ← Fin.sum_univ_add]; exact hα
  · refine ⟨Fin.addCases p.1 p.2, ?_, ?_⟩
    · rw [Fin.sum_univ_add]; simp only [Fin.addCases_left, Fin.addCases_right]
      rwa [pbwDeg, Finset.sum_add_distrib] at hp
    · change (fun i => Fin.addCases p.1 p.2 (Fin.castAdd n i),
        fun i => Fin.addCases p.1 p.2 (Fin.natAdd n i)) = (p.1, p.2)
      exact congrArg₂ Prod.mk (funext fun i => Fin.addCases_left i)
        (funext fun i => Fin.addCases_right i)

private lemma pbwFilt_finrank (k : Type*) [Field k] (n d : ℕ) :
    Module.finrank k (pbwFilt k n d) = Nat.choose (d + (n + n)) (n + n) ∧
      Module.Finite k (pbwFilt k n d) := by
  let e : pbwFilt k n d ≃ₗ[k] (pbwFiltIdx n d → k) :=
    { toFun := fun w p => weylToPBW k w.1 p.1
      invFun := fun f =>
        ⟨∑ p : pbwFiltIdx n d, f p • weylMono k p.1,
          Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
            (weylMono_mem_pbwFilt k ((mem_pbwFiltIdx_iff p.1).mp p.2))⟩
      left_inv := fun w => Subtype.ext <| (pbwEquiv k n).injective <| Finsupp.ext fun q => by
        change weylToPBW k (∑ p : pbwFiltIdx n d, weylToPBW k w.1 p.1 • weylMono k p.1) q =
          weylToPBW k w.1 q
        simp only [map_sum, LinearMap.map_smul, weylToPBW_weylMono, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_boole]
        by_cases hq : q ∈ pbwFiltIdx n d
        · rw [Finset.sum_eq_single ⟨q, hq⟩
            (fun p _ hp => if_neg fun h => hp (Subtype.ext h))
            (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
        · rw [Finset.sum_eq_zero fun p _ => if_neg fun h : p.1 = q => hq (h ▸ p.2)]
          by_contra hne
          exact hq ((mem_pbwFiltIdx_iff q).mpr
            (mem_pbwFilt.mp w.2 q (Finsupp.mem_support_iff.mpr (Ne.symm hne))))
      right_inv := fun f => funext fun p => by
        simp only [map_sum, LinearMap.map_smul, weylToPBW_weylMono, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_boole]
        rw [Finset.sum_eq_single p (fun q _ hq => if_neg fun h => hq (Subtype.ext h))
          (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
      map_add' := fun a b => funext fun p => by simp
      map_smul' := fun r a => funext fun p => by simp }
  have hfin : Module.Finite k (pbwFilt k n d) := Module.Finite.equiv e.symm
  have hfr : Module.finrank k (pbwFilt k n d) = Nat.choose (d + (n + n)) (n + n) := by
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]
    simp [pbwFiltIdx, card_simplexCard]
  exact ⟨hfr, hfin⟩

private lemma exists_choose_lt_two_mul (m M : ℕ) :
    ∃ D : ℕ, Nat.choose (D + M + m) m < 2 * Nat.choose (D + m) m := by
  let D : ℕ := 2 ^ m * (M + 1)
  refine ⟨D, ?_⟩
  have hmul : Nat.choose (D + M + m) m * (D + 1) ^ m ≤
      Nat.choose (D + m) m * (D + 1 + M) ^ m := by
    have hprod : ∀ k : ℕ, Nat.choose (D + M + k) k * (D + 1) ^ k ≤
        Nat.choose (D + k) k * (D + 1 + M) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hc1 := Nat.add_one_mul_choose_eq (D + M + k) k
        have hc2 := Nat.add_one_mul_choose_eq (D + k) k
        have hstep : (D + M + k + 1) * (D + 1) ≤ (D + k + 1) * (D + 1 + M) := by nlinarith
        have h1 : (k + 1) * (Nat.choose (D + M + (k + 1)) (k + 1) * (D + 1) ^ (k + 1)) =
            (Nat.choose (D + M + k) k * (D + 1) ^ k) * ((D + M + k + 1) * (D + 1)) := by
          rw [show D + M + (k + 1) = D + M + k + 1 from by omega, pow_succ]
          calc (k + 1) * ((D + M + k + 1).choose (k + 1) * ((D + 1) ^ k * (D + 1)))
              = ((D + M + k + 1).choose (k + 1) * (k + 1)) * ((D + 1) ^ k * (D + 1)) := by ring
            _ = _ := by rw [← hc1]; ring
        have h2 : (k + 1) * (Nat.choose (D + (k + 1)) (k + 1) * (D + 1 + M) ^ (k + 1)) =
            (Nat.choose (D + k) k * (D + 1 + M) ^ k) * ((D + k + 1) * (D + 1 + M)) := by
          rw [show D + (k + 1) = D + k + 1 from by omega, pow_succ]
          calc (k + 1) * ((D + k + 1).choose (k + 1) * ((D + 1 + M) ^ k * (D + 1 + M)))
              = ((D + k + 1).choose (k + 1) * (k + 1)) *
                  ((D + 1 + M) ^ k * (D + 1 + M)) := by ring
            _ = _ := by rw [← hc2]; ring
        exact Nat.le_of_mul_le_mul_left (by rw [h1, h2]; exact Nat.mul_le_mul ih hstep)
          (Nat.succ_pos k)
    exact hprod m
  have hpow : (D + 1 + M) ^ m < 2 * (D + 1) ^ m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
        mul_one, mul_one, two_mul, add_comm _ ((D + 1) ^ m)]
      refine Nat.add_lt_add_left ?_ _
      have hterm : ∀ j ∈ Finset.range m,
          (D + 1) ^ j * M ^ (m - j) * m.choose j ≤
            (D + 1) ^ (m - 1) * (M + 1) * m.choose j := by
        intro j hj
        rw [Finset.mem_range] at hj
        refine Nat.mul_le_mul_right _ ?_
        have hsplit : m - 1 = j + (m - 1 - j) := by omega
        have hmsplit : m - j = (m - 1 - j) + 1 := by omega
        rw [hsplit, pow_add, mul_assoc, hmsplit, pow_succ]
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ (Nat.le_succ M))
        exact Nat.pow_le_pow_left (by dsimp [D]; nlinarith [Nat.one_le_two_pow (n := m)]) _
      have hsum : (∑ j ∈ Finset.range m, (D + 1) ^ j * M ^ (m - j) * m.choose j) ≤
          (D + 1) ^ (m - 1) * (M + 1) * (2 ^ m - 1) := by
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum]
        refine Nat.mul_le_mul_left _ ?_
        have hbin := Nat.sum_range_choose m
        rw [Finset.sum_range_succ, Nat.choose_self] at hbin
        omega
      refine lt_of_le_of_lt hsum ?_
      have hmp : (m - 1) + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
      conv_rhs => rw [← hmp, pow_succ]
      rw [mul_assoc]
      refine Nat.mul_lt_mul_of_pos_left ?_ (Nat.pow_pos (Nat.succ_pos D))
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      dsimp [D]
      zify [h2m]
      nlinarith
  have hpos : 0 < Nat.choose (D + m) m := Nat.choose_pos (by omega)
  have hlt : Nat.choose (D + M + m) m * (D + 1) ^ m <
      2 * Nat.choose (D + m) m * (D + 1) ^ m :=
    lt_of_le_of_lt hmul (by linarith [(Nat.mul_lt_mul_left hpos).mpr hpow])
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma weyl_left_ore (k : Type*) [Field k] {n : ℕ}
    {a b : WeylAlgebra k n} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u v : WeylAlgebra k n, u ≠ 0 ∧ v ≠ 0 ∧ u * a = v * b := by
  let _ : IsDomain (WeylAlgebra k n) := weyl_isDomain k n
  let da := (weylToPBW k a).support.sup pbwDeg
  let db := (weylToPBW k b).support.sup pbwDeg
  let M := max da db
  have hfa : a ∈ pbwFilt k n M := mem_pbwFilt.mpr fun p hp =>
    (Finset.le_sup (f := pbwDeg) hp).trans (le_max_left _ _)
  have hfb : b ∈ pbwFilt k n M := mem_pbwFilt.mpr fun p hp =>
    (Finset.le_sup (f := pbwDeg) hp).trans (le_max_right _ _)
  obtain ⟨D, hD⟩ := exists_choose_lt_two_mul (n + n) M
  let _ : Module.Finite k (pbwFilt k n D) := (pbwFilt_finrank k n D).2
  let _ : Module.Finite k (pbwFilt k n (D + M)) := (pbwFilt_finrank k n (D + M)).2
  let φ : (pbwFilt k n D × pbwFilt k n D) →ₗ[k] pbwFilt k n (D + M) :=
    { toFun := fun p => ⟨p.1.1 * a - p.2.1 * b,
        Submodule.sub_mem _ (pbwFilt_mul k p.1.2 hfa) (pbwFilt_mul k p.2.2 hfb)⟩
      map_add' := fun p q => Subtype.ext (by simp [add_mul]; abel)
      map_smul' := fun r p => Subtype.ext (by simp [smul_sub]) }
  have hnotinj : ¬Function.Injective φ := fun hinj => by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_prod, (pbwFilt_finrank k n D).1, (pbwFilt_finrank k n (D + M)).1,
      ← two_mul] at hle
    exact not_lt_of_ge hle hD
  have hker : ∃ p : pbwFilt k n D × pbwFilt k n D, p ≠ 0 ∧ φ p = 0 := by
    by_contra h
    refine hnotinj fun p q hpq => ?_
    have h0 : p - q = 0 := Classical.not_not.mp fun hne =>
      h ⟨p - q, hne, by rw [map_sub, hpq, sub_self]⟩
    exact sub_eq_zero.mp h0
  obtain ⟨⟨u, v⟩, hne, hφ⟩ := hker
  have heq : u.1 * a = v.1 * b := sub_eq_zero.mp (congrArg Subtype.val hφ)
  have hu : u.1 ≠ 0 := fun hu0 => by
    rw [hu0, zero_mul] at heq
    have hv0 : v.1 = 0 := (mul_eq_zero.mp heq.symm).resolve_right hb
    exact hne (Prod.ext (Subtype.ext hu0) (Subtype.ext hv0))
  have hv : v.1 ≠ 0 := fun hv0 => by
    rw [hv0, zero_mul] at heq
    exact hu ((mul_eq_zero.mp heq).resolve_right ha)
  exact ⟨u.1, v.1, hu, hv, heq⟩

private lemma leftOre_nontrivial_relation {A : Type*} [Ring A] [IsDomain A]
    (hore : ∀ {a b : A}, a ≠ 0 → b ≠ 0 → ∃ u v : A, u ≠ 0 ∧ v ≠ 0 ∧ u * a = v * b)
    (m : ℕ) (v : Fin (m + 1) → Fin m → A) :
    ∃ c : Fin (m + 1) → A, c ≠ 0 ∧ ∑ j : Fin (m + 1), c j • v j = 0 := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_⟩
    ext i
    exact i.elim0
  | succ m ih =>
    by_cases hall : ∀ j : Fin (m + 2), v j (Fin.last m) = 0
    · obtain ⟨c, hcne, hcsum⟩ :=
        ih (fun j : Fin (m + 1) => fun i : Fin m => v j.castSucc i.castSucc)
      refine ⟨Fin.snoc c 0, fun h => hcne (funext fun j => by
        simpa using congrFun h j.castSucc), ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
      ext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [hall]
      · simpa using congrFun hcsum i'
    · have hex : ∃ j₀ : Fin (m + 2), v j₀ (Fin.last m) ≠ 0 := by
        by_contra h
        exact hall fun j => Classical.not_not.mp fun hj => h ⟨j, hj⟩
      obtain ⟨j₀, hj₀⟩ := hex
      have hpair : ∀ k : Fin (m + 1), ∃ u w : A, u ≠ 0 ∧
          u * v (j₀.succAbove k) (Fin.last m) = w * v j₀ (Fin.last m) := fun k => by
        by_cases hk : v (j₀.succAbove k) (Fin.last m) = 0
        · exact ⟨1, 0, one_ne_zero, by simp [hk]⟩
        · obtain ⟨u, w, hu, _, heq⟩ := hore hk hj₀
          exact ⟨u, w, hu, heq⟩
      choose u w hu heq using hpair
      let v' : Fin (m + 1) → Fin m → A := fun k i =>
        u k * v (j₀.succAbove k) i.castSucc - w k * v j₀ i.castSucc
      obtain ⟨d, hdne, hdsum⟩ := ih v'
      have hexk : ∃ k₀ : Fin (m + 1), d k₀ ≠ 0 := by
        by_contra h
        exact hdne (funext fun k => Classical.not_not.mp fun hk => h ⟨k, hk⟩)
      obtain ⟨k₀, hk₀⟩ := hexk
      let c : Fin (m + 2) → A :=
        j₀.insertNth (-∑ k : Fin (m + 1), d k * w k) (fun k => d k * u k)
      have hcne : c ≠ 0 := fun h => by
        have : c (j₀.succAbove k₀) = 0 := congrFun h _
        simp only [c, Fin.insertNth_apply_succAbove] at this
        exact mul_ne_zero hk₀ (hu k₀) this
      refine ⟨c, hcne, ?_⟩
      rw [Fin.sum_univ_succAbove _ j₀]
      simp only [c, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      ext i
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Finset.sum_eq_zero fun k _ => ?_
        rw [mul_assoc (d k) (u k), heq k, ← mul_assoc, neg_add_cancel]
      · have hi := congrFun hdsum i'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v', mul_sub] at hi
        rw [← hi]; exact Finset.sum_congr rfl fun k _ => by simp only [mul_assoc]; abel

private lemma leftOre_rank_mono {A : Type*} [Ring A] [IsDomain A]
    (hore : ∀ {a b : A}, a ≠ 0 → b ≠ 0 → ∃ u v : A, u ≠ 0 ∧ v ≠ 0 ∧ u * a = v * b)
    {d m : ℕ} {Q : Type*} [AddCommGroup Q] [Module A Q]
    (e : ((Fin d → A) × Q) ≃ₗ[A] (Fin m → A)) :
    d ≤ m ∧ (d = m → Subsingleton Q) := by
  have hle : d ≤ m := by
    by_contra hgt
    have hm1 : m + 1 ≤ d := Nat.succ_le_of_lt (lt_of_not_ge hgt)
    let emb : Fin (m + 1) → Fin d := fun j => ⟨j.1, lt_of_lt_of_le j.2 hm1⟩
    obtain ⟨c, hcne, hcsum⟩ := leftOre_nontrivial_relation hore m
      (fun j => e (Pi.single (emb j) 1, 0))
    have hmap : e (∑ j : Fin (m + 1), c j • Pi.single (emb j) (1 : A), 0) = 0 := by
      have : (∑ j : Fin (m + 1), c j • (Pi.single (emb j) (1 : A), (0 : Q))) =
          (∑ j : Fin (m + 1), c j • Pi.single (emb j) (1 : A), 0) :=
        Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
      rw [← this, map_sum]; simp_rw [map_smul]; exact hcsum
    have hfst : (∑ j : Fin (m + 1), c j • Pi.single (emb j) (1 : A)) = 0 :=
      congrArg Prod.fst (e.injective (hmap.trans (map_zero e).symm))
    refine hcne (funext fun j => ?_)
    have hj := congrFun hfst (emb j)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_boole,
      Pi.zero_apply] at hj
    rwa [Finset.sum_eq_single j
      (fun j' _ hne => if_neg fun he => hne (Fin.ext (Fin.mk.inj he.symm)))
      (fun h => (h (Finset.mem_univ j)).elim), if_pos rfl] at hj
  refine ⟨hle, fun hdm => ?_⟩
  subst hdm
  refine Subsingleton.intro fun q₁ q₂ => ?_
  let q := q₁ - q₂
  let v : Fin (d + 1) → Fin d → A :=
    Fin.cons (e (0, q)) (fun j => e (Pi.single j 1, 0))
  obtain ⟨c, hcne, hcsum⟩ := leftOre_nontrivial_relation hore d v
  have hsum : e (∑ j : Fin d, c j.succ • Pi.single j (1 : A), c 0 • q) = 0 := by
    rw [Fin.sum_univ_succ] at hcsum
    simp only [v, Fin.cons_zero, Fin.cons_succ] at hcsum
    have hpair : (∑ j : Fin d, c j.succ • Pi.single j (1 : A), c 0 • q) =
        c 0 • ((0 : Fin d → A), q) + ∑ j : Fin d, c j.succ • (Pi.single j (1 : A), (0 : Q)) :=
      Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
    rw [hpair, map_add, map_smul, map_sum]; simp_rw [map_smul]; exact hcsum
  have hinj := e.injective (hsum.trans (map_zero e).symm)
  have hcsucc : ∀ j : Fin d, c j.succ = 0 := fun j => by
    have hj := congrFun (congrArg Prod.fst hinj) j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_boole] at hj
    rwa [Finset.sum_eq_single j (fun j' _ hne => if_neg hne.symm)
      (fun h => (h (Finset.mem_univ j)).elim), if_pos rfl] at hj
  have hc0 : c 0 ≠ 0 := fun h0 => hcne (funext fun j => Fin.cases h0 hcsucc j)
  have hcq : c 0 • e (0, q) = 0 := by
    have hq2 : c 0 • q = 0 := congrArg Prod.snd hinj
    rw [← map_smul, Prod.smul_mk, smul_zero, hq2, show ((0 : Fin d → A), (0 : Q)) = 0 from rfl,
      map_zero]
  have heq0 : e (0, q) = 0 := funext fun i =>
    (mul_eq_zero.mp (congrFun hcq i)).resolve_left hc0
  have hq0 : q = 0 := congrArg Prod.snd (e.injective (heq0.trans (map_zero e).symm))
  exact sub_eq_zero.mp hq0

/-! ## Module 2: Skew Group Ring, Simplicity, Projectivity, and Morita Matrix Reduction -/

private structure SkewGrp {A G : Type*} [Ring A] [Group G] (α : G →* A →+* A) where
  coeff : G → A

private lemma skewGrp_ext {A G : Type*} [Ring A] [Group G] {α : G →* A →+* A}
    {x y : SkewGrp α} (h : ∀ g, x.coeff g = y.coeff g) : x = y := by
  cases x; cases y; exact congrArg SkewGrp.mk (funext h)

private noncomputable instance skewGrpRing {A G : Type*} [Ring A] [Group G] [Fintype G]
    (α : G →* A →+* A) : Ring (SkewGrp α) :=
  let zero : SkewGrp α := ⟨fun _ => 0⟩
  let one : SkewGrp α := ⟨fun g => by classical exact if g = 1 then 1 else 0⟩
  let add : SkewGrp α → SkewGrp α → SkewGrp α := fun x y => ⟨fun g => x.coeff g + y.coeff g⟩
  let neg : SkewGrp α → SkewGrp α := fun x => ⟨fun g => -x.coeff g⟩
  let sub : SkewGrp α → SkewGrp α → SkewGrp α := fun x y => ⟨fun g => x.coeff g - y.coeff g⟩
  let mul : SkewGrp α → SkewGrp α → SkewGrp α := fun x y =>
    ⟨fun g => ∑ h : G, x.coeff h * α h (y.coeff (h⁻¹ * g))⟩
  let nsmul : ℕ → SkewGrp α → SkewGrp α := fun m x => ⟨fun g => m • x.coeff g⟩
  let zsmul : ℤ → SkewGrp α → SkewGrp α := fun m x => ⟨fun g => m • x.coeff g⟩
  { zero := zero
    one := one
    add := add
    neg := neg
    sub := sub
    mul := mul
    nsmul := nsmul
    zsmul := zsmul
    add_assoc := fun a b c => skewGrp_ext fun g => add_assoc _ _ _
    zero_add := fun a => skewGrp_ext fun g => zero_add _
    add_zero := fun a => skewGrp_ext fun g => add_zero _
    add_comm := fun a b => skewGrp_ext fun g => add_comm _ _
    nsmul_zero := fun a => skewGrp_ext fun g => zero_nsmul _
    nsmul_succ := fun m a => skewGrp_ext fun g => succ_nsmul _ _
    zsmul_zero' := fun a => skewGrp_ext fun g => zero_zsmul _
    zsmul_succ' := fun m a => skewGrp_ext fun g => SubNegMonoid.zsmul_succ' m _
    zsmul_neg' := fun m a => skewGrp_ext fun g => SubNegMonoid.zsmul_neg' m _
    sub_eq_add_neg := fun a b => skewGrp_ext fun g => sub_eq_add_neg _ _
    neg_add_cancel := fun a => skewGrp_ext fun g => neg_add_cancel _
    left_distrib := fun a b c => skewGrp_ext fun g => by
      change (∑ h, a.coeff h * α h (b.coeff (h⁻¹ * g) + c.coeff (h⁻¹ * g))) =
        (∑ h, a.coeff h * α h (b.coeff (h⁻¹ * g))) + ∑ h, a.coeff h * α h (c.coeff (h⁻¹ * g))
      simp only [map_add, mul_add, Finset.sum_add_distrib]
    right_distrib := fun a b c => skewGrp_ext fun g => by
      change (∑ h, (a.coeff h + b.coeff h) * α h (c.coeff (h⁻¹ * g))) =
        (∑ h, a.coeff h * α h (c.coeff (h⁻¹ * g))) + ∑ h, b.coeff h * α h (c.coeff (h⁻¹ * g))
      simp only [add_mul, Finset.sum_add_distrib]
    zero_mul := fun a => skewGrp_ext fun g => by
      change (∑ h : G, 0 * α h (a.coeff (h⁻¹ * g))) = 0; simp
    mul_zero := fun a => skewGrp_ext fun g => by
      change (∑ h : G, a.coeff h * α h 0) = 0; simp
    one_mul := fun a => skewGrp_ext fun g => by
      classical
      change (∑ h : G, (if h = 1 then (1 : A) else 0) * α h (a.coeff (h⁻¹ * g))) = a.coeff g
      simp
    mul_one := fun a => skewGrp_ext fun g => by
      classical
      change (∑ h : G, a.coeff h * α h (if h⁻¹ * g = 1 then (1 : A) else 0)) = a.coeff g
      rw [Finset.sum_eq_single g]
      · simp
      · intro h _ hne
        have : h⁻¹ * g ≠ 1 := fun he => hne (inv_mul_eq_one.mp he)
        simp [this]
      · exact fun h => (h (Finset.mem_univ g)).elim
    mul_assoc := fun a b c => skewGrp_ext fun g => by
      change (∑ u : G, (∑ h : G, a.coeff h * α h (b.coeff (h⁻¹ * u))) *
          α u (c.coeff (u⁻¹ * g))) =
        ∑ h : G, a.coeff h * α h (∑ v : G, b.coeff v * α v (c.coeff (v⁻¹ * (h⁻¹ * g))))
      simp_rw [Finset.sum_mul, map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun u => ?_
      simp only [Equiv.coe_mulLeft, mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left]
      rw [map_mul (α h)]
      refine congrArg (a.coeff h * ·) (congrArg (α h (b.coeff (h⁻¹ * u)) * ·) ?_)
      rw [← RingHom.comp_apply, ← RingHom.mul_def, ← map_mul α, mul_inv_cancel_left] }

private lemma skew_one_coeff {A G : Type*} [Ring A] [Group G] [Fintype G]
    (α : G →* A →+* A) [DecidableEq G] (g : G) :
    (1 : SkewGrp α).coeff g = if g = 1 then 1 else 0 := by
  by_cases hg : g = 1
  · rw [if_pos hg]; exact if_pos hg
  · rw [if_neg hg]; exact if_neg hg

private noncomputable def skewOfA {A G : Type*} [Ring A] [Group G] [Fintype G]
    (α : G →* A →+* A) : A →+* SkewGrp α where
  toFun a := ⟨fun g => by classical exact if g = 1 then a else 0⟩
  map_one' := rfl
  map_zero' := skewGrp_ext fun g => by classical dsimp; split_ifs <;> rfl
  map_add' a b := skewGrp_ext fun g => by classical change (if g = 1 then a + b else 0) =
    (if g = 1 then a else 0) + (if g = 1 then b else 0); split_ifs <;> simp
  map_mul' a b := skewGrp_ext fun g => by
    classical
    change (if g = 1 then a * b else 0) =
      ∑ h : G, (if h = 1 then a else 0) * α h (if h⁻¹ * g = 1 then b else 0)
    rw [Finset.sum_eq_single 1 (fun h _ hne => by simp [hne])
      (fun h => (h (Finset.mem_univ 1)).elim)]
    simp

private noncomputable def skewOfG {A G : Type*} [Ring A] [Group G] [Fintype G]
    (α : G →* A →+* A) (g : G) : SkewGrp α :=
  ⟨fun h => by classical exact if h = g then 1 else 0⟩

private lemma skewOfG_one {A G : Type*} [Ring A] [Group G] [Fintype G]
    (α : G →* A →+* A) : skewOfG α 1 = 1 := rfl

private lemma skewOfG_mul {A G : Type*} [Ring A] [Group G] [Fintype G]
    (α : G →* A →+* A) (g₁ g₂ : G) :
    skewOfG α g₁ * skewOfG α g₂ = skewOfG α (g₁ * g₂) :=
  skewGrp_ext fun h => by
    classical
    change (∑ u : G, (if u = g₁ then (1 : A) else 0) * α u (if u⁻¹ * h = g₂ then 1 else 0)) =
      if h = g₁ * g₂ then 1 else 0
    rw [Finset.sum_eq_single g₁ (fun u _ hne => by simp [hne])
      (fun hm => (hm (Finset.mem_univ g₁)).elim)]
    have hiff : g₁⁻¹ * h = g₂ ↔ h = g₁ * g₂ :=
      ⟨fun e => by rw [← e, mul_inv_cancel_left], fun e => by rw [e, inv_mul_cancel_left]⟩
    by_cases hh : h = g₁ * g₂
    · simp [hh]
    · have : g₁⁻¹ * h ≠ g₂ := mt hiff.mp hh
      simp [hh, this]

private lemma skewOfG_mul_ofA {A G : Type*} [Ring A] [Group G] [Fintype G]
    (α : G →* A →+* A) (g : G) (a : A) :
    skewOfG α g * skewOfA α a = skewOfA α (α g a) * skewOfG α g :=
  skewGrp_ext fun h => by
    classical
    change (∑ u : G, (if u = g then (1 : A) else 0) * α u (if u⁻¹ * h = 1 then a else 0)) =
      ∑ u : G, (if u = 1 then α g a else 0) * α u (if u⁻¹ * h = g then 1 else 0)
    rw [Finset.sum_eq_single g (fun u _ hne => by simp [hne])
        (fun hm => (hm (Finset.mem_univ _)).elim),
      Finset.sum_eq_single 1 (fun u _ hne => by simp [hne])
        (fun hm => (hm (Finset.mem_univ _)).elim)]
    have hiff : g⁻¹ * h = 1 ↔ h = g := inv_mul_eq_one.trans eq_comm
    by_cases hh : h = g
    · simp [hh]
    · simp [hh, mt hiff.mp hh]

private lemma skewOfA_mul_coeff {A G : Type*} [Ring A] [Group G] [Fintype G]
    (α : G →* A →+* A) (a : A) (x : SkewGrp α) (g : G) :
    (skewOfA α a * x).coeff g = a * x.coeff g := by
  classical
  change (∑ u : G, (if u = 1 then a else 0) * α u (x.coeff (u⁻¹ * g))) = a * x.coeff g
  rw [Finset.sum_eq_single 1 (fun u _ hne => by simp [hne])
    (fun hm => (hm (Finset.mem_univ _)).elim)]
  simp

private lemma skew_mul_ofA_coeff {A G : Type*} [Ring A] [Group G] [Fintype G]
    (α : G →* A →+* A) (x : SkewGrp α) (a : A) (g : G) :
    (x * skewOfA α a).coeff g = x.coeff g * α g a := by
  classical
  change (∑ u : G, x.coeff u * α u (if u⁻¹ * g = 1 then a else 0)) = x.coeff g * α g a
  rw [Finset.sum_eq_single g (fun u _ hne => by
    have : u⁻¹ * g ≠ 1 := fun he => hne (inv_mul_eq_one.mp he)
    simp [this]) (fun hm => (hm (Finset.mem_univ _)).elim)]
  simp

private lemma skew_mul_ofG_coeff {A G : Type*} [Ring A] [Group G] [Fintype G]
    (α : G →* A →+* A) (x : SkewGrp α) (h g : G) :
    (x * skewOfG α h).coeff g = x.coeff (g * h⁻¹) := by
  classical
  change (∑ u : G, x.coeff u * α u (if u⁻¹ * g = h then (1 : A) else 0)) = x.coeff (g * h⁻¹)
  rw [Finset.sum_eq_single (g * h⁻¹)]
  · simp
  · intro u _ hne
    have : u⁻¹ * g ≠ h := fun he => hne (by rw [← he]; group)
    simp [this]
  · exact fun hm => (hm (Finset.mem_univ _)).elim

private lemma skewOfG_mul_coeff {A G : Type*} [Ring A] [Group G] [Fintype G]
    (α : G →* A →+* A) (h : G) (x : SkewGrp α) (g : G) :
    (skewOfG α h * x).coeff g = α h (x.coeff (h⁻¹ * g)) := by
  classical
  change (∑ u : G, (if u = h then (1 : A) else 0) * α u (x.coeff (u⁻¹ * g))) = _
  rw [Finset.sum_eq_single h (fun u _ hne => by simp [hne])
    (fun hm => (hm (Finset.mem_univ _)).elim)]
  simp

private lemma skew_eq_sum {A G : Type*} [Ring A] [Group G] [Fintype G]
    (α : G →* A →+* A) (x : SkewGrp α) :
    x = ∑ g : G, skewOfA α (x.coeff g) * skewOfG α g :=
  skewGrp_ext fun h => by
    classical
    have hsum : ∀ (S : Finset G) (f : G → SkewGrp α),
        (∑ g ∈ S, f g).coeff h = ∑ g ∈ S, (f g).coeff h := fun S f => by
      induction S using Finset.induction_on with
      | empty => rfl
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg ((f a).coeff h + ·) ih
    rw [hsum]
    simp_rw [skewOfA_mul_coeff]
    change x.coeff h = ∑ g : G, x.coeff g * if h = g then 1 else 0
    simp

private lemma skew_sum_coeff {A G : Type*} [Ring A] [Group G] [Fintype G]
    (α : G →* A →+* A) {ι : Type*} (S : Finset ι) (f : ι → SkewGrp α) (g : G) :
    (∑ i ∈ S, f i).coeff g = ∑ i ∈ S, (f i).coeff g := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).coeff g + ·) ih

private lemma twoSidedIdeal_eq_top_of_one_mem {A : Type*} [Ring A] {I : TwoSidedIdeal A}
    (h1 : (1 : A) ∈ I) : I = ⊤ :=
  top_unique fun x _ => by simpa using I.mul_mem_left x 1 h1

private lemma twoSidedIdeal_eq_bot_of_forall {A : Type*} [Ring A] {I : TwoSidedIdeal A}
    (h : ∀ x ∈ I, x = 0) : I = ⊥ :=
  le_antisymm (fun x hx => by rw [h x hx]; exact (⊥ : TwoSidedIdeal A).zero_mem) bot_le

private lemma simple_twoSided_decompose {A : Type*} [Ring A] [IsSimpleRing A]
    {a : A} (ha : a ≠ 0) :
    ∃ (L : ℕ) (u v : Fin L → A), ∑ l : Fin L, u l * a * v l = 1 := by
  let P : Set A := {x | ∃ (L : ℕ) (u v : Fin L → A), ∑ l : Fin L, u l * a * v l = x}
  let I : TwoSidedIdeal A := TwoSidedIdeal.mk' P
    ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    (fun {x y} ⟨L₁, u₁, v₁, h₁⟩ ⟨L₂, u₂, v₂, h₂⟩ =>
      ⟨L₁ + L₂, Fin.addCases u₁ u₂, Fin.addCases v₁ v₂, by
        rw [Fin.sum_univ_add]; simp [h₁, h₂]⟩)
    (fun {x} ⟨L, u, v, h⟩ => ⟨L, fun l => -u l, v, by simp [← h]⟩)
    (fun r {x} ⟨L, u, v, h⟩ => ⟨L, fun l => r * u l, v, by
      simp [← h, Finset.mul_sum, mul_assoc]⟩)
    (fun {x} r ⟨L, u, v, h⟩ => ⟨L, u, fun l => v l * r, by
      simp [← h, Finset.sum_mul, mul_assoc]⟩)
  have haI : a ∈ I := by
    rw [TwoSidedIdeal.mem_mk']
    exact ⟨1, fun _ => 1, fun _ => 1, by simp⟩
  have hne : I ≠ ⊥ := fun h0 => ha (by simpa [h0] using haI)
  have htop : I = ⊤ := (IsSimpleRing.simple.eq_bot_or_eq_top I).resolve_left hne
  have h1 : (1 : A) ∈ I := htop.symm ▸ trivial
  rwa [TwoSidedIdeal.mem_mk'] at h1

private lemma skewGrp_isSimpleRing {A G : Type*} [Ring A] [IsSimpleRing A] [Group G] [Fintype G]
    (α : G →* A →+* A)
    (houter : ∀ g : G, g ≠ 1 → ¬∃ u : Aˣ, ∀ a : A, α g a = (u⁻¹ : Aˣ) * a * u) :
    IsSimpleRing (SkewGrp α) := by
  classical
  have h1c : (1 : SkewGrp α).coeff 1 = 1 := if_pos rfl
  have h0c : (0 : SkewGrp α).coeff 1 = 0 := rfl
  let _ : Nontrivial (SkewGrp α) :=
    ⟨⟨1, 0, fun h =>
      one_ne_zero (h1c.symm.trans ((congrArg (fun x => x.coeff 1) h).trans h0c))⟩⟩
  refine ⟨⟨fun I => Classical.or_iff_not_imp_left.mpr fun hne => ?_⟩⟩
  obtain ⟨x₀, hx₀, hx₀ne⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra h
    exact hne (twoSidedIdeal_eq_bot_of_forall fun x hx =>
      Classical.not_not.mp fun hxz => h ⟨x, hx, hxz⟩)
  let supp : SkewGrp α → Finset G := fun x => Finset.univ.filter fun g => x.coeff g ≠ 0
  have hind : ∀ (m : ℕ) (x : SkewGrp α), x ∈ I → x ≠ 0 → (supp x).card ≤ m → I = ⊤ := by
    intro m
    induction m with
    | zero =>
      intro x _ hxne hcard
      have hemp : supp x = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      refine (hxne (skewGrp_ext fun g => Classical.not_not.mp fun hg => ?_)).elim
      have : g ∈ supp x := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩
      simp [hemp] at this
    | succ m ih =>
      intro x hx hxne hcard
      by_cases hle : (supp x).card ≤ m
      · exact ih x hx hxne hle
      · have hex : ∃ g₀ : G, x.coeff g₀ ≠ 0 := by
          by_contra h
          exact hxne (skewGrp_ext fun g => Classical.not_not.mp fun hg => h ⟨g, hg⟩)
        obtain ⟨g₀, hg₀⟩ := hex
        let x₁ := x * skewOfG α g₀⁻¹
        have hx₁I : x₁ ∈ I := I.mul_mem_right _ _ hx
        have hx₁1 : x₁.coeff 1 ≠ 0 := by simpa [x₁, skew_mul_ofG_coeff] using hg₀
        have hcard₁ : (supp x₁).card = (supp x).card := by
          have : supp x₁ = (supp x).map ⟨fun g => g * g₀⁻¹, mul_left_injective g₀⁻¹⟩ := by
            ext g
            simp only [supp, x₁, skew_mul_ofG_coeff, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_map]
            exact ⟨fun h => ⟨g * g₀, by dsimp; simpa [mul_assoc] using h, by dsimp; group⟩,
              fun ⟨u, hu, he⟩ => by rw [← he]; dsimp; simpa using hu⟩
          rw [this, Finset.card_map]
        obtain ⟨L, u, v, huv⟩ := simple_twoSided_decompose hx₁1
        let y : SkewGrp α := ∑ l : Fin L, skewOfA α (u l) * x₁ * skewOfA α (v l)
        have hyI : y ∈ I := by
          have hmem : ∀ S : Finset (Fin L),
              (∑ l ∈ S, skewOfA α (u l) * x₁ * skewOfA α (v l)) ∈ I := fun S => by
            induction S using Finset.induction_on with
            | empty => exact I.zero_mem
            | @insert l S hl ihS =>
              rw [Finset.sum_insert hl]
              exact I.add_mem (I.mul_mem_right _ _ (I.mul_mem_left _ _ hx₁I)) ihS
          exact hmem Finset.univ
        have hyc : ∀ g : G, y.coeff g = ∑ l : Fin L, u l * x₁.coeff g * α g (v l) := fun g => by
          simp [y, skew_sum_coeff, skew_mul_ofA_coeff, skewOfA_mul_coeff, mul_assoc]
        have hy1 : y.coeff 1 = 1 := by simpa [hyc] using huv
        have hsub : supp y ⊆ supp x₁ := fun g hg => by
          have hgy := (Finset.mem_filter.mp hg).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun h0 => hgy ?_⟩
          simp [hyc, h0]
        by_cases hone : ∀ g : G, g ≠ 1 → y.coeff g = 0
        · have hyeq : y = 1 := skewGrp_ext fun g => by
            by_cases hg : g = 1
            · subst hg; exact hy1.trans h1c.symm
            · change y.coeff g = if g = 1 then 1 else 0
              simp [hg, hone g hg]
          exact twoSidedIdeal_eq_top_of_one_mem (hyeq ▸ hyI)
        · have hexg : ∃ g₁ : G, g₁ ≠ 1 ∧ y.coeff g₁ ≠ 0 := by
            by_contra h
            exact hone fun g hg => Classical.not_not.mp fun hne' => h ⟨g, hg, hne'⟩
          obtain ⟨g₁, hg₁ne, hg₁⟩ := hexg
          by_cases hcz : ∃ a : A, skewOfA α a * y - y * skewOfA α a ≠ 0
          · obtain ⟨a, hz0⟩ := hcz
            let z := skewOfA α a * y - y * skewOfA α a
            have hzI : z ∈ I := I.sub_mem (I.mul_mem_left _ _ hyI) (I.mul_mem_right _ _ hyI)
            have hzc : ∀ g : G, z.coeff g = a * y.coeff g - y.coeff g * α g a := fun g => by
              change (skewOfA α a * y).coeff g - (y * skewOfA α a).coeff g = _
              rw [skewOfA_mul_coeff, skew_mul_ofA_coeff]
            have hzsub : supp z ⊆ (supp y).erase 1 := fun g hg => by
              have hgz := (Finset.mem_filter.mp hg).2
              refine Finset.mem_erase.mpr ⟨fun hg1 => hgz (by simp [hzc, hg1, hy1]),
                Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun h0 => hgz (by simp [hzc, h0])⟩⟩
            have h1mem : (1 : G) ∈ supp y :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by rw [hy1]; exact one_ne_zero⟩
            have hzcard : (supp z).card ≤ m := by
              have h1 := Finset.card_le_card hzsub
              have h2 := Finset.card_erase_of_mem h1mem
              have h3 := Finset.card_le_card hsub
              omega
            exact ih z hzI hz0 hzcard
          have hcomm : ∀ a : A, a * y.coeff g₁ = y.coeff g₁ * α g₁ a := fun a => by
            have hz0 : skewOfA α a * y - y * skewOfA α a = 0 :=
              Classical.not_not.mp fun hne' => hcz ⟨a, hne'⟩
            have hc := congrArg (fun t => t.coeff g₁) hz0
            change (skewOfA α a * y).coeff g₁ - (y * skewOfA α a).coeff g₁ = 0 at hc
            rw [skewOfA_mul_coeff, skew_mul_ofA_coeff] at hc
            exact sub_eq_zero.mp hc
          exfalso
          let w := y.coeff g₁
          have hsurj : Function.Surjective (α g₁) := fun b =>
            ⟨α g₁⁻¹ b, by
              rw [← RingHom.comp_apply, ← RingHom.mul_def, ← map_mul α, mul_inv_cancel, map_one]
              rfl⟩
          let J : TwoSidedIdeal A := TwoSidedIdeal.mk' {t : A | ∃ r : A, t = r * w}
            ⟨0, by simp⟩
            (fun {x y} ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ => ⟨r₁ + r₂, by rw [h₁, h₂, add_mul]⟩)
            (fun {x} ⟨r, h⟩ => ⟨-r, by rw [h, neg_mul]⟩)
            (fun s {x} ⟨r, h⟩ => ⟨s * r, by rw [h, mul_assoc]⟩)
            (fun {x} s ⟨r, h⟩ => by
              obtain ⟨s', rfl⟩ := hsurj s
              exact ⟨r * s', by rw [h, mul_assoc, ← hcomm s', ← mul_assoc]⟩)
          have hwJ : w ∈ J := by rw [TwoSidedIdeal.mem_mk']; exact ⟨1, (one_mul w).symm⟩
          have hJtop : J = ⊤ := (IsSimpleRing.simple.eq_bot_or_eq_top J).resolve_left
            fun h0 => hg₁ (by simpa [h0] using hwJ)
          have h1J : (1 : A) ∈ J := hJtop.symm ▸ trivial
          rw [TwoSidedIdeal.mem_mk'] at h1J
          obtain ⟨u₀, hu₀⟩ := h1J
          have hwu₀ : w * u₀ = 1 := by
            obtain ⟨v₀, hv₀⟩ := hsurj u₀
            have h1 : w * u₀ = v₀ * w := by rw [← hv₀, ← hcomm v₀]
            have h2 : (w * u₀) * (w * u₀) = w * u₀ := by
              rw [mul_assoc, ← mul_assoc u₀ w u₀, ← hu₀, one_mul]
            let K : TwoSidedIdeal A := TwoSidedIdeal.mk' {t : A | ∃ r : A, t = w * r}
              ⟨0, by simp⟩
              (fun {x y} ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ => ⟨r₁ + r₂, by rw [h₁, h₂, mul_add]⟩)
              (fun {x} ⟨r, h⟩ => ⟨-r, by rw [h, mul_neg]⟩)
              (fun s {x} ⟨r, h⟩ => ⟨α g₁ s * r, by rw [h, ← mul_assoc, hcomm s, mul_assoc]⟩)
              (fun {x} s ⟨r, h⟩ => ⟨r * s, by rw [h, mul_assoc]⟩)
            have hwK : w ∈ K := by rw [TwoSidedIdeal.mem_mk']; exact ⟨1, (mul_one w).symm⟩
            have hKtop : K = ⊤ := (IsSimpleRing.simple.eq_bot_or_eq_top K).resolve_left
              fun h0 => hg₁ (by simpa [h0] using hwK)
            have h1K : (1 : A) ∈ K := hKtop.symm ▸ trivial
            rw [TwoSidedIdeal.mem_mk'] at h1K
            obtain ⟨z₀, hz₀⟩ := h1K
            have huz : u₀ = z₀ := by
              calc u₀ = u₀ * (w * z₀) := by rw [← hz₀, mul_one]
                _ = (u₀ * w) * z₀ := (mul_assoc _ _ _).symm
                _ = z₀ := by rw [← hu₀, one_mul]
            rw [huz, ← hz₀]
          let unitW : Aˣ := ⟨w, u₀, hwu₀, hu₀.symm⟩
          refine houter g₁ hg₁ne ⟨unitW, fun a => ?_⟩
          change α g₁ a = u₀ * a * w
          rw [mul_assoc, hcomm a, ← mul_assoc, ← hu₀, one_mul]
  exact hind (supp x₀).card x₀ hx₀ hx₀ne le_rfl

private def autAct {k : Type*} [CommRing k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) :
    G →* WeylAlgebra k n →+* WeylAlgebra k n where
  toFun g := g.1.toRingHom
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def skewAvg {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G] :
    SkewGrp (autAct G) :=
  ⟨fun _ => algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹⟩

private lemma skewAvg_mul_ofG {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G] (g : G) :
    skewAvg G * skewOfG (autAct G) g = skewAvg G :=
  skewGrp_ext fun h => by rw [skew_mul_ofG_coeff]; rfl

private lemma skewOfG_mul_skewAvg {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G] (g : G) :
    skewOfG (autAct G) g * skewAvg G = skewAvg G :=
  skewGrp_ext fun h => by
    rw [skewOfG_mul_coeff]
    exact g.1.commutes (Fintype.card G : k)⁻¹

private lemma skewAvg_idem {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (hcard : (Fintype.card G : k) ≠ 0) :
    skewAvg G * skewAvg G = skewAvg G :=
  skewGrp_ext fun g => by
    change (∑ h : G, algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹ *
        h.1 (algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹)) =
      algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹
    simp only [AlgEquiv.commutes, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    rw [← map_natCast (algebraMap k (WeylAlgebra k n)), ← map_mul, mul_inv_cancel₀ hcard,
      map_one, one_mul]

private lemma skewAvg_comm_inv {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (r : invariantSubalgebra k n G) :
    skewOfA (autAct G) r.1 * skewAvg G = skewAvg G * skewOfA (autAct G) r.1 :=
  skewGrp_ext fun g => by
    rw [skewOfA_mul_coeff, skew_mul_ofA_coeff]
    change r.1 * algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹ =
      algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹ * g.1 r.1
    rw [r.2 g.1 g.2, Algebra.commutes]

private noncomputable def skewToRightA {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (x : SkewGrp (autAct G)) : WeylAlgebra k n :=
  ∑ u : G, (u⁻¹ : G).1 (x.coeff u)

private lemma skewAvg_mul_eq_ofA {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (x : SkewGrp (autAct G)) :
    skewAvg G * x = skewAvg G * skewOfA (autAct G) (skewToRightA G x) :=
  skewGrp_ext fun g => by
    rw [skew_mul_ofA_coeff]
    change (∑ h : G, algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹ *
        h.1 (x.coeff (h⁻¹ * g))) =
      algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹ *
        g.1 (∑ u : G, (u⁻¹ : G).1 (x.coeff u))
    rw [map_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹ |>.trans (Equiv.inv G)) _ _ fun h => ?_
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, inv_inv]
    have hinv_eq : (g⁻¹ * h)⁻¹ = h⁻¹ * g := by group
    have hmul : g * (g⁻¹ * h) = h := mul_inv_cancel_left g h
    rw [hinv_eq]
    exact congrArg _ ((show (g * (g⁻¹ * h)).1 _ = g.1 ((g⁻¹ * h).1 _) from rfl).symm.trans
      (congrArg (fun z : G => z.1 _) hmul)).symm

private lemma skewToRightA_avg_ofA {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (hcard : (Fintype.card G : k) ≠ 0) (a : WeylAlgebra k n) :
    skewToRightA G (skewAvg G * skewOfA (autAct G) a) = a := by
  simp only [skewToRightA, skew_mul_ofA_coeff]
  change (∑ u : G, (u⁻¹ : G).1 (algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹ * u.1 a)) = a
  have hterm : ∀ u : G,
      (u⁻¹ : G).1 (algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹ * u.1 a) =
        algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹ * a := fun u => by
    rw [map_mul, AlgEquiv.commutes]
    exact congrArg _ (u.1.symm_apply_apply a)
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [← map_natCast (algebraMap k (WeylAlgebra k n)), ← map_mul, mul_inv_cancel₀ hcard,
    map_one, one_mul]

private noncomputable def weylReynolds {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (a : WeylAlgebra k n) : invariantSubalgebra k n G :=
  ⟨(Fintype.card G : k)⁻¹ • ∑ g : G, g.1 a, fun g hg => by
    let g' : G := ⟨g, hg⟩
    change g'.1 ((Fintype.card G : k)⁻¹ • ∑ u : G, u.1 a) = _
    rw [map_smul, map_sum]
    refine congrArg ((Fintype.card G : k)⁻¹ • ·) ?_
    refine Fintype.sum_equiv (Equiv.mulLeft g') _ _ fun u => rfl⟩

private lemma weylReynolds_inv {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (hcard : (Fintype.card G : k) ≠ 0) (r : invariantSubalgebra k n G) :
    weylReynolds G r.1 = r :=
  Subtype.ext <| by
    change (Fintype.card G : k)⁻¹ • ∑ g : G, g.1 r.1 = r.1
    have hfix : ∀ g : G, g.1 r.1 = r.1 := fun g => r.2 g.1 g.2
    simp only [hfix, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Algebra.smul_def,
      ← mul_assoc]
    rw [← map_natCast (algebraMap k (WeylAlgebra k n)), ← map_mul, inv_mul_cancel₀ hcard,
      map_one, one_mul]

private lemma skewAvg_ofA_skewAvg {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (hcard : (Fintype.card G : k) ≠ 0) (a : WeylAlgebra k n) :
    skewAvg G * skewOfA (autAct G) a * skewAvg G =
      skewAvg G * skewOfA (autAct G) (weylReynolds G a).1 :=
  skewGrp_ext fun g => by
    rw [skew_mul_ofA_coeff]
    change (∑ h : G, (skewAvg G * skewOfA (autAct G) a).coeff h *
        h.1 (algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹)) =
      algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹ * g.1 (weylReynolds G a).1
    rw [(weylReynolds G a).2 g.1 g.2]
    simp only [skew_mul_ofA_coeff, AlgEquiv.commutes]
    change (∑ h : G, (algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹ * h.1 a) *
        algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹) =
      algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹ *
        ((Fintype.card G : k)⁻¹ • ∑ h : G, h.1 a)
    have _ := hcard
    rw [Algebra.smul_def, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by
      rw [mul_assoc, Algebra.commutes (Fintype.card G : k)⁻¹ (h.1 a)]

private noncomputable def skewToInv {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (x : SkewGrp (autAct G)) : invariantSubalgebra k n G :=
  weylReynolds G (skewToRightA G x)

private lemma skewAvg_sandwich {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (hcard : (Fintype.card G : k) ≠ 0) (x : SkewGrp (autAct G)) :
    skewAvg G * x * skewAvg G = skewAvg G * skewOfA (autAct G) (skewToInv G x).1 := by
  rw [skewAvg_mul_eq_ofA G x, skewAvg_ofA_skewAvg G hcard, skewToInv]

private lemma skewToInv_add {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (x y : SkewGrp (autAct G)) :
    skewToInv G (x + y) = skewToInv G x + skewToInv G y :=
  Subtype.ext <| by
    change (Fintype.card G : k)⁻¹ • ∑ g : G, g.1 (∑ u : G, (u⁻¹ : G).1 (x.coeff u + y.coeff u)) =
      (Fintype.card G : k)⁻¹ • ∑ g : G, g.1 (∑ u : G, (u⁻¹ : G).1 (x.coeff u)) +
      (Fintype.card G : k)⁻¹ • ∑ g : G, g.1 (∑ u : G, (u⁻¹ : G).1 (y.coeff u))
    simp [map_add, Finset.sum_add_distrib, smul_add]

private lemma skewToInv_ofA_inv {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (hcard : (Fintype.card G : k) ≠ 0) (r : invariantSubalgebra k n G) :
    skewToInv G (skewAvg G * skewOfA (autAct G) r.1) = r := by
  rw [skewToInv, skewToRightA_avg_ofA G hcard, weylReynolds_inv G hcard]

private lemma skewToInv_inv_mul {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (r : invariantSubalgebra k n G) (x : SkewGrp (autAct G)) :
    skewToInv G (skewOfA (autAct G) r.1 * x) = r * skewToInv G x :=
  Subtype.ext <| by
    have htr : skewToRightA G (skewOfA (autAct G) r.1 * x) = r.1 * skewToRightA G x := by
      simp only [skewToRightA, skewOfA_mul_coeff, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by rw [r.2 (u⁻¹ : G).1 (u⁻¹ : G).2]
    change (weylReynolds G (skewToRightA G (skewOfA (autAct G) r.1 * x))).1 =
      r.1 * (weylReynolds G (skewToRightA G x)).1
    rw [htr]
    change (Fintype.card G : k)⁻¹ • ∑ g : G, g.1 (r.1 * skewToRightA G x) =
      r.1 * ((Fintype.card G : k)⁻¹ • ∑ g : G, g.1 (skewToRightA G x))
    simp only [map_mul, fun g : G => r.2 g.1 g.2, ← Finset.mul_sum, mul_smul_comm]

private lemma skewToInv_mul_avg_mul {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (hcard : (Fintype.card G : k) ≠ 0) (x y : SkewGrp (autAct G)) :
    skewToInv G (x * skewAvg G * y) = skewToInv G x * skewToInv G y := by
  have h : skewAvg G * (x * skewAvg G * y) * skewAvg G =
      skewAvg G * skewOfA (autAct G) ((skewToInv G x * skewToInv G y).1) := by
    calc skewAvg G * (x * skewAvg G * y) * skewAvg G
        = (skewAvg G * x * skewAvg G) * (skewAvg G * y * skewAvg G) := by
          have h1 : skewAvg G * (skewAvg G * y * skewAvg G) = skewAvg G * y * skewAvg G := by
            rw [← mul_assoc, ← mul_assoc, skewAvg_idem G hcard]
          rw [mul_assoc (skewAvg G * x) (skewAvg G), h1]; simp only [mul_assoc]
      _ = (skewAvg G * skewOfA (autAct G) (skewToInv G x).1) *
            (skewAvg G * skewOfA (autAct G) (skewToInv G y).1) := by
          rw [skewAvg_sandwich G hcard x, skewAvg_sandwich G hcard y]
      _ = skewAvg G * skewOfA (autAct G) ((skewToInv G x * skewToInv G y).1) := by
          rw [mul_assoc, ← mul_assoc (skewOfA (autAct G) (skewToInv G x).1),
            skewAvg_comm_inv G (skewToInv G x), ← mul_assoc, ← mul_assoc, skewAvg_idem G hcard,
            mul_assoc, ← map_mul]
          rfl
  rw [skewAvg_sandwich G hcard] at h
  exact Subtype.ext <| by
    have := congrArg (skewToRightA G) h
    rwa [skewToRightA_avg_ofA G hcard, skewToRightA_avg_ofA G hcard] at this

private def HasFullTraceIdeal (k : Type*) [Field k] (n : ℕ)
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G] : Prop :=
  (Fintype.card G : k) ≠ 0 ∧
    ∃ (L : ℕ) (u v : Fin L → SkewGrp (autAct G)),
      ∑ l : Fin L, u l * skewAvg G * v l = 1

private lemma hasFullTraceIdeal_charZero (k : Type*) [Field k] [CharZero k] (n : ℕ)
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G] :
    HasFullTraceIdeal k n G ∧ IsSimpleRing (SkewGrp (autAct G)) := by
  let _ : IsDomain (WeylAlgebra k n) := weyl_isDomain k n
  let _ : IsSimpleRing (WeylAlgebra k n) := weyl_isSimpleRing k n
  have hcard : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have houter : ∀ g : G, g ≠ 1 →
      ¬∃ u : (WeylAlgebra k n)ˣ, ∀ a, autAct G g a = (u⁻¹ : (WeylAlgebra k n)ˣ) * a * u := by
    rintro g hg ⟨u, hu⟩
    obtain ⟨r, hr⟩ := weyl_unit_mem_base u
    have hinv : ((u⁻¹ : (WeylAlgebra k n)ˣ) : WeylAlgebra k n) =
        algebraMap k (WeylAlgebra k n) ((r⁻¹ : kˣ) : k) := by
      have : (u : WeylAlgebra k n) * algebraMap k (WeylAlgebra k n) ((r⁻¹ : kˣ) : k) = 1 := by
        rw [hr, ← map_mul, Units.mul_inv, map_one]
      calc ((u⁻¹ : (WeylAlgebra k n)ˣ) : WeylAlgebra k n)
          = (u⁻¹ : (WeylAlgebra k n)ˣ) *
              ((u : WeylAlgebra k n) * algebraMap k (WeylAlgebra k n) ((r⁻¹ : kˣ) : k)) := by
            rw [this, mul_one]
        _ = algebraMap k (WeylAlgebra k n) ((r⁻¹ : kˣ) : k) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
    refine hg (Subtype.ext (AlgEquiv.ext fun a => ?_))
    have := hu a
    rw [hr, hinv, Algebra.commutes _ a, mul_assoc, ← map_mul, Units.inv_mul, map_one,
      mul_one] at this
    exact this
  have hsimp : IsSimpleRing (SkewGrp (autAct G)) := skewGrp_isSimpleRing (autAct G) houter
  have havg_ne : skewAvg G ≠ 0 := fun h0 => by
    have := congrArg (fun x => x.coeff 1) h0
    exact inv_ne_zero hcard (algebraMap_weyl_injective k n (this.trans (map_zero _).symm))
  exact ⟨⟨hcard, simple_twoSided_decompose havg_ne⟩, hsimp⟩

private lemma invariant_isSimpleRing {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (hcard : (Fintype.card G : k) ≠ 0)
    (hsimp : IsSimpleRing (SkewGrp (autAct G))) :
    IsSimpleRing (invariantSubalgebra k n G) := by
  let _ : IsDomain (WeylAlgebra k n) := weyl_isDomain k n
  refine ⟨⟨fun J => Classical.or_iff_not_imp_left.mpr fun hne => ?_⟩⟩
  obtain ⟨r, hrJ, hrne⟩ : ∃ r ∈ J, r ≠ 0 := by
    by_contra h
    exact hne (twoSidedIdeal_eq_bot_of_forall fun x hx =>
      Classical.not_not.mp fun hxz => h ⟨x, hx, hxz⟩)
  let x := skewAvg G * skewOfA (autAct G) r.1 * skewAvg G
  have hxne : x ≠ 0 := fun h0 => hrne (Subtype.ext <| by
    have h1 : x = skewAvg G * skewOfA (autAct G) r.1 := by
      dsimp only [x]
      rw [← skewAvg_comm_inv G r, mul_assoc, skewAvg_idem G hcard, skewAvg_comm_inv G r]
    rw [h1] at h0
    have := congrArg (skewToRightA G) h0
    rw [skewToRightA_avg_ofA G hcard] at this
    have h0r : skewToRightA G 0 = 0 := Finset.sum_eq_zero fun u _ => map_zero (u⁻¹ : G).1
    exact this.trans h0r)
  obtain ⟨L, p, q, hpq⟩ := simple_twoSided_decompose hxne
  have h1 : (∑ l : Fin L, skewToInv G (p l) * r * skewToInv G (q l)) = 1 := by
    have hterm : ∀ l : Fin L,
        skewToInv G (p l * x * q l) = skewToInv G (p l) * r * skewToInv G (q l) := fun l => by
      have hassoc : p l * x * q l =
          (p l * skewAvg G * skewOfA (autAct G) r.1) * skewAvg G * q l := by
        simp [x, mul_assoc]
      rw [hassoc, skewToInv_mul_avg_mul G hcard, skewToInv_mul_avg_mul G hcard]
      have hr : skewToInv G (skewOfA (autAct G) r.1) = r := by
        have := skewToInv_ofA_inv G hcard r
        have htr : skewToRightA G (skewOfA (autAct G) r.1) = r.1 := by
          classical
          simp only [skewToRightA]
          rw [Finset.sum_eq_single 1
            (fun u _ hu => by
              have hc0 : (skewOfA (autAct G) r.1).coeff u = 0 := if_neg hu
              rw [hc0, map_zero])
            (fun hm => (hm (Finset.mem_univ 1)).elim)]
          have hc1 : (skewOfA (autAct G) r.1).coeff 1 = r.1 := if_pos rfl
          rw [hc1, inv_one]; rfl
        rw [skewToInv, htr, weylReynolds_inv G hcard]
      rw [hr]
    have hsum : ∀ S : Finset (Fin L),
        skewToInv G (∑ l ∈ S, p l * x * q l) =
          ∑ l ∈ S, skewToInv G (p l * x * q l) := fun S => by
      classical
      induction S using Finset.induction_on with
      | empty =>
        exact Subtype.ext (by
          change (Fintype.card G : k)⁻¹ • ∑ g : G, g.1 (∑ u : G, (u⁻¹ : G).1 0) = 0; simp)
      | @insert l S hl ih =>
        rw [Finset.sum_insert hl, skewToInv_add, ih, Finset.sum_insert hl]
    simp_rw [← hterm]
    rw [← hsum, hpq]
    have htr1 : skewToRightA G 1 = 1 := by
      classical
      simp only [skewToRightA]
      rw [Finset.sum_eq_single 1 (fun u _ hu => by
        have : (1 : SkewGrp (autAct G)).coeff u = 0 := if_neg hu; rw [this, map_zero])
        (fun hm => (hm (Finset.mem_univ 1)).elim)]
      have : (1 : SkewGrp (autAct G)).coeff 1 = 1 := if_pos rfl
      rw [this, inv_one]; rfl
    rw [skewToInv, htr1]; exact weylReynolds_inv G hcard 1
  refine twoSidedIdeal_eq_top_of_one_mem (h1 ▸ ?_)
  have hmem : ∀ S : Finset (Fin L),
      (∑ l ∈ S, skewToInv G (p l) * r * skewToInv G (q l)) ∈ J := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => exact J.zero_mem
    | @insert l S hl ih =>
      rw [Finset.sum_insert hl]
      exact J.add_mem (J.mul_mem_right _ _ (J.mul_mem_left _ _ hrJ)) ih
  exact hmem Finset.univ

private lemma trace_dual_basis {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (htr : HasFullTraceIdeal k n G) :
    ∃ (L : ℕ) (a : Fin L → WeylAlgebra k n)
      (φ : Fin L → WeylAlgebra k n →ₗ[invariantSubalgebra k n G] invariantSubalgebra k n G),
      ∀ w : WeylAlgebra k n, ∑ l : Fin L, (φ l w) • a l = w := by
  obtain ⟨hcard, L, u, v, huv⟩ := htr
  let a : Fin L → WeylAlgebra k n := fun l => skewToRightA G (v l)
  let φ : Fin L → WeylAlgebra k n →ₗ[invariantSubalgebra k n G] invariantSubalgebra k n G :=
    fun l =>
      { toFun := fun w => skewToInv G (skewOfA (autAct G) w * u l)
        map_add' := fun w₁ w₂ => by rw [map_add, add_mul, skewToInv_add]
        map_smul' := fun r w => by
          change skewToInv G (skewOfA (autAct G) (r.1 * w) * u l) =
            r * skewToInv G (skewOfA (autAct G) w * u l)
          rw [map_mul, mul_assoc, skewToInv_inv_mul] }
  refine ⟨L, a, φ, fun w => ?_⟩
  have hstep : skewAvg G * skewOfA (autAct G) (∑ l : Fin L, (φ l w).1 * a l) =
      skewAvg G * skewOfA (autAct G) w := by
    rw [map_sum, Finset.mul_sum]
    have hterm : ∀ l : Fin L,
        skewAvg G * skewOfA (autAct G) ((φ l w).1 * a l) =
          skewAvg G * skewOfA (autAct G) w * (u l * skewAvg G * v l) := fun l => by
      calc skewAvg G * skewOfA (autAct G) ((φ l w).1 * a l)
          = (skewAvg G * skewOfA (autAct G) (φ l w).1) * skewOfA (autAct G) (a l) := by
            rw [map_mul, mul_assoc]
        _ = (skewAvg G * (skewOfA (autAct G) w * u l) * skewAvg G) *
              skewOfA (autAct G) (a l) := by
            dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]; rw [← skewAvg_sandwich G hcard]
        _ = (skewAvg G * (skewOfA (autAct G) w * u l)) *
              (skewAvg G * skewOfA (autAct G) (skewToRightA G (v l))) := by
            simp [a, mul_assoc]
        _ = skewAvg G * skewOfA (autAct G) w * (u l * skewAvg G * v l) := by
            rw [← skewAvg_mul_eq_ofA G (v l)]; simp [mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum, huv, mul_one]
  have := congrArg (skewToRightA G) hstep
  rw [skewToRightA_avg_ofA G hcard, skewToRightA_avg_ofA G hcard] at this
  exact this

private lemma invariant_finite_and_projective {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (htr : HasFullTraceIdeal k n G) :
    Module.Finite (invariantSubalgebra k n G) (WeylAlgebra k n) ∧
      Module.Projective (invariantSubalgebra k n G) (WeylAlgebra k n) := by
  obtain ⟨L, a, φ, hdual⟩ := trace_dual_basis G htr
  let R := invariantSubalgebra k n G
  let p : (Fin L → R) →ₗ[R] WeylAlgebra k n :=
    { toFun := fun f => ∑ l : Fin L, f l • a l
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by simp [Finset.smul_sum, mul_smul] }
  let s : WeylAlgebra k n →ₗ[R] (Fin L → R) :=
    { toFun := fun w l => φ l w
      map_add' := fun w₁ w₂ => funext fun l => map_add (φ l) w₁ w₂
      map_smul' := fun r w => funext fun l => map_smul (φ l) r w }
  have hps : p.comp s = LinearMap.id := LinearMap.ext hdual
  have hsurj : Function.Surjective p := fun w => ⟨s w, hdual w⟩
  exact ⟨Module.Finite.of_surjective p hsurj, Module.Projective.of_split s p hps⟩

private lemma morita_matrix_lift {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (htr : HasFullTraceIdeal k n G) {r s t : ℕ}
    (Φ : ((Fin r → WeylAlgebra k n) × (Fin s → invariantSubalgebra k n G))
      ≃ₗ[invariantSubalgebra k n G] (Fin t → invariantSubalgebra k n G)) :
    ∃ (P₁ : Fin r → Fin t → SkewGrp (autAct G))
      (P₂ : Fin s → Fin t → SkewGrp (autAct G))
      (Q₁ : Fin t → Fin r → SkewGrp (autAct G))
      (Q₂ : Fin t → Fin s → SkewGrp (autAct G)),
      (∀ i j, P₁ i j * skewAvg G = P₁ i j) ∧
      (∀ i j, skewAvg G * P₂ i j = P₂ i j ∧ P₂ i j * skewAvg G = P₂ i j) ∧
      (∀ j i, skewAvg G * Q₁ j i = Q₁ j i) ∧
      (∀ j i, skewAvg G * Q₂ j i = Q₂ j i ∧ Q₂ j i * skewAvg G = Q₂ j i) ∧
      (∀ i i', (∑ j : Fin t, P₁ i j * Q₁ j i') = if i = i' then 1 else 0) ∧
      (∀ i i', (∑ j : Fin t, P₁ i j * Q₂ j i') = 0) ∧
      (∀ i i', (∑ j : Fin t, P₂ i j * Q₁ j i') = 0) ∧
      (∀ i i', (∑ j : Fin t, P₂ i j * Q₂ j i') = if i = i' then skewAvg G else 0) ∧
      (∀ j j', (∑ i : Fin r, Q₁ j i * P₁ i j') + (∑ i : Fin s, Q₂ j i * P₂ i j') =
        if j = j' then skewAvg G else 0) := by
  classical
  obtain ⟨hcard, L, u, v, huv⟩ := htr
  let R := invariantSubalgebra k n G
  let B := SkewGrp (autAct G)
  let e : B := skewAvg G
  let a : Fin L → WeylAlgebra k n := fun l => skewToRightA G (v l)
  let f₁ : Fin r → Fin t → WeylAlgebra k n →ₗ[R] R := fun i j =>
    { toFun := fun w => Φ (Pi.single i w, 0) j
      map_add' := fun w₁ w₂ => by
        have : (Pi.single (M := fun _ => WeylAlgebra k n) i (w₁ + w₂), (0 : Fin s → R)) =
            (Pi.single i w₁, 0) + (Pi.single i w₂, 0) := by simp [Pi.single_add]
        rw [this, map_add, Pi.add_apply]
      map_smul' := fun c w => by
        have : (Pi.single (M := fun _ => WeylAlgebra k n) i (c • w), (0 : Fin s → R)) =
            c • (Pi.single i w, 0) := by simp [Pi.single_smul]
        rw [this, map_smul, Pi.smul_apply]; rfl }
  let f₂ : Fin s → Fin t → R := fun i j => Φ (0, Pi.single i 1) j
  let g₁ : Fin t → Fin r → WeylAlgebra k n := fun j i => (Φ.symm (Pi.single j 1)).1 i
  let g₂ : Fin t → Fin s → R := fun j i => (Φ.symm (Pi.single j 1)).2 i
  let P₁ : Fin r → Fin t → B := fun i j =>
    ∑ l : Fin L, u l * e * skewOfA (autAct G) (f₁ i j (a l)).1 * e
  let P₂ : Fin s → Fin t → B := fun i j => e * skewOfA (autAct G) (f₂ i j).1 * e
  let Q₁ : Fin t → Fin r → B := fun j i => e * skewOfA (autAct G) (g₁ j i)
  let Q₂ : Fin t → Fin s → B := fun j i => e * skewOfA (autAct G) (g₂ j i).1 * e
  have he2 : e * e = e := skewAvg_idem G hcard
  have hinv_e : ∀ c : R, e * skewOfA (autAct G) c.1 * e = e * skewOfA (autAct G) c.1 := fun c => by
    dsimp only [e]; rw [← skewAvg_comm_inv G c, mul_assoc, he2, skewAvg_comm_inv G c]
  have hevalP₁ : ∀ (i : Fin r) (j : Fin t) (w : WeylAlgebra k n),
      e * skewOfA (autAct G) w * P₁ i j = e * skewOfA (autAct G) (f₁ i j w).1 := by
    intro i j w
    have hdual : ∑ l : Fin L, skewToInv G (skewOfA (autAct G) w * u l) • a l = w := by
      have hs : e * skewOfA (autAct G)
          (∑ l : Fin L, (skewToInv G (skewOfA (autAct G) w * u l)).1 * a l) =
          e * skewOfA (autAct G) w := by
        rw [map_sum, Finset.mul_sum]
        have ht : ∀ l : Fin L,
            e * skewOfA (autAct G) ((skewToInv G (skewOfA (autAct G) w * u l)).1 * a l) =
              e * skewOfA (autAct G) w * (u l * e * v l) := fun l => by
          rw [map_mul, ← mul_assoc, ← skewAvg_sandwich G hcard, mul_assoc _ e,
            ← skewAvg_mul_eq_ofA G (v l)]
          simp only [e, mul_assoc]
        simp_rw [ht]; rw [← Finset.mul_sum, huv, mul_one]
      have := congrArg (skewToRightA G) hs
      rwa [skewToRightA_avg_ofA G hcard, skewToRightA_avg_ofA G hcard] at this
    dsimp [P₁]
    rw [Finset.mul_sum]
    have ht : ∀ l : Fin L,
        e * skewOfA (autAct G) w * (u l * e * skewOfA (autAct G) (f₁ i j (a l)).1 * e) =
          e * skewOfA (autAct G)
            (f₁ i j (skewToInv G (skewOfA (autAct G) w * u l) • a l)).1 := fun l => by
      let r₀ : R := skewToInv G (skewOfA (autAct G) w * u l)
      let r₁ : R := f₁ i j (a l)
      have hsm : (f₁ i j (r₀ • a l)).1 = (r₀ * r₁).1 :=
        congrArg Subtype.val (map_smul (f₁ i j) r₀ _)
      have hs : e * (skewOfA (autAct G) w * u l) * e = e * skewOfA (autAct G) r₀.1 :=
        skewAvg_sandwich G hcard (skewOfA (autAct G) w * u l)
      calc e * skewOfA (autAct G) w * (u l * e * skewOfA (autAct G) r₁.1 * e)
          = (e * (skewOfA (autAct G) w * u l) * e) * (skewOfA (autAct G) r₁.1 * e) := by
              simp only [mul_assoc]
        _ = e * (skewOfA (autAct G) r₀.1 * skewOfA (autAct G) r₁.1) * e := by
              rw [hs]; simp only [mul_assoc]
        _ = e * skewOfA (autAct G) (r₀ * r₁).1 * e := by rw [← map_mul]; rfl
        _ = e * skewOfA (autAct G) (r₀ * r₁).1 := hinv_e (r₀ * r₁)
        _ = e * skewOfA (autAct G) (f₁ i j (r₀ • a l)).1 := by rw [hsm]
    simp_rw [ht, ← Finset.mul_sum, ← map_sum]
    have hsc : (∑ l : Fin L, (f₁ i j (skewToInv G (skewOfA (autAct G) w * u l) • a l)).1) =
        (f₁ i j (∑ l : Fin L, skewToInv G (skewOfA (autAct G) w * u l) • a l)).1 := by
      rw [map_sum]; exact (map_sum R.subtype _ _).symm
    rw [hsc, hdual]
  have hΦsymm_f₁ : ∀ (i : Fin r) (w : WeylAlgebra k n),
      Φ.symm (fun j => f₁ i j w) = (Pi.single i w, 0) := fun i w => Φ.symm_apply_apply _
  have hsum_f₁ : ∀ (i : Fin r) (w : WeylAlgebra k n),
      (∑ j : Fin t, (f₁ i j w) • Φ.symm (Pi.single j 1)) = (Pi.single i w, 0) := fun i w => by
    have h1 : (∑ j : Fin t, f₁ i j w • Pi.single j (1 : R)) = fun j => f₁ i j w := by
      ext j; simp [Pi.single_apply]
    have h2 := (congrArg Φ.symm h1).trans (hΦsymm_f₁ i w)
    rw [map_sum] at h2; simp_rw [map_smul] at h2; exact h2
  have hsum_f₂ : ∀ i : Fin s,
      (∑ j : Fin t, f₂ i j • Φ.symm (Pi.single j 1)) = (0, Pi.single i 1) := fun i => by
    have : (∑ j : Fin t, f₂ i j • Pi.single j (1 : R)) = Φ (0, Pi.single i 1) := by
      ext j; simp [f₂, Pi.single_apply]
    simpa only [map_sum, map_smul] using (congrArg Φ.symm this).trans (Φ.symm_apply_apply _)
  have hmul_ee : ∀ x y : B, x * e * (e * y) = x * e * y := fun x y => by
    rw [mul_assoc x e, ← mul_assoc e e, he2, mul_assoc]
  refine ⟨P₁, P₂, Q₁, Q₂,
    fun i j => by dsimp only [P₁, e] at he2 ⊢; simp only [Finset.sum_mul, mul_assoc, he2],
    fun i j => ⟨by dsimp only [P₂, e] at he2 ⊢; simp only [← mul_assoc, he2],
                by dsimp only [P₂, e] at he2 ⊢; simp only [mul_assoc, he2]⟩,
    fun j i => by dsimp only [Q₁, e] at he2 ⊢; simp only [← mul_assoc, he2],
    fun j i => ⟨by dsimp only [Q₂, e] at he2 ⊢; simp only [← mul_assoc, he2],
                by dsimp only [Q₂, e] at he2 ⊢; simp only [mul_assoc, he2]⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i i'
    simp only [P₁, Q₁, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hl : ∀ l : Fin L,
        (∑ j : Fin t, u l * e * skewOfA (autAct G) (f₁ i j (a l)).1 * e *
          (e * skewOfA (autAct G) (g₁ j i'))) =
          u l * e * skewOfA (autAct G) (if i = i' then a l else 0) := fun l => by
      have h1 : ∀ j : Fin t,
          u l * e * skewOfA (autAct G) (f₁ i j (a l)).1 * e *
            (e * skewOfA (autAct G) (g₁ j i')) =
            u l * e * skewOfA (autAct G) ((f₁ i j (a l)).1 * g₁ j i') := fun j => by
        rw [hmul_ee, show u l * e * skewOfA (autAct G) (f₁ i j (a l)).1 * e =
            u l * (e * skewOfA (autAct G) (f₁ i j (a l)).1 * e) from by simp only [mul_assoc],
          hinv_e, map_mul]; simp only [mul_assoc]
      simp_rw [h1, ← Finset.mul_sum, ← map_sum]
      have hc : (∑ j : Fin t, (f₁ i j (a l)).1 * g₁ j i') = if i = i' then a l else 0 := by
        have h2 := congrFun (congrArg Prod.fst (hsum_f₁ i (a l))) i'
        simp only [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, eq_comm (a := i')] at h2
        exact h2
      rw [hc]
    simp_rw [hl]
    by_cases hii : i = i'
    · simp only [hii, ↓reduceIte]
      have hv : ∀ l : Fin L, u l * e * skewOfA (autAct G) (a l) = u l * e * v l := fun l => by
        rw [mul_assoc, ← skewAvg_mul_eq_ofA G (v l), ← mul_assoc]
      simp_rw [hv]; exact huv
    · simp [hii]
  · intro i i'
    simp only [P₁, Q₂, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h1 : ∀ j : Fin t,
        u l * e * skewOfA (autAct G) (f₁ i j (a l)).1 * e *
          (e * skewOfA (autAct G) (g₂ j i').1 * e) =
          u l * e * skewOfA (autAct G) ((f₁ i j (a l) * g₂ j i').1) * e := fun j => by
      have hq : e * skewOfA (autAct G) (g₂ j i').1 * e =
          e * (skewOfA (autAct G) (g₂ j i').1 * e) := mul_assoc _ _ _
      rw [hq, hmul_ee, show u l * e * skewOfA (autAct G) (f₁ i j (a l)).1 * e =
          u l * (e * skewOfA (autAct G) (f₁ i j (a l)).1 * e) from by simp only [mul_assoc],
        hinv_e]
      have hm : skewOfA (autAct G) ((f₁ i j (a l) * g₂ j i').1) =
          skewOfA (autAct G) (f₁ i j (a l)).1 * skewOfA (autAct G) (g₂ j i').1 :=
        map_mul (skewOfA (autAct G)) _ _
      rw [hm]; simp only [mul_assoc]
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum]
    have hc : (∑ j : Fin t, (f₁ i j (a l) * g₂ j i').1) = 0 := by
      have h2 := congrArg Subtype.val (congrFun (congrArg Prod.snd (hsum_f₁ i (a l))) i')
      simp only [Prod.snd_sum, Finset.sum_apply, Pi.zero_apply,
        AddSubmonoidClass.coe_finsetSum] at h2
      exact h2
    rw [hc, map_zero, mul_zero, zero_mul]
  · intro i i'
    have h1 : ∀ j : Fin t, P₂ i j * Q₁ j i' =
        e * skewOfA (autAct G) ((f₂ i j).1 * g₁ j i') := fun j => by
      dsimp only [P₂, Q₁]; rw [hmul_ee, hinv_e, mul_assoc, ← map_mul]
    simp_rw [h1, ← Finset.mul_sum, ← map_sum]
    have hc : (∑ j : Fin t, (f₂ i j).1 * g₁ j i') = 0 := by
      have h2 := congrFun (congrArg Prod.fst (hsum_f₂ i)) i'
      simp only [Prod.fst_sum, Finset.sum_apply, Pi.zero_apply] at h2
      exact h2
    rw [hc, map_zero, mul_zero]
  · have hinv_mul : ∀ c d : R, (e * skewOfA (autAct G) c.1 * e) *
        (e * skewOfA (autAct G) d.1 * e) = e * skewOfA (autAct G) (c * d).1 := fun c d => by
      rw [hinv_e c, hinv_e d, mul_assoc, ← mul_assoc (skewOfA (autAct G) c.1),
        show skewOfA (autAct G) c.1 * e = e * skewOfA (autAct G) c.1 from skewAvg_comm_inv G c,
        ← mul_assoc, ← mul_assoc, he2, mul_assoc, ← map_mul]; rfl
    intro i i'
    have h1 : ∀ j : Fin t, P₂ i j * Q₂ j i' =
        e * skewOfA (autAct G) ((f₂ i j * g₂ j i').1) := fun j => hinv_mul (f₂ i j) (g₂ j i')
    simp_rw [h1, ← Finset.mul_sum, ← map_sum]
    have hc : (∑ j : Fin t, (f₂ i j * g₂ j i').1) = if i = i' then 1 else 0 := by
      have h2 := congrArg Subtype.val (congrFun (congrArg Prod.snd (hsum_f₂ i)) i')
      simp only [Prod.snd_sum, Finset.sum_apply, AddSubmonoidClass.coe_finsetSum,
        Pi.single_apply] at h2
      refine h2.trans ?_
      by_cases hii : i = i'
      · subst hii; simp
      · rw [if_neg (Ne.symm hii), if_neg hii]; rfl
    rw [hc]; split_ifs <;> simp [e]
  · intro j j'
    have h1 : ∀ i : Fin r, Q₁ j i * P₁ i j' =
        e * skewOfA (autAct G) (f₁ i j' (g₁ j i)).1 := fun i => hevalP₁ i j' (g₁ j i)
    have h2 : ∀ i : Fin s, Q₂ j i * P₂ i j' =
        e * skewOfA (autAct G) ((g₂ j i * f₂ i j').1) := fun i => by
      rw [show Q₂ j i = _ from hinv_e (g₂ j i), show P₂ i j' = _ from hinv_e (f₂ i j'),
        mul_assoc, ← mul_assoc (skewOfA (autAct G) (g₂ j i).1),
        show skewOfA (autAct G) (g₂ j i).1 * e = e * skewOfA (autAct G) (g₂ j i).1 from
          skewAvg_comm_inv G (g₂ j i),
        ← mul_assoc, ← mul_assoc, he2, mul_assoc, ← map_mul]; rfl
    simp_rw [h1, h2, ← Finset.mul_sum, ← mul_add, ← map_sum, ← map_add]
    have hdecomp : Φ.symm (Pi.single j 1) =
        (∑ i : Fin r, (Pi.single i (g₁ j i), (0 : Fin s → R))) +
          ∑ i : Fin s, g₂ j i • ((0 : Fin r → WeylAlgebra k n), Pi.single i (1 : R)) := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · simp [Prod.fst_sum, g₁, Pi.single_apply]
      · simp [Prod.snd_sum, g₂, Pi.single_apply]
    have hc : (∑ i : Fin r, f₁ i j' (g₁ j i)) + (∑ i : Fin s, g₂ j i * f₂ i j') =
        if j = j' then 1 else 0 := by
      have happ := congrFun (Φ.apply_symm_apply (Pi.single j 1)) j'
      conv_lhs at happ => rw [hdecomp]
      simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, eq_comm (a := j')] at happ
      exact happ
    have hcv : (∑ i : Fin r, (f₁ i j' (g₁ j i)).1) +
        (∑ i : Fin s, (g₂ j i * f₂ i j').1) = if j = j' then 1 else 0 := by
      have h := congrArg Subtype.val hc
      rw [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum,
        AddSubmonoidClass.coe_finsetSum] at h
      rw [h]; split_ifs <;> rfl
    rw [hcv]; split_ifs <;> simp [e]

private def cycAct {A : Type*} [Ring A] (p : ℕ) [Fact p.Prime]
    (g : A →+* A) (hgp : g ^ p = 1) :
    Multiplicative (ZMod p) →* A →+* A where
  toFun j := g ^ (Multiplicative.toAdd j).val
  map_one' := by simp [ZMod.val_zero]
  map_mul' j₁ j₂ := by
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    change g ^ (Multiplicative.toAdd j₁ + Multiplicative.toAdd j₂).val =
      g ^ (Multiplicative.toAdd j₁).val * g ^ (Multiplicative.toAdd j₂).val
    rw [← pow_add, ZMod.val_add]
    have hdiv := Nat.div_add_mod
      ((Multiplicative.toAdd j₁).val + (Multiplicative.toAdd j₂).val) p
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hgp, one_pow, one_mul]

private noncomputable def cycAvg {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (p : ℕ) [Fact p.Prime] (pinv : R) (g : A →+* A) (hgp : g ^ p = 1) :
    SkewGrp (cycAct p g hgp) :=
  ⟨fun _ => algebraMap R A pinv⟩

private lemma cycAvg_idem {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (p : ℕ) [Fact p.Prime] (pinv : R) (hpinv : (p : R) * pinv = 1)
    (g : A →+* A) (hgp : g ^ p = 1)
    (hcomm : ∀ r : R, g (algebraMap R A r) = algebraMap R A r) :
    cycAvg p pinv g hgp * cycAvg p pinv g hgp = cycAvg p pinv g hgp := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hpow : ∀ m : ℕ, (g ^ m) (algebraMap R A pinv) = algebraMap R A pinv := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, hcomm]
  refine skewGrp_ext fun j => ?_
  change (∑ u : Multiplicative (ZMod p), algebraMap R A pinv *
      (g ^ (Multiplicative.toAdd u).val) (algebraMap R A pinv)) = algebraMap R A pinv
  simp only [hpow, Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card,
    nsmul_eq_mul]
  rw [← mul_assoc, ← map_natCast (algebraMap R A), ← map_mul, hpinv, map_one, one_mul]

private noncomputable def diagBlock {B : Type*} [Ring B] (r' s : ℕ) (e : B) :
    Matrix (Fin r' ⊕ Fin s) (Fin r' ⊕ Fin s) B :=
  Matrix.diagonal fun idx => Sum.casesOn idx (fun _ => 1) (fun _ => e)

private noncomputable def diagPure {B : Type*} [Ring B] (t : ℕ) (e : B) :
    Matrix (Fin t) (Fin t) B :=
  Matrix.diagonal fun _ => e

private structure CycSplitData {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (p : ℕ) [Fact p.Prime] (pinv : R) (g : A →+* A) (hgp : g ^ p = 1)
    (r' s t : ℕ) where
  U : Matrix (Fin r' ⊕ Fin s) (Fin t) (SkewGrp (cycAct p g hgp))
  V : Matrix (Fin t) (Fin r' ⊕ Fin s) (SkewGrp (cycAct p g hgp))
  uv : U * V = diagBlock r' s (cycAvg p pinv g hgp)
  vu : V * U = diagPure t (cycAvg p pinv g hgp)
  du : diagBlock r' s (cycAvg p pinv g hgp) * U = U
  ud : U * diagPure t (cycAvg p pinv g hgp) = U
  dv : diagPure t (cycAvg p pinv g hgp) * V = V
  vd : V * diagBlock r' s (cycAvg p pinv g hgp) = V

private lemma cycSplitData_map {R S : Type*} [CommRing R] [CommRing S]
    {A B : Type*} [Ring A] [Ring B] [Algebra R A] [Algebra S B]
    (φ : R →+* S) (ψ : A →+* B)
    (halg : ∀ r : R, ψ (algebraMap R A r) = algebraMap S B (φ r))
    (p : ℕ) [Fact p.Prime] (pinv : R)
    (gA : A →+* A) (hgA : gA ^ p = 1)
    (gB : B →+* B) (hgB : gB ^ p = 1)
    (hint : ∀ a : A, ψ (gA a) = gB (ψ a))
    {r' s t : ℕ} (D : CycSplitData p pinv gA hgA r' s t) :
    Nonempty (CycSplitData p (φ pinv) gB hgB r' s t) := by
  have hint_pow : ∀ (m : ℕ) (a : A), ψ ((gA ^ m) a) = (gB ^ m) (ψ a) := fun m => by
    induction m with
    | zero => intro a; rfl
    | succ m ih =>
      intro a; rw [pow_succ', pow_succ', RingHom.coe_mul, RingHom.coe_mul,
        Function.comp_apply, Function.comp_apply,
        hint, ih]
  let Φ : SkewGrp (cycAct p gA hgA) →+* SkewGrp (cycAct p gB hgB) :=
    { toFun := fun x => ⟨fun j => ψ (x.coeff j)⟩
      map_zero' := skewGrp_ext fun _ => map_zero ψ
      map_one' := skewGrp_ext fun j => by
        classical
        by_cases hj : j = 1
        · have h1 : (1 : SkewGrp (cycAct p gA hgA)).coeff j = 1 := if_pos hj
          have h2 : (1 : SkewGrp (cycAct p gB hgB)).coeff j = 1 := if_pos hj
          dsimp; rw [h1, h2, map_one]
        · have h1 : (1 : SkewGrp (cycAct p gA hgA)).coeff j = 0 := if_neg hj
          have h2 : (1 : SkewGrp (cycAct p gB hgB)).coeff j = 0 := if_neg hj
          dsimp; rw [h1, h2, map_zero]
      map_add' := fun x y => skewGrp_ext fun _ => map_add ψ _ _
      map_mul' := fun x y => skewGrp_ext fun j => by
        change ψ (∑ u, x.coeff u * (gA ^ (Multiplicative.toAdd u).val) (y.coeff (u⁻¹ * j))) =
          ∑ u, ψ (x.coeff u) * (gB ^ (Multiplicative.toAdd u).val) (ψ (y.coeff (u⁻¹ * j)))
        simp only [map_sum, map_mul, hint_pow] }
  have hΦe : Φ (cycAvg p pinv gA hgA) = cycAvg p (φ pinv) gB hgB :=
    skewGrp_ext fun _ => halg pinv
  have hΦd1 : (diagBlock r' s (cycAvg p pinv gA hgA)).map Φ =
      diagBlock r' s (cycAvg p (φ pinv) gB hgB) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [diagBlock, Matrix.diagonal_apply, hΦe, apply_ite Φ]
  have hΦd2 : (diagPure t (cycAvg p pinv gA hgA)).map Φ =
      diagPure t (cycAvg p (φ pinv) gB hgB) := by
    ext i j
    simp [diagPure, Matrix.diagonal_apply, hΦe, apply_ite Φ]
  refine ⟨{
    U := D.U.map Φ
    V := D.V.map Φ
    uv := by rw [← Matrix.map_mul, D.uv, hΦd1]
    vu := by rw [← Matrix.map_mul, D.vu, hΦd2]
    du := by rw [← hΦd1, ← Matrix.map_mul, D.du]
    ud := by rw [← hΦd2, ← Matrix.map_mul, D.ud]
    dv := by rw [← hΦd2, ← Matrix.map_mul, D.dv]
    vd := by rw [← hΦd1, ← Matrix.map_mul, D.vd] }⟩

private lemma exists_prime_order_elem {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    ∃ (p : ℕ) (_ : Fact p.Prime) (g : G), orderOf g = p := by
  let _ : Fintype G := Fintype.ofFinite G
  have hgt : 1 < Fintype.card G := Fintype.one_lt_card
  let p := Nat.minFac (Fintype.card G)
  have hp : p.Prime := Nat.minFac_prime hgt.ne'
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p (Nat.minFac_dvd _)
  exact ⟨p, ⟨hp⟩, g, hg⟩

private lemma restrict_to_cyclic_prime {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G] [Nontrivial G]
    (htr : HasFullTraceIdeal k n G) {r s t : ℕ} (hr : 1 ≤ r)
    (Φ : ((Fin r → WeylAlgebra k n) × (Fin s → invariantSubalgebra k n G))
      ≃ₗ[invariantSubalgebra k n G] (Fin t → invariantSubalgebra k n G)) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (g : WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)
      (_ : g ∈ G) (hgp : g.toRingHom ^ p = 1) (r' : ℕ),
      (p : k) ≠ 0 ∧ 1 ≤ r' ∧
      Nonempty (CycSplitData p (p : k)⁻¹ g.toRingHom hgp r' s t) := by
  classical
  have hcard : (Fintype.card G : k) ≠ 0 := htr.1
  obtain ⟨p, hp, g₀, hord⟩ := exists_prime_order_elem (G := G)
  let _ : Fact p.Prime := hp
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  have hg₀p : g₀ ^ p = 1 := hord ▸ pow_orderOf_eq_one g₀
  have hgp : g₀.1.toRingHom ^ p = 1 := by
    have : g₀.1.toRingHom ^ p = (autAct G g₀) ^ p := rfl
    rw [this, ← map_pow, hg₀p, map_one]
  let H : Subgroup G := Subgroup.zpowers g₀
  have hcardH : Fintype.card H = p := by
    rw [Fintype.card_zpowers, hord]
  let q : ℕ := Fintype.card (G ⧸ H)
  have hcardG : Fintype.card G = q * p := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    simp only [Nat.card_eq_fintype_card] at this
    rwa [hcardH] at this
  have hpk : (p : k) ≠ 0 := fun h0 => hcard (by rw [hcardG, Nat.cast_mul, h0, mul_zero])
  have hqk : (q : k) ≠ 0 := fun h0 => hcard (by rw [hcardG, Nat.cast_mul, h0, zero_mul])
  have hqpos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => hqk (by simp [h0])
  let eQ : Fin q ≃ (G ⧸ H) := (Fintype.equivFin (G ⧸ H)).symm
  have hrep : ∀ ν : Fin q, ∃ τ : G, (τ : G ⧸ H) = eQ ν := fun ν => QuotientGroup.mk_surjective _
  choose τ hτ using hrep
  have hcoset : ∀ x : G, ∃! pair : Fin q × Multiplicative (ZMod p),
      τ pair.1 * g₀ ^ (Multiplicative.toAdd pair.2).val = x := by
    intro x
    let ν : Fin q := eQ.symm (x : G ⧸ H)
    have hmem : (τ ν)⁻¹ * x ∈ H := QuotientGroup.eq.mp (by simp [ν, hτ])
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    let j : Multiplicative (ZMod p) := Multiplicative.ofAdd (m : ZMod p)
    have hpow_eq : g₀ ^ (Multiplicative.toAdd j).val = g₀ ^ m := by
      change g₀ ^ ((m : ZMod p).val : ℤ) = g₀ ^ m
      have hmod : (((m : ZMod p).val : ℤ) : ZMod p) = (m : ZMod p) := by simp
      obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hmod
      have heq : m = ((m : ZMod p).val : ℤ) + p * c := by linarith
      conv_rhs => rw [heq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hg₀p, one_zpow,
        mul_one]
      rfl
    have hj_eq : τ ν * g₀ ^ (Multiplicative.toAdd j).val = x := by
      rw [hpow_eq, hm, mul_inv_cancel_left]
    refine ⟨(ν, j), hj_eq, ?_⟩
    rintro ⟨ν', j'⟩ heq
    dsimp only at heq
    have hqeq : eQ ν' = (x : G ⧸ H) := by
      rw [← hτ ν', ← heq, QuotientGroup.eq, inv_mul_cancel_left]
      exact Subgroup.pow_mem H (Subgroup.mem_zpowers g₀) _
    have hν : ν' = ν := eQ.injective (hqeq.trans (eQ.apply_symm_apply _).symm)
    subst hν
    have hpeq : g₀ ^ (Multiplicative.toAdd j').val = g₀ ^ (Multiplicative.toAdd j).val :=
      mul_left_cancel (heq.trans hj_eq.symm)
    have hj : Multiplicative.toAdd j' = Multiplicative.toAdd j := by
      have h1 := ZMod.val_lt (Multiplicative.toAdd j')
      have h2 := ZMod.val_lt (Multiplicative.toAdd j)
      rcases le_total (Multiplicative.toAdd j).val (Multiplicative.toAdd j').val with hle | hle
      · have hp1 : g₀ ^ ((Multiplicative.toAdd j').val - (Multiplicative.toAdd j).val) = 1 :=
          mul_right_cancel (b := g₀ ^ (Multiplicative.toAdd j).val)
            (by rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hpeq])
        have hd := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hp1
        have h0 : (Multiplicative.toAdd j').val - (Multiplicative.toAdd j).val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hd (by omega)
        exact ZMod.val_injective p (by omega)
      · have hp1 : g₀ ^ ((Multiplicative.toAdd j).val - (Multiplicative.toAdd j').val) = 1 :=
          mul_right_cancel (b := g₀ ^ (Multiplicative.toAdd j').val)
            (by rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hpeq.symm])
        have hd := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hp1
        have h0 : (Multiplicative.toAdd j).val - (Multiplicative.toAdd j').val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hd (by omega)
        exact ZMod.val_injective p (by omega)
    exact Prod.ext rfl (Multiplicative.toAdd.injective hj)
  let B := SkewGrp (autAct G)
  let BH := SkewGrp (cycAct p g₀.1.toRingHom hgp)
  let res : B →+* Matrix (Fin q) (Fin q) BH :=
    { toFun := fun x ν μ =>
        ⟨fun j => ((τ ν)⁻¹ : G).1 (x.coeff (τ ν * g₀ ^ (Multiplicative.toAdd j).val * (τ μ)⁻¹))⟩
      map_zero' := by ext ν μ; exact skewGrp_ext fun j => by change ((τ ν)⁻¹ : G).1 0 = 0; simp
      map_one' := by
        ext ν μ
        refine skewGrp_ext fun j => ?_
        have h1B : ∀ g : G, (1 : B).coeff g = if g = 1 then 1 else 0 :=
          skew_one_coeff (autAct G)
        have h1BH : (1 : BH).coeff j = if j = 1 then 1 else 0 :=
          skew_one_coeff (cycAct p g₀.1.toRingHom hgp) j
        dsimp only [Matrix.one_apply]
        rw [h1B]
        have hiff : τ ν * g₀ ^ (Multiplicative.toAdd j).val * (τ μ)⁻¹ = 1 ↔
            ν = μ ∧ j = 1 := by
          rw [mul_inv_eq_one]
          refine ⟨fun he => ?_, fun ⟨h1, h2⟩ => ?_⟩
          · obtain ⟨_, _, huniq⟩ := hcoset (τ μ)
            have h1 := huniq (ν, j) he
            have h2 := huniq (μ, (1 : Multiplicative (ZMod p)))
              (by dsimp only; rw [toAdd_one, ZMod.val_zero, pow_zero, mul_one])
            have hu := h1.trans h2.symm
            exact ⟨congrArg Prod.fst hu, congrArg Prod.snd hu⟩
          · subst h1; subst h2; rw [toAdd_one, ZMod.val_zero, pow_zero, mul_one]
        by_cases hνμ : ν = μ <;> by_cases hj : j = 1
        · subst hνμ; subst hj
          rw [if_pos (hiff.mpr ⟨rfl, rfl⟩), if_pos rfl, map_one, h1BH, if_pos rfl]
        · subst hνμ; rw [if_neg (fun h => hj (hiff.mp h).2), if_pos rfl, map_zero, h1BH,
            if_neg hj]
        · have h0 : (0 : BH).coeff j = 0 := rfl
          rw [if_neg (fun h => hνμ (hiff.mp h).1), if_neg hνμ, map_zero, h0]
        · have h0 : (0 : BH).coeff j = 0 := rfl
          rw [if_neg (fun h => hνμ (hiff.mp h).1), if_neg hνμ, map_zero, h0]
      map_add' := fun x y => by
        ext ν μ; exact skewGrp_ext fun j => map_add ((τ ν)⁻¹ : G).1 _ _
      map_mul' := fun x y => by
        ext ν μ
        refine skewGrp_ext fun j => ?_
        let φ : Fin q × Multiplicative (ZMod p) → G := fun pair =>
          τ ν * g₀ ^ (Multiplicative.toAdd pair.2).val * (τ pair.1)⁻¹
        have hφ_bij : Function.Bijective φ := by
          have hmul_pow : ∀ u v : Multiplicative (ZMod p),
              g₀ ^ (Multiplicative.toAdd u).val * g₀ ^ (Multiplicative.toAdd v).val =
                g₀ ^ (Multiplicative.toAdd (u * v)).val := fun u v => by
            rw [← pow_add, ← Nat.div_add_mod
              ((Multiplicative.toAdd u).val + (Multiplicative.toAdd v).val) p,
              pow_add, pow_mul, hg₀p, one_pow, one_mul, ← ZMod.val_add, ← toAdd_mul]
          have hinv_pow : ∀ u : Multiplicative (ZMod p),
              (g₀ ^ (Multiplicative.toAdd u).val)⁻¹ =
                g₀ ^ (Multiplicative.toAdd u⁻¹).val := fun u =>
            mul_left_cancel (a := g₀ ^ (Multiplicative.toAdd u).val) (by
              rw [mul_inv_cancel, hmul_pow, mul_inv_cancel]; simp [ZMod.val_zero])
          refine ⟨fun p₁ p₂ he => ?_, fun h => ?_⟩
          · have he' : τ p₂.1 * g₀ ^ (Multiplicative.toAdd p₂.2⁻¹).val =
                τ p₁.1 * g₀ ^ (Multiplicative.toAdd p₁.2⁻¹).val := by
              have h1 : g₀ ^ (Multiplicative.toAdd p₁.2).val * (τ p₁.1)⁻¹ =
                  g₀ ^ (Multiplicative.toAdd p₂.2).val * (τ p₂.1)⁻¹ :=
                mul_left_cancel (a := τ ν) (by
                  dsimp only [φ] at he; simpa only [mul_assoc] using he)
              have h2 := congrArg Inv.inv h1
              simp only [mul_inv_rev, inv_inv, hinv_pow] at h2
              exact h2.symm
            have huniq : ∀ (a b : Fin q × Multiplicative (ZMod p)),
                τ a.1 * g₀ ^ (Multiplicative.toAdd a.2).val =
                  τ b.1 * g₀ ^ (Multiplicative.toAdd b.2).val → a = b := fun a b hab =>
              (hcoset _).unique hab rfl
            have hu := huniq (p₂.1, p₂.2⁻¹) (p₁.1, p₁.2⁻¹) he'
            exact Prod.ext (congrArg Prod.fst hu).symm
              (inv_injective (congrArg Prod.snd hu).symm)
          · obtain ⟨⟨ρ, v⟩, hρv, _⟩ := hcoset (h⁻¹ * τ ν)
            refine ⟨(ρ, v⁻¹), ?_⟩
            have hvv : g₀ ^ (Multiplicative.toAdd v).val *
                g₀ ^ (Multiplicative.toAdd v⁻¹).val = 1 := by
              rw [← hinv_pow, mul_inv_cancel]
            dsimp [φ]
            have h1 : τ ν = h * τ ρ * g₀ ^ (Multiplicative.toAdd v).val := by
              have := congrArg (h * ·) hρv
              simpa [mul_assoc] using this.symm
            rw [toAdd_inv] at hvv
            rw [h1, mul_assoc (h * τ ρ), hvv, mul_one, mul_assoc, mul_inv_cancel, mul_one]
        let bij : Fin q × Multiplicative (ZMod p) ≃ G := Equiv.ofBijective φ hφ_bij
        change ((τ ν)⁻¹ : G).1 (∑ h : G, x.coeff h *
            h.1 (y.coeff (h⁻¹ * (τ ν * g₀ ^ (Multiplicative.toAdd j).val * (τ μ)⁻¹)))) =
          (∑ ρ : Fin q,
            (⟨fun u => ((τ ν)⁻¹ : G).1
              (x.coeff (τ ν * g₀ ^ (Multiplicative.toAdd u).val * (τ ρ)⁻¹))⟩ : BH) *
            ⟨fun v => ((τ ρ)⁻¹ : G).1
              (y.coeff (τ ρ * g₀ ^ (Multiplicative.toAdd v).val * (τ μ)⁻¹))⟩).coeff j
        rw [skew_sum_coeff, map_sum, ← bij.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun u _ => ?_
        have hpow_g : g₀ ^ (Multiplicative.toAdd u).val *
            g₀ ^ (Multiplicative.toAdd (u⁻¹ * j)).val =
            g₀ ^ (Multiplicative.toAdd j).val := by
          rw [← pow_add, ← Nat.div_add_mod
            ((Multiplicative.toAdd u).val + (Multiplicative.toAdd (u⁻¹ * j)).val) p,
            pow_add, pow_mul, hg₀p, one_pow, one_mul, ← ZMod.val_add, ← toAdd_mul,
            mul_inv_cancel_left]
        have harg : (φ (ρ, u))⁻¹ * (τ ν * g₀ ^ (Multiplicative.toAdd j).val * (τ μ)⁻¹) =
            τ ρ * g₀ ^ (Multiplicative.toAdd (u⁻¹ * j)).val * (τ μ)⁻¹ := by
          dsimp only [φ]
          rw [← hpow_g]
          simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
        have hact : ∀ w : WeylAlgebra k n,
            ((τ ν)⁻¹ : G).1 ((φ (ρ, u)).1 w) =
              (g₀.1.toRingHom ^ (Multiplicative.toAdd u).val) (((τ ρ)⁻¹ : G).1 w) := fun w => by
          have hgpow : (g₀.1.toRingHom ^ (Multiplicative.toAdd u).val) (((τ ρ)⁻¹ : G).1 w) =
              (g₀ ^ (Multiplicative.toAdd u).val * (τ ρ)⁻¹).1 w := by
            have : g₀.1.toRingHom ^ (Multiplicative.toAdd u).val =
                (autAct G g₀) ^ (Multiplicative.toAdd u).val := rfl
            rw [this, ← map_pow]
            rfl
          rw [hgpow]
          change ((τ ν)⁻¹ * φ (ρ, u)).1 w = _
          exact congrArg (fun z : G => z.1 w) (by dsimp [φ]; group)
        change ((τ ν)⁻¹ : G).1 (x.coeff (φ (ρ, u)) * (φ (ρ, u)).1
          (y.coeff ((φ (ρ, u))⁻¹ * (τ ν * g₀ ^ (Multiplicative.toAdd j).val * (τ μ)⁻¹)))) = _
        rw [map_mul, harg, hact]; rfl }
  let eH : BH := cycAvg p (p : k)⁻¹ g₀.1.toRingHom hgp
  have heH2 : eH * eH = eH := cycAvg_idem p (p : k)⁻¹ (mul_inv_cancel₀ hpk)
    g₀.1.toRingHom hgp (fun c => g₀.1.commutes c)
  let qinvB : BH := skewOfA (cycAct p g₀.1.toRingHom hgp)
    (algebraMap k (WeylAlgebra k n) (q : k)⁻¹)
  have hres_e : ∀ ν μ : Fin q, res (skewAvg G) ν μ = qinvB * eH := fun ν μ =>
    skewGrp_ext fun j => by
      rw [skewOfA_mul_coeff]
      change ((τ ν)⁻¹ : G).1 (algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹) =
        algebraMap k (WeylAlgebra k n) (q : k)⁻¹ * algebraMap k (WeylAlgebra k n) (p : k)⁻¹
      rw [AlgEquiv.commutes, ← map_mul, hcardG, Nat.cast_mul, mul_inv]
  have hqinv_eH : qinvB * eH = eH * qinvB := skewGrp_ext fun j => by
    rw [skewOfA_mul_coeff, skew_mul_ofA_coeff]
    have hpow : ∀ m : ℕ, (g₀.1.toRingHom ^ m) (algebraMap k (WeylAlgebra k n) (q : k)⁻¹) =
        algebraMap k (WeylAlgebra k n) (q : k)⁻¹ := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih]
        exact g₀.1.commutes (q : k)⁻¹
    change _ = _ * (g₀.1.toRingHom ^ (Multiplicative.toAdd j).val) _
    rw [hpow, Algebra.commutes]
  obtain ⟨res, hres_e⟩ : ∃ res : B →+* Matrix (Fin q) (Fin q) BH,
      ∀ ν μ : Fin q, res (skewAvg G) ν μ = qinvB * eH := ⟨res, hres_e⟩
  have heH_def : cycAvg p (p : k)⁻¹ g₀.1.toRingHom hgp = eH := rfl
  have hqq : (q : BH) * qinvB = 1 := by
    change (q : BH) * skewOfA _ (algebraMap k _ (q : k)⁻¹) = 1
    rw [← map_natCast (skewOfA (cycAct p g₀.1.toRingHom hgp)), ← map_mul,
      ← map_natCast (algebraMap k (WeylAlgebra k n)), ← map_mul, mul_inv_cancel₀ hqk,
      map_one, map_one]
  have hq_res_e : (q : BH) * (eH * res (skewAvg G) 0 0 * eH) = eH := by
    rw [hres_e, ← mul_assoc eH qinvB eH, ← hqinv_eH, mul_assoc qinvB eH eH, heH2,
      mul_assoc qinvB eH eH, heH2, ← mul_assoc, hqq, one_mul]
  have hres_left : ∀ (x : B), skewAvg G * x = x →
      ∀ ν₁ ν₂ μ : Fin q, res x ν₁ μ = res x ν₂ μ := fun x hx ν₁ ν₂ μ => by
    rw [← hx, map_mul]; simp only [Matrix.mul_apply, hres_e]
  have hres_right : ∀ (x : B), x * skewAvg G = x →
      ∀ ν μ₁ μ₂ : Fin q, res x ν μ₁ = res x ν μ₂ * eH := fun x hx ν μ₁ μ₂ => by
    have hm : ∀ μ : Fin q, res x ν μ = (∑ ρ : Fin q, res x ν ρ) * (qinvB * eH) := fun μ => by
      conv_lhs => rw [← hx]
      rw [map_mul, Matrix.mul_apply]; simp only [hres_e, ← Finset.sum_mul]
    rw [hm μ₁, hm μ₂, mul_assoc, mul_assoc, heH2]
  have hmul_xy : ∀ (x y : B) (ν μ : Fin q), x * skewAvg G = x → skewAvg G * y = y →
      (res x ν 0 * eH) * ((q : BH) * (eH * res y 0 μ)) = res (x * y) ν μ := by
    intro x y ν μ hxr hyl
    rw [map_mul, Matrix.mul_apply]
    have ht : ∀ ρ : Fin q, res x ν ρ * res y ρ μ = res x ν 0 * eH * res y 0 μ := fun ρ => by
      rw [hres_left y hyl ρ 0 μ, hres_right x hxr ν ρ 0]
    simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc (res x ν 0 * eH) (q : BH), ← (Nat.cast_commute q (res x ν 0 * eH)).eq,
      mul_assoc (q : BH), mul_assoc (res x ν 0), ← mul_assoc eH eH, heH2,
      ← mul_assoc (res x ν 0)]
  obtain ⟨P₁, P₂, Q₁, Q₂, hP₁e, hP₂e, hQ₁e, hQ₂e, h11, h12, h21, h22, hqp_id⟩ :=
    morita_matrix_lift G htr Φ
  let eqv : Fin (r * q) ≃ Fin r × Fin q := finProdFinEquiv.symm
  let U : Matrix (Fin (r * q) ⊕ Fin s) (Fin t) BH := fun idx j =>
    Sum.casesOn idx
      (fun a => res (P₁ (eqv a).1 j) (eqv a).2 0 * eH)
      (fun i => (q : BH) * (eH * res (P₂ i j) 0 0 * eH))
  let V : Matrix (Fin t) (Fin (r * q) ⊕ Fin s) BH := fun j idx =>
    Sum.casesOn idx
      (fun a => (q : BH) * (eH * res (Q₁ j (eqv a).1) 0 (eqv a).2))
      (fun i => (q : BH) * (eH * res (Q₂ j i) 0 0 * eH))
  refine ⟨p, hp, g₀.1, g₀.2, hgp, r * q, hpk, Nat.mul_le_mul hr hqpos, ⟨{
    U := U
    V := V
    uv := by
      ext idx₁ idx₂
      rw [Matrix.mul_apply]; dsimp only [diagBlock]; rw [Matrix.diagonal_apply]
      rcases idx₁ with a₁ | i₁ <;> rcases idx₂ with a₂ | i₂
      · dsimp only [U, V]
        simp_rw [hmul_xy _ _ _ _ (hP₁e _ _) (hQ₁e _ _), ← Matrix.sum_apply, ← map_sum, h11]
        by_cases hfst : (eqv a₁).1 = (eqv a₂).1
        · rw [if_pos hfst, map_one, Matrix.one_apply]
          by_cases hsnd : (eqv a₁).2 = (eqv a₂).2
          · rw [if_pos hsnd, if_pos (congrArg Sum.inl (eqv.injective (Prod.ext hfst hsnd)))]
          · rw [if_neg hsnd, if_neg (fun h =>
              hsnd (congrArg (fun x => (eqv x).2) (Sum.inl.inj h)))]
        · rw [if_neg hfst, map_zero, Matrix.zero_apply,
            if_neg (show Sum.inl a₁ ≠ Sum.inl a₂ from
              fun h => hfst (congrArg (fun x => (eqv x).1) (Sum.inl.inj h)))]
      · dsimp only [U, V]; rw [if_neg (by simp)]
        have ht : ∀ j : Fin t,
            res (P₁ (eqv a₁).1 j) (eqv a₁).2 0 * eH *
              ((q : BH) * (eH * res (Q₂ j i₂) 0 0 * eH)) =
              res (P₁ (eqv a₁).1 j * Q₂ j i₂) (eqv a₁).2 0 * eH := fun j => by
          simpa [mul_assoc] using congrArg (· * eH)
            (hmul_xy _ _ (eqv a₁).2 0 (hP₁e _ _) (hQ₂e j i₂).1)
        simp_rw [ht, ← Finset.sum_mul, ← Matrix.sum_apply, ← map_sum, h12, map_zero,
          Matrix.zero_apply, zero_mul]
      · dsimp only [U, V]; rw [if_neg (by simp)]
        have ht : ∀ j : Fin t,
            (q : BH) * (eH * res (P₂ i₁ j) 0 0 * eH) *
              ((q : BH) * (eH * res (Q₁ j (eqv a₂).1) 0 (eqv a₂).2)) =
              (q : BH) * (eH * res (P₂ i₁ j * Q₁ j (eqv a₂).1) 0 (eqv a₂).2) := fun j => by
          simpa [mul_assoc] using congrArg (fun z => (q : BH) * (eH * z))
            (hmul_xy _ _ 0 (eqv a₂).2 (hP₂e i₁ j).2 (hQ₁e j _))
        have hpull :
            (∑ j : Fin t, (q : BH) * (eH * res (P₂ i₁ j * Q₁ j (eqv a₂).1) 0 (eqv a₂).2)) =
            (q : BH) * (eH * ∑ j : Fin t, res (P₂ i₁ j * Q₁ j (eqv a₂).1) 0 (eqv a₂).2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
        simp_rw [ht]; rw [hpull, ← Matrix.sum_apply, ← map_sum, h21, map_zero, Matrix.zero_apply,
          mul_zero, mul_zero]
      · dsimp only [U, V]
        have ht : ∀ j : Fin t,
            (q : BH) * (eH * res (P₂ i₁ j) 0 0 * eH) *
              ((q : BH) * (eH * res (Q₂ j i₂) 0 0 * eH)) =
              (q : BH) * (eH * res (P₂ i₁ j * Q₂ j i₂) 0 0 * eH) := fun j => by
          simpa [mul_assoc] using congrArg (fun z => (q : BH) * (eH * z * eH))
            (hmul_xy _ _ 0 0 (hP₂e i₁ j).2 (hQ₂e j i₂).1)
        have hpull : (∑ j : Fin t, (q : BH) * (eH * res (P₂ i₁ j * Q₂ j i₂) 0 0 * eH)) =
            (q : BH) * (eH * (∑ j : Fin t, res (P₂ i₁ j * Q₂ j i₂) 0 0) * eH) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        simp_rw [ht]; rw [hpull, ← Matrix.sum_apply, ← map_sum, h22]
        by_cases hii : i₁ = i₂
        · subst hii; rw [if_pos rfl, if_pos rfl, hq_res_e, heH_def]
        · rw [if_neg hii, if_neg (fun h => hii (Sum.inr.inj h)), map_zero, Matrix.zero_apply,
            mul_zero, zero_mul, mul_zero]
    vu := by
      ext j j'
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      dsimp only [U, V, diagPure]; rw [Matrix.diagonal_apply]
      have hfst_sum : (∑ a : Fin (r * q),
          (q : BH) * (eH * res (Q₁ j (eqv a).1) 0 (eqv a).2) *
            (res (P₁ (eqv a).1 j') (eqv a).2 0 * eH)) =
          (q : BH) * (eH * (∑ i : Fin r, res (Q₁ j i * P₁ i j') 0 0) * eH) := by
        rw [← eqv.symm.sum_comp]
        simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
        have hterm : ∀ (i : Fin r) (ν : Fin q),
            (q : BH) * (eH * res (Q₁ j i) 0 ν) * (res (P₁ i j') ν 0 * eH) =
              (q : BH) * (eH * ((res (Q₁ j i) 0 ν * res (P₁ i j') ν 0) * eH)) := fun _ _ => by
          simp only [mul_assoc]
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
        exact congrArg ((q : BH) * ·) (congrArg (eH * ·) (congrArg (· * eH)
          (Finset.sum_congr rfl fun i _ => by rw [map_mul, Matrix.mul_apply])))
      have hsnd_sum : (∑ i : Fin s,
          (q : BH) * (eH * res (Q₂ j i) 0 0 * eH) *
            ((q : BH) * (eH * res (P₂ i j') 0 0 * eH))) =
          (q : BH) * (eH * (∑ i : Fin s, res (Q₂ j i * P₂ i j') 0 0) * eH) := by
        have ht : ∀ i : Fin s,
            (q : BH) * (eH * res (Q₂ j i) 0 0 * eH) *
              ((q : BH) * (eH * res (P₂ i j') 0 0 * eH)) =
              (q : BH) * (eH * res (Q₂ j i * P₂ i j') 0 0 * eH) := fun i => by
          simpa [mul_assoc] using congrArg (fun z => (q : BH) * (eH * z * eH))
            (hmul_xy _ _ 0 0 (hQ₂e j i).2 (hP₂e i j').1)
        simp_rw [ht, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfst_sum, hsnd_sum]
      have hcomb : (q : BH) * (eH * (∑ i : Fin r, res (Q₁ j i * P₁ i j') 0 0) * eH) +
          (q : BH) * (eH * (∑ i : Fin s, res (Q₂ j i * P₂ i j') 0 0) * eH) =
          (q : BH) * (eH * res ((∑ i : Fin r, Q₁ j i * P₁ i j') +
            (∑ i : Fin s, Q₂ j i * P₂ i j')) 0 0 * eH) := by
        rw [map_add, Matrix.add_apply, map_sum, map_sum, Matrix.sum_apply, Matrix.sum_apply,
          mul_add, add_mul, mul_add]
      rw [hcomb, hqp_id]
      by_cases hjj : j = j'
      · subst hjj; rw [if_pos rfl, if_pos rfl, hq_res_e, heH_def]
      · rw [if_neg hjj, if_neg hjj, map_zero, Matrix.zero_apply, mul_zero, zero_mul, mul_zero]
    du := by
      ext idx j
      rw [Matrix.mul_apply, Finset.sum_eq_single idx
        (fun b _ hb => by
          dsimp only [diagBlock]; rw [Matrix.diagonal_apply, if_neg hb.symm, zero_mul])
        (fun hm => (hm (Finset.mem_univ _)).elim)]
      dsimp only [diagBlock]; rw [Matrix.diagonal_apply, if_pos rfl]
      rcases idx with a | i
      · exact one_mul _
      · dsimp only [U]
        rw [← mul_assoc eH (q : BH), ← (Nat.cast_commute q eH).eq, mul_assoc (q : BH),
          ← mul_assoc eH (eH * _), ← mul_assoc eH eH, heH2]
    ud := by
      ext idx j
      rw [Matrix.mul_apply, Finset.sum_eq_single j
        (fun b _ hb => by
          dsimp only [diagPure]; rw [Matrix.diagonal_apply, if_neg hb, mul_zero])
        (fun hm => (hm (Finset.mem_univ _)).elim)]
      dsimp only [diagPure]; rw [Matrix.diagonal_apply, if_pos rfl, heH_def]
      rcases idx with a | i
      · dsimp only [U]; rw [mul_assoc, heH2]
      · dsimp only [U]; rw [mul_assoc (q : BH), mul_assoc _ eH eH, heH2]
    dv := by
      ext j idx
      rw [Matrix.mul_apply, Finset.sum_eq_single j
        (fun b _ hb => by
          dsimp only [diagPure]; rw [Matrix.diagonal_apply, if_neg hb.symm, zero_mul])
        (fun hm => (hm (Finset.mem_univ _)).elim)]
      dsimp only [diagPure]; rw [Matrix.diagonal_apply, if_pos rfl, heH_def]
      rcases idx with a | i
      · dsimp only [V]
        rw [← mul_assoc eH (q : BH), ← (Nat.cast_commute q eH).eq, mul_assoc (q : BH),
          ← mul_assoc eH eH, heH2]
      · dsimp only [V]
        rw [← mul_assoc eH (q : BH), ← (Nat.cast_commute q eH).eq, mul_assoc (q : BH),
          ← mul_assoc eH (eH * _), ← mul_assoc eH eH, heH2]
    vd := by
      ext j idx
      rw [Matrix.mul_apply, Finset.sum_eq_single idx
        (fun b _ hb => by
          dsimp only [diagBlock]; rw [Matrix.diagonal_apply, if_neg hb, mul_zero])
        (fun hm => (hm (Finset.mem_univ _)).elim)]
      dsimp only [diagBlock]; rw [Matrix.diagonal_apply, if_pos rfl]
      rcases idx with a | i
      · exact mul_one _
      · dsimp only [V]; rw [mul_assoc (q : BH), mul_assoc _ eH eH, heH2] }⟩⟩

/-! ## Module 3: Finite-Field Zariski Descent from Characteristic Zero -/

private lemma field_finiteType_int_char_prime_and_finite (K : Type*) [Field K]
    (hft : Algebra.FiniteType ℤ K) :
    (ringChar K).Prime ∧ Finite K := by
  let _ : Algebra.FiniteType ℤ K := hft
  have _ : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.mpr fun P hP => by
    rcases eq_or_ne P ⊥ with rfl | hne
    · refine le_antisymm (fun x hx => ?_) bot_le
      rw [Ideal.mem_bot]; by_contra hx0
      obtain ⟨p, hlt, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
      have hpmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
      have hmem : x ∈ Ideal.span {(p : ℤ)} := Ideal.mem_sInf.mp hx ⟨bot_le, hpmax⟩
      have hdvd : p ∣ x.natAbs := Int.natCast_dvd.mp (Ideal.mem_span_singleton.mp hmem)
      exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvd) (by omega)
    · have hmax : P.IsMaximal := by
        obtain ⟨x, rfl⟩ := IsPrincipalIdealRing.principal P
        have hx0 : x ≠ 0 := fun h0 => hne (by simp [h0])
        have hxp : Prime x := (Ideal.span_singleton_prime hx0).mp hP
        exact PrincipalIdealRing.isMaximal_of_irreducible hxp.irreducible
      exact le_antisymm
        (fun x hx => Ideal.mem_sInf.mp hx
          (show P ∈ {J : Ideal ℤ | P ≤ J ∧ J.IsMaximal} from ⟨le_refl P, hmax⟩))
        (fun x hx => Ideal.mem_sInf.mpr fun _ hJ => hJ.1 hx)
  let _ : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have hchar_ne : ringChar K ≠ 0 := fun h0 => by
    have h2 : (2 : K) ≠ 0 := fun h20 => by
      have hd : ringChar K ∣ 2 := ringChar.dvd h20
      rw [h0, zero_dvd_iff] at hd; exact (by omega : 2 ≠ 0) hd
    have hint : Algebra.IsIntegral ℤ K := Algebra.IsIntegral.of_finite ℤ K
    obtain ⟨P, hPmon, hPev⟩ := hint.isIntegral (2 : K)⁻¹
    let d := P.natDegree
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 => one_ne_zero <| by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0,
        show P.coeff 0 = 1 from hd0 ▸ hPmon.leadingCoeff, Polynomial.eval₂_C, map_one] at hPev
      exact hPev
    have hs := P.eval₂_eq_sum_range (algebraMap ℤ K) (2 : K)⁻¹
    rw [Finset.sum_range_succ, show P.coeff P.natDegree = 1 from hPmon.leadingCoeff,
      map_one, one_mul, hPev, ← Fin.sum_univ_eq_sum_range] at hs
    have hm := congrArg (· * (2 : K) ^ d) hs.symm
    simp only [zero_mul, add_mul, Finset.sum_mul] at hm
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero d h2)] at hm
    have hterm : ∀ j : Fin d,
        algebraMap ℤ K (P.coeff j.1) * ((2 : K)⁻¹) ^ j.1 * (2 : K) ^ d =
          (2 : K) * ((P.coeff j.1 : K) * (2 : K) ^ (d - 1 - j.1)) := fun j => by
      have hsp : (2 : K) ^ d = (2 : K) ^ j.1 * ((2 : K) * (2 : K) ^ (d - 1 - j.1)) := by
        rw [← pow_succ', ← pow_add, show j.1 + (d - 1 - j.1 + 1) = d from by have := j.2; omega]
      rw [eq_intCast, hsp, mul_assoc (P.coeff j.1 : K), ← mul_assoc (((2 : K)⁻¹) ^ j.1),
        inv_pow, inv_mul_cancel₀ (pow_ne_zero j.1 h2), one_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum] at hm
    let W : ℤ := ∑ j : Fin d, P.coeff j.1 * (2 : ℤ) ^ (d - 1 - j.1)
    have hz : ((2 * W + 1 : ℤ) : K) = 0 := by push_cast [W]; exact hm
    have hcast : ((2 * W + 1).natAbs : K) = 0 := by
      rcases Int.natAbs_eq (2 * W + 1) with h | h
      · have h1 : ((2 * W + 1 : ℤ) : K) = ((2 * W + 1).natAbs : K) := by
          simpa only [Int.cast_natCast] using congrArg (Int.cast (R := K)) h
        exact h1.symm.trans hz
      · have h1 : ((2 * W + 1 : ℤ) : K) = -((2 * W + 1).natAbs : K) := by
          simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast (R := K)) h
        exact neg_eq_zero.mp (h1.symm.trans hz)
    have hdvd : ringChar K ∣ (2 * W + 1).natAbs := ringChar.dvd hcast
    rw [h0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd; omega
  let ℓ := ringChar K
  have hℓ : ℓ.Prime := (CharP.char_is_prime_or_zero K ℓ).resolve_right hchar_ne
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := K)
  let _ : CharP K ℓ := ringChar.of_eq rfl
  let _ : Algebra (ZMod ℓ) K := (ZMod.castHom (dvd_refl ℓ) K).toAlgebra
  have hfinZ : Module.Finite (ZMod ℓ) K := ⟨⟨S, top_unique fun x _ => by
    have hx : x ∈ Submodule.span ℤ (S : Set K) := hS.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun s hs => Submodule.subset_span hs) (Submodule.zero_mem _)
      (fun _ _ _ _ => Submodule.add_mem _) (fun z a _ ha => ?_) hx
    have hsm : z • a = (z : ZMod ℓ) • a := by
      rw [zsmul_eq_mul, Algebra.smul_def]; exact congrArg (· * a) (map_intCast _ z).symm
    rw [hsm]; exact Submodule.smul_mem _ _ ha⟩⟩
  exact ⟨hℓ, @Module.finite_of_finite (ZMod ℓ) K _ _ _ _ hfinZ⟩

private lemma weyl_lift_to_subring {k : Type*} [Field k] {n : ℕ}
    (R : Subalgebra ℤ k) {w : WeylAlgebra k n}
    (hw : ∀ q : PBWIdx n, weylToPBW k w q ∈ R) :
    ∃ wR : WeylAlgebra R n, weylMapRingHom R.val wR = w := by
  let f : PBWSpace R n :=
    { support := (weylToPBW k w).support
      toFun := fun q => ⟨weylToPBW k w q, hw q⟩
      mem_support_toFun := fun q => by
        simp [Subtype.ext_iff] }
  refine ⟨(pbwEquiv R n).symm f, ?_⟩
  apply (pbwEquiv k n).injective
  ext q
  change weylToPBW k (weylMapRingHom R.val ((pbwEquiv R n).symm f)) q = weylToPBW k w q
  rw [weylToPBW_mapRingHom]
  have : weylToPBW R ((pbwEquiv R n).symm f) = f := (pbwEquiv R n).apply_symm_apply f
  rw [this]
  rfl

private lemma weylMapRingHom_injective_of_injective {R S : Type*} [CommRing R] [CommRing S]
    {n : ℕ} {φ : R →+* S} (hφ : Function.Injective φ) :
    Function.Injective (weylMapRingHom (n := n) φ) := by
  intro a b hab
  apply (pbwEquiv R n).injective
  ext q
  apply hφ
  change φ (weylToPBW R a q) = φ (weylToPBW R b q)
  rw [← weylToPBW_mapRingHom, ← weylToPBW_mapRingHom, hab]

private lemma cycSplitData_pullback {R k : Type*} [CommRing R] [CommRing k]
    (ι : R →+* k) {n : ℕ} (hinj : Function.Injective (weylMapRingHom (n := n) ι))
    (p : ℕ) [Fact p.Prime] (pinvR : R) (pinvk : k) (hpinv : ι pinvR = pinvk)
    (gR : WeylAlgebra R n →+* WeylAlgebra R n) (hgRp : gR ^ p = 1)
    (gk : WeylAlgebra k n →+* WeylAlgebra k n) (hgkp : gk ^ p = 1)
    (hint : ∀ (m : ℕ) (w : WeylAlgebra R n),
      weylMapRingHom ι ((gR ^ m) w) = (gk ^ m) (weylMapRingHom ι w))
    {r' s t : ℕ} (D : CycSplitData p pinvk gk hgkp r' s t)
    (hlU : ∀ idx j u, ∃ w : WeylAlgebra R n, weylMapRingHom ι w = (D.U idx j).coeff u)
    (hlV : ∀ j idx u, ∃ w : WeylAlgebra R n, weylMapRingHom ι w = (D.V j idx).coeff u) :
    Nonempty (CycSplitData p pinvR gR hgRp r' s t) := by
  classical
  choose uR huR using hlU
  choose vR hvR using hlV
  let ΦRk : SkewGrp (cycAct p gR hgRp) →+* SkewGrp (cycAct p gk hgkp) :=
    { toFun := fun x => ⟨fun u => weylMapRingHom ι (x.coeff u)⟩
      map_zero' := skewGrp_ext fun _ => map_zero _
      map_one' := skewGrp_ext fun u => by
        by_cases hu : u = 1
        · have h1 : (1 : SkewGrp (cycAct p gR hgRp)).coeff u = 1 := if_pos hu
          have h2 : (1 : SkewGrp (cycAct p gk hgkp)).coeff u = 1 := if_pos hu
          dsimp; rw [h1, h2, map_one]
        · have h1 : (1 : SkewGrp (cycAct p gR hgRp)).coeff u = 0 := if_neg hu
          have h2 : (1 : SkewGrp (cycAct p gk hgkp)).coeff u = 0 := if_neg hu
          dsimp; rw [h1, h2, map_zero]
      map_add' := fun x y => skewGrp_ext fun _ => map_add _ _ _
      map_mul' := fun x y => skewGrp_ext fun u => by
        change weylMapRingHom ι (∑ v, x.coeff v *
            (gR ^ (Multiplicative.toAdd v).val) (y.coeff (v⁻¹ * u))) =
          ∑ v, weylMapRingHom ι (x.coeff v) *
            (gk ^ (Multiplicative.toAdd v).val) (weylMapRingHom ι (y.coeff (v⁻¹ * u)))
        simp only [map_sum, map_mul, hint] }
  have hΦRk_inj : Function.Injective ΦRk := fun x y hxy =>
    skewGrp_ext fun u => hinj (congrArg (fun z => z.coeff u) hxy)
  have hmm : ∀ {α β γ : Type} [Fintype β]
      (A : Matrix α β (SkewGrp (cycAct p gR hgRp)))
      (B : Matrix β γ (SkewGrp (cycAct p gR hgRp))),
      (A * B).map ΦRk = A.map ΦRk * B.map ΦRk := fun A B =>
    Matrix.ext fun i l => by simp [Matrix.mul_apply, map_sum, map_mul]
  have hΦe : ΦRk (cycAvg p pinvR gR hgRp) = cycAvg p pinvk gk hgkp :=
    skewGrp_ext fun _ => (weylMapRingHom_algebraMap ι pinvR).trans (congrArg _ hpinv)
  have hΦd1 : (diagBlock r' s (cycAvg p pinvR gR hgRp)).map ΦRk =
      diagBlock r' s (cycAvg p pinvk gk hgkp) := by
    ext a b; rcases a with a | a <;> rcases b with b | b <;>
      simp [diagBlock, Matrix.diagonal_apply, hΦe, apply_ite ΦRk]
  have hΦd2 : (diagPure t (cycAvg p pinvR gR hgRp)).map ΦRk =
      diagPure t (cycAvg p pinvk gk hgkp) := by
    ext a b; simp [diagPure, Matrix.diagonal_apply, hΦe, apply_ite ΦRk]
  let UR : Matrix (Fin r' ⊕ Fin s) (Fin t) (SkewGrp (cycAct p gR hgRp)) :=
    fun idx j => ⟨fun u => uR idx j u⟩
  let VR : Matrix (Fin t) (Fin r' ⊕ Fin s) (SkewGrp (cycAct p gR hgRp)) :=
    fun j idx => ⟨fun u => vR j idx u⟩
  have hUR : UR.map ΦRk = D.U := Matrix.ext fun idx j => skewGrp_ext fun u => huR idx j u
  have hVR : VR.map ΦRk = D.V := Matrix.ext fun j idx => skewGrp_ext fun u => hvR j idx u
  let d1R := diagBlock r' s (cycAvg p pinvR gR hgRp)
  let d2R := diagPure t (cycAvg p pinvR gR hgRp)
  exact ⟨{ U := UR, V := VR
           uv := Matrix.ext fun a b => hΦRk_inj (congrFun (congrFun ((hmm UR VR).trans
             (by rw [hUR, hVR, D.uv, ← hΦd1] : _ = d1R.map ΦRk)) a) b)
           vu := Matrix.ext fun a b => hΦRk_inj (congrFun (congrFun ((hmm VR UR).trans
             (by rw [hVR, hUR, D.vu, ← hΦd2] : _ = d2R.map ΦRk)) a) b)
           du := Matrix.ext fun a b => hΦRk_inj (congrFun (congrFun ((hmm d1R UR).trans
             (by rw [hΦd1, hUR, D.du, ← hUR] : _ = UR.map ΦRk)) a) b)
           ud := Matrix.ext fun a b => hΦRk_inj (congrFun (congrFun ((hmm UR d2R).trans
             (by rw [hUR, hΦd2, D.ud, ← hUR] : _ = UR.map ΦRk)) a) b)
           dv := Matrix.ext fun a b => hΦRk_inj (congrFun (congrFun ((hmm d2R VR).trans
             (by rw [hΦd2, hVR, D.dv, ← hVR] : _ = VR.map ΦRk)) a) b)
           vd := Matrix.ext fun a b => hΦRk_inj (congrFun (congrFun ((hmm VR d1R).trans
             (by rw [hVR, hΦd1, D.vd, ← hVR] : _ = VR.map ΦRk)) a) b) }⟩

private lemma descent_to_finite_field.{u} {k : Type u} [Field k] [CharZero k] {n : ℕ}
    (p : ℕ) [Fact p.Prime] (g : WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)
    (hgp : g.toRingHom ^ p = 1) {r' s t : ℕ}
    (D : CycSplitData p (p : k)⁻¹ g.toRingHom hgp r' s t) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : CharP K ℓ)
      (gK : WeylAlgebra K n ≃ₐ[K] WeylAlgebra K n) (hgKp : gK.toRingHom ^ p = 1),
      p ≠ ℓ ∧ (p : K) ≠ 0 ∧
      Nonempty (CycSplitData p (p : K)⁻¹ gK.toRingHom hgKp r' s t) := by
  classical
  have hp : p.Prime := Fact.out
  let coeffs : WeylAlgebra k n → Finset k := fun w =>
    (weylToPBW k w).support.image (weylToPBW k w)
  have hmem_coeffs : ∀ (w : WeylAlgebra k n) (S : Finset k),
      coeffs w ⊆ S → ∀ (R : Subalgebra ℤ k), (S : Set k) ⊆ R →
        ∀ q : PBWIdx n, weylToPBW k w q ∈ R := by
    intro w S hsub R hSR q
    by_cases hq : q ∈ (weylToPBW k w).support
    · exact hSR (hsub (Finset.mem_image_of_mem _ hq))
    · rw [Finsupp.notMem_support_iff.mp hq]; exact R.zero_mem
  let Sx : Finset k := Finset.univ.biUnion fun i : Fin n => coeffs (g (weylX k i))
  let Sd : Finset k := Finset.univ.biUnion fun i : Fin n => coeffs (g (weylD k i))
  let SU : Finset k := Finset.univ.biUnion fun idx : Fin r' ⊕ Fin s =>
    Finset.univ.biUnion fun j : Fin t =>
      Finset.univ.biUnion fun u : Multiplicative (ZMod p) => coeffs ((D.U idx j).coeff u)
  let SV : Finset k := Finset.univ.biUnion fun j : Fin t =>
    Finset.univ.biUnion fun idx : Fin r' ⊕ Fin s =>
      Finset.univ.biUnion fun u : Multiplicative (ZMod p) => coeffs ((D.V j idx).coeff u)
  obtain ⟨S, hSp, hSx, hSd, hSU, hSV⟩ : ∃ S : Finset k,
      (p : k)⁻¹ ∈ S ∧ Sx ⊆ S ∧ Sd ⊆ S ∧ SU ⊆ S ∧ SV ⊆ S :=
    ⟨insert (p : k)⁻¹ (Sx ∪ Sd ∪ SU ∪ SV), Finset.mem_insert_self _ _,
      fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ h))),
      fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ h))),
      fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_right _ h)),
      fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)⟩
  obtain ⟨R, hRft, hSR⟩ : ∃ R : Subalgebra ℤ k, Algebra.FiniteType ℤ R ∧ (S : Set k) ⊆ R :=
    ⟨Algebra.adjoin ℤ (S : Set k), Algebra.FiniteType.adjoin_of_finite S.finite_toSet,
      Algebra.subset_adjoin⟩
  let _ : Algebra.FiniteType ℤ R := hRft
  let ιR : R →+* k := R.val.toRingHom
  have hinj : ∀ {a b : WeylAlgebra R n},
      weylMapRingHom (n := n) ιR a = weylMapRingHom (n := n) ιR b → a = b :=
    fun h => weylMapRingHom_injective_of_injective Subtype.val_injective h
  let pinvR : R := ⟨(p : k)⁻¹, hSR hSp⟩
  have hpinvR : (p : R) * pinvR = 1 := Subtype.ext <|
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hlx : ∀ i : Fin n, ∃ w : WeylAlgebra R n, weylMapRingHom ιR w = g (weylX k i) :=
    fun i => weyl_lift_to_subring R (hmem_coeffs _ S
      (fun c hc => hSx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩)) R hSR)
  have hld : ∀ i : Fin n, ∃ w : WeylAlgebra R n, weylMapRingHom ιR w = g (weylD k i) :=
    fun i => weyl_lift_to_subring R (hmem_coeffs _ S
      (fun c hc => hSd (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩)) R hSR)
  choose fxR hfxR using hlx
  choose fdR hfdR using hld
  have hxxR : ∀ i j, fxR i * fxR j = fxR j * fxR i := fun i j => hinj <| by
    rw [map_mul, map_mul, hfxR, hfxR, ← map_mul g, ← map_mul g, weylX_comm]
  have hddR : ∀ i j, fdR i * fdR j = fdR j * fdR i := fun i j => hinj <| by
    rw [map_mul, map_mul, hfdR, hfdR, ← map_mul g, ← map_mul g, weylD_comm]
  have hdxR : ∀ i j, fdR i * fxR j = fxR j * fdR i + if i = j then 1 else 0 := fun i j =>
    hinj <| by
      rw [map_mul, map_add, map_mul, hfdR, hfxR, ← map_mul g, weylD_mul_weylX, map_add, map_mul]
      refine congrArg (g (weylX k j) * g (weylD k i) + ·) ?_
      split_ifs <;> simp
  let gR : WeylAlgebra R n →ₐ[R] WeylAlgebra R n := weylLift fxR fdR hxxR hddR hdxR
  have hintR : ∀ w : WeylAlgebra R n,
      weylMapRingHom ιR (gR w) = g (weylMapRingHom ιR w) := fun w =>
    weyl_induction (P := fun x => weylMapRingHom ιR (gR x) = g (weylMapRingHom ιR x))
      (fun r => by
        rw [gR.commutes, weylMapRingHom_algebraMap]
        exact (g.commutes (ιR r)).symm)
      (fun i => by simp [gR, weylLift_weylX, hfxR, weylMapRingHom_weylX])
      (fun i => by simp [gR, weylLift_weylD, hfdR, weylMapRingHom_weylD])
      (fun a b ha hb => by simp [map_add, ha, hb])
      (fun a b ha hb => by simp [map_mul, ha, hb]) w
  have hintR_pow : ∀ (m : ℕ) (w : WeylAlgebra R n),
      weylMapRingHom ιR ((gR.toRingHom ^ m) w) =
        (g.toRingHom ^ m) (weylMapRingHom ιR w) := fun m => by
    induction m with
    | zero => intro w; rfl
    | succ m ih =>
      intro w; rw [pow_succ', pow_succ', RingHom.coe_mul, Function.comp_apply,
        RingHom.coe_mul, Function.comp_apply]; exact (hintR _).trans (congrArg g (ih w))
  have hgRp : gR.toRingHom ^ p = 1 := RingHom.ext fun w => hinj <| by
    rw [hintR_pow, hgp]; rfl
  obtain ⟨gR, hgRX, hgRD, hintR_pow, hgRp⟩ : ∃ gR : WeylAlgebra R n →ₐ[R] WeylAlgebra R n,
      (∀ i, gR (weylX R i) = fxR i) ∧ (∀ i, gR (weylD R i) = fdR i) ∧
      (∀ (m : ℕ) (w : WeylAlgebra R n),
        weylMapRingHom ιR ((gR.toRingHom ^ m) w) = (g.toRingHom ^ m) (weylMapRingHom ιR w)) ∧
      gR.toRingHom ^ p = 1 :=
    ⟨gR, weylLift_weylX _ _ _ _ _, weylLift_weylD _ _ _ _ _, hintR_pow, hgRp⟩
  have hlU : ∀ idx j u, ∃ w : WeylAlgebra R n,
      weylMapRingHom ιR w = (D.U idx j).coeff u := fun idx j u =>
    weyl_lift_to_subring R (hmem_coeffs _ S
      (fun c hc => hSU (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hc⟩⟩⟩)) R hSR)
  have hlV : ∀ j idx u, ∃ w : WeylAlgebra R n,
      weylMapRingHom ιR w = (D.V j idx).coeff u := fun j idx u =>
    weyl_lift_to_subring R (hmem_coeffs _ S
      (fun c hc => hSV (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨idx, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hc⟩⟩⟩)) R hSR)
  obtain ⟨DR⟩ := cycSplitData_pullback ιR (fun _ _ h => hinj h) p pinvR (p : k)⁻¹ rfl
    gR.toRingHom hgRp g.toRingHom hgp hintR_pow D hlU hlV
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  let _ : Ideal.IsMaximal 𝔪 := h𝔪
  let K := R ⧸ 𝔪
  let _ : Field K := Ideal.Quotient.field 𝔪
  let π : R →+* K := Ideal.Quotient.mk 𝔪
  have hftK : Algebra.FiniteType ℤ K :=
    Algebra.FiniteType.trans (R := ℤ) (S := R) (A := K) hRft
      (Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R 𝔪)
        (fun x => Ideal.Quotient.mk_surjective x))
  obtain ⟨hℓ, hfinK⟩ := field_finiteType_int_char_prime_and_finite K hftK
  let ℓ := ringChar K
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  let _ : CharP K ℓ := ringChar.charP K
  let _ : Fintype K := Fintype.ofFinite K
  have hpinvK : (p : K) * π pinvR = 1 := by simpa using congrArg π hpinvR
  have hpK : (p : K) ≠ 0 := fun h0 =>
    one_ne_zero (by rw [h0, zero_mul] at hpinvK; exact hpinvK.symm)
  have hpinv_eq : π pinvR = (p : K)⁻¹ :=
    mul_left_cancel₀ hpK (hpinvK.trans (mul_inv_cancel₀ hpK).symm)
  have hpℓ : p ≠ ℓ := fun he => hpK (by rw [he, CharP.cast_eq_zero])
  let fxK : Fin n → WeylAlgebra K n := fun i => weylMapRingHom π (fxR i)
  let fdK : Fin n → WeylAlgebra K n := fun i => weylMapRingHom π (fdR i)
  have hxxK : ∀ i j, fxK i * fxK j = fxK j * fxK i := fun i j => by
    simp [fxK, ← map_mul, hxxR]
  have hddK : ∀ i j, fdK i * fdK j = fdK j * fdK i := fun i j => by
    simp [fdK, ← map_mul, hddR]
  have hdxK : ∀ i j, fdK i * fxK j = fxK j * fdK i + if i = j then 1 else 0 := fun i j => by
    dsimp [fxK, fdK]
    rw [← map_mul, hdxR, map_add, map_mul]
    exact congrArg _ (by split_ifs <;> simp)
  let gKhom : WeylAlgebra K n →ₐ[K] WeylAlgebra K n := weylLift fxK fdK hxxK hddK hdxK
  have hintK : ∀ w : WeylAlgebra R n,
      weylMapRingHom π (gR w) = gKhom (weylMapRingHom π w) := fun w =>
    weyl_induction (P := fun x => weylMapRingHom π (gR x) = gKhom (weylMapRingHom π x))
      (fun r => by rw [gR.commutes, weylMapRingHom_algebraMap]; exact (gKhom.commutes (π r)).symm)
      (fun i => by
        rw [hgRX, weylMapRingHom_weylX]
        exact (weylLift_weylX (k := K) fxK fdK hxxK hddK hdxK i).symm)
      (fun i => by
        rw [hgRD, weylMapRingHom_weylD]
        exact (weylLift_weylD (k := K) fxK fdK hxxK hddK hdxK i).symm)
      (fun a b ha hb => by simp [map_add, ha, hb])
      (fun a b ha hb => by simp [map_mul, ha, hb]) w
  have hsurjπ : Function.Surjective (weylMapRingHom (n := n) π) := fun w =>
    weyl_induction (P := fun x => ∃ y : WeylAlgebra R n, weylMapRingHom π y = x)
      (fun c => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact ⟨algebraMap R _ r, weylMapRingHom_algebraMap π r⟩)
      (fun i => ⟨weylX R i, weylMapRingHom_weylX π i⟩)
      (fun i => ⟨weylD R i, weylMapRingHom_weylD π i⟩)
      (fun _ _ ⟨a', ha⟩ ⟨b', hb⟩ => ⟨a' + b', by rw [map_add, ha, hb]⟩)
      (fun _ _ ⟨a', ha⟩ ⟨b', hb⟩ => ⟨a' * b', by rw [map_mul, ha, hb]⟩) w
  have hintK_pow : ∀ (m : ℕ) (w : WeylAlgebra R n),
      weylMapRingHom π ((gR.toRingHom ^ m) w) =
        (gKhom.toRingHom ^ m) (weylMapRingHom π w) := fun m => by
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro w
      rw [pow_succ', pow_succ', RingHom.coe_mul, RingHom.coe_mul,
        Function.comp_apply, Function.comp_apply]
      exact (hintK _).trans (congrArg gKhom (ih w))
  have hgKhom_p : gKhom.toRingHom ^ p = 1 := RingHom.ext fun w => by
    obtain ⟨wR, rfl⟩ := hsurjπ w
    rw [← hintK_pow, hgRp]; rfl
  have hpowK : ∀ (m : ℕ) (w : WeylAlgebra K n),
      (gKhom ^ m) w = (gKhom.toRingHom ^ m) w := fun m => by
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro w
      rw [pow_succ', pow_succ', AlgHom.mul_apply, RingHom.coe_mul, Function.comp_apply]
      exact congrArg gKhom (ih w)
  let gKinv : WeylAlgebra K n →ₐ[K] WeylAlgebra K n := gKhom ^ (p - 1)
  have hpm1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp.pos
  let gK : WeylAlgebra K n ≃ₐ[K] WeylAlgebra K n := AlgEquiv.ofAlgHom gKhom gKinv
    (AlgHom.ext fun w => by
      change (gKhom * gKhom ^ (p - 1)) w = w
      rw [← pow_succ', hpm1, hpowK, hgKhom_p]; rfl)
    (AlgHom.ext fun w => by
      change (gKhom ^ (p - 1) * gKhom) w = w
      rw [← pow_succ, hpm1, hpowK, hgKhom_p]; rfl)
  have hgKp : gK.toRingHom ^ p = 1 := hgKhom_p
  have ⟨DK⟩ := cycSplitData_map π (weylMapRingHom π) (weylMapRingHom_algebraMap π)
    p pinvR gR.toRingHom hgRp gK.toRingHom hgKp hintK DR
  rw [hpinv_eq] at DK
  exact ⟨K, inferInstance, inferInstance, ℓ, ⟨hℓ⟩, inferInstance, gK, hgKp, hpℓ, hpK, ⟨DK⟩⟩

/-! ## Module 4: Revoy Center, Azumaya Matrix Quotient, Skolem--Noether, and Spectral Proof -/

private lemma weylX_pow_char_mem_center (K : Type*) [CommRing K] (ℓ : ℕ) [CharP K ℓ]
    {n : ℕ} (i : Fin n) :
    weylX K i ^ ℓ ∈ Subalgebra.center K (WeylAlgebra K n) := by
  rw [Subalgebra.mem_center_iff]
  intro w
  refine weyl_induction (P := fun x => x * weylX K i ^ ℓ = weylX K i ^ ℓ * x)
    (fun r => Algebra.commutes r _)
    (fun j => ((show Commute (weylX K j) (weylX K i) from weylX_comm K j i).pow_right ℓ).eq)
    (fun j => by rw [weylD_mul_weylX_pow]; simp)
    (fun a b ha hb => by rw [add_mul, mul_add, ha, hb])
    (fun a b ha hb => by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]) w

private lemma weylD_pow_char_mem_center (K : Type*) [CommRing K] (ℓ : ℕ) [CharP K ℓ]
    {n : ℕ} (i : Fin n) :
    weylD K i ^ ℓ ∈ Subalgebra.center K (WeylAlgebra K n) := by
  rw [Subalgebra.mem_center_iff]
  intro w
  refine weyl_induction (P := fun x => x * weylD K i ^ ℓ = weylD K i ^ ℓ * x)
    (fun r => Algebra.commutes r _)
    (fun j => by
      have := weylD_pow_mul_weylX K i j ℓ
      simp only [CharP.cast_eq_zero K ℓ, zero_smul, ite_self, add_zero] at this
      exact this.symm)
    (fun j => ((show Commute (weylD K j) (weylD K i) from weylD_comm K j i).pow_right ℓ).eq)
    (fun a b ha hb => by rw [add_mul, mul_add, ha, hb])
    (fun a b ha hb => by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]) w

private lemma weylMono_scale_eq (K : Type*) [CommRing K] (ℓ : ℕ) {n : ℕ} (q : PBWIdx n) :
    weylMono K (ℓ • q.1, ℓ • q.2) =
      finProd (fun i : Fin n => (weylX K i ^ ℓ) ^ q.1 i) *
        finProd (fun i : Fin n => (weylD K i ^ ℓ) ^ q.2 i) := by
  simp [weylMono, pow_mul]

private lemma weylMono_mul_of_dvd_snd (K : Type*) [CommRing K] (ℓ : ℕ) [CharP K ℓ]
    {n : ℕ} (q r : PBWIdx n) (hd : ∀ i, ℓ ∣ q.2 i) :
    weylMono K q * weylMono K r = weylMono K (q.1 + r.1, q.2 + r.2) := by
  have hmem : finProd (fun i : Fin n => weylD K i ^ q.2 i) ∈
      Subalgebra.center K (WeylAlgebra K n) :=
    finProd_mem_subalgebra _ fun i => by
      obtain ⟨m, hm⟩ := hd i; rw [hm, pow_mul]
      exact Subalgebra.pow_mem _ (weylD_pow_char_mem_center K ℓ i) m
  have hcomm : finProd (fun i : Fin n => weylD K i ^ q.2 i) *
      finProd (fun i : Fin n => weylX K i ^ r.1 i) =
      finProd (fun i : Fin n => weylX K i ^ r.1 i) *
      finProd (fun i : Fin n => weylD K i ^ q.2 i) :=
    (Subalgebra.mem_center_iff.mp hmem _).symm
  simp only [weylMono, Pi.add_apply, finProd_pow_add (weylX_comm K),
    finProd_pow_add (weylD_comm K), mul_assoc]
  exact congrArg _ (by rw [← mul_assoc, hcomm, mul_assoc])

private lemma mem_weyl_center_iff (K : Type*) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]
    {n : ℕ} (w : WeylAlgebra K n) :
    w ∈ Subalgebra.center K (WeylAlgebra K n) ↔
      ∀ p ∈ (weylToPBW K w).support, ∀ i : Fin n, ℓ ∣ p.1 i ∧ ℓ ∣ p.2 i := by
  have hℓ : ℓ.Prime := Fact.out
  refine ⟨fun hw p hp i => ?_, fun h => ?_⟩
  · rw [Subalgebra.mem_center_iff] at hw
    have hd : weylD K i * w - w * weylD K i = 0 := sub_eq_zero.mpr (hw (weylD K i))
    have hx : w * weylX K i - weylX K i * w = 0 := sub_eq_zero.mpr (hw (weylX K i)).symm
    have h1 : ℓ ∣ p.1 i := by
      rcases eq_or_ne (p.1 i) 0 with h0 | h0
      · simp [h0]
      · have hpos := Nat.pos_of_ne_zero h0
        have hc := congrArg (fun z => weylToPBW K z (idxSub p.1 i, p.2)) hd
        rw [weyl_comm_weylD, map_zero, Finsupp.zero_apply, Finsupp.sum, map_sum,
          Finsupp.finsetSum_apply, Finset.sum_eq_single p] at hc
        · simp only [LinearMap.map_smul, weylToPBW_weylMono, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_same, mul_one] at hc
          exact (CharP.cast_eq_zero_iff K ℓ _).mp
            ((mul_eq_zero.mp hc).resolve_left (Finsupp.mem_support_iff.mp hp))
        · intro q _ hne
          simp only [LinearMap.map_smul, weylToPBW_weylMono, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_apply, mul_boole]
          rcases eq_or_ne (q.1 i) 0 with hq0 | hq0
          · simp [hq0]
          · rw [if_neg]
            rintro (he : (idxSub q.1 i, q.2) = (idxSub p.1 i, p.2))
            refine hne (Prod.ext ?_ (Prod.mk.inj he).2)
            rw [← idxSub_add_delta (Nat.pos_of_ne_zero hq0), ← idxSub_add_delta hpos]
            exact congrArg (· + idxDelta i) (Prod.mk.inj he).1
        · exact fun hm => (hm hp).elim
    have h2 : ℓ ∣ p.2 i := by
      rcases eq_or_ne (p.2 i) 0 with h0 | h0
      · simp [h0]
      · have hpos := Nat.pos_of_ne_zero h0
        have hc := congrArg (fun z => weylToPBW K z (p.1, idxSub p.2 i)) hx
        rw [weyl_comm_weylX, map_zero, Finsupp.zero_apply, Finsupp.sum, map_sum,
          Finsupp.finsetSum_apply, Finset.sum_eq_single p] at hc
        · simp only [LinearMap.map_smul, weylToPBW_weylMono, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_same, mul_one] at hc
          exact (CharP.cast_eq_zero_iff K ℓ _).mp
            ((mul_eq_zero.mp hc).resolve_left (Finsupp.mem_support_iff.mp hp))
        · intro q _ hne
          simp only [LinearMap.map_smul, weylToPBW_weylMono, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_apply, mul_boole]
          rcases eq_or_ne (q.2 i) 0 with hq0 | hq0
          · simp [hq0]
          · rw [if_neg]
            rintro (he : (q.1, idxSub q.2 i) = (p.1, idxSub p.2 i))
            refine hne (Prod.ext (Prod.mk.inj he).1 ?_)
            rw [← idxSub_add_delta (Nat.pos_of_ne_zero hq0), ← idxSub_add_delta hpos]
            exact congrArg (· + idxDelta i) (Prod.mk.inj he).2
        · exact fun hm => (hm hp).elim
    exact ⟨h1, h2⟩
  · rw [weyl_eq_sum_pbw K w, Finsupp.sum]
    refine Subalgebra.sum_mem _ fun p hp => Subalgebra.smul_mem _ ?_ _
    let q : PBWIdx n := (fun i => p.1 i / ℓ, fun i => p.2 i / ℓ)
    have hpq : p = (ℓ • q.1, ℓ • q.2) := Prod.ext
      (funext fun i => (Nat.mul_div_cancel' (h p hp i).1).symm)
      (funext fun i => (Nat.mul_div_cancel' (h p hp i).2).symm)
    rw [hpq, weylMono_scale_eq]
    exact Subalgebra.mul_mem _
      (finProd_mem_subalgebra _ fun i => Subalgebra.pow_mem _ (weylX_pow_char_mem_center K ℓ i) _)
      (finProd_mem_subalgebra _ fun i => Subalgebra.pow_mem _ (weylD_pow_char_mem_center K ℓ i) _)

private lemma weylMono_scale_mul (K : Type*) [CommRing K] (ℓ : ℕ) [CharP K ℓ]
    {n : ℕ} (q₁ q₂ : PBWIdx n) :
    weylMono K (ℓ • q₁.1, ℓ • q₁.2) * weylMono K (ℓ • q₂.1, ℓ • q₂.2) =
      weylMono K (ℓ • (q₁.1 + q₂.1), ℓ • (q₁.2 + q₂.2)) := by
  rw [smul_add, smul_add]
  exact weylMono_mul_of_dvd_snd K ℓ _ _ fun i => dvd_mul_right ℓ (q₁.2 i)

private noncomputable def centerEvalLin (K : Type*) [CommRing K] (ℓ : ℕ) {n : ℕ}
    (a b : Fin n → K) : WeylAlgebra K n →ₗ[K] K :=
  (Finsupp.lsum K fun p : PBWIdx n => LinearMap.toSpanSingleton K K
    ((∏ i : Fin n, a i ^ (p.1 i / ℓ)) * (∏ i : Fin n, b i ^ (p.2 i / ℓ)))).comp (weylToPBW K)

private lemma centerEvalLin_scale (K : Type*) [CommRing K] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (a b : Fin n → K) (q : PBWIdx n) :
    centerEvalLin K ℓ a b (weylMono K (ℓ • q.1, ℓ • q.2)) =
      (∏ i : Fin n, a i ^ q.1 i) * (∏ i : Fin n, b i ^ q.2 i) := by
  have hℓpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  simp [centerEvalLin, weylToPBW_weylMono, Nat.mul_div_cancel_left _ hℓpos]

private noncomputable def centerEval (K : Type*) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]
    {n : ℕ} (a b : Fin n → K) :
    Subalgebra.center K (WeylAlgebra K n) →ₐ[K] K where
  toFun z := centerEvalLin K ℓ a b z.1
  map_one' := by simp [centerEvalLin, weylToPBW_one]
  map_zero' := map_zero (centerEvalLin K ℓ a b)
  map_add' x y := map_add (centerEvalLin K ℓ a b) x.1 y.1
  commutes' r := by
    have h1 : centerEvalLin K ℓ a b 1 = 1 := by simp [centerEvalLin, weylToPBW_one]
    change centerEvalLin K ℓ a b (algebraMap K (WeylAlgebra K n) r) = r
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]
  map_mul' x y := by
    have hdecomp : ∀ (w : WeylAlgebra K n),
        (∀ p ∈ (weylToPBW K w).support, ∀ i, ℓ ∣ p.1 i ∧ ℓ ∣ p.2 i) →
        w = ∑ p ∈ (weylToPBW K w).support,
          weylToPBW K w p • weylMono K
            (ℓ • (fun i => p.1 i / ℓ), ℓ • (fun i => p.2 i / ℓ)) := fun w hw => by
      conv_lhs => rw [weyl_eq_sum_pbw K w, Finsupp.sum]
      exact Finset.sum_congr rfl fun p hp => congrArg (weylToPBW K w p • ·)
        (congrArg (weylMono K) (Prod.ext
          (funext fun i => (Nat.mul_div_cancel' (hw p hp i).1).symm)
          (funext fun i => (Nat.mul_div_cancel' (hw p hp i).2).symm)))
    have hx := hdecomp x.1 ((mem_weyl_center_iff K ℓ x.1).mp x.2)
    have hy := hdecomp y.1 ((mem_weyl_center_iff K ℓ y.1).mp y.2)
    change centerEvalLin K ℓ a b (x.1 * y.1) =
      centerEvalLin K ℓ a b x.1 * centerEvalLin K ℓ a b y.1
    conv_lhs => rw [hx, hy]
    conv_rhs => rw [hx, hy]
    have hpair : ∀ q₁ q₂ : PBWIdx n,
        centerEvalLin K ℓ a b (weylMono K (ℓ • q₁.1, ℓ • q₁.2) *
          weylMono K (ℓ • q₂.1, ℓ • q₂.2)) =
        centerEvalLin K ℓ a b (weylMono K (ℓ • q₁.1, ℓ • q₁.2)) *
          centerEvalLin K ℓ a b (weylMono K (ℓ • q₂.1, ℓ • q₂.2)) := fun q₁ q₂ => by
      rw [weylMono_scale_mul, centerEvalLin_scale K ℓ a b (q₁.1 + q₂.1, q₁.2 + q₂.2),
        centerEvalLin_scale, centerEvalLin_scale]
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ring
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
      map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [hpair (fun i => p.1 i / ℓ, fun i => p.2 i / ℓ) (fun i => q.1 i / ℓ, fun i => q.2 i / ℓ)]
    ring

private lemma centerEval_weylX_pow (K : Type*) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]
    {n : ℕ} (a b : Fin n → K) (i : Fin n) :
    centerEval K ℓ a b ⟨weylX K i ^ ℓ, weylX_pow_char_mem_center K ℓ i⟩ = a i := by
  have hm : weylX K i ^ ℓ = weylMono K (ℓ • idxDelta i, (0 : MultiIdx n)) := by
    simp only [weylMono, Pi.zero_apply, pow_zero, finProd_one, mul_one]
    refine ((finProd_eq_single _ i fun j hj => ?_).trans (by simp [idxDelta])).symm
    simp [idxDelta, hj]
  change centerEvalLin K ℓ a b (weylX K i ^ ℓ) = a i
  rw [hm, show ((0 : MultiIdx n)) = ℓ • (0 : MultiIdx n) from (smul_zero ℓ).symm,
    centerEvalLin_scale K ℓ a b (idxDelta i, 0)]
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, idxDelta]
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj])
    (fun h => (h (Finset.mem_univ i)).elim), if_pos rfl, pow_one]

private lemma centerEval_weylD_pow (K : Type*) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]
    {n : ℕ} (a b : Fin n → K) (i : Fin n) :
    centerEval K ℓ a b ⟨weylD K i ^ ℓ, weylD_pow_char_mem_center K ℓ i⟩ = b i := by
  have hm : weylD K i ^ ℓ = weylMono K ((0 : MultiIdx n), ℓ • idxDelta i) := by
    simp only [weylMono, Pi.zero_apply, pow_zero, finProd_one, one_mul]
    refine ((finProd_eq_single _ i fun j hj => ?_).trans (by simp [idxDelta])).symm
    simp [idxDelta, hj]
  change centerEvalLin K ℓ a b (weylD K i ^ ℓ) = b i
  rw [hm, show ((0 : MultiIdx n)) = ℓ • (0 : MultiIdx n) from (smul_zero ℓ).symm,
    centerEvalLin_scale K ℓ a b (0, idxDelta i)]
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul, idxDelta]
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj])
    (fun h => (h (Finset.mem_univ i)).elim), if_pos rfl, pow_one]

private lemma center_algHom_ext {K : Type*} [Field K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]
    {n : ℕ} {χ₁ χ₂ : Subalgebra.center K (WeylAlgebra K n) →ₐ[K] K}
    (hx : ∀ i : Fin n, χ₁ ⟨weylX K i ^ ℓ, weylX_pow_char_mem_center K ℓ i⟩ =
      χ₂ ⟨weylX K i ^ ℓ, weylX_pow_char_mem_center K ℓ i⟩)
    (hd : ∀ i : Fin n, χ₁ ⟨weylD K i ^ ℓ, weylD_pow_char_mem_center K ℓ i⟩ =
      χ₂ ⟨weylD K i ^ ℓ, weylD_pow_char_mem_center K ℓ i⟩) :
    χ₁ = χ₂ := by
  ext z
  have hz := (mem_weyl_center_iff K ℓ z.1).mp z.2
  have hzeq : z = ∑ p ∈ (weylToPBW K z.1).support,
      weylToPBW K z.1 p •
        ((∏ i : Fin n, (⟨weylX K i ^ ℓ, weylX_pow_char_mem_center K ℓ i⟩ :
            Subalgebra.center K (WeylAlgebra K n)) ^ (p.1 i / ℓ)) *
          (∏ i : Fin n, (⟨weylD K i ^ ℓ, weylD_pow_char_mem_center K ℓ i⟩ :
            Subalgebra.center K (WeylAlgebra K n)) ^ (p.2 i / ℓ))) := by
    apply Subtype.ext
    conv_lhs => rw [weyl_eq_sum_pbw K z.1, Finsupp.sum]
    push_cast
    refine Finset.sum_congr rfl fun p hp => congrArg (weylToPBW K z.1 p • ·) ?_
    have hcoe_prod : ∀ f : Fin n → Subalgebra.center K (WeylAlgebra K n),
        ((∏ i, f i : Subalgebra.center K (WeylAlgebra K n)) : WeylAlgebra K n) =
          finProd (fun i => (f i).1) := fun f => by
      rw [← finProd_eq_prod]; exact finProd_map (Subalgebra.center K (WeylAlgebra K n)).val f
    rw [hcoe_prod, hcoe_prod]; simp only [Subalgebra.coe_pow]
    rw [← weylMono_scale_eq K ℓ (fun i => p.1 i / ℓ, fun i => p.2 i / ℓ)]
    exact congrArg (weylMono K) (Prod.ext
      (funext fun i => (Nat.mul_div_cancel' (hz p hp i).1).symm)
      (funext fun i => (Nat.mul_div_cancel' (hz p hp i).2).symm))
  rw [hzeq]
  simp only [map_sum, map_smul, map_mul, map_prod, map_pow, hx, hd]

private lemma prime_iter_fixed_point {X : Type*} [Fintype X] {p : ℕ} (hp : p.Prime)
    (σ : X → X) (hσp : σ^[p] = id) (hndvd : ¬p ∣ Fintype.card X) :
    ∃ x : X, σ x = x := by
  classical
  by_contra hnone
  have hne : ∀ x : X, σ x ≠ x := fun x hx => hnone ⟨x, hx⟩
  have hiter_mod : ∀ (m : ℕ) (x : X), σ^[m] x = σ^[m % p] x := fun m x => by
    have hdiv := (Nat.div_add_mod m p).symm
    conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
    have hmul : ∀ k : ℕ, σ^[p * k] x = x := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, hσp, id, ih]
    rw [hmul]
  let orb : X → Finset X := fun x => (Finset.range p).image fun j => σ^[j] x
  have horb_card : ∀ x : X, (orb x).card = p := fun x => by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range p
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      by_contra hne_j
      have hfix : ∃ d : ℕ, 0 < d ∧ d < p ∧ σ^[d] x = x := by
        rcases lt_or_gt_of_ne hne_j with hlt | hgt
        · refine ⟨j₂ - j₁, by omega, by omega, ?_⟩
          have h1 := congrArg (σ^[p - j₂]) heq
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
            hiter_mod (p - j₂ + j₁), hiter_mod (p - j₂ + j₂)] at h1
          have hm1 : (p - j₂ + j₁) % p = p - (j₂ - j₁) :=
            (Nat.mod_eq_of_lt (by omega)).trans (by omega)
          have hm2 : (p - j₂ + j₂) % p = 0 := by
            rw [Nat.sub_add_cancel hj₂.le, Nat.mod_self]
          rw [hm1, hm2] at h1
          have h2 := congrArg (σ^[j₂ - j₁]) h1
          rw [← Function.iterate_add_apply, hiter_mod,
            show j₂ - j₁ + (p - (j₂ - j₁)) = p from by omega, Nat.mod_self] at h2
          exact h2.symm
        · refine ⟨j₁ - j₂, by omega, by omega, ?_⟩
          have h1 := congrArg (σ^[p - j₁]) heq.symm
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
            hiter_mod (p - j₁ + j₂), hiter_mod (p - j₁ + j₁)] at h1
          have hm1 : (p - j₁ + j₂) % p = p - (j₁ - j₂) :=
            (Nat.mod_eq_of_lt (by omega)).trans (by omega)
          have hm2 : (p - j₁ + j₁) % p = 0 := by
            rw [Nat.sub_add_cancel hj₁.le, Nat.mod_self]
          rw [hm1, hm2] at h1
          have h2 := congrArg (σ^[j₁ - j₂]) h1
          rw [← Function.iterate_add_apply, hiter_mod,
            show j₁ - j₂ + (p - (j₁ - j₂)) = p from by omega, Nat.mod_self] at h2
          exact h2.symm
      obtain ⟨d, hdpos, hdlt, hdfix⟩ := hfix
      have hdmul : ∀ k : ℕ, σ^[d * k] x = x := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hdfix, ih]
      have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hdpos hdlt)).symm
      have hex : ∃ k : ℕ, (d * k) % p = 1 := by
        let _ : Fact p.Prime := ⟨hp⟩
        let u : ZMod p := ((d : ZMod p))⁻¹
        refine ⟨u.val, ?_⟩
        have hu : ((d * u.val : ℕ) : ZMod p) = 1 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
          have hd_ne : (d : ZMod p) ≠ 0 := fun h0 =>
            Nat.not_dvd_of_pos_of_lt hdpos hdlt ((ZMod.natCast_eq_zero_iff d p).mp h0)
          exact mul_inv_cancel₀ hd_ne
        have := congrArg ZMod.val hu
        rw [ZMod.val_natCast, ZMod.val_one p] at this
        exact this
      obtain ⟨k, hk⟩ := hex
      have := hdmul k
      rw [hiter_mod, hk] at this
      exact hne x this
  have horb_eq_or_disj : ∀ x y : X, orb x = orb y ∨ Disjoint (orb x) (orb y) := fun x y => by
    by_cases hdisj : Disjoint (orb x) (orb y)
    · exact Or.inr hdisj
    · refine Or.inl ?_
      obtain ⟨z, hzx, hzy⟩ := Finset.not_disjoint_iff.mp hdisj
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hzx
      obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hzy
      have hsub : ∀ {a b : X} (k : ℕ), b = σ^[k] a → orb b ⊆ orb a := by
        intro a b k hba w hw
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
        rw [hba, ← Function.iterate_add_apply, hiter_mod]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))
      have hyx : y = σ^[(p - j₂ % p) + j₁] x := by
        have h1 := congrArg (σ^[p - j₂ % p]) heq
        rw [hiter_mod j₂ y, ← Function.iterate_add_apply,
          Nat.sub_add_cancel (Nat.mod_lt _ hp.pos).le, hσp, id, ← Function.iterate_add_apply] at h1
        exact h1
      exact (Finset.eq_of_subset_of_card_le (hsub _ hyx) (by rw [horb_card, horb_card])).symm
  have hdvd_union : ∀ S : Finset (Finset X),
      (∀ O ∈ S, O.card = p) → (∀ O₁ ∈ S, ∀ O₂ ∈ S, O₁ ≠ O₂ → Disjoint O₁ O₂) →
      p ∣ (S.biUnion id).card := fun S hcard hpw => by
    rw [Finset.card_biUnion (t := id) (fun O₁ h₁ O₂ h₂ hne => hpw O₁ h₁ O₂ h₂ hne)]
    exact Finset.dvd_sum fun O hO => by rw [id, hcard O hO]
  let allOrbs : Finset (Finset X) := Finset.univ.image orb
  have hunion : allOrbs.biUnion id = Finset.univ := by
    ext x
    simp only [allOrbs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id,
      iff_true]
    exact ⟨orb x, ⟨x, rfl⟩, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp.pos, rfl⟩⟩
  refine hndvd ?_
  rw [← Finset.card_univ, ← hunion]
  refine hdvd_union allOrbs ?_ ?_
  · intro O hO; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hO; exact horb_card x
  · intro O₁ h₁ O₂ h₂ hne'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h₂
    exact (horb_eq_or_disj x y).resolve_left hne'

private lemma exists_fixed_central_char_finite {K : Type*} [Field K] [Finite K]
    (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ] {n p : ℕ} (hp : p.Prime) (hpℓ : p ≠ ℓ)
    (gK : WeylAlgebra K n ≃ₐ[K] WeylAlgebra K n) (hgKp : gK.toRingHom ^ p = 1) :
    ∃ a b : Fin n → K, ∀ z : Subalgebra.center K (WeylAlgebra K n),
      centerEval K ℓ a b ⟨gK z.1, Subalgebra.mem_center_iff.mpr fun w => by
        have := congrArg gK (Subalgebra.mem_center_iff.mp z.2 (gK.symm w))
        simpa [map_mul] using this⟩ = centerEval K ℓ a b z := by
  let _ : Fintype K := Fintype.ofFinite K
  let Z := Subalgebra.center K (WeylAlgebra K n)
  have hgz : ∀ z : Z, gK z.1 ∈ Z := fun z => Subalgebra.mem_center_iff.mpr fun w => by
    have := congrArg gK (Subalgebra.mem_center_iff.mp z.2 (gK.symm w))
    simpa [map_mul] using this
  let gZ : Z →ₐ[K] Z :=
    { toFun := fun z => ⟨gK z.1, hgz z⟩
      map_one' := Subtype.ext (map_one gK)
      map_mul' := fun x y => Subtype.ext (map_mul gK x.1 y.1)
      map_zero' := Subtype.ext (map_zero gK)
      map_add' := fun x y => Subtype.ext (map_add gK x.1 y.1)
      commutes' := fun r => Subtype.ext (gK.commutes r) }
  let X := (Fin n → K) × (Fin n → K)
  let toChar : X ≃ (Z →ₐ[K] K) :=
    { toFun := fun ab => centerEval K ℓ ab.1 ab.2
      invFun := fun χ =>
        (fun i => χ ⟨weylX K i ^ ℓ, weylX_pow_char_mem_center K ℓ i⟩,
         fun i => χ ⟨weylD K i ^ ℓ, weylD_pow_char_mem_center K ℓ i⟩)
      left_inv := fun ab => Prod.ext
        (funext fun i => centerEval_weylX_pow K ℓ ab.1 ab.2 i)
        (funext fun i => centerEval_weylD_pow K ℓ ab.1 ab.2 i)
      right_inv := fun χ => center_algHom_ext ℓ
        (fun i => centerEval_weylX_pow K ℓ _ _ i)
        (fun i => centerEval_weylD_pow K ℓ _ _ i) }
  let σ : X → X := fun ab => toChar.symm ((toChar ab).comp gZ)
  have hσ_iter : ∀ (m : ℕ) (ab : X),
      toChar (σ^[m] ab) = (toChar ab).comp (gZ ^ m) := fun m => by
    induction m with
    | zero => intro ab; ext z; rfl
    | succ m ih =>
      intro ab
      rw [Function.iterate_succ_apply', toChar.apply_symm_apply, ih]
      ext z; rfl
  have hgZp : gZ ^ p = 1 := AlgHom.ext fun z => Subtype.ext <| by
    have hval : ∀ m : ℕ, ((gZ ^ m) z).1 = (gK.toRingHom ^ m) z.1 := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ', AlgHom.mul_apply, RingHom.coe_mul,
          Function.comp_apply]; exact congrArg gK ih
    rw [hval, hgKp]; rfl
  have hσp : σ^[p] = id := funext fun ab => toChar.injective <| by
    rw [hσ_iter, hgZp]; ext z; rfl
  let _ : Algebra (ZMod ℓ) K := (ZMod.castHom (dvd_refl ℓ) K).toAlgebra
  have hcardK : Fintype.card K = ℓ ^ Module.finrank (ZMod ℓ) K := by
    have := Module.card_eq_pow_finrank (K := ZMod ℓ) (V := K)
    simpa [ZMod.card ℓ] using this
  have hcardX : Fintype.card X = ℓ ^ (Module.finrank (ZMod ℓ) K * (n + n)) := by
    simp only [X, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hcardK, ← pow_mul, ← pow_add, mul_add]
  have hndvd : ¬p ∣ Fintype.card X := fun hdvd => by
    rw [hcardX] at hdvd
    have hℓ : ℓ.Prime := Fact.out
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow hdvd))
  obtain ⟨⟨a, b⟩, hab⟩ := prime_iter_fixed_point hp σ hσp hndvd
  refine ⟨a, b, fun z => ?_⟩
  have h1 : (toChar (a, b)).comp gZ = toChar (a, b) := by
    simpa only [σ, Equiv.apply_symm_apply] using congrArg toChar hab
  exact AlgHom.congr_fun h1 z

private lemma azumaya_weyl_quotient (F : Type*) [Field F] [IsAlgClosed F]
    (ℓ : ℕ) [Fact ℓ.Prime] [CharP F ℓ] {n : ℕ} (a b : Fin n → F) :
    ∃ (ρ : WeylAlgebra F n →ₐ[F] Matrix (Fin n → Fin ℓ) (Fin n → Fin ℓ) F),
      Function.Surjective ρ ∧
      (∀ w : WeylAlgebra F n, ρ w = 0 ↔
        w ∈ TwoSidedIdeal.span
          ((Set.range fun i : Fin n => weylX F i ^ ℓ - algebraMap F (WeylAlgebra F n) (a i)) ∪
           (Set.range fun i : Fin n => weylD F i ^ ℓ - algebraMap F (WeylAlgebra F n) (b i)))) ∧
      (∃ α β : Fin n → F, (∀ i, α i ^ ℓ = a i) ∧ (∀ i, β i ^ ℓ = b i) ∧
        (∀ i, ρ (weylX F i) =
          Matrix.of (fun μ ν : Fin n → Fin ℓ =>
            if (∀ j, j ≠ i → μ j = ν j) ∧ (ν i).1 + 1 = (μ i).1 then (1 : F) else 0) +
          algebraMap F _ (α i)) ∧
        (∀ i, ρ (weylD F i) =
          Matrix.of (fun μ ν : Fin n → Fin ℓ =>
            if (∀ j, j ≠ i → μ j = ν j) ∧ (μ i).1 + 1 = (ν i).1 then ((ν i).1 : F) else 0) +
          algebraMap F _ (β i))) := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  let Idx := Fin n → Fin ℓ
  have hα : ∀ i : Fin n, ∃ α : F, α ^ ℓ = a i := fun i =>
    IsAlgClosed.exists_pow_nat_eq (a i) hℓ.pos
  have hβ : ∀ i : Fin n, ∃ β : F, β ^ ℓ = b i := fun i =>
    IsAlgClosed.exists_pow_nat_eq (b i) hℓ.pos
  choose α hα using hα
  choose β hβ using hβ
  let S : Fin n → Matrix Idx Idx F := fun i μ ν =>
    if (∀ j : Fin n, j ≠ i → μ j = ν j) ∧ (ν i).1 + 1 = (μ i).1 then 1 else 0
  let T : Fin n → Matrix Idx Idx F := fun i μ ν =>
    if (∀ j : Fin n, j ≠ i → μ j = ν j) ∧ (μ i).1 + 1 = (ν i).1 then ((ν i).1 : F) else 0
  have hS_pow : ∀ (i : Fin n) (m : ℕ) (μ ν : Idx),
      (S i ^ m) μ ν =
        if (∀ j : Fin n, j ≠ i → μ j = ν j) ∧ (ν i).1 + m = (μ i).1 then 1 else 0 := by
    intro i m
    induction m with
    | zero =>
      intro μ ν
      simp only [pow_zero, Matrix.one_apply, add_zero]
      by_cases h : μ = ν
      · subst h; simp
      · rw [if_neg h, if_neg]
        rintro ⟨hne, heq⟩
        exact h (funext fun j => by
          by_cases hji : j = i
          · subst hji; exact Fin.ext heq.symm
          · exact hne j hji)
    | succ m ih =>
      intro μ ν
      rw [pow_succ', Matrix.mul_apply]
      simp only [ih, S, mul_boole]
      by_cases hcond : (∀ j, j ≠ i → μ j = ν j) ∧ (ν i).1 + (m + 1) = (μ i).1
      · rw [if_pos hcond]
        let ρ₀ : Idx := Function.update ν i ⟨(ν i).1 + m, by have := (μ i).2; omega⟩
        rw [Finset.sum_eq_single ρ₀]
        · have h1 : (∀ j, j ≠ i → μ j = ρ₀ j) ∧ (ρ₀ i).1 + 1 = (μ i).1 :=
            ⟨fun j hj => by simp [ρ₀, hj, hcond.1 j hj], by simp [ρ₀]; omega⟩
          have h2 : (∀ j, j ≠ i → ρ₀ j = ν j) ∧ (ν i).1 + m = (ρ₀ i).1 :=
            ⟨fun j hj => by simp [ρ₀, hj], by simp [ρ₀]⟩
          rw [if_pos h2, if_pos h1]
        · intro τ _ hne
          split_ifs with h1 h2
          · exfalso; refine hne (funext fun j => ?_)
            by_cases hji : j = i
            · subst hji; exact Fin.ext (by have := (μ j).2; simp [ρ₀]; omega)
            · simp [ρ₀, hji, h1.1 j hji]
          · rfl
          · rfl
        · exact fun hm => (hm (Finset.mem_univ _)).elim
      · rw [if_neg hcond]
        refine Finset.sum_eq_zero fun τ _ => ?_
        split_ifs with h1 h2
        · exfalso; exact hcond ⟨fun j hj => (h2.1 j hj).trans (h1.1 j hj), by omega⟩
        · rfl
        · rfl
  have hT_pow : ∀ (i : Fin n) (m : ℕ) (μ ν : Idx),
      (T i ^ m) μ ν =
        if (∀ j : Fin n, j ≠ i → μ j = ν j) ∧ (μ i).1 + m = (ν i).1 then
          ∏ r ∈ Finset.range m, (((μ i).1 + r + 1 : ℕ) : F)
        else 0 := by
    intro i m
    induction m with
    | zero =>
      intro μ ν
      simp only [pow_zero, Matrix.one_apply, add_zero, Finset.range_zero, Finset.prod_empty]
      by_cases h : μ = ν
      · subst h; simp
      · rw [if_neg h, if_neg]
        rintro ⟨hne, heq⟩
        exact h (funext fun j => if hji : j = i then hji ▸ Fin.ext heq else hne j hji)
    | succ m ih =>
      intro μ ν
      rw [pow_succ, Matrix.mul_apply]
      by_cases hcond : (∀ j, j ≠ i → μ j = ν j) ∧ (μ i).1 + (m + 1) = (ν i).1
      · rw [if_pos hcond]
        let τ₀ : Idx := Function.update μ i ⟨(μ i).1 + m, by have := (ν i).2; omega⟩
        rw [Finset.sum_eq_single τ₀]
        · have h1 : (∀ j, j ≠ i → μ j = τ₀ j) ∧ (μ i).1 + m = (τ₀ i).1 :=
            ⟨fun j hj => by simp [τ₀, hj], by simp [τ₀]⟩
          have h2 : (∀ j, j ≠ i → τ₀ j = ν j) ∧ (τ₀ i).1 + 1 = (ν i).1 :=
            ⟨fun j hj => by simp [τ₀, hj, hcond.1 j hj], by simp [τ₀]; omega⟩
          simp only [ih, T, if_pos h1, if_pos h2, Finset.prod_range_succ]
          exact congrArg _ (by rw [← hcond.2]; push_cast; ring)
        · intro τ _ hne
          simp only [ih, T]
          split_ifs with h1 h2
          · exfalso; refine hne (funext fun j => ?_)
            by_cases hji : j = i
            · subst hji; exact Fin.ext (by simp [τ₀]; omega)
            · simp [τ₀, hji, (h1.1 j hji).symm]
          all_goals simp only [mul_zero, zero_mul]
        · exact fun hm => (hm (Finset.mem_univ _)).elim
      · rw [if_neg hcond]
        refine Finset.sum_eq_zero fun τ _ => ?_
        simp only [ih, T]
        split_ifs with h1 h2
        · exfalso; exact hcond ⟨fun j hj => (h1.1 j hj).trans (h2.1 j hj), by omega⟩
        all_goals simp only [mul_zero, zero_mul]
  have hS_comm : ∀ i j : Fin n, S i * S j = S j * S i := fun i j => by
    by_cases hij : i = j
    · subst hij; rfl
    · ext μ ν
      rw [Matrix.mul_apply, Matrix.mul_apply]; dsimp only [S]; simp only [mul_boole]
      have hcalc : ∀ a b : Fin n, a ≠ b →
          (∑ τ : Idx, if (∀ m, m ≠ b → τ m = ν m) ∧ (ν b).1 + 1 = (τ b).1 then
            (if (∀ m, m ≠ a → μ m = τ m) ∧ (τ a).1 + 1 = (μ a).1 then (1 : F) else 0) else 0) =
          if (∀ m, m ≠ a → m ≠ b → μ m = ν m) ∧
            (ν a).1 + 1 = (μ a).1 ∧ (ν b).1 + 1 = (μ b).1 then 1 else 0 := by
        intro a b hab
        by_cases hc : (∀ m, m ≠ a → m ≠ b → μ m = ν m) ∧
            (ν a).1 + 1 = (μ a).1 ∧ (ν b).1 + 1 = (μ b).1
        · rw [if_pos hc]
          let τ₀ : Idx := Function.update ν b (μ b)
          rw [Finset.sum_eq_single τ₀]
          · have h1 : (∀ m, m ≠ b → τ₀ m = ν m) ∧ (ν b).1 + 1 = (τ₀ b).1 :=
              ⟨fun m hm => by simp [τ₀, hm], by simp [τ₀, hc.2.2]⟩
            have h2 : (∀ m, m ≠ a → μ m = τ₀ m) ∧ (τ₀ a).1 + 1 = (μ a).1 :=
              ⟨fun m hm => by
                by_cases hmb : m = b
                · subst hmb; simp [τ₀]
                · simp [τ₀, hmb, hc.1 m hm hmb],
               by simp [τ₀, hab, hc.2.1]⟩
            rw [if_pos h1, if_pos h2]
          · intro τ _ hne
            split_ifs with h1 h2
            · exfalso; refine hne (funext fun m => ?_)
              by_cases hmb : m = b
              · subst hmb; simp [τ₀, (h2.1 m hab.symm).symm]
              · simp [τ₀, hmb, h1.1 m hmb]
            · rfl
            · rfl
          · exact fun hm => (hm (Finset.mem_univ _)).elim
        · rw [if_neg hc]
          refine Finset.sum_eq_zero fun τ _ => ?_
          split_ifs with h1 h2
          · exfalso; refine hc ⟨fun m hma hmb => (h2.1 m hma).trans (h1.1 m hmb),
              by rw [← h1.1 a hab, h2.2], by rw [h2.1 b hab.symm, h1.2]⟩
          · rfl
          · rfl
      rw [hcalc i j hij, hcalc j i (Ne.symm hij)]
      by_cases h1 : (∀ m, m ≠ i → m ≠ j → μ m = ν m) ∧
          (ν i).1 + 1 = (μ i).1 ∧ (ν j).1 + 1 = (μ j).1
      · rw [if_pos h1, if_pos ⟨fun m hmj hmi => h1.1 m hmi hmj, h1.2.2, h1.2.1⟩]
      · rw [if_neg h1, if_neg fun h2 =>
          h1 ⟨fun m hmi hmj => h2.1 m hmj hmi, h2.2.2, h2.2.1⟩]
  have hT_comm : ∀ i j : Fin n, T i * T j = T j * T i := fun i j => by
    by_cases hij : i = j
    · subst hij; rfl
    · ext μ ν
      rw [Matrix.mul_apply, Matrix.mul_apply]; dsimp only [T]
      have hcalc : ∀ a b : Fin n, a ≠ b →
          (∑ τ : Idx, (if (∀ m, m ≠ a → μ m = τ m) ∧ (μ a).1 + 1 = (τ a).1 then
              ((τ a).1 : F) else 0) *
            (if (∀ m, m ≠ b → τ m = ν m) ∧ (τ b).1 + 1 = (ν b).1 then
              ((ν b).1 : F) else 0)) =
          if (∀ m, m ≠ a → m ≠ b → μ m = ν m) ∧
            (μ a).1 + 1 = (ν a).1 ∧ (μ b).1 + 1 = (ν b).1 then
            ((ν a).1 : F) * ((ν b).1 : F) else 0 := by
        intro a b hab
        by_cases hc : (∀ m, m ≠ a → m ≠ b → μ m = ν m) ∧
            (μ a).1 + 1 = (ν a).1 ∧ (μ b).1 + 1 = (ν b).1
        · rw [if_pos hc]
          let τ₀ : Idx := Function.update μ a (ν a)
          rw [Finset.sum_eq_single τ₀]
          · have h1 : (∀ m, m ≠ a → μ m = τ₀ m) ∧ (μ a).1 + 1 = (τ₀ a).1 :=
              ⟨fun m hm => by simp [τ₀, hm], by simp [τ₀, hc.2.1]⟩
            have h2 : (∀ m, m ≠ b → τ₀ m = ν m) ∧ (τ₀ b).1 + 1 = (ν b).1 :=
              ⟨fun m hm => by
                by_cases hma : m = a
                · subst hma; simp [τ₀]
                · simp [τ₀, hma, hc.1 m hma hm],
               by simp [τ₀, hab.symm, hc.2.2]⟩
            rw [if_pos h1, if_pos h2]; simp [τ₀]
          · intro τ _ hne
            split_ifs with h1 h2
            · exfalso; refine hne (funext fun m => ?_)
              by_cases hma : m = a
              · subst hma; simp [τ₀, h2.1 m hab]
              · simp [τ₀, hma, (h1.1 m hma).symm]
            · simp
            · simp
            · simp
          · exact fun hm => (hm (Finset.mem_univ _)).elim
        · rw [if_neg hc]
          refine Finset.sum_eq_zero fun τ _ => ?_
          split_ifs with h1 h2
          · exfalso; refine hc ⟨fun m hma hmb => (h1.1 m hma).trans (h2.1 m hmb),
              by rw [← h2.1 a hab, h1.2], by rw [h1.1 b hab.symm, h2.2]⟩
          · simp
          · simp
          · simp
      rw [hcalc i j hij, hcalc j i (Ne.symm hij)]
      by_cases h1 : (∀ m, m ≠ i → m ≠ j → μ m = ν m) ∧
          (μ i).1 + 1 = (ν i).1 ∧ (μ j).1 + 1 = (ν j).1
      · rw [if_pos h1, if_pos ⟨fun m hmj hmi => h1.1 m hmi hmj, h1.2.2, h1.2.1⟩, mul_comm]
      · rw [if_neg h1, if_neg fun h2 =>
          h1 ⟨fun m hmi hmj => h2.1 m hmj hmi, h2.2.2, h2.2.1⟩]
  have hTS : ∀ i j : Fin n, T i * S j = S j * T i + if i = j then 1 else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      ext μ ν
      rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply]
      dsimp only [S, T]
      have hts : (∑ τ : Idx, (if (∀ m, m ≠ i → μ m = τ m) ∧ (μ i).1 + 1 = (τ i).1 then
            ((τ i).1 : F) else 0) *
          (if (∀ m, m ≠ i → τ m = ν m) ∧ (ν i).1 + 1 = (τ i).1 then 1 else 0)) =
          if μ = ν ∧ (μ i).1 + 1 < ℓ then (((μ i).1 + 1 : ℕ) : F) else 0 := by
        by_cases hc : μ = ν ∧ (μ i).1 + 1 < ℓ
        · rcases hc with ⟨rfl, hlt⟩
          simp only [true_and, if_pos hlt]
          let τ₀ : Idx := Function.update μ i ⟨(μ i).1 + 1, hlt⟩
          rw [Finset.sum_eq_single τ₀]
          · have h1 : (∀ m, m ≠ i → μ m = τ₀ m) ∧ (μ i).1 + 1 = (τ₀ i).1 :=
              ⟨fun m hm => by simp [τ₀, hm], by simp [τ₀]⟩
            have h2 : (∀ m, m ≠ i → τ₀ m = μ m) ∧ (μ i).1 + 1 = (τ₀ i).1 :=
              ⟨fun m hm => by simp [τ₀, hm], by simp [τ₀]⟩
            rw [if_pos h1, if_pos h2, mul_one]; simp only [τ₀, Function.update_self]
          · intro τ _ hne
            split_ifs with h1 h2
            · exfalso; refine hne (funext fun m => ?_)
              by_cases hmi : m = i
              · subst hmi; exact Fin.ext (by simp [τ₀, ← h1.2])
              · simp [τ₀, hmi, (h1.1 m hmi).symm]
            · simp
            · simp
            · simp
          · exact fun hm => (hm (Finset.mem_univ _)).elim
        · rw [if_neg hc]
          refine Finset.sum_eq_zero fun τ _ => ?_
          split_ifs with h1 h2
          · exfalso; refine hc ⟨funext fun m => ?_, by rw [h1.2]; exact (τ i).2⟩
            by_cases hmi : m = i
            · subst hmi; exact Fin.ext (by omega)
            · exact (h1.1 m hmi).trans (h2.1 m hmi)
          · simp
          · simp
          · simp
      have hst : (∑ τ : Idx, (if (∀ m, m ≠ i → μ m = τ m) ∧ (τ i).1 + 1 = (μ i).1 then
            (1 : F) else 0) *
          (if (∀ m, m ≠ i → τ m = ν m) ∧ (τ i).1 + 1 = (ν i).1 then ((ν i).1 : F) else 0)) =
          if μ = ν ∧ 0 < (μ i).1 then ((μ i).1 : F) else 0 := by
        by_cases hc : μ = ν ∧ 0 < (μ i).1
        · rcases hc with ⟨rfl, hpos⟩
          simp only [true_and, if_pos hpos]
          let τ₀ : Idx := Function.update μ i ⟨(μ i).1 - 1, by have := (μ i).2; omega⟩
          rw [Finset.sum_eq_single τ₀]
          · have h1 : (∀ m, m ≠ i → μ m = τ₀ m) ∧ (τ₀ i).1 + 1 = (μ i).1 :=
              ⟨fun m hm => by simp [τ₀, hm], by simp [τ₀]; omega⟩
            have h2 : (∀ m, m ≠ i → τ₀ m = μ m) ∧ (τ₀ i).1 + 1 = (μ i).1 :=
              ⟨fun m hm => by simp [τ₀, hm], by simp [τ₀]; omega⟩
            rw [if_pos h1, if_pos h2, one_mul]
          · intro τ _ hne
            split_ifs with h1 h2
            · exfalso; refine hne (funext fun m => ?_)
              by_cases hmi : m = i
              · subst hmi; exact Fin.ext (by simp [τ₀]; omega)
              · simp [τ₀, hmi, (h1.1 m hmi).symm]
            · simp
            · simp
            · simp
          · exact fun hm => (hm (Finset.mem_univ _)).elim
        · rw [if_neg hc]
          refine Finset.sum_eq_zero fun τ _ => ?_
          split_ifs with h1 h2
          · exfalso; refine hc ⟨funext fun m => ?_, by omega⟩
            by_cases hmi : m = i
            · subst hmi; exact Fin.ext (by omega)
            · exact (h1.1 m hmi).trans (h2.1 m hmi)
          · simp
          · simp
          · simp
      rw [hts, hst]
      by_cases hμν : μ = ν
      · subst hμν
        simp only [true_and, ↓reduceIte]
        by_cases hlt : (μ i).1 + 1 < ℓ
        · rw [if_pos hlt]
          by_cases hpos : 0 < (μ i).1
          · rw [if_pos hpos]; push_cast; ring
          · have h0 : (μ i).1 = 0 := Nat.eq_zero_of_not_pos hpos
            simp [h0]
        · have heq : (μ i).1 + 1 = ℓ := by have := (μ i).2; omega
          have hpos : 0 < (μ i).1 := by have := hℓ.two_le; omega
          rw [if_neg hlt, if_pos hpos]
          have hcast : (((μ i).1 + 1 : ℕ) : F) = 0 := by rw [heq, CharP.cast_eq_zero]
          rw [Nat.cast_add, Nat.cast_one] at hcast
          change (0 : F) = (((μ i).1 : ℕ) : F) + 1
          exact hcast.symm
      · simp [hμν]
    · simp only [hij, ↓reduceIte, add_zero]
      ext μ ν
      rw [Matrix.mul_apply, Matrix.mul_apply]; dsimp only [S, T]
      have hts : (∑ τ : Idx, (if (∀ m, m ≠ i → μ m = τ m) ∧ (μ i).1 + 1 = (τ i).1 then
            ((τ i).1 : F) else 0) *
          (if (∀ m, m ≠ j → τ m = ν m) ∧ (ν j).1 + 1 = (τ j).1 then 1 else 0)) =
          if (∀ m, m ≠ i → m ≠ j → μ m = ν m) ∧
            (μ i).1 + 1 = (ν i).1 ∧ (ν j).1 + 1 = (μ j).1 then ((ν i).1 : F) else 0 := by
        by_cases hc : (∀ m, m ≠ i → m ≠ j → μ m = ν m) ∧
            (μ i).1 + 1 = (ν i).1 ∧ (ν j).1 + 1 = (μ j).1
        · rw [if_pos hc]
          let τ₀ : Idx := Function.update μ i (ν i)
          rw [Finset.sum_eq_single τ₀]
          · have h1 : (∀ m, m ≠ i → μ m = τ₀ m) ∧ (μ i).1 + 1 = (τ₀ i).1 :=
              ⟨fun m hm => by simp [τ₀, hm], by simp [τ₀, hc.2.1]⟩
            have h2 : (∀ m, m ≠ j → τ₀ m = ν m) ∧ (ν j).1 + 1 = (τ₀ j).1 :=
              ⟨fun m hm => by
                by_cases hmi : m = i
                · subst hmi; simp [τ₀]
                · simp [τ₀, hmi, hc.1 m hmi hm],
               by simp [τ₀, Ne.symm hij, hc.2.2]⟩
            rw [if_pos h1, if_pos h2, mul_one]; simp only [τ₀, Function.update_self]
          · intro τ _ hne
            split_ifs with h1 h2
            · exfalso; refine hne (funext fun m => ?_)
              by_cases hmi : m = i
              · subst hmi; simp [τ₀, h2.1 m hij]
              · simp [τ₀, hmi, (h1.1 m hmi).symm]
            · simp
            · simp
            · simp
          · exact fun hm => (hm (Finset.mem_univ _)).elim
        · rw [if_neg hc]
          refine Finset.sum_eq_zero fun τ _ => ?_
          split_ifs with h1 h2
          · exfalso; refine hc ⟨fun m hmi hmj => (h1.1 m hmi).trans (h2.1 m hmj),
              by rw [← h2.1 i hij, h1.2], by rw [h1.1 j (Ne.symm hij), h2.2]⟩
          · simp
          · simp
          · simp
      have hst : (∑ τ : Idx, (if (∀ m, m ≠ j → μ m = τ m) ∧ (τ j).1 + 1 = (μ j).1 then
            (1 : F) else 0) *
          (if (∀ m, m ≠ i → τ m = ν m) ∧ (τ i).1 + 1 = (ν i).1 then ((ν i).1 : F) else 0)) =
          if (∀ m, m ≠ i → m ≠ j → μ m = ν m) ∧
            (μ i).1 + 1 = (ν i).1 ∧ (ν j).1 + 1 = (μ j).1 then ((ν i).1 : F) else 0 := by
        by_cases hc : (∀ m, m ≠ i → m ≠ j → μ m = ν m) ∧
            (μ i).1 + 1 = (ν i).1 ∧ (ν j).1 + 1 = (μ j).1
        · rw [if_pos hc]
          let τ₀ : Idx := Function.update ν i (μ i)
          rw [Finset.sum_eq_single τ₀]
          · have h1 : (∀ m, m ≠ j → μ m = τ₀ m) ∧ (τ₀ j).1 + 1 = (μ j).1 :=
              ⟨fun m hm => by
                by_cases hmi : m = i
                · subst hmi; simp [τ₀]
                · simp [τ₀, hmi, hc.1 m hmi hm],
               by simp [τ₀, Ne.symm hij, hc.2.2]⟩
            have h2 : (∀ m, m ≠ i → τ₀ m = ν m) ∧ (τ₀ i).1 + 1 = (ν i).1 :=
              ⟨fun m hm => by simp [τ₀, hm], by simp [τ₀, hc.2.1]⟩
            rw [if_pos h1, if_pos h2, one_mul]
          · intro τ _ hne
            split_ifs with h1 h2
            · exfalso; refine hne (funext fun m => ?_)
              by_cases hmi : m = i
              · subst hmi; simp [τ₀, (h1.1 m hij).symm]
              · simp [τ₀, hmi, h2.1 m hmi]
            · simp
            · simp
            · simp
          · exact fun hm => (hm (Finset.mem_univ _)).elim
        · rw [if_neg hc]
          refine Finset.sum_eq_zero fun τ _ => ?_
          split_ifs with h1 h2
          · exfalso; refine hc ⟨fun m hmi hmj => (h1.1 m hmj).trans (h2.1 m hmi),
              by rw [h1.1 i hij, h2.2], by rw [← h2.1 j (Ne.symm hij), h1.2]⟩
          · simp
          · simp
          · simp
      rw [hts, hst]
  let fx : Fin n → Matrix Idx Idx F := fun i => S i + algebraMap F (Matrix Idx Idx F) (α i)
  let fd : Fin n → Matrix Idx Idx F := fun i => T i + algebraMap F (Matrix Idx Idx F) (β i)
  have hxx : ∀ i j, fx i * fx j = fx j * fx i := fun i j => by
    simp only [fx, add_mul, mul_add, hS_comm i j, Algebra.commutes (α i) (S j),
      Algebra.commutes (α j) (S i), ← map_mul, mul_comm (α i) (α j)]; abel
  have hdd : ∀ i j, fd i * fd j = fd j * fd i := fun i j => by
    simp only [fd, add_mul, mul_add, hT_comm i j, Algebra.commutes (β i) (T j),
      Algebra.commutes (β j) (T i), ← map_mul, mul_comm (β i) (β j)]; abel
  have hdx : ∀ i j, fd i * fx j = fx j * fd i + if i = j then 1 else 0 := fun i j => by
    simp only [fd, fx, add_mul, mul_add, hTS i j, Algebra.commutes (β i) (S j),
      Algebra.commutes (α j) (T i), ← map_mul, mul_comm (β i) (α j)]; abel
  let ρ : WeylAlgebra F n →ₐ[F] Matrix Idx Idx F := weylLift fx fd hxx hdd hdx
  have hS_im : ∀ i : Fin n, S i ∈ ρ.range := fun i =>
    ⟨weylX F i - algebraMap F _ (α i), by simp [ρ, fx, weylLift_weylX]⟩
  have hT_im : ∀ i : Fin n, T i ∈ ρ.range := fun i =>
    ⟨weylD F i - algebraMap F _ (β i), by simp [ρ, fd, weylLift_weylD]⟩
  have hSℓ : ∀ i : Fin n, S i ^ ℓ = 0 := fun i => Matrix.ext fun μ ν => by
    rw [hS_pow, Matrix.zero_apply, if_neg]
    rintro ⟨_, h⟩; have := (μ i).2; omega
  have hTℓ : ∀ i : Fin n, T i ^ ℓ = 0 := fun i => Matrix.ext fun μ ν => by
    rw [hT_pow, Matrix.zero_apply, if_neg]
    rintro ⟨_, h⟩; have := (ν i).2; omega
  let _ : Nonempty Idx := ⟨fun _ => ⟨0, hℓ.pos⟩⟩
  have _ : CharP (Matrix Idx Idx F) ℓ :=
    charP_of_injective_algebraMap (algebraMap F (Matrix Idx Idx F)).injective ℓ
  have hρXℓ : ∀ i : Fin n, ρ (weylX F i ^ ℓ) = algebraMap F (Matrix Idx Idx F) (a i) := fun i => by
    rw [map_pow, show ρ (weylX F i) = fx i from weylLift_weylX _ _ _ _ _ i]
    have hc : Commute (S i) (algebraMap F (Matrix Idx Idx F) (α i)) :=
      (Algebra.commutes (α i) (S i)).symm
    rw [add_pow_char_of_commute ℓ hc, hSℓ, zero_add, ← map_pow, hα]
  have hρDℓ : ∀ i : Fin n, ρ (weylD F i ^ ℓ) = algebraMap F (Matrix Idx Idx F) (b i) := fun i => by
    rw [map_pow, show ρ (weylD F i) = fd i from weylLift_weylD _ _ _ _ _ i]
    have hc : Commute (T i) (algebraMap F (Matrix Idx Idx F) (β i)) :=
      (Algebra.commutes (β i) (T i)).symm
    rw [add_pow_char_of_commute ℓ hc, hTℓ, zero_add, ← map_pow, hβ]
  let cfact : F := ∏ r ∈ Finset.range (ℓ - 1), ((r + 1 : ℕ) : F)
  have hcfact : cfact ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr => by
    rw [Finset.mem_range] at hr
    intro h0
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((CharP.cast_eq_zero_iff F ℓ _).mp h0)
  let Ecoord : Fin n → Fin ℓ → Fin ℓ → Matrix Idx Idx F := fun i u v =>
    cfact⁻¹ • (S i ^ u.1 * T i ^ (ℓ - 1) * S i ^ (ℓ - 1 - v.1))
  have hEcoord_apply : ∀ (i : Fin n) (u v : Fin ℓ) (μ ν : Idx),
      Ecoord i u v μ ν =
        if (∀ j, j ≠ i → μ j = ν j) ∧ μ i = u ∧ ν i = v then 1 else 0 := by
    intro i u v μ ν
    have hu := u.2; have hv := v.2
    have hmul1 : ∀ ρ₁ ρ₂ : Idx, (T i ^ (ℓ - 1) * S i ^ (ℓ - 1 - v.1)) ρ₁ ρ₂ =
        if (∀ j, j ≠ i → ρ₁ j = ρ₂ j) ∧ (ρ₁ i).1 = 0 ∧ ρ₂ i = v then cfact else 0 := by
      intro ρ₁ ρ₂
      rw [Matrix.mul_apply]
      by_cases hc : (∀ j, j ≠ i → ρ₁ j = ρ₂ j) ∧ (ρ₁ i).1 = 0 ∧ ρ₂ i = v
      · rw [if_pos hc]
        let τ₀ : Idx := Function.update ρ₁ i ⟨ℓ - 1, by omega⟩
        rw [Finset.sum_eq_single τ₀]
        · have h1 : (∀ j, j ≠ i → ρ₁ j = τ₀ j) ∧ (ρ₁ i).1 + (ℓ - 1) = (τ₀ i).1 :=
            ⟨fun j hj => by simp [τ₀, hj], by simp [τ₀, hc.2.1]⟩
          have h2 : (∀ j, j ≠ i → τ₀ j = ρ₂ j) ∧ (ρ₂ i).1 + (ℓ - 1 - v.1) = (τ₀ i).1 :=
            ⟨fun j hj => by simp [τ₀, hj, hc.1 j hj], by simp [τ₀, hc.2.2]; omega⟩
          rw [hT_pow, hS_pow, if_pos h1, if_pos h2, mul_one]; simp [hc.2.1, cfact]
        · intro τ _ hne
          simp only [hT_pow, hS_pow]
          split_ifs with h1 h2
          · exfalso; refine hne (funext fun j => ?_)
            by_cases hji : j = i
            · subst hji; exact Fin.ext (by simp [τ₀, ← h1.2, hc.2.1])
            · simp [τ₀, hji, (h1.1 j hji).symm]
          · simp
          · simp
          · simp
        · exact fun hm => (hm (Finset.mem_univ _)).elim
      · rw [if_neg hc]
        refine Finset.sum_eq_zero fun τ _ => ?_
        simp only [hT_pow, hS_pow]
        split_ifs with h1 h2
        · exfalso
          have hτ := (τ i).2
          refine hc ⟨fun j hj => (h1.1 j hj).trans (h2.1 j hj), by omega, Fin.ext (by omega)⟩
        · simp
        · simp
        · simp
    simp only [Ecoord, Matrix.smul_apply, smul_eq_mul, mul_assoc, Matrix.mul_apply, hS_pow, hmul1]
    by_cases hc : (∀ j, j ≠ i → μ j = ν j) ∧ μ i = u ∧ ν i = v
    · rw [if_pos hc]
      let τ₀ : Idx := Function.update ν i ⟨0, hℓ.pos⟩
      rw [Finset.sum_eq_single τ₀]
      · have h1 : (∀ j, j ≠ i → μ j = τ₀ j) ∧ (τ₀ i).1 + u.1 = (μ i).1 :=
          ⟨fun j hj => by simp [τ₀, hj, hc.1 j hj], by simp [τ₀, hc.2.1]⟩
        have h2 : (∀ j, j ≠ i → τ₀ j = ν j) ∧ (τ₀ i).1 = 0 ∧ ν i = v :=
          ⟨fun j hj => by simp [τ₀, hj], by simp [τ₀], hc.2.2⟩
        rw [if_pos h1, if_pos h2, one_mul, inv_mul_cancel₀ hcfact]
      · intro τ _ hne
        split_ifs with h1 h2
        · exfalso; refine hne (funext fun j => ?_)
          by_cases hji : j = i
          · subst hji; exact Fin.ext (by simp [τ₀, h2.2.1])
          · simp [τ₀, hji, h2.1 j hji]
        · simp
        · simp
        · simp
      · exact fun hm => (hm (Finset.mem_univ _)).elim
    · rw [if_neg hc]
      rw [Finset.sum_eq_zero, mul_zero]
      intro τ _
      split_ifs with h1 h2
      · exfalso
        exact hc ⟨fun j hj => (h1.1 j hj).trans (h2.1 j hj),
          Fin.ext (by omega), h2.2.2⟩
      · simp
      · simp
      · simp
  have hEcoord_im : ∀ i u v, Ecoord i u v ∈ ρ.range := fun i u v =>
    Subalgebra.smul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hS_im i) _) (Subalgebra.pow_mem _ (hT_im i) _))
      (Subalgebra.pow_mem _ (hS_im i) _)) _
  have hEcoord_comm : ∀ (u v : Idx) (i j : Fin n), i ≠ j →
      Commute (Ecoord i (u i) (v i)) (Ecoord j (u j) (v j)) := by
    intro u v i j hij
    change Ecoord i (u i) (v i) * Ecoord j (u j) (v j) =
      Ecoord j (u j) (v j) * Ecoord i (u i) (v i)
    ext ρ₁ ρ₂
    have hpair : ∀ a b : Fin n, a ≠ b →
        (Ecoord a (u a) (v a) * Ecoord b (u b) (v b)) ρ₁ ρ₂ =
          if (∀ m, m ≠ a → m ≠ b → ρ₁ m = ρ₂ m) ∧
            ρ₁ a = u a ∧ ρ₂ a = v a ∧ ρ₁ b = u b ∧ ρ₂ b = v b then 1 else 0 := by
      intro a b hab
      simp only [Matrix.mul_apply, hEcoord_apply, mul_boole]
      by_cases hc : (∀ m, m ≠ a → m ≠ b → ρ₁ m = ρ₂ m) ∧
          ρ₁ a = u a ∧ ρ₂ a = v a ∧ ρ₁ b = u b ∧ ρ₂ b = v b
      · rw [if_pos hc]
        let τ₀ : Idx := Function.update (Function.update ρ₂ a (v a)) b (u b)
        rw [Finset.sum_eq_single τ₀]
        · have h1 : (∀ m, m ≠ b → τ₀ m = ρ₂ m) ∧ τ₀ b = u b ∧ ρ₂ b = v b :=
            ⟨fun m hm => by
              by_cases hma : m = a
              · subst hma; simp [τ₀, hm, hc.2.2.1]
              · simp [τ₀, hm, hma],
             by simp [τ₀], hc.2.2.2.2⟩
          have h2 : (∀ m, m ≠ a → ρ₁ m = τ₀ m) ∧ ρ₁ a = u a ∧ τ₀ a = v a :=
            ⟨fun m hm => by
              by_cases hmb : m = b
              · subst hmb; simp [τ₀, hc.2.2.2.1]
              · simp [τ₀, hmb, hm, hc.1 m hm hmb],
             hc.2.1, by simp [τ₀, hab]⟩
          rw [if_pos h1, if_pos h2]
        · intro τ _ hne
          split_ifs with h1 h2
          · exfalso; refine hne (funext fun m => ?_)
            by_cases hmb : m = b
            · subst hmb; simp [τ₀, h1.2.1]
            · by_cases hma : m = a
              · subst hma; simp [τ₀, hmb, h2.2.2]
              · simp [τ₀, hmb, hma, h1.1 m hmb]
          · rfl
          · rfl
        · exact fun hm => (hm (Finset.mem_univ _)).elim
      · rw [if_neg hc]
        refine Finset.sum_eq_zero fun τ _ => ?_
        split_ifs with h1 h2
        · exfalso; exact hc ⟨fun m hma hmb => (h2.1 m hma).trans (h1.1 m hmb),
            h2.2.1, (h1.1 a hab).symm.trans h2.2.2,
            (h2.1 b hab.symm).trans h1.2.1, h1.2.2⟩
        · rfl
        · rfl
    rw [hpair i j hij, hpair j i hij.symm]
    exact if_congr ⟨fun ⟨h, h1, h2, h3, h4⟩ => ⟨fun m hj hi => h m hi hj, h3, h4, h1, h2⟩,
      fun ⟨h, h1, h2, h3, h4⟩ => ⟨fun m hi hj => h m hj hi, h3, h4, h1, h2⟩⟩ rfl rfl
  have hEcoord_set : ∀ (S₀ : Finset (Fin n)) (u v : Idx),
      (S₀ : Set (Fin n)).Pairwise
        (fun x y => Commute (Ecoord x (u x) (v x)) (Ecoord y (u y) (v y))) :=
    fun _ u v x _ y _ hxy => hEcoord_comm u v x y hxy
  have hunit_prod : ∀ (S₀ : Finset (Fin n)) (u v : Idx) (μ ν : Idx),
      (S₀.noncommProd (fun k => Ecoord k (u k) (v k)) (hEcoord_set S₀ u v)) μ ν =
        if (∀ j, j ∉ S₀ → μ j = ν j) ∧ (∀ j ∈ S₀, μ j = u j ∧ ν j = v j) then 1 else 0 := by
    intro S₀ u v
    induction S₀ using Finset.induction_on with
    | empty =>
      intro μ ν
      change (1 : Matrix Idx Idx F) μ ν = _
      rw [Matrix.one_apply]
      by_cases h : μ = ν
      · subst h; simp
      · rw [if_neg h, if_neg fun h' => h (funext fun j => h'.1 j (Finset.notMem_empty j))]
    | @insert i S₀ hi ih =>
      intro μ ν
      have hins := Finset.noncommProd_insert_of_notMem S₀ i (fun k => Ecoord k (u k) (v k))
        (hEcoord_set (insert i S₀) u v) hi
      rw [congrFun (congrFun hins μ) ν, Matrix.mul_apply]
      simp only [hEcoord_apply, ih, mul_boole]
      by_cases hc : (∀ j, j ∉ insert i S₀ → μ j = ν j) ∧
          (∀ j ∈ insert i S₀, μ j = u j ∧ ν j = v j)
      · rw [if_pos hc]
        let τ₀ : Idx := Function.update μ i (v i)
        rw [Finset.sum_eq_single τ₀]
        · have hci := hc.2 i (Finset.mem_insert_self i S₀)
          have h1 : (∀ j, j ∉ S₀ → τ₀ j = ν j) ∧ (∀ j ∈ S₀, τ₀ j = u j ∧ ν j = v j) :=
            ⟨fun j hj => by
              by_cases hji : j = i
              · subst hji; simp [τ₀, hci.2]
              · have hni : j ∉ insert i S₀ := fun h => (Finset.mem_insert.mp h).elim hji hj
                simp [τ₀, hji, hc.1 j hni],
             fun j hj => by
              have hji : j ≠ i := fun h => hi (h ▸ hj)
              simp [τ₀, hji, hc.2 j (Finset.mem_insert_of_mem hj)]⟩
          have h2 : (∀ j, j ≠ i → μ j = τ₀ j) ∧ μ i = u i ∧ τ₀ i = v i :=
            ⟨fun j hj => by simp [τ₀, hj], hci.1, by simp [τ₀]⟩
          rw [if_pos h2, if_pos h1]
        · intro τ _ hne
          split_ifs with h1 h2
          · exfalso; refine hne (funext fun j => ?_)
            by_cases hji : j = i
            · subst hji; simp [τ₀, h2.2.2]
            · simp [τ₀, hji, (h2.1 j hji).symm]
          · rfl
          · rfl
        · exact fun hm => (hm (Finset.mem_univ _)).elim
      · rw [if_neg hc]
        refine Finset.sum_eq_zero fun τ _ => ?_
        split_ifs with h1 h2
        · exfalso; refine hc ⟨fun j hj => ?_, fun j hj => ?_⟩
          · have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self i S₀)
            have hjS : j ∉ S₀ := fun h => hj (Finset.mem_insert_of_mem h)
            exact (h2.1 j hji).trans (h1.1 j hjS)
          · rcases Finset.mem_insert.mp hj with rfl | hjS
            · exact ⟨h2.2.1, (h1.1 j hi).symm.trans h2.2.2⟩
            · have hji : j ≠ i := fun h => hi (h ▸ hjS)
              exact ⟨(h2.1 j hji).trans (h1.2 j hjS).1, (h1.2 j hjS).2⟩
        · rfl
        · rfl
  have hsingle_im : ∀ u v : Idx, Matrix.single u v (1 : F) ∈ ρ.range := fun u v => by
    let P := (Finset.univ : Finset (Fin n)).noncommProd (fun i => Ecoord i (u i) (v i))
      (fun i _ j _ _ => by
        have := fun μ ν => hunit_prod {i, j} u v μ ν
        by_cases hij : i = j
        · subst hij; rfl
        · ext ρ₁ ρ₂
          simp only [Matrix.mul_apply, hEcoord_apply, mul_boole]
          have h1 := Finset.sum_congr (rfl : (Finset.univ : Finset Idx) = Finset.univ)
            fun τ _ => rfl (a := (0 : F))
          clear h1 this
          by_cases hc : (∀ m, m ≠ i → m ≠ j → ρ₁ m = ρ₂ m) ∧
              ρ₁ i = u i ∧ ρ₂ i = v i ∧ ρ₁ j = u j ∧ ρ₂ j = v j
          · have hev : ∀ a b : Fin n, a ≠ b →
                (∀ m, m ≠ a → m ≠ b → ρ₁ m = ρ₂ m) →
                ρ₁ a = u a → ρ₂ a = v a → ρ₁ b = u b → ρ₂ b = v b →
                (∑ τ : Idx, if (∀ m, m ≠ b → τ m = ρ₂ m) ∧ τ b = u b ∧ ρ₂ b = v b then
                  (if (∀ m, m ≠ a → ρ₁ m = τ m) ∧ ρ₁ a = u a ∧ τ a = v a then (1 : F) else 0)
                  else 0) = 1 := by
              intro a b hab hm ha1 ha2 hb1 hb2
              let τ₀ : Idx := Function.update ρ₂ b (u b)
              rw [Finset.sum_eq_single τ₀]
              · have p1 : (∀ m, m ≠ b → τ₀ m = ρ₂ m) ∧ τ₀ b = u b ∧ ρ₂ b = v b :=
                  ⟨fun m h => by simp [τ₀, h], by simp [τ₀], hb2⟩
                have p2 : (∀ m, m ≠ a → ρ₁ m = τ₀ m) ∧ ρ₁ a = u a ∧ τ₀ a = v a :=
                  ⟨fun m h => by
                    by_cases hmb : m = b
                    · subst hmb; simp [τ₀, hb1]
                    · simp [τ₀, hmb, hm m h hmb],
                   ha1, by simp [τ₀, hab, ha2]⟩
                rw [if_pos p1, if_pos p2]
              · intro τ _ hne
                split_ifs with q1 q2
                · exfalso; refine hne (funext fun m => ?_)
                  by_cases hmb : m = b
                  · subst hmb; simp [τ₀, q1.2.1]
                  · simp [τ₀, hmb, q1.1 m hmb]
                · rfl
                · rfl
              · exact fun h => (h (Finset.mem_univ _)).elim
            rw [hev i j hij hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2,
              hev j i (Ne.symm hij) (fun m h1 h2 => hc.1 m h2 h1)
                hc.2.2.2.1 hc.2.2.2.2 hc.2.1 hc.2.2.1]
          · have hzero : ∀ a b : Fin n, a ≠ b →
                ¬((∀ m, m ≠ a → m ≠ b → ρ₁ m = ρ₂ m) ∧
                  ρ₁ a = u a ∧ ρ₂ a = v a ∧ ρ₁ b = u b ∧ ρ₂ b = v b) →
                (∑ τ : Idx, if (∀ m, m ≠ b → τ m = ρ₂ m) ∧ τ b = u b ∧ ρ₂ b = v b then
                  (if (∀ m, m ≠ a → ρ₁ m = τ m) ∧ ρ₁ a = u a ∧ τ a = v a then (1 : F) else 0)
                  else 0) = 0 := by
              intro a b hab hnc
              refine Finset.sum_eq_zero fun τ _ => ?_
              split_ifs with q1 q2
              · exfalso; exact hnc ⟨fun m h1 h2 => (q2.1 m h1).trans (q1.1 m h2),
                  q2.2.1, (q1.1 a hab).symm.trans q2.2.2,
                  (q2.1 b hab.symm).trans q1.2.1, q1.2.2⟩
              · rfl
              · rfl
            rw [hzero i j hij hc, hzero j i (Ne.symm hij) fun h2 =>
              hc ⟨fun m h1 h3 => h2.1 m h3 h1, h2.2.2.2.1, h2.2.2.2.2, h2.2.1, h2.2.2.1⟩])
    have hPeq : P = Matrix.single u v 1 := Matrix.ext fun μ ν => by
      dsimp only [P]; rw [hunit_prod, Matrix.single_apply]
      by_cases h : μ = u ∧ ν = v
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h2 : ¬(u = μ ∧ v = ν) := fun ⟨e1, e2⟩ => h ⟨e1.symm, e2.symm⟩
        rw [if_neg h2, if_neg]
        rintro ⟨_, hall⟩
        exact h ⟨funext fun j => (hall j (Finset.mem_univ j)).1,
          funext fun j => (hall j (Finset.mem_univ j)).2⟩
    have hPmem : P ∈ ρ.range := by
      have hind : ∀ (S₀ : Finset (Fin n)) (hc),
          S₀.noncommProd (fun i => Ecoord i (u i) (v i)) hc ∈ ρ.range := fun S₀ => by
        induction S₀ using Finset.induction_on with
        | empty => intro _; exact Subalgebra.one_mem _
        | @insert i S₀ hi ih =>
          intro hc
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
          exact Subalgebra.mul_mem _ (hEcoord_im i (u i) (v i)) (ih _)
      exact hind Finset.univ _
    exact hPeq ▸ hPmem
  have hsurj : Function.Surjective ρ := fun X => by
    have hX : X = ∑ μ : Idx, ∑ ν : Idx, X μ ν • Matrix.single μ ν (1 : F) := by
      ext μ ν
      symm
      rw [Matrix.sum_apply]
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_boole]
      refine (Finset.sum_eq_single μ
        (fun x _ ha => Finset.sum_eq_zero fun y _ => if_neg fun h => ha h.1)
        (fun hm => (hm (Finset.mem_univ _)).elim)).trans ?_
      exact (Finset.sum_eq_single ν (fun y _ hb => if_neg fun h => hb h.2)
        (fun hm => (hm (Finset.mem_univ _)).elim)).trans (if_pos ⟨rfl, rfl⟩)
    have hmem : X ∈ ρ.range := by
      rw [hX]
      exact Subalgebra.sum_mem _ fun μ _ => Subalgebra.sum_mem _ fun ν _ =>
        Subalgebra.smul_mem _ (hsingle_im μ ν) _
    exact hmem
  let gens : Set (WeylAlgebra F n) :=
    (Set.range fun i : Fin n => weylX F i ^ ℓ - algebraMap F (WeylAlgebra F n) (a i)) ∪
    (Set.range fun i : Fin n => weylD F i ^ ℓ - algebraMap F (WeylAlgebra F n) (b i))
  let I : TwoSidedIdeal (WeylAlgebra F n) := TwoSidedIdeal.span gens
  have hI_sub_ker : ∀ w ∈ I, ρ w = 0 := by
    let K_id : TwoSidedIdeal (WeylAlgebra F n) := TwoSidedIdeal.mk' {w | ρ w = 0}
      (map_zero ρ)
      (fun {x y} hx hy => by change ρ (x + y) = 0; rw [map_add, hx, hy, add_zero])
      (fun {x} hx => by change ρ (-x) = 0; rw [map_neg, hx, neg_zero])
      (fun r {x} hx => by change ρ (r * x) = 0; rw [map_mul, hx, mul_zero])
      (fun {x} r hx => by change ρ (x * r) = 0; rw [map_mul, hx, zero_mul])
    have hle : I ≤ K_id := TwoSidedIdeal.span_le.mpr <| by
      rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · have hm : weylX F i ^ ℓ - algebraMap F _ (a i) ∈ K_id := by
          rw [TwoSidedIdeal.mem_mk']; change ρ _ = 0
          rw [map_sub, hρXℓ, AlgHom.commutes, sub_self]
        exact hm
      · have hm : weylD F i ^ ℓ - algebraMap F _ (b i) ∈ K_id := by
          rw [TwoSidedIdeal.mem_mk']; change ρ _ = 0
          rw [map_sub, hρDℓ, AlgHom.commutes, sub_self]
        exact hm
    intro w hw; have hm : w ∈ K_id := hle hw; rwa [TwoSidedIdeal.mem_mk'] at hm
  let Isub : Submodule F (WeylAlgebra F n) :=
    { carrier := {w | w ∈ I}
      add_mem' := fun ha hb => I.add_mem ha hb
      zero_mem' := I.zero_mem
      smul_mem' := fun r x hx => by
        rw [Algebra.smul_def]; exact I.mul_mem_left _ _ hx }
  let Q := WeylAlgebra F n ⧸ Isub
  let mkQ : WeylAlgebra F n →ₗ[F] Q := Submodule.mkQ Isub
  let redBasis : Idx × Idx → Q := fun μν =>
    mkQ (weylMono F (fun i => (μν.1 i).1, fun i => (μν.2 i).1))
  have hpow_mod_X : ∀ (i : Fin n) (m : ℕ),
      weylX F i ^ m - (a i ^ (m / ℓ)) • weylX F i ^ (m % ℓ) ∈ I := fun i m => by
    have hsp : weylX F i ^ m = (weylX F i ^ ℓ) ^ (m / ℓ) * weylX F i ^ (m % ℓ) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [hsp]
    have hq : ∀ q : ℕ, (weylX F i ^ ℓ) ^ q - algebraMap F (WeylAlgebra F n) (a i ^ q) ∈ I := by
      intro q
      induction q with
      | zero => simp [I.zero_mem]
      | succ q ih =>
        have h1 : weylX F i ^ ℓ - algebraMap F _ (a i) ∈ I :=
          TwoSidedIdeal.subset_span (Or.inl ⟨i, rfl⟩)
        have hrew : (weylX F i ^ ℓ) ^ (q + 1) - algebraMap F _ (a i ^ (q + 1)) =
            ((weylX F i ^ ℓ) ^ q - algebraMap F _ (a i ^ q)) * weylX F i ^ ℓ +
              algebraMap F _ (a i ^ q) * (weylX F i ^ ℓ - algebraMap F _ (a i)) := by
          simp [pow_succ, sub_mul, mul_sub]
        rw [hrew]
        exact I.add_mem (I.mul_mem_right _ _ ih) (I.mul_mem_left _ _ h1)
    rw [Algebra.smul_def, ← sub_mul]
    exact I.mul_mem_right _ _ (hq (m / ℓ))
  have hpow_mod_D : ∀ (i : Fin n) (m : ℕ),
      weylD F i ^ m - (b i ^ (m / ℓ)) • weylD F i ^ (m % ℓ) ∈ I := fun i m => by
    have hsp : weylD F i ^ m = (weylD F i ^ ℓ) ^ (m / ℓ) * weylD F i ^ (m % ℓ) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [hsp]
    have hq : ∀ q : ℕ, (weylD F i ^ ℓ) ^ q - algebraMap F (WeylAlgebra F n) (b i ^ q) ∈ I := by
      intro q
      induction q with
      | zero => simp [I.zero_mem]
      | succ q ih =>
        have h1 : weylD F i ^ ℓ - algebraMap F _ (b i) ∈ I :=
          TwoSidedIdeal.subset_span (Or.inr ⟨i, rfl⟩)
        have hrew : (weylD F i ^ ℓ) ^ (q + 1) - algebraMap F _ (b i ^ (q + 1)) =
            ((weylD F i ^ ℓ) ^ q - algebraMap F _ (b i ^ q)) * weylD F i ^ ℓ +
              algebraMap F _ (b i ^ q) * (weylD F i ^ ℓ - algebraMap F _ (b i)) := by
          simp [pow_succ, sub_mul, mul_sub]
        rw [hrew]
        exact I.add_mem (I.mul_mem_right _ _ ih) (I.mul_mem_left _ _ h1)
    rw [Algebra.smul_def, ← sub_mul]
    exact I.mul_mem_right _ _ (hq (m / ℓ))
  have hmono_mod : ∀ p : PBWIdx n, mkQ (weylMono F p) ∈ Submodule.span F (Set.range redBasis) := by
    intro p
    let cX : F := ∏ i : Fin n, a i ^ (p.1 i / ℓ)
    let cD : F := ∏ i : Fin n, b i ^ (p.2 i / ℓ)
    let μ : Idx := fun i => ⟨p.1 i % ℓ, Nat.mod_lt _ hℓ.pos⟩
    let ν : Idx := fun i => ⟨p.2 i % ℓ, Nat.mod_lt _ hℓ.pos⟩
    have hX := finProd_sub_mem_ideal I (fun i => weylX F i ^ p.1 i)
      (fun i => (a i ^ (p.1 i / ℓ)) • weylX F i ^ (p.1 i % ℓ)) (fun i => hpow_mod_X i (p.1 i))
    have hD := finProd_sub_mem_ideal I (fun i => weylD F i ^ p.2 i)
      (fun i => (b i ^ (p.2 i / ℓ)) • weylD F i ^ (p.2 i % ℓ)) (fun i => hpow_mod_D i (p.2 i))
    rw [finProd_smul] at hX hD
    have hdiff :
        weylMono F p - (cX * cD) • weylMono F (fun i => (μ i).1, fun i => (ν i).1) ∈ I := by
      have hrew : weylMono F p - (cX * cD) • weylMono F (fun i => (μ i).1, fun i => (ν i).1) =
          (finProd (fun i => weylX F i ^ p.1 i) -
              cX • finProd (fun i => weylX F i ^ (p.1 i % ℓ))) *
            finProd (fun i => weylD F i ^ p.2 i) +
          (cX • finProd (fun i => weylX F i ^ (p.1 i % ℓ))) *
            (finProd (fun i => weylD F i ^ p.2 i) -
              cD • finProd (fun i => weylD F i ^ (p.2 i % ℓ))) := by
        dsimp only [weylMono, μ, ν]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [mul_comm cD cX]; abel
      rw [hrew]
      exact I.add_mem (I.mul_mem_right _ _ hX) (I.mul_mem_left _ _ hD)
    have hmk : mkQ (weylMono F p) = (cX * cD) • redBasis (μ, ν) :=
      eq_of_sub_eq_zero (by
        rw [← map_smul, ← map_sub]
        exact (Submodule.Quotient.mk_eq_zero Isub).mpr hdiff)
    rw [hmk]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(μ, ν), rfl⟩)
  let spanMap : ((Idx × Idx) → F) →ₗ[F] Q :=
    { toFun := fun f => ∑ uv : Idx × Idx, f uv • redBasis uv
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by simp [Finset.smul_sum, mul_smul] }
  have hspan_surj : Function.Surjective spanMap := by
    intro q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective Isub q
    have hw : mkQ w ∈ Submodule.span F (Set.range redBasis) := by
      rw [weyl_eq_sum_pbw F w, Finsupp.sum, map_sum]
      exact Submodule.sum_mem _ fun p _ => by
        rw [map_smul]; exact Submodule.smul_mem _ _ (hmono_mod p)
    have hrange : LinearMap.range spanMap = Submodule.span F (Set.range redBasis) := by
      apply le_antisymm
      · rintro _ ⟨f, rfl⟩
        exact Submodule.sum_mem _ fun uv _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨uv, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨uv, rfl⟩
        refine ⟨Pi.single uv 1, ?_⟩
        change (∑ x : Idx × Idx, (Pi.single uv (1 : F) : Idx × Idx → F) x • redBasis x) =
          redBasis uv
        rw [Finset.sum_eq_single uv
          (fun x _ hx => by rw [Pi.single_eq_of_ne (M := fun _ => F) hx, zero_smul])
          (fun hm => (hm (Finset.mem_univ _)).elim),
          Pi.single_eq_same (M := fun _ => F), one_smul]
    rw [← hrange] at hw
    exact hw
  let ρbar : Q →ₗ[F] Matrix Idx Idx F := Submodule.liftQ Isub ρ.toLinearMap hI_sub_ker
  have hρbar_surj : Function.Surjective ρbar := fun X => by
    obtain ⟨w, rfl⟩ := hsurj X
    exact ⟨mkQ w, rfl⟩
  let _ : Module.Finite F Q := Module.Finite.of_surjective spanMap hspan_surj
  have hcomp_surj : Function.Surjective (ρbar.comp spanMap) := hρbar_surj.comp hspan_surj
  have hfr_eq : Module.finrank F ((Idx × Idx) → F) = Module.finrank F (Matrix Idx Idx F) := by
    simp [Module.finrank_matrix, Fintype.card_prod]
  have hcomp_inj : Function.Injective (ρbar.comp spanMap) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_eq).mpr hcomp_surj
  have hρbar_inj : Function.Injective ρbar := fun q₁ q₂ hq => by
    obtain ⟨f₁, rfl⟩ := hspan_surj q₁
    obtain ⟨f₂, rfl⟩ := hspan_surj q₂
    exact congrArg spanMap (hcomp_inj hq)
  refine ⟨ρ, hsurj, fun w => ⟨fun hw => ?_, fun hw => hI_sub_ker w hw⟩,
    ⟨α, β, hα, hβ, fun i => weylLift_weylX _ _ _ _ _ i,
      fun i => weylLift_weylD _ _ _ _ _ i⟩⟩
  have hq0 : mkQ w = 0 := hρbar_inj (by change ρ w = ρbar 0; rw [hw, map_zero])
  exact (Submodule.Quotient.mk_eq_zero Isub).mp hq0

private lemma skolem_noether_cyclic {F Idx : Type*} [Field F] [IsAlgClosed F]
    [Fintype Idx] [DecidableEq Idx] [Nonempty Idx] {p : ℕ} (hp : 0 < p)
    (gM : Matrix Idx Idx F →ₐ[F] Matrix Idx Idx F) (hgMp : gM.toRingHom ^ p = 1) :
    ∃ S : (Matrix Idx Idx F)ˣ, S ^ p = 1 ∧
      ∀ X : Matrix Idx Idx F,
        gM X = (S : Matrix Idx Idx F) * X * ((S⁻¹ : (Matrix Idx Idx F)ˣ) : Matrix Idx Idx F) := by
  classical
  let M := Matrix Idx Idx F
  obtain ⟨i₀⟩ := ‹Nonempty Idx›
  have hne0 : gM (Matrix.single i₀ i₀ 1) ≠ 0 := fun h0 => by
    have h1 : (1 : M) = ∑ i : Idx,
        Matrix.single i i₀ (1 : F) * Matrix.single i₀ i₀ 1 * Matrix.single i₀ i 1 := by
      have hterm : ∀ i : Idx,
          Matrix.single i i₀ (1 : F) * Matrix.single i₀ i₀ 1 * Matrix.single i₀ i 1 =
            Matrix.single i i 1 := fun i => by
        rw [Matrix.single_mul_single_same, one_mul, Matrix.single_mul_single_same, one_mul]
      simp_rw [hterm]; ext u v
      rw [Matrix.one_apply, Matrix.sum_apply]; simp only [Matrix.single_apply]
      by_cases huv : u = v
      · subst huv; simp
      · rw [if_neg huv]; exact (Finset.sum_eq_zero fun x _ =>
          if_neg fun h : x = u ∧ x = v => huv (h.1.symm.trans h.2)).symm
    have hg1 : gM 1 = 0 := by
      rw [h1, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_mul, map_mul, h0, mul_zero, zero_mul]
    rw [map_one] at hg1
    have h10 : (1 : F) = 0 := by simpa using congrFun (congrFun hg1 i₀) i₀
    exact one_ne_zero h10
  have hex : ∃ j₀ k₀ : Idx, gM (Matrix.single i₀ i₀ 1) j₀ k₀ ≠ 0 := by
    by_contra h
    exact hne0 (Matrix.ext fun j k => Classical.not_not.mp fun hne => h ⟨j, k, hne⟩)
  obtain ⟨j₀, k₀, hc₀⟩ := hex
  let c₀ : F := gM (Matrix.single i₀ i₀ 1) j₀ k₀
  let A : M := fun u v => gM (Matrix.single v i₀ 1) u k₀
  let B : M := fun v u => c₀⁻¹ * gM (Matrix.single i₀ v 1) j₀ u
  have hBA : B * A = 1 := by
    ext v w
    change (∑ x : Idx, c₀⁻¹ * gM (Matrix.single i₀ v 1) j₀ x *
      gM (Matrix.single w i₀ 1) x k₀) = (1 : Matrix Idx Idx F) v w
    simp only [mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, ← map_mul, Matrix.one_apply]
    by_cases hvw : v = w
    · subst hvw
      rw [Matrix.single_mul_single_same, one_mul, if_pos rfl]; exact inv_mul_cancel₀ hc₀
    · have h0m : (Matrix.single i₀ v (1 : F) * Matrix.single w i₀ 1) = 0 := by
        ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]
        simp only [Matrix.single_apply, mul_boole]
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with h1 h2
        · exact (hvw (h2.2.trans h1.1.symm)).elim
        · rfl
        · rfl
      rw [h0m, map_zero, Matrix.zero_apply, mul_zero, if_neg hvw]
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  have hgA : ∀ X : M, gM X * A = A * X := fun X => by
    ext u v
    have hXE : X * Matrix.single v i₀ 1 = ∑ m : Idx, X m v • Matrix.single m i₀ 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.sum_apply]
      simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_boole]
      rw [Finset.sum_eq_single v (fun x _ hx => if_neg fun h => hx h.1.symm)
          (fun hm => (hm (Finset.mem_univ _)).elim),
        Finset.sum_eq_single a (fun x _ hx => if_neg fun h => hx h.1)
          (fun hm => (hm (Finset.mem_univ _)).elim)]
      by_cases hb : i₀ = b <;> simp [hb]
    calc (gM X * A) u v = (gM X * gM (Matrix.single v i₀ 1)) u k₀ := rfl
      _ = gM (X * Matrix.single v i₀ 1) u k₀ := by rw [← map_mul]
      _ = (∑ m : Idx, X m v • gM (Matrix.single m i₀ 1)) u k₀ := by
            rw [hXE, map_sum]; simp only [map_smul]
      _ = (A * X) u v := by
            rw [Matrix.sum_apply, Matrix.mul_apply]
            simp only [A, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hconj : ∀ X : M, gM X = A * X * B := fun X => by
    rw [← hgA X, mul_assoc, hAB, mul_one]
  have hpow_conj : ∀ (m : ℕ) (X : M), (gM.toRingHom ^ m) X = A ^ m * X * B ^ m := fun m => by
    induction m with
    | zero => intro X; simp
    | succ m ih =>
      intro X
      rw [pow_succ', RingHom.coe_mul, Function.comp_apply]
      change gM _ = _; rw [ih, hconj, pow_succ', pow_succ]
      simp [mul_assoc]
  have hABp : A ^ p * B ^ p = 1 := by
    have : ∀ m : ℕ, A ^ m * B ^ m = 1 := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', pow_succ, mul_assoc, ← mul_assoc (A ^ m), ih, one_mul, hAB]
    exact this p
  have hAp_comm : ∀ X : M, A ^ p * X = X * A ^ p := fun X => by
    have h := hpow_conj p X
    rw [hgMp] at h
    change X = A ^ p * X * B ^ p at h
    calc A ^ p * X = (A ^ p * X * B ^ p) * A ^ p := by
          simp only [mul_assoc]; rw [mul_eq_one_comm.mp hABp, mul_one]
      _ = X * A ^ p := by rw [← h]
  let lam : F := (A ^ p) i₀ i₀
  have hAp_scalar : A ^ p = lam • (1 : M) := by
    ext u v
    have h := congrFun (congrFun (hAp_comm (Matrix.single v i₀ 1)) u) i₀
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    simp only [Matrix.single_apply, mul_boole, boole_mul] at h
    have hL : (∑ x : Idx, if v = x ∧ True then (A ^ p) u x else 0) = (A ^ p) u v := by
      rw [Finset.sum_eq_single v (fun x _ hx => if_neg fun hc => hx hc.1.symm)
        (fun hm => (hm (Finset.mem_univ v)).elim), if_pos ⟨rfl, trivial⟩]
    rw [hL] at h
    change (A ^ p) u v = lam * (1 : Matrix Idx Idx F) u v
    rw [Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      rw [Finset.sum_eq_single i₀ (fun x _ hx => if_neg fun hc => hx hc.2.symm)
        (fun hm => (hm (Finset.mem_univ i₀)).elim), if_pos ⟨rfl, rfl⟩] at h
      rw [if_pos rfl, mul_one]; exact h
    · rw [Finset.sum_eq_zero (fun x _ => if_neg fun hc => huv hc.1.symm)] at h
      rw [if_neg huv, mul_zero]; exact h
  have hlam_ne : lam ≠ 0 := fun h0 => by
    rw [hAp_scalar, h0, zero_smul, zero_mul] at hABp
    have h10 : (0 : Matrix Idx Idx F) i₀ i₀ = (1 : Matrix Idx Idx F) i₀ i₀ :=
      congrFun (congrFun hABp i₀) i₀
    simp only [Matrix.zero_apply, Matrix.one_apply, ↓reduceIte] at h10
    exact one_ne_zero h10.symm
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq lam hp
  have hμ_ne : μ ≠ 0 := fun h0 => hlam_ne (by rw [← hμ, h0, zero_pow hp.ne'])
  let S : Mˣ :=
    { val := μ⁻¹ • A
      inv := μ • B
      val_inv := by rw [smul_mul_smul_comm, inv_mul_cancel₀ hμ_ne, one_smul, hAB]
      inv_val := by rw [smul_mul_smul_comm, mul_inv_cancel₀ hμ_ne, one_smul, hBA] }
  refine ⟨S, Units.ext ?_, fun X => ?_⟩
  · change (μ⁻¹ • A) ^ p = 1
    rw [smul_pow, hAp_scalar, smul_smul, inv_pow, hμ, inv_mul_cancel₀ hlam_ne, one_smul]
  · change gM X = (μ⁻¹ • A) * X * (μ • B)
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hμ_ne,
      one_smul, hconj]

private lemma matrix_cyclic_contradiction {F Idx : Type*} [Field F] [IsAlgClosed F]
    [Fintype Idx] [DecidableEq Idx] [Nonempty Idx] {p : ℕ} [Fact p.Prime] (hpF : (p : F) ≠ 0)
    (gM : Matrix Idx Idx F →ₐ[F] Matrix Idx Idx F) (hgMp : gM.toRingHom ^ p = 1)
    {r' s t : ℕ} (hr' : 1 ≤ r')
    (D : CycSplitData p (p : F)⁻¹ gM.toRingHom hgMp r' s t) :
    p ∣ Fintype.card Idx := by
  classical
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let M := Matrix Idx Idx F
  obtain ⟨S, hSp, hconj⟩ := skolem_noether_cyclic hp.pos gM hgMp
  have hSp_val : (S : M) ^ p = 1 := by rw [← Units.val_pow_eq_pow_val, hSp, Units.val_one]
  have hconj_pow : ∀ (m : ℕ) (X : M),
      (S : M) ^ m * X = (gM.toRingHom ^ m) X * (S : M) ^ m := fun m => by
    induction m with
    | zero => intro X; simp
    | succ m ih =>
      intro X
      have h1 : ∀ Y : M, (S : M) * Y = gM Y * (S : M) := fun Y => by
        rw [hconj Y, mul_assoc, Units.inv_mul, mul_one]
      calc (S : M) ^ (m + 1) * X = (S : M) * ((S : M) ^ m * X) := by rw [pow_succ', mul_assoc]
        _ = (S : M) * ((gM.toRingHom ^ m) X) * (S : M) ^ m := by rw [ih, mul_assoc]
        _ = (gM.toRingHom ^ (m + 1)) X * (S : M) ^ (m + 1) := by
            have hg : gM ((gM.toRingHom ^ m) X) = (gM.toRingHom ^ (m + 1)) X := by
              rw [pow_succ']; rfl
            rw [h1 ((gM.toRingHom ^ m) X), hg, mul_assoc, ← pow_succ']
  let poly : Polynomial F := Polynomial.X ^ p - 1
  have hpoly_ne : poly ≠ 0 := fun h0 => by
    have h1 := congrArg (fun q => Polynomial.coeff q p) h0
    rw [Polynomial.coeff_zero] at h1
    simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
      Polynomial.coeff_one, if_neg hp.ne_zero, sub_zero] at h1
    exact one_ne_zero h1
  let roots : Finset F := poly.roots.toFinset
  have hmem_roots : ∀ ζ : F, ζ ∈ roots ↔ ζ ^ p = 1 := fun ζ => by
    simp only [roots, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot,
      poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      sub_eq_zero]
  have h1_mem : (1 : F) ∈ roots := (hmem_roots 1).mpr (one_pow p)
  have hnodup : poly.roots.Nodup := by
    refine Polynomial.nodup_roots ?_
    have hderiv : Polynomial.derivative poly = Polynomial.C (p : F) * Polynomial.X ^ (p - 1) := by
      simp [poly, Polynomial.derivative_X_pow]
    refine ⟨-1, Polynomial.C (p : F)⁻¹ * Polynomial.X, ?_⟩
    rw [hderiv]
    have hpm : (p - 1) + 1 = p := Nat.sub_add_cancel hp.pos
    calc -1 * (Polynomial.X ^ p - 1) +
          Polynomial.C (p : F)⁻¹ * Polynomial.X *
            (Polynomial.C (p : F) * Polynomial.X ^ (p - 1))
        = -(Polynomial.X ^ p) + 1 +
            (Polynomial.C (p : F)⁻¹ * Polynomial.C (p : F)) *
              (Polynomial.X ^ (p - 1) * Polynomial.X) := by ring
      _ = -(Polynomial.X ^ p) + 1 +
            Polynomial.C ((p : F)⁻¹ * (p : F)) * Polynomial.X ^ ((p - 1) + 1) := by
          rw [← Polynomial.C_mul, ← pow_succ]
      _ = 1 := by rw [inv_mul_cancel₀ hpF, map_one, one_mul, hpm]; ring
  have hcard_roots : roots.card = p := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      (IsAlgClosed.splits poly).natDegree_eq_card_roots.symm]
    simpa [poly] using Polynomial.natDegree_X_pow_sub_C (n := p) (r := (1 : F))
  let π : ∀ ζ : F, ζ ^ p = 1 → SkewGrp (cycAct p gM.toRingHom hgMp) →+* M := fun ζ hζ =>
    { toFun := fun x => ∑ u : Multiplicative (ZMod p),
        (ζ ^ (Multiplicative.toAdd u).val) • (x.coeff u * (S : M) ^ (Multiplicative.toAdd u).val)
      map_zero' := Finset.sum_eq_zero fun u _ => by
        change _ • ((0 : M) * _) = 0; rw [zero_mul, smul_zero]
      map_one' := by
        rw [Finset.sum_eq_single 1 (fun u _ hu => by
          have : (1 : SkewGrp (cycAct p gM.toRingHom hgMp)).coeff u = 0 := if_neg hu
          rw [this, zero_mul, smul_zero]) (fun hm => (hm (Finset.mem_univ 1)).elim)]
        have : (1 : SkewGrp (cycAct p gM.toRingHom hgMp)).coeff 1 = 1 := if_pos rfl
        rw [this, toAdd_one, ZMod.val_zero, pow_zero, pow_zero, one_mul, one_smul]
      map_add' := fun x y => by
        change (∑ u, _ • ((x.coeff u + y.coeff u) * _)) = _
        simp [add_mul, smul_add, Finset.sum_add_distrib]
      map_mul' := fun x y => by
        change (∑ w : Multiplicative (ZMod p), (ζ ^ (Multiplicative.toAdd w).val) •
            ((∑ u, x.coeff u * (gM.toRingHom ^ (Multiplicative.toAdd u).val) (y.coeff (u⁻¹ * w))) *
              (S : M) ^ (Multiplicative.toAdd w).val)) = _
        simp_rw [Finset.sum_mul, Finset.smul_sum]
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        rw [← Equiv.sum_comp (Equiv.mulLeft u)]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hdiv := (Nat.div_add_mod
          ((Multiplicative.toAdd u).val + (Multiplicative.toAdd v).val) p).symm
        have hζeq : ζ ^ (Multiplicative.toAdd (u * v)).val =
            ζ ^ (Multiplicative.toAdd u).val * ζ ^ (Multiplicative.toAdd v).val := by
          rw [← pow_add, hdiv, pow_add, pow_mul, hζ, one_pow, one_mul, toAdd_mul, ZMod.val_add]
        have hSeq : (S : M) ^ (Multiplicative.toAdd (u * v)).val =
            (S : M) ^ (Multiplicative.toAdd u).val * (S : M) ^ (Multiplicative.toAdd v).val := by
          rw [← pow_add, hdiv, pow_add, pow_mul, hSp_val, one_pow, one_mul, toAdd_mul, ZMod.val_add]
        dsimp only [Equiv.coe_mulLeft]
        rw [inv_mul_cancel_left, hζeq, hSeq, smul_mul_smul_comm]
        refine congrArg ((ζ ^ (Multiplicative.toAdd u).val *
          ζ ^ (Multiplicative.toAdd v).val) • ·) ?_
        calc x.coeff u * (gM.toRingHom ^ (Multiplicative.toAdd u).val) (y.coeff v) *
              ((S : M) ^ (Multiplicative.toAdd u).val * (S : M) ^ (Multiplicative.toAdd v).val)
            = x.coeff u * ((gM.toRingHom ^ (Multiplicative.toAdd u).val) (y.coeff v) *
                (S : M) ^ (Multiplicative.toAdd u).val) *
                (S : M) ^ (Multiplicative.toAdd v).val := by simp [mul_assoc]
          _ = x.coeff u * (S : M) ^ (Multiplicative.toAdd u).val *
                (y.coeff v * (S : M) ^ (Multiplicative.toAdd v).val) := by
              rw [← hconj_pow]; simp [mul_assoc] }
  let eH := cycAvg p (p : F)⁻¹ gM.toRingHom hgMp
  have heH2 : eH * eH = eH := cycAvg_idem p (p : F)⁻¹ (mul_inv_cancel₀ hpF)
    gM.toRingHom hgMp (fun c => gM.commutes c)
  let P : roots → M := fun ζ => π ζ.1 ((hmem_roots ζ.1).mp ζ.2) eH
  have hP_eq : ∀ ζ : roots, P ζ =
      (p : F)⁻¹ • ∑ m ∈ Finset.range p, (ζ.1 ^ m) • (S : M) ^ m := fun ζ => by
    dsimp [P, π, eH, cycAvg]
    have h1 : ∀ u : Multiplicative (ZMod p),
        (ζ.1 ^ (Multiplicative.toAdd u).val) •
          (algebraMap F M (p : F)⁻¹ * (S : M) ^ (Multiplicative.toAdd u).val) =
        (p : F)⁻¹ • ((ζ.1 ^ (Multiplicative.toAdd u).val) •
          (S : M) ^ (Multiplicative.toAdd u).val) := fun u => by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_comm]
    refine (Finset.sum_congr rfl fun u _ => h1 u).trans ?_
    rw [← Finset.smul_sum]
    refine congrArg ((p : F)⁻¹ • ·) ?_
    let emb : Fin p ≃ Multiplicative (ZMod p) :=
      { toFun := fun j => Multiplicative.ofAdd (j.1 : ZMod p)
        invFun := fun u => ⟨(Multiplicative.toAdd u).val, ZMod.val_lt _⟩
        left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.2)
        right_inv := fun u => by
          change Multiplicative.ofAdd (((Multiplicative.toAdd u).val : ℕ) : ZMod p) = u
          rw [ZMod.natCast_zmod_val, ofAdd_toAdd] }
    rw [← emb.sum_comp, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (Multiplicative.toAdd (emb j)).val = j.1 := ZMod.val_natCast_of_lt j.2
    rw [hj]
  have hP_idem : ∀ ζ : roots, P ζ * P ζ = P ζ := fun ζ => by
    dsimp only [P]; rw [← map_mul, heH2]
  have hSP : ∀ ζ : roots, (S : M) * P ζ = ζ.1⁻¹ • P ζ ∧ P ζ * (S : M) = ζ.1⁻¹ • P ζ := by
    intro ζ
    have hζp : ζ.1 ^ p = 1 := (hmem_roots ζ.1).mp ζ.2
    have hζne : ζ.1 ≠ 0 := fun h0 => one_ne_zero (by rw [← hζp, h0, zero_pow hp.ne_zero])
    have hsum : ∑ m ∈ Finset.range p, (ζ.1 ^ m) • (S : M) ^ (m + 1) =
        ζ.1⁻¹ • ∑ m ∈ Finset.range p, (ζ.1 ^ m) • (S : M) ^ m := by
      have hpm1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      rw [Finset.smul_sum, ← hpm1, Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ']
      rw [hpm1]
      simp only [pow_zero, one_smul, hSp_val, smul_smul]
      have hterm : ∀ m : ℕ, ζ.1⁻¹ * ζ.1 ^ (m + 1) = ζ.1 ^ m := fun m => by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hζne, one_mul]
      have hlast : ζ.1 ^ (p - 1) = ζ.1⁻¹ :=
        mul_left_cancel₀ hζne (by
          rw [← pow_succ', Nat.sub_add_cancel hp.pos, hζp, mul_inv_cancel₀ hζne])
      simp_rw [hterm, hlast]
    refine ⟨?_, ?_⟩
    · rw [hP_eq, mul_smul_comm, Finset.mul_sum]
      simp_rw [mul_smul_comm, ← pow_succ', hsum, smul_comm (p : F)⁻¹]
    · rw [hP_eq, smul_mul_assoc, Finset.sum_mul]
      simp_rw [smul_mul_assoc, ← pow_succ, hsum, smul_comm (p : F)⁻¹]
  have hP_orth : ∀ ζ₁ ζ₂ : roots, ζ₁ ≠ ζ₂ → P ζ₁ * P ζ₂ = 0 := by
    intro ζ₁ ζ₂ hne
    have h1 : ζ₁.1⁻¹ • (P ζ₁ * P ζ₂) = ζ₂.1⁻¹ • (P ζ₁ * P ζ₂) := by
      calc ζ₁.1⁻¹ • (P ζ₁ * P ζ₂) = (P ζ₁ * (S : M)) * P ζ₂ := by rw [(hSP ζ₁).2, smul_mul_assoc]
        _ = P ζ₁ * ((S : M) * P ζ₂) := mul_assoc _ _ _
        _ = ζ₂.1⁻¹ • (P ζ₁ * P ζ₂) := by rw [(hSP ζ₂).1, mul_smul_comm]
    have hdiff : (ζ₁.1⁻¹ - ζ₂.1⁻¹) • (P ζ₁ * P ζ₂) = 0 := by
      rw [sub_smul, sub_eq_zero]; exact h1
    have hinv_ne : ζ₁.1⁻¹ - ζ₂.1⁻¹ ≠ 0 := fun h0 =>
      hne (Subtype.ext (inv_injective (sub_eq_zero.mp h0)))
    exact (smul_eq_zero.mp hdiff).resolve_left hinv_ne
  have hP_sum : (∑ ζ : roots, P ζ) = 1 := by
    have hex_nt : ∃ ζ₀ ∈ roots, ζ₀ ≠ 1 := by
      by_contra h
      have hsub : roots ⊆ {1} := fun ζ hζ =>
        Finset.mem_singleton.mpr (Classical.not_not.mp fun hne => h ⟨ζ, hζ, hne⟩)
      have := Finset.card_le_card hsub
      rw [hcard_roots, Finset.card_singleton] at this
      exact not_lt_of_ge this hp.one_lt
    obtain ⟨ζ₀, hζ₀, hζ₀ne⟩ := hex_nt
    have hζ₀p : ζ₀ ^ p = 1 := (hmem_roots ζ₀).mp hζ₀
    have hζ₀0 : ζ₀ ≠ 0 := fun h0 => one_ne_zero (by rw [← hζ₀p, h0, zero_pow hp.ne_zero])
    have hroot_sum : ∀ m ∈ Finset.range p,
        (∑ ζ : roots, ζ.1 ^ m) = if m = 0 then (p : F) else 0 := by
      intro m hm
      rw [Finset.mem_range] at hm
      by_cases hm0 : m = 0
      · subst hm0; simp [hcard_roots]
      · rw [if_neg hm0]
        have hpow_ne : ζ₀ ^ m ≠ 1 := fun h1 => by
          have hpos : 0 < m := Nat.pos_of_ne_zero hm0
          let u : ZMod p := ((m : ZMod p))⁻¹
          have hmu : ((m * u.val : ℕ) : ZMod p) = 1 := by
            rw [Nat.cast_mul, ZMod.natCast_zmod_val]
            exact mul_inv_cancel₀ fun h0 =>
              Nat.not_dvd_of_pos_of_lt hpos hm ((ZMod.natCast_eq_zero_iff m p).mp h0)
          have hmod : (m * u.val) % p = 1 := by
            have := congrArg ZMod.val hmu
            rwa [ZMod.val_natCast, ZMod.val_one p] at this
          have hdiv := (Nat.div_add_mod (m * u.val) p).symm
          have hmul1 : ζ₀ ^ (m * u.val) = 1 := by rw [pow_mul, h1, one_pow]
          rw [hdiv, hmod, pow_add, pow_one, pow_mul, hζ₀p, one_pow, one_mul] at hmul1
          exact hζ₀ne hmul1
        let mulZ : roots ≃ roots :=
          { toFun := fun ζ => ⟨ζ₀ * ζ.1, (hmem_roots _).mpr
              (by rw [mul_pow, hζ₀p, (hmem_roots ζ.1).mp ζ.2, one_mul])⟩
            invFun := fun ζ => ⟨ζ₀⁻¹ * ζ.1, (hmem_roots _).mpr
              (by rw [mul_pow, inv_pow, hζ₀p, inv_one, (hmem_roots ζ.1).mp ζ.2, one_mul])⟩
            left_inv := fun ζ => Subtype.ext (inv_mul_cancel_left₀ hζ₀0 ζ.1)
            right_inv := fun ζ => Subtype.ext (mul_inv_cancel_left₀ hζ₀0 ζ.1) }
        have hscale : ζ₀ ^ m * (∑ ζ : roots, ζ.1 ^ m) = ∑ ζ : roots, ζ.1 ^ m := by
          rw [Finset.mul_sum]
          conv_rhs => rw [← mulZ.sum_comp]
          exact Finset.sum_congr rfl fun ζ _ => (mul_pow ζ₀ ζ.1 m).symm
        have hsub : (ζ₀ ^ m - 1) * (∑ ζ : roots, ζ.1 ^ m) = 0 := by
          rw [sub_mul, one_mul, sub_eq_zero]; exact hscale
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hpow_ne)
    simp_rw [hP_eq, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    rw [Finset.sum_eq_single 0]
    · have h0 := hroot_sum 0 (Finset.mem_range.mpr hp.pos)
      rw [if_pos rfl] at h0; simp only [pow_zero] at h0
      simp only [pow_zero, h0, smul_smul, inv_mul_cancel₀ hpF, one_smul]
    · intro m hm hm0
      have h0 := hroot_sum m hm; rw [if_neg hm0] at h0; rw [h0, zero_smul]
    · exact fun hm => (hm (Finset.mem_range.mpr hp.pos)).elim
  let Vspace := Idx → F
  let rangeP : roots → Submodule F Vspace := fun ζ => LinearMap.range (Matrix.toLin' (P ζ))
  let d : roots → ℕ := fun ζ => Module.finrank F (rangeP ζ)
  have hsum_d : (∑ ζ : roots, d ζ) = Fintype.card Idx := by
    let decomp : (∀ ζ : roots, rangeP ζ) ≃ₗ[F] Vspace :=
      { toFun := fun f => ∑ ζ : roots, (f ζ).1
        invFun := fun v ζ => ⟨Matrix.toLin' (P ζ) v, ⟨v, rfl⟩⟩
        left_inv := fun f => funext fun ζ => Subtype.ext <| by
          change Matrix.toLin' (P ζ) (∑ η : roots, (f η).1) = (f ζ).1
          rw [map_sum, Finset.sum_eq_single ζ]
          · obtain ⟨w, hw⟩ := (f ζ).2
            rw [← hw, ← Matrix.toLin'_mul_apply, hP_idem]
          · intro η _ hne
            obtain ⟨w, hw⟩ := (f η).2
            rw [← hw, ← Matrix.toLin'_mul_apply, hP_orth ζ η hne.symm, map_zero,
              LinearMap.zero_apply]
          · exact fun hm => (hm (Finset.mem_univ ζ)).elim
        right_inv := fun v => by
          change (∑ ζ : roots, Matrix.toLin' (P ζ) v) = v
          rw [← LinearMap.sum_apply, ← map_sum, hP_sum, Matrix.toLin'_one, LinearMap.id_apply]
        map_add' := fun f g => by simp [Finset.sum_add_distrib]
        map_smul' := fun r f => by simp [Finset.smul_sum] }
    have := decomp.finrank_eq
    rwa [Module.finrank_pi_fintype, Module.finrank_pi] at this
  have hrel : ∀ ζ : roots, r' * Fintype.card Idx + s * d ζ = t * d ζ := by
    intro ζ
    let πζ := π ζ.1 ((hmem_roots ζ.1).mp ζ.2)
    let Uζ := D.U.map πζ
    let Vζ := D.V.map πζ
    let D₁ζ := (diagBlock r' s eH).map πζ
    let D₂ζ := (diagPure t eH).map πζ
    let W₁ := (Fin r' ⊕ Fin s) → Vspace
    let W₂ := Fin t → Vspace
    let actMat : ∀ {α β : Type} [Fintype α] [Fintype β],
        Matrix α β M → (β → Vspace) →ₗ[F] (α → Vspace) := fun {α β} _ _ A =>
      { toFun := fun w a => ∑ b : β, Matrix.toLin' (A a b) (w b)
        map_add' := fun w₁ w₂ => funext fun a => by
          simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
        map_smul' := fun c w => funext fun a => by
          simp only [Pi.smul_apply, map_smul, Finset.smul_sum]; rfl }
    have hact_comp : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
        (A : Matrix α β M) (B : Matrix β γ M) (w : γ → Vspace),
        actMat A (actMat B w) = actMat (A * B) w := fun A B w => funext fun a => by
      change (∑ b, Matrix.toLin' (A a b) (∑ c, Matrix.toLin' (B b c) (w c))) =
        ∑ c, Matrix.toLin' (∑ b, A a b * B b c) (w c)
      simp_rw [map_sum, LinearMap.sum_apply, ← Matrix.toLin'_mul_apply]
      exact Finset.sum_comm
    have hUV : Uζ * Vζ = D₁ζ := by rw [← Matrix.map_mul, D.uv]
    have hVU : Vζ * Uζ = D₂ζ := by rw [← Matrix.map_mul, D.vu]
    have hDU : D₁ζ * Uζ = Uζ := by rw [← Matrix.map_mul, D.du]
    have hDV : D₂ζ * Vζ = Vζ := by rw [← Matrix.map_mul, D.dv]
    let R₁ := LinearMap.range (actMat D₁ζ)
    let R₂ := LinearMap.range (actMat D₂ζ)
    let eqR : R₁ ≃ₗ[F] R₂ :=
      { toFun := fun x => ⟨actMat Vζ x.1, ⟨actMat Vζ x.1, by rw [hact_comp, hDV]⟩⟩
        invFun := fun y => ⟨actMat Uζ y.1, ⟨actMat Uζ y.1, by rw [hact_comp, hDU]⟩⟩
        left_inv := fun x => Subtype.ext <| by
          obtain ⟨w, hw⟩ := x.2
          change actMat Uζ (actMat Vζ x.1) = x.1
          rw [← hw, hact_comp, hUV, hact_comp, ← Matrix.map_mul]
          have hd : diagBlock r' s eH * diagBlock r' s eH = diagBlock r' s eH := by
            dsimp only [diagBlock]; rw [Matrix.diagonal_mul_diagonal]
            refine congrArg Matrix.diagonal (funext fun idx => ?_)
            rcases idx with _ | _
            · exact mul_one 1
            · exact heH2
          rw [hd]
        right_inv := fun y => Subtype.ext <| by
          obtain ⟨w, hw⟩ := y.2
          change actMat Vζ (actMat Uζ y.1) = y.1
          rw [← hw, hact_comp, hVU, hact_comp, ← Matrix.map_mul]
          have hd : diagPure t eH * diagPure t eH = diagPure t eH := by
            dsimp only [diagPure]; rw [Matrix.diagonal_mul_diagonal]
            exact congrArg Matrix.diagonal (funext fun _ => heH2)
          rw [hd]
        map_add' := fun x y => Subtype.ext (map_add (actMat Vζ) x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul (actMat Vζ) c x.1) }
    have hD₁_apply : ∀ (w : W₁) (idx : Fin r' ⊕ Fin s),
        actMat D₁ζ w idx = Sum.casesOn idx (fun a => w (Sum.inl a))
          (fun i => Matrix.toLin' (P ζ) (w (Sum.inr i))) := fun w idx => by
      change (∑ b, Matrix.toLin' (πζ (diagBlock r' s eH idx b)) (w b)) = _
      rw [Finset.sum_eq_single idx
        (fun b _ hb => by
          dsimp only [diagBlock]; rw [Matrix.diagonal_apply, if_neg hb.symm, map_zero, map_zero]
          rfl)
        (fun hm => (hm (Finset.mem_univ _)).elim)]
      dsimp only [diagBlock]; rw [Matrix.diagonal_apply, if_pos rfl]
      rcases idx with a | i
      · rw [map_one, Matrix.toLin'_one]; rfl
      · rfl
    have hD₂_apply : ∀ (w : W₂) (j : Fin t),
        actMat D₂ζ w j = Matrix.toLin' (P ζ) (w j) := fun w j => by
      change (∑ b, Matrix.toLin' (πζ (diagPure t eH j b)) (w b)) = _
      rw [Finset.sum_eq_single j
        (fun b _ hb => by
          dsimp only [diagPure]; rw [Matrix.diagonal_apply, if_neg hb.symm, map_zero, map_zero]
          rfl)
        (fun hm => (hm (Finset.mem_univ _)).elim)]
      dsimp only [diagPure]; rw [Matrix.diagonal_apply, if_pos rfl]
    let eq₁ : R₁ ≃ₗ[F] ((Fin r' → Vspace) × (Fin s → rangeP ζ)) :=
      { toFun := fun x =>
          (fun a => x.1 (Sum.inl a),
           fun i => ⟨x.1 (Sum.inr i), by
             obtain ⟨w, hw⟩ := x.2
             exact ⟨w (Sum.inr i), (hD₁_apply w (Sum.inr i)).symm.trans
               (congrFun hw (Sum.inr i))⟩⟩)
        invFun := fun fg =>
          ⟨fun idx => Sum.casesOn idx fg.1 (fun i => (fg.2 i).1),
           ⟨fun idx => Sum.casesOn idx fg.1 (fun i => (fg.2 i).1), funext fun idx => by
             rw [hD₁_apply]
             rcases idx with a | i
             · rfl
             · obtain ⟨v, hv⟩ := (fg.2 i).2
               change Matrix.toLin' (P ζ) (fg.2 i).1 = (fg.2 i).1
               rw [← hv, ← Matrix.toLin'_mul_apply, hP_idem]⟩⟩
        left_inv := fun x => Subtype.ext (funext fun idx => by rcases idx with _ | _ <;> rfl)
        right_inv := fun fg => Prod.ext rfl (funext fun _ => Subtype.ext rfl)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eq₂ : R₂ ≃ₗ[F] (Fin t → rangeP ζ) :=
      { toFun := fun y j => ⟨y.1 j, by
          obtain ⟨w, hw⟩ := y.2
          exact ⟨w j, (hD₂_apply w j).symm.trans (congrFun hw j)⟩⟩
        invFun := fun f => ⟨fun j => (f j).1, ⟨fun j => (f j).1, funext fun j => by
          rw [hD₂_apply]
          obtain ⟨v, hv⟩ := (f j).2
          change Matrix.toLin' (P ζ) (f j).1 = (f j).1
          rw [← hv, ← Matrix.toLin'_mul_apply, hP_idem]⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => funext fun _ => Subtype.ext rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hfr := (eq₁.symm.trans (eqR.trans eq₂)).finrank_eq
    simpa [Vspace, d, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi] using hfr
  have hsum_rel : ∑ ζ : roots, (r' * Fintype.card Idx + s * d ζ) = ∑ ζ : roots, t * d ζ :=
    Finset.sum_congr rfl fun ζ _ => hrel ζ
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    hcard_roots, smul_eq_mul, ← Finset.mul_sum, hsum_d] at hsum_rel
  have hN_pos : 0 < Fintype.card Idx := Fintype.card_pos
  have ht_eq : t = p * r' + s := Nat.eq_of_mul_eq_mul_right hN_pos (by linarith)
  have h1 := hrel ⟨1, h1_mem⟩
  rw [ht_eq] at h1
  have hr1 : r' * Fintype.card Idx = r' * (p * d ⟨1, h1_mem⟩) := by linarith
  have hdiv : Fintype.card Idx = p * d ⟨1, h1_mem⟩ :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by omega)) hr1
  exact ⟨d ⟨1, h1_mem⟩, hdiv⟩

private lemma char_p_fixed_char_obstruction {K : Type*} [Field K]
    (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ] {n p : ℕ} (_ : 1 ≤ n) [Fact p.Prime] (hpℓ : p ≠ ℓ)
    (gK : WeylAlgebra K n ≃ₐ[K] WeylAlgebra K n) (hgKp : gK.toRingHom ^ p = 1)
    (a b : Fin n → K)
    (hfix : ∀ z : Subalgebra.center K (WeylAlgebra K n),
      centerEval K ℓ a b ⟨gK z.1, Subalgebra.mem_center_iff.mpr fun w => by
        have := congrArg gK (Subalgebra.mem_center_iff.mp z.2 (gK.symm w))
        simpa [map_mul] using this⟩ = centerEval K ℓ a b z)
    {r' s t : ℕ} (hr' : 1 ≤ r')
    (D : CycSplitData p (p : K)⁻¹ gK.toRingHom hgKp r' s t) : False := by
  have hp : p.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  let F := AlgebraicClosure K
  let _ : CharP F ℓ := charP_of_injective_algebraMap (algebraMap K F).injective ℓ
  let ι : K →+* F := algebraMap K F
  have hpF : (p : F) ≠ 0 := fun h0 =>
    hpℓ ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp ((CharP.cast_eq_zero_iff F ℓ p).mp h0)).symm
  let aF : Fin n → F := fun i => ι (a i)
  let bF : Fin n → F := fun i => ι (b i)
  obtain ⟨ρ, hρ_surj, hρ_ker, -⟩ := azumaya_weyl_quotient F ℓ aF bF
  let fxF : Fin n → WeylAlgebra F n := fun i => weylMapRingHom ι (gK (weylX K i))
  let fdF : Fin n → WeylAlgebra F n := fun i => weylMapRingHom ι (gK (weylD K i))
  have hxxF : ∀ i j, fxF i * fxF j = fxF j * fxF i := fun i j => by
    simp [fxF, ← map_mul, weylX_comm]
  have hddF : ∀ i j, fdF i * fdF j = fdF j * fdF i := fun i j => by
    simp [fdF, ← map_mul, weylD_comm]
  have hdxF : ∀ i j, fdF i * fxF j = fxF j * fdF i + if i = j then 1 else 0 := fun i j => by
    dsimp [fxF, fdF]
    rw [← map_mul, ← map_mul gK, weylD_mul_weylX, map_add, map_mul, map_add, map_mul]
    exact congrArg _ (by split_ifs <;> simp)
  let gF : WeylAlgebra F n →ₐ[F] WeylAlgebra F n := weylLift fxF fdF hxxF hddF hdxF
  have hintKF : ∀ w : WeylAlgebra K n,
      weylMapRingHom ι (gK w) = gF (weylMapRingHom ι w) := fun w =>
    weyl_induction (P := fun x => weylMapRingHom ι (gK x) = gF (weylMapRingHom ι x))
      (fun c => by rw [gK.commutes, weylMapRingHom_algebraMap, gF.commutes])
      (fun i => by simp [gF, fxF, weylLift_weylX, weylMapRingHom_weylX])
      (fun i => by simp [gF, fdF, weylLift_weylD, weylMapRingHom_weylD])
      (fun x y hx hy => by simp [map_add, hx, hy])
      (fun x y hx hy => by simp [map_mul, hx, hy]) w
  have hintKF_pow : ∀ (m : ℕ) (w : WeylAlgebra K n),
      weylMapRingHom ι ((gK.toRingHom ^ m) w) =
        (gF.toRingHom ^ m) (weylMapRingHom ι w) := fun m => by
    induction m with
    | zero => intro w; rfl
    | succ m ih =>
      intro w
      rw [pow_succ', pow_succ', RingHom.coe_mul, RingHom.coe_mul,
        Function.comp_apply, Function.comp_apply]
      change weylMapRingHom ι (gK _) = gF _; rw [hintKF, ih]
  have hgFp : gF.toRingHom ^ p = 1 := RingHom.ext <| by
    have hpow_eq : ∀ (m : ℕ) (w : WeylAlgebra F n), (gF ^ m) w = (gF.toRingHom ^ m) w := fun m => by
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro w; rw [pow_succ', pow_succ', AlgHom.mul_apply, RingHom.coe_mul,
          Function.comp_apply, ih]; rfl
    have ha : (gF ^ p : WeylAlgebra F n →ₐ[F] WeylAlgebra F n) = AlgHom.id F _ :=
      weyl_algHom_ext
        (fun i => by
          have h := hintKF_pow p (weylX K i)
          rw [weylMapRingHom_weylX, hgKp, ← hpow_eq] at h
          exact h.symm.trans (weylMapRingHom_weylX ι i))
        (fun i => by
          have h := hintKF_pow p (weylD K i)
          rw [weylMapRingHom_weylD, hgKp, ← hpow_eq] at h
          exact h.symm.trans (weylMapRingHom_weylD ι i))
    exact fun w => (hpow_eq p w).symm.trans (AlgHom.congr_fun ha w)
  have hcenter_eval_zero : ∀ z : Subalgebra.center K (WeylAlgebra K n),
      ρ (weylMapRingHom ι z.1) = algebraMap F _ (ι (centerEval K ℓ a b z)) := fun z => by
    have hρX : ∀ i : Fin n, ρ (weylX F i ^ ℓ) = algebraMap F _ (aF i) := fun i =>
      sub_eq_zero.mp <| by
        rw [← AlgHom.commutes ρ, ← map_sub]
        exact (hρ_ker _).mpr (TwoSidedIdeal.subset_span (Or.inl ⟨i, rfl⟩))
    have hρD : ∀ i : Fin n, ρ (weylD F i ^ ℓ) = algebraMap F _ (bF i) := fun i =>
      sub_eq_zero.mp <| by
        rw [← AlgHom.commutes ρ, ← map_sub]
        exact (hρ_ker _).mpr (TwoSidedIdeal.subset_span (Or.inr ⟨i, rfl⟩))
    have hz := (mem_weyl_center_iff K ℓ z.1).mp z.2
    have hzeq : z.1 = ∑ q ∈ (weylToPBW K z.1).support,
        weylToPBW K z.1 q • weylMono K
          (ℓ • (fun i => q.1 i / ℓ), ℓ • (fun i => q.2 i / ℓ)) := by
      conv_lhs => rw [weyl_eq_sum_pbw K z.1, Finsupp.sum]
      exact Finset.sum_congr rfl fun q hq => congrArg (weylToPBW K z.1 q • ·)
        (congrArg (weylMono K) (Prod.ext
          (funext fun i => (Nat.mul_div_cancel' (hz q hq i).1).symm)
          (funext fun i => (Nat.mul_div_cancel' (hz q hq i).2).symm)))
    have hzev : centerEval K ℓ a b z = ∑ q ∈ (weylToPBW K z.1).support,
        weylToPBW K z.1 q * ((∏ i, a i ^ (q.1 i / ℓ)) * (∏ i, b i ^ (q.2 i / ℓ))) := by
      simp [centerEval, centerEvalLin, Finsupp.sum]
    rw [hzev]; conv_lhs => rw [hzeq]
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Algebra.smul_def, map_mul, map_mul, weylMapRingHom_algebraMap, AlgHom.commutes,
      weylMapRingHom_weylMono,
      weylMono_scale_eq F ℓ (fun i => q.1 i / ℓ, fun i => q.2 i / ℓ),
      map_mul, finProd_map, finProd_map]
    refine congrArg (algebraMap F _ (ι (weylToPBW K z.1 q)) * ·) ?_
    have hX : finProd (fun i => ρ ((weylX F i ^ ℓ) ^ (q.1 i / ℓ))) =
        algebraMap F _ (∏ i, ι (a i) ^ (q.1 i / ℓ)) := by
      rw [← finProd_eq_prod, finProd_map]
      exact congrArg finProd (funext fun i => by rw [map_pow, hρX, ← map_pow])
    have hD : finProd (fun i => ρ ((weylD F i ^ ℓ) ^ (q.2 i / ℓ))) =
        algebraMap F _ (∏ i, ι (b i) ^ (q.2 i / ℓ)) := by
      rw [← finProd_eq_prod, finProd_map]
      exact congrArg finProd (funext fun i => by rw [map_pow, hρD, ← map_pow])
    rw [hX, hD, ← map_mul, ← map_mul]
    refine congrArg (algebraMap F (Matrix (Fin n → Fin ℓ) (Fin n → Fin ℓ) F)) ?_
    symm; rw [map_prod, map_prod]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => map_pow ι _ _)
      (Finset.prod_congr rfl fun i _ => map_pow ι _ _)
  have hker_inv : ∀ w : WeylAlgebra F n, ρ w = 0 → ρ (gF w) = 0 := by
    intro w hw
    have hwI := (hρ_ker w).mp hw
    let K_id : TwoSidedIdeal (WeylAlgebra F n) := TwoSidedIdeal.mk' {u | ρ (gF u) = 0}
      (by simp)
      (fun {x y} (hx : ρ (gF x) = 0) (hy : ρ (gF y) = 0) => by
        change ρ (gF (x + y)) = 0; rw [map_add, map_add, hx, hy, add_zero])
      (fun {x} (hx : ρ (gF x) = 0) => by
        change ρ (gF (-x)) = 0; rw [map_neg, map_neg, hx, neg_zero])
      (fun r {x} (hx : ρ (gF x) = 0) => by
        change ρ (gF (r * x)) = 0; rw [map_mul, map_mul, hx, mul_zero])
      (fun {x} r (hx : ρ (gF x) = 0) => by
        change ρ (gF (x * r)) = 0; rw [map_mul, map_mul, hx, zero_mul])
    have hle : TwoSidedIdeal.span
        ((Set.range fun i : Fin n => weylX F i ^ ℓ - algebraMap F (WeylAlgebra F n) (aF i)) ∪
         (Set.range fun i : Fin n => weylD F i ^ ℓ - algebraMap F (WeylAlgebra F n) (bF i))) ≤
        K_id := TwoSidedIdeal.span_le.mpr <| by
      rintro u (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine (show weylX F i ^ ℓ - algebraMap F _ (aF i) ∈ K_id ↔
            ρ (gF (weylX F i ^ ℓ - algebraMap F _ (aF i))) = 0 from by
            rw [TwoSidedIdeal.mem_mk']; rfl).mpr ?_
        let zK : Subalgebra.center K (WeylAlgebra K n) :=
          ⟨weylX K i ^ ℓ - algebraMap K _ (a i),
           Subalgebra.sub_mem _ (weylX_pow_char_mem_center K ℓ i)
             (Subalgebra.algebraMap_mem _ _)⟩
        have hzK : weylMapRingHom ι zK.1 = weylX F i ^ ℓ - algebraMap F _ (aF i) := by
          simp [zK, aF, weylMapRingHom_weylX, weylMapRingHom_algebraMap]
        change ρ (gF (weylX F i ^ ℓ - algebraMap F _ (aF i))) = 0
        rw [← hzK, ← hintKF]
        let gzK : Subalgebra.center K (WeylAlgebra K n) :=
          ⟨gK zK.1, Subalgebra.mem_center_iff.mpr fun v => by
            have := congrArg gK (Subalgebra.mem_center_iff.mp zK.2 (gK.symm v))
            simpa [map_mul] using this⟩
        change ρ (weylMapRingHom ι gzK.1) = 0
        rw [hcenter_eval_zero gzK, hfix zK]
        have h0 : centerEval K ℓ a b zK = 0 := by
          have hzK' : zK = ⟨weylX K i ^ ℓ, weylX_pow_char_mem_center K ℓ i⟩ -
              algebraMap K _ (a i) := rfl
          rw [hzK', map_sub, centerEval_weylX_pow, AlgHom.commutes, Algebra.algebraMap_self,
            RingHom.id_apply, sub_self]
        simp [h0]
      · refine (show weylD F i ^ ℓ - algebraMap F _ (bF i) ∈ K_id ↔
            ρ (gF (weylD F i ^ ℓ - algebraMap F _ (bF i))) = 0 from by
            rw [TwoSidedIdeal.mem_mk']; rfl).mpr ?_
        let zK : Subalgebra.center K (WeylAlgebra K n) :=
          ⟨weylD K i ^ ℓ - algebraMap K _ (b i),
           Subalgebra.sub_mem _ (weylD_pow_char_mem_center K ℓ i)
             (Subalgebra.algebraMap_mem _ _)⟩
        have hzK : weylMapRingHom ι zK.1 = weylD F i ^ ℓ - algebraMap F _ (bF i) := by
          simp [zK, bF, weylMapRingHom_weylD, weylMapRingHom_algebraMap]
        change ρ (gF (weylD F i ^ ℓ - algebraMap F _ (bF i))) = 0
        rw [← hzK, ← hintKF]
        let gzK : Subalgebra.center K (WeylAlgebra K n) :=
          ⟨gK zK.1, Subalgebra.mem_center_iff.mpr fun v => by
            have := congrArg gK (Subalgebra.mem_center_iff.mp zK.2 (gK.symm v))
            simpa [map_mul] using this⟩
        change ρ (weylMapRingHom ι gzK.1) = 0
        rw [hcenter_eval_zero gzK, hfix zK]
        have h0 : centerEval K ℓ a b zK = 0 := by
          have hzK' : zK = ⟨weylD K i ^ ℓ, weylD_pow_char_mem_center K ℓ i⟩ -
              algebraMap K _ (b i) := rfl
          rw [hzK', map_sub, centerEval_weylD_pow, AlgHom.commutes, Algebra.algebraMap_self,
            RingHom.id_apply, sub_self]
        simp [h0]
    have hm : w ∈ K_id := hle hwI; rwa [TwoSidedIdeal.mem_mk'] at hm
  choose sec hsec using hρ_surj
  have hgM_eq : ∀ w : WeylAlgebra F n, ρ (gF (sec (ρ w))) = ρ (gF w) := fun w =>
    sub_eq_zero.mp (by
      rw [← map_sub, ← map_sub]
      exact hker_inv _ (by rw [map_sub, hsec, sub_self]))
  let gM : Matrix (Fin n → Fin ℓ) (Fin n → Fin ℓ) F →ₐ[F]
      Matrix (Fin n → Fin ℓ) (Fin n → Fin ℓ) F :=
    { toFun := fun X => ρ (gF (sec X))
      map_one' := by simpa [map_one] using hgM_eq 1
      map_zero' := by simpa [map_zero] using hgM_eq 0
      map_add' := fun X Y => by
        obtain ⟨x, rfl⟩ : ∃ x, ρ x = X := ⟨sec X, hsec X⟩
        obtain ⟨y, rfl⟩ : ∃ y, ρ y = Y := ⟨sec Y, hsec Y⟩
        rw [← map_add, hgM_eq, hgM_eq, hgM_eq, map_add, map_add]
      map_mul' := fun X Y => by
        obtain ⟨x, rfl⟩ : ∃ x, ρ x = X := ⟨sec X, hsec X⟩
        obtain ⟨y, rfl⟩ : ∃ y, ρ y = Y := ⟨sec Y, hsec Y⟩
        rw [← map_mul, hgM_eq, hgM_eq, hgM_eq, map_mul, map_mul]
      commutes' := fun c => by
        simpa [AlgHom.commutes] using hgM_eq (algebraMap F _ c) }
  have hintM : ∀ w : WeylAlgebra F n, ρ (gF w) = gM (ρ w) := fun w => (hgM_eq w).symm
  have hintM_pow : ∀ (m : ℕ) (w : WeylAlgebra F n),
      ρ ((gF.toRingHom ^ m) w) = (gM.toRingHom ^ m) (ρ w) := fun m => by
    induction m with
    | zero => intro w; rfl
    | succ m ih =>
      intro w; rw [pow_succ', pow_succ', RingHom.coe_mul, RingHom.coe_mul,
        Function.comp_apply, Function.comp_apply]
      change ρ (gF _) = gM _; rw [hintM, ih]
  have hgMp : gM.toRingHom ^ p = 1 := RingHom.ext fun X => by
    obtain ⟨w, rfl⟩ : ∃ w, ρ w = X := ⟨sec X, hsec X⟩
    rw [← hintM_pow, hgFp]; rfl
  obtain ⟨DM⟩ := cycSplitData_map ι (ρ.toRingHom.comp (weylMapRingHom ι))
    (fun c => by simp [weylMapRingHom_algebraMap, AlgHom.commutes])
    p (p : K)⁻¹ gK.toRingHom hgKp gM.toRingHom hgMp
    (fun w => by simp [hintKF, hintM]) D
  have hpinvF : ι (p : K)⁻¹ = (p : F)⁻¹ := by simp [ι]
  rw [hpinvF] at DM
  let _ : Nonempty (Fin n → Fin ℓ) := ⟨fun _ => ⟨0, hℓ.pos⟩⟩
  have hdvd := matrix_cyclic_contradiction hpF gM hgMp hr' DM
  have hcard : Fintype.card (Fin n → Fin ℓ) = ℓ ^ n := by simp
  rw [hcard] at hdvd
  exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow hdvd))

/-! ## Module 5: Minimum Generators, Concrete Groups, Modular Contrast, and Right Modules -/

private lemma charZero_grothendieck_obstruction (k : Type*) [Field k] [CharZero k]
    {n : ℕ} (hn : 1 ≤ n)
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Finite G] [Nontrivial G]
    {r s t : ℕ} (hr : 1 ≤ r) :
    IsEmpty (((Fin r → WeylAlgebra k n) × (Fin s → invariantSubalgebra k n G))
      ≃ₗ[invariantSubalgebra k n G] (Fin t → invariantSubalgebra k n G)) := by
  let _ : Fintype G := Fintype.ofFinite G
  refine ⟨fun Φ => ?_⟩
  have htr := (hasFullTraceIdeal_charZero k n G).1
  obtain ⟨p, hp, g, _, hgp, r', _, hr', ⟨D⟩⟩ := restrict_to_cyclic_prime G htr hr Φ
  let _ : Fact p.Prime := hp
  obtain ⟨K, hFK, hFinK, ℓ, hℓ, hcharK, gK, hgKp, hpℓ, _, ⟨DK⟩⟩ :=
    descent_to_finite_field p g hgp D
  let _ : Field K := hFK
  let _ : Fintype K := hFinK
  let _ : Fact ℓ.Prime := hℓ
  let _ : CharP K ℓ := hcharK
  obtain ⟨a, b, hfix⟩ := exists_fixed_central_char_finite ℓ hp.out hpℓ gK hgKp
  exact char_p_fixed_char_obstruction ℓ hn hpℓ gK hgKp a b hfix hr' DK

private lemma not_module_free_of_obstruction {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n))
    (hfin : Module.Finite (invariantSubalgebra k n G) (WeylAlgebra k n))
    (hobs : ∀ t : ℕ, IsEmpty (((Fin 1 → WeylAlgebra k n) ×
        (Fin 0 → invariantSubalgebra k n G)) ≃ₗ[invariantSubalgebra k n G]
      (Fin t → invariantSubalgebra k n G))) :
    ¬Module.Free (invariantSubalgebra k n G) (WeylAlgebra k n) := by
  intro hfree
  let R := invariantSubalgebra k n G
  let _ : IsDomain (WeylAlgebra k n) := weyl_isDomain k n
  let _ : Module.Finite R (WeylAlgebra k n) := hfin
  let _ : Module.Free R (WeylAlgebra k n) := hfree
  let ι := Module.Free.ChooseBasisIndex R (WeylAlgebra k n)
  let b : Module.Basis ι R (WeylAlgebra k n) := Module.Free.chooseBasis R (WeylAlgebra k n)
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := WeylAlgebra k n)
  let suppAll : Finset ι := by
    classical exact S.biUnion fun w => (b.repr w).support
  have huniv : ∀ i : ι, i ∈ suppAll := fun i => by
    classical
    have hmem : b i ∈ Submodule.span R (S : Set (WeylAlgebra k n)) := hS.symm ▸ Submodule.mem_top
    have hsupp : ∀ w ∈ Submodule.span R (S : Set (WeylAlgebra k n)),
        ∀ j ∈ (b.repr w).support, j ∈ suppAll := fun w hw =>
      Submodule.span_induction
        (fun s hs j hj => Finset.mem_biUnion.mpr ⟨s, hs, hj⟩)
        (fun j hj => by simp at hj)
        (fun x y _ _ hx hy j hj =>
          (Finset.mem_union.mp (by rw [map_add] at hj; exact Finsupp.support_add hj)).elim
            (hx j) (hy j))
        (fun r x _ hx j hj => hx j (by rw [map_smul] at hj; exact Finsupp.support_smul hj)) hw
    exact hsupp (b i) hmem i (by simp)
  let _ : Fintype ι := ⟨suppAll, huniv⟩
  let eFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e1 : WeylAlgebra k n ≃ₗ[R] (Fin (Fintype.card ι) → R) :=
    b.equivFun.trans (LinearEquiv.funCongrLeft R R eFin.symm)
  let e0 : ((Fin 1 → WeylAlgebra k n) × (Fin 0 → R)) ≃ₗ[R] WeylAlgebra k n :=
    { toFun := fun p => p.1 0
      invFun := fun w => (fun _ => w, Fin.elim0)
      left_inv := fun p => Prod.ext (funext fun i => by rw [Subsingleton.elim i 0])
        (funext fun i => i.elim0)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (hobs (Fintype.card ι)).false (e0.trans e1)

private lemma min_generators_ge_card_succ_of_trace {k : Type*} [Field k] {n : ℕ}
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Fintype G]
    (htr : HasFullTraceIdeal k n G)
    (hnfree : ¬Module.Free (invariantSubalgebra k n G) (WeylAlgebra k n))
    {m : ℕ} (hgen : IsGeneratedByAtMost (invariantSubalgebra k n G) (WeylAlgebra k n) m) :
    Fintype.card G + 1 ≤ m := by
  classical
  let A := WeylAlgebra k n
  let R := invariantSubalgebra k n G
  let B := SkewGrp (autAct G)
  let e : B := skewAvg G
  let _ : IsDomain A := weyl_isDomain k n
  obtain ⟨hcard, L, u, v, huv⟩ := htr
  have he2 : e * e = e := skewAvg_idem G hcard
  have hinv_e : ∀ c : R, e * skewOfA (autAct G) c.1 * e = e * skewOfA (autAct G) c.1 := fun c => by
    dsimp only [e]; rw [← skewAvg_comm_inv G c, mul_assoc, he2, skewAvg_comm_inv G c]
  obtain ⟨S, hScard, hSspan⟩ := hgen
  let gvec : Fin m → A := fun j =>
    if hj : j.1 < S.card then (S.equivFin.symm ⟨j.1, hj⟩).1 else 0
  let pMap : (Fin m → R) →ₗ[R] A :=
    { toFun := fun f => ∑ j : Fin m, f j • gvec j
      map_add' := fun f₁ f₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum, mul_smul] }
  have hp_surj : Function.Surjective pMap := by
    have hrange : LinearMap.range pMap = ⊤ := top_unique fun w _ => by
      have hw : w ∈ Submodule.span R (S : Set A) := hSspan.symm ▸ Submodule.mem_top
      refine Submodule.span_induction (fun s hs => ?_) (LinearMap.range pMap).zero_mem
        (fun _ _ _ _ => (LinearMap.range pMap).add_mem)
        (fun c _ _ => (LinearMap.range pMap).smul_mem c) hw
      let idx := S.equivFin ⟨s, hs⟩
      let j₀ : Fin m := ⟨idx.1, lt_of_lt_of_le idx.2 hScard⟩
      refine ⟨Pi.single j₀ 1, ?_⟩
      simp only [pMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
      rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj])
        (fun hm => (hm (Finset.mem_univ j₀)).elim)]
      simp only [↓reduceIte, one_smul, gvec, j₀, dif_pos idx.2, Fin.eta]
      simp [idx]
    exact fun w => LinearMap.mem_range.mp (hrange.symm ▸ Submodule.mem_top)
  let _ : Module.Projective R A := (invariant_finite_and_projective G ⟨hcard, L, u, v, huv⟩).2
  obtain ⟨sMap, hps⟩ := Module.projective_lifting_property pMap LinearMap.id hp_surj
  have hsplit : ∀ w : A, ∑ j : Fin m, (sMap w j) • gvec j = w := fun w =>
    LinearMap.congr_fun hps w
  let a : Fin L → A := fun l => skewToRightA G (v l)
  let Pj : Fin m → B := fun j =>
    ∑ l : Fin L, u l * e * skewOfA (autAct G) (sMap (a l) j).1 * e
  let Qj : Fin m → B := fun j => e * skewOfA (autAct G) (gvec j)
  have hPje : ∀ j, Pj j * e = Pj j := fun j => by
    dsimp only [Pj]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, he2]
  have hPQ : (∑ j : Fin m, Pj j * Qj j) = 1 := by
    dsimp only [Pj, Qj]; simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hl : ∀ l : Fin L,
        (∑ j : Fin m, u l * e * skewOfA (autAct G) (sMap (a l) j).1 * e *
          (e * skewOfA (autAct G) (gvec j))) = u l * e * v l := fun l => by
      have ht : ∀ j : Fin m,
          u l * e * skewOfA (autAct G) (sMap (a l) j).1 * e *
            (e * skewOfA (autAct G) (gvec j)) =
            u l * e * skewOfA (autAct G) ((sMap (a l) j).1 * gvec j) := fun j => by
        calc _ = u l * (e * skewOfA (autAct G) (sMap (a l) j).1 * (e * e)) *
              skewOfA (autAct G) (gvec j) := by simp only [mul_assoc]
          _ = u l * (e * skewOfA (autAct G) (sMap (a l) j).1 * e) *
              skewOfA (autAct G) (gvec j) := by rw [he2]
          _ = _ := by rw [hinv_e (sMap (a l) j), map_mul]; simp only [mul_assoc]
      simp_rw [ht, ← Finset.mul_sum, ← map_sum]
      change u l * e * skewOfA (autAct G) (∑ j : Fin m, (sMap (a l) j) • gvec j) = _
      rw [hsplit (a l), mul_assoc, ← skewAvg_mul_eq_ofA G (v l), ← mul_assoc]
    simp_rw [hl]; exact huv
  let cG : k := (Fintype.card G : k)
  let sumG : B := ⟨fun _ => 1⟩
  have hsumG_e : sumG * e = sumG := skewGrp_ext fun g => by
    change (∑ h : G, (1 : A) * h.1 (algebraMap k A cG⁻¹)) = 1
    have ht : ∀ h : G, (1 : A) * h.1 (algebraMap k A cG⁻¹) = algebraMap k A cG⁻¹ := fun h => by
      rw [one_mul]; exact h.1.commutes cG⁻¹
    simp_rw [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← map_natCast (algebraMap k A), ← map_mul, mul_inv_cancel₀ hcard, map_one]
  have hxe_const : ∀ x : B, x * e = x → x = skewOfA (autAct G) (x.coeff 1) * sumG :=
    fun x hx => skewGrp_ext fun g => by
      rw [skewOfA_mul_coeff]
      change x.coeff g = x.coeff 1 * 1
      rw [mul_one, ← hx]
      change (∑ h : G, x.coeff h * h.1 (algebraMap k A cG⁻¹)) =
        ∑ h : G, x.coeff h * h.1 (algebraMap k A cG⁻¹)
      rfl
  let _ : Module A B := Module.compHom B (skewOfA (autAct G))
  let πB : (Fin m → A) →ₗ[A] B :=
    { toFun := fun f => ∑ j : Fin m, skewOfA (autAct G) (f j) * sumG * Qj j
      map_add' := fun f₁ f₂ => by simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun w f => by
        change (∑ j, skewOfA (autAct G) (w * f j) * sumG * Qj j) =
          skewOfA (autAct G) w * ∑ j, skewOfA (autAct G) (f j) * sumG * Qj j
        simp [map_mul, Finset.mul_sum, mul_assoc] }
  let σB : B →ₗ[A] (Fin m → A) :=
    { toFun := fun x j => (x * Pj j).coeff 1
      map_add' := fun x y => funext fun j => by
        change ((x + y) * Pj j).coeff 1 = (x * Pj j).coeff 1 + (y * Pj j).coeff 1
        rw [add_mul]; rfl
      map_smul' := fun w x => funext fun j => by
        change (skewOfA (autAct G) w * x * Pj j).coeff 1 = w * (x * Pj j).coeff 1
        rw [mul_assoc, skewOfA_mul_coeff] }
  have hπσ : ∀ x : B, πB (σB x) = x := fun x => by
    change (∑ j : Fin m, skewOfA (autAct G) ((x * Pj j).coeff 1) * sumG * Qj j) = x
    have ht : ∀ j : Fin m, skewOfA (autAct G) ((x * Pj j).coeff 1) * sumG = x * Pj j :=
      fun j => (hxe_const (x * Pj j) (by rw [mul_assoc, hPje])).symm
    simp_rw [ht, mul_assoc, ← Finset.mul_sum, hPQ, mul_one]
  let Ksub : Submodule A (Fin m → A) := LinearMap.ker πB
  let splitEquiv : (B × Ksub) ≃ₗ[A] (Fin m → A) :=
    { toFun := fun xk => σB xk.1 + xk.2.1
      invFun := fun f => (πB f, ⟨f - σB (πB f), by
        change πB (f - σB (πB f)) = 0
        rw [map_sub, hπσ, sub_self]⟩)
      left_inv := fun xk => Prod.ext
        (by dsimp; rw [map_add, hπσ, show πB xk.2.1 = 0 from xk.2.2, add_zero])
        (Subtype.ext (by
          dsimp; rw [map_add, hπσ, show πB xk.2.1 = 0 from xk.2.2, add_zero,
            add_sub_cancel_left]))
      right_inv := fun f => add_sub_cancel _ _
      map_add' := fun p q => by simp; abel
      map_smul' := fun w p => by
        change σB (w • p.1) + w • p.2.1 = w • (σB p.1 + p.2.1)
        rw [map_smul, smul_add] }
  let eG : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  let bEquiv : (Fin (Fintype.card G) → A) ≃ₗ[A] B :=
    { toFun := fun f => ⟨fun g => f (eG.symm g)⟩
      invFun := fun x i => x.coeff (eG i)
      left_inv := fun f => funext fun i => by simp
      right_inv := fun x => skewGrp_ext fun g => by simp
      map_add' := fun _ _ => skewGrp_ext fun _ => rfl
      map_smul' := fun w f => skewGrp_ext fun g => by
        change w * f (eG.symm g) = (skewOfA (autAct G) w * ⟨fun h => f (eG.symm h)⟩).coeff g
        rw [skewOfA_mul_coeff] }
  let fullEquiv : ((Fin (Fintype.card G) → A) × Ksub) ≃ₗ[A] (Fin m → A) :=
    (LinearEquiv.prodCongr bEquiv (LinearEquiv.refl A Ksub)).trans splitEquiv
  obtain ⟨hle, heq_sub⟩ := leftOre_rank_mono (weyl_left_ore k) fullEquiv
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Nat.succ_le_of_lt hlt
  · exfalso
    have hsub : Subsingleton Ksub := heq_sub heq
    have hσπ : ∀ f : Fin m → A, σB (πB f) = f := fun f => by
      have hk : (⟨f - σB (πB f), by change πB _ = 0; rw [map_sub, hπσ, sub_self]⟩ : Ksub) = 0 :=
        Subsingleton.elim _ _
      exact (sub_eq_zero.mp (congrArg Subtype.val hk)).symm
    have hsp : ∀ f : Fin m → R, sMap (pMap f) = f := fun f => funext fun j => by
      have h0 : σB (πB (fun j' => (f j').1)) j = (f j).1 := congrFun (hσπ _) j
      have hsum_in : ∀ j' : Fin m,
          skewOfA (autAct G) (f j').1 * sumG * Qj j' =
            sumG * skewOfA (autAct G) ((f j').1 * gvec j') := fun j' => by
        have hcomm : skewOfA (autAct G) (f j').1 * sumG = sumG * skewOfA (autAct G) (f j').1 :=
          skewGrp_ext fun g => by
            rw [skewOfA_mul_coeff, skew_mul_ofA_coeff]
            change (f j').1 * 1 = 1 * g.1 (f j').1
            rw [(f j').2 g.1 g.2, mul_one, one_mul]
        rw [hcomm, mul_assoc, show Qj j' = e * skewOfA (autAct G) (gvec j') from rfl,
          ← mul_assoc (skewOfA (autAct G) (f j').1),
          show skewOfA (autAct G) (f j').1 * e = e * skewOfA (autAct G) (f j').1 from
            skewAvg_comm_inv G (f j'),
          ← mul_assoc, ← mul_assoc, hsumG_e, mul_assoc, map_mul]
      have hπf : πB (fun j' => (f j').1) = sumG * skewOfA (autAct G) (pMap f) := by
        change (∑ j', skewOfA (autAct G) (f j').1 * sumG * Qj j') = _
        simp_rw [hsum_in, ← Finset.mul_sum, ← map_sum]
        rfl
      have heval_sumG : ∀ w : A, sumG * skewOfA (autAct G) w * Pj j =
          sumG * skewOfA (autAct G) (sMap w j).1 := fun w => by
        have hsumG_eq : sumG = skewOfA (autAct G) (algebraMap k A cG) * e := skewGrp_ext fun g => by
          rw [skewOfA_mul_coeff]
          change (1 : A) = algebraMap k A cG * algebraMap k A cG⁻¹
          rw [← map_mul, mul_inv_cancel₀ hcard, map_one]
        have heval_e : e * skewOfA (autAct G) w * Pj j =
            e * skewOfA (autAct G) (sMap w j).1 := by
          have hdual : ∑ l : Fin L, skewToInv G (skewOfA (autAct G) w * u l) • a l = w := by
            have hs : e * skewOfA (autAct G)
                (∑ l : Fin L, (skewToInv G (skewOfA (autAct G) w * u l)).1 * a l) =
                e * skewOfA (autAct G) w := by
              rw [map_sum, Finset.mul_sum]
              have ht : ∀ l : Fin L,
                  e * skewOfA (autAct G)
                    ((skewToInv G (skewOfA (autAct G) w * u l)).1 * a l) =
                    e * skewOfA (autAct G) w * (u l * e * v l) := fun l => by
                rw [map_mul, ← mul_assoc, ← skewAvg_sandwich G hcard, mul_assoc _ e,
                  ← skewAvg_mul_eq_ofA G (v l)]
                simp only [e, mul_assoc]
              simp_rw [ht]; rw [← Finset.mul_sum, huv, mul_one]
            have := congrArg (skewToRightA G) hs
            rwa [skewToRightA_avg_ofA G hcard, skewToRightA_avg_ofA G hcard] at this
          dsimp [Pj]
          rw [Finset.mul_sum]
          have ht : ∀ l : Fin L,
              e * skewOfA (autAct G) w *
                (u l * e * skewOfA (autAct G) (sMap (a l) j).1 * e) =
                e * skewOfA (autAct G)
                  (sMap (skewToInv G (skewOfA (autAct G) w * u l) • a l) j).1 := fun l => by
            let r₀ : R := skewToInv G (skewOfA (autAct G) w * u l)
            let r₁ : R := sMap (a l) j
            have hsm : (sMap (r₀ • a l) j).1 = (r₀ * r₁).1 :=
              congrArg (fun f : Fin m → R => (f j).1) (map_smul sMap r₀ (a l))
            have hs : e * (skewOfA (autAct G) w * u l) * e = e * skewOfA (autAct G) r₀.1 :=
              skewAvg_sandwich G hcard (skewOfA (autAct G) w * u l)
            calc e * skewOfA (autAct G) w * (u l * e * skewOfA (autAct G) r₁.1 * e)
                = (e * (skewOfA (autAct G) w * u l) * e) * (skewOfA (autAct G) r₁.1 * e) := by
                    simp only [mul_assoc]
              _ = e * (skewOfA (autAct G) r₀.1 * skewOfA (autAct G) r₁.1) * e := by
                    rw [hs]; simp only [mul_assoc]
              _ = e * skewOfA (autAct G) (r₀ * r₁).1 * e := by rw [← map_mul]; rfl
              _ = e * skewOfA (autAct G) (r₀ * r₁).1 := hinv_e (r₀ * r₁)
              _ = e * skewOfA (autAct G) (sMap (r₀ • a l) j).1 := by rw [hsm]
          simp_rw [ht, ← Finset.mul_sum, ← map_sum]
          have hsc : (∑ l : Fin L, (sMap (skewToInv G (skewOfA (autAct G) w * u l) • a l) j).1) =
              (sMap (∑ l : Fin L, skewToInv G (skewOfA (autAct G) w * u l) • a l) j).1 := by
            rw [map_sum, Finset.sum_apply]
            exact (map_sum R.subtype _ _).symm
          rw [hsc, hdual]
        rw [hsumG_eq, mul_assoc, mul_assoc, ← mul_assoc e, heval_e, ← mul_assoc]
      change (πB (fun j' => (f j').1) * Pj j).coeff 1 = (f j).1 at h0
      rw [hπf, heval_sumG, skew_mul_ofA_coeff] at h0
      exact Subtype.ext (by simpa [sumG] using h0)
    have hfree : Module.Free R A := Module.Free.of_equiv
      (LinearEquiv.mk pMap sMap hsp hsplit)
    exact hnfree hfree

private noncomputable def permAut (k : Type*) [CommRing k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n := by
  let hom : ∀ τ : Equiv.Perm (Fin n), WeylAlgebra k n →ₐ[k] WeylAlgebra k n := fun τ =>
    weylLift (fun i => weylX k (τ i)) (fun i => weylD k (τ i))
      (fun i j => weylX_comm k _ _)
      (fun i j => weylD_comm k _ _)
      (fun i j => by
        rw [weylD_mul_weylX]
        exact congrArg _ (by by_cases h : i = j <;> simp [h, τ.injective.eq_iff]))
  exact AlgEquiv.ofAlgHom (hom σ) (hom σ⁻¹)
    (weyl_algHom_ext (fun i => by simp [hom, weylLift_weylX])
      (fun i => by simp [hom, weylLift_weylD]))
    (weyl_algHom_ext (fun i => by simp [hom, weylLift_weylX])
      (fun i => by simp [hom, weylLift_weylD]))

private lemma permAut_weylX (k : Type*) [CommRing k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permAut k σ (weylX k i) = weylX k (σ i) := by
  simp [permAut, weylLift_weylX]

private lemma permAut_weylD (k : Type*) [CommRing k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permAut k σ (weylD k i) = weylD k (σ i) := by
  simp [permAut, weylLift_weylD]

private lemma weyl_algEquiv_ext {k : Type*} [CommRing k] {n : ℕ}
    {f g : WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n}
    (hx : ∀ i, f (weylX k i) = g (weylX k i))
    (hd : ∀ i, f (weylD k i) = g (weylD k i)) : f = g :=
  AlgEquiv.ext fun w => AlgHom.congr_fun
    (weyl_algHom_ext (f := f.toAlgHom) (g := g.toAlgHom) hx hd) w

private noncomputable def symmetricSubgroupEquiv (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) :
    Equiv.Perm (Fin n) ≃* symmetricSubgroup k n where
  toFun σ := ⟨permAut k σ, σ, permAut_weylX k σ, permAut_weylD k σ⟩
  invFun g := g.2.choose
  left_inv σ := Equiv.ext fun i => by
    have hx := (show (∃ τ : Equiv.Perm (Fin n),
        (∀ j, permAut k σ (weylX k j) = weylX k (τ j)) ∧
        (∀ j, permAut k σ (weylD k j) = weylD k (τ j))) from
      ⟨σ, permAut_weylX k σ, permAut_weylD k σ⟩).choose_spec.1 i
    rw [permAut_weylX] at hx
    by_contra hne
    have hc := congrArg (fun w => weylToPBW k w (idxDelta (σ i), 0)) hx
    rw [weylX_eq_weylMono, weylX_eq_weylMono, weylToPBW_weylMono, weylToPBW_weylMono,
      Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne] at hc
    · exact one_ne_zero hc
    · intro he
      have := congrFun (congrArg Prod.fst he) (σ i)
      simp [idxDelta, Ne.symm hne] at this
  right_inv g := Subtype.ext <| weyl_algEquiv_ext
    (fun i => (permAut_weylX k _ i).trans (g.2.choose_spec.1 i).symm)
    (fun i => (permAut_weylD k _ i).trans (g.2.choose_spec.2 i).symm)
  map_mul' σ₁ σ₂ := Subtype.ext <| weyl_algEquiv_ext
    (fun i => by simp [permAut_weylX]) (fun i => by simp [permAut_weylD])

private noncomputable def signNegAut (k : Type*) [CommRing k] (n : ℕ) :
    WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n := by
  let hom : WeylAlgebra k n →ₐ[k] WeylAlgebra k n :=
    weylLift (fun i => -weylX k i) (fun i => -weylD k i)
      (fun i j => by simp [weylX_comm])
      (fun i j => by simp [weylD_comm])
      (fun i j => by simp [weylD_mul_weylX])
  exact AlgEquiv.ofAlgHom hom hom
    (weyl_algHom_ext (fun i => by simp [hom, weylLift_weylX])
      (fun i => by simp [hom, weylLift_weylD]))
    (weyl_algHom_ext (fun i => by simp [hom, weylLift_weylX])
      (fun i => by simp [hom, weylLift_weylD]))

private lemma signNegAut_weylX (k : Type*) [CommRing k] {n : ℕ} (i : Fin n) :
    signNegAut k n (weylX k i) = -weylX k i := by
  simp [signNegAut, weylLift_weylX]

private lemma signNegAut_weylD (k : Type*) [CommRing k] {n : ℕ} (i : Fin n) :
    signNegAut k n (weylD k i) = -weylD k i := by
  simp [signNegAut, weylLift_weylD]

private lemma signSubgroup_card (k : Type*) [Field k] {n : ℕ} (hn : 1 ≤ n)
    (h2 : (2 : k) ≠ 0) :
    Finite (signSubgroup k n) ∧ Nat.card (signSubgroup k n) = 2 ∧
      Nontrivial (signSubgroup k n) := by
  let g1 : signSubgroup k n := 1
  let gs : signSubgroup k n :=
    ⟨signNegAut k n, Or.inr ⟨signNegAut_weylX k, signNegAut_weylD k⟩⟩
  have hne : gs ≠ g1 := fun he => by
    let i₀ : Fin n := ⟨0, hn⟩
    have hx : signNegAut k n (weylX k i₀) = weylX k i₀ :=
      congrArg (fun g : signSubgroup k n => g.1 (weylX k i₀)) he
    rw [signNegAut_weylX] at hx
    have hc := congrArg (fun w => weylToPBW k w (idxDelta i₀, 0)) hx
    rw [map_neg, Finsupp.neg_apply, weylX_eq_weylMono, weylToPBW_weylMono,
      Finsupp.single_eq_same] at hc
    exact h2 (by rw [← one_add_one_eq_two]; exact add_eq_zero_iff_neg_eq.mpr hc)
  have hall : ∀ g : signSubgroup k n, g = g1 ∨ g = gs := fun g => by
    rcases g.2 with ⟨hx, hd⟩ | ⟨hx, hd⟩
    · exact Or.inl <| Subtype.ext <| weyl_algEquiv_ext hx hd
    · exact Or.inr <| Subtype.ext <| weyl_algEquiv_ext
        (fun i => (hx i).trans (signNegAut_weylX k i).symm)
        (fun i => (hd i).trans (signNegAut_weylD k i).symm)
  let eqv : Fin 2 ≃ signSubgroup k n :=
    { toFun := fun i => if i = 0 then g1 else gs
      invFun := fun g => by classical exact if g = g1 then 0 else 1
      left_inv := fun i => by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp
        · have hj : j = 0 := Subsingleton.elim _ _
          subst hj; simp [hne]
      right_inv := fun g => by
        classical
        rcases hall g with rfl | rfl
        · simp
        · simp [hne] }
  exact ⟨Finite.of_equiv (Fin 2) eqv, by rw [Nat.card_congr eqv.symm, Nat.card_fin],
    ⟨⟨gs, g1, hne⟩⟩⟩

private lemma involution_generated_by_three {k : Type*} [Field k] {n : ℕ}
    (h2 : (2 : k) ≠ 0)
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n))
    (s : WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)
    (hs2 : ∀ w, s (s w) = w)
    (hG : ∀ g ∈ G, g = 1 ∨ g = s)
    (u d : WeylAlgebra k n) (hsu : s u = -u) (hsd : s d = -d)
    (hdu : d * u - u * d = 1) :
    IsGeneratedByAtMost (invariantSubalgebra k n G) (WeylAlgebra k n) 3 := by
  classical
  let S : Finset (WeylAlgebra k n) := {1, u, d}
  have hcard : S.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  have hmem_inv : ∀ w : WeylAlgebra k n, s w = w → w ∈ invariantSubalgebra k n G :=
    fun w hw g hg => by
      rcases hG g hg with rfl | rfl
      · rfl
      · exact hw
  refine ⟨S, hcard, top_unique fun w _ => ?_⟩
  let wp : WeylAlgebra k n := (2 : k)⁻¹ • (w + s w)
  let wm : WeylAlgebra k n := (2 : k)⁻¹ • (w - s w)
  have hswp : s wp = wp := by simp [wp, map_smul, map_add, hs2, add_comm]
  have hswm : s wm = -wm := by simp [wm, map_smul, map_sub, hs2, ← smul_neg]
  let r₀ : invariantSubalgebra k n G := ⟨wp, hmem_inv wp hswp⟩
  let r₁ : invariantSubalgebra k n G :=
    ⟨wm * d, hmem_inv _ (by rw [map_mul, hswm, hsd, neg_mul_neg])⟩
  let r₂ : invariantSubalgebra k n G :=
    ⟨-(wm * u), hmem_inv _ (by rw [map_neg, map_mul, hswm, hsu, neg_mul_neg])⟩
  have hdecomp : w = r₀ • (1 : WeylAlgebra k n) + r₁ • u + r₂ • d := by
    change w = wp * 1 + (wm * d) * u + -(wm * u) * d
    have h1 : (wm * d) * u + -(wm * u) * d = wm * (d * u - u * d) := by
      rw [mul_sub, mul_assoc, neg_mul, mul_assoc, sub_eq_add_neg]
    rw [mul_one, add_assoc, h1, hdu, mul_one]
    simp only [wp, wm, ← smul_add, add_add_sub_cancel, ← two_smul k w, smul_smul,
      inv_mul_cancel₀ h2, one_smul]
  rw [hdecomp]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.smul_mem _ r₀ (Submodule.subset_span (by simp [S])))
      (Submodule.smul_mem _ r₁ (Submodule.subset_span (by simp [S]))))
    (Submodule.smul_mem _ r₂ (Submodule.subset_span (by simp [S])))

private noncomputable def artinSchreierAut (k : Type*) [CommRing k] (p : ℕ) [CharP k p]
    {n : ℕ} (v : Fin n → ZMod p) : WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n := by
  let c : ZMod p → WeylAlgebra k n := fun z =>
    algebraMap k (WeylAlgebra k n) (ZMod.castHom (dvd_refl p) k z)
  let hom : (Fin n → ZMod p) → WeylAlgebra k n →ₐ[k] WeylAlgebra k n := fun u =>
    weylLift (fun i => weylX k i + c (u i)) (weylD k)
      (fun i j => by
        simp only [add_mul, mul_add, weylX_comm k i j, c,
          Algebra.commutes _ (weylX k i), Algebra.commutes _ (weylX k j), ← map_mul,
          mul_comm (ZMod.castHom (dvd_refl p) k (u i))]; abel)
      (weylD_comm k)
      (fun i j => by
        simp only [mul_add, add_mul, weylD_mul_weylX k i j, c,
          Algebra.commutes _ (weylD k i)]; abel)
  have hcomp : ∀ u₁ u₂ : Fin n → ZMod p, (hom u₁).comp (hom u₂) = hom (u₁ + u₂) :=
    fun u₁ u₂ => weyl_algHom_ext
      (fun i => by
        simp only [AlgHom.comp_apply, hom, weylLift_weylX, map_add, c, AlgHom.commutes,
          Pi.add_apply, map_add (ZMod.castHom (dvd_refl p) k),
          map_add (algebraMap k (WeylAlgebra k n)), add_assoc])
      (fun i => by simp [hom, weylLift_weylD])
  have h0 : hom 0 = AlgHom.id k _ := weyl_algHom_ext
    (fun i => by simp [hom, c, weylLift_weylX])
    (fun i => by simp [hom, weylLift_weylD])
  exact AlgEquiv.ofAlgHom (hom v) (hom (-v))
    (by rw [hcomp, add_neg_cancel, h0])
    (by rw [hcomp, neg_add_cancel, h0])

private lemma artinSchreierAut_weylX (k : Type*) [CommRing k] (p : ℕ) [CharP k p]
    {n : ℕ} (v : Fin n → ZMod p) (i : Fin n) :
    artinSchreierAut k p v (weylX k i) =
      weylX k i + algebraMap k (WeylAlgebra k n) (ZMod.castHom (dvd_refl p) k (v i)) := by
  simp [artinSchreierAut, weylLift_weylX]

private lemma artinSchreierAut_weylD (k : Type*) [CommRing k] (p : ℕ) [CharP k p]
    {n : ℕ} (v : Fin n → ZMod p) (i : Fin n) :
    artinSchreierAut k p v (weylD k i) = weylD k i := by
  simp [artinSchreierAut, weylLift_weylD]

private lemma artinSchreierSubgroup_card (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) :
    Finite (artinSchreierSubgroup k p n) ∧
      Nat.card (artinSchreierSubgroup k p n) = p ^ n ∧
      (1 ≤ n → Nontrivial (artinSchreierSubgroup k p n)) := by
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hcast_inj : Function.Injective (ZMod.castHom (dvd_refl p) k) :=
    RingHom.injective (ZMod.castHom (dvd_refl p) k)
  let eqv : (Fin n → ZMod p) ≃ artinSchreierSubgroup k p n :=
    { toFun := fun v => ⟨artinSchreierAut k p v, v,
        artinSchreierAut_weylX k p v, artinSchreierAut_weylD k p v⟩
      invFun := fun g => g.2.choose
      left_inv := fun v => funext fun i => by
        have hx := (show ∃ u : Fin n → ZMod p,
            (∀ j, artinSchreierAut k p v (weylX k j) =
              weylX k j + algebraMap k _ (ZMod.castHom (dvd_refl p) k (u j))) ∧
            (∀ j, artinSchreierAut k p v (weylD k j) = weylD k j) from
          ⟨v, artinSchreierAut_weylX k p v, artinSchreierAut_weylD k p v⟩).choose_spec.1 i
        rw [artinSchreierAut_weylX] at hx
        exact (hcast_inj (algebraMap_weyl_injective k n (add_left_cancel hx))).symm
      right_inv := fun g => Subtype.ext <| weyl_algEquiv_ext
        (fun i => (artinSchreierAut_weylX k p _ i).trans (g.2.choose_spec.1 i).symm)
        (fun i => (artinSchreierAut_weylD k p _ i).trans (g.2.choose_spec.2 i).symm) }
  have hcard : Nat.card (artinSchreierSubgroup k p n) = p ^ n := by
    rw [Nat.card_congr eqv.symm, Nat.card_eq_fintype_card, Fintype.card_pi]
    simp [ZMod.card p]
  refine ⟨Finite.of_equiv _ eqv, hcard, fun hn => ?_⟩
  let _ : Finite (artinSchreierSubgroup k p n) := Finite.of_equiv _ eqv
  exact Finite.one_lt_card_iff_nontrivial.mp
    (by rw [hcard]; exact one_lt_pow₀ hp.one_lt (by omega))

private lemma artinSchreier_free_and_iso (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) :
    let G := artinSchreierSubgroup k p n
    Nonempty (Module.Basis (Fin n → Fin p) (invariantSubalgebra k n G) (WeylAlgebra k n)) ∧
      Nonempty (invariantSubalgebra k n G ≃ₐ[k] WeylAlgebra k n) := by
  intro G
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let A := WeylAlgebra k n
  let R := invariantSubalgebra k n G
  let y : Fin n → A := fun i => weylX k i ^ p - weylX k i
  have hfermat : ∀ z : ZMod p, (ZMod.castHom (dvd_refl p) k z) ^ p =
      ZMod.castHom (dvd_refl p) k z := fun z => by
    rw [← map_pow, ZMod.pow_card]
  have hy_mem : ∀ i : Fin n, y i ∈ R := fun i g ⟨v, hx, _⟩ => by
    dsimp [y]
    rw [map_sub, map_pow, hx i]
    let cv := algebraMap k A (ZMod.castHom (dvd_refl p) k (v i))
    have hc : Commute (weylX k i) cv := (Algebra.commutes _ _).symm
    have _ : CharP A p := charP_of_injective_algebraMap (algebraMap_weyl_injective k n) p
    rw [add_pow_char_of_commute p hc,
      show cv ^ p = cv from by simp only [cv, ← map_pow, hfermat]]
    abel
  have hd_mem : ∀ i : Fin n, weylD k i ∈ R := fun i g ⟨_, _, hd⟩ => hd i
  let yR : Fin n → R := fun i => ⟨y i, hy_mem i⟩
  let dR : Fin n → R := fun i => ⟨-weylD k i, R.neg_mem (hd_mem i)⟩
  have hyy : ∀ i j, yR i * yR j = yR j * yR i := fun i j => Subtype.ext <| by
    have hc : Commute (weylX k i) (weylX k j) := weylX_comm k i j
    exact ((hc.pow_left p).sub_left hc).pow_right 1 |> fun h => by
      simpa [yR, y] using (((hc.pow_left p).pow_right p).sub_right (hc.pow_left p)).sub_left
        ((hc.pow_right p).sub_right hc) |>.eq
  have hdd : ∀ i j, dR i * dR j = dR j * dR i := fun i j => Subtype.ext <| by
    change (-weylD k i) * (-weylD k j) = (-weylD k j) * (-weylD k i)
    simp [weylD_comm k i j]
  have hdy : ∀ i j, dR i * yR j = yR j * dR i + if i = j then 1 else 0 := fun i j =>
    Subtype.ext <| by
      change (dR i).1 * (yR j).1 = (yR j).1 * (dR i).1 + (if i = j then (1 : R) else 0).1
      have hite : (if i = j then (1 : R) else 0).1 = if i = j then (1 : A) else 0 := by
        split_ifs <;> rfl
      rw [hite]
      dsimp only [dR, yR, y]
      have hcomm_p : weylD k i * weylX k j ^ p = weylX k j ^ p * weylD k i :=
        Subalgebra.mem_center_iff.mp (weylX_pow_char_mem_center k p j) (weylD k i)
      rw [neg_mul, mul_neg, mul_sub, sub_mul, hcomm_p, weylD_mul_weylX k i j]
      split_ifs <;> abel
  let φ : A →ₐ[k] R := weylLift yR dR hyy hdd hdy
  let monoR : PBWIdx n → R := fun q =>
    finProd (fun i : Fin n => yR i ^ q.1 i) *
      finProd (fun i : Fin n => (⟨weylD k i, hd_mem i⟩ : R) ^ q.2 i)
  let xMod : (Fin n → Fin p) → A := fun c => finProd (fun i : Fin n => weylX k i ^ (c i).1)
  let bigIdx : (Fin n → Fin p) × PBWIdx n ≃ PBWIdx n :=
    { toFun := fun ⟨c, q⟩ => (fun i => p * q.1 i + (c i).1, q.2)
      invFun := fun r => (fun i => ⟨r.1 i % p, Nat.mod_lt _ hp.pos⟩,
        (fun i => r.1 i / p, r.2))
      left_inv := fun ⟨c, q⟩ => by
        refine Prod.ext (funext fun i => Fin.ext ?_) (Prod.ext (funext fun i => ?_) rfl)
        · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (c i).2]
        · dsimp; rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (c i).2, add_zero]
      right_inv := fun r => Prod.ext (funext fun i => Nat.div_add_mod (r.1 i) p) rfl }
  have hlead_term : ∀ (c : Fin n → Fin p) (q : PBWIdx n),
      ∀ r ∈ (weylToPBW k ((monoR q).1 * xMod c - weylMono k (bigIdx (c, q)))).support,
        pbwDeg r < pbwDeg (bigIdx (c, q)) := by
    intro c q
    have hy_pow_lead : ∀ (i : Fin n) (m : ℕ),
        ∃ u : A, (y i) ^ m = weylX k i ^ (p * m) + u ∧
          (m = 0 → u = 0) ∧ (0 < m → u ∈ pbwFilt k n (p * m - 1)) := fun i m => by
      have hx1 : weylX k i ∈ pbwFilt k n 1 := by
        rw [weylX_eq_weylMono]; exact weylMono_mem_pbwFilt k (by simp [pbwDeg, idxDelta])
      have hxp : ∀ s : ℕ, weylX k i ^ s ∈ pbwFilt k n s := fun s => by
        induction s with
        | zero =>
          simpa only [pow_zero, weylMono_zero] using
            weylMono_mem_pbwFilt k (d := 0) (p := (0, 0)) (by simp [pbwDeg])
        | succ s ih => simpa [pow_succ] using pbwFilt_mul k ih hx1
      induction m with
      | zero => exact ⟨0, by simp, fun _ => rfl, fun h => (lt_irrefl 0 h).elim⟩
      | succ m ih =>
        obtain ⟨u, hu, hm0, hmpos⟩ := ih
        refine ⟨u * weylX k i ^ p - (weylX k i ^ (p * m) + u) * weylX k i, ?_,
          fun h => (Nat.succ_ne_zero m h).elim, fun _ => ?_⟩
        · dsimp [y]; rw [pow_succ, hu, Nat.mul_succ, pow_add, mul_sub, add_mul,
            ← add_sub_assoc]
        · have hp2 := hp.two_le
          have h1 : u * weylX k i ^ p ∈ pbwFilt k n (p * (m + 1) - 1) := by
            rcases eq_or_ne m 0 with rfl | hne
            · simp [hm0 rfl]
            · refine pbwFilt_mono k ?_ (pbwFilt_mul k (hmpos (Nat.pos_of_ne_zero hne)) (hxp p))
              have : 1 ≤ p * m := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hne)
              rw [Nat.mul_succ]; omega
          have h2 : (weylX k i ^ (p * m) + u) * weylX k i ∈ pbwFilt k n (p * (m + 1) - 1) := by
            have hsum : weylX k i ^ (p * m) + u ∈ pbwFilt k n (p * m) :=
              Submodule.add_mem _ (hxp _) (by
                rcases eq_or_ne m 0 with rfl | hne
                · simp [hm0 rfl]
                · exact pbwFilt_mono k (by omega) (hmpos (Nat.pos_of_ne_zero hne)))
            exact pbwFilt_mono k (by rw [Nat.mul_succ]; omega) (pbwFilt_mul k hsum hx1)
          exact Submodule.sub_mem _ h1 h2
    have hprod_lead : ∀ S₀ : List (Fin n),
        ∃ u : A, (S₀.map fun i => (y i) ^ q.1 i).prod =
            (S₀.map fun i => weylX k i ^ (p * q.1 i)).prod + u ∧
          ((S₀.map fun i => p * q.1 i).sum = 0 → u = 0) ∧
          (0 < (S₀.map fun i => p * q.1 i).sum →
            u ∈ pbwFilt k n ((S₀.map fun i => p * q.1 i).sum - 1)) := by
      intro S₀
      have hxp : ∀ (i : Fin n) (s : ℕ), weylX k i ^ s ∈ pbwFilt k n s := fun i s => by
        have hx1 : weylX k i ∈ pbwFilt k n 1 := by
          rw [weylX_eq_weylMono]; exact weylMono_mem_pbwFilt k (by simp [pbwDeg, idxDelta])
        induction s with
        | zero =>
          simpa only [pow_zero, weylMono_zero] using
            weylMono_mem_pbwFilt k (d := 0) (p := (0, 0)) (by simp [pbwDeg])
        | succ s ih => simpa [pow_succ] using pbwFilt_mul k ih hx1
      have hprod_xp : ∀ T₀ : List (Fin n),
          (T₀.map fun i => weylX k i ^ (p * q.1 i)).prod ∈
            pbwFilt k n (T₀.map fun i => p * q.1 i).sum := fun T₀ => by
        induction T₀ with
        | nil =>
          simpa only [List.map_nil, List.prod_nil, List.sum_nil, weylMono_zero] using
            weylMono_mem_pbwFilt k (d := 0) (p := (0, 0)) (by simp [pbwDeg])
        | cons j _ ih => simpa using pbwFilt_mul k (hxp j _) ih
      induction S₀ with
      | nil => exact ⟨0, by simp, fun _ => rfl, fun h => (lt_irrefl 0 h).elim⟩
      | cons i S₀ ih =>
        obtain ⟨u₁, hu₁, h1z, h1p⟩ := hy_pow_lead i (q.1 i)
        obtain ⟨u₂, hu₂, h2z, h2p⟩ := ih
        let P₁ := weylX k i ^ (p * q.1 i)
        let P₂ := (S₀.map fun j => weylX k j ^ (p * q.1 j)).prod
        let d₁ := p * q.1 i
        let d₂ := (S₀.map fun j => p * q.1 j).sum
        refine ⟨P₁ * u₂ + u₁ * P₂ + u₁ * u₂, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.prod_cons, hu₁, hu₂]
          dsimp [P₁, P₂]; rw [mul_add, add_mul, add_mul]; abel
        · intro hz
          simp only [List.map_cons, List.sum_cons] at hz
          have hqi : q.1 i = 0 :=
            (Nat.mul_eq_zero.mp (by omega : p * q.1 i = 0)).resolve_left hp.ne_zero
          simp [h1z hqi, h2z (by omega)]
        · intro hpos
          simp only [List.map_cons, List.sum_cons] at hpos ⊢
          change _ ∈ pbwFilt k n (d₁ + d₂ - 1)
          have ht1 : P₁ * u₂ ∈ pbwFilt k n (d₁ + d₂ - 1) := by
            rcases eq_or_ne d₂ 0 with h0 | hne
            · simp [h2z h0]
            · exact pbwFilt_mono k (by have := Nat.pos_of_ne_zero hne; omega)
                (pbwFilt_mul k (hxp i d₁) (h2p (Nat.pos_of_ne_zero hne)))
          have ht2 : u₁ * P₂ ∈ pbwFilt k n (d₁ + d₂ - 1) := by
            rcases eq_or_ne (q.1 i) 0 with h0 | hne
            · simp [h1z h0]
            · have hd1 : 0 < d₁ := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hne)
              exact pbwFilt_mono k (by omega)
                (pbwFilt_mul k (h1p (Nat.pos_of_ne_zero hne)) (hprod_xp S₀))
          have ht3 : u₁ * u₂ ∈ pbwFilt k n (d₁ + d₂ - 1) := by
            rcases eq_or_ne (q.1 i) 0 with h0 | hne1
            · simp [h1z h0]
            · rcases eq_or_ne d₂ 0 with h0 | hne2
              · simp [h2z h0]
              · have hd1 : 0 < d₁ := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hne1)
                have hd2 : 0 < d₂ := Nat.pos_of_ne_zero hne2
                exact pbwFilt_mono k (by omega)
                  (pbwFilt_mul k (h1p (Nat.pos_of_ne_zero hne1)) (h2p hd2))
          exact Submodule.add_mem _ (Submodule.add_mem _ ht1 ht2) ht3
    obtain ⟨u, hu, huz, hup⟩ := hprod_lead (List.finRange n)
    have hsum_fr : ((List.finRange n).map fun i => p * q.1 i).sum = ∑ i : Fin n, p * q.1 i :=
      (Fin.sum_univ_def _).symm
    rw [hsum_fr] at huz hup
    have hmono_eq : (monoR q).1 = weylMono k (fun i => p * q.1 i, q.2) +
        u * finProd (fun i : Fin n => weylD k i ^ q.2 i) := by
      have hcoe : (monoR q).1 = finProd (fun i => y i ^ q.1 i) *
          finProd (fun i => weylD k i ^ q.2 i) := by
        change R.subtype (finProd fun i => yR i ^ q.1 i) *
          R.subtype (finProd fun i => (⟨weylD k i, hd_mem i⟩ : R) ^ q.2 i) = _
        rw [finProd_map R.subtype, finProd_map R.subtype]; rfl
      rw [hcoe]; change ((List.finRange n).map fun i => y i ^ q.1 i).prod * _ = _
      rw [hu, add_mul]; rfl
    have hxMod_eq : xMod c = weylMono k (fun i => (c i).1, 0) := by
      simp [xMod, weylMono, finProd_one]
    have hd_eq : finProd (fun i : Fin n => weylD k i ^ q.2 i) = weylMono k (0, q.2) := by
      simp [weylMono, finProd_one]
    have hdeg_big : pbwDeg (bigIdx (c, q)) =
        (∑ i, p * q.1 i) + (∑ i, q.2 i) + (∑ i, (c i).1) := by
      simp only [bigIdx, pbwDeg, Equiv.coe_fn_mk, Finset.sum_add_distrib]
      omega
    have hrew : (monoR q).1 * xMod c - weylMono k (bigIdx (c, q)) =
        (weylMono k (fun i => p * q.1 i, q.2) * weylMono k (fun i => (c i).1, 0) -
          weylMono k ((fun i => p * q.1 i) + (fun i => (c i).1), q.2 + 0)) +
        u * weylMono k (0, q.2) * weylMono k (fun i => (c i).1, 0) := by
      rw [hmono_eq, hxMod_eq, hd_eq, add_mul]
      have hidx : ((fun i => p * q.1 i) + (fun i => (c i).1), q.2 + 0) = bigIdx (c, q) := by
        ext i <;> simp [bigIdx]
      rw [hidx]; abel
    intro r hr
    rw [hrew, map_add] at hr
    rcases Finset.mem_union.mp (Finsupp.support_add hr) with hr1 | hr2
    · have h1 := weylMono_mul_lead k (fun i => p * q.1 i, q.2) (fun i => (c i).1, 0) r hr1
      have h1' : pbwDeg r < (∑ i, p * q.1 i) + (∑ i, q.2 i) + (∑ i, (c i).1) := by
        simpa only [pbwDeg, Finset.sum_add_distrib, Pi.zero_apply, Finset.sum_const_zero,
          add_zero] using h1
      rw [hdeg_big]; exact h1'
    · have hpos : 0 < ∑ i : Fin n, p * q.1 i := by
        by_contra h0
        simp [huz (Nat.eq_zero_of_not_pos h0)] at hr2
      have hfilt := pbwFilt_mul k
        (pbwFilt_mul k (hup hpos)
          (weylMono_mem_pbwFilt k (p := (0, q.2)) (d := ∑ i, q.2 i) (by simp [pbwDeg])))
        (weylMono_mem_pbwFilt k (p := (fun i => (c i).1, 0)) (d := ∑ i, (c i).1)
          (by simp [pbwDeg]))
      have := hfilt r hr2
      rw [hdeg_big]; omega
  have hspan_all : ∀ (d : ℕ) (w : A), w ∈ pbwFilt k n d →
      w ∈ Submodule.span k (Set.range fun cq : (Fin n → Fin p) × PBWIdx n =>
        (monoR cq.2).1 * xMod cq.1) := by
    let Sspan := Submodule.span k (Set.range fun cq : (Fin n → Fin p) × PBWIdx n =>
      (monoR cq.2).1 * xMod cq.1)
    intro d
    induction d with
    | zero =>
      intro w hw
      rw [weyl_eq_algebraMap_of_pbwFilt_zero hw, Algebra.algebraMap_eq_smul_one]
      refine Submodule.smul_mem _ _ ?_
      have h1 : (monoR (0, 0)).1 * xMod (fun _ => ⟨0, hp.pos⟩) = 1 := by
        have hm1 : monoR (0, 0) = 1 := by
          dsimp only [monoR]; simp only [Pi.zero_apply, pow_zero, finProd_one, mul_one]
        have hx1 : xMod (fun _ => ⟨0, hp.pos⟩) = 1 := by
          dsimp only [xMod]; simp only [pow_zero, finProd_one]
        rw [hm1, hx1, Subalgebra.coe_one, one_mul]
      exact h1 ▸ Submodule.subset_span ⟨(fun _ => ⟨0, hp.pos⟩, (0, 0)), rfl⟩
    | succ d ih =>
      intro w hw
      have hmono : ∀ r : PBWIdx n, pbwDeg r ≤ d + 1 → weylMono k r ∈ Sspan := fun r hr => by
        rcases lt_or_eq_of_le hr with hlt | heq
        · exact ih _ (weylMono_mem_pbwFilt k (Nat.lt_succ_iff.mp hlt))
        · let cq := bigIdx.symm r
          have hrcq : bigIdx cq = r := bigIdx.apply_symm_apply r
          let diff := (monoR cq.2).1 * xMod cq.1 - weylMono k r
          have hdiff : diff ∈ pbwFilt k n d := fun s hs => by
            have := hlead_term cq.1 cq.2 s (by simpa [diff, hrcq] using hs)
            rw [hrcq, heq] at this; omega
          have hgen : (monoR cq.2).1 * xMod cq.1 ∈ Sspan := Submodule.subset_span ⟨cq, rfl⟩
          have : weylMono k r = (monoR cq.2).1 * xMod cq.1 - diff := by simp [diff]
          rw [this]
          exact Submodule.sub_mem _ hgen (ih diff hdiff)
      rw [weyl_eq_sum_pbw k w, Finsupp.sum]
      exact Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ (hmono r (hw r hr))
  have hlin_ind : LinearIndependent k
      (fun cq : (Fin n → Fin p) × PBWIdx n => (monoR cq.2).1 * xMod cq.1) := by
    rw [linearIndependent_iff]
    intro f hf
    by_contra hfne
    have hne : (f.support.map bigIdx.toEmbedding).Nonempty :=
      Finset.map_nonempty.mpr (Finsupp.support_nonempty_iff.mpr hfne)
    obtain ⟨r₀, hr₀, hmax⟩ := exists_pbwMax hne
    obtain ⟨cq₀, hcq₀, rfl⟩ := Finset.mem_map.mp hr₀
    have hc := congrArg (fun w => weylToPBW k w (bigIdx cq₀)) hf
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.map_smul,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, map_zero,
      Finsupp.zero_apply] at hc
    have hdiag : weylToPBW k ((monoR cq₀.2).1 * xMod cq₀.1) (bigIdx cq₀) = 1 := by
      have hnot : bigIdx cq₀ ∉ (weylToPBW k
          ((monoR cq₀.2).1 * xMod cq₀.1 - weylMono k (bigIdx cq₀))).support :=
        fun hm => lt_irrefl _ (hlead_term cq₀.1 cq₀.2 _ hm)
      rw [Finsupp.notMem_support_iff, map_sub, Finsupp.sub_apply, weylToPBW_weylMono,
        Finsupp.single_eq_same, sub_eq_zero] at hnot
      exact hnot
    have hoff : ∀ cq ∈ f.support, cq ≠ cq₀ →
        weylToPBW k ((monoR cq.2).1 * xMod cq.1) (bigIdx cq₀) = 0 := fun cq hcq hne' => by
      have hlt : pbwLt (bigIdx cq) (bigIdx cq₀) :=
        (hmax (bigIdx cq) (Finset.mem_map.mpr ⟨cq, hcq, rfl⟩)).resolve_left
          (fun he => hne' (bigIdx.injective he))
      have hdeg_le : pbwDeg (bigIdx cq) ≤ pbwDeg (bigIdx cq₀) := by
        rcases hlt with h | ⟨h, _⟩ <;> exact h.le
      have hnot : bigIdx cq₀ ∉ (weylToPBW k
          ((monoR cq.2).1 * xMod cq.1 - weylMono k (bigIdx cq))).support :=
        fun hm => not_lt_of_ge hdeg_le (hlead_term cq.1 cq.2 _ hm)
      rw [Finsupp.notMem_support_iff, map_sub, Finsupp.sub_apply, weylToPBW_weylMono,
        Finsupp.single_apply, if_neg (fun he => hne' (bigIdx.injective he)), sub_zero] at hnot
      exact hnot
    rw [Finset.sum_eq_single cq₀ (fun cq hcq hne' => by rw [hoff cq hcq hne', mul_zero])
      (fun hm => (hm hcq₀).elim), hdiag, mul_one] at hc
    exact (Finsupp.mem_support_iff.mp hcq₀) hc
  let bigBasis : Module.Basis ((Fin n → Fin p) × PBWIdx n) k A :=
    Module.Basis.mk hlin_ind fun w _ =>
      hspan_all ((weylToPBW k w).support.sup pbwDeg) w
        (mem_pbwFilt.mpr fun r hr => Finset.le_sup (f := pbwDeg) hr)
  let cZero : Fin n → Fin p := fun _ => ⟨0, hp.pos⟩
  have hxMod_zero : xMod cZero = 1 := by simp [xMod, cZero, finProd_one]
  have hR_decomp : ∀ w : A, w ∈ R ↔
      ∀ (c : Fin n → Fin p) (q : PBWIdx n), c ≠ cZero → bigBasis.repr w (c, q) = 0 := by
    intro w
    refine ⟨fun hw => ?_, fun hzero => ?_⟩
    · by_contra hnot
      have hex : ∃ cq : (Fin n → Fin p) × PBWIdx n,
          cq.1 ≠ cZero ∧ bigBasis.repr w cq ≠ 0 := by
        by_contra h
        exact hnot fun c q hne => Classical.not_not.mp fun hnz => h ⟨(c, q), hne, hnz⟩
      let bad : Finset ((Fin n → Fin p) × PBWIdx n) := by
        classical exact (bigBasis.repr w).support.filter fun cq => cq.1 ≠ cZero
      have hbad_ne : bad.Nonempty := by
        classical
        obtain ⟨cq, h1, h2⟩ := hex
        exact ⟨cq, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h2, h1⟩⟩
      have hex_i : ∃ i : Fin n, ∃ cq ∈ bad, 0 < (cq.1 i).1 := by
        obtain ⟨cq, hcq⟩ := hbad_ne
        have hne : cq.1 ≠ cZero := by classical exact (Finset.mem_filter.mp hcq).2
        have : ∃ i : Fin n, cq.1 i ≠ cZero i := by
          by_contra h
          exact hne (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
        obtain ⟨i, hi⟩ := this
        exact ⟨i, cq, hcq, Nat.pos_of_ne_zero fun h0 => hi (Fin.ext h0)⟩
      obtain ⟨i₀, cq₁, hcq₁, hpos₁⟩ := hex_i
      let bad_i : Finset ((Fin n → Fin p) × PBWIdx n) := by
        classical exact bad.filter fun cq => 0 < (cq.1 i₀).1
      have hbi_ne : bad_i.Nonempty := by
        classical exact ⟨cq₁, Finset.mem_filter.mpr ⟨hcq₁, hpos₁⟩⟩
      let maxDeg : ℕ := bad_i.sup fun cq => (cq.1 i₀).1
      obtain ⟨cq₀, hcq₀, hmax_i⟩ : ∃ cq₀ ∈ bad_i, (cq₀.1 i₀).1 = maxDeg := by
        obtain ⟨cq₀, hcq₀, hsup⟩ := Finset.exists_mem_eq_sup bad_i hbi_ne (fun cq => (cq.1 i₀).1)
        exact ⟨cq₀, hcq₀, hsup.symm⟩
      have hpos₀ : 0 < (cq₀.1 i₀).1 := by classical exact (Finset.mem_filter.mp hcq₀).2
      let v₀ : Fin n → ZMod p := fun j => if j = i₀ then 1 else 0
      let g₀ : A ≃ₐ[k] A := artinSchreierAut k p v₀
      have hg₀G : g₀ ∈ G := ⟨v₀, artinSchreierAut_weylX k p v₀, artinSchreierAut_weylD k p v₀⟩
      have hgw_zero : g₀ w - w = 0 := sub_eq_zero.mpr (hw g₀ hg₀G)
      have hxMod_shift : ∀ c : Fin n → Fin p,
          g₀ (xMod c) - xMod c =
            ∑ m : Fin (c i₀).1,
              (((c i₀).1.choose m.1 : ℕ) : k) •
                xMod (Function.update c i₀ ⟨m.1, lt_trans m.2 (c i₀).2⟩) := fun c => by
        dsimp [xMod]
        have hgc : ∀ a b : Fin n,
            g₀ (weylX k a) ^ (c a).1 * g₀ (weylX k b) ^ (c b).1 =
              g₀ (weylX k b) ^ (c b).1 * g₀ (weylX k a) ^ (c a).1 := fun a b => by
          have hc : weylX k a ^ (c a).1 * weylX k b ^ (c b).1 =
              weylX k b ^ (c b).1 * weylX k a ^ (c a).1 :=
            (((show Commute (weylX k a) (weylX k b) from weylX_comm k a b).pow_left _).pow_right
              _).eq
          simpa only [map_mul, map_pow] using congrArg g₀ hc
        have hxc : ∀ (d : Fin n → Fin p) (a b : Fin n),
            weylX k a ^ (d a).1 * weylX k b ^ (d b).1 =
              weylX k b ^ (d b).1 * weylX k a ^ (d a).1 := fun d a b =>
          (((show Commute (weylX k a) (weylX k b) from weylX_comm k a b).pow_left _).pow_right _).eq
        rw [finProd_map g₀, show finProd (fun i => g₀ (weylX k i ^ (c i).1)) =
            finProd (fun i => g₀ (weylX k i) ^ (c i).1) by simp only [map_pow],
          finProd_mul_erase hgc i₀, finProd_mul_erase (hxc c) i₀]
        have hother : (((List.finRange n).erase i₀).map fun j => g₀ (weylX k j) ^ (c j).1) =
            (((List.finRange n).erase i₀).map fun j => weylX k j ^ (c j).1) :=
          List.map_congr_left fun j hj => by
            have hji : j ≠ i₀ := fun h => (List.nodup_finRange n).not_mem_erase (h ▸ hj)
            have hgj : g₀ (weylX k j) = weylX k j := by
              change artinSchreierAut k p v₀ (weylX k j) = weylX k j
              rw [artinSchreierAut_weylX]
              dsimp only [v₀]
              rw [if_neg hji, map_zero, map_zero, add_zero]
            rw [hgj]
        have hi₀_eq : g₀ (weylX k i₀) ^ (c i₀).1 - weylX k i₀ ^ (c i₀).1 =
            ∑ m : Fin (c i₀).1, (((c i₀).1.choose m.1 : ℕ) : k) • weylX k i₀ ^ m.1 := by
          have hg : g₀ (weylX k i₀) = weylX k i₀ + 1 := by
            rw [artinSchreierAut_weylX]; simp [v₀]
          rw [hg, (Commute.one_right (weylX k i₀)).add_pow, Finset.sum_range_succ,
            Nat.choose_self, one_pow, mul_one, Nat.cast_one, mul_one, add_sub_cancel_right,
            ← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun m _ => by
            rw [Algebra.smul_def, map_natCast, one_pow, mul_one, (Nat.cast_commute _ _).eq]
        rw [hother, ← sub_mul, hi₀_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [smul_mul_assoc]; refine congrArg _ ?_
        let c' := Function.update c i₀ ⟨m.1, lt_trans m.2 (c i₀).2⟩
        rw [finProd_mul_erase (hxc c') i₀]
        refine congrArg₂ (· * ·) (by simp [c'])
          (congrArg List.prod (List.map_congr_left fun j hj => ?_))
        have hji : j ≠ i₀ := fun h => (List.nodup_finRange n).not_mem_erase (h ▸ hj)
        simp [c', hji]
      let cTarget : Fin n → Fin p :=
        Function.update cq₀.1 i₀ ⟨(cq₀.1 i₀).1 - 1, by have := (cq₀.1 i₀).2; omega⟩
      have hdiff_exp : g₀ w - w = (bigBasis.repr w).sum fun cq r =>
          r • ∑ m : Fin (cq.1 i₀).1, (((cq.1 i₀).1.choose m.1 : ℕ) : k) •
            bigBasis (Function.update cq.1 i₀ ⟨m.1, lt_trans m.2 (cq.1 i₀).2⟩, cq.2) := by
        conv_lhs => rw [← bigBasis.linearCombination_repr w]
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
        rw [← Finset.sum_sub_distrib]
        simp_rw [← smul_sub]
        refine Finset.sum_congr rfl fun cq _ => congrArg (bigBasis.repr w cq • ·) ?_
        dsimp only [bigBasis]; simp_rw [Module.Basis.mk_apply]
        rw [map_mul, (monoR cq.2).2 g₀ hg₀G, ← mul_sub, hxMod_shift, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => mul_smul_comm _ _ _
      have hcoord := congrArg (fun z => bigBasis.repr z (cTarget, cq₀.2)) hgw_zero
      rw [map_zero, Finsupp.zero_apply, hdiff_exp, Finsupp.sum, map_sum,
        Finsupp.finsetSum_apply] at hcoord
      have hcq₀_supp : cq₀ ∈ (bigBasis.repr w).support := by
        classical exact (Finset.mem_filter.mp (Finset.mem_filter.mp hcq₀).1).1
      rw [Finset.sum_eq_single cq₀] at hcoord
      · simp only [map_smul, map_sum, bigBasis.repr_self, Finsupp.smul_apply,
          Finsupp.finsetSum_apply, smul_eq_mul] at hcoord
        let m₀ : Fin (cq₀.1 i₀).1 := ⟨(cq₀.1 i₀).1 - 1, by omega⟩
        rw [Finset.sum_eq_single m₀] at hcoord
        · have hupd : Function.update cq₀.1 i₀ ⟨m₀.1, lt_trans m₀.2 (cq₀.1 i₀).2⟩ = cTarget := rfl
          rw [hupd, Finsupp.single_eq_same, mul_one] at hcoord
          have hch : (cq₀.1 i₀).1.choose ((cq₀.1 i₀).1 - 1) = (cq₀.1 i₀).1 := by
            set t := (cq₀.1 i₀).1 - 1
            rw [show (cq₀.1 i₀).1 = t + 1 from by omega]
            exact Nat.choose_succ_self_right t
          simp only [m₀, hch] at hcoord
          have hcast_ne : (((cq₀.1 i₀).1 : ℕ) : k) ≠ 0 := fun h0 =>
            Nat.not_dvd_of_pos_of_lt hpos₀ (cq₀.1 i₀).2 ((CharP.cast_eq_zero_iff k p _).mp h0)
          exact mul_ne_zero (Finsupp.mem_support_iff.mp hcq₀_supp) hcast_ne hcoord
        · intro m _ hm
          rw [Finsupp.single_eq_of_ne, mul_zero]
          intro he
          have := congrArg Fin.val (congrFun (congrArg Prod.fst he) i₀)
          simp only [cTarget, Function.update_self] at this
          exact hm (Fin.ext this.symm)
        · exact fun hm => (hm (Finset.mem_univ m₀)).elim
      · intro cq hcq hne_cq
        simp only [map_smul, map_sum, bigBasis.repr_self, Finsupp.smul_apply,
          Finsupp.finsetSum_apply, smul_eq_mul]
        rw [Finset.sum_eq_zero, mul_zero]
        intro m _
        rw [Finsupp.single_apply, if_neg, mul_zero]
        intro he
        have he1 := (Prod.mk.inj he).1
        have he2 := (Prod.mk.inj he).2
        have hpos_cq : 0 < (cq.1 i₀).1 := lt_of_le_of_lt (Nat.zero_le _) m.2
        have hcq_ne0 : cq.1 ≠ cZero := fun h0 => by simp [h0, cZero] at hpos_cq
        have hcq_bi : cq ∈ bad_i := by
          classical
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hcq, hcq_ne0⟩, hpos_cq⟩
        have hle_max : (cq.1 i₀).1 ≤ (cq₀.1 i₀).1 :=
          hmax_i.symm ▸ Finset.le_sup (f := fun x => (x.1 i₀).1) hcq_bi
        have hmi : m.1 = (cq₀.1 i₀).1 - 1 := by
          have := congrArg Fin.val (congrFun he1 i₀)
          simpa [cTarget] using this
        have hm_lt := m.2
        have heq_i : cq.1 i₀ = cq₀.1 i₀ := Fin.ext (by omega)
        refine hne_cq (Prod.ext (funext fun j => ?_) he2)
        by_cases hji : j = i₀
        · subst hji; exact heq_i
        · have := congrFun he1 j
          simpa [cTarget, hji] using this
      · exact fun hm => (hm hcq₀_supp).elim
    · rw [← bigBasis.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum]
      refine R.sum_mem fun cq hcq => ?_
      by_cases hc : cq.1 = cZero
      · have hbe : bigBasis cq = (monoR cq.2).1 := by
          simp [bigBasis, hc, hxMod_zero]
        rw [hbe]
        exact R.smul_mem (monoR cq.2).2 _
      · simp [hzero cq.1 cq.2 hc]
  have hbasisR_li : LinearIndependent R xMod := by
    rw [Fintype.linearIndependent_iff]
    intro f hf c
    apply Subtype.ext
    apply bigBasis.repr.injective
    refine Finsupp.ext fun ⟨c', q⟩ => ?_
    rw [Subalgebra.coe_zero, map_zero, Finsupp.zero_apply]
    by_cases hcc : c' = cZero
    · subst hcc
      have hrepr : ∀ (r : R) (c₁ : Fin n → Fin p),
          r.1 * xMod c₁ = (bigBasis.repr r.1).sum fun cq s =>
            if cq.1 = cZero then s • bigBasis (c₁, cq.2) else 0 := fun r c₁ => by
        conv_lhs => rw [← bigBasis.linearCombination_repr r.1]
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, smul_mul_assoc]
        refine Finset.sum_congr rfl fun cq hcq => ?_
        by_cases h0 : cq.1 = cZero
        · rw [if_pos h0]
          simp [bigBasis, h0, hxMod_zero]
        · exfalso
          exact (Finsupp.mem_support_iff.mp hcq) ((hR_decomp r.1).mp r.2 cq.1 cq.2 h0)
      have hc0 := congrArg (fun z => bigBasis.repr z (c, q)) hf
      simp only [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.zero_apply] at hc0
      have hterm : ∀ c₁ : Fin n → Fin p,
          bigBasis.repr ((f c₁) • xMod c₁) (c, q) =
            if c₁ = c then bigBasis.repr (f c).1 (cZero, q) else 0 := fun c₁ => by
        change bigBasis.repr ((f c₁).1 * xMod c₁) (c, q) = _
        rw [hrepr (f c₁) c₁, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
        by_cases h1 : c₁ = c
        · subst h1
          by_cases hmem : (cZero, q) ∈ (bigBasis.repr (f c₁).1).support
          · rw [Finset.sum_eq_single (cZero, q)
              (fun cq _ hne => by
                split_ifs with h0
                · simp only [map_smul, bigBasis.repr_self, Finsupp.smul_apply, smul_eq_mul,
                    Finsupp.single_apply]
                  rw [if_neg (fun he => hne (Prod.ext h0 (Prod.mk.inj he).2)), mul_zero]
                · simp)
              (fun hm => (hm hmem).elim), if_pos rfl]
            simp
          · rw [if_pos rfl, Finsupp.notMem_support_iff.mp hmem, Finset.sum_eq_zero]
            intro cq hcq
            split_ifs with h0
            · simp only [map_smul, bigBasis.repr_self, Finsupp.smul_apply, smul_eq_mul,
                Finsupp.single_apply]
              rw [if_neg (fun he => hmem
                ((show cq = (cZero, q) from Prod.ext h0 (Prod.mk.inj he).2) ▸ hcq)), mul_zero]
            · simp
        · rw [if_neg h1, Finset.sum_eq_zero]
          intro cq _
          split_ifs with h0
          · simp only [map_smul, bigBasis.repr_self, Finsupp.smul_apply, smul_eq_mul,
              Finsupp.single_apply]
            rw [if_neg (fun he => h1 (Prod.mk.inj he).1), mul_zero]
          · simp
      simp_rw [hterm] at hc0
      simpa using hc0
    · exact (hR_decomp (f c).1).mp (f c).2 c' q hcc
  have hbasisR_span : Submodule.span R (Set.range xMod) = ⊤ := top_unique fun w _ => by
    rw [← bigBasis.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun cq _ => ?_
    have heq : bigBasis.repr w cq • bigBasis cq =
        (bigBasis.repr w cq • monoR cq.2) • xMod cq.1 := by
      dsimp only [bigBasis]; rw [Module.Basis.mk_apply]
      change bigBasis.repr w cq • ((monoR cq.2).1 * xMod cq.1) =
        (bigBasis.repr w cq • (monoR cq.2).1) * xMod cq.1
      rw [smul_mul_assoc]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨cq.1, rfl⟩)
  have hφ_mono : ∀ q : PBWIdx n, φ (weylMono k q) =
      ((-1 : k) ^ (∑ i : Fin n, q.2 i)) • monoR q := fun q => by
    change φ.toRingHom
        (finProd (fun i => weylX k i ^ q.1 i) * finProd (fun i => weylD k i ^ q.2 i)) = _
    rw [map_mul, finProd_map φ.toRingHom, finProd_map φ.toRingHom]
    have hX : finProd (fun i => φ.toRingHom (weylX k i ^ q.1 i)) =
        finProd (fun i => yR i ^ q.1 i) :=
      congrArg finProd (funext fun i => by
        change φ (weylX k i ^ q.1 i) = _
        rw [map_pow, show φ (weylX k i) = yR i from weylLift_weylX _ _ _ _ _ i])
    have hD : finProd (fun i => φ.toRingHom (weylD k i ^ q.2 i)) =
        ((-1 : k) ^ (∑ i : Fin n, q.2 i)) •
          finProd (fun i : Fin n => (⟨weylD k i, hd_mem i⟩ : R) ^ q.2 i) := by
      have ht : ∀ i : Fin n, φ.toRingHom (weylD k i ^ q.2 i) =
          ((-1 : k) ^ q.2 i) • (⟨weylD k i, hd_mem i⟩ : R) ^ q.2 i := fun i => by
        change φ (weylD k i ^ q.2 i) = _
        rw [map_pow, show φ (weylD k i) = dR i from weylLift_weylD _ _ _ _ _ i,
          show dR i = (-1 : k) • ⟨weylD k i, hd_mem i⟩ from Subtype.ext (by simp [dR]), smul_pow]
      simp_rw [ht]; rw [finProd_smul, Finset.prod_pow_eq_pow_sum]
    rw [hX, hD, mul_smul_comm]
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun w₁ w₂ he => ?_, fun r => ?_⟩
    · apply (pbwEquiv k n).injective
      ext q
      have hsub : (φ (w₁ - w₂)).1 = 0 := by rw [map_sub, he, sub_self]; rfl
      have hc := congrArg (fun z => bigBasis.repr z (cZero, q)) hsub
      rw [weyl_eq_sum_pbw k (w₁ - w₂), Finsupp.sum, map_sum] at hc
      simp only [map_smul, hφ_mono, smul_smul, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul, map_zero, Finsupp.zero_apply, map_sum, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, smul_eq_mul] at hc
      have hbm : ∀ q' : PBWIdx n, (monoR q').1 = bigBasis (cZero, q') := fun q' => by
        simp [bigBasis, hxMod_zero]
      simp_rw [hbm, bigBasis.repr_self, Finsupp.single_apply, mul_boole] at hc
      have hval : weylToPBW k (w₁ - w₂) q * (-1 : k) ^ (∑ i, q.2 i) = 0 := by
        by_cases hq : q ∈ (weylToPBW k (w₁ - w₂)).support
        · rwa [Finset.sum_eq_single q
            (fun q' _ hne => if_neg fun he' => hne (Prod.mk.inj he').2)
            (fun hm => (hm hq).elim), if_pos rfl] at hc
        · rw [Finsupp.notMem_support_iff.mp hq, zero_mul]
      have h0 := (mul_eq_zero.mp hval).resolve_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      change weylToPBW k w₁ q = weylToPBW k w₂ q
      exact sub_eq_zero.mp (by simpa [map_sub] using h0)
    · let w : A := (bigBasis.repr r.1).sum fun cq s =>
        if cq.1 = cZero then (s * (-1 : k) ^ (∑ i, cq.2.2 i)) • weylMono k cq.2 else 0
      refine ⟨w, Subtype.ext ?_⟩
      dsimp [w]
      rw [Finsupp.sum, map_sum, AddSubmonoidClass.coe_finsetSum]
      conv_rhs => rw [← bigBasis.linearCombination_repr r.1, Finsupp.linearCombination_apply,
        Finsupp.sum]
      refine Finset.sum_congr rfl fun cq hcq => ?_
      by_cases h0 : cq.1 = cZero
      · rw [if_pos h0, map_smul, hφ_mono, smul_smul, mul_assoc, ← pow_add, ← two_mul,
          pow_mul, neg_one_sq, one_pow, mul_one, SetLike.val_smul]
        simp [bigBasis, h0, hxMod_zero]
      · exfalso
        exact (Finsupp.mem_support_iff.mp hcq) ((hR_decomp r.1).mp r.2 cq.1 cq.2 h0)
  exact ⟨⟨Module.Basis.mk hbasisR_li hbasisR_span.ge⟩,
    ⟨(AlgEquiv.ofBijective φ hφ_bij).symm⟩⟩

private lemma signSubgroup_hasFullTraceIdeal (k : Type*) [Field k] {n : ℕ} (hn : 1 ≤ n)
    (h2 : (2 : k) ≠ 0) :
    let G := signSubgroup k n
    let _ : Fintype G := @Fintype.ofFinite G (signSubgroup_card k hn h2).1
    HasFullTraceIdeal k n G := by
  intro G hFin
  let _ : Fintype G := hFin
  obtain ⟨_, hcard2, _⟩ := signSubgroup_card k hn h2
  have hfc : Fintype.card G = 2 := by rwa [← Nat.card_eq_fintype_card]
  have hcard : (Fintype.card G : k) ≠ 0 := by rw [hfc]; exact h2
  let i₀ : Fin n := ⟨0, hn⟩
  let B := SkewGrp (autAct G)
  let e : B := skewAvg G
  let x₀ : B := skewOfA (autAct G) (weylX k i₀)
  let d₀ : B := skewOfA (autAct G) (weylD k i₀)
  let u : Fin 3 → B := ![1, d₀, -x₀]
  let v : Fin 3 → B := ![1, x₀, d₀]
  refine ⟨hcard, 3, u, v, skewGrp_ext fun g => ?_⟩
  rw [Fin.sum_univ_three, add_assoc]
  dsimp only [u, v, x₀, d₀, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hadd_c : ∀ a b : B, (a + b).coeff g = a.coeff g + b.coeff g := fun _ _ => rfl
  have hneg_c : ∀ a : B, (-a).coeff g = -a.coeff g := fun _ => rfl
  rw [one_mul, mul_one, neg_mul, neg_mul, hadd_c, hadd_c, hneg_c,
    skew_mul_ofA_coeff, skewOfA_mul_coeff, skew_mul_ofA_coeff, skewOfA_mul_coeff]
  let c2 : WeylAlgebra k n := algebraMap k (WeylAlgebra k n) (Fintype.card G : k)⁻¹
  change c2 + (weylD k i₀ * c2 * g.1 (weylX k i₀) + -(weylX k i₀ * c2 * g.1 (weylD k i₀))) =
    (1 : B).coeff g
  have hc2 : ∀ w : WeylAlgebra k n, w * c2 = c2 * w := fun w =>
    (Algebra.commutes (Fintype.card G : k)⁻¹ w).symm
  rw [hc2 (weylD k i₀), hc2 (weylX k i₀)]
  rcases g.2 with ⟨hx, hd⟩ | ⟨hx, hd⟩
  · have hg1 : g = 1 := Subtype.ext <| weyl_algEquiv_ext hx hd
    subst hg1
    have h1c : (1 : B).coeff 1 = 1 := by classical exact if_pos rfl
    rw [h1c, show (1 : G).1 (weylX k i₀) = weylX k i₀ from rfl,
      show (1 : G).1 (weylD k i₀) = weylD k i₀ from rfl]
    have hcomm : c2 * weylD k i₀ * weylX k i₀ + -(c2 * weylX k i₀ * weylD k i₀) = c2 := by
      calc c2 * weylD k i₀ * weylX k i₀ + -(c2 * weylX k i₀ * weylD k i₀)
          = c2 * (weylD k i₀ * weylX k i₀ - weylX k i₀ * weylD k i₀) := by
            rw [mul_sub, mul_assoc, mul_assoc, sub_eq_add_neg]
        _ = c2 := by rw [weylD_mul_weylX, if_pos rfl, add_sub_cancel_left, mul_one]
    rw [hcomm, ← two_mul]
    change (2 : WeylAlgebra k n) * algebraMap k _ (Fintype.card G : k)⁻¹ = 1
    rw [hfc, Nat.cast_ofNat, ← map_ofNat (algebraMap k (WeylAlgebra k n)) 2, ← map_mul,
      mul_inv_cancel₀ h2, map_one]
  · have hgne : g ≠ 1 := fun h1 => by
      have h0 := hx i₀
      rw [h1] at h0
      change weylX k i₀ = -weylX k i₀ at h0
      have hc := congrArg (fun w => weylToPBW k w (idxDelta i₀, 0)) h0
      rw [map_neg, Finsupp.neg_apply, weylX_eq_weylMono, weylToPBW_weylMono,
        Finsupp.single_eq_same] at hc
      exact h2 (by rw [← one_add_one_eq_two]; exact add_eq_zero_iff_neg_eq.mpr hc.symm)
    have h1c : (1 : B).coeff g = 0 := by classical exact if_neg hgne
    rw [h1c, hx i₀, hd i₀, mul_neg, mul_neg, neg_neg]
    have hcomm : -(c2 * weylD k i₀ * weylX k i₀) + c2 * weylX k i₀ * weylD k i₀ = -c2 := by
      calc -(c2 * weylD k i₀ * weylX k i₀) + c2 * weylX k i₀ * weylD k i₀
          = -(c2 * (weylD k i₀ * weylX k i₀ - weylX k i₀ * weylD k i₀)) := by
            rw [mul_sub, mul_assoc, mul_assoc, neg_sub, sub_eq_add_neg, add_comm]
        _ = -c2 := by rw [weylD_mul_weylX, if_pos rfl, add_sub_cancel_left, mul_one]
    rw [hcomm, add_neg_cancel]

private lemma weylMono_scale_mem_center (K : Type*) [CommRing K] (ℓ : ℕ) [CharP K ℓ]
    {n : ℕ} (q : PBWIdx n) :
    weylMono K (ℓ • q.1, ℓ • q.2) ∈ Subalgebra.center K (WeylAlgebra K n) := by
  rw [weylMono_scale_eq K ℓ q]
  have hlist : ∀ (f : Fin n → WeylAlgebra K n)
      (_ : ∀ i, f i ∈ Subalgebra.center K (WeylAlgebra K n)) (L : List (Fin n)),
      (L.map f).prod ∈ Subalgebra.center K (WeylAlgebra K n) := fun f hf L => by
    induction L with
    | nil => exact Subalgebra.one_mem _
    | cons i L ih => exact Subalgebra.mul_mem _ (hf i) ih
  exact Subalgebra.mul_mem _
    (hlist _ (fun i => Subalgebra.pow_mem _ (weylX_pow_char_mem_center K ℓ i) _) _)
    (hlist _ (fun i => Subalgebra.pow_mem _ (weylD_pow_char_mem_center K ℓ i) _) _)

private noncomputable def weylZCoord (F : Type*) [CommRing F] (p : ℕ) [CharP F p] {n : ℕ}
    (w : WeylAlgebra F n) (μν : (Fin n → Fin p) × (Fin n → Fin p)) :
    Subalgebra.center F (WeylAlgebra F n) :=
  ⟨∑ q' ∈ (weylToPBW F w).support,
    if (fun i => q'.1 i % p, fun i => q'.2 i % p) =
        (fun i => (μν.1 i).1, fun i => (μν.2 i).1) then
      weylToPBW F w q' •
        weylMono F (p • (fun i => q'.1 i / p), p • (fun i => q'.2 i / p))
    else 0,
    Subalgebra.sum_mem _ fun q' _ => by
      split_ifs
      · exact Subalgebra.smul_mem _
          (weylMono_scale_mem_center F p (fun i => q'.1 i / p, fun i => q'.2 i / p)) _
      · exact Subalgebra.zero_mem _⟩

private lemma weylZCoord_zero (F : Type*) [CommRing F] (p : ℕ) [CharP F p] {n : ℕ}
    (μν : (Fin n → Fin p) × (Fin n → Fin p)) :
    weylZCoord F p (0 : WeylAlgebra F n) μν = 0 :=
  Subtype.ext (by simp [weylZCoord])

private lemma weylZCoord_decomp (F : Type*) [CommRing F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {n : ℕ} (w : WeylAlgebra F n) :
    w = ∑ μν : (Fin n → Fin p) × (Fin n → Fin p), (weylZCoord F p w μν).1 *
      weylMono F (fun i => (μν.1 i).1, fun i => (μν.2 i).1) := by
  have hp : p.Prime := Fact.out
  conv_lhs => rw [weyl_eq_sum_pbw F w, Finsupp.sum]
  dsimp only [weylZCoord]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => ?_
  let μν₀ : (Fin n → Fin p) × (Fin n → Fin p) :=
    (fun i => ⟨q'.1 i % p, Nat.mod_lt _ hp.pos⟩,
     fun i => ⟨q'.2 i % p, Nat.mod_lt _ hp.pos⟩)
  rw [Finset.sum_eq_single μν₀]
  · rw [if_pos rfl, smul_mul_assoc]
    refine congrArg (weylToPBW F w q' • ·) ?_
    symm
    refine (weylMono_mul_of_dvd_snd F p _ _ fun i => dvd_mul_right p _).trans ?_
    exact congrArg (weylMono F) (Prod.ext
      (funext fun i => Nat.div_add_mod (q'.1 i) p)
      (funext fun i => Nat.div_add_mod (q'.2 i) p))
  · intro μν _ hne
    rw [if_neg, zero_mul]
    intro he
    exact hne (Prod.ext
      (funext fun i => Fin.ext (congrFun (Prod.mk.inj he).1 i).symm)
      (funext fun i => Fin.ext (congrFun (Prod.mk.inj he).2 i).symm))
  · exact fun hm => (hm (Finset.mem_univ _)).elim

private lemma weylZCoord_uniq (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {n : ℕ} (f : (Fin n → Fin p) × (Fin n → Fin p) → Subalgebra.center F (WeylAlgebra F n))
    (hf : (∑ μν' : (Fin n → Fin p) × (Fin n → Fin p), (f μν').1 *
      weylMono F (fun i => (μν'.1 i).1, fun i => (μν'.2 i).1)) = 0)
    (μν : (Fin n → Fin p) × (Fin n → Fin p)) :
    f μν = 0 := by
  refine Subtype.ext ((pbwEquiv F n).injective (Finsupp.ext fun q => ?_))
  change weylToPBW F (f μν).1 q = weylToPBW F (0 : Subalgebra.center F (WeylAlgebra F n)).1 q
  rw [Subalgebra.coe_zero, map_zero, Finsupp.zero_apply]
  by_cases hdiv : ∀ i : Fin n, p ∣ q.1 i ∧ p ∣ q.2 i
  · let r : PBWIdx n := (fun i => p * (q.1 i / p) + (μν.1 i).1,
      fun i => p * (q.2 i / p) + (μν.2 i).1)
    have h0 : weylToPBW F (∑ μν' : (Fin n → Fin p) × (Fin n → Fin p), (f μν').1 *
        weylMono F (fun i => (μν'.1 i).1, fun i => (μν'.2 i).1)) r = 0 := by
      rw [hf, map_zero, Finsupp.zero_apply]
    rw [map_sum, Finsupp.finsetSum_apply] at h0
    have hterm : ∀ μν' : (Fin n → Fin p) × (Fin n → Fin p),
        weylToPBW F ((f μν').1 *
          weylMono F (fun i => (μν'.1 i).1, fun i => (μν'.2 i).1)) r =
          if μν' = μν then weylToPBW F (f μν).1 q else 0 := fun μν' => by
      have hfz := (mem_weyl_center_iff F p (f μν').1).mp (f μν').2
      have hfeq : (f μν').1 * weylMono F (fun i => (μν'.1 i).1, fun i => (μν'.2 i).1) =
          ∑ q' ∈ (weylToPBW F (f μν').1).support, weylToPBW F (f μν').1 q' •
            weylMono F (fun i => q'.1 i + (μν'.1 i).1,
              fun i => q'.2 i + (μν'.2 i).1) := by
        conv_lhs => rw [weyl_eq_sum_pbw F (f μν').1, Finsupp.sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q' hq' => ?_
        rw [smul_mul_assoc]
        exact congrArg (weylToPBW F (f μν').1 q' • ·)
          (weylMono_mul_of_dvd_snd F p _ _ fun i => (hfz q' hq' i).2)
      rw [hfeq, map_sum, Finsupp.finsetSum_apply]
      simp only [map_smul, weylToPBW_weylMono, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_apply, mul_boole]
      by_cases hne : μν' = μν
      · subst hne
        rw [if_pos rfl]
        by_cases hq_mem : q ∈ (weylToPBW F (f μν').1).support
        · rw [Finset.sum_eq_single q]
          · rw [if_pos (Prod.ext
              (funext fun i => congrArg (· + (μν'.1 i).1)
                (Nat.mul_div_cancel' (hdiv i).1).symm)
              (funext fun i => congrArg (· + (μν'.2 i).1)
                (Nat.mul_div_cancel' (hdiv i).2).symm))]
          · intro q' _ hqne
            refine if_neg fun he => hqne (Prod.ext
              (funext fun i => ?_) (funext fun i => ?_))
            · have := congrFun (Prod.mk.inj he).1 i
              have hd := Nat.mul_div_cancel' (hdiv i).1
              omega
            · have := congrFun (Prod.mk.inj he).2 i
              have hd := Nat.mul_div_cancel' (hdiv i).2
              omega
          · exact fun hm => (hm hq_mem).elim
        · rw [Finsupp.notMem_support_iff.mp hq_mem]
          refine Finset.sum_eq_zero fun q' hq' => if_neg fun he => hq_mem ?_
          have hqq : q' = q := Prod.ext
            (funext fun i => by
              have := congrFun (Prod.mk.inj he).1 i
              have hd := Nat.mul_div_cancel' (hdiv i).1
              omega)
            (funext fun i => by
              have := congrFun (Prod.mk.inj he).2 i
              have hd := Nat.mul_div_cancel' (hdiv i).2
              omega)
          exact hqq ▸ hq'
      · rw [if_neg hne]
        refine Finset.sum_eq_zero fun q' hq' => if_neg fun he => ?_
        refine hne (Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => Fin.ext ?_))
        · have := congrArg (· % p) (congrFun (Prod.mk.inj he).1 i)
          obtain ⟨m, hm⟩ := (hfz q' hq' i).1
          simpa [r, hm, Nat.mul_add_mod, Nat.mod_eq_of_lt (μν'.1 i).2,
            Nat.mod_eq_of_lt (μν.1 i).2] using this
        · have := congrArg (· % p) (congrFun (Prod.mk.inj he).2 i)
          obtain ⟨m, hm⟩ := (hfz q' hq' i).2
          simpa [r, hm, Nat.mul_add_mod, Nat.mod_eq_of_lt (μν'.2 i).2,
            Nat.mod_eq_of_lt (μν.2 i).2] using this
    simp_rw [hterm] at h0
    simpa using h0
  · by_contra hne
    exact hdiv fun i => (mem_weyl_center_iff F p (f μν).1).mp (f μν).2 q
      (Finsupp.mem_support_iff.mpr hne) i

private lemma weylZCoord_zmul (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {n : ℕ} (z : Subalgebra.center F (WeylAlgebra F n)) (w : WeylAlgebra F n)
    (μν : (Fin n → Fin p) × (Fin n → Fin p)) :
    weylZCoord F p (z.1 * w) μν = z * weylZCoord F p w μν := by
  refine sub_eq_zero.mp (weylZCoord_uniq F p
    (fun m => weylZCoord F p (z.1 * w) m - z * weylZCoord F p w m) ?_ μν)
  simp_rw [AddSubgroupClass.coe_sub, sub_mul, Finset.sum_sub_distrib,
    ← weylZCoord_decomp F p (z.1 * w), MulMemClass.coe_mul, mul_assoc, ← Finset.mul_sum,
    ← weylZCoord_decomp F p w, sub_self]

private lemma weylZCoord_add (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {n : ℕ} (w₁ w₂ : WeylAlgebra F n) (μν : (Fin n → Fin p) × (Fin n → Fin p)) :
    weylZCoord F p (w₁ + w₂) μν = weylZCoord F p w₁ μν + weylZCoord F p w₂ μν := by
  refine sub_eq_zero.mp (weylZCoord_uniq F p
    (fun m => weylZCoord F p (w₁ + w₂) m - (weylZCoord F p w₁ m + weylZCoord F p w₂ m)) ?_ μν)
  simp_rw [AddSubgroupClass.coe_sub, AddMemClass.coe_add, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← weylZCoord_decomp F p, sub_self]

private lemma weylZCoord_sum (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {n : ℕ} {ι : Type*} (S₀ : Finset ι) (f : ι → WeylAlgebra F n)
    (μν : (Fin n → Fin p) × (Fin n → Fin p)) :
    weylZCoord F p (∑ x ∈ S₀, f x) μν = ∑ x ∈ S₀, weylZCoord F p (f x) μν := by
  classical
  induction S₀ using Finset.induction_on with
  | empty => simp [weylZCoord_zero]
  | @insert x S₀ hx ih => rw [Finset.sum_insert hx, weylZCoord_add, ih, Finset.sum_insert hx]

private lemma symm_local_element_charP (F : Type*) [Field F] [IsAlgClosed F]
    (p : ℕ) [Fact p.Prime] [CharP F p] {n : ℕ} (hn_lt_p : n < p)
    [Fintype (symmetricSubgroup F n)]
    (IF : TwoSidedIdeal (SkewGrp (autAct (symmetricSubgroup F n))))
    (hcard_F : (Fintype.card (symmetricSubgroup F n) : F) ≠ 0)
    (he_IF : skewAvg (symmetricSubgroup F n) ∈ IF)
    (ab : (Fin n → F) × (Fin n → F)) :
    ∃ y ∈ IF, ∀ (g : symmetricSubgroup F n) (q : PBWIdx n),
      centerEval F p ab.1 ab.2
        ⟨∑ q' ∈ (weylToPBW F ((y - 1).coeff g)).support,
          if (fun i => q'.1 i % p, fun i => q'.2 i % p) =
              (fun i => q.1 i % p, fun i => q.2 i % p) then
            weylToPBW F ((y - 1).coeff g) q' •
              weylMono F (p • (fun i => q'.1 i / p), p • (fun i => q'.2 i / p))
          else 0,
          Subalgebra.sum_mem _ fun q' _ => by
            split_ifs
            · exact Subalgebra.smul_mem _
                (weylMono_scale_mem_center F p (fun i => q'.1 i / p, fun i => q'.2 i / p)) _
            · exact Subalgebra.zero_mem _⟩ = 0 := by
  classical
  have hp : p.Prime := Fact.out
  let AF := WeylAlgebra F n
  let ZF := Subalgebra.center F AF
  let GF := symmetricSubgroup F n
  let eqGF : Equiv.Perm (Fin n) ≃* GF := symmetricSubgroupEquiv F n
  let BF := SkewGrp (autAct GF)
  let eF : BF := skewAvg GF
  let Idx := Fin n → Fin p
  let permZ : Equiv.Perm (Fin n) → ZF →ₐ[F] ZF := fun σ =>
    { toFun := fun z => ⟨permAut F σ z.1, Subalgebra.mem_center_iff.mpr fun w => by
        have := congrArg (permAut F σ) (Subalgebra.mem_center_iff.mp z.2 ((permAut F σ).symm w))
        simpa [map_mul] using this⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      commutes' := fun c => Subtype.ext ((permAut F σ).commutes c) }
  rcases ab with ⟨a, b⟩
  let M := Matrix Idx Idx F
  let S : Fin n → M := fun i => Matrix.of fun μ ν =>
    if (∀ j : Fin n, j ≠ i → μ j = ν j) ∧ (ν i).1 + 1 = (μ i).1 then 1 else 0
  let T : Fin n → M := fun i => Matrix.of fun μ ν =>
    if (∀ j : Fin n, j ≠ i → μ j = ν j) ∧ (μ i).1 + 1 = (ν i).1 then ((ν i).1 : F) else 0
  obtain ⟨ρ, hρ_surj, hρ_ker, α, β, hα, hβ, hρX_eq, hρD_eq⟩ :=
    azumaya_weyl_quotient F p a b
  have hρ_X : ∀ i : Fin n, ρ (weylX F i ^ p) = algebraMap F M (a i) := fun i =>
    sub_eq_zero.mp <| by
      rw [← AlgHom.commutes ρ, ← map_sub]
      exact (hρ_ker _).mpr (TwoSidedIdeal.subset_span (Or.inl ⟨i, rfl⟩))
  have hρ_D : ∀ i : Fin n, ρ (weylD F i ^ p) = algebraMap F M (b i) := fun i =>
    sub_eq_zero.mp <| by
      rw [← AlgHom.commutes ρ, ← map_sub]
      exact (hρ_ker _).mpr (TwoSidedIdeal.subset_span (Or.inr ⟨i, rfl⟩))
  have hρ_center : ∀ z : ZF, ρ z.1 = algebraMap F M (centerEval F p a b z) := fun z => by
    have hz := (mem_weyl_center_iff F p z.1).mp z.2
    have hzeq : z.1 = ∑ q ∈ (weylToPBW F z.1).support,
        weylToPBW F z.1 q • weylMono F
          (p • (fun i => q.1 i / p), p • (fun i => q.2 i / p)) := by
      conv_lhs => rw [weyl_eq_sum_pbw F z.1, Finsupp.sum]
      exact Finset.sum_congr rfl fun q hq => congrArg (weylToPBW F z.1 q • ·)
        (congrArg (weylMono F) (Prod.ext
          (funext fun i => (Nat.mul_div_cancel' (hz q hq i).1).symm)
          (funext fun i => (Nat.mul_div_cancel' (hz q hq i).2).symm)))
    have hzev : centerEval F p a b z = ∑ q ∈ (weylToPBW F z.1).support,
        weylToPBW F z.1 q * ((∏ i, a i ^ (q.1 i / p)) * (∏ i, b i ^ (q.2 i / p))) := by
      simp [centerEval, centerEvalLin, Finsupp.sum]
    rw [hzev]; conv_lhs => rw [hzeq]
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes,
      weylMono_scale_eq F p (fun i => q.1 i / p, fun i => q.2 i / p),
      map_mul, finProd_map, finProd_map]
    refine congrArg (algebraMap F M (weylToPBW F z.1 q) * ·) ?_
    have hXc : finProd (fun i => ρ ((weylX F i ^ p) ^ (q.1 i / p))) =
        algebraMap F M (∏ i, a i ^ (q.1 i / p)) := by
      rw [← finProd_eq_prod, finProd_map]
      exact congrArg finProd (funext fun i => by rw [map_pow, hρ_X, ← map_pow])
    have hDc : finProd (fun i => ρ ((weylD F i ^ p) ^ (q.2 i / p))) =
        algebraMap F M (∏ i, b i ^ (q.2 i / p)) := by
      rw [← finProd_eq_prod, finProd_map]
      exact congrArg finProd (funext fun i => by rw [map_pow, hρ_D, ← map_pow])
    rw [hXc, hDc, ← map_mul]
  have hρ_perm : ∀ σ : Equiv.Perm (Fin n), a ∘ σ = a → b ∘ σ = b →
      let Pσ : M := Matrix.of fun μ ν => if (fun i => μ (σ i)) = ν then 1 else 0
      let Qσ : M := Matrix.of fun μ ν => if (fun i => μ (σ⁻¹ i)) = ν then 1 else 0
      ∀ w : AF, ρ (permAut F σ w) = Pσ * ρ w * Qσ := fun σ haσ hbσ => by
    intro Pσ Qσ
    have hpq : Pσ * Qσ = 1 := Matrix.ext fun μ ν => by
      rw [Matrix.mul_apply, Matrix.one_apply]
      dsimp only [Pσ, Qσ, Matrix.of_apply]; simp only [mul_boole]
      rw [Finset.sum_eq_single (fun i => μ (σ i))
        (fun τ _ hne => by rw [if_neg (Ne.symm hne), ite_self])
        (fun hm => (hm (Finset.mem_univ _)).elim), if_pos rfl]
      by_cases h : μ = ν
      · subst h; rw [if_pos rfl]
        exact if_pos (funext fun i => congrArg μ (σ.apply_symm_apply i))
      · rw [if_neg h]; exact if_neg fun he => h (funext fun i => by
          have hi : μ (σ (σ.symm i)) = ν i := congrFun he i; rwa [σ.apply_symm_apply] at hi)
    have hconjM : ∀ (X : M) (μ ν : Idx),
        (Pσ * X * Qσ) μ ν = X (fun j => μ (σ j)) (fun j => ν (σ j)) := fun X μ ν => by
      rw [Matrix.mul_apply]; dsimp only [Qσ, Matrix.of_apply]; simp only [mul_boole]
      rw [Finset.sum_eq_single (fun j => ν (σ j))
        (fun τ _ hne => if_neg fun he => hne (funext fun j => by
          simpa using congrFun he (σ j)))
        (fun hm => (hm (Finset.mem_univ _)).elim),
        if_pos (funext fun j => by simp), Matrix.mul_apply]
      dsimp only [Pσ, Matrix.of_apply]; simp only [boole_mul]
      rw [Finset.sum_eq_single (fun j => μ (σ j))
        (fun τ _ hne => if_neg (Ne.symm hne))
        (fun hm => (hm (Finset.mem_univ _)).elim), if_pos rfl]
    have hSσ : ∀ i : Fin n, Pσ * S i * Qσ = S (σ i) := fun i => Matrix.ext fun μ ν => by
      rw [hconjM]; dsimp only [S, Matrix.of_apply]
      have hiff : (∀ j, j ≠ i → μ (σ j) = ν (σ j)) ↔ (∀ j, j ≠ σ i → μ j = ν j) :=
        ⟨fun h j hj => by simpa using h (σ⁻¹ j) (fun he => hj (by simpa using congrArg σ he)),
         fun h j hj => h (σ j) (fun he => hj (σ.injective he))⟩
      exact if_congr (and_congr_left fun _ => hiff) rfl rfl
    have hTσ : ∀ i : Fin n, Pσ * T i * Qσ = T (σ i) := fun i => Matrix.ext fun μ ν => by
      rw [hconjM]; dsimp only [T, Matrix.of_apply]
      have hiff : (∀ j, j ≠ i → μ (σ j) = ν (σ j)) ↔ (∀ j, j ≠ σ i → μ j = ν j) :=
        ⟨fun h j hj => by simpa using h (σ⁻¹ j) (fun he => hj (by simpa using congrArg σ he)),
         fun h j hj => h (σ j) (fun he => hj (σ.injective he))⟩
      exact if_congr (and_congr_left fun _ => hiff) rfl rfl
    have hqp : Qσ * Pσ = 1 := Matrix.ext fun μ ν => by
      rw [Matrix.mul_apply, Matrix.one_apply]
      dsimp only [Pσ, Qσ, Matrix.of_apply]; simp only [mul_boole]
      rw [Finset.sum_eq_single (fun i => μ (σ⁻¹ i))
        (fun τ _ hne => by rw [if_neg (Ne.symm hne), ite_self])
        (fun hm => (hm (Finset.mem_univ _)).elim), if_pos rfl]
      by_cases h : μ = ν
      · subst h; rw [if_pos rfl]
        exact if_pos (funext fun i => congrArg μ (σ.symm_apply_apply i))
      · rw [if_neg h]; exact if_neg fun he => h (funext fun i => by
          have hi : μ (σ.symm (σ i)) = ν i := congrFun he i; rwa [σ.symm_apply_apply] at hi)
    have hασ : ∀ i, α (σ i) = α i := fun i => sub_eq_zero.mp <| eq_zero_of_pow_eq_zero <|
      (show (α (σ i) - α i) ^ p = 0 by
        rw [sub_pow_char, hα, hα, show a (σ i) = a i from congrFun haσ i, sub_self])
    have hβσ : ∀ i, β (σ i) = β i := fun i => sub_eq_zero.mp <| eq_zero_of_pow_eq_zero <|
      (show (β (σ i) - β i) ^ p = 0 by
        rw [sub_pow_char, hβ, hβ, show b (σ i) = b i from congrFun hbσ i, sub_self])
    let conjAlg : M →ₐ[F] M :=
      { toFun := fun X => Pσ * X * Qσ
        map_one' := by rw [mul_one, hpq]
        map_zero' := by simp
        map_add' := fun X Y => by simp [mul_add, add_mul]
        map_mul' := fun X Y => by
          calc Pσ * (X * Y) * Qσ = Pσ * X * (Qσ * Pσ) * Y * Qσ := by
                rw [hqp, mul_one]; simp only [mul_assoc]
            _ = (Pσ * X * Qσ) * (Pσ * Y * Qσ) := by simp only [mul_assoc]
        commutes' := fun c => by simp [Algebra.algebraMap_eq_smul_one, hpq] }
    have heq_alg : ρ.comp (permAut F σ).toAlgHom = conjAlg.comp ρ :=
      weyl_algHom_ext
        (fun i => by
          change ρ (permAut F σ (weylX F i)) = Pσ * ρ (weylX F i) * Qσ
          rw [permAut_weylX, hρX_eq, hρX_eq, hασ]
          change S (σ i) + algebraMap F M (α i) = Pσ * (S i + algebraMap F M (α i)) * Qσ
          rw [mul_add, add_mul, hSσ, mul_assoc Pσ (algebraMap F M (α i)) Qσ,
            Algebra.commutes (α i) Qσ, ← mul_assoc Pσ Qσ, hpq, one_mul])
        (fun i => by
          change ρ (permAut F σ (weylD F i)) = Pσ * ρ (weylD F i) * Qσ
          rw [permAut_weylD, hρD_eq, hρD_eq, hβσ]
          change T (σ i) + algebraMap F M (β i) = Pσ * (T i + algebraMap F M (β i)) * Qσ
          rw [mul_add, add_mul, hTσ, mul_assoc Pσ (algebraMap F M (β i)) Qσ,
            Algebra.commutes (β i) Qσ, ← mul_assoc Pσ Qσ, hpq, one_mul])
    exact fun w => AlgHom.congr_fun heq_alg w
  -- Cutoff `z₀ ∈ ZF` separating `(a, b)` from all `(a ∘ σ, b ∘ σ) ≠ (a, b)`:
  have hsep : ∀ σ : Equiv.Perm (Fin n), ¬(a ∘ σ = a ∧ b ∘ σ = b) →
      ∃ z : ZF, centerEval F p a b z = 1 ∧ centerEval F p a b (permZ σ z) = 0 := by
    intro σ hnot
    by_cases h1 : a ∘ σ = a
    · have hex : ∃ i, b (σ i) ≠ b i := by
        by_contra h
        exact hnot ⟨h1, funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩⟩
      obtain ⟨i, hi⟩ := hex
      let c : F := (b i - b (σ i))⁻¹
      let zD : ZF := ⟨weylD F i ^ p, weylD_pow_char_mem_center F p i⟩
      refine ⟨c • (zD - algebraMap F ZF (b (σ i))), ?_, ?_⟩
      · rw [map_smul, map_sub, centerEval_weylD_pow F p a b i, AlgHom.commutes,
          Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
          inv_mul_cancel₀ (sub_ne_zero.mpr hi.symm)]
      · have hpD : permZ σ zD = ⟨weylD F (σ i) ^ p, weylD_pow_char_mem_center F p (σ i)⟩ :=
          Subtype.ext (by simp [permZ, zD, map_pow, permAut_weylD])
        rw [map_smul, map_sub, hpD, AlgHom.commutes, map_smul, map_sub,
          centerEval_weylD_pow F p a b (σ i), AlgHom.commutes, Algebra.algebraMap_self,
          RingHom.id_apply, sub_self, smul_zero]
    · have hex : ∃ i, a (σ i) ≠ a i := by
        by_contra h
        exact h1 (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
      obtain ⟨i, hi⟩ := hex
      let c : F := (a i - a (σ i))⁻¹
      let zX : ZF := ⟨weylX F i ^ p, weylX_pow_char_mem_center F p i⟩
      refine ⟨c • (zX - algebraMap F ZF (a (σ i))), ?_, ?_⟩
      · rw [map_smul, map_sub, centerEval_weylX_pow F p a b i, AlgHom.commutes,
          Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
          inv_mul_cancel₀ (sub_ne_zero.mpr hi.symm)]
      · have hpX : permZ σ zX = ⟨weylX F (σ i) ^ p, weylX_pow_char_mem_center F p (σ i)⟩ :=
          Subtype.ext (by simp [permZ, zX, map_pow, permAut_weylX])
        rw [map_smul, map_sub, hpX, AlgHom.commutes, map_smul, map_sub,
          centerEval_weylX_pow F p a b (σ i), AlgHom.commutes, Algebra.algebraMap_self,
          RingHom.id_apply, sub_self, smul_zero]
  let badS : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => ¬(a ∘ σ = a ∧ b ∘ σ = b)
  have hz_pick : ∀ σ : Equiv.Perm (Fin n), ∃ z : ZF,
      centerEval F p a b z = 1 ∧ (σ ∈ badS → centerEval F p a b (permZ σ z) = 0) :=
    fun σ => if h : σ ∈ badS then
      let ⟨z, h1, h2⟩ := hsep σ (Finset.mem_filter.mp h).2
      ⟨z, h1, fun _ => h2⟩
    else ⟨1, map_one _, fun h' => (h h').elim⟩
  choose zσ hzσ using hz_pick
  let z₀ : ZF := ∏ σ ∈ badS, zσ σ
  have hz₀_1 : centerEval F p a b z₀ = 1 := by
    simp [z₀, map_prod, fun σ => (hzσ σ).1]
  have hz₀_bad : ∀ σ ∈ badS, centerEval F p a b (permZ σ z₀) = 0 := fun σ hσ => by
    simp only [z₀, map_prod]
    exact Finset.prod_eq_zero hσ ((hzσ σ).2 hσ)
  let v₀ : Idx := fun i => ⟨i.1, lt_trans i.2 hn_lt_p⟩
  choose liftM hliftM using hρ_surj
  let cN : AF := algebraMap F AF (Fintype.card GF : F)
  let y : BF := ∑ w : Idx,
    skewOfA (autAct GF) (cN * liftM (Matrix.single w v₀ 1)) * eF *
      skewOfA (autAct GF) (z₀.1 * liftM (Matrix.single v₀ w 1))
  have hyIF : y ∈ IF := by
    have hmem : ∀ S₀ : Finset Idx,
        (∑ w ∈ S₀, skewOfA (autAct GF) (cN * liftM (Matrix.single w v₀ 1)) * eF *
          skewOfA (autAct GF) (z₀.1 * liftM (Matrix.single v₀ w 1))) ∈ IF := fun S₀ => by
      induction S₀ using Finset.induction_on with
      | empty => exact IF.zero_mem
      | @insert w S₀ hw ih =>
        rw [Finset.sum_insert hw]
        exact IF.add_mem (IF.mul_mem_right _ _ (IF.mul_mem_left _ _ he_IF)) ih
    exact hmem Finset.univ
  have hρ_y : ∀ g : GF, ρ ((y - 1).coeff g) = 0 := fun g => by
    obtain ⟨σ, rfl⟩ := eqGF.surjective g
    have hsub_c : (y - 1).coeff (eqGF σ) = y.coeff (eqGF σ) - (1 : BF).coeff (eqGF σ) := rfl
    have hy_c : y.coeff (eqGF σ) = ∑ w : Idx, cN * liftM (Matrix.single w v₀ 1) *
        algebraMap F AF (Fintype.card GF : F)⁻¹ *
        permAut F σ (z₀.1 * liftM (Matrix.single v₀ w 1)) := by
      dsimp only [y]; rw [skew_sum_coeff]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [skew_mul_ofA_coeff, skewOfA_mul_coeff]; rfl
    rw [hsub_c, map_sub, sub_eq_zero, hy_c]
    have hcancel : ∀ w : Idx, cN * liftM (Matrix.single w v₀ 1) *
        algebraMap F AF (Fintype.card GF : F)⁻¹ = liftM (Matrix.single w v₀ 1) := fun w => by
      rw [Algebra.commutes _ (liftM _), mul_assoc, ← map_mul, mul_inv_cancel₀ hcard_F,
        map_one, mul_one]
    simp_rw [hcancel, map_sum, map_mul, hliftM]
    by_cases hσ1 : σ = 1
    · subst hσ1
      have h1c : (1 : BF).coeff 1 = 1 := if_pos rfl
      rw [map_one, h1c, map_one]
      have hpa : ∀ u : AF, permAut F 1 u = u := fun u =>
        AlgHom.congr_fun (weyl_algHom_ext (f := (permAut F 1).toAlgHom)
          (g := AlgHom.id F AF) (permAut_weylX F 1) (permAut_weylD F 1)) u
      simp only [hpa, hρ_center z₀, hz₀_1, map_one, one_mul, hliftM,
        Matrix.single_mul_single_same, mul_one]
      ext μ ν; rw [Matrix.sum_apply, Matrix.one_apply]; simp only [Matrix.single_apply]
      by_cases h : μ = ν
      · subst h; rw [if_pos rfl, Finset.sum_eq_single μ
          (fun x _ hx => if_neg fun h' => hx h'.1)
          (fun hm => (hm (Finset.mem_univ _)).elim), if_pos ⟨rfl, rfl⟩]
      · rw [if_neg h]; exact Finset.sum_eq_zero fun x _ => if_neg fun hx => h (hx.1.symm.trans hx.2)
    · have hgne : eqGF σ ≠ 1 := fun h => hσ1 (eqGF.injective (h.trans (map_one eqGF).symm))
      have h1c : (1 : BF).coeff (eqGF σ) = 0 := if_neg hgne
      rw [h1c, map_zero]
      by_cases hbad : σ ∈ badS
      · refine Finset.sum_eq_zero fun w _ => ?_
        have hz : ρ (permAut F σ z₀.1) = 0 := by
          change ρ (permZ σ z₀).1 = 0
          rw [hρ_center, hz₀_bad σ hbad, map_zero]
        rw [hz, zero_mul, mul_zero]
      · have hgood : a ∘ σ = a ∧ b ∘ σ = b :=
          Classical.not_not.mp fun hn' =>
            hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩)
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [hρ_perm σ hgood.1 hgood.2 (liftM (Matrix.single v₀ w 1)), hliftM]
        have hPsingle :
            (Matrix.of (fun μ ν : Idx => if (fun i => μ (σ i)) = ν then (1 : F) else 0) *
              Matrix.single v₀ w 1 *
              Matrix.of (fun μ ν : Idx => if (fun i => μ (σ⁻¹ i)) = ν then (1 : F) else 0)) =
            Matrix.single (fun i => v₀ (σ⁻¹ i)) (fun i => w (σ⁻¹ i)) 1 := by
          ext μ ν
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.single_apply, mul_boole]
          rw [Finset.sum_eq_single (fun i => ν (σ i))
            (fun τ _ hne => if_neg fun he => hne (funext fun i => by
              have hi : τ (σ.symm (σ i)) = ν (σ i) := congrFun he (σ i)
              rwa [σ.symm_apply_apply] at hi))
            (fun hm => (hm (Finset.mem_univ _)).elim),
            if_pos (funext fun i => by simp),
            Finset.sum_eq_single (fun i => μ (σ i))
              (fun τ _ hne => by
                split_ifs with h1 h2
                · exact (hne h2.symm).elim
                · rfl
                · rfl)
              (fun hm => (hm (Finset.mem_univ _)).elim)]
          simp only [↓reduceIte]
          have hiff : ((fun i => v₀ (σ⁻¹ i)) = μ ∧ (fun i => w (σ⁻¹ i)) = ν) ↔
              (v₀ = (fun i => μ (σ i)) ∧ w = (fun i => ν (σ i))) :=
            ⟨fun ⟨e1, e2⟩ => ⟨funext fun i => by rw [← e1]; simp,
              funext fun i => by rw [← e2]; simp⟩,
             fun ⟨e1, e2⟩ => ⟨funext fun i => by rw [e1]; simp,
              funext fun i => by rw [e2]; simp⟩⟩
          exact if_congr hiff.symm rfl rfl
        have hv₀_ne : v₀ ≠ fun i => v₀ (σ⁻¹ i) := fun he => hσ1 <| Equiv.ext fun i => by
          have h1 := congrArg Fin.val (congrFun he (σ i))
          dsimp only [v₀] at h1
          rw [show (σ⁻¹ : Equiv.Perm (Fin n)) (σ i) = i from σ.symm_apply_apply i] at h1
          exact Fin.ext h1
        have hccomm : ρ (permAut F σ z₀.1) =
            algebraMap F M (centerEval F p a b (permZ σ z₀)) := hρ_center (permZ σ z₀)
        have hsm0 : Matrix.single w v₀ (1 : F) *
            Matrix.single (fun i => v₀ (σ⁻¹ i)) (fun i => w (σ⁻¹ i)) 1 = 0 :=
          Matrix.ext fun μ ν => by
            rw [Matrix.mul_apply, Matrix.zero_apply]
            refine Finset.sum_eq_zero fun τ _ => ?_
            simp only [Matrix.single_apply, mul_boole]
            split_ifs with h1 h2
            · exact (hv₀_ne (h2.2.trans h1.1.symm)).elim
            · rfl
            · rfl
        rw [hPsingle, hccomm, ← mul_assoc, ← Algebra.commutes, mul_assoc, hsm0, mul_zero]
  -- Linear independence of `{ρ (weylMono F (μ, ν)) : μ, ν : Idx}` translates `ρ w = 0` to
  -- vanishing of `centerEval F p a b` on every `Z_F`-coordinate of `w`!
  have hρ_li : LinearIndependent F
      (fun μν : Idx × Idx => ρ (weylMono F (fun i => (μν.1 i).1, fun i => (μν.2 i).1))) := by
    let lmap : ((Idx × Idx) → F) →ₗ[F] M :=
      { toFun := fun f => ∑ μν : Idx × Idx,
          f μν • ρ (weylMono F (fun i => (μν.1 i).1, fun i => (μν.2 i).1))
        map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c f => by simp [Finset.smul_sum, mul_smul] }
    have hlmap_surj : Function.Surjective lmap := fun X => by
      obtain ⟨w, rfl⟩ : ∃ w, ρ w = X := ⟨liftM X, hliftM X⟩
      have hmono_eq : ∀ q : PBWIdx n,
          ρ (weylMono F q) =
            ((∏ i, a i ^ (q.1 i / p)) * (∏ i, b i ^ (q.2 i / p))) •
              ρ (weylMono F (fun i => q.1 i % p, fun i => q.2 i % p)) := fun q => by
        have hX : ∀ i : Fin n, ρ (weylX F i ^ q.1 i) =
            (a i ^ (q.1 i / p)) • ρ (weylX F i ^ (q.1 i % p)) := fun i => by
          conv_lhs => rw [(Nat.div_add_mod (q.1 i) p).symm, pow_add, pow_mul, map_mul,
            map_pow, hρ_X, ← map_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        have hD : ∀ i : Fin n, ρ (weylD F i ^ q.2 i) =
            (b i ^ (q.2 i / p)) • ρ (weylD F i ^ (q.2 i % p)) := fun i => by
          conv_lhs => rw [(Nat.div_add_mod (q.2 i) p).symm, pow_add, pow_mul, map_mul,
            map_pow, hρ_D, ← map_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        simp only [weylMono, map_mul, finProd_map, hX, hD, finProd_smul, smul_mul_smul_comm]
      have hmem : ρ w ∈ LinearMap.range lmap := by
        rw [weyl_eq_sum_pbw F w, Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun q _ => ?_
        rw [map_smul, hmono_eq, smul_smul]
        refine Submodule.smul_mem _ _ ?_
        let μν : Idx × Idx :=
          (fun i => ⟨q.1 i % p, Nat.mod_lt _ hp.pos⟩,
           fun i => ⟨q.2 i % p, Nat.mod_lt _ hp.pos⟩)
        refine ⟨Pi.single μν 1, ?_⟩
        change (∑ x : Idx × Idx, (Pi.single μν (1 : F) : Idx × Idx → F) x •
          ρ (weylMono F (fun i => (x.1 i).1, fun i => (x.2 i).1))) = _
        rw [Finset.sum_eq_single μν
          (fun x _ hx => by rw [Pi.single_eq_of_ne (M := fun _ => F) hx, zero_smul])
          (fun hm => (hm (Finset.mem_univ _)).elim),
          Pi.single_eq_same (M := fun _ => F), one_smul]
      exact hmem
    have hfr : Module.finrank F ((Idx × Idx) → F) = Module.finrank F M := by
      simp [M, Module.finrank_matrix, Fintype.card_prod]
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mpr hlmap_surj
    exact Fintype.linearIndependent_iff.mpr fun f hf μν =>
      congrFun (hinj (hf.trans (map_zero lmap).symm)) μν
  refine ⟨y, hyIF, fun g q => ?_⟩
  let w := (y - 1).coeff g
  let zc : ZF := ⟨∑ q' ∈ (weylToPBW F w).support,
    if (fun i => q'.1 i % p, fun i => q'.2 i % p) =
        (fun i => q.1 i % p, fun i => q.2 i % p) then
      weylToPBW F w q' •
        weylMono F (p • (fun i => q'.1 i / p), p • (fun i => q'.2 i / p))
    else 0,
    Subalgebra.sum_mem _ fun q' _ => by
      split_ifs
      · exact Subalgebra.smul_mem _
          (weylMono_scale_mem_center F p (fun i => q'.1 i / p, fun i => q'.2 i / p)) _
      · exact Subalgebra.zero_mem _⟩
  change centerEval F p a b zc = 0
  have hdecomp_w : ρ w = ∑ μν : Idx × Idx,
      (∑ q' ∈ (weylToPBW F w).support,
        if (fun i => q'.1 i % p, fun i => q'.2 i % p) =
            (fun i => (μν.1 i).1, fun i => (μν.2 i).1) then
          weylToPBW F w q' * ((∏ i, a i ^ (q'.1 i / p)) * (∏ i, b i ^ (q'.2 i / p)))
        else 0) •
        ρ (weylMono F (fun i => (μν.1 i).1, fun i => (μν.2 i).1)) := by
    conv_lhs => rw [weyl_eq_sum_pbw F w, Finsupp.sum, map_sum]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => ?_
    let μν₀ : Idx × Idx :=
      (fun i => ⟨q'.1 i % p, Nat.mod_lt _ hp.pos⟩,
       fun i => ⟨q'.2 i % p, Nat.mod_lt _ hp.pos⟩)
    rw [Finset.sum_eq_single μν₀]
    · rw [if_pos rfl, map_smul]; dsimp only [μν₀, weylMono]
      rw [map_mul, map_mul, mul_smul]
      change weylToPBW F w q' • (ρ.toRingHom (finProd _) * ρ.toRingHom (finProd _)) =
        weylToPBW F w q' • (((∏ i, a i ^ (q'.1 i / p)) * (∏ i, b i ^ (q'.2 i / p))) •
          (ρ.toRingHom (finProd _) * ρ.toRingHom (finProd _)))
      rw [finProd_map ρ.toRingHom, finProd_map ρ.toRingHom,
        finProd_map ρ.toRingHom, finProd_map ρ.toRingHom]
      have hX : ∀ i : Fin n, ρ.toRingHom (weylX F i ^ q'.1 i) =
          (a i ^ (q'.1 i / p)) • ρ.toRingHom (weylX F i ^ (q'.1 i % p)) := fun i => by
        change ρ (weylX F i ^ q'.1 i) = (a i ^ (q'.1 i / p)) • ρ (weylX F i ^ (q'.1 i % p))
        conv_lhs => rw [(Nat.div_add_mod (q'.1 i) p).symm, pow_add, pow_mul, map_mul,
          map_pow, hρ_X, ← map_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      have hD : ∀ i : Fin n, ρ.toRingHom (weylD F i ^ q'.2 i) =
          (b i ^ (q'.2 i / p)) • ρ.toRingHom (weylD F i ^ (q'.2 i % p)) := fun i => by
        change ρ (weylD F i ^ q'.2 i) = (b i ^ (q'.2 i / p)) • ρ (weylD F i ^ (q'.2 i % p))
        conv_lhs => rw [(Nat.div_add_mod (q'.2 i) p).symm, pow_add, pow_mul, map_mul,
          map_pow, hρ_D, ← map_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      simp_rw [hX, hD]; rw [finProd_smul, finProd_smul, smul_mul_smul_comm, smul_smul]
    · intro μν _ hne
      rw [if_neg, zero_smul]
      intro he; have e1 := (Prod.mk.inj he).1; have e2 := (Prod.mk.inj he).2
      exact hne (Prod.ext (funext fun i => Fin.ext (congrFun e1 i).symm)
        (funext fun i => Fin.ext (congrFun e2 i).symm))
    · exact fun hm => (hm (Finset.mem_univ _)).elim
  have h0 := hρ_y g
  rw [show (y - 1).coeff g = w from rfl, hdecomp_w] at h0
  let μν_q : Idx × Idx :=
    (fun i => ⟨q.1 i % p, Nat.mod_lt _ hp.pos⟩,
     fun i => ⟨q.2 i % p, Nat.mod_lt _ hp.pos⟩)
  have hc0 := Fintype.linearIndependent_iff.mp hρ_li _ h0 μν_q
  have hev_zc : centerEval F p a b zc =
      ∑ q' ∈ (weylToPBW F w).support,
        if (fun i => q'.1 i % p, fun i => q'.2 i % p) =
            (fun i => q.1 i % p, fun i => q.2 i % p) then
          weylToPBW F w q' * ((∏ i, a i ^ (q'.1 i / p)) * (∏ i, b i ^ (q'.2 i / p)))
        else 0 := by
    have hstep : ∀ q' : PBWIdx n,
        centerEval F p a b ⟨weylMono F (p • (fun i => q'.1 i / p), p • (fun i => q'.2 i / p)),
          weylMono_scale_mem_center F p (fun i => q'.1 i / p, fun i => q'.2 i / p)⟩ =
          (∏ i, a i ^ (q'.1 i / p)) * (∏ i, b i ^ (q'.2 i / p)) := fun q' => by
      exact centerEvalLin_scale F p a b (fun i => q'.1 i / p, fun i => q'.2 i / p)
    have hzceq : zc = ∑ q' ∈ (weylToPBW F w).support,
        if (fun i => q'.1 i % p, fun i => q'.2 i % p) =
            (fun i => q.1 i % p, fun i => q.2 i % p) then
          weylToPBW F w q' •
            (⟨weylMono F (p • (fun i => q'.1 i / p), p • (fun i => q'.2 i / p)),
              weylMono_scale_mem_center F p
                (fun i => q'.1 i / p, fun i => q'.2 i / p)⟩ : ZF)
        else 0 := Subtype.ext (by
          rw [AddSubmonoidClass.coe_finsetSum]
          exact Finset.sum_congr rfl fun q' _ => by split_ifs <;> rfl)
    rw [hzceq, map_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    split_ifs
    · rw [map_smul, hstep, smul_eq_mul]
    · rw [map_zero]
  rw [hev_zc]
  exact hc0
-- Glue local units across the finite `S_n`-orbit `orbSet` via Lagrange interpolation in `ZF`:

private lemma symmetricSubgroup_hasFullTraceIdeal_charP (k : Type*) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} (_ : 2 ≤ n) (hndvd : ¬p ∣ Nat.factorial n) :
    let G := symmetricSubgroup k n
    let _ : Fintype G := Fintype.ofEquiv (Equiv.Perm (Fin n)) (symmetricSubgroupEquiv k n).toEquiv
    HasFullTraceIdeal k n G := by
  classical
  intro G hFin
  let _ : Fintype G := hFin
  have hp : p.Prime := Fact.out
  have hn_lt_p : n < p := by
    by_contra hge
    exact hndvd (Nat.dvd_factorial hp.pos (le_of_not_gt hge))
  have hcardG : Fintype.card G = Nat.factorial n := by
    rw [Fintype.card_congr (symmetricSubgroupEquiv k n).toEquiv.symm, Fintype.card_perm,
      Fintype.card_fin]
  have hcard_k : (Fintype.card G : k) ≠ 0 := fun h0 =>
    hndvd ((CharP.cast_eq_zero_iff k p _).mp (hcardG ▸ h0))
  -- Step A: prove HasFullTraceIdeal over the algebraic closure F = AlgebraicClosure k.
  let F := AlgebraicClosure k
  let _ : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  let GF := symmetricSubgroup F n
  let eqGF : Equiv.Perm (Fin n) ≃* GF := symmetricSubgroupEquiv F n
  let _ : Fintype GF := Fintype.ofEquiv (Equiv.Perm (Fin n)) eqGF.toEquiv
  have hcardGF : Fintype.card GF = Nat.factorial n := by
    rw [Fintype.card_congr eqGF.toEquiv.symm, Fintype.card_perm, Fintype.card_fin]
  have hcard_F : (Fintype.card GF : F) ≠ 0 := fun h0 =>
    hndvd ((CharP.cast_eq_zero_iff F p _).mp (hcardGF ▸ h0))
  let AF := WeylAlgebra F n
  let BF := SkewGrp (autAct GF)
  let eF : BF := skewAvg GF
  let IF_set : Set BF := {x | ∃ (L : ℕ) (u v : Fin L → BF), ∑ l : Fin L, u l * eF * v l = x}
  let IF : TwoSidedIdeal BF := TwoSidedIdeal.mk' IF_set
    ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    (fun {x y} ⟨L₁, u₁, v₁, h₁⟩ ⟨L₂, u₂, v₂, h₂⟩ =>
      ⟨L₁ + L₂, Fin.addCases u₁ u₂, Fin.addCases v₁ v₂, by
        rw [Fin.sum_univ_add]; simp [h₁, h₂]⟩)
    (fun {x} ⟨L, u, v, h⟩ => ⟨L, fun l => -u l, v, by
      have ht : ∀ l : Fin L, (-u l) * eF * v l = -(u l * eF * v l) := fun _ => by
        rw [neg_mul, neg_mul]
      simp_rw [ht]; rw [Finset.sum_neg_distrib, h]⟩)
    (fun r {x} ⟨L, u, v, h⟩ => ⟨L, fun l => r * u l, v, by
      rw [← h, Finset.mul_sum]; simp only [mul_assoc]⟩)
    (fun {x} r ⟨L, u, v, h⟩ => ⟨L, u, fun l => v l * r, by
      rw [← h, Finset.sum_mul]; simp only [mul_assoc]⟩)
  have heF_mem : eF ∈ IF := by
    rw [TwoSidedIdeal.mem_mk']; exact ⟨1, fun _ => 1, fun _ => 1, by simp⟩
  have h1_mem_IF : (1 : BF) ∈ IF := by
    by_contra h1_not
    let ZF := Subalgebra.center F AF
    let J : Ideal ZF :=
      { carrier := {z | skewOfA (autAct GF) z.1 ∈ IF}
        add_mem' := fun {a b} ha hb => by
          change skewOfA (autAct GF) (a.1 + b.1) ∈ IF; rw [map_add]; exact IF.add_mem ha hb
        zero_mem' := by
          change skewOfA (autAct GF) 0 ∈ IF; rw [map_zero]; exact IF.zero_mem
        smul_mem' := fun r z hz => by
          change skewOfA (autAct GF) (r.1 * z.1) ∈ IF
          rw [map_mul]; exact IF.mul_mem_left _ _ hz }
    have hJ_ne : J ≠ ⊤ := fun htop => h1_not (by
      have : (1 : ZF) ∈ J := htop ▸ Submodule.mem_top
      exact this)
    obtain ⟨𝔪, h𝔪, hJ𝔪⟩ := J.exists_le_maximal hJ_ne
    let _ : Ideal.IsMaximal 𝔪 := h𝔪
    let QF := ZF ⧸ 𝔪
    let _ : Field QF := Ideal.Quotient.field 𝔪
    have hftZ : Algebra.FiniteType F ZF := by
      let Sgen : Finset ZF :=
        (Finset.univ.image fun i : Fin n =>
          (⟨weylX F i ^ p, weylX_pow_char_mem_center F p i⟩ : ZF)) ∪
        (Finset.univ.image fun i : Fin n =>
          (⟨weylD F i ^ p, weylD_pow_char_mem_center F p i⟩ : ZF))
      refine ⟨⟨Sgen, top_unique fun z _ => ?_⟩⟩
      have hz := (mem_weyl_center_iff F p z.1).mp z.2
      have hzeq : z = ∑ q ∈ (weylToPBW F z.1).support,
          weylToPBW F z.1 q •
            ((∏ i : Fin n, (⟨weylX F i ^ p, weylX_pow_char_mem_center F p i⟩ : ZF) ^ (q.1 i / p)) *
              (∏ i : Fin n,
                (⟨weylD F i ^ p, weylD_pow_char_mem_center F p i⟩ : ZF) ^ (q.2 i / p))) := by
        apply Subtype.ext
        conv_lhs => rw [weyl_eq_sum_pbw F z.1, Finsupp.sum]
        have hcp : ∀ f : Fin n → ZF, ((∏ i, f i : ZF) : AF) = finProd (fun i => (f i).1) :=
          fun f => by rw [← finProd_eq_prod]; exact finProd_map ZF.val f
        push_cast; refine Finset.sum_congr rfl fun q hq => congrArg (weylToPBW F z.1 q • ·) ?_
        rw [hcp, hcp]; simp only [Subalgebra.coe_pow]
        rw [← weylMono_scale_eq F p (fun i => q.1 i / p, fun i => q.2 i / p)]
        exact congrArg (weylMono F) (Prod.ext
          (funext fun i => (Nat.mul_div_cancel' (hz q hq i).1).symm)
          (funext fun i => (Nat.mul_div_cancel' (hz q hq i).2).symm))
      rw [hzeq]
      exact Subalgebra.sum_mem _ fun q _ => Subalgebra.smul_mem _
        (Subalgebra.mul_mem _
          (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _
            (Algebra.subset_adjoin (Finset.mem_union_left _ (Finset.mem_image_of_mem _
              (Finset.mem_univ i)))) _)
          (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _
            (Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (Finset.mem_univ i)))) _)) _
    have hftQ : Algebra.FiniteType F QF :=
      let _ : Algebra.FiniteType F ZF := hftZ
      let _ : Algebra.FiniteType ZF QF :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ZF 𝔪) Ideal.Quotient.mk_surjective
      Algebra.FiniteType.trans ‹_› ‹_›
    let _ : Module.Finite F QF := finite_of_finite_type_of_isJacobsonRing F QF
    have hintQ : Algebra.IsIntegral F QF := Algebra.IsIntegral.of_finite F QF
    have hbijF : Function.Bijective (algebraMap F QF) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F) (K := QF)
    let invF : QF ≃ₐ[F] F := (AlgEquiv.ofBijective (Algebra.ofId F QF) hbijF).symm
    let χ : ZF →ₐ[F] F := invF.toAlgHom.comp (Ideal.Quotient.mkₐ F 𝔪)
    have hχJ : ∀ z ∈ J, χ z = 0 := fun z hz => by
      change invF (Ideal.Quotient.mk 𝔪 z) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hJ𝔪 hz)]; exact map_zero invF
    let a₀ : Fin n → F := fun i => χ ⟨weylX F i ^ p, weylX_pow_char_mem_center F p i⟩
    let b₀ : Fin n → F := fun i => χ ⟨weylD F i ^ p, weylD_pow_char_mem_center F p i⟩
    have hχ_eq : χ = centerEval F p a₀ b₀ := center_algHom_ext p
      (fun i => (centerEval_weylX_pow F p a₀ b₀ i).symm)
      (fun i => (centerEval_weylD_pow F p a₀ b₀ i).symm)
    let permZ : Equiv.Perm (Fin n) → ZF →ₐ[F] ZF := fun σ =>
      { toFun := fun z => ⟨permAut F σ z.1, Subalgebra.mem_center_iff.mpr fun w => by
          have := congrArg (permAut F σ) (Subalgebra.mem_center_iff.mp z.2 ((permAut F σ).symm w))
          simpa [map_mul] using this⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
        commutes' := fun c => Subtype.ext ((permAut F σ).commutes c) }
    let orbPt : Equiv.Perm (Fin n) → (Fin n → F) × (Fin n → F) :=
      fun σ => (a₀ ∘ σ, b₀ ∘ σ)
    have heval_perm : ∀ (σ τ : Equiv.Perm (Fin n)) (z : ZF),
        centerEval F p (orbPt σ).1 (orbPt σ).2 (permZ τ z) =
          centerEval F p (orbPt (σ * τ)).1 (orbPt (σ * τ)).2 z := fun σ τ => by
      have heq : (centerEval F p (orbPt σ).1 (orbPt σ).2).comp (permZ τ) =
          centerEval F p (orbPt (σ * τ)).1 (orbPt (σ * τ)).2 :=
        center_algHom_ext p
          (fun i => by
            have hx : permZ τ ⟨weylX F i ^ p, weylX_pow_char_mem_center F p i⟩ =
                ⟨weylX F (τ i) ^ p, weylX_pow_char_mem_center F p (τ i)⟩ :=
              Subtype.ext (by simp [permZ, map_pow, permAut_weylX])
            rw [AlgHom.comp_apply, hx, centerEval_weylX_pow, centerEval_weylX_pow]; rfl)
          (fun i => by
            have hd : permZ τ ⟨weylD F i ^ p, weylD_pow_char_mem_center F p i⟩ =
                ⟨weylD F (τ i) ^ p, weylD_pow_char_mem_center F p (τ i)⟩ :=
              Subtype.ext (by simp [permZ, map_pow, permAut_weylD])
            rw [AlgHom.comp_apply, hd, centerEval_weylD_pow, centerEval_weylD_pow]; rfl)
      exact fun z => AlgHom.congr_fun heq z
    let Idx := Fin n → Fin p
    have hlocal := symm_local_element_charP F p hn_lt_p IF hcard_F heF_mem
    let orbSet : Finset ((Fin n → F) × (Fin n → F)) := Finset.univ.image orbPt
    have hlag : ∀ ab ∈ orbSet, ∃ c : ZF,
        centerEval F p ab.1 ab.2 c = 1 ∧
        ∀ ab' ∈ orbSet, ab' ≠ ab → centerEval F p ab'.1 ab'.2 c = 0 := by
      intro ab hab
      have hpair : ∀ ab' : (Fin n → F) × (Fin n → F), ∃ z : ZF,
          centerEval F p ab.1 ab.2 z = 1 ∧ (ab' ≠ ab → centerEval F p ab'.1 ab'.2 z = 0) := by
        intro ab'
        by_cases hne : ab' = ab
        · exact ⟨1, map_one _, fun h => (h hne).elim⟩
        · by_cases h1 : ab'.1 = ab.1
          · have hex : ∃ i, ab'.2 i ≠ ab.2 i := by
              by_contra h
              exact hne (Prod.ext h1 (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩))
            obtain ⟨i, hi⟩ := hex
            refine ⟨(ab.2 i - ab'.2 i)⁻¹ •
              (⟨weylD F i ^ p, weylD_pow_char_mem_center F p i⟩ - algebraMap F ZF (ab'.2 i)),
              by rw [map_smul, map_sub, centerEval_weylD_pow F p ab.1 ab.2 i, AlgHom.commutes,
                   Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
                   inv_mul_cancel₀ (sub_ne_zero.mpr hi.symm)],
              fun _ => by rw [map_smul, map_sub, centerEval_weylD_pow F p ab'.1 ab'.2 i,
                AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self, smul_zero]⟩
          · have hex : ∃ i, ab'.1 i ≠ ab.1 i := by
              by_contra h
              exact h1 (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
            obtain ⟨i, hi⟩ := hex
            refine ⟨(ab.1 i - ab'.1 i)⁻¹ •
              (⟨weylX F i ^ p, weylX_pow_char_mem_center F p i⟩ - algebraMap F ZF (ab'.1 i)),
              by rw [map_smul, map_sub, centerEval_weylX_pow F p ab.1 ab.2 i, AlgHom.commutes,
                   Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
                   inv_mul_cancel₀ (sub_ne_zero.mpr hi.symm)],
              fun _ => by rw [map_smul, map_sub, centerEval_weylX_pow F p ab'.1 ab'.2 i,
                AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self, smul_zero]⟩
      choose zab hzab using hpair
      refine ⟨∏ ab' ∈ orbSet.erase ab, zab ab', ?_, ?_⟩
      · simp [map_prod, fun ab' => (hzab ab').1]
      · intro ab' hab' hne
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hab'⟩) ((hzab ab').2 hne)
    choose yLoc hyLoc_mem hyLoc_zero using hlocal
    have hc_pick : ∀ ab : (Fin n → F) × (Fin n → F), ∃ c : ZF,
        (ab ∈ orbSet → centerEval F p ab.1 ab.2 c = 1 ∧
          ∀ ab' ∈ orbSet, ab' ≠ ab → centerEval F p ab'.1 ab'.2 c = 0) :=
      fun ab => if h : ab ∈ orbSet then
        let ⟨c, h1, h2⟩ := hlag ab h; ⟨c, fun _ => ⟨h1, h2⟩⟩
      else ⟨0, fun h' => (h h').elim⟩
    choose cLag hcLag using hc_pick
    let zCoord : AF → Idx × Idx → ZF := weylZCoord F p
    have hzCoord_decomp := weylZCoord_decomp F p (n := n)
    have hzCoord_zmul := weylZCoord_zmul F p (n := n)
    have hzCoord_add := weylZCoord_add F p (n := n)
    let cSum : ZF := ∑ ab ∈ orbSet, cLag ab
    let Y : BF := ∑ ab ∈ orbSet, skewOfA (autAct GF) (cLag ab).1 * yLoc ab
    have hY_IF : Y ∈ IF := by
      have : ∀ S₀ : Finset ((Fin n → F) × (Fin n → F)),
          (∑ ab ∈ S₀, skewOfA (autAct GF) (cLag ab).1 * yLoc ab) ∈ IF := fun S₀ => by
        induction S₀ using Finset.induction_on with
        | empty => exact IF.zero_mem
        | @insert ab S₀ hab ih =>
          rw [Finset.sum_insert hab]
          exact IF.add_mem (IF.mul_mem_left _ _ (hyLoc_mem ab)) ih
      exact this orbSet
    let I₀ : Set ZF := {z | ∀ ab ∈ orbSet, centerEval F p ab.1 ab.2 z = 0}
    have hI₀_zero : (0 : ZF) ∈ I₀ := fun _ _ => map_zero _
    have hI₀_add : ∀ {z₁ z₂}, z₁ ∈ I₀ → z₂ ∈ I₀ → z₁ + z₂ ∈ I₀ :=
      fun h₁ h₂ ab hab => by rw [map_add, h₁ ab hab, h₂ ab hab, add_zero]
    have hI₀_mul : ∀ (r : ZF) {z}, z ∈ I₀ → r * z ∈ I₀ :=
      fun r {_} hz ab hab => by rw [map_mul, hz ab hab, mul_zero]
    have hI₀_perm : ∀ (σ : Equiv.Perm (Fin n)) {z}, z ∈ I₀ → permZ σ z ∈ I₀ := by
      intro σ z hz _ hab
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hab
      rw [heval_perm]
      exact hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have h1mY_I₀ : ∀ (g : GF) (μν : Idx × Idx), zCoord ((1 - Y).coeff g) μν ∈ I₀ := by
      intro g μν ab hab
      have hdecomp_1mY : (1 - Y).coeff g =
          ((1 - cSum).1 * (1 : BF).coeff g) +
            ∑ ab' ∈ orbSet, (cLag ab').1 * ((1 - yLoc ab').coeff g) := by
        have hsub : ∀ x₁ x₂ : BF, (x₁ - x₂).coeff g = x₁.coeff g - x₂.coeff g := fun _ _ => rfl
        have hYc : Y.coeff g = ∑ ab' ∈ orbSet, (cLag ab').1 * (yLoc ab').coeff g := by
          dsimp only [Y]; rw [skew_sum_coeff]
          exact Finset.sum_congr rfl fun ab' _ => skewOfA_mul_coeff _ _ _ _
        have hcSc : cSum.1 = ∑ ab' ∈ orbSet, (cLag ab').1 :=
          AddSubmonoidClass.coe_finsetSum cLag orbSet
        rw [hsub, hYc, AddSubgroupClass.coe_sub, Subalgebra.coe_one, hcSc, sub_mul, one_mul,
          Finset.sum_mul]
        simp_rw [hsub, mul_sub]
        rw [Finset.sum_sub_distrib]
        abel
      dsimp only [zCoord]
      rw [hdecomp_1mY, hzCoord_add, hzCoord_zmul, weylZCoord_sum F p]
      simp_rw [hzCoord_zmul]
      rw [map_add, map_mul, map_sum]
      have hcSum_1 : centerEval F p ab.1 ab.2 (1 - cSum) = 0 := by
        rw [map_sub, map_one, map_sum, Finset.sum_eq_single ab
          (fun ab' hab' hne => ((hcLag ab') hab').2 ab hab hne.symm)
          (fun hm => (hm hab).elim), ((hcLag ab) hab).1, sub_self]
      rw [hcSum_1, zero_mul, zero_add]
      refine Finset.sum_eq_zero fun ab' hab' => ?_
      rw [map_mul]
      by_cases he : ab' = ab
      · subst he
        have hneg : zCoord ((1 - yLoc ab').coeff g) μν = -zCoord ((yLoc ab' - 1).coeff g) μν := by
          have : (1 - yLoc ab').coeff g = -((yLoc ab' - 1).coeff g) := by
            change (1 : BF).coeff g - (yLoc ab').coeff g = -((yLoc ab').coeff g - (1 : BF).coeff g)
            abel
          rw [this]
          exact eq_neg_of_add_eq_zero_left
            (by rw [← hzCoord_add, neg_add_cancel]; exact weylZCoord_zero F p μν)
        change centerEval F p ab'.1 ab'.2 _ * centerEval F p ab'.1 ab'.2 (zCoord _ μν) = 0
        rw [hneg, map_neg]
        have hz := hyLoc_zero ab' g (fun i => (μν.1 i).1, fun i => (μν.2 i).1)
        have hmod : (fun i => (μν.1 i).1 % p, fun i => (μν.2 i).1 % p) =
            (fun i => (μν.1 i).1, fun i => (μν.2 i).1) :=
          Prod.ext (funext fun i => Nat.mod_eq_of_lt (μν.1 i).2)
            (funext fun i => Nat.mod_eq_of_lt (μν.2 i).2)
        have : centerEval F p ab'.1 ab'.2 (zCoord ((yLoc ab' - 1).coeff g) μν) = 0 := by
          simpa [zCoord, weylZCoord, hmod] using hz
        rw [this, neg_zero, mul_zero]
      · rw [((hcLag ab') hab').2 ab hab (Ne.symm he), zero_mul]
    -- Adjugate-determinant trick on the finite free `ZF`-module `BF` with basis `BIdx`:
    let BIdx := GF × (Idx × Idx)
    let eBasis : BIdx → BF := fun ⟨g, μν⟩ =>
      skewOfA (autAct GF) (weylMono F (fun i => (μν.1 i).1, fun i => (μν.2 i).1)) *
        skewOfG (autAct GF) g
    let bCoord : BF → BIdx → ZF := fun x ⟨g, μν⟩ => zCoord (x.coeff g) μν
    have hb_decomp : ∀ x : BF, x = ∑ b : BIdx, skewOfA (autAct GF) (bCoord x b).1 * eBasis b :=
      fun x => by
        conv_lhs => rw [skew_eq_sum (autAct GF) x]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g _ => ?_
        conv_lhs => rw [hzCoord_decomp (x.coeff g)]
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun μν _ => by rw [map_mul, mul_assoc]
    have hI₀_sum : ∀ (S₀ : Finset (Idx × Idx)) (f : Idx × Idx → ZF),
        (∀ i ∈ S₀, f i ∈ I₀) → (∑ i ∈ S₀, f i) ∈ I₀ := fun S₀ f hf => by
      induction S₀ using Finset.induction_on with
      | empty => exact hI₀_zero
      | @insert i S₀ hi ih =>
        rw [Finset.sum_insert hi]
        exact hI₀_add (hf i (Finset.mem_insert_self i S₀))
          (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    let Mmat : Matrix BIdx BIdx ZF := fun a b => bCoord (eBasis a * (1 - Y)) b
    have hMmat_I₀ : ∀ a b : BIdx, Mmat a b ∈ I₀ := fun ⟨g₁, μν₁⟩ ⟨g₂, μν₂⟩ => by
      obtain ⟨σ₁, rfl⟩ := eqGF.surjective g₁
      have hc : (eBasis (eqGF σ₁, μν₁) * (1 - Y)).coeff g₂ =
          weylMono F (fun i => (μν₁.1 i).1, fun i => (μν₁.2 i).1) *
            permAut F σ₁ ((1 - Y).coeff ((eqGF σ₁)⁻¹ * g₂)) := by
        dsimp [eBasis]
        rw [mul_assoc, skewOfA_mul_coeff, skewOfG_mul_coeff]; rfl
      dsimp [Mmat, bCoord]
      rw [hc, hzCoord_decomp ((1 - Y).coeff ((eqGF σ₁)⁻¹ * g₂)), map_sum, Finset.mul_sum]
      dsimp only [zCoord]; rw [weylZCoord_sum F p]
      refine hI₀_sum Finset.univ _ fun μν' _ => ?_
      rw [map_mul]
      let z' : ZF := permZ σ₁ (zCoord ((1 - Y).coeff ((eqGF σ₁)⁻¹ * g₂)) μν')
      have hz'I₀ : z' ∈ I₀ := hI₀_perm σ₁ (h1mY_I₀ _ _)
      have hcomm : weylMono F (fun i => (μν₁.1 i).1, fun i => (μν₁.2 i).1) *
          (z'.1 * permAut F σ₁ (weylMono F (fun i => (μν'.1 i).1, fun i => (μν'.2 i).1))) =
          z'.1 * (weylMono F (fun i => (μν₁.1 i).1, fun i => (μν₁.2 i).1) *
            permAut F σ₁ (weylMono F (fun i => (μν'.1 i).1, fun i => (μν'.2 i).1))) := by
        rw [← mul_assoc, Subalgebra.mem_center_iff.mp z'.2, mul_assoc]
      change weylZCoord F p (weylMono F _ * (z'.1 * _)) μν₂ ∈ I₀
      rw [hcomm, hzCoord_zmul, mul_comm]
      exact hI₀_mul _ hz'I₀
    let A_mat : Matrix BIdx BIdx ZF := 1 - Mmat
    let d : ZF := A_mat.det
    have hχd : χ d = 1 := by
      have hab₀ : orbPt 1 ∈ orbSet := Finset.mem_image_of_mem _ (Finset.mem_univ 1)
      have hχM : A_mat.map χ.toRingHom = 1 := by
        ext a b
        simp only [A_mat, Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.one_apply]
        have h0 : χ.toRingHom (Mmat a b) = 0 := by
          change χ (Mmat a b) = 0; rw [hχ_eq]
          simpa [orbPt] using hMmat_I₀ a b (orbPt 1) hab₀
        rw [h0, sub_zero]
        split_ifs <;> simp
      change χ.toRingHom A_mat.det = 1
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hχM, Matrix.det_one]
    have hA_mul : ∀ a : BIdx,
        (∑ b : BIdx, skewOfA (autAct GF) (A_mat a b).1 * eBasis b) = eBasis a * Y := fun a => by
      simp only [A_mat, Matrix.sub_apply, AddSubgroupClass.coe_sub, map_sub, sub_mul,
        Finset.sum_sub_distrib, Matrix.one_apply]
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb.symm])
        (fun hm => (hm (Finset.mem_univ a)).elim)]
      simp only [↓reduceIte, OneMemClass.coe_one, map_one, one_mul, Mmat, ← hb_decomp]
      rw [mul_sub, mul_one, sub_sub_cancel]
    have hadj : A_mat.adjugate * A_mat = d • 1 := Matrix.adjugate_mul A_mat
    let b₀_idx : BIdx := (1, (fun _ => ⟨0, hp.pos⟩, fun _ => ⟨0, hp.pos⟩))
    have heb₀ : eBasis b₀_idx = 1 := by
      dsimp only [eBasis, b₀_idx]
      have hm0 : weylMono F (fun _ : Fin n => (0 : ℕ), fun _ : Fin n => (0 : ℕ)) = 1 :=
        weylMono_zero F
      rw [hm0, map_one, skewOfG_one, one_mul]
    have hd_eq : skewOfA (autAct GF) d.1 =
        (∑ c : BIdx, skewOfA (autAct GF) (A_mat.adjugate b₀_idx c).1 * eBasis c) * Y := by
      rw [Finset.sum_mul]
      simp_rw [mul_assoc, ← hA_mul, Finset.mul_sum, ← mul_assoc, ← map_mul, ← MulMemClass.coe_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← map_sum, ← AddSubmonoidClass.coe_finsetSum, ← Matrix.mul_apply,
        hadj]
      rw [Finset.sum_eq_single b₀_idx
        (fun b _ hb => by simp [hb.symm])
        (fun hm => (hm (Finset.mem_univ _)).elim)]
      simp [heb₀]
    have hdJ : d ∈ J := by
      change skewOfA (autAct GF) d.1 ∈ IF
      rw [hd_eq]; exact IF.mul_mem_left _ _ hY_IF
    exact one_ne_zero (hχd.symm.trans (hχJ d hdJ))
  -- Step B: descend `1 ∈ IF` from `F = AlgebraicClosure k` to `k` via a `k`-linear retraction!
  rw [TwoSidedIdeal.mem_mk'] at h1_mem_IF
  obtain ⟨LF, uF, vF, huvF⟩ := h1_mem_IF
  let ι : k →+* F := algebraMap k F
  have h1_ne : (1 : F) ≠ 0 := one_ne_zero
  obtain ⟨ret, hret1⟩ : ∃ ret : F →ₗ[k] k, ret 1 = 1 := by
    obtain ⟨g, hg⟩ := (LinearMap.toSpanSingleton k F (1 : F)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr fun a b hab => by
        have h0 : (a - b) • (1 : F) = 0 := by simpa [sub_smul] using sub_eq_zero.mpr hab
        exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right h1_ne))
    exact ⟨g, by simpa using LinearMap.congr_fun hg 1⟩
  let decompAF : ∀ w : AF, Finset F := fun w => (weylToPBW F w).support.image (weylToPBW F w)
  let projAF : (F →ₗ[k] k) → AF → WeylAlgebra k n := fun π w =>
    (weylToPBW F w).sum fun q c => (π c) • weylMono k q
  have hproj_add : ∀ (π : F →ₗ[k] k) (w₁ w₂ : AF),
      projAF π (w₁ + w₂) = projAF π w₁ + projAF π w₂ := fun π w₁ w₂ => by
    dsimp [projAF]
    rw [map_add, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul])]
  have hproj_base : ∀ (π : F →ₗ[k] k) (w : WeylAlgebra k n),
      projAF π (weylMapRingHom ι w) = (π 1) • w := fun π w => by
    conv_rhs => rw [weyl_eq_sum_pbw k w, Finsupp.sum, Finset.smul_sum]
    dsimp [projAF]
    have hmap : weylToPBW F (weylMapRingHom ι w) =
        (weylToPBW k w).mapRange ι (map_zero ι) :=
      Finsupp.ext fun q => weylToPBW_mapRingHom ι w q
    rw [hmap, Finsupp.sum_mapRange_index (fun _ => by simp)]
    exact Finset.sum_congr rfl fun q _ => by
      have hι : ι (weylToPBW k w q) = weylToPBW k w q • (1 : F) := by
        rw [Algebra.smul_def, mul_one]
      dsimp only; rw [hι, map_smul, smul_eq_mul, mul_comm, smul_smul]
  have hproj_fmul : ∀ (π : F →ₗ[k] k) (c : F) (w : AF),
      projAF π (c • w) = projAF (π.comp (LinearMap.mulLeft k c)) w := fun π c w => by
    dsimp [projAF]
    rw [map_smul, Finsupp.sum_smul_index' (fun _ => by simp)]
    rfl
  have hproj_mul_base : ∀ (π : F →ₗ[k] k) (w₁ w₂ : WeylAlgebra k n) (c₁ c₂ : F),
      projAF π ((c₁ • weylMapRingHom ι w₁) * (c₂ • weylMapRingHom ι w₂)) =
        (π (c₁ * c₂)) • (w₁ * w₂) := fun π w₁ w₂ c₁ c₂ => by
    rw [smul_mul_smul_comm, ← map_mul, hproj_fmul, hproj_base]
    simp
  have hproj_perm : ∀ (σ : Equiv.Perm (Fin n)) (w : WeylAlgebra k n),
      permAut F σ (weylMapRingHom ι w) = weylMapRingHom ι (permAut k σ w) := fun σ w =>
    weyl_induction (P := fun x =>
        permAut F σ (weylMapRingHom ι x) = weylMapRingHom ι (permAut k σ x))
      (fun r => by simp [weylMapRingHom_algebraMap, AlgEquiv.commutes])
      (fun i => by simp [weylMapRingHom_weylX, permAut_weylX])
      (fun i => by simp [weylMapRingHom_weylD, permAut_weylD])
      (fun a b ha hb => by simp [map_add, ha, hb])
      (fun a b ha hb => by simp [map_mul, ha, hb]) w
  let eqG : Equiv.Perm (Fin n) ≃* G := symmetricSubgroupEquiv k n
  let expandBF : BF → Finset (F × SkewGrp (autAct G)) := fun x =>
    Finset.univ.biUnion fun σ : Equiv.Perm (Fin n) =>
      (weylToPBW F (x.coeff (eqGF σ))).support.image fun q =>
        (weylToPBW F (x.coeff (eqGF σ)) q,
         skewOfA (autAct G) (weylMono k q) * skewOfG (autAct G) (eqG σ))
  let liftBG : SkewGrp (autAct G) →+* BF :=
    { toFun := fun x => ⟨fun g => weylMapRingHom ι (x.coeff (eqG (eqGF.symm g)))⟩
      map_zero' := skewGrp_ext fun _ => map_zero _
      map_one' := skewGrp_ext fun g => by
        dsimp only
        by_cases hg : g = 1
        · subst hg
          have h1 : (1 : SkewGrp (autAct G)).coeff (eqG (eqGF.symm 1)) = 1 := by
            rw [map_one, map_one]; exact if_pos rfl
          have h2 : (1 : BF).coeff 1 = 1 := if_pos rfl
          rw [h1, h2, map_one]
        · have hne : eqG (eqGF.symm g) ≠ 1 := fun h => hg <|
            (eqGF.apply_symm_apply g).symm.trans <|
              (congrArg eqGF (eqG.injective (h.trans (map_one eqG).symm))).trans (map_one eqGF)
          have h1 : (1 : SkewGrp (autAct G)).coeff (eqG (eqGF.symm g)) = 0 := if_neg hne
          have h2 : (1 : BF).coeff g = 0 := if_neg hg
          rw [h1, h2, map_zero]
      map_add' := fun x y => skewGrp_ext fun _ => map_add _ _ _
      map_mul' := fun x y => skewGrp_ext fun g => by
        change weylMapRingHom ι (∑ h : G, x.coeff h *
            h.1 (y.coeff (h⁻¹ * eqG (eqGF.symm g)))) =
          ∑ h : GF, weylMapRingHom ι (x.coeff (eqG (eqGF.symm h))) *
            h.1 (weylMapRingHom ι (y.coeff (eqG (eqGF.symm (h⁻¹ * g)))))
        rw [map_sum, ← (eqG.toEquiv).sum_comp, ← (eqGF.toEquiv).sum_comp]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulEquiv.symm_apply_apply,
          map_mul, map_inv]
        congr 1
        exact (hproj_perm σ _).symm }
  have hlift_e : liftBG (skewAvg G) = eF := skewGrp_ext fun g => by
    change weylMapRingHom ι (algebraMap k _ (Fintype.card G : k)⁻¹) =
      algebraMap F _ (Fintype.card GF : F)⁻¹
    rw [weylMapRingHom_algebraMap, hcardG, hcardGF]; simp [ι]
  let listBF : BF → List (F × SkewGrp (autAct G)) := fun x =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).toList.flatMap fun σ =>
      (weylToPBW F (x.coeff (eqGF σ))).support.toList.map fun q =>
        (weylToPBW F (x.coeff (eqGF σ)) q,
         skewOfA (autAct G) (weylMono k q) * skewOfG (autAct G) (eqG σ))
  have hlist_eq : ∀ x : BF,
      x = ((listBF x).map fun p =>
        skewOfA (autAct GF) (algebraMap F AF p.1) * liftBG p.2).sum := fun x => by
    have hlist_sum_c : ∀ (L : List BF) (g : GF),
        L.sum.coeff g = (L.map fun z => z.coeff g).sum := fun L g => by
      induction L with
      | nil => rfl
      | cons a L ih => change a.coeff g + L.sum.coeff g = _; rw [ih]; rfl
    have hsmul_lift : ∀ (c : F) (q : PBWIdx n) (σ : Equiv.Perm (Fin n)),
        skewOfA (autAct GF) (algebraMap F AF c) *
          liftBG (skewOfA (autAct G) (weylMono k q) * skewOfG (autAct G) (eqG σ)) =
          skewOfA (autAct GF) (c • weylMono F q) * skewOfG (autAct GF) (eqGF σ) :=
      fun c q σ => skewGrp_ext fun g => by
        rw [skewOfA_mul_coeff, skewOfA_mul_coeff, map_mul]
        have h1 : liftBG (skewOfA (autAct G) (weylMono k q)) =
            skewOfA (autAct GF) (weylMono F q) := skewGrp_ext fun h => by
          change weylMapRingHom ι
              ((skewOfA (autAct G) (weylMono k q)).coeff (eqG (eqGF.symm h))) =
            (skewOfA (autAct GF) (weylMono F q)).coeff h
          by_cases hh : h = 1
          · subst hh
            have hc1 : (skewOfA (autAct G) (weylMono k q)).coeff (eqG (eqGF.symm 1)) =
                weylMono k q := by rw [map_one, map_one]; exact if_pos rfl
            have hc2 : (skewOfA (autAct GF) (weylMono F q)).coeff 1 = weylMono F q :=
              if_pos rfl
            rw [hc1, hc2, weylMapRingHom_weylMono]
          · have hne : eqG (eqGF.symm h) ≠ 1 := fun he => hh <| eqGF.symm.injective <|
              (eqG.injective (he.trans (map_one eqG).symm)).trans (map_one eqGF.symm).symm
            have hc1 : (skewOfA (autAct G) (weylMono k q)).coeff (eqG (eqGF.symm h)) = 0 :=
              if_neg hne
            have hc2 : (skewOfA (autAct GF) (weylMono F q)).coeff h = 0 := if_neg hh
            rw [hc1, hc2, map_zero]
        have h2 : liftBG (skewOfG (autAct G) (eqG σ)) = skewOfG (autAct GF) (eqGF σ) :=
          skewGrp_ext fun h => by
            change weylMapRingHom ι
                ((skewOfG (autAct G) (eqG σ)).coeff (eqG (eqGF.symm h))) =
              (skewOfG (autAct GF) (eqGF σ)).coeff h
            by_cases hh : h = eqGF σ
            · subst hh
              have hc1 : (skewOfG (autAct G) (eqG σ)).coeff (eqG (eqGF.symm (eqGF σ))) = 1 := by
                rw [MulEquiv.symm_apply_apply]; exact if_pos rfl
              have hc2 : (skewOfG (autAct GF) (eqGF σ)).coeff (eqGF σ) = 1 := if_pos rfl
              rw [hc1, hc2, map_one]
            · have hne : eqG (eqGF.symm h) ≠ eqG σ := fun he =>
                hh (by simpa using congrArg eqGF (eqG.injective he))
              have hc1 : (skewOfG (autAct G) (eqG σ)).coeff (eqG (eqGF.symm h)) = 0 :=
                if_neg hne
              have hc2 : (skewOfG (autAct GF) (eqGF σ)).coeff h = 0 := if_neg hh
              rw [hc1, hc2, map_zero]
        rw [h1, h2, skewOfA_mul_coeff, ← mul_assoc, Algebra.smul_def]
    conv_lhs => rw [skew_eq_sum (autAct GF) x, ← (eqGF.toEquiv).sum_comp]
    dsimp [listBF]
    rw [List.map_flatMap]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        (((weylToPBW F (x.coeff (eqGF σ))).support.toList.map fun q =>
          (weylToPBW F (x.coeff (eqGF σ)) q,
           skewOfA (autAct G) (weylMono k q) * skewOfG (autAct G) (eqG σ))).map fun p =>
          skewOfA (autAct GF) (algebraMap F AF p.1) * liftBG p.2).sum =
          skewOfA (autAct GF) (x.coeff (eqGF σ)) * skewOfG (autAct GF) (eqGF σ) := fun σ => by
      rw [List.map_map]
      change ((weylToPBW F (x.coeff (eqGF σ))).support.toList.map fun q =>
        skewOfA (autAct GF) (algebraMap F AF (weylToPBW F (x.coeff (eqGF σ)) q)) *
          liftBG (skewOfA (autAct G) (weylMono k q) * skewOfG (autAct G) (eqG σ))).sum = _
      simp_rw [hsmul_lift]
      rw [Finset.sum_map_toList]
      conv_rhs => rw [weyl_eq_sum_pbw F (x.coeff (eqGF σ)), Finsupp.sum]
      rw [map_sum, Finset.sum_mul]
    have hfold : ∀ L : List (Equiv.Perm (Fin n)),
        (L.flatMap fun σ => List.map
          (fun p : F × SkewGrp (autAct G) =>
            skewOfA (autAct GF) (algebraMap F AF p.1) * liftBG p.2)
          (List.map (fun q => (weylToPBW F (x.coeff (eqGF σ)) q,
            skewOfA (autAct G) (weylMono k q) * skewOfG (autAct G) (eqG σ)))
            (weylToPBW F (x.coeff (eqGF σ))).support.toList)).sum =
        (L.map fun σ =>
          skewOfA (autAct GF) (x.coeff (eqGF σ)) * skewOfG (autAct GF) (eqGF σ)).sum := fun L => by
      induction L with
      | nil => simp
      | cons σ L ih =>
        rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons, hinner]
    rw [hfold, Finset.sum_map_toList]
  let allPairs : List (SkewGrp (autAct G) × SkewGrp (autAct G)) :=
    (List.finRange LF).flatMap fun l =>
      (listBF (uF l)).flatMap fun pu =>
        (listBF (vF l)).map fun pv =>
          (skewOfA (autAct G) (algebraMap k _ (ret (pu.1 * pv.1))) * pu.2, pv.2)
  have hscalar_comm : ∀ (c : F) (z : BF),
      z * skewOfA (autAct GF) (algebraMap F AF c) =
        skewOfA (autAct GF) (algebraMap F AF c) * z := fun c z => skewGrp_ext fun g => by
    rw [skew_mul_ofA_coeff, skewOfA_mul_coeff]
    change z.coeff g * g.1 (algebraMap F AF c) = algebraMap F AF c * z.coeff g
    rw [AlgEquiv.commutes, Algebra.commutes]
  have hprojBG : ∀ (c : F) (z : SkewGrp (autAct G)) (g : G),
      projAF ret ((skewOfA (autAct GF) (algebraMap F AF c) * liftBG z).coeff
        (eqGF (eqG.symm g))) =
        (skewOfA (autAct G) (algebraMap k _ (ret c)) * z).coeff g := fun c z g => by
    rw [skewOfA_mul_coeff, skewOfA_mul_coeff, ← Algebra.smul_def]
    change projAF ret
        (c • weylMapRingHom ι (z.coeff (eqG (eqGF.symm (eqGF (eqG.symm g)))))) =
      algebraMap k _ (ret c) * z.coeff g
    rw [MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply, hproj_fmul,
      hproj_base, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one, Algebra.smul_def]
  have hproj_list : ∀ (L : List BF) (g : G),
      projAF ret (L.sum.coeff (eqGF (eqG.symm g))) =
        (L.map fun x => projAF ret (x.coeff (eqGF (eqG.symm g)))).sum := fun L g => by
    induction L with
    | nil => change projAF ret 0 = 0; simp [projAF]
    | cons a L ih =>
      change projAF ret (a.coeff _ + L.sum.coeff _) = _
      rw [hproj_add, ih, List.map_cons, List.sum_cons]
  have hall_sum : (allPairs.map fun uv => uv.1 * skewAvg G * uv.2).sum = 1 := by
    refine skewGrp_ext fun g => ?_
    have hsum_c : ∀ L : List (SkewGrp (autAct G)),
        L.sum.coeff g = (L.map fun x => x.coeff g).sum := fun L => by
      induction L with
      | nil => rfl
      | cons a L ih => change a.coeff g + L.sum.coeff g = _; rw [ih]; rfl
    have h1g : projAF ret ((1 : BF).coeff (eqGF (eqG.symm g))) =
        (1 : SkewGrp (autAct G)).coeff g := by
      have : (1 : BF) = liftBG 1 := (map_one liftBG).symm
      simpa [hret1] using hprojBG 1 1 g
    rw [← h1g, ← huvF]
    have hprod_expand : ∀ l : Fin LF,
        uF l * eF * vF l =
          (((listBF (uF l)).flatMap fun pu => (listBF (vF l)).map fun pv =>
            skewOfA (autAct GF) (algebraMap F AF (pu.1 * pv.1)) *
              liftBG (pu.2 * skewAvg G * pv.2))).sum := fun l => by
      conv_lhs => rw [hlist_eq (uF l), hlist_eq (vF l), ← hlift_e]
      have hmulL : ∀ (L₁ L₂ : List (F × SkewGrp (autAct G))),
          (L₁.map fun p => skewOfA (autAct GF) (algebraMap F AF p.1) * liftBG p.2).sum *
            liftBG (skewAvg G) *
            (L₂.map fun p => skewOfA (autAct GF) (algebraMap F AF p.1) * liftBG p.2).sum =
          (L₁.flatMap fun pu => L₂.map fun pv =>
            skewOfA (autAct GF) (algebraMap F AF (pu.1 * pv.1)) *
              liftBG (pu.2 * skewAvg G * pv.2)).sum := fun L₁ L₂ => by
        induction L₁ with
        | nil => simp
        | cons pu L₁ ih₁ =>
          simp only [List.map_cons, List.sum_cons, add_mul, List.flatMap_cons, List.sum_append]
          rw [ih₁]
          refine congrArg₂ (· + ·) ?_ rfl
          clear ih₁; induction L₂ with
          | nil => simp
          | cons pv L₂ ih₂ =>
            have hsc := hscalar_comm pv.1 (liftBG pu.2 * liftBG (skewAvg G))
            rw [List.map_cons, List.sum_cons, mul_add, ih₂, List.map_cons, List.sum_cons]
            refine congrArg₂ (· + ·) ?_ rfl
            calc skewOfA (autAct GF) (algebraMap F AF pu.1) * liftBG pu.2 *
                  liftBG (skewAvg G) *
                  (skewOfA (autAct GF) (algebraMap F AF pv.1) * liftBG pv.2)
                = skewOfA (autAct GF) (algebraMap F AF pu.1) *
                  ((liftBG pu.2 * liftBG (skewAvg G)) *
                    skewOfA (autAct GF) (algebraMap F AF pv.1)) * liftBG pv.2 := by
                  simp only [mul_assoc]
              _ = skewOfA (autAct GF) (algebraMap F AF pu.1) *
                  (skewOfA (autAct GF) (algebraMap F AF pv.1) *
                    (liftBG pu.2 * liftBG (skewAvg G))) * liftBG pv.2 := by rw [hsc]
              _ = skewOfA (autAct GF) (algebraMap F AF pu.1 * algebraMap F AF pv.1) *
                  (liftBG pu.2 * liftBG (skewAvg G) * liftBG pv.2) := by
                  rw [map_mul]; simp only [mul_assoc]
              _ = skewOfA (autAct GF) (algebraMap F AF (pu.1 * pv.1)) *
                  liftBG (pu.2 * skewAvg G * pv.2) := by simp only [map_mul]
      exact hmulL _ _
    have hfin_eq : (∑ l : Fin LF, uF l * eF * vF l) =
        ((List.finRange LF).map fun l => uF l * eF * vF l).sum := Fin.sum_univ_def _
    rw [hfin_eq, hproj_list, hsum_c]
    have hmap_l : ∀ l : Fin LF,
        projAF ret ((uF l * eF * vF l).coeff (eqGF (eqG.symm g))) =
          ((((listBF (uF l)).flatMap fun pu => (listBF (vF l)).map fun pv =>
            (skewOfA (autAct G) (algebraMap k _ (ret (pu.1 * pv.1))) * pu.2, pv.2)).map
              fun uv => uv.1 * skewAvg G * uv.2).map fun x => x.coeff g).sum := fun l => by
      rw [hprod_expand l, hproj_list]
      have hflat : ∀ (L : List (F × SkewGrp (autAct G))),
          (List.map (fun x : BF => projAF ret (x.coeff (eqGF (eqG.symm g))))
            (L.flatMap fun pu => (listBF (vF l)).map fun pv =>
              skewOfA (autAct GF) (algebraMap F AF (pu.1 * pv.1)) *
                liftBG (pu.2 * skewAvg G * pv.2))).sum =
          (List.map (fun x : SkewGrp (autAct G) => x.coeff g)
            (List.map (fun uv : SkewGrp (autAct G) × SkewGrp (autAct G) =>
              uv.1 * skewAvg G * uv.2)
              (L.flatMap fun pu => (listBF (vF l)).map fun pv =>
                (skewOfA (autAct G) (algebraMap k _ (ret (pu.1 * pv.1))) * pu.2, pv.2)))).sum := by
        intro L
        simp only [List.map_flatMap, List.map_map]
        refine congrArg List.sum (congrArg (fun f => L.flatMap f) (funext fun pu =>
          congrArg (fun f => (listBF (vF l)).map f) (funext fun pv => ?_)))
        change projAF ret _ = (skewOfA (autAct G) _ * pu.2 * skewAvg G * pv.2).coeff g
        rw [hprojBG]; simp [mul_assoc]
      exact hflat (listBF (uF l))
    have hsum_fm : ∀ (L : List (Fin LF)) (f : Fin LF → List (WeylAlgebra k n)),
        (L.flatMap f).sum = (L.map fun l => (f l).sum).sum := fun L f => by
      induction L with
      | nil => rfl
      | cons l L ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
    dsimp only [allPairs]
    rw [List.map_flatMap, List.map_flatMap, hsum_fm, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
    dsimp only [Function.comp_apply]; rw [hmap_l l, List.map_map]
  refine ⟨hcard_k, allPairs.length, fun l => (allPairs.get l).1, fun l => (allPairs.get l).2, ?_⟩
  have hget : (∑ l : Fin allPairs.length,
      (allPairs.get l).1 * skewAvg G * (allPairs.get l).2) =
      (allPairs.map fun uv => uv.1 * skewAvg G * uv.2).sum := by
    conv_rhs => rw [← List.ofFn_get allPairs]
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  rw [hget, hall_sum]

private noncomputable def oppSubgroup (k : Type*) [CommRing k] (n : ℕ)
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) :
    Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n) :=
  let e := weylOppEquiv k n
  let conj : (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n) →*
      (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n) :=
    { toFun := fun g =>
        let gop : (WeylAlgebra k n)ᵐᵒᵖ ≃ₐ[k] (WeylAlgebra k n)ᵐᵒᵖ :=
          { toFun := fun z => MulOpposite.op (g z.unop)
            invFun := fun z => MulOpposite.op (g.symm z.unop)
            left_inv := fun z => congrArg MulOpposite.op (g.symm_apply_apply z.unop)
            right_inv := fun z => congrArg MulOpposite.op (g.apply_symm_apply z.unop)
            map_mul' := fun a b => congrArg MulOpposite.op (map_mul g b.unop a.unop)
            map_add' := fun a b => congrArg MulOpposite.op (map_add g a.unop b.unop)
            commutes' := fun r => congrArg MulOpposite.op (g.commutes r) }
        e.trans (gop.trans e.symm)
      map_one' := AlgEquiv.ext fun w => e.symm_apply_apply w
      map_mul' := fun g₁ g₂ => AlgEquiv.ext fun w => by
        change e.symm (MulOpposite.op ((g₁ * g₂) (e w).unop)) =
          e.symm (MulOpposite.op (g₁ (e (e.symm (MulOpposite.op (g₂ (e w).unop)))).unop))
        rw [e.apply_symm_apply]; rfl }
  G.map conj

private lemma opp_invariant_ringEquiv (k : Type*) [CommRing k] (n : ℕ)
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) :
    ∃ (φ : invariantSubalgebra k n (oppSubgroup k n G) ≃+* (invariantSubalgebra k n G)ᵐᵒᵖ),
      ∀ r : invariantSubalgebra k n (oppSubgroup k n G),
        ∀ w : WeylAlgebra k n,
          ((weylOppEquiv k n) (r • w)).unop =
            ((weylOppEquiv k n) w).unop * (φ r).unop.1 := by
  let e := weylOppEquiv k n
  let G' := oppSubgroup k n G
  have he_inv : ∀ w : WeylAlgebra k n,
      w ∈ invariantSubalgebra k n G' ↔ (e w).unop ∈ invariantSubalgebra k n G := fun w => by
    refine ⟨fun hw g hg => ?_, fun hw g' ⟨g, hg, heq⟩ => ?_⟩
    · have h1 := hw _ ⟨g, hg, rfl⟩
      change e.symm (MulOpposite.op (g (e w).unop)) = w at h1
      simpa using congrArg (fun z => (e z).unop) h1
    · subst heq; apply e.injective
      change e (e.symm (MulOpposite.op (g (e w).unop))) = e w
      rw [e.apply_symm_apply]; exact congrArg MulOpposite.op (hw g hg)
  let φ : invariantSubalgebra k n G' ≃+* (invariantSubalgebra k n G)ᵐᵒᵖ :=
    { toFun := fun r => MulOpposite.op ⟨(e r.1).unop, (he_inv r.1).mp r.2⟩
      invFun := fun s => ⟨e.symm (MulOpposite.op s.unop.1),
        (he_inv _).mpr (by simp [s.unop.2])⟩
      left_inv := fun r => Subtype.ext (by simp)
      right_inv := fun s => MulOpposite.unop_injective (Subtype.ext (by simp))
      map_mul' := fun a b => MulOpposite.unop_injective (Subtype.ext (by
        change (e (a.1 * b.1)).unop = (e b.1).unop * (e a.1).unop
        rw [map_mul, MulOpposite.unop_mul]))
      map_add' := fun a b => MulOpposite.unop_injective (Subtype.ext (by
        change (e (a.1 + b.1)).unop = (e a.1).unop + (e b.1).unop
        rw [map_add, MulOpposite.unop_add])) }
  refine ⟨φ, fun r w => ?_⟩
  change (e (r.1 * w)).unop = (e w).unop * (e r.1).unop
  rw [map_mul, MulOpposite.unop_mul]

/-! ## Module 6: Main Theorems -/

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
  let _ : IsDomain (WeylAlgebra k n) := weyl_isDomain k n
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨htr, hsimp⟩ := hasFullTraceIdeal_charZero k n G
  obtain ⟨hfin, hproj⟩ := invariant_finite_and_projective G htr
  exact ⟨Subalgebra.isDomain (invariantSubalgebra k n G),
    invariant_isSimpleRing G htr.1 hsimp, hfin, hproj⟩

private noncomputable def cancel_proj_free_equiv {R A Q : Type*} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup Q] [Module R Q] {L r s₁ s₂ : ℕ}
    (splitA : (A × Q) ≃ₗ[R] (Fin L → R))
    (Φ : ((Fin r → A) × (Fin s₁ → R)) ≃ₗ[R] ((Fin r → A) × (Fin s₂ → R))) :
    (Fin (r * L + s₁) → R) ≃ₗ[R] (Fin (r * L + s₂) → R) := by
  let mergeR : ∀ a b : ℕ, ((Fin a → R) × (Fin b → R)) ≃ₗ[R] (Fin (a + b) → R) := fun a b =>
    (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) R R).symm.trans
      (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)
  let addQ : ((Fin r → A) × (Fin r → Q)) ≃ₗ[R] (Fin (r * L) → R) :=
    { toFun := fun fg k =>
        splitA (fg.1 (finProdFinEquiv.symm k).1, fg.2 (finProdFinEquiv.symm k).1)
          (finProdFinEquiv.symm k).2
      invFun := fun h =>
        (fun i => (splitA.symm (fun l => h (finProdFinEquiv (i, l)))).1,
         fun i => (splitA.symm (fun l => h (finProdFinEquiv (i, l)))).2)
      left_inv := fun fg => Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)
      right_inv := fun h => funext fun k => by
        have hk := splitA.apply_symm_apply
          (fun l => h (finProdFinEquiv ((finProdFinEquiv.symm k).1, l)))
        exact (congrFun hk (finProdFinEquiv.symm k).2).trans
          (congrArg h (finProdFinEquiv.apply_symm_apply k))
      map_add' := fun x y => funext fun k => by
        change splitA (x.1 _ + y.1 _, x.2 _ + y.2 _) _ = _
        rw [← Prod.mk_add_mk, map_add]; rfl
      map_smul' := fun c x => funext fun k => by
        change splitA (c • x.1 _, c • x.2 _) _ = _
        rw [← Prod.smul_mk, map_smul]; rfl }
  let reord : ∀ s : ℕ, (((Fin r → A) × (Fin r → Q)) × (Fin s → R)) ≃ₗ[R]
      (((Fin r → A) × (Fin s → R)) × (Fin r → Q)) := fun _ =>
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let side : ∀ s : ℕ, (((Fin r → A) × (Fin s → R)) × (Fin r → Q)) ≃ₗ[R]
      (Fin (r * L + s) → R) := fun s =>
    (reord s).symm.trans
      ((LinearEquiv.prodCongr addQ (LinearEquiv.refl R (Fin s → R))).trans (mergeR (r * L) s))
  exact (side s₁).symm.trans
    ((LinearEquiv.prodCongr Φ (LinearEquiv.refl R (Fin r → Q))).trans (side s₂))

private lemma cancel_proj_summand {R A Q : Type*} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup Q] [Module R Q] {L : ℕ}
    (splitA : (A × Q) ≃ₗ[R] (Fin L → R))
    (hobs : ∀ (r s t : ℕ), 1 ≤ r → IsEmpty (((Fin r → A) × (Fin s → R)) ≃ₗ[R] (Fin t → R)))
    (d u v w : ℕ)
    (h : Nonempty (((Fin (d + u) → A) × (Fin v → R)) ≃ₗ[R] ((Fin u → A) × (Fin w → R)))) :
    d = 0 := by
  obtain ⟨Ψ⟩ := h
  by_contra hd0
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  let mergeR : ∀ a b : ℕ, ((Fin a → R) × (Fin b → R)) ≃ₗ[R] (Fin (a + b) → R) := fun a b =>
    (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) R R).symm.trans
      (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)
  let splitFin : (Fin (d + u) → A) ≃ₗ[R] ((Fin d → A) × (Fin u → A)) :=
    (LinearEquiv.funCongrLeft R A finSumFinEquiv).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin u) R A)
  let addQ : ((Fin u → A) × (Fin u → Q)) ≃ₗ[R] (Fin (u * L) → R) :=
    { toFun := fun fg k =>
        splitA (fg.1 (finProdFinEquiv.symm k).1, fg.2 (finProdFinEquiv.symm k).1)
          (finProdFinEquiv.symm k).2
      invFun := fun h =>
        (fun i => (splitA.symm (fun l => h (finProdFinEquiv (i, l)))).1,
         fun i => (splitA.symm (fun l => h (finProdFinEquiv (i, l)))).2)
      left_inv := fun fg => Prod.ext (funext fun i => by simp) (funext fun i => by simp)
      right_inv := fun h => funext fun k => by
        have hk := splitA.apply_symm_apply
          (fun l => h (finProdFinEquiv ((finProdFinEquiv.symm k).1, l)))
        exact (congrFun hk (finProdFinEquiv.symm k).2).trans
          (congrArg h (finProdFinEquiv.apply_symm_apply k))
      map_add' := fun x y => funext fun k => by
        change splitA (x.1 _ + y.1 _, x.2 _ + y.2 _) _ = _
        rw [← Prod.mk_add_mk, map_add]; rfl
      map_smul' := fun c x => funext fun k => by
        change splitA (c • x.1 _, c • x.2 _) _ = _
        rw [← Prod.smul_mk, map_smul]; rfl }
  let reordL : ((Fin d → A) × (((Fin u → A) × (Fin u → Q)) × (Fin v → R))) ≃ₗ[R]
      ((((Fin d → A) × (Fin u → A)) × (Fin v → R)) × (Fin u → Q)) :=
    { toFun := fun p => (((p.1, p.2.1.1), p.2.2), p.2.1.2)
      invFun := fun q => (q.1.1.1, ((q.1.1.2, q.2), q.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let lhs : ((Fin d → A) × (Fin (u * L + v) → R)) ≃ₗ[R]
      (((Fin (d + u) → A) × (Fin v → R)) × (Fin u → Q)) :=
    (LinearEquiv.prodCongr (LinearEquiv.refl R (Fin d → A))
      ((mergeR (u * L) v).symm.trans
        (LinearEquiv.prodCongr addQ.symm (LinearEquiv.refl R (Fin v → R))))).trans
      (reordL.trans (LinearEquiv.prodCongr
        (LinearEquiv.prodCongr splitFin.symm (LinearEquiv.refl R (Fin v → R)))
        (LinearEquiv.refl R (Fin u → Q))))
  let rhs : (((Fin u → A) × (Fin w → R)) × (Fin u → Q)) ≃ₗ[R] (Fin (u * L + w) → R) :=
    { toFun := fun p => mergeR (u * L) w (addQ (p.1.1, p.2), p.1.2)
      invFun := fun f =>
        let uw := (mergeR (u * L) w).symm f
        let aq := addQ.symm uw.1
        ((aq.1, uw.2), aq.2)
      left_inv := fun p => by simp
      right_inv := fun f => by simp
      map_add' := fun x y => by
        change mergeR (u * L) w (addQ ((x.1.1, x.2) + (y.1.1, y.2)), x.1.2 + y.1.2) = _
        rw [map_add addQ, ← Prod.mk_add_mk, map_add]
      map_smul' := fun c x => by
        change mergeR (u * L) w (addQ (c • (x.1.1, x.2)), c • x.1.2) = _
        rw [map_smul addQ, ← Prod.smul_mk, map_smul]; rfl }
  exact (hobs d (u * L + v) (u * L + w) hd1).false
    (lhs.trans ((LinearEquiv.prodCongr Ψ (LinearEquiv.refl R _)).trans rhs))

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
  let _ : Fintype G := Fintype.ofFinite G
  let A := WeylAlgebra k n
  let R := invariantSubalgebra k n G
  have hobs : ∀ (r s t : ℕ), 1 ≤ r →
      IsEmpty (((Fin r → A) × (Fin s → R)) ≃ₗ[R] (Fin t → R)) :=
    fun r s t hr => charZero_grothendieck_obstruction k hn G hr
  refine ⟨hobs, fun r₁ s₁ r₂ s₂ ⟨Φ⟩ => ?_⟩
  obtain ⟨L, a, φ, hdual⟩ := trace_dual_basis G (hasFullTraceIdeal_charZero k n G).1
  let pMap : (Fin L → R) →ₗ[R] A :=
    { toFun := fun f => ∑ l : Fin L, f l • a l
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum, mul_smul] }
  let sMap : A →ₗ[R] (Fin L → R) :=
    { toFun := fun w l => φ l w
      map_add' := fun x y => funext fun l => map_add (φ l) x y
      map_smul' := fun c x => funext fun l => map_smul (φ l) c x }
  let Q := LinearMap.ker pMap
  have hps_id : ∀ w : A, pMap (sMap w) = w := hdual
  let splitA : (A × Q) ≃ₗ[R] (Fin L → R) :=
    { toFun := fun wq => sMap wq.1 + wq.2.1
      invFun := fun f => (pMap f, ⟨f - sMap (pMap f), by
        change pMap (f - sMap (pMap f)) = 0; rw [map_sub, hps_id, sub_self]⟩)
      left_inv := fun wq => Prod.ext
        (by dsimp; rw [map_add, hps_id, show pMap wq.2.1 = 0 from wq.2.2, add_zero])
        (Subtype.ext (by
          dsimp; rw [map_add, hps_id, show pMap wq.2.1 = 0 from wq.2.2, add_zero,
            add_sub_cancel_left]))
      right_inv := fun f => add_sub_cancel _ _
      map_add' := fun _ _ => by simp; abel
      map_smul' := fun c wq => by
        change sMap (c • wq.1) + c • wq.2.1 = c • (sMap wq.1 + wq.2.1)
        rw [map_smul, smul_add] }
  have hcancel := cancel_proj_summand (R := R) (A := A) (Q := Q) splitA hobs
  have hr_eq : r₁ = r₂ := by
    rcases le_total r₂ r₁ with hle | hle
    · have hsub : (r₁ - r₂) + r₂ = r₁ := Nat.sub_add_cancel hle
      have h0 := hcancel (r₁ - r₂) r₂ s₁ s₂ ⟨hsub.symm ▸ Φ⟩
      omega
    · have hsub : (r₂ - r₁) + r₁ = r₂ := Nat.sub_add_cancel hle
      have h0 := hcancel (r₂ - r₁) r₁ s₂ s₁ ⟨hsub.symm ▸ Φ.symm⟩
      omega
  subst hr_eq
  refine ⟨rfl, ?_⟩
  let eqFree : (Fin (r₁ * L + s₁) → R) ≃ₗ[R] (Fin (r₁ * L + s₂) → R) :=
    cancel_proj_free_equiv splitA Φ
  let _ : IsDomain A := weyl_isDomain k n
  let extendA : ∀ {u v : ℕ}, ((Fin u → R) ≃ₗ[R] (Fin v → R)) → ((Fin u → A) ≃ₗ[A] (Fin v → A)) :=
    fun {u v} E =>
      let Muv : Fin u → Fin v → A := fun i j => (E (Pi.single i 1) j).1
      let Mvu : Fin v → Fin u → A := fun j i => (E.symm (Pi.single j 1) i).1
      have h1 : ∀ i i', (∑ j : Fin v, Muv i j * Mvu j i') = if i = i' then 1 else 0 :=
        fun i i' => by
          have hdecomp : E (Pi.single i 1) = ∑ j : Fin v, E (Pi.single i 1) j • Pi.single j 1 :=
            funext fun j => by simp [Pi.single_apply]
          have := congrArg Subtype.val (congrFun (E.symm_apply_apply (Pi.single i 1)) i')
          conv_lhs at this => rw [hdecomp]
          simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Pi.single_apply,
            eq_comm (a := i')] at this
          exact this.trans (by split_ifs <;> rfl)
      have h2 : ∀ j j', (∑ i : Fin u, Mvu j i * Muv i j') = if j = j' then 1 else 0 :=
        fun j j' => by
          have hdecomp : E.symm (Pi.single j 1) =
              ∑ i : Fin u, E.symm (Pi.single j 1) i • Pi.single i 1 :=
            funext fun i => by simp [Pi.single_apply]
          have := congrArg Subtype.val (congrFun (E.apply_symm_apply (Pi.single j 1)) j')
          conv_lhs at this => rw [hdecomp]
          simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Pi.single_apply,
            eq_comm (a := j')] at this
          exact this.trans (by split_ifs <;> rfl)
      { toFun := fun f j => ∑ i : Fin u, f i * Muv i j
        invFun := fun g i => ∑ j : Fin v, g j * Mvu j i
        left_inv := fun f => funext fun i' => by
          dsimp only; simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, h1, mul_boole]
          rw [Finset.sum_eq_single i' (fun i _ hi => if_neg hi)
            (fun hm => (hm (Finset.mem_univ i')).elim), if_pos rfl]
        right_inv := fun g => funext fun j' => by
          calc (∑ i : Fin u, (∑ j : Fin v, g j * Mvu j i) * Muv i j')
              = ∑ i : Fin u, ∑ j : Fin v, g j * Mvu j i * Muv i j' :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
            _ = ∑ j : Fin v, ∑ i : Fin u, g j * (Mvu j i * Muv i j') := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
            _ = ∑ j : Fin v, if j = j' then g j else 0 := Finset.sum_congr rfl fun j _ => by
                rw [← Finset.mul_sum, h2, mul_boole]
            _ = g j' := (Finset.sum_eq_single j' (fun _ _ hj => if_neg hj)
                (fun hm => (hm (Finset.mem_univ j')).elim)).trans (if_pos rfl)
        map_add' := fun _ _ => funext fun _ => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c f => funext fun _ => by
          dsimp; rw [Finset.mul_sum]; simp only [mul_assoc] }
  let eqA := extendA eqFree
  let addUnit : ∀ u : ℕ, ((Fin u → A) × Unit) ≃ₗ[A] (Fin u → A) := fun _ =>
    { toFun := fun p => p.1
      invFun := fun f => (f, ())
      left_inv := fun p => Prod.ext rfl rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle1 := (leftOre_rank_mono (weyl_left_ore k) ((addUnit _).trans eqA)).1
  have hle2 := (leftOre_rank_mono (weyl_left_ore k) ((addUnit _).trans eqA.symm)).1
  omega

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
  have hleft : ∀ H : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n), [Finite H] →
      (Module.Free (invariantSubalgebra k n H) (WeylAlgebra k n) ↔ Subsingleton H) := by
    intro H hFH
    refine ⟨fun hfree => ?_, fun hsub => ?_⟩
    · by_contra hnt
      let _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp hnt
      have hfin := (weyl_invariant_projective_and_simple k n H).2.2.1
      have hobs := (weyl_grothendieck_rank_two_obstruction k hn H).1
      exact not_module_free_of_obstruction H hfin (fun t => hobs 1 0 t le_rfl) hfree
    · let R := invariantSubalgebra k n H
      have htop : ∀ w : WeylAlgebra k n, w ∈ R := fun w g hg => by
        have h1 : (⟨g, hg⟩ : H) = 1 := Subsingleton.elim _ _
        change (⟨g, hg⟩ : H).1 w = w
        rw [h1]; rfl
      let eqR : R ≃ₗ[R] WeylAlgebra k n :=
        { toFun := fun r => r.1
          invFun := fun w => ⟨w, htop w⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact Module.Free.of_equiv eqR
  refine ⟨hleft G, ?_⟩
  let G' := oppSubgroup k n G
  let _ : Finite G' := Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp ‹Finite G›).image _)
  have hsub_iff : Subsingleton G' ↔ Subsingleton G := by
    let e := weylOppEquiv k n
    have hinj : ∀ g₁ g₂ : G,
        (⟨_, ⟨g₁.1, g₁.2, rfl⟩⟩ : G') = ⟨_, ⟨g₂.1, g₂.2, rfl⟩⟩ → g₁ = g₂ := by
      intro g₁ g₂ he
      refine Subtype.ext (AlgEquiv.ext fun w => ?_)
      have h1 := AlgEquiv.congr_fun (congrArg Subtype.val he) (e.symm (MulOpposite.op w))
      change e.symm (MulOpposite.op (g₁.1 (e (e.symm (MulOpposite.op w))).unop)) =
        e.symm (MulOpposite.op (g₂.1 (e (e.symm (MulOpposite.op w))).unop)) at h1
      simpa only [e.apply_symm_apply, MulOpposite.unop_op] using
        congrArg (fun z => (e z).unop) h1
    refine ⟨fun hs => ⟨fun g₁ g₂ => hinj g₁ g₂ (Subsingleton.elim _ _)⟩,
      fun hs => ⟨fun ⟨_, g₁, hg₁, rfl⟩ ⟨_, g₂, hg₂, rfl⟩ => by
        have : (⟨g₁, hg₁⟩ : G) = ⟨g₂, hg₂⟩ := Subsingleton.elim _ _
        have : g₁ = g₂ := congrArg Subtype.val this
        subst this; rfl⟩⟩
  rw [← hsub_iff, ← hleft G']
  obtain ⟨φ, hφ⟩ := opp_invariant_ringEquiv k n G
  let rmod : Module (invariantSubalgebra k n G)ᵐᵒᵖ (WeylAlgebra k n) :=
    Module.compHom (WeylAlgebra k n) (invariantSubalgebra k n G).val.toRingHom.op
  let _ : Module (invariantSubalgebra k n G)ᵐᵒᵖ (WeylAlgebra k n) := rmod
  let e := weylOppEquiv k n
  refine ⟨fun hfree => ?_, fun hfree => ?_⟩
  · let _ : Module.Free (invariantSubalgebra k n G)ᵐᵒᵖ (WeylAlgebra k n) := hfree
    let ι := Module.Free.ChooseBasisIndex (invariantSubalgebra k n G)ᵐᵒᵖ (WeylAlgebra k n)
    let b : Module.Basis ι (invariantSubalgebra k n G)ᵐᵒᵖ (WeylAlgebra k n) :=
      Module.Free.chooseBasis _ _
    let f : WeylAlgebra k n ≃ₗ[invariantSubalgebra k n G']
        (ι →₀ invariantSubalgebra k n G') :=
      { toFun := fun w => (b.repr (e w).unop).mapRange φ.symm (map_zero φ.symm)
        invFun := fun c => e.symm (MulOpposite.op (b.repr.symm (c.mapRange φ (map_zero φ))))
        left_inv := fun w => by
          have : ((b.repr (e w).unop).mapRange φ.symm (map_zero φ.symm)).mapRange φ (map_zero φ) =
              b.repr (e w).unop := Finsupp.ext fun i => φ.apply_symm_apply _
          simp [this]
        right_inv := fun c => Finsupp.ext fun i => by simp
        map_add' := fun x y => Finsupp.ext fun i => by
          simp [map_add, MulOpposite.unop_add]
        map_smul' := fun r x => Finsupp.ext fun i => by
          change φ.symm (b.repr (e (r • x)).unop i) = r * φ.symm (b.repr (e x).unop i)
          have hsm : (e (r • x)).unop = (φ r) • (e x).unop := by
            change (e (r • x)).unop = (e x).unop * (φ r).unop.1; exact hφ r x
          rw [hsm, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, φ.symm_apply_apply] }
    exact Module.Free.of_equiv f.symm
  · let _ : Module.Free (invariantSubalgebra k n G') (WeylAlgebra k n) := hfree
    let ι := Module.Free.ChooseBasisIndex (invariantSubalgebra k n G') (WeylAlgebra k n)
    let b : Module.Basis ι (invariantSubalgebra k n G') (WeylAlgebra k n) :=
      Module.Free.chooseBasis _ _
    let f : WeylAlgebra k n ≃ₗ[(invariantSubalgebra k n G)ᵐᵒᵖ]
        (ι →₀ (invariantSubalgebra k n G)ᵐᵒᵖ) :=
      { toFun := fun w => (b.repr (e.symm (MulOpposite.op w))).mapRange φ (map_zero φ)
        invFun := fun c => (e (b.repr.symm (c.mapRange φ.symm (map_zero φ.symm)))).unop
        left_inv := fun w => by
          have : ((b.repr (e.symm (MulOpposite.op w))).mapRange φ (map_zero φ)).mapRange φ.symm
              (map_zero φ.symm) = b.repr (e.symm (MulOpposite.op w)) :=
            Finsupp.ext fun i => φ.symm_apply_apply _
          simp [this]
        right_inv := fun c => Finsupp.ext fun i => by simp
        map_add' := fun x y => Finsupp.ext fun i => by
          change φ (b.repr (e.symm (MulOpposite.op (x + y))) i) =
            φ (b.repr (e.symm (MulOpposite.op x)) i) + φ (b.repr (e.symm (MulOpposite.op y)) i)
          rw [MulOpposite.op_add, map_add, map_add, Finsupp.add_apply, map_add]
        map_smul' := fun s x => Finsupp.ext fun i => by
          change φ (b.repr (e.symm (MulOpposite.op (x * s.unop.1))) i) =
            s * φ (b.repr (e.symm (MulOpposite.op x)) i)
          have hsm : e.symm (MulOpposite.op (x * s.unop.1)) =
              (φ.symm s) • e.symm (MulOpposite.op x) := by
            apply e.injective; apply MulOpposite.unop_injective
            rw [hφ (φ.symm s), φ.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
            rfl
          rw [hsm, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, φ.apply_symm_apply] }
    exact Module.Free.of_equiv f.symm

/-- **Theorem 4 (Negative resolution of MathOverflow 459677).** There exist no field `k` of
characteristic zero (in particular, no algebraically closed field of characteristic zero), no
integer `n ≥ 1`, and no nontrivial finite subgroup `G ≤ Aut_k(A_n(k))` for which the `n`-th Weyl
algebra `A_n(k)` is a free (let alone finitely generated free) left module over `A_n(k)^G`. -/
theorem mathoverflow_459677 :
    ¬∃ (k : Type*) (_ : Field k) (_ : CharZero k) (n : ℕ) (_ : 1 ≤ n)
      (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)),
      Finite G ∧ Nontrivial G ∧ Module.Free (invariantSubalgebra k n G) (WeylAlgebra k n) := by
  rintro ⟨k, hF, hC, n, hn, G, hFin, hNt, hFree⟩
  let _ : Field k := hF
  let _ : CharZero k := hC
  let _ : Finite G := hFin
  have hsub : Subsingleton G := (weyl_free_over_invariants_iff k hn G).1.mp hFree
  exact false_of_nontrivial_of_subsingleton G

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
  intro G
  let eqv := symmetricSubgroupEquiv k n
  let _ : Finite G := Finite.of_equiv (Equiv.Perm (Fin n)) eqv.toEquiv
  have hcard : Nat.card G = Nat.factorial n := by
    rw [Nat.card_congr eqv.toEquiv.symm, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]
  have hgt1 : 1 < Nat.card G := by
    rw [hcard]
    have h2 : 2 ≤ Nat.factorial n :=
      (show Nat.factorial 2 = 2 from rfl) ▸ Nat.factorial_le hn
    omega
  let _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hgt1
  have hn1 : 1 ≤ n := by omega
  obtain ⟨_, _, hfin, hproj⟩ := weyl_invariant_projective_and_simple k n G
  have hobs := (weyl_grothendieck_rank_two_obstruction k hn1 G).1
  have hnfree : ¬Module.Free (invariantSubalgebra k n G) (WeylAlgebra k n) := fun hf => by
    have _ := (weyl_free_over_invariants_iff k hn1 G).1.mp hf
    exact false_of_nontrivial_of_subsingleton G
  exact ⟨inferInstance, hcard, inferInstance, hfin, hproj, hnfree, hobs⟩

/-- **Theorem 6 (Universal minimum generator bound `μ_{A_n^G}(A_n) ≥ |G| + 1`).** For every field
`k` of characteristic zero, every `n ≥ 1`, and every nontrivial finite subgroup
`G ≤ Aut_k(A_n(k))`, every finite left `A_n(k)^G`-generating set of `A_n(k)` has cardinality at
least `|G| + 1`. -/
theorem weyl_min_generators_ge_card_succ (k : Type*) [Field k] [CharZero k]
    {n : ℕ} (hn : 1 ≤ n)
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) [Finite G] [Nontrivial G]
    {m : ℕ} (hgen : IsGeneratedByAtMost (invariantSubalgebra k n G) (WeylAlgebra k n) m) :
    Nat.card G + 1 ≤ m := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  have hnfree : ¬Module.Free (invariantSubalgebra k n G) (WeylAlgebra k n) := fun hf => by
    have _ := (weyl_free_over_invariants_iff k hn G).1.mp hf
    exact false_of_nontrivial_of_subsingleton G
  exact min_generators_ge_card_succ_of_trace G (hasFullTraceIdeal_charZero k n G).1 hnfree hgen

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
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨hfin, hcard, hnt⟩ := signSubgroup_card k hn h2
    let _ : Finite (signSubgroup k n) := hfin
    let _ : Nontrivial (signSubgroup k n) := hnt
    let i₀ : Fin n := ⟨0, hn⟩
    have hgen3 : IsGeneratedByAtMost (invariantSubalgebra k n (signSubgroup k n))
        (WeylAlgebra k n) 3 :=
      involution_generated_by_three h2 (signSubgroup k n) (signNegAut k n)
        (fun w => AlgEquiv.congr_fun (weyl_algEquiv_ext
          (f := (signNegAut k n).trans (signNegAut k n)) (g := AlgEquiv.refl)
          (fun i => by simp [signNegAut_weylX])
          (fun i => by simp [signNegAut_weylD])) w)
        (fun g hg => hg.elim
          (fun ⟨hx, hd⟩ => Or.inl (weyl_algEquiv_ext hx hd))
          (fun ⟨hx, hd⟩ => Or.inr (weyl_algEquiv_ext
            (fun i => (hx i).trans (signNegAut_weylX k i).symm)
            (fun i => (hd i).trans (signNegAut_weylD k i).symm))))
        (weylX k i₀) (weylD k i₀) (signNegAut_weylX k i₀) (signNegAut_weylD k i₀)
        (by rw [weylD_mul_weylX, if_pos rfl, add_sub_cancel_left])
    have hnot2 : ¬IsGeneratedByAtMost (invariantSubalgebra k n (signSubgroup k n))
        (WeylAlgebra k n) 2 := fun h => by
      have hle := weyl_min_generators_ge_card_succ k hn (signSubgroup k n) h
      omega
    exact ⟨hgen3, hnot2⟩
  · obtain ⟨hfin, hcard, hnt, _, _, _, _⟩ := symmetric_weyl_not_free k (n := 2) le_rfl
    let _ : Finite (symmetricSubgroup k 2) := hfin
    let _ : Nontrivial (symmetricSubgroup k 2) := hnt
    let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let s : WeylAlgebra k 2 ≃ₐ[k] WeylAlgebra k 2 := permAut k sw
    have hperm2 : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = sw := fun σ => by
      by_cases h0 : σ 0 = 0
      · refine Or.inl (Equiv.ext fun i => ?_)
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact h0
        · have hj : j = 0 := Subsingleton.elim _ _; subst hj
          rcases Fin.eq_zero_or_eq_succ (σ 1) with h1 | ⟨j', h1⟩
          · exact False.elim (by have := σ.injective (h1.trans h0.symm); omega)
          · have hj' : j' = 0 := Subsingleton.elim _ _; subst hj'; exact h1
      · refine Or.inr (Equiv.ext fun i => ?_)
        have h01 : σ 0 = 1 := by
          rcases Fin.eq_zero_or_eq_succ (σ 0) with h | ⟨j, h⟩
          · exact (h0 h).elim
          · have hj : j = 0 := Subsingleton.elim _ _; subst hj; exact h
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact h01
        · have hj : j = 0 := Subsingleton.elim _ _; subst hj
          rcases Fin.eq_zero_or_eq_succ (σ 1) with h1 | ⟨j', h1⟩
          · exact h1
          · have hj' : j' = 0 := Subsingleton.elim _ _; subst hj'
            exact False.elim (by have := σ.injective (h1.trans h01.symm); omega)
    let u : WeylAlgebra k 2 := (2 : k)⁻¹ • (weylX k 0 - weylX k 1)
    let d : WeylAlgebra k 2 := weylD k 0 - weylD k 1
    have hdu : d * u - u * d = 1 := by
      dsimp [u, d]
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      have hcomm : (weylD k (0 : Fin 2) - weylD k 1) * (weylX k 0 - weylX k 1) -
          (weylX k 0 - weylX k 1) * (weylD k 0 - weylD k 1) = (2 : k) • 1 := by
        have h01 : (0 : Fin 2) ≠ 1 := by omega
        have h10 : (1 : Fin 2) ≠ 0 := h01.symm
        simp only [sub_mul, mul_sub, weylD_mul_weylX, ↓reduceIte, if_neg h01, if_neg h10,
          add_zero, two_smul]
        abel
      rw [hcomm, smul_smul, inv_mul_cancel₀ h2, one_smul]
    have hgen3 : IsGeneratedByAtMost (invariantSubalgebra k 2 (symmetricSubgroup k 2))
        (WeylAlgebra k 2) 3 :=
      involution_generated_by_three h2 (symmetricSubgroup k 2) s
        (fun w => AlgEquiv.congr_fun (weyl_algEquiv_ext (f := s.trans s) (g := AlgEquiv.refl)
          (fun i => by simp [s, sw, permAut_weylX])
          (fun i => by simp [s, sw, permAut_weylD])) w)
        (fun g ⟨σ, hx, hd⟩ => (hperm2 σ).elim
          (fun h1 => Or.inl (weyl_algEquiv_ext
            (fun i => by simp [hx i, h1]) (fun i => by simp [hd i, h1])))
          (fun hsw => Or.inr (weyl_algEquiv_ext
            (fun i => by simp [hx i, hsw, s, permAut_weylX])
            (fun i => by simp [hd i, hsw, s, permAut_weylD]))))
        u d
        (by dsimp [u, s]; rw [map_smul, map_sub, permAut_weylX, permAut_weylX];
            change (2 : k)⁻¹ • (weylX k 1 - weylX k 0) = _; rw [← smul_neg]; simp)
        (by dsimp [d, s]; rw [map_sub, permAut_weylD, permAut_weylD];
            change weylD k 1 - weylD k 0 = _; abel)
        hdu
    have hnot2 : ¬IsGeneratedByAtMost (invariantSubalgebra k 2 (symmetricSubgroup k 2))
        (WeylAlgebra k 2) 2 := fun h => by
      have hle := weyl_min_generators_ge_card_succ k (by omega) (symmetricSubgroup k 2) h
      have hc2 : Nat.card (symmetricSubgroup k 2) = 2 := hcard
      omega
    exact ⟨hgen3, hnot2⟩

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
  intro G
  obtain ⟨hfin, hcard, hnt⟩ := artinSchreierSubgroup_card k p n
  obtain ⟨⟨B⟩, ⟨iso⟩⟩ := artinSchreier_free_and_iso k p n
  exact ⟨hfin, hcard, hnt hn, Module.Free.of_basis B, Module.Finite.of_basis B, ⟨B⟩, ⟨iso⟩⟩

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
  have hp : p.Prime := Fact.out
  have hfix_zero : ∀ {n : ℕ} (g : WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n),
      (∀ i, centerEval k p 0 0 ⟨g (weylX k i ^ p), Subalgebra.mem_center_iff.mpr fun w => by
        have := congrArg g (Subalgebra.mem_center_iff.mp
          (weylX_pow_char_mem_center k p i) (g.symm w))
        simpa [map_mul] using this⟩ = 0) →
      (∀ i, centerEval k p 0 0 ⟨g (weylD k i ^ p), Subalgebra.mem_center_iff.mpr fun w => by
        have := congrArg g (Subalgebra.mem_center_iff.mp
          (weylD_pow_char_mem_center k p i) (g.symm w))
        simpa [map_mul] using this⟩ = 0) →
      ∀ z : Subalgebra.center k (WeylAlgebra k n),
        centerEval k p 0 0 ⟨g z.1, Subalgebra.mem_center_iff.mpr fun w => by
          have := congrArg g (Subalgebra.mem_center_iff.mp z.2 (g.symm w))
          simpa [map_mul] using this⟩ = centerEval k p 0 0 z := by
    intro n g hx hd
    let Z := Subalgebra.center k (WeylAlgebra k n)
    let gZ : Z →ₐ[k] Z :=
      { toFun := fun z => ⟨g z.1, Subalgebra.mem_center_iff.mpr fun w => by
          have := congrArg g (Subalgebra.mem_center_iff.mp z.2 (g.symm w))
          simpa [map_mul] using this⟩
        map_one' := Subtype.ext (map_one g)
        map_mul' := fun x y => Subtype.ext (map_mul g x.1 y.1)
        map_zero' := Subtype.ext (map_zero g)
        map_add' := fun x y => Subtype.ext (map_add g x.1 y.1)
        commutes' := fun c => Subtype.ext (g.commutes c) }
    exact AlgHom.congr_fun (center_algHom_ext p
      (χ₁ := (centerEval k p 0 0).comp gZ) (χ₂ := centerEval k p 0 0)
      (fun i => (hx i).trans (centerEval_weylX_pow k p 0 0 i).symm)
      (fun i => (hd i).trans (centerEval_weylD_pow k p 0 0 i).symm))
  refine ⟨fun hp2 n hn => ?_, fun n hn hndvd => ?_⟩
  · intro G
    have h2 : (2 : k) ≠ 0 := fun h0 =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((CharP.cast_eq_zero_iff k p 2).mp h0))
    obtain ⟨hfinG, hcardG, hntG⟩ := signSubgroup_card k hn h2
    let _ : Fintype G := @Fintype.ofFinite G hfinG
    let _ : Nontrivial G := hntG
    have htr : HasFullTraceIdeal k n G := signSubgroup_hasFullTraceIdeal k hn h2
    obtain ⟨hfin, hproj⟩ := invariant_finite_and_projective G htr
    have hobs : ∀ (r s t : ℕ), 1 ≤ r →
        IsEmpty (((Fin r → WeylAlgebra k n) × (Fin s → invariantSubalgebra k n G))
          ≃ₗ[invariantSubalgebra k n G] (Fin t → invariantSubalgebra k n G)) := fun r s t hr =>
      ⟨fun Φ => by
        obtain ⟨q, hq, g, hgG, hgp, r', hqk, hr', ⟨D⟩⟩ := restrict_to_cyclic_prime G htr hr Φ
        let _ : Fact q.Prime := hq
        have hqp : q ≠ p := fun he => hqk (by rw [he, CharP.cast_eq_zero])
        have hfix : ∀ z : Subalgebra.center k (WeylAlgebra k n),
            centerEval k p 0 0 ⟨g z.1, Subalgebra.mem_center_iff.mpr fun w => by
              have := congrArg g (Subalgebra.mem_center_iff.mp z.2 (g.symm w))
              simpa [map_mul] using this⟩ = centerEval k p 0 0 z := by
          rcases hgG with ⟨hx, hd⟩ | ⟨hx, hd⟩
          · exact hfix_zero g
              (fun i => by
                have heq : (⟨g (weylX k i ^ p), Subalgebra.mem_center_iff.mpr fun w => by
                    have := congrArg g (Subalgebra.mem_center_iff.mp
                      (weylX_pow_char_mem_center k p i) (g.symm w))
                    simpa [map_mul] using this⟩ : Subalgebra.center k (WeylAlgebra k n)) =
                  ⟨weylX k i ^ p, weylX_pow_char_mem_center k p i⟩ :=
                  Subtype.ext (by change g (weylX k i ^ p) = _; rw [map_pow, hx i])
                rw [heq, centerEval_weylX_pow]; rfl)
              (fun i => by
                have heq : (⟨g (weylD k i ^ p), Subalgebra.mem_center_iff.mpr fun w => by
                    have := congrArg g (Subalgebra.mem_center_iff.mp
                      (weylD_pow_char_mem_center k p i) (g.symm w))
                    simpa [map_mul] using this⟩ : Subalgebra.center k (WeylAlgebra k n)) =
                  ⟨weylD k i ^ p, weylD_pow_char_mem_center k p i⟩ :=
                  Subtype.ext (by change g (weylD k i ^ p) = _; rw [map_pow, hd i])
                rw [heq, centerEval_weylD_pow]; rfl)
          · exact hfix_zero g
              (fun i => by
                have heq : (⟨g (weylX k i ^ p), Subalgebra.mem_center_iff.mpr fun w => by
                    have := congrArg g (Subalgebra.mem_center_iff.mp
                      (weylX_pow_char_mem_center k p i) (g.symm w))
                    simpa [map_mul] using this⟩ : Subalgebra.center k (WeylAlgebra k n)) =
                  ((-1 : k) ^ p) • ⟨weylX k i ^ p, weylX_pow_char_mem_center k p i⟩ :=
                  Subtype.ext (by
                    change g (weylX k i ^ p) = ((-1 : k) ^ p) • weylX k i ^ p
                    rw [map_pow, hx i, neg_pow]
                    simp [Algebra.smul_def])
                rw [heq, map_smul, centerEval_weylX_pow]; simp)
              (fun i => by
                have heq : (⟨g (weylD k i ^ p), Subalgebra.mem_center_iff.mpr fun w => by
                    have := congrArg g (Subalgebra.mem_center_iff.mp
                      (weylD_pow_char_mem_center k p i) (g.symm w))
                    simpa [map_mul] using this⟩ : Subalgebra.center k (WeylAlgebra k n)) =
                  ((-1 : k) ^ p) • ⟨weylD k i ^ p, weylD_pow_char_mem_center k p i⟩ :=
                  Subtype.ext (by
                    change g (weylD k i ^ p) = ((-1 : k) ^ p) • weylD k i ^ p
                    rw [map_pow, hd i, neg_pow]
                    simp [Algebra.smul_def])
                rw [heq, map_smul, centerEval_weylD_pow]; simp)
        exact char_p_fixed_char_obstruction p hn hqp g hgp 0 0 hfix hr' D⟩
    have hnfree := not_module_free_of_obstruction G hfin (fun t => hobs 1 0 t le_rfl)
    let i₀ : Fin n := ⟨0, hn⟩
    have hgen3 := involution_generated_by_three h2 G (signNegAut k n)
      (fun w => AlgEquiv.congr_fun (weyl_algEquiv_ext
        (f := (signNegAut k n).trans (signNegAut k n)) (g := AlgEquiv.refl)
        (fun i => by simp [signNegAut_weylX]) (fun i => by simp [signNegAut_weylD])) w)
      (fun g hg => hg.elim
        (fun ⟨hx, hd⟩ => Or.inl (weyl_algEquiv_ext hx hd))
        (fun ⟨hx, hd⟩ => Or.inr (weyl_algEquiv_ext
          (fun i => (hx i).trans (signNegAut_weylX k i).symm)
          (fun i => (hd i).trans (signNegAut_weylD k i).symm))))
      (weylX k i₀) (weylD k i₀) (signNegAut_weylX k i₀) (signNegAut_weylD k i₀)
      (by rw [weylD_mul_weylX, if_pos rfl, add_sub_cancel_left])
    have hnot2 : ¬IsGeneratedByAtMost (invariantSubalgebra k n G) (WeylAlgebra k n) 2 := fun h => by
      have hle := min_generators_ge_card_succ_of_trace G htr hnfree h
      have hfc : Fintype.card G = 2 := by rwa [← Nat.card_eq_fintype_card]
      omega
    exact ⟨hfin, hproj, hnfree, hobs, hgen3, hnot2⟩
  · intro G
    let eqv := symmetricSubgroupEquiv k n
    let _ : Fintype G := Fintype.ofEquiv (Equiv.Perm (Fin n)) eqv.toEquiv
    have hfc : Fintype.card G = Nat.factorial n := by
      rw [Fintype.card_congr eqv.toEquiv.symm, Fintype.card_perm, Fintype.card_fin]
    have hgt1 : 1 < Fintype.card G := by
      rw [hfc]
      have : 2 ≤ Nat.factorial n := (show Nat.factorial 2 = 2 from rfl) ▸ Nat.factorial_le hn
      omega
    let _ : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hgt1
    have htr : HasFullTraceIdeal k n G := symmetricSubgroup_hasFullTraceIdeal_charP k p hn hndvd
    obtain ⟨hfin, hproj⟩ := invariant_finite_and_projective G htr
    have hobs : ∀ (r s t : ℕ), 1 ≤ r →
        IsEmpty (((Fin r → WeylAlgebra k n) × (Fin s → invariantSubalgebra k n G))
          ≃ₗ[invariantSubalgebra k n G] (Fin t → invariantSubalgebra k n G)) := fun r s t hr =>
      ⟨fun Φ => by
        obtain ⟨q, hq, g, hgG, hgp, r', hqk, hr', ⟨D⟩⟩ :
            ∃ (q : ℕ) (hq : Fact q.Prime) (g : WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)
              (_ : g ∈ G) (hgp : g.toRingHom ^ q = 1) (r' : ℕ),
              (q : k) ≠ 0 ∧ 1 ≤ r' ∧
              Nonempty (CycSplitData q (q : k)⁻¹ g.toRingHom hgp r' s t) :=
          restrict_to_cyclic_prime G htr hr Φ
        let _ : Fact q.Prime := hq
        have hqp : q ≠ p := fun he => hqk (by rw [he, CharP.cast_eq_zero])
        obtain ⟨σ, hx, hd⟩ := hgG
        have hfix := hfix_zero g
          (fun i => by
            have heq : (⟨g (weylX k i ^ p), Subalgebra.mem_center_iff.mpr fun w => by
                have := congrArg g (Subalgebra.mem_center_iff.mp
                  (weylX_pow_char_mem_center k p i) (g.symm w))
                simpa [map_mul] using this⟩ : Subalgebra.center k (WeylAlgebra k n)) =
              ⟨weylX k (σ i) ^ p, weylX_pow_char_mem_center k p (σ i)⟩ :=
              Subtype.ext (by change g (weylX k i ^ p) = _; rw [map_pow, hx i])
            rw [heq, centerEval_weylX_pow]; rfl)
          (fun i => by
            have heq : (⟨g (weylD k i ^ p), Subalgebra.mem_center_iff.mpr fun w => by
                have := congrArg g (Subalgebra.mem_center_iff.mp
                  (weylD_pow_char_mem_center k p i) (g.symm w))
                simpa [map_mul] using this⟩ : Subalgebra.center k (WeylAlgebra k n)) =
              ⟨weylD k (σ i) ^ p, weylD_pow_char_mem_center k p (σ i)⟩ :=
              Subtype.ext (by change g (weylD k i ^ p) = _; rw [map_pow, hd i])
            rw [heq, centerEval_weylD_pow]; rfl)
        exact char_p_fixed_char_obstruction p (by omega) hqp g hgp 0 0 hfix hr' D⟩
    have hnfree := not_module_free_of_obstruction G hfin (fun t => hobs 1 0 t le_rfl)
    refine ⟨hfin, hproj, hnfree, hobs, fun m hm => ?_⟩
    rw [← hfc]
    exact min_generators_ge_card_succ_of_trace G htr hnfree hm

end Mathoverflow459677

end
