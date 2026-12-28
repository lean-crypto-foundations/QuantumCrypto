/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT or Apache 2.0 license as described in the files LICENSE-MIT and LICENSE-APACHE.
Authors: Bas Spitters
-/
module

public import QuantumCrypto.QROM.CollisionBound

/-!
# The predicate bound for the compressed oracle

The progress bound of the compressed oracle for a monotone database property: after
`q` queries of an adversary `A : QAdv m n w q` to the compressed oracle of a uniformly
random function `Fin m → Fin n`, started from the empty database, measuring the
database register finds a database satisfying `P` with probability at most
`(∑_{i < q} √(10 p (i + 1)))²`, where `p j` bounds the probability that one uniform
value at one entry makes `P` hold, from a database with at most `j` defined entries on
which `P` fails.

The proof is the argument of `CollisionBound` with the collision property replaced by
`P`. On the entry `x` of a query, the projector `offPredDb P x` onto the databases
whose restriction off `x` fails `P` takes the role of the collision-free projector
off `x`; monotonicity of `P` makes it fix the complement of `P`. The counting step
over the values of the entry `x` is the step bound `p`. One query then moves at most
`2 √(2 p (j + 1)) ‖v‖ ≤ √(10 p (j + 1)) ‖v‖` into `P`, and
`CollisionBound.nrm_proj_chainOp_le` sums the steps.

## Main definitions

* `Db m n`, `Db.weight` — databases and their number of defined entries
* `Mono P`, `StepBound P p` — monotonicity and the per-step bound of a property
* `predDbProj P`, `predProj P d` — the projector onto the databases satisfying `P`
* `prDbPred P A` — the probability that the database satisfies `P` after the run of `A`
* `restr z H` — the database that agrees with `H` on the points of `z`

## Main results

* `nrm_predProj_cmpLocal_le_of_step` — one query moves at most `2 √(2 c) ‖y‖` into `P`
* `nrm_predProj_cmpLocal_le` — one query moves at most `√(10 p (j + 1)) ‖y‖` into `P`
* `prDbPred_le_of_step` — the bound along the query chain for a per-step bound `ε`
* `prDbPred_le` — `prDbPred P A ≤ (∑_{i < q} √(10 p (i + 1)))²`
* `prDbColl_le_of_pred` — the collision bound `8 q³ / n` as an instance

## References

* [Chung, Fehr, Huang, Liao — On the Compressed-Oracle Technique, and Post-Quantum
  Security of Proofs of Sequential Work, EUROCRYPT 2021, ePrint 2020/1305], Theorem 5.17
* [Baum et al. — FAEST v3.0 specification], Lemma 10.44
* [Zhandry — How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability, CRYPTO 2019, ePrint 2018/276]
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix Quantum Quantum.TensorProduct
  Quantum.UnitaryChannel Quantum.Measurement

noncomputable section

namespace Quantum.QROM

/-! ## Databases, properties and their projectors -/

section Pred

variable {m n : ℕ}

/-- A database: a partial function `Fin m → Fin n`, with `Fin.last n` for an undefined
entry. -/
abbrev Db (m n : ℕ) : Type := Fin m → Fin (n + 1)

/-- The number of defined entries. -/
def Db.weight (D : Db m n) : ℕ := (Finset.univ.filter fun x => D x ≠ Fin.last n).card

/-- The property `P` is preserved when entries are added. -/
def Mono (P : Db m n → Bool) : Prop :=
  ∀ D D' : Db m n, (∀ x, D x ≠ Fin.last n → D' x = D x) → P D = true → P D' = true

/-- `p j` bounds the probability that a uniform value at one entry makes `P` hold, from a
database with at most `j` defined entries on which `P` fails. -/
def StepBound (P : Db m n → Bool) (p : ℕ → ℝ) : Prop :=
  ∀ (j : ℕ) (x : Fin m) (D : Db m n), D.weight ≤ j → P D = false →
    ((Finset.univ.filter fun u : Fin n => P (Function.update D x u.castSucc)).card : ℝ) / n
      ≤ p j

/-- The projector onto the databases satisfying `P`. -/
def predDbProj (P : Db m n → Bool) : Matrix (Fin ((n + 1) ^ m)) (Fin ((n + 1) ^ m)) ℂ :=
  Matrix.diagonal fun i => if P ((dbIndex m n).symm i) then 1 else 0

/-- The projector onto the databases satisfying `P`, on the total register. -/
def predProj (P : Db m n → Bool) (d : ℕ) :
    Matrix (Fin (d * (n + 1) ^ m)) (Fin (d * (n + 1) ^ m)) ℂ :=
  (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ predDbProj P

/-- The database that agrees with `H` on the points of `z` and is undefined elsewhere. -/
def restr (z : List (Fin m)) (H : Fin m → Fin n) : Db m n :=
  fun x => if x ∈ z then (H x).castSucc else Fin.last n

/-- The weight of a database index is the weight of the database. -/
theorem dbWeight_dbIndex (D : Db m n) :
    dbWeight (m := m) (n := n) (dbIndex m n D) = D.weight := by
  simp [dbWeight, Db.weight]

variable {d : ℕ}

/-- `predDbProj P` is idempotent. -/
theorem predDbProj_mul_self (P : Db m n → Bool) : predDbProj P * predDbProj P = predDbProj P := by
  rw [predDbProj, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  split_ifs <;> simp

/-- `predDbProj P` is self-adjoint. -/
theorem predDbProj_conjTranspose (P : Db m n → Bool) : (predDbProj P)ᴴ = predDbProj P := by
  rw [predDbProj, Matrix.diagonal_conjTranspose]
  congr 1
  funext k
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- `predProj P d` is idempotent. -/
theorem predProj_mul_self (P : Db m n → Bool) : predProj P d * predProj P d = predProj P d := by
  rw [predProj, kronecker_mul_kronecker, Matrix.one_mul, predDbProj_mul_self]

/-- `predProj P d` is self-adjoint. -/
theorem predProj_conjTranspose (P : Db m n → Bool) : (predProj P d)ᴴ = predProj P d := by
  rw [predProj, conjTranspose_kronecker, conjTranspose_one, predDbProj_conjTranspose]

/-- The entries of `predProj P d`. -/
theorem predProj_apply (P : Db m n → Bool) (K L : Fin (d * (n + 1) ^ m)) :
    predProj P d K L = if K = L then
      (if P ((dbIndex m n).symm ((finProdEquiv d ((n + 1) ^ m)).symm K).2) then 1 else 0)
      else 0 := by
  rw [predProj, TensorProduct.kronecker_apply, Matrix.one_apply, predDbProj, Matrix.diagonal_apply]
  by_cases h : K = L
  · subst h; simp
  · have : ¬(((finProdEquiv d ((n + 1) ^ m)).symm K).1 = ((finProdEquiv d ((n + 1) ^ m)).symm L).1 ∧
        ((finProdEquiv d ((n + 1) ^ m)).symm K).2 = ((finProdEquiv d ((n + 1) ^ m)).symm L).2) :=
      fun ⟨h1, h2⟩ => h ((finProdEquiv d ((n + 1) ^ m)).symm.injective (Prod.ext h1 h2))
    rcases not_and_or.mp this with h1 | h2
    · simp [h, h1]
    · simp [h, h2]

/-- `1 - predProj P d` adds no entry. -/
theorem weightBound_one_sub_predProj (P : Db m n → Bool) :
    WeightBound (m := m) (n := n) (1 - predProj P d) 0 := by
  refine weightBound_of_apply_ne_zero_eq fun K L h => ?_
  by_contra hKL
  rw [Matrix.sub_apply, Matrix.one_apply_ne hKL, predProj_apply, ite_eq_right hKL, sub_zero] at h
  exact h rfl

/-- A property that fails on the empty database fails on every vector supported on it. -/
theorem predProj_mulVec_eq_zero_of_suppLe (P : Db m n → Bool)
    (h0 : P (fun _ => Fin.last n) = false) {v : Fin (d * (n + 1) ^ m) → ℂ}
    (hv : SuppLe (m := m) (n := n) 0 v) : predProj P d *ᵥ v = 0 := by
  funext K
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun L _ => ?_
  rw [predProj_apply]
  by_cases hKL : K = L
  · subst hKL
    by_cases hw : totWeight (m := m) (n := n) K = 0
    · have he : (dbIndex m n).symm ((finProdEquiv d ((n + 1) ^ m)).symm K).2 =
          fun _ => Fin.last n := by
        funext x
        by_contra hx
        have hmem : x ∈ Finset.univ.filter fun x =>
            (dbIndex m n).symm ((finProdEquiv d ((n + 1) ^ m)).symm K).2 x ≠ Fin.last n := by
          simpa using hx
        have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
        unfold totWeight dbWeight at hw
        omega
      simp [he, h0]
    · rw [hv K (by omega), mul_zero]
  · simp [hKL]

end Pred

/-! ## The database-level bound -/

section DbOps

variable {m n : ℕ}

variable (m n) in
/-- The projector onto the databases whose restriction off the entry `x` fails `P`. -/
def offPredDb (P : Db m n → Bool) (x : Fin m) :
    Matrix (Fin ((n + 1) ^ m)) (Fin ((n + 1) ^ m)) ℂ :=
  Matrix.diagonal fun k => if P (Function.update ((dbIndex m n).symm k) x (Fin.last n)) then 0
    else 1

/-- The weight of the database `G` in the bound: the indicator that `G` satisfies `P`
and its restriction off `x` does not, times `|u(G x)|²`. -/
def predHitWeight (P : Db m n → Bool) (x : Fin m) (G : Fin m → Fin (n + 1)) : ℝ :=
  (if P G = true ∧ P (Function.update G x (Fin.last n)) = false then 1 else 0) *
    ‖entryDiff n (G x)‖ ^ 2

/-- The counting step: over the values of the entry `x`, the hit weight sums to at most
the step bound `c` at the weight `j` of the database. -/
theorem sum_predHitWeight_update_le (P : Db m n → Bool) (x : Fin m) (j : ℕ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : ∀ D : Db m n, D.weight ≤ j → P D = false →
      ((Finset.univ.filter fun u : Fin n => P (Function.update D x u.castSucc)).card : ℝ) / n
        ≤ c)
    (F : Fin m → Fin (n + 1)) (hF : Db.weight F ≤ j) :
    ∑ e, predHitWeight P x (Function.update F x e) ≤ c := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Db m n, D = Function.update F x (Fin.last n) := ⟨_, rfl⟩
  have hDw : D.weight ≤ j := by
    refine le_trans (Finset.card_le_card ?_) hF
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    by_cases hyx : y = x
    · rw [hD, hyx, Function.update_self] at hy
      exact absurd rfl hy
    · rwa [hD, Function.update_of_ne hyx] at hy
  have hupd : ∀ e, Function.update (Function.update F x e) x (Fin.last n) = D := fun e => by
    rw [Function.update_idem, hD]
  have hD0 : ∀ e, Function.update F x e = Function.update D x e := fun e => by
    rw [hD, Function.update_idem]
  by_cases hPD : P D = true
  · have h0 : ∀ e, predHitWeight P x (Function.update F x e) = 0 := fun e => by
      simp [predHitWeight, hupd, hPD]
    simp only [h0, Finset.sum_const_zero]
    exact hc0
  · have hPD' : P D = false := by simpa using hPD
    have hlast : predHitWeight P x (Function.update F x (Fin.last n)) = 0 := by
      simp [predHitWeight, hPD', ← hD]
    have hcs : ∀ u : Fin n, predHitWeight P x (Function.update F x u.castSucc) =
        (if P (Function.update D x u.castSucc) = true then 1 else 0) * (1 / n : ℝ) := by
      intro u
      have hne : u.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last u).ne
      unfold predHitWeight
      rw [hupd, Function.update_self, norm_entryDiff_sq_of_ne _ hne, hD0 u.castSucc]
      simp [hPD']
    rw [Fin.sum_univ_castSucc, hlast, add_zero, Finset.sum_congr rfl fun u _ => hcs u,
      ← Finset.sum_mul, Finset.sum_boole, mul_one_div]
    exact hc D hDw hPD'

/-- The database-level bound. -/
theorem nrm_sq_predDb_rDb_le [NeZero n] (P : Db m n → Bool) (x : Fin m) (j : ℕ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : ∀ D : Db m n, D.weight ≤ j → P D = false →
      ((Finset.univ.filter fun u : Fin n => P (Function.update D x u.castSucc)).card : ℝ) / n
        ≤ c)
    (z : Fin ((n + 1) ^ m) → ℂ) (hz : ∀ i, j < dbWeight (m := m) (n := n) i → z i = 0) :
    nrm ((predDbProj P * offPredDb m n P x * rDb m n x) *ᵥ z) ^ 2 ≤ (2 * c) * nrm z ^ 2 := by
  classical
  have hM : predDbProj P * offPredDb m n P x = Matrix.diagonal fun k =>
      (if P ((dbIndex m n).symm k) then (1 : ℂ) else 0) *
        (if P (Function.update ((dbIndex m n).symm k) x (Fin.last n)) then 0 else 1) := by
    rw [predDbProj, offPredDb, Matrix.diagonal_mul_diagonal]
  have hw0 : ∀ F : Fin m → Fin (n + 1), 0 ≤ predHitWeight P x F := fun F => by
    unfold predHitWeight
    split_ifs <;> positivity
  have hstep : nrm ((predDbProj P * offPredDb m n P x * rDb m n x) *ᵥ z) ^ 2 ≤
      ∑ F, ∑ e, 2 * (predHitWeight P x F *
        ‖z (dbIndex m n (Function.update F x e))‖ ^ 2) := by
    rw [nrm_sq_eq_sum_norm_sq, ← (dbIndex m n).sum_comp]
    refine Finset.sum_le_sum fun F _ => ?_
    rw [hM, ← mulVec_mulVec, mulVec_diagonal, rDb_mulVec_apply, Equiv.symm_apply_apply]
    have hcs := norm_sum_star_entryDiff_mul_sq_le
      (fun e => z (dbIndex m n (Function.update F x e)))
    have hind : ‖(if P F then (1 : ℂ) else 0) *
        (if P (Function.update F x (Fin.last n)) then 0 else 1)‖ ^ 2 *
          ‖entryDiff n (F x)‖ ^ 2 = predHitWeight P x F := by
      unfold predHitWeight
      congr 1
      split_ifs <;> simp_all
    calc _ = predHitWeight P x F * ‖∑ e, star (entryDiff n e) *
          z (dbIndex m n (Function.update F x e))‖ ^ 2 := by
          rw [← hind]
          simp only [norm_mul, mul_pow]
          ring
      _ ≤ predHitWeight P x F * (2 * ∑ e, ‖z (dbIndex m n (Function.update F x e))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (hw0 F)
      _ = ∑ e, 2 * (predHitWeight P x F * ‖z (dbIndex m n (Function.update F x e))‖ ^ 2) := by
          simp only [Finset.mul_sum, mul_left_comm]
  have hnz : nrm z ^ 2 = ∑ G, ‖z (dbIndex m n G)‖ ^ 2 := by
    rw [nrm_sq_eq_sum_norm_sq, ← (dbIndex m n).sum_comp]
  refine hstep.trans ?_
  have key := sum_sum_update_comm x (predHitWeight P x) (fun G => ‖z (dbIndex m n G)‖ ^ 2)
  have hre : ∑ F, ∑ e, 2 * (predHitWeight P x F *
      ‖z (dbIndex m n (Function.update F x e))‖ ^ 2) =
      ∑ G, 2 * ((∑ e, predHitWeight P x (Function.update G x e)) * ‖z (dbIndex m n G)‖ ^ 2) := by
    simpa only [Finset.mul_sum, Finset.sum_mul] using congrArg (HMul.hMul (2 : ℝ)) key
  rw [hre, hnz, Finset.mul_sum]
  refine Finset.sum_le_sum fun G _ => ?_
  by_cases hG : dbWeight (m := m) (n := n) (dbIndex m n G) ≤ j
  · have h1 := sum_predHitWeight_update_le P x j c hc0 hc G (by rwa [dbWeight_dbIndex] at hG)
    have h2 : 0 ≤ ‖z (dbIndex m n G)‖ ^ 2 := sq_nonneg _
    calc 2 * ((∑ e, predHitWeight P x (Function.update G x e)) * ‖z (dbIndex m n G)‖ ^ 2)
        ≤ 2 * (c * ‖z (dbIndex m n G)‖ ^ 2) := by gcongr
      _ = 2 * c * ‖z (dbIndex m n G)‖ ^ 2 := by ring
  · rw [hz _ (by omega)]
    simp

/-- After `rDb x`, the projector onto the databases satisfying `P` whose restriction off
`x` fails `P` moves at most `√(2 c)` of the norm. -/
theorem nrm_predProj_offPred_rDb_le [NeZero n] {d : ℕ} (P : Db m n → Bool) (x : Fin m)
    (j : ℕ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ D : Db m n, D.weight ≤ j → P D = false →
      ((Finset.univ.filter fun u : Fin n => P (Function.update D x u.castSucc)).card : ℝ) / n
        ≤ c)
    (v : Fin (d * (n + 1) ^ m) → ℂ) (hv : SuppLe (m := m) (n := n) j v) :
    nrm (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (predDbProj P * offPredDb m n P x * rDb m n x)) *ᵥ
      v) ≤ Real.sqrt (2 * c) * nrm v := by
  refine nrm_one_kronecker_mulVec_le _ _ (Real.sqrt_nonneg _) v fun a => ?_
  rw [Real.sq_sqrt (by positivity)]
  refine nrm_sq_predDb_rDb_le P x j c hc0 hc _ fun i hi => ?_
  exact hv _ (by rw [totWeight, Equiv.symm_apply_apply]; exact hi)

/-- For a monotone property, the cut-off onto the databases whose restriction off `x` fails `P`
fixes the complement of the projector onto `P`. -/
theorem offPredDb_mul_one_sub_predDbProj (P : Db m n → Bool) (hm : Mono P) (x : Fin m) :
    offPredDb m n P x * (1 - predDbProj P) = 1 - predDbProj P := by
  have hoc : ∀ k, P (Function.update ((dbIndex m n).symm k) x (Fin.last n)) = true →
      P ((dbIndex m n).symm k) = true := by
    intro k hk
    refine hm _ _ (fun y hy => ?_) hk
    have hyx : y ≠ x := by
      rintro rfl
      exact hy (Function.update_self _ _ _)
    rw [Function.update_of_ne hyx]
  rw [offPredDb, predDbProj, ← Matrix.diagonal_one, Matrix.diagonal_sub,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases h : P ((dbIndex m n).symm k) = true
  · simp [h]
  · have hk : ¬ P (Function.update ((dbIndex m n).symm k) x (Fin.last n)) = true :=
      fun hk => h (hoc k hk)
    simp [h, hk]

end DbOps

/-! ## One query -/

section Step

variable {m n w : ℕ} [NeZero n]

/-- The amplitude moved into `P` by decompress, standard oracle, compress on the entry
`x`. -/
theorem nrm_predProj_decompX_le (P : Db m n → Bool) (hm : Mono P) (x : Fin m) (j : ℕ) (c : ℝ)
    (hc0 : 0 ≤ c)
    (hc : ∀ D : Db m n, D.weight ≤ j + 1 → P D = false →
      ((Finset.univ.filter fun u : Fin n => P (Function.update D x u.castSucc)).card : ℝ) / n
        ≤ c)
    (z : Fin (m * n * w * (n + 1) ^ m) → ℂ) (hz : SuppLe (m := m) (n := n) j z) :
    nrm (predProj P (m * n * w) *ᵥ ((decompX m n w x * (stdDbU m n w : Matrix _ _ ℂ) *
      decompX m n w x) *ᵥ ((1 - predProj P (m * n * w)) *ᵥ z))) ≤
      2 * Real.sqrt (2 * c) * nrm z := by
  refine nrm_proj_decompX_le x j z hz (predDbProj P) (offPredDb m n P x) rfl rfl
    (predProj_mul_self P) (predProj_conjTranspose P) (offPredDb_mul_one_sub_predDbProj P hm x)
    (stdDbU_comm_one_kronecker_diagonal _).symm (stdDbU_comm_one_kronecker_diagonal _).symm
    ?_ (weightBound_one_sub_predProj P) _ (Real.sqrt_nonneg _) fun i v hi hv => ?_
  · rw [kronecker_mul_kronecker, kronecker_mul_kronecker, offPredDb, rDb,
      diagonal_mul_dbOp_update_comm]
    intro i j hij
    have he : Function.update ((dbIndex m n).symm i) x (Fin.last n) =
        Function.update ((dbIndex m n).symm j) x (Fin.last n) := by
      funext y
      by_cases hy : y = x
      · rw [hy, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hy, Function.update_of_ne hy, hij y hy]
    simp only [he]
  · exact nrm_predProj_offPred_rDb_le (d := m * n * w) P x i c hc0
      (fun D hD hPD => hc D (by omega) hPD) v hv

/-- One call of the per-query compressed oracle moves at most `2 √(2 c) ‖y‖` into `P`
from a vector supported on databases with at most `j` entries, when `c` bounds the step
probability at weight `j + 1`. -/
theorem nrm_predProj_cmpLocal_le_of_step (P : Db m n → Bool) (hm : Mono P) (j : ℕ) (c : ℝ)
    (hc0 : 0 ≤ c)
    (hc : ∀ (x : Fin m) (D : Db m n), D.weight ≤ j + 1 → P D = false →
      ((Finset.univ.filter fun u : Fin n => P (Function.update D x u.castSucc)).card : ℝ) / n
        ≤ c)
    (y : Fin (m * n * w * (n + 1) ^ m) → ℂ) (hy : SuppLe (m := m) (n := n) j y) :
    nrm (predProj P (m * n * w) *ᵥ (cmpLocal m n w *ᵥ
      ((1 - predProj P (m * n * w)) *ᵥ y))) ≤ 2 * Real.sqrt (2 * c) * nrm y :=
  nrm_proj_cmpLocal_le_of_decompX j _ (by positivity)
    (fun x => by
      rw [predProj, kronecker_mul_kronecker, kronecker_mul_kronecker, Matrix.one_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_one])
    (fun x z hz => nrm_predProj_decompX_le P hm x j c hc0 (hc x) z hz) y hy

/-- One query moves amplitude at most `√(10 p (j + 1))` into the databases satisfying
`P` (specification of FAEST v3.0, Lemma 10.44; CFHL21, Theorem 5.17). -/
theorem nrm_predProj_cmpLocal_le (P : Db m n → Bool) (p : ℕ → ℝ) (hm : Mono P)
    (hp : StepBound P p) (j : ℕ) (y : Fin (m * n * w * (n + 1) ^ m) → ℂ)
    (hy : SuppLe (m := m) (n := n) j y) :
    nrm (predProj P (m * n * w) *ᵥ (cmpLocal m n w *ᵥ
      ((1 - predProj P (m * n * w)) *ᵥ y))) ≤ Real.sqrt (10 * p (j + 1)) * nrm y := by
  have h := nrm_predProj_cmpLocal_le_of_step (w := w) P hm j (max (p (j + 1)) 0)
    (le_max_right _ _) (fun x D hD hPD => (hp (j + 1) x D hD hPD).trans (le_max_left _ _)) y hy
  have hs : 2 * Real.sqrt (2 * max (p (j + 1)) 0) ≤ Real.sqrt (10 * p (j + 1)) := by
    rcases le_total 0 (p (j + 1)) with h0 | h0
    · rw [max_eq_left h0]
      have h8 : 2 * Real.sqrt (2 * p (j + 1)) = Real.sqrt (8 * p (j + 1)) := by
        rw [show (8 : ℝ) * p (j + 1) = 2 ^ 2 * (2 * p (j + 1)) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) (2 * p (j + 1)),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h8]
      exact Real.sqrt_le_sqrt (by linarith)
    · rw [max_eq_right h0, mul_zero, Real.sqrt_zero, mul_zero]
      exact Real.sqrt_nonneg _
  exact h.trans (mul_le_mul_of_nonneg_right hs (nrm_nonneg _))

end Step

/-! ## The bound along the query chain -/

section Bound

variable {m n w q : ℕ} [NeZero n]

/-- The probability that the database satisfies `P` after the `q`-query compressed run of
`A` from the empty database. -/
def prDbPred (P : Db m n → Bool) (A : QAdv m n w q) : ℝ :=
  (predProj P (m * n * w) * (oracleChain (unitaryChannel (cmpLocalU m n w)) q
    (fun i => tableLiftU ((n + 1) ^ m) (A.U i))).branch () (initCmp A).val).trace.re

/-- The predicate bound for a per-step bound `ε`: if every query moves at most
`ε j ‖y‖` into `P` from vectors supported on databases with at most `j` entries, then
`prDbPred P A ≤ (∑_{i < q} ε i)²`. -/
theorem prDbPred_le_of_step (P : Db m n → Bool) (h0 : P (fun _ => Fin.last n) = false)
    (ε : ℕ → ℝ) (hε0 : ∀ j, 0 ≤ ε j)
    (hstep : ∀ j y, SuppLe (m := m) (n := n) j y →
      nrm (predProj P (m * n * w) *ᵥ (cmpLocal m n w *ᵥ
        ((1 - predProj P (m * n * w)) *ᵥ y))) ≤ ε j * nrm y)
    (A : QAdv m n w q) :
    prDbPred P A ≤ (∑ i ∈ Finset.range q, ε i) ^ 2 :=
  re_trace_proj_branch_le_of_step (predProj_mul_self P) (predProj_conjTranspose P) A
    (fun _ => by
      rw [tableLiftU_val, predProj, kronecker_mul_kronecker, kronecker_mul_kronecker,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one])
    (fun _ hy => predProj_mulVec_eq_zero_of_suppLe P h0 hy) ε hε0 hstep

/-- The database form of the predicate bound (specification of FAEST v3.0, Lemma 10.44). -/
theorem prDbPred_le (P : Db m n → Bool) (p : ℕ → ℝ) (hm : Mono P) (hp : StepBound P p)
    (h0 : P (fun _ => Fin.last n) = false) (A : QAdv m n w q) :
    prDbPred P A ≤ (∑ i ∈ Finset.range q, Real.sqrt (10 * p (i + 1))) ^ 2 :=
  prDbPred_le_of_step P h0 _ (fun _ => Real.sqrt_nonneg _)
    (fun j y hy => nrm_predProj_cmpLocal_le P p hm hp j y hy) A

end Bound

/-! ## The collision bound as an instance -/

section Coll

variable {m n w q : ℕ}

open Classical in
/-- The collision property of a database. -/
def collPred (D : Db m n) : Bool := decide (dbColl (m := m) (n := n) (dbIndex m n D))

/-- The projector of the collision property is the collision projector. -/
theorem predDbProj_collPred : predDbProj (collPred (m := m) (n := n)) = collDbProj m n := by
  unfold predDbProj collDbProj collPred
  congr 1
  funext k
  rw [Equiv.apply_symm_apply]
  split_ifs <;> simp_all

/-- Adding entries preserves a collision. -/
theorem mono_collPred : Mono (collPred (m := m) (n := n)) := by
  intro D D' h hc
  simp only [collPred, decide_eq_true_eq] at hc ⊢
  unfold dbColl at hc ⊢
  rw [Equiv.symm_apply_apply] at hc ⊢
  obtain ⟨y, y', hyy, h1, he⟩ := hc
  exact ⟨y, y', hyy, by rw [h y h1]; exact h1, by rw [h y h1, h y' (he ▸ h1)]; exact he⟩

/-- The empty database holds no collision. -/
theorem collPred_empty : collPred (m := m) (n := n) (fun _ => Fin.last n) = false := by
  simp [collPred, dbColl]

/-- A uniform value at one entry creates a collision in a database with at most `j`
entries and none with probability at most `j / n`. -/
theorem stepBound_collPred : StepBound (collPred (m := m) (n := n)) fun j => (j : ℝ) / n := by
  intro j x D hD hPD
  classical
  have hnc : ¬ dbColl (m := m) (n := n) (dbIndex m n D) := by simpa [collPred] using hPD
  unfold dbColl at hnc
  rw [Equiv.symm_apply_apply] at hnc
  have hsub : (Finset.univ.filter fun u : Fin n =>
      collPred (Function.update D x u.castSucc) = true).map Fin.castSuccEmb ⊆
      (Finset.univ.filter fun y => y ≠ x ∧ D y ≠ Fin.last n).image D := by
    intro e he
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨u, hu, rfl⟩ := he
    simp only [collPred, decide_eq_true_eq] at hu
    unfold dbColl at hu
    rw [Equiv.symm_apply_apply] at hu
    obtain ⟨y1, y2, h12, h1, he⟩ := hu
    have hne : u.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last u).ne
    by_cases hx1 : y1 = x
    · rw [hx1] at he h12
      rw [Function.update_self, Function.update_of_ne (Ne.symm h12)] at he
      refine Finset.mem_image.mpr ⟨y2, ?_, by simpa using he.symm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Ne.symm h12, by rw [← he]; exact hne⟩
    · by_cases hx2 : y2 = x
      · rw [hx2] at he
        rw [Function.update_self, Function.update_of_ne hx1] at he
        rw [Function.update_of_ne hx1] at h1
        refine Finset.mem_image.mpr ⟨y1, ?_, by simpa using he⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx1, h1⟩
      · rw [Function.update_of_ne hx1, Function.update_of_ne hx2] at he
        rw [Function.update_of_ne hx1] at h1
        exact absurd ⟨y1, y2, h12, h1, he⟩ hnc
  have hcard : (Finset.univ.filter fun u : Fin n =>
      collPred (Function.update D x u.castSucc) = true).card ≤ j := by
    rw [← Finset.card_map Fin.castSuccEmb]
    unfold Db.weight at hD
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      ((Finset.card_le_card ?_).trans hD))
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.2
  have hcard' : ((Finset.univ.filter fun u : Fin n =>
      collPred (Function.update D x u.castSucc) = true).card : ℝ) ≤ j := by
    exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hcard' (Nat.cast_nonneg n)

/-- The collision bound `prDbColl A ≤ 8 q³ / n` derived from the predicate bound. -/
theorem prDbColl_le_of_pred [NeZero n] (A : QAdv m n w q) : prDbColl A ≤ 8 * (q : ℝ) ^ 3 / n := by
  have he : prDbColl A = prDbPred collPred A := by
    simp only [prDbColl, prDbPred, predProj, predDbProj_collPred, collProj]
  have hstep : ∀ j y, SuppLe (m := m) (n := n) j y →
      nrm (predProj collPred (m * n * w) *ᵥ (cmpLocal m n w *ᵥ
        ((1 - predProj collPred (m * n * w)) *ᵥ y))) ≤
        2 * Real.sqrt (2 * ((j + 1 : ℕ) / n : ℝ)) * nrm y := fun j y hy =>
    nrm_predProj_cmpLocal_le_of_step collPred mono_collPred j _ (by positivity)
      (fun x D hD hPD => stepBound_collPred (j + 1) x D hD hPD) y hy
  have hle := prDbPred_le_of_step collPred collPred_empty _ (fun _ => by positivity) hstep A
  have ha0 : 0 ≤ ∑ i ∈ Finset.range q, 2 * Real.sqrt (2 * ((i + 1 : ℕ) / n : ℝ)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hsle : ∑ i ∈ Finset.range q, 2 * Real.sqrt (2 * ((i + 1 : ℕ) / n : ℝ)) ≤
      q * (2 * Real.sqrt (2 * ((q : ℝ) / n))) := by
    have := Finset.sum_le_card_nsmul (Finset.range q)
      (fun i => 2 * Real.sqrt (2 * ((i + 1 : ℕ) / n : ℝ))) (2 * Real.sqrt (2 * ((q : ℝ) / n)))
      (fun i hi => by
        have hiq : ((i + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Finset.mem_range.mp hi
        gcongr)
    rwa [Finset.card_range, nsmul_eq_mul] at this
  have hsum : (∑ i ∈ Finset.range q, 2 * Real.sqrt (2 * ((i + 1 : ℕ) / n : ℝ))) ^ 2 ≤
      8 * (q : ℝ) ^ 3 / n := by
    calc _ ≤ (q * (2 * Real.sqrt (2 * ((q : ℝ) / n)))) ^ 2 := pow_le_pow_left₀ ha0 hsle 2
      _ = 8 * (q : ℝ) ^ 3 / n := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
  rw [he]
  exact hle.trans hsum

end Coll

end Quantum.QROM
