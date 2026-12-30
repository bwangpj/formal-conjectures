/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import FormalConjecturesUtil

/-!
# Symmetric power functoriality for `GL m` over `ℚ`

This is the symmetric power case of Langlands' Question 5 [La70] in an eigenform
formulation. For $m \ge 1$ and $k \ge 0$, put $N = \binom{m+k-1}{k}$. A single
automorphic Hecke eigenform on $\mathrm{GL}_N$ must realize both comparisons.

* At almost every prime, take the degree $k$ monomials in the normalized Satake
  parameters of the input.
* At infinity, for every Harish-Chandra parameter of the input, take the sums
  of $k$ entries of that parameter.

Both multisets are indexed by `Sym (Fin m) k`, the unordered tuples with repetition.
For $k=0$ the empty product is $1$ and the empty sum is $0$.

## Normalization at finite primes

For a Hecke eigensystem in rank $d$, the arithmetic Hecke roots have product
$p^{d(d-1)/2}$ times the central eigenvalue. Divide each root by
$(\sqrt p)^{d-1}$ to remove that factor. Apply this rule in ranks $m$ and $N$
separately. For instance, the symmetric square of $\mathrm{GL}_3$ has rank six.
A product of two input roots carries a factor $p^2$, while an output root
carries $p^{5/2}$. Comparing the raw roots gives the wrong central character.

## The archimedean exponents

The rule uses Harish-Chandra parameters, which already include the shift by $\rho$.
For the symmetric square of $\mathrm{GL}_3$ with parameter $(10,0,-10)$, the sums
are $\{20,10,0,0,-10,-20\}$. The two zeros come from different pairs of indices.

For a holomorphic modular form of weight $w$ the parameter is
$((w-1)/2,-(w-1)/2)$. Its symmetric square has parameter $\{w-1,0,-(w-1)\}$.

## Scope

The forms are Borel-Jacquet automorphic forms. Neither cuspidality nor algebraicity
is required. The finite comparison leaves finitely many primes unspecified. The real
comparison concerns infinitesimal characters. It neither asserts the existence of
an input parameter nor specifies a full archimedean Langlands parameter.

For holomorphic modular forms see Newton-Thorne [NT21a], [NT21b]. For the precise
eigenform statement here see the Lean reduction to the gln theorems [Audit].

## References

- [La70] R. P. Langlands, *Problems in the theory of automorphic forms*, in Lectures in
  Modern Analysis and Applications III, Lecture Notes in Math. 170, Springer (1970), 18-61.
  https://publications.ias.edu/sites/default/files/problems-in-the-theory-of-automorphic-forms.pdf
- [NT21a] J. Newton, J. A. Thorne, *Symmetric power functoriality for holomorphic modular
  forms*, Publ. Math. IHÉS 134 (2021), 1-116. https://doi.org/10.1007/s10240-021-00324-0
- [NT21b] J. Newton, J. A. Thorne, *Symmetric power functoriality for holomorphic modular
  forms, II*, Publ. Math. IHÉS 134 (2021), 117-152.
  https://doi.org/10.1007/s10240-021-00318-y
- [Audit] [Symmetric powers for GLₘ over ℚ, proof and verification record](
  https://github.com/Deicyde/gln-langlands-audit/tree/8ba4f09bc48b6183d583549acd7200a7ccb1ed6e).
-/

namespace SymmetricPowerFunctoriality

open Matrix.GeneralLinearGroup

/-- The target rank is positive, including when $k = 0$. -/
local instance {m k : ℕ} [NeZero m] : NeZero ((m + k - 1).choose k) :=
  ⟨(Nat.choose_pos (by have := NeZero.pos m; omega)).ne'⟩

/-- Normalized Satake parameters from the arithmetic Hecke polynomial in rank $d$. -/
noncomputable def analyticRoots {d : ℕ} (p : ℕ) (a : Fin (d + 1) → ℂ) : Multiset ℂ :=
  (Satake.satakeParameters p a).map (fun z => z / (√(p : ℝ) : ℂ) ^ (d - 1))

/-- **Symmetric power functoriality for eigenforms over $\mathbb{Q}$.**
Every automorphic Hecke eigenform on $\mathrm{GL}_m$ admits a transfer to
$\mathrm{GL}_{\binom{m+k-1}{k}}$ for each $k \ge 0$. Its normalized Satake parameters
at almost all primes are the degree $k$ monomials in those of the input. For each
input Harish-Chandra parameter it has a parameter given by the corresponding sums.
See [Audit], theorem `GlnChallenge.Draft.corrected`. -/
@[category research solved, AMS 11]
theorem symmetric_power_functoriality (k m : ℕ) [NeZero m] (f : automorphicForms (Fin m))
    (hf : IsAutomorphicEigenform f) :
    ∃ g : automorphicForms (Fin ((m + k - 1).choose k)), IsAutomorphicEigenform g ∧
      (∃ S : Finset Nat.Primes, ∀ p ∉ S, ∀ (a : Fin (m + 1) → ℂ)
        (b : Fin ((m + k - 1).choose k + 1) → ℂ),
        HasHeckeEigensystemAt p f a → HasHeckeEigensystemAt p g b →
          ∃ α : Fin m → ℂ,
            analyticRoots (p : ℕ) a = Finset.univ.val.map α ∧
              analyticRoots (p : ℕ) b = Satake.symPowTransferFamily k α) ∧
      ∀ (χ : ↥(centerUniversalEnveloping (Fin m)) →ₐ[ℂ] ℂ) (ν : Fin m → ℂ),
        HasInfinitesimalCharacter f χ → HasHarishChandraParameter χ ν →
          ∃ (χ' : ↥(centerUniversalEnveloping (Fin ((m + k - 1).choose k))) →ₐ[ℂ] ℂ)
            (ν' : Fin ((m + k - 1).choose k) → ℂ),
            HasInfinitesimalCharacter g χ' ∧ HasHarishChandraParameter χ' ν' ∧
              Finset.univ.val.map ν' = symPowWeightFamily k ν := by
  sorry

/-- **Symmetric power functoriality at finite places.** The transfer matches
normalized Satake parameters at almost every prime. This follows by forgetting
the real comparison in `symmetric_power_functoriality` [Audit]. -/
@[category research solved, AMS 11]
theorem symmetric_power_functoriality.variants.finite_places (k m : ℕ) [NeZero m]
    (f : automorphicForms (Fin m)) (hf : IsAutomorphicEigenform f) :
    ∃ g : automorphicForms (Fin ((m + k - 1).choose k)), IsAutomorphicEigenform g ∧
      ∃ S : Finset Nat.Primes, ∀ p ∉ S, ∀ (a : Fin (m + 1) → ℂ)
        (b : Fin ((m + k - 1).choose k + 1) → ℂ),
        HasHeckeEigensystemAt p f a → HasHeckeEigensystemAt p g b →
          ∃ α : Fin m → ℂ,
            analyticRoots (p : ℕ) a = Finset.univ.val.map α ∧
              analyticRoots (p : ℕ) b = Satake.symPowTransferFamily k α := by
  obtain ⟨g, hg, hp, _⟩ := symmetric_power_functoriality k m f hf
  exact ⟨g, hg, hp⟩

/-- **Symmetric power functoriality for $\mathrm{GL}_2$ at finite places.**
The target has rank $k+1$. In this specialization of [Audit], a degree $k$
monomial in two arithmetic roots and a target root both have the scale
$(\sqrt p)^k$. Thus the formula $\alpha^i \beta^{k-i}$ for $0 \le i \le k$
also holds for the arithmetic roots. -/
@[category research solved, AMS 11]
theorem symmetric_power_functoriality.variants.gl_two (k : ℕ)
    (f : automorphicForms (Fin 2)) (hf : IsAutomorphicEigenform f) :
    ∃ g : automorphicForms (Fin (k + 1)), IsAutomorphicEigenform g ∧
      ∃ S : Finset Nat.Primes, ∀ p ∉ S, ∀ (a : Fin (2 + 1) → ℂ) (b : Fin (k + 1 + 1) → ℂ),
        HasHeckeEigensystemAt p f a → HasHeckeEigensystemAt p g b →
          ∃ α β : ℂ,
            Satake.satakeParameters (p : ℕ) a = {α, β} ∧
              Satake.satakeParameters (p : ℕ) b = Satake.symPowTransfer k α β := by
  sorry

end SymmetricPowerFunctoriality
