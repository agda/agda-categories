{-# OPTIONS --without-K --safe #-}
module Categories.Category.Instance.Fam where

open import Level using (Level; _⊔_; suc)
open import Function using (_on₂_)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary
  using (IsEquivalence; module IsEquivalence; Rel; Setoid; module Setoid; Reflexive; Symmetric; Transitive)
import Relation.Binary.Reasoning.Setoid as SetoidR
open import Categories.Category using (Category; _[_≈_]; _[_∘_])
open import Categories.Category.Discrete using (DiscreteCategory)
open import Categories.Category.Instance.Setoids
open import Categories.Functor renaming (id to idF)
import Categories.NaturalTransformation as NT
open import Categories.NaturalTransformation.Properties using (replaceʳ)
open NT using (NaturalTransformation; _∘ᵥ_; _∘ˡ_; _∘ʳ_)
open import Categories.NaturalTransformation.NaturalIsomorphism
import Categories.Morphism.Reasoning.Iso as IsoR
import Categories.Morphism.Reasoning as Reasoning

open Functor

private
  variable
    oᵢ ℓᵢ eᵢ o ℓ e : Level

record Fam (oᵢ ℓᵢ eᵢ : Level) (C : Category o ℓ e) : Set (suc (oᵢ ⊔ ℓᵢ ⊔ eᵢ) ⊔ o ⊔ ℓ ⊔ e) where
  constructor fam
  field
    I : DiscreteCategory oᵢ ℓᵢ eᵢ
    T : Functor (DiscreteCategory.category I) C

  module I = DiscreteCategory I
  module T = Functor T

open Fam

record Fam⇒ {C : Category o ℓ e} (A B : Fam oᵢ ℓᵢ eᵢ C) : Set (oᵢ ⊔ ℓᵢ ⊔ eᵢ ⊔ ℓ ⊔ e) where
  open DiscreteCategory
  field
    map : Functor (I A .category) (I B .category)
    transport : NaturalTransformation (T A) (T B ∘F map)

  module transport = NaturalTransformation transport

record FamEq {C : Category o ℓ e} {X Y : Fam oᵢ ℓᵢ eᵢ C} (F G : Fam⇒ X Y) : Set (oᵢ ⊔ ℓᵢ ⊔ eᵢ ⊔ o ⊔ e) where
  private
    module F = Fam⇒ F
    module G = Fam⇒ G
  field
    g≈f : NaturalIsomorphism F.map G.map

  private
    module g≈f = NaturalIsomorphism g≈f

  field
    φ≈γ : ∀ {x} → C [ C [ T Y .F₁ (g≈f.⇐.η x) ∘ G.transport.η x ] ≈ F.transport.η x ]

open FamEq

FamEquiv : {C : Category o ℓ e} {X Y : Fam oᵢ ℓᵢ eᵢ C} → IsEquivalence (FamEq {X = X} {Y})
FamEquiv {C = C} {X} {Y} = record
  { refl = λ {f} → record
    { g≈f = refl
    ; φ≈γ = λ {i} → begin
        Y.T.₁ (Category.id Y.I.category) ∘ Fam⇒.transport.η f i ≈⟨ Y.T.identity ⟩∘⟨refl ⟩
        id ∘ Fam⇒.transport.η f i ≈⟨ identityˡ ⟩
        Fam⇒.transport.η f i ∎
    }
  ; sym = λ {f} {g} F≈G → let module F≅G = NaturalIsomorphism (F≈G .g≈f) in record
    { g≈f = sym (F≈G .g≈f)
    ; φ≈γ = λ {i} → begin
        Y.T.₁ (F≅G.⇒.η i) ∘ Fam⇒.transport.η f i                              ≈⟨ refl⟩∘⟨ ⟺ (F≈G .φ≈γ) ⟩
        Y.T.₁ (F≅G.⇒.η i) ∘ Y.T.₁ (F≅G.⇐.η i) ∘ Fam⇒.transport.η g i          ≈⟨ sym-assoc ⟩
        (Y.T.₁ (F≅G.⇒.η i) ∘ Y.T.₁ (F≅G.⇐.η i)) ∘ Fam⇒.transport.η g i        ≈⟨ Y.T.homomorphism ⟩∘⟨refl ⟨
        Y.T.₁ (Y.I.category [ F≅G.⇒.η i ∘ F≅G.⇐.η i ]) ∘ Fam⇒.transport.η g i ≈⟨ Y.T.F-resp-≈ (F≅G.iso.isoʳ i) ⟩∘⟨refl ⟩
        Y.T.₁ (Category.id Y.I.category) ∘ Fam⇒.transport.η g i               ≈⟨ Y.T.identity ⟩∘⟨refl ⟩
        id ∘ Fam⇒.transport.η g i                                             ≈⟨ identityˡ ⟩
        Fam⇒.transport.η g i                                                  ∎
    }
  ; trans = λ {I} {J} {K} I≈J J≈K →
    let module I≅J = NaturalIsomorphism (I≈J .g≈f)
        module J≅K = NaturalIsomorphism (J≈K .g≈f)
    in record
    { g≈f = trans (I≈J .g≈f) (J≈K .g≈f)
    ; φ≈γ = λ {i} → begin
        Y.T.₁ (Y.I.category [ I≅J.⇐.η i ∘ J≅K.⇐.η i ]) ∘ Fam⇒.transport.η K i ≈⟨ Y.T.homomorphism ⟩∘⟨refl ⟩
        (Y.T.₁ (I≅J.⇐.η i) ∘ Y.T.₁ (J≅K.⇐.η i)) ∘ Fam⇒.transport.η K i        ≈⟨ assoc ⟩
        Y.T.₁ (I≅J.⇐.η i) ∘ Y.T.₁ (J≅K.⇐.η i) ∘ Fam⇒.transport.η K i          ≈⟨ refl⟩∘⟨ J≈K .φ≈γ ⟩
        Y.T.₁ (I≅J.⇐.η i) ∘ Fam⇒.transport.η J i                              ≈⟨ I≈J .φ≈γ ⟩
        Fam⇒.transport.η I i ∎
    }
  } where open Category C
          open HomReasoning
          module X = Fam X
          module Y = Fam Y

fam-id : {𝒞 : Category o ℓ e} → {A : Fam oᵢ ℓᵢ eᵢ 𝒞} → Fam⇒ A A
fam-id = record { map = idF; transport = NT.F⇒F∘id }

fam-∘ : {𝒞 : Category o ℓ e} → {A B C : Fam oᵢ ℓᵢ eᵢ 𝒞} → Fam⇒ B C → Fam⇒ A B → Fam⇒ A C
fam-∘ {A = A} {B} {C} G F = record
  { map = G.map ∘F F.map
  ; transport = replaceʳ α (associator F.map G.map (T C))
  } where module G = Fam⇒ G; module F = Fam⇒ F
          α : NaturalTransformation (T A) ((T C ∘F G.map) ∘F F.map)
          α = (G.transport ∘ʳ F.map) ∘ᵥ F.transport

FamOf :
  (oᵢ ℓᵢ eᵢ : Level) → Category o ℓ e →
  Category (suc (oᵢ ⊔ ℓᵢ ⊔ eᵢ) ⊔ o ⊔ ℓ ⊔ e) (oᵢ ⊔ ℓᵢ ⊔ eᵢ ⊔ ℓ ⊔ e) (oᵢ ⊔ ℓᵢ ⊔ eᵢ ⊔ o ⊔ e)
FamOf oᵢ ℓᵢ eᵢ 𝒞 = record
  { Obj = Fam oᵢ ℓᵢ eᵢ 𝒞
  ; _⇒_ = Fam⇒
  ; id = fam-id
  ; _∘_ = fam-∘
  ; assoc = λ {D = D} {F} {G} {H} →
    let module F = Fam⇒ F; module G = Fam⇒ G; module H = Fam⇒ H
        assoc-map = associator F.map G.map H.map
        module Assoc = NaturalIsomorphism assoc-map
    in record
      { g≈f = assoc-map
      ; φ≈γ = λ {X} → begin
          F₁ (T D) (Assoc.⇐.η X) ∘ NaturalTransformation.η (Fam⇒.transport (fam-∘ H (fam-∘ G F))) X             ≈⟨ identity (T D) ⟩∘⟨refl ⟩
          id ∘  id ∘ H.transport.η (F₀ G.map (F₀ F.map X)) ∘ id ∘ G.transport.η (F₀ F.map X)  ∘ F.transport.η X ≈⟨ refl⟩∘⟨ (sym-assoc ○ elim-center Equiv.refl) ⟩
          id ∘ (id ∘ H.transport.η (F₀ G.map (F₀ F.map X)))     ∘ G.transport.η (F₀ F.map X)  ∘ F.transport.η X ≈⟨ refl⟩∘⟨ assoc²γβ ⟩
          id ∘ (id ∘ H.transport.η (F₀ G.map (F₀ F.map X))      ∘ G.transport.η (F₀ F.map X)) ∘ F.transport.η X ≡⟨⟩
          NaturalTransformation.η (Fam⇒.transport (fam-∘ (fam-∘ H G) F)) X                                      ∎
      }
  ; sym-assoc = λ {D = D} {f = F} {G} {H} →
    let module F = Fam⇒ F; module G = Fam⇒ G; module H = Fam⇒ H
        sym-assoc-map = sym-associator F.map G.map H.map
        module Assoc = NaturalIsomorphism sym-assoc-map
    in record
      { g≈f = sym-assoc-map
      ; φ≈γ = λ {X} → begin
          F₁ (T D) (Assoc.⇐.η X) ∘ NaturalTransformation.η (Fam⇒.transport (fam-∘ (fam-∘ H G) F)) X             ≈⟨ identity (T D) ⟩∘⟨refl ⟩
          id ∘ id ∘ (id ∘ H.transport.η (F₀ G.map (F₀ F.map X)) ∘ G.transport.η (F₀ F.map X)) ∘ F.transport.η X ≈⟨ identityˡ ○ identityˡ ⟩
          (id ∘ H.transport.η (F₀ G.map (F₀ F.map X))      ∘ G.transport.η (F₀ F.map X)) ∘ F.transport.η X      ≈⟨ assoc²βε ⟩
           id ∘ H.transport.η (F₀ G.map (F₀ F.map X))      ∘ G.transport.η (F₀ F.map X)  ∘ F.transport.η X      ≈⟨ refl⟩∘⟨ refl⟩∘⟨ introˡ Equiv.refl ⟩
           id ∘ H.transport.η (F₀ G.map (F₀ F.map X)) ∘ id ∘ G.transport.η (F₀ F.map X)  ∘ F.transport.η X      ≡⟨⟩
          NaturalTransformation.η (Fam⇒.transport (fam-∘ H (fam-∘ G F))) X ∎
      }
  ; identityˡ = λ {B = B} → record
      { g≈f = unitorˡ
      ; φ≈γ = ∘-resp-≈ (identity (T B)) (⟺ identityˡ)
      }
  ; identityʳ = λ {B = B} → record
      { g≈f = unitorʳ
      ; φ≈γ = ∘-resp-≈ (identity (T B)) (⟺ identityʳ)
      }
  ; identity² = λ {A} → record
      { g≈f = unitor²
      ; φ≈γ = ∘-resp-≈ (identity (T A)) (⟺ identity²)
      }
  ; equiv = FamEquiv
  ; ∘-resp-≈ = λ {A} {B} {C} {F} {H} {G} {I} f≈h g≈i →
    let module F≈H = FamEq f≈h; module G≈I = FamEq g≈i
        module F⇐H = NaturalTransformation (NaturalIsomorphism.F⇐G F≈H.g≈f)
        module G⇐I = NaturalTransformation (NaturalIsomorphism.F⇐G G≈I.g≈f)
        module F = Fam⇒ F; module G = Fam⇒ G; module H = Fam⇒ H; module I′ = Fam⇒ I
        f∘g≈h∘i = F≈H.g≈f ⓘₕ G≈I.g≈f
        module F∘G≃H∘I = NaturalIsomorphism f∘g≈h∘i
    in record
      { g≈f = f∘g≈h∘i
      ; φ≈γ = λ {X} →
        begin
          F₁ (T C) (F∘G≃H∘I.⇐.η X) ∘ NaturalTransformation.η (Fam⇒.transport (fam-∘ H I)) X
        ≡⟨⟩
          F₁ (T C) (I.category C [ F₁ F.map (G⇐I.η X) ∘ F⇐H.η (F₀ I′.map X) ]) ∘
            id ∘ H.transport.η (F₀ I′.map X) ∘ I′.transport.η X
        ≈⟨ (homomorphism (T C) ⟩∘⟨ identityˡ) ○ assoc²γδ ⟩
          F₁ (T C) (F₁ F.map (G⇐I.η X)) ∘ (F₁ (T C) (F⇐H.η (F₀ I′.map X)) ∘
            H.transport.η (F₀ I′.map X)) ∘ I′.transport.η X
        ≈⟨ refl⟩∘⟨ F≈H.φ≈γ ⟩∘⟨refl ⟩
          F₁ (T C) (F₁ F.map (G⇐I.η X)) ∘ F.transport.η (F₀ I′.map X) ∘ I′.transport.η X
        ≈⟨ sym-assoc ○ (F.transport.sym-commute (G⇐I.η X) ⟩∘⟨refl) ⟩
          (F.transport.η (F₀ G.map X) ∘ F₁ (T B) (G⇐I.η X)) ∘ I′.transport.η X
        ≈⟨ assoc ○ refl⟩∘⟨ G≈I.φ≈γ ⟩
          F.transport.η (F₀ G.map X) ∘ G.transport.η X
        ≈⟨ identityˡ ⟨
          NaturalTransformation.η (Fam⇒.transport (fam-∘ F G)) X
        ∎
      }
  } where open Category 𝒞
          open HomReasoning
          open Reasoning 𝒞
