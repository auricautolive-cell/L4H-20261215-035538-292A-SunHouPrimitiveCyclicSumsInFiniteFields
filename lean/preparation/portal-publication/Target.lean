import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    7 < Fintype.card F →
    ∃ a : Fin (Fintype.card F) ≃ F,
      ∀ i : Fin (Fintype.card F),
        IsPrimitiveRoot (a i + a (finRotate (Fintype.card F) i))
          (Fintype.card F - 1)
