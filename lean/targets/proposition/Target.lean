import Mathlib

open scoped BigOperators ContinuousMap

universe u

def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m →
    let Vertex := Fin n × Fin m
    let pathAdj : ℕ → ℕ → Prop := fun i j => i + 1 = j ∨ j + 1 = i
    let strongAdj : Vertex → Vertex → Prop := fun x y =>
      (pathAdj x.1.val y.1.val ∧ x.2 = y.2) ∨
      (x.1 = y.1 ∧ pathAdj x.2.val y.2.val) ∨
      (pathAdj x.1.val y.1.val ∧ pathAdj x.2.val y.2.val)
    let IndependenceSpace := {w : Vertex → ℝ //
      (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
      (∀ v z, 0 < w v → 0 < w z → ¬ strongAdj v z)}
    let Sphere : ℕ → Type := fun d =>
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) (1 : ℝ))
    ∃ (J : Type u) (dim : J → ℕ) (base : ∀ j, Sphere (dim j)),
      let Carrier := Unit ⊕ (Σ j : J, Sphere (dim j))
      let isBase : Carrier → Prop := fun x =>
        match x with
        | Sum.inl _ => True
        | Sum.inr s => s.2 = base s.1
      let glue : Carrier → Carrier → Prop := fun x y => isBase x ∧ isBase y
      letI : TopologicalSpace Unit := ⊥
      letI : TopologicalSpace (Quot glue) :=
        TopologicalSpace.coinduced (Quot.mk glue) (inferInstance : TopologicalSpace Carrier)
      Nonempty (IndependenceSpace ≃ₕ Quot glue)
