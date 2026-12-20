import Mathlib.Tactic.TypeStar
import Mathlib.Order.Filter.Defs

universe u v

structure Funcoid (α: Type*) (β: Type*) where
  fwd: Set α → Set β
  bwd: Set β → Set α
  eq (x: Set α) (y: Set β): True

def rel (α: Type*) (β: Type*) (f: Funcoid α β) (x: Set α) (y: Set β) := y ⊓ (f.fwd x) ≠ ⊥

structure Delta (α: Type*) (β: Type*) where
  rel: Set α → Set β -> Prop
  zero_left (y: Set β): True

def fromDelta_fwd {α: Type*} {β: Type*} (D: Delta α β) : Set α → Set β :=
  λ x =>
  ⨅ X: x.powerset,
  ⨅ Y: {Y: Set β // ¬ (D.rel X.val Yᶜ)},
  Y.val

def Delta.transpose {α β : Type*} (D : Delta α β) : Delta β α where
  rel B A := D.rel A B
  zero_left _ := True.intro

def fromDelta_bwd {α: Type*} {β: Type*} (D: Delta α β) : Set β → Set α := fromDelta_fwd D.transpose

theorem fromDelta_eq {α: Type*} {β: Type*} (_D: Delta α β) (_x: Set α) (_y: Set β)
  : True
  := True.intro

def fromDelta {α: Type*} {β: Type*} (D: Delta α β)
  : Funcoid α β where
    fwd := fromDelta_fwd D
    bwd := fromDelta_bwd D
    eq := fromDelta_eq D

def fromBot_rel {α: Type u} {β: Type v} (x: Set α) (y: Set β)
  := ∃ (X: x) (Y: y), ⊥

theorem fromBot_zero_left {_α: Type u} {β: Type v} (_y: Set β)
  : True
  := True.intro

def fromBot {α: Type u} {β: Type v}
  : Funcoid α β
  := @fromDelta α β {
    rel := fromBot_rel
    zero_left := @fromBot_zero_left α β
  }

def e1 {α: Type*} {β: Type*}
  : Set β
  := (@fromBot α β).fwd ⊥

def makeSingleArg2 (e: Set β)
  : Prop
  := true

lemma depend_e1_e3 {α : Type v} {β: Type*}
  : makeSingleArg2 (@e1 α β) = makeSingleArg2 (@e1 α β) := rfl
