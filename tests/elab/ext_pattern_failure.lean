/-!
When `rintro` rejects a pattern after a nested `ext` step has applied a theorem, `ext` stops at that
goal. It used to keep the goal assigned by the half-done step, which dropped the new goal and left
the proof with a metavariable ("(kernel) declaration has metavariables").
-/

/--
warning: `ext` did not consume the patterns `rfl`

Note: This linter can be disabled with `set_option linter.unusedRCasesPattern false`
---
trace: f g : Nat → Nat → Nat
h : ∀ (x y : Nat), f x y = g x y
x : Nat
⊢ f x = g x
-/
#guard_msgs in
theorem ext_rfl_nested (f g : Nat → Nat → Nat) (h : ∀ x y, f x y = g x y) : f = g := by
  ext x rfl
  trace_state
  exact funext (h x)

-- At the top level the failure is still an error.
/--
error: Tactic `subst` failed: invalid equality proof, it is not of the form (x = t) or (t = x)
  Nat

f g : Nat → Nat
x✝ : Nat
⊢ f x✝ = g x✝
-/
#guard_msgs in
example (f g : Nat → Nat) : f = g := by
  ext rfl
