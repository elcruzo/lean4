/*
Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once

namespace lean {
class expr;
// =======================================
// Structural equality
/** \brief Binder information is ignored in the following predicate */
bool is_equal(expr const & a, expr const & b);
inline bool operator==(expr const & a, expr const & b) { return is_equal(a, b); }
inline bool operator!=(expr const & a, expr const & b) { return !operator==(a, b); }
/** \brief Structural equality where universe levels at `Const` and `Sort` nodes are compared up to
    `is_equivalent`. Binder information and `MData` are ignored. Implies definitional equality. */
bool is_equal_mod_levels(expr const & a, expr const & b);
// =======================================
}
